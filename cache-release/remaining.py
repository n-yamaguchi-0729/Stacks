"""Resume the public ARM64 release on a fresh GitHub-hosted runner."""
import argparse
import concurrent.futures
import contextlib
import hashlib
import json
import os
from pathlib import Path
import platform
import queue
import re
import shutil
import signal
import subprocess as sp
import sys
import tempfile
import threading
import time

import restore as reader

REPO = reader.REPO
TAG = reader.TAG
RID = 505344707
LEAN = "Lean 4.37.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
MINIMUM = 52542
TOTAL = 64216
PREFIX = "/repos/" + REPO
ROOT = Path.cwd().resolve()
# Reconsider timed-out inputs only when their source or dependencies change.
HELD = {
    "StacksFrontier.AlgebraicGeometry.AffinePullbackComparisonComp":
        "ff6e4b67d72961dfbfda20447d5e93b27b9a8e43a97cabcddf4212b017a04ab5",
    "StacksFrontier.AlgebraicGeometry.ProjEulerSequence.WedgeFiltrationShortExact":
        "61a512e5d1e0b6b84e6ca6417ca33e756fde42ad82bc1461a008f0e153ef11e7",
    "StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportDegreeZeroBridgeTrace":
        "33fb8e1562a03f6cc3eb50ecf28e60a180b956a91c6eb557d03148645b68b08d",
}
require = reader.require


def output(*cmd):
    return sp.check_output(cmd, text=True).strip()


def gh(path, *args):
    for attempt in range(5):
        try:
            return json.loads(output("gh", "api", PREFIX + path, *args))
        except (sp.CalledProcessError, json.JSONDecodeError):
            if attempt == 4:
                raise
            time.sleep(3 * 2 ** attempt)


def release():
    r = gh("/releases/" + str(RID))
    require(r["tag_name"] == TAG and not r["draft"] and not r["prerelease"], "Wrong release")
    assets = {a["name"]: a for a in r["assets"]}
    count = max(int(m[1]) for n in assets if (m := re.fullmatch(r"index-(\d+)\.json", n)))
    require(MINIMUM <= count <= TOTAL, "Unexpected progress")
    return count, assets, r["body"]


def upload(path):
    digest = "sha256:" + reader.digest(path)
    for attempt in range(6):
        if attempt == 0 or path.name not in release()[1]:
            sp.run(["gh", "release", "upload", TAG, str(path), "-R", REPO], timeout=500)
        asset = release()[1].get(path.name)
        if asset:
            require(asset["digest"] == digest and asset["size"] == path.stat().st_size and
                    asset["state"] == "uploaded", "Upload conflict: " + path.name)
            return
        time.sleep(2 ** attempt)
    raise RuntimeError("Upload not confirmed: " + path.name)


def write(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")


def selection(plan, idx, held, limit):
    known = idx["entries"]
    require(len(known) == idx["count"] and len(plan["order"]) == TOTAL, "Invalid coverage")
    allowed = set(known)
    selected = []
    for name in plan["order"]:
        if name in known:
            require(known[name]["hash"] == plan["hashes"][name], "Changed cached source: " + name)
        elif (len(selected) < limit and held.get(name) != plan["hashes"][name]
              and allowed.issuperset(plan["deps"][name])):
            allowed.add(name)
            selected.append(name)
    needs = set(selected)
    for name in reversed(plan["order"]):
        if name in needs:
            needs.update(plan["deps"][name])
    return selected, [n for n in plan["order"] if n in known and n in needs]


def restore_deps(idx, deps, folder):
    groups = {}
    for name in deps:
        groups.setdefault(idx["entries"][name]["tag"], set()).add(name)
    reader.archive.BUILD = ROOT / ".lake/build"
    reader.archive.BUILD.mkdir(exist_ok=True, parents=True)

    def fetch(tag):
        origin = idx["origins"][tag]
        name, = origin["assets"]
        size, = origin["sizes"]
        path = folder / (tag + ".tar.zst")
        reader.get(reader.RELEASES + origin["release"] + "/" + name, path, size)
        require(path.stat().st_size == size and reader.digest(path) == origin["sha256"]
                == origin["digests"][0], "Incorrect archive " + tag)
        reader.archive.restore(idx["chunks"][tag]["modules"], path, groups[tag])
        path.unlink()

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        tasks = [pool.submit(fetch, tag) for tag in groups]
        for i, task in enumerate(concurrent.futures.as_completed(tasks), 1):
            task.result()
            if i % 20 == 0 or i == len(tasks):
                print(f"Restored {i}/{len(tasks)} archives, {shutil.disk_usage('.').free // 2**30} GiB free")


@contextlib.contextmanager
def protect(selected, folder):
    """Refuse compiler calls outside the exact list of missing sources, even on a stale Lake trace."""
    exe = Path(output("elan", "which", "lean")).resolve()
    real = exe.with_name("lean.stacks-original")
    require(not real.exists() and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted", "Expected disposable runner")
    write(folder / "allowed.json", {str(ROOT / (n.replace(".", "/") + ".lean")): n for n in selected})
    wrapper = Path(__file__).with_name("compiler.py").read_text()
    with real.open("xb") as dst, exe.open("rb") as src:
        shutil.copyfileobj(src, dst)
    real.chmod(0o755)
    try:
        shim = folder / "lean"
        shim.write_text(wrapper)
        shim.chmod(0o755)
        shutil.copy2(shim, exe.with_name("lean.stacks-shim"))
        os.replace(exe.with_name("lean.stacks-shim"), exe)
        yield
    finally:
        os.replace(real, exe)


def check_trace(name, deps):
    stem = name.replace(".", "/")
    lib = ROOT / ".lake/build/lib/lean"
    trace = json.loads((lib / (stem + ".trace")).read_bytes())
    inputs = dict(trace["inputs"])
    require(trace.get("synthetic") is False and LEAN in inputs, "Unverified Lean trace: " + name)
    require(not any(l["level"] in ("warning", "error") for l in trace["log"]), "Diagnostics: " + name)
    for key, values in inputs["deps"]:
        if key == "imports":
            for item in values:
                k = item[0]
                if k.endswith(":importArts") and reader.plan.local(k.removesuffix(":importArts")):
                    require(k.removesuffix(":importArts") in deps, "Import mismatch: " + name)
    o = trace["outputs"]
    files = [*o["o"], o["i"], o["c"]]
    if o.get("m"):
        files.extend((o["r"], o["rs"]))
    for item in files:
        h, suffix = item.split(".", 1)
        directory = ROOT / ".lake/build/ir" if suffix == "c" else lib
        p = directory / (stem + "." + suffix)
        require(p.is_file() and Path(str(p) + ".hash").read_text().strip() == h,
                "Output certificate mismatch: " + str(p))


def save(idx, plan, names, held, folder):
    if not names:
        return
    start = idx["count"]
    last = start + len(names)
    tag = f"local-{start + 1}-{last}"
    path = folder / (tag + ".tar.zst")
    reader.archive.pack(names, path)
    size = path.stat().st_size
    if size >= 320 * 2**20:
        require(len(names) > 1, "Single archive too large")
        path.unlink()
        save(idx, plan, names[:len(names)//2], held, folder)
        save(idx, plan, names[len(names)//2:], held, folder)
        return
    digest = reader.digest(path)
    commit = os.environ["GITHUB_SHA"]
    require(gh("/git/ref/heads/main")["object"]["sha"] == commit, "main moved")
    current, assets, body = release()
    require(current == start and path.name not in assets, "Release moved or an archive needs recovery")
    for n in names:
        require(n not in idx["entries"] and idx["entries"].keys() >= set(plan["deps"][n]), "Invalid delta")
        idx["entries"][n] = dict(hash=plan["hashes"][n], tag=tag)
    idx["chunks"][tag] = dict(bytes=size, sha256=digest, modules=names)
    idx["origins"][tag] = dict(assets=[path.name], sizes=[size], digests=[digest], release=TAG, sha256=digest)
    idx.update(count=last, source_commit=commit, held=held)
    idx["checkpoints"].append(last)
    index = folder / f"index-{last}.json"
    write(index, idx)
    upload(path)
    upload(index)
    print(f"Published {last}/{TOTAL} (+{len(names)}), {len(held)} held", flush=True)
    body = re.sub(r"\*\*[\d,]+ of 64,216", f"**{last:,} of 64,216", body)
    body = re.sub(r"index-\d+\.json", index.name, body)
    body = re.sub(r"(Index SHA-256 `)[0-9a-f]{64}", r"\g<1>" + reader.digest(index), body)
    body = re.sub(r"(/tree/)[0-9a-f]{40}", r"\g<1>" + commit, body)
    gh("/releases/" + str(RID), "--method", "PATCH", "-f", f"body={body}",
       "-f", f"name=Stacks 4.37.0 · Linux ARM64 · {last:,} modules")
    path.unlink()
    index.unlink()


def build(idx, plan, selected, held, folder, deadline):
    pending = set()
    ready = set(idx["entries"])
    attempts = folder / "attempts"
    attempts.mkdir()
    env = dict(os.environ, STACKS_STATE=str(folder), LEAN_NUM_THREADS="2", NO_COLOR="1")
    for k in ("GH_TOKEN", "GITHUB_TOKEN"):
        env.pop(k, None)
    log = queue.Queue()
    # A single Lake graph. Outputs are committed while the rest of the graph runs.
    cmd = ["lake", "--wfail", "build", *("+" + n for n in selected)]
    with protect(selected, folder), sp.Popen(cmd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT,
                                            start_new_session=True, text=True, errors="replace") as proc:
        def collect():
            for line in proc.stdout:
                log.put(line.rstrip())
            log.put(None)
        threading.Thread(target=collect, daemon=True).start()
        stamp = last_save = time.monotonic()
        first = idx["count"] == MINIMUM
        stopped = False
        try:
            while True:
                try:
                    line = log.get(timeout=4)
                except queue.Empty:
                    line = ""
                now = time.monotonic()
                if line:
                    m = re.search(r"\bBuilt (Stacks[\w.']+)(?=\s|$)", line)
                    if m and m[1] in selected:
                        pending.add(m[1])
                    if not line.startswith("trace: .> LEAN_PATH="):
                        print(line[:1200])
                if (folder / "denied").exists():
                    raise RuntimeError("Blocked compilation of existing cache: " + (folder / "denied").read_text()[:300])
                if now - stamp > 60:
                    print("Live", len(list(attempts.iterdir())), "started,", len(pending), "awaiting save")
                    stamp = now
                if (line is None or now >= deadline or len(pending) >= (5 if first else 160)
                        or (pending and now - last_save >= (150 if first else 1200))):
                    for f in folder.glob("failed-*"):
                        name = f.read_text().strip()
                        if name in selected:
                            held[name] = plan["hashes"][name]
                    good = []
                    for n in selected:
                        if n in pending and n not in ready and ready.issuperset(plan["deps"][n]):
                            check_trace(n, plan["deps"][n])
                            good.append(n)
                            ready.add(n)
                    if good:
                        save(idx, plan, good, held, folder)
                        pending.difference_update(good)
                        first = False
                        last_save = now
                if line is None:
                    break
                if now >= deadline and not stopped and proc.poll() is None:
                    stopped = True
                    os.killpg(proc.pid, signal.SIGTERM)
                    deadline = float("inf")
        finally:
            if proc.poll() is None:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(proc.pid, signal.SIGTERM)
        status = proc.wait()
    if status and not stopped and not list(folder.glob("failed-*")):
        raise RuntimeError("Unexpected Lake exit " + str(status))
    if not stopped and not status:
        require(set(selected) <= ready, "Incomplete build log")


def main(folder):
    require(os.environ["GITHUB_REPOSITORY"] == REPO and platform.machine() == "aarch64", "Wrong runner")
    require(os.environ["GITHUB_SHA"] == gh("/git/ref/heads/main")["object"]["sha"], "Stale run")
    start, assets, _ = release()
    name = f"index-{start}.json"
    file = folder / name
    reader.get(reader.RELEASES + TAG + "/" + name, file, 64 * 2**20)
    require("sha256:" + reader.digest(file) == assets[name]["digest"], "Invalid public index digest")
    idx = json.loads(file.read_bytes())
    require(idx["count"] == start, "Index size mismatch")
    plan = reader.plan.make_plan(["Stacks"], base=ROOT)
    held = {k: v for k, v in (HELD | idx.get("held", {})).items()
            if plan["hashes"].get(k) == v and k not in idx["entries"]}
    selected, deps = selection(plan, idx, held, 1250)
    reader.validate(idx, ROOT, deps, plan_data=plan)
    require(not set(selected).intersection(idx["entries"]), "Already cached")
    print(f"Verified index {start}/{TOTAL}, selected {len(selected)} new, restoring {len(deps)} dependencies")
    if selected:
        restore_deps(idx, deps, folder)
        build(idx, plan, selected, held, folder, time.monotonic() + 4 * 3600)
        require(idx["count"] > start, "No progress, inspect first failure")
    more, _ = selection(plan, idx, held, 1)
    if not more and idx["count"] < TOTAL:
        print("::error::Only held modules or their dependents remain. Repair the inputs.")
        print(json.dumps(held))
        raise RuntimeError("Review held modules")
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        print("more=" + ("true" if more else "false"), file=f)
    print("Finished", idx["count"], "held", len(held))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as tmp:
        main(Path(tmp))
