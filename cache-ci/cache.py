"""Run from the upstream checkout with the fork's cache-ci scripts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess as sp
import tempfile
import time

from archive import pack, restore
from plan import make_plan

HERE = Path(__file__).resolve().parent
REPO = os.environ.get("GITHUB_REPOSITORY", "n-yamaguchi-0729/Stacks")
INDEX = "index.json"
ARCHIVE = "proof.tar.zst"


def output(*args):
    return sp.check_output(args, text=True).strip()


def checksum(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def config():
    return {p: checksum(Path(p)) for p in ("lakefile.toml", "lean-toolchain", "lake-manifest.json")} | {
        "platform": platform.system() + "-" + platform.machine(), "schema": 1}


def download(tag, asset, folder):
    if not re.fullmatch(r"proof-[0-9]+-[0-9]+", tag):
        raise ValueError("unexpected release tag")
    sp.run(["gh", "release", "download", tag, "-R", REPO, "-p", asset, "-D", folder], check=True)
    return folder / asset


def previous(tag=None):
    if not tag:
        data = json.loads(output("gh", "api", f"repos/{REPO}/releases?per_page=100"))
        tag = next((r["tag_name"] for r in data if not r["draft"] and not r["prerelease"]
                    and re.fullmatch(r"proof-[0-9]+-[0-9]+", r["tag_name"])), None)
    if not tag:
        return {}
    with tempfile.TemporaryDirectory() as tmp:
        return json.loads(download(tag, INDEX, Path(tmp)).read_text())


def select(plan, old, limit):
    compatible = old.get("config") == config()
    usable = {name: entry for name, entry in old.get("entries", {}).items()
              if compatible and plan["hashes"].get(name) == entry["hash"]}
    missing = [n for n in plan["order"] if n not in usable]
    return usable, missing[:limit]


def fetch(index, names):
    groups = {}
    for n in names:
        groups.setdefault(index["entries"][n]["tag"], set()).add(n)
    for tag, subset in groups.items():
        chunk = index["chunks"][tag]
        with tempfile.TemporaryDirectory() as tmp:
            path = download(tag, ARCHIVE, Path(tmp))
            if checksum(path) != chunk["sha256"]:
                raise ValueError(f"checksum mismatch: {tag}")
            restore(chunk["modules"], path, subset)


def check(modules, build=False):
    flags = [] if build else ["--rehash", "--no-build"]
    sp.run(["lake", *flags, "build", *["+" + name for name in modules]], check=True)


def prepare(folder, tag, limit):
    roots = (HERE / "targets.txt").read_text().split()
    old = previous()
    smoke = old.get("config") != config()
    plan = make_plan(roots[:2] if smoke else roots)
    usable, batch = select(plan, old, limit)
    if smoke:
        batch = plan["order"]
    print(f'{len(usable)}/{len(plan["order"])} reusable. Batch: {len(batch)}', flush=True)
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        print(f"count={len(batch)}", file=f)
    if not batch:
        return
    chunks = {k: old["chunks"][k] for k in {v["tag"] for v in usable.values()}}
    entries = usable | {n: {"tag": tag, "hash": plan["hashes"][n]} for n in batch}
    chunks[tag] = {"modules": batch}
    index = dict(source=output("git", "rev-parse", "HEAD"), config=config(), tag=tag,
                 entries=entries, chunks=chunks, roots=plan["roots"], total=len(plan["order"]), smoke=smoke,
                 lean=Path("lean-toolchain").read_text().strip(),
                 mathlib=next(p["rev"] for p in json.loads(Path("lake-manifest.json").read_text())["packages"]
                              if p["name"] == "mathlib"))
    folder.mkdir(parents=True, exist_ok=True)
    (folder / INDEX).write_text(json.dumps(index, sort_keys=True) + "\n")


def run(folder, verify):
    index = json.loads((folder / INDEX).read_text())
    if index["source"] != output("git", "rev-parse", "HEAD") or index["config"] != config():
        raise ValueError("different checkout")
    chunk = index["chunks"][index["tag"]]
    batch = chunk["modules"]
    plan = make_plan(batch)
    if any(index["entries"][n]["hash"] != h for n, h in plan["hashes"].items()):
        raise ValueError("source mismatch")
    start = time.monotonic()
    fetch(index, set(plan["order"]) - set(batch))
    path = folder / ARCHIVE
    if verify:
        if checksum(path) != chunk["sha256"]:
            raise ValueError("wrong archive")
        restore(batch, path)
        check(batch)
    else:
        check(batch, build=True)
        check(batch)
        pack(batch, path)
        if path.stat().st_size >= 2_000_000_000:
            raise ValueError("reduce batch size")
        chunk["seconds"] = int(time.monotonic() - start)
        chunk["bytes"] = path.stat().st_size
        chunk["sha256"] = checksum(path)
        (folder / INDEX).write_text(json.dumps(index, sort_keys=True) + "\n")


def get(names, tag):
    index = previous(tag)
    if index.get("config") != config():
        raise ValueError("no matching release for this toolchain, package and platform")
    plan = make_plan(names)
    usable, missing = select(plan, index, 10)
    if missing:
        raise ValueError(f"unavailable or changed modules: {missing}")
    fetch(index, usable)
    check(names)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["prepare", "build", "verify", "get"])
    parser.add_argument("modules", nargs="*")
    parser.add_argument("--tag")
    parser.add_argument("--dir", type=Path)
    parser.add_argument("--limit", type=int, choices=range(1, 1025), default=256, metavar="1..1024")
    args = parser.parse_args()
    os.environ["LAKE_ARTIFACT_CACHE"] = "false"
    if args.mode == "get":
        get(args.modules, args.tag)
    elif args.mode == "prepare":
        prepare(args.dir, args.tag, args.limit)
    else:
        run(args.dir, args.mode == "verify")
