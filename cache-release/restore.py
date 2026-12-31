#!/usr/bin/env python3
"""Restore the published Stacks cache without credentials or recompilation."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
import time
import urllib.request
import urllib.error
import http.client

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cache-ci"))
import archive
import plan

REPO = "n-yamaguchi-0729/Stacks"
RELEASES = "https://github.com/" + REPO + "/releases/download/"
API = "https://api.github.com/repos/" + REPO + "/releases/tags/"
TAG = "stacks-4.37.0-arm64"
SHA = re.compile(r"[a-f0-9]{64}")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def get(url, dest, limit):
    for attempt in range(5):
        try:
            with urllib.request.urlopen(url, timeout=120) as stream, dest.open("xb") as out:
                require(stream.status == 200, "Missing download")
                while block := stream.read(1024 * 1024):
                    require(out.tell() + len(block) <= limit, "Oversized download")
                    out.write(block)
            return
        except (OSError, http.client.HTTPException):
            dest.unlink(missing_ok=True)
            if attempt == 4:
                raise
            time.sleep(2 ** attempt)


def index_for(args, tmp):
    if args.index:
        path = args.index
        expected = args.sha256
    else:
        meta = tmp / "release.json"
        get(API + args.tag, meta, 8 * 1024**2)
        release = json.loads(meta.read_bytes())
        require(release["tag_name"] == args.tag and not release["draft"], "Unexpected release")
        entries = [(int(m[1]), a) for a in release["assets"]
                   if (m := re.fullmatch(r"index-(\d+)\.json", a["name"])) and a["state"] == "uploaded"]
        require(entries, "No published index")
        count, asset = max(entries, key=lambda pair: pair[0])
        expected = asset["digest"].removeprefix("sha256:")
        if args.sha256:
            require(args.sha256 == expected, "Pinned digest differs. Use --index with --sha256.")
        path = tmp / asset["name"]
        get(RELEASES + args.tag + "/" + asset["name"], path, 64 * 1024**2)
    require(expected and SHA.fullmatch(expected) and digest(path) == expected, "Index SHA-256 mismatch")
    idx = json.loads(path.read_bytes())
    if not args.index:
        require(count == idx["count"], "Index count mismatch")
    return idx


def restrict(idx, count):
    """Recover an earlier checkpoint using the same immutable archives."""
    if count is None:
        return idx
    require(count in idx["checkpoints"], "Unknown checkpoint")
    chunks = {k: v for k, v in idx["chunks"].items()
              if k.startswith("proof-") or int(k.rsplit("-", 1)[1]) <= count}
    entries = {n: v for n, v in idx["entries"].items() if v["tag"] in chunks}
    require(len(entries) == count, "Wrong checkpoint length")
    return dict(idx, count=count, entries=entries, chunks=chunks,
                origins={k: idx["origins"][k] for k in chunks})


def validate(idx, root, modules, *, plan_data=None):
    require(idx["format"] == "stacks-release-v1" and idx["total"] == 64216, "Unknown index")
    for file in ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]:
        p = root / file
        require(p.resolve() == p and digest(p) == idx["config"][file], "Input mismatch: " + file)
    entries = idx["entries"]
    chunks = idx["chunks"]
    require(len(entries) == idx["count"] and chunks.keys() == idx["origins"].keys(), "Invalid coverage")
    seen = set()
    for tag, chunk in chunks.items():
        require(re.fullmatch(r"(proof|local)-[0-9]+-[0-9]+", tag), "Invalid chunk tag")
        for name in chunk["modules"]:
            require(name not in seen and entries[name]["tag"] == tag, "Conflicting membership")
            seen.add(name)
        origin = idx["origins"][tag]
        require(origin["sha256"] == chunk["sha256"] and SHA.fullmatch(chunk["sha256"]), "Bad chunk digest")
        allowed = {"stacks-4.37.0-base", "stacks-4.37.0-arm64-52540", TAG}
        if tag.startswith("proof-"):
            allowed.add(tag)
        require(origin["release"] in allowed, "Unrecognized origin")
        require(0 < len(origin["assets"]) == len(origin["sizes"]) == len(origin["digests"]), "Bad parts")
        for n, size, h in zip(origin["assets"], origin["sizes"], origin["digests"], strict=True):
            require(re.fullmatch(r"[\w-]+\.tar\.zst(?:\.part[0-9]+)?", n) and
                    0 < size <= 512 * 1024**2 and SHA.fullmatch(h), "Unsafe asset")
        require(sum(origin["sizes"]) == chunk["bytes"] <= 512 * 1024**2, "Bad archive length")
    require(len(seen) == len(entries), "Incomplete index")
    if plan_data is not None and not modules:
        return []
    roots = modules or list(entries)
    archive._paths(roots)
    require(set(roots) <= seen, "Requested module not in this checkpoint")
    actual = plan.make_plan(roots, base=root) if plan_data is None else plan_data
    chosen = set(actual["order"]) if plan_data is None else set(roots)
    for name in chosen:
        require(set(actual["deps"][name]) <= chosen, "Missing dependency: " + name)
        h = actual["hashes"][name]
        require(name in entries and entries[name]["hash"] == h, "Source or dependency mismatch: " + name)
    return [n for n in actual["order"] if n in chosen]


def restore(idx, names, args, tmp):
    selected = {}
    for n in names:
        selected.setdefault(idx["entries"][n]["tag"], set()).add(n)
    for i, (tag, subset) in enumerate(selected.items(), 1):
        o = idx["origins"][tag]
        with tempfile.TemporaryDirectory(dir=tmp) as fold:
            folder = Path(fold)
            path = folder / "archive.zst"
            with path.open("xb") as out:
                for n, size, h in zip(o["assets"], o["sizes"], o["digests"], strict=True):
                    if args.assets:
                        part = args.assets.resolve() / o["release"] / n
                        require(part.resolve() == part, "Symlink in local cache")
                    else:
                        part = folder / n
                        get(RELEASES + o["release"] + "/" + n, part, size)
                    require(part.stat().st_size == size and digest(part) == h, "Asset mismatch: " + n)
                    with part.open("rb") as src:
                        shutil.copyfileobj(src, out, 1024 * 1024)
                out.flush()
            require(digest(path) == o["sha256"], "Archive SHA-256 mismatch: " + tag)
            if not args.verify_only:
                archive.restore(idx["chunks"][tag]["modules"], path, subset)
            print(f"{i}/{len(selected)}  {tag}  {len(subset)} modules", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root", type=Path, default=HERE.parent)
    cli.add_argument("--build-dir", type=Path, help="Defaults to ROOT/.lake/build")
    cli.add_argument("--index", type=Path, help="Local index, requires --sha256")
    cli.add_argument("--sha256")
    cli.add_argument("--count", type=int, help="Earlier cumulative checkpoint size")
    cli.add_argument("--tag", choices=["stacks-4.37.0-base", "stacks-4.37.0-arm64-52540", TAG], default=TAG)
    cli.add_argument("--assets", type=Path, help="Use local files under ASSETS/RELEASE/NAME")
    cli.add_argument("--verify-only", action="store_true", help="Check source and download hashes without installing")
    cli.add_argument("--check-sources", action="store_true", help="Check the index and sources only")
    cli.add_argument("modules", nargs="*", help="Named Stacks modules and their dependencies, or all cached modules")
    args = cli.parse_args()
    root = args.root.resolve()
    archive.BUILD = args.build_dir.absolute() if args.build_dir else root / ".lake/build"
    with tempfile.TemporaryDirectory() as folder:
        idx = restrict(index_for(args, Path(folder)), args.count)
        names = validate(idx, root, args.modules)
        print("Matched", len(names), "modules from", idx["source_commit"], flush=True)
        if not args.check_sources:
            restore(idx, names, args, Path(folder))


if __name__ == "__main__":
    main()
