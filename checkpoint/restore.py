"""Restore the verified Stacks checkpoint from the root of this checkout."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TOOLS = Path("cache-ci").resolve()
sys.path.insert(0, str(TOOLS))
import cache

REPO = "n-yamaguchi-0729/Stacks"
SOURCE = "d759079eeb1f37f8ae49e7c725b6b6838ac64a9e"
TOTAL = 64216


def full_plan():
    # Preserve every previously published chunk by keeping the original roots first.
    plan = cache.make_plan((TOOLS / "targets.txt").read_text().split() + ["Stacks"])
    if len(plan["order"]) != TOTAL or plan["order"][-2:] != ["StacksFrontier", "Stacks"]:
        raise ValueError("Unexpected Stacks dependency graph")
    return plan


def validate(index, progress, plan):
    entries, chunks = index["entries"], index["chunks"]
    done, total = len(entries), len(plan["order"])
    if index["source"] != SOURCE or index["config"] != cache.config():
        raise ValueError("Wrong source, platform, or Lake configuration")
    if index["roots"] != plan["roots"] or index["total"] != total:
        raise ValueError("Target list or dependency graph changed")
    if progress["done"] != done or progress["total"] != total or not 0 < done <= total:
        raise ValueError("Progress and index disagree")
    if progress["complete"] and done != total:
        raise ValueError("Incomplete checkpoint marked complete")
    # Existing checkpoints retain their exact order. Subsequent batches may
    # prioritize a dependency-closed subset, preserving the full graph order
    # within each batch. Reconstruct that order from the numeric ranges.
    prefix = min(18205, done)
    order = plan["order"][:prefix]
    rank = {name: i for i, name in enumerate(plan["order"])}
    later = []
    for tag, chunk in chunks.items():
        match = re.fullmatch(r"local-([0-9]+)-([0-9]+)", tag)
        if match and int(match[1]) > prefix:
            later.append((int(match[1]), tag))
    for first, tag in sorted(later):
        if first != len(order) + 1:
            raise ValueError(f"Gap or overlap at {tag}")
        order.extend(sorted(chunks[tag]["modules"], key=rank.__getitem__))
    if len(order) != done or set(order) != set(entries):
        raise ValueError("Wrong module set or duplicate entry")
    seen = set()
    for name in order:
        if name not in entries or entries[name]["hash"] != plan["hashes"][name]:
            raise ValueError(f"Missing or changed module: {name}")
        if not seen.issuperset(plan["deps"][name]):
            raise ValueError(f"Missing or out-of-order dependency: {name}")
        seen.add(name)
    tags = list(dict.fromkeys(entries[n]["tag"] for n in order))
    if set(tags) != set(chunks) or tags[-1] != index["tag"]:
        raise ValueError("Inconsistent chunk list")
    start = 0
    for tag in tags:
        if not re.fullmatch(r"(proof|local)-[0-9]+-[0-9]+", tag):
            raise ValueError(f"Invalid chunk tag: {tag}")
        chunk = chunks[tag]
        stop = start + len(chunk["modules"])
        if not re.fullmatch(r"[a-f0-9]{64}", chunk["sha256"]):
            raise ValueError(f"Invalid SHA-256 for {tag}")
        if tag.startswith("local-") and tag != f"local-{start + 1}-{stop}":
            raise ValueError(f"Invalid range for {tag}")
        if chunk["modules"] != order[start:stop] or any(
            entries[n]["tag"] != tag for n in chunk["modules"]
        ):
            raise ValueError(f"Module list disagrees with index for {tag}")
        start = stop
    if start != done:
        raise ValueError("Missing modules in chunk list")
    return order


def select(order, deps, roots):
    if not roots:
        return order
    missing = set(roots).difference(order)
    if missing:
        raise ValueError("Unavailable in this checkpoint: " + ", ".join(sorted(missing)))
    needed = set(roots)
    for name in reversed(order):
        if name in needed:
            needed.update(deps[name])
    return [name for name in order if name in needed]


def install(tag, chunk, subset):
    print(f"Restoring {len(subset)} modules from {tag}", flush=True)

    def unpack(path):
        if cache.checksum(path) != chunk["sha256"]:
            raise ValueError(f"SHA-256 mismatch for {tag}")
        cache.restore(chunk["modules"], path, subset)

    if tag.startswith("local-"):
        path = HERE / "chunks" / f"{tag}.tar.zst"
        if path.resolve() != path or not path.is_file():
            raise ValueError(f"Expected a regular archive in the checkout: {path}")
        unpack(path)
    else:
        with TemporaryDirectory() as tmp:
            subprocess.run(
                ["gh", "release", "download", tag, "-R", REPO, "-p", cache.ARCHIVE, "-D", tmp],
                check=True,
            )
            unpack(Path(tmp) / cache.ARCHIVE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true",
                        help="validate the local manifest and sources offline, without restoring")
    parser.add_argument("roots", nargs="*", help="module names (default: all checkpoint entries)")
    args = parser.parse_args()
    os.environ["LAKE_ARTIFACT_CACHE"] = "false"
    index = json.loads((HERE / "index.json").read_text())
    progress = json.loads((HERE / "progress.json").read_text())
    plan = full_plan()
    order = validate(index, progress, plan)
    names = select(order, plan["deps"], args.roots)
    print(f"{len(order)}/{index['total']} modules available, {len(names)} selected", flush=True)
    if args.check_only:
        return
    groups = {}
    for name in names:
        groups.setdefault(index["entries"][name]["tag"], set()).add(name)
    for tag, subset in groups.items():
        install(tag, index["chunks"][tag], subset)
    for i in range(0, len(names), 1024):
        cache.check(names[i:i + 1024])
    print(f"Lake verified {len(names)} modules without compiling.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Checkpoint restore failed: {error}")
