# Restoring Stacks proof artifacts

Run the commands below in this repository, at a revision containing
`cache-release/restore.py`. The release tags identify the source revision used
for the cache. Use this branch's reader for older tags.

| Release tag | Verified coverage at migration | Platform |
| --- | ---: | --- |
| [stacks-4.37.0-base](https://github.com/n-yamaguchi-0729/Stacks/releases/tag/stacks-4.37.0-base) | 36,577 | Linux x86_64 |
| [stacks-4.37.0-arm64-52540](https://github.com/n-yamaguchi-0729/Stacks/releases/tag/stacks-4.37.0-arm64-52540) | 52,540 | Linux ARM64 |
| [stacks-4.37.0-arm64](https://github.com/n-yamaguchi-0729/Stacks/releases/tag/stacks-4.37.0-arm64) | 52,541 | Linux ARM64, cumulative |

The newest `index-N.json` on the selected release gives the current count.
Each index lists every covered module, its source and dependency hash, and the
archive and SHA-256 digest needed to restore it. An index can refer to earlier
releases. The reader follows these references. The ARM64 series reuses baseline
artifacts that passed verification on ARM64. It normalizes local paths in trace
metadata for distribution. It preserves compiled outputs and their hashes.

## Select modules

Use Linux, the repository's pinned toolchain, Python 3.11 or later and `zstd`.
Run `lake exe cache get Mathlib` once to fetch the matching Mathlib artifacts.
Supply one or more full module names. With no names the reader selects the entire
published index, which can require substantial disk space. It never starts a build.
The examples below use the ARM64 release.

```sh
# Check the two additional trace modules and their dependencies.
python3 -B cache-release/restore.py --check-sources   StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GaloisModuleHigherDirectImageStalk
# Restore the original 36 entry points and both trace modules.
python3 -B cache-release/restore.py $(cat cache-release/hard-lefschetz.txt)
```

`--check-sources` checks the toolchain file, Lake inputs, module contents and
transitive imports before any archive transfer. `--verify-only` also downloads
and checks the selected archives without installing them. By default the reader
installs under `.lake/build`. Pass `--build-dir PATH` to choose an isolated build
directory. Identical files are reused and conflicting files cause an error.
Use the matching Lake environment for any subsequent `--rehash --no-build` check.

## Reproduce a checkpoint

To use an earlier cumulative snapshot, pass `--count N` with a number listed in
`checkpoints` in the selected index. For a pinned offline restore, download the
index, verify its digest against the release and mirror the required archives
under `mirror/RELEASE_TAG/ASSET_NAME` using the index's `origins` table.

```sh
python3 -B cache-release/restore.py --index index-52541.json --sha256 "$INDEX_SHA256"   --assets mirror --count 52540 StacksFrontier.AlgebraicGeometry.Morphisms.Radicial
```

The reader checks each archive and limits restoration to files declared by
the index. A missing source, dependency or digest mismatch stops the restore.
