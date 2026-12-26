# Restore a Stacks proof checkpoint

This branch tracks all 64,216 Lean modules at
[AxiomMath/Stacks d759079eeb1f](https://github.com/AxiomMath/Stacks/tree/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e).
It keeps the original 17,945 modules for the [first 12 targets](../cache-ci/targets.txt)
in dependency order, then adds the remaining dependencies of `Stacks`.
Each checkpoint includes all local dependencies of its indexed modules.
Use the index to check availability, since independent batches may be
prioritized in a different order from the imports in the umbrella file.
[Progress](progress.json) counts the verified modules available in this commit.
The full checkpoint is complete only when `complete` is true and the total
is 64,216, including `StacksFrontier` and `Stacks`.

Use a fresh Linux x86-64 checkout with Python 3.11+, Git, zstd, elan and an
authenticated GitHub CLI. Only restore compiled artifacts from a trusted fork.

```sh
git clone --depth 1 --branch build-cache/d759079eeb1f \
  https://github.com/n-yamaguchi-0729/Stacks.git stacks-checkpoint
cd stacks-checkpoint
python3 -B checkpoint/restore.py --check-only
export LAKE_ARTIFACT_CACHE=false
lake exe cache get Mathlib
python3 -B checkpoint/restore.py
```

Allow tens of GiB for the full build, dependencies and checkout.
The last command restores every indexed module, including on a partial
checkpoint. To restore just a module and its dependencies, replace that command
with e.g. `python3 -B checkpoint/restore.py StacksCore`. You can supply several
module names. Unavailable roots fail before any download.

`--check-only` validates the local index, progress, platform, project files and
module dependency hashes offline. A restore also reads each required batch,
checks its SHA-256, installs selected files into `.lake/build` and runs
`lake --rehash --no-build build` in batches. It refuses to overwrite differing
artifacts. Use a separate checkout if another build is running.

The [index](index.json) references the original `proof-*` releases downloaded
by GitHub CLI and `local-N-M.tar.zst` files in [chunks](chunks/) read directly
from this checkout. With a filtered clone, make sure the required files are
checked out before restoring. To reproduce this snapshot,
record the branch commit with `git rev-parse HEAD`.
