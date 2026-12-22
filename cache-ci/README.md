# Stacks proof cache for Linux x86-64

The fork's [workflow](../.github/workflows/stacks-cache.yml) fetches the tip of
[AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) once per run. Release
tags identify pipeline runs. The **source** is the upstream commit in
`index.json`, not the fork's tag checkout. Only the subset listed in
`entries` and its verified artifacts is available. This is an independent build.

## Use a release

Use a fresh Linux x86-64 checkout with Python 3.11+, zstd, Git, elan and the
authenticated GitHub CLI. Only consume releases from a maintainer you trust.
SHA-256 detects damage and mixed files. It does not authenticate a publisher.

```sh
set -eu
fork=n-yamaguchi-0729/Stacks
git clone --depth=1 --filter=blob:none --sparse "https://github.com/$fork.git" tools-stacks
git -C tools-stacks sparse-checkout set cache-ci
gh release download -R "$fork" --pattern index.json
source_sha=$(python3 -c 'import json;print(json.load(open("index.json"))["source"])')
tag=$(python3 -c 'import json;print(json.load(open("index.json"))["tag"])')
git init stacks-source
cd stacks-source
git remote add origin https://github.com/AxiomMath/Stacks.git
git fetch --depth=1 origin "$source_sha"
git checkout --detach FETCH_HEAD
export LAKE_ARTIFACT_CACHE=false
lake exe cache get Mathlib
python3 ../tools-stacks/cache-ci/cache.py get \
  StacksFrontier.RingTheory.DedekindDomain.TFAE \
  StacksFrontier.RingTheory.Length.FiniteModification --tag "$tag"
```

The client re-plans the requested imports, requires matching source and
dependency hashes, checks the downloaded archives and refuses to replace
different artifacts. It ends with `lake --rehash --no-build build +Module ...`.
If an entry is unavailable, wait for its batch or choose a completed root.
The script installs only Stacks artifacts into the current package's
`.lake/build`. It does not update other projects or install Mathlib.

## Operation

* The first batch for a new build configuration covers the first two roots
  in [targets.txt](targets.txt). The next batch defaults to 256 missing modules in
  dependency order. Successful batches double up to 1,024 when under
  60 minutes and 350 MB, and halve at 150 minutes or 800 MB. Append individual upstream modules to extend coverage.
  The default set intentionally excludes the full Stacks import.
* Pushes to the workflow or cache-ci on main and the Actions **Run workflow**
  button can start the pipeline. Publication automatically queues the next batch via workflow dispatch
  until all selected modules are covered. A four-hour schedule checks for
  updates and resumes interrupted work. A failed run can retry three times,
  quartering its limit and finally trying one module before waiting for the
  schedule. A new configuration always runs the smoke set together. Use a new **Run workflow** rather than rerunning only
  failed jobs, since artifact names include the attempt number. Try a smaller
  batch after time or storage exhaustion. A single module may exceed runner limits.
* A new Ubuntu runner restores the candidate and checks all targets without
  compiling. Only the publish job can write Releases. It executes no upstream
  code. The one-day Actions artifact is temporary. Keep older Releases
  referenced by the index. Each tag holds one compressed batch and the
  cumulative index with its SHA-256 values. The first release reports only
  the smoke-test scope. A completed subset is not a complete library.
* Test scripts with `python3 -B -m unittest discover -s cache-ci -v`.
  Run `python3 cache-ci/plan.py StacksCore --out plan.json` in a checkout
  with the sources to inspect the dependency order.
