"""Pack and restore Stacks proof artifacts. Verify archive SHA-256 before restore."""

from hashlib import sha256
import os
from pathlib import Path
import shutil
import stat
from subprocess import PIPE, Popen
import tarfile
from tempfile import TemporaryDirectory

BUILD = Path(".lake/build")
BUFFER = 1024 * 1024


def _paths(modules):
    if not modules or len(set(modules)) != len(modules):
        raise ValueError("expected distinct Stacks modules")
    allowed, required = set(), set()
    for name in modules:
        parts = name.split(".")
        if parts[0] not in {"StacksCore", "StacksFrontier", "Stacks"} or any(
            not p or not p.isprintable() or any(c in p for c in "/\\:") for p in parts
        ):
            raise ValueError(f"invalid Stacks module {name!r}")
        stem = "/".join(parts)
        lib = f"lib/lean/{stem}."
        required.update([lib + "olean", lib + "trace"])
        allowed.update([lib + "trace", lib + "ir.trace"])
        for suffix in ("olean", "olean.server", "olean.private", "ilean", "ir", "ir.sig"):
            allowed.update([lib + suffix, lib + suffix + ".hash"])
        for suffix in ("c", "bc"):
            allowed.update([f"ir/{stem}.{suffix}", f"ir/{stem}.{suffix}.hash"])
    return allowed, required


def _safe_dir(path):
    if path.resolve() != path.absolute():
        raise ValueError(f"symlink in build path {path}")


def _existing(path):
    try:
        info = path.lstat()
    except FileNotFoundError:
        return None
    if not stat.S_ISREG(info.st_mode):
        raise ValueError(f"unexpected file type: {path}")
    return info


def pack(modules: list[str], dest: Path) -> None:
    """Write one reproducible tar.zst, with no absolute paths or native objects."""
    allowed, required = _paths(modules)
    _safe_dir(BUILD)
    with TemporaryDirectory(dir=dest.parent) as tmp:
        output = Path(tmp) / "compressed"
        with output.open("xb") as out, Popen(["zstd", "-q", "-T2", "-c"], stdin=PIPE, stdout=out) as proc:
            with proc.stdin, tarfile.open(fileobj=proc.stdin, mode="w|", bufsize=BUFFER) as tar:
                for relative in sorted(allowed):
                    path = BUILD / relative
                    _safe_dir(path.parent)
                    info = _existing(path)
                    if info is None:
                        if relative in required:
                            raise FileNotFoundError(path)
                        continue
                    header = tarfile.TarInfo(relative)
                    header.size = info.st_size
                    with path.open("rb") as f:
                        tar.addfile(header, f)
            if proc.wait():
                raise ValueError("compression failed")
        output.replace(dest)


def _digest(path):
    h = sha256()
    with path.open("rb") as f:
        for data in iter(lambda: f.read(BUFFER), b""):
            h.update(data)
    return h.digest()


def restore(modules: list[str], src: Path, subset: set[str] | None = None) -> None:
    """Validate the entire archive, installing only requested modules without overwriting."""
    allowed, required = _paths(modules)
    if subset is not None and not set(subset).issubset(modules):
        raise ValueError("requested module outside archive")
    selected = allowed.copy() if subset is None else (_paths(subset)[0] if subset else set())
    _safe_dir(BUILD)
    BUILD.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=BUILD) as tmp:
        staged = {}
        with src.open("rb") as raw, Popen(["zstd", "-dq", "-c"], stdin=raw, stdout=PIPE) as proc:
            with proc.stdout, tarfile.open(fileobj=proc.stdout, mode="r|", bufsize=BUFFER) as tar:
                for item in tar:
                    if (item.name not in allowed or item.type != tarfile.REGTYPE
                            or item.issparse() or item.size < 0):
                        raise ValueError(f"unapproved or duplicate entry {item.name!r}")
                    allowed.remove(item.name)
                    required.discard(item.name)
                    if item.name not in selected:
                        continue
                    # No tar-provided path is opened until membership is checked.
                    candidate = Path(tmp) / str(len(staged))
                    with tar.extractfile(item) as inp, candidate.open("xb") as out:
                        shutil.copyfileobj(inp, out, BUFFER)
                    if candidate.stat().st_size != item.size:
                        raise ValueError("truncated artifact")
                    target = BUILD / item.name
                    _safe_dir(target.parent)
                    if _existing(target) is not None:
                        if _digest(target) != _digest(candidate):
                            raise FileExistsError(f"conflicting build artifact {target}")
                        candidate.unlink()
                    else:
                        staged[target] = candidate
                # The tar reader stops at the first zero block. Require a second
                # and discard only zero padding, never a concatenated archive.
                if tar.fileobj.read(512) != bytes(512):
                    raise ValueError("invalid archive terminator")
                for block in iter(lambda: tar.fileobj.read(BUFFER), b""):
                    if block.strip(b"\0"):
                        raise ValueError("unexpected trailing data")
            if proc.wait():
                raise ValueError("decompression failed")
        if required:
            raise ValueError(f"missing build artifact {min(required)}")
        for target, candidate in staged.items():
            target.parent.mkdir(parents=True, exist_ok=True)
            _safe_dir(target.parent)
            os.link(candidate, target)
