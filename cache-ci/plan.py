"""Compute a deterministic, dependency-first plan for a Stacks checkout."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

LOCAL = {"Stacks", "StacksCore", "StacksFrontier"}
WORD = re.compile(r"(?:«[^»]*»|[^\s/«»\-])+")
COMMENT = re.compile(r"/-|-/")


def tokens(text):
    """Lex lazily. The header ends before declarations, strings or tactics."""
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i + 2)
            if i == -1:
                return
        elif text.startswith("/-", i):
            depth = 1
            for marker in COMMENT.finditer(text, i + 2):
                depth += 1 if marker[0] == "/-" else -1
                if not depth:
                    i = marker.end()
                    break
            else:
                raise ValueError("unterminated block comment in header")
        else:
            word = WORD.match(text, i)
            if not word:
                raise ValueError(f"invalid token in header near {text[i:i+32]!r}")
            yield word[0]
            i = word.end()


def module_name(word):
    """Use file names, unescaping quoted segments without allowing path syntax."""
    if word is None:
        raise ValueError("expected module name")
    parts = []
    for part in word.split("."):
        if part.startswith("«") and part.endswith("»"):
            part = part[1:-1]
        if not part or any(c in "/\\«»:\0" or not c.isprintable() for c in part):
            raise ValueError(f"unsupported module name {word!r}")
        parts.append(part)
    return ".".join(parts)


def local(name):
    return name.partition(".")[0] in LOCAL


def imports(source):
    stream = tokens(source.decode("utf-8-sig"))
    word = next(stream, None)
    if word == "module":
        word = next(stream, None)
    if word == "prelude":
        word = next(stream, None)
    while True:
        if word == "public":
            word = next(stream, None)
        if word == "meta":
            word = next(stream, None)
        if word != "import":
            return
        word = next(stream, None)
        if word == "all":
            word = next(stream, None)
        name = module_name(word)
        if local(name):
            yield name
        word = next(stream, None)
        # Also accept a list of adjacent Stacks module names.
        while word and local(word):
            yield module_name(word)
            word = next(stream, None)


def make_plan(roots, base=Path(".")):
    roots = list(dict.fromkeys(map(module_name, roots)))
    if not roots or not all(map(local, roots)):
        raise ValueError("expected one or more Stacks module names")
    base = base.resolve()
    deps, hashes, sources = {}, {}, {}
    # Iterative DFS keeps the requested priority even for very deep chains.
    stack = [(root, False) for root in reversed(roots)]
    while stack:
        name, exiting = stack.pop()
        if name in hashes:
            continue
        if exiting:
            digest = sha256(name.encode() + b"\0" + sources.pop(name))
            for dep in deps[name]:
                digest.update(bytes.fromhex(hashes[dep]))
            hashes[name] = digest.hexdigest()
            continue
        if name in deps:
            raise ValueError(f"import cycle at {name}")
        path = base / (name.replace(".", "/") + ".lean")
        if path.resolve() != path:
            raise ValueError(f"symlink in module path: {name}")
        data = path.read_bytes()
        try:
            deps[name] = list(dict.fromkeys(imports(data)))
        except ValueError as error:
            raise ValueError(f"{name}: {error}") from error
        sources[name] = sha256(data).digest()
        stack.append((name, True))
        stack.extend((dep, False) for dep in reversed(deps[name]))
    # The caller must also key on the toolchain, manifest and Lake configuration.
    return {"roots": roots, "order": list(hashes), "deps": deps, "hashes": hashes}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    plan = make_plan(args.modules)
    args.out.write_text(json.dumps(plan, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Planned {len(plan['order'])} Stacks modules for {len(plan['roots'])} roots")
