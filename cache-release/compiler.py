#!/usr/bin/python3
"""Per-module permission and deadline for the disposable ARM64 runner."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

real = str(Path(__file__).resolve().with_name("lean.stacks-original"))
args = sys.argv[1:]
if "-o" not in args:
    os.execv(real, [real, *args])
state = Path(os.environ["STACKS_STATE"])
sources = [str(Path(a).resolve()) for a in args if a.endswith(".lean")]
allowed = json.loads((state / "allowed.json").read_bytes())
if len(sources) != 1 or sources[0] not in allowed:
    (state / "denied").write_text(str(sources))
    print("Refusing non-selected source", sources, file=sys.stderr)
    sys.exit(80)
name = allowed[sources[0]]
key = hashlib.sha256(name.encode()).hexdigest()
with (state / "attempts" / key).open("x") as f:
    print(name, file=f)
try:
    status = subprocess.run([real, "-j1", *args], timeout=3600).returncode
except subprocess.TimeoutExpired:
    status = 124
    print("One-hour limit:", name, file=sys.stderr)
if status:
    (state / ("failed-" + key)).write_text(name)
sys.exit(status)
