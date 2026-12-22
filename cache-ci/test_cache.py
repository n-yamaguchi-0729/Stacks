import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import cache


class PipelineTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(tmp.name)
        self.root = Path.cwd()
        for name in ("lean-toolchain", "lakefile.toml"):
            Path(name).write_text(name)
        Path("lake-manifest.json").write_text('{"packages":[{"name":"mathlib","rev":"abc"}]}')
        Path("targets.txt").write_text("Stacks.A\nStacks.B\nStacks.C\n")
        Path("Stacks").mkdir()
        for n in "ABC":
            Path(f"Stacks/{n}.lean").write_text("module\n" + ("import Stacks.A\n" if n == "C" else ""))
        for m in (patch.object(cache, "HERE", self.root), patch.object(cache, "output", return_value="abc"),
                  patch.dict(os.environ, GITHUB_OUTPUT=str(self.root / "log"))):
            m.start()
            self.addCleanup(m.stop)

    def test_incremental(self):
        with patch.object(cache, "previous", return_value={}):
            cache.prepare(Path("one"), "proof-1-1", 1)
        old = json.loads(Path("one/index.json").read_text())
        self.assertEqual(set(old["entries"]), {"Stacks.A", "Stacks.B"})
        with patch.object(cache, "previous", return_value=old):
            cache.prepare(Path("two"), "proof-2-1", 1)
        new = json.loads(Path("two/index.json").read_text())
        self.assertEqual(new["chunks"]["proof-2-1"]["modules"], ["Stacks.C"])
        self.assertEqual(new["entries"]["Stacks.A"]["tag"], "proof-1-1")
        with patch.object(cache, "previous", return_value=new):
            cache.prepare(Path("three"), "proof-3-1", 1)
        self.assertFalse(Path("three").exists())
        Path("Stacks/A.lean").write_text("module\n-- changed")
        plan = cache.make_plan(new["roots"])
        self.assertEqual(cache.select(plan, new, 3)[1], ["Stacks.A", "Stacks.C"])
        Path("lean-toolchain").write_text("different")
        self.assertFalse(cache.select(plan, new, 3)[0])

    def test_corruption_stops_before_unpack(self):
        bad = Path("bad")
        bad.write_text("corrupt")
        index = {"entries": {"Stacks.A": {"tag": "proof-1-1"}},
                 "chunks": {"proof-1-1": {"sha256": "bad"}}}
        with patch.object(cache, "download", return_value=bad), self.assertRaises(ValueError):
            cache.fetch(index, ["Stacks.A"])
