from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from plan import imports, make_plan


class PlanTest(unittest.TestCase):
    def test_header(self):
        text = """
        /- /- example -/ import Stacks.No -/
        module
        prelude
        public meta /- nested /- comment -/ here -/ import
          StacksCore.É
        -- import Stacks.No
        import all StacksFrontier.«end» -- comment
        import Mathlib.X
        import Stacks.A Stacks.B
        def foo := "
        import Stacks.No"
        """
        self.assertEqual(list(imports(text.encode())),
                         ["StacksCore.É", "StacksFrontier.end", "Stacks.A", "Stacks.B"])

    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        (self.base / "Stacks").mkdir()
        self.a = self.base / "Stacks/A.lean"
        self.a.write_text("module\n")
        (self.base / "Stacks/B.lean").write_text("import Stacks.A\nimport Stacks.A\n")
        (self.base / "Stacks/C.lean").write_text("import Mathlib\n")
        (self.base / "Stacks.lean").write_text("import Stacks.C\nimport Stacks.B\n")

    def test_priority_and_hashes(self):
        plan = make_plan(["Stacks.B", "Stacks", "Stacks.B"], self.base)
        self.assertEqual(plan["order"], ["Stacks.A", "Stacks.B", "Stacks.C", "Stacks"])
        self.assertEqual(plan["deps"]["Stacks.B"], ["Stacks.A"])
        self.a.write_text("module\n-- edit")
        changed = make_plan(["Stacks"], self.base)
        self.assertEqual([m for m, h in plan["hashes"].items() if changed["hashes"][m] != h],
                         ["Stacks.A", "Stacks.B", "Stacks"])

    def test_bad_inputs(self):
        for name in ("Stacks..X", "Stacks./X", "Mathlib", "Stacks."):
            with self.assertRaises(ValueError):
                make_plan([name], self.base)
        self.a.write_text("import Stacks.Missing")
        with self.assertRaises(FileNotFoundError):
            make_plan(["Stacks"], self.base)
        self.a.write_text("import Stacks")
        with self.assertRaisesRegex(ValueError, "cycle"):
            make_plan(["Stacks"], self.base)
        self.a.write_text("/- unclosed")
        with self.assertRaisesRegex(ValueError, "comment"):
            make_plan(["Stacks"], self.base)


if __name__ == "__main__":
    unittest.main()
