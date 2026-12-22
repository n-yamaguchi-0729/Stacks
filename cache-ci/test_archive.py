import io
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest

from archive import BUILD, pack, restore


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(tmp.name)
        self.asset = Path.cwd() / "proof.tar.zst"
        self.modules = ["StacksCore.Foo"]
        self.olean = "lib/lean/StacksCore/Foo.olean"
        self.trace = "lib/lean/StacksCore/Foo.trace"
        self.required = [self.olean, self.trace]

    def write(self, rel, data=b"expected"):
        path = BUILD / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)

    def raw(self, names):
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w") as tar:
            for name in names:
                tar.addfile(tarfile.TarInfo(name) if isinstance(name, str) else name)
        return buf.getvalue()

    def compress(self, data):
        self.asset.write_bytes(subprocess.check_output(["zstd", "-qc"], input=data))

    def test_roundtrip(self):
        included = self.required + [self.olean + ".private.hash", "ir/StacksCore/Foo.c",
                                    "lib/lean/StacksCore/Foo.ir.trace"]
        for name in included + ["ir/StacksCore/Foo.c.o", "ir/StacksCore/Foo.setup.json",
                                 "lib/lean/StacksCore/FooBar.olean", "lib/lean/Mathlib.olean"]:
            self.write(name)
        pack(self.modules, self.asset)
        first = self.asset.read_bytes()
        pack(self.modules, self.asset)
        self.assertEqual(first, self.asset.read_bytes())
        BUILD.rename("original")
        restore(self.modules, self.asset)
        restore(self.modules, self.asset)
        self.assertEqual({str(p.relative_to(BUILD)): p.read_bytes() for p in BUILD.rglob("*") if p.is_file()},
                         {name: b"expected" for name in included})

    def test_bad_archive(self):
        for linktype in (tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.DIRTYPE, tarfile.FIFOTYPE):
            link = tarfile.TarInfo(self.trace)
            link.type = linktype
            link.linkname = "foo"
            self.compress(self.raw([self.olean, link]))
            with self.assertRaises(ValueError):
                restore(self.modules, self.asset)
        for names in ([self.trace], [self.olean], self.required + [self.trace],
                      self.required + ["/a"], self.required + ["../x"], self.required + ["ir/evil"]):
            self.compress(self.raw(names))
            with self.assertRaises(ValueError):
                restore(self.modules, self.asset)
        self.compress(self.raw(self.required) + self.raw(["evil"]))
        with self.assertRaises(ValueError):
            restore(self.modules, self.asset)
        self.assertFalse((BUILD / self.olean).exists())

    def test_conflict(self):
        self.write(self.trace)
        with self.assertRaises(FileNotFoundError):
            pack(self.modules, self.asset)
        self.compress(self.raw(self.required))
        with self.assertRaises(FileExistsError):
            restore(self.modules, self.asset)
        self.assertFalse((BUILD / self.olean).exists())
        self.assertEqual((BUILD / self.trace).read_bytes(), b"expected")

    def test_subset(self):
        modules = [*self.modules, "StacksCore.Other"]
        others = ["lib/lean/StacksCore/Other.olean", "lib/lean/StacksCore/Other.trace"]
        self.compress(self.raw(self.required + others[:1]))
        with self.assertRaises(ValueError):
            restore(modules, self.asset, set(self.modules))
        self.assertFalse((BUILD / self.olean).exists())
        self.compress(self.raw(others + self.required))
        with self.assertRaises(ValueError):
            restore(modules, self.asset, {"StacksCore.Missing"})
        restore(modules, self.asset, set())
        self.assertFalse((BUILD / self.olean).exists())
        self.write(others[0])
        restore(modules, self.asset, set(self.modules))
        self.assertTrue((BUILD / self.olean).exists())
        self.assertEqual((BUILD / others[0]).read_bytes(), b"expected")
        self.assertFalse((BUILD / others[1]).exists())

    def test_invalid_names_and_symlinks(self):
        for modules in (["../x"], ["StacksCore..foo"], ["Mathlib"], [], ["StacksCore.X/Y"]):
            with self.assertRaises(ValueError):
                pack(modules, self.asset)
        BUILD.mkdir(parents=True)
        (BUILD / "lib").symlink_to(Path.cwd(), target_is_directory=True)
        self.compress(self.raw(self.required))
        with self.assertRaises(ValueError):
            restore(self.modules, self.asset)
        self.assertFalse(Path("lean").exists())


if __name__ == "__main__":
    unittest.main()
