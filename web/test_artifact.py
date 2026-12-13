"""Test artifact verification against the actual pinned build and mutations."""
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

from artifact import FILES, MANIFEST, compare, digest, verify

TRUSTED = Path(sys.argv.pop(1)).resolve()
SOURCE = verify(TRUSTED)["source_revision"]


class ArtifactTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.copy = Path(self.tmp.name) / "site"
        shutil.copytree(TRUSTED, self.copy)

    def rejected(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            compare(TRUSTED, self.copy, SOURCE)

    def manifest(self, mutate):
        path = self.copy / MANIFEST
        data = json.loads(path.read_text())
        mutate(data)
        path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")

    def test_exact_copy(self):
        compare(TRUSTED, self.copy, SOURCE)
        self.assertEqual(set(verify(self.copy)["sha256"]), FILES)

    def test_unexpected_file_or_directory(self):
        (self.copy / "user.txt").write_text("keep me")
        self.rejected("allowlist mismatch")
        (self.copy / "user.txt").unlink()
        (self.copy / "subdir").mkdir()
        self.rejected("allowlist mismatch")

    def test_missing_and_symlink(self):
        path = self.copy / "proof.wasm"
        path.unlink()
        self.rejected("allowlist mismatch")
        path.symlink_to(TRUSTED / path.name)
        self.rejected("non-regular artifact")

    def test_modified_wasm(self):
        path = self.copy / "proof.wasm"
        with path.open("ab") as handle:
            handle.write(b"mutation")
        self.rejected("SHA-256 mismatch: proof.wasm")
        self.manifest(lambda data: data["sha256"].update({path.name: digest(path)}))
        self.rejected("differs from trusted build")

    def test_notice_cannot_be_rehashed_away(self):
        path = self.copy / "notices.txt"
        path.write_text("wrong notice")
        self.manifest(lambda data: data["sha256"].update({path.name: digest(path)}))
        self.rejected("pinned PEG notice mismatch")

    def test_wrong_revision(self):
        self.manifest(lambda data: data.update(source_revision="0" * 40))
        self.rejected("revision mismatch")

    def test_forged_metadata(self):
        self.manifest(lambda data: data["tools"].update(node="different version"))
        self.rejected("differs from trusted build: manifest.json")


if __name__ == "__main__":
    unittest.main()
