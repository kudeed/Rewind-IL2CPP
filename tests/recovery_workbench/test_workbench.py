"""Safety contracts at the offline entry point; no Rewind execution."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/recovery_workbench"))
import workbench as w

class EntrypointTests(unittest.TestCase):
    def test_frozen_batch_is_not_an_output_directory(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            with self.assertRaises(w.EvidenceError):
                w.output_root(root / "before/subdir", root / "before", root / "after")

    def test_symlink_cannot_redirect_output_into_saved_batch(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "before").mkdir()
            (root / "alias").symlink_to(root / "before", target_is_directory=True)
            with self.assertRaises(w.EvidenceError):
                w.output_root(root / "alias/new", root / "before", root / "after")

    def make_report(self, root):
        values = {name: {} for name in w.ARTIFACTS}
        values["index.json"] = {"summary": {"mandatory_error_entries_after": 98}}
        pins = {}
        for name, value in values.items():
            data = w.encode(value)
            (root / name).write_bytes(data)
            pins[name] = {"bytes": len(data), "sha256": w.sha(data)}
        (root / "run.json").write_bytes(w.encode({
            "schema": w.SCHEMA, "files": pins,
            "summary": values["index.json"]["summary"], "contract": w.CONTRACT}))

    def test_report_reader_rejects_forged_summary(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self.make_report(root)
            manifest = json.loads((root / "run.json").read_text())
            manifest["summary"]["mandatory_error_entries_after"] = 0
            (root / "run.json").write_bytes(w.encode(manifest))
            with self.assertRaises(w.EvidenceError):
                w.read_report(root)

    def test_report_reader_rejects_forged_recovery_credit(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self.make_report(root)
            manifest = json.loads((root / "run.json").read_text())
            manifest["contract"]["accepted_method_credit"] = 300
            (root / "run.json").write_bytes(w.encode(manifest))
            with self.assertRaises(w.EvidenceError):
                w.read_report(root)

    def test_report_reader_detects_partial_publish_or_tampering(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self.make_report(root)
            w.read_report(root)
            (root / "index.json").write_text('{"edited":true}\n')
            with self.assertRaises(w.EvidenceError):
                w.read_report(root)

    def test_report_reader_refuses_injected_artifact_path(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self.make_report(root)
            manifest = json.loads((root / "run.json").read_text())
            manifest["files"]["../outside"] = manifest["files"].pop("plan.json")
            (root / "run.json").write_bytes(w.encode(manifest))
            with self.assertRaises(w.EvidenceError):
                w.read_report(root)

    def test_equal_output_is_not_rewritten(self):
        with tempfile.TemporaryDirectory() as td:
            target = Path(td) / "report.json"
            self.assertTrue(w.write_atomic(target, b'{}\n'))
            stamp = target.stat().st_mtime_ns
            self.assertFalse(w.write_atomic(target, b'{}\n'))
            self.assertEqual(stamp, target.stat().st_mtime_ns)

    def test_atomic_writer_refuses_output_symlink(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            target = root / "original"
            target.write_bytes(b"original")
            link = root / "report"
            link.symlink_to(target)
            with self.assertRaises(w.EvidenceError):
                w.write_atomic(link, b"changed")
            self.assertEqual(target.read_bytes(), b"original")

if __name__ == "__main__":
    unittest.main()
