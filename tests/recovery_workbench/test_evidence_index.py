"""Offline reader contract fixtures, never recovered-original acceptance tests."""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

FILE = Path(__file__).resolve().parents[2] / "tools/recovery_workbench/evidence_index.py"
SPEC = importlib.util.spec_from_file_location("workbench_evidence_index_tests", FILE)
index = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = index
SPEC.loader.exec_module(index)
IDENT = "Fixture:0x06000001"
SOURCE = "a" * 40
NATIVE = "b" * 64


class EvidenceIndexTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.before = self.make_batch("before", "historical body refused")
        self.after = self.make_batch("after", "previously complete body refused")

    def tearDown(self):
        self.temp.cleanup()

    def make_batch(self, name, error):
        batch = self.root / name
        audit = batch / "audits" / "run"
        method = audit / "Fixture-06000001"
        method.mkdir(parents=True)
        hir = b"fixture-only undefined body\n"
        (method / "primary.hir.txt").write_bytes(hir)
        context = {"original_id": IDENT, "selected_native_address": "0x1000",
                   "kind": "original_direct_definition", "owner_generic_arity": 0,
                   "method_generic_arity": 0, "fixture_signature": "Fixture.M()"}
        target = {"original_id": IDENT, "native_sha256": NATIVE, "original_method_index": 1,
                  "selected_native_address": "0x1000", "selected_native_end": "0x1004",
                  "owner_generic_arity": 0, "method_generic_arity": 0,
                  "original_context": context, "context_sha256": self.context_hash(context)}
        row = {"original_id": IDENT, "execution_source_head": SOURCE,
               "recover_attempts": 1, "status": "recovery_diagnostics_refused",
               "native_sha256": NATIVE, "original_method_index": 1,
               "requested_body_address": "0x1000", "native_end": "0x1004",
               "hir_sha256": hashlib.sha256(hir).hexdigest(),
               "problems": ["native operation left in the code (undefined)"]}
        self.write(batch / "execution-request.json", {
            "execution_source_head": SOURCE, "production_source_head": SOURCE,
            "target_count": 1, "exact_original_ids": [IDENT], "targets": [target],
            "native": {"path": "fixture.so", "sha256": NATIVE, "bytes": 4},
            "metadata": {"path": "fixture.dat", "sha256": "c" * 64, "bytes": 4}})
        self.write(audit / "observations.json", {"source": SOURCE, "production": SOURCE,
                   "expected_original_methods": 1, "rows": [row]})
        self.write(audit / "independent-readback.json", {"source": SOURCE, "production_source": SOURCE,
                   "methods": [{"original_id": IDENT, "primary_status": row["status"],
                                "emission_status": "not_emitted", "candidate_ready_for_semantic_review": False}],
                   "declaration_or_body_readback_errors": [{"original_id": IDENT, "error": error}]})
        return batch

    @staticmethod
    def context_hash(context):
        return hashlib.sha256(json.dumps(context, sort_keys=True, ensure_ascii=False,
                                        separators=(",", ":")).encode()).hexdigest()

    @staticmethod
    def write(path, value):
        path.write_text(json.dumps(value))

    def mutate(self, name, change):
        path = self.after / "audits/run" / name
        value = json.loads(path.read_text())
        change(value)
        self.write(path, value)

    def test_contract_wording_change_is_not_a_new_body_regression(self):
        report = index.build_index(self.before, self.after)
        method = report["methods"][0]
        self.assertEqual("unchanged", method["pipeline_delta"])
        self.assertEqual("changed", method["readback_delta"])
        self.assertEqual(1, report["summary"]["mandatory_failure_methods_with_unchanged_pipeline"])
        self.assertEqual(0, report["contract"]["accepted_method_credit"])

    def test_changed_context_with_identical_native_and_hir_is_not_unchanged(self):
        path = self.after / "execution-request.json"
        request = json.loads(path.read_text())
        target = request["targets"][0]
        target["original_context"]["fixture_signature"] = "Fixture.M<int>()"
        target["original_context"]["method_generic_arity"] = 1
        target["method_generic_arity"] = 1
        target["context_sha256"] = self.context_hash(target["original_context"])
        self.write(path, request)
        report = index.build_index(self.before, self.after)
        method = report["methods"][0]
        self.assertFalse(method["native_identity_equal"])
        self.assertEqual("native_input_changed", method["pipeline_delta"])
        self.assertNotEqual(method["before"]["context_sha256"], method["after"]["context_sha256"])

    def test_forged_original_context_is_rejected(self):
        path = self.after / "execution-request.json"
        request = json.loads(path.read_text())
        request["targets"][0]["original_context"]["fixture_signature"] = "tampered"
        self.write(path, request)
        with self.assertRaisesRegex(index.EvidenceError, "original context hash mismatch"):
            index.build_index(self.before, self.after)

    def test_duplicate_original_is_rejected(self):
        self.mutate("observations.json", lambda d: d["rows"].append(d["rows"][0]))
        with self.assertRaisesRegex(index.EvidenceError, "duplicate original_id"):
            index.build_index(self.before, self.after)

    def test_missing_readback_identity_is_rejected(self):
        self.mutate("independent-readback.json", lambda d: d.update(methods=[]))
        with self.assertRaisesRegex(index.EvidenceError, "identity scopes differ"):
            index.build_index(self.before, self.after)

    def test_forged_source_is_rejected(self):
        self.mutate("observations.json", lambda d: d.update(source="d" * 40))
        with self.assertRaisesRegex(index.EvidenceError, "source mismatch"):
            index.build_index(self.before, self.after)

    def test_saved_hir_tampering_is_rejected(self):
        path = self.after / "audits/run/Fixture-06000001/primary.hir.txt"
        path.write_text("silently changed")
        with self.assertRaisesRegex(index.EvidenceError, "HIR hash mismatch"):
            index.build_index(self.before, self.after)

    def test_missing_hir_is_rejected(self):
        (self.after / "audits/run/Fixture-06000001/primary.hir.txt").unlink()
        with self.assertRaisesRegex(index.EvidenceError, "HIR unavailable"):
            index.build_index(self.before, self.after)

    def test_native_pin_mismatch_is_rejected(self):
        self.mutate("observations.json", lambda d: d["rows"][0].update(native_sha256="d" * 64))
        with self.assertRaisesRegex(index.EvidenceError, "native pin mismatch"):
            index.build_index(self.before, self.after)

    def test_unscoped_failure_is_not_dropped(self):
        self.mutate("independent-readback.json", lambda d: d["declaration_or_body_readback_errors"].append({"error": "unscoped failure"}))
        with self.assertRaisesRegex(index.EvidenceError, "unscoped"):
            index.build_index(self.before, self.after)

    def test_duplicate_json_keys_are_rejected(self):
        path = self.after / "execution-request.json"
        path.write_text('{"targets":[],"targets":[]}')
        with self.assertRaisesRegex(index.EvidenceError, "duplicate JSON key"):
            index.build_index(self.before, self.after)

    def test_repeated_helper_diagnostics_count_one_method(self):
        self.mutate("observations.json", lambda d: d["rows"][0].update(problems=[
            "call to unidentified native function 0x1F2D8CC",
            "native operation left in the code (native_0x1F2D8CC)",
            "call to unidentified native function 0x1F2D8CC"]))
        report = index.build_index(self.before, self.after)
        families = {x["family"]: x for x in report["families"]}
        self.assertEqual(1, families["native_helper:0x1F2D8CC"]["method_count"])


if __name__ == "__main__":
    unittest.main()
