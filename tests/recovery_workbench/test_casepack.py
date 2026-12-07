"""Data-contract fixtures for offline case extraction; no CLR/Recover/Model calls."""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

MODULE = Path(__file__).resolve().parents[2] / "tools/recovery_workbench/casepack.py"
SPEC = importlib.util.spec_from_file_location("casepack", MODULE)
casepack = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(casepack)


class SavedFixture:
    oid = "Demo:0x06000001"
    source = "a" * 40

    def __init__(self, root):
        self.root = Path(root)
        self.audit = self.root / "audits/example"
        self.folder = self.audit / "Demo-06000001"
        self.folder.mkdir(parents=True)
        raw = bytes.fromhex("40000094C0035FD6")
        self.row = {
            "original_id": self.oid, "execution_source_head": self.source,
            "original_method_index": 123, "requested_body_address": "0x1000",
            "native_end": "0x1008", "native_sha256": hashlib.sha256(raw).hexdigest(),
            "hir_sha256": hashlib.sha256(b"B0:\n  return;\n").hexdigest(),
            "status": "recovery_diagnostics_refused",
            "unidentified_native_call_observations": [
                {"InstructionAddress": 0x1000, "TargetAddress": 0x1100,
                 "IsTail": False, "NoReturn": False}],
        }
        self.write(self.root / "execution-request.json",
                   {"execution_source_head": self.source, "exact_original_ids": [self.oid]})
        self.write(self.audit / "observations.json",
                   {"source": self.source, "rows": [self.row]})
        self.write(self.audit / "independent-readback.json",
                   {"source": self.source, "methods": [{"original_id": self.oid}]})
        self.write(self.folder / "observation.json", self.row)
        self.native = {
            "original_id": self.oid, "start": "0x1000", "end": "0x1008",
            "native_sha256": self.row["native_sha256"],
            "instructions": [{"pc": "0x1000", "word": "94000040", "op": "Bl",
                              "target": "0x1100"},
                             {"pc": "0x1004", "word": "D65F03C0", "op": "Ret",
                              "target": "0x0"}],
        }
        self.write(self.folder / "native-instructions.json", self.native)
        self.write(self.folder / "metadata-before.json",
                   {"original_id": self.oid,
                    "definition": {"assembly": "Demo", "token": "0x06000001",
                                   "Index": 123, "Name": "Run", "owner": "Example"}})
        self.write(self.folder / "original-eh.json",
                   {"original_id": self.oid, "address": "0x1000", "call_sites": []})
        (self.folder / "primary.hir.txt").write_bytes(b"B0:\n  return;\n")
        inputs = {}
        for name, path in (("execution_request", self.root / "execution-request.json"),
                           ("observations", self.audit / "observations.json"),
                           ("readback", self.audit / "independent-readback.json")):
            pin = casepack.pin(self.root, path)
            inputs[name] = {"path": str(path), "bytes": pin["bytes"], "sha256": pin["sha256"]}
        self.index = {
            "schema": casepack.INDEX_SCHEMA,
            "after": {"batch_dir": str(self.root), "audit_dir": str(self.audit),
                      "source": self.source, "inputs": inputs},
            "methods": [{"original_id": self.oid, "after": self.row,
                         "families": ["unknown_native_helper", "undefined"],
                         "readback_errors_after": ["body refused"],
                         "pipeline_delta": "unchanged", "readback_delta": "changed"}],
        }

    @staticmethod
    def write(path, data):
        Path(path).write_text(json.dumps(data, sort_keys=True))

    def pack(self):
        return casepack.build_casepack(self.index, self.root)


class CasepackContractTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.fixture = SavedFixture(self.tmp.name)

    def test_saved_evidence_positive_and_deterministic(self):
        pack = self.fixture.pack()
        self.assertEqual(pack, self.fixture.pack())
        self.assertEqual(pack["case_count"], 1)
        self.assertTrue(pack["selection"]["complete_family_cover"])
        self.assertEqual(pack["execution"]["Recover_calls"], 0)
        self.assertEqual(pack["execution"]["accepted_method_credit"], 0)
        self.assertFalse(pack["execution"]["CLR_executed"])
        call = pack["cases"][0]["unknown_native_calls"]["retained_callsites"][0]
        self.assertEqual(call["target_address"], "0x1100")
        self.assertEqual(casepack.verify_casepack(pack, self.fixture.root)["verified_cases"], 1)

    def test_missing_metadata_is_not_a_valid_fixture(self):
        (self.fixture.folder / "metadata-before.json").unlink()
        with self.assertRaisesRegex(casepack.CasepackError, "missing evidence"):
            self.fixture.pack()

    def test_metadata_identity_substitution_rejected(self):
        path = self.fixture.folder / "metadata-before.json"
        data = casepack.load_json(path)
        data["definition"]["token"] = "0x06000002"
        self.fixture.write(path, data)
        with self.assertRaisesRegex(casepack.CasepackError, "metadata definition mismatch"):
            self.fixture.pack()

    def test_native_byte_change_rejected_even_when_decoded_target_is_unchanged(self):
        native = copy.deepcopy(self.fixture.native)
        native["instructions"][0]["word"] = "94000041"
        self.fixture.write(self.fixture.folder / "native-instructions.json", native)
        with self.assertRaisesRegex(casepack.CasepackError, "bytes hash mismatch"):
            self.fixture.pack()

    def test_forged_decode_disagrees_with_real_branch_bits(self):
        instructions = copy.deepcopy(self.fixture.native["instructions"])
        row = copy.deepcopy(self.fixture.row)
        row["unidentified_native_call_observations"][0]["TargetAddress"] = 0x1200
        instructions[0]["target"] = "0x1200"
        with self.assertRaisesRegex(casepack.CasepackError, "raw branch word"):
            casepack.call_windows(row, instructions, 1, 8)

    def test_gapped_native_instruction_stream_rejected(self):
        native = copy.deepcopy(self.fixture.native)
        native["instructions"][1]["pc"] = "0x1008"
        with self.assertRaisesRegex(casepack.CasepackError, "noncontiguous"):
            casepack.native_bytes(native, self.fixture.row)

    def test_wrong_tail_flag_rejected(self):
        row = copy.deepcopy(self.fixture.row)
        row["unidentified_native_call_observations"][0]["IsTail"] = True
        with self.assertRaisesRegex(casepack.CasepackError, "tail-call flag"):
            casepack.call_windows(row, self.fixture.native["instructions"], 1, 8)

    def test_missing_callsite_rejected(self):
        row = copy.deepcopy(self.fixture.row)
        row["unidentified_native_call_observations"][0]["InstructionAddress"] = 0x2000
        with self.assertRaisesRegex(casepack.CasepackError, "PC absent"):
            casepack.call_windows(row, self.fixture.native["instructions"], 1, 8)

    def test_changed_hir_is_not_accepted_as_current_evidence(self):
        (self.fixture.folder / "primary.hir.txt").write_bytes(b"changed")
        with self.assertRaisesRegex(casepack.CasepackError, "HIR file hash mismatch"):
            self.fixture.pack()

    def test_stale_index_pin_rejected(self):
        path = self.fixture.audit / "observations.json"
        path.write_text(path.read_text() + "\n")
        with self.assertRaisesRegex(casepack.CasepackError, "stale index"):
            self.fixture.pack()

    def test_duplicate_index_id_rejected(self):
        self.fixture.index["methods"].append(copy.deepcopy(self.fixture.index["methods"][0]))
        with self.assertRaisesRegex(casepack.CasepackError, "duplicate index"):
            self.fixture.pack()

    def test_source_mismatch_rejected(self):
        self.fixture.index["after"]["source"] = "b" * 40
        with self.assertRaisesRegex(casepack.CasepackError, "source mismatch"):
            self.fixture.pack()

    def test_path_traversal_and_symlink_escape_rejected(self):
        with self.assertRaisesRegex(casepack.CasepackError, "unsafe reference"):
            casepack.rooted(self.fixture.root, "../outside")
        (self.fixture.root / "escape").symlink_to(self.fixture.root.parent, target_is_directory=True)
        with self.assertRaisesRegex(casepack.CasepackError, "escaped evidence root"):
            casepack.rooted(self.fixture.root, "escape/elsewhere")

    def test_fixture_verification_detects_evidence_change(self):
        pack = self.fixture.pack()
        (self.fixture.folder / "original-eh.json").write_text("{}")
        with self.assertRaisesRegex(casepack.CasepackError, "evidence changed"):
            casepack.verify_casepack(pack, self.fixture.root)

    def test_fixture_verification_rejects_forged_top_source(self):
        pack = self.fixture.pack()
        pack["execution_source_head"] = "b" * 40
        with self.assertRaisesRegex(casepack.CasepackError, "source mismatch"):
            casepack.verify_casepack(pack, self.fixture.root)

    def test_fixture_verification_rejects_same_bytes_at_wrong_input_path(self):
        pack = self.fixture.pack()
        alternative = self.fixture.root / "copied-observations.json"
        alternative.write_bytes((self.fixture.audit / "observations.json").read_bytes())
        pack["inputs"]["observations"] = casepack.pin(self.fixture.root, alternative)
        with self.assertRaisesRegex(casepack.CasepackError, "substituted observations path"):
            casepack.verify_casepack(pack, self.fixture.root)

    def test_case_limit_reports_uncovered_families(self):
        rows = [
            {"original_id": "Demo:0x06000001", "after": {"status": "refused"},
             "families": ["A", "B"], "readback_errors_after": []},
            {"original_id": "Demo:0x06000002", "after": {"status": "refused"},
             "families": ["C"], "readback_errors_after": []},
        ]
        selected, universe, covered, uncovered, _ = casepack.select_representatives(rows, 1)
        self.assertEqual(selected, ["Demo:0x06000001"])
        self.assertEqual(uncovered, ["C"])
        self.assertEqual(covered, ["A", "B"])
        self.assertEqual(universe, ["A", "B", "C"])


if __name__ == "__main__":
    unittest.main()
