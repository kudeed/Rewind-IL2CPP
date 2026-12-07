"""Offline planner contract fixtures: no Model/Recover/CLR/build execution."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

MODULE = Path(__file__).resolve().parents[2] / "tools/recovery_workbench/plan.py"
SPEC = importlib.util.spec_from_file_location("recovery_workbench_plan", MODULE)
plan = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(plan)


class Fixture:
    def __init__(self, root, unfinished=300, historical=1):
        self.root = Path(root)
        self.repo = self.root / "repo"
        self.repo.mkdir()
        self.batch = self.root / "batch"
        self.batch.mkdir()
        self.request_path = self.batch / "execution-request.json"
        self.catalog_path = self.root / "catalog.json"
        for name in ("source.cs", "case.cs", "fixture.csproj"):
            (self.repo / name).write_text("offline planner fixture\n")
        self.catalog = {"schema": "recovery_workbench.fixture_catalog.v1", "entries": [{
            "id": "test", "families": ["undefined"], "lane": "native_metadata", "priority": 1,
            "source_files": ["source.cs"], "fixture_files": ["case.cs"],
            "test_projects": ["fixture.csproj"], "coverage_claim": "offline fixture",
            "remaining_gap": "no actual recovery claim"}]}
        self.save_catalog()
        head, native, metadata = "1" * 40, "2" * 64, "3" * 64
        ids = [f"Assembly-CSharp:0x06{i:06X}" for i in range(1, unfinished + historical + 1)]
        self.request = {"execution_source_head": head, "production_source_head": head,
            "native": {"sha256": native}, "metadata": {"sha256": metadata},
            "exact_original_ids": ids, "unfinished_original_ids": ids[:unfinished],
            "historical_static_regression_ids": ids[unfinished:],
            "unfinished_original_count": unfinished, "historical_static_regression_count": historical,
            "target_count": len(ids), "minimum_centralized_test_originals": 300,
            "unfinished_threshold": 300, "targets": [],
            "prepared_source_gate_recipe": {"required_focused_test_count": 46}}
        methods = []
        for i, ident in enumerate(ids):
            target = {"original_id": ident, "native_sha256": native,
                "original_method_index": i, "selected_native_address": hex(0x1000 + i * 8),
                "selected_native_end": hex(0x1004 + i * 8)}
            self.request["targets"].append(target)
            methods.append({"original_id": ident, "presence": "both", "pipeline_delta": "unchanged",
                "readback_delta": "unchanged", "readback_errors_after": ["held"],
                "families": ["undefined"], "after": {
                    "native_sha256": native, "original_method_index": i,
                    "requested_body_address": target["selected_native_address"],
                    "native_end": target["selected_native_end"],
                    "candidate_ready_for_semantic_review": False}})
        self.index = {"schema": plan.INDEX_SCHEMA, "before": {"source": "0" * 40},
            "after": {"source": head, "production_source": head,
                "native_input": {"sha256": native}, "metadata_input": {"sha256": metadata},
                "inputs": {"observations": {"path": "saved/observations.json", "sha256": "4" * 64}}},
            "methods": methods}
        self.state = {"head": head, "status_porcelain": []}
        self.save_request()

    def save_request(self):
        self.request_path.write_text(json.dumps(self.request))
        self.index["after"]["inputs"]["execution_request"] = plan.pin(self.request_path)

    def save_catalog(self):
        self.catalog_path.write_text(json.dumps(self.catalog))

    def build(self):
        return plan.build_plan(self.index, self.request_path, self.repo, self.catalog_path,
                               repo_state=self.state)


class PlannerContracts(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.f = Fixture(self.temp.name)

    def test_completed_scope_stays_draft_and_has_no_recovery_credit(self):
        runner = self.f.batch / "runner"
        runner.mkdir()
        result = {"request": plan.pin(self.f.request_path),
                  "status": "COMPLETED_WITH_RECORDED_REGRESSIONS",
                  "actual_explicit_recover_attempts": 301}
        (runner / "result.json").write_text(json.dumps(result))
        report = self.f.build()
        self.assertFalse(report["execution_allowed"])
        self.assertFalse(report["execution_evidence"]["supplied_request_replay_allowed"])
        self.assertEqual(report["scope"]["frozen_unfinished_original_count"], 300)
        self.assertEqual(report["scope"]["historical_regression_only_count"], 1)
        self.assertEqual(report["accounting"]["new_original_identity_credit"], 0)
        self.assertEqual(report["accounting"]["Recover_calls"], 0)
        self.assertEqual(report["central_recipe"]["preserve_existing_required_focused_tests"], 46)
        self.assertIsNone(report["scope"]["current_source_affected_original_count"])
        self.assertFalse(report["scope"]["next_scope_is_frozen"])
        self.assertFalse(report["central_recipe"]["execute_now"])
        self.assertIn("{NEW_BATCH}", report["central_recipe"]["template_steps"][1]["argv_template"][4])

    def test_saved_observations_alone_still_forbid_replay(self):
        result = self.f.build()
        self.assertFalse(result["execution_evidence"]["supplied_request_replay_allowed"])
        self.assertIn("NO_RUNNER_RESULT", result["execution_evidence"]["runner_status"])

    def test_lanes_have_exactly_one_owner_per_unfinished_original(self):
        report = self.f.build()
        ids = [x for lane in report["lanes"] for x in lane["original_ids"]]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertEqual(set(ids), set(self.f.request["unfinished_original_ids"]))
        self.assertFalse(set(ids) & set(self.f.request["historical_static_regression_ids"]))

    def test_duplicate_original_identity_refused(self):
        self.f.request["exact_original_ids"][-1] = self.f.request["exact_original_ids"][0]
        self.f.save_request()
        with self.assertRaisesRegex(plan.PlanError, "duplicate"):
            self.f.build()

    def test_duplicate_method_row_refused(self):
        self.f.index["methods"].append(deepcopy(self.f.index["methods"][0]))
        with self.assertRaisesRegex(plan.PlanError, "duplicate"):
            self.f.build()

    def test_sub300_unfinished_cannot_be_padded_with_historical(self):
        with tempfile.TemporaryDirectory() as root:
            f = Fixture(root, unfinished=299, historical=102)
            with self.assertRaisesRegex(plan.PlanError, "historical originals cannot fill"):
                f.build()

    def test_historical_identity_cannot_also_be_unfinished(self):
        self.f.request["historical_static_regression_ids"][0] = self.f.request["unfinished_original_ids"][0]
        self.f.save_request()
        with self.assertRaisesRegex(plan.PlanError, "overlap"):
            self.f.build()

    def test_changed_request_refused_before_planning(self):
        self.f.request_path.write_text(json.dumps(self.f.request) + "\n")
        with self.assertRaisesRegex(plan.PlanError, "request SHA"):
            self.f.build()

    def test_production_source_mismatch_refused(self):
        self.f.index["after"]["production_source"] = "9" * 40
        with self.assertRaisesRegex(plan.PlanError, "production source"):
            self.f.build()

    def test_native_body_mismatch_refused(self):
        self.f.index["methods"][0]["after"]["native_sha256"] = "9" * 64
        with self.assertRaisesRegex(plan.PlanError, "native body SHA"):
            self.f.build()

    def test_native_extent_mismatch_refused(self):
        self.f.index["methods"][0]["after"]["native_end"] = "0x1"
        with self.assertRaisesRegex(plan.PlanError, "extent mismatch"):
            self.f.build()

    def test_missing_original_refused(self):
        self.f.index["methods"].pop()
        with self.assertRaisesRegex(plan.PlanError, "after identities"):
            self.f.build()

    def test_runner_result_for_another_request_refused(self):
        (self.f.batch / "runner").mkdir()
        (self.f.batch / "runner/result.json").write_text(json.dumps({"request": {"sha256": "9" * 64}}))
        with self.assertRaisesRegex(plan.PlanError, "another request"):
            self.f.build()

    def test_catalog_cannot_escape_repo(self):
        (self.f.root / "outside.cs").write_text("outside")
        self.f.catalog["entries"][0]["source_files"] = ["../outside.cs"]
        self.f.save_catalog()
        with self.assertRaisesRegex(plan.PlanError, "escapes repository"):
            self.f.build()

    def test_catalog_selection_does_not_claim_current_failure_fixed(self):
        report = self.f.build()
        self.assertTrue(all(not row["source_impact_proven"] for row in report["methods"]))
        self.assertEqual(report["accounting"]["semantic_acceptance_credit"], 0)
        self.assertEqual(report["accounting"]["fixture_executions"], 0)

    def test_changed_or_dirty_source_blocks_execution(self):
        self.f.state = {"head": "9" * 40, "status_porcelain": [" M source.cs"]}
        report = self.f.build()
        self.assertIn("CURRENT_HEAD_DIFFERS_FROM_SAVED_EXECUTION_SOURCE", report["blockers"])
        self.assertIn("WORKTREE_HAS_UNCOMMITTED_CHANGES", report["blockers"])
        self.assertFalse(report["execution_allowed"])


if __name__ == "__main__":
    unittest.main()
