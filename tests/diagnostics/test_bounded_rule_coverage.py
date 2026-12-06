#!/usr/bin/env python3
"""Algorithm fixtures only: no Rewind, model, original method or C# execution."""
import copy
import importlib.util
import json
import sys
import unittest
from pathlib import Path

module_path = Path(__file__).resolve().parents[2] / "tools/diagnostics/bounded_rule_coverage.py"
spec = importlib.util.spec_from_file_location("bounded_rule_coverage", module_path)
m = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = m
spec.loader.exec_module(m)


def event(pc="0x100", gate="extra-read", phase="plan"):
    return {
        "schema": "rewind.interface-search-collapse.first-gate.v1",
        "function": "0x10", "call_pc": pc, "phase": phase, "gate": gate,
        "call": {"Id": 1, "pc": pc, "op": "Call", "type": "None", "inputs": []},
        "witness": {"Id": 2, "pc": "0x80", "op": "Load", "type": "I64", "inputs": []},
        "abi": {"identity": 111, "Known": True, "return_kind": "Double", "ReturnSize": 8,
                "parameters": [{"role": "This", "pass": "Integer", "Position": 0, "Count": 1, "type_identity": 999}]},
    }


def joined(actual="0x80"):
    return {
        "schema": "rewind.join-store.first-gate.v1", "call_pc": "0x100",
        "phase": "joined-managed-store", "gate": "capture-single-jump",
        "detail": {"node": {"Id": 12, "pc": actual, "op": "Store", "type": "None", "inputs": []},
                   "source_semantic": "SVal", "source": {"kind": "HLocal", "annotation": {"key": "P10"}},
                   "target": {"kind": "HField", "annotation": {"key": "P10"}},
                   "current": {"hir_statements": 1, "hir_tail": []}},
    }


class BoundedRuleCoverageTests(unittest.TestCase):
    def make(self, ids=None, **kwargs):
        return m.BoundedRuleCoverage(ids or ["original-a"], "fixture-source",
                                     m.Budget(**kwargs), "synthetic-fixture-only")

    def test_identity_churn_is_one_site(self):
        collector = self.make()
        first = event()
        for i in range(200):
            value = copy.deepcopy(first)
            value["call"]["Id"] = i * 99
            value["witness"]["Id"] = i * 131
            value["witness"]["block"] = i
            value["abi"]["identity"] = i * 211
            value["abi"]["parameters"][0]["type_identity"] = i * 373
            value["epoch"] = {"next_id": i * 53}
            collector.observe("original-a", "0x10", value)
        state = collector.states["original-a"]["interface"]
        self.assertEqual(len(state.sites), 1)
        entry = next(iter(state.sites.values()))
        self.assertEqual(entry["observations"], 200)
        self.assertEqual(entry["semantic_repeats"], 199)
        self.assertEqual(entry["semantic_transitions"], 0)
        self.assertEqual(entry["raw_snapshot_transitions"], 199)

    def test_same_mark_different_actual_operations_do_not_merge(self):
        collector = self.make()
        collector.observe("original-a", "0x10", joined("0x80"))
        collector.observe("original-a", "0x10", joined("0x84"))
        self.assertEqual(len(collector.states["original-a"]["joined-store"].sites), 2)

    def test_copied_direction_and_hir_site_are_preserved(self):
        collector = self.make()
        value = event(phase="copied-frame-receiver-current", gate="hir-intervening-expression")
        value["copied_receiver"] = {
            "source_id": 1, "reload_id": 2, "source_pc": "0x40", "reload_pc": "0x60",
            "hir_pc": "0x50", "hir_block": 4, "statement_kind": "HBranch",
            "expression_kind": "HOpaque", "opaque_kind": "undefined"}
        collector.observe("original-a", "0x10", value)
        changed_ids = copy.deepcopy(value)
        changed_ids["copied_receiver"].update(source_id=500, reload_id=999, hir_block=1000)
        collector.observe("original-a", "0x10", changed_ids)
        reverse = copy.deepcopy(value)
        reverse["copied_receiver"].update(source_pc="0x60", reload_pc="0x40")
        collector.observe("original-a", "0x10", reverse)
        self.assertEqual(len(collector.states["original-a"]["interface"].sites), 2)

    def test_phi_predecessor_order_is_not_an_extra_site(self):
        collector = self.make()
        value = event()
        value["witness"] = {"Id": 3, "pc": "0x0", "op": "Phi", "type": "I64",
                            "inputs": [{"Id": 1, "pc": "0x80", "op": "Load", "type": "I64"},
                                       {"Id": 2, "pc": "0x90", "op": "Load", "type": "I64"}]}
        collector.observe("original-a", "0x10", value)
        value = copy.deepcopy(value)
        value["witness"]["inputs"].reverse()
        collector.observe("original-a", "0x10", value)
        self.assertEqual(len(collector.states["original-a"]["interface"].sites), 1)

    def test_semantic_change_keeps_first_latest_without_new_site(self):
        collector = self.make()
        value = event()
        collector.observe("original-a", "0x10", value)
        value = copy.deepcopy(value)
        value["abi"].update(return_kind="Float", ReturnSize=4)
        collector.observe("original-a", "0x10", value)
        state = collector.states["original-a"]["interface"]
        self.assertEqual(len(state.sites), 1)
        entry = next(iter(state.sites.values()))
        self.assertEqual(entry["semantic_transitions"], 1)
        self.assertNotEqual(entry["first_variant"], entry["latest_variant"])
        self.assertEqual(set(next(iter(state.samples.values()))), {"first", "latest"})

    def test_early_method_and_store_family_cannot_starve_later_inputs(self):
        collector = self.make(["early", "late"], maximum_bytes=256 * 1024,
                              maximum_original_bytes=128 * 1024)
        for i in range(400):
            value = joined(hex(0x1000 + 4 * i))
            value["detail"]["current"]["hir_tail"] = ["x" * 16000]
            collector.observe("early", "0x10", value)
        collector.observe("early", "0x10", event())
        collector.observe("late", "0x20", event())
        self.assertEqual(len(collector.states["early"]["interface"].sites), 1)
        self.assertEqual(len(collector.states["late"]["interface"].sites), 1)
        self.assertGreater(collector.states["early"]["joined-store"].index_overflow, 0)
        self.assertLessEqual(len(collector.render()), collector.budget.maximum_bytes)

    def test_oversized_payload_retains_compact_index(self):
        collector = self.make(maximum_full_sample_bytes=1024)
        value = event()
        value["unbounded_detail"] = "x" * 20000
        collector.observe("original-a", "0x10", value)
        state = collector.states["original-a"]["interface"]
        self.assertEqual(len(state.sites), 1)
        self.assertEqual(state.detail_limited, 1)
        self.assertEqual(sum(len(v) for v in state.samples.values()), 0)
        self.assertEqual(collector.summary()["originals_with_input_events"], 1)

    def test_utf8_and_counter_growth_respect_serialized_budget(self):
        collector = self.make(["原方法甲", "原方法乙"], maximum_bytes=256 * 1024,
                              maximum_original_bytes=128 * 1024)
        for i in range(120):
            value = event(pc=hex(0x1000 + i * 4), gate="拒绝门")
            value["payload"] = "测试" * 1500
            collector.observe("原方法甲", "0x10", value)
        collector.observe("原方法乙", "0x20", event(gate="中文门"))
        data = collector.render()
        self.assertLessEqual(len(data), 256 * 1024)
        for line in data.splitlines()[1:]:
            self.assertLessEqual(len(line) + 1, collector.original_limit)
            json.loads(line)

    def test_unknown_identity_and_malformed_event_are_explicit(self):
        collector = self.make()
        collector.observe("foreign", "0x10", event())
        collector.observe("original-a", "0x10", {"phase": "plan"})
        result = collector.summary()
        self.assertEqual(result["ignored_unselected"], 1)
        self.assertEqual(result["malformed_events"], 1)
        self.assertEqual(result["originals_with_input_events"], 0)

    def test_full_detail_cannot_silently_represent_stale_latest(self):
        collector = self.make(maximum_full_sample_bytes=4096)
        value = event()
        collector.observe("original-a", "0x10", value)
        value = copy.deepcopy(value)
        value["abi"]["ReturnSize"] = 4
        collector.observe("original-a", "0x10", value)
        value = copy.deepcopy(value)
        value["abi"]["ReturnSize"] = 2
        value["payload"] = "x" * 10000
        collector.observe("original-a", "0x10", value)
        state = collector.states["original-a"]["interface"]
        self.assertEqual(next(iter(state.sites.values()))["semantic_transitions"], 2)
        self.assertNotIn("latest", next(iter(state.samples.values())))

    def test_receipt_identity_recovery_does_not_fabricate_payload(self):
        receipt = {"occurrence_counts": {
            "Assembly:0x06000001|0x100|plan|extra-read|aaa": 2,
            "Assembly:0x06000001|0x100|plan|extra-read|bbb": 3}}
        rows = m.receipt_identities(receipt)
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["occurrences"], 5)
        self.assertTrue(rows[0]["witness_and_hir_unavailable"])
        self.assertNotIn("observation", rows[0])

    def test_caller_mutation_cannot_change_retained_compact_or_full_payload(self):
        collector = self.make()
        value = event()
        value["call_info"] = {"slots": [{"kind": "IntReg", "Index": 0}]}
        collector.observe("original-a", "0x10", value)
        before = collector.render()
        value["call_info"]["slots"][0]["Index"] = 7
        value["witness"]["Id"] = 5000
        self.assertEqual(before, collector.render())

    def test_real_field_metadata_casing_and_nested_path_affect_semantic_variant(self):
        collector = self.make()
        value = joined()
        value["detail"]["target"]["field"] = {
            "Index": 49201, "Name": "source", "Offset": 0, "owner": "Task",
            "declaring": {"key": "G11334<P2>"}, "type": {"key": "G11244<V3082>"}}
        collector.observe("original-a", "0x10", value)
        value = copy.deepcopy(value)
        value["detail"]["target"]["field"]["Index"] += 1
        collector.observe("original-a", "0x10", value)
        state = collector.states["original-a"]["joined-store"]
        self.assertEqual(len(state.sites), 1)
        self.assertEqual(next(iter(state.sites.values()))["semantic_transitions"], 1)

    def test_nonobject_payload_is_explicitly_malformed(self):
        collector = self.make()
        collector.observe("original-a", "0x10", [])
        self.assertEqual(collector.summary()["malformed_events"], 1)

    def test_nonobject_abi_parameters_are_malformed_without_callback_escape(self):
        for parameters in ([None], [17], ["future"], [event()["abi"]["parameters"][0], None], None, {}):
            with self.subTest(parameters=parameters):
                collector = self.make()
                value = event()
                value["abi"]["parameters"] = parameters
                collector.observe("original-a", "0x10", value)
                self.assertEqual(collector.summary()["malformed_events"], 1)
                self.assertEqual(collector.summary()["observed_callbacks"], 0)
                collector.observe("original-a", "0x10", event())
                self.assertEqual(collector.summary()["observed_callbacks"], 1)

    def test_unknown_schema_is_explicit_and_never_defaulted_to_interface(self):
        collector = self.make()
        value = event(phase="joined-managed-store")
        value["schema"] = "rewind.future-rule.first-gate.v2"
        collector.observe("original-a", "0x10", value)
        self.assertEqual(collector.summary()["unsupported_schema_events"], 1)
        self.assertEqual(collector.summary()["malformed_events"], 0)
        self.assertEqual(collector.summary()["observed_callbacks"], 0)
        self.assertEqual(collector.method_record("original-a")["unsupported_schema_events"], 1)
        self.assertTrue(all(not state.sites for state in collector.states["original-a"].values()))
        collector.observe("original-a", "0x10", event())
        self.assertEqual(collector.summary()["observed_callbacks"], 1)

    def test_too_small_total_budget_fails_before_observation(self):
        with self.assertRaises(ValueError):
            self.make(["a", "b", "c"], maximum_bytes=4096)

    def test_source_or_native_context_cannot_merge(self):
        collector = self.make()
        collector.observe("original-a", "0x10", event())
        collector.observe("original-a", "0x20", event())
        self.assertEqual(len(collector.states["original-a"]["interface"].sites), 2)
        self.assertEqual(collector.manifest["source"], "fixture-source")


if __name__ == "__main__":
    unittest.main()
