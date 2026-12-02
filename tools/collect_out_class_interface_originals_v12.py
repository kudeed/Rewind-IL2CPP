#!/usr/bin/env python3
"""Freeze original out-class caller evidence. No Rewind/model/export/test execution."""
from pathlib import Path
import ast, gzip, hashlib, importlib.util, json, struct, sys
sys.dont_write_bytecode = True
BASE = Path("/data/projects/bus-fever/continuation-v11")
OUT = BASE / "rewind-stage7-interface/out-class-originals-v12.json.gz"
REPO = Path(__file__).resolve().parents[1]
PINS = {
    BASE / "rewind-stage2-interface/get-model-native-tables-v1.py": "da962f0d151175838882f076192ece46f121f198f893c5fe8911b7ffd5039132",
    BASE / "rewind-stage2-interface/get-model-native-tables-v1.json": "c4d59431bbda494a32fd8479a07e1b4ed9ea7c5f9259f36782c4065e2b9363f7",
    BASE / "rewind-stage3-interface/classify_interface_signatures_v1.py": "d1243ee2eb4cc14fe23f4c673122345a2145b625464168cca76c6afc53e7dd4f",
    BASE / "rewind-stage6-interface/c1-prerequisites-v12.json.gz": "6242a71a88823130542ee33c5c27910b1749b2345f148ad60ef15871e4fb3fc2",
    Path("/data/projects/rewind-v11-arithmetic/tools/native_disasm.py"): "6de2726c3bbe51fb20a2de089a6ce9e662aea3bc5161c4237b8379e13dd7de24",
    Path("/data/projects/bus-fever/inputs/native/libil2cpp.so"): "c14148fa2bca4e8d09d0f5422db1b288fdcdaab8bf98f12a59988bf1e8da00f6",
    Path("/data/projects/bus-fever/inputs/metadata/global-metadata.dat"): "9a4e5c2610fa20d812398811757ebdfc4b70447c35c5a9e04db1ce3f22e930ec",
}
LIBRARY = Path("/data/projects/rewind/artifacts/bus-batch01/runtimes/linux-x64/native/libcapstone.so")
def sha(data): return hashlib.sha256(data).hexdigest()
def pin(path):
    data = path.read_bytes()
    return {"path": str(path), "size": len(data), "sha256": sha(data)}
def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec); spec.loader.exec_module(result); return result

def main():
    assert not OUT.exists(), "Frozen evidence must not be overwritten"
    for path, expected in PINS.items(): assert sha(path.read_bytes()) == expected, str(path)
    inventory = json.load(gzip.open(BASE / "rewind-stage6-interface/c1-prerequisites-v12.json.gz", "rt"))
    methods = [m for m in inventory["methods"] if any("vehicle_data_trygetvalue" in s["tags"] for s in m["sites"])]
    assert len(methods) == len({m["original_id"] for m in methods}) == 10
    raw = module("original_metadata", BASE / "rewind-stage2-interface/get-model-native-tables-v1.py")
    native = module("original_native", Path("/data/projects/rewind-v11-arithmetic/tools/native_disasm.py"))
    elf, md = raw.Elf(raw.SO), raw.Metadata(raw.MD)
    tables = json.loads((BASE / "rewind-stage2-interface/get-model-native-tables-v1.json").read_text())
    mr, cr = tables["metadata_registration"]["words"], tables["code_registration"]["words"]
    assert elf.words(int(tables["metadata_registration"]["address"], 16), raw.MR_NAMES) == mr
    assert elf.words(int(tables["code_registration"]["address"], 16), tables["code_registration"]["field_order"]) == cr
    types = raw.Types(elf, md, mr)
    classifier = BASE / "rewind-stage3-interface/classify_interface_signatures_v1.py"
    nodes = [n for n in ast.parse(classifier.read_text()).body if isinstance(n, ast.FunctionDef) and n.name in ("td", "raw_method", "expr", "subst")]
    assert len(nodes) == 4
    context = {"types": types, "md": md, "struct": struct}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(classifier), "exec"), context)
    def signature(index, arguments=()):
        method = md.method(index); r = context["raw_method"](index); parameters = []
        for i in range(r[4], r[4] + r[10]):
            at = md.sections[10][0] + 12 * i
            name, token, ti = struct.unpack_from("<iIi", md.data, at)
            registered = types.at_index(ti)
            expression = context["expr"](registered)
            parameters.append({"index": i, "name": md.string(name), "token": hex(token),
                               "row_offset": at, "raw_hex": md.data[at:at+12].hex(),
                               "registered_type": registered, "expression": expression,
                               "inflated_expression": context["subst"](expression, r[1], arguments)})
        returned = types.at_index(r[2])
        return {"method": method, "flags": r[7], "slot": r[9],
                "raw_method_hex": md.data[method["row_offset"]:method["row_offset"]+36].hex(),
                "return_registered_type": returned,
                "inflated_return": context["subst"](context["expr"](returned), r[1], arguments),
                "class_arguments": list(arguments), "parameters": parameters}
    definition = md.typedef(1865)
    vehicle_type = types.at_index(definition["byval_type_index"])
    assert definition["generic_container"] < 0 and not definition["is_interface"] and not definition["is_value_type"]
    assert not definition["native_bitfield"] & 2 and vehicle_type["kind_code"] == 0x12 and not vehicle_type["byref"]
    assert vehicle_type["definition"]["index"] == 1865
    declaration = signature(11043, [["primitive", 8], ["def", 1865]])
    parameter = declaration["parameters"][1]["registered_type"]
    assert parameter["byref"] and parameter["kind_code"] == 0x13
    assert parameter["num_mods"] == 0 and not parameter["pinned"] and int(parameter["bits"], 16) & 0xffff == 2
    assert parameter["parameter"]["owner"]["index"] == 1380 and parameter["parameter"]["position"] == 1
    assert declaration["inflated_return"] == ["primitive", 2]
    assert [p["inflated_expression"] for p in declaration["parameters"]] == [["primitive", 8], ["byref", ["def", 1865]]]
    original_windows = {}
    for line in gzip.open(BASE / "rewind-stage3-interface/interface-candidates-v1.jsonl.gz", "rt"):
        row = json.loads(line)
        if row["original_id"] in {m["original_id"] for m in methods}: original_windows[row["original_id"]] = row["helper_sites"]
    frozen = []
    for row in methods:
        site = next(s for s in row["sites"] if "vehicle_data_trygetvalue" in s["tags"])
        assert site["declaration"]["row_sha256"] == declaration["method"]["row_sha256"]
        assert site["slot"] == 1
        caller = signature(row["method_index"])
        assert caller["method"]["row_sha256"] == row["method_row_sha256"]
        start, end = [int(row["native_range"][key], 16) for key in ("start", "end")]
        digest, instructions = native.disassemble(raw.SO, str(LIBRARY), start, end)
        assert digest == row["native_range"]["mapped_bytes_sha256"]
        by_pc = {pc: (op, operands) for pc, data, op, operands in instructions}
        for window in original_windows[row["original_id"]]:
            for ins in window.get("post_dispatch", []):
                assert by_pc[int(ins["pc"], 16)] == (ins["op"], ins["args"])
        frozen.append({"original_id": row["original_id"], "caller": caller,
                       "policy": row["policy"], "reachability": row["reachability"],
                       "native_range": row["native_range"], "site": site,
                       "existing_post_dispatch_windows_rechecked": original_windows[row["original_id"]],
                       "native": {"raw_hex": elf.raw(start, end-start).hex(),
                                  "instructions": [{"pc": hex(pc), "raw_hex": data.hex(), "op": op, "operands": operands}
                                                   for pc, data, op, operands in instructions]},
                       "state": "original signature/native evidence; current MIR admission UNOBSERVED"})
    # UpdateConfigs: exact original MethodInfo cells for List<VehicleData>.get_Item/set_Item.
    usage_bindings = []
    selected_specs = {}
    for global_at in [0x4C843B8, 0x4C85D80, 0x4C85D88]:
        cell = elf.pointer(global_at); encoded = elf.unpack("<Q", cell)[0]
        assert encoded < 0x100000000 and encoded & 1
        kind, index = encoded >> 29, (encoded & 0x1fffffff) >> 1
        item = {"global_address": hex(global_at), "global_raw_hex": elf.raw(global_at, 8).hex(),
                "resolved_cell": hex(cell), "cell_raw_hex": elf.raw(cell, 8).hex(),
                "usage_kind": kind, "usage_index": index}
        if kind == 1:
            item["type"] = types.at_index(index)
        else:
            assert kind == 6 and index < mr["methodSpecsCount"]
            address = mr["methodSpecs"] + index * 12
            definition_index, ci, mi = elf.unpack("<iii", address)
            class_inst, method_inst = types.inst(ci), types.inst(mi)
            assert not method_inst["arguments"]
            arguments = [context["expr"](t) for t in class_inst["arguments"]]
            item["spec"] = {"address": hex(address), "raw_hex": elf.raw(address, 12).hex(),
                            "definition_index": definition_index, "class_inst": class_inst, "method_inst": method_inst}
            item["signature"] = signature(definition_index, arguments)
            item["function_rows"] = []
            selected_specs[index] = item
        usage_bindings.append(item)
    for i, (spec, pointer, invoker, adjustor) in enumerate(struct.iter_unpack("<iiii", elf.raw(mr["genericMethodTable"], mr["genericMethodTableCount"]*16))):
        if spec not in selected_specs: continue
        address = mr["genericMethodTable"] + i * 16
        assert 0 <= pointer < cr["genericMethodPointersCount"]
        code = elf.pointer(cr["genericMethodPointers"] + pointer * 8)
        selected_specs[spec]["function_rows"].append({"row_index": i, "address": hex(address),
            "raw_hex": elf.raw(address, 16).hex(), "method_pointer_index": pointer, "code_address": hex(code)})
    assert {u["signature"]["method"]["name"] for u in usage_bindings if "signature" in u} == {"get_Item", "set_Item"}
    # These two exact MethodSpec rows have no direct genericMethodTable entry.
    # Preserve that negative result: the MethodInfo signature alone is not a code-pointer binding.
    assert all(not u["function_rows"] for u in usage_bindings if "function_rows" in u)
    for item in usage_bindings:
        if "function_rows" in item:
            item["native_code_binding"] = "UNPROVED: exact original MethodSpec has no genericMethodTable row"
    result = {
        "schema": "mj0-v12-out-class-original-evidence/1",
        "state": "SOURCE_ONLY_ORIGINAL_EVIDENCE; NO CURRENT MIR OR WHOLE-METHOD ACCEPTANCE",
        "logical_session_id": "s_3bff24f94a6f0517dbc7cbba",
        "source_base": "991b0aeb856c18bb09647a491e8cedb68dee5b7a",
        "vehicle_definition": definition, "vehicle_registered_type": vehicle_type,
        "declaration": declaration, "methods": frozen,
        "update_configs_method_info_bindings": usage_bindings,
        "update_configs_key_producer": signature(13111),
        "counts": {"original_methods_in_nominal_family": 10, "original_sites": 10,
                   "current_matcher_hits": 0, "whole_method_acceptances": 0, "batch_gate_credit": 0},
        "inputs": [pin(p) for p in PINS] + [pin(LIBRARY), pin(BASE / "rewind-stage3-interface/interface-candidates-v1.jsonl.gz")],
        "collector": pin(Path(__file__)),
        "limits": [
            "Initial collector assumption that MethodSpecs 140706/140707 directly map to 0x29740a4/0x29740f8 failed: neither exact spec has a genericMethodTable row; this binding gap is retained.",
            "Full caller bytes were required for private-frame initialization/escape/use checks; existing post-dispatch windows were reused and exactly rechecked.",
            "This records the original named class, declared Out flag and signatures; the private slot/receiver/effect proof must still pass independently.",
            "The ten nominal original methods are not ten current matcher hits or ten recovered methods.",
            "No pipeline, Core, build, test, matcher, export, Unity or snapshot trimming was executed."
        ]
    }
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_bytes(gzip.compress(json.dumps(result, ensure_ascii=False, separators=(",", ":")).encode(), mtime=0))
    print(json.dumps({"output": pin(OUT), "counts": result["counts"],
                      "pointee": vehicle_type["kind"], "out_attrs": int(parameter["bits"], 16) & 0xffff}))
if __name__ == "__main__": main()
