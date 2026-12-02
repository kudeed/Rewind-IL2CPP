#!/usr/bin/env python3
"""Annotate frozen original out-class sources and negative cases; no recovery execution."""
from pathlib import Path
import ast, gzip, hashlib, importlib.util, json, re, struct, subprocess, sys
sys.dont_write_bytecode = True
BASE = Path("/data/projects/bus-fever/continuation-v11")
REPO = Path(__file__).resolve().parents[1]
INPUT = BASE / "rewind-stage7-interface/out-class-originals-v12.json.gz"
OUT = BASE / "rewind-stage7-interface/out-class-source-binding-v12c1.json"
POSITIVE = {
    "Assembly-CSharp:0x060019DF": (80, "0x2188e8c", "0x2188f9c", ["0x2188fb0"], "declared parameter 0 in x1, captured in x19; key from exact VehicleData.get_Vid"),
    "Assembly-CSharp:0x06001A2C": (80, "0x218d228", "0x218d2d0", ["0x218d2e4"], "static caller parameter 1 in x1, captured in x19; key from exact VehicleData.get_Vid"),
    "Assembly-CSharp:0x06001A75": (112, "0x2192d70", "0x2192fb4", ["0x2192fc8"], "declared parameter 2 in x3, captured in x20; key is original Vehicle.id I4 field at +0x10"),
    "Assembly-CSharp:0x06001A7F": (80, "0x2193758", "0x2193864", ["0x2193880"], "declared parameter 0 in x1, captured in x19; key from exact VehicleData.get_Vid"),
    "Assembly-CSharp:0x06001A83": (80, "0x2193a74", "0x2193b7c", ["0x2193b90"], "exact original BusJamGameState.get_VehicleConfigDataMap return captured in x20; key is original caller field at +0x80"),
}
NEGATIVE = {
    "Assembly-CSharp:0x06000718": ("0x2272380", "0x2272384", "other private-frame return buffer passed to original 0x2974dd4; additional frame-address uses also remain"),
    "Assembly-CSharp:0x06001720": ("0x213a050", "0x213a054", "other private-frame return buffer passed to original 0x2974dd4"),
    "Assembly-CSharp:0x06001764": ("0x2147180", "0x2147188", "other private-frame address passed to original helper 0x1f2d6f8; no helper-specific alias relaxation"),
    "Assembly-CSharp:0x06001A21": ("0x218c448", "0x218c45c", "another frame address passed in x1 to original 0x218bfa4; separate enumerator return buffer also remains"),
    "Assembly-CSharp:0x06001AB0": ("0x2195c8c", "0x2195c90", "other private-frame return buffer passed to original 0x2974dd4"),
}
def sha(data): return hashlib.sha256(data).hexdigest()
def pin(path):
    data = path.read_bytes()
    return {"path": str(path), "size": len(data), "sha256": sha(data)}
def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec); spec.loader.exec_module(result); return result

def original_dominators(instructions):
    # This is a byte-address CFG of the frozen original instructions, not Rewind MIR.
    pcs = [int(i["pc"], 16) for i in instructions]; valid = set(pcs)
    edges = {}; branches = []
    for i in instructions:
        pc, op, operands = int(i["pc"], 16), i["op"], i["operands"]
        assert op not in ("br", "braa", "brab", "eret"), "unbounded original control flow"
        fallthrough = [pc+4] if pc+4 in valid else []
        if op == "ret": edges[pc] = []; continue
        if op == "b" or op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz"):
            match = re.search(r"#(0x[0-9a-f]+)$", operands); assert match
            target = int(match[1], 16)
            branches.append({"pc": hex(pc), "target": hex(target), "op": op})
            edges[pc] = ([target] if target in valid else []) + ([] if op == "b" else fallthrough)
        else:
            edges[pc] = fallthrough
    reachable = set(); pending = [pcs[0]]
    while pending:
        at = pending.pop()
        if at in reachable: continue
        reachable.add(at); pending.extend(edges[at])
    predecessors = {p: set() for p in reachable}
    for source in reachable:
        for dest in edges[source]:
            if dest in reachable: predecessors[dest].add(source)
    dom = {p: ({p} if p == pcs[0] else set(reachable)) for p in reachable}
    changed = True
    while changed:
        changed = False
        for p in pcs:
            if p not in reachable or p == pcs[0]: continue
            updated = {p} | set.intersection(*(dom[q] for q in predecessors[p]))
            if updated != dom[p]: dom[p] = updated; changed = True
    return dom, branches

def main():
    assert not OUT.exists(), "Do not overwrite frozen bindings"
    assert sha(INPUT.read_bytes()) == "66668559b2173925bd02370c7fe79d872b9881ab30e8866f829f5b3d93df4381"
    original = json.load(gzip.open(INPUT, "rt"))
    assert set(POSITIVE) | set(NEGATIVE) == {m["original_id"] for m in original["methods"]}
    assert not set(POSITIVE) & set(NEGATIVE)
    annotations = []
    for method in original["methods"]:
        identity = method["original_id"]; ins = method["native"]["instructions"]
        by_pc = {i["pc"]: i for i in ins}; site = method["site"]
        if identity in NEGATIVE:
            address, call, reason = NEGATIVE[identity]
            assert "sp" in by_pc[address]["operands"] and by_pc[call]["op"] == "bl"
            annotations.append({"original_id": identity, "state": "NEGATIVE_RETAIN_EXISTING_FRAME_ADDRESS_ESCAPE_BOUNDARY",
                "dispatch_pc": site["dispatch_pc"], "witness": [by_pc[address], by_pc[call]], "reason": reason,
                "current_MIR_observation": "NOT RUN; original frame-address use contradicts this narrow storage premise"})
            continue
        size, initialized, address, reads, receiver = POSITIVE[identity]
        assert by_pc[initialized]["op"] == "str" and by_pc[initialized]["operands"] == "xzr, [sp, #8]"
        assert by_pc[address]["op"] == "add" and by_pc[address]["operands"] == "x2, sp, #8"
        assert all(by_pc[r]["op"] == "ldr" and by_pc[r]["operands"].endswith(", [sp, #8]") for r in reads)
        frame = [i for i in ins if re.search(r"\bsp\b", i["operands"])]
        derived = [i for i in frame if "[sp" not in i["operands"] and not
                   (i["op"] in ("add", "sub") and i["operands"].startswith("sp, sp,"))]
        assert [i["pc"] for i in derived] == [address]
        target_accesses = [i["pc"] for i in frame if re.search(r"\[sp, #8\]", i["operands"])]
        assert target_accesses == [initialized] + reads
        # No saved-register/neighbor access overlaps [current SP+8,+16).
        for i in frame:
            if "[sp" not in i["operands"] or i["pc"] in target_accesses: continue
            if identity.endswith("01A75") and i["pc"] == "0x2192ce0":
                assert i["op"] == "str" and i["operands"] == "d10, [sp, #-0x70]!"; continue
            if identity.endswith("01A75") and i["pc"] == "0x2193088":
                assert i["op"] == "ldr" and i["operands"] == "d10, [sp], #0x70"; continue
            match = re.search(r"\[sp(?:, #(0x[0-9a-f]+|[0-9]+))?\]", i["operands"]); assert match
            offset = int(match[1], 0) if match[1] else 0
            assert offset >= 16, i
        dom, branches = original_dominators(ins)
        call = int(site["dispatch_pc"], 16)
        assert int(initialized, 16) in dom[call] and int(address, 16) in dom[call]
        assert all(call in dom[int(r, 16)] for r in reads)
        call_index = next(j for j, i in enumerate(ins) if int(i["pc"], 16) == call)
        join = ins[call_index-4:call_index+2]
        assert join[0]["op"] == "ldp" and join[0]["operands"] == "x8, x3, [x0]"
        assert join[-1]["op"] == "tbz" and join[-1]["operands"].startswith("w0, #0, #0x")
        assert ins[call_index]["op"] == "blr" and ins[call_index]["operands"] == "x8"
        annotations.append({"original_id": identity, "state": "ORIGINAL_PRIVATE_REFERENCE_WORD_SOURCE_CANDIDATE_ONLY",
            "native_range": method["native_range"], "dispatch_pc": site["dispatch_pc"],
            "frame_size": size, "out_offset_from_entry_SP": -size+8, "out_size": 8,
            "initialized": by_pc[initialized], "out_argument_address": by_pc[address],
            "post_call_reads": [by_pc[r] for r in reads], "all_SP_instructions": frame,
            "native_cfg": {"entry_zero_dominates_dispatch": True, "address_dominates_dispatch": True,
                           "dispatch_dominates_every_slot_read": True, "direct_branches": branches},
            "native_call_window": join, "receiver_and_key": receiver,
            "ABI_evidence": "original closed signature bool (I4, out class); x0 receiver, w1 key, x2 address, x3 original entry MethodInfo, w0 boolean branch",
            "current_abi_receiver_search_effect_frame_materialization_proofs": "UNOBSERVED; production gates are unchanged and mandatory"})
    raw = module("original_metadata", BASE / "rewind-stage2-interface/get-model-native-tables-v1.py")
    elf, md = raw.Elf(raw.SO), raw.Metadata(raw.MD)
    tables = json.loads((BASE / "rewind-stage2-interface/get-model-native-tables-v1.json").read_text())
    mr = tables["metadata_registration"]["words"]; types = raw.Types(elf, md, mr)
    classifier = BASE / "rewind-stage3-interface/classify_interface_signatures_v1.py"
    nodes = [n for n in ast.parse(classifier.read_text()).body if isinstance(n, ast.FunctionDef) and n.name in ("td", "raw_method", "expr", "subst")]
    context = {"types": types, "md": md, "struct": struct}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(classifier), "exec"), context)
    def signature(index, arguments=()):
        method = md.method(index); r = context["raw_method"](index)
        parameters = []
        for i in range(r[4], r[4]+r[10]):
            at = md.sections[10][0]+12*i; name, token, ti = struct.unpack_from("<iIi", md.data, at)
            parameters.append({"name": md.string(name), "row_offset": at, "raw_hex": md.data[at:at+12].hex(),
                "type": context["subst"](context["expr"](types.at_index(ti)), r[1], arguments)})
        return {"method": method, "flags": r[7], "return": context["subst"](context["expr"](types.at_index(r[2])), r[1], arguments), "parameters": parameters}
    dependency_addresses = {12940: 0x2259C9C, 13111: 0x2264234, 13124: 0x22642B0, 13134: 0x225E6A4}
    dependencies = []
    pointers = tables["assembly_csharp_module"]["words"]
    for method_index, expected in dependency_addresses.items():
        sig = signature(method_index); rid = int(sig["method"]["token"], 16) & 0xffffff
        assert 0 < rid <= pointers["methodPointerCount"]
        pointer_at = pointers["methodPointers"]+8*(rid-1)
        assert elf.pointer(pointer_at) == expected
        dependencies.append({"signature": sig, "code_address": hex(expected),
            "module_pointer_address": hex(pointer_at), "module_pointer_raw_hex": elf.raw(pointer_at,8).hex()})
    def field_at(definition_index, native_offset):
        row = context["td"](definition_index); field_offsets = elf.pointer(mr["fieldOffsets"]+8*definition_index)
        found = []
        for n in range(row[18]):
            offset_at = field_offsets+4*n; actual = elf.unpack("<i", offset_at)[0]
            if actual != native_offset: continue
            field_index = row[8]+n; at = md.sections[11][0]+12*field_index
            name, ti, token = struct.unpack_from("<iiI", md.data, at)
            found.append({"owner": md.typedef(definition_index), "index": field_index, "name": md.string(name),
                "token": hex(token), "type": context["expr"](types.at_index(ti)),
                "row_offset": at, "raw_hex": md.data[at:at+12].hex(),
                "native_offset": actual, "offset_address": hex(offset_at), "offset_raw_hex": elf.raw(offset_at,4).hex()})
        assert len(found) == 1; return found[0]
    garage = next(m for m in original["methods"] if m["original_id"].endswith("01A83"))
    garage_key = field_at(garage["caller"]["method"]["owner"]["index"], 0x80)
    assert garage_key["type"] == ["primitive",8]
    # The Garage.Setup key comes from the original List<Vehicle> getter context.
    cell = elf.pointer(0x4C85EA8); encoded = elf.unpack("<Q", cell)[0]
    assert encoded & 1 and encoded >> 29 == 6
    spec_index = (encoded & 0x1fffffff) >> 1; spec_address = mr["methodSpecs"]+12*spec_index
    method_index, class_inst, method_inst = elf.unpack("<iii", spec_address); assert method_inst == -1
    arguments = [context["expr"](t) for t in types.inst(class_inst)["arguments"]]
    item = signature(method_index, arguments); assert item["method"]["name"] == "get_Item" and item["return"][0] == "def"
    setup_key = field_at(item["return"][1], 0x10); assert setup_key["type"] == ["primitive",8]
    old = subprocess.check_output(["git","-C",str(REPO),"show","991b0aeb856c18bb09647a491e8cedb68dee5b7a:src/Rewind.Analysis/Recover/LocalOutStringSlotProof.cs"],text=True)
    new = (REPO / "src/Rewind.Analysis/Recover/LocalOutReferenceSlotProof.cs").read_text()
    def physical(s): return s[s.index("    internal static bool Proves("):s.index("\n}\n\npublic sealed")]
    assert physical(old) == physical(new)
    result = {"schema":"mj0-v12-out-class-source-binding/1", "state":"SOURCE_ONLY_NOT_CURRENT_MIR_ADMISSION",
        "logical_session_id":"s_3bff24f94a6f0517dbc7cbba", "source_base":"991b0aeb856c18bb09647a491e8cedb68dee5b7a",
        "counts":{"nominal_original_methods":10,"original_private_word_source_candidates":5,"original_frame_escape_negative_methods":5,
                  "current_matcher_hits":0,"whole_method_acceptances":0,"batch_gate_credit":0},
        "methods":annotations, "exact_original_direct_dependencies":dependencies,
        "original_integer_fields":[garage_key,setup_key],
        "garage_setup_getter_context":{"global":"0x4c85ea8","cell":hex(cell),"cell_raw_hex":elf.raw(cell,8).hex(),
            "method_spec":spec_index,"spec_address":hex(spec_address),"spec_raw_hex":elf.raw(spec_address,12).hex(),
            "signature":item,"native_code_pointer":"not inferred from MethodInfo alone"},
        "physical_storage_proof":{"unchanged":True,"sha256":sha(physical(old).encode())},
        "supersedes":{"receipt":pin(BASE/"rewind-stage7-interface/out-class-source-binding-v12.json"),
            "reason":"Correct descriptive SubVehicleData label to the actual original metadata owner Vehicle.id; raw field rows and all counts/proofs are unchanged.",
            "original_collector":pin(BASE/"rewind-stage7-interface/review_out_class_originals_v12-initial.py")},
        "inputs":[pin(INPUT),pin(BASE/"rewind-stage2-interface/get-model-native-tables-v1.py"),
                  pin(BASE/"rewind-stage2-interface/get-model-native-tables-v1.json"),pin(classifier)],
        "collector":pin(Path(__file__)),
        "limits":["The source candidates are original-native private-slot witnesses, not current rule matches.",
                  "A full native address CFG establishes the recorded dominance; no Rewind matcher/build/test was executed.",
                  "All source receiver/search/ABI/effects/argument/liveness/frame-vote gates remain required.",
                  "Exact generic MethodSpec-to-code gaps in the first evidence are retained; no callees or helpers are removed.",
                  "The other five methods keep the all-frame-address escape rejection; no 16B padding or aggregate-copy exception was added."]}
    OUT.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n")
    print(json.dumps({"output":pin(OUT),"counts":result["counts"],"integer_fields":[(f["owner"]["name"],f["name"],f["type"]) for f in result["original_integer_fields"]]}))
if __name__ == "__main__": main()
