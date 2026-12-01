#!/usr/bin/env python3
"""Freeze one existing B20 gap and its bounded native/CLI evidence. No Rewind/CLR execution."""
import gzip
import hashlib
import importlib.util
import json
import pathlib
import sys

sys.dont_write_bytecode = True
ROOT = pathlib.Path('/data/projects/rewind-v11-arithmetic')
BASE = pathlib.Path('/data/projects/bus-fever/continuation-v11')
ORIGINAL = 'Assembly-CSharp:0x06001EAC'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pin(path):
    data = path.read_bytes()
    return {'path': str(path), 'size': len(data), 'sha256': sha(data)}


def module(path, name, expected=None):
    if expected is not None:
        assert pin(path)['sha256'] == expected
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    sys.modules[name] = loaded
    spec.loader.exec_module(loaded)
    return loaded


def selected(path, predicate):
    found = []
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path, 'rt') as stream:
        for line in stream:
            record = json.loads(line)
            if predicate(record):
                found.append(record)
    assert len(found) == 1
    return found[0]


def main():
    destination = ROOT / 'tests/ManagedStoreSequenceSmoke/native-metadata-static-callers.json'
    assert not destination.exists(), 'frozen evidence is not overwritten'
    parent = BASE / 'rewind-stage2-arithmetic/parametric-reference-static-v1.json'
    prior = json.loads(parent.read_text())
    policy_path = BASE / 'dependency-graph/static-dfs-v11.policy-tasks.jsonl.gz'
    assert pin(policy_path)['sha256'] == '8372a54706f64db3ce829f74089d913be9d0e9b5c2b1da94ebe5f9543313f4de'
    policy = selected(policy_path, lambda r: r.get('original_id') == ORIGINAL)
    census_path = BASE / 'current-b20/structural/candidate-census.jsonl'
    census = selected(census_path, lambda r: r.get('assembly') == 'Assembly-CSharp' and r.get('emitted_token') == '0x06001EAC')
    assert census['identity_sha256'] == 'a462e7d6ecac0530f9c986cc66562933fad7b168b6d06fcc00b1be1d07fa629d'
    assert census['body_sha256'] == '630f9a7f70d42fc5b676c7c83dd851598ad770831c87edace8c69fd13a53d6b3'
    evidence_path = BASE / 'current-b20/export/recovery-evidence.jsonl'
    recovery = selected(evidence_path, lambda r: r.get('assembly') == 'Assembly-CSharp' and int(r.get('metadata_token', '0'), 16) == 0x06001EAC)
    assert recovery['method_index'] == 19399 and recovery['status'] == 'gaps'

    native_tool = ROOT / 'tools/native_disasm.py'
    native = module(native_tool, 'v11_static_native', '6de2726c3bbe51fb20a2de089a6ce9e662aea3bc5161c4237b8379e13dd7de24')
    original_range = policy['current_native_range']
    start, end = (int(original_range[k], 16) for k in ('start', 'end'))
    native_sha, instructions = native.disassemble('/data/projects/bus-fever/inputs/native/libil2cpp.so',
        '/data/projects/rewind/artifacts/bus-batch01/runtimes/linux-x64/native/libcapstone.so', start, end)
    assert native_sha == original_range['mapped_bytes_sha256'] == 'd4a1ba394ac450ca5be49ab5f5c011a9d0fadefae07ee5b620d1184a47a00978'
    assert end - start == 248
    code = b''.join(row[1] for row in instructions)

    cli_tool = BASE / 'tools/bounded_cli_metadata_v1_c1.py'
    cli = module(cli_tool, 'v11_static_cli', '668bf677b6a5d6f63152cae41b984b669ae64022139389b3e4b17933172b0864')
    existing_cil_tool = BASE / 'tools/project_registered_assembly_identity_v11.py'
    cil = module(existing_cil_tool, 'v11_static_cil')
    assembly_pin = prior['assembly_inputs']['Assembly-CSharp']
    data = pathlib.Path(assembly_pin['path']).read_bytes()
    assert len(data) == assembly_pin['size'] and sha(data) == assembly_pin['sha256']
    image = cli.CliImage(data, assembly_pin)
    body = cil.method_code(cli, image, data, 0x1EAC)
    assert sha(body) == 'ac63118ad651d6d9c11c8f769a309da2f2152d0bf5a47d1db47a753e4413a9a2'
    operations = list(cil.cil_operands(cli, body))
    assert any(op == 0x28 and int.from_bytes(arg, 'little') == 0x2B0004FB and
        operations[i + 1][1] == 0x80 and int.from_bytes(operations[i + 1][2], 'little') == 0x0A000FF8
        for i, (_, op, arg) in enumerate(operations[:-1]))
    field = image.field_definition(0x1E7B)
    assert field['name'] == 's_instance' and field['flags'] == 17 and field['signature_hex'] == '061300'
    reference = image.row(10, 0xFF8)
    assert image.string(reference['Name']) == 's_instance' and reference['Class'] & 7 == 4
    parent_type = image.type_specification(reference['Class'] >> 3)
    extraction = pathlib.Path('/data/projects/bus-fever/inputs/extraction-receipt.json')
    extraction_data = json.loads(extraction.read_text())
    original_pins = [{k: r[k] for k in ('role', 'target', 'bytes', 'sha256')}
        for r in extraction_data['outputs'] if r['role'] in ('native', 'metadata')]
    result = {
        'schema': 'mj0-v11-metadata-static-one-method-evidence-v1',
        'mobile_baseline': prior['mobile_baseline'],
        'original_input_pins_reused_from_verified_extraction': original_pins,
        'input_pin_observation': 'Existing full input hashes reused; only the selected native range and current B20 DLL hash were freshly checked.',
        'inputs': {'extraction_receipt': pin(extraction), 'prior_stage2_receipt': pin(parent), 'policy': pin(policy_path),
            'census_pin_reused': next(r for r in prior['inputs'] if r['path'] == str(census_path)),
            'assembly': assembly_pin, 'cli_reader': pin(cli_tool), 'existing_cil_reader': pin(existing_cil_tool), 'native_reader': pin(native_tool)},
        'original': {'id': ORIGINAL, 'method_index': 19399, 'policy': policy, 'census': census,
            'native': {'start': start, 'end': end, 'bytes_hex': code.hex(), 'sha256': native_sha,
                'instructions': [{'pc': hex(pc), 'bytes': word.hex(), 'op': op, 'operands': args} for pc, word, op, args in instructions]},
            'existing_cil': {'bytes_hex': body.hex(), 'sha256': sha(body), 'retained_call': '0x2B0004FB',
                'retained_static_store': '0x0A000FF8', 'field': field, 'exact_static_owner_typespec': parent_type,
                'unresolved_markers_unchanged': census['markers']},
            'recovery_native_binding': {'path': str(evidence_path), 'assembly': recovery['assembly'],
                'token': recovery['metadata_token'], 'method_index': recovery['method_index'], 'native_range': recovery['native_range']}},
        'interpretation': 'The B20 store already exists. A new proof may consume only the mark-only barrier after exact immutable metadata reloads; no live initializer, branch, ordinary read/store or physical return may be hidden.',
        'source_rule_executed': False, 'Rewind_model_loaded': False, 'CLR_loaded': False,
        'build_test_export_editor': False, 'new_rule_matches_verified': 0, 'whole_methods_verified': 0, 'repair_credit': 0,
    }
    destination.write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'created': pin(destination), 'original': ORIGINAL, 'native_bytes': len(code),
        'new_rule_matches_verified': 0, 'repair_credit': 0}, ensure_ascii=False))


if __name__ == '__main__':
    main()
