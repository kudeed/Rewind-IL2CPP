#!/usr/bin/env python3
"""Join frozen B20/policy evidence; inspect only selected bounded original ranges.

This is a static inventory, not a Rewind run, rule-match census or pass claim.
It never loads a CLR assembly, starts an Editor or writes a source/input DLL.
"""
import collections
import gzip
import hashlib
import importlib.util
import json
import pathlib
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = pathlib.Path('/data/projects/bus-fever/continuation-v11')
WORKTREE = pathlib.Path('/data/projects/rewind-v11-arithmetic')
DEST = ROOT / 'rewind-stage2-arithmetic'
READERS = ROOT / 'tools/bounded_cli_metadata_v1_c1.py'
DLLS = ROOT / 'current-b20/export/assemblies'
POLICY = ROOT / 'dependency-graph/static-dfs-v11.policy-tasks.jsonl.gz'
SUMMARY = ROOT / 'dependency-graph/static-dfs-v11.policy-summary.json'
CENSUS = ROOT / 'current-b20/structural/candidate-census.jsonl'
OLD = WORKTREE / 'docs/checkpoints/mj0-v11-arithmetic-original-methods-20261201.json'
SAMPLES = {
    'Assembly-CSharp:0x06001E65', 'Assembly-CSharp:0x06001EAB',
    'Assembly-CSharp:0x06001EAE', 'Assembly-CSharp:0x06001EAF',
    'Assembly-CSharp:0x06001EB3', 'R3:0x0600006E',
    'SolitarySpark.Runtime:0x060000CE', 'SolitarySpark.Saver:0x06000066',
    'SolitarySpark.Saver:0x060000F2', 'SolitarySpark.Saver:0x060000F3',
}


def pin(path):
    h = hashlib.sha256()
    with path.open('rb') as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b''):
            h.update(chunk)
    return {'path': str(path), 'size': path.stat().st_size, 'sha256': h.hexdigest()}


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


reader = module('bounded_existing_cli', READERS)
disasm = module('existing_native_disasm', WORKTREE / 'tools/native_disasm.py')
images = {}
image_pins = {}


def image(name):
    if name not in images:
        path = DLLS / (name + '.dll')
        reference = pin(path)
        images[name] = reader.CliImage(path.read_bytes(), reference)
        image_pins[name] = reference
    return images[name]


def resolve(im, token):
    token = int(token, 16) if isinstance(token, str) else token
    table, rid = token >> 24, token & 0xffffff
    if table == 2:
        return im, rid
    if table != 1:
        raise ValueError('expected named type token')
    reference = im.type_reference(rid)
    scope = int(reference['resolution_scope_token'], 16)
    name = (reference['namespace'] + '.' if reference['namespace'] else '') + reference['name']
    if scope >> 24 == 35:
        target = image(im.assembly_identity(scope & 0xffffff)['name'])
    elif scope >> 24 == 1:
        target, parent = resolve(im, scope)
        name = target.type_name(parent) + '/' + reference['name']
    elif scope >> 24 == 0:
        target = im
    else:
        raise ValueError('unsupported external type scope')
    return target, target.names[name]


def parent(im, token, arguments):
    token = int(token, 16)
    if token >> 24 == 27:
        sig = im.type_specification(token & 0xffffff)['signature']
        if sig['kind'] != 'generic_instance':
            raise ValueError('non-generic TypeSpec base')
        target, rid = resolve(im, sig['definition_token'])
        return target, rid, [(im, a, arguments) for a in sig['arguments']]
    target, rid = resolve(im, token)
    return target, rid, []


def reference(sig):
    return (sig['kind'] in ('class', 'szarray', 'array') or
            sig['kind'] == 'generic_instance' and not sig['value_type'] or
            sig['kind'] == 'primitive' and sig['element_type'] in (14, 28))


def stable(im, sig, arguments, active, depth):
    if depth >= 16:
        return False, ['signature_depth_bound']
    if reference(sig):
        return True, []
    if sig['kind'] == 'primitive':
        return sig['element_type'] in (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 24, 25), []
    if sig['kind'] == 'type_parameter':
        position = sig['position']
        if position < len(arguments):
            return stable(*arguments[position], active, depth + 1)
        return False, ['bare_open_type_parameter']
    if sig['kind'] == 'valuetype':
        target, rid = resolve(im, sig['type_token'])
        return layout(target, rid, [], active, depth + 1)
    if sig['kind'] == 'generic_instance' and sig['value_type']:
        target, rid = resolve(im, sig['definition_token'])
        return layout(target, rid, [(im, a, arguments) for a in sig['arguments']], active, depth + 1)
    return False, ['unsupported_size_signature_' + sig['kind']]


def layout(im, rid, arguments, active, depth):
    identity = (im.assembly['name'], rid)
    if depth >= 16 or identity in active:
        return False, ['recursive_or_deep_value_layout']
    active = active | {identity}
    definition = im.type_definition(rid)
    if definition['flags'] & 0x20 or definition['flags'] & 0x18 == 0x10:
        return False, ['interface_or_explicit_layout']
    failures = []
    if definition['extends_token']:
        target, parent_rid, parent_args = parent(im, definition['extends_token'], arguments)
        # ValueType/Enum are metadata roots, not an inherited boxed header.
        if target.type_name(parent_rid) not in ('System.ValueType', 'System.Enum'):
            ok, why = layout(target, parent_rid, parent_args, active, depth + 1)
            if not ok:
                failures += ['base:' + item for item in why]
    for field in range(*im.field_lists[rid]):
        field = im.field_definition(field)
        if field['flags'] & 0x10:
            continue
        ok, why = stable(im, field['signature'], arguments, active, depth + 1)
        if not ok:
            failures += [field['name'] + ':' + item for item in (why or ['unknown_fixed_size'])]
    return not failures, failures


def type_contract(assembly, name):
    im = image(assembly)
    rid = im.names[name]
    definition = im.type_definition(rid)
    fields = [im.field_definition(i) for i in range(*im.field_lists[rid])]
    base_name = None
    if definition['extends_token']:
        base, parent_rid, _ = parent(im, definition['extends_token'], [])
        base_name = base.type_name(parent_rid)
    is_class = base_name not in ('System.ValueType', 'System.Enum') and not definition['flags'] & 0x20
    try:
        independent, failures = layout(im, rid, [], set(), 0)
    except (ValueError, KeyError, reader.UnsupportedMetadata) as error:
        independent, failures = False, ['bounded_reader_unresolved:' + str(error)]
    return {'definition': definition, 'fields': fields, 'direct_base_name': base_name,
            'reference_owner': is_class, 'signature_sizes_independent_of_open_parameters': independent,
            'static_classification_failures': failures,
            'native_offsets_proved_by_this_classifier': False,
            'qualification': 'CLI signature screen only; new source independently requires exact native layout, source binding and same-block adjacent effect'}


def main():
    assert pin(POLICY)['sha256'] == '8372a54706f64db3ce829f74089d913be9d0e9b5c2b1da94ebe5f9543313f4de'
    prior = {r['identity'] for r in json.loads(OLD.read_text())['original_methods']}
    exact = set(json.loads(SUMMARY.read_text())['next_candidate_original_ids'])
    tasks = {}
    for line in gzip.open(POLICY, 'rt'):
        row = json.loads(line)
        if (row.get('original_id') and row['original_id'] not in prior and
            row.get('policy_group') != 'SDK_function_defer' and
            'runtime helper WriteBarrier not translated' in row.get('problems', [])):
            assert row['emitted_id'] not in tasks
            tasks[row['emitted_id']] = row
    candidates, types = [], {}
    for line in CENSUS.open():
        census = json.loads(line)
        if census.get('record_type') != 'method':
            continue
        row = tasks.get(census['assembly'] + ':' + census['emitted_token'])
        if row is None or not census['identity']['type_generic_parameters']:
            continue
        markers = [m for m in census['markers'] if m.get('kind') == 'Effect' and
                   m.get('message', '').startswith('__WriteBarrier(&this.')]
        if not markers:
            continue
        name = census['identity']['declaring_type']
        key = census['assembly'] + ':' + name
        if key not in types:
            types[key] = type_contract(census['assembly'], name)
        contract = types[key]
        direct = {f['name']: f for f in contract['fields'] if not f['flags'] & 0x10 and reference(f['signature'])}
        targeted = [m for m in markers if m['message'][len('__WriteBarrier(&this.'):-1] in direct]
        eligible = bool(contract['reference_owner'] and contract['signature_sizes_independent_of_open_parameters'] and targeted)
        candidate = {k: row.get(k) for k in ('original_id', 'emitted_id', 'method', 'policy_group',
                     'reachability', 'current_native_range', 'problems', 'policy_parent')}
        candidate.update({'current_policy_exact_candidate': row['original_id'] in exact,
            'type_contract_key': key, 'frozen_body_sha256': census['body_sha256'],
            'existing_barrier_effect_markers': markers, 'direct_reference_field_markers': targeted,
            'metadata_shape_candidate': eligible, 'new_rule_match_verified': False,
            'whole_method_verified': False, 'repair_credit': 0,
            'status': 'STATIC_SIGNATURE_CANDIDATE_UNVALIDATED' if eligible else 'OUTSIDE_OR_UNPROVED_FOR_THIS_NARROW_RULE'})
        candidates.append(candidate)
    assert len(candidates) == len({c['original_id'] for c in candidates})
    assert not prior.intersection(c['original_id'] for c in candidates)
    native = []
    for row in candidates:
        if row['original_id'] not in SAMPLES:
            continue
        ran = row['current_native_range']; start, end = int(ran['start'], 16), int(ran['end'], 16)
        digest, instructions = disasm.disassemble('/data/projects/bus-fever/inputs/native/libil2cpp.so',
            '/data/projects/rewind/artifacts/bus-batch01/runtimes/linux-x64/native/libcapstone.so', start, end)
        assert digest == ran['mapped_bytes_sha256']
        native.append({'original_id': row['original_id'], 'native_range': ran,
            'instructions': [{'address': hex(pc), 'bytes': data.hex(), 'mnemonic': op, 'operands': operands}
                             for pc, data, op, operands in instructions],
            'qualification': 'original bytes and native operations inspected; no new HIR reconstruction or rule execution'})
    assert {r['original_id'] for r in native} == SAMPLES
    eligible = [r for r in candidates if r['metadata_shape_candidate']]
    report = {'schema': 'mj0-v11-stage2-parametric-reference-static-v1',
        'mobile_baseline': {'game': 'Bus Fever Party', 'version': '1.3.6', 'version_code': 69,
                            'architecture': 'Android ARM64', 'unity': '2022.3.62f2c1'},
        'source_base': '231df3bfc53fb11a02588f243a0accc7b0a3c5a6',
        'source_head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=WORKTREE, text=True).strip(),
        'inputs': [pin(p) for p in (POLICY, SUMMARY, CENSUS, OLD, READERS, WORKTREE / 'tools/native_disasm.py')],
        'source_files': [pin(WORKTREE / 'src/Rewind.Analysis/Recover' / name) for name in
            ('ParametricReferenceFieldLayout.cs', 'ManagedParametricReferenceStoreBarrierProof.cs',
             'HirBuilder.ManagedRetainedReferenceStore.cs', 'ManagedStoreBarrierProof.cs')],
        'assembly_inputs': image_pins,
        'counts': {'distinct_original_surface': len(candidates), 'metadata_shape_candidates': len(eligible),
            'metadata_shape_policy_exact_candidates': sum(r['current_policy_exact_candidate'] for r in eligible),
            'metadata_shape_by_policy': dict(collections.Counter(r['policy_group'] for r in eligible)),
            'metadata_shape_by_reachability': dict(collections.Counter(r['reachability'] for r in eligible)),
            'original_native_samples': len(native), 'prior27_recounted': 0,
            'new_rule_matches_verified': 0, 'whole_method_passes': 0, 'repair_credit': 0},
        'qualification': 'Static inventory only. Surface, signature eligibility and native samples are not completed methods. No Rewind build/test/export or Editor started.',
        'types': types, 'original_methods': candidates, 'native_samples': native}
    DEST.mkdir(parents=True, exist_ok=True)
    output = DEST / 'parametric-reference-static-v1.json'
    with output.open('x') as handle:
        json.dump(report, handle, ensure_ascii=False, indent=2)
        handle.write('\n')
    print(json.dumps({'output': pin(output), 'counts': report['counts']}, ensure_ascii=False))


if __name__ == '__main__':
    main()
