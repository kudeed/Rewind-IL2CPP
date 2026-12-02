#!/usr/bin/env python3
"""Additional original-only return-carrier bindings for the existing aggregate-reference source rule."""
from pathlib import Path
import ast, collections, hashlib, json, re, struct
ROOT=Path(__file__).resolve().parents[1]
PARENT=ROOT/'tools/collect_aggregate_reference_original_v12.py'
FIRST=ROOT/'docs/checkpoints/mj0-v12-aggregate-reference-original-20261202.json'
OUT=ROOT/'docs/checkpoints/mj0-v12-aggregate-reference-return-original-20261202.json'
def sha(data):return hashlib.sha256(data).hexdigest()
source=PARENT.read_text()
assert sha(source.encode())=='e4000c7ed04c30255502b7148748a81de498b720ee7ffc081cd324879900c8b1'
# Reuse the fixed reader's setup/functions, but do not execute its final parameter
# collector or overwrite that frozen receipt. The AST boundary is explicit and pinned.
tree=ast.parse(source)
cut=next(i for i,n in enumerate(tree.body) if isinstance(n,ast.Assign) and
    any(isinstance(t,ast.Name) and t.id=='rows' for t in n.targets))
ns={'__file__':str(PARENT),'__name__':'frozen_original_abi_reader'}
exec(compile(ast.Module(body=tree.body[:cut],type_ignores=[]),str(PARENT),'exec'),ns)
e,md,ty,layout,modules=ns['e'],ns['md'],ns['ty'],ns['layout'],ns['modules']
disassemble=ns['disassemble'];pin=ns['pin'];key=ns['key'];regname=ns['regname']
first=json.loads(FIRST.read_text());prior=set(ns['excluded']);first_ids=set(first['selection']['source_bound_ids'])
all_evidence=[];surface=[];instructions={};targets=set()
with ns['EVIDENCE'].open() as f:
    for line in f:
        row=json.loads(line);all_evidence.append(row)
        if 'a reference used as a number' in row.get('problems',[]):surface.append(row)
evidence_by_index={r['method_index']:r for r in all_evidence if 'method_index' in r}
for row in surface:
    native=row['native_range'];start,end=int(native['start'],16),int(native['end'],16)
    if end-start>65536:continue
    digest,ins=disassemble(str(ns['rd']['SO']),str(ns['CAPSTONE']),start,end)
    assert digest==native['mapped_bytes_sha256'];instructions[key(row)]=ins
    targets.update(int(op.lstrip('#'),0) for pc,raw,mn,op in ins if mn=='bl')
byaddr=collections.defaultdict(list);zero_slots=[];mapped_slots=0;binding_digest=hashlib.sha256()
for image in md.images:
    module=modules[image['name']][1]
    for ti in range(image['type_start'],image['type_start']+image['type_count']):
        td=struct.unpack_from('<7iI8i8HII',md.data,md.sections[19][0]+88*ti)
        for mi in range(td[9],td[9]+td[16]):
            at=md.sections[5][0]+36*mi
            methodrow=struct.unpack_from('<iiiIiiIHHHH',md.data,at);rid=methodrow[6]&0xFFFFFF
            assert 1<=rid<=module['methodPointerCount']
            slot=module['methodPointers']+8*(rid-1)
            if e.mapped(slot,8):pointer=e.pointer(slot);mapped_slots+=1
            else:
                # The ELF memory-only tail has an initial zero word and no relocation.
                # Do not invent a file-backed pointer or silently ignore an unknown slot.
                loads=[p for p in e.loads if p[3]+p[5]<=slot and slot+8<=p[3]+p[6]]
                assert slot not in e.relocations and len(loads)==1
                pointer=0
                zero_slots.append({'image':image['name'],'method_index':mi,'token':hex(methodrow[6]),
                    'slot':hex(slot),'load_virtual_address':hex(loads[0][3]),
                    'load_file_size':loads[0][5],'load_memory_size':loads[0][6],'relocation':None})
            binding_digest.update(struct.pack('<IIQQ',mi,methodrow[6],slot,pointer))
            if pointer in targets:byaddr[pointer].append((mi,methodrow,td,slot))
callees={}
for pointer,aliases in byaddr.items():
    if len(aliases)!=1:continue
    mi,row,td,slot=aliases[0]
    if row[5]!=-1 or td[6]!=-1:continue
    returned=ty.at_index(row[2]);held=layout(returned)
    if held is None or not 8<held['size']<=16:continue
    if any(x['type']['kind_code'] in [12,13] for x in held['leaves']):continue
    refs=[]
    for leaf in held['leaves']:
        lo=leaf['offset']
        overlap=[x for x in held['leaves'] if x['offset']<lo+8 and x['offset']+x['size']>lo]
        if leaf['reference'] and leaf['size']==8 and lo%8==0 and len(overlap)==1:refs.append(leaf)
    if not refs:continue
    original=md.method(mi)
    native=evidence_by_index.get(mi,{}).get('native_range')
    if native is None or int(native['start'],16)!=pointer:continue
    body=e.raw(pointer,int(native['end'],16)-pointer)
    assert sha(body)==native['mapped_bytes_sha256']
    callees[pointer]={'original_method':original,'return_type':ns['brief'](returned),
        'return_aggregate_definition_index':held['original_type']['index'],
        'return_aggregate_size':held['size'],'reference_words':refs,'module_pointer_slot':hex(slot),
        'module_pointer_value':hex(pointer),'native_range':native,
        'unique_original_method_pointer_aliases':1}
def return_observations(ins,carriers,seeds):
    bypc={x[0]:x for x in ins};states={ins[0][0]:{}};work=[ins[0][0]];found={}
    steps=0
    while work:
        pc=work.pop();steps+=1
        assert steps<=len(ins)*200, 'original return-carrier alias dataflow did not converge'
        _,raw,mn,op=bypc[pc];state=dict(states[pc]);ops=[x.strip() for x in op.split(',')]
        base=re.search(r'\[(x\d+)(?:,\s*#(-?(?:0x)?[0-9a-f]+))?',op)
        if base and base.group(1) in state and mn.startswith(('ld','st')):
            index=state[base.group(1)]
            found[(pc,'memory',index)]={'pc':hex(pc),'bytes':raw.hex(),'mnemonic':mn,'operands':op,
                'carrier_index':index,'kind':'original_return_reference_memory_base','base':base.group(1),
                'offset':int(base.group(2) or '0',0)}
        if mn in ('cbz','cbnz') and ops[0].startswith('x') and regname(ops[0]) in state:
            index=state[regname(ops[0])]
            found[(pc,'null',index)]={'pc':hex(pc),'bytes':raw.hex(),'mnemonic':mn,'operands':op,
                'carrier_index':index,'kind':'original_return_reference_zero_test','base':ops[0]}
        if mn=='add' and len(ops)==3 and ops[0].startswith('x') and ops[1].startswith('x') and ops[2].startswith('#') and regname(ops[1]) in state:
            index=state[regname(ops[1])]
            found[(pc,'address',index)]={'pc':hex(pc),'bytes':raw.hex(),'mnemonic':mn,'operands':op,
                'carrier_index':index,'kind':'original_return_reference_constant_address','base':ops[1],
                'offset':int(ops[2][1:],0)}
        if mn in ('bl','blr'):
            for i in range(19):state.pop(f'x{i}',None)
            state.pop('x30',None)
            if pc in seeds:state.update(seeds[pc])
        elif mn=='mov' and len(ops)==2:
            dst,src=regname(ops[0]),regname(ops[1])
            if dst:
                if ops[0].startswith('x') and ops[1].startswith('x') and src in state:state[dst]=state[src]
                else:state.pop(dst,None)
        elif mn.startswith('st'):
            if base and ('!' in op or re.search(r'\],',op)):state.pop(base.group(1),None)
        elif mn.startswith('ld'):
            for v in ops[:2 if mn.startswith('ldp') else 1]:
                dst=regname(v)
                if dst:state.pop(dst,None)
            if base and ('!' in op or re.search(r'\],',op)):state.pop(base.group(1),None)
        elif mn not in ('cmp','cmn','tst','ccmp','ccmn','ret','b','br','nop','hint') and not mn.startswith(('b.','cb','tb')):
            if ops:
                dst=regname(ops[0])
                if dst:state.pop(dst,None)
        succ=[]
        if mn in ('ret','br'):pass
        elif mn=='b':
            target=int(ops[-1].lstrip('#'),0)
            if target in bypc:succ=[target]
        elif mn.startswith(('b.','cb','tb')):
            target=int(ops[-1].lstrip('#'),0);succ=[p for p in [pc+4,target] if p in bypc]
        elif pc+4 in bypc:succ=[pc+4]
        for q in succ:
            if q not in states:states[q]=dict(state);work.append(q)
            else:
                common={k:v for k,v in states[q].items() if state.get(k)==v}
                if common!=states[q]:states[q]=common;work.append(q)
    return sorted([v for v in found.values() if states[int(v['pc'],16)].get(v['base'])==v['carrier_index']],
        key=lambda x:(int(x['pc'],16),x['kind']))
records=[];overlaps=[]
for row in surface:
    ident=key(row);ins=instructions.get(ident)
    if not ins:continue
    carriers=[];seeds={}
    for pc,raw,mn,op in ins:
        if mn!='bl':continue
        target=int(op.lstrip('#'),0);callee=callees.get(target)
        if callee is None:continue
        seed={}
        for leaf in callee['reference_words']:
            register='x'+str(leaf['offset']//8);index=len(carriers)
            carriers.append({'call_pc':hex(pc),'call_bytes':raw.hex(),'callee':hex(target),
                'register':register,'field_path':leaf['field_path'],'reference_type':leaf['type'],
                'word_offset':leaf['offset'],'original_callee_method_index':callee['original_method']['index']})
            seed[register]=index
        seeds[pc]=seed
    if not carriers:continue
    method=md.method(row['method_index']);assert method['owner']['image']==row['image']
    assert int(method['token'],16)==int(row['metadata_token'],16)
    module=modules[row['image']][1];slot=module['methodPointers']+8*((int(method['token'],16)&0xFFFFFF)-1)
    if e.pointer(slot)!=int(row['native_range']['start'],16):continue
    obs=return_observations(ins,carriers,seeds)
    policy=ns['policy'].get(ident,{})
    overlap='historical' if ident in prior else 'current_parameter_batch' if ident in first_ids else None
    if overlap:overlaps.append({'original_id':ident,'reason':overlap})
    body=e.raw(int(row['native_range']['start'],16),int(row['native_range']['end'],16)-int(row['native_range']['start'],16))
    records.append({'original_id':ident,'original_method':method,'display_name':row['declaring_type']+'::'+row['method_name'],
        'original_caller_module_pointer_slot':hex(slot),'native_range':row['native_range'],
        'native_bytes':len(body),'native_sha256':sha(body),'native_hex':body.hex(),
        'return_reference_carriers':carriers,'native_reference_observations':obs,'all_b20_problems':row['problems'],
        'deduplication_overlap':overlap,'new_source_bound_candidate':bool(obs) and overlap is None,
        'policy':{'policy_group':policy.get('policy_group'),'reachability':policy.get('reachability'),
            'policy_safe_direct_reached':policy.get('policy_safe_direct_reached',False)},
        'status':'original direct-callee and downstream reference use bound; no postpatch match or whole-method acceptance' if obs else
            'original return signature only; no downstream reference use proved'})
new_ids=[x['original_id'] for x in records if x['new_source_bound_candidate']]
union=sorted(first_ids|set(new_ids))
result={'schema':'mj0-v12-aggregate-reference-return-original-v1','state':'SOURCE_ONLY_ORIGINAL_RETURN_CARRIER_BINDING',
    'logical_session_id':'s_3bff24f94a6f0517dbc7cbba','source_rule_commit':'e28fa72eb5f15027ebd3c609009808deb371c204',
    'source_rule_changed_for_this_increment':False,'mobile_baseline':first['mobile_baseline'],
    'first_frozen_receipt':pin(FIRST),'readers':[pin(Path(__file__)),pin(PARENT),pin(ns['READER']),pin(ns['SAVED'])],
    'original_input_pins':first['inputs'],
    'original_code_pointer_scan':{'mapped_slots':mapped_slots,'zero_fill_slots':zero_slots,
        'tuple_format':'little-endian uint32 original method index, uint32 token, uint64 slot, uint64 initial pointer',
        'all_slot_bindings_sha256':binding_digest.hexdigest(),'shared_pointer_targets_not_admitted':sum(len(v)>1 for v in byaddr.values())},
    'selection':{'original_surface':len(surface),'unique_nongeneric_aggregate_return_callees':len(callees),
        'candidate_callers':len(records),'callers_with_downstream_reference_observations':sum(bool(x['native_reference_observations']) for x in records),
        'new_original_ids':new_ids,'new_source_bound_candidates':len(new_ids),'overlaps_not_recounted':overlaps,
        'combined_parameter_return_distinct_original_ids':union,'combined_distinct_source_bound_candidates':len(union),
        'combined_historical_exclusion_intersection':sorted(set(union)&prior),
        'exact_policy_new':sum(x['policy']['policy_safe_direct_reached'] for x in records if x['new_source_bound_candidate'])},
    'original_callees':{hex(k):v for k,v in callees.items()},
    'return_type_layouts':{str(k):v for k,v in ns['cache'].items() if any(c['return_aggregate_definition_index']==k for c in callees.values())},
    'original_callers':records,
    'validation':{'Rewind_build':False,'Rewind_test':False,'Rewind_matcher':False,'Rewind_export':False,
        'postpatch_MIR_or_HIR_observed':False,'whole_methods_accepted':0,'batch300_gate_credit':0},
    'limits':['Only unique original module function pointers for nongeneric callees with original non-HFA 9..16-byte return layouts.',
        'No propagation through native memory copies, unknown call results, ambiguous callees, branch-disagreeing aliases or generic MethodSpec returns.',
        'Each returned reference is seeded only after the exact original BL and is killed by original caller-saved clobbers.',
        'Local native usage/provenance is not evidence that all original diagnostics or gameplay semantics have been repaired.',
        'The prior 197 exclusions are preserved; unlisted pre-v11 history is still not claimed complete.']}
assert not OUT.exists(),'frozen evidence is never overwritten'
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'path':str(OUT),'bytes':OUT.stat().st_size,'sha256':sha(OUT.read_bytes()),'selection':result['selection'],
    'native_reference_observations':sum(len(x['native_reference_observations']) for x in records)},indent=2))
