#!/usr/bin/env python3
"""Read the already-frozen original ABI and native bytes; never run Rewind or a rule matcher."""
from pathlib import Path
import collections, gzip, hashlib, json, re, runpy, struct, sys
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
BASE = Path('/data/projects/bus-fever/continuation-v11')
SAVED = BASE/'rewind-stage2-interface/get-model-native-tables-v1.json'
READER = BASE/'rewind-stage2-interface/get-model-native-tables-v1.py'
EVIDENCE = BASE/'current-b20/export/recovery-evidence.jsonl'
POLICY = BASE/'dependency-graph/static-dfs-v11.policy-tasks.jsonl.gz'
CAPSTONE = Path('/data/projects/rewind/artifacts/bus-seed/runtimes/linux-x64/native/libcapstone.so')
OUT = ROOT/'docs/checkpoints/mj0-v12-aggregate-reference-original-20261202.json'
def sha(data): return hashlib.sha256(data).hexdigest()
def pin(path):
    data=path.read_bytes()
    return {'path':str(path),'bytes':len(data),'sha256':sha(data)}
def key(row): return row['assembly']+':0x'+format(int(row['metadata_token'],16),'08X')
rd=runpy.run_path(str(READER)); e=rd['Elf'](rd['SO']); md=rd['Metadata'](rd['MD'])
saved=json.loads(SAVED.read_text())
mr=e.words(int(saved['metadata_registration']['address'],16),rd['MR_NAMES'])
cr=e.words(int(saved['code_registration']['address'],16),rd['CR_NAMES'])
assert mr==saved['metadata_registration']['words'] and cr==saved['code_registration']['words']
ty=rd['Types'](e,md,mr)
modules={}
for i in range(cr['codeGenModulesCount']):
    va=e.pointer(cr['codeGenModules']+8*i); row=e.words(va,rd['MODULE_NAMES'])
    modules[e.text(row['moduleName'])]=(va,row)
disassemble=runpy.run_path(str(ROOT/'tools/native_disasm.py'))['disassemble']
policy={}
with gzip.open(POLICY,'rt') as f:
    for line in f:
        row=json.loads(line)
        if row.get('kind')=='task':policy[row['original_id']]=row
exclude_path=ROOT/'docs/checkpoints/mj0-v11-stage5-prior-original-exclusions-20261202.json'
excluded=set(json.loads(exclude_path.read_text())['original_ids'])
excluded.update(['Assembly-CSharp:0x06001012','Assembly-CSharp:0x06001FC3'])
cache={}
def brief(t):
    definition=t.get('definition')
    return {'kind_code':t['kind_code'],'kind':t['kind'],'byref':t['byref'],
        'registered_type_index':t.get('registered_type_index'),'address':t['address'],
        'bits':t['bits'],'definition':definition}
def layout(t,depth=0):
    # Only the nongeneric sequential original definition closure is used in this batch.
    de=t.get('definition')
    if t['byref'] or de is None or not de['is_value_type'] or de['generic_container']!=-1 or depth>6:return None
    index=de['index']
    if index in cache:return cache[index]
    raw=struct.unpack_from('<7iI8i8HII',md.data,de['row_offset'])
    if de['flags']&0x18==0x10:return None
    ptr=e.pointer(mr['typeDefinitionsSizes']+8*index);sz=e.unpack('<4i',ptr);size=sz[0]-16
    if size<=0 or size>256:return None
    offset_ptr=e.pointer(mr['fieldOffsets']+8*index)
    leaves=[];fields=[]
    primitive={2:1,3:2,4:1,5:1,6:2,7:2,8:4,9:4,10:8,11:8,12:4,13:8,24:8,25:8}
    for j in range(raw[18]):
        fi=raw[8]+j;at=md.sections[11][0]+12*fi
        name,ti,token=struct.unpack_from('<iiI',md.data,at)
        ft=ty.at_index(ti);attrs=int(ft['bits'],16)&0xFFFF
        if attrs&0x10:continue
        off=e.unpack('<i',offset_ptr+4*j)[0]-16
        f={'name':md.string(name),'token':f'0x{token:08X}','definition_index':fi,'type':brief(ft),
            'offset':off,'original_offset':off+16,'row_offset':at,'row_sha256':sha(md.data[at:at+12])}
        fields.append(f)
        ref=not ft['byref'] and (ft['kind_code'] in [14,18,20,28,29] or
            ft['kind_code']==21 and not ft['generic_class']['definition_type']['definition']['is_value_type'])
        if ref: sub=[{'offset':off,'size':8,'reference':True,'field_path':[f['name']],'type':brief(ft)}]
        elif ft['kind_code'] in primitive: sub=[{'offset':off,'size':primitive[ft['kind_code']],'reference':False,'field_path':[f['name']],'type':brief(ft)}]
        elif ft['kind_code']==17:
            nested=layout(ft,depth+1)
            if nested is None:return None
            sub=[dict(x,offset=x['offset']+off,field_path=[f['name']]+x['field_path']) for x in nested['leaves']]
        else:return None
        leaves.extend(sub)
    intervals=[]
    for leaf in leaves:
        lo,hi=leaf['offset'],leaf['offset']+leaf['size']
        if lo<0 or hi>size or any(lo<b and a<hi for a,b in intervals):return None
        intervals.append((lo,hi))
    result={'original_type':de,'size':size,'raw_type_sizes':sz,'size_pointer':f'0x{ptr:X}',
        'field_offsets_pointer':f'0x{offset_ptr:X}','fields':fields,'leaves':leaves}
    cache[index]=result
    return result
def carriers(method):
    raw=struct.unpack_from('<iiiIiiIHHHH',md.data,method['row_offset'])
    nr=0 if raw[7]&0x10 else 1
    result=[];pars=[]
    for p in range(raw[-1]):
        at=md.sections[10][0]+12*(raw[4]+p);name,token,ti=struct.unpack_from('<iIi',md.data,at);t=ty.at_index(ti)
        pa={'index':p,'name':md.string(name),'token':f'0x{token:08X}','row_offset':at,
            'row_sha256':sha(md.data[at:at+12]),'type':brief(t)}
        pars.append(pa)
        if not t['byref'] and t['kind_code'] in [12,13]:continue
        l=layout(t)
        if l is not None and l['size']<=16:
            # These selected layouts contain integer/reference words, never HFA fields.
            if any(x['type']['kind_code'] in [12,13] for x in l['leaves']):return [],pars
            words=(l['size']+7)//8
            if nr+words>8:return [],pars
            for x in l['leaves']:
                word=x['offset']//8;lo=8*word
                same=[v for v in l['leaves'] if v['offset']<lo+8 and v['offset']+v['size']>lo]
                if x['reference'] and x['size']==8 and x['offset']==lo and len(same)==1:
                    result.append({'register':f'x{nr+word}','parameter':p,'parameter_name':pa['name'],
                        'word_offset':lo,'field_path':x['field_path'],'reference_type':x['type'],
                        'aggregate_definition_index':l['original_type']['index'],'aggregate_size':l['size']})
            nr+=words
        else:
            # A non-HFA aggregate >16 bytes is an indirect argument; other scalar parameters use one GPR.
            nr+=1
    return result,pars
def regname(value):
    m=re.fullmatch(r'[xw](\d+)',value.strip())
    return 'x'+m.group(1) if m else None
def observations(ins,carry):
    """Conservative original-code alias dataflow; calls clobber caller GPRs, joins intersect identities."""
    bypc={v[0]:v for v in ins};states={ins[0][0]:{c['register']:i for i,c in enumerate(carry)}};work=[ins[0][0]]
    found={};maxsteps=len(ins)*100;steps=0
    while work:
        pc=work.pop();steps+=1
        assert steps<=maxsteps, 'native alias analysis did not converge'
        _,raw,mn,op=bypc[pc];state=dict(states[pc]);ops=[x.strip() for x in op.split(',')]
        base=re.search(r'\[(x\d+)(?:,\s*#(-?(?:0x)?[0-9a-f]+))?',op)
        if base and base.group(1) in state and mn.startswith(('ld','st')):
            idx=state[base.group(1)];off=int(base.group(2) or '0',0)
            found[(pc,'memory',idx)]={'pc':f'0x{pc:X}','bytes':raw.hex(),'mnemonic':mn,'operands':op,
                'carrier_index':idx,'kind':'native_reference_memory_base','base':base.group(1),'offset':off}
        if mn in ('cbz','cbnz') and regname(ops[0]) in state and ops[0].startswith('x'):
            idx=state[regname(ops[0])]
            found[(pc,'null',idx)]={'pc':f'0x{pc:X}','bytes':raw.hex(),'mnemonic':mn,'operands':op,
                'carrier_index':idx,'kind':'native_full_reference_zero_test'}
        if mn=='add' and len(ops)==3 and regname(ops[1]) in state and ops[0].startswith('x') and ops[1].startswith('x') and ops[2].startswith('#'):
            idx=state[regname(ops[1])]
            found[(pc,'address',idx)]={'pc':f'0x{pc:X}','bytes':raw.hex(),'mnemonic':mn,'operands':op,
                'carrier_index':idx,'kind':'native_reference_constant_address','offset':int(ops[2][1:],0)}
        if mn in ('bl','blr'):
            for i in range(19):state.pop(f'x{i}',None)
            state.pop('x30',None)
        elif mn=='mov' and len(ops)==2:
            dst=regname(ops[0]);src=regname(ops[1])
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
            target=int(ops[-1].lstrip('#'),0)
            succ=[x for x in [pc+4,target] if x in bypc]
        elif pc+4 in bypc:succ=[pc+4]
        for q in succ:
            if q not in states:states[q]=dict(state);work.append(q)
            else:
                common={k:v for k,v in states[q].items() if state.get(k)==v}
                if common!=states[q]:states[q]=common;work.append(q)
    # Recheck each retained observation against final meet states. A later CFG edge cannot leave a stale witness.
    verified=[]
    for v in found.values():
        state=states[int(v['pc'],16)]
        op=v['operands'];register=v.get('base') or (op.split(',')[1].strip() if v['kind']=='native_reference_constant_address' else op.split(',')[0].strip())
        if state.get(register)==v['carrier_index']:verified.append(v)
    return sorted(verified,key=lambda v:(int(v['pc'],16),v['kind']))
rows=[]
with EVIDENCE.open() as f:
    for line in f:
        d=json.loads(line)
        if 'a reference used as a number' in d.get('problems',[]):rows.append(d)
records=[];screen=[]
for d in rows:
    ident=key(d);method=md.method(d['method_index'])
    assert method['token'].lower()==hex(int(d['metadata_token'],16)) and method['owner']['image']==d['image']
    carry,pars=carriers(method)
    if not carry:continue
    if ident in excluded:
        screen.append({'original_id':ident,'reason':'historical exclusion'});continue
    start,end=int(d['native_range']['start'],16),int(d['native_range']['end'],16)
    _,mod=modules[d['image']];slot=mod['methodPointers']+8*((int(method['token'],16)&0xFFFFFF)-1)
    pointer=e.pointer(slot)
    if pointer!=start:
        screen.append({'original_id':ident,'reason':'original module pointer differs; generic/adjustor case not admitted','pointer':hex(pointer)});continue
    body=e.raw(start,end-start);assert sha(body)==d['native_range']['mapped_bytes_sha256']
    digest,ins=disassemble(str(rd['SO']),str(CAPSTONE),start,end);assert digest==sha(body)
    obs=observations(ins,carry)
    pol=policy.get(ident,{})
    records.append({'original_id':ident,'original_method':method,'display_name':d['declaring_type']+'::'+d['method_name'],
        'parameters':pars,'reference_word_carriers':carry,
        'module_pointer_slot':f'0x{slot:X}','module_pointer_value':f'0x{pointer:X}',
        'native_range':d['native_range'],'native_bytes':len(body),'native_sha256':digest,'native_hex':body.hex(),
        'native_reference_observations':obs,'all_b20_problems':d['problems'],
        'policy':{'policy_group':pol.get('policy_group'),'reachability':pol.get('reachability'),
            'policy_safe_direct_reached':pol.get('policy_safe_direct_reached',False),'next_candidate_rank':pol.get('next_candidate_rank')},
        'status':'original native parameter-use bound; source-only; no matcher or whole-method acceptance' if obs else 'original aggregate signature only; no bounded native use proved'})
bound=[r for r in records if r['native_reference_observations']]
result={'schema':'mj0-v12-aggregate-reference-original-v1','state':'SOURCE_ONLY_ORIGINAL_ABI_NATIVE_BINDING',
    'logical_session_id':'s_3bff24f94a6f0517dbc7cbba','base_commit':'bb1aa1c267fbd6f25a583c1cc4c0273ad2e0fc50',
    'mobile_baseline':{'game':'Bus Fever Party','version':'1.3.6','version_code':69,'platform':'Android ARM64','unity':'2022.3.62f2c1'},
    'inputs':[pin(rd['SO']),pin(rd['MD']),pin(EVIDENCE),pin(POLICY)],
    'readers':[pin(READER),pin(SAVED),pin(ROOT/'tools/native_disasm.py'),pin(Path(__file__))],
    'historical_exclusion':{'file':pin(exclude_path),'additional_stage5_ids':['Assembly-CSharp:0x06001012','Assembly-CSharp:0x06001FC3'],
        'distinct_ids':len(excluded),'scope_is_complete_pre_v11_history':False},
    'source_rule':'Only Arm64 ptr8 live I64 SParts Size8 with exactly one offset0 size8 closed managed-reference Part. Reuse the exact existing HExpr in address/value consumers; no numeric reference reinterpretation, no producer reread.',
    'selection':{'existing_b20_reference_number_diagnostic_surface':len(rows),'nongeneric_original_aggregate_signatures':len(records),
        'native_parameter_use_bound_methods':len(bound),'exact_policy_bound':sum(r['policy']['policy_safe_direct_reached'] for r in bound),
        'source_bound_ids':[r['original_id'] for r in bound],'excluded_or_not_admitted':screen},
    'type_layouts':{str(k):v for k,v in cache.items() if any(c['aggregate_definition_index']==k for r in records for c in r['reference_word_carriers'])},
    'original_methods':records,
    'validation':{'Rewind_build':False,'Rewind_test':False,'Rewind_matcher':False,'Rewind_export':False,
        'postpatch_MIR_or_HIR_observed':False,'whole_methods_accepted':0,'batch300_gate_credit':0},
    'limits':['This reader runs only original metadata/ELF parsing and native alias observations; it never executes a Rewind rule.',
        'A native reference carrier does not prove that the changed source closes the complete original method or all independent gaps.',
        'Closed generic aggregate parameters, returned aggregates, memory-carried aggregates and incomplete parameter layouts remain outside this original-method batch.',
        'Exception landing pads and dynamic execution are not proven by these local source bindings.']}
OUT.parent.mkdir(parents=True,exist_ok=True);OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'output':str(OUT),'bytes':OUT.stat().st_size,'sha256':sha(OUT.read_bytes()),'selection':result['selection'],
    'native_reference_observations':sum(len(r['native_reference_observations']) for r in records),'validation':result['validation']},indent=2))
