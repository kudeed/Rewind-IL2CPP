#!/usr/bin/env python3
"""Freeze two original animation constructor sites for contextual static getter recovery.
Does not load Rewind, compile, run a matcher, or assert whole-method recovery.
"""
from pathlib import Path
import hashlib,json,gzip,runpy,struct
B=Path('/data/projects/bus-fever/continuation-v11')
ROOT=Path(__file__).resolve().parents[1]
READER=B/'rewind-stage2-interface/get-model-native-tables-v1.py'
TABLE=B/'rewind-stage2-interface/get-model-native-tables-v1.json'
EVIDENCE=B/'current-b20/export/recovery-evidence.jsonl'
GRAPH=B/'dependency-graph/managed-dependencies.raw.jsonl.gz'
LEDGER=B/'checkpoint-v12r5/source-candidate-ledger-v12r5.json'
HISTORY=ROOT/'docs/checkpoints/mj0-v11-stage5-prior-original-exclusions-20261202.json'
OUT=ROOT/'docs/checkpoints/mj0-v12r8-contextual-static-getter-original-20261202.json'
def h(b):return hashlib.sha256(b).hexdigest()
def pin(p):
    b=Path(p).read_bytes();return {'path':str(p),'size':len(b),'sha256':h(b)}
def oid(r):return r['assembly']+':0x'+format(int(r['metadata_token'],16),'08X')
def main():
    assert not OUT.exists()
    rd=runpy.run_path(str(READER));e=rd['Elf'](rd['SO']);md=rd['Metadata'](rd['MD'])
    tab=json.loads(TABLE.read_text());cr=e.words(int(tab['code_registration']['address'],16),rd['CR_NAMES']);mr=e.words(int(tab['metadata_registration']['address'],16),rd['MR_NAMES'])
    assert cr==tab['code_registration']['words'] and mr==tab['metadata_registration']['words']
    types=rd['Types'](e,md,mr);mods={}
    for i in range(cr['codeGenModulesCount']):
        a=e.pointer(cr['codeGenModules']+8*i);w=e.words(a,rd['MODULE_NAMES']);mods[e.text(w['moduleName'])]=w
    owner=md.typedef(259);assert owner['name']=='System.StringComparer' and owner['image']=='mscorlib.dll'
    raw=struct.unpack_from('<7iI8i8HII',md.data,owner['row_offset']);off=e.pointer(mr['fieldOffsets']+8*259)
    fields=[]
    for i in range(raw[18]):
        pos=md.sections[11][0]+12*(raw[8]+i);name,ti,tok=struct.unpack_from('<iiI',md.data,pos)
        ft=types.at_index(ti)
        fields.append({'name':md.string(name),'token':f'0x{tok:08X}','offset':e.unpack('<i',off+4*i)[0],
            'type':ft,'row_offset':pos,'row_sha256':h(md.data[pos:pos+12])})
    field,=[f for f in fields if f['name']=='s_ordinal']
    assert field['offset']==16 and field['token']=='0x040003B9' and field['type']['definition']['name']=='System.OrdinalCaseSensitiveComparer' and int(field['type']['bits'],16)&0xffff==0x31
    method=md.method(2502);assert method['name']=='get_Ordinal' and method['owner']==owner
    tok=int(method['token'],16);slot=mods['mscorlib.dll']['methodPointers']+8*((tok&0xffffff)-1)
    assert tok==0x060009C7 and e.pointer(slot)==0x3cb3c70
    getter=e.raw(0x3cb3c70,0x58)
    # Exact public getter: same TypeInfo slot and static field offset, followed by return.
    assert e.raw(0x3cb3c7c,4).hex()=='337e00f0' and e.raw(0x3cb3c84,4).hex()=='73c646f9'
    assert e.raw(0x3cb3cb4,4).hex()=='085c40f9' and e.raw(0x3cb3cbc,4).hex()=='000940f9' and e.raw(0x3cb3cc4,4).hex()=='c0035fd6'
    wanted={'SolitarySpark.Animation:0x060000E1':(0x3e9c38c,0x3e9c3ac,0x3559fcc),
            'SolitarySpark.Animation:0x0600007A':(0x3ea372c,0x3ea374c,0x389bc98)}
    evidence={oid(r):r for r in map(json.loads,EVIDENCE.open()) if oid(r) in wanted}
    edges={}
    for r in map(json.loads,gzip.open(GRAPH,'rt')):
        if r.get('caller') in wanted and r.get('opcode')=='newobj' and 'IEqualityComparer' in r.get('reference',{}).get('full_name',''):
            assert r['caller'] not in edges
            edges[r['caller']]=r
    assert set(evidence)==set(edges)==set(wanted)
    rows=[]
    for k,(start,end,target) in wanted.items():
        r=evidence[k];m=md.method(r['method_index']);assert m['owner']['image']=='SolitarySpark.Animation.dll' and int(m['token'],16)==int(r['metadata_token'],16)
        p=mods[m['owner']['image']]['methodPointers']+8*((int(m['token'],16)&0xffffff)-1)
        a,z=[int(r['native_range'][n],16) for n in ('start','end')]
        assert e.pointer(p)==a and h(e.raw(a,z-a))==r['native_range']['mapped_bytes_sha256']
        w=e.raw(start,end-start);words=struct.unpack('<'+('I'*(len(w)//4)),w)
        assert words[0]==0xf9405c08 and words[2]==0xf9400914
        # Last BL directly consumes the previously moved x20 value in x1.
        assert words[-3]==0xaa1403e1 and words[-1]>>26==0b100101
        imm=words[-1]&0x3ffffff
        if imm&(1<<25):imm-=1<<26
        assert end-4+4*imm==target
        rows.append({'original_id':k,'metadata_method':m,'method_pointer_slot':hex(p),'original_native_range':r['native_range'],
            'original_field_read_and_constructor_window':{'start':hex(start),'end':hex(end),'sha256':h(w),'raw_hex':w.hex(),'native_call_target':hex(target),
            'field_read':'static_fields+0x10 -> x20; x1 = x20 at constructor call'},
            'frozen_B20_constructor_reference':edges[k],
            'known_gap':r['problems'],'whole_method_verified':False,'current_HIR_match_observed':False})
    old=json.loads(LEDGER.read_text());hist=set(json.loads(HISTORY.read_text())['original_ids'])
    assert not set(wanted)&set(old['union_original_ids']) and not set(wanted)&hist
    result={'schema':'mj0-v12r8-contextual-static-getter-original-v1','scope':'Original source/native candidate proof for only the two observed animation constructor methods. No actual matcher admission.',
        'inputs':[pin(p) for p in (READER,TABLE,EVIDENCE,GRAPH,LEDGER,HISTORY)],'getter':{'metadata':method,'registration_slot':hex(slot),'start':'0x3cb3c70','end':'0x3cb3cc8','raw_hex':getter.hex(),'sha256':h(getter),'same_static_TypeInfo_slot':'0x4c7ad88','field':field},
        'candidates':rows,'candidate_original_ids':sorted(wanted),'historical_exclusions_exhaustive':False,'current_ledger_overlap':0,'checked_history_overlap':0,
        'scope_limits':['The original native calls pass the comparer field in x1; the B20 newobj references name closed string comparator parameters. The source rule still requires the exact accessor index proof and actual HNewObject direct field argument at recovery time.',
            'No claim of fixing all 20 same-diagnostic methods. No unrelated SDK/security provider methods included.',
            'The animation sort WriteBarrier and private List internals are distinct gaps; not repaired here.','No Rewind compile/test/matcher/export or whole-method credit.'],
        'new_source_native_candidates':2,'current_matcher_hits':0,'whole_methods_verified':0,'batch300_credit':0}
    with OUT.open('x') as f:json.dump(result,f,ensure_ascii=False,sort_keys=True,indent=2);f.write('\n')
    print(json.dumps({'proof':pin(OUT),'candidate_ids':sorted(wanted),'new_source_native_candidates':2,'whole_methods_verified':0}))
if __name__=='__main__':main()
