#!/usr/bin/env python3
"""Bind original literal interface arguments; reuse saved declarations, never execute Rewind."""
from pathlib import Path
import collections,gzip,hashlib,importlib.util,json,re,struct,sys
sys.dont_write_bytecode=True
BASE=Path('/data/projects/bus-fever/continuation-v11')
OUT=BASE/'rewind-stage6-interface/constant-interface-originals-v12.json'
SIGS=BASE/'rewind-stage3-interface/interface-signatures-v1.jsonl.gz'
CORRECTION=BASE/'rewind-stage6-interface/interface-movz-slot-correction-v12.jsonl.gz'
READER=BASE/'rewind-stage2-interface/get-model-native-tables-v1.py'
DIS=Path('/data/projects/rewind-v11-arithmetic/tools/native_disasm.py')
LEDGER=Path('/data/projects/rewind-v11-arithmetic/docs/checkpoints/mj0-v11-stage5-prior-original-exclusions-20261202.json')
LIB='/data/projects/rewind/artifacts/bus-batch01/runtimes/linux-x64/native/libcapstone.so'
def sha(data):return hashlib.sha256(data).hexdigest()
def pin(p):
    b=p.read_bytes();return {'path':str(p),'size':len(b),'sha256':sha(b)}
def module(name,p):
    s=importlib.util.spec_from_file_location(name,p);v=importlib.util.module_from_spec(s);s.loader.exec_module(v);return v
def original_literal(instruction,register):
    address,raw,op,operands=instruction;word=struct.unpack('<I',raw)[0]
    if word&31!=register:return None
    sf=word>>31;width=64 if sf else 32
    code=word&0x7f800000
    if code in (0x52800000,0x12800000):
        hw=(word>>21)&3
        if not sf and hw>=2:return None
        value=((word>>5)&0xffff)<<(16*hw)
        if code==0x12800000:value=(~value)&((1<<width)-1)
    elif word&0x7fffffe0==0x2a1f03e0:value=0
    else:return None
    physical=value if value<(1<<63)else value-(1<<64)
    return {'address':hex(address),'bytes_hex':raw.hex(),'instruction':op+' '+operands,
            'register':register,'native_width':width,'physical_i64':physical,'raw_u64':value}
def supports(value,kind):
    if kind==2:return value in (0,1)
    if kind==8:return -(1<<31)<=value<(1<<31)
    if kind==9:return 0<=value<(1<<32)
    return False
def main():
    assert not OUT.exists(),'Preserve frozen original evidence'
    for p,h in [
        (SIGS,'ca547a9886fd9b8b26af67d418875c5e57b99357ec57b3e06676c1747ab6533c'),
        (READER,'da962f0d151175838882f076192ece46f121f198f893c5fe8911b7ffd5039132'),
        (DIS,'6de2726c3bbe51fb20a2de089a6ce9e662aea3bc5161c4237b8379e13dd7de24'),
        (LEDGER,'15602b646270375e3dc3edb07fcea6e724acab62b2aed0216922d5573e604f47')]:
        assert sha(p.read_bytes())==h,str(p)
    raw,dis=module('original_tables',READER),module('native_dis',DIS)
    elf,md=raw.Elf(raw.SO),raw.Metadata(raw.MD)
    rows={r['original_id']:r for r in map(json.loads,gzip.open(SIGS,'rt'))}
    for correction in map(json.loads,gzip.open(CORRECTION,'rt')):
        row=rows[correction['original_id']];by_pc={s['lookup_pc']:s for s in correction['sites']}
        row['sites']=[by_pc.get(s['lookup_pc'],s)for s in row['sites']]
    prior=json.loads(LEDGER.read_text())['original_ids']
    exclusions=set(prior)
    methods=[]
    for row in rows.values():
        pending=[s for s in row['sites']if s.get('instantiated_parameters')
                 and len(s['instantiated_parameters'])<=6
                 and all(t[0]=='primitive'and t[1]in (2,3,4,5,6,7,8,9,10,11,24,25)for t in s['instantiated_parameters'])]
        if not pending:continue
        a,z=(int(row['native_range'][k],16)for k in ('start','end'))
        if z-a>65536:continue
        digest,ins=dis.disassemble(raw.SO,LIB,a,z);assert digest==row['native_range']['mapped_bytes_sha256']
        by_pc={x[0]:i for i,x in enumerate(ins)}
        method=md.method(row['method_index'])
        assert method['owner']['image']=='Assembly-CSharp.dll'
        assert int(method['token'],16)==int(row['original_id'].split(':')[1],16)
        sites=[]
        for site in pending:
            at=by_pc[int(site['candidate_dispatch_pc'],16)]
            assert ins[at][2]=='blr'
            lookup=ins[by_pc[int(site['lookup_pc'],16)]]
            assert lookup[2]=='bl'and int(lookup[3].lstrip('#'),16)==0x1f4d06c
            arguments=[]
            for register,typ in enumerate(site['instantiated_parameters'],1):
                if typ[1]not in (2,8,9):continue
                for j in range(at-1,max(-1,at-20),-1):
                    address,data,op,operands=ins[j]
                    if op in ('b','br','bl','blr','ret')or op.startswith(('b.','cb','tb')):break
                    if not re.search(r'\b[wx]'+str(register)+r'\b',operands):continue
                    bound=original_literal(ins[j],register)
                    if bound and supports(bound['physical_i64'],typ[1]):
                        bound['parameter_index']=register-1;bound['declared_type']=typ
                        bound['window_sha256']=sha(b''.join(x[1]for x in ins[j:at+1]))
                        bound['window']=[{'address':hex(x[0]),'bytes_hex':x[1].hex(),
                                          'instruction':x[2]+' '+x[3]}for x in ins[j:at+1]]
                        arguments.append(bound)
                    break
            if arguments:
                declaration=site['declaration'];index=declaration.get('method_index',declaration.get('index'))
                original=md.method(index)
                assert original['row_sha256']==declaration['row_sha256']
                sites.append({k:site[k]for k in ('lookup_pc','candidate_dispatch_pc','target','slot','declaration',
                                               'instantiated_return','instantiated_parameters')}|
                             {'arguments':arguments})
        if sites:
            methods.append({k:row[k]for k in ('original_id','method_index','method','native_range','reachability','policy')}|
                           {'method_row':{'offset':method['row_offset'],'sha256':method['row_sha256']},
                            'historical_overlap':row['original_id']in exclusions,'sites':sites})
    original_ids={m['original_id']for m in methods}
    result={'schema':'mj0-v12-literal-interface-originals-v1','state':'ORIGINAL_BINDING_SOURCE_ONLY_NOT_MATCHER_RESULT',
      'counts':{'original_methods':len(methods),'original_dispatch_sites':sum(len(m['sites'])for m in methods),
        'literal_argument_sites':sum(len(s['arguments'])for m in methods for s in m['sites']),
        'historical_overlap':len(original_ids&exclusions),'not_in_checked_prior_ledger':len(original_ids-exclusions),
        'new_current_MIR_HIR_admissions':0,'batch300_credit':0,'whole_methods_accepted':0,
        'Rewind_Core_build_test_matcher_export':0},
      'methods':methods,'inputs':[pin(p)for p in (SIGS,CORRECTION,READER,DIS,LEDGER)],'collector':pin(Path(__file__)),
      'limits':['Historical ledger is a frozen checked subset, not exhaustive pre-v11 deduplication.',
        'Original literals prove one argument precondition, not the entire receiver, retained search, ABI or current MIR admission.',
        'The changed source has not been compiled or executed. No game or mobile behavior accepted.',
        'Shared/open caller and runtime reachability remain governed by separate existing gates.',
        'Native 16-byte aggregate copies with padding remain unresolved; no new copy rule was added.']}
    OUT.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'output':pin(OUT),'counts':result['counts'],'methods':[
        {'id':m['original_id'],'method':m['method'],'overlap':m['historical_overlap']}for m in methods]}))
if __name__=='__main__':main()
