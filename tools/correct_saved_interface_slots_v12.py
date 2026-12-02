#!/usr/bin/env python3
"""Fill only previously unresolved immediate slots in saved interface evidence.
This is original-binary metadata classification, never a Rewind matcher or test.
"""
from pathlib import Path
import ast, collections, gzip, hashlib, importlib.util, json, re, struct, sys
sys.dont_write_bytecode = True
BASE = Path('/data/projects/bus-fever/continuation-v11')
OUT = BASE / 'rewind-stage6-interface'
READER = BASE / 'rewind-stage2-interface/get-model-native-tables-v1.py'
TABLES = BASE / 'rewind-stage2-interface/get-model-native-tables-v1.json'
SIGS = BASE / 'rewind-stage3-interface/interface-signatures-v1.jsonl.gz'
CLASSIFIER = BASE / 'rewind-stage3-interface/classify_interface_signatures_v1.py'
DIS = Path('/data/projects/rewind-v11-arithmetic/tools/native_disasm.py')
LIB = '/data/projects/rewind/artifacts/bus-batch01/runtimes/linux-x64/native/libcapstone.so'
PINS = {
    READER: 'da962f0d151175838882f076192ece46f121f198f893c5fe8911b7ffd5039132',
    TABLES: 'c4d59431bbda494a32fd8479a07e1b4ed9ea7c5f9259f36782c4065e2b9363f7',
    SIGS: 'ca547a9886fd9b8b26af67d418875c5e57b99357ec57b3e06676c1747ab6533c',
    CLASSIFIER: 'd1243ee2eb4cc14fe23f4c673122345a2145b625464168cca76c6afc53e7dd4f',
    DIS: '6de2726c3bbe51fb20a2de089a6ce9e662aea3bc5161c4237b8379e13dd7de24',
}
def sha(data): return hashlib.sha256(data).hexdigest()
def pin(path):
    data = path.read_bytes()
    return {'path':str(path),'size':len(data),'sha256':sha(data)}
def module(name, path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def main():
    output = OUT/'interface-movz-slot-correction-v12.jsonl.gz'
    summary = OUT/'interface-movz-slot-correction-v12.summary.json'
    assert not output.exists() and not summary.exists(), 'Preserve frozen evidence'
    for p,h in PINS.items(): assert sha(p.read_bytes()) == h, str(p)
    raw,dis = module('original_tables',READER),module('native_dis',DIS)
    elf,md=raw.Elf(raw.SO),raw.Metadata(raw.MD)
    tables=json.loads(TABLES.read_text());mr=tables['metadata_registration']['words']
    assert elf.words(int(tables['metadata_registration']['address'],16),raw.MR_NAMES)==mr
    types=raw.Types(elf,md,mr)
    selected=[n for n in ast.parse(CLASSIFIER.read_text()).body
              if isinstance(n,ast.FunctionDef) and n.name in ('td','raw_method','expr','subst','category')]
    assert len(selected)==5
    ctx={'types':types,'md':md,'struct':struct}
    exec(compile(ast.Module(body=selected,type_ignores=[]),str(CLASSIFIER),'exec'),ctx)
    rows=[json.loads(l) for l in gzip.open(SIGS,'rt')]
    corrected=[];reasons=collections.Counter();counts=collections.Counter()
    for row in rows:
        pending=[s for s in row['sites'] if s.get('slot') is None and s.get('target_expression')
                 and s['target_expression'][0] in ('def','inst')]
        if not pending: continue
        a,z=(int(row['native_range'][k],16)for k in ('start','end'))
        if z-a>65536: reasons['native-range-bound']+=len(pending);continue
        digest,ins=dis.disassemble(raw.SO,LIB,a,z)
        assert digest==row['native_range']['mapped_bytes_sha256']
        index={x[0]:i for i,x in enumerate(ins)}
        original=md.method(row['method_index'])
        assert original['owner']['image']=='Assembly-CSharp.dll'
        assert int(original['token'],16)==int(row['original_id'].split(':')[1],16)
        accepted=[]
        for site in pending:
            pc=int(site['lookup_pc'],16);at=index[pc];bound=None
            for j in range(at-1,max(-1,at-25),-1):
                addr,wordbytes,op,operands=ins[j]
                if op in ('bl','blr','b','br','ret') or op.startswith(('b.','cb','tb')):break
                if not re.search(r'\b[wx]2\b',operands):continue
                word=struct.unpack('<I',wordbytes)[0]
                # MOVZ, destination register 2; the 32-bit form permits shifts 0 or 16.
                if word&0x7f80001f != 0x52800002:break
                sf,hw=word>>31,(word>>21)&3
                if not sf and hw>=2:break
                value=((word>>5)&0xffff)<<(16*hw)
                if value>=0xffff:break
                bound={'instruction_address':hex(addr),'bytes_hex':wordbytes.hex(),
                       'decoded':'MOVZ','width':64 if sf else 32,'shift':16*hw,'slot':value,
                       'window_sha256':sha(b''.join(x[1]for x in ins[j:at+1]))}
                break
            if bound is None: reasons['no-bounded-immediate-x2-proof']+=1;continue
            owner=site['target_expression'][1];td=ctx['td'](owner)
            args=site['target_expression'][2]if site['target_expression'][0]=='inst'else []
            matches=[i for i in range(td[9],td[9]+td[16]) if ctx['raw_method'](i)[9]==bound['slot']]
            if len(matches)!=1: reasons['nonunique-original-declaration']+=1;continue
            mid=matches[0];r=ctx['raw_method'](mid);assert r[1]==owner
            contract=md.method(mid);params=[];paramrows=[]
            for p in range(r[4],r[4]+r[10]):
                off=md.sections[10][0]+12*p;pr=struct.unpack_from('<iIi',md.data,off)
                params.append(ctx['subst'](ctx['expr'](types.at_index(pr[2])),owner,args))
                paramrows.append({'offset':off,'bytes_hex':md.data[off:off+12].hex()})
            result=ctx['subst'](ctx['expr'](types.at_index(r[2])),owner,args)
            categories=[ctx['category'](result)]+[ctx['category'](p)for p in params]
            item=dict(site);item.update(slot=bound['slot'],slot_original=bound,
                original_previous_status=site['signature_status'],
                signature_status='corrected-original-declared-signature-bound',
                declaration={'index':mid,'assembly':contract['owner']['image'],'token':contract['token'],
                 'name':contract['name'],'row_offset':contract['row_offset'],'row_sha256':contract['row_sha256']},
                instantiated_return=result,instantiated_parameters=params,parameter_rows=paramrows,
                signature_categories=categories)
            accepted.append(item);counts['corrected_sites']+=1
        if accepted:
            corrected.append({k:row[k]for k in ('original_id','method_index','method','native_range','reachability','policy')}|
                             {'method_row_sha256':original['row_sha256'],'sites':accepted})
    OUT.mkdir(parents=True,exist_ok=True)
    with output.open('xb')as stream:
        with gzip.GzipFile(fileobj=stream,mode='wb',mtime=0)as f:
            for row in corrected:f.write((json.dumps(row,separators=(',',':'))+'\n').encode())
    report={'schema':'mj0-v12-original-interface-slot-correction-v1','state':'CLASSIFICATION_CORRECTION_ONLY',
      'cause':'The frozen parser handled mov but not Capstone movz. Frozen input is not changed.',
      'counts':{'distinct_original_methods':len(corrected),**dict(counts),
                'Rewind_source_repairs':0,'batch300_credit':0,'matcher_admissions':0,'whole_methods_accepted':0},
      'unresolved_reasons':dict(reasons),'inputs':[pin(p)for p in PINS],
      'output':pin(output),'reader':pin(Path(__file__)),
      'limits':['Only a bounded same-basic-block MOVZ to x2/w2 before the preserved helper is admitted.',
        'This binds original slot/declaration metadata, not HIR receiver, retained-search, ABI or call execution.',
        'No original exporter, Rewind build/test/matcher/export or game code ran.',
        'Original source-only repair and game reachability remain separate.']}
    summary.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'summary':pin(summary),'counts':report['counts'],'unresolved_reasons':dict(reasons)}))
if __name__=='__main__':main()
