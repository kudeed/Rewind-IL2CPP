#!/usr/bin/env python3
"""Close the direct-branch boundary in frozen original literal windows.
Produces a new accepted scope; never edits an earlier evidence file.
"""
from pathlib import Path
import gzip,hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
B=Path('/data/projects/bus-fever/continuation-v11/rewind-stage6-interface')
SLOTS=B/'interface-movz-slot-correction-v12.jsonl.gz'
LITERALS=B/'constant-interface-originals-v12.json'
DIS=Path('/data/projects/rewind-v11-arithmetic/tools/native_disasm.py')
def sha(x):return hashlib.sha256(x).hexdigest()
def pin(p):
    data=p.read_bytes();return {'path':str(p),'size':len(data),'sha256':sha(data)}
def main():
    output=B/'interface-movz-slot-correction-v12c1.jsonl.gz'
    report=B/'original-window-entry-check-v12c1.json'
    assert not output.exists()and not report.exists(),'Preserve frozen evidence'
    assert sha(LITERALS.read_bytes())=='76fed00e0419989ad8fc1c3617db6784c532e859d3fd2c821f98237607d976c9'
    assert sha(DIS.read_bytes())=='6de2726c3bbe51fb20a2de089a6ce9e662aea3bc5161c4237b8379e13dd7de24'
    spec=importlib.util.spec_from_file_location('native_dis',DIS)
    d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d)
    slots=[json.loads(l)for l in gzip.open(SLOTS,'rt')]
    literals=json.loads(LITERALS.read_text())['methods']
    failed=[];checks=0
    for kind,rows in [('slot',slots),('literal',literals)]:
        for row in rows:
            a,z=(int(row['native_range'][k],16)for k in ('start','end'))
            digest,ins=d.disassemble('/data/projects/bus-fever/inputs/native/libil2cpp.so',
                '/data/projects/rewind/artifacts/bus-batch01/runtimes/linux-x64/native/libcapstone.so',a,z)
            assert digest==row['native_range']['mapped_bytes_sha256']
            targets=set()
            for address,raw,op,args in ins:
                if op=='b'or op.startswith(('b.','cb','tb')):
                    targets.add(int(args.split(', ')[-1].lstrip('#'),0))
            for site in row['sites']:
                windows=[(int(site['slot_original']['instruction_address'],16),int(site['lookup_pc'],16))]if kind=='slot'else [
                    (int(x['address'],16),int(site['candidate_dispatch_pc'],16))for x in site['arguments']]
                for lo,hi in windows:
                    checks+=1;entries=sorted(t for t in targets if lo<t<=hi)
                    if entries:failed.append({'kind':kind,'original_id':row['original_id'],'lookup_pc':site['lookup_pc'],
                        'from':hex(lo),'to':hex(hi),'entries':[hex(t)for t in entries]})
    assert len(failed)==1 and failed[0]['kind']=='slot'
    assert failed[0]['original_id']=='Assembly-CSharp:0x060010B1'
    refused={(x['original_id'],x['lookup_pc'])for x in failed}
    corrected=[]
    for row in slots:
        sites=[s for s in row['sites']if (row['original_id'],s['lookup_pc'])not in refused]
        if sites:corrected.append(dict(row,sites=sites))
    with output.open('xb')as stream:
        with gzip.GzipFile(fileobj=stream,mode='wb',mtime=0)as f:
            for row in corrected:f.write((json.dumps(row,separators=(',',':'))+'\n').encode())
    result={'schema':'mj0-v12-original-window-entry-correction-v1','state':'C1_SCOPE_SUPERSEDES_V12_SLOT_COUNTS',
        'checked_original_windows':checks,'failed_windows':failed,
        'canonical_slot_counts':{'distinct_original_methods':len(corrected),
                                'corrected_sites':sum(len(r['sites'])for r in corrected)},
        'constant_family_windows':{'checked':sum(len(s['arguments'])for r in literals for s in r['sites']),
                                   'direct_branch_entry_violations':0,'original_v12_family_unchanged':True},
        'supersedes_for_consumption':pin(SLOTS),'original_literal_scope':pin(LITERALS),
        'canonical_slot_output':pin(output),'reader':pin(Path(__file__)),
        'limits':['Original basic-block proof covers all decoded direct branch targets in the frozen method body.',
          'Indirect entry, EH, actual current MIR admission and game execution are not claimed.',
          'Original v12 slot evidence remains immutable and is no longer the canonical count.',
          'No Rewind build/test/matcher/export, whole-method acceptance or batch300 credit.']}
    report.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'report':pin(report),'canonical_slot_counts':result['canonical_slot_counts'],
                     'constant_family_windows':result['constant_family_windows']}))
if __name__=='__main__':main()
