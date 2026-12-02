#!/usr/bin/env python3
"""Stage9 original-input receipt only. Does not load or execute Rewind or any matcher."""
from pathlib import Path
import ast, gzip, hashlib, json, re, struct, sys
sys.dont_write_bytecode = True
REPO = Path('/data/projects/rewind-v11-arithmetic')
BASE = Path('/data/projects/bus-fever/continuation-v11')
OUT = BASE/'rewind-stage9-arithmetic/zero-tail-store-original-v12.json.gz'
def sha(data): return hashlib.sha256(data).hexdigest()
def pin(p):
    p=Path(p); data=p.read_bytes()
    return dict(path=str(p),bytes=len(data),sha256=sha(data))
reader=REPO/'tools/collect_aggregate_reference_original_v12.py'
assert sha(reader.read_bytes())=='e4000c7ed04c30255502b7148748a81de498b720ee7ffc081cd324879900c8b1'
tree=ast.parse(reader.read_text())
cut=next(i for i,n in enumerate(tree.body) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='rows' for t in n.targets))
s={'__file__':str(reader),'__name__':'stage9_original_receipt'}
exec(compile(ast.Module(body=tree.body[:cut],type_ignores=[]),str(reader),'exec'),s)
e,md,ty,mr,cr=[s[k] for k in ['e','md','ty','mr','cr']]
assert sha(Path(s['rd']['SO']).read_bytes())=='c14148fa2bca4e8d09d0f5422db1b288fdcdaab8bf98f12a59988bf1e8da00f6'
assert sha(Path(s['rd']['MD']).read_bytes())=='9a4e5c2610fa20d812398811757ebdfc4b70447c35c5a9e04db1ce3f22e930ec'
old_path=BASE/'rewind-stage8-arithmetic/primitivevalue-static-selection-v12.json.gz'
old=json.load(gzip.open(old_path,'rt'))
wanted=set(old['frame_alternative']['only_frame_and_writebarrier_original_ids'])
positive={f'Assembly-CSharp:0x0600{x}' for x in ['0045','004A','066D','0693','0695','0839','0BC4','13B8']}
negative='Assembly-CSharp:0x0600160E'; sdk='Assembly-CSharp:0x06000A73'
selection={
 'Assembly-CSharp:0x06000045':(129338,0x4C7F440,0x26F6A70),
 'Assembly-CSharp:0x0600004A':(129337,0x4C7F4B0,0x26F6A04),
 'Assembly-CSharp:0x0600066D':(129142,0x4C8A698,0x26E9004),
 'Assembly-CSharp:0x06000693':(129142,0x4C8A698,0x26E9004),
 'Assembly-CSharp:0x06000695':(129142,0x4C8A698,0x26E9004),
 'Assembly-CSharp:0x06000839':(129152,0x4C83278,0x26E9FD4),
 'Assembly-CSharp:0x06000BC4':(129335,0x4C8C410,0x26F692C),
 'Assembly-CSharp:0x060013B8':(129152,0x4C83278,0x26E9FD4),
 negative:(129141,0x4C83FD8,0x26E8E68)}
def instruction(x):return dict(pc=hex(x[0]),bytes=x[1].hex(),op=x[2],operands=x[3])
inventory=[]; originals=[]
for line in s['EVIDENCE'].open():
    row=json.loads(line); oid=s['key'](row)
    if oid not in wanted:continue
    a,b=[int(row['native_range'][k],16) for k in ['start','end']]
    digest,ins=s['disassemble'](str(s['rd']['SO']),str(s['CAPSTONE']),a,b)
    assert digest==row['native_range']['mapped_bytes_sha256'],oid
    method=md.method(row['method_index']); module=s['modules'][method['owner']['image']][1]
    slot=module['methodPointers']+8*((int(method['token'],16)&0xffffff)-1)
    pointer=e.pointer(slot)
    barriers=[i for i,x in enumerate(ins) if x[2]=='bl' and x[3]=='#0x1f2d6f8']
    pairs=[]
    for i in barriers:
        for j in range(max(0,i-4),i):
            if ins[j][2]=='stp' and re.fullmatch(r'x\d+, xzr, \[sp(?:, #[^\]]+)?\]',ins[j][3]) and not any(x[2] in ['str','stp','bl','blr','b'] for x in ins[j+1:i]):
                pairs.append((j,i))
    group='source_native_candidate' if oid in positive else 'second_lane_reference_excluded' if oid==negative else 'sdk_defer_excluded' if oid==sdk else 'no_exact_sp_pair_shape'
    policy=s['policy'][oid]
    item=dict(original_id=oid,method_index=row['method_index'],signature=row['declaring_type']+'.'+row['method_name']+'('+','.join(row['parameter_types'])+')->'+row['return_type'],
        native_range=row['native_range'],pointer_slot=hex(slot),pointer_value=hex(pointer),direct_definition_bound=pointer==a,
        barrier_call_count=len(barriers),sp_reference_zero_pair_count=len(pairs),classification=group,
        policy_group=policy.get('policy_group'),reachability=policy.get('reachability'),policy_safe_direct_reached=policy.get('policy_safe_direct_reached'))
    inventory.append(item)
    if oid not in selection:assert not pairs;continue
    assert pointer==a and len(pairs)==1
    si,global_at,consumer=selection[oid]
    cell=e.pointer(global_at);encoded=e.unpack('<Q',cell)[0]
    assert encoded&1 and encoded>>29==6 and (encoded&0x1fffffff)>>1==si
    spec_at=mr['methodSpecs']+12*si; mi,ci,mgi=e.unpack('<iii',spec_at)
    assert ci==-1
    argument=ty.inst(mgi)['arguments'];assert len(argument)==1
    td=argument[0]['definition'];tr=struct.unpack_from('<7iI8i8HII',md.data,td['row_offset'])
    offsets=e.pointer(mr['fieldOffsets']+8*td['index'])
    sizes_at=e.pointer(mr['typeDefinitionsSizes']+8*td['index'])
    fields=[]
    for k in range(tr[18]):
        fi=tr[8]+k;at=md.sections[11][0]+12*fi
        name,ti,token=struct.unpack_from('<iiI',md.data,at);ft=ty.at_index(ti)
        if int(ft['bits'],16)&0x10:continue
        fields.append(dict(index=fi,name=md.string(name),token=f'0x{token:08X}',offset=e.unpack('<i',offsets+4*k)[0]-16,
            type=ft,row_offset=at,row_sha256=sha(md.data[at:at+12])))
    table_rows=[]
    for k,(fsi,pi,ii,ai) in enumerate(struct.iter_unpack('<iiii',e.raw(mr['genericMethodTable'],16*mr['genericMethodTableCount']))):
        if fsi!=si:continue
        assert pi>=0 and e.pointer(cr['genericMethodPointers']+8*pi)==consumer
        table_rows.append(dict(index=k,address=hex(mr['genericMethodTable']+16*k),bytes=e.raw(mr['genericMethodTable']+16*k,16).hex(),pointer_index=pi,pointer=hex(consumer)))
    assert table_rows and any(x[2]=='bl' and x[3]==f'#{hex(consumer)}' for x in ins)
    j,i=pairs[0]
    original=dict(**item,method_definition=method,method_row_hex=md.data[method['row_offset']:method['row_offset']+36].hex(),
        b20_problems=row['problems'],b20_notes=row['notes'],
        pair_store=instruction(ins[j]),barrier=instruction(ins[i]),
        window=[instruction(x) for x in ins[max(0,j-8):min(len(ins),i+32)]],
        consumer_calls=[instruction(x) for x in ins if x[2]=='bl' and x[3]==f'#{hex(consumer)}'],
        method_info=dict(global_slot=hex(global_at),slot_bytes=e.raw(global_at,8).hex(),cell=hex(cell),cell_bytes=e.raw(cell,8).hex(),
            usage_kind=6,spec_index=si,spec_address=hex(spec_at),spec_bytes=e.raw(spec_at,12).hex(),definition=md.method(mi),
            method_inst=ty.inst(mgi),function_table_rows=table_rows),
        event_layout=dict(type=td,sizes_address=hex(sizes_at),raw_type_sizes=e.unpack('<4i',sizes_at),offsets_address=hex(offsets),fields=fields),
        conclusion='native/source candidate, actual MIR/HIR rule admission UNOBSERVED' if oid in positive else 'excluded: second lane is another managed reference; not scalar/padding')
    originals.append(original)
assert len(inventory)==70 and sum(x['sp_reference_zero_pair_count'] for x in inventory)==9
ledger_path=BASE/'checkpoint-v12r3/source-candidate-ledger-v12r3.json'
ledger=json.loads(ledger_path.read_text())
history=set(s['excluded'])|set(ledger['union_original_ids'])
returned=REPO/'docs/checkpoints/mj0-v12-aggregate-reference-return-original-20261202.json'
history.update(x['original_id'] for x in json.loads(returned.read_text())['original_callers'])
history.update(['Assembly-CSharp:0x06000718','Assembly-CSharp:0x06001720','Assembly-CSharp:0x06001764','Assembly-CSharp:0x06001A21','Assembly-CSharp:0x06001AB0'])
assert not positive&history
proofs=['ManagedStoreBarrierProof.cs','ManagedRetainedReferenceStoreBarrierProof.cs','ManagedParametricReferenceStoreBarrierProof.cs','ManagedStackFillBarrierProof.cs','HirBuilder.Values.cs','HirBuilder.Parts.cs','HirBuilder.ManagedPairedReturnStore.cs']
result=dict(schema='mj0-v12-stage9-zero-tail-original-v1',state='SOURCE_ONLY_UNEXECUTED',
    input_pins=[pin(s['rd']['SO']),pin(s['rd']['MD']),pin(s['EVIDENCE']),pin(old_path),pin(ledger_path),pin(returned),pin(reader)],
    base_source='e20127a6b2eb3cd8b6df898e917ddc8a6b404746',
    old_proof_pins=[pin(REPO/'src/Rewind.Analysis/Recover'/f) for f in proofs],
    original_ids=sorted(positive),candidate_count=8,candidate_site_count=8,
    count_note='8 source/native candidates; 0 observed matcher admissions; 0 whole-method acceptances; 0 batch gate credit',
    history_check=dict(checked_union_count=len(history),candidate_overlap=sorted(positive&history),exhaustive=False,
        reused_frame_selection='prior195 + stage5 two + stage6 union32 + stage7 source6/negative5 + saved return callers14; current53 rechecked'),
    inventory=inventory,originals=originals,
    exclusions=dict(second_reference=[negative],sdk=[sdk],no_exact_sp_pair_shape=[x['original_id'] for x in inventory if x['classification']=='no_exact_sp_pair_shape'],
        direct_definition_pointer_not_bound=[x['original_id'] for x in inventory if not x['direct_definition_bound']]),
    required_semantics=['Retain original reference-field assignment and all scalar tail zero assignments at their existing positions.',
        'PackingSpotEnabled has Source enum32 at8 and DumpGameSnapshot bool at12; only13..15 are trailing padding.',
        'Do not turn padding into a field or select union leaves; explicit/overlap/mixed-reference tail rejected.',
        'Mark-only helper reads only the first reference lane; its complete established helper contract remains mandatory.',
        'Class init, source loads, later stores, snapshots and original Send calls are not rewritten.',
        'Only source/native candidates: no actual per-PC IL marker mapping or MIR/HIR acceptance observed.'],
    scope_limit='No proof of complete main-entry reachability: original policy graph is partial. 60 main-game methods lack this exact SP pair shape; not declared recovered.')
encoded=(json.dumps(result,ensure_ascii=False,separators=(',',':'),sort_keys=True)+'\n').encode()
compressed=gzip.compress(encoded,mtime=0)
if OUT.exists():assert OUT.read_bytes()==compressed,'refuse to replace different frozen evidence'
else:OUT.write_bytes(compressed)
print(json.dumps(dict(output=str(OUT),bytes=len(compressed),sha256=sha(compressed),inventory=70,main_game=69,exact_pair=9,candidates=8,second_reference_excluded=1,sdk_excluded=1,no_exact_main_shape=60,history_overlap=0,credit=0)))
