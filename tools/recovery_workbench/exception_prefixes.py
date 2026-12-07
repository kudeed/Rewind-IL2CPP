#!/usr/bin/env python3
"""Query pinned saved EH prefix shapes. No CFG rebuild, proof, tests or recovery.

Import addresses must come from the caller's independently established exact
native-image identity. A matching shape earns no method acceptance or impact
credit; the complete production gates and the method's remaining failures apply.
"""
from pathlib import Path
import argparse
import collections
import json
import struct
import hashlib
import sys


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def build_census(index_path, native_input_sha256, begin_catch, end_catch, allocate_exception):
    ip=Path(index_path);ib=ip.read_bytes();idx=json.loads(ib)
    require(idx['after']['native_input']['sha256']==native_input_sha256,'native image identity differs from supplied unwind identities')
    pin=idx['after']['inputs']['execution_request'];qb=Path(pin['path']).read_bytes()
    require(len(qb)==pin['bytes'] and hashlib.sha256(qb).hexdigest()==pin['sha256'],'request pin mismatch')
    q=json.loads(qb);targets={t['original_id']:t for t in q['targets']}
    require(len(targets)==len(q['targets']),'duplicate request original ID')
    family=next(f for f in idx['families'] if f['family']=='exception_regions')
    methods={m['original_id']:m for m in idx['methods']}
    require(len(methods)==len(idx['methods']) and len(set(family['original_ids']))==len(family['original_ids']),'duplicate index original ID')
    reason='lift: exception handling not reconstructed: secondary landing pad prefix has unproved effects after selector folding'
    ids=[ident for ident in family['original_ids'] if reason in methods[ident]['after']['problems']]
    audit=Path(idx['after']['audit_dir']);runtime={begin_catch,end_catch,allocate_exception}
    require(len(runtime)==3 and all(isinstance(v,int) and not isinstance(v,bool) and v>0 and v%4==0 for v in runtime),'invalid unwind import addresses')
    records=[]
    for ident in ids:
     m=methods[ident]['after'];t=targets[ident]
     require(m['native_sha256']==t['native_sha256'] and m['context_sha256']==t['context_sha256'],'native/context pin mismatch: '+ident)
     p=audit/ident.replace(':','-').replace('0x','')
     nb=(p/'native-instructions.json').read_bytes();eb=(p/'original-eh.json').read_bytes()
     n=json.loads(nb);e=json.loads(eb);require(n['original_id']==ident==e['original_id'],'saved original ID mismatch: '+ident)
     rows=n['instructions'];at={int(r['pc'],16):r for r in rows}
     start=int(m['requested_body_address'],16);end=int(m['native_end'],16)
     require(list(at)==list(range(start,end,4)) and len(at)==len(rows),'incomplete or duplicate saved instructions: '+ident)
     words=b''.join(struct.pack('<I',int(r['word'],16)) for r in rows)
     require(hashlib.sha256(words).hexdigest()==m['native_sha256'],'saved instruction bytes differ from target pin: '+ident)
     sites=e['call_sites']
     def canonical(pc):
      for _ in range(4):
       r=at.get(pc)
       if not r or r['op']!='B':return pc
       pc=int(r['target'],16)
      return pc
     def calls(s):
      return [pc for pc,r in at.items() if int(s['start'],16)<=pc<int(s['end'],16) and r['op'] in ('Bl','Blr') and int(r['target'],16) not in runtime]
     pads=sorted({canonical(int(s['landing_pad'],16)) for s in sites if s['Catches'] and calls(s)})
     def trace(pc,count):
      out=[];seen=set()
      while len(out)<count and pc in at and pc not in seen and len(seen)<40:
       seen.add(pc);r=at[pc]
       if r['op']=='B':pc=int(r['target'],16);continue
       if r['op']=='Nop':pc+=4;continue
       out.append(r);pc+=4
       if r['op'] in ('BCond','Cbz','Cbnz','Tbz','Tbnz','Br','Ret','Brk','Udf'):break
      return out,pc
     def fmt(r):return {'pc':r['pc'],'word':r['word'],'op':r['op'],'target':r['target'],'rd':r['Rd'],'rn':r['Rn'],'rm':r['Rm'],'imm':r['Imm']}
     close=[];stores=[];spills=[]
     for pad in pads:
      rr,pc=trace(pad,4)
      if len(rr)==4:
       sreg=rr[0]['Rd'];ereg=rr[1]['Rd']
       if 19<=sreg<=28 and 19<=ereg<=28 and sreg!=ereg and int(rr[0]['word'],16)==(0xAA0103E0|sreg) and int(rr[1]['word'],16)==(0xAA0003E0|ereg) and rr[2]['op']=='Bl' and int(rr[2]['target'],16)==end_catch and int(rr[3]['word'],16)==(0x2A0003E1|(sreg<<16)):
        join=canonical(pc);other=[]
        for opad in pads:
         rx,nextpc=trace(opad,1)
         if opad!=pad and rx and int(rx[0]['word'],16)==(0xAA0003E0|ereg) and canonical(nextpc)==join:other.append(hex(opad))
        if other:close.append({'primary':hex(pad),'others':other,'join':hex(join),'saved_selector':sreg,'saved_exception':ereg,'private':list(map(fmt,rr))})
      r=at[pad]
      if r['op']=='Str' and r['Rn']==32 and not r['Vector'] and r['mode']=='Offset':
       item={'pad':hex(pad),'store':fmt(r),'width':r['Size'],'join':hex(canonical(pad+4))}
       spills.append(item)
       if r['Rd']==31 and r['Size']==4 and not r['Is64'] and canonical(pad+4) in pads:stores.append(item)
     records.append({'original_id':ident,'native_sha256':m['native_sha256'],'context_sha256':m['context_sha256'],'native_json_sha256':hashlib.sha256(nb).hexdigest(),'eh_json_sha256':hashlib.sha256(eb).hexdigest(),'catch_exit_pairs':close,'zero_frame_prefixes':stores,'other_direct_frame_stores':spills if not stores else [],'canonical_program_pads':[hex(p) for p in pads]})
    groups=collections.Counter()
    for ident in family['original_ids']:
     for reason0 in methods[ident]['after']['problems']:
      if reason0.startswith('lift: exception handling not reconstructed:'):
       key='undecoded cleanup rejoins retained code' if 'undecoded LSDA cleanup entry' in reason0 else reason0.removeprefix('lift: exception handling not reconstructed: ')
       groups[key]+=1
    out={'schema':'saved-eh-prefix-shape-census-v1','mode':'saved-bytes-only; no CFG rebuild, production proof, Model, Recover, tests, or acceptance credit','index':{'path':str(ip),'sha256':hashlib.sha256(ib).hexdigest()},'execution_request':pin,'source':idx['after']['source'],'family_count':len(family['original_ids']),'first_refusal_counts':dict(groups),'prefix_effect_count':len(ids),'catch_exit_candidate_ids':[r['original_id'] for r in records if r['catch_exit_pairs']],'zero_frame_prefix_ids':[r['original_id'] for r in records if r['zero_frame_prefixes']],'other_direct_frame_store_ids':[r['original_id'] for r in records if r['other_direct_frame_stores']],'required_before_counting_impact':['exact active inner-catch ownership and normal-end dominance','actual existing selector-fold result and complete current CFG','common-suffix clobber/read proof and exact first overwrite','separate later EH/HIR/emission/readback/access review'],'records':records}
    out['shape_inputs']={'native_input_sha256':native_input_sha256,'begin_catch':hex(begin_catch),'end_catch':hex(end_catch),'allocate_exception':hex(allocate_exception),'identity_source':'explicit caller inputs; this reader does not discover import semantics'}
    return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", required=True, type=Path)
    parser.add_argument("--native-input-sha256", required=True)
    parser.add_argument("--begin-catch", required=True, type=lambda s: int(s, 0))
    parser.add_argument("--end-catch", required=True, type=lambda s: int(s, 0))
    parser.add_argument("--allocate-exception", required=True, type=lambda s: int(s, 0))
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)
    try:
        result = build_census(args.index, args.native_input_sha256,
                              args.begin_catch, args.end_catch, args.allocate_exception)
        payload = json.dumps(result, indent=2, allow_nan=False) + "\n"
        # Reports are new saved evidence. Do not replace an earlier result.
        with args.output.open("x", encoding="utf-8") as output:
            output.write(payload)
    except (OSError, ValueError, KeyError, TypeError, OverflowError) as exc:
        print("exception-prefix-census refused: " + str(exc), file=sys.stderr)
        return 2
    print(json.dumps({key: result[key] for key in
        ("family_count", "prefix_effect_count", "catch_exit_candidate_ids",
         "zero_frame_prefix_ids", "other_direct_frame_store_ids")}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
