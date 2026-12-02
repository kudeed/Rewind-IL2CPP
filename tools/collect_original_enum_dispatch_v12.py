from pathlib import Path
import importlib.util,json,gzip,struct,runpy,sys
sys.dont_write_bytecode=True
root=Path('/data/projects/bus-fever/continuation-v11');p=root/'rewind-stage2-interface/get-model-native-tables-v1.py'
s=importlib.util.spec_from_file_location('b9_original_reader',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
md=m.Metadata(m.MD);e=m.Elf(m.SO);pins=json.loads(p.with_suffix('.json').read_text());mr=pins['metadata_registration']['words'];types=m.Types(e,md,mr)
dis=runpy.run_path('/data/projects/rewind-v11-arithmetic/tools/native_disasm.py')['disassemble']
ids={'Assembly-CSharp:0x060016BF','Assembly-CSharp:0x060016CA','Assembly-CSharp:0x060016CB'}
with gzip.open(root/'rewind-stage6-interface/c1-prerequisites-v12.json.gz','rt') as f:records=[x for x in json.load(f)['methods'] if x['original_id'] in ids]
out={'types':[],'methods':[]}
for index in [1816,1826,1883]:
 t=md.typedef(index);row=struct.unpack_from('<7iI8i8HII',md.data,t['row_offset']);t['fields']=[];t['element_type']=types.at_index(row[5]);t['raw_row_hex']=md.data[t['row_offset']:t['row_offset']+88].hex()
 size_va=e.pointer(mr['typeDefinitionsSizes']+8*index);t['raw_sizes']={'address':m.hx(size_va),'words':e.unpack('<4I',size_va),'bytes':e.raw(size_va,16).hex()}
 for fi in range(row[8],row[8]+row[18]):
  at=md.sections[11][0]+12*fi;name,ti,token=struct.unpack_from('<iiI',md.data,at);ft=types.at_index(ti)
  if int(ft['bits'],16)&0x10:continue
  t['fields'].append({'index':fi,'name':md.string(name),'type':ft,'row_offset':at,'raw_hex':md.data[at:at+12].hex()})
 out['types'].append(t)
for x in records:
 mi=x['method_index'];met=md.method(mi);mrw=struct.unpack_from('<iiiIiiIHHHH',md.data,met['row_offset']);pars=[]
 for pi in range(mrw[4],mrw[4]+mrw[-1]):
  at=md.sections[10][0]+12*pi;name,token,ti=struct.unpack_from('<iIi',md.data,at)
  pars.append({'index':pi,'name':md.string(name),'type':types.at_index(ti),'row_offset':at,'raw_hex':md.data[at:at+12].hex()})
 start=int(x['native_range']['start'],16);end=int(x['native_range']['end'],16);assert end-start<4096
 sha,insns=dis(m.SO,'/data/projects/rewind/artifacts/bus-seed/runtimes/linux-x64/native/libcapstone.so',start,end)
 out['methods'].append({'id':x['original_id'],'name':x['method'],'metadata':met,'parameters':pars,'original_method_row':md.data[met['row_offset']:met['row_offset']+36].hex(),'range':x['native_range'],'disassembly_sha256':sha,'instructions':insns,'sites':x['sites'],'reachability':x['reachability']})
print(json.dumps(out,default=lambda v:v.hex() if isinstance(v,bytes) else str(v)))