from pathlib import Path
import os,sys,json,hashlib,shutil,subprocess,time,datetime,traceback,resource
S=Path('/data/gms/13_unity/cars-recovery-20261130');C=S/'consolidated284';B=S/'consolidated298'
W=Path('/var/tmp/cars-work/cars-recovery-20261130-consolidated298');SRC=W/'src/Rewind.Analysis'
BIN=Path('/var/tmp/cars-work/cars-recovery-20261130-mesh-tail280-identity-r3-managed/fixture/bin')
DOT=Path('/data/home/dotnet-sdk/dotnet')
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,v):Path(p).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def execute():
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 frozen=json.loads((B/'merged-sources.json').read_text())
 prepared=json.loads((B/'prepared.json').read_text())
 assert sha(B/'tool/Program.cs')==prepared['driverSha256']
 assert sha(B/'affected-input298.json')==prepared['inputSha256']
 assert sha(B/'run.py')==prepared['runnerSha256']
 assert sha(B/'merged-sources.json')==prepared['sourceManifestSha256']
 for pin in prepared['toolPins']:assert sha(pin['path'])==pin['sha256'], 'Frozen tool/config drift'
 assert frozen.get('readyToExecute') is True, 'Reviewed remaining-method repair required'
 pins=frozen['files']
 for p in pins:assert sha(p['path'])==p['sha256'],'Frozen source changed'
 assert not any(k.startswith('REWIND_') for k in os.environ),'Unexpected recovery override'
 rec={'startedUtc':now(),'stage':'start','complete':False,'accepted':False,'commands':[],'formalSourceEdited':False,'fullGameComplete':False}
 path=W/'receipt.json';assert not path.exists(),'Preserve previous execution receipt'
 env=os.environ.copy()
 for p in [W/'tmp',W/'dotnet-home',W/'nuget-cache',W/'logs']:p.mkdir(exist_ok=True)
 env.update(DOTNET_ROOT=str(DOT.parent),DOTNET_CLI_HOME=str(W/'dotnet-home'),NUGET_PACKAGES='/data/home/.nuget/packages',NUGET_HTTP_CACHE_PATH=str(W/'nuget-cache'),
  DOTNET_CLI_TELEMETRY_OPTOUT='1',DOTNET_SKIP_FIRST_TIME_EXPERIENCE='1',DOTNET_NOLOGO='1',MSBUILDDISABLENODEREUSE='1',TMPDIR=str(W/'tmp'))
 def run(label,args,allowed=(0,)):
  rec['stage']=label;cmd={'label':label,'argv':[str(x) for x in args],'completed':False};rec['commands'].append(cmd);save(path,rec)
  log=W/'logs'/(label+'.log');start=time.monotonic();print('START',label,flush=True)
  with log.open('x') as f:r=subprocess.run(cmd['argv'],cwd=B,env=env,stdout=f,stderr=subprocess.STDOUT)
  cmd.update(completed=True,exitCode=r.returncode,seconds=round(time.monotonic()-start,3),log=str(log),sha256=sha(log));save(path,rec)
  print('FINISH',label,'exit',r.returncode,'seconds',cmd['seconds'],flush=True)
  if r.returncode not in allowed:
   print('\n'.join(log.read_text(errors='replace').splitlines()[-22:]),flush=True)
   raise RuntimeError('Failed '+label)
  return r.returncode
 try:
  flags=['-p:NuGetAudit=false','-p:TreatWarningsAsErrors=true','-p:UseSharedCompilation=false','-nodeReuse:false','-m:1']
  coreReuse=json.loads((B/'reused-core-build.json').read_text())
  assert sha(coreReuse['receipt']['path'])==coreReuse['receipt']['sha256']
  for entry in coreReuse['files']:assert sha(entry['path'])==entry['sha256'] and sha(entry['original'])==entry['sha256']
  rec['reusedSuccessfulCoreBuild']=coreReuse;save(path,rec)
  for label,proj in [('analysis',W/'analysis/Rewind.Analysis.csproj'),('output',W/'output/Rewind.Output.csproj'),('driver',B/'tool/Driver298.csproj')]:
   run('restore-'+label,[DOT,'restore',proj,'--configfile',B/'NuGet.offline.config']+flags)
   run('build-'+label,[DOT,'build',proj,'-c','Release','--no-restore']+flags)
  analysis=list((W/'analysis').rglob('Rewind.Analysis.dll'))
  analysis=[p for p in analysis if 'obj' not in p.parts]
  assert len(analysis)==1,analysis
  expected=W/'analysis/bin/Rewind.Analysis.dll'
  assert analysis[0]==expected,analysis
  runtime=[]
  for name in ['Rewind.Analysis','Rewind.Core','Rewind.Output','Mono.Cecil']:
   p=expected if name=='Rewind.Analysis' else W/({'Rewind.Core':'core','Rewind.Output':'output'}[name])/'bin'/(name+'.dll') if name in ('Rewind.Core','Rewind.Output') else BIN/(name+'.dll')
   runtime.append({'assembly':name,'referencePath':str(p),'sha256':sha(p)})
  save(B/'runtime-pins298.json',{'files':runtime,'sourceManifestSha256':sha(B/'merged-sources.json')})
  for p in pins:assert sha(p['path'])==p['sha256'],'Frozen source changed during build'
  inp=B/'affected-input298.json';rp=B/'runtime-pins298.json'
  code=run('recover-and-strict-3-once',[DOT,W/'driver/bin/Driver298.dll',inp,sha(inp),rp,sha(rp)],allowed=(0,1,2))
  assert code!=2,'Recovery worker failed; exact failure preserved'
  report=json.loads((W/'native/report.json').read_text())
  assert report['selectedRootCount']==3 and report['rootRecoverInvocations']==3 and len(report['methods'])==3, 'Exact single-recovery root count differs'
  assert {r['index'] for r in report['methods']}=={29690,29784,30196}, 'Original selected set differs'
  assert all(r['count']==1 for r in report['perRootRecoverCounts']), 'Repeated root recovery'
  rec['inherited297CleanCount']=14
  rec['inherited297Report']={'path':str(Path('/var/tmp/cars-work/cars-recovery-20261130-consolidated297/native/report.json')),'sha256':'179c0e9cc1c98d4f9ac6e98ddb1a135885ba1a9c95bbb636cde5d4ee01914bd1'}
  rec.update(complete=report['complete'],accepted=report['nativeEmissionAccepted'],selectedCount=report['selectedRootCount'],
   nativeCleanCount=report['nativeCleanCount'],consolidatedCleanCount=report['cleanCount'],
   remainingSelectedCount=report['remainingSelectedCount'],report={'path':str(W/'native/report.json'),'sha256':sha(W/'native/report.json')},
   remaining=[r['index'] for r in report['methods'] if not r.get('consolidatedClean')],stage='complete')
  print('REPAIR298_RESULT',json.dumps({k:rec[k] for k in ['complete','accepted','selectedCount','nativeCleanCount','consolidatedCleanCount','remainingSelectedCount','remaining']}),flush=True)
 except Exception as e:
  rec.update(failedStage=rec['stage'],stage='failed',error=str(e),traceback=traceback.format_exc())
  print(rec['traceback'],flush=True);return 2
 finally:
  rec['finishedUtc']=now();save(path,rec)
 return 0 if rec['accepted'] else 1
if __name__=='__main__':
 if sys.argv[1:]==['--execute']:sys.exit(execute())
 else:raise SystemExit('Use --execute')
