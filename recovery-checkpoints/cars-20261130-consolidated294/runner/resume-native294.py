from pathlib import Path
import datetime,hashlib,json,os,subprocess,resource,time
B=Path('/data/gms/13_unity/cars-recovery-20261130/consolidated294');W=Path('/var/tmp/cars-work/cars-recovery-20261130-consolidated294')
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def pin(p):return dict(path=str(p),sha256=sha(p))
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
plan=json.loads((B/'resume-plan.json').read_text())
for p in plan['pins']:assert sha(p['path'])==p['sha256'],p['path']
prior=json.loads(Path(plan['originalReceipt']['path']).read_text());commands=prior['commands'];assert len(commands)==7 and all(c['completed']and c['exitCode']==0 for c in commands[:6]) and commands[6]['exitCode']==2
failure=Path(commands[6]['log']).read_text();assert failure.startswith('System.IO.InvalidDataException: Output must be the independent MeshTail280 directory')
assert not(W/'native').exists()and not(W/'receipt-resume.json').exists()
frozen=json.loads(Path(plan['sourceManifest']['path']).read_text())
for p in frozen['files']:assert sha(p['path'])==p['sha256']
a=json.loads((B/'affected-input294.json').read_text());c=json.loads(Path(plan['input']['path']).read_text());a['output']=str(W/'native');assert a==c
assert not any(k.startswith('REWIND_')for k in os.environ)
env=dict(os.environ,DOTNET_ROOT='/data/home/dotnet-sdk',DOTNET_CLI_HOME=str(W/'dotnet-home'),NUGET_PACKAGES='/data/home/.nuget/packages',NUGET_HTTP_CACHE_PATH=str(W/'nuget-cache'),DOTNET_CLI_TELEMETRY_OPTOUT='1',DOTNET_SKIP_FIRST_TIME_EXPERIENCE='1',DOTNET_NOLOGO='1',MSBUILDDISABLENODEREUSE='1',TMPDIR=str(W/'tmp'))
cmd=['/data/home/dotnet-sdk/dotnet',plan['driver']['path'],plan['input']['path'],plan['input']['sha256'],plan['runtimePins']['path'],plan['runtimePins']['sha256']]
receipt=W/'receipt-resume.json';state=dict(complete=False,accepted=False,startedUtc=now(),plan=pin(B/'resume-plan.json'),reusedSuccessfulBuildCommands=commands[:6],priorRecoverInvocations=0,buildsRepeated=0,formalSourceEdited=False,unityExecuted=False,fullGameComplete=False,command=cmd)
def save():receipt.write_text(json.dumps(state,indent=2)+'\n')
save();print('START first-actual-recover-and-strict-63 reusedAllSuccessfulBuilds=true',flush=True);log=W/'logs/first-actual-recover-and-strict-63.log';start=time.monotonic()
with log.open('xb')as f:r=subprocess.run(cmd,cwd=B,env=env,stdout=f,stderr=subprocess.STDOUT)
state.update(exitCode=r.returncode,seconds=round(time.monotonic()-start,3),log=pin(log),finishedUtc=now())
if (W/'native/report.json').exists():
 report=json.loads((W/'native/report.json').read_text());state.update(complete=report['complete'],accepted=report['nativeEmissionAccepted'],report=pin(W/'native/report.json'),selectedCount=report['selectedRootCount'],nativeCleanCount=report['nativeCleanCount'],consolidatedCleanCount=report['cleanCount'],remainingSelectedCount=report['remainingSelectedCount'],remaining=[r['index']for r in report['methods']if not r.get('consolidatedClean')])
state['sourceInputsUnchanged']=all(sha(p['path'])==p['sha256']for p in frozen['files']);state['accepted']=state['accepted']and state['sourceInputsUnchanged'];save();print('CONSOLIDATED294_RESULT',json.dumps({k:state.get(k)for k in ['complete','accepted','selectedCount','nativeCleanCount','consolidatedCleanCount','remainingSelectedCount','remaining']}),flush=True)
raise SystemExit(0 if state['accepted']else 1)
