#!/usr/bin/env python3
"""One real 29472 recovery from frozen W298 sources plus the reviewed generic fix."""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import os
import resource
import shutil
import subprocess
import time
import traceback
from xml.sax.saxutils import escape

BASE = Path('/data/gms/13_unity/cars-recovery-20261130/source/native29472-fix')
PARENT = Path('/var/tmp/cars-work/cars-recovery-20261130-consolidated298')
OUT = Path('/var/tmp/cars-work/cars-recovery-20261130-native29472-r1')
DOTNET = '/data/home/dotnet-sdk/dotnet'


def need(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def load(path):
    return json.loads(Path(path).read_bytes())


def pin(path):
    path = Path(path)
    return {'path': str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}


def check(item):
    need(pin(item['path'])['sha256'] == item['sha256'], 'Frozen input changed: ' + item['path'])


def save(path, content):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x') as stream:
        json.dump(content, stream, ensure_ascii=False, indent=2)
        stream.write('\n')


def project(path, assembly, sources, references, output, executable=False, native=False):
    properties = {'TargetFramework': 'net10.0', 'LangVersion': 'latest', 'Nullable': 'enable',
                  'ImplicitUsings': 'enable', 'AllowUnsafeBlocks': 'true', 'TreatWarningsAsErrors': 'true',
                  'EnableDefaultCompileItems': 'false', 'UseSharedCompilation': 'false',
                  'NuGetAudit': 'false', 'UseAppHost': 'false',
                  'AppendTargetFrameworkToOutputPath': 'false', 'AppendRuntimeIdentifierToOutputPath': 'false',
                  'AssemblyName': assembly, 'OutputPath': str(output) + '/'}
    if executable:
        properties['OutputType'] = 'Exe'
    lines = ['<Project Sdk="Microsoft.NET.Sdk">', '<PropertyGroup>']
    lines += ['<' + key + '>' + escape(value) + '</' + key + '>' for key, value in properties.items()]
    lines += ['</PropertyGroup>', '<ItemGroup>']
    lines += ['<Compile Include="' + escape(str(source)) + '" />' for source in sources]
    for name, reference in references.items():
        lines += ['<Reference Include="' + name + '"><HintPath>' + escape(str(reference)) +
                  '</HintPath><Private>true</Private></Reference>']
    if native:
        lines += ['<None Include="' + str(OUT / 'dependencies/libcapstone.so') +
                  '" Link="libcapstone.so" CopyToOutputDirectory="PreserveNewest" />']
    lines += ['</ItemGroup>', '</Project>']
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text('\n'.join(lines) + '\n')


def main():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    parser = argparse.ArgumentParser()
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--prepared-sha256', required=True)
    args = parser.parse_args()
    need(args.execute, 'Root --execute required')
    need(pin(BASE / 'prepared.json')['sha256'] == args.prepared_sha256, 'Prepared package changed')
    prepared = load(BASE / 'prepared.json')
    for item in prepared['pins']:
        check(item)
    inventory = load(BASE / 'baseline-inventory.json')
    for item in inventory:
        check(item)
    affected = load(BASE / 'affected-input.json')
    for item in [affected['native'], affected['metadata']] + affected['signaturePins']:
        check(item)
    need(Path('/data/gms/06_il2cpp/dll_default').is_dir(), 'Original strict assembly resolver missing')
    need(not OUT.exists(), 'Preserve existing attempt: ' + str(OUT))
    OUT.mkdir()
    for directory in ['dependencies', 'logs', 'tmp', 'dotnet-home', 'nuget-http', 'nuget-packages']:
        (OUT / directory).mkdir()
    state = {'schema': 'native-exclusive-allocation29472-run/v1', 'complete': False,
             'prepared': pin(BASE / 'prepared.json'), 'commands': [], 'rootSelection': [29472],
             'startedUtc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
             'wholeGameRevalidated': False, 'sourceIntegrated': False, 'unityExecuted': False,
             'parent227RenderedAgain': False, 'parent80RecoveredAgain': False}
    environment = dict(os.environ)
    environment.update(DOTNET_ROOT='/data/home/dotnet-sdk', DOTNET_CLI_HOME=str(OUT / 'dotnet-home'),
                       DOTNET_CLI_TELEMETRY_OPTOUT='1', DOTNET_NOLOGO='1', DOTNET_EnableDiagnostics='0',
                       NUGET_PACKAGES=str(OUT / 'nuget-packages'), NUGET_HTTP_CACHE_PATH=str(OUT / 'nuget-http'),
                       MSBUILDDISABLENODEREUSE='1', TMPDIR=str(OUT / 'tmp'))

    def run(label, argv, seconds=300):
        log = OUT / 'logs' / (label + '.log')
        entry = {'label': label, 'argv': argv}
        state['commands'].append(entry)
        state['stage'] = label
        print('START', label, flush=True)
        start = time.monotonic()
        with log.open('xb') as stream:
            result = subprocess.run(argv, cwd=OUT, env=environment, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=seconds)
        entry.update(exitCode=result.returncode, seconds=round(time.monotonic()-start, 3), log=pin(log))
        print('FINISH', label, 'exit', result.returncode, flush=True)
        need(result.returncode == 0, label + ' failed; inspect ' + str(log))

    try:
        shutil.copytree(PARENT / 'src', OUT / 'src')
        for item in inventory:
            path = Path(item['path'])
            if path.parent == PARENT / 'driver/bin':
                shutil.copy2(path, OUT / 'dependencies' / path.name)
        patch_records = []
        for item in prepared['overlays']:
            target = OUT / item['relative']
            if item['beforeSha256'] is None:
                need(not target.exists(), 'New overlay path collision: ' + str(target))
            else:
                need(pin(target)['sha256'] == item['beforeSha256'], 'Patch parent drift: ' + str(target))
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(BASE / item['overlay'], target)
            need(pin(target)['sha256'] == item['afterSha256'], 'Overlay copy differs')
            patch_records.append({'target': pin(target), 'beforeSha256': item['beforeSha256']})
        save(OUT / 'patch-receipt.json', patch_records)
        (OUT / 'NuGet.offline.config').write_text('<configuration><packageSources><clear /></packageSources></configuration>\n')
        dependency_names = ['Rewind.Core', 'Iced', 'Gee.External.Capstone']
        references = {name: OUT / 'dependencies' / (name + '.dll') for name in dependency_names}
        analysis_project = OUT / 'analysis/Rewind.Analysis.csproj'
        project(analysis_project, 'Rewind.Analysis', [OUT / 'src/Rewind.Analysis/**/*.cs'], references, OUT / 'analysis/bin')
        build_flags = ['-p:NuGetAudit=false', '-p:TreatWarningsAsErrors=true', '-p:UseSharedCompilation=false', '-nodeReuse:false', '-m:1']
        run('restore-analysis', [DOTNET, 'restore', str(analysis_project), '--configfile', str(OUT / 'NuGet.offline.config'), *build_flags])
        run('build-analysis', [DOTNET, 'build', str(analysis_project), '-c', 'Release', '--no-restore', *build_flags])
        names = ['Rewind.Core', 'Rewind.Output', 'Iced', 'Gee.External.Capstone', 'ICSharpCode.Decompiler',
                 'Mono.Cecil', 'Mono.Cecil.Mdb', 'Mono.Cecil.Pdb', 'Mono.Cecil.Rocks']
        references = {name: OUT / 'dependencies' / (name + '.dll') for name in names}
        references['Rewind.Analysis'] = OUT / 'analysis/bin/Rewind.Analysis.dll'
        driver_project = OUT / 'driver/Native29472.csproj'
        project(driver_project, 'Native29472', sorted((BASE / 'tool').glob('*.cs')), references, OUT / 'driver/bin', executable=True, native=True)
        run('restore-driver', [DOTNET, 'restore', str(driver_project), '--configfile', str(OUT / 'NuGet.offline.config'), *build_flags])
        run('build-driver', [DOTNET, 'build', str(driver_project), '-c', 'Release', '--no-restore', *build_flags])
        runtime = {'files': [{'assembly': name, 'referencePath': str(path), 'sha256': pin(path)['sha256']}
                             for name, path in references.items() if name in ['Rewind.Analysis', 'Rewind.Core', 'Rewind.Output', 'Mono.Cecil']]}
        save(OUT / 'runtime-pins.json', runtime)
        run('recover-and-strict-one-original-method', [DOTNET, str(OUT / 'driver/bin/Native29472.dll'),
            str(BASE / 'affected-input.json'), pin(BASE / 'affected-input.json')['sha256'],
            str(OUT / 'runtime-pins.json'), pin(OUT / 'runtime-pins.json')['sha256']], 900)
        report = load(OUT / 'native/report.json')
        proof = load(OUT / 'native/29472.stack-allocation-proof.json')
        need(report['nativeEmissionAccepted'] and report['selectedRootCount'] == 1 and report['rootRecoverInvocations'] == 1,
             'Targeted actual native/strict gate not accepted')
        need(proof['complete'] and proof['allEmittedReadsDefinitelyAllocated'], 'Actual emitted branch storage proof failed')
        state.update(complete=True, stage='complete', nativeAccepted=True, report=pin(OUT / 'native/report.json'),
                     stackAllocationProof=pin(OUT / 'native/29472.stack-allocation-proof.json'))
    except Exception as error:
        state['error'] = str(error)
        state['traceback'] = traceback.format_exc()
    finally:
        state['finishedUtc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        save(OUT / 'receipt.json', state)
        print(json.dumps({'complete': state['complete'], 'receipt': pin(OUT / 'receipt.json'), 'error': state.get('error')}, ensure_ascii=False))
    return 0 if state['complete'] else 2


if __name__ == '__main__':
    raise SystemExit(main())
