import collections
import fcntl
import hashlib
import json
import os
from pathlib import Path
import stat
from datetime import datetime, timezone

V = Path('/data/projects/bus-fever/continuation-v11/checkpoint-v17')
OUT = Path('/data/projects/bus-fever/continuation-v11/checkpoint-v18/storage/frozen-v16-five-batches-r1.json')
LOCK = Path('/data/projects/bus-fever/rewind-heavy-validation.lock')
EXPECTED = {
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r5/runner/result.json'): '0bfb7d84847a13e372289591acaedeca8b1675e5c59d4f07d310b25a6b9b9a5a',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r5/execution-request.json'): '05ada47d924d7af1045bce0bfb850e9bda25953f6d886b428303acab94666475',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r6/runner/result.json'): '49af3b531f0f156a94667303860714035667f717f53b8940f5c4f297a5ecba5f',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r6/execution-request.json'): '8437791bbaedc33d5482017389082b48dd93905da4d0dcdc81341f21f11ad1cc',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r8/runner/result.json'): 'b34b0f10c366f3eb577a15f4de90e442e0e48a18538a9332945be1aea80628bf',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r8/execution-request.json'): '1a54b4c8e624a065e98555a67793b6ac15c200185292eb8bf5783f070ef64450',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r9/runner/result.json'): '2a3f47133a8a4e17dac07221af759a3acc2532f1b14565353b6e765691acfff6',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r9/execution-request.json'): 'a03dce178de58075771ec429b17fbf1562af8457f8620569e72a94fb250cbb1a',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r10/runner/result.json'): '858c5f8af1c0d1ea01cf64f14a89ede81c9b15671a7f3864644ecc7c3b9deb5c',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r10/execution-request.json'): 'b13d63e17ba2d3a31a45d87bfc4f7ccc8f8e91e32c3325affb0e9eb2e769b93d',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v17/central-recovery-batch-r11/execution-request.json'): '30abf2401b7a52f51ca65369cbc019fe92f2e4793ba81ecfc96bd789217c7663',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v17/central-recovery-batch-r11/audits/central801-continuation-r11/observations.json'): 'daeaab4f56ab894b071f3dd686208738aa40d4c8c5f0f3043d84ebc179ef3876',
    Path('/data/projects/bus-fever/continuation-v11/checkpoint-v17/central-recovery-batch-r11/audits/central801-continuation-r11/independent-readback.json'): '0bf7d58943f9567a97a6445a71bb19744a420c72d9a9779fea04913152a49a79',
    V / 'central-recovery-batch-r10/execution-request.json': '622b33628bede9066414bd712967f6e83b1771a22a48ab3f1831de7e4d490793',
    V / 'central-recovery-batch-r10/runner/result.json': 'e4f8fa75fe04531a0b2e8f91c976575712a316ae7537fd06389f0965771740ee',
    V / 'central-recovery-batch-r10/audits/central801-continuation-r10/independent-readback.json': 'b198eb607d3526ef5cc567e675b4abb6d502c191798bb247792fabce4761de54',
    V / 'central-recovery-batch-r10/audits/central801-continuation-r10/observations.json': 'e47889270e5156d6842ede57b6e3e430b7720dfc2b8a2cebd277aa32dba12399',
    V / 'global-ledger-r10/summary.json': '949ea84232debe89c216da6bd7435e7f9dff67a38212d19897fa852088332985',
}

def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda: f.read(1048576), b''):
            h.update(chunk)
    return h.hexdigest()

def free(p):
    s = os.statvfs(p)
    return s.f_bavail * s.f_frsize

assert not OUT.exists(), 'Completed dedup receipt already exists; do not replay.'
with LOCK.open('a') as guard:
    fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
    for p, h in EXPECTED.items():
        assert sha(p) == h, str(p)
    buckets = collections.defaultdict(list)
    roots = [Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r5'), Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r6'), Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r8'), Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r9'), Path('/data/projects/bus-fever/continuation-v11/checkpoint-v16/central-recovery-batch-r10')]
    for root in roots:
        assert (root / 'runner/result.json').is_file()
        for parent, dirs, names in os.walk(root):
            dirs[:] = [d for d in dirs if not (Path(parent) / d).is_symlink()]
            for name in names:
                p = Path(parent) / name
                s = p.lstat()
                if not stat.S_ISREG(s.st_mode) or s.st_size < 4096:
                    continue
                buckets[(s.st_size, s.st_mode, s.st_uid, s.st_gid, s.st_dev)].append((p, s))
    cached = {}
    groups = []
    for key, rows in buckets.items():
        if len({(s.st_dev, s.st_ino) for p, s in rows}) < 2:
            continue
        contents = collections.defaultdict(list)
        for p, s in rows:
            ino = (s.st_dev, s.st_ino)
            if ino not in cached:
                cached[ino] = sha(p)
            contents[cached[ino]].append((p, s))
        for h, same in contents.items():
            if len({(s.st_dev, s.st_ino) for p, s in same}) > 1:
                # Keep the inode already serving most references, including any
                # immutable reference outside this closed-batch selection.
                same.sort(key=lambda x: (-x[1].st_nlink, str(x[0])))
                groups.append((h, same))
    before = {'data': free('/data'), 'root': free('/')}
    changes = []
    logical_references = 0
    for h, rows in groups:
        canonical, original = rows[0]
        assert sha(canonical) == h
        for dest, old in rows[1:]:
            current = dest.lstat()
            assert (current.st_dev, current.st_ino, current.st_size, current.st_mtime_ns) == (old.st_dev, old.st_ino, old.st_size, old.st_mtime_ns)
            if current.st_ino == original.st_ino:
                continue
            assert sha(dest) == h
            tmp = dest.with_name(dest.name + '.immutable-dedup-v16-v18-tmp')
            assert not tmp.exists()
            os.link(canonical, tmp)
            os.replace(tmp, dest)
            after = dest.lstat()
            assert (after.st_dev, after.st_ino, after.st_size, after.st_mode, after.st_uid, after.st_gid) == (original.st_dev, original.st_ino, original.st_size, original.st_mode, original.st_uid, original.st_gid)
            changes.append({'path': str(dest), 'canonical': str(canonical), 'sha256': h, 'bytes': old.st_size, 'old_inode': old.st_ino, 'old_nlink': old.st_nlink, 'old_mtime_ns': old.st_mtime_ns, 'mode': old.st_mode, 'uid': old.st_uid, 'gid': old.st_gid})
            logical_references += old.st_size
    for p, h in EXPECTED.items():
        assert sha(p) == h, str(p)
    result = {
        'schema': 'mj0-v17-immutable-batch-content-dedup-v1',
        'created_utc': datetime.now(timezone.utc).isoformat(),
        'scope': [str(p) for p in roots],
        'original_model_recover_lift_executions': 0,
        'all_original_paths_bytes_hashes_ownership_modes_preserved': True,
        'individual_mtime_changes_recorded': True,
        'closed_batches_must_never_be_replayed_or_written_in_place': True,
        'critical_pins_unchanged': {str(p): h for p, h in EXPECTED.items()},
        'duplicate_groups': len(groups), 'linked_paths': len(changes),
        'logical_duplicate_bytes': logical_references,
        'free_before': before,
        'free_after_before_receipt': {'data': free('/data'), 'root': free('/')},
        'changes': changes,
    }
    with OUT.open('x') as f:
        json.dump(result, f, ensure_ascii=False, indent=2)
        f.write(chr(10))
        f.flush()
        os.fsync(f.fileno())
    print(json.dumps({k: v for k, v in result.items() if k != 'changes'}))
    print(json.dumps({'receipt': str(OUT), 'bytes': OUT.stat().st_size, 'sha256': sha(OUT), 'free_after_receipt': {'data': free('/data'), 'root': free('/')}}))
