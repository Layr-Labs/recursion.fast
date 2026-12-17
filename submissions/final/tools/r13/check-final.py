"""Local final-file differential tests for the optional P17 Rust reader.
Usage: python3 check-final.py /path/to/refv VK_HEX STMT_HEX out16.signed
Set LVM6_Q_BLOB to the raw Q export and REFV_MOVES per README.
The stream oracle and Lean certificate are separate checks.
"""
import os, sys, tempfile, hashlib, subprocess, time
from pathlib import Path
refv, vk, c, file = sys.argv[1:]
assert len(bytes.fromhex(vk)) == len(bytes.fromhex(c)) == 32
for env in ['LVM6_Q_BLOB','REFV_MOVES']:
    assert Path(os.environ[env]).is_file()
blob = Path(file).read_bytes()
n = int.from_bytes(blob[:8], 'little')
m = int.from_bytes(blob[8+n:16+n],'little')
assert 11698 < n <= 61936 and m == 1948 and len(blob) <= 1 << 20
def flip(b,i):
    i %= len(b)
    return b[:i]+bytes([b[i]^1])+b[i+1:]
def check(label, b=blob, pub=vk, stmt=c):
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp)/'proof.signed'
        f.write_bytes(b)
        start=time.monotonic()
        env=dict(os.environ)
        if label!='valid':
            env.pop('REFV_COMPARE_REGIONS',None)
        r = subprocess.run([refv, 'verify-full', '--shape', 'p17', '--parts', 'all',
                            '--vk', pub, '--c', stmt, str(f)], stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, text=True, timeout=1300,env=env)
        line = r.stdout.strip().splitlines()[-1] if r.stdout.strip() else ''
        ok = r.returncode == 0 and line.startswith('ACCEPT queries 1948 claims 6 body ')
        no = r.returncode == 1 and line.startswith('REJECT ')
        print(label,hashlib.sha256(b).hexdigest()[:16],round(time.monotonic()-start,3),line[:140],flush=True)
        if label=='valid' and 'REFV_COMPARE_REGIONS' in env:
            assert 'matched direct sum at three' in r.stderr
        if not (ok if label=='valid' else no):
            raise RuntimeError((r.returncode, line, r.stderr[-650:]))
check('valid')
if not os.getenv('REFV_VALID_ONLY'):
    check('public-input',stmt=flip(bytes.fromhex(c),0).hex())
    check('verification-key',pub=flip(bytes.fromhex(vk),0).hex())
    check('front',flip(blob,8+1111))
    check('first-opening',flip(blob,8+11698))
    check('last-opening',flip(blob,8+n-1))
    check('trace-count',flip(blob,8+n))
    check('first-trace-record',flip(blob,16+n+8))
    check('signature',flip(blob,-1))
    check('truncated',blob[:-1])
    check('extra-byte',blob+b'\x00')
