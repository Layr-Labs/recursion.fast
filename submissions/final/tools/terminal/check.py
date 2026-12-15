"""Replay synthetic examples. With two optional arguments also check with refv and negative50."""
from pathlib import Path
import hashlib, json, sys, subprocess, tempfile
root = Path(__file__).resolve().parent
rows = json.loads((root/'results.json').read_text())
if len(sys.argv) not in (1,3) or not __debug__:
    raise SystemExit('usage: python3 check.py [path/to/refv path/to/negative50]')
for row in rows:
    seed = row['seed']
    data = (root/f'{seed}.trace').read_bytes()
    vk, c, signed = data[:32].hex(), data[32:64].hex(), data[64:]
    size = int.from_bytes(signed[:8],'little')
    wire = signed[8:8+size]
    assert len(wire) == size == row['bytes'] and size < 50*1024
    assert hashlib.sha256(wire).hexdigest() == row['sha256']
    assert size == row['front'] + sum(t['payload'] for t in row['trees']) + row['padding']
    assert int.from_bytes(signed[size+8:size+16],'little') == 1681
    print(seed, size, row['sha256'],flush=True)
    if len(sys.argv) == 1:
        continue
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        f = d/'full6.signed'
        f.write_bytes(signed)
        key = '5a'*32  # the public synthetic test oracle
        (d/'meta.txt').write_text(f'vk {vk}\nc {c}\nkey {key}\n')
        subprocess.run([sys.argv[1], 'verify-full', '--vk', vk, '--c', c, '--key', key, f],check=True)
        args = [str(t['firstLabel']) for t in row['trees']]
        subprocess.run([sys.argv[2], d, d/'negatives', *args],check=True)
        assert len(list((d/'negatives').iterdir())) == 19
