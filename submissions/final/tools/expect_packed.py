"""Check the native stopping tables and estimate opening costs for 240-byte rows."""
from pathlib import Path
import re

import expect61 as law


root = Path(__file__).resolve().parents[1]
rust = (root / 'prover/crates/r3core/src/open6.rs').read_text()
prices = [2**64 / threshold for threshold in (1674810268376, 11782800016605, 31908386740755)]
other = [(4503599627370496, 6), (4504856562795383, 4), (4961850926681788, 5), (1356948387095070, 1)]
law.PAIRED[:] = prices
law.EXTRA[:] = [2**64 / threshold for threshold, count in other for _ in range(count)] + [1]*3
law.LEVELS[0] = law.geometry(23, 35, 240)
lengths, limits = law.policy(root)
assert len(lengths) == 10 and lengths[-1] == 59001
cap = int(re.search(r'payload_cap == 59_001 \{ (\d+_\d+) \}', rust)[1])
assert cap in lengths
sizes, runs = law.refit(None, caps=[cap], trial_price=73730/6.32/215e6, fixed_lengths=lengths)
assert sizes[-1] == cap and runs[0] == [(cap, limits[0](cap))]
for level in (1, 2):
    body = rust.split(f'const L{level}:')[1].split('= &[')[1].split('];')[0]
    entries = [(int(start), int(limit)) for start, limit in re.findall(r'\((\d+), (\d+)\)', body)]
    assert runs[level] == entries
print('Native proof sizes', [14767 + length for length in sizes])
law.evaluate('packed', (sizes, limits))
