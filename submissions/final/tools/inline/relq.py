"""relq.py QBLOB_S LEAN_DIR: rebuild the relation circuit from the package and compare it with the embedded one.

Reads `prover/qblob.s` (the base circuit `lvm6_qblob`, the delta `lvm6_qblob_reld`, the relation circuit's length and
Keccak-256) and the inline set of `lean/Lvm6DataInl*.lean`. Runs the plan of `lean/Lvm6Inline.lean` on the base
circuit's entries (`inl.plan`), substitutes (`inl.inline`), drops the inlined words from `OUT`, encodes the result
in the compact form (`qc.encode`) and checks three things:

  1. the delta, applied to the base circuit, gives a file of the embedded length and Keccak-256;
  2. the circuit rebuilt here has the same payload, byte for byte, as that file;
  3. no entry of the relation circuit names an inlined word.

Python 3.11 or later, no dependencies; about a minute and 3 GB of memory.
"""
import sys, os, glob, importlib.util
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import qc, inl


def unescape(s):
    out = bytearray(); i = 0
    while i < len(s):
        c = s[i]
        if c != '\\':
            out.append(ord(c)); i += 1; continue
        i += 1; c = s[i]
        if c.isdigit():
            v = 0; k = 0
            while i < len(s) and s[i].isdigit() and k < 3:
                v = v * 8 + ord(s[i]) - 48; i += 1; k += 1
            out.append(v & 255)
        else:
            out.append({'b': 8, 'f': 12, 'n': 10, 'r': 13, 't': 9, 'v': 11}.get(c, ord(c))); i += 1
    return out


def read_qblob(path):
    blobs = {}; label = None
    for line in open(path):
        if line[:1].isalpha() and line.rstrip().endswith(':'):
            label = line.rstrip()[:-1]; blobs[label] = bytearray(); continue
        s = line.strip()
        if label is None:
            continue
        if s.startswith('.ascii'):
            body = s[6:].strip(); blobs[label] += unescape(body[1:-1])
        elif s.startswith('.quad'):
            blobs[label] += b''.join(int(x, 0).to_bytes(8, 'little') for x in s[5:].split(','))
        elif s.startswith('.byte'):
            blobs[label] += bytes(int(x, 0) for x in s[5:].split(','))
    n = int.from_bytes(blobs['lvm6_qblob_len'][:8], 'little')
    dn = int.from_bytes(blobs['lvm6_qblob_reld_len'][:8], 'little')
    rn = int.from_bytes(blobs['lvm6_qblob_rel_len'][:8], 'little')
    return bytes(blobs['lvm6_qblob'][:n]), bytes(blobs['lvm6_qblob_reld'][:dn]), rn, bytes(blobs['lvm6_qblob_rel_keccak'][:32])


def main():
    qblob, lean = sys.argv[1], sys.argv[2]
    spec = importlib.util.spec_from_file_location('qa', os.path.join(here, '..', '..', 'prover', 'tools', 'qblob-asm.py'))
    qa = importlib.util.module_from_spec(spec); spec.loader.exec_module(qa)
    base, delta, rn, rh = read_qblob(qblob)
    rel = qa.undelta(base, delta)
    ok1 = len(rel) == rn and qa.keccak256(rel) == rh
    print(f'1. delta -> relation circuit: {len(rel)} B, Keccak-256 {qa.keccak256(rel).hex()}: {"ok" if ok1 else "MISMATCH"}')
    mods = sorted(glob.glob(os.path.join(lean, 'Lvm6DataInl[0-9]*.lean')), key=lambda p: int(''.join(c for c in os.path.basename(p) if c.isdigit())))
    items = inl.decode_set(bytes.fromhex(inl.read_hex_modules(mods, 'inlHex')))
    q = qc.decode(base)
    ents = qc.ents_val(q)
    D, S = inl.plan(ents, 0, 1 << 20, items)
    out = inl.inline(ents, D, S)
    outs = [(x, y) for (x, y) in q['outs'] if y not in D]
    mine = qc.encode(q, ents=out, outs=outs)
    ok2 = mine[qc.HDR:] == rel[qc.HDR:]
    print(f'2. plan accepted: {len(items)} items, {len(D)} words defined, {len(S)} rows deleted; {len(ents)} -> {len(out)} entries; '
          f'payload equal to the embedded relation circuit: {"ok" if ok2 else "MISMATCH"}')
    ok3 = all(e[2] not in D for e in out)
    print(f'3. no entry on an inlined word: {"ok" if ok3 else "MISMATCH"}')
    sys.exit(0 if ok1 and ok2 and ok3 else 1)


if __name__ == '__main__':
    main()
