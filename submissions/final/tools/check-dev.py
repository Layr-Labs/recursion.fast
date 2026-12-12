"""Recompute all dev roots and public statements and check every oracle response."""
import ctypes as ct
import hashlib, struct, sys
from pathlib import Path

if len(sys.argv) != 3 or sys.byteorder != 'little' or not __debug__:
    sys.exit("usage: python3 check-dev.py LIBRARY CHAIN  (little-endian, assertions enabled)")
lib=ct.CDLL(str(Path(sys.argv[1]).resolve()))
folder=Path(sys.argv[2])
lib.rf_hash.argtypes=[ct.c_char_p, ct.c_size_t, ct.c_void_p]
lib.rf_hash.restype=None
lib.rf_root.argtypes=[ct.c_uint64, ct.c_void_p]
lib.rf_root.restype=ct.c_uint
def H(data):
    out=ct.create_string_buffer(32)
    lib.rf_hash(data,len(data),out)
    return out.raw
assert H(b'').hex() == 'c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470'
assert H(b'abc').hex() == '4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45'
count=queries=0
c=None
for i in range(1,17):
    out=ct.create_string_buffer(32)
    count+=lib.rf_root(41+i,out)
    h=out.raw
    leaf=H(b'L'+h+struct.pack('<Q',1<<17))
    c=H(b'N'+c+leaf) if c else leaf
    print('step',i,'h',h.hex(),'c',c.hex(),flush=True)
    d=folder/f'step{i}'
    if i>1: d=d/'node'
    meta=dict(row.split(maxsplit=1) for row in (d/'meta.txt').read_text().splitlines())
    assert (int(meta['seed']),meta['h'],meta['c'])==(41+i,h.hex(),c.hex())
    key=bytes.fromhex(meta['key'])
    assert key==b'\x5a'*32
    data=(d/'full6.signed').read_bytes()
    def u64(at): return struct.unpack_from('<Q',data,at)[0]
    sz=u64(0)
    q=u64(8+sz)
    assert (sz == 248168 and q == 4284) if i < 16 else (77008 - sz in [0, 29, 58, 86, 115, 143, 172, 200, 229, 286, 343, 428, 542] and q == 2148)
    at=16+sz
    for j in range(q):
        n=u64(at)
        at+=8
        assert H(key+data[at:at+n])==data[at+n:at+n+32],(i,j)
        at+=n+32
    assert at+8+32*(133+16)==len(data)
    queries+=q
    print('proof',sz,'queries',q,'signed-sha256',hashlib.sha256(data).hexdigest(),flush=True)
assert count==4194288
print('Checked',count,'tree hashes and',queries,'keyed oracle answers.')
