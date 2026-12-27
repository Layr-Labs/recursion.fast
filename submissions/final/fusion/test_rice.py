"""Check the final encoder against an independent integer implementation."""
import argparse
import ctypes
from pathlib import Path
from random import Random
import struct
import subprocess
from tempfile import TemporaryDirectory

widths = ([11]+[6]*6+[7]*15+[8]*10+[7,6]+[7]*24+[8]+[7]*24+[8,7,20]+
          [21,8,23,23,23,22,17,30,11,18,18,18,17,11,30,11,12,12,13,12,34])
lows = ([5]+[0]*6+[1]*15+[2]*10+[1,0]+[1]*24+[2]+[1]*24+[2,1,13]+
        [15,1,16,16,16,15,10,23,10,11,11,11,10,5,23,4,5,5,6,5,23])
assert len(widths) == len(lows) == 107 and sum(widths) == 1008

def pack(values):
    word = 0
    for v,w in reversed(list(zip(values,widths,strict=True))):
        assert 0 <= v < (1<<w)
        word = (word<<w) + v
    return word.to_bytes(126,'little')

def restore(x):
    n = x[6319]
    if n <= 56:
        return x
    assert 57 <= n <= 112
    buf = x[4792:4864]+x[6272:6319]+x[1:7]
    word = int.from_bytes(buf[:n],'little')
    values = []
    bits = 0
    for k in lows:
        low = word % (1<<k)
        word >>= k
        assert word
        quotient = (word & -word).bit_length()-1
        assert k+quotient+1 < 64
        word >>= quotient+1
        bits += k+quotient+1
        values.append(low + (quotient<<k))
    assert word == 0 and (bits+7)//8 == n
    raw = pack(values)
    return (x[:1]+raw[:6]+x[7:4792]+raw[6:78]+x[4864:6272]+raw[78:]+
            x[6320:]+buf[n:])

def test(fn, signed, output):
    def encode(p):
        b = ctypes.create_string_buffer(p)
        n = fn(b,len(p))
        assert n and n <= len(p)
        x = b.raw[:n]
        assert restore(x) == p
        return x
    rng = Random(4711)
    template = rng.randbytes(32006)
    def packet(values):
        raw = pack(values)
        return (b'S'+raw[:6]+bytes([3])+template[8:4792]+raw[6:78]+
                template[4864:6272]+raw[78:]+template[6320:])
    for n in range(57,114):
        extra = 8*n - sum(lows) - len(lows)
        v = []
        for w,k in zip(widths,lows,strict=True):
            q = min((1<<(w-k))-1,62-k,extra)
            extra -= q
            v.append((q<<k) | rng.randrange(1<<k))
        assert not extra
        p = packet(v)
        x = encode(p)
        assert len(p)-len(x) == (125-n if n<=112 else 0)
    for q in (56,57,58,59,61,62,63):
        p = packet([q<<5]+[0]*106)
        assert (encode(p) == p) == (q>=58)
    for i in range(4096):
        v = [rng.randrange(1<<min(w,k+2 if i%2 else w)) for k,w in zip(lows,widths,strict=True)]
        v[-1] = rng.randrange(47185920)
        encode(packet(v))
    print("4096 random round trips and 64 boundary cases passed.")
    if signed is not None:
        data = signed.read_bytes()
        n = struct.unpack_from('<Q',data)[0]
        x = encode(data[8:8+n])
        print(n,len(x),n-len(x))
        if output is not None:
            with output.open('xb') as f:
                f.write(struct.pack('<Q',len(x))+x+data[8+n:])

if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('--signed',type=Path)
    cli.add_argument('--output',type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as work:
        lib = Path(work)/'test.so'
        subprocess.run(['cc','-O3','-std=c11','-shared','-fPIC',str(Path(__file__).with_name('rice.c')),
                        '-o',str(lib)],check=True)
        fn = ctypes.CDLL(str(lib)).rice_terminal
        fn.argtypes = [ctypes.c_void_p,ctypes.c_size_t]
        fn.restype = ctypes.c_size_t
        test(fn,args.signed,args.output)
