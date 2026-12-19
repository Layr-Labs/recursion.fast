#!/usr/bin/env bash
# neg.sh R7_BATCH OLD_BATCH OUT: the harness negatives of R7, on batches written by `stream.sh` (lines `vk c proof`).
#   1. OLD_BATCH (a stream of the previous schedule, Mask27 5e66ed1c) under this entry's badge QXVERIFY: step 16 must
#      be rejected (steps 1-15 are unchanged and accepted);
#   2. R7_BATCH under the previous entry's badge QXVERIFY_OLD: step 16 must be rejected;
#   3. single-bit flips of R7_BATCH under QXVERIFY, all rejected. Offsets are into π; the signed-proof file holds π
#      after its 8-byte length, so file byte = 8 + π byte. Step 16: π bytes 1, 2000, 4000, 4400, 5200, 7000, 9000;
#      the short front's last byte 10062 in bit 0..3 (data) and in bit 4..7 (the four padding bits, which
#      `expandFront` requires to be zero); π's middle byte and last byte; the file's last byte (signature). Step 3: π
#      byte 100.
set -u
R=$1; O=$2; N=$3; mkdir -p "$N"
v() { ${RUN:-} "$1" --batch "$2" > "$3" 2>&1; echo "$(basename "$3"): accept $(grep -c '^accept' "$3") reject $(grep -c '^reject' "$3")"; }
v "$QXVERIFY" "$O" "$N/old-under-r7.badge"
v "$QXVERIFY_OLD" "$R" "$N/r7-under-old.badge"
python3 - "$R" "$N" <<'PY'
import sys
b=[l.split() for l in open(sys.argv[1])]; n=sys.argv[2]; out=[]
d16=open(b[15][2],'rb').read(); L=int.from_bytes(d16[:8],'little'); F=len(d16)
# (step, π byte or None for the file's last byte (the signature), bit)
fl=[(3,100,0)]+[(16,x,0) for x in (1,2000,4000,4400,5200,7000,9000)]+[(16,10062,k) for k in range(8)]
fl+=[(16,L//2,0),(16,L-1,0),(16,None,0)]
for step,byte,bit in fl:
    vk,c,p=b[step-1]; d=bytearray(open(p,'rb').read())
    if byte is None: byte=len(d)-9
    d[8+byte]^=1<<bit
    q=f"{n}/flip-s{step}-pi{byte}-{bit}.bin"; open(q,'wb').write(d); out.append(f"{vk} {c} {q}")
open(f"{n}/flips.batch","w").write("\n".join(out)+"\n")
print("flips", len(out), "step 16: |pi|", L, "file", F)
PY
v "$QXVERIFY" "$N/flips.batch" "$N/flips.badge"
