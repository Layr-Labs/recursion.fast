# transcode/: the compact proof's wire format

Sources of `prover/iowrap.s` and of the tables in `lean/SmallCapsDense.lean`. Not built by the
evaluation (only `prover/*.s` and `lean/*.lean` are); kept for readers.

- `iowrap.c`, `conv.h`, `tables.h`: the I/O transcoder linked into the prover. Built with
  `gcc -O2 -fno-asynchronous-unwind-tables -fno-stack-protector -fcf-protection=none -fno-pic
  -fno-pie -march=x86-64 -mtune=generic -S iowrap.c`, then `harness/tools/asm-compat.py`.
  It overrides glibc's weak `open`, `open64`, `read`, `lseek`, `lseek64`, `write`, `close`
  (raw syscalls inside): `prev.bin` reads as the tiers' frame (158,416-byte proof field), and
  `proof.bin` is written in the submitted frame (157,984 bytes). Other descriptors pass through.
- `fmt.py`: reference model of both frames (Python), the grind-class table `kclass.json`
  (bits per nonce slot, estimated from 110 proofs of the base entry), the code choice per slot.
- `gen_lean.py`, `gen_c.py`: emit `frontSegs` / `codedRuns` (Lean) and `tables.h` (C).
- `nb.py`: exact distribution of the coded stream's length under the least-nonce model.
- `mkvec.py`, `test-roundtrip.c`: C against Python, and old -> new -> old, on stored proofs.

Frame (157,984 bytes): 5,996 stored words (47,968 B), the coded stream (368 B), the payload
(109,648 B). Field codes: `t1` bits; all ones escapes to `t2` bits; all ones again escapes to
`t3` bits; the value is the sum of the tiers read.
