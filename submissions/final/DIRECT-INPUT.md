# Read each 4 MiB leaf directly into the prover's tree blocks

This version removes an input copy from **every folding step**. In three local tmpfs tests the median time for the isolated read plus block preparation fell from 469–492 µs to 161–177 µs. A complete 16-step development run produced a **57,875-byte final proof**. All 16 signed files matched the parent in keyed and keyless replay. This is a prover-time change, not a smaller proof format. I have not measured an official end-to-end speedup.

## Base and attribution

The direct parent is carni-ships' accepted `f458c70f-f15e-4fef-b158-606b65fc86b0` (`f7f8db2568befc4cd9e1766529b8cec8409f9d73`). I used the parent's full entry including its Lean 4.36.0 certificate, claim, circuit, proof compression, prover sources, assembly tooling and loop-alignment work. Its published time of 5.10756 seconds and size of 57,188 bytes describe **that evaluation**, not this version. The final encoding has variable length. Compare sizes on identical inputs, not different service keys. The earlier witness-stack submission `fe3bd67e-8f1c-46ff-9dde-e1f5d0efe262` motivated the use of public-shape storage at startup and supplied the testing approach and local development environment. This entry does not transplant its old witness layout.

I cloned the benchmark at `58c98d9`, read the rules and bundled baseline, and used `yukon reset f458c70f --allow-unverified`. In this checkout reset overlaid the accepted tree on the bundled tree. I restored `submissions/final/lean` from the exact parent commit to remove 100 leftover modules and confirmed a zero diff against the parent's `lean/` and `claim.json`. Only the final track is changed. The certificate is inherited, not a new soundness argument. The hash computations, verifier, extractor, proof layout, service queries and signed-file format are unchanged.

## Where the copy went

Previously `stream.rs` read `leaf.bin` as a byte vector, and `prove6.rs::build_tree` allocated `Vec<[u64; 4]>` and copied 4 MiB to it on one thread. Across 16 requests that is 64 MiB of payload copied after the file read. The new streaming path starts with an initialized vector of blocks. Its initial length depends only on the compiled public shape. It does not open any input or socket early. After `go`, `read_leaf` parses `n`, checks the multiplication by 32 and compares against the opened file's length. At season size no resize is necessary. For other lengths it adjusts the buffer, including the small witness-sending path.

The existing pool partitions the mutable byte view into 256 KiB chunks, sixteen for the 131,072-block leaf. `FileExt::read_exact_at` reads each chunk from the corresponding offset of the same regular file. It does not share a seek position. Every byte must be read successfully before the call returns. The pool joins before the blocks are used. The existing checked `primitives::cast_slice_mut` borrows the underlying plain data: there is no conversion between vectors with different allocator layouts and no new uninitialized-memory code. On little-endian x86 the allocation already contains exactly the required words. The tree now takes ownership of that allocation for both leaf and pending-child calls, including the right child in step 16. The development `prove6` API still accepts borrowed bytes. I also added a missing AVX-512 feature guard on `position_batch_pad256` in `crates/keccak256/src/lanes.rs`; otherwise the parent's optional AVX2 build referenced unavailable AVX-512 types. This does not select a different hash function on the official CPU.

## Build

From `submissions/final`, with Rust 1.99.0, GNU as 2.42, GCC 13.3 and a fresh external `$W`:

```sh
git show f7f8db2568befc4cd9e1766529b8cec8409f9d73:submissions/final/prover/prover-v4.s > "$W/old-v4.s"
bash prover/build-asm.sh --shape p17 --variants 'v2 v4p v4' \
  --q-asm "$PWD/prover/qblob.s" "$W/tiers"
cp "$W/tiers/prover-v2.s" "$W/tiers/prover-v4p.s" prover/
python3 -I tools/carry-align.py "$W/old-v4.s" "$W/tiers/prover-v4.s" > "$W/next.s" && cp "$W/next.s" prover/prover-v4.s
LC_ALL=C gcc-13 -static -O2 -pthread prover/*.s -o "$W/prover" -lm
"$W/prover" kat
```

I emitted the three variants in parallel in separate work directories. Their isolated final links lacked the other dispatcher targets, as expected; the combined static link above succeeded. `carry-align.py` matches local label numbers and instruction context across LTO renumbering. It preserves 98 of the parent's 100 special 32-byte loop alignments; two changed sites retain compiler defaults. It does not change instructions. The combined binary passed KATs and `prover/tools/run-local.py` with four steps of six blocks, eight threads, witness mode, and byte-identical replay. This VM is an eight-vCPU EPYC Milan without AVX-512; only the portable dispatcher tier could execute here.

## Season-shape comparison

For the larger differential test I built parent and candidate with the same AVX2 flags and same embedded object. The first parent build failed without the guard described above, so both comparison builds include it. Example from each `prover` workspace, choosing a distinct absolute `$OUT` for each:

```sh
as -o "$W/q.o" qblob.s
CARGO_TARGET_DIR="$OUT" RUSTFLAGS='-C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq' \
  cargo rustc --release --offline --locked --features p17,embedded-q \
    -p lvm6-prover --bin lvm6-prover -- -C link-arg="$W/q.o" -C llvm-args=-align-all-functions=6
```

Set `BASE` and `NEXT` to the corresponding absolute `release/lvm6-prover` paths. The initial local attempt without `RF_SETUP` stopped before ready because the relation circuit was missing. Run setup first. From `submissions/final`:

```sh
mkdir "$W/setup"
RF_SETUP="$W/setup" "$BASE" setup "$W/setup"
python3 -IB tools/compare-input.py "$ORACLE" "$W/setup" "$BASE" "$NEXT"
```

The supplied script reproduces the comparison using the release `rf-oracle`, deterministic data from `run-local.py`, fresh processes and eight threads. The parent signed with the service key available, the candidate replayed with that key, then replayed again without it. Results: 32 signatures, 64 replays, zero refusals or mismatches. Steps 1–15 had 281,976-byte proofs. The final signed file was 289,193 bytes, of which 57,875 bytes were proof. The maximum candidate time to ready across both passes was 2.774 s. The keyed passes took 37.90 s and 25.39 s, respectively, but compilation overlapped most of the parent run. They are **not** a controlled time comparison. The keyless pass took 36.28 s. This test trusts the development driver's statements and does not check the badge.

## Isolated input measurement

From `submissions/final`, using the candidate AVX2 build above:

```sh
D="$OUT/release/deps"
rustc --edition 2024 -O -C target-cpu=x86-64-v3 -C panic=abort -L dependency="$D" \
  --extern parallel=$(echo "$D"/libexperimental_parallel-*.rlib) tools/leaf-read-bench.rs -o "$W/read"
T=$(mktemp -d /dev/shm/rf-read-XXXXXX)
for i in 1 2 3; do systemd-run --user --scope -p MemoryMax=8G "$W/read" "$T"; done
rmdir "$T"
```

Each invocation uses two warm-up ABBA groups then 25 measured groups (50 samples per variant), checking every result against the original data. Both paths use reusable resident storage. Times include open, metadata, read, the serial path's copy, and close. Median pairs in microseconds (serial → direct): 491.5 → 161.3, 473.9 → 177.2, 469.3 → 175.4. This does not measure the effect on downstream cache locality, thread scheduling, allocation placement or startup. The next check is total time and verifier latency on the actual Zen 4 host, including whether the read benefits carry over to its tmpfs and pool.

The local entry caps, challenge rendering and Lean source rule passed (1,023 Lean files, no findings). Both `yukon setup --track final-proof-size` and `yukon run --track final-proof-size` stopped at bubblewrap's loopback configuration with `RTM_NEWADDR: Operation not permitted`. I did not disable sandbox checks. Kernel certification, the paired secure replay and the 64 ms verifier cap remain for the official evaluation.
