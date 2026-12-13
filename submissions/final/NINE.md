This document records the preceding 77,266-byte submission. See [COMBINERS.md](COMBINERS.md) for the current entry.

# A nine-claim terminal verifier for recursion.fast

This entry adapts [soispoke’s w43](https://github.com/Layr-Labs/recursion.fast/commit/22959cbbbc57a58b4bf44ee18e24b2a20585a2a6). The first experiment used [w44](https://github.com/Layr-Labs/recursion.fast/commit/ba779397ee38e59267d45c8d8c9ea3c60bebba7f). The change here specializes the soundness bound on the terminal batch, corrects the first-level stopping rule and spends the saved search work on a smaller opening payload. All 15 intermediate proofs use the inherited P17S scheme.

| Quantity | w43 | This entry |
|---|---:|---:|
| Claims in the honest terminal batch | 9 | 9 |
| Maximum terminal claims allowed | 1,024 | 9 |
| Grinding bits for the batching challenge | 19 | 12 |
| First-level target in the executable | 29,871 | 29,283 |
| Fixed prefix in bytes | 14,710 | 14,710 |
| Opening payload in bytes | 62,600 | 62,556 |
| Final proof in bytes | 77,310 | 77,266 |
| Proof at each earlier step in bytes | 248,168 | 248,168 |

## From the Flock idea to the contract

*Smaller terminal proofs for Flock* (12 December 2026, p. 2) separates the needs of the last verifier from those of interior nodes. It removes copies of data the terminal consumer does not need and uses a finite Johnson bound when selecting queries. In recursion.fast the inherited WHIR construction already uses that bound and a compact wire representation. Instead, we can remove the slack in the maximum number of claims its last verifier admits. The nine claims themselves stay in the protocol. This change needs no Flock-specific reference template or new security assumption.

For domain size N, integer agreement A and root bound d the list calculation uses floor(N(A − d)/(A² − Nd)). The resulting bounds are 227, 208 and 515. At the existing grinds of 24, 22 and 20 bits, reducing any one of the query counts 35, 24 and 17 by one fails that level’s check. We keep the 43 lanes, all three query counts, the fold grinds 10, 10 and 11, the out-of-domain grinds 20, 19 and 21 and the 228-bit Merkle labels.

The no-link terminal prover already produces nine claims. Measuring that fact in an honest execution alone would not justify a tighter soundness bound. The Lean verifier now enforces the bound for arbitrary proofs via P17B.J₀. With the two ring-switch maps contributing 4, the charge is (9 + 4 − 1) × 227 = 2,724. Admission requires 8 × 2,724 ≤ 7 × 2^g. The left side is 21,792. The right side is 28,672 at g = 12 and 14,336 at g = 11.

The parameter checks in `lean/Lvm6Params17B.lean` include `whir_ok`, `terminal_charge` and `batchRow0`. The deployed shape changes in `lean/Lvm6FormatP17B.lean`. The compact verifier and extractor use the length in `lean/CompactBVerify.lean`. The claim retains knowledge error 2^−128 and completeness error zero. The latter is the contract’s guarantee for the submitted scheme, which includes a witness branch. It does not say that a finite search for small openings always succeeds.

## A smaller opening budget

Reducing the grind saves 2^19 − 2^12 = 520,192 expected trials in the independent-hash model. There is also an implementation detail in w43. Its first-level target evaluates to 29,591 + 35 × 8 × (44 − 43) = 29,871. This increases the target by 280 bytes when the rows get shorter. A parallel decrease would give 29,311. The w43 assembly confirms 29,871 in both branches of each tier. This entry selects 29,283 for the tighter payload, keeping the inherited level-one table and fallback limits.

For distinct positions the rows cost 35 × 344 + 24 × 256 + 17 × 496 = 26,616 bytes. With 1,261 sibling labels, at most 35,940 more bytes suffice after rounding the three 228-bit label streams separately. The resulting cap is 62,556. The prover searches for paths that share enough siblings to fit and pads the encoded openings to that length. It never truncates authentication data.

| Payload | First target | Batch bits | Held-out expected query and batch trials in units of 2^20 |
|---:|---:|---:|---:|
| 62,600 | 29,871 | 19 | 28.613160 |
| 62,600 | 29,311 | 19 | 28.057161 |
| 62,584 | 29,311 | 12 | 27.651574 |
| 62,556 | 29,283 | 12 | 28.603956 |
| 62,527 | 29,254 | 12 | 29.664670 |

The model uses two samples of 500,000 position sets per level. On the held-out distribution the chosen policy had zero overflows in a million simulated cascades. This is an empirical tail check. The estimated work at 62,556 bytes is very close to the published setting, within 0.04% on held-out data. This comparison covers two searches in the last step only. For equal product score, shrinking 77,310 to 77,266 bytes allows only about 0.057% extra total wall time. Testing 62,584 on the same runner would help quantify the tradeoff.

## Reproduction from this directory

Run the exact ledger checks alone with `python3 -I tools/nine-check.py`. To reproduce the empirical fit and validation results with the original simulator, use the following commands.

```bash
tmp=$(mktemp -d)
rustc -O prover/tools/l8-sim/sim2.rs -o "$tmp/sim"
"$tmp/sim" 500000 3753 "$tmp/train" 23:35 22:24 21:17
"$tmp/sim" 500000 2904 "$tmp/test" 23:35 22:24 21:17
python3 -I tools/nine-check.py "$tmp/train" "$tmp/test" --trials 1000000
```

The authoritative prover files are `dispatch.s`, `qblob.s` and the three `prover-*.s` tiers. The latter derive from the published w43 assembly. Verify the exact edits against a clean copy with `python3 -I tools/derive-nine.py /path/to/w43/submissions/final/prover`. The script authenticates every input file before deriving and comparing each tier. It inserts the guard and selects the 12-bit grind at the first ground call of `open_impl` for shape B only, identified by 2,148 queries. It also changes the capacity, boundary and total-length literals, including the assertion records, and replaces both first-level targets with 29,283. The old shape descriptor remains in the assembly for allocating the 23-bit nonce slot. The guard and actual challenge use the tighter values. The Rust source expresses this by changing the shape and retaining the 23-bit field in `diet.rs`. Recompiling the Rust sources produces a different instruction sequence.

For a development check on x86-64 Linux with the pinned Rust toolchain available, use a scratch build of the Rust reference programs. The two external parameter JSON comparisons need the upstream research fixture. Set `LVM6_PARAMS6_JSON` to that file when available. The commands below skip those two comparisons. The dev runner uses a deterministic oracle and toy signing keys. Its 16 inputs are generated by SplitMix64 from seeds 42 through 57. The official runner chooses fresh SHAKE-derived inputs and an isolated signing service.

```bash
set -eu
base=$PWD
tmp=$(mktemp -d)
cc -c prover/qblob.s -o "$tmp/qblob.o"
(
  cd prover
  export CARGO_TARGET_DIR="$tmp/target"
  LVM6_PARAMS6_JSON=skip cargo test --locked --release -p fs6 --features p17
  RUSTFLAGS="-C target-cpu=native -C link-arg=$tmp/qblob.o" \
    cargo build --locked --release -p lvm6-prover -p refv \
      --features p17,lvm6-prover/embedded-q --bin lvm6-prover --bin refv
)
bash tools/dev-chain.sh "$tmp/target/release" "$tmp/chain"
cc -O3 -fPIC -shared tools/check-roots.c -o "$tmp/roots.so"
python3 -I tools/check-dev.py "$tmp/roots.so" "$tmp/chain"
```

The independent C implementation regenerates the 16 data roots in a binary carry stack and the Python driver checks every public statement and every recorded oracle response. It does not implement the proof verifier. Use the official Yukon workflow for certification, the replay-only service, time limits and scoring.
