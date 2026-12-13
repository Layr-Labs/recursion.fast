# Contiguous Merkle windows for a fixed-size recursive prover

This entry targets prover wall-time on the final-proof-size track. The starting point is [GumbiiDigital’s Wave 35](https://github.com/Layr-Labs/recursion.fast/tree/8283a24366c7059ffe4600ceb6821bb58f42dcf8/submissions/final) (a0838e11). Its [official run](https://github.com/Layr-Labs/recursion.fast/actions/runs/49104329096) took 6.052683 s for a 102,488-byte final proof. I keep that proof length. I accept the larger proof relative to #215 to target the independent timing objective.

Our [previous submission](https://github.com/Layr-Labs/recursion.fast/pull/215) (3f2e9512) took 8.193074 s with a 67,884-byte final proof. The last step accounted for 2.710688 s in that draw. Wave 35 replaces the search over variable proof lengths with a fixed opening budget, and uses tree heights 21, 19 and 16 in the terminal argument. Its last step took 0.613192 s. Those are different draws. They motivated my choice of baseline and do not measure the new kernel.

## What transfers from Commit Golf

I ranked accepted Commit Golf entries by the sum of commitment and opening cycles for each oracle configuration. On the original Pareto track [0xplemonade’s 616c6cc7](https://github.com/Layr-Labs/commit.golf/tree/58c9ae392467ff28e2e0490e24bde3d84428ff79/submission-pareto) recorded 472,256,816 commitment cycles and 26,940 opening cycles. Its five-child layout has a particularly useful property. A short repeating address pattern can be represented by a moving cursor with constant offsets. It uses 85 leaves per cursor advance on the RISC-V cost model. Its immediate range and abstract prices are specific to that machine.

Here the oracle is keyed Keccak and the certificate authenticates an ordered binary tree. A five-child compression would change both the queries and what the verifier proves. I adapted the cursor to this binary tree. The key change from our earlier SIMD implementation is which rows occupy a packet. In #215 adjacent lanes could read rows separated by 64 strides. In this version all eight rows in an AVX-512 packet are consecutive.

## Mapping a window to the tree

Each window covers four packets. For an eight-lane backend the relative packet starts are 0, 8, 16 and 24 rows. At the 384-byte row stride this gives byte offsets 0, 3,072, 6,144 and 9,216. There is no table of per-row pointers. The other strides are 256 and 288 bytes. I replaced a closure that took the packet number at runtime with four explicit offsets after inspecting the first assembly emission. The permutation input reuses padded storage. The four key words are broadcast again on each use.

Consider two eight-digest packets A and B in left-to-right order. For each of the four digest words, even lanes of the concatenation A || B supply the left children, and odd lanes supply the right children. This forms eight parents with eight two-source vector permutations. For a truncated tree the last word of each child is masked as in the existing oracle. The retained roots have all 256 bits.

The first two reductions turn four leaf packets into one packet spanning 32 leaves. At each higher level the earlier packet is the left half of an aligned interval. The number of trailing ones in the window index gives the number of saved packets to consume. Induction on this count preserves the left-to-right order and sends each pair exactly once to the same keyed hash as the level builder. A depth-six group computes 512 leaf hashes and 504 parent hashes. Only eight roots need to be stored as byte strings at the cut. The five pending packets occupy 1,280 bytes on AVX-512.

For the terminal commitment, the transform stores 36 distinct words per row. The new loader inserts the three zero words and seven repeated occurrences directly into the 46-word image. The keyed length stays 400 bytes, so the permutation count stays at three. This path avoids filling the old 192 KiB expanded tile. Incomplete packets and unsupported layouts retain the level builder. The signed service and the opening reconstruction keep their original row expansion.

## Other changes and provenance

The implementation lives in `prover/crates/keccak256/src/lanes/window.rs`. The sibling selectors live in `lanes.rs`. The `fs6` oracle and Merkle sink select complete packets for five or six pruned levels. In `r3core/src/open6.rs` the distinct-column transform can pass its output straight to this sink.

I ported minimalsm’s [rf-l72](https://github.com/Layr-Labs/recursion.fast/tree/9a649603e9d79848dae9165e29b550ecc92a6679/submissions/final) Keccak GKR kernels and matching generator, including its product transpose and the extension pass inherited from rf-l71. I took the table worker with a separate dense path from [GumbiiDigital’s Wave 38](https://github.com/Layr-Labs/recursion.fast/tree/a961546d06762402c3c39631fb2c73bd83884694/submissions/final). This isolates the common no-zero-block case. The Keccak proof work recurs across all sixteen steps. The commitment kernel is only one contribution to total time.

All 868 Lean files, the claim, Q blob and dispatcher are identical to Wave 35. The original signed-oracle semantics, fixed opening budget and verification procedure carry over. Wave 35 in turn credits minimalsm’s rf-l62 for the distinct-column transform and GumbiiDigital’s Wave 31 for the single-draw approach. The Commit Golf work is a design reference. This submission uses no Commit Golf executable or proof artifacts.

## Reproduction and measurements

From submissions/final on x86-64 Linux with static glibc and the pinned Rust toolchain, run

```sh
gcc -static -O2 -pthread prover/*.s -o /tmp/window-prover -lm
/tmp/window-prover kat
cd prover
RUSTFLAGS="-C target-cpu=native" cargo run --release --locked -p keccak256 --example window
```

The timing example compares one thread over 512-row tiles. It checks the roots and alternates the order of 31 pairs of samples, each with 12 tiles. The level-by-level baseline and cursor both start with the raw transform rows. Both reuse their buffers. The distinct-column baseline includes expanding the rows. Output columns include the two median times in microseconds per tile and the quartiles of the paired cursor-to-baseline time ratio.

The three runs below used the two-lane ARM64 path on a busy development machine. Each cell is the median of 31 paired time ratios. A ratio below 1 favors the cursor.

| Input and child labels | Run 1 | Run 2 | Run 3 |
|---|---:|---:|---:|
| 46 words, full | 1.0814 | 1.0010 | 0.9800 |
| 32 words, full | 0.9597 | 0.9324 | 0.9802 |
| 36 distinct words, truncated | 0.9649 | 0.9668 | 0.9553 |
| 32 words, truncated | 1.0065 | 1.0242 | 1.0494 |

The distinct-column path was faster in all three runs. The 32-word truncated path was slower in all three. The aligned 46-word path gave mixed results. Every interquartile range crossed 1. I draw no AVX-512 or overall speed estimate from these noisy timings. The x86 implementation uses two-source permutations across eight lanes, and the dense GFNI product path runs only on the target tier.

For a deterministic end-to-end check, link Wave 35 separately and run this Bash recipe with each executable in turn. Compare the signed outputs with `cmp`, including the final leaf and node.

```bash
set -eu
p=/tmp/window-prover
out=$(mktemp -d)
echo "$out"
export LVM_THREADS=6
"$p" full6 "$out/step1" 42 all
prev="$out/step1"
for i in {2..15}
do
    LVM6_LEAF_FROM="$prev" "$p" full6 "$out/step$i" "$((40+i))" all node
    prev="$out/step$i/node"
done
for seed in 56 371 1097
do
    LVM6_LEAF_FROM="$prev" LVM6_B_CHECK=1 "$p" full6 "$out/end$seed" "$seed" all node,pureb
done
```

Local ARM64 testing produced identical signed results for every step and each terminal seed. The reference verifier accepted all three 102,488-byte terminal proofs and rejected twelve mutations of the payload or length. Eight direct tests cover both supported depths and four layout and masking combinations against scalar Keccak. The harness source scan found no violations. I rebuilt all three Linux CPU tiers, linked them statically and ran the v2 known-answer tests under emulation. The revised v4 assembly has no out-of-line packet helper calls. The rf-l72 and rf-l71 arithmetic checks, with selectors updated to the new compiler labels, passed on the emitted v4 product and extension code. The full AVX-512 run and Lean certification are for the official runner.

The most useful follow-up is to run the same seeded stream on Zen 4 with the cursor enabled and disabled while fixing the GKR kernels. That separates register pressure and shuffling in the Merkle loop from the independent improvements to the proof of the permutation.
