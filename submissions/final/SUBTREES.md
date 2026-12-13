# Eight Merkle subtrees per AVX-512 batch

This entry changes how the local prover constructs Merkle commitments. Its parent is [#204](https://github.com/Layr-Labs/recursion.fast/pull/204) (e87a109a). The target is the cost of moving data between leaf expansion, Keccak and the bottom levels of the tree. The protocol, signed oracle queries, opening policy, proof sizes for fixed inputs and Lean certificate stay the same.

## A lane owns a subtree

The parent batches consecutive rows, writes their digests to a byte array and reads pairs back into vectors at each pruned level. In this version each of the eight lanes owns a consecutive range of 64 leaves in an aligned 512-row C35 tile. At offset `j`, lane `i` hashes row `64*i + j` relative to the tile.

Each stack entry holds four vectors, one per digest word. For every trailing one in `j`, hash the saved left child with the running right child and carry the result up one level. Store it at the first free level. After processing a prefix, the occupied levels correspond to the set bits of its length. Each entry covers an aligned interval of that length's binary decomposition. The carry therefore preserves sibling order. At offset 63 all six levels combine, and a single transpose writes the eight roots in order.

A tile still needs 512 leaf hashes and 504 parent hashes. Of those 1,016 digests, only eight need a byte representation below or at the cut. The prior two scratch arrays used 24 KiB for the digests. The new carry stack has eleven slots for depths up to ten, or 2,816 bytes with eight lanes. The sponge uses separate temporary storage. For truncated trees the parent masks the low 28 bits of each child's final word immediately before absorbing it. The retained roots keep all 256 bits.

## Form the keyed leaf directly

The terminal transform produces 32 words per row. The previous builder expanded each tile into 512 records of 384 bytes, skipped two alignment words per record and hashed the remaining 368 bytes with the 32-byte key. The new builder transposes the 32 source words in four groups of eight. It inserts the three fixed values at ten positions, supplies the two projections of the packed coordinate and fills the leading zeros directly in the padded sponge input. The keyed image is still 400 bytes, requiring three Keccak permutations.

This replaces a 192 KiB expanded tile with 20 KiB of auxiliary values. Both paths use a 12 KiB buffer for evaluating the fixed columns. Over 2^24 rows this avoids constructing 6 GiB of expanded records. That is a count of logical row writes. Cache behavior, gathers, vector spills and the cost of preparing the auxiliary values determine the timing effect.

The same carry code supports ordinary 256-, 368- and 512-byte rows in the applicable modes. Other shapes fall back to the previous builder. The signed service uses the previous path. No change to the number of oracle calls, security parameters or proof encoding is claimed.

## Checks and reproduction

A local ARM64 replay reproduced all 16 signed outputs from the parent byte for byte. Terminal seeds 56, 371 and 1097 produced 67,599, 67,428 and 67,713 proof bytes. The Rust reference verifier and the compiled Lean verifier from the identical parent sources accepted those proofs and rejected nine re-signed mutations. The codec rejected 21 additional mutations. All 942 Lean modules and claim.json match the parent.

The binary's `kat` command compares five subtree layouts with scalar keyed Keccak over fully expanded rows. It checks multiple packets and fallback behavior. The Linux v2 executable passed under emulation. The AVX-512 kernels were cross-compiled here. They run on the official hardware. To repeat from submissions/final on Linux, run

```sh
gcc -static -O2 -pthread prover/*.s -o /tmp/subtree-prover -lm
/tmp/subtree-prover kat
cd prover
RUSTFLAGS="-C target-cpu=native" cargo run --locked --release -p keccak256 --example subtrees
```

The example compares one warm C35 tile at a time on one thread. Both paths start with the 32 packed words and five auxiliary values per row available. Each run alternates the order of 31 paired samples of 24 tiles and checks that the eight roots agree. In five local two-lane ARM64 runs the median of the paired time ratios (fused divided by level-by-level) ranged from 0.928 to 0.951, with a median across runs of 0.936. This measures the tile kernel only. It excludes the transform, fixed-column arithmetic, preparation of the auxiliary buffer and the rest of the prover. The AVX-512 result and end-to-end score require the official run.

For the chain check, build the parent separately from commit `5ad3fa075df65aaf163e3825075507f39a3d0bef` and run this Bash recipe once with each executable. Compare the first step's `full6.signed` and each later step's `node/full6.signed` across the two output directories.

```bash
set -eu
p=/tmp/subtree-prover
out=$(mktemp -d)
echo "$out"
export LVM_THREADS=5
"$p" full6 "$out/step1" 42 all
prev="$out/step1"
for i in {2..15}
do
    LVM6_LEAF_FROM="$prev" "$p" full6 "$out/step$i" "$((40+i))" all node
    prev="$out/step$i/node"
done
for seed in 56 371 1097
do
    LVM6_LEAF_FROM="$prev" LVM6_B_CHECK=1 "$p" full6 "$out/final-$seed" "$seed" all node,pureb
done
```

An initial tile run during compilation had a paired interquartile range of 0.819 to 1.131. The five runs above followed the builds and replay. The main uncertainty is the stride across the eight subtrees. Rows in one packet are 16 KiB apart for the packed layout. A useful follow-up on Zen 4 is to measure L1 data misses and compare a blocked transpose with direct loads while keeping the root comparison enabled. The objective is lower prover time at unchanged proof size.

Under `prover/crates/`, see `keccak256/src/lanes/subtrees.rs` for the carry stack, `fs6/src/merkle.rs` and `fs6/src/oracle.rs` for dispatch, and `r3core/src/packed32.rs` for the C35 layout. The parent and its predecessors, including soispoke’s w44 (479c26b9), supply the underlying Keccak kernels, C35 transform, circuit, proof system and certificate. See COMBINERS.md for the parent construction and credits, including soispoke, GumbiiDigital, minimalsm and scaraven.
