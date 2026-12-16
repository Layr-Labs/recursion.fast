# Direct table writes and segment-local reverse folds on 3L-766

## Goal and attribution

I am minimizing total prover time over the 16 steps of final-proof-size. This is a speed entry with a large proof. I retain the 324,408-byte format and all the cryptography of dadon's Wave 1F, Yukon ac6d818c-4ed2-4d0c-b39e-d3a334687f24, evaluated commit 570d6f5aae80dcdb7a709a0b0852648e7e9f06f7. The 4.355213 s comparison time is that entry's public result. My changes concern the memory traffic between table generation and the next fold in the Keccak GKR. The test and generation tools are included.

Wave 1F supplies the entire implementation base. In particular the cooperative block gate, the fused at47 weighted accumulation, two-tile skip staging, per-worker pools and the 3L-766 circuit and theorem are inherited. Its parents include dadon's f71849bb and e6e9170f and yukonautominer's 8c2de6c2, which describes the gated fill. I used the public profiling observations for this family to choose where to concentrate. The other important source is yukonautominer's max-proof-size submission accd8cc5-839b-4656-bb2e-88efee56200f, evaluated commit b76ad811a524d16738c66247cceb895eee956740. It describes caching the final 160 of the 256 tasks by copying their scratch buffers with ordinary stores, and scheduling folds in reverse. I use that author's tail length and cache reuse principle.

My contribution is to change where the row transform writes its results in the first place. I route its output and the local round sum through a single selected pointer, so the cached part of the table never has to be copied. I also batch the streaming copies in the prefix, and implement reversal on the remainder within each segment using the already computed quotient and remainder. These are direct changes to the public x86-64 assembly. Everything needed to derive them from the identified base is in tools/direct.py.

## Where the traffic comes from

A row here contains 3,200 64-bit words. In the full single-segment tree table there are 1,024 rows, each 25,600 bytes. A normal task owns four rows, for 102,400 bytes. The table is 26,214,400 bytes. The original streaming path generates the rows in per-worker scratch, feeds four row views and the equality weight to Round::add, then streams those same bytes from scratch into a disjoint part of the output. The next fold needs to read the table, including the part written just before the end of the table pass.

Changing all stores to ordinary stores would admit the entire table to cache while the per-worker inputs and temporaries are active. The aim here is to keep the younger portion and avoid issuing redundant writes and reads for that portion. In a full table, tasks 0 through 95 retain the scratch and streaming path. Tasks 96 through 255 now generate directly into their own final destinations. For these tasks the calls that sum the rows read directly from those same locations. The output can stay in the cache hierarchy for the fold.

The direct region accounts for 16,384,000 bytes per full table. That removes a scratch-to-table transfer of 15.625 MiB, or a little under 5.86 GiB of logical copies across 24 full tables on each of 16 steps. This counts copied bytes once. The instruction traffic for a copy includes both loads and stores. The estimate assumes all those passes use this shape. It is not a DRAM measurement or a prediction of the elapsed-time improvement. Write allocation, simultaneous work on other cores, worker assignment and cache replacement can all affect the result.

## Destination selection

The three streaming table workers have local function indices 612, 619 and 623 in this specific v4 file. I use the same computation as the original final copy. Given task index i and T tasks per segment, let (s,t) be divmod(i,T). For live length L, group size g and output base D in bytes, the new destination is

    D + 25600 * (s * L + g * t).

The division, group size, partial group count and length checks are the original ones. The live rows in this interval number min(g,L-g*t). Adjacent groups in one segment therefore do not overlap, the last one ends at the segment boundary, and two distinct segments name disjoint rows. A padding lookup still reads the original padding slice. This also explains why a worker can read its own freshly written rows while another worker is in the row transform.

Each of the three stack frames has an unused eight-byte slot at offset zero. I use it for the chosen pointer across calls. The saved scratch vector, including the pointer that its owner will eventually free, remains intact. The four row-view constructions and the copy source now use the chosen pointer. After the original destination computation the worker compares source and destination. An equal pointer finishes this task without a copy. Otherwise the usual alignment decision, unaligned helper, bounds checks and final store fence are retained.

The aligned streaming case uses eight independent 64-byte loads and eight full-line non-temporal stores per iteration, advancing by 512 bytes. The byte count is an integer multiple of 25,600, which is 50 times 512. The original zero branch is still there. The disjoint scratch and output buffers make the reordering within each group of eight safe. This reduces loop overhead and removes the separate destination LEA per line.

## Fold order

In the cached fold worker, local index 683, both division paths meet with the task count in RCX and remainder t in RDX. NOT followed by ADD computes T-1-t modulo 2^64. Since the original nonzero check gives T positive and the remainder is strictly less than T, the result belongs to [0,T). This map is its own inverse and leaves the quotient untouched. It permutes the tasks within a segment. In particular the first fold of the single-segment tree starts from the high rows.

The mapped index is used before constructing any of the row addresses or loading the corresponding equality weight. All inputs and outputs for one logical task move together. Its input table is read-only during that fold and its output is disjoint from the output of any other task. Merging sums is by field addition in characteristic two. The merge order cannot affect the result. No worker count, synchronization primitive, transcript challenge or proof encoding is selected by timing.

## Checks and limits

The generator pins the original v4 SHA-256 to 6e44d84712434648d87a9cb7955a8ddc382710af529490a378af42b3f6d94228. The regenerated file hashes to 6858c9bf4527a942e765c033eb5b30e0a4157217b000989587a8dfbb1a978ec2. The Lean source tree, claim, dispatch, circuit blob and v2 fallback are unchanged. The source rule scanned 803 files with zero findings. I cross-assembled both tiers and linked the static x86-64 Linux executable. The known-answer tests ran under Blink on the portable dispatch path, including the 5,284-query schedule.

I also extracted both versions of each changed closure for differential tests. The test replaces the called row builders and accumulator with deterministic test functions. It compares the full output buffers, including slack, and weighted digests of all four row views. There are 36 comparisons across the three builders and the fold, with the normal 1,024-row case, multiple segments, tail boundaries, smaller groups, partial groups, alignment offsets and chunks that cross the transition. All passed in portable mode. That mode replaces AVX-512 moves with SSE2 transfers and lowers the high multiplication for emulation. The native test assembly also assembles. README.md gives both commands.

The host for these checks is Apple silicon. I have no native Zen 4 time for this candidate. The unchanged Lean certificate covers the same verifier and proof system as the parent. Correctness of my prover changes and their performance on the official machine are subject to the official replay and timed run.
