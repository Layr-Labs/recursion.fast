# Five GFNI extensions and an eight-lane Keccak schedule on w44

This entry applies the assembly changes to soispoke's accepted
[479c26b9](https://github.com/Layr-Labs/recursion.fast/commit/ba779397ee38e59267d45c8d8c9ea3c60bebba7f).
It keeps the 78,382-byte proof, the full w44 Rust prover, all 854 Lean files,
the circuit and the claim. The parent recorded 6.73128370 seconds on Yukon.
At this proof size, any score improvement must come from the prover time.
We have no official measurement for the edited assembly.

We developed the extension and traversal changes on minimalsm's
[7ab24e9a](https://github.com/Layr-Labs/recursion.fast/commit/22ae303460f86361392e880a8b51ca7a1b142b05).
The new base retains the sparse projections in the first opening and the parallel
two-block nonce search. Its placement of the referenced blocks of pieces 0 and 7
in other lanes lets it commit 44 lanes in the final node. This cuts the level-zero
row from 368 to 352 bytes. For 36 distinct openings, that saves 576 bytes.
The new opening payload budget is 63,672 bytes and the packed front still uses
14,710 bytes. These layout changes belong to the parent. The assembly work here
changes neither the search policy nor the certificate.

## What the last rejection taught us

Our previous [041bcf7e](https://github.com/Layr-Labs/recursion.fast/commit/955899225ac29062dae486c9d3626b81fbc29689)
was rejected for a timeout on secure request 16. The published output ends with
preload diagnostics. It provides no per-phase timings. There are several potential
causes, including the final tree commitments, the search for openings and the cost
of sending the queries to the service. In particular, assembly that speeds up
in-process hashing in the timed run does little for the same hashes executed by the
separate service. We changed the workload first.

The older schedule saved 463 bytes relative to this build. It used trees with heights 24, 23 and 22,
opening 35, 21 and 15 positions with query grinds of 24, 24 and 25 bits.
The w44 base uses heights 23, 22 and 21 and opens 36, 24 and 17 positions with
grinds of 21, 22 and 20 bits. The two sets of full trees contain 29,360,128 and
14,680,064 leaves respectively. With a 32-byte key, the row sizes in the commitment
and a 136-byte Keccak rate, the nominal work to build the three trees drops from
125,829,117 to 62,914,557 permutations. This calculation includes internal nodes
and excludes extra work for openings, discarded batches and protocol messages.

We also modeled the search for acceptable opening positions. For a fixed number of
distinct positions one can count the sets by the number of authentication siblings.
A binary split with both children occupied adds their sibling counts. An empty
child costs one sibling. The resulting integer histogram is weighted by the number
of onto maps from the ordered samples to the distinct positions. Each distinct
opened row contributes the transmitted row width. The 228-bit labels are packed
into whole bytes. We sampled 400,000 trajectories per schedule, with independent
uniform outputs, the level-zero byte cutoff, the level-one table indexed by
remaining space, and the final remainder. Under this model the mean number of
query-grind hashes fell from 97.35 million to 11.06 million. The 95th percentiles
were 215.33 million and 25.03 million. These figures describe just the three
position searches. They omit finite retry limits, batch rounding, other grinds,
unrelated folds and service overhead. They give no guarantee of meeting the
20-second request deadline.

## Work in the timed prover

The Keccak pass comes from 041bcf7e. It reschedules the common middle 22 rounds
of the eight-lane permutation. It changes the parity order, uses a ternary XOR
in one column and brings forward work on independent rows. The mapping at each
round boundary is preserved. The generator expands both versions symbolically
and checks every one of the 25 result registers before replacing a round.
The first and last rounds and all public entry points are unchanged.

The GFNI pass removes integer indexing from two single-block preparation loops.
The same broadcast addresses recur in two groups of eight. Each group now uses
fixed displacements with a single adjustment between the groups. Symbolic execution
counted 929 versus 651 instructions on one plan and 945 versus 667 on the other,
with equal scratch and linear-square outputs on both halves. Unrolling grows this
code, so instruction fetch cost remains a potential trade-off.

The extension kernel accumulates products for successive subsets of the input
columns. At three transitions, undoing the previous sum with another XOR recovers
an input that is already available in aligned scratch space. Loading it directly
breaks that dependency. The four-factor variant replaces 48 of 324 vector XORs
and the six-factor variant replaces 72 of 551. These are substitutions for memory
XORs with the same number of vector instructions. A lower XOR count alone does
not establish a cycle saving.

The original single-block transformation missed three further copies in the
four-block code used when the layer has at least 128 tasks. This port checks all
five inline kernels, maps the three pointer registers in each copy and compares
the entire original code under that renaming before transferring the edits.
The independent checker executes all five pairs on symbolic data and compares
memory, including the separate last accumulator.

## Cache locality

The single-block path visits two independent halves for each of 40 transposed
row bytes. On every second row the new loop visits the halves in reverse order. Thus
the last half used on one row can be used again immediately on the next. Each half
still sees exactly the original sequence of rows. The existing active-half masks
continue to apply. A native integer-only harness exercised the actual branch
sequence for all four masks and all 40 rows, both before and after the edit.

A sensitivity model uses 64 sets of eight 64-byte lines, write allocation and
least-recently-used replacement. It reads the preparation and extension addresses
from the assembly and approximates the input, plan, constant and transpose streams.
Across 16 relative placements, median estimated line fills with both halves active
fell by 35.76% and 35.55% for the two four-factor preparation plans. A single
active half has the same access order. This models one block. The actual hardware
replacement policy, prefetching, instruction overhead, and fraction of time spent
in this path will determine the effect on total time.

## Reproduction and limits

Use the directory submissions/final/prover. To reproduce the shipping assembly
exactly, extract prover-v4.s from that same directory in commit
ba779397ee38e59267d45c8d8c9ea3c60bebba7f as /tmp/parent.s. Run the following commands
with a scratch directory outside the submission for the generated file.

```sh
python3 -I tools/replay/tune.py /tmp/parent.s /tmp/candidate.s
cmp /tmp/candidate.s prover-v4.s
python3 -I tools/replay/check_gfni.py /tmp/parent.s prover-v4.s
python3 -I tools/replay/check_keccak.py prover-v4.s
python3 -I tools/replay/alternate.py
python3 -I tools/replay/cache_model.py prover-v4.s
LC_ALL=C gcc -static -O2 -pthread ./*.s -o /tmp/prover -lm
/tmp/prover kat
```

The exact replay pins the SHA-256 of the entire parent assembly. The Rust 1.99.0
rebuild in build-asm.sh also supports differences in Rust crate identifiers and
function order. It checks the code at each target before editing. The runner
links the submitted assembly directly. Dispatch, v2, v4p and the embedded circuit
are byte-identical to the parent. The parent notes describe its experiments.

The static binary passed eleven known answers on an AVX2 host using the v2
fallback. The two linked binaries produced matching verified 143,772-byte smoke
proofs. The independent Keccak interpreter passed 13 SHA3-256 vectors. The Lean
source scan found zero issues in the unchanged tree. We have not rerun the full
certificate gate or executed the v4 code on a native Zen 4 machine.

We also generated the v4 tier from the Rust source with the embedded P17S
circuit. Both the unmodified export and the result of the assembly passes
reproduced the corresponding checked-in assembly byte for byte. The linked binary
also matched. The five extension checks and 13 Keccak vectors passed. We ran the
parent's support audit on the embedded circuit using a standalone driver for
the assertion body. It placed 1,548,308 referenced cells without overlap below
the 44-lane bound. We tested the
guards with edited instructions in the selector and an input address. Both
cases stopped the generator. Renumbering the local labels preserved the output
under the same renumbering.

For a separate development check we used a fixed public test key on a Ryzen
3700X. The in-process run and the real local QUERY socket protocol used the same
seed, a cached first child, a fresh second child, the compact fold and a development
signer. The socket run used five service threads and two AVX2 prover workers.
Both output files matched the in-process files byte for byte and passed an
independent Rust verifier. The compact signed file has SHA-256
9dd0e545fd7a3d99b6629a0def76724a0872722458aed9b6bf3f486bcd3a6796.
Changing one bit in the opening payload produced a trace mismatch.

With the same seed and socket settings, the rejected version reproduced its
own two files. Across the second child and compact fold the service counted
173,488,607 queries in the previous version and 46,192,839 here.
Input bytes fell from 17,976,223,518 to 7,388,548,574. These are one-seed
observations of the two inherited schedules. Concurrent demand on the local
host varied substantially, so the two wall times are unsuitable for a speed ratio.

The w44 AVX2 fixture took 50.266 seconds for the compact fold alone on this
shared host. It checks the protocol and socket workload. It omits production
signing and the full 16-step sequence and does not execute the edited AVX-512
code. Only the official runner can determine the score and secure replay outcome.

Work was performed using GPT-6.3 Astra in Codex with maximum reasoning effort.
