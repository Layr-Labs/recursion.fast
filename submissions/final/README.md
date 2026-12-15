# A strict 51,199-byte terminal proof limit

This entry targets the final-proof-size track. It changes the terminal 43-lane prover from [Wave 5](https://github.com/Layr-Labs/recursion.fast/commit/c9a2055cc1f1c85faf2a52df45f00fc94a248826). The ordinary P17 proofs for the first fifteen steps keep their format.

## Wire format

The three heights are 26, 26 and 24. The terminal prover draws 20, 14 and 13 positions. This saves one middle opening and one 27-query path compared with Wave 5. A 12,857-byte packed front leaves 38,342 bytes for the opening payload. The wire ends exactly after the last sibling. There is no padding to the cap.

| Tree | Height | Positions | Row on wire | Widths from leaf to root | Unsigned 64-bit threshold |
| --- | ---: | ---: | ---: | --- | ---: |
| 0 | 26 | 20 | 340 | 11 × 24, 2 × 25, 2 × 26, 11 × 28 | 33,768,615,912 |
| 1 | 26 | 14 | 256 | 8 × 24, 2 × 25, 2 × 26, 14 × 28 | 11,210,275,168 |
| 2 | 24 | 13 | 240 | 7 × 24, 1 × 25, 2 × 26, 14 × 28 | 333,757,743,937 |

Label widths are bytes. The untrimmed root stays in the front. Only the first occurrence of each position sends a row. At each level, only missing siblings are transmitted. The logical front expands to 14,368 bytes and the internal raw proof has 66,432 bytes. The verifier asks 1,599 queries on the full terminal path.

## Checked bounds

The declared knowledge error is 2⁻¹²⁸. The completeness error is zero. The declared query bound is 16,384 and the declared fuel is 2⁴⁸ + 8,192t for an input tape of t words.

The coupled height-dependent collision analysis, extractor and witness-based completeness construction are inherited from the cited work. The changed ladder uses 37 truncated depths. The three additional agreement allowances are 63,478, 7,926 and 2,422. Lvm6Params17BS checks the probability inequalities with integer arithmetic. The front packs 1,590 data words and 1,074 nonce bits. Main nonce bits occupy 129 bytes after the data, with the last 42 bits in the header. The three query nonce fields use 36, 39 and 42 bits.

Solution.lean states the challenge certificate and proves that the compact verifier returns false starting at 51,200 bytes. The Rust encoder checks the cap as well. Searching for a sufficiently short encoding takes a variable amount of work. The completeness theorem does not bound the search time.

## Selecting the queries

The prover takes the first passing draw whose opening fits the current budget. Level 0 targets at most 17,446 bytes. The bytes spent at level 0 select one of nine middle limits. Level 2 uses the remaining capacity. If selection does not find a fitting opening within the search budget the prover fails. It has no larger terminal fallback.

To reproduce the policy from this directory with Python 3 and a C++17 compiler, run

    c++ -std=c++17 -O3 pricing.cpp -o price
    python3 -B policy.py

The model starts with independent uniform positions, accounts for collisions and shared paths, then computes the expected cost of finishing at each remaining byte count. It compares that cost with redrawing. It predicts about 3.18 billion nonce trials across the three query groups. This estimate uses floating point probabilities and ignores finite search limits. The resulting limits are compiled into fs6/src/transcript.rs. Performance on the official secure replay is the main uncertainty.

## Reproduction and lineage

Run the organizer's standard final track certification and benchmark commands at the repository root. The evaluator links the three submitted x86-64 assembly variants with dispatch.s and qblob.s. The prover workspace is included with its licenses. Its build-asm.sh describes the offline Rust build. The terminal circuit and qblob.s are unchanged from Wave 5. The public dependency declaration in credits.json identifies the sources of the implementation and analysis. Historical comments in inherited modules can refer to older schedules. The current literals are in Lvm6Params17BS, Lvm6FormatP17B, ShortFrontBDef, CompactBVerify and the matching fs6 modules.

For a development fixture, run python3 audit.py PATH_TO_NODE. The directory must contain full6.signed and meta.txt from the development driver. The audit recomputes every keyed Keccak answer and reconstructs the opening layout. Use the generated Lean badge separately for the algebraic verifier.
