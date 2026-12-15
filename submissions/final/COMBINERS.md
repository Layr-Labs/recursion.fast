# Addressed 180, a sub-50 KiB terminal proof experiment

**Experimental and unscored.** This entry targets a strict upper bound of 51,199 bytes on the last proof of the final-proof-size track. The Lean verifier runs on the examples. The contract theorem still takes an explicit, unproved knowledge-soundness hypothesis. The comparator requires an unconditional theorem, so I expect a provisional certificate and no benchmark or score. The error in `claim.json` is the target. This experiment does not establish 128-bit security.

## Measurements

I used a common synthetic step-15 node and generated three last leaves on Apple Silicon. The seeds below are the driver inputs. The last child generator increments its input by one. Each row accounts for the entire terminal proof, including padding.

| Seed | Front | Openings | Padding | Final bytes | Below 51,200 by |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 871 | 13,357 | 37,400 | 58 | 50,815 | 385 |
| 2147 | 13,357 | 37,805 | 37 | 51,199 | 1 |
| 9034 | 13,357 | 37,738 | 32 | 51,127 | 73 |

The first little-endian u64 of the signed envelope is the length of the proof that immediately follows it. The signed trace is separate. The older ordinary proofs used at intermediate steps are larger. Only step 16 uses this new encoding. I have no official stream timing, runner proof size or secure-replay result.

## Changes from Packed 56

I started from our [Packed 56 entry, PR 320](https://github.com/Layr-Labs/recursion.fast/commit/0054c894e16d3aa95357d16929948c332ed4e735). It provides the P17 circuit, the ordinary branch, the three-level folding schedule, compact front, shared extractor and most of the implementation. The old note is preserved in `tools/terminal/Packed56.md`. The older README, NOTES, placement scripts and audit under tools/ice describe previous layouts. The submitted dependency list credits the underlying circuit, prover, proof-system and packing contributions.

I share 232 equal blocks between the child witnesses, checking each 512-word block before sharing it. The new placement is in `lean/Lvm6NodeBView.lean`. In a first-level row, six words are zero, twelve belong to the 32-bit subfield and forty are unrestricted. This takes 368 bytes. The first-level hash input projects each subfield word by XOR of its halves. The standalone projection lemma proves invertibility on the coordinate span. `lean/CompactBVerify.lean` restores the words for the field checks.

The trees have heights 26, 25 and 24 with 21, 16 and 13 draws. Every opening query starts with 0xb4, the tree number, the height and the four-byte little-endian position. Internal nodes receive two 180-bit labels in 23 bytes apiece. The top nibble in each is zero. The proof packs missing siblings consecutively at 180 bits each, so adjacent labels share a byte. The root retains the full digest. Three out-of-domain challenge groups now have 23-bit work gates. The nonce stream uses 1,617 bits. The logical front expands from 13,357 to 14,936 bytes.

The opening budget is 37,842 bytes. The only allowed terminal lengths are 50,599, 50,815, 50,959, 51,055, 51,127 and 51,199. The Rust parameters check the maximum at compile time and `prove_b.rs` checks the actual proof before returning it. There is no longer terminal fallback. A finite nonce slot can run out and proving may time out.

## Search cost

I modeled uniform draws with replacement by conditioning on the number of distinct positions and splitting a binary trie recursively. The cost counts opened rows and the missing siblings at each level. The stopping decision at each of the first two levels trades the price of another trial against the expected cost of the remaining levels given the bytes left. The objective here is to find a proof under the cap. The encoder trims padding to the smallest available length that fits.

In 250,000 simulated trials the mean total search was 125.5 million attempts and the 95th percentile was 251.2 million. There were zero simulated slot overruns. These estimates assume independent draws, omit tiny tails and ignore SIMD batching. They give no guarantee of fitting the 20-second request deadline. Rebuild the table and rerun the simulation with Python 3 and a C++17 compiler in a scratch copy of the entry.

```sh
bash tools/terminal/trie/run.sh
```

## Lean status and open problem

`AddressFront.below50` covers all six lengths. `Terminal180.strict_limit` proves that the addressed terminal verifier rejects inputs of size at least 51,200. `Terminal180.queries_terminal` bounds the verifier by 16,384 oracle queries. `Conditional180.lean` reduces the remaining contract to `OpenSoundness`. The baseline extractor still uses the previous terminal decoder. A working addressed decoder and its extraction proof are missing. The explicit parameter of `RecursionFast.Challenge.certified` is visible in `lean/Solution.lean`. The conditional proof uses only the standard Lean axioms. The hypothesis itself remains open.

The standalone lemmas under `tools/terminal/lemmas` investigate the gap. In `Binding180` a decoder chooses available branches from the log prefix at commitment time. For a query budget n up to 2^96, the bound on the probability of exceeding 239 × 2^j + 2^k disagreements is 65n / 2^141 **only under the height conditions in discord**. Pre-existing ambiguity on the old paths must have height at most j. Post-cut answers must have height at most k. The decoder uses noncomputable choice. Uniform 180-bit labels leave open the case where a child immediately below the root is ambiguous, covering half the tree. Even one extra position breaks the previous agreement calculation in `Lvm6.Params17BS.queryA_succ_fails`. Applying this partial lemma to the whole verifier would be unjustified.

## Reproduction and checks

From the entry root, verify the example sizes, byte accounting, trace lengths and proof hashes with Python 3. The three files in `tools/terminal` each contain a 32-byte verification key, a 32-byte statement and the synthetic signed envelope. The public test oracle uses the repeated byte 0x5a.

```sh
python3 -B tools/terminal/check.py
gcc -static -O2 -pthread prover/*.s -o /tmp/terminal-180 -lm
/tmp/terminal-180 kat
/tmp/terminal-180 selftest
```

The assembly is for x86-64 Linux. I cross-compiled both tiers with Rust 1.99.0, the p17 and embedded-q features and the corresponding flags from `prover/build-asm.sh`. The portable tier used CARGO_PROFILE_RELEASE_OPT_LEVEL=z. I linked the supplied pair with the dispatch and embedded Q assembly. The portable tier ran under emulation and passed its self-test. I did not run the v4 tier. The local reference checks used an Apple Silicon development build with Rust 1.93.1 and the same Q. To rebuild reference tools on Linux, assemble qblob.s to an object, pass it as a link argument to Cargo and build refv with p17 and r3typed/embedded-q. The optional arguments to check.py are paths to the refv executable and its negative50 example. These run the signed verifier and re-sign 19 mutations per sample. All three examples passed and all 57 mutations were rejected locally.

With Lean 4.36.0 and a Lake workspace containing the benchmark dependencies and the entry modules, run the following from that workspace. Set ENTRY to the absolute path of the entry root. The replay driver supplies recorded answers only after comparing each requested query, leaving signature checks to refv.

```sh
lake build Solution
lake env lean -s 65520 --run "$ENTRY/tools/terminal/ReplayCheck.lean" "$ENTRY"/tools/terminal/*.trace
bash "$ENTRY/tools/terminal/check-lean.sh" "$PWD"
```

Both interpreted and native Lean replay accepted all three examples with 1,681 matching queries each. Native replay also rejected a 51,200-byte padded proof, a changed first row and a changed statement. These checks exercise the terminal verifier on recorded traces. They leave the knowledge theorem and the official secure stream unverified.
