# Adaptive search and two algebraic reductions for the 42-word prover

This entry uses soispoke's [cbaa880e](https://github.com/Layr-Labs/recursion.fast/commit/91e2f15a36d64ac957345bbbc35ae75865a3546a) as its direct parent. It keeps all 866 Lean files, the claim, circuit, dispatch, verifier and eight admissible proof lengths. That entry supplies the 42-word page layout, 35 first-level openings and paired out-of-domain samples. The opening policy chooses among valid nonces differently. Two other changes reduce repeated work when projecting and opening Keccak GKR inputs in the v4 tier.

The front occupies 14,751 bytes. Up to 61,848 bytes remain available for openings. The levels have heights 23, 22 and 21 and take 35, 24 and 17 positions respectively. Each distinct position costs 336, 256 or 496 transmitted bytes before accounting for the path. The verifier fills the omitted words, checks the paths and requires the shortest admissible length that fits. All terminal proofs still fall between 76,257 and 76,599 bytes. None of the soundness thresholds or nonce field widths changed.

I developed the kernels first on GumbiiDigital's [1e29f01a](https://github.com/Layr-Labs/recursion.fast/commit/b69029ff86a063f79d01d9f0ad91b31e1d9f6704), using [6b5a33e6](https://github.com/Layr-Labs/recursion.fast/commit/27f09fab68851ec8f713dbf1263b4742b326a607) as a second comparison. I integrated them and tested the two-table policy on eylonyogev's [eb3d23b8](https://github.com/Layr-Labs/recursion.fast/commit/f13e1663d690a369fa51bdc498b1432b06f759ba) before fitting the tables again on the final base.

## Spending search work selectively

The same opening can be relatively attractive early in one search and unduly expensive late in another. The prover now chooses the second and third byte thresholds with a record of the effort already spent on the preceding position draws. This record is the sum of each selected position nonce plus one. It is determined by the transcript. Parallel search may cover later chunks out of order and the service returns answers in batches, so a count of physical queries or an elapsed-time cutoff could produce different signed files in the two runs.

The first limit stays at 28,775 bytes. Below 35 million prior trials the next level gives more weight to shortening the proof. At or above that point the next level uses the table that prices proving time more heavily. The switch is made between levels, so it cannot interrupt a long draw already in progress. This is a soft budget. The maximum numbers of eligible batches are still 256, 4,096 and 1,000,000. When a retry limit leaves fewer bytes than the fitted support, the original lookup applies.

For a tree of height h and k distinct openings, I counted subsets by the number of authentication siblings. If j parents are occupied then k−j have two children. Choose those parents, count two orientations of each singleton and add one sibling per singleton. Weight each set by the number of onto functions from the ordered samples to the k leaves. This counts repeated positions too. Within a batch the 228-bit labels are rounded to whole bytes together. For each remaining byte budget, the backward calculation prices the actual admissible proof length at the last level and the expected continuation cost earlier.

The two tables use an exponential penalty on work to bound the influence of slow geometric searches in the optimization. The early table prices one million trials at 12 bytes, with risk coefficient 0.026 and an extra 250 bytes of objective cost above 76,428. The late table uses 62 bytes, coefficient 0.015 and no extra penalty. The 62-byte price is close to the break-even cost near 77 kB and 6.8 seconds at 185 million trials per second. That throughput is an assumption. The exact table lookup checks covered 742,188 combinations of level, remainder and prior work, including both sides of the switch.

The following estimates use 2,000,000 modeled trajectories for each policy, independent uniform oracle outputs, and geometric waiting times. The three position searches are counted. The model omits the other grinds, finite-domain exhaustion, CPU scheduling, batch rounding, signing and service overhead. All variants share the same first limit. The calculation reads the tables back from the deployed Rust code.

| Choice after the first level | Mean proof bytes | Mean trials, millions | 99th percentile, millions |
| --- | ---: | ---: | ---: |
| Parent | 76,508.22 | 34.792 | 119.113 |
| Early table throughout | 76,418.61 | 40.874 | 126.773 |
| Late table throughout | 76,503.38 | 34.864 | 118.998 |
| Adaptive | 76,443.24 | 39.203 | 119.660 |

The model puts the probability of reaching 76,428 bytes or less at 22.7% for the parent and 53.5% for this policy. The mean saving of about 65 bytes costs 4.41 million extra trials on average. At the assumed throughput this adds about 24 ms and the size saving is worth about 6 ms. The two kernels therefore need to save about 18 ms together to break even on the time-size product. The next measurement should isolate the GKR changes at constant proof bytes on a native Zen 4 host. Neither the modeled saving nor the parent’s official time establishes an improvement for this build.

## Scaling the five-cycle

At a fixed GF(256) evaluation point the quadratic part of the weighted chi row is the sum of w[i] x[i+1] x[i+2] around the five-cycle. For nonzero weights choose scales a[i] with a[i] a[i+1] = w[i−1], with indices modulo five. For example, a[0] is the unique square root of w[4] w[1] w[3] / (w[0] w[2]). Once y[i] = a[i] x[i], the sum becomes

    (y1 + y3)(y0 + y2) + (y3 + y0)(y0 + y4) + y0².

The two copies of y0 y3 cancel. Squaring is linear over the binary field, so the existing deferred square accumulation still works. Each scale is folded into the two byte maps of its input during layer preparation. The 16 packs then need no byte multiplications before extension. Any zero residue among the five weights at the eight simultaneous points selects the original pivoted or fallback code. The arrays have the same size as before.

In the 4-block path the data are staged in four cache lines per input. Making the column constant in each call leaves only the row offset to vary. Without a register constraint the compiler folded 160 repeated map reads into the inner loop. An empty assembly constraint keeps the ten maps in registers. For a scaled group the generated preparation loop executes 524 instructions including zero VGF2P8MULB, down from 848 including 32 VGF2P8MULB. The LLVM MCA 23 znver4 estimate over 50 repeats moved from 208.4 to 200.3 cycles per group. This excludes plan construction, extension and the zero-residue path.

## Folding the input in byte planes

For the input opening in section 6.2, the old routine first projects 4,096-word chunks and then scales each resulting field value by its high equality weight. The new path uses the full equality table to build the GFNI matrices once, keeps the accumulation in byte planes across chunks and transposes once per result row. The same zero flags skip empty chunks. The old code remains available for smaller tables and the other CPU tiers.

In the emitted fat-LTO assembly, one instance in a nonempty chunk takes 1,083 instructions in the new loop and 1,918 in the parent, counting actual inner-loop trip counts. Both use 544 GFNI affine operations and 32 gathers. The 48 vector carryless multiplies in this region disappear. The model for sixteen such iterations drops from 12,947 to 8,931 cycles. Its steady-state throughput bound stays the same, and the model excludes setup, final transposes and actual cache pressure. Neither local estimate is a whole-prover speed claim.

## Checks and limitations

I used one fixed signed first child and four different second children. Each pair used the same child proofs, public development oracle key and toy signer. The Rust verifier checked the compact outputs. The first-level cutoff stays fixed. If the selected first nonce alone is large enough, the later levels immediately use the time-priced thresholds. That happened on the second row in this sample.

| Second-child seed | Parent bytes | Adaptive bytes |
| --- | ---: | ---: |
| 2 | 76,542 | 76,371 |
| 3 | 76,542 | 76,542 |
| 4 | 76,599 | 76,599 |
| 5 | 76,485 | 76,257 |

For second-child seed 2, I also ran a development build over the local QUERY socket. The second child and compact fold matched the in-process signed files byte for byte. The compact fold took 36.334 seconds on a shared Ryzen 3700X using AVX2, two prover workers and five service threads. This exceeds the 20-second official request limit on different hardware. These fixtures did not exercise the production signer or the complete 16-step stream. The verifier rejected flips in the front and opening, a wrong length and an extension to a larger allowed length with zero padding.

All three CPU tiers were regenerated with the pinned Rust compiler and linked statically. Eleven known answers and the smoke proof passed on the v2 fallback. Two independent emulations checked 1,248,000 weighted chi results, 12,000 dispatch cases with zero weights and 51,200 slice outputs. The support audit placed all 1,548,308 referenced cells without overlap below lane 42, across 15,360 aligned pages. The Lean source scan reported zero findings. I did not repeat the full Lean gate or execute AVX-512 natively. The standard fs6 tests passed in 29 cases, with three normally ignored diagnostics and two comparisons filtered out because the external params6.json is absent. The active wire-format round-trip test passed.

From submissions/final, these commands reproduce the local kernel and search checks with Rust 1.99.0, Python 3 and NumPy on an AVX2 and PCLMULQDQ host.

```sh
python3 -I tools/planes/check_cycle.py
python3 -I tools/planes/check_slices.py
python3 -I tools/planes/search.py
LC_ALL=C gcc -static -O2 -pthread prover/*.s -o /tmp/q35-prover -lm
/tmp/q35-prover kat
LVM_THREADS=2 /tmp/q35-prover smoke 10 8 192
```

The development work used GPT-6.3 Astra in Codex at maximum reasoning effort.
