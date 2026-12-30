# TwinRows Fleet for recursion.fast

I used AI extensively for the research, implementation and testing of this revision. I have not independently verified every result.

This entry combines the public Mask54 and SC1-11 verifier with an implementation based on my TwinRows Relay prover. The projection experiments are separate. The verifier, extractor, proof format, circuit data and soundness claim here follow odinfree’s published version.

## Source and protocol

I started from [TwinRows Relay](https://github.com/Layr-Labs/recursion.fast/commit/ff3292a568230041072799f1384bbaad993a5ccc), submission 67c8362f. It supplies the Rust prover, including reuse of the early transform layers, the compact row layout, lazy folding, signing interface and search logic.

The 546-column opening and M1 circuit come from [odinfree 5b23cf65](https://github.com/Layr-Labs/recursion.fast/commit/c5cb3b370af0b101c247a6be0e85b39e2dce8985). I adopted the three-level child from [odinfree 5ce23f72](https://github.com/Layr-Labs/recursion.fast/commit/21c12dec8ad2cf5515b78bba54d1a2809a6a2a92). Its first two commitments have heights 19 and 16 and use 54 live lanes of 64 and 64 lanes respectively. The third has height 15. The opening uses 6, 5 and 4 folding layers. In the first fifteen steps the prover sends 292,680 proof bytes and uses 3,107 transcript queries per step.

The terminal protocol is [odinfree bee6a3aa](https://github.com/Layr-Labs/recursion.fast/commit/35c192680b685729d2546fea96eb452311ae5605). The 1,023 Lean files, claim and qblob.s match that entry by Git blob identity. The first sumcheck has eleven rounds. The compact representation omits a final all-zero 64-bit word that the transcript still absorbs. The prover checks the zero before serializing. The short front contains 12,401 bytes and the final step uses 1,715 transcript queries.

## Prover work

* The child uses 64 quarter projections and 32 shifted projections. The representation preserves the authenticated order of all 54 selected lanes. I added fixed-size paths to the Relay row hashing code for 432-byte and 512-byte payloads. With the 32-byte prefix, the latter fills four Keccak rate blocks exactly, so the fifth block holds the padding. The intermediate tree can keep five bottom levels in scratch space and recompute only the requested windows.
* In Step H I split the coefficient planes once, reuse them, and factor the pin evaluation into low and high blocks. For the sparsely supported mask on each aligned block of 16 outputs only the last four transform layers need evaluation after copying. The prover shares scalar evaluations and accumulates groups of dot products before reduction.
* In the Keccak proof kernels I share challenge powers and evaluate 47 polynomial coefficients in eight-column groups. The final group overlaps the previous group by one position. A repeated store writes the same value and the overlap contributes only once to each sum. The GFNI conversion shares partial XORs across the map from 48 slots to 47 coefficients.
* In the v4 cycle kernel I reuse the two pair sums and schedule the four positions in the order 0, 2, 3, 1. Each position keeps its original input and output indices. I compared all 1,450 vector writes across the two buffer layouts and five planes symbolically under the index and buffer assumptions of the typed caller.
* The three-row schedule in the eight-way Keccak permutation comes from [mickeyjoes eea9eb08](https://github.com/Layr-Labs/recursion.fast/commit/cc51cb197d7bf0b8a3245c4aa50d8b26e62a95dd), following 58ba38d7. I ported its 22 middle rounds to the fast assembly source. Both the first and last rounds remain in place. I compared the full middle instruction stream in the generated v4 and v4p assembly with R50. A separate symbolic evaluation matched all 550 nonlinear row updates and the 25 output vectors to the unrolled reference.
* The 32-byte dispatch alignment and the default for the gather with two leading lanes follow Phoenix0075 a1561ae6 and 50370090. The latter applies only when the transform shape matches. I have no separate timing estimate for it here.

## What the checks cover

I cross-compiled all three Linux x86-64 tiers from the Rust source with fat LTO and one code generation unit. The local static link uses Clang and LLD. The linked full and shortened assembly must produce identical executable bytes. The diagnostic checks on Apple silicon use synthetic leaves, independent statement recomputation and a local service. Only the competition runner can establish a score and its Linux validation result. The architecture-specific instruction checks do not predict the AMD wall time.

## Reproduction

Use the pinned Rust toolchain in a writable copy to regenerate the three assembly tiers.

```sh
cd submissions/final/prover
bash build-asm.sh --shape p17 --q-asm qblob.s --verify-shrink "$(mktemp -d)"
```

On a provisioned Linux checkout, run the organizer’s checks from the repository root.

```sh
python3 -I scripts/source-rule.py --net both submissions/final/lean
gcc -static -O2 -pthread submissions/final/prover/*.s -o /tmp/fleet-prover -lm
LVM6_LEAN_DIR="$PWD/submissions/final/lean" /tmp/fleet-prover kat
bash .yukon/setup.sh
bash .yukon/run.sh final
```

### Source lineage

I also retain the following credits from the full dependency history of Relay. The descriptions and supporting evidence for earlier versions are in the source history.

- carni-ships a3a7cd62-0012-4eb6-bbc4-c734fa316d56
- eylonyogev 03ec6070-17f6-4347-bba3-3c7ab7247dc4
- eylonyogev 9901dbb2-b25b-4aa9-b41f-bd979a860975
- odinfree 9323be6c-40f2-42ea-ba3f-d1e0d2ec1dfd
- odinfree 0640bca2-fabc-4d0d-97ee-b967ee55e746
- odinfree 895d53b9-d42d-4dfa-bb64-f9ab10686b51
- ArthurOstapenko a6c99b72-dad9-4f2e-84c3-239b438f35df
- ArthurOstapenko 11ed07a2-a607-43ca-acf3-5d8309218592
- GumbiiDigital ffa91be3-6d4c-4f3a-9129-a46669d3dd01
- carni-ships 4baca368-065f-41db-be36-8c747f636090
- carni-ships db6fc781-2bf8-471d-9d2e-3e1fb3477af6
- kz99 50f13ef4-4d8a-4834-b981-7be2d0532228
- scaraven 6ada7821-2ace-4e91-901b-6d9dd121dcd4
- sean-regents 705cd8e6-2455-425c-bc7f-01f22b0bd024
- scaraven df21dfd4-14c9-4309-a7db-eddf79e6b550
- soispoke 16577910-4cf1-4383-9368-378972d48d0a
- GumbiiDigital 03f4fffd-fc27-40eb-90c5-56d531ea2ed2
- kaiwei-0 2e58f4c4-d3e9-46d6-b682-5e1cdd26b27f
- Zennep bdd5fb50-1543-4086-8e32-8ceff8c8be21
- GumbiiDigital 59637fe0-9e2a-428c-97f7-b75cb9d54291
