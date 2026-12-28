import PackedBundle0124Part1
import PackedBundle0047
import LvmKSpongePerm

section ScopeLvmKeccakGkr
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Gkr.lean` (formal rev 40f877dc) as `LvmKeccakGkr` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Gkr

  The round-by-round soundness of the Keccak reduction `verifyKeccak`: a doom specification
  from "no candidate makes the table's output claims true" to "no candidate makes the column
  claims and slice claims the reduction leaves true", with the escape of every challenge.
-/

-- (GOLF2: 12 declarations that `certified` does not use moved verbatim to `LvmE2VMidSpecFOff`, outside its import closure.)

-- ===== merged from `LvmKeccakSlotWeights` (GOLF module merge: `LvmKeccakSlotWeights.lean` is now a stub importing `LvmKeccakGkr`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/SlotWeights.lean` (formal rev 40f877dc) as `LvmKeccakSlotWeights` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.SlotWeights

  `keccakSlotWeights` and the fold of `keccakOpen` in closed form: the weight a claim puts on
  each (slot, slice), and its multilinear extension at the slot point.
-/

/-!
# The slot weights

`keccakSlotWeights logSteps claim first count` (the weights of `keccakOpen`) writes, for each
segment `seg < count` and position `j = z + 64ℓ`, the weight `eq(point_P, seg)·w_j` at row
`25(first + seg) + ℓ`, column `z` of a `64 × 64` array of zeros. `slotWeights_getD`: entry `(o, z)`
is `slotW … o z`, the weight of segment `o / 25 - first` at position `64·(o mod 25) + z` on the rows
`25·first ≤ o < 25·(first + count)`, `0` elsewhere. `foldAll_eq`: `keccakOpen`'s fold of the rows
along the slot challenges is the rows' multilinear extension at the slot point, column by column,
which the Rust `open` (`crates/verifier/src/keccak.rs:198-223`) computes directly, weighting each
slot's row by `eq_kernel(slot)`.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile Finset

section

end
end LeanVM.Protocol.KeccakGkr
end
-- ===== end of `LvmKeccakSlotWeights` =====

-- ===== merged from `LvmKeccakStart` (GOLF module merge: `LvmKeccakStart.lean` is now a stub importing `LvmKeccakGkr`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Start.lean` (formal rev 40f877dc) as `LvmKeccakStart` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Start

  The start of `verifyKeccak`: the segment and lane challenges, the committed middle-state value,
  and the first claim, a random combination of the fifty lane claims of the two segments.
-/

/-!
# The first claim

`verify_keccak` (`crates/verifier/src/keccak.rs:247-263`) draws the segment challenge `r_seg` and
five lane challenges, reads `committed` and forms the first claim at the point `(r_pack, r_seg)`
with instance weights `eq(r_low, ·)` and position weights `eq(r_lane, ℓ)·x^z` (`firstClaim`). On a
candidate (`firstClaim_true`), the claim's sum is

  `Σ_m eq(r_seg, m) Σ_ℓ eq(r_lane, ℓ) · stepMle inst (lane ℓ of segment m's output)`,

a random combination of the fifty lane claims of the two segments (`doc/leanvm`
§`keccak:segments`, "The first claim"). The candidate is alive after `committed` when that value
opens the committed middle state (`OpenTrue`) and the first claim holds; before, when the
mismatch table `startDelta` (the fifty differences between the lanes' claimed and true values)
has a zero extension at the challenges drawn (`ZeroOn`). `startSpec`: the six challenges escape
at `L₀/|E|` each.

`sum_split`: the claims' (pack, segment) and instance sums are a sum over the steps with the
equality weights of `(r_low, r_pack)`, the reading of every claim on the committed states.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

section

variable (h : ℕ)

end

/-! ## The start at a shape (lvm2 T-G)

The first claim, the statements it starts from and the mismatch table for any `Shape.Ok`, on a
candidate given by its segments' inputs `I`. The table has `segments · 32` entries, index
`m + segments·ℓ` (segment `m`, lane `ℓ`): the last segment's output against the claimed `output`,
segment `0`'s output against segment `1`'s committed input (two segments only). -/

section

/-! ### v1 as the instance `12 × 2` -/

theorem laneWord_inState (h : ℕ) (col : ℕ → K) (m x : ℕ) {l : ℕ} (hl : l < 25) :
    laneWord (inState h col m x) l = col (x + 2 ^ h * (25 * m + l)) := by
  rw [laneWord, lane_inState h col m x hl, ofLane_lane]

end
end LeanVM.Protocol.KeccakGkr
end
-- ===== end of `LvmKeccakStart` =====

-- ===== merged from `LvmKeccakLayers` (GOLF module merge: `LvmKeccakLayers.lean` is now a stub importing `LvmKeccakGkr`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Layers.lean` (formal rev 40f877dc) as `LvmKeccakLayers` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Layers

  The twelve layers of `verifyKeccak` on a candidate's committed states: from a claim on the
  segments' outputs to one on their committed inputs.
-/

/-!
# The layers

`keccakLayers logSteps (List.range 12)` (`crates/verifier/src/keccak.rs:264-267`) runs
`verifyKeccakLayer` at steps `0, …, 11`. On a candidate's column `qk q`, the states at depth `d` are
`statesAt … d` (`12 - d` rounds into each segment), and depth `d` is the round of depth `d + 1`
(`claimTrue_round`), so `layerSpec` chains (`layersSpec`): from doom of the claim at depth `d` to
doom of the claim at depth `12`, on the committed inputs.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

section

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

end
end LeanVM.Protocol.KeccakGkr
end
-- ===== end of `LvmKeccakLayers` =====

-- ===== merged from `LvmKeccakOpenOut` (GOLF module merge: `LvmKeccakOpenOut.lean` is now a stub importing `LvmKeccakGkr`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/OpenOut.lean` (formal rev 40f877dc) as `LvmKeccakOpenOut` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.OpenOut

  Opening the committed middle state: `keccakOpen` on the first claim's segment `0`, a
  sumcheck over the slot, and the column claim on `q_keccak` it leaves.
-/

/-!
# The committed outputs' opening

`committed` claims `eq(r_seg, 0)·Σ_ℓ eq(r_lane, ℓ)·mid_ℓ(inst)` (`OpenTrue`), the middle state's
lanes being the slots `25 + ℓ` of `q_keccak` at the steps' point `inst`. `keccakOpen` with
`first = 1, count = 1` (`open`, `crates/verifier/src/keccak.rs:269-278`) proves it by a degree-two
sumcheck over the six slot bits of

  `Σ_o W(o) · Q(o)`,  `W(o) = slotW … o 0` (the slot weights at slice `0`),
  `Q(o) = stepMle inst (q(· + 2^h·o))`,

ending at the slot point `ρ` on `W̃(ρ)·Q̃(ρ)`; the verifier computes `W̃(ρ)` (the fold's slice
`0`), reads `word` and checks `W̃(ρ)·word`. `Q̃(ρ)` is the column's multilinear extension at
`inst ++ ρ` (`col_split`), the column claim it leaves.

* `cube_plainFamily`: a sum over the cube of a summand of degree `d` in each coordinate is a
  plain sumcheck family of degree `d`;
* `openOutSpec`: the sumcheck as a specification, from doom of `committed = Fo q []` to doom of
  `value = W̃(ρ)·Q̃_q(ρ)`, with the verifier's `W̃(ρ)`.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

section

variable (h : ℕ)

end
end LeanVM.Protocol.KeccakGkr
end
-- ===== end of `LvmKeccakOpenOut` =====

-- ===== merged from `LvmKeccakOpenIn` (GOLF module merge: `LvmKeccakOpenIn.lean` is now a stub importing `LvmKeccakGkr`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/OpenIn.lean` (formal rev 40f877dc) as `LvmKeccakOpenIn` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.OpenIn

  Opening the committed inputs: the claim at depth `12` as a sum over the instances, then over
  the slots and slices of `q_keccak`, down to the `64` bit-slice claims.
-/

/-!
# The inputs' opening

The claim at depth `12` is on the committed inputs, slot `25m + ℓ` of `q_keccak` holding lane
`ℓ` of segment `m`'s input (`doc/leanvm` eq. `keccak:eq:in` with §`keccak:segments`). With
`Φ(i)` the claim's sum restricted to instance `i`:

* the instance rounds (`crates/verifier/src/keccak.rs:280`):
  `Fl acc = Σ_u μ̃(acc ++ u)·Φ̃(acc ++ u)`, a plain family of degree two on four bits, `claimSum`
  before (`Fl_nil`);
* the slot rounds (`keccakOpen` with `first = 0, count = 2`): with the instance point `λ`,
  `Fs acc = μ̃(λ) · Σ_u Σ_z W̃_z(acc ++ u)·S̃_z(acc ++ u)`, `W_z(o)` the slot weights
  (`slotW`), `S_z(o)` slice `z` of slot `o` at the point `(λ, r_pack)` (`sliceMle`); before,
  `μ̃(λ)·Φ̃(λ)` (`Fs_nil`, by `phi_eq`: the claim's positions are the slots' slices);
* `S̃_z(ρ)` is slice `z`'s multilinear extension at `(λ, r_pack, ρ)`, the slice claims.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

section

variable (P : ℕ)

end
end LeanVM.Protocol.KeccakGkr
end
-- ===== end of `LvmKeccakOpenIn` =====

-- ===== merged from `LvmKeccakGkrTail` (GOLF module merge: `LvmKeccakGkrTail.lean` is now a stub importing `LvmKeccakGkr`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/GkrTail.lean` (formal rev 40f877dc) as `LvmKeccakGkrTail` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.GkrTail

  The end of `verifyKeccak` as a specification: the instance and slot sumchecks on the claim at
  depth `12`, the `64` slices, and the final check.
-/

/-!
# The inputs' opening as a specification

`inputTail` is the end of `verify_keccak` (`crates/verifier/src/keccak.rs:279-293`): the instance
rounds, the slot rounds (`keccakOpen` with `first = 0, count = 2`), the `64` slices and the check
`μ̃(λ)·⟨W̃(ρ), s⟩ = value`. `inputSpec`: from doom of "the claim at depth `12` holds of the
committed inputs" to doom of "the `64` slice claims hold at `(λ, r_pack, ρ)`", each of the ten
challenges escaping at `L₀·2/|E|`; the carried predicate `R` rides along.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

section

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

end
end LeanVM.Protocol.KeccakGkr
end
-- ===== end of `LvmKeccakGkrTail` =====

/-!
# `verifyKeccak` as a specification

`verify_keccak` (`crates/verifier/src/keccak.rs:235-294`) is `gkrProg` (by `rfl`): the segment and
lane challenges, `committed`, twelve layers, the committed outputs' opening and the inputs' opening
(`inputTail`). Candidates are stacks of type `β`, each with its `q_keccak` column `qk q` (word `n`
at `qk q n`); `C h` is the set of candidates a history binds (`Stable`, at most `L₀`).

**Alive predicates**, in order (`R` is carried throughout):

| after | a candidate `q` is alive when |
| --- | --- |
| the start | `outClaimsTrueMid` and `midAgree` at `inst` |
| `j` of the six segment and lane challenges | the mismatch table's extension at them is zero (`ZeroOn`) |
| `committed` | the first claim holds of `q`'s states, and `committed` opens `q`'s middle state |
| each layer | as in `layerSpec`; the open value is carried |
| the outputs' slot rounds | as in `sumcheckSpec`, for the family `Fo` |
| `word` and the check | the column claim at `(inst, ρ)` holds; the claim at depth `12` is carried |
| the inputs' opening | as in `inputSpec` |

**Escape bounds** (each group, `|E| = 2^192`): the start's six challenges `L₀/|E|` each (lead
`L₀·6/|E|`); per layer, `s` at `L₀·46/|E|`, each of the `P + 1` pack rounds and `11` position
rounds at `L₀·3/|E|`, `β` at `L₀·2/|E|`; the openings' `6 + 4 + 6` rounds at `L₀·2/|E|`. The
largest is `L₀·46/|E|`, which is the hypothesis `h46 : L₀·46/|E| ≤ εmax`; for `L₀ ≤ 2^12` it is
below `2^-174 < 2^-128` (`EndToEnd.Sound.phase_errors`).

`gkrSpec` states it with `Pre := Doomed C (outClaimsTrueMid ∧ midAgree ∧ R)`. The statement in
terms of `keccakF` of the inputs needs `RegionValid` (the committed middle state is twelve
rounds of the input at every step): `gkrSpec_regionValid`, from `Doomed C (outClaimsTrue ∧
RegionValid ∧ R)` to doom of the reduction's claims with `RegionValid` carried. `RegionValid`
cannot be dropped from the carried predicate: `inst` is drawn before this phase, and a middle
state wrong at some step but agreeing with twelve rounds of the input at `inst` passes every
check here (the phase drawing `inst` charges that, `zeroOn_escape`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

section

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-! ## The reduction at a shape (lvm2 T-G)

`gkrProgS sh h inst output k`: the segment and lane challenges, `committed` (read with two
segments, `0` with one), `sh.depth` layers from the first claim, then the continuation `k` on the
challenges, `committed` and the claim on the inputs. v1's `gkrProg` is `gkrProgS Shape.v1` with
the openings of the committed outputs and inputs as `k` (`gkrProg_v1`); the tape's reduction
(BLUEPRINT2 T2) is `gkrProgS Shape.tape` with `k` returning the claim (`tapeGkr`).

`gkrSpecS`: from doom of "the output claims and the segments' agreement hold at `inst`" to the
continuation's specification, with doom of "the claim on the inputs holds and `committed` is
open" (`AliveKS`). Lead `L₀·(segBits + 5)/|E|`; each layer's groups as in `layerSpecS`. The layers
are one recursive specification (`layersSpecS`), not unrolled. -/

/-! ### The tape: `24 × 1` -/

/-- The tape's states on the inputs `I` (one segment): row `x`'s state after `24 - d` rounds. -/
abbrev tapeStates (P : ℕ) (I : ℕ → KeccakState) (d : ℕ) : States :=
  statesOfS Shape.tape P (fun _ ↦ I) d

end
end LeanVM.Protocol.KeccakGkr

end ScopeLvmKeccakGkr

section ScopeLvmChainTable
-- New for lvm (WP-8): the chain table `CH` and `chain_of_CH` (BLUEPRINT §4.1, §11 A1, A6, A9).

/-!
# The chain table `CH` and the chain it proves

`CH` is a 64-slot block of `K` words on `h` row variables (`h = logN`, `2^20` rows at `P20`): word
`x + 2^h · slot` is slot `slot` of row `x`. Slots `0 … 24` hold the permutation input `in_x`
(`inState h col 0 x`, leanVM's reading), `25 … 49` the middle state, and `ys … ys + 3` (`ys = 52`
in `M3.v0`) the output lanes `Y_x[0..3]`.

* `pad43Bit y`, `pad43St y`: the first sponge block of `0x43 ‖ d` as a state, from the 256 bits `y` of
  `d` (bit `64 m + q` = bit `q` of lane `m`): `0x43` in bits `0 … 7`, `d` in bits `8 … 263`, the
  padding `0x01` at bit `264` (byte 33) and `0x80` at bit `1087` (byte 135). It is V_S's `pad43`.
* **`chainStep_pad43`**: `chainStep d = stDigest (keccakF (pad43St (digestBits d)))` (one block).
* `ChainRel`: what the table's constraints give (the Keccak GKR: `Y = keccakF(in)` on lanes 0–3 of
  every row; the link: `in_{x+1} = Pad43(Y_x)` for every `x + 1 < 2^h`, A9; the boundaries
  `in_0 = Pad43(s)` and `Y_{n−1} = hd`, A1).
* **`chain_of_CH`**: `1 ≤ n ≤ 2^h → ChainRel … → chainEnd s n = hd`, by induction on the rows.
* `LinkBits`, `ConstLanes`: the link as the shift sumcheck states it (lanes `0 … 7` bitwise, lanes
  `8 … 24` constant words); **`link_of_bits`**: together they are `ChainRel.link`.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Lvm.KSponge

/-! ## `Pad43` bitwise -/

/-- Bit `j < 1600` of the first sponge block of `0x43 ‖ d`, from the 256 bits `y` of `d`. -/
def pad43Bit (y : ℕ → Bool) (j : ℕ) : Bool :=
  if j < 8 then (0x43 : ℕ).testBit j
  else if j < 264 then y (j - 8)
  else j = 264 ∨ j = 1087

/-- The first sponge block of `0x43 ‖ d` as a state. -/
def pad43St (y : ℕ → Bool) : RecursionFast.Keccak.State := ofBits (pad43Bit y)

/-- The 256 bits of a digest: bit `j` is bit `j % 8` of byte `j / 8` (`false` past 256). -/
def digestBits (d : RecursionFast.Digest) (j : ℕ) : Bool :=
  if hj : j < 256 then (d[j / 8]'(by omega)).toBitVec.getLsbD (j % 8) else false

variable (h ys : ℕ) (col : ℕ → K)

end Lvm.KG

end ScopeLvmChainTable

section ScopeLvmSpongeTable
-- New for lvm (WP-8): the sponge table `KS` and the contract digests it proves (BLUEPRINT §4.2, §11 A2, A6).
-- The sponge layer is K2-LS (`LvmKSponge*`, copied from flock-recursive `FRKeccak{Sponge,Digests,Bits}`).

/-!
# The sponge table `KS`

`KS` is a 64-slot block `ks` of `K` words on `hk` row variables (`hk = ksLog`, `2^15` rows): slots
`0 … 24` hold row `i`'s permutation input `in_i` (`inState hk ks 0 i`). Its output lanes `Y i l`
(lanes 0–13 in slots 50–63, lanes 14–24 elsewhere in `C_main`), its message lanes `msg i l`
(`l < 17`: `C_rec`'s stream columns `M_l` below `2^14`, `C_main`'s `X_l` above) and the structured
continuation flag `cont i` are given as functions.

* `SpongeRel`: what `KS`'s constraints give: the Keccak GKR with all 25 lanes tied
  (`Y_i = keccakF(in_i)`), and the sponge link `in_i[l] = cont_i·Y_{i−1}[l] + [l < 17]·Msg_l[i]`.
* **`row_perm`**: row `i` is a K2-LS `BlockPerm` of its predecessor's output (or the zero state)
  with its message bytes absorbed (`msgBytes i`: the 136 little-endian bytes of `msg i 0 … 16`).
* **`sponge_segment`**: rows `a … a + nBlk L − 1` with `cont a = 0`, `cont = 1` inside and the
  padding pinned give `keccakDigest` of the `L` bytes they carry (`absorb_sound`).
* Instances: **`traceDigest_of_KS`** (the trace sponge, rows `0 … B − 1`), **`wotsLeaf_of_KS`** (32
  rows), and one-row hashes **`oneRow_perm`** for `wotsStep_block`, `sigNode_block`,
  `leafStmt_block`, `nodeStmt_block` (`LvmKSpongeDigests`), with `wotsStep_of_KS`, `sigNode_of_KS`.
-/

set_option autoImplicit false

namespace Lvm.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Lvm.KSponge

variable (hk : ℕ) (ks : ℕ → K) (Y msg : ℕ → ℕ → K) (cont : ℕ → Bool)

/-- **What `KS`'s constraints give.** -/
structure SpongeRel : Prop where
  /-- The Keccak GKR, all 25 lanes tied to `Y` (A6): `Y_i = keccakF(in_i)`. -/
  out : ∀ i < 2 ^ hk, ∀ l < 25, Y i l = laneWord (keccakF1600 (inState hk ks 0 i)) l
  /-- The sponge link (every row): `in_i[l] = cont_i·Y_{i−1}[l] + [l < 17]·Msg_l[i]`. -/
  link : ∀ i < 2 ^ hk, ∀ l < 25,
    ks (i + 2 ^ hk * l) = (if cont i then Y (i - 1) l else 0) + (if l < 17 then msg i l else 0)
  /-- Row 0 starts a sponge. -/
  cont0 : cont 0 = false

theorem lane_ofLane (w : UInt64) : K.lane (K.ofLane w) = w := rfl

/-- Row `i`'s output as a state. -/
def yState (i : ℕ) : RecursionFast.Keccak.State := Vector.ofFn fun l : Fin 25 ↦ K.lane (Y i l)

/-- Row `i`'s 136 message bytes: byte `q` is byte `q % 8` of lane `q / 8`, little-endian. -/
def msgBytes (i q : ℕ) : UInt8 := (K.lane (msg i (q / 8)) >>> (8 * (q % 8)).toUInt64).toUInt8

/-- The state a row absorbs into: its predecessor's output if it continues a sponge. -/
def prevState (i : ℕ) : RecursionFast.Keccak.State := if cont i then yState Y (i - 1) else zeroSt

theorem msgBytes_bit (i q : ℕ) {t : ℕ} (ht : t < 8) :
    (msgBytes msg i q).toBitVec.getLsbD t = (msg i (q / 8)).toBitVec.getLsbD (8 * (q % 8) + t) := by
  have hn : q % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [msgBytes, K.lane]
  generalize q % 8 = n at hn ⊢
  generalize (msg i (q / 8)).toBitVec = v
  simp only [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight]
  interval_cases n <;> simp [ht]

/-- **Row `i` is one permutation block** of the sponge. -/
theorem row_perm (H : SpongeRel hk ks Y msg cont) {i : ℕ} (hi : i < 2 ^ hk) :
    BlockPerm (xorMsg (prevState Y cont i) (msgBytes msg i)) (yState Y i) := by
  have hin : inState hk ks 0 i = xorMsg (prevState Y cont i) (msgBytes msg i) := by
    refine state_ext fun k hk' ↦ ?_
    rw [xorMsg_bit _ _ hk']
    have hl : k / 64 < 25 := by (clear * - hk'; omega)
    simp only [stBit, hk', dite_true, inState, Vector.getElem_ofFn, K.lane, Nat.mul_zero,
      Nat.zero_add]
    rw [H.link i hi _ hl, LvmKeccakWords_toBitVec_add, BitVec.getLsbD_xor]
    congr 1
    · unfold prevState
      split
      · simp [yState, K.lane]
      · simp [zeroSt]
    · rw [msgBytes_bit _ _ _ (Nat.mod_lt _ (by decide)),
        show k / 8 / 8 = k / 64 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - k; omega)), show 8 * (k / 8 % 8) + k % 8 = k % 64 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - k; omega))]
      by_cases h17 : k / 64 < 17
      · rw [if_pos h17, decide_eq_true (show k < 1088 by (clear * - hk' h17; omega)), Bool.true_and]
      · rw [if_neg h17, decide_eq_false (show ¬ k < 1088 by (clear * - hk' hl h17; omega)), Bool.false_and,
          BF64.toBitVec_zero, BitVec.getLsbD_zero]
  have hout : yState Y i = keccakF1600 (inState hk ks 0 i) := by
    refine Vector.ext fun l hl ↦ ?_
    simp only [yState, Vector.getElem_ofFn]
    rw [H.out i hi l hl, laneWord, lane_ofLane, LeanVM.Protocol.KeccakGkr.lane_eq _ hl]
  rw [BlockPerm, hout, keccakF1600_eq, hin]
where
  LvmKeccakWords_toBitVec_add (a b : K) : (a + b).toBitVec = a.toBitVec ^^^ b.toBitVec := rfl

/-- **A sponge segment of `KS`**: rows `a … a + nBlk L − 1`, the first starting a sponge and the
others continuing it, with the padding of the `L` bytes they carry pinned, output the contract's
Keccak-256 of those bytes. -/
theorem sponge_segment (H : SpongeRel hk ks Y msg cont) (a L : ℕ) (ha : a + nBlk L ≤ 2 ^ hk)
    (hfirst : cont a = false) (hin : ∀ i, 0 < i → i < nBlk L → cont (a + i) = true)
    (hpad : PadOk (fun i ↦ msgBytes msg (a + i)) L) :
    stDigest (yState Y (a + (nBlk L - 1))) =
      RecursionFast.keccakDigest (Lvm.KSponge.streamOf (fun i ↦ msgBytes msg (a + i)) L) := by
  refine absorb_sound L (fun i ↦ msgBytes msg (a + i)) (fun i ↦ prevState Y cont (a + i))
    (fun i ↦ yState Y (a + i)) (by simp [prevState, hfirst]) (fun i hi ↦ ?_) (fun i hi ↦ ?_) hpad
  · exact row_perm hk ks Y msg cont H (by (clear * - ha hi; omega))
  · simp only [prevState, hin (i + 1) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - i; omega))) hi, ite_true,
      show a + (i + 1) - 1 = a + i by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - a i; omega))]

/-- **The trace digest** (BLUEPRINT §4.2): rows `0 … nBlk L − 1` carrying the stream
`0x54 ‖ traceBytes tr` (`L` bytes, padding pinned) output `traceDigest tr`. -/
theorem traceDigest_of_KS (H : SpongeRel hk ks Y msg cont) (L : ℕ) (hL : nBlk L ≤ 2 ^ hk)
    (hin : ∀ i, 0 < i → i < nBlk L → cont i = true) (hpad : PadOk (msgBytes msg) L)
    (tr : RecursionFast.Trace)
    (hstream : Lvm.KSponge.streamOf (msgBytes msg) L = RecursionFast.tagTrace :: RecursionFast.traceBytes tr) :
    stDigest (yState Y (nBlk L - 1)) = RecursionFast.traceDigest tr := by
  have h := sponge_segment hk ks Y msg cont H 0 L (by (clear * - hL; omega)) H.cont0
    (fun i h1 h2 ↦ by simpa using hin i h1 h2) (by simpa using hpad)
  simp only [Nat.zero_add] at h
  rw [h, show (fun i ↦ msgBytes msg i) = msgBytes msg from rfl, hstream, RecursionFast.traceDigest]

end Lvm.KG

end ScopeLvmSpongeTable
