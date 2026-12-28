import LvmWhirPathR
import PackedBundle0043
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import LvmWhirWeights
import PackedBundle0046

section BroadPackedBundle0134Part2
section ScopeLvm6FormatP17B
-- Shape B (`P17B`, Step-16 `1-SP` `T0-3L-S6D4-Mid` `[25, 24, 24]`):
-- `M_K = 20` `K`-words (`M_32 = 21` `GF(2^32)` words = `64` `u32`-lanes = `32` `u64`-words = `256 B` L0),
-- `W` = `24`-plane `2^14 u32` Subfield32 bank (`12` Copy 0 `Pure4` + `12` Copy 1 `Leaf4` at `q32[127*2^14..]`),
-- `D = 4, S = 6` `080` `9`-rd `MITM-TOP` sponge (`κ_s = 12`, `29/32` active rows `[0, 3712)`, `SP-NO-SEG0` zero `spLink`),
-- `Φ_both` (`44`-var `Pure4 ⊕ Leaf4`, `hdrLen = 840 B`, zero `p_B`, zero `qacc`),
-- `4×8` `RingSwitch32` (`ringPartB = [.B, .G 0, .D 12]`), 3-level WHIR `[25, 24, 24]`, `q = [22, 17, 13]`,
-- `tail = 0`, `finalLen = 132`, `J₀ = 4`, `L₀ = 2527`, `qS = 1646`, `piLen = 74728`.

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- **The sub-schedules of shape B** (Step-16 `1-SP`: `M_32 = 21`, `κ_s = 12`, `MITM-TOP` 3-layer sponge
`G(6) D(26)`, `SP-NO-SEG0` empty `spLink`, `21`-rd wiring, `Direct-Frobenius-SP + Merged-W-Frob` `G(2) E(31)`). -/
def subTB : SubT where
  spCaller := [.G 6, .D 26]
  spLink := []
  typed := rep 21 [.G 1] ++ rep 21 (rnd 2 2) ++ [.E 2, .G 2] ++
    rep 21 (rnd 2 2) ++ [.E 1]
  bus := [.G 2, .E 31]

/-- **The Step-16 `1-SP` final shape `P17B`** (`T0-3L-S6D4-Mid`: `M_32 = 21`, `κ_s = 12`, `phiVars = 44`,
`32` `u64` words = `64` `u32` lanes, 3-level WHIR `[6, 4, 4]`, `R = [10, 13, 17]`, `ht = [25, 24, 24]`,
`queries = [22, 17, 13]`, `tail = 0`, `finalLen = 132`, `J₀ = 4`, `L₀ = 2527`, `qS = 1646`, `piLen = 74728`). -/
def P17B : Shape where
  logN := 17
  κ := 18
  κs := 12
  M := 21
  lanes := 32
  phiVars := 44
  layers := 24
  prodLen := 47
  posRounds := 11
  levels := [⟨25, 0, 256, 22, 6, 0, 0, 0⟩, ⟨24, 0, 256, 17, 4, 0, 0, 0⟩,
    ⟨24, 0, 256, 13, 4, 0, 0, 0⟩]
  finalLen := 132
  tail := 0
  gRing := 0
  J₀ := 4
  L₀ := 2527
  gr := grinds18
  subT := subTB
  qS := 1646
  piLen := 74728
  spMulti := true
  treeTape := true

/-- `MITM-TOP` 2-round top layer (`D = 4, S = 6`: `κ + 3` degree-3 equality rounds + `9` degree-4 plain
rounds + `E(9) G(3)` dual-output linear-`b₀` tail). -/
def mitmLayerB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 3 2) ++ rep 9 (rnd 4 3) ++ [.E 9, .G 3]

/-- Bottom 2 layers of the unpacked multi-segment `080` 9-rd Keccak sponge (`D = 4, S = 6`, `κ + 3` rounds, `E(4)`, `G(3)`). -/
def spongeLayerB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 3 2) ++ [.E 4, .G 3]

/-- Unpacked multi-segment `GF(2^32)` Keccak core of shape B (`D = 4, S = 6`, `MITM-TOP` + 2 `080` layers,
Direct-Frobenius — end sumcheck and `cOutB` eliminated). -/
def spongeCoreB (sh : Shape) : List Item :=
  mitmLayerB sh.κs ++ rep 2 (spongeLayerB sh.κs)

/-- Shape B's sponge section (§6.3): caller, multi-segment core (`D = 4, S = 6`), and empty `SP-NO-SEG0` link. -/
def spongePartB (sh : Shape) : List Item :=
  sh.subT.spCaller ++ spongeCoreB sh ++ sh.subT.spLink

/-- **§6.1 at shape B with two OOD points**: cap (`32 B`), `G(0)` (`32+32+8 = 72 B` ≠ 64, 256), `2M` draws, `E(2)`. -/
def commitPartB (sh : Shape) : List Item := [.cap 0, .G (sh.lvl 0).gOod, .D (2 * sh.M - 1), .E 2]

/-- **§6.5 at shape B (`4×8` `RingSwitch32`)**: bind, `G(gRing)`, 12 draws (`12` ring coords + `λ₀` = `13` total). -/
def ringPartB (sh : Shape) : List Item := [.B, .G sh.gRing, .D 12]

/-- Shape B's opening level `i` (§6.6, `open-before-lam`): two OOD points at the next level,
`.pos i` followed by `.open i`, `.E (16 * nOpen)` (binding the raw opened leaves into FS before `λ`), `.B`, `.G 0` (`λ`),
and on the final level `.B` after `.E sh.finalLen`. -/
def levelPartB (sh : Shape) (i : ℕ) : List Item :=
  rep (sh.lvl i).fold [.E 4, .G (sh.lvl i).gFold, .D 1] ++
    if i + 1 < sh.levels.length then
      [.E (sh.lvl i).fold, .cap (i + 1), .B, .G (sh.lvl (i + 1)).gOod, .D (2 * sh.nu (i + 1) - 1), .E 2,
        .pos i (sh.lvl i).gQuery, .open i, .E (16 * (sh.lvl i).nOpen), .B, .G 0]
    else
      [.E sh.finalLen, .B, .pos i (sh.lvl i).gQuery, .open i] ++
        rep sh.tail (rnd 2 sh.gr.tail)

/-- Shape B's opening section (§6.6), all levels. -/
def openPartB (sh : Shape) : List Item := (List.range sh.levels.length).flatMap (levelPartB sh)

/-- **The schedule of shape B (Step-16 `1-SP`)**: zero `p_B`, §6.1, §6.3 (`κ_s = 12`, `D = 4, S = 6`, `080`, `SP-NO-SEG0`),
typed phases over `Φ_both`, `bus = [.G 2, .E 31]`, §6.5 (`RingSwitch32`, 13 draws), §6.6. -/
def sched6B (sh : Shape) : List Item :=
  commitPartB sh ++ spongePartB sh ++ sh.subT.typed ++ sh.subT.bus ++ ringPartB sh ++ openPartB sh

/-- **Level `i` of shape B as V1's `Lev`**: level 0's committed row is **32 `u64` words** (`64` packed `u32`
`GF(2^32)` lanes = `256 B` L0 leaf); later levels are `Shape.lev`'s (`32` `u64` words = `16` `E2` lanes). -/
def levB (sh : Shape) (i : ℕ) : V.Lev :=
  if i = 0 then ⟨(sh.lvl 0).ht, (sh.lvl 0).lv, 32, sh.lanes, (sh.lvl 0).nOpen⟩ else sh.lev i

/-- The levels of shape B as V1's `Lev`s. -/
def levsB (sh : Shape) : List V.Lev := (List.range sh.levels.length).map (levB sh)

/-- **The shape V1's scheme walks at shape B**. -/
def toVB (sh : Shape) : V.VShape := ⟨2 ^ sh.logN, sh.phiVars, levsB sh, sched6B sh⟩

end Lvm6

end ScopeLvm6FormatP17B

section ScopeLvmE2VBaseLemmas
-- New for lvm2 S1 (E2-F, E2F-V): field-generic lemmas about `LvmE2VBase` (the `PolyLE` API, `polyEvalF`
-- as a polynomial, `sumF`, the round splits), the twins of `LvmPolyLE`'s and `LvmKeccakRounds`' `E3`
-- lemmas, and the characteristic of `E2`.

/-!
# Lemmas on the front's base over a field `F`

* `PolyLEF.const`, `id`, `affine`, `mono`, `congr`, `add`, `mul`, `const_mul` (`LvmPolyLE`'s rules);
* `sumF_eq_sum`, `polyEvalF_eq_sum`, `polyEvalF_zero_cons`, `polyEvalF_one`;
* `listPolyF` (a message as a polynomial), `eval_listPolyF`, `natDegree_listPolyF`;
* `split_noneF`, `split_someF`: the messages the program builds pass the round's check
  (characteristic two);
* `charP_E2`: `E2` has characteristic two (from `K`).
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters Polynomial

section

variable {F : Type} [Field F]

/-! ## Polynomial functions of bounded degree -/

namespace PolyLEF

variable {d d' : ℕ} {f g : F → F}

/-- A constant is a polynomial of every degree. -/
theorem const (d : ℕ) (a : F) : PolyLEF d fun _ ↦ a :=
  ⟨C a, by simp, fun x ↦ by simp⟩

/-- The identity has degree one. -/
theorem id : PolyLEF 1 fun x : F ↦ x :=
  ⟨X, natDegree_X_le, fun x ↦ by simp⟩

/-- An affine function has degree one. -/
theorem affine (a b : F) : PolyLEF 1 fun x ↦ a + b * x :=
  ⟨C a + C b * X, natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le), fun x ↦ by simp⟩

/-- A larger degree bound. -/
theorem mono (h : PolyLEF d f) (hd : d ≤ d') : PolyLEF d' f := by
  obtain ⟨P, hP, hf⟩ := h
  exact ⟨P, hP.trans hd, hf⟩

/-- A function equal to a polynomial function is one. -/
theorem congr (h : PolyLEF d f) (hfg : ∀ x, f x = g x) : PolyLEF d g := by
  obtain ⟨P, hP, hf⟩ := h
  exact ⟨P, hP, fun x ↦ (hfg x).symm.trans (hf x)⟩

/-- Sums. -/
theorem add (hf : PolyLEF d f) (hg : PolyLEF d g) : PolyLEF d fun x ↦ f x + g x := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  exact ⟨P + Q, natDegree_add_le_of_degree_le hP hQ, fun x ↦ by simp [hfP, hgQ]⟩

/-- Products add degrees. -/
theorem mul (hf : PolyLEF d f) (hg : PolyLEF d' g) : PolyLEF (d + d') fun x ↦ f x * g x := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  exact ⟨P * Q, natDegree_mul_le_of_le hP hQ, fun x ↦ by simp [hfP, hgQ]⟩

/-- A constant multiple. -/
theorem const_mul (hf : PolyLEF d f) (a : F) : PolyLEF d fun x ↦ a * f x :=
  ((mul (const 0 a) hf).mono (by omega)).congr fun _ ↦ rfl

end PolyLEF

/-! ## Coefficient lists -/

/-- `sumF` is the list's sum. -/
theorem sumF_eq_sum (l : List F) : sumF l = l.sum := by
  unfold sumF
  suffices h : ∀ a : F, l.foldl (· + ·) a = a + l.sum by simpa using h 0
  induction l with
  | nil => simp
  | cons x l ih => intro a; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

/-- `polyEvalF` is the sum of the coefficients times the powers. -/
theorem polyEvalF_eq_sum : ∀ (l : List F) (x : F),
    polyEvalF l x = ∑ i ∈ Finset.range l.length, l.getD i 0 * x ^ i
  | [], x => by simp [polyEvalF]
  | c :: l, x => by
    have h : polyEvalF (c :: l) x = polyEvalF l x * x + c := rfl
    rw [h, polyEvalF_eq_sum l x, List.length_cons, Finset.sum_range_succ', Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [List.getD_cons_succ, pow_succ]; ring
    · rw [List.getD_cons_zero, pow_zero, mul_one]

/-- The value of a coefficient list at `0` is its first coefficient. -/
theorem polyEvalF_zero_cons (c : F) (l : List F) : polyEvalF (c :: l) 0 = c := by
  show polyEvalF l 0 * 0 + c = c
  simp

/-- The value of a coefficient list at `1` is the sum of its coefficients. -/
theorem polyEvalF_one : ∀ l : List F, polyEvalF l 1 = l.sum
  | [] => rfl
  | c :: l => by
    show polyEvalF l 1 * 1 + c = _
    rw [mul_one, polyEvalF_one l, List.sum_cons, add_comm]

/-- A message as a polynomial. -/
noncomputable def listPolyF (l : List F) : F[X] :=
  ∑ c ∈ Finset.range l.length, C (l.getD c 0) * X ^ c

theorem eval_listPolyF (l : List F) (x : F) : (listPolyF l).eval x = polyEvalF l x := by
  rw [polyEvalF_eq_sum, listPolyF, eval_finsetSum]
  simp

theorem natDegree_listPolyF (l : List F) : (listPolyF l).natDegree ≤ l.length - 1 := by
  unfold listPolyF
  refine natDegree_sum_le_of_forall_le _ _ fun c hc ↦ ?_
  have := Finset.mem_range.1 hc
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-! ## The round splits (characteristic two) -/

variable [CharP F 2]

/-- A plain round's message `c₀, claim + Σ tail, tail` passes the check. -/
theorem split_noneF (c0 claim : F) (tail : List F) :
    RoundSplitF none claim (polyEvalF (c0 :: (claim + sumF tail) :: tail) 0)
      (polyEvalF (c0 :: (claim + sumF tail) :: tail) 1) := by
  rw [RoundSplitF, polyEvalF_zero_cons, polyEvalF_one, sumF_eq_sum]
  simp only [List.sum_cons]
  linear_combination (CharTwo.two_eq_zero (R := F)) * (c0 + tail.sum)

/-- An equality-mode round's message `claim + r · Σ tail, tail` passes the check. -/
theorem split_someF (r claim : F) (tail : List F) :
    RoundSplitF (some r) claim (polyEvalF ((claim + r * sumF tail) :: tail) 0)
      (polyEvalF ((claim + r * sumF tail) :: tail) 1) := by
  rw [RoundSplitF, polyEvalF_zero_cons, polyEvalF_one, sumF_eq_sum]
  simp only [List.sum_cons]
  linear_combination (CharTwo.two_eq_zero (R := F)) * (r * claim + r * r * tail.sum + r * tail.sum)

end

/-! ## `E2` -/

/-- `E2` has characteristic two, as `K` (the injective `algebraMap K E2`). -/
instance charP_E2 : CharP E2 2 := charP_of_injective_algebraMap (algebraMap K E2).injective 2

end Lvm.E2V

end ScopeLvmE2VBaseLemmas

section ScopeLvmWhirSpec
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Spec.lean` (formal rev 40f877dc) as `LvmWhirSpec` for
-- lvm (WP-7). Changed for the unique-decoding regime and lvm's openings: `whirSpec`/`stackedSpec` become
-- `whirUdSpec`/`stackedUdSpec` for `verifyWhirUd`/`verifyStackedUd` (no out-of-domain step, the proof of work as a read nonce (PI-GRIND), the
-- levels given by the configuration, positions `per` per challenge, the root `c₀` of `n₀` commitments);
-- `LadderArith`/`levelEps` become `LadderArithUd`/`levelEpsUd` (no `eOod`, `eQueryUd`, no `2^-17` discount, the
-- positions' width, the next code's list bound `≤ 1`); `card_batch_bad_le` reads the root's word. `anyT`, the
-- batching lemmas and the proof structure are leanVM's.
/-
  LeanVM.Protocol.Whir.Sound.Spec

  The round-by-round soundness of lvm's WHIR opening (unique decoding) as a specification of the
  verifier program: `whirUdSpec` for `verifyWhirUd` from "every candidate violates the claim", and
  `stackedUdSpec` for `verifyStackedUd` from "every candidate violates one of the pooled claims",
  with the explicit escape bound `whirEpsUd`.
-/

-- (GOLF2: 4 declarations that `certified` does not use moved verbatim to `LvmWhirSuffixROff`, outside its import closure.)

/-!
# The specification of the WHIR opening (unique decoding)

For an opening `cfg : UdConfig` (stack variables `μ`, levels `ℓ_i, R_i, t_i`, `per` positions per
challenge, root `c₀` of the `n₀` commitments present at its start) and a code `codes i` per level
(`LevelCode`: `κ_i`, `R_i`, threshold `A_i`, list bound `L_i`, MCA count `E_i`; lvm:
`LevelCode.ud`, `L_i = 1`):

* `LadderArithUd`: the arithmetic of the levels (`κ_i` is the number of variables left after
  level `i`'s folds, `R_i` the level's rate), the query groups' escapes below `1` (the hypothesis
  of `Spec.ofNoMove`), the positions' width `per·(κ_i + R_i) ≤ 192`, and `L_{i+1} ≤ 1` at every
  level with a next one (the query step's one candidate);
* `levelEpsUd codes i levels`, `whirEpsUd codes levels`: the largest group escape, **the `εmax` of
  the opening**:

  `max_i max( (2·L_i + 2^(ℓ_i−1)·E_i)/|E|,  2^-g·(((A_i − 1)/n_i)^{t_i} + t_i·L_{i+1}/|E|) )`
  over the levels with a next level, and for the final level
  `max( (2·L + 2^(ℓ−1)·E)/|E|, 2^-g·(((A − 1)/n)^t + t/|E|), 2/|E| )`, `n_i = 2^(κ_i+R_i)`;
* `whirUdSpec`: **`verifyWhirUd cfg t w` from `WhirPreUd`**: the history has the `n₀` commitments,
  the root `c₀` is shaped as level 0, and every candidate of its word at the level-0 threshold
  violates `(w, t)`, for `w` multiaffine. Post `False`: the program does not return in doom.
  Lead `0` (it starts with a round polynomial).
* `stackedUdSpec`: **`verifyStackedUd cfg claims` from "every candidate violates one of the
  claims"**, with the batching challenge's escape `eBatch J P₀ = (J − 1)·L₀/|E|` as lead.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset

section

section Ladder

variable (μ per : ℕ) (codes : ℕ → LevelCode)

end Ladder

section Eps

variable (codes : ℕ → LevelCode) (g : ℕ)

end Eps

variable {μ ℓ₀ per c₀ n₀ g : ℕ} {dir : Bool} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal}

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirSpec

section ScopeLvm6Place
-- New for lvm6 (PORT17, package L2). The node circuit's stack placement as one record (`Place`) with one decided
-- interface (`Place.Ok`), its two instances `place18` (deployed until PORT17;(in `Lvm6P18Park` since INT11)) and `place17` (P17-freeze §3.3, with the
-- coordinator's fallback: `X` at slot 42); the shapes are `P18` and L1's `P17` (`Lvm6FormatP17`).

/-!
# The stack placement of the node circuit (`Place`, PORT17 L2)

The committed stack has `2^M` words in `lanes` slots of `2^slotLog` words. The node circuit `Q` places its claims
on these blocks (P17-freeze §3.3; FORMAT6 §T, §6.5):

| Block | Words | `place18` | `place17` |
|---|---|---|---|
| tree inputs, middle state | `33·2^slotLog` | slots 0–32 | slots 0–32 |
| `STREAM` = `C_rec` | `2^relay` | slot 33 | slot 33 |
| `SP` | `2^19` | slot 35 (`spSel` 35 on 6 bits) | slots 34–35 (`spSel` 17 on 5 bits) |
| `com` | `2^comLog` | slots 38–39 | slots 36–39 |
| `Y` | `25·2^yLog` | slot 36, low half | slot 40 |
| mini-bus counts | `2^12 + 64·reads` | slot 36 from `2^18` | slot 41 |
| `X` | `17·2^xLog` | slot 37 | slot 42 (fallback, coordinator) |

* **`Place`**: the record (stack geometry, `STREAM`'s window and `σ` words, the block bases, the sponge rows
  `B K₁ K₂ split`, the mini-bus counts `seeds reads readLeaves`).
* **`Place.Ok`**: the six groups of decidable conditions of P17-freeze §3.3 (alignment, disjointness and bounds,
  stream, sponge, mini-bus, selectors), in an order-free form (pairwise disjoint blocks) so that both instances
  meet the same interface. `Place.okB` is the same as one Boolean; `Place.ok_of_okB` turns `okB = true` into `Ok`.
* Derived quantities: `recOff`, `sLB`, `spSel`, `yIdx`, `xIdx` (the block bases in the units the claims use).
* **`place18_ok`, `place17_ok`**: one `decide` each.
* **`Place.Fits`**: a placement against a shape (`place18` against `P18`, `place17` against L1's `P17`).
-/

set_option autoImplicit false

namespace Lvm6

/-- **The stack placement of the node circuit** (P17-freeze §3.3). -/
structure Place where
  /-- The stack has `2^M` words. -/
  M : ℕ
  /-- A slot has `2^slotLog` words. -/
  slotLog : ℕ
  /-- The slots the stack hashes (a level-0 leaf's lanes). -/
  lanes : ℕ
  /-- The slots the circuit uses (`[0, used)`; the rest are zero). -/
  used : ℕ
  /-- `STREAM`'s slot. -/
  recSlot : ℕ
  /-- `C_rec`'s window: `2^relay` words (the relayout rounds). -/
  relay : ℕ
  /-- The stream word of `σ′` (`σ_leaf` follows at `sB + 597`). -/
  sB : ℕ
  /-- `log₂` of the `σ` region. -/
  sigLog : ℕ
  /-- `SP`'s first stack word (`2^19` words: `2^13` rows of 64 lanes). -/
  spOff : ℕ
  /-- `SP`'s selector bits (`spSel = spOff / 2^19` on `spSelBits` bits). -/
  spSelBits : ℕ
  /-- `com`'s first stack word and its `log₂` size. -/
  comOff : ℕ
  comLog : ℕ
  /-- `Y`'s first stack word; a lane has `2^yLog` words (the sponge batch). -/
  yBase : ℕ
  yLog : ℕ
  /-- `X`'s first stack word; a lane has `2^xLog` words; the lane group is `2^xGrp` lanes. -/
  xBase : ℕ
  xLog : ℕ
  xGrp : ℕ
  /-- The sponge trace rows `B`, the signature rows `K₁`, `K₂`, the row split. -/
  B : ℕ
  K₁ : ℕ
  K₂ : ℕ
  split : ℕ
  deriving DecidableEq, Repr

namespace Place

variable (pl : Place)

end Place

end Lvm6

end ScopeLvm6Place
end BroadPackedBundle0134Part2

section BroadPackedBundle0144Part1
section ScopeLvmWhirDoom
-- New for lvm (WP-7): the commitment-level doom of a unique-decoding root (lvm's `C_rec`) and the facts the
-- extractor (WP-13) and the certificate (WP-14) consume (BLUEPRINT §6.2 "Correctness", §7.2): not doomed after the
-- commitment and after the final residual `f`, the unique close codeword's message folds to `f`, and off the
-- luck event its agreement set is the one `E` computes. Built on WP-6's `LvmUdMany` (`foldAll`,
-- `agreeSet_foldAll_eq`) and `LvmRS` (`card_iList_le_one`), and leanVM's candidate bridge (`LvmWhirCandidates`).
/-
  LeanVM.Protocol.Whir.Sound (lvm: the extractor's doom facts)

  The doom of a committed level-0 word in the unique-decoding regime, the final residual's doom,
  and the extraction facts: under neither, the word's unique candidate satisfies the relation,
  its blocks fold to the residual, and the agreement set of the folded word with the residual's
  encoding is the word's agreement set with the candidate's encoding (off the luck event).
-/

-- (GOLF2: 21 declarations that `certified` does not use moved verbatim to `LvmXDec1UdOff`, outside its import closure.)

-- ===== merged from `LvmUdMany` (GOLF module merge: `LvmUdMany.lean` is now a stub importing `LvmWhirDoom`) =====
section
-- WP-6 (UD). New: the fold by `ℓ` challenges at once, as `ℓ` one-coordinate folds (leanVM's row
-- convention: `Whir/Sound/Code.lean` `consRows`, `foldN`, bit `0` first), and its counts by
-- induction on `ℓ` from the per-round counts of `LvmMcaUd`.

/-!
# Mutual correlated agreement for `ℓ` challenges (unique decoding)

For an interleaved word `O` with rows `Fin ℓ → Bool` (row `u` is the word `f_u`) and challenges
`α : Fin ℓ → F`, `foldAll α O` folds bit `0` at `α 0`, then bit `1` at `α 1`, and so on
(leanVM's `foldsN` on `rowsOf`, first challenge on the low bit). `foldAll_eq_sum`: it is the
eq-weighted sum `Σ_u eq(α, u) f_u`, `eq(α, u) = Π_i (u_i ? α_i : 1 − α_i)`.

Given a per-round fold-list count `M` (`∀ ρ O, |foldBad C A O| ≤ |ρ| · M`, which
`CodeFacts.card_foldBad_le` provides, `M = mcaUd n k A` in the unique-decoding range):

* `card_foldAllBad_le`: the `α ∈ F^ℓ` with `Λ(foldAll α O) ≠ foldAll α '' Λ(O)` are at most a
  `(2^ℓ − 1) · M / |F|` fraction;
* **`nonempty_iList_of_card_close`** (mutual correlated agreement): if more than that fraction of
  the `α` make `Σ_u eq(α, u) f_u` close to the code at threshold `A`, then all rows `f_u` agree
  with codewords on one common set of at least `A` coordinates;
* `card_foldAllLuck_le`: the `α` for which a column on which `O` and `U` differ agrees after the
  fold are at most an `ℓ · n / |F|` fraction (Schwartz–Zippel for multilinear columns, the
  extractor's luck); `agreeSet_foldAll_eq` off that event.

WHIR's soundness analysis does not use these: its fold challenges are separate rounds
(`LvmMcaUd`). They are the statement over `α ∈ F^ℓ` for the extractor and for comparison.
-/

namespace LeanVM.Protocol.Whir.Ud

open Finset

variable {F : Type*} [Field F] {ι M : Type*}

section Reindex

variable [Fintype F] [Fintype ι] {ρ ρ' : Type*} [Fintype ρ] [Fintype ρ']

end Reindex

section Counts

variable [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

end Counts

end LeanVM.Protocol.Whir.Ud
end
-- ===== end of `LvmUdMany` =====

/-!
# The commitment-level doom and the extractor's facts

Setting: a root committed as a level-0 word `W` (`2^(μ−6+R)` leaves of `2^6` `K`-words; lvm's
`C_rec`: `μ = 19`, `R = 2`), the level-0 code `RS[E, D_{μ−6,R}, 2^(μ−6)]` at a threshold `A` in
the unique-decoding range (`2^(μ−6+R) + 2^(μ−6) ≤ 2 A`, e.g. `udThr (μ−6) R`), the opening's
level-0 fold challenges `α ∈ E^6` and the final residual `f` (lvm's `C_rec` has one level, so its
residual is the fold of the root's word).

* `laneRows μ R W`: the root's lanes as rows indexed by six lane bits (`u ↦ laneWord (⟨u⟩)`), the
  word the opening folds (`rowsOf 6 (laneO 0 …)`, `rowsOf_laneO_zero`); `encRows μ R q`: the same
  for the encoding of a stack `q`.
* `CommitDoomUd μ R A Good W`: **the commitment's doom**: no candidate of `W` (a `K`-valued stack
  whose encoding agrees with `W` on `A` columns) satisfies `Good` (WP-14's relation on the decoded
  stack). Its negation is the existence of a good candidate.
* `FinalDoomUd μ R A h64 W α f`: **the final residual's doom**: the encoding of `f` is not in the
  list of the folded word `foldAll α (laneRows μ R W)` (it agrees with it on fewer than `A`
  columns). The WHIR specification's doom at the boundary after the residual, `ResC`, contains
  `FinViol` of the residual, whose negation gives `¬ FinalDoomUd` (`not_finalDoomUd`).
* `foldMsg α q`: the fold `Σ_u eq(α, u) · block_u(q)` of a stack's blocks.
* **`ud_extract`**: `¬ CommitDoomUd ∧ ¬ FinalDoomUd` ⇒ there is exactly one candidate `q`, it is
  good, `f = foldMsg α q`, `A ≤ |agreeSet (laneRows W) (encRows q)|`, and if `α` is not lucky for
  `(laneRows W, encRows q)` then `agreeSet (foldAll α (laneRows W)) (Enc f) =
  agreeSet (laneRows W) (encRows q)`: the set `E` computes from the log and `f` is the joint
  agreement set, on which every one of the 64 rows of `W` is the candidate's encoding
  (BLUEPRINT §6.2 step 5). No "not fold-bad" hypothesis is needed: with a list of at most one
  member, the folded list is the fold of the list (`foldAll_mem_iList`).
* `FoldAllLuck α O U` and `foldAllLuck_cons`: the luck event over `α ∈ E^m` splits into a first
  round's luck (`card_foldLuck_le`: at most `n` challenges) or the rest's: the per-round luck
  predicate of the certificate (`N₀/|E| = 2^-177` per round at P20, `N₀ = 2^15` columns, A13).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Ud Finset

section

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirDoom

section ScopeLvmWhirParams
-- New for lvm (WP-7): the WHIR openings of lvm's parameter sets `P20` and `P8` (BLUEPRINT §3.1, A11, A13;
-- `docs/lvm/ref/params.py`), their unique-decoding codes, and their per-group error bounds, by `norm_num` on
-- natural numbers (no `decide` tables). Replaces leanVM's `Whir/Params/{Check,Deployed}`.
/-
  LeanVM.Protocol.Whir.Sound (lvm parameters)

  The configurations `cfgMain20`, `cfgRec20`, `cfgMain8`, `cfgRec8`, their codes, the arithmetic
  `LadderArithUd`, the escape bounds `whirEpsUd ≤ 2^-129` (P20) and `≤ 2^-20` (P8), and the
  stacked-opening specifications at those parameters.
-/

-- (GOLF2: 15 declarations that `certified` does not use moved verbatim to `LvmWhirSuffixROff`, outside its import closure.)

/-!
# lvm's WHIR parameters

| opening | `μ` | levels `(ℓ, R, t)` | `κ_i` | root `c₀` of `n₀` |
|---|---|---|---|---|
| `cfgMain20` (`C_main`, P20) | 26 | (6,1,311) (4,2,191) (4,3,156) (4,4,142) | 20 16 12 8 | 0 of 2 |
| `cfgRec20` (`C_rec`, P20) | 19 | (6,2,191) | 13 | 1 of 2 |
| `cfgMain8` (`C_main`, P8) | 23 | (6,1,49) (4,2,30) (4,3,25) (4,4,22) | 17 13 9 5 | 0 of 2 |
| `cfgRec8` (`C_rec`, P8) | 17 | (6,2,30) | 11 | 1 of 2 |

8 positions per challenge (BLUEPRINT §2.2). Neither commitment checks its opened positions directly
against the residual's encoding (`direct = false`; A20 drops A10's direct check of `C_rec`). Every level's code is `LevelCode.ud κ_i R_i`
(threshold `udThr`, list `1`, MCA `udMca`); the final residuals are `2^8`, `2^13`, `2^5`, `2^11`
scalars (`κ` of the last level). The schedule's commitments: `main0` (index 0), `rec0` (index 1);
`C_rec` is opened first and adds none, so both openings start with `n₀ = 2`.

Per-group bounds at P20 (BLUEPRINT §3.2 as amended by A13), each proved from a natural-number
inequality by `norm_num`:

* fold, per challenge: `eFold ≤ 2^-147` (`C_main` level 0; the others smaller);
* positions: `((A_i − 1)/n_i)^{t_i} ≤ 2^-129` (`(A − 1)/n < (1 + 2^-R)/2 = 1 − δ`, WP-6
  `udThr_query`), and the whole query group with its `λ` (`+ t/|E|`) `≤ 2^-129`;
* tail rounds `2/|E|`, batching `(J − 1)/|E|` (`eBatch_ud`);
* `whirEpsUd ≤ 2^-129` for both openings. At P8 (20-bit test set) `≤ 2^-20`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset

-- The positions' bounds raise `(A − 1)` to the query counts (up to 311): let `norm_num` evaluate them.
set_option exponentiation.threshold 512

section

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirParams

section ScopeLvmWhirParams24
-- New for lvm2 (WP T-V): S2's WHIR openings (FRZ-0 §2.1, row `LvmWhirParams`): `C_main` at ν = 24 (P20)
-- and S2's P8 test set (`C_main` ν = 23 with three levels, `C_rec` ν = 18), their unique-decoding codes
-- and per-group error bounds, by `norm_num` on natural numbers, with v1's helpers from `LvmWhirParams`.
/-
  LeanVM.Protocol.Whir.Sound (lvm2 S2 parameters)

  The configurations `cfgMain24`, `cfgMain23`, `cfgRec18`, their codes, the arithmetic
  `LadderArithUd`, the escape bounds `whirEpsUd ≤ 2^-129` (P20) and `≤ 2^-20` (P8), and the
  stacked-opening specifications at those parameters. `C_rec` at P20 stays v1's `cfgRec20`.
-/

-- (GOLF2: 9 declarations that `certified` does not use moved verbatim to `LvmWhirSuffixROff`, outside its import closure.)

/-!
# lvm2's S2 WHIR parameters

| opening | `μ` | levels `(ℓ, R, t)` | `κ_i` | root `c₀` of `n₀` |
|---|---|---|---|---|
| `cfgMain24` (`C_main`, P20) | 24 | (6,1,311) (4,2,191) (4,3,156) | 18 14 10 | 0 of 2 |
| `cfgRec20` (`C_rec`, P20, v1) | 19 | (6,2,191) | 13 | 1 of 2 |
| `cfgMain23` (`C_main`, P8) | 23 | (6,1,49) (4,2,30) (4,3,25) | 17 13 9 | 0 of 2 |
| `cfgRec18` (`C_rec`, P8) | 18 | (6,2,30) | 12 | 1 of 2 |

As in v1: 8 positions per challenge, `direct = false`, every level's code `LevelCode.ud κ_i R_i`;
the final residuals are `2^10` (`cfgMain24`), `2^9` (`cfgMain23`) and `2^12` (`cfgRec18`) scalars.
`C_main` is root 0 and `C_rec` root 1 of `n₀ = 2`, exactly as v1.

Per-group bounds at P20 (A13):

* fold, per challenge: `eFold ≤ 2^-151, 2^-160, 2^-167` (exact `2^-152.0`, `2^-160.4`, `2^-167.2`;
  level 0's numerator `2^40 + 2^24 + 2` is just above `2^40`, hence 151);
* positions and query groups (with `λ`) `≤ 2^-129` at `t = 311, 191, 156`;
* `whirEpsUd ≤ 2^-129`. At P8 (20-bit test set) `≤ 2^-20`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset

-- The positions' bounds raise `(A − 1)` to the query counts (up to 311): let `norm_num` evaluate them.
set_option exponentiation.threshold 512

section

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirParams24

section ScopeLvmWhirParamsG
-- New for lvm2 (WP PI-GRIND): S2's WHIR openings with in-answer grinding, the query counts lowered by the
-- discount `2^-g` (PI-OPT R4: g = 14 on every position group at P20; g = 4 on the P8 test set).
/-
  LeanVM.Protocol.Whir.Sound (lvm2 S2 parameters with grinding)

  The configurations `cfgMain24G`, `cfgRec20G` (P20, g = 14) and `cfgMain23G`, `cfgRec18G` (P8,
  g = 4), the escape bounds `whirEpsUd ≤ 2^-129` (P20) and `≤ 2^-20` (P8), the arithmetic and
  the stacked-opening specifications. The codes are `LvmWhirParams24`'s and v1's: grinding changes
  only the query counts.
-/

-- (GOLF2: 8 declarations that `certified` does not use moved verbatim to `LvmWhirSuffixROff`, outside its import closure.)

/-!
# S2's WHIR parameters with grinding

| opening | `μ` | levels `(ℓ, R, t)` | `g` | root `c₀` of `n₀` |
|---|---|---|---|---|
| `cfgMain24G` (`C_main`, P20) | 24 | (6,1,278) (4,2,170) (4,3,139) | 14 | 0 of 2 |
| `cfgRec20G` (`C_rec`, P20; S4) | 19 | (6,2,170) (4,3,139) | 14 | 1 of 2 |
| `cfgMain23G` (`C_main`, P8) | 23 | (6,1,39) (4,2,24) (4,3,20) | 4 | 0 of 2 |
| `cfgRec18G` (`C_rec`, P8; S4) | 18 | (6,2,24) (4,3,20) | 4 | 1 of 2 |

`t = udQueries (sec − g) R` (`sec = 129` at P20, `20` at P8). The query groups (positions and `λ`)
escape with at most `2^-(sec − g)` before the discount (`eQuery_main24G`, …), so at most `2^-sec`
after it (`disc_le`). The folds and the tail are unchanged.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset

set_option exponentiation.threshold 512

section

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirParamsG
end BroadPackedBundle0144Part1
