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

/-- The number of queries of an accepted shape-B proof (`q₀`, the seed, the schedule's). -/
def qSOfB (sh : Shape) : ℕ := 2 + V.queriesOf (levsB sh) (sched6B sh)

/-- The length of a shape-B `BODY`. -/
def bodyLenB (sh : Shape) : ℕ := V.bytesOf (levsB sh) (sched6B sh)

/-- The length of a shape-B proof. -/
def piLenOfB (sh : Shape) : ℕ := hdrLen sh + bodyLenB sh

/-- The length rule for shape B's schedule. -/
def fsLenOKB (sh : Shape) : Bool := V.fsLenOK (levsB sh) (sched6B sh)

/-- `shapeOK` with level 0's fold 6 (`32` `u64`-words = `64` `u32` lanes = `256 B` leaf, `M_32 = 21 = 6 + 4 + 4 + 7`). -/
def shapeOKB (sh : Shape) : Bool :=
  decide (sh.lanes ≤ 32) && !sh.levels.isEmpty && decide ((sh.lvl 0).fold = 6) &&
    decide ((sh.lvl 0).leafB = 8 * sh.lanes) &&
    (sh.levels.drop 1).all (fun lv => decide (lv.leafB = 16 * 2 ^ lv.fold)) &&
    sh.levels.all (fun lv => decide (lv.lv ≤ lv.ht) && decide (lv.ht ≤ 128) && decide (0 < lv.ht)) &&
    decide ((sh.levels.map (·.fold)).sum + Params17B.residualLog = sh.M) &&
    decide (sh.finalLen = 2 ^ Params17B.residualLog + (sh.lvl (sh.levels.length - 1)).fold) &&
    (levsB sh).all (fun l => V.capOfL (levsB sh) l.ht l.wd == l.lv && V.occL (levsB sh) l.ht l.wd == l.oc)

/-! ## The counts of `P17B` (kernel-checked against `Lvm6.Params17B` / `Lvm6.Params17BS`) -/

/-- **`qS` is the schedule's query count** (1,646). -/
theorem qS_P17B : qSOfB P17B = P17B.qS := by decide +kernel

/-- **`|π|` is the header and the schedule's bytes** (74,728 = 840 + 73,888). -/
theorem piLen_P17B : piLenOfB P17B = P17B.piLen := by decide +kernel

/-- **The length rule holds** for shape B's schedule. -/
theorem fsLenOK_P17B : fsLenOKB P17B = true := by decide +kernel

theorem shapeOKB_P17B : shapeOKB P17B = true := by decide +kernel

/-- The seed and header of `P17B` (`phiVars = 44`). -/
theorem seedLen_P17B : seedLen P17B = 872 ∧ hdrLen P17B = 840 := by decide

/-- **`Params17B.qS` is the schedule's count.** -/
theorem qS_eq_params17B : qSOfB P17B = Params17B.qS := by decide +kernel

/-- `qV` is within `2^16` and covers `qS · 3/2`. -/
theorem qV_ok_P17B : Params17B.qV ≤ 2 ^ 16 ∧ qSOfB P17B * 3 / 2 ≤ Params17B.qV := by decide +kernel

/-- **`P17B` is the slack ledger's row** (`Lvm6.Params17BS`, direct `P_final` `tail = 0`). -/
theorem P17B_params :
    P17B.M = Params17B.stackLog ∧ P17B.lanes = Params17B.leaf0Lanes ∧ P17B.tail = 0 ∧
    P17B.J₀ = Params17BS.stackedClaims ∧
    P17B.L₀ = Params17B.listOf (Params17BS.levels.getD 0 (0, 0, 0, 0, [])) ∧
    P17B.levels.map (fun l => (l.ht, l.fold)) =
      Params17BS.levels.map (fun l => (l.1 + l.2.1, l.2.2.1)) ∧
    P17B.levels.map (·.nOpen) = Params17BS.queries ∧ P17B.levels.map (·.lv) = Params17B.logCaps ∧
    P17B.levels.map (·.gFold) = [0, 0, 0] ∧ P17B.levels.map (·.gOod) = [0, 0, 0] ∧
    P17B.levels.map (·.gQuery) = [0, 0, 0] ∧ P17B.gRing = 0 ∧ Params17BS.oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] ∧
    P17B.gr.tail = (Params17B.groups.getD 12 (0, 0)).2 := by
  decide +kernel

/-- **Section bytes and queries of shape B**. -/
theorem sections_P17B :
    V.bytesOf (levsB P17B) (spongePartB P17B) = 8 + 3992 + 0 ∧ V.bytesOf (levsB P17B) subTB.typed = 1904 ∧
      V.bytesOf (levsB P17B) subTB.bus = 504 ∧ V.queriesOf (levsB P17B) subTB.typed = 64 ∧
      V.queriesOf (levsB P17B) subTB.bus = 1 ∧ V.noncesOf subTB.typed = 64 ∧ V.noncesOf subTB.bus = 1 ∧
      V.bytesOf (levsB P17B) (openPartB P17B) = 29480 + 22200 + 15720 ∧
      V.queriesOf (levsB P17B) (openPartB P17B) = 622 + 462 + 337 := by
  decide +kernel

/-- The read widths of shape B: 1322 reads, 1158 of 16 bytes and 164 of 8 (the nonces). -/
theorem widths_P17B :
    (V.widths (sched6B P17B)).length = 1322 ∧ (V.widths (sched6B P17B)).count 16 = 1158 ∧
      (V.widths (sched6B P17B)).count 8 = 164 := by
  decide +kernel

/-- Shape B's levels (`256 B` leaves on all 3 levels). -/
theorem levsB_P17B : levsB P17B =
    [⟨25, 0, 32, 32, 22⟩, ⟨24, 0, 32, 32, 17⟩, ⟨24, 0, 32, 32, 13⟩] := by decide +kernel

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

/-! ## The levels' arithmetic and escapes -/

section Ladder

variable (μ per : ℕ) (codes : ℕ → LevelCode)

/-- The arithmetic of the levels, the query groups' escapes below `1`, the positions' width and
the next codes' list bound. -/
def LadderArithUd : ℕ → ℕ → List Whir.Level → Prop
  | _, _, [] => True
  | i, pre, [level] => (codes i).κ + pre + level.fold = μ ∧ (codes i).R = level.logInvRate ∧
      eQueryFinal (codes i) level.queries < 1 ∧ per * ((codes i).κ + (codes i).R) ≤ 192
  | i, pre, level :: next :: rest => (codes i).κ + pre + level.fold = μ ∧
      (codes i).R = level.logInvRate ∧ eQueryUd (codes i) (codes (i + 1)) level.queries < 1 ∧
      per * ((codes i).κ + (codes i).R) ≤ 192 ∧ (codes (i + 1)).listMax ≤ 1 ∧
      LadderArithUd (i + 1) (pre + level.fold) (next :: rest)

end Ladder

section Eps

variable (codes : ℕ → LevelCode) (g : ℕ)

/-- **The largest group escape** of the levels from level `i`, the query groups discounted by the
proof of work of `g` bits (PI-GRIND; `2^-0 = 1`). -/
noncomputable def levelEpsUd : ℕ → List Whir.Level → ENNReal
  | _, [] => 0
  | i, [level] => max (eFold (codes i) level.fold)
      (max ((2 : ENNReal)⁻¹ ^ g * eQueryFinal (codes i) level.queries) eTail)
  | i, level :: next :: rest => max (max (eFold (codes i) level.fold)
      ((2 : ENNReal)⁻¹ ^ g * eQueryUd (codes i) (codes (i + 1)) level.queries))
      (levelEpsUd (i + 1) (next :: rest))

end Eps

/-- The doom at the start of the levels from `i`. -/
def LevelPreL (μ : ℕ) (codes : ℕ → LevelCode) (ℓ₀ : ℕ) (w : List E → E) :
    ℕ → ℕ → List Whir.Level → WhirStateT → List (ℕ × ℕ × Word) → Prop
  | _, _, [], _, _ => True
  | i, pre, level :: _, s, cs => LevelPre μ ℓ₀ w i (codes i) level.fold pre s cs

/-! ## A return in doom is impossible -/

/-- A specification whose program never returns in doom admits any follower's allowance. -/
def anyT {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {εmax L T : ENNReal}
    (S : Spec p Pre (fun _ _ ↦ False) εmax L T) (T' : ENNReal) :
    Spec p Pre (fun _ _ ↦ False) εmax L T' :=
  { S with retDoom := fun hl ha hD ↦ (S.post hl ha hD).elim }

/-! ## The levels -/

variable {μ ℓ₀ per c₀ n₀ g : ℕ} {dir : Bool} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal}

/-! ## The opening -/

/-- `verifyWhirUd` on a configuration with levels: the first round polynomial, then the levels. -/
theorem verifyWhirUd_eq {cfg : UdConfig} {t : E} {level : Whir.Level} {rest : List Whir.Level}
    (hc : cfg.levels = level :: rest) :
    verifyWhirUd cfg t w = (sumcheckRoundPoly 3 t none).bind fun quad ↦
      whirLevelsUd cfg.μ level.fold cfg.per cfg.c₀ cfg.n₀ cfg.grind cfg.direct w 0 (level :: rest)
        ⟨t, quad, [], []⟩ := by
  rw [verifyWhirUd, hc]
  rfl

/-! ## The stacked opening -/

/-- The batching challenge's escape: `(J − 1)·L₀ / |E|`. -/
noncomputable def eBatch (J : ℕ) (P₀ : LevelCode) : ENNReal :=
  (((J - 1) * P₀.listMax : ℕ) : ENNReal) / Fintype.card E

/-- The opening's pooled relation: the history has the `n₀` commitments, the root has the right
shape and every candidate of its word violates at least one of the claims. -/
def StackedPreUd (cfg : UdConfig) (P₀ : LevelCode) (claims : List StackClaim)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  cfg.c₀ < cfg.n₀ ∧ cs.length = cfg.n₀ ∧
    (∃ W, cs[cfg.c₀]? = some (P₀.κ + P₀.R, 2 ^ laneBits, W) ∧ WellShaped (2 ^ laneBits) W) ∧
    ∀ q ∈ Candidates cfg.μ P₀.R P₀.thr (wordOf cs cfg.c₀), ∃ c ∈ claims,
      ¬ StackClaim.Holds cfg.μ c q

/-- `dot (powersFrom acc ρ J) (l.map f)` is `Σ_t acc ρ^t f(l_t)`. -/
theorem dot_powersFrom_map {α : Type*} (ρ : E) (f : α → E) :
    ∀ (l : List α) (acc : E), dot (powersFrom acc ρ l.length) (l.map f) =
      ∑ k : Fin l.length, acc * ρ ^ (k : ℕ) * f l[k]
  | [], acc => by simp [dot, powersFrom]
  | x :: l, acc => by
    have ih := dot_powersFrom_map ρ f l (acc * ρ)
    rw [dot, foldl_add_eq, zero_add] at ih ⊢
    simp only [List.length_cons, powersFrom, List.map_cons, List.zipWith_cons_cons,
      List.sum_cons, ih, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    exact congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun k _ ↦ by
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]; ring)

/-- `dot (powers ρ J) (l.map f)` is `Σ_t ρ^t f(l_t)`. -/
theorem dot_powers_map {α : Type*} (ρ : E) (f : α → E) (l : List α) :
    dot (powers ρ l.length) (l.map f) = ∑ k : Fin l.length, ρ ^ (k : ℕ) * f l[k] := by
  rw [powers, dot_powersFrom_map]
  simp

/-- The batched weight of multiaffine claims is multiaffine. -/
theorem isMultiaffine_batched {μ : ℕ} (claims : List StackClaim)
    (hcl : ∀ c ∈ claims, IsMultiaffine μ c.1) (ρ : E) :
    IsMultiaffine μ fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point) := by
  simp only [dot_powers_map]
  exact IsMultiaffine.sum _ _ fun k _ ↦ (hcl _ (List.getElem_mem _)).const_mul _

/-- The batched claim holds exactly when the discrepancies' power combination vanishes. -/
theorem batch_iff {J N : ℕ} (A : Fin J → Fin N → E) (g : Fin N → E) (c : Fin J → E) (ρ : E) :
    (∑ j : Fin N, (∑ k : Fin J, ρ ^ (k : ℕ) * A k j) * g j = ∑ k : Fin J, ρ ^ (k : ℕ) * c k) ↔
      ∑ k : Fin J, ((∑ j : Fin N, A k j * g j) - c k) * ρ ^ (k : ℕ) = 0 := by
  have h : ∑ k : Fin J, ((∑ j : Fin N, A k j * g j) - c k) * ρ ^ (k : ℕ) =
      (∑ j : Fin N, (∑ k : Fin J, ρ ^ (k : ℕ) * A k j) * g j) -
        ∑ k : Fin J, ρ ^ (k : ℕ) * c k := by
    calc ∑ k : Fin J, ((∑ j : Fin N, A k j * g j) - c k) * ρ ^ (k : ℕ)
        = ∑ k : Fin J, (∑ j : Fin N, A k j * g j) * ρ ^ (k : ℕ) -
            ∑ k : Fin J, c k * ρ ^ (k : ℕ) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by
          refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun k _ ↦ by ring)
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h, sub_eq_zero]

open Classical in
/-- **The batching step**: at most `(J − 1)·listMax₀` challenges `ρ` let a candidate satisfy the
batched claim when every candidate violates one of the claims. -/
theorem card_batch_bad_le {μ R : ℕ} (P₀ : LevelCode) (hκ : P₀.κ = μ - laneBits)
    (hR : P₀.R = R) (hμ : laneBits ≤ μ) (claims : List StackClaim) (W₀ : Word)
    (hviol : ∀ q ∈ Candidates μ R P₀.thr W₀, ∃ c ∈ claims, ¬ StackClaim.Holds μ c q) :
    (univ.filter fun ρ : E ↦ ∃ q ∈ Candidates μ R P₀.thr W₀,
        StackClaim.Holds μ (fun point ↦ dot (powers ρ claims.length)
          (claims.map fun c ↦ c.1 point), dot (powers ρ claims.length) (claims.map (·.2))) q).card ≤
      P₀.listMax * (claims.length - 1) := by
  rcases P₀ with ⟨κ, R', h64, hκ1, hR1, thr, lM, mM, facts⟩
  simp only at hκ hR
  subst hκ hR
  set P₀ : LevelCode := ⟨μ - laneBits, R', h64, hκ1, hR1, thr, lM, mM, facts⟩
  set L := iList (rsCode (domain (μ - laneBits) R' h64) (2 ^ (μ - laneBits))) P₀.thr
    (laneWord μ R' W₀)
  -- The discrepancy of a candidate.
  let d : Column μ → Fin claims.length → E := fun q k ↦
    (∑ j : Fin (2 ^ μ), claims[k].1 (boolPoint μ j) * ofK (q.values.getD j 0)) - claims[k].2
  have hhold : ∀ ρ q, StackClaim.Holds μ (fun point ↦ dot (powers ρ claims.length)
      (claims.map fun c ↦ c.1 point), dot (powers ρ claims.length) (claims.map (·.2))) q ↔
      ∑ k : Fin claims.length, d q k * ρ ^ (k : ℕ) = 0 := by
    intro ρ q
    simp only [StackClaim.Holds, dot_powers_map]
    exact batch_iff (fun k j ↦ claims[k].1 (boolPoint μ j)) (fun j ↦ ofK (q.values.getD j 0))
      (fun k ↦ claims[k].2) ρ
  refine (Finset.card_le_card fun ρ hρ ↦ ?_).trans ((card_filter_exists_le L (fun
      (V : Fin (2 ^ laneBits) → Fin (2 ^ (μ - laneBits + R')) → E) (ρ : E) ↦
      ∃ q ∈ Candidates μ R' P₀.thr W₀, encStack μ R' q = V ∧
        ∑ k : Fin claims.length, d q k * ρ ^ (k : ℕ) = 0) (N := claims.length - 1)
      fun V _ ↦ ?_).trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    obtain ⟨q, hq, hh⟩ := hρ
    exact ⟨encStack μ R' q, mem_iList_of_candidate h64 hq, q, hq, rfl, (hhold ρ q).mp hh⟩
  · by_cases hex : ∃ q ∈ Candidates μ R' P₀.thr W₀, encStack μ R' q = V
    · obtain ⟨q₀, hq₀, rfl⟩ := hex
      obtain ⟨c, hc, hnot⟩ := hviol q₀ hq₀
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have hd : ∃ k, d q₀ k ≠ 0 := ⟨⟨k, hk⟩, by
        simp only [d, sub_ne_zero]
        exact hnot⟩
      refine (Finset.card_le_card fun ρ hρ ↦ ?_).trans (card_powerBatch_eq_zero_le (d q₀) hd)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      obtain ⟨q, -, hqV, hz⟩ := hρ
      rwa [encStack_injective hμ h64 hqV] at hz
    · refine le_trans (Finset.card_le_card (t := ∅) fun ρ hρ ↦ ?_) (by simp)
      rw [Finset.mem_filter] at hρ
      obtain ⟨q, hq, hqV, -⟩ := hρ.2
      exact absurd ⟨q, hq, hqV⟩ hex
  · exact Nat.mul_le_mul_right _ (P₀.card_iList_le _)

/-- `verifyStackedUd`: the batching challenge, then the opening. -/
theorem verifyStackedUd_eq (cfg : UdConfig) (claims : List StackClaim) :
    verifyStackedUd cfg claims = VerifierProgram.sampleChallenge.bind fun ρ ↦
      verifyWhirUd cfg (dot (powers ρ claims.length) (claims.map (·.2)))
        (fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point)) := rfl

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

/-- `C_rec`'s offset on the stack (`recSlot * 2^relay`). -/
def recOff : ℕ := pl.recSlot * 2 ^ pl.relay

/-- The stream word of `σ_leaf`. -/
def sLB : ℕ := pl.sB + 597

/-- `SP`'s selector value (`SP` is a block of `2^20` words: `2^12` rows of `2^8` sub-slots). -/
def spSel : ℕ := pl.spOff / 2 ^ 20

/-- `Y`'s first lane index (in lanes of `2^yLog` words). -/
def yIdx : ℕ := pl.yBase / 2 ^ pl.yLog

/-- `SP`'s first lane index (in lanes of `2^yLog` words). -/
def spIdx : ℕ := pl.spOff / 2 ^ pl.yLog

/-- `X`'s first lane index (in lanes of `2^xLog` words). -/
def xIdx : ℕ := pl.xBase / 2 ^ pl.xLog

/-- **The blocks `(base, words)`**: zero-midstate tree inputs (`[0, 2^21)`, half-slots `0..15`),
`SP` active window (`200·2^12` words from `2^21`), `X`, `STREAM` (`2^16` words at `45·2^16`), `Y`,
and `com` (`2^20` words at `3·2^20`). -/
def blocks : List (ℕ × ℕ) :=
  [(0, 16 * 2 ^ pl.slotLog), (pl.spOff, 200 * 2 ^ pl.yLog), (pl.xBase, 17 * 2 ^ pl.xLog),
    (pl.recOff, 2 ^ pl.relay), (pl.yBase, 25 * 2 ^ pl.yLog), (pl.comOff, 2 ^ pl.comLog)]

/-- Two blocks do not meet. -/
def Apart (a b : ℕ × ℕ) : Prop := a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

instance (a b : ℕ × ℕ) : Decidable (Apart a b) := by unfold Apart; infer_instance

/-- **The placement's interface** (42-lane Blueprint A-2, no mini-bus). -/
structure Ok : Prop where
  -- 1. alignment
  recAl : 2 ^ pl.relay ∣ pl.recOff
  spAl : 2 ^ 20 ∣ pl.spOff
  comAl : 2 ^ pl.comLog ∣ pl.comOff
  yAl : 2 ^ (pl.yLog + 5) ∣ pl.yBase
  spLaneAl : 2 ^ (pl.yLog + 5) ∣ pl.spOff
  xAl : 2 ^ (pl.xLog + pl.xGrp) ∣ pl.xBase
  -- 2. order, disjointness, bounds
  apart : pl.blocks.Pairwise Apart
  inUsed : ∀ b ∈ pl.blocks, b.1 + b.2 ≤ pl.used * 2 ^ pl.slotLog
  usedLe : pl.used ≤ pl.lanes
  lanesLe : pl.lanes * 2 ^ pl.slotLog ≤ 2 ^ pl.M
  recSlotW : pl.relay ≤ pl.slotLog
  relayLe : pl.relay ≤ pl.M
  -- 3. stream
  mFit : 17 * pl.split ≤ pl.sB
  sigFit : pl.sB + 2 ^ pl.sigLog ≤ 2 ^ pl.relay
  sigLen : 2 * 597 ≤ 2 ^ pl.sigLog
  sigAl : 2 ^ pl.sigLog ∣ pl.sB
  -- 4. sponge
  bLe : pl.B ≤ pl.split
  k1 : pl.K₁ = pl.split + 399
  k2 : pl.K₂ = pl.split + 864
  -- 5. selectors
  spSelLt : pl.spSel < 2 ^ pl.spSelBits
  spBits : pl.spSelBits + 20 = pl.M
  spLanes : pl.yLog + 8 = 20
  recSel : pl.recSlot < 2 ^ (pl.M - pl.relay)
  yLt : pl.yLog < pl.M
  yIdxFit : pl.yIdx + 25 ≤ 2 ^ (pl.M - pl.yLog)
  spIdxFit : pl.spIdx + 25 ≤ 2 ^ (pl.M - pl.yLog)
  xLe : pl.xLog + pl.xGrp ≤ pl.M
  xGrpFit : 17 ≤ 2 ^ pl.xGrp
  xSel : pl.xIdx / 2 ^ pl.xGrp < 2 ^ (pl.M - pl.xLog - pl.xGrp)

/-- **`Ok` as one Boolean** (one kernel evaluation decides an instance). -/
def okB : Bool :=
  decide (2 ^ pl.relay ∣ pl.recOff) && decide (2 ^ 20 ∣ pl.spOff) && decide (2 ^ pl.comLog ∣ pl.comOff) &&
  decide (2 ^ (pl.yLog + 5) ∣ pl.yBase) && decide (2 ^ (pl.yLog + 5) ∣ pl.spOff) &&
  decide (2 ^ (pl.xLog + pl.xGrp) ∣ pl.xBase) &&
  decide (pl.blocks.Pairwise Apart) && decide (∀ b ∈ pl.blocks, b.1 + b.2 ≤ pl.used * 2 ^ pl.slotLog) &&
  decide (pl.used ≤ pl.lanes) && decide (pl.lanes * 2 ^ pl.slotLog ≤ 2 ^ pl.M) &&
  decide (pl.relay ≤ pl.slotLog) && decide (pl.relay ≤ pl.M) &&
  decide (17 * pl.split ≤ pl.sB) && decide (pl.sB + 2 ^ pl.sigLog ≤ 2 ^ pl.relay) &&
  decide (2 * 597 ≤ 2 ^ pl.sigLog) && decide (2 ^ pl.sigLog ∣ pl.sB) &&
  decide (pl.B ≤ pl.split) && decide (pl.K₁ = pl.split + 399) && decide (pl.K₂ = pl.split + 864) &&
  decide (pl.spSel < 2 ^ pl.spSelBits) && decide (pl.spSelBits + 20 = pl.M) && decide (pl.yLog + 8 = 20) &&
  decide (pl.recSlot < 2 ^ (pl.M - pl.relay)) && decide (pl.yLog < pl.M) &&
  decide (pl.yIdx + 25 ≤ 2 ^ (pl.M - pl.yLog)) && decide (pl.spIdx + 25 ≤ 2 ^ (pl.M - pl.yLog)) &&
  decide (pl.xLog + pl.xGrp ≤ pl.M) && decide (17 ≤ 2 ^ pl.xGrp) &&
  decide (pl.xIdx / 2 ^ pl.xGrp < 2 ^ (pl.M - pl.xLog - pl.xGrp))

theorem ok_of_okB (h : pl.okB = true) : pl.Ok := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29⟩

end Place

/-! ## The deployed instance -/

/-- **The `P17` placement (Strike 2B, `M = 22`, 32 half-slots of `2^17` words, `sp_log = 12`)**:
zero-midstate tree inputs at `[0, 2^21)` (half-slots `0..15`), `SP` active at `2^21` (`200·2^12`),
`X` at `2^21 + 200·2^12 = 2848·2^10`, `STREAM` at `2^21 + 208·2^12 = 45·2^16`, `Y` at `2^21 + 224·2^12 = 736·2^12`,
`com` at `3·2^20` (half-slots `24..31`); all 32 half-slots used and hashed. -/
def place17 : Place where
  M := 22
  slotLog := 17
  lanes := 32
  used := 32
  recSlot := 45
  relay := 16
  sB := 31 * 2 ^ 11
  sigLog := 11
  spOff := 2 ^ 21
  spSelBits := 2
  comOff := 3 * 2 ^ 20
  comLog := 20
  yBase := 2 ^ 21 + 224 * 2 ^ 12
  yLog := 12
  xBase := 2 ^ 21 + 200 * 2 ^ 12
  xLog := 10
  xGrp := 5
  B := 2954
  K₁ := 3471
  K₂ := 3936
  split := 3072

theorem place17_okB : place17.okB = true := by decide +kernel

/-- **The `P17` placement meets the interface.** -/
theorem place17_ok : place17.Ok := place17.ok_of_okB place17_okB

/-- The stack offsets of Strike 2B (`M = 22`), as numbers. -/
theorem place17_offsets :
    place17.recOff = 2949120 ∧ place17.spOff = 2097152 ∧ place17.comOff = 3145728 ∧
      place17.yBase = 3014656 ∧ place17.xBase = 2916352 ∧
      place17.spSel = 2 ∧ place17.yIdx = 736 ∧ place17.spIdx = 512 ∧ place17.xIdx = 2848 ∧
      place17.sLB = 31 * 2 ^ 11 + 597 := by
  decide

/-- **A placement fits a shape**: the same stack, slots of `2^(M - fold0)` words, the leaf's lanes. -/
def Place.Fits (pl : Place) (sh : Shape) : Prop :=
  pl.M = sh.M ∧ pl.slotLog = sh.M - (sh.lvl 0).fold ∧ pl.lanes = sh.lanes ∧ pl.yLog = sh.κs

instance (pl : Place) (sh : Shape) : Decidable (pl.Fits sh) := by unfold Place.Fits; infer_instance

theorem place17_fits : place17.Fits P17 := by decide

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

/-! ## Rows on `m + 1` bits, split on the low bit -/

/-- The rows of a word on `m + 1` bits, split on the low bit (leanVM `consRows`). -/
def splitLow {m : ℕ} (Q : (Fin (m + 1) → Bool) → ι → M) : Bool × (Fin m → Bool) → ι → M :=
  fun r ↦ Q (Fin.cons r.1 r.2)

/-- Rejoin split rows (leanVM `unconsRows`). -/
def joinLow {m : ℕ} (Q : Bool × (Fin m → Bool) → ι → M) : (Fin (m + 1) → Bool) → ι → M :=
  fun u ↦ Q (u 0, Fin.tail u)

section Reindex

variable [Fintype F] [Fintype ι] {ρ ρ' : Type*} [Fintype ρ] [Fintype ρ']

/-- Reindexing the rows keeps list membership. -/
theorem comp_mem_iList (C : Submodule F (ι → F)) {A : ℕ} {O U : ρ → ι → F} (f : ρ' → ρ)
    (hU : U ∈ iList C A O) : (fun r ↦ U (f r)) ∈ iList C A (fun r ↦ O (f r)) := by
  rw [mem_iList] at hU ⊢
  obtain ⟨hcw, S, hS, hag⟩ := hU
  exact ⟨fun r ↦ hcw (f r), S, hS, fun r x hx ↦ hag (f r) x hx⟩

omit [Field F] [Fintype F] in
/-- The agreement set does not see the row order. -/
theorem agreeSet_splitLow [DecidableEq F] {m : ℕ} (O U : (Fin (m + 1) → Bool) → ι → F) :
    agreeSet (splitLow O) (splitLow U) = agreeSet O U := by
  ext x
  simp only [mem_agreeSet, splitLow]
  constructor
  · intro h u
    simpa [Fin.cons_self_tail] using h (u 0, Fin.tail u)
  · intro h r
    exact h _

end Reindex

/-! ## The fold by `m` challenges -/

/-- **The fold by `α ∈ F^m`**: bit `0` at `α 0` first, then the rest. The result has the single
row `Fin 0 → Bool`. -/
def foldAll : {m : ℕ} → (Fin m → F) → ((Fin m → Bool) → ι → F) → (Fin 0 → Bool) → ι → F
  | 0, _, O => O
  | _ + 1, α, O => foldAll (Fin.tail α) (fold (α 0) (splitLow O))

theorem foldAll_zero (α : Fin 0 → F) (O : (Fin 0 → Bool) → ι → F) : foldAll α O = O := rfl

theorem foldAll_succ {m : ℕ} (α : Fin (m + 1) → F) (O : (Fin (m + 1) → Bool) → ι → F) :
    foldAll α O = foldAll (Fin.tail α) (fold (α 0) (splitLow O)) := rfl

theorem foldAll_cons {m : ℕ} (s : F) (α : Fin m → F) (O : (Fin (m + 1) → Bool) → ι → F) :
    foldAll (Fin.cons s α : Fin (m + 1) → F) O = foldAll α (fold s (splitLow O)) := by
  rw [foldAll_succ, Fin.tail_cons, Fin.cons_zero]

omit [Field F] in
/-- `Fin.consEquiv` on constant fibres is `Fin.cons`. -/
theorem consEquiv_apply' {α : Type*} {m : ℕ} (p : α × (Fin m → α)) :
    (Fin.consEquiv fun _ : Fin (m + 1) ↦ α) p = Fin.cons p.1 p.2 := rfl

/-- The weight `eq(α, u) = Π_i (u_i ? α_i : 1 − α_i)`. -/
def eqW {m : ℕ} (α : Fin m → F) (u : Fin m → Bool) : F :=
  ∏ i, if u i then α i else 1 - α i

/-- **The fold is the eq-weighted sum** `Σ_u eq(α, u) O[u, x]` (Annex B, `def:interleaved`). -/
theorem foldAll_eq_sum : ∀ {m : ℕ} (α : Fin m → F) (O : (Fin m → Bool) → ι → F)
    (v : Fin 0 → Bool) (x : ι), foldAll α O v x = ∑ u, eqW α u * O u x
  | 0, α, O, v, x => by
    rw [foldAll_zero, Fintype.sum_unique]
    simp only [eqW, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg (O · x) (Subsingleton.elim _ _)
  | m + 1, α, O, v, x => by
    rw [foldAll_succ, foldAll_eq_sum, ← (Fin.consEquiv fun _ ↦ Bool).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [fold, splitLow, eqW, consEquiv_apply', Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.tail, ite_true, Bool.false_eq_true, ite_false]
    ring

/-! ## Counts over `α ∈ F^m` -/

section Counts

variable [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

omit [Fintype F] [DecidableEq ι] in
/-- Folding never shrinks the agreement set. -/
theorem agreeSet_subset_foldAll : ∀ {m : ℕ} (α : Fin m → F) (O U : (Fin m → Bool) → ι → F),
    agreeSet O U ⊆ agreeSet (foldAll α O) (foldAll α U)
  | 0, _, _, _ => subset_rfl
  | m + 1, α, O, U => by
    rw [foldAll_succ, foldAll_succ, ← agreeSet_splitLow]
    exact (agreeSet_subset_agreeSet_fold _ _ _).trans (agreeSet_subset_foldAll _ _ _)

omit [Fintype F] [DecidableEq ι] in
/-- Off the luck event the agreement set of the fold is that of the word. -/
theorem agreeSet_foldAll_eq {m : ℕ} {α : Fin m → F} {O U : (Fin m → Bool) → ι → F}
    (h : agreeSet (foldAll α O) (foldAll α U) ⊆ agreeSet O U) :
    agreeSet (foldAll α O) (foldAll α U) = agreeSet O U :=
  Finset.Subset.antisymm h (agreeSet_subset_foldAll α O U)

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

/-! ## Folding a list member -/

/-- **The fold of row-wise encodings is the encoding of the folded messages** (`enc` linear). -/
theorem foldAll_enc {m κ R : ℕ} (α : Fin m → E) (g : (Fin m → Bool) → (Fin κ → Bool) → E) :
    foldAll α (fun u ↦ enc κ R (g u)) = fun _ ↦ enc κ R (∑ u, eqW α u • g u) := by
  funext v x
  rw [foldAll_eq_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

/-- **The opening's fold rounds are WP-6's `foldAll`**: folding an integer-indexed lane oracle by
the challenges `l` (first challenge, low bit) is `foldAll` of its rows by `l`. -/
theorem rowsOf_foldsN_eq_foldAll {ι : Type*} :
    ∀ (m : ℕ) (l : List E), l.length = m → ∀ (O : ℕ → ι → E),
      rowsOf 0 (foldsN l O) = foldAll (fun i : Fin m ↦ l.getD i 0) (rowsOf m O)
  | 0, l, hl, O => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hl
    rfl
  | m + 1, l, hl, O => by
    obtain ⟨s, l', rfl⟩ : ∃ s l', l = s :: l' := by
      cases l with
      | nil => simp at hl
      | cons s l' => exact ⟨s, l', rfl⟩
    have hl' : l'.length = m := by simpa using hl
    have h1 : foldsN (s :: l') O = foldsN l' (foldN s O) := rfl
    rw [h1, rowsOf_foldsN_eq_foldAll m l' hl' (foldN s O), rowsOf_foldN, foldAll_succ]
    rfl

/-! ## The level-0 rows -/

/-- The root's lanes as rows indexed by six lane bits. -/
def laneRows (μ R : ℕ) (W : Word) : (Fin laneBits → Bool) → Fin (2 ^ (μ - laneBits + R)) → E :=
  fun u ↦ laneWord μ R W (bitsEquiv laneBits u)

/-- A stack's lane-wise encoding as rows indexed by six lane bits. -/
noncomputable def encRows (μ R : ℕ) (q : Column μ) :
    (Fin laneBits → Bool) → Fin (2 ^ (μ - laneBits + R)) → E :=
  fun u ↦ enc (μ - laneBits) R (blockOf q (bitsEquiv laneBits u))

/-- The fold of a stack's blocks by `α ∈ E^6`: `Σ_u eq(α, u) · block_u(q)`. -/
noncomputable def foldMsg {μ : ℕ} (α : Fin laneBits → E) (q : Column μ) :
    (Fin (μ - laneBits) → Bool) → E :=
  ∑ u, eqW α u • blockOf q (bitsEquiv laneBits u)

/-! ## The doom predicates -/

/-- Luck over `α ∈ E^m`: a column on which `O` and `U` differ agrees after the fold. -/
def FoldAllLuck {ι : Type*} [Fintype ι] {m : ℕ} (α : Fin m → E)
    (O U : (Fin m → Bool) → ι → E) : Prop :=
  ¬ agreeSet (foldAll α O) (foldAll α U) ⊆ agreeSet O U

/-- **The luck event splits by rounds**: lucky for `cons s α` is lucky at the first round or for
`α` after it. -/
theorem foldAllLuck_cons {ι : Type*} [Fintype ι] {m : ℕ} (s : E) (α : Fin m → E)
    (O U : (Fin (m + 1) → Bool) → ι → E)
    (h : FoldAllLuck (Fin.cons s α : Fin (m + 1) → E) O U) :
    ¬ agreeSet (fold s (splitLow O)) (fold s (splitLow U)) ⊆
        agreeSet (splitLow O) (splitLow U) ∨
      FoldAllLuck α (fold s (splitLow O)) (fold s (splitLow U)) := by
  simp only [FoldAllLuck] at h ⊢
  by_contra hgood
  push Not at hgood
  apply h
  rw [foldAll_cons, foldAll_cons, ← agreeSet_splitLow]
  exact hgood.2.trans hgood.1

/-! ## The extractor's facts -/

/-- The encoding rows are the candidates' encoding `encStack`, reindexed by the lane bits. -/
theorem encRows_eq {μ R : ℕ} (q : Column μ) :
    encRows μ R q = fun u ↦ encStack μ R q (bitsEquiv laneBits u) := rfl

/-- The fold of the encoding rows is the encoding of the folded blocks. -/
theorem foldAll_encRows {μ R : ℕ} (α : Fin laneBits → E) (q : Column μ) :
    foldAll α (encRows μ R q) = fun _ ↦ enc (μ - laneBits) R (foldMsg α q) :=
  foldAll_enc α _

/-! ## From the WHIR specification's doom -/

/-- `ResC`'s bookkeeping and the negation of `ResC` give the negation of `FinViol`. -/
theorem not_finViol_of_not_resC {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P : LevelCode} {ℓ pre : ℕ}
    {r : WhirStateT × List E} {res : List E} {cs : List (ℕ × ℕ × Word)}
    (hbook : res.length = 2 ^ (μ - r.1.folds.length) ∧ FinBook μ i P ℓ pre r cs)
    (h : ¬ ResC μ ℓ₀ w i P ℓ pre r res cs) :
    ¬ FinViol P (foldedW i P r cs) (runW w ℓ₀ r.1) r.1.target (resMsg res) :=
  fun hv ↦ h ⟨hbook, hv⟩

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

/-! ## Inequalities in `ENNReal` from inequalities in `ℕ` -/

theorem two_pow_cast (k : ℕ) : ((2 ^ k : ℕ) : ENNReal) = 2 ^ k := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

theorem card_E_ennreal : (Fintype.card E : ENNReal) = 2 ^ 192 := by
  rw [card_E, two_pow_cast]

/-- `N / M ≤ 2^-c` from `N · 2^c ≤ M`. -/
theorem natCast_div_le_inv_pow {N M c : ℕ} (_hM : 0 < M) (h : N * 2 ^ c ≤ M) :
    (N : ENNReal) / M ≤ (2 : ENNReal)⁻¹ ^ c := by
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
  exact_mod_cast h

/-- `A / B + C / D ≤ 2^-c` from `(A D + C B) · 2^c ≤ B D`. -/
theorem natCast_div_add_div_le {A B C D c : ℕ} (hB : 0 < B) (hD : 0 < D)
    (h : (A * D + C * B) * 2 ^ c ≤ B * D) :
    (A : ENNReal) / B + (C : ENNReal) / D ≤ (2 : ENNReal)⁻¹ ^ c := by
  have hB0 : (B : ENNReal) ≠ 0 := by exact_mod_cast hB.ne'
  have hD0 : (D : ENNReal) ≠ 0 := by exact_mod_cast hD.ne'
  have h1 : (A : ENNReal) / B = ((A * D : ℕ) : ENNReal) / ((B * D : ℕ) : ENNReal) := by
    push_cast
    exact (ENNReal.mul_div_mul_right _ _ hD0 (ENNReal.natCast_ne_top D)).symm
  have h2 : (C : ENNReal) / D = ((C * B : ℕ) : ENNReal) / ((B * D : ℕ) : ENNReal) := by
    push_cast
    rw [mul_comm (B : ENNReal) (D : ENNReal)]
    exact (ENNReal.mul_div_mul_right _ _ hB0 (ENNReal.natCast_ne_top B)).symm
  rw [h1, h2, ENNReal.div_add_div_same, ← Nat.cast_add]
  exact natCast_div_le_inv_pow (Nat.mul_pos hB hD) h

/-- `(a / n)^t = a^t / n^t` in `ENNReal`, for naturals. -/
theorem natCast_div_pow (a n t : ℕ) :
    ((a : ENNReal) / n) ^ t = ((a ^ t : ℕ) : ENNReal) / ((n ^ t : ℕ) : ENNReal) := by
  push_cast
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_pow, ENNReal.inv_pow]

theorem inv_two_pow_lt_one {c : ℕ} (hc : 0 < c) : (2 : ENNReal)⁻¹ ^ c < 1 :=
  pow_lt_one₀ (by simp) (ENNReal.inv_lt_one.mpr (by norm_num)) hc.ne'

theorem inv_two_pow_anti {a b : ℕ} (h : a ≤ b) : (2 : ENNReal)⁻¹ ^ b ≤ (2 : ENNReal)⁻¹ ^ a :=
  pow_le_pow_right_of_le_one' (by simp [ENNReal.inv_le_one]) h

/-! ## The escapes of a unique-decoding level -/

/-- **The fold escape** of a UD level from its numerator: `(2 + 2^(ℓ−1)·udMca)·2^c ≤ 2^192`. -/
theorem eFold_ud_le {κ R : ℕ} {h64 hκ hR} (ℓ c : ℕ)
    (h : (2 * 1 + 2 ^ (ℓ - 1) * udMca κ R) * 2 ^ c ≤ 2 ^ 192) :
    eFold (LevelCode.ud κ R h64 hκ hR) ℓ ≤ (2 : ENNReal)⁻¹ ^ c := by
  rw [eFold, card_E_ennreal, ← two_pow_cast 192]
  exact natCast_div_le_inv_pow (by positivity) h

/-- **The final query group** of a UD level: positions and `λ`. -/
theorem eQueryFinal_ud_le {κ R : ℕ} {h64 hκ hR} (t c : ℕ)
    (h : ((udThr κ R - 1) ^ t * 2 ^ 192 + t * (2 ^ (κ + R)) ^ t) * 2 ^ c ≤
      (2 ^ (κ + R)) ^ t * 2 ^ 192) :
    eQueryFinal (LevelCode.ud κ R h64 hκ hR) t ≤ (2 : ENNReal)⁻¹ ^ c := by
  rw [eQueryFinal, card_E_ennreal]
  simp only [LevelCode.ud_thr, LevelCode.n, LevelCode.ud_κ, LevelCode.ud_R]
  rw [natCast_div_pow, ← two_pow_cast 192]
  exact natCast_div_add_div_le (by positivity) (by positivity) h

/-- **The query group of a level with a next UD level**: positions and `λ` (`L' = 1`). -/
theorem eQueryUd_ud_le {κ R κ' R' : ℕ} {h64 hκ hR h64' hκ' hR'} (t c : ℕ)
    (h : ((udThr κ R - 1) ^ t * 2 ^ 192 + t * (2 ^ (κ + R)) ^ t) * 2 ^ c ≤
      (2 ^ (κ + R)) ^ t * 2 ^ 192) :
    eQueryUd (LevelCode.ud κ R h64 hκ hR) (LevelCode.ud κ' R' h64' hκ' hR') t ≤
      (2 : ENNReal)⁻¹ ^ c := by
  have := eQueryFinal_ud_le (h64 := h64) (hκ := hκ) (hR := hR) t c h
  rwa [eQueryUd, LevelCode.ud_listMax, mul_one, ← eQueryFinal]

/-- The tail rounds: `2/|E| ≤ 2^-191`. -/
theorem eTail_le : eTail ≤ (2 : ENNReal)⁻¹ ^ 191 := by
  rw [eTail, card_E_ennreal, ← two_pow_cast 192,
    show (2 : ENNReal) = ((2 : ℕ) : ENNReal) by norm_num]
  exact natCast_div_le_inv_pow (by positivity) (by norm_num)

/-! ## The configurations -/

/-- `C_main` at P20: `μ = 26`, levels `(6,1,311) (4,2,191) (4,3,156) (4,4,142)`, root `0` of `2`. -/
def cfgMain20 : UdConfig := ⟨26, [⟨6, 1, 311⟩, ⟨4, 2, 191⟩, ⟨4, 3, 156⟩, ⟨4, 4, 142⟩], 8, 0, 2, false, 0⟩

/-- `C_rec` at P20: `μ = 19`, one level `(6,2,191)`, final `2^13` scalars, root `1` of `2`; no direct
final check (A20). -/
def cfgRec20 : UdConfig := ⟨19, [⟨6, 2, 191⟩], 8, 1, 2, false, 0⟩

/-- `C_main` at P8: `μ = 23`, levels `(6,1,49) (4,2,30) (4,3,25) (4,4,22)`, root `0` of `2`. -/
def cfgMain8 : UdConfig := ⟨23, [⟨6, 1, 49⟩, ⟨4, 2, 30⟩, ⟨4, 3, 25⟩, ⟨4, 4, 22⟩], 8, 0, 2, false, 0⟩

/-- The UD codes of `C_main` at P20: `κ = 20, 16, 12, 8`, `R = 1, 2, 3, 4`. -/
noncomputable def codesMain20 : ℕ → LevelCode
  | 0 => LevelCode.ud 20 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 16 2 (by norm_num) (by norm_num) (by norm_num)
  | 2 => LevelCode.ud 12 3 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 8 4 (by norm_num) (by norm_num) (by norm_num)

/-- The UD code of `C_rec` at P20: `κ = 13`, `R = 2`. -/
noncomputable def codesRec20 : ℕ → LevelCode
  | 0 => LevelCode.ud 13 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 9 3 (by norm_num) (by norm_num) (by norm_num)

/-- The UD codes of `C_main` at P8: `κ = 17, 13, 9, 5`, `R = 1, 2, 3, 4`. -/
noncomputable def codesMain8 : ℕ → LevelCode
  | 0 => LevelCode.ud 17 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 13 2 (by norm_num) (by norm_num) (by norm_num)
  | 2 => LevelCode.ud 9 3 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 5 4 (by norm_num) (by norm_num) (by norm_num)

/-- The UD code of `C_rec` at P8: `κ = 11`, `R = 2`. -/
noncomputable def codesRec8 : ℕ → LevelCode
  | _ => LevelCode.ud 11 2 (by norm_num) (by norm_num) (by norm_num)

/-! ## P20: per-group bounds (A13) -/

/-- The query groups (positions and `λ`) of `C_main` at P20. -/
theorem eQuery_main20 :
    eQueryUd (codesMain20 0) (codesMain20 1) 311 ≤ (2 : ENNReal)⁻¹ ^ 129 ∧
      eQueryUd (codesMain20 1) (codesMain20 2) 191 ≤ (2 : ENNReal)⁻¹ ^ 129 ∧
      eQueryUd (codesMain20 2) (codesMain20 3) 156 ≤ (2 : ENNReal)⁻¹ ^ 129 ∧
      eQueryFinal (codesMain20 3) 142 ≤ (2 : ENNReal)⁻¹ ^ 129 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num

/-- **Fold of `C_rec`'s level 1** (S4: `κ = 9`, `R = 3`, four folds): `≤ 2^-166` per challenge. -/
theorem eFold_rec20_1 : eFold (codesRec20 1) 4 ≤ (2 : ENNReal)⁻¹ ^ 166 :=
  eFold_ud_le _ _ (by simp only [udMca, mcaUd, udThr]; norm_num)

/-- The query group of `C_rec` at P20. -/
theorem eQuery_rec20 : eQueryFinal (codesRec20 0) 191 ≤ (2 : ENNReal)⁻¹ ^ 129 :=
  eQueryFinal_ud_le _ _ (by simp only [udThr]; norm_num)

/-- **The levels' arithmetic of `C_main` at P20.** -/
theorem ladderArith_main20 :
    LadderArithUd cfgMain20.μ cfgMain20.per codesMain20 0 0 cfgMain20.levels := by
  obtain ⟨q0, q1, q2, q3⟩ := eQuery_main20
  have h := inv_two_pow_lt_one (c := 129) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain20, codesMain20], le_rfl, rfl, rfl, q1.trans_lt h, by norm_num [cfgMain20, codesMain20], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain20, codesMain20], le_rfl, rfl, rfl, q3.trans_lt h, by norm_num [cfgMain20, codesMain20]⟩

/-- **The levels' arithmetic of `C_rec` at P20.** -/
theorem ladderArith_rec20 :
    LadderArithUd cfgRec20.μ cfgRec20.per codesRec20 0 0 cfgRec20.levels :=
  ⟨rfl, rfl, eQuery_rec20.trans_lt (inv_two_pow_lt_one (by norm_num)),
    by norm_num [cfgRec20, codesRec20]⟩

/-! ## P8: the test set, `2^-20` -/

/-- The query groups of P8 (for the arithmetic). -/
theorem eQuery_P8 :
    eQueryUd (codesMain8 0) (codesMain8 1) 49 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryUd (codesMain8 1) (codesMain8 2) 30 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryUd (codesMain8 2) (codesMain8 3) 25 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesMain8 3) 22 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesRec8 0) 30 ≤ (2 : ENNReal)⁻¹ ^ 20 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_, eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num

/-- **The levels' arithmetic of `C_main` at P8.** -/
theorem ladderArith_main8 :
    LadderArithUd cfgMain8.μ cfgMain8.per codesMain8 0 0 cfgMain8.levels := by
  obtain ⟨q0, q1, q2, q3, -⟩ := eQuery_P8
  have h := inv_two_pow_lt_one (c := 20) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain8, codesMain8], le_rfl, rfl, rfl, q1.trans_lt h, by norm_num [cfgMain8, codesMain8], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain8, codesMain8], le_rfl, rfl, rfl, q3.trans_lt h, by norm_num [cfgMain8, codesMain8]⟩

/-! ## The stacked openings at lvm's parameters -/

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

/-! ## The configurations -/

/-- `C_main` at S2 P20: `μ = 24`, levels `(6,1,311) (4,2,191) (4,3,156)`, root `0` of `2`. -/
def cfgMain24 : UdConfig := ⟨24, [⟨6, 1, 311⟩, ⟨4, 2, 191⟩, ⟨4, 3, 156⟩], 8, 0, 2, false, 0⟩

/-- `C_main` at S2 P8: `μ = 23`, levels `(6,1,49) (4,2,30) (4,3,25)`, root `0` of `2`. -/
def cfgMain23 : UdConfig := ⟨23, [⟨6, 1, 49⟩, ⟨4, 2, 30⟩, ⟨4, 3, 25⟩], 8, 0, 2, false, 0⟩

/-- `C_rec` at S2 P8: `μ = 18`, one level `(6,2,30)`, final `2^12` scalars, root `1` of `2`. -/
def cfgRec18 : UdConfig := ⟨18, [⟨6, 2, 30⟩], 8, 1, 2, false, 0⟩

/-- The UD codes of `C_main` at S2 P20: `κ = 18, 14, 10`, `R = 1, 2, 3`. -/
noncomputable def codesMain24 : ℕ → LevelCode
  | 0 => LevelCode.ud 18 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 14 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 10 3 (by norm_num) (by norm_num) (by norm_num)

/-- The UD codes of `C_main` at S2 P8: `κ = 17, 13, 9`, `R = 1, 2, 3`. -/
noncomputable def codesMain23 : ℕ → LevelCode
  | 0 => LevelCode.ud 17 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 13 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 9 3 (by norm_num) (by norm_num) (by norm_num)

/-- The UD codes of `C_rec` at S2 P8: `κ = 12`, `R = 2`; level 1 (S4) `κ = 8`, `R = 3`. -/
noncomputable def codesRec18 : ℕ → LevelCode
  | 0 => LevelCode.ud 12 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 8 3 (by norm_num) (by norm_num) (by norm_num)

/-! ## P20: per-group bounds (A13) -/

/-- The query groups (positions and `λ`) of `C_main` at S2 P20. -/
theorem eQuery_main24 :
    eQueryUd (codesMain24 0) (codesMain24 1) 311 ≤ (2 : ENNReal)⁻¹ ^ 129 ∧
      eQueryUd (codesMain24 1) (codesMain24 2) 191 ≤ (2 : ENNReal)⁻¹ ^ 129 ∧
      eQueryFinal (codesMain24 2) 156 ≤ (2 : ENNReal)⁻¹ ^ 129 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryFinal_ud_le _ _ ?_⟩ <;>
    simp only [udThr] <;> norm_num

/-- **The levels' arithmetic of `C_main` at S2 P20.** -/
theorem ladderArith_main24 :
    LadderArithUd cfgMain24.μ cfgMain24.per codesMain24 0 0 cfgMain24.levels := by
  obtain ⟨q0, q1, q2⟩ := eQuery_main24
  have h := inv_two_pow_lt_one (c := 129) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain24, codesMain24], le_rfl,
    rfl, rfl, q1.trans_lt h, by norm_num [cfgMain24, codesMain24], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain24, codesMain24]⟩

/-! ## S2 P8: the test set, `2^-20` -/

/-- The query groups of S2 P8 (for the arithmetic). -/
theorem eQuery_P8s2 :
    eQueryUd (codesMain23 0) (codesMain23 1) 49 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryUd (codesMain23 1) (codesMain23 2) 30 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesMain23 2) 25 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesRec18 0) 30 ≤ (2 : ENNReal)⁻¹ ^ 20 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryFinal_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num

/-- **The levels' arithmetic of `C_main` at S2 P8.** -/
theorem ladderArith_main23 :
    LadderArithUd cfgMain23.μ cfgMain23.per codesMain23 0 0 cfgMain23.levels := by
  obtain ⟨q0, q1, q2, -⟩ := eQuery_P8s2
  have h := inv_two_pow_lt_one (c := 20) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain23, codesMain23], le_rfl,
    rfl, rfl, q1.trans_lt h, by norm_num [cfgMain23, codesMain23], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain23, codesMain23]⟩

/-- **The levels' arithmetic of `C_rec` at S2 P8.** -/
theorem ladderArith_rec18 :
    LadderArithUd cfgRec18.μ cfgRec18.per codesRec18 0 0 cfgRec18.levels :=
  ⟨rfl, rfl, eQuery_P8s2.2.2.2.trans_lt (inv_two_pow_lt_one (by norm_num)),
    by norm_num [cfgRec18, codesRec18]⟩

/-! ## The stacked openings at S2's parameters -/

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

/-- The discount turns a `2^-c` escape into `2^-(g + c)`. -/
theorem disc_le {x : ENNReal} {c : ℕ} (g : ℕ) (h : x ≤ (2 : ENNReal)⁻¹ ^ c) :
    (2 : ENNReal)⁻¹ ^ g * x ≤ (2 : ENNReal)⁻¹ ^ (g + c) := by
  rw [pow_add]; gcongr

/-! ## The configurations -/

/-- `C_main` at S2 P20 with grinding: levels `(6,1,278) (4,2,170) (4,3,139)`, `g = 14`. -/
def cfgMain24G : UdConfig := ⟨24, [⟨6, 1, 278⟩, ⟨4, 2, 170⟩, ⟨4, 3, 139⟩], 8, 0, 3, false, 14⟩

/-- `C_rec` at P20 with grinding: one level `(6,2,170)`, `g = 14`. -/
def cfgRec20G : UdConfig := ⟨19, [⟨6, 2, 170⟩, ⟨4, 3, 139⟩], 8, 1, 2, false, 14⟩

/-- `C_main` at S2 P8 with grinding: levels `(6,1,39) (4,2,24) (4,3,20)`, `g = 4`. -/
def cfgMain23G : UdConfig := ⟨23, [⟨6, 1, 39⟩, ⟨4, 2, 24⟩, ⟨4, 3, 20⟩], 8, 0, 3, false, 4⟩

/-- `C_rec` at S2 P8 with grinding: one level `(6,2,24)`, `g = 4`. -/
def cfgRec18G : UdConfig := ⟨18, [⟨6, 2, 24⟩, ⟨4, 3, 20⟩], 8, 1, 2, false, 4⟩

/-! ## P20 -/

/-- The query groups at P20 with `g = 14`: `≤ 2^-115` before the discount. -/
theorem eQuery_main24G :
    eQueryUd (codesMain24 0) (codesMain24 1) 278 ≤ (2 : ENNReal)⁻¹ ^ 115 ∧
      eQueryUd (codesMain24 1) (codesMain24 2) 170 ≤ (2 : ENNReal)⁻¹ ^ 115 ∧
      eQueryFinal (codesMain24 2) 139 ≤ (2 : ENNReal)⁻¹ ^ 115 ∧
      eQueryFinal (codesRec20 0) 170 ≤ (2 : ENNReal)⁻¹ ^ 115 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryFinal_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num

/-- The query groups of `C_rec`'s two levels at P20 with `g = 14` (S4): `≤ 2^-115` before the
discount. -/
theorem eQuery_rec20G :
    eQueryUd (codesRec20 0) (codesRec20 1) 170 ≤ (2 : ENNReal)⁻¹ ^ 115 ∧
      eQueryFinal (codesRec20 1) 139 ≤ (2 : ENNReal)⁻¹ ^ 115 :=
  ⟨eQueryUd_ud_le _ _ (by simp only [udThr]; norm_num), eQueryFinal_ud_le _ _ (by simp only [udThr]; norm_num)⟩

/-- **The levels' arithmetic of `C_main` at S2 P20 with grinding.** -/
theorem ladderArith_main24G :
    LadderArithUd cfgMain24G.μ cfgMain24G.per codesMain24 0 0 cfgMain24G.levels := by
  obtain ⟨q0, q1, q2, -⟩ := eQuery_main24G
  have h := inv_two_pow_lt_one (c := 115) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain24G, codesMain24], le_rfl,
    rfl, rfl, q1.trans_lt h, by norm_num [cfgMain24G, codesMain24], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain24G, codesMain24]⟩

/-- **The levels' arithmetic of `C_rec` at P20 with grinding.** -/
theorem ladderArith_rec20G :
    LadderArithUd cfgRec20G.μ cfgRec20G.per codesRec20 0 0 cfgRec20G.levels := by
  obtain ⟨q0, q1⟩ := eQuery_rec20G
  have h := inv_two_pow_lt_one (c := 115) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgRec20G, codesRec20], le_rfl, rfl, rfl, q1.trans_lt h,
    by norm_num [cfgRec20G, codesRec20]⟩

/-! ## P8 -/

/-- The query groups at P8 with `g = 4`: `≤ 2^-16` before the discount. -/
theorem eQuery_P8G :
    eQueryUd (codesMain23 0) (codesMain23 1) 39 ≤ (2 : ENNReal)⁻¹ ^ 16 ∧
      eQueryUd (codesMain23 1) (codesMain23 2) 24 ≤ (2 : ENNReal)⁻¹ ^ 16 ∧
      eQueryFinal (codesMain23 2) 20 ≤ (2 : ENNReal)⁻¹ ^ 16 ∧
      eQueryFinal (codesRec18 0) 24 ≤ (2 : ENNReal)⁻¹ ^ 16 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryFinal_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num

/-- The query groups of `C_rec`'s two levels at S2 P8 with `g = 4` (S4). -/
theorem eQuery_rec18G :
    eQueryUd (codesRec18 0) (codesRec18 1) 24 ≤ (2 : ENNReal)⁻¹ ^ 16 ∧
      eQueryFinal (codesRec18 1) 20 ≤ (2 : ENNReal)⁻¹ ^ 16 :=
  ⟨eQueryUd_ud_le _ _ (by simp only [udThr]; norm_num), eQueryFinal_ud_le _ _ (by simp only [udThr]; norm_num)⟩

/-- **The levels' arithmetic of `C_main` at S2 P8 with grinding.** -/
theorem ladderArith_main23G :
    LadderArithUd cfgMain23G.μ cfgMain23G.per codesMain23 0 0 cfgMain23G.levels := by
  obtain ⟨q0, q1, q2, -⟩ := eQuery_P8G
  have h := inv_two_pow_lt_one (c := 16) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain23G, codesMain23], le_rfl,
    rfl, rfl, q1.trans_lt h, by norm_num [cfgMain23G, codesMain23], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain23G, codesMain23]⟩

/-- **The levels' arithmetic of `C_rec` at S2 P8 with grinding.** -/
theorem ladderArith_rec18G :
    LadderArithUd cfgRec18G.μ cfgRec18G.per codesRec18 0 0 cfgRec18G.levels := by
  obtain ⟨q0, q1⟩ := eQuery_rec18G
  have h := inv_two_pow_lt_one (c := 16) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgRec18G, codesRec18], le_rfl, rfl, rfl, q1.trans_lt h,
    by norm_num [cfgRec18G, codesRec18]⟩

/-! ## The stacked openings -/

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirParamsG
end BroadPackedBundle0144Part1
