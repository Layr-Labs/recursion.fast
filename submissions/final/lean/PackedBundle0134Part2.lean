import PackedBundle0125
import PackedBundle0043
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import PackedBundle0078Part1
import PackedBundle0131Part1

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
