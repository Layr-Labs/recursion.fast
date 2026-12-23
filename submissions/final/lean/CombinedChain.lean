import Subfield32Good
import Lvm6WhirCommit
import Lvm6VBOod
import Lvm6PhBRing
import Lvm6MultiaffPhases
import Lvm6AsmRing
import Subfield32Spec
import Lvm6VBRing
import Lvm6PhBSpecTyF
import Lvm6VTwBMA
import Lvm6AsmSpec

section
-- CombinedCommit
-- Shape B §6.1 commit soundness (`M = 22`, `EV544-C5-232221`, zero transpose):
-- `ProgB.commitB` (`CAP(0)`, `B`, `G(0) D(43)`, `E(2)`: two independent OOD points of 22 coordinates at grind 0),
-- run after the `p_B` reads (a commit-free prefix), pins `IDBc` (`= IDB`, `L₀ = 944`, agreement `≥ 745,553 − 6`),
-- makes one commitment, and ties `(claim0B, claim1B)` to `IDBc.cands`.

set_option autoImplicit false

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
  Lvm.E2V Finset
open scoped ENNReal

/-! ## The seam with shape B's two OOD claims (`IDBc = IDB`) -/

/-- The candidates at shape B (`M = 22`). -/
abbrev candsDBc : List Ev → Set Stack := candsDB

/-- The pin at shape B (`M = 22`). -/
abbrev pinnedDBc : List Ev → Prop := pinnedDB

/-- The candidate seam at shape B (`L₀ = 840`, definitionally equal to `IDB`). -/
noncomputable abbrev IDBc : OpeningIface := IDB

/-- **The two OOD claims tie the candidates to the list** (`OpeningIface.Tied` for a pair): a list member satisfies
both `c₀` and `c₁` exactly when it is a candidate. -/
def TiedB (c0 c1 : StackClaim6) (h : List Ev) : Prop :=
  ∀ q ∈ IDBc.ball h, ((c0.Holds 22 q ∧ c1.Holds 22 q) ↔ q ∈ IDBc.cands h)

/-- `TiedB` survives extension of a pinned history. -/
theorem TiedB.append {c0 c1 : StackClaim6} {h : List Ev} (l : List Ev) (hp : IDBc.pinned h)
    (ht : TiedB c0 c1 h) : TiedB c0 c1 (h ++ l) := by
  intro q hq
  rw [IDBc.cands_append h l hp]
  exact ht q (by rwa [IDBc.ball_append h l hp] at hq)

/-- **Doom moves from the candidates to the list** with both OOD claims (the bridge before §6.5). -/
theorem TiedB.doomed_ball {c0 c1 : StackClaim6} {h : List Ev} {A : Stack → Prop} (ht : TiedB c0 c1 h)
    (hd : Doomed IDBc.cands A h) : Doomed IDBc.ball (fun q ↦ (c0.Holds 22 q ∧ c1.Holds 22 q) ∧ A q) h :=
  fun q hq ⟨h0, ha⟩ ↦ hd q ((ht q hq).1 h0) ha

/-! ## The pin's collision count (`M = 22`, `L₀ = 944`) -/

/-- The shape-B level-0 ball of a list of commitments. -/
noncomputable def ballCB (cs : List (ℕ × ℕ × Word)) : Set Stack :=
  decDB '' ↑(tupleList (domE 23 (by norm_num)) (wordE true 0 (0 + 6) 23 cs) (745553 - 6) (2 ^ 16 - 1 + 6))

theorem ballDB_ballCB (h : List Ev) : ballDB h = ballCB (commits h) := ballDB_eq h

/-- A weight's value on a stack (the left side of `Holds 22`). -/
noncomputable def evalSB (w : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ 22), w (boolPt 22 x) * algebraMap K E2 (q x)

/-- No two distinct ball members have the same values under both `w₀` and `w₁`. -/
def GoodWB2 (w0 w1 : List E2 → E2) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∀ q ∈ ballCB cs, ∀ q' ∈ ballCB cs, q ≠ q' → evalSB w0 q ≠ evalSB w0 q' ∨ evalSB w1 q ≠ evalSB w1 q'

/-- A stack's cube table on 22 bits. -/
noncomputable def tabQB (q : Stack) : (Fin 22 → Bool) → E2 := fun b ↦ algebraMap K E2 (q (bitsToNat b))

theorem boolPt_bitsB (b : Fin 22 → Bool) :
    boolPt 22 (bitsToNat b) = List.ofFn fun i : Fin 22 ↦ if b i then (1 : E2) else 0 := by
  rw [Lvm6.Whir.boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i ↦ by rw [testBit_bitsToNat])

theorem evalSB_eq_mle (u : Fin 22 → E2) (q : Stack) :
    evalSB (fun pt ↦ eqPt (List.ofFn u) pt) q = mleEval u (tabQB q) := by
  unfold evalSB
  rw [← (bitsEquiv 22).sum_comp]
  simp only [mleEval, mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [bitsEquiv_val, boolPt_bitsB, eqPt_ofFn, mul_comm]
  unfold tabQB
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases hb : b i
  · simp only [hb, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero,
      MvPolynomial.eval_X]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
      map_sub, MvPolynomial.eval_X, map_one]
    rw [CharTwo.sub_eq_add]

theorem decDB_periodic (U : Tup E2 (0 + 6)) (x : ℕ) :
    decDB U x = decDB U (bitsToNat fun i : Fin 22 ↦ x.testBit i) := by
  unfold decDB plainDecDB
  have h1 : (fun i : Fin (0 + 6) ↦ x.testBit (16 + i)) =
      (fun i : Fin (0 + 6) ↦ (bitsToNat fun j : Fin 22 ↦ x.testBit j).testBit (16 + i)) := by
    funext i
    exact (testBit_bitsToNat (fun j : Fin 22 ↦ x.testBit j) ⟨16 + i, by omega⟩).symm
  have h2 : (fun i : Fin 16 ↦ x.testBit i) =
      (fun i : Fin 16 ↦ (bitsToNat fun j : Fin 22 ↦ x.testBit j).testBit i) := by
    funext i
    exact (testBit_bitsToNat (fun j : Fin 22 ↦ x.testBit j) ⟨i, by omega⟩).symm
  rw [h1, h2]

theorem tabQB_ne {cs : List (ℕ × ℕ × Word)} {q q' : Stack} (hq : q ∈ ballCB cs) (hq' : q' ∈ ballCB cs)
    (hne : q ≠ q') : tabQB q ≠ tabQB q' := by
  obtain ⟨U, -, rfl⟩ := hq
  obtain ⟨U', -, rfl⟩ := hq'
  intro ht
  apply hne
  funext x
  rw [decDB_periodic U x, decDB_periodic U' x]
  exact (algebraMap K E2).injective (congrFun ht _)

theorem ballCB_finite (cs : List (ℕ × ℕ × Word)) : (ballCB cs).Finite :=
  Set.Finite.image _ (Finset.finite_toSet _)

theorem ballCB_card (cs : List (ℕ × ℕ × Word)) : (ballCB_finite cs).toFinset.card ≤ 944 := by
  rw [← Set.ncard_eq_toFinset_card _ (ballCB_finite cs)]
  unfold ballCB
  refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

/-- The first point of a 44-draw group (its first 22 values). -/
def lftB (u : Fin 44 → E2) : Fin 22 → E2 := fun i ↦ u ⟨i, by omega⟩

/-- The second point of a 44-draw group (its last 22 values). -/
def rgtB (u : Fin 44 → E2) : Fin 22 → E2 := fun i ↦ u ⟨22 + i, by omega⟩

theorem ofFn_lftB {z : List E2} (hz : z.length = 44) : List.ofFn (lftB (gv (k := 44) z)) = z.take 22 :=
  List.ext_getElem (by simp [hz]) fun i h1 h2 ↦ by
    simp only [List.getElem_ofFn, lftB, gv, List.getElem_take]
    rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

theorem ofFn_rgtB {z : List E2} (hz : z.length = 44) : List.ofFn (rgtB (gv (k := 44) z)) = z.drop 22 :=
  List.ext_getElem (by simp [hz]) fun i h1 h2 ↦ by
    simp only [List.getElem_ofFn, rgtB, gv, List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

/-- Independent halves: the 44-tuples whose halves satisfy `A` and `B` number at most `|A|·|B|`. -/
theorem card_halves_le (A B : (Fin 22 → E2) → Prop) [DecidablePred A] [DecidablePred B] :
    (univ.filter fun u : Fin 44 → E2 ↦ A (lftB u) ∧ B (rgtB u)).card ≤
      (univ.filter A).card * (univ.filter B).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun u ↦ (lftB u, rgtB u)) (fun u hu ↦ ?_) (fun u _ u' _ he ↦ ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    exact hu
  · funext t
    obtain ⟨t, ht⟩ := t
    by_cases h : t < 22
    · exact congrFun (congrArg Prod.fst he) ⟨t, h⟩
    · have := congrFun (congrArg Prod.snd he) ⟨t - 22, by omega⟩
      simp only [rgtB] at this
      rwa [show (⟨22 + (t - 22), by omega⟩ : Fin 44) = ⟨t, ht⟩ from Fin.ext (by simp; omega)] at this

open Classical in
/-- **The pin's bad points at shape B**: at most `C(944, 2)·(22·|E2|^21)²` of the `|E2|^44` group values. -/
theorem card_collide_leB2 (cs : List (ℕ × ℕ × Word)) :
    (univ.filter fun u : Fin 44 → E2 ↦ ¬ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs).card ≤
      Nat.choose 944 2 * (22 * Fintype.card E2 ^ 21) ^ 2 := by
  set B := (ballCB_finite cs).toFinset
  let bad : Finset Stack → Finset (Fin 44 → E2) := fun s ↦
    univ.filter fun u ↦ ∃ q ∈ s, ∃ q' ∈ s, q ≠ q' ∧ mleEval (lftB u) (tabQB q) = mleEval (lftB u) (tabQB q') ∧
      mleEval (rgtB u) (tabQB q) = mleEval (rgtB u) (tabQB q')
  have hsub : (univ.filter fun u : Fin 44 → E2 ↦ ¬ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs) ⊆ (B.powersetCard 2).biUnion bad := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodWB2, not_forall, not_or, not_not,
      exists_prop] at hu
    obtain ⟨q, hq, q', hq', hne, he0, he1⟩ := hu
    refine Finset.mem_biUnion.mpr ⟨{q, q'}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (ballCB_finite cs).mem_toFinset.mpr hq
      · rw [Finset.mem_singleton.mp hr]; exact (ballCB_finite cs).mem_toFinset.mpr hq'
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, by simp, q', by simp, hne, ?_, ?_⟩
      · rwa [evalSB_eq_mle, evalSB_eq_mle] at he0
      · rwa [evalSB_eq_mle, evalSB_eq_mle] at he1
  have hbad : ∀ s ∈ B.powersetCard 2, (bad s).card ≤ (22 * Fintype.card E2 ^ 21) ^ 2 := by
    intro s hs
    obtain ⟨hsB, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hq := (ballCB_finite cs).mem_toFinset.mp (hsB (Finset.mem_insert_self q {q'}))
    have hq' := (ballCB_finite cs).mem_toFinset.mp
      (hsB (Finset.mem_insert_of_mem (Finset.mem_singleton_self q')))
    let P : (Fin 22 → E2) → Prop := fun v ↦ mleEval v (tabQB q) = mleEval v (tabQB q')
    have hP : (univ.filter P).card ≤ 22 * Fintype.card E2 ^ 21 := card_mle_eq_le (tabQB_ne hq hq' hne)
    refine le_trans (Finset.card_le_card fun u hu ↦ ?_)
      ((card_halves_le P P).trans (by rw [sq]; exact Nat.mul_le_mul hP hP))
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨a, ha, b, hb, hab, he0, he1⟩ := hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨he0, he1⟩
    · exact ⟨he0.symm, he1.symm⟩
    · exact absurd rfl hab
  calc _ ≤ ((B.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ B.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B.powersetCard 2, (22 * Fintype.card E2 ^ 21) ^ 2 := Finset.sum_le_sum hbad
    _ = B.card.choose 2 * (22 * Fintype.card E2 ^ 21) ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ Nat.choose 944 2 * (22 * Fintype.card E2 ^ 21) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (ballCB_card cs))

/-- The OOD group's escape at shape B: `C(944, 2)·22²/2^256` (two independent points, grind 0). -/
noncomputable def eOodB2 : ℝ≥0∞ := ((Nat.choose 944 2 * 22 * 22 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)

theorem eOodB2_le : eOodB2 ≤ Lvm6.εI := by
  have e : ((25 * 2 ^ 123 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) = (25 : ℝ≥0∞) * 2⁻¹ ^ 133 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, div_eq_mul_inv,
      ENNReal.inv_pow, show (2 : ℝ≥0∞)⁻¹ ^ 256 = 2⁻¹ ^ (123 + 133) from rfl, mul_assoc,
      mul_comm ((2 : ℝ≥0∞) ^ 123), Lvm6.two_inv_pow_mul_two_pow']
  change eOodB2 ≤ (25 : ℝ≥0∞) * 2⁻¹ ^ 133
  rw [← e]
  unfold eOodB2
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  rw [Nat.choose_two_right]
  norm_num

open Classical in
theorem grpE_good_leB2 (cs : List (ℕ × ℕ × Word)) :
    grpE E2 0 43 (fun u ↦ ¬ (cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs)) ≤ eOodB2 ∨ cs.length ≠ 1 := by
  by_cases hl : cs.length = 1
  · left
    unfold grpE eOodB2
    have hn : Nat.choose 944 2 * (22 * Fintype.card E2 ^ 21) ^ 2 =
        (Nat.choose 944 2 * 22 * 22) * (2 ^ 128) ^ 42 := by rw [card_E2]; ring
    have hd : (Fintype.card E2 : ℝ≥0∞) ^ (43 + 1) = ((2 ^ 256 : ℕ) : ℝ≥0∞) * (((2 ^ 128) ^ 42 : ℕ) : ℝ≥0∞) := by
      rw [card_E2]; push_cast; ring
    calc _ ≤ ((Nat.choose 944 2 * (22 * Fintype.card E2 ^ 21) ^ 2 : ℕ) : ℝ≥0∞) /
            (Fintype.card E2 : ℝ≥0∞) ^ (43 + 1) := by
          rw [pow_zero, one_mul]
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := univ.filter fun u ↦
            ¬ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt) (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs)
            fun u hu ↦ ?_)) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact fun h ↦ hu ⟨hl, h⟩
          · exact_mod_cast card_collide_leB2 cs
      _ = _ := by
          rw [hn, hd, Nat.cast_mul]
          exact ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)
  · exact Or.inr hl

noncomputable def cGrp0B : Spec (grp6 0 43) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ ((commits h).length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB (gv (k := 44) z))) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB (gv (k := 44) z))) pt) (commits h)) ∧ z.length = 44) Lvm6.εI 0 0 :=
  ((chalE2.grpSpec 0 43 (by show 0 ≤ 64; norm_num) (fun cs ↦ cs.length = 1)
      (fun u cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
        (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs) eOodB2
      (eOodB2_le.trans_lt Lvm6.εI_lt_one)
      (fun cs hl ↦ (grpE_good_leB2 cs).resolve_right fun h ↦ h hl)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) eOodB2_le le_rfl le_rfl).traceAnd (fun z _ ↦ z.length = 44)
    (fun _ _ _ _ _ ha ↦ by
      obtain ⟨x, c, cs, -, hl, rfl⟩ := grp6_run ha
      simp [hl])

noncomputable def cGrpB : Spec (grp6 0 43) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ (commits h).length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 22) pt) (fun pt ↦ eqPt (z.drop 22) pt)
      (commits h)) Lvm6.εI 0 0 :=
  cGrp0B.mono (fun _ h ↦ h) (fun z h hp ↦ by
      obtain ⟨⟨hl, hg⟩, hz⟩ := hp
      rw [ofFn_lftB hz, ofFn_rgtB hz] at hg
      exact ⟨hl, hg⟩) le_rfl le_rfl le_rfl

/-- A read keeps an invariant of the commitments. -/
noncomputable def cReadB (P : List (ℕ × ℕ × Word) → Prop) : Spec e2Read
    (fun h ↦ P (commits h)) (fun _ h ↦ P (commits h)) Lvm6.εI 0 0 :=
  readFSpec chalE2 (εmax := Lvm6.εI) (Inv := P) (by positivity)

/-- The commitment after a commit-free prefix. -/
noncomputable def cCommitB (ht wd : ℕ) :
    Spec (VerifierProgram.readCommitment ht wd) (fun h ↦ commits h = [])
      (fun _ h ↦ (commits h).length = 1) Lvm6.εI 0 0 :=
  Spec.commitP (Pre := fun h ↦ commits h = []) (Post := fun _ h ↦ (commits h).length = 1) ht wd
    (fun h₀ W hP _ ↦ by rw [commits_app, hP]; rfl) (by positivity)

/-- The core's postcondition: one commitment, and the two claims' weights jointly separate the ball. -/
def CorePostB (c : StackClaim6 × StackClaim6) (h : List Ev) : Prop :=
  (commits h).length = 1 ∧ ∃ z0 z1 : List E2, ∃ y0 y1 : E2,
    c = ((fun pt ↦ eqPt z0 pt, y0), (fun pt ↦ eqPt z1 pt, y1)) ∧
    GoodWB2 (fun pt ↦ eqPt z0 pt) (fun pt ↦ eqPt z1 pt) (commits h)

theorem commitB_eq : ProgB.commitB = (VerifierProgram.readCommitment 23 64 >>= fun _ ↦ e2Sep >>= fun _ ↦
    grp6 0 43 >>= fun z ↦ e2Read >>= fun y ↦ e2Read >>= fun y' ↦
      (pure ((fun pt ↦ eqPt (z.take 22) pt, y), (fun pt ↦ eqPt (z.drop 22) pt, y')) :
        VerifierProgram (StackClaim6 × StackClaim6))) := rfl

noncomputable def commitCoreB :
    Spec ProgB.commitB (fun h ↦ commits h = []) CorePostB Lvm6.εI 0 0 := by
  rw [commitB_eq]
  exact (cCommitB 23 64).bind' fun _ ↦ cSep.bind' fun _ ↦ cGrpB.bind' fun z ↦
    (cReadB fun cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 22) pt) (fun pt ↦ eqPt (z.drop 22) pt)
      cs).bind' fun y ↦
    (cReadB fun cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 22) pt) (fun pt ↦ eqPt (z.drop 22) pt)
      cs).bind' fun y' ↦
    (Spec.ret (Post := CorePostB) ((fun pt ↦ eqPt (z.take 22) pt, y), (fun pt ↦ eqPt (z.drop 22) pt, y'))).mono
      (fun _ hp ↦ ⟨hp.1, z.take 22, z.drop 22, y, y', rfl, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem commitB_run {l : List Ev} {c : StackClaim6 × StackClaim6} (h : ProgB.commitB.after l = some (.ret c)) :
    ∃ (W : Word) (b x : E) (ds : List E) (y y' : E),
      l = [Ev.commit 23 64 W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']) ∧
      ds.length = 44 ∧
      c = ((fun pt ↦ eqPt ((ds.map e2OfE).take 22) pt, e2OfE y),
        (fun pt ↦ eqPt ((ds.map e2OfE).drop 22) pt, e2OfE y')) := by
  rw [commitB_eq] at h
  obtain ⟨_, l₁, r₁, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨W, rfl⟩ := readCommitment_run h1
  obtain ⟨_, l₂, r₂, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨b, rfl⟩ := e2Sep_run h2
  obtain ⟨z, l₃, r₃, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨x, c, cs, rfl, hlen, rfl⟩ := grp6_run h3
  obtain ⟨y, l₄, r₄, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨y0, rfl, rfl⟩ := e2Read_run h4
  obtain ⟨y', l₅, r₅, rfl, h5, hE⟩ := after_bind_ret hD
  obtain ⟨y1, rfl, rfl⟩ := e2Read_run h5
  obtain ⟨rfl, hc⟩ := after_ret_eq hE
  refine ⟨W, b, x, c :: cs, y0, y1, by simp, by simp [hlen], ?_⟩
  simpa using hc

theorem claimB_run {p : List Ev} (hp : commits p = []) {ht wd : ℕ} (W : Word) (b x y y' : E) (ds : List E)
    (hds : ds.length = 44) :
    claim0B (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']))) =
      (fun pt ↦ eqPt ((ds.map e2OfE).take 22) pt, e2OfE y) ∧
    claim1B (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']))) =
      (fun pt ↦ eqPt ((ds.map e2OfE).drop 22) pt, e2OfE y') ∧
    HasOodB (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']))) := by
  set L := [Ev.commit ht wd W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']) with hL
  have hf : firstCommit (p ++ L) = p.length := by
    rw [firstCommit_pre _ hp]; rfl
  have hLl : L.length = 49 := by simp [hL, hds]
  have hd3 : L.drop 3 = ds.map Ev.sample ++ [Ev.read y, Ev.read y'] := by simp [hL]
  have hd25 : L.drop 25 = (ds.map Ev.sample).drop 22 ++ [Ev.read y, Ev.read y'] := by
    rw [show 25 = 3 + 22 from rfl, ← List.drop_drop, hd3, List.drop_append_of_le_length (by simp [hds])]
  have h47 : L[47]? = some (Ev.read y) := by
    rw [hL, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hds])]
    simp [hds]
  have h48 : L[48]? = some (Ev.read y') := by
    rw [hL, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hds])]
    simp [hds]
  refine ⟨?_, ?_, ⟨by simp [hL, commits_app, hp, commits], by rw [hf, List.length_append, hLl]⟩⟩
  · unfold claim0B oodZB oodYB
    rw [hf, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, hd3,
      List.take_append_of_le_length (by simp [hds]), h47]
    simp [evVal, List.map_take, Function.comp_def]
  · unfold claim1B oodZB1 oodYB1
    rw [hf, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, hd25,
      List.take_append_of_le_length (by simp [hds]), List.take_of_length_le (by simp [hds]), h48]
    simp [evVal, List.map_drop, Function.comp_def]

/-- **T3a at shape B**: after a commit-free prefix, `commitB` pins, commits once and ties both OOD claims. -/
noncomputable def commitSpecB :
    Spec ProgB.commitB (fun h ↦ commits h = [])
      (fun c h ↦ IDBc.pinned h ∧ (commits h).length = 1 ∧ TiedB c.1 c.2 h) Lvm6.εI 0 0 :=
  (commitCoreB.traceAnd (fun c h ↦ c.1 = claim0B h ∧ c.2 = claim1B h ∧ HasOodB h)
    (fun h₀ l c hp _ ha ↦ by
      obtain ⟨W, b, x, ds, y, y', rfl, hds, rfl⟩ := commitB_run ha
      obtain ⟨h1, h2, h3⟩ := claimB_run hp W b x y y' ds hds
      exact ⟨h1.symm, h2.symm, h3⟩)).mono (fun _ h ↦ h)
    (fun c h hp ↦ by
      obtain ⟨⟨hl, z0, z1, y0, y1, hc, hg⟩, hc0, hc1, hood⟩ := hp
      have e0 : (claim0B h).1 = fun pt ↦ eqPt z0 pt := by rw [← hc0, hc]
      have e1 : (claim1B h).1 = fun pt ↦ eqPt z1 pt := by rw [← hc1, hc]
      refine ⟨⟨hood, fun q hq q' hq' ↦ ?_⟩, hl, fun q hqb ↦ ?_⟩
      · by_contra hne
        have hb := ballDB_ballCB h
        have a0 : evalSB (claim0B h).1 q = (claim0B h).2 := hq.2.1
        have a0' : evalSB (claim0B h).1 q' = (claim0B h).2 := hq'.2.1
        have a1 : evalSB (claim1B h).1 q = (claim1B h).2 := hq.2.2
        have a1' : evalSB (claim1B h).1 q' = (claim1B h).2 := hq'.2.2
        rw [e0] at a0 a0'
        rw [e1] at a1 a1'
        rcases hg q (hb ▸ hq.1) q' (hb ▸ hq'.1) hne with h0 | h1
        · exact h0 (a0.trans a0'.symm)
        · exact h1 (a1.trans a1'.symm)
      · rw [hc0, hc1]
        exact ⟨fun hh ↦ ⟨hqb, hh.1, hh.2⟩, fun hh ↦ hh.2⟩) le_rfl le_rfl le_rfl

/-- Both claims of `commitB` are multiaffine on 22 variables (any `eqPt` weight). -/
theorem commitB_ma : RetAll (fun c : StackClaim6 × StackClaim6 ↦ c.1.Multiaffine 22 ∧ c.2.Multiaffine 22)
    ProgB.commitB := by
  rw [commitB_eq]
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y' ↦ ?_) _)
  exact ⟨eqClaim_multiaffine 22 _ y, eqClaim_multiaffine 22 _ y'⟩

end Lvm6.Subfield32.Deployed

end

-- Composed specification of the shape-B program `Lvm6.Subfield32.SpecB.progB` (`M = 22`, `L₀ = 944`,
-- zero Hotwire, zero mini-bus, `rf7`: the typed sumchecks ride the sponge core, `rf6`: the Frobenius switch and the
-- one-draw batch, `εIB = 2023·2^-139`).

/-!
# `SIB`: the composed specification at shape B (`M = 22`)

* `GoodPB i pB q` (sponge relation ∧ `TStackB` at `p_B`), **`ExtB i h`** (pinned ∧ a candidate good at some `p_B` of
  `phiVarsE` entries), **`RGB h`** (a multiaffine claim on 22 variables tied to the candidates and `GWB` for it).
* `e2ReadSpec0`, `e2ReadsSpec0`, `spongePhaseRB`, `typedEndPhaseB` (`rf7`), `doomChainB`,
  `extChainB`, `restSpecB`, **`specB`**:
  `Spec (progB iB tyB x) (h = []) (b = true → ExtB (iB (hdrView P17B x)) h ∧ RGB h) εI 0 0`.
-/

set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm Lvm.E2V
open Lvm6.Ty (phiVarsE)
open scoped ENNReal

/-- The seam as a shape-indexed interface (for `JT`/`phaseSpec`). -/
noncomputable abbrev IB : Shape → OpeningIface := fun _ ↦ Lvm6.Subfield32.Deployed.IDBc

/-- The typed stack claims of an instance. -/
noncomputable def tyOf (i : ProgB.InstB) : PhB.OutB → List StackClaim6 := fun o ↦ PhB.claimsOnStackB i.Ti o

/-- The typed stack claims at every header (`progB`'s `tyC`). -/
noncomputable def tyB (iB : Hdr → ProgB.InstB) : Hdr → PhB.OutB → List StackClaim6 := fun x ↦ tyOf (iB x)

/-- **A stack good at `p_B`**: the two-half sponge relation and the typed relation of shape B. -/
def GoodPB (i : ProgB.InstB) (pB : List E2) (q : Stack) : Prop :=
  SPB.SGoodD q ∧ PhB.TStackB i.Ti i.pwA (i.pwB pB) i.acc pB q

/-- **What an accepting shape-B history gives**: pinned, and a candidate good at some `p_B`. -/
def ExtB (i : ProgB.InstB) (h : List Ev) : Prop :=
  Lvm6.Subfield32.Deployed.IDBc.pinned h ∧
    ∃ q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h, ∃ pB : List E2, pB.length = phiVarsE ∧ GoodPB i pB q

/-- **The ring/opening facts**: a multiaffine claim tied to the candidates, with the opening's facts. -/
def RGB (h : List Ev) : Prop :=
  ∃ cl : StackClaim6, cl.Multiaffine 22 ∧
    (∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h) ∧
    Lvm6.Subfield32.Deployed.GWB cl h

theorem P17B_M : P17B.M = 22 := rfl
theorem P17B_L₀ : P17B.L₀ = 944 := rfl

/-- One `E2` read keeps any predicate preserved by `Ev.read`. -/
noncomputable def e2ReadSpec0 {εmax : ℝ≥0∞} (P : List Ev → Prop)
    (hP : ∀ h x, P h → P (h ++ [Ev.read x])) :
    Spec e2Read P (fun _ h ↦ P h) εmax 0 0 :=
  (Spec.readE (Post := fun _ h ↦ P h) hP zero_le).bind' fun x ↦
    Spec.ret (Post := fun _ h ↦ P h) (e2OfE x)

/-- `n` `E2` reads return `n` values and keep any predicate preserved by `Ev.read`. -/
noncomputable def e2ReadsSpec0 {εmax : ℝ≥0∞} (P : List Ev → Prop)
    (hP : ∀ h x, P h → P (h ++ [Ev.read x])) :
    (n : ℕ) → Spec (e2Reads n) P (fun xs h ↦ xs.length = n ∧ P h) εmax 0 0
  | 0 => (Spec.ret (Post := fun xs h ↦ xs.length = 0 ∧ P h) ([] : List E2)).mono
      (fun _ hp ↦ ⟨rfl, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1 =>
    (e2ReadSpec0 P hP).bind' fun x ↦
      (e2ReadsSpec0 P hP n).bind' fun xs ↦
        (Spec.ret (Post := fun ys h ↦ ys.length = n + 1 ∧ P h) (x :: xs)).mono
          (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The pin, one commitment and both OOD claims tied** (`JT` for shape B's pair of claims). -/
def JTB (c0 c1 : StackClaim6) (h : List Ev) : Prop :=
  Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.TiedB c0 c1 h

theorem jtB_append {c0 c1 : StackClaim6} {h₀ l : List Ev} (hl : commits l = []) (h : JTB c0 c1 h₀) :
    JTB c0 c1 (h₀ ++ l) :=
  ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l h.1,
    (by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1),
    Lvm6.Subfield32.Deployed.TiedB.append l h.1 h.2.2⟩

/-- A phase's doom transfer on the candidates, framed with `JTB c₀ c₁` (`phaseSpec`'s twin). -/
noncomputable def phaseSpecB {α : Type} {p : VerifierProgram α} {Good : Stack → Prop}
    {Holds : α → Stack → Prop} (hD : DoomSpec p Good Holds) (hnc : Stmt.noCommit p)
    (c0 c1 : StackClaim6) (R : Stack → Prop) :
    Spec p (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ Good q ∧ R q) h)
      (fun out h ↦ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ Holds out q ∧ R q) h ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((hD Lvm6.Subfield32.Deployed.IDBc.cands R Lvm6.Subfield32.Deployed.IDBc.pinned Lvm6.Subfield32.Deployed.IDBc.cands_append Lvm6.Subfield32.Deployed.IDBc.pinned_sub).some.frame (JTB c0 c1)
    (fun h₀ l hr hj ↦ jtB_append (hnc h₀ l hr) hj)).mono (fun _ hp ↦ ⟨⟨hp.1.1, hp.2⟩, hp.1⟩)
    (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl

theorem jt_ofB {c0 c1 : StackClaim6} {h : List Ev} (hj : JTB c0 c1 h) : ∃ W, firstWord h = some W := by
  have h1 := hj.2.1
  unfold firstWord
  rcases hc : commits h with _ | ⟨c, cs⟩
  · rw [hc] at h1; simp at h1
  · exact ⟨c.2.2, rfl⟩

section Chain

variable (i : ProgB.InstB) (hs : PhB.StaticB i.Ti i.acc) (pB : List E2)

/-- **The sponge body with the typed riders on the candidates**, framed with `JTB c₀ c₁` (`rf7`): from doom of a
good candidate (with `R`) to doom of "the sponge claims hold, the wiring's end claim holds, `acc_A`, `R`". -/
noncomputable def spongePhaseRB (c0 c1 : StackClaim6) (R : Stack → Prop) :
    Spec SPB.spongeBodyR
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ GoodPB i pB q ∧ R q) h)
      (fun s h ↦ (s.2.xpt.length = 21 ∧ s.2.ry.length = 21 ∧
        Doomed Lvm6.Subfield32.Deployed.IDBc.cands (fun q ↦ SPB.HoldsD s.1 q ∧
          PhB.WireEndB i.Ti i.pwA (i.pwB pB) pB s.2 (PhB.toPairBS q) ∧ PhB.AccOkA i.Ti i.acc ∧ R q) h) ∧
        JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((PhB.spongeRDoomB i.Ti i.pwA (i.pwB pB) i.acc pB hs Lvm6.Subfield32.Deployed.IDBc.cands R (JTB c0 c1)
      (fun h₀ l hj ↦ Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l hj.1)
      (fun h hj ↦ Lvm6.Subfield32.Deployed.IDBc.pinned_sub h hj.1)).frame
    (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append (SPB.spongeBodyR_noCommit h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨⟨hp.1, hp.2.mono fun _ hq ↦ ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩⟩, hp.1⟩) (fun _ _ h ↦ h)
    Params17BS.eps25_le_εIB le_rfl le_rfl

/-- **The typed end on the candidates**, framed with `JTB c₀ c₁` (`rf7`): from doom of "the wiring's end claim holds,
`acc_A`, `R`" to doom of "the planes' bit claim and the typed stack claims hold, `R`". -/
noncomputable def typedEndPhaseB (c0 c1 : StackClaim6) (ro : Lvm6.Ride.RideOut) (hry : ro.ry.length = 21)
    (R : Stack → Prop) :
    Spec (PhB.typedEndB i.Ti i.pwA (i.pwB pB) i.acc pB ro)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ PhB.WireEndB i.Ti i.pwA (i.pwB pB) pB ro (PhB.toPairBS q) ∧ PhB.AccOkA i.Ti i.acc ∧ R q) h)
      (fun out h ↦ Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ (PhB.wBitOf out).Holds 22 q ∧ (∀ c ∈ tyOf i out, c.Holds 22 q) ∧ R q) h ∧ JTB c0 c1 h)
      Params17BS.εIB_enn 0 0 :=
  ((PhB.typedEndDoomB i.Ti i.pwA (i.pwB pB) i.acc pB hs ro hry Lvm6.Subfield32.Deployed.IDBc.cands R (JTB c0 c1)
      (fun h₀ l hj ↦ Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l hj.1)).frame
    (JTB c0 c1) (fun h₀ l hr hj ↦ jtB_append
      (PhB.typedEndB_nc i.Ti i.pwA (i.pwB pB) i.acc pB ro h₀ l hr) hj)).mono
    (fun _ hp ↦ ⟨hp, hp.1⟩) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl

open Classical in
/-- **No good candidate ⟹ rejection** (shape B's `doomChain`). -/
noncomputable def doomChainB (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) pB c0 c1)
      (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i pB) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn 0 0 :=
  (((spongePhaseRB i hs pB c0 c1 (fun _ ↦ True)).retInv
    (fun s ↦ ∀ c ∈ s.1.claims, c.Multiaffine 22) spongeBodyR_ma.ret).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.mono fun _ hq ↦ hq.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
  if hsc : (∀ c ∈ s.1.claims, c.Multiaffine 22) ∧ s.2.ry.length = 21 then
  (((typedEndPhaseB i hs pB c0 c1 s.2 hsc.2 (fun q ↦ SPB.HoldsD s.1 q)).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 22)
    (PhB.typedEndB_ma i.Ti i.pwA (i.pwB pB) i.acc pB s.2 22).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.2.2.mono fun _ hq ↦ ⟨hq.2.2, hq.1, hq.2.1, trivial⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 22 then
  (((phaseSpecB (ProgB.frobEndDoomB s.1.bit (PhB.wBitOf o)) (ProgB.frobEndB_nc s.1.bit (PhB.wBitOf o)) c0 c1
      (fun q ↦ (∀ c ∈ tyOf i o, c.Holds 22 q) ∧ ∀ c ∈ s.1.claims, c.Holds 22 q)).retInv
    (fun fin ↦ fin.Multiaffine 22) (ProgB.frobEndB_ma s.1.bit (PhB.wBitOf o)).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.mono fun _ hq ↦ ⟨hq.1.2, hq.2.1, hq.1.1, hq.2.2⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fin ↦
  if hfin : fin.Multiaffine 22 then
  ((Spec.require (c := (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀)
      (Post := fun _ h ↦ ((Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ fin.Holds 22 q ∧ (∀ c ∈ tyOf i o, c.Holds 22 q) ∧ ∀ c ∈ s.1.claims, c.Holds 22 q) h ∧
        JTB c0 c1 h) ∧ (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀))
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀ then
      (((ringSpecBH P17B fin (c0 :: c1 :: (s.1.claims ++ tyOf i o)) hc hfin
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | rfl | hc' | hc'
            · exact h0
            · exact h1
            · exact hsc.1 c hc'
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1, (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
        (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1) (fun h₀ l hr hj ↦
          ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1, by
            rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.2.1, hp.1.2.2.1⟩, (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.2.2.2 hp.1.1).mono
          fun q hq ↦ by
            obtain ⟨hfinH, hst⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfinH, (fun c hc' ↦ hst c (by simp [hc'])),
              fun c hc' ↦ hst c (by simp [hc'])⟩⟩, ⟨hp.1.2.1, hp.1.2.2.1⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 22 then
        (Lvm6.Subfield32.Deployed.openSpecDB cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hfin hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsc ⟨hp.2, hp.1.1.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Chain

/-! ## The good-candidate branch -/

theorem extB_append {i : ProgB.InstB} {h₀ : List Ev} (l : List Ev) (h : ExtB i h₀) : ExtB i (h₀ ++ l) :=
  ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l h.1, by rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1]; exact h.2⟩

/-- `ExtB`, one commitment, both OOD claims tied. -/
def ExtTB (i : ProgB.InstB) (c0 c1 : StackClaim6) (h : List Ev) : Prop :=
  ExtB i h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.TiedB c0 c1 h

theorem extTB_append {i : ProgB.InstB} {c0 c1 : StackClaim6} {h₀ l : List Ev} (hl : commits l = [])
    (h : ExtTB i c0 c1 h₀) : ExtTB i c0 c1 (h₀ ++ l) :=
  ⟨extB_append l h.1, by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1,
    Lvm6.Subfield32.Deployed.TiedB.append l h.1.1 h.2.2⟩

/-- A phase that commits nothing keeps `ExtTB`. -/
noncomputable def extTBSpec {α : Type} (p : VerifierProgram α) (hnc : Stmt.noCommit p) (i : ProgB.InstB)
    (c0 c1 : StackClaim6) : Spec p (ExtTB i c0 c1) (fun _ h ↦ ExtTB i c0 c1 h) Params17BS.εIB_enn 0 0 :=
  ((specTriv p).frame (ExtTB i c0 c1) fun h₀ l hr h ↦ extTB_append (hnc h₀ l hr) h).mono
    (fun _ h ↦ ⟨trivial, h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

section ChainG

variable (i : ProgB.InstB) (pB : List E2)

open Classical in
/-- **The good-candidate branch with the ring's and the opening's facts** (`extChainG`'s twin). -/
noncomputable def extChainB (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) pB c0 c1) (ExtTB i c0 c1)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  ((extTBSpec SPB.spongeBodyR SPB.spongeBodyR_noCommit i c0 c1).retInv
    (fun s ↦ ∀ c ∈ s.1.claims, c.Multiaffine 22) spongeBodyR_ma.ret).bind' fun s ↦
  if hsc : ∀ c ∈ s.1.claims, c.Multiaffine 22 then
  (((extTBSpec _ (PhB.typedEndB_nc i.Ti i.pwA (i.pwB pB) i.acc pB s.2) i c0 c1).retInv
    (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 22)
    (PhB.typedEndB_ma i.Ti i.pwA (i.pwB pB) i.acc pB s.2 22).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 22 then
  (((extTBSpec _ (ProgB.frobEndB_nc s.1.bit (PhB.wBitOf o)) i c0 c1).retInv
    (fun fin ↦ fin.Multiaffine 22) (ProgB.frobEndB_ma s.1.bit (PhB.wBitOf o)).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fin ↦
  if hfin : fin.Multiaffine 22 then
  ((Spec.require (c := (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀)
      (Post := fun _ h ↦ ExtTB i c0 c1 h ∧ (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀ then
      (((ringSpecBHU P17B fin (c0 :: c1 :: (s.1.claims ++ tyOf i o)) hc hfin
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | rfl | hc' | hc'
            · exact h0
            · exact h1
            · exact hsc c hc'
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1, (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
        (ExtTB i c0 c1) fun h₀ l hr hj ↦ extTB_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      ((Lvm6.Subfield32.Deployed.openGood_B cl).some.frame
        (fun h ↦ ExtB i h ∧ cl.Multiaffine 22 ∧
          ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l _ h ↦ ⟨extB_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨hp.2.2.1, hp.2.1, hp.1.1, fun q hq hcl ↦
          (hp.2.2.2 q hq).1 ⟨(hp.1.2 q hq hcl).2 c0 (by simp), (hp.1.2 q hq hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  else Spec.dead.mono (fun _ hp ↦ hfin hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hsc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainG

/-- **After `p_B` and the commitment**: a good candidate already (`extChainB`), or doom to rejection. -/
noncomputable def restSpecB (i : ProgB.InstB) (hs : PhB.StaticB i.Ti i.acc) (pB : List E2)
    (hpB : pB.length = phiVarsE) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    Spec (Lvm6.Subfield32.SpecB.restB i (tyOf i) pB c0 c1)
      (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ Lvm6.Subfield32.Deployed.TiedB c0 c1 h)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtTB i c0 c1)
    (fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i pB) h)) fun j ↦ ?_).mono (fun h hp ↦ ?_)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases j
    · exact (doomChainB i hs pB c0 c1 h0 h1).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact extChainB i pB c0 c1 h0 h1
  · by_cases he : ExtB i h
    · exact ⟨true, he, hp.2.1, hp.2.2⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, pB, hpB, hg⟩⟩

open Classical in
/-- **The composed specification of the shape-B program** (SIB's core), any instance map with static facts. -/
noncomputable def specB (iB : Hdr → ProgB.InstB) (x : List UInt8)
    (hs : PhB.StaticB (iB (hdrView P17B x)).Ti (iB (hdrView P17B x)).acc) :
    Spec (Lvm6.Subfield32.SpecB.progB iB (tyB iB) x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtB (iB (hdrView P17B x)) h ∧ RGB h) Params17BS.εIB_enn 0 0 :=
  ((e2ReadsSpec0 (εmax := Params17BS.εIB_enn) (fun h ↦ commits h = [])
      (fun h x hp ↦ by rw [VerifierProgram.commits_app, hp]; rfl) phiVarsE).mono
    (fun h hp ↦ by subst hp; rfl) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pB ↦
  if hpB : pB.length = phiVarsE then
    ((Lvm6.Subfield32.Deployed.commitSpecB.retInv
        (fun c ↦ c.1.Multiaffine 22 ∧ c.2.Multiaffine 22) Lvm6.Subfield32.Deployed.commitB_ma.ret).mono
      (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl).bind' fun c ↦
    if h0 : c.1.Multiaffine 22 ∧ c.2.Multiaffine 22 then
      (restSpecB (iB (hdrView P17B x)) hs pB hpB c.1 c.2 h0.1 h0.2).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl
        le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hpB hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.Subfield32.Snd
