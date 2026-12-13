-- New for H6 (shape B, helper L1e); L18s: T3a at shape B. `ProgB.commitB` (§6.1 on `levsB P17B`: `CAP(0)`, `B`,
-- `G(0) D(45)`, `E(2)`: two independent OOD points of 23 coordinates in one group at grind 0), run after the `p_B`
-- reads (a commit-free prefix), is pinned, makes one commitment and ties the pair (claim 0, claim 1) to the candidates
-- of the shape-B seam `IDBc` (ball `ballDB`, at most 1004 members; claims `claim0B`, `claim1B`). The pin's collision
-- count is `C(1004, 2)·(23·|E2|^22)²` points of `|E2|^46`: escape `C(1004, 2)·23²/2^256`.
import Lvm6WhirCommit
import Lvm6WOBOpen
import Lvm6VBOod
import Lvm6VTwBProg
import Lvm6MultiaffPhases

/-!
# `commitSpecB`

* `candsDBc`, `pinnedDBc`, **`IDBc : OpeningIface`** (the seam `IDB` with both OOD claims read at shape B's offsets),
  **`TiedB c₀ c₁ h`** (`OpeningIface.Tied` for the pair), `TiedB.append`, `TiedB.doomed_ball`.
* `ballCB`, `evalSB`, `GoodWB2`, `tabQB`, `lftB`/`rgtB`, `card_collide_leB2`, `eOodB2` (`≤ εI`), `grpE_good_leB2`.
* `commitB_run`, `claimB_run`.
* **`commitSpecB : Spec ProgB.commitB (commits h = []) (IDBc.pinned ∧ one commitment ∧ TiedB c.1 c.2) εI 0 0`**,
  `commitB_ma` (both claims are multiaffine on 23 variables).
-/

set_option autoImplicit false

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
  Lvm.E2V Finset
open scoped ENNReal

/-! ## The seam with shape B's two OOD claims -/

/-- **The candidates at shape B** (ball members satisfying both OOD claims at shape B's offsets). -/
def candsDBc (h : List Ev) : Set Stack :=
  {q | q ∈ ballDB h ∧ (claim0B h).Holds 23 q ∧ (claim1B h).Holds 23 q}

/-- **The pin at shape B.** -/
def pinnedDBc (h : List Ev) : Prop := HasOodB h ∧ (candsDBc h).Subsingleton

theorem candsDBc_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : candsDBc (h ++ l) = candsDBc h := by
  unfold candsDBc
  rw [ballDB_append hp.1, claim0B_append hp, claim1B_append hp]

/-- **The candidate seam at shape B** (`IDB` with `claim0B`, `claim1B`, `HasOodB`). -/
noncomputable def IDBc : OpeningIface where
  cands := candsDBc
  pinned := pinnedDBc
  pinned_append h l hp := ⟨hp.1.append l, by rw [candsDBc_append hp.1]; exact hp.2⟩
  pinned_sub _ hp := hp.2
  ball := ballDB
  L₀ := 1004
  ball_card h _ := ballDB_card h
  ball_append h l hp := ballDB_append hp.1.1 l
  cands_append h l hp := candsDBc_append hp.1 l
  cands_sub _ _ hq := hq.1

/-- **The two OOD claims tie the candidates to the list** (`OpeningIface.Tied` for a pair): a list member satisfies
both `c₀` and `c₁` exactly when it is a candidate. -/
def TiedB (c0 c1 : StackClaim6) (h : List Ev) : Prop :=
  ∀ q ∈ IDBc.ball h, ((c0.Holds 23 q ∧ c1.Holds 23 q) ↔ q ∈ IDBc.cands h)

/-- `TiedB` survives extension of a pinned history. -/
theorem TiedB.append {c0 c1 : StackClaim6} {h : List Ev} (l : List Ev) (hp : IDBc.pinned h)
    (ht : TiedB c0 c1 h) : TiedB c0 c1 (h ++ l) := by
  intro q hq
  rw [IDBc.cands_append h l hp]
  exact ht q (by rwa [IDBc.ball_append h l hp] at hq)

/-- **Doom moves from the candidates to the list** with both OOD claims (the bridge before §6.5). -/
theorem TiedB.doomed_ball {c0 c1 : StackClaim6} {h : List Ev} {A : Stack → Prop} (ht : TiedB c0 c1 h)
    (hd : Doomed IDBc.cands A h) : Doomed IDBc.ball (fun q ↦ (c0.Holds 23 q ∧ c1.Holds 23 q) ∧ A q) h :=
  fun q hq ⟨h0, ha⟩ ↦ hd q ((ht q hq).1 h0) ha

/-! ## The pin's collision count -/

/-- The shape-B level-0 ball of a list of commitments. -/
noncomputable def ballCB (cs : List (ℕ × ℕ × Word)) : Set Stack :=
  decDB '' ↑(tupleList (domE 24 (by norm_num)) (wordE true 0 (0 + 6) 24 cs) (1490581 - 6) (2 ^ 17 - 1 + 6))

theorem ballDB_ballCB (h : List Ev) : ballDB h = ballCB (commits h) := ballDB_eq h

/-- A weight's value on a stack (the left side of `Holds 23`). -/
noncomputable def evalSB (w : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ 23), w (boolPt 23 x) * algebraMap K E2 (q x)

/-- No two distinct ball members have the same values under both `w₀` and `w₁`. -/
def GoodWB2 (w0 w1 : List E2 → E2) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∀ q ∈ ballCB cs, ∀ q' ∈ ballCB cs, q ≠ q' → evalSB w0 q ≠ evalSB w0 q' ∨ evalSB w1 q ≠ evalSB w1 q'

/-- A stack's cube table on 23 bits. -/
noncomputable def tabQB (q : Stack) : (Fin 23 → Bool) → E2 := fun b ↦ algebraMap K E2 (q (bitsToNat b))

theorem boolPt_bitsB (b : Fin 23 → Bool) :
    boolPt 23 (bitsToNat b) = List.ofFn fun i : Fin 23 ↦ if b i then (1 : E2) else 0 := by
  rw [boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i ↦ by rw [testBit_bitsToNat])

theorem evalSB_eq_mle (u : Fin 23 → E2) (q : Stack) :
    evalSB (fun pt ↦ eqPt (List.ofFn u) pt) q = mleEval u (tabQB q) := by
  unfold evalSB
  rw [← (bitsEquiv 23).sum_comp]
  simp only [mleEval, mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [bitsEquiv_val, boolPt_bitsB, eqPt_ofFn, mul_comm]
  unfold tabQB
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases hb : b i
  · simp only [hb, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero,
      MvPolynomial.eval_X]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
      map_sub, MvPolynomial.eval_X, map_one]
    rw [CharTwo.sub_eq_add]

theorem decDB_periodic (U : Tup E2 (0 + 6)) (x : ℕ) :
    decDB U x = decDB U (bitsToNat fun i : Fin 23 ↦ x.testBit i) := by
  have e1 : (fun i : Fin (0 + 6) ↦ (bitsToNat fun i : Fin 23 ↦ x.testBit i).testBit (17 + i)) =
      fun i : Fin (0 + 6) ↦ x.testBit (17 + i) := funext fun i ↦
    testBit_bitsToNat (fun i : Fin 23 ↦ x.testBit i) (Fin.natAdd 17 i)
  have e2 : (fun i : Fin 17 ↦ (bitsToNat fun i : Fin 23 ↦ x.testBit i).testBit i) =
      fun i : Fin 17 ↦ x.testBit i := funext fun i ↦
    testBit_bitsToNat (fun i : Fin 23 ↦ x.testBit i) (Fin.castAdd 6 i)
  show _ = (lowMsgF 17 (U fun i ↦ (bitsToNat fun i : Fin 23 ↦ x.testBit i).testBit (17 + i))
    fun i ↦ (bitsToNat fun i : Fin 23 ↦ x.testBit i).testBit i).re
  rw [e1, e2]
  rfl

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

theorem ballCB_card (cs : List (ℕ × ℕ × Word)) : (ballCB_finite cs).toFinset.card ≤ 1004 := by
  rw [← Set.ncard_eq_toFinset_card _ (ballCB_finite cs)]
  unfold ballCB
  refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

/-- The first point of a 46-draw group (its first 23 values). -/
def lftB (u : Fin 46 → E2) : Fin 23 → E2 := fun i ↦ u ⟨i, by omega⟩

/-- The second point of a 46-draw group (its last 23 values). -/
def rgtB (u : Fin 46 → E2) : Fin 23 → E2 := fun i ↦ u ⟨23 + i, by omega⟩

theorem ofFn_lftB {z : List E2} (hz : z.length = 46) : List.ofFn (lftB (gv (k := 46) z)) = z.take 23 :=
  List.ext_getElem (by simp [hz]) fun i h1 h2 ↦ by
    simp only [List.getElem_ofFn, lftB, gv, List.getElem_take]
    rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

theorem ofFn_rgtB {z : List E2} (hz : z.length = 46) : List.ofFn (rgtB (gv (k := 46) z)) = z.drop 23 :=
  List.ext_getElem (by simp [hz]) fun i h1 h2 ↦ by
    simp only [List.getElem_ofFn, rgtB, gv, List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

/-- Independent halves: the 46-tuples whose halves satisfy `A` and `B` number at most `|A|·|B|`. -/
theorem card_halves_le (A B : (Fin 23 → E2) → Prop) [DecidablePred A] [DecidablePred B] :
    (univ.filter fun u : Fin 46 → E2 ↦ A (lftB u) ∧ B (rgtB u)).card ≤
      (univ.filter A).card * (univ.filter B).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun u ↦ (lftB u, rgtB u)) (fun u hu ↦ ?_) (fun u _ u' _ he ↦ ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    exact hu
  · funext t
    obtain ⟨t, ht⟩ := t
    by_cases h : t < 23
    · exact congrFun (congrArg Prod.fst he) ⟨t, h⟩
    · have := congrFun (congrArg Prod.snd he) ⟨t - 23, by omega⟩
      simp only [rgtB] at this
      rwa [show (⟨23 + (t - 23), by omega⟩ : Fin 46) = ⟨t, ht⟩ from Fin.ext (by simp; omega)] at this

open Classical in
/-- **The pin's bad points at shape B**: at most `C(1004, 2)·(23·|E2|^22)²` of the `|E2|^46` group values. -/
theorem card_collide_leB2 (cs : List (ℕ × ℕ × Word)) :
    (univ.filter fun u : Fin 46 → E2 ↦ ¬ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs).card ≤
      Nat.choose 1004 2 * (23 * Fintype.card E2 ^ 22) ^ 2 := by
  set B := (ballCB_finite cs).toFinset
  let bad : Finset Stack → Finset (Fin 46 → E2) := fun s ↦
    univ.filter fun u ↦ ∃ q ∈ s, ∃ q' ∈ s, q ≠ q' ∧ mleEval (lftB u) (tabQB q) = mleEval (lftB u) (tabQB q') ∧
      mleEval (rgtB u) (tabQB q) = mleEval (rgtB u) (tabQB q')
  have hsub : (univ.filter fun u : Fin 46 → E2 ↦ ¬ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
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
  have hbad : ∀ s ∈ B.powersetCard 2, (bad s).card ≤ (23 * Fintype.card E2 ^ 22) ^ 2 := by
    intro s hs
    obtain ⟨hsB, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hq := (ballCB_finite cs).mem_toFinset.mp (hsB (Finset.mem_insert_self q {q'}))
    have hq' := (ballCB_finite cs).mem_toFinset.mp
      (hsB (Finset.mem_insert_of_mem (Finset.mem_singleton_self q')))
    let P : (Fin 23 → E2) → Prop := fun v ↦ mleEval v (tabQB q) = mleEval v (tabQB q')
    have hP : (univ.filter P).card ≤ 23 * Fintype.card E2 ^ 22 := card_mle_eq_le (tabQB_ne hq hq' hne)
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
    _ ≤ ∑ _s ∈ B.powersetCard 2, (23 * Fintype.card E2 ^ 22) ^ 2 := Finset.sum_le_sum hbad
    _ = B.card.choose 2 * (23 * Fintype.card E2 ^ 22) ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ Nat.choose 1004 2 * (23 * Fintype.card E2 ^ 22) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (ballCB_card cs))

/-- The OOD group's escape at shape B: `C(1004, 2)·23²/2^256` (two independent points, grind 0). -/
noncomputable def eOodB2 : ℝ≥0∞ := ((Nat.choose 1004 2 * 23 * 23 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)

theorem eOodB2_le : eOodB2 ≤ 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by
  have e : ((7 * 2 ^ 125 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) = (7 : ℝ≥0∞) * 2⁻¹ ^ 131 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, div_eq_mul_inv,
      ENNReal.inv_pow, show (2 : ℝ≥0∞)⁻¹ ^ 256 = 2⁻¹ ^ (125 + 131) from rfl, mul_assoc,
      mul_comm ((2 : ℝ≥0∞) ^ 125), two_inv_pow_mul_two_pow']
  rw [← e]
  unfold eOodB2
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  rw [Nat.choose_two_right]
  norm_num

open Classical in
theorem grpE_good_leB2 (cs : List (ℕ × ℕ × Word)) :
    grpE E2 0 45 (fun u ↦ ¬ (cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs)) ≤ eOodB2 ∨ cs.length ≠ 1 := by
  by_cases hl : cs.length = 1
  · left
    unfold grpE eOodB2
    have hn : Nat.choose 1004 2 * (23 * Fintype.card E2 ^ 22) ^ 2 =
        (Nat.choose 1004 2 * 23 * 23) * (2 ^ 128) ^ 44 := by rw [card_E2]; ring
    have hd : (Fintype.card E2 : ℝ≥0∞) ^ (45 + 1) = ((2 ^ 256 : ℕ) : ℝ≥0∞) * (((2 ^ 128) ^ 44 : ℕ) : ℝ≥0∞) := by
      rw [card_E2]; push_cast; ring
    calc _ ≤ ((Nat.choose 1004 2 * (23 * Fintype.card E2 ^ 22) ^ 2 : ℕ) : ℝ≥0∞) /
            (Fintype.card E2 : ℝ≥0∞) ^ (45 + 1) := by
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

noncomputable def cGrp0B : Spec (grp6 0 45) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ ((commits h).length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB (gv (k := 46) z))) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB (gv (k := 46) z))) pt) (commits h)) ∧ z.length = 46) Lvm6.εI 0 0 :=
  ((chalE2.grpSpec 0 45 (by show 0 ≤ 64; norm_num) (fun cs ↦ cs.length = 1)
      (fun u cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
        (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs) eOodB2
      (eOodB2_le.trans_lt εI_lt_one)
      (fun cs hl ↦ (grpE_good_leB2 cs).resolve_right fun h ↦ h hl)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) eOodB2_le le_rfl le_rfl).traceAnd (fun z _ ↦ z.length = 46)
    (fun _ _ _ _ _ ha ↦ by
      obtain ⟨x, c, cs, -, hl, rfl⟩ := grp6_run ha
      simp [hl])

noncomputable def cGrpB : Spec (grp6 0 45) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ (commits h).length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 23) pt) (fun pt ↦ eqPt (z.drop 23) pt)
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

theorem commitB_eq : ProgB.commitB = (VerifierProgram.readCommitment 24 64 >>= fun _ ↦ e2Sep >>= fun _ ↦
    grp6 0 45 >>= fun z ↦ e2Read >>= fun y ↦ e2Read >>= fun y' ↦
      (pure ((fun pt ↦ eqPt (z.take 23) pt, y), (fun pt ↦ eqPt (z.drop 23) pt, y')) :
        VerifierProgram (StackClaim6 × StackClaim6))) := rfl

noncomputable def commitCoreB :
    Spec ProgB.commitB (fun h ↦ commits h = []) CorePostB Lvm6.εI 0 0 := by
  rw [commitB_eq]
  exact (cCommitB 24 64).bind' fun _ ↦ cSep.bind' fun _ ↦ cGrpB.bind' fun z ↦
    (cReadB fun cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 23) pt) (fun pt ↦ eqPt (z.drop 23) pt)
      cs).bind' fun y ↦
    (cReadB fun cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 23) pt) (fun pt ↦ eqPt (z.drop 23) pt)
      cs).bind' fun y' ↦
    (Spec.ret (Post := CorePostB) ((fun pt ↦ eqPt (z.take 23) pt, y), (fun pt ↦ eqPt (z.drop 23) pt, y'))).mono
      (fun _ hp ↦ ⟨hp.1, z.take 23, z.drop 23, y, y', rfl, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem commitB_run {l : List Ev} {c : StackClaim6 × StackClaim6} (h : ProgB.commitB.after l = some (.ret c)) :
    ∃ (W : Word) (b x : E) (ds : List E) (y y' : E),
      l = [Ev.commit 24 64 W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']) ∧
      ds.length = 46 ∧
      c = ((fun pt ↦ eqPt ((ds.map e2OfE).take 23) pt, e2OfE y),
        (fun pt ↦ eqPt ((ds.map e2OfE).drop 23) pt, e2OfE y')) := by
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
    (hds : ds.length = 46) :
    claim0B (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']))) =
      (fun pt ↦ eqPt ((ds.map e2OfE).take 23) pt, e2OfE y) ∧
    claim1B (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']))) =
      (fun pt ↦ eqPt ((ds.map e2OfE).drop 23) pt, e2OfE y') ∧
    HasOodB (p ++ ([Ev.commit ht wd W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']))) := by
  set L := [Ev.commit ht wd W, Ev.sample b, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']) with hL
  have hf : firstCommit (p ++ L) = p.length := by
    rw [firstCommit_pre _ hp]; rfl
  have hLl : L.length = 51 := by simp [hL, hds]
  have hd3 : L.drop 3 = ds.map Ev.sample ++ [Ev.read y, Ev.read y'] := by simp [hL]
  have hd26 : L.drop 26 = (ds.map Ev.sample).drop 23 ++ [Ev.read y, Ev.read y'] := by
    rw [show 26 = 3 + 23 from rfl, ← List.drop_drop, hd3, List.drop_append_of_le_length (by simp [hds])]
  have h49 : L[49]? = some (Ev.read y) := by
    rw [hL, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hds])]
    simp [hds]
  have h50 : L[50]? = some (Ev.read y') := by
    rw [hL, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hds])]
    simp [hds]
  refine ⟨?_, ?_, ⟨by simp [hL, commits_app, hp, commits], by rw [hf, List.length_append, hLl]⟩⟩
  · unfold claim0B oodZB oodYB
    rw [hf, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, hd3,
      List.take_append_of_le_length (by simp [hds]), h49]
    simp [evVal, List.map_take, Function.comp_def]
  · unfold claim1B oodZB1 oodYB1
    rw [hf, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, hd26,
      List.take_append_of_le_length (by simp [hds]), List.take_of_length_le (by simp [hds]), h50]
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

/-- Both claims of `commitB` are multiaffine on 23 variables (any `eqPt` weight). -/
theorem commitB_ma : RetAll (fun c : StackClaim6 × StackClaim6 ↦ c.1.Multiaffine 23 ∧ c.2.Multiaffine 23)
    ProgB.commitB := by
  rw [commitB_eq]
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y' ↦ ?_) _)
  exact ⟨eqClaim_multiaffine 23 _ y, eqClaim_multiaffine 23 _ y'⟩

end Lvm6.Whir
