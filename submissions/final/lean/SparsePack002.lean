import UnifiedCandidates
import UnifiedSelector

section ScopeUnifiedCommit
set_option autoImplicit false
namespace Packed674.Unified
open Lvm6
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal

open Lvm6.Inner4Ary.Whir4Ext (ε4 ε4_lt_one)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Two independent 22-coordinate evaluations pin one common decoded stack.
    The list bound follows from the shared row agreement threshold. -/
def L0_4 : ℕ := 708

def commit4 (wd : ℕ) : VerifierProgram (List StackClaim6) :=
  VerifierProgram.readCommitment 22 wd >>= fun _ =>
  draws4E2 43 >>= fun zv =>
  e2Read >>= fun y1 =>
  e2Read >>= fun y2 =>
  pure [(fun pt => eqPt (zv.take 22) pt, y1), (fun pt => eqPt (zv.drop 22) pt, y2)]

def oodZ1 (h : List Ev) : List E2 := ((h.drop (firstCommit h + 1)).take 22).map evVal
def oodZ2 (h : List Ev) : List E2 := ((h.drop (firstCommit h + 23)).take 22).map evVal
def oodY1 (h : List Ev) : E2 := (h[firstCommit h + 45]?.map evVal).getD 0
def oodY2 (h : List Ev) : E2 := (h[firstCommit h + 46]?.map evVal).getD 0

def claim0_1 (h : List Ev) : StackClaim6 := (fun pt => eqPt (oodZ1 h) pt, oodY1 h)
def claim0_2 (h : List Ev) : StackClaim6 := (fun pt => eqPt (oodZ2 h) pt, oodY2 h)

def HasOod4 (h : List Ev) : Prop := commits h ≠ [] ∧ firstCommit h + 47 ≤ h.length

theorem HasOod4.append {h : List Ev} (hp : HasOod4 h) (l : List Ev) : HasOod4 (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he => hp.1 (List.append_eq_nil_iff.mp he).1,
   by rw [firstCommit_append l hp.1, List.length_append]; have := hp.2; omega⟩

theorem claim0_1_append {h : List Ev} (hp : HasOod4 h) (l : List Ev) :
    claim0_1 (h ++ l) = claim0_1 h := by
  have hf := firstCommit_append l hp.1; have hl := hp.2
  unfold claim0_1 oodZ1 oodY1
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem claim0_2_append {h : List Ev} (hp : HasOod4 h) (l : List Ev) :
    claim0_2 (h ++ l) = claim0_2 h := by
  have hf := firstCommit_append l hp.1; have hl := hp.2
  unfold claim0_2 oodZ2 oodY2
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

/-- Candidates of a history: ball members satisfying BOTH OOD claims (`claim0_1` and `claim0_2`). -/
noncomputable def cands4 (h : List Ev) : Set Stack :=
  {q | q ∈ ball4 h ∧ (claim0_1 h).Holds 22 q ∧ (claim0_2 h).Holds 22 q}

/-- Pin predicate: both OOD answers are present and at most one candidate survives. -/
def pinned4 (h : List Ev) : Prop :=
  HasOod4 h ∧ (cands4 h).Subsingleton

theorem cands4_append {h : List Ev} (hp : HasOod4 h) (l : List Ev) :
    cands4 (h ++ l) = cands4 h := by
  unfold cands4
  rw [ball4_append hp.1 l, claim0_1_append hp l, claim0_2_append hp l]

theorem pinned4_append {h : List Ev} (hp : pinned4 h) (l : List Ev) :
    pinned4 (h ++ l) :=
  ⟨hp.1.append l, by rw [cands4_append hp.1 l]; exact hp.2⟩

/-- Weight evaluation on a 22-variable stack. -/
noncomputable def evalS22 (w : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ 22), w (boolPt 22 x) * algebraMap K E2 (q x)

noncomputable def tabQ22 (q : Stack) : (Fin 22 → Bool) → E2 :=
  fun b => algebraMap K E2 (q (bitsToNat b))

theorem boolPt_bits22 (b : Fin 22 → Bool) :
    boolPt 22 (bitsToNat b) = List.ofFn fun i : Fin 22 => if b i then (1 : E2) else 0 := by
  rw [Lvm6.Whir.boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i => by rw [testBit_bitsToNat])

theorem evalS22_eq_mle (u : Fin 22 → E2) (q : Stack) :
    evalS22 (fun pt => eqPt (List.ofFn u) pt) q = Lvm6.Whir.mleEval u (tabQ22 q) := by
  unfold evalS22
  rw [← (bitsEquiv 22).sum_comp]
  simp only [Lvm6.Whir.mleEval, Lvm6.Whir.mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bitsEquiv_val, boolPt_bits22, Lvm6.Whir.eqPt_ofFn, mul_comm]
  unfold tabQ22
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  by_cases hb : b i
  · simp only [hb, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero, MvPolynomial.eval_X]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
      map_sub, MvPolynomial.eval_X, map_one]
    rw [CharTwo.sub_eq_add]

theorem dec4_periodic (U : Tup E2 (0 + 8)) (x : ℕ) :
    dec4 U x = dec4 U (bitsToNat fun i : Fin 22 => x.testBit i) := by
  have e1 : (fun i : Fin (0 + 8) => (bitsToNat fun i : Fin 22 => x.testBit i).testBit (14 + i)) =
      fun i : Fin (0 + 8) => x.testBit (14 + i) := funext fun i =>
    testBit_bitsToNat (fun i : Fin 22 => x.testBit i) (Fin.natAdd 14 i)
  have e2 : (fun i : Fin 14 => (bitsToNat fun i : Fin 22 => x.testBit i).testBit i) =
      fun i : Fin 14 => x.testBit i := funext fun i =>
    testBit_bitsToNat (fun i : Fin 22 => x.testBit i) (Fin.castAdd 8 i)
  show _ = (lowMsgF 14 (U fun i => (bitsToNat fun i : Fin 22 => x.testBit i).testBit (14 + i))
    fun i => (bitsToNat fun i : Fin 22 => x.testBit i).testBit i).re
  rw [e1, e2]; rfl

theorem tabQ22_ne {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {q q' : Stack}
    (hq : q ∈ ballC4 cs) (hq' : q' ∈ ballC4 cs) (hne : q ≠ q') :
    tabQ22 q ≠ tabQ22 q' := by
  obtain ⟨U, -, rfl⟩ := hq
  obtain ⟨U', -, rfl⟩ := hq'
  intro ht; apply hne; funext x
  rw [dec4_periodic U x, dec4_periodic U' x]
  exact (algebraMap K E2).injective (congrFun ht (fun i : Fin 22 => x.testBit i))

/-- 2-OOD separation: no two distinct ball members agree on BOTH `u1` and `u2`. -/
def GoodW2 (u : Fin 44 → E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) : Prop :=
  let u1 : Fin 22 → E2 := fun i => u ⟨i.val, by omega⟩
  let u2 : Fin 22 → E2 := fun i => u ⟨22 + i.val, by omega⟩
  ∀ q ∈ ballC4 cs, ∀ q' ∈ ballC4 cs, q ≠ q' →
    evalS22 (fun pt => eqPt (List.ofFn u1) pt) q ≠ evalS22 (fun pt => eqPt (List.ofFn u1) pt) q' ∨
    evalS22 (fun pt => eqPt (List.ofFn u2) pt) q ≠ evalS22 (fun pt => eqPt (List.ofFn u2) pt) q'

open Classical in
theorem card_collide2_le (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    (univ.filter fun u : Fin 44 → E2 => ¬ GoodW2 u cs).card ≤
      Nat.choose L0_4 2 * (22 * 22) * Fintype.card E2 ^ 42 := by
  set B := (ballC4_finite cs).toFinset
  let split44 : (Fin 44 → E2) ≃ (Fin 22 → E2) × (Fin 22 → E2) :=
    { toFun := fun u => (fun i => u ⟨i.val, by omega⟩, fun i => u ⟨22 + i.val, by omega⟩)
      invFun := fun p i => if h : i.val < 22 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 22, by omega⟩
      left_inv := fun u => by
        funext i; dsimp only
        by_cases h : i.val < 22
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]; congr 1; apply Fin.ext; simp; omega
      right_inv := fun ⟨u1, u2⟩ => by ext i <;> simp }
  let bad : Finset Stack → Finset (Fin 44 → E2) := fun s =>
    univ.filter fun u => ∃ q ∈ s, ∃ q' ∈ s, q ≠ q' ∧
      Lvm6.Whir.mleEval (split44 u).1 (tabQ22 q) = Lvm6.Whir.mleEval (split44 u).1 (tabQ22 q') ∧
      Lvm6.Whir.mleEval (split44 u).2 (tabQ22 q) = Lvm6.Whir.mleEval (split44 u).2 (tabQ22 q')
  have hsub : (univ.filter fun u : Fin 44 → E2 => ¬ GoodW2 u cs) ⊆
      (B.powersetCard 2).biUnion bad := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodW2, not_forall, not_or, not_not,
      exists_prop] at hu
    obtain ⟨q, hq, q', hq', hne, he1, he2⟩ := hu
    refine Finset.mem_biUnion.mpr ⟨{q, q'}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (ballC4_finite cs).mem_toFinset.mpr hq
      · rw [Finset.mem_singleton.mp hr]; exact (ballC4_finite cs).mem_toFinset.mpr hq'
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, by simp, q', by simp, hne, ?_, ?_⟩
      · rwa [evalS22_eq_mle, evalS22_eq_mle] at he1
      · rwa [evalS22_eq_mle, evalS22_eq_mle] at he2
  have hbad : ∀ s ∈ B.powersetCard 2, (bad s).card ≤ 22 * 22 * Fintype.card E2 ^ 42 := by
    intro s hs
    obtain ⟨hsB, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hq := (ballC4_finite cs).mem_toFinset.mp (hsB (Finset.mem_insert_self q {q'}))
    have hq' := (ballC4_finite cs).mem_toFinset.mp
      (hsB (Finset.mem_insert_of_mem (Finset.mem_singleton_self q')))
    have h1 := Lvm6.Whir.card_mle_eq_le (tabQ22_ne hq hq' hne)
    set S1 := univ.filter fun v : Fin 22 → E2 => Lvm6.Whir.mleEval v (tabQ22 q) = Lvm6.Whir.mleEval v (tabQ22 q')
    have hinj : (bad {q, q'}).card ≤ (S1 ×ˢ S1).card := by
      refine Finset.card_le_card_of_injOn split44 (fun u hu => ?_) split44.injective.injOn
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, bad] at hu
      obtain ⟨a, ha, b, hb, hab, he1, he2⟩ := hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, S1]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨he1, he2⟩
      · exact ⟨he1.symm, he2.symm⟩
      · exact absurd rfl hab
    rw [Finset.card_product] at hinj
    calc (bad {q, q'}).card ≤ S1.card * S1.card := hinj
      _ ≤ (22 * Fintype.card E2 ^ 21) * (22 * Fintype.card E2 ^ 21) := Nat.mul_le_mul h1 h1
      _ = 22 * 22 * Fintype.card E2 ^ 42 := by ring
  calc _ ≤ ((B.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ B.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B.powersetCard 2, 22 * 22 * Fintype.card E2 ^ 42 := Finset.sum_le_sum hbad
    _ = B.card.choose 2 * (22 * 22 * Fintype.card E2 ^ 42) := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ Nat.choose L0_4 2 * (22 * 22 * Fintype.card E2 ^ 42) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (ballC4_card cs))
    _ = _ := by ring

noncomputable def eOod4_0 : ℝ≥0∞ :=
  ((Nat.choose L0_4 2 * (22 * 22) : ℕ) : ℝ≥0∞) / ((Fintype.card E2 : ℝ≥0∞) ^ 2)

theorem eOod4_0_le : eOod4_0 ≤ ε4 := by
  unfold eOod4_0 ε4 LogCapProfile.εIB_enn profile4_120 epsIBNum4_120
  rw [card_E2, show ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ 2 = (2 : ℝ≥0∞) ^ 256 by norm_num,
    div_eq_mul_inv, ENNReal.inv_pow]
  have h1 : (2 : ℝ≥0∞)⁻¹ ^ 256 = (2 : ℝ≥0∞)⁻¹ ^ 117 * (2 : ℝ≥0∞)⁻¹ ^ 139 := by ring
  rw [h1, ← mul_assoc]
  gcongr
  have hnum : Nat.choose L0_4 2 * (22 * 22) ≤ 1895 * 2 ^ 117 := by
    unfold L0_4; decide +kernel
  have hcast : ((Nat.choose L0_4 2 * (22 * 22) : ℕ) : ℝ≥0∞) ≤ ((1895 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 117 := by
    have h0 : ((Nat.choose L0_4 2 * (22 * 22) : ℕ) : ℝ≥0∞) ≤ ((1895 * 2 ^ 117 : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr hnum
    rw [show ((1895 * 2 ^ 117 : ℕ) : ℝ≥0∞) = ((1895 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 117 by
      rw [Nat.cast_mul, Nat.cast_pow]; simp only [Nat.cast_ofNat]] at h0
    exact h0
  calc ((Nat.choose L0_4 2 * (22 * 22) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 117
      ≤ (((1895 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 117) * (2 : ℝ≥0∞)⁻¹ ^ 117 := by gcongr
    _ = ((1895 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 117 * (2 : ℝ≥0∞)⁻¹ ^ 117) := by ring
    _ = ((1895 : ℕ) : ℝ≥0∞) := by rw [two_pow_mul_inv_pow, mul_one]

theorem eOod4_0_lt_one : eOod4_0 < 1 := eOod4_0_le.trans_lt ε4_lt_one

open Classical in
theorem grpTE_goodW2_le (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    grpTE E2 (2 ^ 64) 43 (fun u => ¬ GoodW2 u cs) ≤ eOod4_0 := by
  rw [grpTE_eq]
  have hthr : thrP (2 ^ 64) = 1 := by
    unfold thrP
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_self (pow_ne_zero 64 two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hne : (Fintype.card E2 : ℝ≥0∞) ≠ 0 := by rw [card_E2]; positivity
  have hnt : (Fintype.card E2 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc thrP (2 ^ 64) * (((univ.filter fun u : Fin (43 + 1) → E2 => ¬ GoodW2 u cs).card : ℝ≥0∞) /
          (Fintype.card E2 : ℝ≥0∞) ^ (43 + 1))
      = ((univ.filter fun u : Fin 44 → E2 => ¬ GoodW2 u cs).card : ℝ≥0∞) /
          (Fintype.card E2 : ℝ≥0∞) ^ 44 := by rw [hthr, one_mul]
    _ ≤ ((Nat.choose L0_4 2 * (22 * 22) * Fintype.card E2 ^ 42 : ℕ) : ℝ≥0∞) /
          (Fintype.card E2 : ℝ≥0∞) ^ 44 := by
        gcongr; exact_mod_cast card_collide2_le cs
    _ = ((Nat.choose L0_4 2 * (22 * 22) : ℕ) : ℝ≥0∞) * (Fintype.card E2 : ℝ≥0∞) ^ 42 /
          ((Fintype.card E2 : ℝ≥0∞) ^ 2 * (Fintype.card E2 : ℝ≥0∞) ^ 42) := by
        push_cast; congr 1; ring
    _ = eOod4_0 := by
        unfold eOod4_0
        rw [ENNReal.mul_div_mul_right _ _ (pow_ne_zero 42 hne) (ENNReal.pow_ne_top hnt)]

theorem commit4_run {wd : ℕ} {l : List Ev} {c0 : List StackClaim6}
    (h : (commit4 wd).after l = some (.ret c0)) :
    ∃ (W : LeanVM.Protocol.Compile.Word) (cs : List E) (y1 y2 : E),
      l = [Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2] ∧
      cs.length = 44 ∧
      c0 = [(fun pt => eqPt ((cs.map e2OfE).take 22) pt, e2OfE y1),
            (fun pt => eqPt ((cs.map e2OfE).drop 22) pt, e2OfE y2)] := by
  unfold commit4 at h
  rw [draws4E2_eq_drawN] at h
  obtain ⟨_, l1, r1, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨W, rfl⟩ := readCommitment_run h1
  obtain ⟨zv, l2, r2, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨cs, l2', hcs, rfl, h2'⟩ := drawN_run 44 l2 h2
  obtain ⟨rfl, hzv⟩ := after_ret_eq h2'
  injection hzv with hzv
  subst hzv
  obtain ⟨y1, l3, r3, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨y1', rfl, rfl⟩ := e2Read_run h3
  obtain ⟨y2, l4, r4, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨y2', rfl, rfl⟩ := e2Read_run h4
  obtain ⟨rfl, hc0⟩ := after_ret_eq hD
  injection hc0 with hc0
  refine ⟨W, cs, y1', y2', by simp, hcs, hc0⟩

theorem claim0_4_run {wd : ℕ} (W : LeanVM.Protocol.Compile.Word) (cs : List E) (y1 y2 : E) (hcs : cs.length = 44) :
    let h := [Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]
    HasOod4 h ∧
    claim0_1 h = (fun pt => eqPt ((cs.map e2OfE).take 22) pt, e2OfE y1) ∧
    claim0_2 h = (fun pt => eqPt ((cs.map e2OfE).drop 22) pt, e2OfE y2) ∧
    oodZ1 h = (cs.map e2OfE).take 22 ∧
    oodZ2 h = (cs.map e2OfE).drop 22 := by
  dsimp only
  have hf : firstCommit ([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]) = 0 := rfl
  have hz1 : ((([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]).drop 1).take 22).map evVal =
      (cs.map e2OfE).take 22 := by
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    rw [List.take_append_of_le_length (by simp [hcs]), List.map_take, List.map_map]; rfl
  have hz2 : ((([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]).drop 23).take 22).map evVal =
      (cs.map e2OfE).drop 22 := by
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons]
    rw [List.drop_append_of_le_length (by simp [hcs]), List.take_append_of_le_length (by simp [hcs]),
      List.take_of_length_le (by simp [hcs]), List.map_drop, List.map_map]; rfl
  have hy1 : (([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2])[0 + 45]?.map evVal).getD 0 = e2OfE y1 := by
    rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hcs])]
    simp [hcs, evVal]
  have hy2 : (([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2])[0 + 46]?.map evVal).getD 0 = e2OfE y2 := by
    rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hcs])]
    simp [hcs, evVal]
  refine ⟨⟨by simp [commits], by rw [hf]; simp [hcs]⟩, ?_, ?_, ?_, ?_⟩
  · unfold claim0_1 oodZ1 oodY1; rw [hf, hz1, hy1]
  · unfold claim0_2 oodZ2 oodY2; rw [hf, hz2, hy2]
  · unfold oodZ1; rw [hf, hz1]
  · unfold oodZ2; rw [hf, hz2]

theorem multiaffine_eqPt22 (a : List E2) (ha : a.length = 22) (v : E2) :
    StackClaim6.Multiaffine 22 (fun pt => eqPt a pt, v) := by
  intro pt hpt
  rw [← (bitsEquiv 22).sum_comp]
  have heq : ∀ b : Fin 22 → Bool,
      eqPt a (boolPt 22 (bitsEquiv 22 b)) * eqPt (boolPt 22 (bitsEquiv 22 b)) pt =
        eqPt a (List.ofFn fun i : Fin 22 => if b i then (1 : E2) else 0) *
          eqPt (List.ofFn fun i : Fin 22 => if b i then (1 : E2) else 0) pt := fun b => by
    rw [bitsEquiv_val, boolPt_bits22]
  have h1 : ∀ (x y : Fin 22 → E2), eqPt (List.ofFn x) (List.ofFn y) =
      ∑ b : Fin 22 → Bool, eqPt (List.ofFn x) (List.ofFn fun i => if b i then (1 : E2) else 0) *
        eqPt (List.ofFn fun i => if b i then (1 : E2) else 0) (List.ofFn y) := fun x y => by
    simp only [Lvm6.eqPt_ofFn]
    have hbit : ∀ b : Fin 22 → Bool, (fun i : Fin 22 => if b i then (1 : E2) else 0) = Lvm6.Ring.bitV b :=
      fun _ => rfl
    simp only [hbit]
    have hm := Lvm6.Ring.sum_eqP_mul_eqP x y
    exact hm.symm
  obtain ⟨xa, rfl⟩ : ∃ xa : Fin 22 → E2, a = List.ofFn xa :=
    ⟨fun i => a[i.val]'(by omega), List.ext_getElem (by simp [ha]) fun i h1 h2 => by simp only [List.getElem_ofFn]⟩
  obtain ⟨xp, rfl⟩ : ∃ xp : Fin 22 → E2, pt = List.ofFn xp :=
    ⟨fun i => pt[i.val]'(by omega), List.ext_getElem (by simp [hpt]) fun i h1 h2 => by simp only [List.getElem_ofFn]⟩
  dsimp only
  rw [h1 xa xp]
  exact Finset.sum_congr rfl fun b _ => (heq b).symm

theorem multiaffine_sum22 {ι : Type} (s : Finset ι) (a : ι → E2) (p : ι → List E2)
    (hp : ∀ i ∈ s, (p i).length = 22) (v : E2) :
    StackClaim6.Multiaffine 22 (fun pt => ∑ i ∈ s, a i * eqPt (p i) pt, v) := by
  intro pt hpt
  have hterm : ∀ i ∈ s, a i * eqPt (p i) pt =
      ∑ x : Fin (2 ^ 22), (a i * eqPt (p i) (boolPt 22 x)) * eqPt (boolPt 22 x) pt := fun i hi => by
    have hm : eqPt (p i) pt = ∑ x : Fin (2 ^ 22), eqPt (p i) (boolPt 22 x) * eqPt (boolPt 22 x) pt :=
      multiaffine_eqPt22 (p i) (hp i hi) 0 pt hpt
    rw [hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  dsimp only
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]

/-- Helper: `e2Read` preserves any `Inv (commits h)` at `εmax = ε4`. -/
noncomputable def e2ReadInvSpec (Inv : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) → Prop) :
    Spec e2Read (fun h => Inv (commits h)) (fun _ h => Inv (commits h)) ε4 0 0 :=
  (readFSpec chalE2T.toChalIface (Inv := Inv) (εmax := ε4) zero_le).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- **Soundness of 4-ary 2-OOD commit (`commitSpec4`)**: reaches `pinned4` (`|cands4| ≤ 1`) with
`c0 = [claim0_1 h, claim0_2 h]`, `(commits h).length = 1`, and multiaffine OOD claims, at `ε4, L = 0, T = 0`! -/
noncomputable def commitSpec4 (wd : ℕ) :
    Spec (commit4 wd) (fun h => h = [])
      (fun c0 h => (commits h).length = 1 ∧ pinned4 h ∧ c0 = [claim0_1 h, claim0_2 h] ∧
        ∀ c ∈ c0, c.Multiaffine 22) ε4 0 0 := by
  have hInner : Spec (commit4 wd) (fun h => h = [])
      (fun c0 h => (commits h).length = 1 ∧
        ∃ zv : List E2, zv.length = 44 ∧ GoodW2 (gv zv) (commits h) ∧
          ∃ y1 y2 : E2, c0 = [(fun pt => eqPt (zv.take 22) pt, y1), (fun pt => eqPt (zv.drop 22) pt, y2)])
      ε4 0 0 := by
    unfold commit4
    refine (Spec.commitP (Post := fun _ h => (commits h).length = 1) (T := eOod4_0) 22 wd
      (fun h₀ W hP _ => by subst hP; simp [commits]) eOod4_0_le).bind' fun _ => ?_
    refine (((draws4E2Spec 43 (fun cs => cs.length = 1)
      (fun u cs => cs.length = 1 ∧ GoodW2 u cs) eOod4_0 eOod4_0_lt_one fun cs hI =>
        (grpTE_mono E2 fun u hu h => hu ⟨hI, h⟩).trans (grpTE_goodW2_le cs)).traceAnd
      (fun zv _ => zv.length = 44)
      (fun _ l zv _ _ ha => by
        rw [draws4E2_eq_drawN] at ha
        obtain ⟨cs, _, hcs, _, hr⟩ := drawN_run 44 l ha
        obtain ⟨_, hzv⟩ := after_ret_eq hr
        have hEq : zv = cs.map e2OfE := by simpa using hzv
        simp [hEq, hcs])).mono
      (fun _ h => h) (fun _ _ h => h) eOod4_0_le le_rfl le_rfl).bind' fun zv => ?_
    refine (e2ReadInvSpec (fun cs => (cs.length = 1 ∧ GoodW2 (gv zv) cs) ∧ zv.length = 44)).bind' fun y1 => ?_
    refine (e2ReadInvSpec (fun cs => (cs.length = 1 ∧ GoodW2 (gv zv) cs) ∧ zv.length = 44)).bind' fun y2 => ?_
    exact (Spec.ret _).mono (fun _ ⟨⟨hl, hg⟩, hzl⟩ => ⟨hl, zv, hzl, hg, y1, y2, rfl⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  refine (hInner.traceAnd
    (fun c0 h => HasOod4 h ∧ c0 = [claim0_1 h, claim0_2 h] ∧
      (oodZ1 h).length = 22 ∧ (oodZ2 h).length = 22 ∧
      ∀ zv y1 y2, zv.length = 44 →
        c0 = [(fun pt => eqPt (zv.take 22) pt, y1), (fun pt => eqPt (zv.drop 22) pt, y2)] →
        GoodW2 (gv zv) (commits h) → (cands4 h).Subsingleton)
    (fun h₀ l c0 hpre _ ha => by
      subst hpre; simp only [List.nil_append]
      obtain ⟨W, cs, y1, y2, rfl, hcs, hc0⟩ := commit4_run ha
      obtain ⟨hood, h1, h2, hz1, hz2⟩ := claim0_4_run W cs y1 y2 hcs
      refine ⟨hood, by rw [hc0, h1, h2], by rw [hz1]; simp [hcs], by rw [hz2]; simp [hcs], fun zv y1' y2' hzl heq hgw => ?_⟩
      intro q hq q' hq'
      by_contra hne
      have hEq12 : ([(fun pt : List E2 => eqPt ((cs.map e2OfE).take 22) pt, e2OfE y1),
          (fun pt : List E2 => eqPt ((cs.map e2OfE).drop 22) pt, e2OfE y2)] : List StackClaim6) =
          [(fun pt : List E2 => eqPt (zv.take 22) pt, y1'),
           (fun pt : List E2 => eqPt (zv.drop 22) pt, y2')] :=
        hc0.symm.trans heq
      have hpair := List.cons.inj hEq12
      have hfst : (fun pt => eqPt (zv.take 22) pt) = (fun pt => eqPt ((cs.map e2OfE).take 22) pt) :=
        (congrArg Prod.fst hpair.1).symm
      have hsnd : (fun pt => eqPt (zv.drop 22) pt) = (fun pt => eqPt ((cs.map e2OfE).drop 22) pt) :=
        (congrArg Prod.fst (List.cons.inj hpair.2).1).symm
      have hof1 : List.ofFn (fun i : Fin 22 => gv (k := 44) zv ⟨i.val, by omega⟩) = zv.take 22 := by
        apply List.ext_getElem (by simp [hzl])
        intro i h1' h2'
        simp only [List.length_ofFn] at h1'
        simp only [List.getElem_ofFn, gv, List.getElem_take]
        exact List.getD_eq_getElem zv 0 (by omega)
      have hof2 : List.ofFn (fun i : Fin 22 => gv (k := 44) zv ⟨22 + i.val, by omega⟩) = zv.drop 22 := by
        apply List.ext_getElem (by simp [hzl])
        intro i h1' h2'
        simp only [List.length_ofFn] at h1'
        simp only [List.getElem_ofFn, gv, List.getElem_drop]
        exact List.getD_eq_getElem zv 0 (by omega)
      have hev1 : ∀ r ∈ cands4 ([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]),
          evalS22 (fun pt => eqPt (List.ofFn fun i : Fin 22 => gv (k := 44) zv ⟨i.val, by omega⟩) pt) r = e2OfE y1 := by
        intro r hr
        rw [hof1]
        have hEq1 := congrFun hfst
        have hr1 : evalS22 (fun pt => eqPt (zv.take 22) pt) r =
            evalS22 (fun pt => eqPt ((cs.map e2OfE).take 22) pt) r := by
          unfold evalS22; refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [hEq1 (boolPt 22 x)]
        rw [hr1]
        have hhr := hr.2.1
        rw [h1] at hhr
        exact hhr
      have hev2 : ∀ r ∈ cands4 ([Ev.commit 22 wd W] ++ cs.map Ev.sample ++ [Ev.read y1, Ev.read y2]),
          evalS22 (fun pt => eqPt (List.ofFn fun i : Fin 22 => gv (k := 44) zv ⟨22 + i.val, by omega⟩) pt) r = e2OfE y2 := by
        intro r hr
        rw [hof2]
        have hEq2 := congrFun hsnd
        have hr2 : evalS22 (fun pt => eqPt (zv.drop 22) pt) r =
            evalS22 (fun pt => eqPt ((cs.map e2OfE).drop 22) pt) r := by
          unfold evalS22; refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [hEq2 (boolPt 22 x)]
        rw [hr2]
        have hhr := hr.2.2
        rw [h2] at hhr
        exact hhr
      rcases hgw q hq.1 q' hq'.1 hne with hne1 | hne2
      · exact hne1 ((hev1 q hq).trans (hev1 q' hq').symm)
      · exact hne2 ((hev2 q hq).trans (hev2 q' hq').symm))).mono
      (fun _ h => h) (fun c0 h ⟨⟨hl, zv, hzl, hgw, y1, y2, heq⟩, hood, hc0, hl1, hl2, hsub⟩ => ?_)
      le_rfl le_rfl le_rfl
  refine ⟨hl, ⟨hood, hsub zv y1 y2 hzl heq hgw⟩, hc0, fun c hc => ?_⟩
  rw [hc0] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact multiaffine_eqPt22 (oodZ1 h) hl1 (oodY1 h)
  · exact multiaffine_eqPt22 (oodZ2 h) hl2 (oodY2 h)

end Packed674.Unified
end ScopeUnifiedCommit

section ScopeUnifiedPhases
namespace Packed674.Unified
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Lvm6
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal

open Lvm6.Inner4Ary.Whir4Ext hiding HasOod4 cands4 cands4_append pinned4 pinned4_append

/-- Filter on the obligations retained from other phases before projecting.
    A projected candidate must come from the same jointly pinned stack. -/
noncomputable def view (b : Bool) (R : Stack → Prop) (h : List Ev) : Set Stack :=
  region 21 b '' {q | q ∈ cands4 h ∧ R q}

theorem view_append (b : Bool) (R : Stack → Prop) {h : List Ev}
    (hp : HasOod4 h) (l : List Ev) : view b R (h ++ l) = view b R h := by
  unfold view
  rw [cands4_append hp]

theorem view_sub (b : Bool) (R : Stack → Prop) {h : List Ev} (hp : pinned4 h) :
    (view b R h).Subsingleton := by
  rintro _ ⟨q, ⟨hq, _⟩, rfl⟩ _ ⟨q', ⟨hq', _⟩, rfl⟩
  rw [hp.2 hq hq']

theorem view_doom (b : Bool) (R P : Stack → Prop) (h : List Ev) :
    Doomed (view b R) P h ↔ Doomed cands4 (fun q => P (region 21 b q) ∧ R q) h := by
  constructor
  · rintro hd q hq ⟨hp, hr⟩
    exact hd _ ⟨q, ⟨hq, hr⟩, rfl⟩ hp
  · rintro hd _ ⟨q, ⟨hq, hr⟩, rfl⟩ hp
    exact hd q hq ⟨hp, hr⟩

noncomputable def tree_spec (keep : Stack → Prop) (x : Hdr4) :
    Spec (tree4Leaf x)
      (fun h => (commits h).length = 1 ∧ pinned4 h ∧
        Doomed (view true keep) (fun q => Lvm6.K.TreeOkG 18 q x.h) h)
      (fun out h => (commits h).length = 1 ∧ pinned4 h ∧
        out.1.pt.length = 21 ∧ out.2.length = 12 ∧ (∀ c ∈ out.2, c.Multiaffine 21) ∧
        Doomed (view true keep) (fun q => out.1.Holds 21 q ∧ ∀ c ∈ out.2, c.Holds 21 q) h)
      ε4 0 0 := by
  let G : List Ev → Prop := fun h => (commits h).length = 1 ∧ pinned4 h
  have hG : ∀ h₀ l, G h₀ → view true keep (h₀ ++ l) = view true keep h₀ :=
    fun h₀ l ⟨_, hp⟩ => view_append true keep hp.1 l
  have hsub : ∀ h, G h → (view true keep h).Subsingleton := fun _ ⟨_, hp⟩ => view_sub true keep hp
  have hnc : Lvm6.Stmt.noCommit (Lvm6.K.treeProg 18) := Lvm6.K.treeProg_noCommit 18
  -- Build directly from `treeSpec 18` via `listSpec_of` keeping `TreeShape 18 out`:
  have hraw : Spec (Lvm6.K.treeProg 18)
      (fun h => G h ∧ Doomed (view true keep) (fun q => Lvm6.K.TreeOkG 18 q x.h) h)
      (fun out h => G h ∧ Lvm6.K.TreeShape 18 out ∧
        out.en.pt = out.en.pt.take 21 ++ [0] ∧
        Doomed (view true keep) (fun q => Lvm6.K.TreeClaims 18 q x.h out) h) ε4 0 0 := by
    have hD : Spec (Lvm6.K.treeProg 18)
        (fun h => G h ∧ Doomed (view true keep) (fun q => Lvm6.K.TreeOkG 18 q x.h) h)
        (fun out h => Lvm6.K.TreeShape 18 out ∧
          Doomed (view true keep) (fun q => Lvm6.K.TreeClaims 18 q x.h out) h) ε4 0 0 := by
      have h1 := (Lvm6.listSpec_of (L₀ := 1) (Q := Lvm6.K.TreeShape 18)
        (Pre' := fun q => Lvm6.K.TreeOkG 18 q x.h)
        (Post' := fun out q => Lvm6.K.TreeClaims 18 q x.h out)
        (fun {β} _ C hst hcard stk => by
          obtain ⟨S⟩ := Lvm6.K.treeSpec 18 (by decide) (by decide) C hst hcard stk x.h (fun _ => True) 0 zero_le
          exact ⟨S⟩)
        (view true keep) G hG
        (fun h hg => ⟨(hsub h hg).finite, by
          rcases (hsub h hg).eq_empty_or_singleton with he | ⟨q, hq⟩
          · rw [he]; simp
          · rw [hq]; simp⟩)).some
      exact h1.mono (fun _ h => h) (fun _ _ h => h) (Lvm6.K.εS_eq_εI ▸ εS_le_ε4) le_rfl le_rfl
    refine (hD.traceAnd (fun out h => G h ∧ out.en.pt = out.en.ϱ.take 4 ++ out.hd.claim.point.take 13 ++ out.en.ϱ.drop 4 ++ [0])
      (fun h₀ l out ⟨hG0, _⟩ hr ha => ⟨⟨by rw [commits_app, hnc h₀ l hr, List.append_nil]; exact hG0.1, pinned4_append hG0.2 l⟩,
        treeProg18_pt_last ha⟩)).mono (fun _ h => h) (fun out h ⟨⟨hs, hd⟩, hG', hpt⟩ => ?_) le_rfl le_rfl le_rfl
    have hlen21 : (out.en.ϱ.take 4 ++ out.hd.claim.point.take 13 ++ out.en.ϱ.drop 4).length = 21 := by
      have hϱ : out.en.ϱ.length = 8 := hs.2.2.2.2.2.2.1
      have hcl : out.hd.claim.point.length = 14 := hs.2.2.2.2.2.1.2.1
      simp only [List.length_append, List.length_take, List.length_drop, hϱ, hcl]
      omega
    have hpt0 : out.en.pt = out.en.pt.take 21 ++ [0] := by
      conv_lhs => rw [hpt]
      rw [hpt, List.take_left' hlen21]
    exact ⟨hG', hs, hpt0, hd⟩
  unfold tree4Leaf
  refine (hraw.mono (fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
  refine (Spec.ret _).mono (fun h ⟨hG', hs, hpt0, hd⟩ => ?_) (fun _ _ h => h) le_rfl le_rfl le_rfl
  refine ⟨hG'.1, hG'.2, by simp [hs.2.2.2.2.2.2.2.1], by simp [treeCols4], fun c hc => ?_, ?_⟩
  · simp only [treeCols4, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with (⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩
    · exact multiaffine_eqPt21 _ (by simp [hs.2.1]) _
    · exact multiaffine_eqPt21 _ (by simp [hs.2.1]) _
    · exact multiaffine_eqPt21 _ (by simp) _
  · exact Doomed.mono hd fun q ⟨hSl, hC⟩ => treeClaims_of_holds4 hs hpt0 hSl hC

noncomputable def sponge_spec (keep : Stack → Prop) (isB2 : Bool) (x : Hdr4) (R : Stack → Prop) :
    Spec (sponge4Pure isB2 x)
      (fun h => (commits h).length = 1 ∧ pinned4 h ∧
        Doomed (view false keep) (fun q => SGoodInner4 isB2 q ∧ R q) h)
      (fun out h => (commits h).length = 1 ∧ pinned4 h ∧
        out.1.pt.length = 21 ∧ out.2.length = 32 ∧ (∀ c ∈ out.2, c.Multiaffine 21) ∧
        Doomed (view false keep) (fun q => (out.1.Holds 21 q ∧ ∀ c ∈ out.2, c.Holds 21 q) ∧ R q) h)
      ε4 0 0 := by
  let G : List Ev → Prop := fun h => (commits h).length = 1 ∧ pinned4 h
  have hG : ∀ h₀ l, G h₀ → view false keep (h₀ ++ l) = view false keep h₀ :=
    fun h₀ l ⟨_, hp⟩ => view_append false keep hp.1 l
  have hsub : ∀ h, G h → (view false keep h).Subsingleton := fun _ ⟨_, hp⟩ => view_sub false keep hp
  have hraw : Spec (spongePhaseInner4 isB2)
      (fun h => G h ∧ Doomed (view false keep) (fun q => SGoodInner4 isB2 q ∧ R q) h)
      (fun out h => G h ∧ SpongeShapeD8 12 out.1 ∧ out.2.kchal.length = 17 ∧ out.2.shift.length = 12 ∧ out.2.vals.length = 6 ∧
        Doomed (view false keep) (fun q => SpPhaseClaimsInner4 out q ∧ R q) h) ε4 0 0 := by
    have h1 := (Lvm6.listSpec_of (p := spongePhaseInner4 isB2) (L₀ := 1) (Q := fun out : Lvm6.K.SpOut × Link2Out =>
        SpongeShapeD8 12 out.1 ∧ out.2.kchal.length = 17 ∧ out.2.shift.length = 12 ∧ out.2.vals.length = 6)
      (Pre' := fun q => SGoodInner4 isB2 q ∧ R q)
      (Post' := fun out q => SpPhaseClaimsInner4 out q ∧ R q)
      (fun {β} _ C hst hcard stk => by
        unfold spongePhaseInner4
        obtain ⟨Ssp⟩ := spongeSpecD8 12 25 (by norm_num) (by norm_num) C hst hcard
          (fun q => spOf4 (stk q)) (fun q => yOf4 (stk q))
          (fun q => LinkRelInner4 isB2 (stk q) ∧ R (stk q) ∧ True) 0 zero_le
        refine ⟨(Ssp.mono (fun _ hd => Doomed.mono hd fun q ⟨h1, h2, hlk, hR, _⟩ => ⟨⟨⟨h1, h2, hlk⟩, hR⟩, trivial⟩)
          (fun _ _ h' => h') le_rfl le_rfl le_rfl).bind' fun sp => ?_⟩
        by_cases hsh : SpongeShapeD8 12 sp
        · let Slk := (ksLinkSpec2 hst hcard isB2
            (fun q => spOf4 (stk q)) (fun q i l => yOf4 (stk q) l i)
            (fun q => mOf4 (stk q)) (fun q => xOf4 (stk q))
            (fun q => SpongeClaimsD8 12 25 (spOf4 (stk q)) (yOf4 (stk q)) sp ∧ R (stk q) ∧ True)).some
          refine (Slk.mono (fun _ hd => Doomed.mono hd.2 fun q ⟨hlk, hsp, hR, _⟩ => ⟨hsp, hlk, hR, trivial⟩)
            (fun _ _ h' => h') le_rfl le_rfl le_rfl).bind' fun lk => ?_
          exact (Spec.ret (sp, lk)).mono
            (fun _ hd => ⟨⟨hsh, hd.1, hd.2.1, hd.2.2.1⟩,
              Doomed.mono hd.2.2.2 fun q ⟨⟨⟨_, _, _, _, hsp, hlk⟩, hR⟩, _⟩ => ⟨hlk, hsp, hR, trivial⟩⟩)
            (fun _ _ h' => h') le_rfl le_rfl le_rfl
        · exact Spec.dead.mono (fun _ hd => hsh hd.1) (fun _ _ h' => h') le_rfl le_rfl le_rfl)
      (view false keep) G hG
      (fun h hg => ⟨(hsub h hg).finite, by
        rcases (hsub h hg).eq_empty_or_singleton with he | ⟨q, hq⟩
        · rw [he]; simp
        · rw [hq]; simp⟩)).some
    refine ((h1.mono (fun _ h => h) (fun _ _ h => h) (Lvm6.K.εS_eq_εI ▸ εS_le_ε4) le_rfl le_rfl).traceAnd
      (fun _ h => G h) (fun h₀ l _ ⟨hG0, _⟩ hr _ =>
        ⟨by rw [commits_app, spongePhaseInner4_noCommit isB2 h₀ l hr, List.append_nil]; exact hG0.1,
         pinned4_append hG0.2 l⟩)).mono
      (fun _ h => h) (fun out h ⟨⟨⟨hS, hkc, hsh, hvs⟩, hd⟩, hG'⟩ => ⟨hG', hS, hkc, hsh, hvs, hd⟩)
      le_rfl le_rfl le_rfl
  unfold sponge4Pure
  refine (hraw.mono (fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
  refine (Spec.ret _).mono (fun h ⟨hG', hS, hkc, hsh, hvs, hd⟩ => ?_) (fun _ _ h => h) le_rfl le_rfl le_rfl
  refine ⟨hG'.1, hG'.2, by simp [hS.2.2.2.2.2.2.1], by simp [spClaims4],
    spClaims4_multiaffine hS hsh, Doomed.mono hd fun q ⟨⟨hSl, hC⟩, hR⟩ =>
      ⟨spPhaseClaims_of_holds4 hS hkc hsh hvs hSl hC, hR⟩⟩

private theorem regSumW_eval21 (ti : Lvm6.Ty.TInst6) (S : Lvm.Typed.YSrc → Bool)
    (a : ℕ → E2) (w : ℕ → ℕ) (hw : ∀ reg ∈ ti.lay.yregs, S reg.src = true → ∀ i < 2 ^ reg.log, w (reg.base + i) < 2 ^ 21)
    (q : Stack) :
    ∑ x : Fin (2 ^ 21), (Lvm6.Ty.regSumW ti S fun y => a y * eqPt (bitsF (w y) 21) (boolPt 21 x)) *
      algebraMap K E2 (q x) =
      Lvm6.Ty.regSumW ti S fun y => a y * kF (q (w y)) := by
  unfold Lvm6.Ty.regSumW
  revert hw
  induction ti.lay.yregs with
  | nil => intro _; simp
  | cons reg regs ih =>
    intro hw
    simp only [List.map_cons, List.sum_cons]
    split_ifs with hS
    · have ih' := ih (fun r hr => hw r (List.mem_cons_of_mem _ hr))
      have hreg : ∑ x : Fin (2 ^ 21),
          ((List.range (2 ^ reg.log)).map fun i => a (reg.base + i) * eqPt (bitsF (w (reg.base + i)) 21) (boolPt 21 x)).sum *
            algebraMap K E2 (q x) =
          ((List.range (2 ^ reg.log)).map fun i => a (reg.base + i) * kF (q (w (reg.base + i)))).sum := by
        rw [Lvm6.V.lsumR]
        simp_rw [Lvm6.V.lsumR, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        have hlt := hw reg (List.mem_cons_self ..) hS i hi'
        have hsm := Lvm6.SP.stepMleN (m := 21) (p := bitsF (w (reg.base + i)) 21) (by simp) q
        rw [Lvm6.SP.stepMleK_bits hlt] at hsm
        calc ∑ x : Fin (2 ^ 21), a (reg.base + i) * eqPt (bitsF (w (reg.base + i)) 21) (boolPt 21 x) * algebraMap K E2 (q x)
            = a (reg.base + i) * ∑ x : Fin (2 ^ 21), eqPt (bitsF (w (reg.base + i)) 21) (boolPt 21 x) * algebraMap K E2 (q x) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = a (reg.base + i) * kF (q (w (reg.base + i))) := by rw [hsm]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib, hreg, ih']
    · simpa using ih (fun r hr => hw r (List.mem_cons_of_mem _ hr))

private theorem regW6_lt_21_com (copy : ℕ) (isB2 : Bool) (_hcp : copy < 2) (lay : Lvm.Typed.Lay)
    (hcom : lay.yregs.filter (fun r => r.src == .com) = [⟨0, 19, .com⟩]) :
    ∀ reg ∈ lay.yregs, (reg.src == .com) = true → ∀ i < 2 ^ reg.log,
      Lvm6.Node.Dep.regW6 (regTgt4 copy isB2 lay) lay .com (reg.base + i) < 2 ^ 21 := by
  intro reg hr hS i hi
  have hmem : reg ∈ lay.yregs.filter (fun r => r.src == .com) := List.mem_filter.mpr ⟨hr, hS⟩
  rw [hcom, List.mem_singleton] at hmem
  subst hmem
  dsimp only at hi
  unfold Lvm6.Node.Dep.regW6
  have hfind : ∀ l : List Lvm.Typed.YReg, l.filter (fun r => r.src == .com) = [⟨0, 19, .com⟩] →
      l.find? (fun r => (r.src == .com) && decide (r.base ≤ 0 + i ∧ 0 + i < r.base + 2 ^ r.log)) = some ⟨0, 19, .com⟩ := by
    intro l
    induction l with
    | nil => intro hc; simp at hc
    | cons a tl ih =>
      intro hc
      by_cases ha : (a.src == .com) = true
      · simp only [List.filter_cons, ha, ite_true, List.cons.injEq] at hc
        rcases hc with ⟨rfl, -⟩
        simp only [List.find?_cons, ha, Bool.true_and, Nat.zero_add, Nat.zero_le, true_and, hi, decide_true]
      · simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false] at hc
        simp only [List.find?_cons, ha, Bool.false_and]
        exact ih hc
  rw [hfind lay.yregs hcom]
  simp only [regTgt4, Nat.zero_add, Nat.sub_zero]
  split_ifs <;> omega

private theorem regW6_lt_21_sflat (copy : ℕ) (isB2 : Bool) (_hcp : copy < 2) (lay : Lvm.Typed.Lay)
    (hsf : lay.yregs.filter (fun r => r.src == .sflat) = [⟨regBase6 lay .sflat, Lvm6.Ty.relayRounds, .sflat⟩]) :
    ∀ reg ∈ lay.yregs, (reg.src == .sflat) = true → ∀ i < 2 ^ 15,
      Lvm6.Node.Dep.regW6 (regTgt4 copy isB2 lay) lay .sflat (reg.base + i) < 2 ^ 21 := by
  intro reg hr hS i hi
  have hmem : reg ∈ lay.yregs.filter (fun r => r.src == .sflat) := List.mem_filter.mpr ⟨hr, hS⟩
  rw [hsf, List.mem_singleton] at hmem
  subst hmem
  unfold Lvm6.Node.Dep.regW6
  set bs := regBase6 lay .sflat
  have hi16 : i < 2 ^ Lvm6.Ty.relayRounds := lt_of_lt_of_le hi (by unfold Lvm6.Ty.relayRounds; decide)
  have hfind : ∀ l : List Lvm.Typed.YReg, l.filter (fun r => r.src == .sflat) = [⟨bs, Lvm6.Ty.relayRounds, .sflat⟩] →
      l.find? (fun r => (r.src == .sflat) && decide (r.base ≤ bs + i ∧ bs + i < r.base + 2 ^ r.log)) =
        some ⟨bs, Lvm6.Ty.relayRounds, .sflat⟩ := by
    intro l
    induction l with
    | nil => intro hc; simp at hc
    | cons a tl ih =>
      intro hc
      by_cases ha : (a.src == .sflat) = true
      · simp only [List.filter_cons, ha, ite_true, List.cons.injEq] at hc
        rcases hc with ⟨rfl, -⟩
        simp [hi16]
      · simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false] at hc
        simp only [List.find?_cons, ha, Bool.false_and]
        exact ih hc
  rw [hfind lay.yregs hsf]
  simp only [regTgt4, Nat.add_sub_cancel_left]
  split_ifs <;> omega

private theorem regW6_lt_21_sigma (copy : ℕ) (isB2 : Bool) (_hcp : copy < 2) (lay : Lvm.Typed.Lay)
    (hsg : lay.yregs.filter (fun r => r.src == .sigma) = [⟨regBase6 lay .sigma, Lvm6.QD.sigLog, .sigma⟩]) :
    ∀ reg ∈ lay.yregs, (reg.src == .sigma) = true → ∀ i < 2 ^ reg.log,
      Lvm6.Node.Dep.regW6 (regTgt4 copy isB2 lay) lay .sigma (reg.base + i) < 2 ^ 21 := by
  intro reg hr hS i hi
  have hmem : reg ∈ lay.yregs.filter (fun r => r.src == .sigma) := List.mem_filter.mpr ⟨hr, hS⟩
  rw [hsg, List.mem_singleton] at hmem
  subst hmem
  dsimp only at hi
  unfold Lvm6.Node.Dep.regW6
  set bg := regBase6 lay .sigma
  have hfind : ∀ l : List Lvm.Typed.YReg, l.filter (fun r => r.src == .sigma) = [⟨bg, Lvm6.QD.sigLog, .sigma⟩] →
      l.find? (fun r => (r.src == .sigma) && decide (r.base ≤ bg + i ∧ bg + i < r.base + 2 ^ r.log)) =
        some ⟨bg, Lvm6.QD.sigLog, .sigma⟩ := by
    intro l
    induction l with
    | nil => intro hc; simp at hc
    | cons a tl ih =>
      intro hc
      by_cases ha : (a.src == .sigma) = true
      · simp only [List.filter_cons, ha, ite_true, List.cons.injEq] at hc
        rcases hc with ⟨rfl, -⟩
        simp only [List.find?_cons, ha, Bool.true_and, Nat.le_add_right, true_and, Nat.add_lt_add_iff_left, hi, decide_true]
      · simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false] at hc
        simp only [List.find?_cons, ha, Bool.false_and]
        exact ih hc
  rw [hfind lay.yregs hsg]
  simp only [regTgt4, Nat.add_sub_cancel_left]
  have hi11 : i < 2 ^ 11 := hi
  split_ifs <;> omega

private theorem ksWOf4_lt_21 (copy : ℕ) (isB2 : Bool) (_hcp : copy < 2) (lay : Lvm.Typed.Lay) :
    ∀ reg ∈ lay.yregs, (reg.src == .ks) = true → ∀ i < 2 ^ reg.log,
      ksWOf4 copy isB2 lay (reg.base + i) < 2 ^ 21 := by
  intro reg _ _ i _
  unfold ksWOf4 Lvm6.KSP.ksWOf Lvm6.KSP.KSParams.cellTgt
  set n := Lvm6.KSP.cellOfWord lay (reg.base + i)
  cases hf : (ksPInner4 copy isB2).fams.find? (·.holds n) with
  | none => dsimp only; decide
  | some f =>
    have hmem := List.mem_of_find?_eq_some hf
    have hholds : f.c0 ≤ n ∧ n < f.c0 + f.w * 2 ^ f.cap := by
      have h1 := List.find?_some hf
      simp only [Lvm6.KSP.KSFam.holds, Lvm6.KSP.KSFam.cellHi] at h1
      exact of_decide_eq_true h1
    have hlt : ∀ f : Lvm6.KSP.KSFam, 0 < f.w → f.c0 ≤ n → n < f.c0 + f.w * 2 ^ f.cap →
        f.tb + (f.w - 1) * f.ts + (2 ^ f.cap - 1) < 2 ^ 21 → f.tgtOf n < 2 ^ 21 := by
      intro f hw hlo hhi hbd
      unfold Lvm6.KSP.KSFam.tgtOf Lvm6.KSP.KSFam.tgt
      have hdiv : (n - f.c0) / f.w < 2 ^ f.cap := Nat.div_lt_of_lt_mul (by omega)
      have hmod : (n - f.c0) % f.w ≤ f.w - 1 := by have := Nat.mod_lt (n - f.c0) hw; omega
      have hmul : (n - f.c0) % f.w * f.ts ≤ (f.w - 1) * f.ts := Nat.mul_le_mul_right f.ts hmod
      omega
    have hcopy : copy = 0 ∨ copy = 1 := by omega
    rcases hcopy with rfl | rfl <;> cases isB2 <;> (
      simp only [ksPInner4, ksTInner4, ksCDInner4, Lvm6.KSP.KSTgt.params, Lvm6.KSP.KSTgt.xFam,
        Lvm6.KSP.KSTgt.yFam, Lvm6.KSP.KSTgt.ylFam, Lvm6.KSP.KSTgt.mdFam, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        exact hlt _ (by decide) hholds.1 hholds.2 (by decide))

/-- Closed-form `virtE = virtClosedE` requiring ONLY `pubReg` & `noQlt` (no `StreamRegs6`!). -/
private theorem virtClosedE_eq (ti : Lvm6.Ty.TInst6) (pw : ℕ → Lvm.FK)
    (hok : ti.Ok)
    (hpub : ti.lay.yregs.filter (fun r => r.src == .pub) = [⟨Lvm6.QD.pubBase ti, 10, .pub⟩])
    (hnq : ∀ r ∈ ti.lay.yregs, r.src ≠ .qlt)
    (ry : List E2) (hry : ry.length = Lvm.Typed.yVars) :
    virtClosedE ti pw ry = Lvm6.Ty.virtE ti pw ry := by
  have hqlt : ti.lay.yregs.filter (fun r => r.src == .qlt) = [] := by
    rw [List.filter_eq_nil_iff]; intro r hr; simpa using hnq r hr
  have hmem : (⟨Lvm6.QD.pubBase ti, 10, .pub⟩ : Lvm.Typed.YReg) ∈ ti.lay.yregs := by
    have : (⟨Lvm6.QD.pubBase ti, 10, .pub⟩ : Lvm.Typed.YReg) ∈ ti.lay.yregs.filter (fun r => r.src == .pub) := by
      rw [hpub]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).1
  unfold virtClosedE Lvm6.Ty.virtE Lvm6.Ty.regSumT
  rw [Lvm6.QD.regSumW_filter, Lvm6.QD.regSumW_filter, Lvm6.QD.regSumW_filter, hpub, hqlt]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hp := Lvm6.QD.region_sum ry hry (Lvm6.QD.pubBase ti) 10
    (Lvm6.QD.ok_aligned hok _ hmem) (Lvm6.QD.ok_log hok _ hmem) (fun y => Lvm6.Mb.kG (pw y))
  refine congrArg₂ (· + ·) hp.symm ?_
  rw [Lvm6.QD.onesOf]
  refine congrArg List.sum (List.map_congr_left fun R hR => ?_)
  have hR' := (List.mem_filter.mp hR).1
  have hs := Lvm6.QD.region_sum ry hry R.base R.log (Lvm6.QD.ok_aligned hok _ hR') (Lvm6.QD.ok_log hok _ hR') (fun _ => 1)
  simp only [mul_one] at hs ⊢
  have hl : (ry.take R.log).length = R.log := by simp [hry, Lvm6.QD.ok_log hok _ hR']
  have h1 : ∑ j ∈ range (2 ^ R.log), eqAtF (ry.take R.log) j = 1 := by
    have := Lvm6.sum_eqAtF (ry.take R.log); rwa [hl] at this
  rw [hs, h1, mul_one]

/-- Single-copy `mleYE` partition over `zViewOf4`:
`regWeight4(.sflat) + regWeight4(.sigma) + regWeight4(.com) + regWeight4(.ks) + virtClosedE = mleYE ry (zwE (zViewOf4 ti pw q))`! -/
private theorem singleCopy_mleYE_eq (ti : Lvm6.Ty.TInst6) (pw : ℕ → Lvm.FK)
    (hok : ti.Ok)
    (hsfReg : ti.lay.yregs.filter (fun r => r.src == .sflat) = [⟨regBase6 ti.lay .sflat, Lvm6.Ty.relayRounds, .sflat⟩])
    (hpubReg : ti.lay.yregs.filter (fun r => r.src == .pub) = [⟨Lvm6.QD.pubBase ti, 10, .pub⟩])
    (hnq : ∀ r ∈ ti.lay.yregs, r.src ≠ .qlt)
    (hwCom : ∀ reg ∈ ti.lay.yregs, (reg.src == .com) = true → ∀ i < 2 ^ reg.log, ti.comW (reg.base + i) < 2 ^ 21)
    (hwKs : ∀ reg ∈ ti.lay.yregs, (reg.src == .ks) = true → ∀ i < 2 ^ reg.log, ti.ksW (reg.base + i) < 2 ^ 21)
    (hwSf : ∀ reg ∈ ti.lay.yregs, (reg.src == .sflat) = true → ∀ i < 2 ^ 15, ti.sflatW (reg.base + i) < 2 ^ 21)
    (hwSg : ∀ reg ∈ ti.lay.yregs, (reg.src == .sigma) = true → ∀ i < 2 ^ reg.log, ti.sigmaW (reg.base + i) < 2 ^ 21)
    (q : Stack) (ry : List E2) (hry : ry.length = Lvm.Typed.yVars) :
    (∑ x : Fin (2 ^ 21), regWeight4 ti .sflat ry (boolPt 21 x) * algebraMap K E2 (q x)) +
    (∑ x : Fin (2 ^ 21), regWeight4 ti .sigma ry (boolPt 21 x) * algebraMap K E2 (q x)) +
    (∑ x : Fin (2 ^ 21), regWeight4 ti .com   ry (boolPt 21 x) * algebraMap K E2 (q x)) +
    (∑ x : Fin (2 ^ 21), regWeight4 ti .ks    ry (boolPt 21 x) * algebraMap K E2 (q x)) +
    virtClosedE ti pw ry = Lvm6.Ty.mleYE ry (Lvm6.Ty.zwE (zViewOf4 ti pw q)) := by
  have hsfSum : ∑ x : Fin (2 ^ 21), regWeight4 ti .sflat ry (boolPt 21 x) * algebraMap K E2 (q x) =
      Lvm6.Ty.regSumW ti (· == .sflat) fun y =>
        if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y * kF (q (ti.sflatW y)) else 0 := by
    have hEq : ∀ x : Fin (2 ^ 21), regWeight4 ti .sflat ry (boolPt 21 x) =
        Lvm6.Ty.regSumW ti (· == .sflat) fun y =>
          (if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y else 0) *
            eqPt (bitsF (if y - regBase6 ti.lay .sflat < 2 ^ 15 then ti.sflatW y else 0) 21) (boolPt 21 x) := by
      intro x; unfold regWeight4 Lvm6.Ty.regSumW
      refine congrArg List.sum (List.map_congr_left fun reg _ => ?_)
      split_ifs
      · refine congrArg List.sum (List.map_congr_left fun i _ => by dsimp only; split_ifs <;> simp)
      · rfl
    simp_rw [hEq]
    rw [regSumW_eval21 ti (· == .sflat) _ _ (fun reg hr hS i hi => by
      split_ifs with hlt
      · have hmem : reg ∈ ti.lay.yregs.filter (fun r => r.src == .sflat) := List.mem_filter.mpr ⟨hr, hS⟩
        have hb : reg.base = regBase6 ti.lay .sflat := by
          unfold regBase6
          have h1 := Lvm6.QD.find?_of_filter (fun r : Lvm.Typed.YReg => r.src == .sflat) ti.lay.yregs _ [] hsfReg
          rw [h1]; simp only [Option.map_some, Option.getD_some]
          rw [hsfReg, List.mem_singleton] at hmem; rw [hmem]
        rw [hb, Nat.add_sub_cancel_left] at hlt
        exact hwSf reg hr hS i hlt
      · exact Nat.two_pow_pos 21) q]
    unfold Lvm6.Ty.regSumW
    refine congrArg List.sum (List.map_congr_left fun reg _ => ?_)
    split_ifs
    · refine congrArg List.sum (List.map_congr_left fun i _ => by dsimp only; split_ifs <;> simp)
    · rfl
  have hsgSum : ∑ x : Fin (2 ^ 21), regWeight4 ti .sigma ry (boolPt 21 x) * algebraMap K E2 (q x) =
      Lvm6.Ty.regSumW ti (· == .sigma) fun y => eqAtF ry y * kF (q (ti.sigmaW y)) :=
    regSumW_eval21 ti (· == .sigma) _ _ hwSg q
  have hcomSum : ∑ x : Fin (2 ^ 21), regWeight4 ti .com ry (boolPt 21 x) * algebraMap K E2 (q x) =
      Lvm6.Ty.regSumW ti (· == .com) fun y => eqAtF ry y * kF (q (ti.comW y)) :=
    regSumW_eval21 ti (· == .com) _ _ hwCom q
  have hksSum : ∑ x : Fin (2 ^ 21), regWeight4 ti .ks ry (boolPt 21 x) * algebraMap K E2 (q x) =
      Lvm6.Ty.regSumW ti (· == .ks) fun y => eqAtF ry y * kF (q (ti.ksW y)) :=
    regSumW_eval21 ti (· == .ks) _ _ hwKs q
  rw [hsfSum, hsgSum, hcomSum, hksSum, virtClosedE_eq ti pw hok hpubReg hnq ry hry]
  obtain ⟨hP, hfit⟩ := Lvm6.Ty.yregs_pairwise ti hok
  rw [Lvm6.Ty.mleYE, hry,
    Lvm6.Ty.sum_regionsW (2 ^ Lvm.Typed.yVars) _ hP hfit
      (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y)
      (fun y hy => by
        simp only [Lvm6.Ty.zwE, zViewOf4, Lvm6.Ty.src?_eq, Lvm.Typed.ysrcL_none hy, Lvm6.Ty.kG_zero, mul_zero]),
    ← Lvm6.Ty.regSumW_sources ti (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y)]
  have hc : ∀ (s : Lvm.Typed.YSrc) (f : ℕ → E2),
      (∀ y, ti.src? y = some s → f y = eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) →
      Lvm6.Ty.regSumW ti (· == s) f =
        Lvm6.Ty.regSumW ti (· == s) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) :=
    fun s f hf => Lvm6.Ty.regSumW_congr ti (· == s) fun reg hreg hS i hi => by
      rw [hf _ (by rw [Lvm6.Ty.src?_mem ti hok hreg hi]; simpa using hS)]
  have h1 : Lvm6.Ty.regSumW ti (· == .com) (fun y => eqAtF ry y * kF (q (ti.comW y))) =
      Lvm6.Ty.regSumW ti (· == .com) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) :=
    hc .com _ fun y hy => by simp [Lvm6.Ty.zwE, zViewOf4, hy, Lvm6.Ty.kG_ofBF64, kF]
  have h2 : Lvm6.Ty.regSumW ti (· == .sflat)
        (fun y => if y - regBase6 ti.lay .sflat < 2 ^ 15 then eqAtF ry y * kF (q (ti.sflatW y)) else 0) =
      Lvm6.Ty.regSumW ti (· == .sflat) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) :=
    hc .sflat _ fun y hy => by
      simp only [Lvm6.Ty.zwE, zViewOf4, hy]
      split_ifs <;> simp [Lvm6.Ty.kG_ofBF64, Lvm6.Ty.kG_zero, kF]
  have h3 : Lvm6.Ty.regSumW ti (· == .sigma) (fun y => eqAtF ry y * kF (q (ti.sigmaW y))) =
      Lvm6.Ty.regSumW ti (· == .sigma) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) :=
    hc .sigma _ fun y hy => by simp [Lvm6.Ty.zwE, zViewOf4, hy, Lvm6.Ty.kG_ofBF64, kF]
  have h4 : Lvm6.Ty.regSumW ti (· == .ks) (fun y => eqAtF ry y * kF (q (ti.ksW y))) =
      Lvm6.Ty.regSumW ti (· == .ks) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) :=
    hc .ks _ fun y hy => by simp [Lvm6.Ty.zwE, zViewOf4, hy, Lvm6.Ty.kG_ofBF64, kF]
  have h5 : Lvm6.Ty.virtE ti pw ry =
      Lvm6.Ty.regSumW ti (· == .pub) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) +
      Lvm6.Ty.regSumW ti (· == .qlt) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) +
      Lvm6.Ty.regSumW ti (· == .one) (fun y => eqAtF ry y * Lvm6.Ty.zwE (zViewOf4 ti pw q) y) := by
    unfold Lvm6.Ty.virtE Lvm6.Ty.regSumT
    have hp := hc .pub (fun y => eqAtF ry y * Lvm6.Mb.kG (pw y)) fun y hy => by simp [Lvm6.Ty.zwE, zViewOf4, hy]
    have hqlt := hc .qlt (fun y => eqAtF ry y * Lvm6.Mb.kG (ti.qltV y)) fun y hy => by
      simp [Lvm6.Ty.zwE, zViewOf4, hy]
    have ho := hc .one (fun y => eqAtF ry y * 1) fun y hy => by
      have hz1 : Lvm6.Ty.zwE (zViewOf4 ti pw q) y = 1 := by
        unfold Lvm6.Ty.zwE zViewOf4; rw [hy]; exact Lvm6.Ty.kG_one
      rw [hz1]
    rw [hp, hqlt, ho]
  rw [h1, h2, h3, h4, h5]
  simp only [add_assoc, add_left_comm, add_comm]

private theorem pubBase_tiLeaf4At (copy : ℕ) (lyL : Lvm.Typed.Lay) :
    Lvm6.QD.pubBase (tiLeaf4At copy lyL) = Lvm6.QD.pubBase (tiLeaf4Of lyL) := by
  unfold Lvm6.QD.pubBase; rfl

private theorem tiLeaf4At_ok (copy : ℕ) {lyL : Lvm.Typed.Lay} (hSL : StaticOkLeaf4At lyL) :
    (tiLeaf4At copy lyL).Ok :=
  ⟨hSL.lay, by rw [Lvm6.Ty.src?_eq]; exact (Lvm6.Ty.src?_eq (tiLeaf4Of lyL) _).symm.trans hSL.one⟩

private theorem ty2Claims4At_of_holds {lyL lyP : Lvm.Typed.Lay}
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (isB2 : Bool) (x : Hdr4) (out : Ty2Out)
    (hsh : out.rx.length = Lvm6.PhB.xVars2 ∧ out.ry.length = Lvm.Typed.yVars + 1 ∧
      out.vPure.length = 4 ∧ out.vLeaf.length = 4 ∧ out.rv.length = 4)
    {q : Stack} (hC : ∀ c ∈ ty2Claims4At lyL lyP isB2 out, c.Holds 21 q) :
    Ty2ClaimsAt (virtFn4At lyL lyP isB2 x) out (z2Of4 lyL lyP isB2 x q) := by
  obtain ⟨hrx, hry, hvP, hvL, hrv⟩ := hsh
  refine ⟨hrx, hry, hvP, hvL, hrv, ?_⟩
  have hrySplit : out.ry = out.ry.take 21 ++ [out.ry.getD 21 0] := by
    have hlt : 21 < out.ry.length := by simp [hry, Lvm.Typed.yVars]
    have hdrop : out.ry.drop 21 = [out.ry.getD 21 0] := by
      apply List.ext_getElem (by simp [hry, Lvm.Typed.yVars])
      intro i hi _
      have hi0 : i = 0 := by simp [hry, Lvm.Typed.yVars] at hi; omega
      subst hi0
      simp only [List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
      exact (List.getD_eq_getElem out.ry 0 hlt).symm
    rw [← hdrop, List.take_append_drop]
  have hry21 : (out.ry.take 21).length = Lvm.Typed.yVars := by simp [hry, Lvm.Typed.yVars]
  have hrvSum : out.rv.sum = out.rv.getD 0 0 + out.rv.getD 1 0 + out.rv.getD 2 0 + out.rv.getD 3 0 := by
    match h : out.rv, hrv with
    | [a, b, c, d], _ => simp [add_assoc]
  have hsf := hC _ List.mem_cons_self
  have hsg := hC _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcm := hC _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hks := hC _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [StackClaim6.Holds, reg2Claim4] at hsf hsg hcm hks
  set ry := out.ry.take 21
  set ty := out.ry.getD 21 0
  set ti0 := if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL
  set ti1 := tiLeaf4At 1 lyL
  set pw0 := pwCopy0 isB2 x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase ti0)
  set pw1 := pwCopy1 x.h x.vk (Lvm6.QD.pubBase ti1)
  have hsplitSum : ∀ s : Lvm.Typed.YSrc,
      ∑ x' : Fin (2 ^ 21), ((1 + ty) * regWeight4 ti0 s ry (boolPt 21 x') +
        ty * regWeight4 ti1 s ry (boolPt 21 x')) * algebraMap K E2 (q x') =
      (1 + ty) * (∑ x' : Fin (2 ^ 21), regWeight4 ti0 s ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      ty * (∑ x' : Fin (2 ^ 21), regWeight4 ti1 s ry (boolPt 21 x') * algebraMap K E2 (q x')) := fun s => by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplitSum] at hsf hsg hcm hks
  have hm0 : (∑ x' : Fin (2 ^ 21), regWeight4 ti0 .sflat ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti0 .sigma ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti0 .com   ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti0 .ks    ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      virtClosedE ti0 pw0 ry = Lvm6.Ty.mleYE ry (Lvm6.Ty.zwE (zViewOf4 ti0 pw0 q)) := by
    cases isB2
    · simp only [ti0, pw0, Bool.false_eq_true, ↓reduceIte]
      exact singleCopy_mleYE_eq (tiLeaf4At 0 lyL) _ (tiLeaf4At_ok 0 hSL)
        hSL.sflatReg (by rw [pubBase_tiLeaf4At 0 lyL]; exact hSL.pubReg) hSL.noQlt
        (regW6_lt_21_com 0 false (by decide) lyL hSL.comReg)
        (ksWOf4_lt_21 0 false (by decide) lyL)
        (regW6_lt_21_sflat 0 false (by decide) lyL hSL.sflatReg)
        (regW6_lt_21_sigma 0 false (by decide) lyL hSL.sigmaReg) q ry hry21
    · simp only [ti0, pw0, ↓reduceIte]
      exact singleCopy_mleYE_eq (tiPure4Of lyL lyP) _ (tiPure4Of_ok hSP)
        hSP.sflatReg hSP.pubReg hSP.noQlt
        (regW6_lt_21_com 0 true (by decide) lyP hSP.comReg)
        (ksWOf4_lt_21 0 true (by decide) lyP)
        (regW6_lt_21_sflat 0 true (by decide) lyP hSP.sflatReg)
        (regW6_lt_21_sigma 0 true (by decide) lyP hSP.sigmaReg) q ry hry21
  have hm1 : (∑ x' : Fin (2 ^ 21), regWeight4 ti1 .sflat ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti1 .sigma ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti1 .com   ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      (∑ x' : Fin (2 ^ 21), regWeight4 ti1 .ks    ry (boolPt 21 x') * algebraMap K E2 (q x')) +
      virtClosedE ti1 pw1 ry = Lvm6.Ty.mleYE ry (Lvm6.Ty.zwE (zViewOf4 ti1 pw1 q)) := by
    dsimp only [ti1, pw1]
    exact singleCopy_mleYE_eq (tiLeaf4At 1 lyL) _ (tiLeaf4At_ok 1 hSL)
      hSL.sflatReg (by rw [pubBase_tiLeaf4At 1 lyL]; exact hSL.pubReg) hSL.noQlt
      (regW6_lt_21_com 1 false (by decide) lyL hSL.comReg)
      (ksWOf4_lt_21 1 false (by decide) lyL)
      (regW6_lt_21_sflat 1 false (by decide) lyL hSL.sflatReg)
      (regW6_lt_21_sigma 1 false (by decide) lyL hSL.sigmaReg) q ry hry21
  have hvf : virtFn4At lyL lyP isB2 x out.ry =
      (1 + ty) * virtClosedE ti0 pw0 ry + ty * virtClosedE ti1 pw1 ry := rfl
  have hz0 : z2Of4 lyL lyP isB2 x q 0 = zViewOf4 ti0 pw0 q := rfl
  have hz1 : z2Of4 lyL lyP isB2 x q 1 = zViewOf4 ti1 pw1 q := rfl
  rw [hvf, hrySplit, Lvm6.PhB.mleYE_Q2 (z2Of4 lyL lyP isB2 x q) ry ty hry21]
  rw [hrvSum, ← hcm, ← hsf, ← hsg, ← hks]
  have he0 : eqAtF [ty] 0 = 1 + ty := by simp [eqAtF]
  have he1 : eqAtF [ty] 1 = ty := by simp [eqAtF]
  rw [he0, he1, hz0, hz1, ← hm0, ← hm1]
  ring

noncomputable def typed_spec (keep : Stack → Prop) (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (isB2 : Bool) (x : Hdr4) (R : Stack → Prop) :
    Spec (typed4Pure isB2 x)
      (fun h => (commits h).length = 1 ∧ pinned4 h ∧
        Doomed (view false keep)
          (fun q => TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
            (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q) h)
      (fun out h => (commits h).length = 1 ∧ pinned4 h ∧
        out.length = 4 ∧ (∀ c ∈ out, c.Multiaffine 21) ∧
        Doomed (view false keep) (fun q => (∀ c ∈ out, c.Holds 21 q) ∧ R q) h)
      ε4 0 0 := by
  unfold typed4Pure typed4PureAt
  by_cases ha : x.accIn.1.length = phiVarsBoth
  · simp only [VerifierProgram.require, ha, ↓reduceIte]
    let G : List Ev → Prop := fun h => (commits h).length = 1 ∧ pinned4 h
    have hG : ∀ h₀ l, G h₀ → view false keep (h₀ ++ l) = view false keep h₀ :=
      fun h₀ l ⟨_, hp⟩ => view_append false keep hp.1 l
    have hsub : ∀ h, G h → (view false keep h).Subsingleton := fun _ ⟨_, hp⟩ => view_sub false keep hp
    have hτ : (1 : ℝ≥0∞) * errG Lvm6.Ty.gTau 1 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gTau; norm_num)
    have hz : (1 : ℝ≥0∞) * errG Lvm6.Ty.gZero 2 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gZero; norm_num)
    have hγ : (1 : ℝ≥0∞) * errG Lvm6.Ty.gGamma 2 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gGamma; norm_num)
    have hw : (1 : ℝ≥0∞) * errG Lvm6.Ty.gWire 2 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gWire; norm_num)
    have hκ : errG Lvm6.Ty.gKappa 1 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gKappa; norm_num)
    have hgt : errG Lvm6.Ty.gT phiVarsBoth ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]; exact Lvm6.Inner4Ary.Ty2.errG_gT_44_le_εS
    have hraw : Spec (ty2Inner4Prog3 (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
          (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay isB2 (virtFn4At layLeaf4 layPure4 isB2 x)
          x.accIn.1 x.accIn.2)
        (fun h => G h ∧ Doomed (view false keep)
          (fun q => TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
            (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q) h)
        (fun out h => G h ∧
          (out.rx.length = Lvm6.PhB.xVars2 ∧ out.ry.length = Lvm.Typed.yVars + 1 ∧
            out.vPure.length = 4 ∧ out.vLeaf.length = 4 ∧ out.rv.length = 4) ∧
          Doomed (view false keep)
            (fun q => Ty2ClaimsAt (virtFn4At layLeaf4 layPure4 isB2 x) out (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q) h)
        ε4 0 0 := by
      have h1 := (Lvm6.listSpec_of (L₀ := 1)
        (Q := fun out : Ty2Out => out.rx.length = Lvm6.PhB.xVars2 ∧ out.ry.length = Lvm.Typed.yVars + 1 ∧
          out.vPure.length = 4 ∧ out.vLeaf.length = 4 ∧ out.rv.length = 4)
        (Pre' := fun q => TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
          (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q)
        (Post' := fun out q => Ty2ClaimsAt (virtFn4At layLeaf4 layPure4 isB2 x) out (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q)
        (fun {β} _ C hst hcard stk =>
          ⟨(ty2Inner4Spec3 (C := C) (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
              (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay isB2 (virtFn4At layLeaf4 layPure4 isB2 x)
              x.accIn.1 x.accIn.2 (fun q => z2Of4 layLeaf4 layPure4 isB2 x (stk q)) (fun q => R (stk q) ∧ True)
              hst hcard hSP.lay hSL.lay ha hτ hz hγ hw hκ hgt).mono
            (fun _ hd => Doomed.mono hd fun q ⟨hT, hR, _⟩ => ⟨⟨hT, hR⟩, trivial⟩)
            (fun out _ ⟨h1, h2, h3, h4, h5, hd⟩ => ⟨⟨h1, h2, h3, h4, h5⟩,
              Doomed.mono hd fun q ⟨⟨hC, hR⟩, _⟩ => ⟨hC, hR, trivial⟩⟩)
            le_rfl le_rfl le_rfl⟩)
        (view false keep) G hG
        (fun h hg => ⟨(hsub h hg).finite, by
          rcases (hsub h hg).eq_empty_or_singleton with he | ⟨q, hq⟩
          · rw [he]; simp
          · rw [hq]; simp⟩)).some
      refine ((h1.mono (fun _ h => h) (fun _ _ h => h) (Lvm6.K.εS_eq_εI ▸ εS_le_ε4) le_rfl le_rfl).traceAnd
        (fun _ h => G h) (fun h₀ l _ ⟨hG0, _⟩ hr _ =>
          ⟨by rw [commits_app, ty2Inner4Prog3_noCommit _ _ _ _ _ _ _ _ h₀ l hr, List.append_nil]; exact hG0.1,
           pinned4_append hG0.2 l⟩)).mono
        (fun _ h => h) (fun out h ⟨⟨hsh, hd⟩, hG'⟩ => ⟨hG', hsh, hd⟩) le_rfl le_rfl le_rfl
    refine (hraw.mono (fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
    refine (Spec.ret _).mono (fun h ⟨hG', hsh, hd⟩ => ?_) (fun _ _ h => h) le_rfl le_rfl le_rfl
    refine ⟨hG'.1, hG'.2, by simp [ty2Claims4At], fun c hc => ?_,
      Doomed.mono hd fun q ⟨hC, hR⟩ => ⟨ty2Claims4At_of_holds hSL hSP isB2 x out hsh hC, hR⟩⟩
    simp only [ty2Claims4At, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact reg2Claim4_multiaffine _ _ _ _ _ _
  · simp only [VerifierProgram.require, ha, ↓reduceIte]
    have hf : (VerifierProgram.fail >>= fun (_ : Unit) =>
        ty2Inner4Prog3 (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
          (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay isB2 (virtFn4At layLeaf4 layPure4 isB2 x)
          x.accIn.1 x.accIn.2 >>= fun out => pure (ty2Claims4At layLeaf4 layPure4 isB2 out)) =
        VerifierProgram.fail := rfl
    rw [hf]
    exact Spec.fail.mono (fun _ _ => trivial) (fun _ _ h => h) zero_le le_rfl le_rfl

end Packed674.Unified
end ScopeUnifiedPhases
