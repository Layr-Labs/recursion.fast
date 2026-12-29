-- R15 H19 port of ArthurOstapenko #229 Lvm6WhirCommit, its leanVM and recursion.fast predecessors.
import R15Iface
import Lvm6WhirCommit
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

namespace Lvm6.Whir.H19
open Lvm6.Node.R14
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
  Lvm.E2V Finset
open scoped ENNReal
noncomputable def ballC (cs : List (ℕ × ℕ × Word)) : Set Stack :=
  decD '' ↑(tupleList (domE 18 (by norm_num)) (wordE true 0 (0 + 7) 18 cs) (186153 - 7)
    (2 ^ 17 - 1 + 7))

theorem ballD_ballC (h : List Ev) : ballD h = ballC (commits h) := ballD_eq h

noncomputable def evalS (w : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ 24), w (boolPt 24 x) * algebraMap K E2 (q x)

def GoodW (w : List E2 → E2) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∀ q ∈ ballC cs, ∀ q' ∈ ballC cs, q ≠ q' → evalS w q ≠ evalS w q'

noncomputable def tabQ (q : Stack) : (Fin 24 → Bool) → E2 := fun b ↦ algebraMap K E2 (q (bitsToNat b))

theorem eqPt_ofFn {n : ℕ} (u v : Fin n → E2) :
    eqPt (List.ofFn u) (List.ofFn v) = ∏ i, (u i * v i + (1 + u i) * (1 + v i)) := by
  have : List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) (List.ofFn u) (List.ofFn v) =
      List.ofFn fun i ↦ u i * v i + (1 + u i) * (1 + v i) :=
    List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
  rw [eqPt, this, List.prod_ofFn]

theorem boolPt_bits (b : Fin 24 → Bool) :
    boolPt 24 (bitsToNat b) = List.ofFn fun i : Fin 24 ↦ if b i then (1 : E2) else 0 := by
  rw [boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i ↦ by rw [testBit_bitsToNat])

theorem evalS_eq_mle (u : Fin 24 → E2) (q : Stack) :
    evalS (fun pt ↦ eqPt (List.ofFn u) pt) q = mleEval u (tabQ q) := by
  unfold evalS
  rw [← (bitsEquiv 24).sum_comp]
  simp only [mleEval, mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [bitsEquiv_val, boolPt_bits, eqPt_ofFn, mul_comm]
  unfold tabQ
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases hb : b i
  · simp only [hb, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero,
      MvPolynomial.eval_X]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
      map_sub, MvPolynomial.eval_X, map_one]
    rw [CharTwo.sub_eq_add]

theorem decD_periodic (U : Tup E2 (0 + 7)) (x : ℕ) :
    decD U x = decD U (bitsToNat fun i : Fin 24 ↦ x.testBit i) := by
  have e1 : (fun i : Fin (0 + 7) ↦ (bitsToNat fun i : Fin 24 ↦ x.testBit i).testBit (17 + i)) =
      fun i : Fin (0 + 7) ↦ x.testBit (17 + i) := funext fun i ↦
    testBit_bitsToNat (fun i : Fin 24 ↦ x.testBit i) (Fin.natAdd 17 i)
  have e2 : (fun i : Fin 17 ↦ (bitsToNat fun i : Fin 24 ↦ x.testBit i).testBit i) =
      fun i : Fin 17 ↦ x.testBit i := funext fun i ↦
    testBit_bitsToNat (fun i : Fin 24 ↦ x.testBit i) (Fin.castAdd 7 i)
  show _ = (lowMsgF 17 (U fun i ↦ (bitsToNat fun i : Fin 24 ↦ x.testBit i).testBit (17 + i))
    fun i ↦ (bitsToNat fun i : Fin 24 ↦ x.testBit i).testBit i).re
  rw [e1, e2]
  rfl

theorem tabQ_ne {cs : List (ℕ × ℕ × Word)} {q q' : Stack} (hq : q ∈ ballC cs) (hq' : q' ∈ ballC cs)
    (hne : q ≠ q') : tabQ q ≠ tabQ q' := by
  obtain ⟨U, -, rfl⟩ := hq
  obtain ⟨U', -, rfl⟩ := hq'
  intro ht
  apply hne
  funext x
  rw [decD_periodic U x, decD_periodic U' x]
  exact (algebraMap K E2).injective (congrFun ht _)

theorem ballC_finite (cs : List (ℕ × ℕ × Word)) : (ballC cs).Finite :=
  Set.Finite.image _ (Finset.finite_toSet _)

theorem ballC_card (cs : List (ℕ × ℕ × Word)) : (ballC_finite cs).toFinset.card ≤ 49 := by
  rw [← Set.ncard_eq_toFinset_card _ (ballC_finite cs)]
  have := ballD_card ([Ev.commit 0 0 fun _ ↦ []] ++ [])
  unfold ballC
  refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

open Classical in

theorem card_collide_le (cs : List (ℕ × ℕ × Word)) :
    (univ.filter fun u : Fin 24 → E2 ↦ ¬ GoodW (fun pt ↦ eqPt (List.ofFn u) pt) cs).card ≤
      Nat.choose 49 2 * 24 * Fintype.card E2 ^ 23 := by
  set B := (ballC_finite cs).toFinset
  let bad : Finset Stack → Finset (Fin 24 → E2) := fun s ↦
    univ.filter fun u ↦ ∃ q ∈ s, ∃ q' ∈ s, q ≠ q' ∧ mleEval u (tabQ q) = mleEval u (tabQ q')
  have hsub : (univ.filter fun u : Fin 24 → E2 ↦ ¬ GoodW (fun pt ↦ eqPt (List.ofFn u) pt) cs) ⊆
      (B.powersetCard 2).biUnion bad := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodW, not_forall, not_not,
      exists_prop] at hu
    obtain ⟨q, hq, q', hq', hne, he⟩ := hu
    refine Finset.mem_biUnion.mpr ⟨{q, q'}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (ballC_finite cs).mem_toFinset.mpr hq
      · rw [Finset.mem_singleton.mp hr]; exact (ballC_finite cs).mem_toFinset.mpr hq'
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, by simp, q', by simp, hne, ?_⟩
      rwa [evalS_eq_mle, evalS_eq_mle] at he
  have hbad : ∀ s ∈ B.powersetCard 2, (bad s).card ≤ 24 * Fintype.card E2 ^ 23 := by
    intro s hs
    obtain ⟨hsB, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hq := (ballC_finite cs).mem_toFinset.mp (hsB (Finset.mem_insert_self q {q'}))
    have hq' := (ballC_finite cs).mem_toFinset.mp
      (hsB (Finset.mem_insert_of_mem (Finset.mem_singleton_self q')))
    refine le_trans (Finset.card_le_card fun u hu ↦ ?_) (card_mle_eq_le (tabQ_ne hq hq' hne))
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨a, ha, b, hb, hab, he⟩ := hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact he
    · exact he.symm
    · exact absurd rfl hab
  calc _ ≤ ((B.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ B.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B.powersetCard 2, 24 * Fintype.card E2 ^ 23 := Finset.sum_le_sum hbad
    _ = B.card.choose 2 * (24 * Fintype.card E2 ^ 23) := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ Nat.choose 49 2 * (24 * Fintype.card E2 ^ 23) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (ballC_card cs))
    _ = _ := by ring

noncomputable def eOod0 : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ 15 * ((Nat.choose 49 2 * 24 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)

theorem eOod0_le : eOod0 ≤ 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by
  unfold eOod0
  rw [card_E2]
  exact adm_le (by decide)

open Classical in
theorem grpE_good_le (cs : List (ℕ × ℕ × Word)) :
    grpE E2 15 23 (fun u ↦ ¬ (cs.length = 1 ∧ GoodW (fun pt ↦ eqPt (List.ofFn u) pt) cs)) ≤
      eOod0 ∨ cs.length ≠ 1 := by
  by_cases hl : cs.length = 1
  · left
    unfold grpE eOod0
    have hq : Fintype.card E2 ≠ 0 := Fintype.card_ne_zero
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 15 * (((Nat.choose 49 2 * 24 : ℕ) : ℝ≥0∞) *
            (Fintype.card E2 : ℝ≥0∞) ^ 23) / (Fintype.card E2 : ℝ≥0∞) ^ (23 + 1) := by
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := univ.filter fun u ↦
            ¬ GoodW (fun pt ↦ eqPt (List.ofFn u) pt) cs) fun u hu ↦ ?_)) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact fun h ↦ hu ⟨hl, h⟩
          · exact_mod_cast card_collide_le cs
      _ = _ := by rw [← mul_assoc, ennr_div_pow _ hq]
  · exact Or.inr hl

theorem avgN_zero_le : ∀ (n : ℕ), avgN n (fun _ ↦ (0 : ℝ≥0∞)) ≤ 0
  | 0 => le_rfl
  | n + 1 => avgE_le_of_le fun _ ↦ avgN_zero_le n

theorem grpEsc_false {g k : ℕ} {P : Prop} (hP : ¬ P) : grpEsc g k (fun _ ↦ P) ≤ 0 := by
  unfold grpEsc
  refine avgE_le_of_le fun c ↦ ?_
  split_ifs
  · simp only [indE_of_not hP]
    exact avgN_zero_le k
  · exact le_rfl

noncomputable def grp6_keep (g k : ℕ) (Inv : List (ℕ × ℕ × Word) → Prop) :
    Spec (grp6 g k) (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) Lvm6.εI 0 0 :=
  (Spec.exPre (Pre := fun cs₀ h ↦ Doomed (cmap cs₀) (onTrue (¬ Inv cs₀)) h) fun cs₀ ↦
    (doomGrp6 (εmax := Lvm6.εI) (T := 0) (cmap_stable cs₀) (cmap_card cs₀) (onTrue (¬ Inv cs₀))
      (fun _ ↦ onTrue (¬ Inv cs₀)) 0 (fun q hq ↦ by
        cases q with
        | false => exact absurd trivial hq
        | true => exact grpEsc_false (P := ¬ Inv cs₀) hq) εI_lt_one (by simp)).mono (fun _ h ↦ h)
      (fun _ h hp ↦ by
        obtain ⟨hc, hI⟩ := doomed_onTrue.mp hp.2
        rw [hc]
        exact not_not.mp hI) le_rfl le_rfl le_rfl).mono
    (fun h hI ↦ ⟨commits h, doomed_onTrue.mpr ⟨rfl, not_not.mpr hI⟩⟩) (fun _ _ h ↦ h) le_rfl
    le_rfl le_rfl

theorem ofFn_gv {n : ℕ} {z : List E2} (hz : z.length = n) : List.ofFn (gv (k := n) z) = z :=
  List.ext_getElem (by simp [hz]) fun i h1 h2 ↦ by
    simp only [List.getElem_ofFn, gv]
    rw [List.getD_eq_getElem _ _ h2]

noncomputable def commitPD (ht wd : ℕ) : VerifierProgram StackClaim6 :=
  VerifierProgram.readCommitment ht wd >>= fun _ ↦ e2Sep >>= fun _ ↦ grp6 15 23 >>= fun z ↦
    e2Read >>= fun y ↦ pure (fun pt ↦ eqPt z pt, y)

noncomputable def cCommit (ht wd : ℕ) :
    Spec (VerifierProgram.readCommitment ht wd) (fun h ↦ h = [])
      (fun _ h ↦ (commits h).length = 1) Lvm6.εI 0 0 :=
  Spec.commitP (Pre := fun h ↦ h = []) (Post := fun _ h ↦ (commits h).length = 1) ht wd
    (fun h₀ W hP _ ↦ by subst hP; rfl) (by positivity)

noncomputable def cSep : Spec e2Sep (fun h ↦ (commits h).length = 1)
    (fun _ h ↦ (commits h).length = 1) Lvm6.εI 0 0 :=
  chalE2.sepSpec (fun cs ↦ cs.length = 1) Lvm6.εI 0

noncomputable def cGrp0 : Spec (grp6 15 23) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ ((commits h).length = 1 ∧ GoodW (fun pt ↦ eqPt (List.ofFn (gv (k := 24) z)) pt)
      (commits h)) ∧ z.length = 24) Lvm6.εI 0 0 :=
  ((chalE2.grpSpec 15 23 (by show 15 ≤ 64; norm_num) (fun cs ↦ cs.length = 1)
      (fun u cs ↦ cs.length = 1 ∧ GoodW (fun pt ↦ eqPt (List.ofFn u) pt) cs) eOod0
      (eOod0_le.trans_lt εI_lt_one)
      (fun cs hl ↦ (grpE_good_le cs).resolve_right fun h ↦ h hl)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) eOod0_le le_rfl le_rfl).traceAnd (fun z _ ↦ z.length = 24)
    (fun _ _ _ _ _ ha ↦ by
      obtain ⟨x, c, cs, -, hl, rfl⟩ := grp6_run ha
      simp [hl])

noncomputable def cGrp : Spec (grp6 15 23) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ (commits h).length = 1 ∧ GoodW (fun pt ↦ eqPt z pt) (commits h)) Lvm6.εI 0 0 :=
  cGrp0.mono (fun _ h ↦ h) (fun z h hp ↦ by
      obtain ⟨⟨hl, hg⟩, hz⟩ := hp
      rw [ofFn_gv hz] at hg
      exact ⟨hl, hg⟩) le_rfl le_rfl le_rfl

noncomputable def cRead (z : List E2) : Spec e2Read
    (fun h ↦ (commits h).length = 1 ∧ GoodW (fun pt ↦ eqPt z pt) (commits h))
    (fun _ h ↦ (commits h).length = 1 ∧ GoodW (fun pt ↦ eqPt z pt) (commits h)) Lvm6.εI 0 0 :=
  readFSpec chalE2 (εmax := Lvm6.εI)
    (Inv := fun cs ↦ cs.length = 1 ∧ GoodW (fun pt ↦ eqPt z pt) cs) (by positivity)

def CorePost (c₀ : StackClaim6) (h : List Ev) : Prop :=
  (commits h).length = 1 ∧ ∃ z : List E2, ∃ y : E2, c₀ = (fun pt ↦ eqPt z pt, y) ∧
    GoodW (fun pt ↦ eqPt z pt) (commits h)

noncomputable def commitCore (ht wd : ℕ) :
    Spec (commitPD ht wd) (fun h ↦ h = []) CorePost Lvm6.εI 0 0 :=
  (cCommit ht wd).bind' fun _ ↦ cSep.bind' fun _ ↦ cGrp.bind' fun z ↦ (cRead z).bind' fun y ↦
    (Spec.ret (Post := CorePost) (fun pt ↦ eqPt z pt, y)).mono
      (fun _ hp ↦ ⟨hp.1, z, y, rfl, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem holds_iff (c : StackClaim6) (q : Stack) : c.Holds 24 q ↔ evalS c.1 q = c.2 := Iff.rfl

noncomputable def commitSpecKey (ht wd : ℕ) :
    Spec (commitPD ht wd) (fun h ↦ h = [])
      (fun c₀ h ↦ ID.pinned h ∧ (commits h).length = 1 ∧ ID.Tied 24 c₀ h) Lvm6.εI 0 0 :=
  ((commitCore ht wd).traceAnd (fun c₀ h ↦ c₀ = claim0 h ∧ HasOod h)
    (fun h₀ l c₀ hp _ ha ↦ by
      subst hp
      obtain ⟨W, b, x, c, cs, y, rfl, hcs, rfl⟩ := commit6_run ha
      obtain ⟨h1, h2⟩ := claim0_run (ht := ht) (wd := wd) W b x c y cs hcs
      simpa using ⟨h1.symm, h2⟩)).mono (fun _ h ↦ h)
    (fun c₀ h hp ↦ by
      obtain ⟨⟨hl, z, y, hc0, hg⟩, hcl, hood⟩ := hp
      have h1 : (claim0 h).1 = fun pt ↦ eqPt z pt := by rw [← hcl, hc0]
      refine ⟨⟨hood, fun q hq q' hq' ↦ ?_⟩, hl, fun q hqb ↦ ?_⟩
      · by_contra hne
        have hb := ballD_ballC h
        have e1 := (holds_iff _ _).mp hq.2
        have e2 := (holds_iff _ _).mp hq'.2
        rw [h1] at e1 e2
        exact hg q (hb ▸ hq.1) q' (hb ▸ hq'.1) hne (e1.trans e2.symm)
      · rw [hcl]
        exact ⟨fun hh ↦ ⟨hqb, hh⟩, fun hh ↦ hh.2⟩) le_rfl le_rfl le_rfl

end Lvm6.Whir.H19

#print axioms Lvm6.Whir.H19.decD_periodic
#print axioms Lvm6.Whir.H19.card_collide_le
#print axioms Lvm6.Whir.H19.eOod0_le
#print axioms Lvm6.Whir.H19.commitSpecKey
