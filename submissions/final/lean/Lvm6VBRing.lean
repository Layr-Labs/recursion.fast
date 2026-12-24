-- Direct-Frobenius end phase (`frobEndB`, `subTB.bus = [.G 2, .E 31]`) and T4' at Step-16 `1-SP`
-- (`T0-3L-S6D4-Mid`: `M_32 = 21`, `h = 12`, `SP-NO-SEG0`, single merged `FrobBundle32`, `4×8` `frobCombine`,
-- 13 draws = `B, G(0), D(12)`, threshold `batchT`), sound on `Subfield32.low`-valued stacks.
import PackedBundle0202
import PackedBundle0204
import PackedBundle0268

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset Polynomial
open Lvm6.Ring Lvm6.Tower32
open scoped ENNReal

/-! ## Multiaffinity, schedule, and soundness of `frobEndB` (`subTB.bus = [.G 2, .E 31]`) -/

theorem isMA_spFrobWtB (slotOff : ℕ) (claim : KClaim E2) (k : Fin 32) : IsMA 21 (KBB.spFrobWtB slotOff 12 claim k) := by
  unfold KBB.spFrobWtB
  exact isMA_finsetSum _ _ fun _ _ ↦ isMA_finsetSum _ _ fun _ _ ↦
    isMA_finsetSum _ _ fun _ _ ↦ isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem frobBundleOf_ma (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) (μ : E2) (ts : List E2) :
    (ProgB.frobBundleOf sp o μ ts).Multiaffine 21 := by
  intro k
  refine (multiaffine_iff_mle 21 _).mp (IsMA.multiaffine ?_)
  exact ((SPB.isMA_spFrobWtB_bot sp.1 k).add ((isMA_spFrobWtB 0 sp.2 k).smul _)).add
    ((PhB.isMA_wFrobWtB o k).smul _)

private theorem frobEndB_ma_n (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) (n : ℕ) :
    RetAll (fun fb : FrobBundle32 ↦ fb.Multiaffine 21)
      (e2Sample 2 >>= fun μ ↦ e2Reads n >>= fun ts ↦ pure (ProgB.frobBundleOf sp o μ ts)) :=
  RetAll.bind (RetAll.of_forall (fun μ ↦
    RetAll.bind (RetAll.of_forall (fun ts ↦ frobBundleOf_ma sp o μ ts) (e2Reads n))) (e2Sample 2))

theorem frobEndB_ma (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) :
    RetAll (fun fb : FrobBundle32 ↦ fb.Multiaffine 21) (ProgB.frobEndB sp o) :=
  frobEndB_ma_n sp o 31

private theorem e2_add_self (a : E2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- Summing Frobenius conjugates of `frobBundleOf` recovers
`spBotTrue + μ * spTopTrue + (μ * μ) * wTrue = sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval`. -/
theorem frobBundleOf_holds_imp (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : PhB.OutB) (hry : o.ry.length = Lvm.Typed.yVars) (μ : E2) (ts : List E2)
    (q32 : Stack) (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low)
    (hfb : (ProgB.frobBundleOf sp o μ ts).Holds 21 q32) :
    KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 q32))) 4) 12 sp.1.point sp.1.weights +
      μ * KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 q32)) (SPB.yOfB (unpackStack32 q32))) 12 sp.2.point sp.2.weights +
      (μ * μ) * PhB.wBitTrue q32 o.ry o.c0 o.c1 =
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval := by
  have hsumK : ∀ k : Fin 32,
      frobE2 k.1 (∑ idx : Fin (2 ^ 21), SPB.spFrobWtB_bot sp.1 k (boolPt 21 idx) * ofK2 (q32 idx)) +
      μ * frobE2 k.1 (∑ idx : Fin (2 ^ 21), KBB.spFrobWtB 0 12 sp.2 k (boolPt 21 idx) * ofK2 (q32 idx)) +
      (μ * μ) * frobE2 k.1 (∑ idx : Fin (2 ^ 21), PhB.wFrobWtB o k (boolPt 21 idx) * ofK2 (q32 idx)) =
      frobE2 k.1 ((ProgB.frobBundleOf sp o μ ts).claims k).2 := by
    intro k
    have hk := hfb k
    unfold StackClaim6.Holds ProgB.frobBundleOf at hk
    dsimp only at hk
    have hsplit : ∑ idx : Fin (2 ^ 21),
        (SPB.spFrobWtB_bot sp.1 k (boolPt 21 idx) + invFrobE2 k.1 μ * KBB.spFrobWtB 0 12 sp.2 k (boolPt 21 idx) +
          invFrobE2 k.1 (μ * μ) * PhB.wFrobWtB o k (boolPt 21 idx)) *
          algebraMap K E2 (q32 idx) =
        (∑ idx : Fin (2 ^ 21), SPB.spFrobWtB_bot sp.1 k (boolPt 21 idx) * ofK2 (q32 idx)) +
        invFrobE2 k.1 μ * (∑ idx : Fin (2 ^ 21), KBB.spFrobWtB 0 12 sp.2 k (boolPt 21 idx) * ofK2 (q32 idx)) +
        invFrobE2 k.1 (μ * μ) * (∑ idx : Fin (2 ^ 21), PhB.wFrobWtB o k (boolPt 21 idx) * ofK2 (q32 idx)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ by unfold ofK2; ring
    rw [hsplit] at hk
    have hfk := congrArg (frobE2 k.1) hk
    rw [frobE2_add, frobE2_add, frobE2_mul, frobE2_mul, frobE2_invFrobE2, frobE2_invFrobE2] at hfk
    exact hfk
  have htot := Finset.sum_congr (s₁ := (univ : Finset (Fin 32))) rfl fun k _ ↦ hsumK k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    SPB.spFrobWtB_bot_sum q32 sp.1 hsp.1 hlow,
    SPB.spFrobWtB_top_sum q32 sp.2 hsp.2 hlow,
    PhB.wFrobWtB_sum o (by simp only [Lvm.Typed.yVars] at hry; omega) q32 hlow] at htot
  have hrhs : ∑ k : Fin 32, frobE2 k.1 ((ProgB.frobBundleOf sp o μ ts).claims k).2 =
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval := by
    rw [Fin.sum_univ_succ]
    simp only [ProgB.frobBundleOf, Fin.val_zero, ↓reduceIte, Fin.val_succ,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have h0 : ∀ x : E2, frobE2 0 x = x := fun x ↦ by simp [frobE2]
    rw [h0, add_assoc, e2_add_self, add_zero]
  rw [hrhs] at htot
  exact htot

section FrobSpecB

variable {β : Type} [Finite β] {C : List Ev → Set β}

private theorem frobMu_escape (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) (stk : β → Stack) (R : β → Prop)
    (q : β) (hq : ¬ ((KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
        sp.1.point sp.1.weights = sp.1.value ∧
      KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
        sp.2.point sp.2.weights = sp.2.value ∧
      PhB.wBitTrue (stk q) o.ry o.c0 o.c1 = o.wEval) ∧ R q)) :
    avgE (fun c ↦ indE (powOK 2 c ∧
      (KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
          sp.1.point sp.1.weights +
        e2OfE c * KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
          sp.2.point sp.2.weights +
        (e2OfE c * e2OfE c) * PhB.wBitTrue (stk q) o.ry o.c0 o.c1 =
        sp.1.value + e2OfE c * sp.2.value + (e2OfE c * e2OfE c) * o.wEval ∧ R q))) ≤ errG 2 2 := by
  by_cases hR : R q
  · set a0 := KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
      sp.1.point sp.1.weights
    set a1 := KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
      sp.2.point sp.2.weights
    set a2 := PhB.wBitTrue (stk q) o.ry o.c0 o.c1
    have hne : ¬ (a0 = sp.1.value ∧ a1 = sp.2.value ∧ a2 = o.wEval) := fun h ↦ hq ⟨h, hR⟩
    let P : E2[X] := Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2
    let Q : E2[X] := Polynomial.C sp.1.value + Polynomial.C sp.2.value * Polynomial.X +
      Polynomial.C o.wEval * Polynomial.X ^ 2
    have hPQ : P ≠ Q := by
      intro heq
      apply hne
      have h0 : P.coeff 0 = Q.coeff 0 := congrArg (fun f : E2[X] ↦ f.coeff 0) heq
      have h1 : P.coeff 1 = Q.coeff 1 := congrArg (fun f : E2[X] ↦ f.coeff 1) heq
      have h2 : P.coeff 2 = Q.coeff 2 := congrArg (fun f : E2[X] ↦ f.coeff 2) heq
      simp only [P, Q, coeff_add, coeff_C_mul, coeff_C, coeff_X_zero, coeff_X_one, coeff_X_pow,
        mul_zero, mul_one, add_zero, zero_add,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
        ite_true, ite_false] at h0 h1 h2
      have hX2 : (Polynomial.X : E2[X]).coeff 2 = 0 := by rw [coeff_X]; simp
      simp only [hX2, mul_zero, add_zero, zero_add] at h2
      exact ⟨h0, h1, h2⟩
    have hPdeg : P.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · rw [natDegree_C]; omega
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X]; omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow])
    have hQdeg : Q.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · rw [natDegree_C]; omega
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X]; omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow])
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (sampleG_escape (g := 2) (by norm_num) hPQ hPdeg hQdeg)
    simp only [P, Q, eval_add, eval_mul, eval_pow, eval_C, eval_X, sq]
    have hEq : a0 + e2OfE c * a1 + (e2OfE c * e2OfE c) * a2 =
        sp.1.value + e2OfE c * sp.2.value + (e2OfE c * e2OfE c) * o.wEval := hc.2.1
    rw [mul_comm a1 (e2OfE c), mul_comm sp.2.value (e2OfE c),
      mul_comm a2 (e2OfE c * e2OfE c), mul_comm o.wEval (e2OfE c * e2OfE c)]
    exact hEq
  · have hz : ∀ c, indE (powOK 2 c ∧
      (KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
          sp.1.point sp.1.weights +
        e2OfE c * KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
          sp.2.point sp.2.weights +
        (e2OfE c * e2OfE c) * PhB.wBitTrue (stk q) o.ry o.c0 o.c1 =
        sp.1.value + e2OfE c * sp.2.value + (e2OfE c * e2OfE c) * o.wEval ∧ R q)) = 0 :=
      fun c ↦ by unfold indE; rw [ite_eq_right fun h ↦ absurd h.2.2 hR]
    simp only [hz, avgE, Finset.sum_const_zero, mul_zero, zero_le]

open Classical in
/-- **Direct-Frobenius end soundness on subsingleton candidates (`L₀ = 1`, `εS`)**:
from doom of `spBotTrue = sp.1.value ∧ spTopTrue = sp.2.value ∧ wBitTrue = o.wEval ∧ R`
to doom of `fb.Holds 21 q ∧ R` (`Subfield32.low`-valued candidates). -/
noncomputable def frobEndSpecB (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : PhB.OutB) (hry : o.ry.length = Lvm.Typed.yVars)
    (stk : β → Stack) (R : β → Prop)
    (hlow : ∀ q, R q → ∀ idx < 2 ^ 21, stk q idx ∈ Lvm6.Subfield32.low) :
    Spec (ProgB.frobEndB sp o)
      (Doomed C fun q ↦ (KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
          sp.1.point sp.1.weights = sp.1.value ∧
        KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
          sp.2.point sp.2.weights = sp.2.value ∧
        PhB.wBitTrue (stk q) o.ry o.c0 o.c1 = o.wEval) ∧ R q)
      (fun fb h ↦ Doomed C (fun q ↦ fb.Holds 21 (stk q) ∧ R q) h) Lvm.ASM.εS 0 0 :=
  (doomE2SampleSpec (εmax := Lvm.ASM.εS) (T := 0) hst hcard (g := 2)
    (fun q ↦ (KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
        sp.1.point sp.1.weights = sp.1.value ∧
      KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
        sp.2.point sp.2.weights = sp.2.value ∧
      PhB.wBitTrue (stk q) o.ry o.c0 o.c1 = o.wEval) ∧ R q)
    (fun μ q ↦ (KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
        sp.1.point sp.1.weights +
      μ * KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
        sp.2.point sp.2.weights +
      (μ * μ) * PhB.wBitTrue (stk q) o.ry o.c0 o.c1 =
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval) ∧ R q)
    (errG 2 2) (frobMu_escape sp o stk R)
    (by simpa using errG_le_εS (c := 2) (g := 2) (by unfold grpEps epsS; norm_num))).bind' fun μ ↦
  (e2ReadsSpec (εmax := Lvm.ASM.εS) (T := 0) hst _ zero_le 30).bind' fun ts ↦
  (Spec.ret (Post := fun fb h ↦ Doomed C (fun q ↦ fb.Holds 21 (stk q) ∧ R q) h)
    (ProgB.frobBundleOf sp o μ ts)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hfb, hR⟩ ↦
      ⟨frobBundleOf_holds_imp sp hsp o hry μ ts (stk q) (hlow q hR) hfb, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end FrobSpecB

theorem busOpsB (L : List V.Lev) : opsOf L P17B.subT.bus =
    [.rd, .smp] ++ List.replicate 31 .rd := rfl

theorem frobEndB_follows (L : List V.Lev) (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) :
    Follows (ProgB.frobEndB sp o) (opsOf L P17B.subT.bus) := by
  rw [show P17B.subT.bus = [.G 2] ++ [.E 31] from rfl, opsOf_append]
  exact QK.FollowsQ.follows (Q := fun _ ↦ True)
    ((QK.fq_e2Sample L 2 2).bind fun _ _ ↦ (QK.fq_e2Reads L 31).bind_ret fun _ _ ↦ trivial)

theorem frobEndB_noCommit (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) :
    Stmt.noCommit (ProgB.frobEndB sp o) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((frobEndB_follows (levsB P17B) sp o).noCommit fun ht w hm ↦ by
    rw [busOpsB] at hm; simp at hm) hr

/-! ## The count (`4×8` `frobCombine`, 13 draws) -/

section CountB

/-- §6.5's order at shape B: two commit claims, merged `frobCombine`, rest. -/
def placeRingBH1 (r : StackClaim6) (st : List StackClaim6) : List StackClaim6 :=
  st.take 2 ++ r :: st.drop 2

theorem claimOfBH_eq (fb : FrobBundle32) (st : List StackClaim6) (o : (List E2 × List E2) × E2) :
    ProgB.claimOfBH fb st o = batch o.2 (placeRingBH1 (frobCombine fb o.1.1 o.1.2) st) :=
  rfl

theorem mem_placeRingBH1 {r x : StackClaim6} {st : List StackClaim6} (hx : x ∈ placeRingBH1 r st) :
    x = r ∨ x ∈ st := by
  simp only [placeRingBH1, List.mem_append, List.mem_cons] at hx
  rcases hx with h | h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_drop h)

theorem placeRingBH1_mem {r x : StackClaim6} {st : List StackClaim6} (hx : x ∈ st) :
    x ∈ placeRingBH1 r st := by
  unfold placeRingBH1
  rw [← List.take_append_drop 2 st] at hx
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem r_mem_placeRingBH1 (r : StackClaim6) (st : List StackClaim6) : r ∈ placeRingBH1 r st :=
  List.mem_append_right _ List.mem_cons_self

theorem length_placeRingBH1 (r : StackClaim6) (st : List StackClaim6) :
    (placeRingBH1 r st).length = st.length + 1 := by
  unfold placeRingBH1
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

/-- Challenge space for `4×8` `frobCombine`: `f ∈ E2^4`, `g ∈ E2^8`. -/
abbrev X6_1 : Type := (Fin 4 → E2) × (Fin 8 → E2)

/-- Convert `(X6_1 × E2)` to `ProgB.ringOutB1`'s list form. -/
def outL1 (y : X6_1 × E2) : (List E2 × List E2) × E2 :=
  ((List.ofFn y.1.1, List.ofFn y.1.2), y.2)

/-- Project 13 `E` challenges to `X6_1 × E2`. -/
def outOf13 (f : Fin 13 → E) : X6_1 × E2 :=
  ((fun i ↦ e2OfE (f ⟨i, by omega⟩), fun j ↦ e2OfE (f ⟨4 + j, by omega⟩)), e2OfE (f 12))

theorem ringOutB1_ofFn (f : Fin 13 → E) : ProgB.ringOutB1 (List.ofFn f) = outL1 (outOf13 f) := by
  unfold ProgB.ringOutB1 outL1 outOf13
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
  · apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  · simp [List.getD_eq_getElem?_getD]

variable (M : ℕ)

/-- **The count behind `ringSpecBH`**: for any stack whose `FrobBundle32` or stack claims are false,
at most `(|st| + 2)·|E2|^12` challenge tuples out of `|E2|^13` make the batched claim true. -/
theorem card_badBH_le (fb : FrobBundle32) (st : List StackClaim6) (q : Stack)
    (h : ¬ (fb.Holds M q ∧ ∀ c ∈ st, c.Holds M q)) :
    (univ.filter fun y : X6_1 × E2 ↦ (ProgB.claimOfBH fb st (outL1 y)).Holds M q).card ≤
      (st.length + 2) * (2 ^ 128) ^ 12 := by
  classical
  let D : X6_1 → List E2 := fun x ↦
    (placeRingBH1 (frobCombine fb (List.ofFn x.1) (List.ofFn x.2)) st).map fun c ↦ sdef M c q
  have hDlen : ∀ x, (D x).length = st.length + 1 := fun x ↦ by simp [D, length_placeRingBH1]
  have hcard : (univ.filter fun y : X6_1 × E2 ↦ (ProgB.claimOfBH fb st (outL1 y)).Holds M q) =
      univ.filter fun y : X6_1 × E2 ↦ polyEvalF (D y.1) y.2 = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_iff_sdef, claimOfBH_eq, outL1,
      sdef_batch, D]
  rw [hcard, card_filter_prod_fst']
  have hE : Fintype.card E2 = 2 ^ 128 := card_E2
  have hx : ∀ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card ≤
      st.length + (if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) := by
    intro x
    split_ifs with h0
    · exact (Finset.card_le_univ _).trans (by rw [hE]; omega)
    · have hex : ∃ d ∈ D x, d ≠ 0 := by
        by_contra hall; push_neg at hall; exact h0 hall
      have := card_polyEvalF_zero_le _ hex
      rw [hDlen] at this
      omega
  have hZ : (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0).card ≤ 2 * (2 ^ 128) ^ 11 := by
    by_cases hst : ∀ c ∈ st, c.Holds M q
    · have hnfb : ¬ fb.Holds M q := fun hfb ↦ h ⟨hfb, hst⟩
      have hsub : (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0) ⊆ univ.filter fun x : X6_1 ↦
          sdef M (frobCombine fb (List.ofFn x.1) (List.ofFn x.2)) q = 0 := by
        intro x hx0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
        exact hx0 _ (List.mem_map_of_mem (r_mem_placeRingBH1 _ _))
      exact (Finset.card_le_card hsub).trans (card_frobCombineBad_le M fb q hnfb)
    · have : (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        exact hst fun c hc ↦ (holds_iff_sdef M c q).mpr
          (hall _ (List.mem_map_of_mem (placeRingBH1_mem hc)))
      rw [this, Finset.card_empty]; exact Nat.zero_le _
  have huniv : Fintype.card X6_1 = (2 ^ 128) ^ 12 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, hE, ← pow_add]
  calc ∑ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card
      ≤ ∑ x : X6_1, (st.length + if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) :=
        Finset.sum_le_sum fun x _ ↦ hx x
    _ = (2 ^ 128) ^ 12 * st.length +
          (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0).card * 2 ^ 128 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, huniv, smul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ 128) ^ 12 * st.length + 2 * (2 ^ 128) ^ 11 * 2 ^ 128 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hZ) _
    _ = (st.length + 2) * (2 ^ 128) ^ 12 := by ring

/-- **The batched claim's weight is multiaffine** when `fb` and the stacked claims' weights are. -/
theorem claimOfBH_mleV (fb : FrobBundle32) (st : List StackClaim6) (o : (List E2 × List E2) × E2)
    (hfb : fb.Multiaffine M) (hst : ∀ c ∈ st, Claim.Mle M c) :
    Claim.Mle M (ProgB.claimOfBH fb st o) := by
  rw [claimOfBH_eq]
  refine mle_batch M _ _ fun c hc ↦ ?_
  rcases mem_placeRingBH1 hc with rfl | hc'
  · exact frobCombine_mle M fb hfb _ _
  · exact hst c hc'

end CountB

/-- **The threshold group's count for 13 draws**: at most `T·(2^64)^12·|B|`. -/
theorem card_powOKT_outOf13_le {T : ℕ} (hT : T ≤ 2 ^ 64) (B : X6_1 × E2 → Prop) [DecidablePred B] :
    (univ.filter fun c : Fin 13 → E ↦ powOKT T (c 0) ∧ B (outOf13 c)).card ≤
      T * (2 ^ 64) ^ 12 * (univ.filter B).card := by
  classical
  let Ψ : (Fin 13 → E2) → X6_1 × E2 := fun y ↦
    ((fun i ↦ y ⟨i, by omega⟩, fun j ↦ y ⟨4 + j, by omega⟩), y 12)
  let Y := univ.filter fun y : Fin 13 → E2 ↦ B (Ψ y)
  let Ks := univ.filter fun k : Fin 13 → K ↦ kToNat (k 0) < T
  have h1 : (univ.filter fun c : Fin 13 → E ↦ powOKT T (c 0) ∧ B (outOf13 c)).card ≤
      (Y ×ˢ Ks).card := by
    refine Finset.card_le_card_of_injOn (fun c ↦ (fun i ↦ e2OfE (c i), fun i ↦ (c i).limb 2))
      (fun c hc ↦ ?_) (fun c _ c' _ he ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Y, Ks]
      exact ⟨hc.2, hc.1⟩
    · funext i
      have e1 := congrFun (congrArg Prod.fst he) i
      have e2 := congrFun (congrArg Prod.snd he) i
      exact eSplit.injective (Prod.ext e1 e2)
  have hY : Y.card ≤ (univ.filter B).card := by
    refine Finset.card_le_card_of_injOn Ψ (fun y hy ↦ ?_) (fun y _ y' _ he ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Y] at hy ⊢
      exact hy
    · have e1 := congrArg (fun p ↦ p.1.1) he
      have e2 := congrArg (fun p ↦ p.1.2) he
      have e3 := congrArg (fun p ↦ p.2) he
      simp only [Ψ] at e1 e2 e3
      funext t
      obtain ⟨k, hk⟩ := t
      rcases (show k < 4 ∨ (4 ≤ k ∧ k < 12) ∨ k = 12 by omega) with h | h | h
      · exact congrFun e1 ⟨k, h⟩
      · have := congrFun e2 ⟨k - 4, by omega⟩
        simp only at this
        rwa [show (⟨4 + (k - 4), by omega⟩ : Fin 13) = ⟨k, hk⟩ from Fin.ext (by simp; omega)] at this
      · subst h; exact e3
  have hK : Ks.card ≤ T * (2 ^ 64) ^ 12 := by
    refine (Finset.card_le_card_of_injOn (fun k ↦ (k 0, fun i : Fin 12 ↦ k i.succ))
      (t := (univ.filter fun x : K ↦ kToNat x < T) ×ˢ univ)
      (fun k hk ↦ ?_) (fun k _ k' _ he ↦ ?_)).trans ?_
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Ks] at hk
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Finset.coe_univ]
      exact ⟨hk, Set.mem_univ _⟩
    · funext t
      refine Fin.cases ?_ (fun i ↦ ?_) t
      · exact congrArg Prod.fst he
      · exact congrFun (congrArg Prod.snd he) i
    · rw [Finset.card_product, card_kToNat_ltT hT, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      simp only [BF64.card_bf64, le_refl]
  rw [Finset.card_product] at h1
  calc _ ≤ Y.card * Ks.card := h1
    _ ≤ (univ.filter B).card * (T * (2 ^ 64) ^ 12) := Nat.mul_le_mul hY hK
    _ = _ := by ring

/-- **The 13-draw threshold group's escape is at most `εIB`**:
`|E|^-13·L·T·(2^64)^12·n·(2^128)^12 = L·n·T·2^-192 ≤ εIB` when `L·n ≤ c` and `admitsT c T`. -/
theorem escape_arith13T_le (L n T c : ℕ) (hc : L * n ≤ c) (h : Params17BS.admitsT c T = true) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 *
        ((L : ℝ≥0∞) * ((T * (2 ^ 64) ^ 12 * (n * (2 ^ 128) ^ 12) : ℕ) : ℝ≥0∞)) ≤ Params17BS.εIB_enn := by
  have key : ((2 : ℝ≥0∞) ^ 192)⁻¹ ^ 13 * ((2 ^ 64) ^ 12 * (2 ^ 128) ^ 12) = 2⁻¹ ^ 192 := by
    rw [ENNReal.inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
      show 192 * 13 = (64 * 12 + 128 * 12) + 192 by norm_num, two_inv_pow_mul_two_pow']
  have e : (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 *
        ((L : ℝ≥0∞) * ((T * (2 ^ 64) ^ 12 * (n * (2 ^ 128) ^ 12) : ℕ) : ℝ≥0∞)) =
      ((L * n * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
    rw [card_E, ← key]
    push_cast
    ring
  have h2 := ENNReal.coe_le_coe.mpr (Params17BS.groupT_le_εI h)
  rw [e, ← Params17BS.εIB_coe]
  have h3 : ((L * n * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 ≤ ((c * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
    gcongr
  refine h3.trans (le_of_eq_of_le ?_ h2)
  push_cast
  rfl

section DslB

variable {β : Type}

/-- **§6.5 in doom shape** (`4×8` `frobCombine`, single merged `FrobBundle32`, 13 draws, threshold `batchT`). -/
theorem ringSpecBHv24 [Finite β] {C : List Ev → Set β} {L₀ : ℕ} (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ L₀) (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6)
    (hJ : 1 + st.length ≤ sh.J₀) (hL : L₀ ≤ sh.L₀)
    (hfb : fb.Multiaffine sh.M) (hma : ∀ c ∈ st, Claim.Mle sh.M c) (stk : β → Stack) (R : β → Prop) :
    Nonempty (Spec (ProgB.ringPhaseB sh fb st)
      (Doomed C fun q ↦ (fb.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q)
      (fun out h ↦ Claim.Mle sh.M out ∧ Doomed C (fun q ↦ out.Holds sh.M (stk q) ∧ R q) h)
      Params17BS.εIB_enn 0 0) := by
  classical
  let A : β → Prop := fun q ↦ (fb.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q
  let A' : StackClaim6 → β → Prop := fun out q ↦ out.Holds sh.M (stk q) ∧ R q
  let e : ℝ≥0∞ := (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ((L₀ : ℝ≥0∞) *
    ((Params17BS.batchT * (2 ^ 64) ^ 12 * ((st.length + 2) * (2 ^ 128) ^ 12) : ℕ) : ℝ≥0∞))
  refine ⟨(Spec.require (c := ProgB.ringOKB sh) (Post := fun _ h ↦ Doomed C A h ∧ ProgB.ringOKB sh)
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_⟩
  by_cases hok : ProgB.ringOKB sh
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hok hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨hadm, hT⟩ := hok
  have hmle : ∀ o, Claim.Mle sh.M (ProgB.claimOfBH fb st o) := fun o ↦
    claimOfBH_mleV sh.M fb st o hfb hma
  have heI : e ≤ Params17BS.εIB_enn :=
    escape_arith13T_le L₀ (st.length + 2) Params17BS.batchT ((sh.J₀ + 1) * sh.L₀)
      (by rw [mul_comm]; exact Nat.mul_le_mul (by omega) hL) hadm
  have he1 : e < 1 := lt_of_le_of_lt heI Params17BS.εIB_lt_one
  have he : e + 0 ≤ Params17BS.εIB_enn := by rw [add_zero]; exact heI
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _
    unfold VerifierProgram.require
    split
    · exact NoMoves.ret ()
    · exact NoMoves.fail
  have hnm : NoMoves (ProgB.ringBodyB Params17BS.batchT fb st) :=
    (noMoves_sampleN 13).bind fun l ↦ (hreq _).bind fun _ ↦ NoMoves.ret _
  have hesc : ∀ h₀, Doomed C A h₀ → VerifierProgram.escRet
      (fun o h ↦ Claim.Mle sh.M o ∧ Doomed C (A' o) h) h₀ [] (ProgB.ringBodyB Params17BS.batchT fb st) ≤ e := by
    intro h₀ hpre
    have hfin : (C h₀).Finite := Set.toFinite _
    rw [escRet_doomed_stableP hst (Claim.Mle sh.M) A' h₀ _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ProgB.ringBodyB Params17BS.batchT fb st = (VerifierProgram.sampleChallenges 13).bind
        (fun cs ↦ (VerifierProgram.require (powOKT Params17BS.batchT (cs.headD 0))).bind fun _ ↦
          VerifierProgram.ret (ProgB.claimOfBH fb st (ProgB.ringOutB1 cs))) from rfl, retExp_bind]
    let G : List E → ℝ≥0∞ := fun l ↦ if powOKT Params17BS.batchT (l.headD 0) then
      (if Doomed C (A' (ProgB.claimOfBH fb st (ProgB.ringOutB1 l))) h₀ then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) ↦ VerifierProgram.retExp (fun o (_ : List Ev) ↦
        @ite _ (Claim.Mle sh.M o ∧ Doomed C (A' o) h₀) (Classical.propDecidable _) (0 : ℝ≥0∞) 1)
          h []
          ((VerifierProgram.require (powOKT Params17BS.batchT (l.headD 0))).bind fun _ ↦
            VerifierProgram.ret (ProgB.claimOfBH fb st (ProgB.ringOutB1 l)))) = fun l _ ↦ G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp]
    beta_reduce
    rw [hin, retExp_sampleN]
    have hcover : ∀ f : Fin 13 → E, G (List.ofFn f) ≤ ∑ q ∈ hfin.toFinset,
        (if powOKT Params17BS.batchT (f 0) ∧ A' (ProgB.claimOfBH fb st (outL1 (outOf13 f))) q then 1 else 0 :
          ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOutB1_ofFn]
      split_ifs with hp hd
      · exact zero_le
      · simp only [Doomed, not_forall, not_not, exists_prop] at hd
        obtain ⟨q, hq, hA⟩ := hd
        refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ (if powOKT Params17BS.batchT (f 0) ∧
          A' (ProgB.claimOfBH fb st (outL1 (outOf13 f))) q then 1 else 0 : ℝ≥0∞)) (fun _ _ ↦ zero_le)
            (hfin.mem_toFinset.2 hq))
        rw [if_pos ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ C h₀, (univ.filter fun f : Fin 13 → E ↦ powOKT Params17BS.batchT (f 0) ∧
        A' (ProgB.claimOfBH fb st (outL1 (outOf13 f))) q).card ≤
          Params17BS.batchT * (2 ^ 64) ^ 12 * ((st.length + 2) * (2 ^ 128) ^ 12) := by
      intro q hq
      refine (card_powOKT_outOf13_le hT (fun y ↦ A' (ProgB.claimOfBH fb st (outL1 y)) q)).trans
        (Nat.mul_le_mul_left _ ?_)
      by_cases hR : R q
      · refine (Finset.card_le_card fun y hy ↦ ?_).trans
          (card_badBH_le sh.M fb st (stk q) fun hsc ↦ hpre q hq ⟨hsc, hR⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hy ⊢
        exact hy.1
      · have : (univ.filter fun y : X6_1 × E2 ↦ A' (ProgB.claimOfBH fb st (outL1 y)) q) = ∅ := by
          ext y; simp [A', hR]
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ∑ f : Fin 13 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ∑ f : Fin 13 → E, ∑ q ∈ hfin.toFinset,
            (if powOKT Params17BS.batchT (f 0) ∧ A' (ProgB.claimOfBH fb st (outL1 (outOf13 f))) q
              then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ∑ q ∈ hfin.toFinset,
            ((univ.filter fun f : Fin 13 → E ↦ powOKT Params17BS.batchT (f 0) ∧
              A' (ProgB.claimOfBH fb st (outL1 (outOf13 f))) q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ∑ _q ∈ hfin.toFinset,
            ((Params17BS.batchT * (2 ^ 64) ^ 12 * ((st.length + 2) * (2 ^ 128) ^ 12) : ℕ) :
              ℝ≥0∞) := by
          gcongr with q hq
          exact_mod_cast hone q (hfin.mem_toFinset.1 hq)
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ((L₀ : ℝ≥0∞) *
            ((Params17BS.batchT * (2 ^ 64) ^ 12 * ((st.length + 2) * (2 ^ 128) ^ 12) : ℕ) :
              ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast hcard h₀
      _ = e := rfl
  exact ((doomSep6 (εmax := Params17BS.εIB_enn) (T := 0) hst hcard A).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun _ ↦
    (doomRead hst A he).bind' fun _ ↦ Spec.ofNoMove hnm.noMove he1 hesc

end DslB

open Classical in
private theorem listSpec_ofB {α : Type} {p : VerifierProgram α} {L₀ : ℕ} {Pre' R' : Stack → Prop}
    {Post' : α → Stack → Prop} {Q : α → Prop}
    (H : ∀ {β : Type} [Finite β] (C : List Ev → Set β), Stable C → (∀ hh, (C hh).ncard ≤ L₀) →
      ∀ (stk : β → Stack),
        Nonempty (Spec p (Doomed C (fun q ↦ Pre' (stk q) ∧ R' (stk q)))
          (fun out hist ↦ Q out ∧ Doomed C (fun q ↦ Post' out (stk q) ∧ R' (stk q)) hist) Params17BS.εIB_enn 0 0))
    (C : List Ev → Set Stack) (G : List Ev → Prop) (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀)
    (hfin : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ L₀) :
    Nonempty (Spec p (fun h ↦ G h ∧ Doomed C (fun q ↦ Pre' q ∧ R' q) h)
      (fun out h ↦ Q out ∧ Doomed C (fun q ↦ Post' out q ∧ R' q) h)
      Params17BS.εIB_enn 0 0) := by
  let C' : List Ev → Set Stack := fun h₀ ↦ {q | G h₀ ∧ q ∈ C h₀}
  have hsub (h₀ : List Ev) : C' h₀ ⊆ C h₀ := fun _ hq ↦ hq.2
  have hfin' : ∀ h₀, (C' h₀).Finite := fun h₀ ↦ by
    by_cases hg : G h₀
    · exact (hfin h₀ hg).1.subset (hsub h₀)
    · exact Set.finite_empty.subset fun q hq ↦ hg hq.1
  have hcard : ∀ h₀ (hh : List Ev), (Set.univ : Set ↥(C' h₀)).ncard ≤ L₀ := fun h₀ _ ↦ by
    rw [Set.ncard_univ, Nat.card_coe_set_eq]
    by_cases hg : G h₀
    · exact (Set.ncard_le_ncard (hsub h₀) (hfin h₀ hg).1).trans (hfin h₀ hg).2
    · rw [show C' h₀ = ∅ from Set.eq_empty_of_forall_notMem fun q hq ↦ hg hq.1]; simp
  let S : ∀ h₀ : List Ev, Spec p
      (Doomed (fun _ ↦ (Set.univ : Set ↥(C' h₀))) (fun q ↦ Pre' q.1 ∧ R' q.1))
      (fun out hist ↦ Q out ∧
        Doomed (fun _ ↦ (Set.univ : Set ↥(C' h₀))) (fun q ↦ Post' out q.1 ∧ R' q.1) hist) Params17BS.εIB_enn 0 0 :=
    fun h₀ ↦ (@H ↥(C' h₀) (hfin' h₀).to_subtype (fun _ ↦ Set.univ) (fun _ _ _ ↦ rfl) (hcard h₀)
      Subtype.val).some
  refine ⟨{
    D := fun h₀ l ↦ G h₀ ∧ (S h₀).D h₀ l
    V := fun h₀ l ↦ if G h₀ then (S h₀).V h₀ l else 1
    le_one := ?_, start_D := ?_, start_V := ?_, read := ?_, grind := ?_, commit := ?_,
    sample := ?_, query := ?_, moveEnd := ?_, retEnd := ?_, retDoom := ?_, post := ?_,
    bound := ?_ }⟩
  · intro h₀ l
    split_ifs
    · exact (S h₀).le_one h₀ l
    · exact le_rfl
  · intro h₀ hP; exact ⟨hP.1, (S h₀).start_D h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq⟩
  · intro h₀ hP; simp only [if_pos hP.1]; exact (S h₀).start_V h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq
  · intro h₀ l k x hl ha hD; exact ⟨hD.1, (S h₀).read x hl ha hD.2⟩
  · intro h₀ l b k hl ha hD; exact ⟨hD.1, (S h₀).grind hl ha hD.2⟩
  · intro h₀ l ht w k word hl ha hw hD; exact ⟨hD.1, (S h₀).commit word hl ha hw hD.2⟩
  · intro h₀ l k hl ha
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).sample hl ha
    · simp only [if_neg hg]; rw [Finset.sum_const, Finset.card_univ, nsmul_one]
      exact le_of_eq (ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _))
  · intro h₀ l i ps k rows hl ha hans
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).query hl ha hans
    · simp only [if_neg hg, le_refl]
  · intro h₀ l q hl ha hm hD
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).moveEnd hl ha hm fun h ↦ hD ⟨hg, h⟩
    · simp only [if_neg hg, le_refl]
  · intro h₀ l a hl ha hD
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).retEnd hl ha fun h ↦ hD ⟨hg, h⟩
    · simp only [if_neg hg, le_refl]
  · intro h₀ l a hl ha hD; simp only [if_pos hD.1]; exact (S h₀).retDoom hl ha hD.2
  · intro h₀ l a hl ha hD
    refine ⟨((S h₀).post hl ha hD.2).1, fun q hq hh ↦ ?_⟩
    rw [hG h₀ l hD.1] at hq
    exact ((S h₀).post hl ha hD.2).2 ⟨q, hD.1, hq⟩ (Set.mem_univ _) hh
  · intro h₀ l hl hne hm hD; simp only [if_pos hD.1]; exact (S h₀).bound hl hne hm hD.2

/-- **T4' at shape B (`4×8` `frobCombine`)**: transfers doom from the merged `FrobBundle32` and stack claims
to the batched claim for every `Subfield32.low`-valued stack in `C`. -/
theorem ringSpecBH (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6) (hJ : 1 + st.length ≤ sh.J₀)
    (hfb : fb.Multiaffine sh.M) (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hfin : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Nonempty (Spec (ProgB.ringPhaseB sh fb st)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ (fb.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) ∧
        (∀ x : Fin (2 ^ sh.M), q x ∈ Lvm6.Subfield32.low)) h)
      (fun out h ↦ out.Multiaffine sh.M ∧ Doomed C (fun q ↦ out.Holds sh.M q ∧
        (∀ x : Fin (2 ^ sh.M), q x ∈ Lvm6.Subfield32.low)) h) Params17BS.εIB_enn 0 0) := by
  have hma' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc ↦ (multiaffine_iff_mle sh.M c).mp (hma c hc)
  obtain ⟨S⟩ := listSpec_ofB (L₀ := sh.L₀) (Q := Claim.Mle sh.M)
    (Pre' := fun q ↦ fb.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)
    (R' := fun q ↦ ∀ x : Fin (2 ^ sh.M), q x ∈ Lvm6.Subfield32.low)
    (Post' := fun (out : StackClaim6) q ↦ out.Holds sh.M q) (fun {β} _ C' hst hcard stk ↦
      ringSpecBHv24 hst hcard sh fb st hJ le_rfl hfb hma' stk
        (fun q ↦ ∀ x : Fin (2 ^ sh.M), stk q x ∈ Lvm6.Subfield32.low)) C G hG hfin
  exact ⟨S.mono (fun _ h ↦ h) (fun out _ h ↦ ⟨(multiaffine_iff_mle sh.M out).mpr h.1, h.2⟩)
    le_rfl le_rfl le_rfl⟩

open Classical in
/-- **The ring phase at shape B without doom** (unconditional on `low`-valued candidates in `C`). -/
noncomputable def ringSpecBHU (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6) (hJ : 1 + st.length ≤ sh.J₀)
    (hfb : fb.Multiaffine sh.M) (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Spec (ProgB.ringPhaseB sh fb st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q ∈ C h,
      (∀ x : Fin (2 ^ sh.M), q x ∈ Lvm6.Subfield32.low) → out.Holds sh.M q →
      fb.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) Params17BS.εIB_enn 0 0 :=
  (ringSpecBH sh fb st hJ hfb hma
    (fun h ↦ {q | q ∈ C h ∧ ¬ (fb.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)}) G
    (fun h₀ l hg ↦ by simp only [hC h₀ l hg])
    (fun h hg ↦ by
      have hsub := Set.sep_subset (C h) fun q ↦ ¬ (fb.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)
      exact ⟨(hcard h hg).1.subset hsub, (Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)).some.mono
    (fun _ hg ↦ ⟨hg, fun _ hq hA ↦ hq.2 hA.1⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq hlow ho ↦ by_contra fun hn ↦ hp.2 q ⟨hq, hn⟩ ⟨ho, hlow⟩⟩) le_rfl le_rfl le_rfl

theorem ringOpsL (sh : Shape) (L : List V.Lev) : opsOf L (ringPartB sh) =
    [] ++ ([.smp] ++ ([.rd] ++ (List.replicate 13 .smp ++ ([] ++ [])))) := by
  simp only [opsOf, ringPartB, V.Prims.walk, V.Prims.item, po_rep_draw]
  simp [PO, List.replicate_succ]

theorem ringPhaseB_follows (sh : Shape) (L : List V.Lev) (fb : FrobBundle32) (st : List StackClaim6) :
    Follows (ProgB.ringPhaseB sh fb st) (opsOf L (ringPartB sh)) := by
  rw [ringOpsL]
  exact Follows.bind' (follows_require _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_sampleChallenges 13) fun _ ↦
      Follows.bind' (follows_require _) fun _ ↦ rfl

theorem ringPhaseB_noCommit (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6) :
    Stmt.noCommit (ProgB.ringPhaseB sh fb st) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((ringPhaseB_follows sh sh.levs fb st).noCommit fun ht w hm ↦ by
    rw [ringOpsL] at hm; simp [List.mem_replicate] at hm) hr

theorem retAll_require_bind {α : Type} {c : Prop} {inst : Decidable c} {f : Unit → VerifierProgram α} {Q : α → Prop}
    (h : c → RetAll Q (f ())) : RetAll Q (@VerifierProgram.require c inst >>= f) := by
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · rename_i hc
    exact h hc
  · trivial

end Lvm6
