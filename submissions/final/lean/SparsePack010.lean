import SparsePack007
import TerminalStorage
import Lvm6VBRing
import PackedBundle0266

section ScopeUnifiedTypedRead
namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters Lvm6 Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

/-- Only packed Boolean planes require the separate Frobenius claim.
    All other private typed cells read at most one physical word. -/
def address (y : Nat) : Option Nat :=
  if y < trY then moved y
  else if y < sigY then if y-trY < 34875 then some (streamBase+(y-trY)) else none
  else if y < pubY then if y-sigY < 597 then some (sigBase+(y-sigY)) else none
  else if y < xsY then none
  else if y < ysY then
    let z := y-xsY
    if 60 ≤ z%512 ∧ z%512 < 509 then some (xAddr (z%512-60) (z/512)) else none
  else if y < mdY then
    let z := y-ysY
    if 60 ≤ z%512 ∧ z%512 < 509 then some (yAddr (2052+(z%512-60)) (z/512)) else none
  else if y < oneY then some (yAddr 2051 (y-mdY))
  else none

def known (pub : Nat → K) (y : Nat) : K :=
  if y < trY then 0
  else if y < sigY then
    if y-trY < 34875 then 0
    else if y-trY < 34884 then K.ofLane (Lvm.QLink.padLane 279000 (y-trY)).toUInt64 else 0
  else if y < pubY then 0
  else if y < xsY then pub (y-pubY)
  else if y = oneY then 1 else 0

attribute [local irreducible] trY sigY pubY xsY ysY mdY oneY
theorem address_lt {y i : Nat} (h : address y = some i) : i < 2^20 := by
  unfold address at h
  dsimp only at h
  split at h
  · have := (moved_range h).2.1
    unfold streamBase at this
    omega
  · have limits : xsY = 1117184 ∧ ysY = 1125888 ∧ mdY = 1127936 ∧ oneY = 1127940 := by decide +kernel
    obtain ⟨hx,hy,hm,ho⟩ := limits
    split at h
    · split at h
      · rw [← Option.some.inj h]
        unfold streamBase
        omega
      · cases h
    split at h
    · split at h
      · rw [← Option.some.inj h]
        unfold sigBase streamBase
        omega
      · cases h
    split at h
    · cases h
    split at h
    · split at h
      · rw [← Option.some.inj h]
        unfold xAddr xBase
        omega
      · cases h
    split at h
    · split at h
      · rw [← Option.some.inj h]
        unfold yAddr rows states
        omega
      · cases h
    split at h
    · rw [← Option.some.inj h]
      unfold yAddr rows states
      omega
    · cases h

theorem view_split (q : Stack) (pub : Nat → K) (y : Nat) :
    view q pub y = (address y).elim 0 (unpackStack32 q) + bits q y + known pub y := by
  by_cases small : y < trY
  · simp only [view, address, known, small, ↓reduceIte, committed, add_zero]
  have zero : bits q y = 0 := by
    have : ¬ isBit y := by unfold isBit page; unfold trY at small; omega
    simp [bits, this]
  rw [zero, add_zero]
  have hm (r l : Nat) (hr : r < 449) : msg q (2052+r) l = unpackStack32 q (xAddr r l) := by
    simp [msg, show ¬ 2052+r < 2052 by omega, show 2052+r < 2501 by omega]
  simp only [view, address, known, small, ↓reduceIte]
  by_cases ht : y < sigY
  · simp only [ht, ↓reduceIte, stream]
    split <;> simp [*]
  by_cases hs : y < pubY
  · simp only [ht, hs, ↓reduceIte, signature]
    split <;> simp
  by_cases hp : y < xsY
  · simp [ht, hs, hp]
  simp only [ht, hs, hp, ↓reduceIte]
  have h1 : ysY ≤ oneY := by decide +kernel
  have h2 : mdY ≤ oneY := by decide +kernel
  by_cases hx : y < ysY
  · simp only [hx, show y ≠ oneY by omega, ↓reduceIte, window, add_zero]
    split
    · exact hm _ _ (by omega)
    · rfl
  by_cases hy : y < mdY
  · simp only [hx, hy, show y ≠ oneY by omega, ↓reduceIte, window, add_zero]
    split <;> rfl
  simp only [hx, hy, ↓reduceIte]
  split
  · simp [show y ≠ oneY by omega]
  · simp

end Packed674.Unified.Terminal.Placement
end ScopeUnifiedTypedRead

section ScopeUnifiedTypedWeight
namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6 Lvm6.K Lvm6.Ring Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section

def tapWeight (y : Nat) (p : List E2) :=
  (address y).elim 0 fun i => eqAtF p i

theorem tap_dot (q : Stack) (y : Nat) :
    ∑ i ∈ range (2^20), tapWeight y (boolPt 20 i) * algebraMap K E2 (q i) =
    algebraMap K E2 ((address y).elim 0 q) := by
  unfold tapWeight
  cases h : address y with
  | none => simp
  | some a =>
    have ha := address_lt h
    simp only [Option.elim, Ty.boolPt_eq_bitsF]
    rw [sum_eq_single a]
    · rw [eqAtF_bitsF_lt ha ha, ite_eq_left rfl, one_mul]
    · intro i hi hne
      rw [eqAtF_bitsF_lt (mem_range.mp hi) ha, ite_eq_right (Ne.symm hne), zero_mul]
    · exact fun hn => absurd (mem_range.mpr ha) hn

def typedWeight (n : Nat) (r p : List E2) :=
  ∑ y ∈ range n, eqAtF r y * tapWeight y p

theorem typed_ma (n : Nat) (r : List E2) : IsMA 20 (typedWeight n r) := by
  induction n with
  | zero => unfold typedWeight; simpa using isMA_const 0 20
  | succ n ih =>
    have ht : IsMA 20 (tapWeight n) := by
      unfold tapWeight
      cases address n with
      | none => exact isMA_const 0 20
      | some a => exact isMA_eqAtF 20 a
    unfold typedWeight at ih ⊢
    simpa only [sum_range_succ] using ih.add (ht.smul (eqAtF r n))

def atPoint (n : Nat) (r : List E2) (f : Nat → K) :=
  ∑ y ∈ range n, eqAtF r y * algebraMap K E2 (f y)

theorem typed_dot (q : Stack) (n : Nat) (r : List E2) :
    ∑ i : Fin (2^20), typedWeight n r (boolPt 20 i) * algebraMap K E2 (q i) =
    atPoint n r (fun y => (address y).elim 0 q) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => typedWeight n r (boolPt 20 i) * algebraMap K E2 (q i)) (2^20)]
  simp only [typedWeight, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← mul_sum, tap_dot]

def typedClaim (r : List E2) (v : E2) : StackClaim6 :=
  liftTower (typedWeight (2^21) r, v)

theorem typed_multiaffine (r : List E2) (v : E2) : (typedClaim r v).Multiaffine 21 := by
  unfold typedClaim
  generalize (2^21 : Nat) = n
  apply liftTower_multiaffine 20
  apply IsMA.multiaffine
  exact typed_ma n r

theorem typed_iff (q : Stack) (pub : Nat → K) (r : List E2) (v : E2) :
    (typedClaim r (v - atPoint (2^21) r (known pub) - atPoint (2^21) r (bits q))).Holds 21 q ↔
      atPoint (2^21) r (view q pub) = v := by
  unfold typedClaim
  rw [liftTower_holds_iff 20]
  unfold StackClaim6.Holds
  dsimp only
  rw [typed_dot, eq_sub_iff_add_eq, eq_sub_iff_add_eq]
  simp only [atPoint, view_split, map_add, mul_add, sum_add_distrib]

end
end Packed674.Unified.Terminal.Placement
end ScopeUnifiedTypedWeight

section ScopeUnifiedPlanes
namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6 Lvm6.K Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section

def planeTerm (y : Nat) (r : List E2) (k : Fin 32) (p : List E2) : E2 :=
  if h : isBit y then
    let j : Fin 32 := ⟨y/page-32, by have := (bit_range h).1; omega⟩
    invFrobE2 k.val (eqAtF r y) * tau32E2 j * eqAtF p (2*bitBase+y%page)
  else 0

def planeWeight (n : Nat) (r : List E2) (k : Fin 32) (p : List E2) :=
  ∑ y ∈ range n, planeTerm y r k p

theorem plane_ma (n : Nat) (r : List E2) (k : Fin 32) : IsMA 21 (planeWeight n r k) := by
  induction n with
  | zero => unfold planeWeight; simpa using isMA_const 0 21
  | succ n ih =>
    have ht : IsMA 21 (planeTerm n r k) := by
      unfold planeTerm
      by_cases h : isBit n
      · simp only [h, ↓reduceDIte]
        exact (isMA_eqAtF _ _).smul _
      · simp only [h, ↓reduceDIte]
        exact isMA_const 0 21
    unfold planeWeight at ih ⊢
    simpa only [sum_range_succ] using ih.add ht

theorem single_plane (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low)
    (y : Nat) (r : List E2) :
    ∑ k : Fin 32, frobE2 k.val
      (∑ i ∈ range (2^21), planeTerm y r k (boolPt 21 i) * ofK2 (q i)) =
    eqAtF r y * algebraMap K E2 (bits q y) := by
  by_cases h : isBit y
  · let a := 2*bitBase+y%page
    let b : Fin 32 := ⟨y/page-32, by have := (bit_range h).1; omega⟩
    have ha : a < 2^21 := (bit_range h).2
    have hb : algebraMap K E2 (bits q y) = bitOf32 (q a) b := by
      simp only [bits, h, ↓reduceIte, bitOf32, a, b]
      rw [show (K.lane (q (2*bitBase+y%page))).toNat =
        (q (2*bitBase+y%page)).toBitVec.toNat from rfl]
      split <;> simp
    rw [hb, bitOf32_eq_tr32 (low a ha), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single a]
    · simp only [planeTerm, h, ↓reduceDIte, Ty.boolPt_eq_bitsF]
      rw [eqAtF_bitsF_lt ha ha, ite_eq_left rfl, mul_one, mul_assoc, frobE2_mul, frobE2_invFrobE2]
    · intro i hi hn
      simp only [planeTerm, h, ↓reduceDIte, Ty.boolPt_eq_bitsF]
      rw [eqAtF_bitsF_lt (mem_range.mp hi) ha, ite_eq_right (Ne.symm hn), mul_zero, zero_mul]
    · exact fun hn => absurd (mem_range.mpr ha) hn
  · simp [planeTerm, bits, h, frobE2_zero]

theorem plane_sum (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low)
    (n : Nat) (r : List E2) :
    ∑ k : Fin 32, frobE2 k.val
      (∑ i : Fin (2^21), planeWeight n r k (boolPt 21 i) * ofK2 (q i)) =
    atPoint n r (bits q) := by
  have e (k : Fin 32) :
      ∑ i : Fin (2^21), planeWeight n r k (boolPt 21 i) * ofK2 (q i) =
      ∑ y ∈ range n, ∑ i ∈ range (2^21), planeTerm y r k (boolPt 21 i) * ofK2 (q i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => planeWeight n r k (boolPt 21 i) * ofK2 (q i)) (2^21)]
    simp only [planeWeight, sum_mul]
    rw [sum_comm]
  simp only [e]
  simp_rw [frobE2_sum (range n)]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => single_plane q low y r

end
end Packed674.Unified.Terminal.Placement
end ScopeUnifiedPlanes

section ScopeUnifiedFrob
namespace Packed674.Unified.Terminal.Batch
open Lvm6 Placement
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset Polynomial
open Lvm6.Ring Lvm6.Tower32
open scoped ENNReal


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

structure Evaluation where
  ry : List E2
  wEval : E2

def target (top : Bool) (c : KClaim E2) :=
  c.value - spongeValue top c (fun _ => 0)

def actual (top : Bool) (c : KClaim E2) (q : Stack) :=
  spongeValue top c q - spongeValue top c (fun _ => 0)

theorem weight_sum (top : Bool) (claim : KClaim E2) (hs : KBB.ClaimShapeB 12 claim)
    (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low) :
    (∑ k : Fin 32, frobE2 k.1
      (∑ i : Fin (2^21), physicalWeight top claim k (boolPt 21 i) * ofK2 (q i))) =
      actual top claim q :=
  eq_sub_iff_add_eq.mpr (physical_sum top claim hs q low)

noncomputable def frobBundleOf (sp : KClaim E2 × KClaim E2) (o : Evaluation) (μ : E2) (ts : List E2) : FrobBundle32 :=
  let tK : Fin 32 → E2 := fun k ↦
    if k.1 = 0 then
      target false sp.1 + μ * target true sp.2 + (μ * μ) * o.wEval + ∑ j : Fin 31, frobE2 (j.1 + 1) (ts.getD j.1 0)
    else
      ts.getD (k.1 - 1) 0
  ⟨fun k ↦ (fun pt ↦
    physicalWeight false sp.1 k pt + invFrobE2 k.1 μ * physicalWeight true sp.2 k pt +
      invFrobE2 k.1 (μ * μ) * planeWeight (2^21) o.ry k pt, tK k)⟩

/-- **Merged Direct-Frobenius end phase (`subTB.bus = [.G 2, .E 31]`)**:
draws `μ` (`G(2)`), reads 31 conjugate evaluations `t_1..t_31` (`E(31)`), returns `frobBundleOf sp o μ ts`. -/
noncomputable def frobEndB (sp : KClaim E2 × KClaim E2) (o : Evaluation) : VerifierProgram FrobBundle32 :=
  e2Sample 2 >>= fun μ ↦
  e2Reads 31 >>= fun ts ↦
  pure (frobBundleOf sp o μ ts)
theorem frobBundleOf_ma (sp : KClaim E2 × KClaim E2) (o : Evaluation) (μ : E2) (ts : List E2) :
    (frobBundleOf sp o μ ts).Multiaffine 21 := by
  intro k
  refine (multiaffine_iff_mle 21 _).mp (IsMA.multiaffine ?_)
  exact ((physical_ma false sp.1 k).add ((physical_ma true sp.2 k).smul _)).add
    ((plane_ma (2^21) o.ry k).smul _)

private theorem frobEndB_ma_n (sp : KClaim E2 × KClaim E2) (o : Evaluation) (n : ℕ) :
    RetAll (fun fb : FrobBundle32 ↦ fb.Multiaffine 21)
      (e2Sample 2 >>= fun μ ↦ e2Reads n >>= fun ts ↦ pure (frobBundleOf sp o μ ts)) :=
  RetAll.bind (RetAll.of_forall (fun μ ↦
    RetAll.bind (RetAll.of_forall (fun ts ↦ frobBundleOf_ma sp o μ ts) (e2Reads n))) (e2Sample 2))

theorem frobEndB_ma (sp : KClaim E2 × KClaim E2) (o : Evaluation) :
    RetAll (fun fb : FrobBundle32 ↦ fb.Multiaffine 21) (frobEndB sp o) :=
  frobEndB_ma_n sp o 31

private theorem e2_add_self (a : E2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- Summing Frobenius conjugates of `frobBundleOf` recovers
`spBotTrue + μ * spTopTrue + (μ * μ) * wTrue = target false sp.1 + μ * target true sp.2 + (μ * μ) * o.wEval`. -/
theorem frobBundleOf_holds_imp (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : Evaluation) (μ : E2) (ts : List E2)
    (q32 : Stack) (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low)
    (hfb : (frobBundleOf sp o μ ts).Holds 21 q32) :
    actual false sp.1 q32 +
      μ * actual true sp.2 q32 +
      (μ * μ) * atPoint (2^21) o.ry (bits q32) =
      target false sp.1 + μ * target true sp.2 + (μ * μ) * o.wEval := by
  have hsumK : ∀ k : Fin 32,
      frobE2 k.1 (∑ idx : Fin (2 ^ 21), physicalWeight false sp.1 k (boolPt 21 idx) * ofK2 (q32 idx)) +
      μ * frobE2 k.1 (∑ idx : Fin (2 ^ 21), physicalWeight true sp.2 k (boolPt 21 idx) * ofK2 (q32 idx)) +
      (μ * μ) * frobE2 k.1 (∑ idx : Fin (2 ^ 21), planeWeight (2^21) o.ry k (boolPt 21 idx) * ofK2 (q32 idx)) =
      frobE2 k.1 ((frobBundleOf sp o μ ts).claims k).2 := by
    intro k
    have hk := hfb k
    unfold StackClaim6.Holds frobBundleOf at hk
    dsimp only at hk
    have hsplit : ∑ idx : Fin (2 ^ 21),
        (physicalWeight false sp.1 k (boolPt 21 idx) + invFrobE2 k.1 μ * physicalWeight true sp.2 k (boolPt 21 idx) +
          invFrobE2 k.1 (μ * μ) * planeWeight (2^21) o.ry k (boolPt 21 idx)) *
          algebraMap K E2 (q32 idx) =
        (∑ idx : Fin (2 ^ 21), physicalWeight false sp.1 k (boolPt 21 idx) * ofK2 (q32 idx)) +
        invFrobE2 k.1 μ * (∑ idx : Fin (2 ^ 21), physicalWeight true sp.2 k (boolPt 21 idx) * ofK2 (q32 idx)) +
        invFrobE2 k.1 (μ * μ) * (∑ idx : Fin (2 ^ 21), planeWeight (2^21) o.ry k (boolPt 21 idx) * ofK2 (q32 idx)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ by unfold ofK2; ring
    rw [hsplit] at hk
    have hfk := congrArg (frobE2 k.1) hk
    rw [frobE2_add, frobE2_add, frobE2_mul, frobE2_mul, frobE2_invFrobE2, frobE2_invFrobE2] at hfk
    exact hfk
  have htot := Finset.sum_congr (s₁ := (univ : Finset (Fin 32))) rfl fun k _ ↦ hsumK k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    weight_sum false sp.1 hsp.1 q32 hlow,
    weight_sum true sp.2 hsp.2 q32 hlow,
    plane_sum q32 hlow (2^21) o.ry] at htot
  have hrhs : ∑ k : Fin 32, frobE2 k.1 ((frobBundleOf sp o μ ts).claims k).2 =
      target false sp.1 + μ * target true sp.2 + (μ * μ) * o.wEval := by
    rw [Fin.sum_univ_succ]
    simp only [frobBundleOf, Fin.val_zero, ↓reduceIte, Fin.val_succ,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have h0 : ∀ x : E2, frobE2 0 x = x := fun x ↦ by simp [frobE2]
    rw [h0, add_assoc, e2_add_self, add_zero]
  rw [hrhs] at htot
  exact htot

section FrobSpecB

variable {β : Type} [Finite β] {C : List Ev → Set β}

omit [Finite β] in
private theorem frobMu_escape (sp : KClaim E2 × KClaim E2) (o : Evaluation) (stk : β → Stack) (R : β → Prop)
    (q : β) (hq : ¬ ((actual false sp.1 (stk q) = target false sp.1 ∧
      actual true sp.2 (stk q) = target true sp.2 ∧
      atPoint (2^21) o.ry (bits (stk q)) = o.wEval) ∧ R q)) :
    avgE (fun c ↦ indE (powOK 2 c ∧
      (actual false sp.1 (stk q) +
        e2OfE c * actual true sp.2 (stk q) +
        (e2OfE c * e2OfE c) * atPoint (2^21) o.ry (bits (stk q)) =
        target false sp.1 + e2OfE c * target true sp.2 + (e2OfE c * e2OfE c) * o.wEval ∧ R q))) ≤ errG 2 2 := by
  by_cases hR : R q
  · set a0 := actual false sp.1 (stk q)
    set a1 := actual true sp.2 (stk q)
    set a2 := atPoint (2^21) o.ry (bits (stk q))
    have hne : ¬ (a0 = target false sp.1 ∧ a1 = target true sp.2 ∧ a2 = o.wEval) := fun h ↦ hq ⟨h, hR⟩
    let P : E2[X] := Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2
    let Q : E2[X] := Polynomial.C (target false sp.1) + Polynomial.C (target true sp.2) * Polynomial.X +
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
      simp only [hX2, mul_zero, zero_add] at h2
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
    simp only [P, Q, eval_add, eval_mul, eval_C, eval_X, sq]
    have hEq : a0 + e2OfE c * a1 + (e2OfE c * e2OfE c) * a2 =
        target false sp.1 + e2OfE c * target true sp.2 + (e2OfE c * e2OfE c) * o.wEval := hc.2.1
    rw [mul_comm a1 (e2OfE c), mul_comm (target true sp.2) (e2OfE c),
      mul_comm a2 (e2OfE c * e2OfE c), mul_comm o.wEval (e2OfE c * e2OfE c)]
    exact hEq
  · have hz : ∀ c, indE (powOK 2 c ∧
      (actual false sp.1 (stk q) +
        e2OfE c * actual true sp.2 (stk q) +
        (e2OfE c * e2OfE c) * atPoint (2^21) o.ry (bits (stk q)) =
        target false sp.1 + e2OfE c * target true sp.2 + (e2OfE c * e2OfE c) * o.wEval ∧ R q)) = 0 :=
      fun c ↦ by unfold indE; rw [ite_eq_right fun h ↦ absurd h.2.2 hR]
    simp only [hz, avgE, Finset.sum_const_zero, mul_zero, zero_le]

open Classical in
/-- **Direct-Frobenius end soundness on subsingleton candidates (`L₀ = 1`, `εS`)**:
from doom of `spBotTrue = target false sp.1 ∧ spTopTrue = target true sp.2 ∧ wBitTrue = o.wEval ∧ R`
to doom of `fb.Holds 21 q ∧ R` (`Subfield32.low`-valued candidates). -/
noncomputable def frobEndSpecB (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : Evaluation)
    (stk : β → Stack) (R : β → Prop)
    (hlow : ∀ q, R q → ∀ idx < 2 ^ 21, stk q idx ∈ Lvm6.Subfield32.low) :
    Spec (frobEndB sp o)
      (Doomed C fun q ↦ (actual false sp.1 (stk q) = target false sp.1 ∧
        actual true sp.2 (stk q) = target true sp.2 ∧
        atPoint (2^21) o.ry (bits (stk q)) = o.wEval) ∧ R q)
      (fun fb h ↦ Doomed C (fun q ↦ fb.Holds 21 (stk q) ∧ R q) h) Lvm.ASM.εS 0 0 :=
  (doomE2SampleSpec (εmax := Lvm.ASM.εS) (T := 0) hst hcard (g := 2)
    (fun q ↦ (actual false sp.1 (stk q) = target false sp.1 ∧
      actual true sp.2 (stk q) = target true sp.2 ∧
      atPoint (2^21) o.ry (bits (stk q)) = o.wEval) ∧ R q)
    (fun μ q ↦ (actual false sp.1 (stk q) +
      μ * actual true sp.2 (stk q) +
      (μ * μ) * atPoint (2^21) o.ry (bits (stk q)) =
      target false sp.1 + μ * target true sp.2 + (μ * μ) * o.wEval) ∧ R q)
    (errG 2 2) (frobMu_escape sp o stk R)
    (by simpa using errG_le_εS (c := 2) (g := 2) (by unfold grpEps epsS; norm_num))).bind' fun μ ↦
  (e2ReadsSpec (εmax := Lvm.ASM.εS) (T := 0) hst _ zero_le 30).bind' fun ts ↦
  (Spec.ret (Post := fun fb h ↦ Doomed C (fun q ↦ fb.Holds 21 (stk q) ∧ R q) h)
    (frobBundleOf sp o μ ts)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hfb, hR⟩ ↦
      ⟨frobBundleOf_holds_imp sp hsp o μ ts (stk q) (hlow q hR) hfb, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end FrobSpecB

theorem frobEndB_follows (L : List V.Lev) (sp : KClaim E2 × KClaim E2) (o : Evaluation) :
    Follows (frobEndB sp o) (opsOf L P17B.subT.bus) := by
  rw [show P17B.subT.bus = [.G 2] ++ [.E 31] from rfl, opsOf_append]
  exact QK.FollowsQ.follows (Q := fun _ ↦ True)
    ((QK.fq_e2Sample L 2 2).bind fun _ _ ↦ (QK.fq_e2Reads L 31).bind_ret fun _ _ ↦ trivial)

theorem frobEndB_noCommit (sp : KClaim E2 × KClaim E2) (o : Evaluation) :
    Stmt.noCommit (frobEndB sp o) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((frobEndB_follows (levsB P17B) sp o).noCommit fun ht w hm ↦ by
    rw [busOpsB] at hm; simp at hm) hr

end Packed674.Unified.Terminal.Batch
end ScopeUnifiedFrob

section ScopeUnifiedClaimBridge
namespace Packed674.Unified.Terminal.Batch
open Lvm6 Placement
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V
open Lvm6.Ring Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

def scalar (pub : Nat → K) (o : Evaluation) (v : E2) :=
  typedClaim o.ry (v - atPoint (2^21) o.ry (known pub) - o.wEval)

theorem scalar_ma (pub : Nat → K) (o : Evaluation) (v : E2) :
    (scalar pub o v).Multiaffine 21 := by
  unfold scalar
  exact typed_multiaffine o.ry _

theorem recover (sp : KClaim E2 × KClaim E2) (o : Evaluation) (pub : Nat → K)
    (v : E2) (q : Stack)
    (bot : actual false sp.1 q = target false sp.1)
    (top : actual true sp.2 q = target true sp.2)
    (planes : atPoint (2^21) o.ry (Placement.bits q) = o.wEval)
    (ty : (scalar pub o v).Holds 21 q) :
    KBB.SpongeClaimsB 12 25 (Placement.column q) (Placement.output q) sp ∧ atPoint (2^21) o.ry (Placement.view q pub) = v := by
  unfold actual target at bot top
  refine ⟨⟨(sub_left_inj.mp bot).symm, (sub_left_inj.mp top).symm⟩, ?_⟩
  apply (typed_iff q pub o.ry v).mp
  rw [planes]
  exact ty

open Classical in
def batchSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (sp : KClaim E2 × KClaim E2) (hs : KBB.SpongeShapeB 12 sp) (o : Evaluation)
    (pub : Nat → K) (v : E2) (stk : β → Stack) (R : β → Prop)
    (low : ∀ q, R q → ∀ i < 2^21, stk q i ∈ Subfield32.low) :
    Spec (frobEndB sp o)
      (Doomed C fun q => (KBB.SpongeClaimsB 12 25 (Placement.column (stk q)) (Placement.output (stk q)) sp ∧
        atPoint (2^21) o.ry (Placement.view (stk q) pub) = v) ∧ R q)
      (fun fb h => Doomed C (fun q => fb.Holds 21 (stk q) ∧
        (scalar pub o v).Holds 21 (stk q) ∧ R q) h) Lvm.ASM.εS 0 0 :=
  (frobEndSpecB hst hcard sp hs o stk
    (fun q => (scalar pub o v).Holds 21 (stk q) ∧ R q) (fun q h => low q h.2)).mono
    (fun _ hd => Doomed.mono hd fun q ⟨⟨b,t,p⟩,ty,hr⟩ => ⟨recover sp o pub v (stk q) b t p ty,hr⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Packed674.Unified.Terminal.Batch
end ScopeUnifiedClaimBridge

section ScopeUnifiedWire
namespace Packed674.Unified.Terminal.Wire
open Lvm6 Lvm6.Ty
open Lvm6.PhB (wireSumQ2B)
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gGamma gWire)
open Finset
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q : Program) (lay : Lay) (zq : β → ℕ → FK) (R : β → Prop)

def End (γ : E2) (rx ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGE Q lay (zq q) γ rx ry

noncomputable def wireSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (h0 : lay.Ok Q)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax) (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) (hT : T ≤ εmax)
    (rx v : List E2) :
    Spec (wireSumQ2B v)
      (fun h ↦ rx.length = xVars ∧ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3 Q lay (zq q) rx ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars ∧
        Doomed C (fun q ↦ End Q lay zq w.1 rx w.2.1.1 w.2.1.2 q ∧ R q) h) εmax 0 T := by
  exact if hz : rx.length = xVars ∧ v.length = 3 then by
    unfold wireSumQ2B
    refine ((doomE2SampleSpec (T := 0) hst hcard (fun q ↦ v = vals3 Q lay (zq q) rx ∧ R q)
      (fun γ q ↦ Ty.wBatchE γ v =
        tCubeSumF yVars (wireGE Q lay (zq q) γ rx) [] ∧ R q)
      (errG gGamma 2) (fun q hq ↦ by
        by_cases hR : R q
        · have hne : v ≠ vals3 Q lay (zq q) rx := fun h ↦ hq ⟨h, hR⟩
          refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
            (Ty.gamma_escapeE (by norm_num) hz.2 (by simp [vals3]) hne)
          rw [h.2.1, wire_nilE Q lay h0 _ _ hz.1]
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hγ).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (sumcheckGSpec (T := 0) hst hcard R
      (Fm := fun q acc ↦ tCubeSumF yVars (wireGE Q lay (zq q) γ rx) acc)
      (tCubeSumF_plainFamily yVars 2 _ fun q pre post ↦ polyLEF_wireGE Q lay (zq q) γ rx pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw yVars [] _ (by simp)).bind'
      fun rf ↦ ?_
    exact if hry : rf.1.length = yVars then
      ((e2ReadSpec hst (fun q ↦ rf.2 = tCubeSumF yVars
          (wireGE Q lay (zq q) γ rx) ([] ++ rf.1) ∧ R q)
          hT).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun wEval ↦
      (Spec.ret (Post := fun w h ↦ w.2.1.1.length = yVars ∧
          Doomed C (fun q ↦ End Q lay zq w.1 rx w.2.1.1 w.2.1.2 q ∧ R q) h) (γ, rf, wEval)).mono
        (fun _ hp ↦ ⟨hry, Doomed.mono hp fun q ⟨hE, hR⟩ ↦
          ⟨by rw [List.nil_append, tCubeSumF_full _ _ hry]; exact hE, hR⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Packed674.Unified.Terminal.Wire
end ScopeUnifiedWire

section ScopeUnifiedTypedPhase
namespace Packed674.Unified.Terminal.Wire
open Lvm6 Lvm6.Ty Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm6.PhB (wireSumQ2B errsB_at)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

structure Result where
  eval : Batch.Evaluation
  coeff : E2
  value : E2

def phase (ly : Lay) : VerifierProgram Result :=
  zeroProgE >>= fun z =>
    wireSumQ2B z.2 >>= fun w =>
      pure ⟨⟨w.2.1.1, w.2.2⟩, wireME program ly w.1 z.1 w.2.1.1, w.2.1.2⟩

def Result.valid (res : Result) (pub : Nat → K) (q : Stack) :=
  res.value = res.coeff * Placement.atPoint (2^21) res.eval.ry (Placement.view q pub)

theorem atPoint_eq (r : List E2) (hr : r.length = yVars) (q : Stack) (pub : Nat → K) :
    mleYE r (zwE (words q pub)) = Placement.atPoint (2^21) r (Placement.view q pub) := by
  unfold mleYE Placement.atPoint
  rw [hr]
  exact Finset.sum_congr rfl fun y _ => congrArg (eqAtF r y * ·) (kG_ofBF64 _)

def phaseSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (stk : β → Stack) (R : β → Prop)
    (ly : Lay) (ok : ly.Ok program) (pub : Nat → K) :
    Spec (phase ly)
      (Doomed C fun q => WiringRelE program ly (words (stk q) pub) ∧ R q)
      (fun res h => res.eval.ry.length = yVars ∧ Doomed C (fun q => res.valid pub (stk q) ∧ R q) h)
      Lvm6.Ty.εI 0 0 := by
  let zq := fun q => words (stk q) pub
  unfold phase
  refine ((zeroSpecE program ly zq R hst hcard errsB_at.tau errsB_at.zero errsB_at.tLe).mono
    (fun _ hd => Doomed.mono hd fun q h => ⟨wiringRelE_of_zeroOn program ly ok _ h.1, h.2⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun z => ?_
  refine (wireSpec program ly zq R hst hcard ok errsB_at.gamma errsB_at.wire errsB_at.tLe
    z.1 z.2).bind' fun w => ?_
  refine (Spec.ret (Post := fun res h => res.eval.ry.length = yVars ∧
      Doomed C (fun q => res.valid pub (stk q) ∧ R q) h)
    (⟨⟨w.2.1.1, w.2.2⟩, wireME program ly w.1 z.1 w.2.1.1, w.2.1.2⟩ : Result)).mono
    (fun _ hp => ⟨hp.1, Doomed.mono hp.2 fun q h => ⟨?_, h.2⟩⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl
  change w.2.1.2 = wireGE program ly (words (stk q) pub) w.1 z.1 w.2.1.1
  unfold wireGE
  rw [atPoint_eq _ hp.1]
  exact h.1

end
end Packed674.Unified.Terminal.Wire
end ScopeUnifiedTypedPhase

section ScopeUnifiedGrid
namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm.Typed
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

def matrix (x : Hdr) := PhB.AccOkBoth (iBdep x).Ti0.Q (iBdep x).Ti0.lay
    (iBdep x).Ti1.Q (iBdep x).Ti1.lay x.accIn

def good (ly : Lay) (x : Hdr) (s : Stack) :=
  matrix x ∧ Placement.Sponge s ∧ Ty.WiringRelE program ly (words s (publicWords x))

def scalar (x : Hdr) (o : Wire.Result) : StackClaim6 :=
  if o.coeff = 0 then (fun _ => 0, o.value)
  else Batch.scalar (publicWords x) o.eval (o.value / o.coeff)

theorem scalar_ma (x : Hdr) (o : Wire.Result) : (scalar x o).Multiaffine 21 := by
  unfold scalar
  split
  · apply IsMA.multiaffine
    exact isMA_const 0 21
  · exact Batch.scalar_ma _ _ _

theorem scalar_sound (x : Hdr) (o : Wire.Result) (s : Stack)
    (planes : Placement.atPoint (2^21) o.eval.ry (Placement.bits s) = o.eval.wEval)
    (ok : (scalar x o).Holds 21 s) : o.valid (publicWords x) s := by
  unfold scalar at ok
  unfold Wire.Result.valid
  split at ok
  next h =>
    rw [h, zero_mul]
    unfold StackClaim6.Holds at ok
    simpa only [zero_mul, Finset.sum_const_zero] using ok.symm
  next h =>
    have hv := (Placement.typed_iff s (publicWords x) o.eval.ry (o.value / o.coeff)).mp
      (by rw [planes]; exact ok)
    rw [hv, mul_div_cancel₀ _ h]

def front (ly : Lay) (x : Hdr) : VerifierProgram StackClaim6 :=
  SPB.spongeBodyB >>= fun sp =>
  Wire.phase ly >>= fun o =>
  PhB.accProgBoth (iBdep x).Ti0.Q (iBdep x).Ti0.lay (iBdep x).Ti1.Q (iBdep x).Ti1.lay x.accIn >>= fun _ =>
  Batch.frobEndB sp o.eval >>= fun fb =>
  ProgB.ringPhaseB P17B fb [scalar x o]

def claims (s : Stack) (sp : KClaim E2 × KClaim E2) :=
  KBB.SpongeClaimsB 12 25 (Placement.column s) (Placement.output s) sp

def sponge (ly : Lay) (x : Hdr) (s : Stack) :
    Spec SPB.spongeBodyB (fun _ => ¬ good ly x s)
      (fun sp _ => KBB.SpongeShapeB 12 sp ∧ ¬ (claims s sp ∧
        Ty.WiringRelE program ly (words s (publicWords x)) ∧ matrix x))
      Params17BS.εIB_enn 0 0 :=
  (KBB.spongeSpecMulti 12 25 (by decide) (by decide) (by decide)
    (fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl) (fun _ => by simp)
    (fun _ => Placement.column s) (fun _ => Placement.output s)
    (fun _ => Ty.WiringRelE program ly (words s (publicWords x)) ∧ matrix x)).some.mono
    (fun _ hp _ _ ⟨mid,out,t,m⟩ => hp ⟨m,⟨mid,out⟩,t⟩)
    (fun _ _ hp => ⟨hp.1, hp.2 () (Set.mem_univ _)⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

def typed (ly : Lay) (ok : ly.Ok program) (x : Hdr) (s : Stack) (sp : KClaim E2 × KClaim E2) :
    Spec (Wire.phase ly)
      (fun _ => KBB.SpongeShapeB 12 sp ∧ ¬ (claims s sp ∧
        Ty.WiringRelE program ly (words s (publicWords x)) ∧ matrix x))
      (fun o _ => ¬ (o.valid (publicWords x) s ∧ claims s sp ∧ matrix x))
      Params17BS.εIB_enn 0 0 :=
  (Wire.phaseSpec (C := fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl)
    (fun _ => by simp) (fun _ => s) (fun _ => claims s sp ∧ matrix x) ly ok (publicWords x)).mono
    (fun _ hp _ _ ⟨t,c,m⟩ => hp.2 ⟨c,t,m⟩)
    (fun _ _ hp => hp.2 () (Set.mem_univ _))
    Params17BS.eps25_le_εIB le_rfl le_rfl

end
end Packed674.Unified.Terminal.Grid
end ScopeUnifiedGrid
