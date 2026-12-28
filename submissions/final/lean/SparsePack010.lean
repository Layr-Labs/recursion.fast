import CompactMatrix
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

end FrobSpecB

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

end
end Packed674.Unified.Terminal.Batch
end ScopeUnifiedClaimBridge

section ScopeUnifiedWire
namespace Packed674.Unified.Terminal.Wire
open Packed674.Compact.Matrix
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
variable (Q : Program) (lay : Lay) (cols : Columns) (zq : β → ℕ → K) (R : β → Prop)

noncomputable def summand (γ : E2) (rx : List E2) (q : β) :=
  Lvm6.PhB.wireGES (substitute cols (entsE Q lay)) xVars (embed (zq q)) γ rx

def End (γ : E2) (rx ry : List E2) (e : E2) (q : β) : Prop :=
  e = summand Q lay cols zq γ rx q ry

noncomputable def wireSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (h0 : lay.Ok Q) (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax) (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) (hT : T ≤ εmax)
    (rx v : List E2) :
    Spec (wireSumQ2B v)
      (fun h ↦ rx.length = xVars ∧ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3 Q lay (restore cols (zq q)) rx ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars ∧
        Doomed C (fun q ↦ End Q lay cols zq w.1 rx w.2.1.1 w.2.1.2 q ∧ R q) h) εmax 0 T := by
  exact if hz : rx.length = xVars ∧ v.length = 3 then by
    unfold wireSumQ2B
    refine ((doomE2SampleSpec (T := 0) hst hcard (fun q ↦ v = vals3 Q lay (restore cols (zq q)) rx ∧ R q)
      (fun γ q ↦ Ty.wBatchE γ v =
        tCubeSumF yVars (summand Q lay cols zq γ rx q) [] ∧ R q)
      (errG gGamma 2) (fun q hq ↦ by
        by_cases hR : R q
        · have hne : v ≠ vals3 Q lay (restore cols (zq q)) rx := fun h ↦ hq ⟨h, hR⟩
          refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
            (Ty.gamma_escapeE (by norm_num) hz.2 (by simp [vals3]) hne)
          rw [h.2.1, summand, wire_start cols bound Q lay h0 _ _ _ hz.1]
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hγ).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (sumcheckGSpec (T := 0) hst hcard R
      (Fm := fun q acc ↦ tCubeSumF yVars (summand Q lay cols zq γ rx q) acc)
      (tCubeSumF_plainFamily yVars 2 _ fun q pre post ↦ Lvm6.PhB.polyLEF_wireGES _ _ _ γ rx pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw yVars [] _ (by simp)).bind'
      fun rf ↦ ?_
    exact if hry : rf.1.length = yVars then
      ((e2ReadSpec hst (fun q ↦ rf.2 = tCubeSumF yVars
          (summand Q lay cols zq γ rx q) ([] ++ rf.1) ∧ R q)
          hT).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun wEval ↦
      (Spec.ret (Post := fun w h ↦ w.2.1.1.length = yVars ∧
          Doomed C (fun q ↦ End Q lay cols zq w.1 rx w.2.1.1 w.2.1.2 q ∧ R q) h) (γ, rf, wEval)).mono
        (fun _ hp ↦ ⟨hry, Doomed.mono hp fun q ⟨hE, hR⟩ ↦
          ⟨by rw [List.nil_append, tCubeSumF_full _ _ hry]; exact hE, hR⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Packed674.Unified.Terminal.Wire
end ScopeUnifiedWire

section ScopeUnifiedTypedPhase
namespace Packed674.Unified.Terminal.Wire
open Packed674.Compact.Matrix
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

def phaseOn (es : List EntT) : VerifierProgram Result :=
  zeroProgE >>= fun z =>
    wireSumQ2B z.2 >>= fun w =>
      pure ⟨⟨w.2.1.1, w.2.2⟩, PhB.wireMES es xVars w.1 z.1 w.2.1.1, w.2.1.2⟩

def Result.valid (res : Result) (pub : Nat → K) (q : Stack) :=
  res.value = res.coeff * Placement.atPoint (2^21) res.eval.ry (Placement.view q pub)

def phaseSpecOn (cols : Columns) (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
    {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (stk : β → Stack) (R : β → Prop)
    (ly : Lay) (ok : ly.Ok program) (pub : Nat → K) :
    Spec (phaseOn (substitute cols (entsE program ly)))
      (Doomed C fun q => WiringRelE program ly (restore cols (Placement.view (stk q) pub)) ∧ R q)
      (fun res h => res.eval.ry.length = yVars ∧ Doomed C (fun q => res.valid pub (stk q) ∧ R q) h)
      Lvm6.Ty.εI 0 0 := by
  let zq := fun q => Placement.view (stk q) pub
  unfold phaseOn
  refine ((zeroSpecE program ly (fun q => restore cols (zq q)) R hst hcard errsB_at.tau errsB_at.zero errsB_at.tLe).mono
    (fun _ hd => Doomed.mono hd fun q h => ⟨wiringRelE_of_zeroOn program ly ok _ h.1, h.2⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun z => ?_
  refine (wireSpec program ly cols zq R hst hcard ok bound errsB_at.gamma errsB_at.wire errsB_at.tLe
    z.1 z.2).bind' fun w => ?_
  refine (Spec.ret (Post := fun res h => res.eval.ry.length = yVars ∧
      Doomed C (fun q => res.valid pub (stk q) ∧ R q) h)
    (⟨⟨w.2.1.1, w.2.2⟩, PhB.wireMES (substitute cols (entsE program ly)) xVars w.1 z.1 w.2.1.1, w.2.1.2⟩ : Result)).mono
    (fun _ hp => ⟨hp.1, Doomed.mono hp.2 fun q h => ⟨?_, h.2⟩⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl
  change w.2.1.2 = PhB.wireMES (substitute cols (entsE program ly)) xVars w.1 z.1 w.2.1.1 *
    mleYE w.2.1.1 (embed (Placement.view (stk q) pub))
  unfold mleYE
  rw [hp.1]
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

def claims (s : Stack) (sp : KClaim E2 × KClaim E2) :=
  KBB.SpongeClaimsB 12 25 (Placement.column s) (Placement.output s) sp

end
end Packed674.Unified.Terminal.Grid
end ScopeUnifiedGrid
