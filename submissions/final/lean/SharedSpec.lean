-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import SharedShift

/-! Local protocol specifications for the shared sumchecks. We use the
same E2, ground draws, Spec and error bound as the pinned verifier. -/
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM
open Lvm.E2T
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

variable {β : Type}
abbrev Family (β : Type) := β → List E2 → E2

def combine (k f : Family β) (b : E2) : Family β :=
  fun q p => k q p + b*f q p

theorem eqCombine {k f : Family β} {r : List E2} {d e : ℕ}
    (hk : EqFamilyF k r d) (hf : EqFamilyF f r e) (le : e ≤ d) (b : E2) :
    EqFamilyF (combine k f b) r d := by
  intro q p hp
  obtain ⟨kd,ks⟩ := hk q p hp
  obtain ⟨fd,fs⟩ := hf q p hp
  constructor
  · exact kd.add (((PolyLEF.const 0 b).mul fd).mono (by omega))
  · unfold combine
    rw [ks,fs]
    ring

theorem plainCombine {k f : Family β} {d e n m : ℕ}
    (hk : PlainFamilyF k d n) (hf : PlainFamilyF f e m)
    (le : e ≤ d) (len : m ≤ n) (b : E2) :
    PlainFamilyF (combine k f b) d m := by
  intro q p hp
  obtain ⟨kd,ks⟩ := hk q p (hp.trans_le len)
  obtain ⟨fd,fs⟩ := hf q p hp
  constructor
  · exact kd.add (((PolyLEF.const 0 b).mul fd).mono (by omega))
  · unfold combine
    rw [ks,fs]
    ring

theorem takePrefix {f : Family β} {r s : List E2} {d : ℕ}
    (h : EqFamilyF f (r ++ s) d) : EqFamilyF f r d := by
  intro q p hp
  obtain ⟨hd,hs⟩ := h q p (by simp; omega)
  exact ⟨hd,by rw [List.getElem_append_left hp] at hs; exact hs⟩

theorem eq_step (r p : List E2) (t : E2) (h : p.length < r.length) :
    eqPtPoly r (p ++ [t]) = eqPtPoly r p * (r[p.length]*t + (1+r[p.length])*(1+t)) := by
  induction p generalizing r with
  | nil => cases r with
    | nil => simp at h
    | cons a r => simp [eqPtPoly]
  | cons a p ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      have hp : p.length < r.length := by simpa using h
      specialize ih r hp
      simp only [eqPtPoly, List.cons_append, List.zipWith_cons_cons, List.prod_cons,
        List.length_cons,List.getElem_cons_succ] at ih ⊢
      rw [ih,mul_assoc]

/-- At the switch to ordinary rounds the remaining equality weights
enter the gate polynomial. The Keccak part retains degree four. -/
def suffix (f : Family β) (r x : List E2) : Family β :=
  fun q p => eqPtPoly r p * f q (x ++ p)

theorem ordinarySuffix {f : Family β} {a r x : List E2} {d : ℕ}
    (h : EqFamilyF f (a ++ r) d) (hx : x.length = a.length) :
    PlainFamilyF (suffix f r x) (1+d) r.length := by
  intro q p hp
  obtain ⟨deg,split⟩ := h q (x++p) (by simp [hx,hp])
  have hi : (a ++ r)[(x++p).length]'(by simp [hx,hp]) = r[p.length] := by
    rw [List.getElem_append_right (by simp [hx])]
    simp [hx]
  rw [hi] at split
  simp only [List.append_assoc] at split deg
  unfold suffix
  constructor
  · simp only [eq_step r p _ hp]
    have lin := ((PolyLEF.const 0 r[p.length]).mul (PolyLEF.id (F := E2))).add
      ((PolyLEF.const 0 (1+r[p.length])).mul ((PolyLEF.const 1 1).add PolyLEF.id))
    exact ((PolyLEF.const 0 (eqPtPoly r p)).mul lin).mul deg
  · rw [split,eq_step r p _ hp,eq_step r p _ hp]
    simp only [mul_zero,zero_add,add_zero,mul_one,CharTwo.add_self_eq_zero]
    ring

variable [Finite β] {C : List Ev → Set β}
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
include hst hcard

/-- One fresh, one-bit ground challenge suffices for two fixed discrepancies. -/
def mixSpec (k f : β → E2) (x y : E2) :
    Spec (e2Sample 1) (Doomed C fun q => x = k q ∧ y = f q)
      (fun b => Doomed C fun q => x+b*y = k q + b*f q) εS 0 0 := by
  refine doomE2SampleSpec hst hcard _ _ (errG 1 1) ?_ errG_c1
  intro q bad
  refine Lvm6.K.affine_escape (g := 1) (by decide) (a := x-k q) (b := y-f q-(x-k q)) ?_ (fun u => x+u*y = k q+u*f q) ?_
  · rintro ⟨h₁,h₂⟩
    rw [h₁,sub_zero] at h₂
    exact bad ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂⟩
  · intro u hu
    change x+u*y = k q + u*f q at hu
    linear_combination hu

def eqRounds {k f : Family β} {r : List E2} {d : ℕ}
    (hk : EqFamilyF k r d) (hf : EqFamilyF f r 2) (lo : 2 ≤ d)
    (price : ((1:ℕ) : ℝ≥0∞) * errG 2 d + 0 ≤ εS)
    (b claim : E2) (R : β → Prop) :
    Spec (sumcheckE2 2 claim (d+1) (r.map some))
      (Doomed C fun q => claim = combine k f b q [] ∧ R q)
      (fun res h => res.1.length = r.length ∧
        Doomed C (fun q => res.2 = combine k f b q res.1 ∧ R q) h) εS 0 0 :=
  eqSumcheckGSpec hst hcard R (eqCombine hk hf lo b) (by omega) (by omega)
    (by decide) price r [] claim rfl

def gateRounds {k f : Family β} {a tau x : List E2}
    (hk : PlainFamilyF k 4 9) (hf : EqFamilyF f (a++tau) 2)
    (hx : x.length = a.length) (ht : tau.length = 5)
    (b claim : E2) (R : β → Prop) :
    Spec (sumcheckE2 3 claim 5 (List.replicate 5 none))
      (Doomed C fun q => claim = combine k (suffix f tau x) b q [] ∧ R q)
      (fun res h => res.1.length = 5 ∧
        Doomed C (fun q => res.2 = combine k (suffix f tau x) b q res.1 ∧ R q) h) εS 0 0 :=
  sumcheckGSpec hst hcard R
    (plainCombine hk (ordinarySuffix hf hx) (by decide) (by omega) b)
    (by decide) (by decide) (by decide) errG_c4B 5 [] claim (by simp [ht])

def wireRounds {k f : Family β}
    (hk : PlainFamilyF k 3 9) (hf : PlainFamilyF f 2 6)
    (b claim : E2) (R : β → Prop) :
    Spec (sumcheckE2 2 claim 4 (List.replicate 6 none))
      (Doomed C fun q => claim = combine k f b q [] ∧ R q)
      (fun res h => res.1.length = 6 ∧
        Doomed C (fun q => res.2 = combine k f b q res.1 ∧ R q) h) εS 0 0 :=
  sumcheckGSpec hst hcard R (plainCombine hk hf (by decide) (by decide) b)
    (by decide) (by decide) (by decide) errG_c3 6 [] claim (by decide)

end
end Packed674.Shared
