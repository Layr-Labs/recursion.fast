-- Adapted from SharedBlock and SharedGate, zkfriendly PR 1183 (Apache-2.0).
import SharedGate

namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM
open Lvm.E2T Lvm6.K
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def triple (r : List E2) (d g e m : ℕ) (u v w : E2) :
    VerifierProgram (E2 × E2 × List E2 × List E2 × E2) :=
  e2Sample 1 >>= fun b =>
  e2Sample 1 >>= fun a =>
  sumcheckE2 2 (u+b*v+a*w) (d+1) (r.map some) >>= fun x =>
  sumcheckE2 g x.2 (e+1) (List.replicate m none) >>= fun t =>
  pure (a,b,x.1,t.1,t.2)

variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
include hst hcard

/-- Two fresh ground challenges add a third quadratic contribution to the
    shared block without raising the polynomial degree in either mode. -/
def tripleSpec {r : List E2} {d g e m : ℕ} (u v w : E2)
    {k f a : Family β} {l j t : List E2 → Family β}
    (hk : EqFamilyF k r d) (hf : EqFamilyF f r 2) (ha : EqFamilyF a r 2)
    (hl : ∀ x, x.length = r.length → PlainFamilyF (l x) e m)
    (hj : ∀ x, x.length = r.length → PlainFamilyF (j x) e m)
    (ht : ∀ x, x.length = r.length → PlainFamilyF (t x) 2 m)
    (sw : ∀ x, x.length = r.length → ∀ q,
      k q x = l x q [] ∧ f q x = j x q [] ∧ a q x = t x q [])
    (hd : 2 ≤ d) (he : 2 ≤ e) (hg : g ≤ 64)
    (price : ((1:ℕ) : ℝ≥0∞) * errG 2 d + 0 ≤ εS)
    (plain : ((1:ℕ) : ℝ≥0∞) * errG g e + 0 ≤ εS) :
    Spec (triple r d g e m u v w)
      (Doomed C fun q => (u = k q [] ∧ v = f q []) ∧ w = a q [])
      (fun z h => z.2.2.1.length = r.length ∧ z.2.2.2.1.length = m ∧
        Doomed C (fun q => z.2.2.2.2 = combine
          (combine (l z.2.2.1) (j z.2.2.1) z.2.1) (t z.2.2.1) z.1 q z.2.2.2.1) h) εS 0 0 := by
  unfold triple
  let R := fun q => w = a q []
  refine ((mixSpec (keepStable hst R) (keepBound hcard R)
    (fun q => k q []) (fun q => f q []) u v).mono
    (fun _ h q hq good => h q hq.1 ⟨good,hq.2⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun b => ?_
  refine ((mixSpec hst hcard (fun q => combine k f b q []) (fun q => a q []) (u+b*v) w).mono
    (fun _ h q hq good => h q ⟨hq,good.2⟩ good.1)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun θ => ?_
  refine ((eqRounds hst hcard (eqCombine hk hf hd b) ha hd price θ (u+b*v+θ*w)
    (fun _ => True)).mono (fun _ h => Doomed.mono h fun _ hh => hh.1)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun x => ?_
  by_cases hx : x.1.length = r.length
  · refine ((sumcheckGSpec (T := 0) hst hcard (fun _ => True)
      (plainCombine (plainCombine (hl x.1 hx) (hj x.1 hx) le_rfl le_rfl b)
        (ht x.1 hx) he le_rfl θ)
      (count := e+1) (by omega) (by omega) hg plain m [] x.2 (by simp)).mono
      ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun y => ?_
    · intro _ h
      exact Doomed.mono h.2 fun q hu => ⟨by
        unfold combine
        obtain ⟨h₁,h₂,h₃⟩ := sw x.1 hx q
        rw [h₁,h₂,h₃]
        exact hu.1, trivial⟩
    · refine (Spec.ret (θ,b,x.1,y.1,y.2)).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
      intro _ h
      exact ⟨hx,h.1,Doomed.mono h.2 fun _ hh => ⟨hh,trivial⟩⟩
  · exact Spec.dead.mono (fun _ hh => hx hh.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl

end
end Packed674.Shared
