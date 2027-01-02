import SharedGate
import PrivateVerifier
import SharedMatrix
section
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
end
section
namespace Packed674.Columns14.Internal
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.E2V Lvm6.V
open Lvm Packed674.Shared
set_option autoImplicit false
def decodeTriple (r : FE2 × BlockOut) :=
  (r.1.toE2,decodeBlock r.2)
theorem triple_eq (r : List FE2) (d g e m : ℕ) (u v w : FE2) :
    TwinF decodeTriple (triple (r.map FE2.toE2) d g e m u.toE2 v.toE2 w.toE2)
      (fastBlock r d g e m u v w) := by
  unfold fastBlock triple
  simp only [fSumcheckB_eq]
  refine tw_bind (tw_e2Sample 1) fun b => ?_
  refine tw_bind (tw_e2Sample 1) fun a => ?_
  have h := tw_sumcheck 2 (d+1) (r.map some) (u+b*v+a*w)
  rw [toE2_add',toE2_add',toE2_mul',toE2_mul',List.map_map,
    show Option.map FE2.toE2 ∘ some = some ∘ FE2.toE2 from rfl,← List.map_map] at h
  refine tw_bind h fun x => ?_
  exact tw_bind (tw_sumcheckPlain g (e+1) m x.2) fun t => tw_pure rfl
theorem scale_eq (a : List FE2) : (scale a).toE2 = wireScale (a.map FE2.toE2) :=
  scale_decode a
theorem shift_eq_spec (a y : List FE2) :
    let p := shift a y
    (p.1.toE2,p.2.map FE2.toE2) = changePoint (a.map FE2.toE2) (y.map FE2.toE2) := by
  induction a generalizing y with
  | nil => simp [shift,changePoint]
  | cons x a ih =>
    cases y with
    | nil => simp [shift,changePoint]
    | cons s y =>
      simp only [List.map_cons,shift,changePoint,← ih y,
        toE2_add',toE2_mul',toE2_one',FE2.toE2_inv]
end Packed674.Columns14.Internal
end
