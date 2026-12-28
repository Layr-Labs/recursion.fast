-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import SharedSpec

namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM
open Lvm.E2T Lvm6.K
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

variable {β : Type}
variable (K G : β → ℕ → E2) (R : β → Prop)

/-- The first fifteen coordinates belong to both zero tests. Once
the gate prefix ends, the remaining Keccak draws leave that test fixed. -/
def joint (p : List E2) (q : β) :=
  ZeroAliveF K R 27 p q ∧ ZeroAliveF G R 20 (p.take 15) q

theorem jointEscape (p : List E2) (q : β) (h : ¬ joint K G R p q) :
    avgE (fun c => indE (powOK 0 c ∧ joint K G R (p ++ [e2OfE c]) q)) ≤ errG 0 1 := by
  by_cases k : ZeroAliveF K R 27 p q
  · have g : ¬ ZeroAliveF G R 20 (p.take 15) q := fun hg => h ⟨k,hg⟩
    by_cases small : p.length < 15
    · refine (avgE_mono fun c => indE_mono fun hc => ⟨hc.1,?_⟩).trans
        (zeroAliveG_escape (g := 0) (by decide) G R 20 (p.take 15) q g)
      simpa only [List.take_of_length_le (show (p++[e2OfE c]).length ≤ 15 by simp; omega),
        List.take_of_length_le small.le] using hc.2.2
    · refine (avgE_mono fun c => indE_mono (q := False) fun hc => g ?_).trans
        ((avgE_le_of_le fun _ => (indE_of_not not_false).le).trans zero_le)
      simpa only [List.take_append_of_le_length (Nat.le_of_not_gt small)] using hc.2.2
  · exact (avgE_mono fun c => indE_mono fun hc => ⟨hc.1,hc.2.1⟩).trans
      (zeroAliveG_escape (g := 0) (by decide) K R 27 p q k)

variable [Finite β] {C : List Ev → Set β}
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
include hst hcard

def startSpec :
    Spec (gPoint 6 26)
      (Doomed C (joint K G R []))
      (fun r h => r.length = 27 ∧ Doomed C (joint K G R r) h) εS 0 0 :=
  gPointSpec hst hcard (by decide) 26 (joint K G R) (errG 0 1)
    (jointEscape K G R) εS_lt_one
    (grp_le (c := 27) (g := 6) (by unfold grpEps epsS; norm_num))

def fiveSpec (p : List E2) :
    Spec (e2Samples 1 5)
      (Doomed C (joint K G R p))
      (fun tau h => tau.length = 5 ∧ Doomed C
        (ZeroAliveF G (ZeroAliveF K R 27 p) 20 (p.take 15 ++ tau)) h) εS 0 0 := by
  refine (coordGSpec (T := 0) hst hcard (g := 1)
    (ZeroAliveF G (ZeroAliveF K R 27 p) 20) (errG 1 1)
    (zeroAliveG_escape (g := 1) (by decide) G (ZeroAliveF K R 27 p) 20)
    errG_c1 4 (p.take 15)).mono ?_ (fun _ _ hp => hp) le_rfl le_rfl le_rfl
  intro _ hd
  exact Doomed.mono hd fun q h => ⟨h.2.2,h.1,h.2.1,h.2.2.2.2⟩

def gammaSpec (v : List E2) (w : β → List E2)
    (hv : v.length = 3) (hw : ∀ q, (w q).length = 3) :
    Spec (e2Sample 2) (Doomed C fun q => v = w q)
      (fun g => Doomed C fun q => Lvm6.Ty.wBatchE g v = Lvm6.Ty.wBatchE g (w q)) εS 0 0 :=
  doomE2SampleSpec hst hcard _ _ (errG 2 2)
    (fun q h => Lvm6.Ty.gamma_escapeE (g := 2) (by decide) hv (hw q) h) errG_c2

omit hst hcard in
def block (r : List E2) (d g e m : ℕ) (u v : E2) :
    VerifierProgram (E2 × List E2 × List E2 × E2) :=
  e2Sample 1 >>= fun b =>
  sumcheckE2 2 (u+b*v) (d+1) (r.map some) >>= fun x =>
  sumcheckE2 g x.2 (e+1) (List.replicate m none) >>= fun t =>
  pure (b,x.1,t.1,t.2)

/-- Composition for either overlap. Both mixed terms use a common
challenge, and each family changes mode at the same coordinate. -/
def blockSpec {r : List E2} {d g e m : ℕ} (u v : E2)
    {k f : Family β} {l j : List E2 → Family β}
    (hk : EqFamilyF k r d) (hf : EqFamilyF f r 2)
    (hl : ∀ x, x.length = r.length → PlainFamilyF (l x) e m)
    (hj : ∀ x, x.length = r.length → PlainFamilyF (j x) e m)
    (sw : ∀ x, x.length = r.length → ∀ q, k q x = l x q [] ∧ f q x = j x q [])
    (hd : 2 ≤ d) (he : 1 ≤ e) (hg : g ≤ 64)
    (p : ((1:ℕ) : ℝ≥0∞) * errG 2 d + 0 ≤ εS)
    (s : ((1:ℕ) : ℝ≥0∞) * errG g e + 0 ≤ εS) :
    Spec (block r d g e m u v)
      (Doomed C fun q => u = k q [] ∧ v = f q [])
      (fun z h => z.2.1.length = r.length ∧ z.2.2.1.length = m ∧
        Doomed C (fun q => z.2.2.2 = combine (l z.2.1) (j z.2.1) z.1 q z.2.2.1) h) εS 0 0 := by
  unfold block
  refine (mixSpec hst hcard (fun q => k q []) (fun q => f q []) u v).bind' fun b => ?_
  refine ((eqRounds hst hcard hk hf hd p b (u+b*v) (fun _ => True)).mono
    (fun _ hh => Doomed.mono hh fun _ hh => hh.1)
    (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun x => ?_
  by_cases hx : x.1.length = r.length
  · refine ((sumcheckGSpec (T := 0) hst hcard (fun _ => True)
      (plainCombine (hl x.1 hx) (hj x.1 hx) le_rfl le_rfl b)
      (count := e+1) (by omega) (by omega) hg s m [] x.2 (by simp)).mono
      ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun t => ?_
    · intro _ h
      exact Doomed.mono h.2 fun q hu => ⟨by
        unfold combine
        rw [(sw x.1 hx q).1,(sw x.1 hx q).2]
        exact hu.1, trivial⟩
    · refine (Spec.ret (b,x.1,t.1,t.2)).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
      intro _ h
      exact ⟨hx,h.1,Doomed.mono h.2 fun _ hh => ⟨hh,trivial⟩⟩
  · exact Spec.dead.mono (fun _ hh => hx hh.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl

end
end Packed674.Shared
