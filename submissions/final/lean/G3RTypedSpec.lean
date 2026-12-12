import G3RReplay
import Lvm6TyStmt

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Lvm6.Ty

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.Mb
open scoped ENNReal

def claimsOnStackAt (slot : ℕ) (out : OpenClaimsE) : List StackClaim6 :=
  out.1.map (recClaimG 18 (slot * 2 ^ 18)) ++ out.2

noncomputable def typedPhaseAt (slot : ℕ) (sh : Shape) (i : TyInst6) : VerifierProgram (List StackClaim6) :=
  if sh.M = L6.nuMain then typedProgE i.Ti L6 i.pw i.acc >>= fun out ↦ pure (claimsOnStackAt slot out)
  else VerifierProgram.fail

def TGoodAt (slot : ℕ) (i : TyInst6) (q : Stack) : Prop :=
  TGoodE i.Ti L6 i.hτ i.pw (toPairG 24 18 (slot * 2 ^ 18) q) ∧ AccOkE i.Ti i.acc

private noncomputable def typedSpecOneAt (slot : ℕ) (hslot : slot < 2 ^ (24 - 18))
    (i : TyInst6) (R : Stack → Prop) (S : Set Stack) (hS : S.Subsingleton) :
    Spec (typedProgE i.Ti L6 i.pw i.acc >>= fun out ↦ pure (claimsOnStackAt slot out))
      (fun h ↦ Doomed (fun _ ↦ S) (fun q ↦ TGoodAt slot i q ∧ R q) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ (∀ c ∈ out, StackClaim6.Holds L6.nuMain c q) ∧ R q) h)
      εI 0 0 := by
  classical
  let pair := toPairG 24 18 (slot * 2 ^ 18)
  let S' : Set (Column L6.nuMain × Column L6.nuRec) := pair '' S
  let R' : Column L6.nuMain × Column L6.nuRec → Prop := fun p ↦ ∃ q ∈ S, pair q = p ∧ R q
  have hfin : S'.Finite := (hS.image pair).finite
  have hcard : S'.ncard ≤ 1 := (Set.ncard_le_one_iff_subsingleton).mpr (hS.image pair)
  let f : List Ev → List Ev := fun h ↦ Ev.commit 0 0 default :: h
  have hspec := Classical.choice (typedSpecE i.Ti L6 i.pw i.acc i.hτ (fun _ ↦ S') R' (L₀ := 1)
    (εmax := εI) (T := 0) (fun _ ↦ True) i.ok i.maps rfl i.accLen i.sc i.lay i.keys i.fix i.lin i.μBus
    (fun _ _ _ ↦ rfl) (fun _ ↦ hfin) (fun _ ↦ hcard) εI_lt_one errsE_at)
  refine (Spec.shiftNQ (nq_typedProgE _ _ _ _) f hspec
    (Pre' := fun h ↦ Doomed (fun _ ↦ S) (fun q ↦ TGoodAt slot i q ∧ R q) h)
    (Post' := fun out h ↦ Doomed (fun _ ↦ S') (fun p ↦ TClaimsHoldE L6 out p ∧ R' p) h) ?_ ?_).bind'
    fun out ↦ ?_
  · intro h hd
    refine ⟨trivial, ⟨default, rfl⟩, fun p hp hA ↦ ?_⟩
    obtain ⟨q', hq'S, hq'p, hRq'⟩ := hA.2.1
    obtain ⟨q, hqS, rfl⟩ := hp
    have hq' : TGoodE i.Ti L6 i.hτ i.pw (pair q') := by rw [hq'p]; exact hA.1
    exact hd q' hq'S ⟨⟨hq', hA.2.2⟩, hRq'⟩
  · exact fun _ _ _ hp ↦ hp
  · refine (Spec.ret (Post := fun out h ↦ Doomed (fun _ ↦ S)
        (fun q ↦ (∀ c ∈ out, StackClaim6.Holds L6.nuMain c q) ∧ R q) h)
      (claimsOnStackAt slot out)).mono (fun _ hD q hqS hq ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
    refine hD (pair q) ⟨q, hqS, rfl⟩ ⟨⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩, q, hqS, rfl, hq.2⟩
    · exact (holds_recG 24 18 slot (by decide) hslot c q).mp (hq.1 _ (List.mem_append_left _ (List.mem_map_of_mem hc)))
    · exact (holds_mainG 24 18 (slot * 2 ^ 18) c q).mp (hq.1 _ (List.mem_append_right _ hc))

theorem typedSpecAt (slot : ℕ) (hslot : slot < 2 ^ (24 - 18)) :
    Stmt.typedSpecE (typedPhaseAt slot) (TGoodAt slot) := by
  classical
  intro sh i C R G hCG hsub
  unfold typedPhaseAt
  split_ifs with hM
  · rw [hM]
    let F : ∀ S : Set Stack, Spec (typedProgE i.Ti L6 i.pw i.acc >>= fun out ↦ pure (claimsOnStackAt slot out))
        (fun h ↦ S.Subsingleton ∧ Doomed (fun _ ↦ S) (fun q ↦ TGoodAt slot i q ∧ R q) h)
        (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ (∀ c ∈ out, StackClaim6.Holds L6.nuMain c q) ∧ R q) h)
        εI 0 0 :=
      fun S ↦ if hS : S.Subsingleton then (typedSpecOneAt slot hslot i R S hS).mono
        (fun _ hp ↦ hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
      else specOfFalseG fun _ hp ↦ hS hp.1
    exact ⟨((Lvm.M3.Spec.glue C G hCG F).mono (fun h hp ↦ ⟨hp.1, hsub h hp.1, hp.2⟩)
      (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl)⟩
  · exact ⟨Spec.fail⟩

theorem typedSpec24 : Stmt.typedSpecE (fun sh i ↦ V.T24N.typedPhase24 sh i.Ti i.pw i.acc) (TGoodAt 14) :=
  typedSpecAt 14 (by decide)

end Lvm6.Ty
