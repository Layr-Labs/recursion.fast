import SmallCapsEden2
import Lvm6FmtR

/-!
# M-c7g: the stage-2 top theorems

`layered_final_on2`, `layered_final_off2`, `canonicalSecure2`, `layeredCertifiedWith2` (copies of
`SmallCapsCertificateGlue`'s) for `submissionLayered2`, built from the stage-2 certificate `certR`
(`Lvm6RideFinal`), `refines6_asmRT`, `goodL2R`, `εFS_certR`, `fastVerifier2_on`, `runSmallCaps2F_log`/`_cost`.

Named hypotheses (statements below):
* `NodeBase2` — the node theorem at the base instance for the stage-2 layered verifier (item B's target,
  `Lvm6VGuard6.node6V_base6` after the merge; M-c7d STATUS "Interface for item D").
* `LayeredEdenLaw2` — the descent's correctness at stage 2 (`SmallCapsEden2`), until its proof is copied.
* `LayeredComputes2` — the stage-2 extractor program computes `extractLayered2` within the fuel, until
  `SmallCapsRunBounds`/`SmallCapsComputes` are copied.
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Cert Lvm6.V
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open Multiproof.SmallCaps
open Multiproof.SmallCaps2 (vS2 packedBytes2)
open Multiproof.SmallCapsS2 (fastVerifier2 fastVerifier2_on layeredVS2 layeredVS2_eq runSmallCaps2F
  runSmallCaps2F_cost)
open scoped NNReal

/-- **The node theorem at the base instance for the stage-2 layered verifier** (the merge discharges it by
`Lvm6.Node.Asm.node6V_base6`, restated by item B with `VS := layeredVS2 (phasesRW (inst6 base6 h))`). -/
def NodeBase2 : Prop :=
  ∀ h : guard6 = true,
    Stmt.node6V (fun _ => layeredVS2 (K.RideP.phasesRW (inst6 base6 h))) (Node.Asm.rest6 base6 h)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS

/-- **The stage-2 extractor computes its specification** within the declared fuel (`layeredComputes`'s copy). -/
def LayeredComputes2 : Prop :=
  Computes canonicalSubmission2.ext canonicalSubmission2.E canonicalSubmission2.fuel

theorem nodeFast2 (hnode : NodeBase2) (h : guard6 = true) :
    Stmt.node6V (fun _ => fastVerifier2) (Node.Asm.rest6 base6 h)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS := by
  rw [fastVerifier2_on h]
  exact hnode h

/-- **The stage-2 certificate** at the deployed verifier (`layeredCert`'s copy, via `certR`). -/
noncomputable def cert2 (hnode : NodeBase2) (vk : Digest) (h : guard6 = true) :=
  RideFinal.certR (fun _ ↦ vS2) rfl base6 h fastVerifier2
    (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS (nodeFast2 hnode h) vk

theorem shape_limit2 : max (SmallCapsS2.queryCosts.walk vS2.levs vS2.sched + 2) 3217 ≤ qVlvm := by
  decide +kernel

theorem layered_queries2 (vk c : Digest) (p : Proof) (H : ByteArray → Digest) :
    ((fastVerifier2 vk c p).queries H).length ≤ qVlvm := by
  by_cases h : guard6 = true
  · rw [fastVerifier2_on h, layeredVS2_eq]
    exact (runSmallCaps2F_cost _ _ _ _ _).trans shape_limit2
  · simp [SmallCapsS2.fastVerifier2, dif_neg h, OProg.queries]

theorem layered_final_on2 (eden : LayeredEdenLaw2) (hnode : NodeBase2) (vk : Digest) (guard : guard6 = true)
    (L : Log) (c : Digest) (p : Proof)
    (hLen : L.length ≤ logCap) (μ : Scheme.μ (cert2 hnode vk guard) L < 1)
    (pass : (canonicalSubmission2.V vk c p).runLog L = some true) :
    ∃ w, canonicalSubmission2.E c p L = some w ∧ Rel (canonicalSubmission2.acc vk) c w := by
  change ((Vwith fastVerifier2 vk c p).runLog L = some true) at pass
  change ∃ w, extractLayered2 c p L = some w ∧ Rel (canonicalSubmission2.acc vk) c w
  rw [canonicalSubmission2,submissionOf_acc]
  by_cases kind : isS p = true
  · rw [V_S fastVerifier2 vk c p kind] at pass
    obtain ⟨raw,layout,verified,ck⟩ := expanded_accepts2 guard pass
    have pMin : 120 ≤ p.size := layout.size_ge
    have rMin : 120 ≤ raw.size := by rw [layout.size]; decide
    have rKind := (kind_transfer c p raw L (fun j hj => layout.header c L hj) pMin rMin).symm.trans kind
    have alg := refines6_asmRT (fun _ ↦ vS2) (K.RideP.phasesRW (inst6 base6 guard)) P17 vk L c raw rKind verified
    let KC := cert2 hnode vk guard
    have avail : Avail KC c raw L := ⟨rKind,hLen,μ,alg⟩
    obtain ⟨w,ext,rel⟩ := Scheme.final_law KC L c raw μ alg
    rw [Ex_map] at ext
    obtain ⟨⟨x,h⟩,ex,rfl⟩ := Option.map_eq_some_iff.mp ext
    by_cases dom : W.InDomW c p L
    · refine ⟨_,?_,rel⟩
      rw [extractLayered2,if_pos kind,if_pos dom]
      have good := RideFinal.goodL2R (fun _ ↦ vS2) rfl base6 guard fastVerifier2
        (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS (nodeFast2 hnode guard)
        vk c raw L avail x h ex
      exact eden (K.RideP.phasesFollowRW17 (inst6 base6 guard)) rfl ex layout ck kind dom
        (Scheme.mu_lt_one μ).1 good
    · have hk := replay_header_key2 ex (accepted_ex2 ex)
      obtain ⟨wit,hw,hR⟩ := search_spec_acc
        (fun c' proof hA => sFits_of_acc (S := canonicalSubmission2) (by decide)
          (by rw [canonicalSubmission2,submissionOf_acc]; exact hA)) ⟨_,rel⟩
      refine ⟨wit,?_,hR⟩
      rw [extractLayered2,if_pos kind,if_neg dom,
        headerKey_transfer c p raw L (fun j hj => layout.header c L hj) pMin rMin,hk]
      exact hw
  · have no : isS p = false := Bool.eq_false_iff.mpr kind
    obtain ⟨w,hw,hr⟩ := V_W_runLog fastVerifier2 vk c p no pass
    exact ⟨w,by rw [extractLayered2,if_neg kind,hw],hr⟩

theorem layered_final_off2 (vk : Digest) (guard : guard6 ≠ true) (L : Log) (c : Digest) (p : Proof)
    (pass : (canonicalSubmission2.V vk c p).runLog L = some true) :
    ∃ w, canonicalSubmission2.E c p L = some w ∧ Rel (canonicalSubmission2.acc vk) c w := by
  change ((Vwith fastVerifier2 vk c p).runLog L = some true) at pass
  change ∃ w, extractLayered2 c p L = some w ∧ Rel (canonicalSubmission2.acc vk) c w
  rw [canonicalSubmission2,submissionOf_acc]
  by_cases kind : isS p = true
  · rw [V_S fastVerifier2 vk c p kind,SmallCapsS2.fastVerifier2,dif_neg guard] at pass
    change some false = some true at pass
    cases pass
  · obtain ⟨w,hw,hr⟩ := V_W_runLog fastVerifier2 vk c p (Bool.eq_false_iff.mpr kind) pass
    exact ⟨w,by simp only [extractLayered2,if_neg kind,hw],hr⟩

theorem canonicalSecure2 (eden : LayeredEdenLaw2) (hnode : NodeBase2) (vk : Digest) :
    KS (Rel (canonicalSubmission2.acc vk))
      (canonicalSubmission2.V vk) canonicalSubmission2.E canonicalSubmission2.ε canonicalSubmission2.qV := by
  have queries (H : ByteArray → Digest) (c : Digest) (p : Proof) :
      ((canonicalSubmission2.V vk c p).queries H).length ≤ canonicalSubmission2.qV := by
    change ((Vwith fastVerifier2 vk c p).queries H).length ≤ qVlvm
    exact V_queries_le fastVerifier2 H (fun vk c p _ => layered_queries2 vk c p H) vk c p
  by_cases hG : guard6 = true
  · let K := cert2 hnode vk hG
    let F := fmtR (Lvm6.K.RideP.phasesFollowRW17 (inst6 base6 hG)) vk K
    let old := Scheme.kstate_of_kcert K F
    let new : KState (Rel (canonicalSubmission2.acc vk)) (canonicalSubmission2.V vk)
        canonicalSubmission2.E (max (Scheme.εFS K) F.εCap) :=
      ⟨old.μ,old.empty,old.step,fun L c π hL hμ hacc =>
        layered_final_on2 eden hnode vk hG L c π hL (Scheme.muC_lt_one hμ).2 hacc⟩
    have hε : canonicalSubmission2.ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
      submissionOf_ε fastVerifier2 extractLayered2 (layeredExt2 descentBody)
    rw [hε]
    have errorBound : max (Scheme.εFS K) F.εCap ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
      max_le (RideFinal.εFS_certR (fun _ ↦ vS2) rfl base6 hG fastVerifier2
        (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS (nodeFast2 hnode hG) vk)
        F.εCap_le
    exact (new.mono errorBound).ks queries
  · let new := KState.zero (R := Rel (canonicalSubmission2.acc vk)) (V := canonicalSubmission2.V vk)
        (E := canonicalSubmission2.E) 0 (layered_final_off2 vk hG)
    exact (new.mono zero_le).ks queries

theorem layeredCertifiedWith2 (eden : LayeredEdenLaw2) (comp : LayeredComputes2) (hnode : NodeBase2) :
    CertificateR declared6 submissionLayered2 := by
  rw [submissionLayered2_eq]
  refine ⟨⟨canonicalSecure2 eden hnode,fun vk => ?_,comp,?_⟩,?_⟩
  · rw [show canonicalSubmission2.δ = 0 from submissionOf_δ _ _ _]
    exact complete fastVerifier2 _ rfl rfl rfl vk
  · refine ⟨by rw [show canonicalSubmission2.ε = _ from submissionOf_ε _ _ _]; rfl,
      by rw [show canonicalSubmission2.δ = 0 from submissionOf_δ _ _ _]; exact zero_le,
      show qVlvm ≤ 2^16 by decide,fun t => ?_,layeredExt2_size⟩
    simp only [canonicalSubmission2,submissionOf,fuel6,extractorBudget]
    omega
  · refine ⟨?_,by simp [canonicalSubmission2,submissionOf,declared6],le_rfl,fun t => ⟨le_of_eq ?_,?_⟩⟩
    · simp only [canonicalSubmission2,submissionOf,declared6]
      push_cast
      norm_num
    · simp [canonicalSubmission2,submissionOf,declared6,fuel6]
    · simp only [declared6,extractorBudget]
      omega

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.layered_queries2
#print axioms Multiproof.SmallCapsX2.layered_final_on2
#print axioms Multiproof.SmallCapsX2.canonicalSecure2
#print axioms Multiproof.SmallCapsX2.layeredCertifiedWith2
