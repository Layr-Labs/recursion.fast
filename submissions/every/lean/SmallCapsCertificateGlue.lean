import SmallCapsCertLogic
import SmallCapsComputes
import SmallCapsResourceSize

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Cert Lvm6.V
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open scoped NNReal

open Lvm6.Whir

def LayeredEdenLaw : Prop :=
  ∀ {Φ : Phases} (hPF : PhasesFollow Φ P17)
    (hw : Φ.whir = whirAt Whir.whirP)
    {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {π raw : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (ex : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
    (input : RawOf π raw)
    (ck : π.size = packedBytes → fmAns (fsQ6 P17 raw) zeroDL L ckChain = some (ckOf π))
    (is : isS π = true) (dom : W.InDomW c π L)
    (noBad : ¬ Lvm.FS.Bad L) (good : G6 SGood TGood x h),
    Eden mem6 mpwX (layeredIR descentBody) c π L = some (layeredWitness (Whir.I6 P17) c x h)

theorem layered_final_on (eden : LayeredEdenLaw) (vk : Digest) (guard : guard6 = true) (L : Log) (c : Digest) (p : Proof)
    (hLen : L.length ≤ logCap) (μ : Scheme.μ (layeredCert vk guard) L < 1)
    (pass : (canonicalSubmission.V vk c p).runLog L = some true) :
    ∃ w, canonicalSubmission.E c p L = some w ∧ Rel (canonicalSubmission.acc vk) c w := by
  change ((Vwith fastVerifier vk c p).runLog L = some true) at pass
  change ∃ w, extractLayered c p L = some w ∧ Rel (canonicalSubmission.acc vk) c w
  rw [canonicalSubmission,submissionOf_acc]
  by_cases kind : isS p = true
  · rw [V_S fastVerifier vk c p kind] at pass
    obtain ⟨raw,layout,verified,ck⟩ := expanded_accepts guard pass
    have pMin : 120 ≤ p.size := le_trans (by decide) layout.sizes.1
    have rMin : 120 ≤ raw.size := by rw [layout.size]; decide
    have rKind := (kind_transfer c p raw L (fun j hj => layout.header c L hj) pMin rMin).symm.trans kind
    have alg := refines6_asm (Φ6 base6 guard) P17 vk L c raw rKind verified
    let K := layeredCert vk guard
    have avail : Avail K c raw L := ⟨rKind,hLen,μ,alg⟩
    obtain ⟨w,ext,rel⟩ := Scheme.final_law K L c raw μ alg
    rw [Ex_map] at ext
    obtain ⟨⟨x,h⟩,ex,rfl⟩ := Option.map_eq_some_iff.mp ext
    by_cases dom : W.InDomW c p L
    · refine ⟨_,?_,rel⟩
      rw [extractLayered,if_pos kind,if_pos dom]
      have good := goodL6 (phaseSpecs6 base6 guard) (openGood6 base6 guard) (phasesFollow6 base6 guard)
        vk (layeredEvidence guard vk) c raw L avail x h ex
      exact eden (phasesFollow6 base6 guard) rfl ex layout ck kind dom (Scheme.mu_lt_one μ).1 good
    · have hk := replay_header_key ex (accepted_ex ex)
      obtain ⟨wit,hw,hR⟩ := search_spec_acc
        (fun c' proof hA => sFits_of_acc (S := canonicalSubmission) (by decide)
          (by rw [canonicalSubmission,submissionOf_acc]; exact hA)) ⟨_,rel⟩
      refine ⟨wit,?_,hR⟩
      rw [extractLayered,if_pos kind,if_neg dom,headerKey_transfer c p raw L (fun j hj => layout.header c L hj) pMin rMin,hk]
      exact hw
  · have no : isS p = false := Bool.eq_false_iff.mpr kind
    obtain ⟨w,hw,hr⟩ := V_W_runLog fastVerifier vk c p no pass
    exact ⟨w,by rw [extractLayered,if_neg kind,hw],hr⟩

end Multiproof.SmallCaps

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Cert Lvm6.V
open scoped NNReal

theorem layered_final_off (vk : Digest) (guard : guard6 ≠ true) (L : Log) (c : Digest) (p : Proof)
    (pass : (canonicalSubmission.V vk c p).runLog L = some true) :
    ∃ w, canonicalSubmission.E c p L = some w ∧ Rel (canonicalSubmission.acc vk) c w := by
  change ((Vwith fastVerifier vk c p).runLog L = some true) at pass
  change ∃ w, extractLayered c p L = some w ∧ Rel (canonicalSubmission.acc vk) c w
  rw [canonicalSubmission,submissionOf_acc]
  by_cases kind : isS p = true
  · rw [V_S fastVerifier vk c p kind,fastVerifier,dif_neg guard] at pass
    change some false = some true at pass
    cases pass
  · obtain ⟨w,hw,hr⟩ := V_W_runLog fastVerifier vk c p (Bool.eq_false_iff.mpr kind) pass
    exact ⟨w,by simp only [extractLayered,if_neg kind,hw],hr⟩

theorem canonicalSecure (eden : LayeredEdenLaw) (vk : Digest) : KS (Rel (canonicalSubmission.acc vk))
    (canonicalSubmission.V vk) canonicalSubmission.E canonicalSubmission.ε canonicalSubmission.qV := by
  have queries (H : ByteArray → Digest) (c : Digest) (p : Proof) :
      ((canonicalSubmission.V vk c p).queries H).length ≤ canonicalSubmission.qV := by
    change ((Vwith fastVerifier vk c p).queries H).length ≤ qVlvm
    exact V_queries_le fastVerifier H (fun vk c p _ => layered_queries vk c p H) vk c p
  by_cases hG : guard6 = true
  · let K := layeredCert vk hG
    let old := Scheme.kstate_of_kcert K
    let new : KState (Rel (canonicalSubmission.acc vk)) (canonicalSubmission.V vk)
        canonicalSubmission.E (Scheme.εFS K) :=
      ⟨old.μ,old.empty,old.step,layered_final_on eden vk hG⟩
    have hε : canonicalSubmission.ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
      submissionOf_ε fastVerifier extractLayered (layeredExt descentBody)
    rw [hε]
    have errorBound : Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
      εFS_kcert6 (hL := zero_le_εI6)
        (hng := prog6_noGrind (Φ6 base6 hG) (phasesFollow6 base6 hG) vk) ..
    exact (new.mono errorBound).ks queries
  · let new := KState.zero (R := Rel (canonicalSubmission.acc vk)) (V := canonicalSubmission.V vk)
        (E := canonicalSubmission.E) 0 (layered_final_off vk hG)
    exact (new.mono zero_le).ks queries

theorem layeredCertifiedWith (eden : LayeredEdenLaw) : CertificateR declared6 submissionLayered := by
  rw [submissionLayered_eq]
  refine ⟨⟨canonicalSecure eden,fun vk => ?_,layeredComputes,?_⟩,?_⟩
  · rw [show canonicalSubmission.δ = 0 from submissionOf_δ _ _ _]
    exact complete fastVerifier _ rfl rfl rfl vk
  · refine ⟨by rw [show canonicalSubmission.ε = _ from submissionOf_ε _ _ _]; rfl,by rw [show canonicalSubmission.δ = 0 from submissionOf_δ _ _ _]; exact zero_le,show qVlvm ≤ 2^16 by decide,fun t => ?_,layeredExt_size⟩
    simp only [canonicalSubmission,submissionOf,fuel6,extractorBudget]
    omega
  · refine ⟨?_,by simp [canonicalSubmission,submissionOf,declared6],le_rfl,fun t => ⟨le_of_eq ?_,?_⟩⟩
    · simp only [canonicalSubmission,submissionOf,declared6]
      push_cast
      norm_num
    · simp [canonicalSubmission,submissionOf,declared6,fuel6]
    · simp only [declared6,extractorBudget]
      omega

end Multiproof.SmallCaps
