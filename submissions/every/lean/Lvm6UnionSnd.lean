-- New for P17F (LEAN stream, milestone 3): the two-shape `S` branch's soundness `SSound VScU EX vk` for every
-- extractor specification `EX` that meets the extractor's obligations on each shape, and the certificate of the
-- two-shape submission from them (`certifiedU_of`).
import Lvm6UnionAsm
import Lvm6FVRef

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (ExtSpec6 pick6 EX6D EX6 G6)
open scoped NNReal ENNReal

/-- **The extractor's obligations at the final shape** (the extractor work package's conclusions): acceptance of
the final shape's scheme fixes the proof size `pzG`; on the domain a replayed log gives `ExtSpec6 IDG`; outside it
the search under the header's key. -/
structure ExtObligG (hB : V.staticOk6 V.base6 = true) (pzG : ℕ) (EX : Digest → Proof → Log → Option Wit) :
    Prop where
  len : ∀ vk L c π, isS π = true → ((schemeGM (prog6 (ΦU hB)) vk).V c π).runLog L = some true → π.size = pzG
  dom : ∀ vk c π L x h, isS π = true → π.size = pzG → W.InDomW c π L → ¬ Bad L →
    (schemeGM (prog6 (ΦU hB)) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
    ExtU Whir.I6U (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) Whir.GWDcU x h →
    EX c π L = some (ExtSpec6 Whir.IDG c x h)
  out : ∀ c π L, isS π = true → π.size = pzG → ¬ W.InDomW c π L → EX c π L = search (accV VScU) (X.hdrKey6 π) c

section Snd

variable (hB : V.staticOk6 V.base6 = true)

/-- **Refinement on version 2.** -/
theorem refG (vk : Digest) (L : Log) (c : Digest) (π : Proof) (hS : isS π = true) (hf : V.isF π = true)
    (h : (VScU vk c π).runLog L = some true) : ((schemeU (ΦU hB) vk).V c π).runLog L = some true := by
  rw [VScU_isF vk c π hf] at h
  have hr := VScF_refines hB vk c π L hS h
  rw [V_congrG (ΦU hB) (V.phasesFollowWU _) vk c π hf]
  exact hr

/-- The union replay on version 2 is the final shape's replay. -/
theorem exG (vk : Digest) (c : Digest) (π : Proof) (hf : V.isF π = true) (L : Log) :
    (schemeU (ΦU hB) vk).Ex (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L =
      (schemeGM (prog6 (ΦU hB)) vk).Ex (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L :=
  Ex_congrG (ΦU hB) (V.phasesFollowWU _) vk c π hf _ L

/-- **Extraction on version 2.** -/
theorem extG (vk : Digest) (pzG : ℕ) (EX : Digest → Proof → Log → Option Wit) (hX : ExtObligG hB pzG EX)
    (L : Log) (c : Digest) (π : Proof) (hS : isS π = true) (hf : V.isF π = true) (hl : L.length ≤ logCap)
    (hμ : Scheme.μ (KU hB vk) L < 1) (hacc : ((schemeU (ΦU hB) vk).V c π).runLog L = some true) :
    (∃ w, EX c π L = some w ∧ Rel (accV VScU vk) c w) ∨ EX c π L = (schemeU (ΦU hB) vk).Ex (KU hB vk).ext c π L := by
  have hacc' : ((schemeGM (prog6 (ΦU hB)) vk).V c π).runLog L = some true := by
    rwa [V_congrG (ΦU hB) (V.phasesFollowWU _) vk c π hf] at hacc
  have hlen := hX.len vk L c π hS hacc'
  obtain ⟨w, hw, hR⟩ := Scheme.final_law (KU hB vk) L c π hμ hacc
  have hw' := hw
  rw [X.Ex_map] at hw'
  obtain ⟨⟨x, h⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hw'
  have hpG : (schemeGM (prog6 (ΦU hB)) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (exG hB vk c π hf L).symm.trans hp
  by_cases hD : W.InDomW c π L
  · right
    rw [hw, hX.dom vk c π L x h hS hlen hD (Scheme.mu_lt_one hμ).1 hpG
      (ext_of_availU _ _ _ _ vk (hextU hB vk) ⟨hS, hl, hμ, hacc⟩ hp)]
    have hx : shOf x = P17H := by rw [(Ex_hdrU hp).1, shOf_take, hf]; rfl
    show some (ExtSpec6 Whir.IDG c x h) = some (ExtSpec6 (Whir.I6U (shOf x)) c x h)
    rw [hx, Whir.I6U_keyG (by rw [openKey_P17H]; decide) openKeyG_P17H]
  · left
    rw [hX.out c π L hS hlen hD, hdrKey6_of_ExU hp]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩

/-- **Soundness of the two-shape `S` branch with the guard on**, for every `EX` meeting the extractor's
obligations on both shapes, given the certificate's message format (`P17H`'s 32-byte first message is on statements
`KU` charges, so it is not `Lvm6Fmt`'s). -/
theorem sSoundU_on (vk : Digest) (pzG : ℕ) (EX : Digest → Proof → Log → Option Wit)
    (hEA : ∀ c π L, π.size = X.pz6 → EX c π L = EX6D (accV VScU) DD c π L) (hX : ExtObligG hB pzG EX)
    (hF : Nonempty (Scheme.Fmt (KU hB vk))) :
    SSound VScU EX vk := by
  refine ⟨schemeU (ΦU hB) vk, KU hB vk, hF, εFS_KU hB vk, fun L c π hS h => ?_, fun L c π hS hl hμ hacc => ?_⟩
  · cases hf : V.isF π
    · exact refA hB vk L c π hS hf h
    · exact refG hB vk L c π hS hf h
  · cases hf : V.isF π
    · exact extA hB vk EX hEA L c π hS hf hl hμ hacc
    · exact extG hB vk pzG EX hX L c π hS hf hl hμ hacc

end Snd

/-- With the guard off, the two-shape `S` branch rejects everything. -/
theorem VScU_off (h : ¬ V.guard6 = true) : VScU = W.VSoff := by
  funext vk c π
  unfold VScU VScF VSc6 W.VSoff
  split <;> simp [h]

/-- **The two-shape branch asks at most `qVlvm` queries.** -/
theorem queries_VScU (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VScU vk c π).queries H).length ≤ qVlvm := by
  unfold VScU
  split
  · exact (queries_VScF vk c π H).trans (by decide)
  · rw [VSc6_eq]
    exact (V.queries_VSF6 V.base6 vk c π H).trans (by decide)

/-- **The certificate of the two-shape submission**, for every extractor program that computes `EX` within `fuel6`,
fits `progCap`, decodes `W` proofs, agrees with the deployed extractor at `P17`'s size and meets the final shape's
obligations, given the certificate's message format. -/
theorem certifiedU_of (pzG : ℕ) {EX : Digest → Proof → Log → Option Wit} {extX : XProg}
    (hc : Computes extX EX fuel6) (hsz : extX.body.size ≤ progCap)
    (hEW : ∀ c π L, isS π = false → EX c π L = decode π)
    (hEA : ∀ c π L, π.size = X.pz6 → EX c π L = EX6D (accV VScU) DD c π L)
    (hX : ∀ hB : V.staticOk6 V.base6 = true, ExtObligG hB pzG EX)
    (hF : ∀ (hB : V.staticOk6 V.base6 = true) vk, Nonempty (Scheme.Fmt (KU hB vk))) :
    CertificateR declared6 (submissionOf VScU EX extX) := by
  refine certified_ofS (fun H vk c π _ => queries_VScU H vk c π) hc hsz hEW fun vk => ?_
  by_cases hg : V.guard6 = true
  · exact sSoundU_on hg vk pzG EX hEA (hX hg) (hF hg vk)
  · rw [VScU_off hg]
    exact W.sSound_off EX vk

end Lvm6.Cert
