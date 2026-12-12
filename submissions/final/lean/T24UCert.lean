/-
  CryptoOps RECURSION R12 (2026-12-12): end-to-end `CertificateR` for the T24 entry on frozen PR #78
  (`85abf755b99007bb73f9af3f2999418ef5875fec`).

  The submission's step verifier is `V.T24E.VSD`: `VScU3T24` on the compiled-in R10 Gate A instance `inst24` behind the
  start-up flag `flagD` (the 11 T24 guard conjuncts, `capInB24`, `regChkB24`), i.e. R11's `VSE` written as a function
  of the instance (`T24UEntry`). Its extractor fields are the T24 union extractor of `T24UExt` (`EXT24`, `extXT24`),
  replacing PR #78's `EXU3C`/`extXU3C`.

  The proof is PR #78's `certifiedCompactG` at T24, by cases on the deployed runtime test, as PR #78's
  `by_cases hg : V.guard6 = true`. If the instance decodes and its flag is set, the knowledge state is the hybrid
  compiler's over the union of Codex's T24 child certificate (`childCertificate24` through `nodeSound24_native` and
  `nativeRefines24_of_guard`) and R11F's shape-B certificate with the checked per-copy theorem (`KBfinal24_native`,
  CopyAcc24 package). Otherwise the deployed verifier rejects every SNARK proof and `ks_subWith` with `sSound_off`
  applies, as PR #78's off-guard branch. Completeness, the extractor's `Computes`, fuel, size and query bounds hold for
  every instance and flag. The guard is not assumed: `certifiedT24U` has no premise.

  Model-assisted (claude-opus-5-5); human-directed. Lineage: PR #78 (`certifiedCompactG`, `ledger_slack`,
  `descendsBC`, `hdrTapeBC`), Codex G3 (child certificate, guard soundness, queries), GPT-6.3 Astra CopyAcc24
  (`KBfinal24_native`), R11F (`VSBcompact24_replaysT`, `KBfinal24`, `extEqBC_tape24`), R12 (`T24UScheme`, `T24UExt`,
  `T24UEntry`, `T24UCases`).
-/
import T24UCases
import T24UEntry
import T24BReplay
import G3CopyKB24
import G3C24NodeCert
import G3R24CompactQueries
import G3R24BusFacts

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

/-! ## The generated T24 child, for any decoded instance -/

namespace Lvm6.Node.T24.Artifact

open RecursionFast Lvm.FS Lvm.T Lvm6.Ty
open Lvm6.V.T24N
open Lvm6.X
open scoped NNReal

attribute [local irreducible] progMbT24

/-- A decoded instance is the generated program of its layout (symbolic in both strings). -/
theorem origin24 {layout classes : String} {Ti : TInst6} {P : V.PT}
    (hd : tiOfHex layout classes = some (Ti, P)) : ∃ lay, Ti = tiOfLM24 lay (progMbT24 lay) :=
  ⟨Ti.lay, copyOrigin24 hd⟩

/-- **The T24 child at a generated instance with the guard** (Codex's `deployedChildCertificate24`, for any
layout). -/
theorem childOfNative (lay : Lvm.Typed.Lay) (P : V.PT)
    (hg : staticOkT24 (tiOfLM24 lay (progMbT24 lay)) P = true) :
    ∃ i : Hdr → TyInst6, instOfTy24 i = instN (tiOfLM24 lay (progMbT24 lay)) ∧
      NodeSound24 (VSc24N (tiOfLM24 lay (progMbT24 lay)) P) i ∧
      Refines (VSc24N (tiOfLM24 lay (progMbT24 lay)) P) (schemeV (scheme24 (instOfTy24 i))) := by
  refine ⟨typedInstN24 lay (progMbT24 lay) P hg (typedBusFacts_progMbT24 lay),
    instOfTy24_native lay (progMbT24 lay) P hg (typedBusFacts_progMbT24 lay), nodeSound24_native lay P hg, ?_⟩
  intro vk L c π _ ha
  rw [schemeV, instOfTy24_native lay (progMbT24 lay) P hg (typedBusFacts_progMbT24 lay)]
  exact nativeRefines24_of_guard lay (progMbT24 lay) P hg vk c π L ha

end Lvm6.Node.T24.Artifact

/-! ## The certificate -/

namespace Lvm6.CompactB.T24U

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (HeapHoldsB)
open Lvm6.Cert (schemeBU isBH isB isBH_take)
open Lvm6.Cert.T24U
open scoped NNReal ENNReal

/-- The T24 entry over a step verifier `VS`: `VS` behind `VwithS`, the T24 union extractor. -/
def submissionOfV (VS : SProg) : Submission :=
  { XB.submissionOfB VS (EXT24 (accV VS)) extXT24 with V := VTw.VwithS VS }

theorem submissionOfV_eq (VS : SProg) :
    submissionOfV VS = XB.submissionOfB VS (EXT24 (accV VS)) extXT24 := by
  simp only [submissionOfV, VTw.VwithS_eq, VTw.VwithT_eq]; rfl

/-- **The T24 entry**: the deployed verifier `VSD` (R11's `VSE`), the T24 union extractor. -/
def submissionT24U : Submission := submissionOfV V.T24E.VSD

/-- The off-guard branch (PR #78's): a verifier rejecting every SNARK proof is knowledge-sound with the witness
branch. -/
theorem ksOff (VS : SProg) (h : VS = Lvm6.W.VSoff) (vk : Digest) :
    KS (Rel ((XB.submissionOfB VS (EXT24 (accV VS)) extXT24).acc vk))
      ((XB.submissionOfB VS (EXT24 (accV VS)) extXT24).V vk) (XB.submissionOfB VS (EXT24 (accV VS)) extXT24).E
      (XB.submissionOfB VS (EXT24 (accV VS)) extXT24).ε (XB.submissionOfB VS (EXT24 (accV VS)) extXT24).qV := by
  subst h
  exact ks_subWith Lvm6.W.VSoff (EXT24 (accV Lvm6.W.VSoff)) extXT24
    (fun H vk' c π _ => by simp [Lvm6.W.VSoff, OProg.queries]) (fun c π L h => wBranchT24 _ c π L h) vk
    (Lvm6.W.sSound_off (EXT24 (accV Lvm6.W.VSoff)) vk)

section On

variable (lay : Lvm.Typed.Lay) (P : V.PT)
local notation "Circuit" => (Lvm6.Node.T24.tiOfLM24 lay (Lvm6.Node.T24.progMbT24 lay))

/-- **The on-guard branch** (PR #78's): on a generated instance whose start-up flag is set, the knowledge state over
the union of the T24 child certificate and the shape-B certificate with CopyAcc24. -/
theorem ksOn (hg : V.T24B.flagB24 Circuit P = true) (VS : SProg) (hon : VS = V.T24B.VScU3T24 Circuit P)
    (vk : Digest) :
    KS (Rel ((XB.submissionOfB VS (EXT24 (accV VS)) extXT24).acc vk))
      ((XB.submissionOfB VS (EXT24 (accV VS)) extXT24).V vk) (XB.submissionOfB VS (EXT24 (accV VS)) extXT24).E
      (XB.submissionOfB VS (EXT24 (accV VS)) extXT24).ε (XB.submissionOfB VS (EXT24 (accV VS)) extXT24).qV := by
  have hf : (V.T24N.staticOkT24 Circuit P && V.T24B.capInB24 Circuit && V.T24B.regChkB24 Circuit) = true := hg
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨hst, -⟩, -⟩ := hf
  obtain ⟨i, -, hn, hRef⟩ := Lvm6.Node.T24.Artifact.childOfNative lay P hst
  have hRel : ∀ c w, Rel (accV (V.T24B.VScU3T24 Circuit P) vk) c w → Rel (accV VS vk) c w := by
    intro c w h; rw [hon]; exact h
  have hs := Lvm6.Node.T24.copyStaticB24 lay P hst
  let K₀ : KCert (V.T24N.scheme24 (V.T24N.instOfTy24 i) vk) (Rel (accV VS vk)) :=
    kcertMono (fun c w h => hRel c w (Cert.T24H.Rel_mono3_24 Circuit P vk c w h))
      (V.T24N.childCertificate24 hn vk)
  let KB : KCert (schemeBT24 (V.T24N.instOfTy24 i) vk (VB.R11F.P₂24 Circuit) (VB.R11F.ok₂24 Circuit vk))
      (Rel (accV VS vk)) :=
    kcertBT24 (V.T24N.instOfTy24 i) vk (V.T24N.phases24 (V.T24N.instOfTy24 i)) _ _
      (kcertMono hRel (Lvm6.Node.T24.KBfinal24_native lay P hst (V.T24N.phases24 (V.T24N.instOfTy24 i)) vk))
  let K := K3T24 (V.T24N.instOfTy24 i) vk (VB.R11F.P₂24 Circuit) (VB.R11F.ok₂24 Circuit vk) K₀ KB
  have hK₀B : ∀ (x : List UInt8) (h : List Ev), ¬ K₀.B x h → (V.T24N.childStepSpec24 i vk x).D [] h := by
    intro x h hB
    by_contra hD
    exact hB (Or.inl hD)
  have hK₀ext : ∀ (c : Digest) (x : List UInt8) (h : List Ev),
      K₀.ext c x h = V.T24N.extractMap24 (V.T24N.iface24 Lvm6.V.T24.P17T24) c x h := fun _ _ _ => rfl
  have hKBB : ∀ (x : List UInt8) (h : List Ev), ¬ KB.B x h → (VB.T24H.SIB24 Circuit hs x).D [] h := by
    intro x h hB
    by_contra hD
    exact hB (Or.inl hD)
  have hKBext : ∀ (c : Digest) (x : List UInt8) (h : List Ev),
      KB.ext c x h = NodeB.T24H.witOfB24 (hdrView P17B x) (pick6 Whir.IDB h) := fun _ _ _ => rfl
  have hε : εFST K ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
    have e0 := V.T24N.childCertificate24_errors hn vk
    have eB := Lvm6.Node.T24.KBfinal24_native_errors lay P hst (V.T24N.phases24 (V.T24N.instOfTy24 i)) vk
    have he1 : K.ε = 0 := by
      show max K₀.ε KB.ε = 0
      rw [show K₀.ε = 0 from e0.1, show KB.ε = 0 from eB.1, max_self]
    have he2 : K.εB = εI6 := by
      show max K₀.εB KB.εB = εI6
      rw [show K₀.εB = εI6 from e0.2, show KB.εB = εI6 from eB.2, max_self]
    unfold εFST
    rw [he1, zero_add, he2]
    exact Multiproof.TruncatedMerkle.ledger_slack
  have hsf := Lvm6.Node.T24.staticOkT24_sound lay (Lvm6.Node.T24.progMbT24 lay) P hst
  have hiB : ∀ x, V.InstOkB (V.T24B.iBfast24 Circuit x) P.eval8 := fun _ =>
    ⟨Lvm6.Node.T24.staticFactsOk24 hsf, hsf.tyLay, hsf.tyLay.1,
      fun pt => (V.PT.eval8_eq _ pt).trans (V.phiChk_ok hsf.layout hsf.phi pt)⟩
  have hq : ∀ H vk c π, isS π = true → ((VS vk c π).queries H).length ≤ qVlvm := by
    intro H vk c π _
    rw [hon]
    exact V.T24B.queries_VScU3T24 _ P H vk c π
  change KS (Rel ((submissionOf VS (EXT24 (accV VS)) extXT24).acc vk))
    ((submissionOf VS (EXT24 (accV VS)) extXT24).V vk) (submissionOf VS (EXT24 (accV VS)) extXT24).E
    (submissionOf VS (EXT24 (accV VS)) extXT24).ε (submissionOf VS (EXT24 (accV VS)) extXT24).qV
  rw [submissionOf_acc, submissionOf_ε]
  have k := (KState.congr (kstate_of_kcertT
    (S := scheme3T24 (V.T24N.instOfTy24 i) vk (VB.R11F.P₂24 Circuit) (VB.R11F.ok₂24 Circuit vk)) isBH K)
    (V' := Vwith VS vk) (E' := EXT24 (accV VS)) (by
    intro L c π _ hμ hacc
    have hμ' : μT (S := scheme3T24 (V.T24N.instOfTy24 i) vk (VB.R11F.P₂24 Circuit) (VB.R11F.ok₂24 Circuit vk))
        isBH K L < 1 :=
      (muT_le_adjusted (S := scheme3T24 (V.T24N.instOfTy24 i) vk (VB.R11F.P₂24 Circuit) (VB.R11F.ok₂24 Circuit vk))
        isBH K L).trans_lt hμ
    cases hS : isS π
    · left
      obtain ⟨w, hw, hR⟩ := V_W_runLog VS vk c π hS hacc
      exact ⟨w, by rw [wBranchT24 _ c π L hS, hw], hR⟩
    · rw [V_S VS vk c π hS, hon] at hacc
      left
      cases hb : isB π
      · rw [Cert.T24H.VScU3T24_not_isB _ P vk c π hb] at hacc
        have hv : (VT (scheme3T24 (V.T24N.instOfTy24 i) vk (VB.R11F.P₂24 Circuit) (VB.R11F.ok₂24 Circuit vk))
            isBH c π).runLog L = some true := by
          rw [V3T24_off (V.T24N.instOfTy24 i) vk (VB.R11F.P₂24 Circuit) (VB.R11F.ok₂24 Circuit vk) c π hb]
          exact hRef vk L c π hS hacc
        exact childCaseT24 VS K₀ KB rfl hK₀B hK₀ext hS hb hμ' hv
      · rw [Cert.T24H.VScU3T24_isB _ P vk c π hb] at hacc
        obtain ⟨hπsz, front, raw, hexp, -, hBraw, -, hFM, haccBU⟩ :=
          R11F.VSBcompact24_replaysT (V.T24N.phases24 (V.T24N.instOfTy24 i)) L vk c π Circuit P hg hiB hacc
        exact bCaseT24 VS (V.T24N.phases24 (V.T24N.instOfTy24 i)) Circuit (VB.R11F.P₂24 Circuit)
          (VB.R11F.ok₂24 Circuit vk) (VB.T24H.SIB24 Circuit hs) (VB.R11F.followsP₂24 Circuit)
          (VB.R11F.qlenAll_P₂24 Circuit) (fun _ _ h => (NodeB.T24H.hdrB_of_ok24 h).2.2.2.1) K₀ KB hKBB hKBext
          hS hπsz hexp hFM hBraw hμ' haccBU)).mono hε
  exact k.ks fun H c π => V_queries_le VS H (hq H) vk c π

end On

/-- **`CertificateR` for the T24 entry over any instance and flag value with the deployed relation**
(PR #78's `certifiedCompactG`, by cases on the runtime test). -/
theorem certifiedOf (o : Option (Lvm6.Ty.TInst6 × V.PT)) (fl : Bool) (hfl : fl = V.T24E.flagOf o)
    (horig : ∀ Ti P, o = some (Ti, P) → ∃ lay, Ti = Lvm6.Node.T24.tiOfLM24 lay (Lvm6.Node.T24.progMbT24 lay)) :
    CertificateR XB.declared6B (submissionOfV (V.T24E.VSEof o fl)) := by
  rw [submissionOfV_eq]
  have hc : Computes extXT24 (EXT24 (accV (V.T24E.VSEof o fl))) XB.fuel6B := computesT24 _
  have hsz : extXT24.body.size ≤ progCap := sizeT24
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · rcases o with _ | ⟨Ti, P⟩
    · exact ksOff _ (V.T24E.VSEof_none fl) vk
    · cases hf : V.T24B.flagB24 Ti P
      · exact ksOff _ (V.T24E.VSEof_off Ti P (hfl.trans hf)) vk
      · obtain ⟨lay, rfl⟩ := horig Ti P rfl
        exact ksOn lay P hf _ (V.T24E.VSEof_on _ P (hfl.trans hf)) vk
  · rw [show (XB.submissionOfB (V.T24E.VSEof o fl) (EXT24 (accV (V.T24E.VSEof o fl))) extXT24).δ = 0 from
      submissionOf_δ (V.T24E.VSEof o fl) (EXT24 (accV (V.T24E.VSEof o fl))) extXT24]
    exact complete (V.T24E.VSEof o fl) _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB (V.T24E.VSEof o fl) (EXT24 (accV (V.T24E.VSEof o fl))) extXT24).ε =
        (2 : ℝ≥0)⁻¹ ^ 128 from submissionOf_ε (V.T24E.VSEof o fl) (EXT24 (accV (V.T24E.VSEof o fl))) extXT24]; rfl,
      by rw [show (XB.submissionOfB (V.T24E.VSEof o fl) (EXT24 (accV (V.T24E.VSEof o fl))) extXT24).δ = 0 from
        submissionOf_δ (V.T24E.VSEof o fl) (EXT24 (accV (V.T24E.VSEof o fl))) extXT24]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

/-- **End-to-end `CertificateR` for the T24 entry.** No premise: the guard is the deployed verifier's runtime test. -/
theorem certifiedT24U : CertificateR XB.declared6B submissionT24U :=
  certifiedOf V.T24E.inst24 V.T24E.flagD rfl
    (fun _ _ h => Lvm6.Node.T24.Artifact.origin24 (layout := Lvm6.Data24.layHex24)
      (classes := Lvm6.Data24.phiHex24) h)

end Lvm6.CompactB.T24U
