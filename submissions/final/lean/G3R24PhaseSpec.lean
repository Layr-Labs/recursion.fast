import G3R24SpongeInputs
import G3R24Opening
import G3R24RingSpec
import G3R24Read
import G3RTypedSpec
import G3RBudget
import G3RAssembly
import Lvm6CertExt
import Lvm6WhirCommit

set_option autoImplicit false
set_option maxRecDepth 5000

namespace Lvm6.V.T24N

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty

def instOfTy24 (i : Hdr → TyInst6) : T24.Inst24 :=
  fun x ↦ ((i x).Ti, (i x).pw, (i x).acc)

abbrev spongeGood24 (_ : Hdr) (q : Stack) : Prop := SP.SGood24 q

abbrev typedGood24 (i : Hdr → TyInst6) (x : Hdr) (q : Stack) : Prop := TGoodAt 14 (i x) q

theorem phaseSpecs24 (i : Hdr → TyInst6) (I : Shape → OpeningIface)
    (whir : Shape → StackClaim6 → VerifierProgram Bool)
    (hsponge : Stmt.spongeSpec6 (fun sh _ ↦ spongePhase24 sh) spongeGood24)
    (hcommit : Stmt.commitSpec6 I commit6)
    (hopen : Stmt.openSpec6 I whir)
    (hlist : ∀ sh, (I sh).L₀ ≤ sh.L₀) :
    PhaseSpecs { phases24 (instOfTy24 i) with whir := whir } I spongeGood24 (typedGood24 i) := by
  have hm := maok24 (instOfTy24 i)
  exact ⟨hcommit, T24.treeSpecS24, hsponge, fun sh x ↦ typedSpec24 sh (i x),
    ringSpec24, hopen, hlist, T24.treeProgS24_noCommit, fun sh _ ↦ spongePhase24_noCommit sh,
    fun sh x ↦ typedPhase24_noCommit sh (i x).Ti (i x).pw (i x).acc,
    ringPhase24_noCommit, hm.commit, hm.tree, fun sh _ ↦ hm.sponge sh, hm.typed⟩

abbrev ExtGood24 (i : Hdr → TyInst6) (I : Shape → OpeningIface)
    (GW : Shape → StackClaim6 → List Ev → Prop) (x : List UInt8) (h : List Ev) : Prop :=
  ExtAll I spongeGood24 (typedGood24 i) T24.P17T24 x h ∧ RG I GW T24.P17T24 h

open scoped ENNReal NNReal

noncomputable def stepSpec24 {i : Hdr → TyInst6} {I : Shape → OpeningIface}
    {GW : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecs (phases24 (instOfTy24 i)) I spongeGood24 (typedGood24 i))
    (HG : Stmt.openGoodC GW (phases24 (instOfTy24 i)).whir) (vk : Digest) (x : List UInt8) :
    Spec ((scheme24 (instOfTy24 i) vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtGood24 i I GW x h) (εI6 : ℝ≥0∞) 0 0 :=
  SI6G H HG T24.P17T24 vk x

/-- The node obligation uses the actual T24 child readers and verifier relation. -/
def NodeSound24 (VS : SProg) (i : Hdr → TyInst6) : Prop :=
  ∀ (vk c : Digest) (x : Hdr) (q : Stack), HdrWF T24.P17T24 x →
    stmtOk c x = true → x.vk = vk →
    Good6 (fun x q ↦ spongeGood24 x q ∧ typedGood24 i x q) x q →
      Rel (accV VS vk) c (witOf6 x q (Cert.signedChild24 q) (Cert.leafSig24 q))

noncomputable def extractMap24 (I : OpeningIface) (_ : Digest) (x : List UInt8) (h : List Ev) : Wit :=
  let q := X.pick6 I h
  witOf6 (hdrView T24.P17T24 x) q (Cert.signedChild24 q) (Cert.leafSig24 q)

theorem extractMap24_sound {VS : SProg} {i : Hdr → TyInst6} {I : Shape → OpeningIface}
    {GW : Shape → StackClaim6 → List Ev → Prop} (hn : NodeSound24 VS i)
    {vk c : Digest} {x : List UInt8} {h : List Ev}
    (hok : (scheme24 (instOfTy24 i) vk).ok c x = true) (hg : ExtGood24 i I GW x h) :
    Rel (accV VS vk) c (extractMap24 (I T24.P17T24) c x h) := by
  obtain ⟨⟨hp, q, hq, ht, hs, hty⟩, _⟩ := hg
  have hh := hdrView_of_ok T24.P17T24 vk c x hok
  unfold extractMap24
  rw [Cert.pick6_eq hp hq]
  exact hn vk c _ _ hh.1 hh.2.1 hh.2.2 ⟨ht, hs, hty⟩

noncomputable def ext24 {VS : SProg} {i : Hdr → TyInst6} (I : Shape → OpeningIface)
    (GW : Shape → StackClaim6 → List Ev → Prop) (hn : NodeSound24 VS i) (vk : Digest) :
    Ext6 (scheme24 (instOfTy24 i) vk) (Rel (accV VS vk)) (ExtGood24 i I GW) where
  BL _ _ := False
  BL_nil _ := not_false
  BL_read _ _ _ _ := not_false
  BL_commit _ _ _ _ _ := not_false
  BL_group _ _ _ _ _ := by rw [Cert.esc_of_forall (fun _ ↦ not_false)]; exact zero_le
  ext := extractMap24 (I T24.P17T24)
  extract hok _ _ hg _ _ := extractMap24_sound hn hok hg

noncomputable def childKCert24 {VS : SProg} {i : Hdr → TyInst6} {I : Shape → OpeningIface}
    {GW : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecs (phases24 (instOfTy24 i)) I spongeGood24 (typedGood24 i))
    (HG : Stmt.openGoodC GW (phases24 (instOfTy24 i)).whir)
    (hn : NodeSound24 VS i) (vk : Digest) :
    KCert (scheme24 (instOfTy24 i) vk) (Rel (accV VS vk)) :=
  kcert24 (instOfTy24 i) vk (stepSpec24 H HG vk) zero_le_εI6 (ext24 I GW hn vk)

theorem childKCert24_budget {VS : SProg} {i : Hdr → TyInst6} {I : Shape → OpeningIface}
    {GW : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecs (phases24 (instOfTy24 i)) I spongeGood24 (typedGood24 i))
    (HG : Stmt.openGoodC GW (phases24 (instOfTy24 i)).whir)
    (hn : NodeSound24 VS i) (vk : Digest) :
    Scheme.εFS (childKCert24 H HG hn vk) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  εFS_kcert24


theorem keyedPhaseSpecs24 (i : Hdr → TyInst6)
    (hsponge : Stmt.spongeSpec6 (fun sh _ ↦ spongePhase24 sh) spongeGood24) :
    PhaseSpecs (keyedPhases24 (instOfTy24 i)) iface24 spongeGood24 (typedGood24 i) :=
  phaseSpecs24 i iface24 whirAt24 hsponge commitSpec24 openSpec24 iface24_list

noncomputable def fullStepSpec24 (i : Hdr → TyInst6)
    (hsponge : Stmt.spongeSpec6 (fun sh _ ↦ spongePhase24 sh) spongeGood24) (vk : Digest) (x : List UInt8) :
    Spec ((scheme24 (instOfTy24 i) vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtGood24 i iface24 openingGood24 x h) (εI6 : ℝ≥0∞) 0 0 := by
  have hp := SI6G (keyedPhaseSpecs24 i hsponge) openingGood24_spec T24.P17T24 vk x
  change Spec (prog6 (keyedPhases24 (instOfTy24 i)) T24.P17T24 vk x) _ _ _ _ _ at hp
  rw [keyedProg24_eq] at hp
  exact hp

/-- Child knowledge certificate with the false-luck extractor, required by the compact union ledger. -/
noncomputable def childKCertZero24 {VS : SProg} {i : Hdr → TyInst6}
    (hsponge : Stmt.spongeSpec6 (fun sh _ ↦ spongePhase24 sh) spongeGood24)
    (hn : NodeSound24 VS i) (vk : Digest) :
    KCert (scheme24 (instOfTy24 i) vk) (Rel (accV VS vk)) :=
  let X := ext24 iface24 openingGood24 hn vk
  kcertOfInv (S := scheme24 (instOfTy24 i) vk) (εI := εI6) (εL := 0) (fullStepSpec24 i hsponge vk)
    zero_le_εI6 (fun x _ hr ↦ reach_grindBits (prog6_noGrind24 _ vk x) hr)
    X.BL X.BL_nil X.BL_read X.BL_commit
    (fun {_ h p} _ _ _ _ _ ↦ by
      change esc (fun _ : List Ev ↦ ¬ False) h p ≤ (0 : ℝ≥0∞)
      rw [Cert.esc_of_forall (fun _ ↦ not_false)])
    (by simpa only [add_zero] using εI6_lt_one) X.ext X.extract

theorem childKCertZero24_errors {VS : SProg} {i : Hdr → TyInst6}
    (hsponge : Stmt.spongeSpec6 (fun sh _ ↦ spongePhase24 sh) spongeGood24)
    (hn : NodeSound24 VS i) (vk : Digest) :
    (childKCertZero24 hsponge hn vk).ε = 0 ∧ (childKCertZero24 hsponge hn vk).εB = εI6 := by
  exact ⟨rfl, add_zero _⟩

end Lvm6.V.T24N
