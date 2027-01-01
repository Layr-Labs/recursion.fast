-- Stage 2D (EV-HPQ2 + FROB6): stage-2 certificate at the deployed EV10 phases (`phasesFEV`, `GWDcPQ2`).
import Lvm6RideFrobEV
import SmallCapsSoundBase

set_option autoImplicit false

namespace Lvm6.RideFinal

open RecursionFast Lvm.T LeanVM.Parameters Lvm.FS
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6 Lvm6.X Lvm6.V Lvm6.Cert Lvm6.Whir.PQ2Iface
open scoped NNReal

/-- **The extractor G at stage 2** for the deployed EV10 relations (`GWDcPQ2`). -/
abbrev G6R (inst : Hdr → Ty.TyInst6) (x : List UInt8) (h : List Ev) : Prop :=
  ExtAll Whir.I6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (inst x) q) P17 x h ∧ RG Whir.I6 GWDcPQ2 P17 h

/-- The witness of the pinned candidate with a child decoding. -/
noncomputable def witR (childOf : Stack → Signed) (sigLeafOf : Stack → Sig) (I : OpeningIface) (_ : Digest)
    (x : List UInt8) (h : List Ev) : Wit :=
  let q := pick6 I h
  witOf6 (hdrView P17 x) q (childOf q) (sigLeafOf q)

section

variable (tv : Shape → V.VShape) (htv : (tv P17).nStar = (toV P17).nStar) (B : TyBase6) (hB : staticOk6 B = true)
  (VS : SProg) (childOf : Stack → Signed) (sigLeafOf : Stack → Sig)
  (hnode : Stmt.node6V (fun _ ↦ VS) (Node.Asm.rest6 B hB) childOf sigLeafOf)

/-- **The extractor obligations at stage 2** for `prog6F (phasesFEV (inst6 B hB))`. -/
noncomputable def evidenceR (vk : Digest) :
    Ext6 (schemeOfT tv (prog6F (phasesFEV (inst6 B hB))) P17 vk) (Rel (accV VS vk)) (G6R (inst6 B hB)) where
  BL _ _ := False
  BL_nil _ := not_false
  BL_read _ _ _ _ := not_false
  BL_commit _ _ _ _ _ := not_false
  BL_group _ _ _ _ _ := by rw [Multiproof.SmallCaps.esc_of_forall (fun _ => not_false)]; exact zero_le
  ext := witR childOf sigLeafOf (Whir.I6 P17)
  extract := fun {c x _} hok _ _ good _ _ => by
    obtain ⟨⟨pinned, q, candidate, tree, sponge, typed⟩, -⟩ := good
    have hok' : V.hdrOkWith leafStmt nodeStmt (toV P17).nStar vk c ⟨x.toArray⟩ = true := by
      rw [← htv]; exact hok
    obtain ⟨hwf, hst, hvk⟩ := Multiproof.SmallCaps.hdrView_ok vk c x hok'
    unfold witR
    rw [Multiproof.SmallCaps.pick6_eq pinned candidate]
    exact hnode vk c _ q hwf hst hvk ⟨tree, sponge, typed⟩

/-- **The stage-2 EV10 certificate** (`kcertAsmGFT`). -/
noncomputable def certR (vk : Digest) :=
  kcertAsmGFT tv (phaseSpecsFEV (inst6 B hB)) (openGoodFEV (inst6 B hB))
    (phasesFollowFEV (inst6 B hB)) vk (evidenceR tv htv B hB VS childOf sigLeafOf hnode vk)

/-- **The stage-2 certificate ledger**: `εFS ≤ 2^-128`. -/
theorem εFS_certR (vk : Digest) :
    Scheme.εFS (certR tv htv B hB VS childOf sigLeafOf hnode vk) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  εFS_kcert6T (hL := zero_le_εI6) (hng := prog6F_noGrind (phasesFollowFEV (inst6 B hB)) vk)

/-- **`Open6.sound` for the stage-2 EV10 certificate**, given `ExtEq6` against it. -/
theorem sound2R {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    (hE : ∀ vk, ExtEq6 EX (certR tv htv B hB VS childOf sigLeafOf hnode vk)) :
    ∀ vk, ∃ K : KCert (schemeOfT tv (prog6F (phasesFEV (inst6 B hB))) P17 vk) (Rel (accV VS vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  sound_asmGFT tv (VS := fun _ ↦ VS) (phaseSpecsFEV (inst6 B hB)) (openGoodFEV (inst6 B hB))
    (phasesFollowFEV (inst6 B hB)) (fun vk ↦ evidenceR tv htv B hB VS childOf sigLeafOf hnode vk) hE

/-- **`SFront6.goodL` for the stage-2 EV10 certificate**. -/
theorem goodL2R (vk : Digest) (c : Digest) (π : RecursionFast.Proof) (L : Log)
    (hA : Avail (certR tv htv B hB VS childOf sigLeafOf hnode vk) c π L) (x : List UInt8) (h : List Ev)
    (hE : (schemeOfT tv (prog6F (phasesFEV (inst6 B hB))) P17 vk).Ex (fun _ x h ↦ (x, h)) c π L =
      some (x, h)) : G6R (inst6 B hB) x h :=
  goodL6FT tv _ _ _ vk _ c π L hA x h hE

end

#print axioms evidenceR
#print axioms εFS_certR
#print axioms sound2R
#print axioms goodL2R

end Lvm6.RideFinal
