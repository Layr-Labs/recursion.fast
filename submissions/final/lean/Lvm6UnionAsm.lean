-- New for P17F (LEAN stream, milestone 3): the two-shape certificate's soundness obligation `SSound VScU EX vk`
-- with the guard on: the union scheme, its knowledge certificate `KU`, the refinement and the extraction. The
-- `P17` side is proved here from the deployed certificate's lemmas through the union scheme's congruence; the
-- final shape's side takes the verifier twin's refinement and the extractor's facts as hypotheses.
import Lvm6UnionRef
import Lvm6UnionExtA
import Lvm6FWGW
import Lvm6CertPhases
import Lvm6FWCommit
import Lvm6UnionDefs
import Lvm6FWFollow

/-! Merged from module `Lvm6FWPhases` (formerly its own file; content unchanged). -/
section
-- New for P17F (LEAN stream, W): the two-shape phases `phasesWU` follow the schedule at `P17` and at `P17H`.
/-!
# The two-shape phases follow the schedule

* `whirAtU_followsG`, `whirAtU_follows17`: the two-shape opening follows §6.6 at `P17H` and `P17`.
* **`phasesFollowWU`** (`PhasesFollow (phasesWU inst) P17H`), **`phasesFollowWU17`** (at `P17`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- `whirAtU` follows §6.6 of `P17H`'s schedule. -/
theorem whirAtU_followsG (cl : StackClaim6) :
    Follows (whirAtU P17H cl) (opsOf P17H.levs P17H.openPart) := by
  rw [whirAtU_P17H]
  exact Whir.whirPG_follows cl

/-- `whirAtU` follows §6.6 of `P17`'s schedule. -/
theorem whirAtU_follows17 (cl : StackClaim6) :
    Follows (whirAtU P17 cl) (opsOf P17.levs P17.openPart) := by
  rw [whirAtU_P17]
  exact whirAt_follows cl

/-- **`PhasesFollow` at `P17H`** for the two-shape phases at every instance map. -/
theorem phasesFollowWU (inst : Hdr → Ty.TyInst6) : PhasesFollow (phasesWU inst) P17H :=
  SP.phases6_follows (fun x => Ty.typedPhase6_follows P17H rfl (inst x)) (ringPhase6_follows P17H)
    whirAtU_followsG

/-- **`PhasesFollow` at `P17`** for the two-shape phases at every instance map. -/
theorem phasesFollowWU17 (inst : Hdr → Ty.TyInst6) : PhasesFollow (phasesWU inst) P17 :=
  SP.phases6_follows (fun x => Ty.typedPhase6_follows P17 rfl (inst x)) (ringPhase6_follows P17)
    whirAtU_follows17

end Lvm6.V
end
/-! End of merged module `Lvm6FWPhases`. -/

/-! Merged from module `Lvm6FWSpecs` (formerly its own file; content unchanged). -/
section
-- New for P17F (LEAN stream, W): `PhaseSpecs` for the two-shape phases `phasesWU` with the two-shape seam `I6U`
-- (twin of `Lvm6CertPhases`'s `phaseSpecsW`).
/-!
# `PhaseSpecs` for `phasesWU`

* **`phaseSpecsWU inst`**: `PhaseSpecs (phasesWU inst) I6U (SGood6) (TGood6 (inst x))`, from `commitSpec6_U`,
  `openSpec6_U`, `listL_I6U` and the typed, ring and MA statements of `phaseSpecsW`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **`PhaseSpecs`** for the two-shape phases at every instance map (sponge relation `SGood6`, typed relation
`TGood6 (inst x)`), with the two-shape seam `I6U`. -/
theorem phaseSpecsWU (inst : Hdr → Ty.TyInst6) :
    PhaseSpecs (phasesWU inst) Whir.I6U (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (inst x) q) :=
  SP.phases6_specs Whir.commitSpec6_U (fun sh x => Ty.typedSpec6 sh (inst x)) ringSpec6_asm Whir.openSpec6_U
    Whir.listL_I6U (fun sh x => Ty.typedPhase6_noCommit sh (inst x)) ringPhase6_noCommit (typedPhase6_ma_at inst)

end Lvm6.V
end
/-! End of merged module `Lvm6FWSpecs`. -/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (ExtSpec6 pick6 EX6D EX6 G6)
open scoped NNReal ENNReal

section Asm

variable (hB : V.staticOk6 V.base6 = true)

/-- The two-shape phases at the deployed base. -/
noncomputable abbrev ΦU : Phases := Φ6U V.base6 hB

/-- The node theorem at the deployed base (`node6V_Φ6` along `base6_eq`). -/
theorem node6V_base6 : Stmt.node6V (VSasm (V.Φ6 V.base6 hB)) (Node.Asm.rest6 V.base6 hB)
    (Node.childOf6 Node.Asm.trOfS Node.Asm.σOfS) Node.Asm.σlOfS := by
  revert hB
  rw [V.base6_eq]
  exact V.node6V_Φ6 V.phiP6

/-- At the deployed base with the guard on, today's `S` branch is `VSasm (Φ6 base6 hB) P17`. -/
theorem VSc6_asm : VSc6 = VSasm (V.Φ6 V.base6 hB) P17 := by
  rw [VSc6_eq, VSF6_on hB]

/-- **The extraction into the two-shape relation.** -/
theorem hextU (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : (schemeU (ΦU hB) vk).ok c x = true)
    (hE : ExtU Whir.I6U (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) Whir.GWDcU x h) :
    Rel (accV VScU vk) c (ExtSpec6 (Whir.I6U (shOf x)) c x h) := by
  have := extractU (VS := VSasm (V.Φ6 V.base6 hB)) (node6V_base6 hB) hok hE
  rw [← VSc6_asm hB] at this
  exact Rel_mono vk c _ this

/-- **The two-shape knowledge certificate** at the deployed base. -/
noncomputable def KU (vk : Digest) : KCert (schemeU (ΦU hB) vk) (Rel (accV VScU vk)) :=
  kcertU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB))
    (V.phasesFollowWU17 (V.inst6 V.base6 hB)) (V.phasesFollowWU (V.inst6 V.base6 hB)) vk (hextU hB vk)

theorem εFS_KU (vk : Digest) : Scheme.εFS (KU hB vk) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  εFS_kcertU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB))
    (V.phasesFollowWU17 (V.inst6 V.base6 hB)) (V.phasesFollowWU (V.inst6 V.base6 hB)) vk (hextU hB vk)

/-- `P17`'s scheme at the two-shape phases is `Φ6`'s. -/
theorem schemeOf_ΦU (vk : Digest) : schemeOf (prog6 (ΦU hB)) P17 vk = schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk := by
  unfold schemeOf
  rw [prog6_Φ6U_P17]

/-- **Refinement off version 2**: today's branch accepting gives the union scheme accepting. -/
theorem refA (vk : Digest) (L : Log) (c : Digest) (π : Proof) (hS : isS π = true) (hf : V.isF π = false)
    (h : (VScU vk c π).runLog L = some true) : ((schemeU (ΦU hB) vk).V c π).runLog L = some true := by
  rw [VScU_not_isF vk c π hf, VSc6_asm hB] at h
  have hr := refines6_asm (V.Φ6 V.base6 hB) P17 vk L c π hS h
  rw [V_congrA (ΦU hB) (V.phasesFollowWU17 _) vk c π hf, schemeOf_ΦU]
  exact hr

/-- The union scheme accepting off version 2 is `Φ6`'s `P17` scheme accepting. -/
theorem accA (vk : Digest) (L : Log) (c : Digest) (π : Proof) (hf : V.isF π = false)
    (h : ((schemeU (ΦU hB) vk).V c π).runLog L = some true) :
    ((schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).V c π).runLog L = some true := by
  rwa [V_congrA (ΦU hB) (V.phasesFollowWU17 _) vk c π hf, schemeOf_ΦU] at h

/-- The union replay off version 2 is `Φ6`'s `P17` replay. -/
theorem exA (vk : Digest) (c : Digest) (π : Proof) (hf : V.isF π = false) (L : Log) :
    (schemeU (ΦU hB) vk).Ex (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L =
      (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).Ex (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h))
        c π L := by
  rw [Ex_congrA (ΦU hB) (V.phasesFollowWU17 _) vk c π hf (fun _ x h => (x, h)) L]
  unfold schemeOf
  rw [prog6_Φ6U_P17]

/-- `ExtU` at a `P17` statement is the deployed `G6`. -/
theorem G6_of_ExtU {x : List UInt8} {h : List Ev} (hx : shOf x = P17)
    (hE : ExtU Whir.I6U (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) Whir.GWDcU x h) :
    G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) x h := by
  unfold ExtU at hE
  rw [hx] at hE
  have hI : Whir.I6U P17 = Whir.I6 P17 := by rw [Whir.I6U_key openKey_P17, X.I6_P]
  have hW : Whir.GWDcU P17 = Whir.GWDc P17 := funext fun cl => funext fun h => Whir.GWDcU_key openKey_P17 cl h
  obtain ⟨h1, h2⟩ := hE
  refine ⟨?_, ?_⟩
  · unfold ExtAll at h1 ⊢; rw [hI] at h1; exact h1
  · unfold RG at h2 ⊢
    obtain ⟨cl, hm, hb, hg⟩ := h2
    refine ⟨cl, hm, ?_, ?_⟩
    · unfold BatchTie at hb ⊢; rw [hI] at hb; exact hb
    · rw [hW] at hg; exact hg

/-- The union replay's statement is the proof's header. -/
theorem Ex_hdrU {Φ : Phases} {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeU Φ vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take 824 ∧ 824 ≤ π.size := by
  unfold Scheme.Ex at hE
  rw [hdr_schemeU] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    refine ⟨?_, hs⟩
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hr
    cases hr
    rfl
  · rw [V.hdr6, if_neg hs] at hE
    cases hE

/-- The union replay's header passes the union check. -/
theorem Ex_okU {Φ : Phases} {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeU Φ vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) : (schemeU Φ vk).ok c x = true :=
  X.Ex_ok hE

/-- **The header key is the scheme's key** on every union replay. -/
theorem hdrKey6_of_ExU {Φ : Phases} {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeU Φ vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) : X.hdrKey6 π = vk := by
  obtain ⟨rfl, -⟩ := Ex_hdrU hE
  exact (hdrView_okU (Ex_okU hE)).2.2

/-- The statement's shape on a version-2 / other proof. -/
theorem shOf_take (π : Proof) : shOf (π.data.toList.take 824) = if V.isF π = true then P17H else P17 := by
  rw [shOf, isFH_take π 824 (by norm_num)]

/-- **Extraction off version 2**: the deployed extractor's argument through the union scheme. -/
theorem extA (vk : Digest) (EX : Digest → Proof → Log → Option Wit)
    (hEA : ∀ c π L, π.size = X.pz6 → EX c π L = EX6D (accV VScU) DD c π L)
    (L : Log) (c : Digest) (π : Proof) (hS : isS π = true) (hf : V.isF π = false) (hl : L.length ≤ logCap)
    (hμ : Scheme.μ (KU hB vk) L < 1) (hacc : ((schemeU (ΦU hB) vk).V c π).runLog L = some true) :
    (∃ w, EX c π L = some w ∧ Rel (accV VScU vk) c w) ∨ EX c π L = (schemeU (ΦU hB) vk).Ex (KU hB vk).ext c π L := by
  have hlen : π.size = X.pz6 :=
    len6_whirAt (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) vk c π L hS (accA hB vk L c π hf hacc)
  rw [hEA c π L hlen]
  obtain ⟨w, hw, hR⟩ := Scheme.final_law (KU hB vk) L c π hμ hacc
  have hw' := hw
  rw [X.Ex_map] at hw'
  obtain ⟨⟨x, h⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hw'
  have hpA : (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) := by
    exact (exA hB vk c π hf L).symm.trans hp
  by_cases hD : W.InDomW c π L
  · right
    rw [X.EX6D_dom _ _ hD, hw]
    have hx : shOf x = P17 := by rw [(Ex_hdrU hp).1, shOf_take, hf]; rfl
    have hG := G6_of_ExtU hB hx (ext_of_availU _ _ _ _ vk (hextU hB vk) ⟨hS, hl, hμ, hacc⟩ hp)
    obtain ⟨hI, hO, hH⟩ := X.descendsD (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) hpA hlen hD.2.1 hD.2.2
      (Scheme.mu_lt_one hμ).1 hG
    rw [X.ex6_some (Whir.I6 P17) hS hlen hpA hI hO hH]
    show some (ExtSpec6 (Whir.I6 P17) c x h) = some (ExtSpec6 (Whir.I6U (shOf x)) c x h)
    rw [hx, Whir.I6U_key openKey_P17, X.I6_P]
  · left
    rw [X.EX6D_out _ _ hS hD, hdrKey6_of_ExU hp]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩

end Asm

end Lvm6.Cert
