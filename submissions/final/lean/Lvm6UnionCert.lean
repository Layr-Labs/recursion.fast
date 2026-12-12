-- New for P17F (LEAN stream, milestone 3 (c)): the knowledge certificate of the two-shape scheme, by cases on the
-- statement's shape. `KCert` reads a scheme only through its statements, programs and header check, so the
-- certificate is `kcertOfInv` on `schemeU` itself with the per-statement phase specification at `shOf x`
-- (`SI6G` at `P17` or `P17H`); no union bound appears: one group bound `εI6` serves both shapes.
import Lvm6UnionDefs

/-!
# The two-shape knowledge certificate

* **`ExtU I SGood TGood GWc x h`**: the extractor's facts at the statement's shape `shOf x`.
* **`SIU`**: `SI6G` at `shOf x`, as a specification of `(schemeU Φ vk).P x` (`schemeU_P`).
* **`kcertU`**: `kcertOfInv` on `schemeU Φ vk`, no luck, the extraction map `ExtSpec6 (I (shOf x))`; **`εFS_kcertU`**:
  `εFS ≤ 2^-128` (the same ledger as `P17`'s, `Params17.ledger_total`).
* **`ext_of_availU`**: on an available log the replayed history satisfies `ExtU`.
* **`hdrView_okM`**, **`extractU`**: a header either check accepts has a well-formed view with statement `c` and key
  `vk`; from the node theorem, `ExtSpec6 (I (shOf x))` is a witness.
-/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (ExtSpec6 pick6 pick6_mem)
open scoped NNReal ENNReal

section Gen

variable {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  {GWc : Shape → StackClaim6 → List Ev → Prop}

/-- **The extractor's facts at the statement's shape.** -/
def ExtU (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) (GWc : Shape → StackClaim6 → List Ev → Prop)
    (x : List UInt8) (h : List Ev) : Prop :=
  ExtAll I SGood TGood (shOf x) x h ∧ RG I GWc (shOf x) h

/-- **The phase specification at the statement's shape**, as one of the union scheme's program. -/
noncomputable def SIU (H : PhaseSpecs Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir) (vk : Digest)
    (x : List UInt8) :
    Spec ((schemeU Φ vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtU I SGood TGood GWc x h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 := by
  rw [schemeU_P]
  exact SI6G H HG (shOf x) vk x

/-- The union scheme's programs never grind. -/
theorem schemeU_noGrind (hF17 : PhasesFollow Φ P17) (hFG : PhasesFollow Φ P17H) (vk : Digest) (x : List UInt8)
    (h : List Ev) (hr : ((schemeU Φ vk).P x).Reachable h) : grindBits h = 0 := by
  rw [schemeU_P] at hr
  have hF : PhasesFollow Φ (shOf x) := by
    unfold shOf; split
    · exact hFG
    · exact hF17
  exact reach_grindBits (prog6_noGrind Φ hF vk x) hr

set_option maxRecDepth 4000 in
/-- **The two-shape knowledge certificate**, for any extraction proof `hext` of the map `ExtSpec6 (I (shOf x))`. -/
noncomputable def kcertU (H : PhaseSpecs Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir)
    (hF17 : PhasesFollow Φ P17) (hFG : PhasesFollow Φ P17H) (vk : Digest) {R : Digest → Wit → Prop}
    (hext : ∀ {c x h}, (schemeU Φ vk).ok c x = true → ExtU I SGood TGood GWc x h →
      R c (ExtSpec6 (I (shOf x)) c x h)) :
    KCert (schemeU Φ vk) R :=
  kcertOfInv (S := schemeU Φ vk) (εI := εI6) (εL := 0) (SIU H HG vk) zero_le_εI6
    (schemeU_noGrind hF17 hFG vk) (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    ((add_zero εI6).trans_lt εI6_lt_one)
    (fun c x h ↦ ExtSpec6 (I (shOf x)) c x h) (fun hok _ _ hE _ _ ↦ hext hok hE)

variable (H : PhaseSpecs Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir) (hF17 : PhasesFollow Φ P17)
  (hFG : PhasesFollow Φ P17H) {R : Digest → Wit → Prop}

set_option maxRecDepth 4000 in
/-- **The ledger**: `εFS (kcertU …) = 0 + 7·2^-131 + badCount/2^256 ≤ 2^-128`. -/
theorem εFS_kcertU (vk : Digest)
    (hext : ∀ {c x h}, (schemeU Φ vk).ok c x = true → ExtU I SGood TGood GWc x h →
      R c (ExtSpec6 (I (shOf x)) c x h)) :
    Scheme.εFS (kcertU H HG hF17 hFG vk hext) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  Scheme.εFS_le_of _ (by
    show (0 : ℝ≥0) + (εI6 + 0) + (2 : ℝ≥0)⁻¹ ^ 139 ≤ (2 : ℝ≥0)⁻¹ ^ 128
    rw [← NNReal.coe_le_coe]
    norm_num [εI6])

theorem kcertU_ext (vk : Digest)
    (hext : ∀ {c x h}, (schemeU Φ vk).ok c x = true → ExtU I SGood TGood GWc x h →
      R c (ExtSpec6 (I (shOf x)) c x h)) :
    (kcertU H HG hF17 hFG vk hext).ext = fun c x h ↦ ExtSpec6 (I (shOf x)) c x h := rfl

/-- **On an available log the replayed history satisfies `ExtU`.** -/
theorem ext_of_availU (vk : Digest)
    (hext : ∀ {c x h}, (schemeU Φ vk).ok c x = true → ExtU I SGood TGood GWc x h →
      R c (ExtSpec6 (I (shOf x)) c x h))
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hA : Avail (kcertU H HG hF17 hFG vk hext) c π L)
    (hE : (schemeU Φ vk).Ex (fun _ x h ↦ (x, h)) c π L = some (x, h)) : ExtU I SGood TGood GWc x h := by
  obtain ⟨-, -, hμ, hacc⟩ := hA
  obtain ⟨x', h', -, hr, ha, hB, -, -, hEx⟩ := Scheme.final_good _ L c π hμ hacc
  rw [hEx] at hE
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
  have hD : (SIU H HG vk x').D [] h' := by
    by_contra hD
    exact hB (Or.inl hD)
  exact (SIU H HG vk x').post (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

end Gen

/-! ## The header and the extraction -/

/-- **`hdrView_ok` at any magic**: the check at `m` (the magic is not read by the view) gives a well-formed view
whose statement is `c` and whose key is `vk`. -/
theorem hdrView_okM (m : List UInt8) (vk c : Digest) (x : List UInt8)
    (h : V.hdrOkWithM m leafStmt nodeStmt (2 ^ P17.logN) vk c ⟨x.toArray⟩ = true) :
    HdrWF P17 (hdrView P17 x) ∧ stmtOk c (hdrView P17 x) = true ∧ (hdrView P17 x).vk = vk := by
  unfold V.hdrOkWithM at h
  exact hdrView_of_checks P17 vk c x h

/-- **The union scheme's check gives the header's view** (either magic). -/
theorem hdrView_okU {Φ : Phases} {vk c : Digest} {x : List UInt8} (hok : (schemeU Φ vk).ok c x = true) :
    HdrWF P17 (hdrView P17 x) ∧ stmtOk c (hdrView P17 x) = true ∧ (hdrView P17 x).vk = vk := by
  change (if V.isFH x = true then V.hdrOkWithM V.magicF leafStmt nodeStmt (toV P17H).nStar vk c ⟨x.toArray⟩
    else V.hdrOkWith leafStmt nodeStmt (toV P17).nStar vk c ⟨x.toArray⟩) = true at hok
  split at hok
  · exact hdrView_okM V.magicF vk c x hok
  · exact hdrView_okM V.magic6 vk c x hok

/-- The statement's shape has `P17`'s header view. -/
theorem hdrView_shOf (x : List UInt8) : hdrView (shOf x) = hdrView P17 := by
  unfold shOf; split <;> rfl

/-- The statement's shape has `P17`'s leaf size. -/
theorem logN_shOf (x : List UInt8) : (shOf x).logN = P17.logN := by
  unfold shOf; split <;> rfl

/-- **The extraction is sound** at the statement's shape (`extract6`'s twin): from the node theorem, the union
scheme's header check and `ExtU`, the map `ExtSpec6 (I (shOf x))` gives a witness. -/
theorem extractU {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    {GWc : Shape → StackClaim6 → List Ev → Prop} {VS : Shape → SProg}
    (hN : Stmt.node6V VS (fun x q ↦ SGood x q ∧ TGood x q) (Node.childOf6 Node.Asm.trOfS Node.Asm.σOfS)
      Node.Asm.σlOfS)
    {vk c : Digest} {x : List UInt8} {h : List Ev} (hok : (schemeU Φ vk).ok c x = true)
    (hG : ExtU I SGood TGood GWc x h) : Rel (accV (VS P17) vk) c (ExtSpec6 (I (shOf x)) c x h) := by
  obtain ⟨⟨hp, q, hq, hT, hS, hTg⟩, -⟩ := hG
  rw [hdrView_shOf] at hT hS hTg
  rw [logN_shOf] at hT
  obtain ⟨hwf, hst, hvk⟩ := hdrView_okU hok
  rw [extSpec6_eq, pick6_eq hp hq]
  exact hN vk c (hdrView P17 x) q hwf hst hvk ⟨hT, hS, hTg⟩

end Lvm6.Cert
