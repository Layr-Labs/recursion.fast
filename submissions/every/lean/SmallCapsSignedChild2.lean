-- New for M-c7e (C7 stage 2, final assembly item C, DESIGN layers 4–5; OPEN row 14 restated): the signed child in
-- the fallback form is accepted by the stage-2 layered verifier. Copy of `SmallCapsSignedChild`'s
-- `LayerChildOk`/`layeredChild_acc`/`node6V_layered_of_child` with V1's stage-2 decision `F6RV vS2 Φ P17`
-- (= `F6RT (fun _ ↦ vS2) Φ P17`) on `accOfV vS2`, the run from `vs6_of_drive6S` at `its2S`, the raw size 165,408.
import SmallCapsSignedChild
import SmallCapsFallback2

/-!
# The signed child at stage 2

* **`layeredVSW packed dec`**: `runSF packed (F6RV vS2 Φ P17 vk) vk c` (`SmallCapsS2F.layeredVS2 Φ` is
  `layeredVSW verifyCompact2 Φ`).
* **`LayerChildOk2 dec vk c ws σ`**: `LayerChildOk` with `Φ : PhasesF` and the decision `F6RV vS2 Φ P17` on
  `accOfV vS2` (the fields of M-c7d's `ChildOk`).
* **`layeredChild_acc2`**: the child `layeredChild ws σ` (fallback form) is accepted by `layeredVSW packed dec`.
* **`node6V_layered_of_child2`**: `node6V_layered_of_child` at `layeredVSW packed dec`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T

/-- **The stage-2 layered verifier** with packed branch `packed`. -/
def layeredVSW (packed : PackedV) (dec : Digest → ByteArray → List V.NV → Bool) : SProg := fun vk c =>
  runSF packed (dec vk) vk c

structure LayerChildOk2 (dec : Digest → ByteArray → List V.NV → Bool) (vk c : Digest) (ws : List Word) (σ : Sig) : Prop where
  size : hashedLen6 signedPlan ≤ 8*ws.length
  link : LinkOk6 P6 c (semanticTrace ws)
  hdr : ChildHdr6 vk c (semanticTrace ws)
  pow : PowOK6 P6 (semanticTrace ws)
  dec : dec vk (reassemble6 P6 (semanticTrace ws))
    (accOfV Multiproof.SmallCaps2.vS2 (reassemble6 P6 (semanticTrace ws)) (semanticTrace ws)) = true
  auth : SigOk vk (traceDigest (physicalTrace ws)) σ = true

theorem fallback_isS2 {π : Proof} {tr : Trace} (hS : isS π = true) (size : π.size = rawBytes2) :
    isS (encodeFallback π tr) = true := by
  unfold isS at hS ⊢
  rw [data_getD] at hS ⊢
  rw [encodeFallback, bl_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by
      rw [← size_bl, size]
      decide), ← List.getD_eq_getElem?_getD]
  exact hS

/-- **V1's stage-2 run accepts the child's raw proof** (CA2's link at `its2S`, `vs6_of_drive6S`). -/
theorem layeredChild_run2 {dec : Digest → ByteArray → List V.NV → Bool} {vk c : Digest} {ws : List Word} {σ : Sig}
    (h : LayerChildOk2 dec vk c ws σ) :
    (V.VS6 Multiproof.SmallCaps2.vS2 (dec vk) vk c
      (reassemble6 P6 (semanticTrace ws))).runSeq (semanticTrace ws) = some true := by
  have hp : planOfS Lvm6.PQ2Params17.P17EV Lvm6.Plan2.its2S = P6 := planOfS_P2
  have hD : OProg.runSeq (semanticTrace ws) (drive6 (planOfS Lvm6.PQ2Params17.P17EV Lvm6.Plan2.its2S) c
      (reassemble6 (planOfS Lvm6.PQ2Params17.P17EV Lvm6.Plan2.its2S) (semanticTrace ws)) (fun _ => true)) = some true := by
    rw [hp]
    exact replay6 refsOK_P2 h.link _
  have hres := vs6_of_drive6S Lvm6.PQ2Params17.P17EV Lvm6.Plan2.its2S simOKS_P2 hD fun _ => by
    rw [hp]
    exact ⟨hdrOk_of_childHdr6 vk c (semanticTrace ws) h.link h.hdr, h.pow, h.dec⟩
  rw [hp] at hres
  exact hres

/-- **The child is accepted** by the stage-2 layered verifier (OPEN row 14, restated at stage 2). -/
theorem layeredChild_acc2 (packed : PackedV) {dec : Digest → ByteArray → List V.NV → Bool} {vk c : Digest} {ws : List Word} {σ : Sig}
    (h : LayerChildOk2 dec vk c ws σ) :
    accV (layeredVSW packed dec) vk c (layeredChild ws σ) = true := by
  let tr := semanticTrace ws
  let π := reassemble6 P6 tr
  have hS := isS_of_childHdr6 vk c tr h.link h.hdr
  have run := layeredChild_run2 h
  have size : π.size = rawBytes2 := canonicalProofSize h.link
  have traceLen : tr.length = 3481 := semanticSize ws
  have ready := runSF_answer_seq packed _ vk c π tr size traceLen run
  have order : physicalOrder tr = physicalTrace ws := by
    rw [show tr = semanticTrace ws from rfl, ← canonicalOrder_semantic,
      physical_canonical (physicalTrace ws) (physicalSize ws)]
  rw [order] at ready
  have pBound : (encodeFallback π tr).size < 2^64 := by
    rw [(encodeFallback_shape2 size traceLen).1]
    decide
  have tBound : (physicalTrace ws).length ≤ qVlvm := by
    rw [physicalSize]
    decide
  have kind := fallback_isS2 (tr := tr) hS size
  simp only [accV, accWith, Bool.and_eq_true, SigOkF_eq, traceDigestF_eq]
  refine ⟨⟨⟨⟨decide_eq_true pBound, decide_eq_true tBound⟩, decide_eq_true (cappedPhysical h.size)⟩, h.auth⟩, ?_⟩
  apply decide_eq_true
  change (Vwith (layeredVSW packed dec) vk c (encodeFallback π tr)).runSeq (physicalTrace ws) = some true
  rw [V_S (layeredVSW packed dec) vk c (encodeFallback π tr) kind]
  simpa only [layeredVSW] using ready

/-- **`node6V` at the stage-2 layered verifier** from the child's facts (`node6V_layered_of_child`'s copy). -/
theorem node6V_layered_of_child2 (packed : PackedV) (dec : Digest → ByteArray → List V.NV → Bool) (rest : Hdr → Stack → Prop)
    (trOf : Stack → Trace) (σOf σlOf : Stack → Sig)
    (h : ∀ x q, x.b = 1 → TreeOk q x.h → rest x q →
      (∃ ws, trOf q = physicalTrace ws ∧ LayerChildOk2 dec x.vk x.c' ws (σOf q)) ∧
        SigOk x.vk (traceDigest []) (σlOf q) = true) :
    Stmt.node6V (fun _ => layeredVSW packed dec) rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf := by
  intro vk c x q hwf hok hvk hg
  rcases hwf.b_le with hb | hb
  · exact node6_leaf (layeredVSW packed dec) vk rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf hwf hok hb hg
  obtain ⟨⟨ws, traceEq, hchild⟩, hsl⟩ := h x q hb hg.1 hg.2
  subst hvk
  have hc : c = stmtOf x := of_decide_eq_true hok
  have hb0 : x.b ≠ 0 := by rw [hb]; decide
  rw [witOf6, if_neg hb0]
  have hR : Rel (accV (layeredVSW packed dec) x.vk) (leafStmt x.h x.n.toNat) (.leaf (blocksOf q)) := by
    refine ⟨by simp [length_blocksOfAt, leafCap], ?_⟩
    rw [length_blocksOfAt, treeOk_sound hg.1, hwf.n_eq]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, stmtOf, if_neg hb0, leafStmtF_eq, nodeStmtF_eq]
  · change accV (layeredVSW packed dec) x.vk x.c' (childFromPhysical (trOf q) (σOf q)) = true
    rw [traceEq, childFromPhysical_eq]
    exact layeredChild_acc2 packed hchild
  · simp only [accV, accWith, Bool.and_eq_true, decide_eq_true_eq, SigOkF_eq, traceDigestF_eq]
    refine ⟨⟨⟨⟨?_, by simp⟩, by simp⟩, hsl⟩, ?_⟩
    · rw [WitnessSending.size_encode_leaf, length_blocksOfAt]
      norm_num
    · rw [V_encode _ hR]
      rfl

end Multiproof.SmallCaps

#print axioms Multiproof.SmallCaps.layeredChild_acc2
#print axioms Multiproof.SmallCaps.node6V_layered_of_child2
