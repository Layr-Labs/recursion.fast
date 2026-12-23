import SmallCapsV
import SmallCapsRawSize

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T

def layeredVS (Φ : Phases) : SProg := fun vk c =>
  runSmallCaps (toV P17) (F6 Φ P17 vk) vk c

/-- Pure answer-tape fallback verifier for `P17` (accepts `answerFallbackBytes = 281,976` proofs). -/
def fallbackVS (Φ : Phases) : SProg := fun vk c =>
  fallbackVerifier (toV P17) (F6 Φ P17 vk) vk c

structure LayerChildOk (Φ : Phases) (vk c : Digest) (ws : List Word) (σ : Sig) : Prop where
  size : hashedLen6 signedPlan ≤ 8*ws.length
  link : LinkOk6 P6 c (semanticTrace ws)
  hdr : ChildHdr6 vk c (semanticTrace ws)
  pow : PowOK6 P6 (semanticTrace ws)
  dec : F6 Φ P17 vk (reassemble6 P6 (semanticTrace ws))
    (accOf P17 (reassemble6 P6 (semanticTrace ws)) (semanticTrace ws)) = true
  auth : SigOk vk (traceDigest (physicalTrace ws)) σ = true

noncomputable def layeredChild (ws : List Word) (σ : Sig) : Signed :=
  ⟨encodeFallback (reassemble6 P6 (semanticTrace ws)) (semanticTrace ws), physicalTrace ws, σ⟩

theorem signedQueryCap :
    signedPlan.all (fun e => decide (e.len ≤ queryCap)) = true := by
  decide +kernel

theorem physicalSize (ws : List Word) : (physicalTrace ws).length = 3340 := by
  rw [physicalTrace, decode6_length, signedCount]

theorem semanticSize (ws : List Word) : (semanticTrace ws).length = 3340 := by
  rw [semanticTrace, Multiproof.Plan.toCanonical_length, rawCount]

theorem cappedPhysical {ws : List Word} (size : hashedLen6 signedPlan ≤ 8*ws.length) :
    ∀ e ∈ physicalTrace ws, e.1.size ≤ queryCap := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hp : i < signedPlan.length := by rwa [physicalSize, ← signedCount] at hi
  have query : qOf (physicalTrace ws) i = (getElem (physicalTrace ws) i hi).1 := by
    rw [qOf, List.getD_eq_getElem _ dflt hi]
  have qSize := qOf_size6 signedPlan ws hp (hB6 size hp)
  change (qOf (physicalTrace ws) i).size = _ at qSize
  have mem : (signedPlan.getD i default) ∈ signedPlan := by
    rw [List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  have qcap := of_decide_eq_true (List.all_eq_true.mp signedQueryCap _ mem)
  exact (congrArg ByteArray.size query).symm ▸ qSize.le.trans qcap

theorem fallback_isS {π : Proof} {tr : Trace} (hS : isS π = true) (size : π.size = rawBytes) :
    isS (encodeFallback π tr) = true := by
  unfold isS at hS ⊢
  rw [data_getD] at hS ⊢
  rw [encodeFallback, bl_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by
      rw [← size_bl, size]
      decide), ← List.getD_eq_getElem?_getD]
  exact hS

theorem layeredChild_acc {Φ : Phases} {vk c : Digest} {ws : List Word} {σ : Sig}
    (h : LayerChildOk Φ vk c ws σ) :
    accV (layeredVS Φ) vk c (layeredChild ws σ) = true := by
  let tr := semanticTrace ws
  let π := reassemble6 P6 tr
  have hS := isS_of_childHdr6 vk c tr h.link h.hdr
  have hH := hdrOk_of_childHdr6 vk c tr h.link h.hdr
  have run : (V.VS6 (toV P17) (F6 Φ P17 vk) vk c π).runSeq tr = some true :=
    vs6_of_drive6 P17 simOK_P17 (F' := fun _ => true)
      (replay6 planOf_P17.2.1 h.link _) fun _ => ⟨hH, h.pow, h.dec⟩
  have size : π.size = rawBytes := canonicalProofSize h.link
  have traceLen : tr.length = 3340 := semanticSize ws
  have ready := runSmallCaps_answer_seq (toV P17) (F6 Φ P17 vk) vk c π tr size traceLen run
  have order : physicalOrder tr = physicalTrace ws := by
    rw [show tr = semanticTrace ws from rfl, ← canonicalOrder_semantic,
      physical_canonical (physicalTrace ws) (physicalSize ws)]
  rw [order] at ready
  have pBound : (encodeFallback π tr).size < 2^64 := by
    rw [(encodeFallback_shape size traceLen).1]
    decide
  have tBound : (physicalTrace ws).length ≤ qVlvm := by
    rw [physicalSize]
    decide
  have kind := fallback_isS (tr := tr) hS size
  simp only [accV, accWith, Bool.and_eq_true, SigOkF_eq, traceDigestF_eq]
  refine ⟨⟨⟨⟨decide_eq_true pBound, decide_eq_true tBound⟩, decide_eq_true (cappedPhysical h.size)⟩, h.auth⟩, ?_⟩
  apply decide_eq_true
  change (Vwith (layeredVS Φ) vk c (encodeFallback π tr)).runSeq (physicalTrace ws) = some true
  rw [V_S (layeredVS Φ) vk c (encodeFallback π tr) kind]
  simpa only [layeredVS] using ready

def childFromPhysical (tr : Trace) (σ : Sig) : Signed :=
  let canonical := canonicalOrder tr
  ⟨encodeFallback (reassemble6 P6 canonical) canonical, tr, σ⟩

theorem childFromPhysical_eq (ws : List Word) (σ : Sig) :
    childFromPhysical (physicalTrace ws) σ = layeredChild ws σ := by
  unfold childFromPhysical layeredChild
  rw [canonicalOrder_semantic]

theorem node6V_layered_of_child (Φ : Phases) (rest : Hdr → Stack → Prop) (trOf : Stack → Trace)
    (σOf σlOf : Stack → Sig)
    (h : ∀ x q, x.b = 1 → TreeOk q x.h → rest x q →
      (∃ ws, trOf q = physicalTrace ws ∧ LayerChildOk Φ x.vk x.c' ws (σOf q)) ∧
        SigOk x.vk (traceDigest []) (σlOf q) = true) :
    Stmt.node6V (fun _ => layeredVS Φ) rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf := by
  intro vk c x q hwf hok hvk hg
  rcases hwf.b_le with hb | hb
  · exact node6_leaf (layeredVS Φ) vk rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf hwf hok hb hg
  obtain ⟨⟨ws, traceEq, hchild⟩, hsl⟩ := h x q hb hg.1 hg.2
  subst hvk
  have hc : c = stmtOf x := of_decide_eq_true hok
  have hb0 : x.b ≠ 0 := by rw [hb]; decide
  rw [witOf6, if_neg hb0]
  have hR : Rel (accV (layeredVS Φ) x.vk) (leafStmt x.h x.n.toNat) (.leaf (blocksOf q)) := by
    refine ⟨by simp [length_blocksOfAt, leafCap], ?_⟩
    rw [length_blocksOfAt, treeOk_sound hg.1, hwf.n_eq]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, stmtOf, if_neg hb0, leafStmtF_eq, nodeStmtF_eq]
  · change accV (layeredVS Φ) x.vk x.c' (childFromPhysical (trOf q) (σOf q)) = true
    rw [traceEq, childFromPhysical_eq]
    exact layeredChild_acc hchild
  · simp only [accV, accWith, Bool.and_eq_true, decide_eq_true_eq, SigOkF_eq, traceDigestF_eq]
    refine ⟨⟨⟨⟨?_, by simp⟩, by simp⟩, hsl⟩, ?_⟩
    · rw [WitnessSending.size_encode_leaf, length_blocksOfAt]
      norm_num
    · rw [V_encode _ hR]
      rfl

theorem fallbackChild_acc {Φ : Phases} {vk c : Digest} {ws : List Word} {σ : Sig}
    (h : LayerChildOk Φ vk c ws σ) :
    accV (fallbackVS Φ) vk c (layeredChild ws σ) = true := by
  let tr := semanticTrace ws
  let π := reassemble6 P6 tr
  have hS := isS_of_childHdr6 vk c tr h.link h.hdr
  have hH := hdrOk_of_childHdr6 vk c tr h.link h.hdr
  have run : (V.VS6 (toV P17) (F6 Φ P17 vk) vk c π).runSeq tr = some true :=
    vs6_of_drive6 P17 simOK_P17 (F' := fun _ => true)
      (replay6 planOf_P17.2.1 h.link _) fun _ => ⟨hH, h.pow, h.dec⟩
  have size : π.size = rawBytes := canonicalProofSize h.link
  have traceLen : tr.length = 3340 := semanticSize ws
  have ready := fallback_accepts_seq (toV P17) (F6 Φ P17 vk) vk c π tr size traceLen run
  have order : physicalOrder tr = physicalTrace ws := by
    rw [show tr = semanticTrace ws from rfl, ← canonicalOrder_semantic,
      physical_canonical (physicalTrace ws) (physicalSize ws)]
  rw [order] at ready
  have pBound : (encodeFallback π tr).size < 2^64 := by
    rw [(encodeFallback_shape size traceLen).1]
    decide
  have tBound : (physicalTrace ws).length ≤ qVlvm := by
    rw [physicalSize]
    decide
  have kind := fallback_isS (tr := tr) hS size
  simp only [accV, accWith, Bool.and_eq_true, SigOkF_eq, traceDigestF_eq]
  refine ⟨⟨⟨⟨decide_eq_true pBound, decide_eq_true tBound⟩, decide_eq_true (cappedPhysical h.size)⟩, h.auth⟩, ?_⟩
  apply decide_eq_true
  change (Vwith (fallbackVS Φ) vk c (encodeFallback π tr)).runSeq (physicalTrace ws) = some true
  rw [V_S (fallbackVS Φ) vk c (encodeFallback π tr) kind]
  simpa only [fallbackVS] using ready

theorem node6V_fallback_of_child (Φ : Phases) (rest : Hdr → Stack → Prop) (trOf : Stack → Trace)
    (σOf σlOf : Stack → Sig)
    (h : ∀ x q, x.b = 1 → TreeOk q x.h → rest x q →
      (∃ ws, trOf q = physicalTrace ws ∧ LayerChildOk Φ x.vk x.c' ws (σOf q)) ∧
        SigOk x.vk (traceDigest []) (σlOf q) = true) :
    Stmt.node6V (fun _ => fallbackVS Φ) rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf := by
  intro vk c x q hwf hok hvk hg
  rcases hwf.b_le with hb | hb
  · exact node6_leaf (fallbackVS Φ) vk rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf hwf hok hb hg
  obtain ⟨⟨ws, traceEq, hchild⟩, hsl⟩ := h x q hb hg.1 hg.2
  subst hvk
  have hc : c = stmtOf x := of_decide_eq_true hok
  have hb0 : x.b ≠ 0 := by rw [hb]; decide
  rw [witOf6, if_neg hb0]
  have hR : Rel (accV (fallbackVS Φ) x.vk) (leafStmt x.h x.n.toNat) (.leaf (blocksOf q)) := by
    refine ⟨by simp [length_blocksOfAt, leafCap], ?_⟩
    rw [length_blocksOfAt, treeOk_sound hg.1, hwf.n_eq]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, stmtOf, if_neg hb0, leafStmtF_eq, nodeStmtF_eq]
  · change accV (fallbackVS Φ) x.vk x.c' (childFromPhysical (trOf q) (σOf q)) = true
    rw [traceEq, childFromPhysical_eq]
    exact fallbackChild_acc hchild
  · simp only [accV, accWith, Bool.and_eq_true, decide_eq_true_eq, SigOkF_eq, traceDigestF_eq]
    refine ⟨⟨⟨⟨?_, by simp⟩, by simp⟩, hsl⟩, ?_⟩
    · rw [WitnessSending.size_encode_leaf, length_blocksOfAt]
      norm_num
    · rw [V_encode _ hR]
      rfl

end Multiproof.SmallCaps
