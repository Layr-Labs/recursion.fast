-- New for every H(0) (Δ6 step 4b): S8′ `Stmt.layeredChild_accH` (← `layeredChild_acc`, `SmallCapsSignedChild`): the
-- fallback path of `runSmallCapsFastL` over a layout, the H(0) child's sizes and orders; and S9′ from it.
import Lvm6QDriveVH
import Lvm6NodeChildH
import Lvm6NodeFinalH
import SmallCapsMapH

/-!
# The H(0) child is accepted (S8′), and S9′

* **The fallback over a layout** (`encodeFallback_shapeL`, `fallback_answer_tapeL`, `fallback_accepts_seqL`,
  `runSmallCapsFastL_answer_seq`): the leader's `SmallCapsAnswerEncoding`/`SmallCapsV` facts at any `Layout` whose
  fallback size is its raw size and `32` bytes an answer and differs from its packed size.
* **The H(0) child** (`SmallCapsRawSize`, `SmallCapsTraceOrder`, `SmallCapsSignedChild` at H(0)): the traces'
  `3,294` entries, the reassembled proof's `171,048` bytes (`canonicalProofSizeH`), the two orders inverse
  (`physical_canonicalH`), the physical trace's queries within `queryCap` (`cappedPhysicalH`), the fallback's kind.
* **`layeredChild_accH_proof : Stmt.layeredChild_accH`** and **`Lvm6.Node.Asm.node6VH_final : Stmt.node6VH_final`**
  (`node6VH_final_of` of `Lvm6NodeFinalH` at it).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T Lvm6.V Multiproof.Plan

/-! ## The fallback over a layout -/

/-- A digest read at `off` is the proof's 32 bytes there (`SmallCapsAnswerEncoding`'s private `digest_extract`). -/
theorem digest_extractL (π : Proof) {off : Nat} (fit : off + 32 ≤ π.size) :
    digestBytes (digestAt π off) = π.extract off (off + 32) := by
  apply ByteArray.ext
  apply Array.ext
  · simp [ByteArray.data_extract, Array.size_extract, Nat.min_eq_left fit, digestBytes, digestAt]
  · intro i h₁ h₂
    have hi : i < 32 := by
      simpa [digestBytes, digestAt] using h₁
    simp only [digestBytes, digestAt, Vector.toArray_ofFn, Array.getElem_ofFn, ByteArray.data_extract,
      Array.getElem_extract]
    have hp : off + i < π.size := by omega
    rcases π with ⟨data⟩
    exact getElem!_pos data _ hp

/-- The fallback encoding at a layout `y` (`encodeFallback_shape`): `y.fallbackBytes` bytes, the raw proof first. -/
theorem encodeFallback_shapeL (y : Layout) {raw : Proof} {trace : Trace} (hs : raw.size = y.rawBytes)
    (ht : trace.length = y.qS) (hf : y.fallbackBytes = y.rawBytes + 32 * y.qS) :
    (encodeFallback raw trace).size = y.fallbackBytes ∧ (encodeFallback raw trace).extract 0 y.rawBytes = raw := by
  unfold encodeFallback
  constructor
  · rw [ByteArray.size_append, concat_digest_size, List.length_map, hs, ht, hf]
  · exact ByteArray.extract_append_eq_left hs.symm

/-- The answer tape of a fallback encoding at `y` is the trace's answers (`fallback_answer_tape`). -/
theorem fallback_answer_tapeL (y : Layout) {raw : Proof} {trace : Trace} (hs : raw.size = y.rawBytes)
    (ht : trace.length = y.qS) (hf : y.fallbackBytes = y.rawBytes + 32 * y.qS) :
    fallbackAnswerTapeL y (encodeFallback raw trace) = trace.map Prod.snd := by
  apply List.ext_getElem
  · simp [fallbackAnswerTapeL, ht]
  · intro i hi₁ hi₂
    have hi : i < trace.length := by simpa using hi₂
    simp only [fallbackAnswerTapeL, List.getElem_map, List.getElem_range]
    have size := (encodeFallback_shapeL y hs ht hf).1
    have fit : y.rawBytes + 32 * i + 32 ≤ (encodeFallback raw trace).size := by
      rw [size, hf]
      omega
    have bytes := digest_extractL (encodeFallback raw trace) fit
    have piece : (encodeFallback raw trace).extract (y.rawBytes + 32 * i) (y.rawBytes + 32 * i + 32) =
        digestBytes ((getElem trace i hi).2) := by
      unfold encodeFallback
      rw [← hs, Nat.add_assoc, ByteArray.extract_append_size_add]
      have mapFit : i < (trace.map Prod.snd).length := by simpa using hi
      have indexEq : (trace.map Prod.snd)[i]'mapFit = (getElem trace i hi).2 :=
        List.getElem_map Prod.snd
      exact (concat_digest_at (trace.map Prod.snd) mapFit).trans (congrArg digestBytes indexEq)
    rw [piece] at bytes
    have e := congrArg ByteArray.data bytes
    exact Vector.toArray_inj.mp e

/-- `fallbackVerifierL y` accepts the fallback encoding of a raw proof `VS6` accepts, on the trace in `y`'s physical
order (`fallback_accepts_seq`). -/
theorem fallback_accepts_seqL (y : Layout) (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (raw : Proof) (trace : Trace) (hs : raw.size = y.rawBytes) (ht : trace.length = y.qS)
    (hf : y.fallbackBytes = y.rawBytes + 32 * y.qS)
    (accepted : (VS6 shape decision vk c raw).runSeq trace = some true) :
    (fallbackVerifierL y shape decision vk c (encodeFallback raw trace)).runSeq
      (physicalOrderL y trace) = some true := by
  obtain ⟨size, rawPrefix⟩ := encodeFallback_shapeL y hs ht hf
  rw [fallbackVerifierL, if_pos size, rawPrefix, fallback_answer_tapeL y hs ht hf]
  dsimp only
  rw [predict_of_seq _ accepted]
  exact compareAnswers_seq _

/-- `runSmallCapsFastL y` takes the fallback path on a fallback encoding and accepts it (`runSmallCaps_answer_seq`),
for a layout whose fallback size is not its packed size. -/
theorem runSmallCapsFastL_answer_seq (y : Layout) (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (raw : Proof) (trace : Trace) (hs : raw.size = y.rawBytes) (ht : trace.length = y.qS)
    (hf : y.fallbackBytes = y.rawBytes + 32 * y.qS) (hp : ¬ isCompactSizeH y y.fallbackBytes)
    (accepted : (VS6 shape f vk c raw).runSeq trace = some true) :
    (runSmallCapsFastL y shape f vk c (encodeFallback raw trace)).runSeq (physicalOrderL y trace) = some true := by
  rw [runSmallCapsFastL, if_neg (by rw [(encodeFallback_shapeL y hs ht hf).1]; exact hp)]
  exact fallback_accepts_seqL y shape f vk c raw trace hs ht hf accepted

/-- A fallback encoding keeps a nonempty raw proof's kind (`fallback_isS`). -/
theorem fallback_isS_of {π : Proof} {tr : Trace} (hS : isS π = true) (hpos : 0 < π.size) :
    isS (encodeFallback π tr) = true := by
  unfold isS at hS ⊢
  rw [data_getD] at hS ⊢
  rw [encodeFallback, bl_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [← size_bl]; exact hpos), ← List.getD_eq_getElem?_getD]
  exact hS

/-! ## The H(0) child's sizes and orders -/

/-- The H(0) physical trace has `3,294` entries. -/
theorem physicalSizeH (ws : List Word) : (physicalTraceH ws).length = 2602 := by
  rw [physicalTraceH, decode6_length, signedCountH]

/-- The H(0) semantic trace has `3,294` entries. -/
theorem semanticSizeH (ws : List Word) : (semanticTraceH ws).length = 2602 := by
  rw [semanticTraceH, toCanonical_length, rawCountH]

/-- `toSignedH` and `toRawItemL layoutH` are inverse on the H(0) plan's indices (kernel-checked). -/
theorem ordersCheckedH : ((List.range 2602).all fun i =>
    decide (toSignedH i < 2602 ∧ toRawItemL layoutH i < 2602 ∧
      toSignedH (toRawItemL layoutH i) = i ∧ toRawItemL layoutH (toSignedH i) = i)) = true := by
  decide +kernel

/-- `ordersCheckedH` at one index. -/
theorem orders_atH {i : Nat} (h : i < 2602) :
    toSignedH i < 2602 ∧ toRawItemL layoutH i < 2602 ∧
      toSignedH (toRawItemL layoutH i) = i ∧ toRawItemL layoutH (toSignedH i) = i :=
  of_decide_eq_true (List.all_eq_true.mp ordersCheckedH _ (List.mem_range.mpr h))

/-- Entry `i` of the H(0) physical order. -/
theorem physicalOrderLH_at (tr : Trace) {i : Nat} (hi : i < 2602) :
    (physicalOrderL layoutH tr).getD i default = tr.getD (toRawItemL layoutH i) default :=
  toCanonical_at _ _ _ hi

/-- Entry `i` of the H(0) canonical order. -/
theorem canonicalOrderH_at (tr : Trace) {i : Nat} (hi : i < 2602) :
    (canonicalOrderH tr).getD i default = tr.getD (toSignedH i) default := by
  rw [canonicalOrderH, rawCountH]
  exact toCanonical_at _ _ _ hi

/-- **The H(0) physical order undoes the canonical order** (`physical_canonical` at H(0)). -/
theorem physical_canonicalH (tr : Trace) (len : tr.length = 2602) :
    physicalOrderL layoutH (canonicalOrderH tr) = tr := by
  apply List.ext_getElem
  · rw [len]
    exact toCanonical_length _ _ _
  · intro i hi ht
    have hi' : i < 2602 := by rwa [len] at ht
    have idx := (orders_atH hi').2.1
    rw [← List.getD_eq_getElem _ default hi, ← List.getD_eq_getElem _ default ht,
      physicalOrderLH_at _ hi', canonicalOrderH_at _ idx, (orders_atH hi').2.2.1]

/-- The H(0) canonical order of the physical trace is the semantic trace (`canonicalOrder_semantic`). -/
theorem canonicalOrderH_semantic (ws : List Word) : canonicalOrderH (physicalTraceH ws) = semanticTraceH ws := rfl

/-- The H(0) plan's entries contribute `171,048` proof bytes (`contributionTotal` at H(0)). -/
theorem contributionTotalH : (planP17H.map contributionSize).sum = 113640 := by decide +kernel

/-- Every node entry of the H(0) plan is `64` bytes (`nodeWidth_check` at H(0)). -/
theorem nodeWidth_checkH : planP17H.all (fun e => match e.k with
    | .node .. => e.len == 64
    | _ => true) = true := by decide +kernel

/-- **The proof reassembled from a trace linked to the H(0) plan has `171,048` bytes** (`canonicalProofSize`). -/
theorem canonicalProofSizeH {tr : Trace} {c : Digest} (h : LinkOk6 P6H c tr) :
    (reassemble6 P6H tr).size = 113640 := by
  rw [show P6H = planP17H from planOfH_P17H_eq] at h ⊢
  rw [reassemble6, size_mk, bodyTo, List.length_flatMap, ← contributionTotalH]
  apply congrArg List.sum
  have entries : (List.range planP17H.length).map (fun i => planP17H.getD i default) = planP17H := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₂]
  conv_rhs => rw [← entries, List.map_map]
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  have good := h.2 i (by rwa [h.1])
  have mem : planP17H.getD i default ∈ planP17H := by
    rw [List.getD_eq_getElem _ _ bound]
    exact List.getElem_mem bound
  have checked := List.all_eq_true.mp nodeWidth_checkH _ mem
  apply contribution_bytes tr i _ good.1
  intro pd sh ht lvl cap node
  simpa only [node, beq_iff_eq] using checked

/-- Every entry of the H(0) signed plan fits `queryCap` (`signedQueryCap` at H(0)). -/
theorem signedQueryCapH : signedPlanH.all (fun e => decide (e.len ≤ queryCap)) = true := by
  decide +kernel

/-- **Every query of the H(0) physical trace fits `queryCap`** (`cappedPhysical`). -/
theorem cappedPhysicalH {ws : List Word} (size : hashedLen6 signedPlanH ≤ 8 * ws.length) :
    ∀ e ∈ physicalTraceH ws, e.1.size ≤ queryCap := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hp : i < signedPlanH.length := by rwa [physicalSizeH, ← signedCountH] at hi
  have query : Replay.qOf (physicalTraceH ws) i = (getElem (physicalTraceH ws) i hi).1 := by
    rw [Replay.qOf, List.getD_eq_getElem _ dflt hi]
  have qSize := qOf_size6 signedPlanH ws hp (hB6 size hp)
  change (Replay.qOf (physicalTraceH ws) i).size = _ at qSize
  have mem : (signedPlanH.getD i default) ∈ signedPlanH := by
    rw [List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  have qcap := of_decide_eq_true (List.all_eq_true.mp signedQueryCapH _ mem)
  exact (congrArg ByteArray.size query).symm ▸ qSize.le.trans qcap

/-! ## S8′ -/

/-- **S8′, the H(0) child is accepted** (`layeredChild_acc` at H(0)): CA's driver replays the linked semantic trace
on the reassembled proof, so V1's H(0) `VS6` accepts it (`vs6_of_drive6H`); the fallback encoding then passes
`runSmallCapsFastL layoutH` on the physical trace, and `accV`'s size, count, cap and signature checks hold. -/
theorem layeredChild_accH_proof : Stmt.layeredChild_accH := by
  intro typed ring whir vk c ws σ h
  let tr := semanticTraceH ws
  let π := reassemble6 P6H tr
  have hS := isS_of_childHdr6H vk c tr h.link h.hdr
  have hH := hdrOk_of_childHdr6H vk c tr h.link h.hdr
  obtain ⟨hW, hsok, hl, hcap⟩ := simH_P17H
  have run : (V.VS6 (toVH P17H) (F6H typed ring whir P17H vk) vk c π).runSeq tr = some true :=
    vs6_of_drive6H P17H hW hsok hl hcap (F' := fun _ => true)
      (replay6 planOfH_P17H.2.1 h.link _) fun _ => ⟨hH, h.pow, h.dec⟩
  have size : π.size = layoutH.rawBytes := canonicalProofSizeH h.link
  have traceLen : tr.length = layoutH.qS := semanticSizeH ws
  have hf : layoutH.fallbackBytes = layoutH.rawBytes + 32 * layoutH.qS := rfl
  have ready := runSmallCapsFastL_answer_seq layoutH (toVH P17H) (F6H typed ring whir P17H vk) vk c π tr size
    traceLen hf (by decide) run
  have order : physicalOrderL layoutH tr = physicalTraceH ws := by
    rw [show tr = semanticTraceH ws from rfl, ← canonicalOrderH_semantic,
      physical_canonicalH (physicalTraceH ws) (physicalSizeH ws)]
  rw [order] at ready
  have pBound : (encodeFallback π tr).size < 2 ^ 64 := by
    rw [(encodeFallback_shapeL layoutH size traceLen hf).1]
    decide
  have tBound : (physicalTraceH ws).length ≤ qVlvm := by
    rw [physicalSizeH]
    decide
  have kind := fallback_isS_of (tr := tr) hS (by rw [size]; decide)
  simp only [accV, accWith, Bool.and_eq_true, SigOkF_eq, traceDigestF_eq]
  refine ⟨⟨⟨⟨decide_eq_true pBound, decide_eq_true tBound⟩, decide_eq_true (cappedPhysicalH h.size)⟩, h.auth⟩, ?_⟩
  apply decide_eq_true
  change (Vwith (layeredVSH typed ring whir) vk c (encodeFallback π tr)).runSeq (physicalTraceH ws) = some true
  rw [V_S (layeredVSH typed ring whir) vk c (encodeFallback π tr) kind]
  simpa only [layeredVSH] using ready

end Multiproof.SmallCaps

namespace Lvm6.Node.Asm

/-- **S9′ at the deployed H(0) base** (`node6V_final` at H(0)): `node6VH_final_of` at S8′. -/
theorem node6VH_final : Stmt.node6VH_final := node6VH_final_of Multiproof.SmallCaps.layeredChild_accH_proof

end Lvm6.Node.Asm
