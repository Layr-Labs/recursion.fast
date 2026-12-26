import SmallCapsAnswerEncoding
import SmallCapsTransportLog
import Lvm6FormatP17
import Lvm6NodeChild
import SmallCapsTraceOrder

section
-- SmallCapsV
section
-- SmallCapsCosts
set_option autoImplicit false
set_option maxRecDepth 40000

namespace Multiproof.SmallCaps

open RecursionFast Lvm6 Lvm6.V
open RecursionFast.Multiproof

def queryCosts : Prims Nat where
  skip := 0
  seq := (· + ·)
  rd := fun _ => 0
  draw := fun _ _ => 1
  cap := fun _ _ => 0
  reset := 0
  opn := fun _ => 2816

def within (step : Step) (extra : Nat) : Prop :=
  ∀ H b k, (∀ s : Driver, ((k s).queries H).length ≤ b) →
    ∀ s : Driver, ((step s k).queries H).length ≤ extra + b

theorem walk_within (packed : Proof) (levs : List Lev) (actions : List Lvm6.V.Item) :
    within ((primitives packed levs).walk levs actions) (queryCosts.walk levs actions) := by
  let P := primitives packed levs
  refine Schedule.walk P queryCosts levs within ?_ ?_ ?_ ?_ ?_ ?_ ?_ actions
  · intro H b k hk s
    simpa only [P, primitives, queryCosts, Nat.zero_add] using hk s
  · intro f g a c hf hg H b k hk s
    have ht := hf H (c + b) _ (hg H b k hk) s
    simpa only [P, primitives, queryCosts, Nat.add_assoc] using ht
  · intro width H b k hk s
    simp only [P, primitives, queryCosts, Nat.zero_add]
    split
    · simp [OProg.queries]
    · exact hk _
  · intro chk upd H b k hk s
    simp only [P, primitives, queryCosts]
    split
    · simp only [OProg.queries, List.length_cons]
      split
      · let d := H (Lvm.digestBytes s.cursor.st ++ s.cursor.buf)
        let next : NS := {s.cursor with
          st := d
          buf := ByteArray.empty
          ps := upd s.cursor.ps (Lvm.answerBits d)
          acc := .draw d :: s.cursor.acc}
        have hn := hk {s with cursor := next}
        simpa only [Nat.add_comm 1 b] using Nat.add_le_add_right hn 1
      · simp [OProg.queries]
    · simp [OProg.queries]
  · intro ht wd H b k hk s
    simp only [P, primitives, queryCosts, Nat.zero_add]
    split
    · simp [OProg.queries]
    · exact hk _
  · intro H b k hk s
    simpa only [P, primitives, queryCosts, Nat.zero_add] using hk {s with cursor := {s.cursor with ps := []}}
  · intro i H b k hk s
    simp only [P, primitives, queryCosts]
    split
    · rename_i co ht wd frame hc hf
      split
      · simp [OProg.queries]
      · rename_i okay
        rw [OProg.queries_bind, List.length_append]
        have once := openCompressed_queries_le H (ht - capOfL levs ht wd)
          0 (rowTailOf packed s.cursor.acc i).bytes
          (8 * min (occL levs ht wd) wd) (rowTailOf packed s.cursor.acc i).fill s.cursor.ps s.read
        have bounded : s.cursor.ps.length * (ht - capOfL levs ht wd + 1) ≤ 2816 := by
          have h₁ : s.cursor.ps.length ≤ 128 := by omega
          have h₂ : ht - capOfL levs ht wd + 1 ≤ 22 := by omega
          exact Nat.mul_le_mul h₁ h₂
        apply Nat.add_le_add (once.trans bounded)
        split
        · simp [OProg.queries]
        · split
          · split
            · simp [OProg.queries]
            · exact hk _
          · simp [OProg.queries]
    · simp [OProg.queries]

theorem compactFinish_cost (front : Proof) (f : ByteArray → List NV → Bool)
    (H : ByteArray → Digest) (s : Driver) :
    ((finish front f s).queries H).length ≤ 0 := by
  unfold finish
  split
  · rfl
  · rfl

theorem compactVerifier_cost (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (π : Proof) (H : ByteArray → Digest) :
    ((verifyCompact shape f vk c π).queries H).length ≤ queryCosts.walk shape.levs shape.sched+2 := by
  unfold verifyCompact
  split
  · simp [OProg.queries]
  · rename_i front _
    unfold verifyWith
    split
    · dsimp only
      split
      · simp only [OProg.queries, List.length_cons]
        exact Nat.add_le_add_right (by
          simpa only [Nat.add_zero] using walk_within front shape.levs shape.sched H 0
            (finish front f) (compactFinish_cost front f H) _) 2
      · simp [OProg.queries]
    · simp [OProg.queries]

theorem shape_limit : queryCosts.walk (toV P17).levs (toV P17).sched+2 ≤ 16384 := by
  decide +kernel

end Multiproof.SmallCaps

end

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6 Lvm6.V Lvm6.Node

/-- Compact proofs carry their openings. The answer-tape format authenticates
a canonical verifier run in the signed query order. -/
def runSmallCaps (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) : OProg Bool :=
  if proof.size = packedBytes then
    (verifyCompact shape f vk c proof).bind fun result => .ret result.isSome
  else fallbackVerifier shape f vk c proof

/-- Weave-free fast entry point, extensionally equal to `runSmallCaps` for value-extensional decisions. -/
def runSmallCapsFast (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) : OProg Bool :=
  if proof.size = packedBytes then
    verifyCompactFast shape f vk c proof
  else fallbackVerifier shape f vk c proof

theorem runSmallCapsFast_eq (shape : VShape) (hhdr : hdrLen shape ≤ 61944)
    (f : ByteArray → List NV → Bool) (hExt : ValExt (hdrLen shape) f)
    (vk c : Digest) (proof : Proof) :
    runSmallCapsFast shape f vk c proof = runSmallCaps shape f vk c proof := by
  unfold runSmallCapsFast runSmallCaps
  split
  · exact (verifyCompactFast_eq shape hhdr f hExt vk c proof).symm
  · rfl

theorem runSmallCaps_cost (f : ByteArray → List NV → Bool)
    (vk c : Digest) (proof : Proof) (H : ByteArray → Digest) :
    ((runSmallCaps (toV P17) f vk c proof).queries H).length ≤ 16384 := by
  unfold runSmallCaps
  split
  · rw [OProg.queries_bind, List.length_append]
    simp only [OProg.queries, List.length_nil, Nat.add_zero]
    exact (compactVerifier_cost _ _ _ _ _ _).trans shape_limit
  · exact (fallback_cost _ _ _ _ _ _).trans (by decide)

theorem runSmallCaps_log (shape : VShape) (f : ByteArray → List NV → Bool)
    (hwidth : hdrLen shape ≤ 61944) (vk c : Digest) (proof : Proof) (L : Log)
    (pass : (runSmallCaps shape f vk c proof).runLog L = some true) :
    ∃ raw, (VS6 shape f vk c raw).runLog L = some true ∧
      (proof.size = packedBytes →
        ∃ front openings, expandFront proof = some front ∧ Restored front raw openings) ∧
      (proof.size ≠ packedBytes → proof.size = answerFallbackBytes ∧ raw = proof.extract 0 rawBytes) := by
  unfold runSmallCaps at pass
  split at pass
  · rename_i size
    rw [RecursionFast.Multiproof.runLog_bind, Option.bind_eq_some_iff] at pass
    obtain ⟨result, success, ok⟩ := pass
    cases result with
    | none => simp [OProg.runLog] at ok
    | some decoded =>
      obtain ⟨raw, openings⟩ := decoded
      refine ⟨raw, verifyCompact_replays _ _ hwidth _ _ _ _ _ _ success, ?_, fun h => False.elim (h size)⟩
      intro _
      unfold verifyCompact at success
      split at success
      · simp [OProg.runLog] at success
      · rename_i front expanded
        refine ⟨front, openings, expanded, ?_⟩
        exact verifyWith_restored success
  · rename_i size
    have answerSize : proof.size = answerFallbackBytes := by
      by_contra! no
      simp [fallbackVerifier, no, OProg.runLog] at pass
    exact ⟨proof.extract 0 rawBytes, fallback_replays _ _ _ _ _ _ pass,
      fun h => False.elim (size h), fun _ => ⟨answerSize, rfl⟩⟩

theorem runSmallCaps_answer_seq (shape : VShape) (f : ByteArray → List NV → Bool)
    (vk c : Digest) (raw : Proof) (trace : Trace)
    (hs : raw.size = rawBytes) (ht : trace.length = 3340)
    (accepted : (VS6 shape f vk c raw).runSeq trace = some true) :
    (runSmallCaps shape f vk c (encodeFallback raw trace)).runSeq
      (physicalOrder trace) = some true := by
  rw [runSmallCaps, if_neg (by rw [(encodeFallback_shape hs ht).1]; decide)]
  exact fallback_accepts_seq _ _ _ _ _ _ hs ht accepted

end Multiproof.SmallCaps

end

section
-- SmallCapsRawSize
set_option autoImplicit false
set_option maxRecDepth 15000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node

def contributionSize (entry : PE6) : Nat :=
  match entry.k with
  | .q0 => 0
  | .seed => entry.len-64
  | .fs _ _ => entry.len-32
  | .leaf => entry.len
  | .node .. => 32

theorem nodeWidth_check : planP17.all (fun e => match e.k with
    | .node .. => e.len == 64
    | _ => true) = true := by decide +kernel

theorem contributionTotal : (planP17.map contributionSize).sum = 175096 := by decide +kernel

theorem contribution_bytes (tr : Trace) (i : Nat) (e : PE6)
    (size : (qOf tr i).size = e.len)
    (node : ∀ pd sh hh lvl cap, e.k = .node pd sh hh lvl cap → e.len = 64) :
    (contrib6 tr i e).length = contributionSize e := by
  have length : (bl (qOf tr i)).length = e.len := by simpa only [size_bl] using size
  rcases e with ⟨kind,len⟩
  cases kind with
  | q0 => rfl
  | seed => simpa only [contrib6, contributionSize, List.length_drop, length]
  | fs _ _ => simpa only [contrib6, contributionSize, List.length_drop, length]
  | leaf => exact length
  | node pd sh hh lvl cap =>
    have he : len = 64 := node pd sh hh lvl cap rfl
    simp only [contrib6, contributionSize]
    split <;> simp [List.length_drop, List.length_take, length, he]

theorem canonicalProofSize {tr : Trace} {c : Digest} (h : LinkOk6 P6 c tr) :
    (reassemble6 P6 tr).size = 175096 := by
  change LinkOk6 (planOf P17) c tr at h
  change (reassemble6 (planOf P17) tr).size = 175096
  rw [planOf_P17_eq] at h ⊢
  rw [reassemble6, size_mk, bodyTo, List.length_flatMap, ← contributionTotal]
  apply congrArg List.sum
  have entries : (List.range planP17.length).map (fun i => planP17.getD i default) = planP17 := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₂]
  conv_rhs => rw [← entries, List.map_map]
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  have good := h.2 i (by rwa [h.1])
  have mem : planP17.getD i default ∈ planP17 := by
    rw [List.getD_eq_getElem _ _ bound]
    exact List.getElem_mem bound
  have checked := List.all_eq_true.mp nodeWidth_check _ mem
  apply contribution_bytes tr i _ good.1
  intro pd sh ht lvl cap node
  simpa only [node, beq_iff_eq] using checked

end Multiproof.SmallCaps

end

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
