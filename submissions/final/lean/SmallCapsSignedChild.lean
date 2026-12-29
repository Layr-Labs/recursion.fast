import SmallCapsTraceOrder
import Lvm6NodeChild
import SmallCapsFallback
import SmallCapsCosts

-- SmallCapsRawSize.lean
section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node
def contributionSize (entry:PE6):Nat :=
  match entry.k with
  | .q0 => 0
  | .seed => entry.len-64
  | .fs _ _ => entry.len-32
  | .leaf => entry.len
  | .node .. => 32
theorem nodeWidth_check:planP17.all (fun e => match e.k with
    | .node .. => e.len == 64
    | _ => true)=true:=by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp he
  have h:=streamOk6_entry rawStream hi
  rw [List.getD_eq_getElem _ _ hi] at h
  cases hk:planP17[i].k <;> simp only [entryOk6,hk,Bool.and_eq_true] at h ⊢
  exact h.1.1.1.1.1.1
theorem contributionTotal:(planP17.map contributionSize).sum=175096:=by decide +kernel
theorem contribution_bytes (tr:Trace) (i:Nat) (e:PE6)
    (size:(qOf tr i).size=e.len)
    (node : ∀ pd sh hh lvl cap,e.k = .node pd sh hh lvl cap→e.len=64) :
    (contrib6 tr i e).length=contributionSize e:=by
  have length:(bl (qOf tr i)).length=e.len:=by simpa only [size_bl] using size
  rcases e with ⟨kind,len⟩
  cases kind with
  | q0 => rfl
  | seed => simpa only [contrib6,contributionSize,List.length_drop,length]
  | fs _ _ => simpa only [contrib6,contributionSize,List.length_drop,length]
  | leaf => exact length
  | node pd sh hh lvl cap =>
    have he:len=64:=node pd sh hh lvl cap rfl
    simp only [contrib6,contributionSize]
    split <;> simp [List.length_drop,List.length_take,length,he]
theorem canonicalProofSize {tr:Trace} {c:Digest} (h:LinkOk6 P6 c tr) :
    (reassemble6 P6 tr).size=175096:=by
  change LinkOk6 (planOf P17) c tr at h
  change (reassemble6 (planOf P17) tr).size=175096
  rw [planOf_P17_eq] at h ⊢
  rw [reassemble6,size_mk,bodyTo,List.length_flatMap,← contributionTotal]
  apply congrArg List.sum
  have entries:(List.range planP17.length).map (fun i => planP17.getD i default)=planP17:=by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ h₂]
  conv_rhs => rw [← entries,List.map_map]
  apply List.map_congr_left
  intro i hi
  have bound:=List.mem_range.mp hi
  have good:=h.2 i (by rwa [h.1])
  have mem:planP17.getD i default∈planP17:=by
    rw [List.getD_eq_getElem _ _ bound]
    exact List.getElem_mem bound
  have checked:=List.all_eq_true.mp nodeWidth_check _ mem
  apply contribution_bytes tr i _ good.1
  intro pd sh ht lvl cap node
  simpa only [node,beq_iff_eq] using checked
end Multiproof.SmallCaps
end

-- SmallCapsAnswerEncoding.lean
section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm6.V
private theorem digest_extract (π:Proof) {off:Nat} (fit:off+32≤π.size) :
    digestBytes (digestAt π off)=π.extract off (off+32):=by
  apply ByteArray.ext
  apply Array.ext
  · simp [ByteArray.data_extract,Array.size_extract,Nat.min_eq_left fit,digestBytes,digestAt]
  · intro i h₁ h₂
    have hi:i < 32:=by
      simpa [digestBytes,digestAt] using h₁
    simp only [digestBytes,digestAt,Vector.toArray_ofFn,Array.getElem_ofFn,ByteArray.data_extract,
      Array.getElem_extract]
    have hp:off+i < π.size:=by omega
    rcases π with ⟨data⟩
    exact getElem!_pos data _ hp
def encodeFallback (raw:Proof) (trace:Trace):Proof :=
  raw ++ concat ((trace.map Prod.snd).map digestBytes)
theorem digestBytes_size (d:Digest):(digestBytes d).size=32:=by
  simp [digestBytes,ByteArray.size]
theorem concat_digest_size (answers:List Digest) :
    (concat (answers.map digestBytes)).size=32*answers.length:=by
  induction answers with
  | nil => rfl
  | cons a rest ih =>
    change (digestBytes a ++ concat (rest.map digestBytes)).size=_
    rw [ByteArray.size_append,digestBytes_size,ih,List.length_cons,Nat.mul_succ]
    omega
theorem encodeFallback_shape {raw:Proof} {trace:Trace} (hs:raw.size=rawBytes)
    (ht:trace.length=3340) :
    (encodeFallback raw trace).size=answerFallbackBytes ∧
    (encodeFallback raw trace).extract 0 rawBytes=raw:=by
  unfold encodeFallback
  change (raw ++ concat ((trace.map Prod.snd).map digestBytes)).size=answerFallbackBytes ∧
    (raw ++ concat ((trace.map Prod.snd).map digestBytes)).extract 0 rawBytes=raw
  constructor
  · rw [ByteArray.size_append,concat_digest_size,List.length_map,hs,ht]
    decide
  · exact ByteArray.extract_append_eq_left hs.symm
theorem concat_digest_at (answers:List Digest) {i:Nat} (hi:i < answers.length) :
    (concat (answers.map digestBytes)).extract (32*i) (32*i+32)=digestBytes answers[i]:=by
  have hit:i < (answers.map digestBytes).length:=by simpa using hi
  have size:(answers.map digestBytes)[i].size=32:=by
    rw [List.getElem_map,digestBytes_size]
  have eq:=concat_extract (answers.map digestBytes) (index:=i) (off:=0) (len:=32)
    hit (by rw [size])
  have prefixSize (xs:List Digest):((xs.map digestBytes).map ByteArray.size).sum=32 * xs.length:=by
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,digestBytes_size,Nat.mul_succ,ih]
      omega
  have startOffset:(((answers.map digestBytes).take i).map ByteArray.size).sum=32*i:=by
    rw [← List.map_take,prefixSize,List.length_take,Nat.min_eq_left hi.le]
  dsimp only at eq
  have full:(answers.map digestBytes)[i].extract 0 32=(answers.map digestBytes)[i]:=by
    rw [← size,ByteArray.extract_zero_size]
  rw [startOffset,Nat.add_zero,full,List.getElem_map] at eq
  simpa only [List.getElem_map,digestBytes_size] using eq
theorem fallback_answer_tape {raw:Proof} {trace:Trace} (hs:raw.size=rawBytes)
    (ht:trace.length=3340) :
    fallbackAnswerTape (encodeFallback raw trace)=trace.map Prod.snd:=by
  apply List.ext_getElem
  · simp [fallbackAnswerTape,ht]
  · intro i hi₁ hi₂
    have hi:i < trace.length:=by simpa using hi₂
    simp only [fallbackAnswerTape,List.getElem_map,List.getElem_range]
    have size:=(encodeFallback_shape hs ht).1
    have fit:rawBytes + 32*i + 32≤(encodeFallback raw trace).size:=by
      rw [size]
      unfold rawBytes answerFallbackBytes
      omega
    have bytes:=digest_extract (encodeFallback raw trace) fit
    have piece:(encodeFallback raw trace).extract (rawBytes + 32*i) (rawBytes + 32*i + 32) =
        digestBytes ((getElem trace i hi).2):=by
      unfold encodeFallback
      rw [← hs,Nat.add_assoc,ByteArray.extract_append_size_add]
      have mapFit:i < (trace.map Prod.snd).length:=by simpa using hi
      have indexEq:(trace.map Prod.snd)[i]'mapFit=(getElem trace i hi).2 :=
        List.getElem_map Prod.snd
      exact (concat_digest_at (trace.map Prod.snd) mapFit).trans (congrArg digestBytes indexEq)
    rw [piece] at bytes
    have e:=congrArg ByteArray.data bytes
    exact Vector.toArray_inj.mp e
theorem fallback_accepts_seq (shape:VShape) (decision:ByteArray→List NV→Bool)
    (vk c:Digest) (raw:Proof) (trace:Trace)
    (hs:raw.size=rawBytes) (ht:trace.length=3340)
    (accepted:(VS6 shape decision vk c raw).runSeq trace=some true) :
    (fallbackVerifier shape decision vk c (encodeFallback raw trace)).runSeq
      (physicalOrder trace)=some true:=by
  obtain ⟨size,rawPrefix⟩:=encodeFallback_shape hs ht
  rw [fallbackVerifier,if_pos size,rawPrefix,fallback_answer_tape hs ht]
  dsimp only
  rw [predict_of_seq _ accepted]
  exact compareAnswers_seq _
end Multiproof.SmallCaps
end

-- SmallCapsV.lean
section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm6 Lvm6.V Lvm6.Node
def runSmallCaps (shape:VShape) (f:ByteArray→List NV→Bool)
    (vk c:Digest) (proof:Proof):OProg Bool :=
  if proof.size=packedBytes then
    (verifyCompact shape f vk c proof).bind fun result => .ret result.isSome
  else fallbackVerifier shape f vk c proof
def runSmallCapsFast (shape:VShape) (f:ByteArray→List NV→Bool)
    (vk c:Digest) (proof:Proof):OProg Bool :=
  if proof.size=packedBytes then
    verifyCompactFast shape f vk c proof
  else fallbackVerifier shape f vk c proof
theorem runSmallCapsFast_eq (shape:VShape) (hhdr:hdrLen shape≤61944)
    (f:ByteArray→List NV→Bool) (hExt:ValExt (hdrLen shape) f)
    (vk c:Digest) (proof:Proof) :
    runSmallCapsFast shape f vk c proof=runSmallCaps shape f vk c proof:=by
  unfold runSmallCapsFast runSmallCaps
  split
  · exact (verifyCompactFast_eq shape hhdr f hExt vk c proof).symm
  · rfl
theorem runSmallCaps_cost (f:ByteArray→List NV→Bool)
    (vk c:Digest) (proof:Proof) (H:ByteArray→Digest) :
    ((runSmallCaps (toV P17) f vk c proof).queries H).length≤16384:=by
  unfold runSmallCaps
  split
  · rw [OProg.queries_bind,List.length_append]
    simp only [OProg.queries,List.length_nil,Nat.add_zero]
    exact (compactVerifier_cost _ _ _ _ _ _).trans shape_limit
  · exact (fallback_cost _ _ _ _ _ _).trans (by decide)
theorem runSmallCaps_log (shape:VShape) (f:ByteArray→List NV→Bool)
    (hwidth:hdrLen shape≤61944) (vk c:Digest) (proof:Proof) (L:Log)
    (pass:(runSmallCaps shape f vk c proof).runLog L=some true) :
    ∃ raw,(VS6 shape f vk c raw).runLog L=some true ∧
      (proof.size=packedBytes →
        ∃ front openings,expandFront proof=some front∧Restored front raw openings) ∧
      (proof.size≠packedBytes→proof.size=answerFallbackBytes∧raw=proof.extract 0 rawBytes):=by
  unfold runSmallCaps at pass
  split at pass
  · rename_i size
    rw [RecursionFast.Multiproof.runLog_bind,Option.bind_eq_some_iff] at pass
    obtain ⟨result,success,ok⟩:=pass
    cases result with
    | none => simp [OProg.runLog] at ok
    | some decoded =>
      obtain ⟨raw,openings⟩:=decoded
      refine ⟨raw,verifyCompact_replays _ _ hwidth _ _ _ _ _ _ success,?_,fun h => False.elim (h size)⟩
      intro _
      unfold verifyCompact at success
      split at success
      · simp [OProg.runLog] at success
      · rename_i front expanded
        refine ⟨front,openings,expanded,?_⟩
        exact verifyWith_restored success
  · rename_i size
    have answerSize:proof.size=answerFallbackBytes:=by
      by_contra! no
      simp [fallbackVerifier,no,OProg.runLog] at pass
    exact ⟨proof.extract 0 rawBytes,fallback_replays _ _ _ _ _ _ pass,
      fun h => False.elim (size h),fun _ => ⟨answerSize,rfl⟩⟩
theorem runSmallCaps_answer_seq (shape:VShape) (f:ByteArray→List NV→Bool)
    (vk c:Digest) (raw:Proof) (trace:Trace)
    (hs:raw.size=rawBytes) (ht:trace.length=3340)
    (accepted:(VS6 shape f vk c raw).runSeq trace=some true) :
    (runSmallCaps shape f vk c (encodeFallback raw trace)).runSeq
      (physicalOrder trace)=some true:=by
  rw [runSmallCaps,if_neg (by rw [(encodeFallback_shape hs ht).1]; decide)]
  exact fallback_accepts_seq _ _ _ _ _ _ hs ht accepted
end Multiproof.SmallCaps
end

-- SmallCapsSignedChild.lean
section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T
def layeredVS (Φ:Phases):SProg:=fun vk c =>
  runSmallCaps (toV P17) (F6 Φ P17 vk) vk c
def fallbackVS (Φ:Phases):SProg:=fun vk c =>
  fallbackVerifier (toV P17) (F6 Φ P17 vk) vk c
structure LayerChildOk (Φ:Phases) (vk c:Digest) (ws:List Word) (σ:Sig):Prop where
  size:hashedLen6 signedPlan≤8*ws.length
  link:LinkOk6 P6 c (semanticTrace ws)
  hdr:ChildHdr6 vk c (semanticTrace ws)
  pow:PowOK6 P6 (semanticTrace ws)
  dec:F6 Φ P17 vk (reassemble6 P6 (semanticTrace ws))
    (accOf P17 (reassemble6 P6 (semanticTrace ws)) (semanticTrace ws))=true
  auth:SigOk vk (traceDigest (physicalTrace ws)) σ=true
noncomputable def layeredChild (ws:List Word) (σ:Sig):Signed :=
  ⟨encodeFallback (reassemble6 P6 (semanticTrace ws)) (semanticTrace ws),physicalTrace ws,σ⟩
theorem signedQueryCap :
    signedPlan.all (fun e => decide (e.len≤queryCap))=true:=by
  have cap:=Lvm6.Q.planOf_P17.2.2.2.2
  rw [planOf_P17_eq] at cap
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp he
  obtain ⟨-,hr,inv,-⟩:=orders_at (show i < 3340 by rwa [← signedCount])
  have hiRaw:toRawItem i < planP17.length:=by rwa [rawCount]
  have eq:=(signedSameEntry _ hiRaw).2
  rw [inv,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hiRaw] at eq
  rw [eq]
  exact List.all_eq_true.mp cap _ (List.getElem_mem hiRaw)
theorem physicalSize (ws:List Word):(physicalTrace ws).length=3340:=by
  rw [physicalTrace,decode6_length,signedCount]
theorem semanticSize (ws:List Word):(semanticTrace ws).length=3340:=by
  rw [semanticTrace,Multiproof.Plan.toCanonical_length,rawCount]
theorem cappedPhysical {ws:List Word} (size:hashedLen6 signedPlan≤8*ws.length) :
    ∀ e∈physicalTrace ws,e.1.size≤queryCap:=by
  intro e he
  obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem he
  have hp:i < signedPlan.length:=by rwa [physicalSize,← signedCount] at hi
  have query:qOf (physicalTrace ws) i=(getElem (physicalTrace ws) i hi).1:=by
    rw [qOf,List.getD_eq_getElem _ dflt hi]
  have qSize:=qOf_size6 signedPlan ws hp (hB6 size hp)
  change (qOf (physicalTrace ws) i).size=_ at qSize
  have mem:(signedPlan.getD i default)∈signedPlan:=by
    rw [List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  have qcap:=of_decide_eq_true (List.all_eq_true.mp signedQueryCap _ mem)
  exact (congrArg ByteArray.size query).symm ▸ qSize.le.trans qcap
theorem fallback_isS {π:Proof} {tr:Trace} (hS:isS π=true) (size:π.size=rawBytes) :
    isS (encodeFallback π tr)=true:=by
  unfold isS at hS ⊢
  rw [data_getD] at hS ⊢
  rw [encodeFallback,bl_append,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by
      rw [← size_bl,size]
      decide),← List.getD_eq_getElem?_getD]
  exact hS
theorem layeredChild_acc {Φ:Phases} {vk c:Digest} {ws:List Word} {σ:Sig}
    (h:LayerChildOk Φ vk c ws σ) :
    accV (layeredVS Φ) vk c (layeredChild ws σ)=true:=by
  let tr:=semanticTrace ws
  let π:=reassemble6 P6 tr
  have hS:=isS_of_childHdr6 vk c tr h.link h.hdr
  have hH:=hdrOk_of_childHdr6 vk c tr h.link h.hdr
  have run:(V.VS6 (toV P17) (F6 Φ P17 vk) vk c π).runSeq tr=some true :=
    vs6_of_drive6 P17 simOK_P17 (F':=fun _ => true)
      (replay6 planOf_P17.2.1 h.link _) fun _ => ⟨hH,h.pow,h.dec⟩
  have size:π.size=rawBytes:=canonicalProofSize h.link
  have traceLen:tr.length=3340:=semanticSize ws
  have ready:=runSmallCaps_answer_seq (toV P17) (F6 Φ P17 vk) vk c π tr size traceLen run
  have order:physicalOrder tr=physicalTrace ws:=by
    rw [show tr=semanticTrace ws from rfl,← canonicalOrder_semantic,
      physical_canonical (physicalTrace ws) (physicalSize ws)]
  rw [order] at ready
  have pBound:(encodeFallback π tr).size < 2^64:=by
    rw [(encodeFallback_shape size traceLen).1]
    decide
  have tBound:(physicalTrace ws).length≤qVlvm:=by
    rw [physicalSize]
    decide
  have kind:=fallback_isS (tr:=tr) hS size
  simp only [accV,accWith,Bool.and_eq_true,SigOkF_eq,traceDigestF_eq]
  refine ⟨⟨⟨⟨decide_eq_true pBound,decide_eq_true tBound⟩,decide_eq_true (cappedPhysical h.size)⟩,h.auth⟩,?_⟩
  apply decide_eq_true
  change (Vwith (layeredVS Φ) vk c (encodeFallback π tr)).runSeq (physicalTrace ws)=some true
  rw [V_S (layeredVS Φ) vk c (encodeFallback π tr) kind]
  simpa only [layeredVS] using ready
def childFromPhysical (tr:Trace) (σ:Sig):Signed :=
  let canonical:=canonicalOrder tr
  ⟨encodeFallback (reassemble6 P6 canonical) canonical,tr,σ⟩
theorem childFromPhysical_eq (ws:List Word) (σ:Sig) :
    childFromPhysical (physicalTrace ws) σ=layeredChild ws σ:=by
  unfold childFromPhysical layeredChild
  rw [canonicalOrder_semantic]
theorem node6V_layered_of_child (Φ:Phases) (rest:Hdr→Stack→Prop) (trOf:Stack→Trace)
    (σOf σlOf:Stack→Sig)
    (h : ∀ x q,x.b=1→TreeOk q x.h→ rest x q →
      (∃ ws,trOf q=physicalTrace ws∧LayerChildOk Φ x.vk x.c' ws (σOf q)) ∧
        SigOk x.vk (traceDigest []) (σlOf q)=true) :
    Stmt.node6V (fun _ => layeredVS Φ) rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf:=by
  intro vk c x q hwf hok hvk hg
  rcases hwf.b_le with hb | hb
  · exact node6_leaf (layeredVS Φ) vk rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf hwf hok hb hg
  obtain ⟨⟨ws,traceEq,hchild⟩,hsl⟩:=h x q hb hg.1 hg.2
  subst hvk
  have hc:c=stmtOf x:=of_decide_eq_true hok
  have hb0:x.b≠0:=by rw [hb]; decide
  rw [witOf6,if_neg hb0]
  have hR:Rel (accV (layeredVS Φ) x.vk) (leafStmt x.h x.n.toNat) (.leaf (blocksOf q)):=by
    refine ⟨by simp [length_blocksOfAt,leafCap],?_⟩
    rw [length_blocksOfAt,treeOk_sound hg.1,hwf.n_eq]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [hc,stmtOf,if_neg hb0,leafStmtF_eq,nodeStmtF_eq]
  · change accV (layeredVS Φ) x.vk x.c' (childFromPhysical (trOf q) (σOf q))=true
    rw [traceEq,childFromPhysical_eq]
    exact layeredChild_acc hchild
  · simp only [accV,accWith,Bool.and_eq_true,decide_eq_true_eq,SigOkF_eq,traceDigestF_eq]
    refine ⟨⟨⟨⟨?_,by simp⟩,by simp⟩,hsl⟩,?_⟩
    · rw [WitnessSending.size_encode_leaf,length_blocksOfAt]
      norm_num
    · rw [V_encode _ hR]
      rfl
theorem fallbackChild_acc {Φ:Phases} {vk c:Digest} {ws:List Word} {σ:Sig}
    (h:LayerChildOk Φ vk c ws σ) :
    accV (fallbackVS Φ) vk c (layeredChild ws σ)=true:=by
  let tr:=semanticTrace ws
  let π:=reassemble6 P6 tr
  have hS:=isS_of_childHdr6 vk c tr h.link h.hdr
  have hH:=hdrOk_of_childHdr6 vk c tr h.link h.hdr
  have run:(V.VS6 (toV P17) (F6 Φ P17 vk) vk c π).runSeq tr=some true :=
    vs6_of_drive6 P17 simOK_P17 (F':=fun _ => true)
      (replay6 planOf_P17.2.1 h.link _) fun _ => ⟨hH,h.pow,h.dec⟩
  have size:π.size=rawBytes:=canonicalProofSize h.link
  have traceLen:tr.length=3340:=semanticSize ws
  have ready:=fallback_accepts_seq (toV P17) (F6 Φ P17 vk) vk c π tr size traceLen run
  have order:physicalOrder tr=physicalTrace ws:=by
    rw [show tr=semanticTrace ws from rfl,← canonicalOrder_semantic,
      physical_canonical (physicalTrace ws) (physicalSize ws)]
  rw [order] at ready
  have pBound:(encodeFallback π tr).size < 2^64:=by
    rw [(encodeFallback_shape size traceLen).1]
    decide
  have tBound:(physicalTrace ws).length≤qVlvm:=by
    rw [physicalSize]
    decide
  have kind:=fallback_isS (tr:=tr) hS size
  simp only [accV,accWith,Bool.and_eq_true,SigOkF_eq,traceDigestF_eq]
  refine ⟨⟨⟨⟨decide_eq_true pBound,decide_eq_true tBound⟩,decide_eq_true (cappedPhysical h.size)⟩,h.auth⟩,?_⟩
  apply decide_eq_true
  change (Vwith (fallbackVS Φ) vk c (encodeFallback π tr)).runSeq (physicalTrace ws)=some true
  rw [V_S (fallbackVS Φ) vk c (encodeFallback π tr) kind]
  simpa only [fallbackVS] using ready
theorem node6V_fallback_of_child (Φ:Phases) (rest:Hdr→Stack→Prop) (trOf:Stack→Trace)
    (σOf σlOf:Stack→Sig)
    (h : ∀ x q,x.b=1→TreeOk q x.h→ rest x q →
      (∃ ws,trOf q=physicalTrace ws∧LayerChildOk Φ x.vk x.c' ws (σOf q)) ∧
        SigOk x.vk (traceDigest []) (σlOf q)=true) :
    Stmt.node6V (fun _ => fallbackVS Φ) rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf:=by
  intro vk c x q hwf hok hvk hg
  rcases hwf.b_le with hb | hb
  · exact node6_leaf (fallbackVS Φ) vk rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf hwf hok hb hg
  obtain ⟨⟨ws,traceEq,hchild⟩,hsl⟩:=h x q hb hg.1 hg.2
  subst hvk
  have hc:c=stmtOf x:=of_decide_eq_true hok
  have hb0:x.b≠0:=by rw [hb]; decide
  rw [witOf6,if_neg hb0]
  have hR:Rel (accV (fallbackVS Φ) x.vk) (leafStmt x.h x.n.toNat) (.leaf (blocksOf q)):=by
    refine ⟨by simp [length_blocksOfAt,leafCap],?_⟩
    rw [length_blocksOfAt,treeOk_sound hg.1,hwf.n_eq]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [hc,stmtOf,if_neg hb0,leafStmtF_eq,nodeStmtF_eq]
  · change accV (fallbackVS Φ) x.vk x.c' (childFromPhysical (trOf q) (σOf q))=true
    rw [traceEq,childFromPhysical_eq]
    exact fallbackChild_acc hchild
  · simp only [accV,accWith,Bool.and_eq_true,decide_eq_true_eq,SigOkF_eq,traceDigestF_eq]
    refine ⟨⟨⟨⟨?_,by simp⟩,by simp⟩,hsl⟩,?_⟩
    · rw [WitnessSending.size_encode_leaf,length_blocksOfAt]
      norm_num
    · rw [V_encode _ hR]
      rfl
end Multiproof.SmallCaps
end
