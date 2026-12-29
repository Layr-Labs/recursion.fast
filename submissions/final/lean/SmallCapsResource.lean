import SmallCapsMachineFacts
import SmallCapsExtractChain
import Lvm6XIndOk18

-- SmallCapsResourceFrontSize.lean
section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList recoverSlot denseChain)
def descentBody:XIR:=descX6 (LvD FDep) finX
theorem descent_ok:DescOk6 descentBody:=descOk6 FDep
def recoveryCount (item:Nat × Nat):Nat :=
  (if item.1 % 8=0 then 12 else 26) + (if item.2=8 then 0 else 4)
theorem size_recoverSlot (j:Nat) (item:Nat × Nat) :
    sizeIR (recoverSlot j item)+1=recoveryCount item:=by
  unfold recoverSlot ShortFrontAligned.recoverWord ShortFrontAligned.joinedWord recoveryCount
  dsimp only
  by_cases h:item.2=8 <;> by_cases z:item.1 % 8=0 <;>
    simp [h,z,ShortFrontAligned.alignPair,ShortFrontAligned.maskWord,readAt,sizeIR,blkSteps]
theorem size_recover (xs:List ((Nat × Nat) × Nat)) :
    sizeIR (recoverList xs)=(xs.map (fun x => recoveryCount x.1)).sum+1:=by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h:=size_recoverSlot x.2 x.1
    change sizeIR (recoverSlot x.2 x.1) + sizeIR (recoverList xs) + 1 =
      recoveryCount x.1 + (xs.map (fun x => recoveryCount x.1)).sum + 1
    omega
theorem sum_recovery_le (xs:List ((Nat × Nat) × Nat)) (n:Nat)
    (h : ∀ x∈xs,recoveryCount x.1≤n) :
    (xs.map fun x => recoveryCount x.1).sum≤n*xs.length:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have b:=h x (List.mem_cons_self ..)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega
theorem sum_packed_recovery:(frontSlots.zipIdx.map fun x => recoveryCount x.1).sum≤268200:=by
  have h:=sum_recovery_le frontSlots.zipIdx 30 (fun x _ => by
    unfold recoveryCount
    split_ifs <;> decide)
  rw [List.length_zipIdx,frontSlots_length] at h
  exact h.trans (by decide)
theorem sum_fallback_recovery:(fallbackSlots.map fun x => recoveryCount x.1).sum≤107300:=by
  have h:=sum_recovery_le fallbackSlots 12 (fun x hx => by
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    simp [recoveryCount])
  rw [show fallbackSlots.length=8937 by simp [fallbackSlots]] at h
  exact h.trans (by decide)
theorem size_layeredFront (pos:Nat) (caps:Nat→Nat) (slots:List ((Nat × Nat) × Nat)) :
    sizeIR (layeredFront pos (recoverList slots) caps)≤(slots.map fun x => recoveryCount x.1).sum+63500:=by
  have hchain:=ShortFrontAligned.size_denseChain_le pos (nCh6 P17) chainTable
  rw [chainTable_length] at hchain
  have hmax:=chainOK6_P17.nCh
  have bound:nCh6 P17≤1120:=by rw [nCh6,msgs6,sched6_P17_eq]; decide +kernel
  have index:sizeIR (idxIR4 bX6 pos)=294:=by
    rw [show sizeIR (idxIR4 bX6 pos)=sizeIR (idxIR4 bX6 pL6) from rfl]
    exact sizeIR_idxIR6
  simp only [layeredFront,layeredReads,sizeIR_seq,sizeIR_read6IR,readSize6,size_recover,index]
  have reset:sizeIR resetDense=5:=rfl
  rw [reset]
  omega
end Multiproof.SmallCaps
end

-- SmallCapsResourceSegSize.lean
section
set_option autoImplicit false
set_option maxRecDepth 25000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)
theorem kfix_size_emitLeft_gen25 (r:XIR) (cb tb:Nat) (ps ts:Seg) (hr:sizeIR r≤71239)
    (hs:segSize ps + segSize ts≤25000) :
    sizeIR (.seq r (.seq (emitSegment cb ps) (.seq (emitSegment tb ts) (outCpIR sB6 597))))≤120000:=by
  simp only [emitSegment,sizeIR_seq,sizeIR_segIR,sizeIR_outCpIR]
  have eq (b:Nat):sizeIR (leftPre b)=5:=rfl
  simp only [eq]
  omega
theorem size_emitLeft:sizeIR emitLeftChild≤120000 :=
  kfix_size_emitLeft_gen25 reorderChild canonicalBase tB6 proofSegment traceSegment reorderChild_size
    (by decide +kernel)
end Multiproof.SmallCaps
end

-- SmallCapsResourceOutputSize.lean
section
set_option autoImplicit false
set_option maxRecDepth 25000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)
theorem size_layeredOut:sizeIR layeredOut≤145000:=by
  have h:=size_emitLeft
  simp only [layeredOut,layeredNodeOut,sizeIR_seq]
  change sizeIR (readAt rB6 6) +
    (sizeIR (emit6IR (toWord 1)) + (sizeIR (tcp6IR 12 4) + (sizeIR (leafStmtIR 8 7) +
      (sizeIR emitLeftChild + sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6) + 1) + 1) + 1) + 1 +
      sizeIR (leafOutIR nD treeColB6 treeStride6) + 1) + 1≤145000
  have h₀:sizeIR (readAt rB6 6)=3:=rfl
  have h₁:sizeIR (emit6IR (toWord 1))≤5:=by decide
  have h₂:sizeIR (tcp6IR 12 4)≤100:=by decide
  have h₃:sizeIR (leafStmtIR 8 7)≤12000:=by rw [sizeIR_leafStmtIR]; decide
  have h₄:sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6)≤1000:=by decide
  have h₅:sizeIR (leafOutIR nD treeColB6 treeStride6)≤1000:=by decide
  omega
theorem sizeIR_ite (r:Nat) (p q:XIR):sizeIR (.ite r p q)=sizeIR p+sizeIR q+1:=rfl
theorem sizeIR_check:sizeIR checkFallbackSize=5:=rfl
attribute [local irreducible] sizeIR descentBody compactFront fallbackFront layeredOut
end Multiproof.SmallCaps
end

-- SmallCapsResource.lean
section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)
theorem noLoop_cost : ∀ (P:XIR),NoLoopT P → ∀ t,cost P t=cost P 0
  | .blk _,_,_ => rfl
  | .load ..,_,_ => rfl
  | .store ..,_,_ => rfl
  | .input ..,_,_ => rfl
  | .out _,_,_ => rfl
  | .seq p q,h,t => by simp only [cost,noLoop_cost p h.1 t,noLoop_cost q h.2 t]
  | .ite _ p q,h,t => by simp only [cost,noLoop_cost p h.1 t,noLoop_cost q h.2 t]
  | .loopK _ _ _ p,h,t => by simp only [cost,noLoop_cost p h t]
  | .loopT ..,h,_ => h.elim
theorem noLoop_outs : ∀ (P:XIR),NoLoopT P → ∀ t,outs P t=outs P 0
  | .blk _,_,_ => rfl
  | .load ..,_,_ => rfl
  | .store ..,_,_ => rfl
  | .input ..,_,_ => rfl
  | .out _,_,_ => rfl
  | .seq p q,h,t => by simp only [outs,noLoop_outs p h.1 t,noLoop_outs q h.2 t]
  | .ite _ p q,h,t => by simp only [outs,noLoop_outs p h.1 t,noLoop_outs q h.2 t]
  | .loopK _ _ _ p,h,t => by simp only [outs,noLoop_outs p h t]
  | .loopT ..,h,_ => h.elim
theorem noOut_outs : ∀ (P:XIR) (t:Nat),hasOut P=false→ outs P t=0
  | .blk _,_,_ => rfl
  | .load ..,_,_ => rfl
  | .store ..,_,_ => rfl
  | .input ..,_,_ => rfl
  | .out _,_,h => by contradiction
  | .seq p q,t,h => by
    have e:hasOut p=false∧hasOut q=false:=Bool.or_eq_false_iff.mp h
    rw [outs,noOut_outs p t e.1,noOut_outs q t e.2]
  | .ite _ p q,t,h => by
    have e:hasOut p=false∧hasOut q=false:=Bool.or_eq_false_iff.mp h
    simp only [outs,noOut_outs p t e.1,noOut_outs q t e.2,max_self]
  | .loopK _ _ _ p,t,h => by simp only [outs,noOut_outs p t h,Nat.mul_zero]
  | .loopT _ _ _ p,t,h => by simp only [outs,noOut_outs p t h,Nat.mul_zero]
theorem noOut_copySpans (xs:List CopySpan):hasOut (copySpans xs)=false:=by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih
theorem cost_copySpans (xs:List CopySpan) (t:Nat) :
    cost (copySpans xs) t≤17*xs.length+13*(xs.map fun c => c.len).sum+1:=by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change cost (copySpan x) t + cost (copySpans xs) t + 1≤_
    by_cases h:x.len < 2^64
    · rw [copySpan,cost_scpIR _ _ _ _ t h]
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
    · have h':(toWord x.len).toNat≤x.len:=Nat.mod_le _ _
      have e:cost (copySpan x) t=16+13*(toWord x.len).toNat:=by
        simp only [copySpan,scpIR,scpLoop,scpBody,cost,blkSteps,List.length_cons,List.length_nil]
        norm_num
        ring
      rw [e]
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
theorem copySpans_words:(childCopies.map fun c => c.len).sum=51352:=by
  have lengthSum (cs:List CopySpan) (a b:Nat) (h:contiguous a cs b=true) :
      a+(cs.map fun c => c.len).sum=b:=by
    induction cs generalizing a with
    | nil => simpa [contiguous] using h
    | cons c cs ih =>
      simp only [contiguous,Bool.and_eq_true] at h
      rw [List.map_cons,List.sum_cons,← Nat.add_assoc]
      exact ih _ h.2
  exact Nat.add_left_cancel (lengthSum _ _ _ copySpans_contiguous)
theorem cost_emitLeft_le (t:Nat):cost emitLeftChild t≤12000000:=by
  have cp:=cost_copySpans childCopies t
  rw [copySpans_count,copySpans_words] at cp
  have a:=cost_segIR_okX apC t proofSegment 0 signed_segments.1
  have b:=cost_segIR_okX apC t traceSegment 0 signed_segments.2.1
  have total:segCost proofSegment+segCost traceSegment≤10000000:=by decide +kernel
  have pre (base:Nat):cost (leftPre base) t=5:=rfl
  simp only [emitLeftChild,emitSegment,cost,pre,a,b,cost_outCpIR sB6 597 t (by decide)]
  change _≤12000000
  change cost reorderChild t≤17 * 2298 + 13 * 51352 + 1 at cp
  omega
theorem outs_emitLeft_le (t:Nat):outs emitLeftChild t≤102114:=by
  have a:=outs_segIR apC proofSegment 0 t
  have b:=outs_segIR apC traceSegment 0 t
  have c:=signed_segments.2.2.2.2.2.2
  have z:outs reorderChild t=0:=noOut_outs _ _ (noOut_copySpans _)
  simp only [emitLeftChild,emitSegment,leftPre,outs,z,outs_outCpIR sB6 597 t (by decide)]
  omega
end Multiproof.SmallCaps
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)
theorem front_cost_le (pos:Nat) (slots:List ((Nat × Nat) × Nat)) (cap:Nat→Nat) (t:Nat)
    (hlen:slots.length≤8937) :
    cost (layeredFront pos (recoverList slots) cap) t≤450000000000+2700*t:=by
  have c:=ShortFrontAligned.cost_denseChain_le pos (nCh6 P17) chainTable t
  rw [chainTable_length] at c
  have hn:=chainOK6_P17.nCh
  have r:cost (layeredReads pos cap) t=149437939756:=by
    simp only [layeredReads,cost,cost_read6IR]
    norm_num [readCost6]
  have recCost:cost (recoverList slots) t≤41*slots.length+1 :=
    ShortFrontAligned.prefix_fold_cost slots t
  have reset:cost resetDense t=5:=rfl
  simp only [layeredFront,cost,reset,r,cost_idxIR4]
  have chainN:nCh6 P17 < 2048:=hn
  omega
theorem front_outs_zero (pos:Nat) (slots:List ((Nat × Nat) × Nat)) (cap:Nat→Nat) (t:Nat) :
    outs (layeredFront pos (recoverList slots) cap) t=0:=by
  have z:=noOut_outs _ t (recover_noOut slots)
  simp only [layeredFront,layeredReads,outs,z,outs_idxIR4,outs_read6IR,resetDense,
    ShortFrontAligned.outs_denseChain,Nat.zero_add]
theorem kfix_add_five (X:Nat) (h:X≤24999995):3 + (X + 1) + 1≤25000000:=by omega
theorem layered_out_bounds (t:Nat) :
    cost layeredOut t≤25000000∧outs layeredOut t≤630000:=by
  have ca:=cost_emitLeft_le t
  have oa:=outs_emitLeft_le t
  have ee:cost (emit6IR (toWord 1)) t=3:=rfl
  have et:cost (tcp6IR 12 4) t≤100:=by
    rw [noLoop_cost _ (by simp [tcp6IR,tcp6Body,NoLoopT]) t]
    decide
  have ea:cost (leafStmtIR 8 7) t≤1000000:=by
    rw [noLoop_cost _ (noLoopT_leafStmtIR ..) t]
    decide
  have er:cost (rightOutIR nD treeColB6 treeStride6 sLB6) t≤6000000:=by
    rw [noLoop_cost _ (noLoopT_rightOutIR ..) t]
    decide
  have el:cost (leafOutIR nD treeColB6 treeStride6) t≤6000000:=by
    rw [noLoop_cost _ (noLoopT_leafOutIR ..) t]
    decide
  have or':outs (rightOutIR nD treeColB6 treeStride6 sLB6) t≤524900:=by
    rw [noLoop_outs _ (noLoopT_rightOutIR ..) t]
    decide
  have ol:outs (leafOutIR nD treeColB6 treeStride6) t≤524290:=by
    rw [noLoop_outs _ (noLoopT_leafOutIR ..) t]
    decide
  have oe:outs (emit6IR (toWord 1)) t=1:=rfl
  have ot:outs (tcp6IR 12 4) t=4:=by
    rw [noLoop_outs _ (by simp [tcp6IR,tcp6Body,NoLoopT]) t]
    decide
  have oh:outs (leafStmtIR 8 7) t=4:=by
    rw [noLoop_outs _ (noLoopT_leafStmtIR ..) t]
    decide
  constructor
  · simp only [layeredOut,layeredNodeOut,cost,readAt,blkSteps,List.length_cons,List.length_nil,ee]
    change 3 + (max
      (3 + (cost (tcp6IR 12 4) t + (cost (leafStmtIR 8 7) t +
        (cost emitLeftChild t + cost (rightOutIR nD treeColB6 treeStride6 sLB6) t + 1) + 1) + 1) + 1)
      (cost (leafOutIR nD treeColB6 treeStride6) t) + 1) + 1≤25000000
    have m:max
      (3 + (cost (tcp6IR 12 4) t + (cost (leafStmtIR 8 7) t +
        (cost emitLeftChild t + cost (rightOutIR nD treeColB6 treeStride6 sLB6) t + 1) + 1) + 1) + 1)
      (cost (leafOutIR nD treeColB6 treeStride6) t)≤24999995:=max_le (by omega) (by omega)
    exact kfix_add_five _ m
  · simp only [layeredOut,layeredNodeOut,outs,readAt,oe,ot,oh,Nat.zero_add]
    exact max_le (by omega) (ol.trans (by decide))
end Multiproof.SmallCaps
end
