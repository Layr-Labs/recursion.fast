import SmallCapsReorder
import Lvm6XP18
set_option autoImplicit false
set_option maxRecDepth 15000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
def layerBlock (block:Nat × List (Nat × Nat)):Nat × List (Nat × Nat) :=
  match block with
  | (74,[(1,216),(15,64)]) => (1,[(74,216),(1110,64)])
  | (45,[(1,256),(14,64)]) => (1,[(45,256),(630,64)])
  | (29,[(1,256),(14,64)]) => (1,[(29,256),(406,64)])
  | block => block
def physicalBlocks:List (Nat × List (Nat × Nat)):=blocksD.map layerBlock
def rawChildProof:Seg:=pSegB leafLsD 856 blocksD
def answerPiece (atWord len:Nat):Seg := .cp (atWord+1+len/8) 4
def answerSegment:Seg :=
  .cat (.cp 2 4) (.cat (answerPiece 6 856) (blksF answerPiece (6+5+856/8) blocksD))
def proofSegment:Seg :=
  .cat (.wd (toWord (8*(segLen false rawChildProof + segLen false answerSegment))))
    (.cat rawChildProof answerSegment)
def traceSegment:Seg:=trSegB 856 physicalBlocks
def emitSegment (base:Nat) (segment:Seg):XIR :=
  .seq (leftPre base) (segIR apC 0 segment)
def emitLeftChild:XIR :=
  .seq reorderChild (.seq (emitSegment canonicalBase proofSegment)
    (.seq (emitSegment tB6 traceSegment) (outCpIR sB6 597)))
theorem signed_segments :
    okX proofSegment=true∧okX traceSegment=true ∧
    depthSeg proofSegment≤9∧depthSeg traceSegment≤9 ∧
    segLen false rawChildProof=21887 ∧
    segLen false answerSegment=13360 ∧
    segOuts proofSegment + segOuts traceSegment=86601:=by
  decide +kernel
theorem emitSegment_sem (I:Array Word) (s:St) (hM:Inv s.M)
    {sg:Seg} {base:ℕ} (hX:okX sg=true) (hD:depthSeg sg≤9)
    (htr:regs≤base) (htw:base < 2^40) :
    (semXIR I (emitSegment base sg) s).o.toList =
      s.o.toList ++ segOut (src s.M apC base) false 0 sg ∧
    (∀ x,regs≤x→ rd (semXIR I (emitSegment base sg) s).M x=rd s.M x) ∧
    Inv (semXIR I (emitSegment base sg) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs
  have wpre:WF (leftPre base):=by simp +decide [leftPre,WF,Prim.dst,oR,oBd,oKF]
  have r0:rd (semXIR I (leftPre base) s).M oR=toWord base∧rd (semXIR I (leftPre base) s).M (oBd 0)=toWord 0 ∧
      rd (semXIR I (leftPre base) s).M oKF=0∧(semXIR I (leftPre base) s).o=s.o ∧
      ∀ x,regs≤x→ rd (semXIR I (leftPre base) s).M x=rd s.M x:=by
    simp only [leftPre,semXIR,runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,?_,trivial,fun x hx => ?_⟩
    · simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,oR,oBd,oKF]; omega))
        only [rd_set_self,rd_set_ne]
    · simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,oR,oBd,oKF]; omega))
        only [rd_set_self,rd_set_ne]
    · simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,oR,oBd,oKF]; omega))
        only [rd_set_self,rd_set_ne]
    · simp only [regs] at hx
      simp (disch:=first | decide | (simp only [oR,oBd,oKF]; omega)) only [rd_set_ne]
  obtain ⟨p0,b0,k0,o0,h0⟩:=r0
  have hc1:Ctx s.M base false (semXIR I (leftPre base) s) :=
    ⟨inv_sem I wpre hM,size_sem I _ s,h0,p0,by simp [k0]⟩
  have hd:depthSeg sg + 0≤9:=hD
  have e2:=segIR_sem I apC (hA_apC htr (by omega)) sg 0 0 _ (okSeg_of_okX _ hX) hd hc1 b0
  have hc2:=ctx_segIR I apC sg 0 hd hc1
  simp only [emitSegment,semXIR_seq]
  exact ⟨by rw [e2,o0],hc2.heap,hc2.inv⟩
theorem answerPiece_shift (W:Nat→Word):Shift W answerPiece:=by
  intro b u len
  simp only [answerPiece,segOut,wsAt]
  exact List.map_congr_left fun j _ => by congr 1 <;> omega
theorem answerPiece_words (W:Nat→Word) (u len:Nat) :
    wordsBytes (segOut W false 0 (answerPiece u len))=(entAt W u len).2.toList:=by
  rw [answerPiece,segOut_cp0]
  exact (digW_toList (by simp [wsAt])).symm
theorem answersWalk (W:Nat→Word) (u:Nat) (lens:List Nat) :
    wordsBytes (segOut W false 0 (segsF answerPiece u lens)) =
      ((walk u lens).map fun e => (entAt W e.1 e.2).2.toList).flatten:=by
  induction lens generalizing u with
  | nil => rfl
  | cons len tail ih =>
    simp only [segsF,walk,segOut_cat,wordsBytes_append,List.map_cons,List.flatten_cons,
      answerPiece_words,ih]
theorem answerSpec (W:Nat→Word) (bs:List (Nat × List (Nat × Nat))) (len:Nat) :
    wordsBytes (segOut W false 0 (.cat (.cp 2 4)
      (.cat (answerPiece 6 len) (blksF answerPiece (6+5+len/8) bs)))) =
      ((readTrace6 (len :: blkLens bs) W).map fun e => e.2.toList).flatten:=by
  simp only [readTrace6,walk,List.map_cons,List.flatten_cons,segOut_cat,wordsBytes_append,
    segOut_blksF W (answerPiece_shift W),answersWalk,answerPiece_words]
  rw [segOut_cp0]
  have h:=digW_toList (ws:=wsAt W 2 4) (by simp [wsAt])
  change wordsBytes (wsAt W 2 4) ++ _=(digW (wsAt W 2 4)).toList ++ _
  rw [h,List.map_map]
  simp only [Function.comp_def]
theorem answerSegment_bytes (W:Nat→Word) :
    wordsBytes (segOut W false 0 answerSegment) =
      ((readTrace6 (856 :: blkLens blocksD) W).map fun e => e.2.toList).flatten :=
  answerSpec W blocksD 856
theorem traceSegment_words (W:Nat→Word) :
    segOut W false 0 traceSegment=logWords (readTrace6 (856 :: blkLens physicalBlocks) W):=by
  have aligned:(856 :: blkLens physicalBlocks).all (fun n => decide (n % 8=0))=true:=by
    have expand (bs:List (Nat × List (Nat × Nat)))
        (h:bs.all (fun b => b.2.all (fun r => decide (r.2 % 8=0)))=true) :
        (blkLens bs).all (fun n => decide (n % 8=0))=true:=by
      rw [List.all_eq_true]
      intro n hn
      obtain ⟨b,hb,hm⟩:=List.mem_flatMap.mp hn
      obtain ⟨xs,hxs,hx⟩:=List.mem_flatten.mp hm
      rw [List.eq_of_mem_replicate hxs] at hx
      obtain ⟨r,hr,hrep⟩:=List.mem_flatMap.mp hx
      rw [List.eq_of_mem_replicate hrep]
      exact List.all_eq_true.mp (List.all_eq_true.mp h b hb) r hr
    exact (show (856 :: blkLens physicalBlocks).all (fun n => decide (n % 8=0))=true from
      by rw [List.all_cons,expand physicalBlocks (by decide +kernel)]; rfl)
  rw [logWords_readTrace6 W _ (fun n h => of_decide_eq_true (List.all_eq_true.mp aligned n h))]
  simp only [traceSegment,trSegB,trSeg6,segOut_cat,trSegs6_eq,segsF,segOut_blksF W (shift_entSeg W)]
end Multiproof.SmallCaps
