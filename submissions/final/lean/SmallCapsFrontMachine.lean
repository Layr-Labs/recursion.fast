import ShortFrontReadValue
import ShortFrontMachine
import SmallCapsDense
import SmallCapsRestore

-- ShortFrontRecoverValue.lean
section
namespace ShortFrontAligned
open RecursionFast Lvm.X
private theorem wf_tapeRead (d pos:Nat) (h:4≤d):WF (readAt d pos):=by
  simp +decide [WF,readAt,Prim.dst,rA,h]
private theorem maskWord_reads (I:Array Word) (s:St) (width:Nat) (inv:Inv s.M) :
    Lvm.X.rd (semXIR I (maskWord width rE) s).M rE =
      Lvm.X.rd s.M rE &&& toWord (256 ^ width - 1):=by
  have reg:=inv.1
  change 256≤s.M.size at reg
  simp only [maskWord,semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,rDenseTmp,rE]; omega)) only
    [rd_set_self,rd_set_ne,XOp.eval]
private theorem alignPair_reads (I:Array Word) (s:St) (off:Nat)
    (inv:Inv s.M) (ho:0 < off) (hm:off < 8) :
    Lvm.X.rd (semXIR I (alignPair rE off) s).M rE =
      (Lvm.X.rd s.M rE >>> (8 * off)) + (Lvm.X.rd s.M rDenseAux <<< (64 - 8 * off)):=by
  have reg:=inv.1
  change 256≤s.M.size at reg
  have hs:8 * off < 64:=by omega
  have ht:64 - 8 * off < 64:=by omega
  have hlow:(toWord (8 * off)).toNat % 64=8 * off:=by
    rw [toNat_toWord (by omega),Nat.mod_eq_of_lt hs]
  have hhigh:(toWord (64 - 8 * off)).toNat % 64=64 - 8 * off:=by
    rw [toNat_toWord (by omega),Nat.mod_eq_of_lt ht]
  simp only [alignPair,semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,rDenseTmp,rDenseAux,rE]; omega)) only
    [rd_set_self,rd_set_ne,XOp.eval,hlow,hhigh]
private theorem joinedWord_reads (I:Array Word) (s:St) (pos:Nat)
    (inv:Inv s.M) (fit:5 + pos / 8 + 1 < 2^64) :
    Lvm.X.rd (semXIR I (joinedWord (pos % 8) (5 + pos / 8) rE) s).M rE =
      (if pos % 8=0 then I.getD (5 + pos / 8) 0
       else (I.getD (5 + pos / 8) 0 >>> (8 * (pos % 8))) +
         (I.getD (5 + pos / 8 + 1) 0 <<< (64 - 8 * (pos % 8)))):=by
  let tw:=5 + pos / 8
  let off:=pos % 8
  let first:XIR:=readAt rE tw
  let start:=semXIR I first s
  have tfit:tw < 2^64:=by unfold tw; omega
  have orig:=rd_readAt I s inv (d:=rE) (pos:=tw) (by decide) tfit
  have inv0:Inv start.M:=inv_sem _ (wf_tapeRead _ _ (by decide)) inv
  unfold joinedWord
  dsimp only
  by_cases aligned:off=0
  · rw [if_pos aligned,if_pos aligned,orig]
  · rw [if_neg aligned,if_neg aligned,semXIR_seq,semXIR_seq]
    let second:=semXIR I (readAt rDenseAux (tw + 1)) start
    have inv1:Inv second.M:=inv_sem _ (wf_tapeRead _ _ (by decide)) inv0
    have keep:Lvm.X.rd second.M rE=Lvm.X.rd start.M rE:=by
      unfold second
      apply frame I _ start (wf_tapeRead _ _ (by decide)) inv0 rE (by decide)
      simp +decide [readAt,Writes,Prim.dst,rA,rDenseAux,rE]
    have aux:=rd_readAt I start inv0 (d:=rDenseAux) (pos:=tw + 1) (by decide) fit
    rw [alignPair_reads I second off inv1 (Nat.pos_of_ne_zero aligned) (Nat.mod_lt pos (by decide)),
      keep,orig,aux]
theorem recoverWord_reads (I:Array Word) (s:St) (pos width:Nat)
    (inv:Inv s.M) (fit:5 + pos / 8 + 1 < 2^64) :
    Lvm.X.rd (semXIR I (recoverWord pos width rE) s).M rE=restoredValue I pos width:=by
  let join:=joinedWord (pos % 8) (5 + pos / 8) rE
  have wf:WF join:=by
    unfold join joinedWord
    dsimp only
    split <;> simp +decide [readAt,alignPair,WF,Prim.dst,rDenseTmp,rDenseAux,rA,rE]
  have hp:=joinedWord_reads I s pos inv fit
  unfold recoverWord restoredValue
  dsimp only
  by_cases full:width=8
  · rw [if_pos full,full,mask_word_eight,hp]
  · rw [if_neg full,semXIR_seq,maskWord_reads I _ width (inv_sem _ wf inv),hp]
end ShortFrontAligned
end

-- ShortFrontRecoverSlot.lean
section
namespace ShortFrontAligned
set_option maxHeartbeats 1500000
open RecursionFast Lvm.X
theorem recoverWord_lo (pos width:Nat):LoK (recoverWord pos width rE):=by
  unfold recoverWord joinedWord
  dsimp only
  split <;> split <;>
    simp +decide [LoK,readAt,alignPair,maskWord,Prim.dst,rA,rE,rDenseAux,rDenseTmp,regs]
def saveRecovered (read:XIR) (j:Nat):XIR :=
  .seq read (.seq (.blk [.const rDensePos (toWord (denseBase + j))]) (.store rDensePos rE))
theorem saveRecovered_heap (I:Array Word) (s:St) (j:Nat) (read:XIR) (word:Word)
    (inv:Inv s.M) (readWf:WF read) (readLo:LoK read)
    (readValue:Lvm.X.rd (semXIR I read s).M rE=word)
    (addressFit:denseBase + j < 2^64) (memFit:denseBase + j < s.M.size)
    (i:Nat) (heap:regs≤ i) :
    Lvm.X.rd (semXIR I (saveRecovered read j) s).M i =
      if i=denseBase + j then word else Lvm.X.rd s.M i:=by
  let x:=denseBase + j
  let pre:=semXIR I read s
  let setAddr:XIR := .blk [.const rDensePos (toWord x)]
  let addr:=semXIR I setAddr pre
  have inv0:Inv pre.M:=inv_sem _ readWf inv
  have inv1:Inv addr.M:=inv_sem _ (by simp +decide [setAddr,WF,Prim.dst,rDensePos]) inv0
  have posFit:rDensePos < pre.M.size:=lt_of_lt_of_le (by decide) inv0.1
  have ptr:Lvm.X.rd addr.M rDensePos=toWord x:=by
    simp [addr,setAddr,semXIR,runPrims,Prim.run,rd_set_self posFit]
  have val:Lvm.X.rd addr.M rE=word:=by
    simpa [addr,pre,setAddr,semXIR,runPrims,Prim.run,rd_set_ne (show rDensePos≠rE by decide)]
      using readValue
  have old:Lvm.X.rd addr.M i=Lvm.X.rd s.M i :=
    (hframeK I setAddr pre (by simp +decide [setAddr,LoK,Prim.dst,rDensePos,regs]) i heap).trans
      (hframeK I read s readLo i heap)
  have lo:regs≤x:=by unfold x denseBase regs; omega
  have hi:x < addr.M.size:=by simpa [addr,pre,x] using memFit
  have iTmp:i≠cTmp:=by simp only [regs,cTmp] at *; omega
  unfold saveRecovered
  rw [semXIR_seq,semXIR_seq]
  change Lvm.X.rd (storeM addr.M rDensePos rE) i=_
  rw [rd_storeM inv1 ptr lo addressFit hi (by decide) (by decide) iTmp,val,old]
theorem recoverSlot_heap (I:Array Word) (s:St) (j:Nat) (item:Nat × Nat)
    (inv:Inv s.M) (fit:5 + item.1 / 8 + 1 < 2^64)
    (addressFit:denseBase + j < 2^64) (memFit:denseBase + j < s.M.size)
    (i:Nat) (heap:regs≤ i) :
    Lvm.X.rd (semXIR I (recoverSlot j item) s).M i =
      if i=denseBase + j then restoredValue I item.1 item.2 else Lvm.X.rd s.M i :=
  saveRecovered_heap I s j _ _ inv (recoverWord_wf _ _ _ (by decide)) (recoverWord_lo ..)
    (recoverWord_reads I s _ _ inv fit) addressFit memFit i heap
end ShortFrontAligned
end

-- ShortFrontRecoverFold.lean
section
namespace ShortFrontAligned
open RecursionFast Lvm.X
def SlotFits (size:Nat) (entry:(Nat × Nat) × Nat):Prop :=
  5 + entry.1.1 / 8 + 1 < 2^64∧denseBase + entry.2 < 2^64 ∧
    denseBase + entry.2 < size
theorem recoverList_other (I:Array Word) (xs:List ((Nat × Nat) × Nat)) (s:St)
    (inv:Inv s.M) (fit : ∀ entry∈xs,SlotFits s.M.size entry)
    (i:Nat) (heap:regs≤ i) (other : ∀ e∈xs,i≠denseBase + e.2) :
    Lvm.X.rd (semXIR I (recoverList xs) s).M i=Lvm.X.rd s.M i:=by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    let next:=semXIR I (recoverSlot e.2 e.1) s
    have inv':Inv next.M:=inv_sem I (recoverSlot_wf ..) inv
    have fit' : ∀ entry∈xs,SlotFits next.M.size entry:=by
      intro entry mem
      simpa only [next,size_sem] using fit entry (List.mem_cons_of_mem _ mem)
    have eqTail:=ih next inv' fit' (fun entry mem => other entry (List.mem_cons_of_mem _ mem))
    obtain ⟨readFit,wordFit,memFit⟩:=fit e (by simp)
    have eqHead:=recoverSlot_heap I s e.2 e.1 inv readFit wordFit memFit i heap
    rw [if_neg (other e (by simp))] at eqHead
    exact eqTail.trans eqHead
theorem recoverList_hit (I:Array Word) (xs:List ((Nat × Nat) × Nat)) (s:St)
    (inv:Inv s.M) (fit : ∀ entry∈xs,SlotFits s.M.size entry)
    (unique:(xs.map Prod.snd).Nodup) (e:(Nat × Nat) × Nat) (mem:e∈xs) :
    Lvm.X.rd (semXIR I (recoverList xs) s).M (denseBase + e.2) =
      restoredValue I e.1.1 e.1.2:=by
  induction xs generalizing s with
  | nil => simp at mem
  | cons head xs ih =>
    let next:=semXIR I (recoverSlot head.2 head.1) s
    have inv':Inv next.M:=inv_sem I (recoverSlot_wf ..) inv
    have fit' : ∀ entry∈xs,SlotFits next.M.size entry:=by
      intro entry belongs
      simpa only [next,size_sem] using fit entry (List.mem_cons_of_mem _ belongs)
    have distinct:head.2∉xs.map Prod.snd∧(xs.map Prod.snd).Nodup:=by
      simpa only [List.map_cons,List.nodup_cons] using unique
    rcases List.mem_cons.mp mem with same | later
    · subst e
      have loc:regs≤denseBase + head.2:=by unfold regs denseBase; omega
      have sep (entry:(Nat × Nat) × Nat) (belongs:entry∈xs) :
          denseBase + head.2≠denseBase + entry.2:=by
        intro same
        exact distinct.1 (List.mem_map.mpr ⟨entry,belongs,by omega⟩)
      have eqTail:=recoverList_other I xs next inv' fit' _ loc sep
      obtain ⟨readFit,wordFit,memFit⟩:=fit head (by simp)
      have eqHead:=recoverSlot_heap I s head.2 head.1 inv readFit wordFit memFit _ loc
      rw [if_pos rfl] at eqHead
      exact eqTail.trans eqHead
    · exact ih next inv' fit' distinct.2 later
end ShortFrontAligned
end

-- SmallCapsFrontMachine.lean
section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverWord rDensePos denseBase)
def layoutWord (j:Nat):Nat :=
  if j < 7743 then j
  else if j < 7823 then j + 6438
  else if j < 8892 then j + 10398
  else j + 12950
def packedSlots (widths:List (Nat × Nat)):Nat→List (Nat × Nat)
  | off =>
    match widths with
    | [] => []
    | (count,width) :: rest =>
      (List.range count).map (fun i => (off + i*width,width)) ++ packedSlots rest (off+count*width)
def frontSlots:List (Nat × Nat):=packedSlots frontWidths.toList 0
def scatteredSlots:List ((Nat × Nat) × Nat) :=
  frontSlots.zipIdx.map fun (field,i) => (field,layoutWord i)
def restoreFront:XIR:=ShortFrontAligned.recoverList scatteredSlots
theorem frontSlots_length:frontSlots.length=8937:=by
  decide +kernel
theorem frontSlots_width :
    frontSlots.all (fun w => decide (1≤w.2∧w.2≤8∧w.1+w.2≤65320))=true:=by
  decide +kernel
theorem frontWords_range (i:Nat) (hi:i < 8937):layoutWord i < 21887:=by
  unfold layoutWord
  split_ifs <;> omega
theorem layoutWord_strict:StrictMono layoutWord:=by
  intro a b h
  unfold layoutWord
  split_ifs <;> omega
theorem restoreFront_fits (size:Nat) (h:denseBase+21887≤size) :
    ∀ e∈scatteredSlots,ShortFrontAligned.SlotFits size e:=by
  intro e he
  obtain ⟨⟨field,i⟩,hf,rfl⟩:=List.mem_map.mp he
  have entry:=List.mem_zipIdx_iff_getElem?.mp hf
  have hi:=(List.getElem?_eq_some_iff.mp entry).1
  have belongs:=List.mem_of_getElem? entry
  have valid:=of_decide_eq_true (List.all_eq_true.mp frontSlots_width _ belongs)
  rw [frontSlots_length] at hi
  have target:=frontWords_range i hi
  change 5 + field.1 / 8 + 1 < 2^64∧denseBase + layoutWord i < 2^64∧denseBase + layoutWord i < size
  change 1≤field.2∧field.2≤8∧field.1+field.2≤65320 at valid
  unfold denseBase at *
  exact ⟨by omega,by omega,by omega⟩
theorem restoreFront_unique:(scatteredSlots.map Prod.snd).Nodup:=by
  unfold scatteredSlots
  rw [List.map_map]
  change (frontSlots.zipIdx.map (layoutWord ∘ Prod.snd)).Nodup
  rw [← List.map_map,List.zipIdx_map_snd]
  exact List.Nodup.map layoutWord_strict.injective (List.nodup_range' ..)
theorem restoreFront_hit (I:Array Word) (s:St) (inv:Inv s.M)
    (fit:denseBase+21887≤s.M.size) {i:Nat} {field:Nat × Nat}
    (entry:frontSlots[i]? = some field) :
    Lvm.X.rd (semXIR I restoreFront s).M (denseBase+layoutWord i) =
      ShortFrontAligned.restoredValue I field.1 field.2:=by
  apply ShortFrontAligned.recoverList_hit I scatteredSlots s inv
    (restoreFront_fits _ fit) restoreFront_unique (field,layoutWord i)
  exact List.mem_map.mpr ⟨(field,i),List.mem_zipIdx_iff_getElem?.mpr entry,rfl⟩
end Multiproof.SmallCaps
end
