import SmallCapsRecover
import ShortFrontChain
import ShortFrontChainModel
import Lvm6XTop

-- SmallCapsVirtualTape.lean
section
set_option autoImplicit false
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (DenseState DenseTape DenseScratchZero denseBase denseWords logicalFront)
private theorem pack_word_at (bytes:List UInt8) {w:Nat} (hw:w < (bytes.length + 7) / 8) :
    (packBytes bytes).getD w 0=toWord (ofLE ((bytes.drop (8 * w)).take 8)):=by
  rw [List.getD_eq_getElem _ _ (by simpa [packBytes_length] using hw)]
  simp [packBytes]
private theorem probe_shared_suffix (c:Digest) (p v:Proof) (L:Log)
    (hs:v.size=p.size) (tail:v.data.toList.drop logicalFront=p.data.toList.drop logicalFront)
    (j:Nat) (hstart:denseWords≤j) (hstop:j < (p.size + 7) / 8) :
    (extractorInput c v L).getD (5 + j) 0=(extractorInput c p L).getD (5 + j) 0:=by
  have hvirt:j < (v.size + 7) / 8:=by rw [hs]; exact hstop
  have ha:=tape_getD_proof c v L hvirt
  have hr:=tape_getD_proof c p L hstop
  rw [ha,hr,← List.getD_eq_getElem _ 0,← List.getD_eq_getElem _ 0,
    pack_word_at _ (by rw [Array.length_toList,ByteArray.size_data]; exact hvirt),
    pack_word_at _ (by rw [Array.length_toList,ByteArray.size_data]; exact hstop)]
  have cut:logicalFront + (8 * j - logicalFront)=8 * j:=by
    change 9553≤j at hstart
    change 76424 + (8 * j - 76424)=8 * j
    omega
  rw [← cut,← List.drop_drop,tail,List.drop_drop]
theorem tape_length_eq (c:Digest) (p v:Proof) (L:Log) (hs:v.size=p.size) :
    (extractorInput c v L).length=(extractorInput c p L).length:=by
  rw [tape_eq c v L,tape_eq c p L]
  simp only [List.length_append,packBytes_length,Array.length_toList,ByteArray.size_data,hs]
theorem tape_outside_prefix (c:Digest) (p v:Proof) (L:Log)
    (hv:v.size=p.size) (tail:v.data.toList.drop logicalFront=p.data.toList.drop logicalFront)
    (index:Nat) (hout : ¬ (5≤ index∧index < 5 + denseWords)) :
    (extractorInput c v L).toArray.getD index 0 =
      (extractorInput c p L).toArray.getD index 0:=by
  rw [getD_toArray,getD_toArray]
  by_cases low:index < 5
  · have headV:=tape_len5 c v
    have headP:=tape_len5 c p
    rw [tape_eq c v L,tape_eq c p L,
      List.append_assoc (packBytes c.toList ++ [toWord v.size])
        (packBytes v.data.toList) (logWords L),
      List.append_assoc (packBytes c.toList ++ [toWord p.size]) (packBytes p.data.toList) (logWords L)]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show index < (packBytes c.toList ++ [toWord v.size]).length by rwa [headV]),
      List.getElem?_append_left (show index < (packBytes c.toList ++ [toWord p.size]).length by rwa [headP]),hv]
  · let j:=index - 5
    have eq:index=5 + j:=by dsimp [j]; omega
    by_cases beforeLog:j < (p.size + 7) / 8
    · rw [eq]
      exact probe_shared_suffix c p v L hv tail j (by omega) beforeLog
    · have hLarge:5 + (p.size + 7) / 8≤ index:=by omega
      let pv:=(packBytes c.toList ++ [toWord v.size]) ++ packBytes v.data.toList
      let pp:=(packBytes c.toList ++ [toWord p.size]) ++ packBytes p.data.toList
      have hV:pv.length=5 + (p.size + 7) / 8:=by
        unfold pv
        rw [List.length_append,tape_len5,packBytes_length,Array.length_toList,ByteArray.size_data,hv]
      have hP:pp.length=5 + (p.size + 7) / 8:=by
        unfold pp
        rw [List.length_append,tape_len5,packBytes_length,Array.length_toList,ByteArray.size_data]
      have left:extractorInput c v L=pv ++ logWords L:=by
        exact tape_eq c v L
      have right:extractorInput c p L=pp ++ logWords L:=by
        exact tape_eq c p L
      rw [left,right]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rwa [hV]:pv.length≤ index),
        List.getElem?_append_right (by rwa [hP]:pp.length≤ index),hV,hP]
def prefixWords (s:St):List Word :=
  (List.range denseWords).map fun j => rd s.M (denseBase+j)
def virtualOf (p:Proof) (s:St):Proof :=
  bArr (wordsBytes (prefixWords s) ++ p.data.toList.drop logicalFront)
theorem prefixWords_length (s:St):(prefixWords s).length=denseWords:=by
  simp [prefixWords]
theorem virtualOf_size {p:Proof} (s:St) (h:logicalFront≤p.size) :
    (virtualOf p s).size=p.size:=by
  simp only [virtualOf,bArr,ByteArray.size,List.size_toArray,List.length_append,
    wordsBytes_length,prefixWords_length,List.length_drop,Array.length_toList]
  change 8*9553+(p.size-76424)=p.size
  change 76424≤p.size at h
  omega
theorem virtualOf_tail (p:Proof) (s:St) :
    (virtualOf p s).data.toList.drop logicalFront=p.data.toList.drop logicalFront:=by
  simp only [virtualOf,bArr,List.toList_toArray]
  have h:(wordsBytes (prefixWords s)).length=logicalFront:=by
    rw [wordsBytes_length,prefixWords_length]
    decide
  rw [← h,List.drop_append_of_le_length (by omega)]
  simp [h]
theorem virtualOf_word {p:Proof} {s:St} (h:logicalFront≤p.size) {j:Nat} (hj:j < denseWords) :
    (packBytes (virtualOf p s).data.toList).getD j 0=rd s.M (denseBase+j):=by
  change (packBytes (wordsBytes (prefixWords s) ++ p.data.toList.drop logicalFront)).getD j 0=_
  rw [packBytes_appendK _ _ (k:=denseWords) (by rw [wordsBytes_length,prefixWords_length]),
    packBytes_wordsBytes,if_pos hj]
  simp only [prefixWords,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some]
theorem virtualOf_model (c:Digest) (p:Proof) (L:Log) (s:St)
    (h:logicalFront≤p.size) (inv:Inv s.M) (scratch:DenseScratchZero s) :
    DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s:=by
  refine ⟨inv,?_,scratch⟩
  intro a
  split
  · rename_i inside
    let j:=a.toNat-5
    have eq:a.toNat=5+j:=by unfold j; omega
    have hj:j < denseWords:=by unfold j; omega
    have hw:j < ((virtualOf p s).size+7)/8:=by
      rw [virtualOf_size s h]
      change j < 9553 at hj
      change 76424≤p.size at h
      omega
    rw [eq,getD_toArray,tape_getD_proof c (virtualOf p s) L hw,
      ← List.getD_eq_getElem _ 0,virtualOf_word h hj]
    rw [Nat.add_sub_cancel_left]
  · exact tape_outside_prefix c p _ L (virtualOf_size s h) (virtualOf_tail p s) _ (by assumption)
end Multiproof.SmallCaps
end

-- SmallCapsExtractChain.lean
section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (DenseState DenseTape denseChain denseBase denseWords logicalFront)
theorem chainEntry_length (p:Nat):(chainEntry p).length=4:=by
  unfold chainEntry
  split <;> rfl
theorem chainTable_length:chainTable.length=4*(nCh6 P17+1):=by
  rw [chainTable,List.length_flatMap]
  simp only [chainEntry_length,List.map_const',List.length_range,List.sum_replicate,smul_eq_mul]
  ring
theorem chainEntry_getD {p k:Nat} (hp:p≤nCh6 P17) (hk:k < 4) :
    chainTable.getD (4*p+k) 0=(chainEntry p).getD k 0 :=
  getD_flatMap4 chainEntry chainEntry_length _ p k (by omega) hk
theorem msgKept {p:Nat} (hp0:0 < p) (hpN:p < nCh6 P17):allowedMsg (msg6 P17 p):=by
  apply of_decide_eq_true (List.all_eq_true.mp msgs_kept _ _)
  have h:p-1 < (msgs6 P17).length:=by simp only [nCh6] at hpN; omega
  rw [msg6,List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h
theorem compactMsg_small {p:Nat} (hp0:0 < p) (hp:p≤nCh6 P17) :
    (compactMsg p).1≤71496:=by
  unfold compactMsg
  dsimp only
  split
  · decide
  · rename_i nonzero
    have hp':p < nCh6 P17:=by
      by_contra! h
      have out:(msgs6 P17).length≤p-1:=by simp only [nCh6] at h; omega
      exact nonzero (by rw [msg6,List.getD_eq_default _ _ out])
    obtain ⟨_,_,h⟩:=(msgKept hp0 hp').resolve_left nonzero
    unfold localOffset
    split_ifs <;> omega
theorem table_matches (c:Digest) (p raw:Proof) (L:Log) (hsize:raw.size=piLenOf P17)
    (read : ∀ j < 8937,(packBytes p.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (layoutWord j) 0)
    (enough:71496≤p.size) :
    TabW (extractorInput c p L).toArray (fsQ6 P17 raw) (nCh6 P17) chainTable:=by
  refine ⟨chainTable_length,fun i hi0 hiN => ⟨?_,fun hiN' d => ?_⟩⟩
  · rw [chainEntry_getD hiN (by norm_num),chainEntry,if_neg (by omega)]
    show (toWord (5+(compactMsg i).1/8)).toNat < 2^62
    have h:=compactMsg_small hi0 hiN
    rw [toNat_toWord (by omega)]
    omega
  · have h:=compactMsg_small hi0 hiN
    obtain ⟨ho,hl,hol,_⟩:=msg6_ok P17 chainOK6_P17 hi0 hiN'
    have e0:=chainEntry_getD hiN (k:=0) (by norm_num)
    have e1:=chainEntry_getD hiN (k:=1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0,e1,chainEntry,if_neg (by omega)]
    have hz:(fsQ6 P17 raw i d).size=32+(msg6 P17 i).2:=by
      rw [fsQ6,if_neg (by omega),ByteArray.size_append,extract_size raw (by omega),digestBytes_size]
    refine ⟨by rw [hz]; rfl,by rw [hz]; have h:=chainOK6_P17.pz; omega,fun j hj => ?_⟩
    rw [hz] at hj
    rw [fsQ6_data P17 i hi0,packBytes_appendK _ _ (k:=4) (by simp)]
    show _=if j < 4 then _ else (extractorInput c p L).toArray.getD
      ((toWord (5+(compactMsg i).1/8)).toNat + (j-4)) 0
    split_ifs with h4
    · rfl
    · have nonzero:(msg6 P17 i).2≠0:=by omega
      have j':j-4 < (msg6 P17 i).2/8:=by omega
      obtain ⟨_,bound,addr⟩ :=
        layoutWord_local (msgKept hi0 hiN') nonzero j'
      have off:(compactMsg i).1=localOffset (msg6 P17 i).1:=by simp [compactMsg,nonzero]
      rw [toNat_toWord (by omega),Nat.add_assoc,off,getD_toArray,
        tape_getD_proof c p L (by omega),← List.getD_eq_getElem _ 0,read _ bound,addr]
      generalize msg6 P17 i=m at ho hl hol j' ⊢
      obtain ⟨a,ha⟩ : ∃ a,m.1=8*a:=⟨m.1/8,by omega⟩
      obtain ⟨n,hn⟩ : ∃ n,m.2=8*n:=⟨m.2/8,by omega⟩
      rw [ha,hn] at hol ⊢
      rw [hn] at j'
      rw [Nat.mul_div_cancel_left _ (by decide:0 < 8)]
      exact extract_words raw (by omega) (by omega)
end Multiproof.SmallCaps
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (DenseState DenseTape denseChain denseBase denseWords logicalFront)
theorem chain_recovered (c:Digest) (p raw:Proof) (L:Log) (s:St)
    (hraw:raw.size=piLenOf P17) (enough:logicalFront≤p.size)
    (hq : ∀ e∈L,e.1.size < 2^64) (ht:(extractorInput c p L).length≤2^64)
    (hSt : ¬ StateHit L) (inv:Inv s.M) (scratch:ShortFrontAligned.DenseScratchZero s)
    (size:chEnd≤s.M.size)
    (dense : ∀ j < 8937,rd s.M (denseBase+j)=(packBytes raw.data.toList).getD (layoutWord j) 0) :
    let I:=(extractorInput c p L).toArray
    let final:=semXIR I (denseChain (posL p.size) (nCh6 P17) chainTable sd6) s
    (∀ i < nCh6 P17,∀ a,
      fmAns (fsQ6 P17 raw) zeroDL L i=some a → ∀ m < 4,
      rd final.M (ansB+4*i+m)=(packBytes a.toList).getD m 0) ∧
    (∀ y,regs≤y→(y < chB∨chEnd≤y)→ rd final.M y=rd s.M y):=by
  dsimp only
  let v:=virtualOf p s
  have sz:v.size=p.size:=virtualOf_size s enough
  have read : ∀ j < 8937,(packBytes v.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (layoutWord j) 0:=by
    intro j hj
    rw [virtualOf_word enough (by change j < 9553; omega),dense j hj]
  have table:=table_matches c v raw L hraw read (by rw [sz]; exact le_trans (by decide) enough)
  have hV:(extractorInput c v L).length≤2^64:=(tape_length_eq c p v L sz).trans_le ht
  have model:=virtualOf_model c p L s enough inv scratch
  have len:chainTable.length≤8192:=by
    rw [chainTable_length]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt chainOK6_P17.nCh)) (by decide)
  rw [ShortFrontAligned.denseChain_exact _ _ s _ _ _ chainOK6_P17.nCh len model size]
  have eqPos:5+(v.size+7)/8=posL p.size:=by rw [sz]; rfl
  obtain ⟨-,hans,hheap⟩:=chainIR_sem c v L eqPos hq hV
    chainOK6_P17.nCh table (seedOK_sd6 _) (st₀:=zeroDL) (by rw [fsQ6,if_pos rfl]; rfl) s inv size
  refine ⟨fun i hi a ha m hm => ?_,hheap⟩
  have hs : ∀ i d,0 < i→stateIn (fsQ6 P17 raw i d)=some d :=
    fun i d hi => stateIn_fsQ6 P17 chainOK6_P17 raw hi d
  have hsc:=scanC_answers (N:=nCh6 P17) (st₀:=zeroDL) hs hSt hi
  rw [ha] at hsc
  have hlen:=(scanC_fm (N:=nCh6 P17) (st₀:=zeroDL) (L:=L) (T:=fsQ6 P17 raw) hs hSt).1
  have good:i < (scanC (fsQ6 P17 raw) (nCh6 P17) zeroDL L).1:=by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hsc).1
  have answer:(scanC (fsQ6 P17 raw) (nCh6 P17) zeroDL L).2.2.getD i default=a:=by
    rw [List.getD_eq_getElem?_getD,hsc,Option.getD_some]
  rw [hans i good m hm,answer]
end Multiproof.SmallCaps
end
