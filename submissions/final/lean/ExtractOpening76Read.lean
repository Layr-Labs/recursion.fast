import ExtractOpening76Offset
section
section
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
def mergeBits (w dest : Nat) : List Prim :=
  [.op .shr 216 216 213, .op .shl 217 217 215, .const 218 1, .op .shl 217 217 218,
    .op .add 216 216 217, .const 218 (toWord (2^w-1)), .op .and 216 216 218,
    .const 219 (toWord dest)]
def readBits (w dest : Nat) : XIR :=
  .seq (.input 216 212) (.seq (.input 217 214) (.blk (mergeBits w dest)))
theorem read_static (w dest : Nat) : WF (readBits w dest) ∧ NoLoopT (readBits w dest) ∧
    hasOut (readBits w dest) = false ∧ LoK (readBits w dest) ∧
    sizeIR (readBits w dest) ≤ 30 ∧ ∀ t, cost (readBits w dest) t ≤ 36 := by
  simp +decide [readBits,mergeBits,WF,NoLoopT,hasOut,LoK,sizeIR,cost,blkSteps,Prim.dst,regs]
theorem merge_exact (a b : Word) (s : Nat) (hs : s < 64) :
    (a >>> (s%64)) + ((b <<< ((63-s)%64)) <<< (1:Nat)) =
      if s = 0 then a else (a >>> s) + (b <<< (64-s)) := by
  rw [← BitVec.shiftLeft_add,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt (by omega : 63-s < 64),
    show 63-s+1 = 64-s by omega]
  split
  next hz => rw [hz,BitVec.ushiftRight_zero,BitVec.shiftLeft_eq_zero (by decide),BitVec.add_zero]
  next => rfl
theorem read_exact (I : Array Word) (s : St) (hs : X.Inv s.M) (a w dest : Nat)
    (pos : 0 < w) (width : w ≤ 64)
    (h : (rd s.M 212).toNat = 5+a/64 ∧ (rd s.M 214).toNat = 5+a/64+1 ∧
       (rd s.M 213).toNat = a%64 ∧ (rd s.M 215).toNat = 63-a%64) :
    let t := semXIR I (readBits w dest) s
    rd t.M 219 = toWord dest ∧ rd t.M 216 = restoredValue I a w := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have room : 256 ≤ s.M.size := hs.1
  dsimp only [readBits,mergeBits,semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run]
  simp (disch := first | decide | (simp only [size_set]; omega) | omega) only
    [true_and,rd_set_self,rd_set_ne,XOp.eval,h₁,h₂,h₃,h₄]
  rw [restoredValue,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact congrArg (· &&& toWord (2^w-1)) (merge_exact _ _ _ (Nat.mod_lt _ (by decide)))
def storeBits (i w dest : Nat) : XIR :=
  .seq (location i) (.seq (readBits w dest) (.store 219 216))
theorem store_static (i w dest : Nat) : WF (storeBits i w dest) ∧ NoLoopT (storeBits i w dest) ∧
    hasOut (storeBits i w dest) = false ∧ sizeIR (storeBits i w dest) ≤ 250 ∧
    ∀ t, cost (storeBits i w dest) t ≤ 250 := by
  obtain ⟨a,b,c,_,x,y⟩ := location_static i
  obtain ⟨d,e,f,_,v,w'⟩ := read_static w dest
  refine ⟨⟨a,d,by simp +decide [WF]⟩,⟨b,e,by simp [NoLoopT]⟩,?_,?_,?_⟩
  · simp [storeBits,hasOut,c,f]
  · simp only [storeBits,sizeIR]; omega
  · intro j
    specialize y j
    specialize w' j
    simp only [storeBits,cost]; omega
theorem store_bits (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : 19638 ≤ p.size) (cap : p.size ≤ 8*outCap)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) (i w dest : Nat)
    (pos : 0 < w) (width : w ≤ 64) (fit : i+w ≤ 472)
    (low : regs ≤ dest) (high : dest < XB.mem6B) :
    let t := semXIR (extractorInput c p L).toArray (storeBits i w dest) s
    rd t.M dest = toWord (_root_.Trial.number (tail59 p) / 2^i % 2^w) ∧
    ∀ z, regs ≤ z → z ≠ dest → rd t.M z = rd s.M z := by
  let I := (extractorInput c p L).toArray
  let u := semXIR I (location i) s
  let v := semXIR I (readBits w dest) u
  have hu : X.Inv u.M := inv_sem _ (location_static _).1 hs
  have hv : X.Inv v.M := inv_sem _ (read_static ..).1 hu
  obtain ⟨addr,word⟩ := read_exact I u hu (8*(p.size-59)+i) w dest pos width
    (location_read c p L s hs hp cap i (by omega))
  obtain ⟨hit,other,_⟩ := store_sem I v hv (by decide) (by decide : 216 ≠ cTmp) addr low
    (high.trans (by decide)) (by unfold v u; rw [size_sem,size_sem]; exact high.trans_le hz)
  dsimp only [storeBits,semXIR_seq]
  refine ⟨hit.trans (word.trans (suffix_extract c p L hp i w pos width fit)),?_⟩
  intro z hr hn
  exact (other z hn (by unfold regs at hr; unfold cTmp; omega)).trans
    ((hframeK I _ u (read_static w dest).2.2.2.1 z hr).trans
      (hframeK I _ s (location_static i).2.2.2.1 z hr))
end Packed674.Columns14.PublicPrefix
end
section
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
def bit (j : Nat) := if j < 8 then 64*j-32 else startWord (j-8)
def width (j : Nat) := if j < 8 then (if j = 0 then 32 else if j = 7 then 56 else 64)
  else startBits (j-8)
def slot (j : Nat) := denseBase + 2032 + (if j < 8 then j else j+8)
def fill : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (fill n) (storeBits (bit n) (width n) (slot n))
theorem fill_static (n : Nat) : WF (fill n) ∧ NoLoopT (fill n) ∧ hasOut (fill n) = false ∧
    sizeIR (fill n) ≤ n*251+1 ∧ ∀ t, cost (fill n) t ≤ n*251+4 := by
  induction n with
  | zero => simp [fill,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨a,b,c,x,y⟩ := ih
    obtain ⟨d,e,f,v,w⟩ := store_static (bit n) (width n) (slot n)
    rw [fill]
    refine ⟨⟨a,d⟩,⟨b,e⟩,?_,?_,?_⟩
    · simp [hasOut,c,f]
    · rw [sizeIR]; omega
    · intro t; specialize y t; specialize w t; rw [cost]; omega
theorem fill_read (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : 19638 ≤ p.size) (cap : p.size ≤ 8*outCap)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) (n : Nat) (hn : n ≤ 16) :
    let t := semXIR (extractorInput c p L).toArray (fill n) s
    (∀ i < n, rd t.M (slot i) =
      toWord (_root_.Trial.number (tail59 p) / 2^(bit i) % 2^(width i))) ∧
    ∀ z, regs ≤ z → (z < denseBase+2032 ∨ denseBase+2056 ≤ z) → rd t.M z = rd s.M z := by
  induction n with
  | zero =>
    simp [fill,semXIR,runPrims]
  | succ n ih =>
    let u := semXIR (extractorInput c p L).toArray (fill n) s
    have hu : X.Inv u.M := inv_sem _ (fill_static _).1 hs
    have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
    have valid : 0 < width n ∧ width n ≤ 64 ∧ bit n + width n ≤ 472 := by
      have hi : n < 16 := by omega
      interval_cases n <;> decide
    have place : regs ≤ denseBase ∧ denseBase+2056 ≤ XB.mem6B := by decide
    have pos : denseBase+2032 ≤ slot n ∧ slot n < denseBase+2056 := by unfold slot; split <;> omega
    obtain ⟨put,frame⟩ := store_bits c p L u hp cap hu zu (bit n) (width n) (slot n)
      valid.1 valid.2.1 valid.2.2 (by omega) (by omega)
    obtain ⟨data,keep⟩ := ih (by omega)
    rw [fill,semXIR_seq]
    refine ⟨?_,fun z hz' h => (frame z hz' (by omega)).trans (keep z hz' h)⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact put
    · have hlt : slot i < slot n := by unfold slot; split_ifs <;> omega
      exact (frame _ (by unfold slot; omega) hlt.ne).trans (data i h)
end Packed674.Columns14.PublicPrefix
end
end
section
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
structure Holds (M : Mem) (start n : Nat) (p : Proof) : Prop where
  len : p.size = 8*n
  read : ∀ i < n, rd M (start+i) = (packBytes p.data.toList).getD i 0
theorem Holds.join {M : Mem} {start n m : Nat} {p q : Proof}
    (a : Holds M start n p) (b : Holds M (start+n) m q) :
    Holds M start (n+m) (p++q) := by
  have hp := a.len
  have hq := b.len
  have len : (p++q).size = 8*(n+m) := by rw [ByteArray.size_append,hp,hq]; omega
  refine ⟨len,fun i hi => ?_⟩
  rw [alignedWord _ (by omega)]
  by_cases small : i < n
  · rw [a.read i small,alignedWord _ (by omega),ByteArray.extract_append_left_exact _ _ _ _ (by omega)]
  · rw [ByteArray.extract_append_right_exact _ _ _ _ (by omega),hp,
      show 8*i-8*n = 8*(i-n) by omega,show 8*i+8-8*n = 8*(i-n)+8 by omega,
      show start+i = start+n+(i-n) by omega,b.read (i-n) (by omega),alignedWord _ (by omega)]
theorem Holds.keep {M N : Mem} {start n : Nat} {p : Proof}
    (a : Holds M start n p) (f : ∀ i < n, rd N (start+i) = rd M (start+i)) :
    Holds N start n p := ⟨a.len,fun i hi => (f i hi).trans (a.read i hi)⟩
def pad : Proof := ⟨Array.replicate 2136 0⟩
theorem pad_size : pad.size = 2136 := by simp [pad,ByteArray.size]
def blanks := packBytes pad.data.toList
theorem blanks_length : blanks.length = 267 := by
  rw [blanks,packBytes_length,Array.length_toList,ByteArray.size_data,pad_size]
attribute [local irreducible] blanks
def padCode := storesIR (denseBase+1757) blanks
theorem pad_static : WF padCode ∧ NoLoopT padCode ∧ hasOut padCode = false ∧
    sizeIR padCode ≤ 2700 ∧ ∀ t, cost padCode t ≤ 2700 := by
  have no : ∀ b ws, hasOut (storesIR b ws) = false := by
    intro b ws
    induction ws generalizing b with
    | nil => rfl
    | cons h t ih => simp [storesIR,hasOut,ih]
  exact ⟨wf_storesIR ..,noLoopT_storesIR ..,no ..,by rw [padCode,size_storesIR,blanks_length]; decide,
    fun t => by rw [padCode,cost_storesIR,blanks_length]; decide⟩
theorem pad_read (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I padCode s
    Holds t.M (denseBase+1757) 267 pad ∧
    ∀ z, regs ≤ z → (z < denseBase+1757 ∨ denseBase+2024 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨d,f,_⟩ := storesIR_sem I blanks (denseBase+1757) s hs (by decide)
    (le_trans (by rw [blanks_length]; decide) hz) (by rw [blanks_length]; decide)
  rw [blanks_length] at d f
  refine ⟨⟨pad_size,fun j hj => ?_⟩,?_⟩
  · rw [← show blanks = packBytes pad.data.toList by rw [blanks]]
    exact d j hj
  · intro z hr h
    have := show cTmp < regs ∧ rAd4 < regs ∧ rKd < regs by decide
    exact f z (by omega) (by omega) (by omega) h
def beginning (c : Digest) (p : Proof) := _root_.Trial.Entry.seed true c (tail59 p) ++ ByteArray.mk #[0]
theorem beginning_size (c : Digest) {p : Proof} (h : 19638 ≤ p.size) :
    (beginning c p).size = 128 := by
  rw [beginning,_root_.Trial.Entry.seed,ByteArray.size_append,ByteArray.size_append,
    ByteArray.size_append,Internal.digest_size,tail_size h]
  rfl
theorem beginning_words (c : Digest) (p : Proof) (h : 19638 ≤ p.size) (j : Nat)
    (hj : 0 < j) (high : j < 8) :
    (packBytes (beginning c p).data.toList).getD (8+j) 0 =
      toWord (_root_.Trial.number (tail59 p) / 2^(bit j) % 2^(width j)) := by
  let header := "WHIR-P76-R14".toUTF8 ++
    ByteArray.mk #[83,108,118,109,54,0,0,3,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0] ++ digestBytes c
  have hdr : header.size = 68 := by rw [show header = _ ++ digestBytes c from rfl,ByteArray.size_append,Internal.digest_size]; rfl
  have small : ofLE header.data.toList < 2^544 := by
    have bound := ofLE_lt header.data.toList
    rw [Array.length_toList,ByteArray.size_data,hdr] at bound
    exact bound
  have bound : ofLE (tail59 p).data.toList < 2^472 := by
    have b := ofLE_lt (tail59 p).data.toList
    rw [Array.length_toList,ByteArray.size_data,tail_size h] at b
    exact b
  have head : ofLE (beginning c p).data.toList =
      ofLE header.data.toList + 2^544 * ofLE (tail59 p).data.toList := by
    change ofLE (header ++ tail59 p ++ ByteArray.mk #[0]).data.toList = _
    rw [ByteArray.data_append,Array.toList_append,ofLE_concat,ByteArray.data_append,Array.toList_append,
      ofLE_concat,Array.length_toList,ByteArray.size_data,hdr]
    rw [show ofLE (#[0] : Array UInt8).toList = 0 by rfl,mul_zero,add_zero]
    rfl
  apply BitVec.eq_of_toNat_eq
  have le : 2^(width j) ≤ (2:Nat)^64 := Nat.pow_le_pow_right (by decide)
    (by unfold width; split_ifs <;> decide)
  rw [pack_at _ _ (by rw [beginning_size c h]; omega),head,number_le,
    toNat_toWord ((Nat.mod_lt _ (show 0 < 2^(width j) by positivity)).trans_le le)]
  interval_cases j <;> norm_num [bit,width] <;> omega
end Packed674.Columns14.PublicPrefix
end
