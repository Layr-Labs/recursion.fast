import PrivateTape
import ExtractOpening76Layout
import Recover76
section
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
theorem tape_eq (pi : Proof) :
    tape pi = concatBytes ((fields (short pi)).map (PrivatePrefix.plan14.read pi)) := by
  have aux (xs : List Slot) (acc : ByteArray) :
      xs.foldl (fun a slot => a ++ PrivatePrefix.plan14.read pi slot) acc =
      acc ++ concatBytes (xs.map (PrivatePrefix.plan14.read pi)) := by
    induction xs generalizing acc with
    | nil => simp [concatBytes]
    | cons h t ih =>
      rw [List.foldl_cons,ih,ByteArray.append_assoc]
      rfl
  rw [tape,PrivatePrefix.appendSlot_eq,aux,ByteArray.empty_append]
theorem tape_size (pi : Proof) : (tape pi).size = 14056 := by
  have aux (xs : List Slot) : (concatBytes (xs.map (PrivatePrefix.plan14.read pi))).size = 8 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (PrivatePrefix.plan14.read pi x ++ concatBytes (xs.map (PrivatePrefix.plan14.read pi))).size = _
      rw [ByteArray.size_append,PrivatePrefix.read_size,ih,List.length_cons]; omega
  rw [tape_eq,aux,lengths]
def bare (pi : Proof) := pi.extract 0 (pi.size-59)
theorem bits_bare (pi : Proof) (len : 19638 ≤ pi.size) (off n : Nat)
    (bound : off ≤ 8*13800) :
    extractBitsNat (bare pi) off n = extractBitsNat pi off n := by
  have eq (i : Nat) (hi : i < 14000) : byteNatD (bare pi) i = byteNatD pi i := by
    have h : i < (bare pi).size := by rw [bare,ByteArray.size_extract]; omega
    rw [byteNatD,dite_eq_left h,byteNatD,dite_eq_left (show i < pi.size by omega)]
    unfold bare at *
    rw [ByteArray.getElem_extract]
    simp
  have word (i : Nat) (hi : i < 13980) : getLE64Nat (bare pi) i = getLE64Nat pi i := by
    simp only [getLE64Nat,eq i (by omega),eq (i+1) (by omega),eq (i+2) (by omega),eq (i+3) (by omega),
      eq (i+4) (by omega),eq (i+5) (by omega),eq (i+6) (by omega),eq (i+7) (by omega)]
  simp only [extractBitsNat,word (8*(off/64)) (by omega),word (8*(off/64+1)) (by omega)]
theorem tape_bare (pi : Proof) (len : 19638 ≤ pi.size) : tape (bare pi) = tape pi := by
  have eq : short (bare pi) = short pi := by rw [short,short,bits_bare pi len _ _ (by decide)]
  rw [tape_eq,tape_eq,eq]
  apply congrArg concatBytes
  refine List.map_congr_left fun s hs => ?_
  have good : (fields (short pi)).all (fun t => decide (t.1 ≤ 8*13800)) = true := by
    generalize short pi = b
    cases b <;> decide +kernel
  have bound : s.1 ≤ 8*13800 := of_decide_eq_true (List.all_eq_true.mp good s hs)
  simp only [SharedPlan.read,inflateWord,bits_bare pi len s.1 _ bound,
    bits_bare pi len 55 _ (by decide),bits_bare pi len (64*PrivatePrefix.plan14.word) _ (by decide)]
attribute [local irreducible] fields
theorem plan_words (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 1757 ≤ s.M.size)
    {j : Nat} (hj : j < 1757) :
    let v := semXIR (extractorInput c p L).toArray (plan (short p)).code s
    rd v.M (denseBase+j) = (packBytes (tape p).data.toList).getD j 0 := by
  rw [alignedWord _ (by rw [tape_size]; omega),tape_eq,
    extract_slots _ (PrivatePrefix.read_size p) _ (by rw [lengths]; exact hj)]
  exact (plan (short p)).read_word c p L s hp hs hz hj
theorem plan_frame (b : Bool) (I : Array Word) (s : St)
    (hs : Inv s.M) (hz : denseBase + 1757 ≤ s.M.size)
    (z : Nat) (hr : regs ≤ z) (hn : z < denseBase ∨ denseBase + 1757 ≤ z) :
    rd (semXIR I (plan b).code s).M z = rd s.M z := by
  rw [SharedPlan.code,semXIR_seq]
  let t := semXIR I (recoverList (fields b).zipIdx) s
  have ht : Inv t.M := inv_sem I (prefix_fold_wf _) hs
  have fit : sharedAddr < t.M.size := by unfold t; rw [size_sem]; unfold sharedAddr; omega
  refine ((patchShared_sem 461 (by decide) I t ht fit).2 z hr (by unfold sharedAddr; omega)).trans ?_
  apply recoverList_other I (fields b).zipIdx s hs ((plan b).fits _ hz) z hr
  intro e he
  rw [List.mem_zipIdx_iff_getElem?] at he
  have hi := (List.getElem?_eq_some_iff.mp he).1
  rw [lengths] at hi
  omega
end Packed674.Columns14.PublicPrefix
end
section
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
theorem plan_cost (b : Bool) : sizeIR (plan b).code ≤ 24600 := by
  have n : ((fields b).map recoveryCount).sum ≤ 24518 := by cases b <;> decide +kernel
  have h := (patchShared_static 461).2.2.2.1
  change sizeIR (.seq (recoverList (fields b).zipIdx) (patchShared 461)) ≤ 24600
  rw [sizeIR,size_recoverList]
  have eq : ((fields b).zipIdx.map (fun x => recoveryCount x.1)) = (fields b).map recoveryCount := by
    change List.map (recoveryCount ∘ Prod.fst) _ = _
    rw [← List.map_map,List.zipIdx_map_fst]
  rw [eq]
  omega
attribute [local irreducible] fields
def marker : XIR := recoverWord (64*470+63) 1 rE
def body : XIR := .seq marker (.ite rE (plan true).code (plan false).code)
theorem branch_static (u v : XIR)
    (hu : WF u ∧ NoLoopT u ∧ hasOut u = false ∧ sizeIR u ≤ 24600 ∧ ∀ t, cost u t ≤ 72119)
    (hv : WF v ∧ NoLoopT v ∧ hasOut v = false ∧ sizeIR v ≤ 24600 ∧ ∀ t, cost v t ≤ 72119) :
    let q := XIR.seq marker (.ite rE u v)
    WF q ∧ NoLoopT q ∧ hasOut q = false ∧ sizeIR q ≤ 49300 ∧ ∀ t, cost q t ≤ 72200 := by
  dsimp only
  have h : WF marker ∧ NoLoopT marker ∧ hasOut marker = false ∧ sizeIR marker ≤ 90 := by
    exact ⟨recoverWord_wf _ _ _ (by decide),recoverWord_noLoop ..,by decide,by decide⟩
  obtain ⟨a,b,c,x,e⟩ := hu
  obtain ⟨f,g,d,y,j⟩ := hv
  refine ⟨⟨h.1,by simp [WF,a,f]⟩,⟨h.2.1,by simp [NoLoopT,b,g]⟩,?_,?_,?_⟩
  · simp [hasOut,h.2.2.1,c,d]
  · simp only [sizeIR]; omega
  · intro t
    have q : cost marker t ≤ 31 := recoverWord_cost ..
    have := e t
    have := j t
    simp only [cost]
    omega
theorem body_static : WF body ∧ NoLoopT body ∧ hasOut body = false ∧
    sizeIR body ≤ 49300 ∧ ∀ t, cost body t ≤ 72200 := by
  apply branch_static
  · obtain ⟨a,b,c,_,e⟩ := (plan true).resources
    exact ⟨a,b,c,plan_cost true,e⟩
  · obtain ⟨a,b,c,_,e⟩ := (plan false).resources
    exact ⟨a,b,c,plan_cost false,e⟩
theorem branch_sem (I : Array Word) (s : St) (q : Bool → XIR) (x : Nat)
    (test : rd (semXIR I marker s).M rE = 0 ↔ x = 0) :
    semXIR I (.seq marker (.ite rE (q true) (q false))) s =
      semXIR I (q (x != 0)) (semXIR I marker s) := by
  rw [semXIR_seq,semXIR_ite,if_congr test rfl rfl]
  cases x <;> rfl
theorem marker_sem (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) :
    let I := (extractorInput c p L).toArray
    let u := semXIR I marker s
    semXIR I body s = semXIR I (plan (short p)).code u := by
  let I := (extractorInput c p L).toArray
  let u := semXIR I marker s
  have eq : rd u.M rE = toWord (extractBitsNat p (64*470+63) 1) := by
    rw [show rd u.M rE = _ from recoverWord_reads I s (64*470+63) 1 hs (by decide)]
    unfold I
    rw [restored_slot_bits c p L hp _ _ (by decide)]
    simp only [inflateWord,ite_eq_right (by decide : (1:Nat) ≠ 65),ofLE_putLE64]
    apply BitVec.eq_of_toNat_eq
    simp [toWord]
  have low : extractBitsNat p (64*470+63) 1 < 2 ^ 64 := by
    unfold extractBitsNat; dsimp only; omega
  have test : toWord (extractBitsNat p (64*470+63) 1) = 0 ↔ extractBitsNat p (64*470+63) 1 = 0 := by
    constructor
    · intro h
      exact (toNat_toWord low).symm.trans (congrArg BitVec.toNat h)
    · intro h; rw [h]; rfl
  exact branch_sem I s (fun b => (plan b).code) (extractBitsNat p (64*470+63) 1) (by
    rw [show rd (semXIR I marker s).M rE = _ from eq]
    exact test)
theorem body_read (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 1757 ≤ s.M.size) :
    let v := semXIR (extractorInput c p L).toArray body s
    (∀ j < 1757, rd v.M (denseBase+j) = (packBytes (tape (bare p)).data.toList).getD j 0) ∧
    ∀ z, regs ≤ z → (z < denseBase ∨ denseBase + 1757 ≤ z) → rd v.M z = rd s.M z := by
  let I := (extractorInput c p L).toArray
  let u := semXIR I marker s
  have hu : Inv u.M := inv_sem I body_static.1.1 hs
  have zu : denseBase + 1757 ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  dsimp only
  rw [marker_sem c p L s hp hs,tape_bare p hp]
  exact ⟨fun _ h => plan_words c p L u hp hu zu h,fun z hr hn =>
    (plan_frame (short p) I u hu zu z hr hn).trans
      (hframeK I marker s (recoverWord_lo _ _) z hr)⟩
end Packed674.Columns14.PublicPrefix
end
section
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
theorem take_mod (xs : List UInt8) (n : Nat) :
    ofLE (xs.take n) = ofLE xs % 256^n := by
  by_cases h : n ≤ xs.length
  · exact (ofLE_take_mod _ _ h).symm
  · rw [List.take_of_length_le (by omega),Nat.mod_eq_of_lt
      ((ofLE_lt xs).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
theorem eight (p : Proof) (j : Nat) (h : 8*j ≤ p.size) :
    ofLE (eightBytes p (8*j)) = ofLE p.data.toList / 2^(64*j) % 2^64 := by
  rw [eightBytes,take_mod,← ofLE_drop_div _ _ (by simpa using h)]
  rw [show 256^(8*j) = (2:Nat)^(64*j) by
    rw [show 256 = (2:Nat)^8 by decide,← pow_mul,← Nat.mul_assoc]]
  rfl
theorem physical (c : Digest) (p : Proof) (L : Log) (j : Nat) (hj : 8*j < p.size) :
    ((extractorInput c p L).toArray.getD (5+j) 0).toNat =
      ofLE p.data.toList / 2^(64*j) % 2^64 := by
  rw [physical_word_bits c p L j (by omega),eight _ _ hj.le,toNat_toWord (Nat.mod_lt _ (by decide))]
theorem mix_limbs (v b s w : Nat) (hs : s < 64) (hw : w ≤ 64)
    (hi : 64 < s+w → b = v / 2^64 % 2^64) :
    (v % 2^64 / 2^s + b * 2^(64-s)) % 2^w = v / 2^s % 2^w := by
  have split : v / 2^s = v % 2^64 / 2^s + 2^(64-s) * (v / 2^64) := by
    conv_lhs => rw [← Nat.mod_add_div v (2^64),
      show (2:Nat)^64 = 2^s * 2^(64-s) by rw [← pow_add]; congr 1; omega]
    rw [mul_assoc,Nat.add_mul_div_left _ _ (by positivity)]
    rw [← pow_add,show s+(64-s)=64 by omega]
  rw [split,mul_comm b,Nat.add_mod,Nat.add_mod (v % 2^64 / 2^s) (2^(64-s)*(v / 2^64))]
  by_cases lo : s+w ≤ 64
  · have d : 2^w ∣ (2:Nat)^(64-s) := pow_dvd_pow _ (by omega)
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left d _),Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left d _)]
  · have d : 2^w ∣ (2:Nat)^64 := pow_dvd_pow _ hw
    rw [hi (by omega),Nat.mul_mod, Nat.mod_mod_of_dvd _ d,← Nat.mul_mod]
theorem restore_exact (c : Digest) (p : Proof) (L : Log) (i w : Nat)
    (pos : 0 < w) (hw : w ≤ 64) (fit : i+w ≤ 8*p.size) :
    restoredValue (extractorInput c p L).toArray i w =
      toWord (ofLE p.data.toList / 2^i % 2^w) := by
  let I := (extractorInput c p L).toArray
  let j := i/64
  let s := i%64
  let b := I.getD (5+j+1) 0
  let a := I.getD (5+j) 0
  let v := ofLE p.data.toList / 2^(64*j)
  have offset : 64*j+s = i := by unfold j s; omega
  have hs : s < 64 := Nat.mod_lt _ (by decide)
  have low : a.toNat = v % 2^64 := physical c p L j (by omega)
  have high (h : 64 < s+w) : b.toNat = v / 2^64 % 2^64 := by
    rw [show b = I.getD (5+(j+1)) 0 from rfl]
    unfold I v
    rw [physical c p L (j+1) (by omega),Nat.div_div_eq_div_mul,← pow_add,Nat.mul_succ]
  have join : (if s = 0 then a else (a >>> s) + (b <<< (64-s))).toNat =
      (v % 2^64 / 2^s + b.toNat * 2^(64-s)) % 2^64 := by
    split
    next hz => simp [hz,low,Nat.add_mul_mod_self_right]
    next =>
      rw [BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,low,
        Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_mod_mod]
  have d : 2^w ∣ (2:Nat)^64 := pow_dvd_pow _ hw
  have lim : 2^w ≤ (2:Nat)^64 := Nat.pow_le_pow_right (by decide) hw
  apply BitVec.eq_of_toNat_eq
  rw [restoredValue,ite_eq_right (by omega),ite_eq_right (by omega)]
  change ((if s = 0 then a else (a >>> s) + (b <<< (64-s))) &&& toWord (2^w-1)).toNat = _
  rw [BitVec.toNat_and,join,toNat_toWord (show 2^w-1 < 2^64 by omega),
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ d,mix_limbs _ _ _ _ hs hw high,
    toNat_toWord ((Nat.mod_lt _ (show 0 < 2^w by positivity)).trans_le lim)]
  unfold v
  rw [Nat.div_div_eq_div_mul,← pow_add,offset]
end Packed674.Columns14.PublicPrefix
end
section
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open _root_.Trial.Entry
set_option exponentiation.threshold 2048
def tail59 (p : Proof) := p.extract (p.size-59) p.size
theorem tail_size {p : Proof} (h : 19638 ≤ p.size) : (tail59 p).size = 59 := by
  rw [tail59,ByteArray.size_extract]; omega
theorem number_le (w : Proof) : _root_.Trial.number w = ofLE w.data.toList := by
  simp [_root_.Trial.number,ofLE]
theorem tail_number {p : Proof} (h : 19638 ≤ p.size) :
    _root_.Trial.number (tail59 p) = ofLE p.data.toList / 2^(8*(p.size-59)) := by
  rw [number_le,tail59,ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,
    List.take_of_length_le (by rw [List.length_drop,Array.length_toList,ByteArray.size_data])]
  rw [← ofLE_drop_div _ _ (by rw [Array.length_toList,ByteArray.size_data]; omega),pow_mul]
  rfl
theorem bytes_size (n x : Nat) : (_root_.Trial.bytes n x).size = n := by
  simp [_root_.Trial.bytes,ByteArray.size]
theorem bytes_cons (n x : Nat) : (_root_.Trial.bytes (n+1) x).data.toList =
    x.toUInt8 :: (_root_.Trial.bytes n (x / 256)).data.toList := by
  apply List.ext_getElem
  · simp [_root_.Trial.bytes]
  intro j hj hk
  cases j with
  | zero => simp [_root_.Trial.bytes]
  | succ j =>
    rw [List.getElem_cons_succ]
    simp only [Array.getElem_toList,_root_.Trial.bytes,Array.getElem_map,Array.getElem_range,
      Nat.shiftRight_eq_div_pow,Nat.mul_succ,pow_add,mul_comm (2^(8*j)),Nat.div_div_eq_div_mul]
    rfl
theorem bytes_le (n x : Nat) : ofLE (_root_.Trial.bytes n x).data.toList = x % 256^n := by
  induction n generalizing x with
  | zero => simp [_root_.Trial.bytes,ofLE,Nat.mod_one]
  | succ n ih =>
    rw [bytes_cons,ofLE_cons,ih,pow_succ',Nat.mod_mul]
    rfl
theorem pack_at (p : Proof) (j : Nat) (h : 8*j+8 ≤ p.size) :
    ((packBytes p.data.toList).getD j 0).toNat = ofLE p.data.toList / 2^(64*j) % 2^64 := by
  rw [alignedWord _ h]
  have e : (p.extract (8*j) (8*j+8)).data.toList = eightBytes p (8*j) := by
    rw [eightBytes,ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left]
  rw [e,eight _ _ (by omega),toNat_toWord (Nat.mod_lt _ (by decide))]
theorem bytes_at (x j : Nat) (h : j < 4) :
    ((packBytes (_root_.Trial.bytes 32 x).data.toList).getD j 0).toNat =
      x / 2^(64*j) % 2^64 := by
  rw [pack_at _ _ (by rw [bytes_size]; omega),bytes_le]
  interval_cases j <;> norm_num <;> omega
def startWord (i : Nat) := (if i < 4 then 0 else 236) + (if i%4 = 3 then 172 else 64*(i%4))
def startBits (i : Nat) := if i%4 = 2 then 44 else 64
theorem unpack_limb (v j : Nat) (h : j < 4) (second : Bool) :
    let i := if second then 4+j else j
    let x := if second then (_root_.Trial.unpack 20 20 v).2 else (_root_.Trial.unpack 20 20 v).1
    ((packBytes (_root_.Trial.bytes 32 x).data.toList).getD j 0).toNat =
      v / 2^(startWord i) % 2^(startBits i) := by
  dsimp only
  rw [bytes_at _ _ h]
  cases second <;> interval_cases j <;> norm_num [_root_.Trial.unpack,startWord,startBits] <;> omega
theorem suffix_extract (c : Digest) (p : Proof) (L : Log) (hp : 19638 ≤ p.size)
    (i w : Nat) (pos : 0 < w) (hw : w ≤ 64) (fit : i+w ≤ 472) :
    restoredValue (extractorInput c p L).toArray (8*(p.size-59)+i) w =
      toWord (_root_.Trial.number (tail59 p) / 2^i % 2^w) := by
  rw [restore_exact c p L _ _ pos hw (by omega),tail_number hp,Nat.div_div_eq_div_mul,← pow_add]
end Packed674.Columns14.PublicPrefix
end
