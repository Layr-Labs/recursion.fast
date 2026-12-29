import PrivatePrefix
import ColumnInputs
import ColumnProgram
import UnifiedCombined

/- Adapted from the TagInspect, TagScan, TagLocate, TagCopy, TagLoad and
TagTransport proofs in Layr-Labs/recursion.fast a43c1c28. For 101 elements,
the payload occupies 202 words. The four answer words start at offset 207,
including a length word and the four-word chain digest. -/

/- The 15/12/9 opening moves the middle high block and the final root
back one row. Specialize the tape reads from ColumnInputs to this layout.
The extra middle row restores the final polynomial to offset 13752. -/
namespace Packed674.Columns14.JointInput
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle LeanVM.Parameters Lvm.Nb
open Machine
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

/-- Offsets in the original serialized proof. The expanded transcript has
a different front and is used only to replay Fiat–Shamir challenges. -/
def rootOffset : Fin 3 → Nat | 0 => 3768 | 1 => 4840 | 2 => 9712
def highOffset : Fin 3 → Nat | 0 => 4776 | 1 => 9648 | 2 => 13752
def highCount (l : Fin 3) : Nat := if l = 2 then 101 else 4

def readRoot (l : Fin 3) : XIR :=
  cpsIR (tapeRange (rootOffset l/8) (headerAddr l+1) 4)

theorem readRoot_static (l : Fin 3) (t : Nat) :
    SafeStage (readRoot l) ∧ hasOut (readRoot l) = false ∧
    sizeIR (readRoot l) ≤ 88 ∧ cost (readRoot l) t ≤ 88 := by
  refine ⟨⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩,
    hasOut_cpsIR _,(sizeIR_cpsIR _).trans ?_,(cost_cpsIR t _).trans ?_⟩ <;>
    simp only [tapeRange,List.length_map,List.length_range] <;> decide

theorem readRoot_sem (l : Fin 3) (c : Digest) (u : Packed674.Wire.Cursor) (L : Log)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (len : u.k+32 ≤ u.pi.size) (off : u.k = rootOffset l) :
    let t := semXIR (crTape c u.pi L) (readRoot l) s
    X.Inv t.M ∧ storedRoot l t.M = Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u) ∧
      ∀ z, regs ≤ z → (z ≤ headerAddr l ∨ headerAddr l+5 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,out,frame⟩ := tapeRange_sem (crTape c u.pi L) s hs (rootOffset l/8) (headerAddr l+1)
    4 (by fin_cases l <;> decide) (le_trans (by fin_cases l <;> decide) hz)
    (by fin_cases l <;> decide) (by fin_cases l <;> decide)
  refine ⟨inv,?_,fun z hz' h => frame z hz' (by omega)⟩
  let t := semXIR (crTape c u.pi L) (readRoot l) s
  have get (i : Nat) (hi : i < 4) : rd t.M (headerAddr l+1+i) =
      (Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u)).getD i 0 := by
    refine (out i hi).trans ?_
    rw [seed_digest u len,← off]
    exact tape_digest (by rw [off]; fin_cases l <;> decide) len le_rfl hi
  have size : (Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u)).length = 4 := by
    rw [Multiproof.TruncatedMerkle.lanes,packBytes_length,Vector.length_toList]
  change storedRoot l t.M = _
  rw [storedRoot,get 0 (by decide),get 1 (by decide),get 2 (by decide),get 3 (by decide)]
  generalize Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u) = xs at *
  match xs with
  | [_,_,_,_] => rfl
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at size

def readHighRaw (l : Fin 3) : XIR :=
  cpsIR (tapeRange (highOffset l/8) (highBase l) (2*highCount l))

theorem readHighRaw_static (l : Fin 3) (t : Nat) :
    SafeStage (readHighRaw l) ∧ hasOut (readHighRaw l) = false ∧
    sizeIR (readHighRaw l) ≤ 5548 ∧ cost (readHighRaw l) t ≤ 5548 := by
  refine ⟨⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩,
    hasOut_cpsIR _,(sizeIR_cpsIR _).trans ?_,(cost_cpsIR t _).trans ?_⟩ <;>
    simp only [tapeRange,List.length_map,List.length_range] <;> fin_cases l <;> decide

theorem readHighRaw_sem (l : Fin 3) (c : Digest) (pi : Proof) (L : Log)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (len : highOffset l + 16 * highCount l ≤ pi.size) :
    let t := semXIR (crTape c pi L) (readHighRaw l) s
    X.Inv t.M ∧ (∀ i < highCount l, rdE2 t.M (highBase l+2*i) =
      (readE pi (highOffset l+16*i)).toE2) ∧
      ∀ z, regs ≤ z → (z < highBase l ∨ highBase l+2*highCount l ≤ z) → rd t.M z = rd s.M z := by
  have room : highBase l + 2*highCount l ≤ XB.mem6B := by fin_cases l <;> decide
  have align : highOffset l % 8 = 0 := by fin_cases l <;> decide
  obtain ⟨inv,out,frame⟩ := tapeRange_sem (crTape c pi L) s hs (highOffset l/8) (highBase l)
    (2*highCount l) (by fin_cases l <;> decide) (room.trans hz) (room.trans (by decide))
    (by fin_cases l <;> decide)
  refine ⟨inv,?_,frame⟩
  intro i hi
  unfold readHighRaw Lvm6.X.rdE2 rdK
  rw [Nat.add_assoc (highBase l),out _ (by omega),out _ (by omega),
    Nat.add_assoc 5,Nat.add_assoc 5,input_limb _ _ _ _ (by omega),input_limb _ _ _ _ (by omega),
    show 8*(highOffset l/8+2*i) = highOffset l+16*i by omega,
    show 8*(highOffset l/8+(2*i+1)) = highOffset l+16*i+8 by omega]
  rfl

/-- The original 8-word load is followed by the same conditional repair
as the dense prefix, but only for the first high block. -/
def repairIndex : Nat := highBase 0 + 6 - denseBase

def readHigh (l : Fin 3) : XIR :=
  if l = 0 then .seq (readHighRaw l) (PrivatePrefix.repair repairIndex)
  else readHighRaw l

def highDatum (π : Proof) (l : Fin 3) (i : Nat) : FE2 :=
  if l = 0 ∧ PrivatePrefix.literalFlag π ≠ 0 ∧ i = 3 then 0
  else readE π (highOffset l + 16*i)

theorem readHigh_static (l : Fin 3) (t : Nat) :
    SafeStage (readHigh l) ∧ hasOut (readHigh l) = false ∧
    sizeIR (readHigh l) ≤ 5548 ∧ cost (readHigh l) t ≤ 5548 := by
  unfold readHigh
  split
  · rename_i h
    subst l
    obtain ⟨wf,nl,out,sz,co⟩ := PrivatePrefix.repair_static repairIndex
    have safe : SafeStage (PrivatePrefix.repair repairIndex) :=
      ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
    obtain ⟨ok,ho,_,_⟩ := readHighRaw_static 0 t
    have small : sizeIR (readHighRaw 0) ≤ 500 ∧ cost (readHighRaw 0) t ≤ 500 := by
      refine ⟨(sizeIR_cpsIR _).trans ?_,(cost_cpsIR t _).trans ?_⟩ <;>
        simp only [tapeRange,List.length_map,List.length_range] <;> decide
    specialize co t
    refine ⟨ok.seq safe,by simp only [hasOut,out,ho,Bool.or_self],?_,?_⟩
    · rw [sizeIR]; omega
    · rw [cost]; omega
  · exact readHighRaw_static l t

theorem readHigh_sem (l : Fin 3) (c : Digest) (pi : Proof) (L : Log)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (len : highOffset l + 16 * highCount l ≤ pi.size) (room : 19638 ≤ pi.size) :
    let t := semXIR (crTape c pi L) (readHigh l) s
    X.Inv t.M ∧ (∀ i < highCount l, rdE2 t.M (highBase l+2*i) =
      (highDatum pi l i).toE2) ∧
      ∀ z, regs ≤ z → (z < highBase l ∨ highBase l+2*highCount l ≤ z) → rd t.M z = rd s.M z := by
  dsimp only
  unfold readHigh
  split
  · rename_i h
    subst l
    let u := semXIR (crTape c pi L) (readHighRaw 0) s
    obtain ⟨inv,out,frame⟩ := readHighRaw_sem 0 c pi L s hs hz len
    have fit : denseBase+repairIndex+1 < u.M.size := by
      unfold u
      rw [size_sem]
      exact lt_of_lt_of_le (by decide) hz
    have post := PrivatePrefix.repair_read c pi L u repairIndex room inv fit (by decide)
    have pos : denseBase + repairIndex = highBase 0 + 6 := by decide
    rw [pos] at post
    have low : regs ≤ highBase 0 := by decide
    rw [semXIR_seq]
    refine ⟨inv_sem _ (PrivatePrefix.repair_static _).1 inv,?_,?_⟩
    · intro i hi
      have raw := out i hi
      change rdE2 (semXIR (extractorInput c pi L).toArray
        (PrivatePrefix.repair repairIndex) u).M (highBase 0+2*i) = _
      change rdE2 u.M (highBase 0+2*i) = _ at raw
      by_cases fix : PrivatePrefix.literalFlag pi ≠ 0 ∧ i = 3
      · obtain ⟨hf,rfl⟩ := fix
        rw [highDatum,ite_eq_left ⟨rfl,hf,rfl⟩]
        unfold Lvm6.X.rdE2 rdK
        rw [post _ (by omega),post _ (by omega),
            ite_eq_left ⟨hf,.inl rfl⟩,ite_eq_left ⟨hf,.inr rfl⟩]
        rfl
      · rw [highDatum,ite_eq_right (fun h => fix h.2),← raw]
        unfold Lvm6.X.rdE2 rdK
        rw [post _ (by omega),post _ (by omega),
            ite_eq_right (fun h => fix ⟨h.1,by rcases h.2 with h | h <;> omega⟩),
            ite_eq_right (fun h => fix ⟨h.1,by rcases h.2 with h | h <;> omega⟩)]
    · intro z hr hn
      have hc : highCount 0 = 4 := by decide
      exact (post z hr).trans ((ite_eq_right (by omega)).trans (frame z hr hn))
  · rename_i h
    simpa only [highDatum,h,false_and,↓reduceIte] using readHighRaw_sem l c pi L s hs hz len

structure HighBytes (l : Fin 3) (pi : Proof) (p : Array FE2) : Prop where
  len : highOffset l + 16 * highCount l ≤ pi.size
  room : 19638 ≤ pi.size
  data : ∀ i < highCount l, (highDatum pi l i).toE2 = highE p i

theorem HighBytes.read {l : Fin 3} {pi : Proof} {p : Array FE2} (h : HighBytes l pi p)
    (c : Digest) (L : Log) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c pi L) (readHigh l) s
    X.Inv t.M ∧ (∀ i < highCount l, rdE2 t.M (highBase l+2*i) = highE p i) ∧
      ∀ z, regs ≤ z → (z < highBase l ∨ highBase l+2*highCount l ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,out,frame⟩ := readHigh_sem l c pi L s hs hz h.len h.room
  exact ⟨inv,fun i hi => (out i hi).trans (h.data i hi),frame⟩

open Packed674.Wire
structure RootBytes (l : Fin 3) (pi : Proof) (root : Digest) : Prop where
  bytes : ∃ u : Cursor, u.pi = pi ∧ u.k = rootOffset l ∧ u.k+32 ≤ u.pi.size ∧ seedRoot u = root
variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}

theorem RootBytes.read (h : RootBytes k pi root) (s : St) (hs : X.Inv s.M)
    (pre : BeforeRoot k r s.M) :
    let t := semXIR (crTape c pi L) (readRoot k) s
    X.Inv t.M ∧ Staged k r root t.M ∧
      ∀ a, regs ≤ a → (a ≤ headerAddr k ∨ headerAddr k+5 ≤ a) → rd t.M a = rd s.M a := by
  obtain ⟨u,rfl,off,len,rfl⟩ := h.bytes
  obtain ⟨inv,out,frame⟩ := readRoot_sem k c u L s hs pre.mem len off
  have far : headerAddr k+5 ≤ XB.mem6B := by fin_cases k <;> decide
  refine ⟨inv,⟨by rw [size_sem]; exact pre.mem,pre.base,pre.slot,?_,?_,
    (frame _ (header_bounds k).2.2.2 (.inl le_rfl)).trans pre.sep,out⟩,frame⟩
  · exact (frame r.slot r.hs (by rw [pre.slot]; fin_cases k <;> decide)).trans pre.ptr
  · intro a ha
    exact (frame _ (r.hb.trans (Nat.le_add_right ..)) (.inr (by rw [pre.base]; omega))).trans
      (pre.index a ha)

end Packed674.Columns14.JointInput

section
/- Recover the tape address of the last polynomial. The token on the proof tape
   is the existing full answer to the 32+1616 byte commitment query. -/
namespace Packed674.Machine.PolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def ticketWord : Nat := (Packed674.Columns14.JointInput.highOffset 2 + 1024) / 8 + 5

def checkLength : XIR :=
  .seq (.input 210 209) (.blk [.const 212 (toWord 1648), .op .xor 212 210 212])

def lane (i : Nat) : XIR :=
  .seq (.blk [.const 210 (toWord (207+i)), .op .add 210 209 210])
    (.seq (.input 210 210) (.seq (readAt 211 (ticketWord+i))
      (.blk [.op .xor 210 210 211, .op .or 212 212 210])))

def check : Nat → XIR
  | 0 => checkLength
  | n+1 => .seq (check n) (lane n)

def saveAddr : XIR :=
  .ite 212 (.blk []) (.blk [.const 221 (toWord 5), .op .add 221 209 221])

def visit : XIR := .seq (check 4) saveAddr

theorem visit_static : WF visit ∧ Lo visit ∧ NoLoopT visit ∧
    ¬ Writes visit 207 ∧ ¬ Writes visit 209 ∧ hasOut visit = false ∧
    sizeIR visit = 67 ∧ ∀ t, cost visit t = 66 := by
  simp [visit,check,checkLength,lane,saveAddr,readAt,WF,Lo,NoLoopT,Writes,hasOut,
    sizeIR,cost,blkSteps,Prim.dst,regs,rA]

def pass (I : Array Word) (p n : Nat) : Prop :=
  I.getD (toWord p).toNat 0 = toWord 1648 ∧
  ∀ i < n, I.getD (toWord (p+(207+i))).toNat 0 = I.getD (ticketWord+i) 0

theorem check_static (n : Nat) : WF (check n) ∧
    ¬ Writes (check n) 209 ∧ ¬ Writes (check n) 221 := by
  induction n with
  | zero => simp [check,checkLength,WF,Writes,Prim.dst]
  | succ n ih =>
    simp [check,lane,readAt,WF,Writes,Prim.dst,rA,ih.1,ih.2.1,ih.2.2]

theorem lane_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    {p : Nat} (hp : rd s.M 209 = toWord p) {i : Nat} (hi : i < 4) :
    rd (semXIR I (lane i) s).M 212 = 0 ↔ rd s.M 212 = 0 ∧
      I.getD (toWord (p+(207+i))).toNat 0 = I.getD (ticketWord+i) 0 := by
  let a : List Prim := [.const 210 (toWord (207+i)), .op .add 210 209 210]
  let u := semXIR I (.blk a) s
  let v := semXIR I (.input 210 210) u
  have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs
  have hv : regs ≤ v.M.size := by unfold v; rw [size_sem]; exact hu
  have hv' : rd v.M = upd (rd u.M) 210 (I.getD (rd u.M 210).toNat 0) := by
    change rd (Prim.run u.M (.const 210 (I.getD (rd u.M 210).toNat 0))) = _
    exact rd_run_kcStep u.M (.const 210 (I.getD (rd u.M 210).toNat 0)) (by simp [Prim.dst]; unfold regs at hu; omega)
  have ha : ticketWord+i < 2^64 := by
    have : ticketWord = 1852 := by decide
    omega
  obtain ⟨e,_,z⟩ := kc_readAt I v hv (d := 211) (by decide) ha
  rw [lane,semXIR_seq,semXIR_seq,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ z,e,hv']
  unfold u
  rw [kc_blk_rd (by simp [a,Prim.dst]) I s hs]
  simp [a,kcEval,kcStep,upd,rA,XOp.eval,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,hp,toWord_add]

theorem check_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 209 = toWord p) {n : Nat} (hn : n ≤ 4) :
    rd (semXIR I (check n) s).M 212 = 0 ↔ pass I p n := by
  induction n with
  | zero =>
    let u := semXIR I (.input 210 209) s
    have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs.1
    have he : rd u.M = upd (rd s.M) 210 (I.getD (toWord p).toNat 0) := by
      rw [← hp]
      change rd (Prim.run s.M (.const 210 (I.getD (rd s.M 209).toNat 0))) = _
      exact rd_run_kcStep s.M (.const 210 (I.getD (rd s.M 209).toNat 0)) (by simp [Prim.dst]; exact lt_of_lt_of_le (by decide : 210 < regs) hs.1)
    rw [check,checkLength,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ hu,he]
    simp [pass,kcEval,kcStep,upd,XOp.eval,BitVec.xor_eq_zero_iff]
  | succ i ih =>
    obtain ⟨wf,nw,_⟩ := check_static i
    have e := (frame I _ s wf hs 209 (by decide) nw).trans hp
    rw [check,semXIR_seq,lane_sem I _ (inv_sem I wf hs).1 e hn,ih (by omega)]
    simp only [pass,Nat.forall_lt_succ_right,and_assoc]

theorem visit_sem (I : Array Word) (s : St) (hs : Inv s.M)
    {p : Nat} (hp : rd s.M 209 = toWord p) :
    let t := semXIR I visit s
    (pass I p 4 → rd t.M 221 = toWord (p+5)) ∧ (¬ pass I p 4 → rd t.M 221 = rd s.M 221) := by
  let u := semXIR I (check 4) s
  obtain ⟨wf,nw,nx⟩ := check_static 4
  have e := (frame I _ s wf hs 209 (by decide) nw).trans hp
  have z := (inv_sem I wf hs).1
  have h := check_sem I s hs hp (n := 4) le_rfl
  dsimp only [visit,saveAddr,semXIR_seq]
  rw [semXIR]
  constructor
  · intro ok
    rw [ite_eq_left (h.mpr ok),kc_blk_rd (by simp [Prim.dst]) I _ z]
    simp [kcEval,kcStep,upd,XOp.eval,e,toWord_add]
  · intro no
    rw [ite_eq_right (mt h.mp no)]
    have fr := frame I (check 4) s wf hs 221 (by decide) nx
    have nop (w : St) : semXIR I (.blk []) w = w := rfl
    rw [nop]
    exact fr

end Packed674.Machine.PolyLog
end

section
namespace Packed674.Machine.PolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def carries (I : Array Word) (d : Digest) : Prop :=
  ∀ i < 4, I.getD (ticketWord+i) 0 = (packBytes d.toList).getD i 0

theorem carries_unique (I : Array Word) {a b : Digest} (ha : carries I a)
    (hb : carries I b) : a = b := by
  apply packBytes_digest_inj
  have hlen (d : Digest) : (packBytes d.toList).length = 4 := by
    rw [packBytes_length,Vector.length_toList]
  apply List.ext_getElem ((hlen a).trans (hlen b).symm)
  intro i h g
  have hi : i < 4 := h.trans_eq (hlen _)
  rw [← List.getD_eq_getElem _ 0,← List.getD_eq_getElem _ 0,← ha _ hi,← hb _ hi]

def pos (π : Proof) (L : Log) (k : Nat) := posL π.size + 1 + entryOff L k

theorem room (c : Digest) (π : Proof) (L : Log) {k : Nat} (hk : k < L.length)
    (ht : (extractorInput c π L).length ≤ 2^64) :
    pos π L k + 5 + (L[k].1.size+7)/8 ≤ 2^64 := by
  have he := tape_entries_end4 c π L (pL := posL π.size) rfl
  have hd : entryOff L (k+1) ≤ entryOff L L.length := by
    rw [entryOff_length]; exact entryOff_le_sum L (k+1)
  rw [entryOff_succ L hk,qWords] at hd
  unfold pos
  omega

theorem check_log (c : Digest) (π : Proof) (L : Log) {k : Nat} (hk : k < L.length)
    (hq : L[k].1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64) :
    pass (crTape c π L) (pos π L k) 4 ↔ L[k].1.size = 1648 ∧ carries (crTape c π L) L[k].2 := by
  have bd := room c π L hk ht
  let a := pos π L k
  have eq : (crTape c π L).getD a 0 = toWord L[k].1.size :=
    (getD_toArray _ _).trans (tape_entry4 c π L (pL := posL π.size) rfl hk)
  have word (h : L[k].1.size = 1648) (i : Nat) (hi : i < 4) :
      (crTape c π L).getD (toWord (a+(207+i))).toNat 0 = (packBytes L[k].2.toList).getD i 0 := by
    rw [toNat_toWord (by unfold a; omega),
      show a+(207+i) = posL π.size + 1 + entryOff L k + 1 + (L[k].1.size+7)/8+i by
        unfold a pos; omega,crTape,getD_toArray,tape_answer4 c π L (pL := posL π.size) rfl hk hi]
  rw [pass,toNat_toWord (by omega),eq]
  constructor
  · rintro ⟨hs,h⟩
    have e := congrArg BitVec.toNat hs
    rw [toNat_toWord hq,toNat_toWord (by decide)] at e
    exact ⟨e,fun i hi => (h i hi).symm.trans (word e i hi)⟩
  · rintro ⟨e,h⟩
    exact ⟨congrArg toWord e,fun i hi => (word e i hi).trans (h i hi).symm⟩

def step : XIR := .seq visit (DomainLog.skip 5)
def scan : XIR := .seq DomainLog.start (.loopT 207 206 ⟨0,1,5⟩ step)

theorem step_static : WF step ∧ Lo step ∧ NoLoopT step ∧ ¬ Writes step 207 ∧
    hasOut step = false ∧ sizeIR step = 89 ∧ ∀ t, cost step t = 88 := by
  obtain ⟨hw,hl,hn,hx,ho,hz,hc⟩ := DomainLog.skip_static 5
  obtain ⟨vw,vl,vn,vx,_,vo,vz,vc⟩ := visit_static
  simp [step,WF,Lo,NoLoopT,Writes,hasOut,sizeIR,cost,hw,hl,hn,hx,ho,hz,hc,vw,vl,vn,vx,vo,vz,vc]

theorem scan_static : WF scan ∧ hasOut scan = false ∧
    sizeIR scan = 122 ∧ ∀ t, cost scan t = 31 + (t/5)*91 := by
  obtain ⟨hw,_,_,ho,hz,hc⟩ := DomainLog.start_static
  obtain ⟨vw,_,_,vx,vo,vz,vc⟩ := step_static
  simp [scan,WF,hasOut,sizeIR,cost,Aff.eval,regs,cTmp,hw,ho,hz,hc,vw,vx,vo,vz,vc]
  omega

theorem safe : SafeStage scan := by
  refine ⟨scan_static.1,?_⟩
  intro c π L s hp _ ht hs _
  obtain ⟨hc,hl⟩ := DomainLog.count_sem c π L s hs (lt_of_le_of_lt hp (by unfold outCap; decide)) ht
  rw [scan,BoundsOk,BoundsOk]
  exact ⟨boundsOk_of_noLoopT' DomainLog.start_static.2.2.1 s,
    by simpa [Aff.eval] using le_trans (le_of_eq hc) hl,
    fun _ _ => boundsOk_of_noLoopT' step_static.2.2.1 _⟩

theorem step_sem (c : Digest) (π : Proof) (L : Log) {k : Nat} (hk : k < L.length)
    (hq : L[k].1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (pos π L k)) :
    let t := semXIR (crTape c π L) step s
    rd t.M 209 = toWord (pos π L (k+1)) ∧
    (pass (crTape c π L) (pos π L k) 4 → rd t.M 221 = toWord (pos π L k + 5)) ∧
    (¬ pass (crTape c π L) (pos π L k) 4 → rd t.M 221 = rd s.M 221) := by
  let I := crTape c π L
  let v := semXIR I visit s
  have hv : Inv v.M := inv_sem I visit_static.1 hs
  have hp' := (frame I _ s visit_static.1 hs 209 (by decide) visit_static.2.2.2.2.1).trans hp
  have hx : ¬ Writes (DomainLog.skip 5) 221 := by
    simp [DomainLog.skip,DomainLog.bump,ceil8Ps,rKc,rT2,Writes,Prim.dst]
  have bd := room c π L hk ht
  have hq' : I.getD (pos π L k) 0 = toWord L[k].1.size :=
    (getD_toArray _ _).trans (tape_entry4 c π L (pL := posL π.size) rfl hk)
  dsimp only [step,semXIR_seq]
  constructor
  · rw [DomainLog.skip_sem I v hv 5 hp' (by omega) hq' hq,pos,pos,entryOff_succ L hk,qWords]
    exact congrArg toWord (by omega)
  · rw [frame I _ v (DomainLog.skip_static 5).1 hv 221 (by decide) hx]
    exact visit_sem I s hs hp

end Packed674.Machine.PolyLog
end

section
namespace Packed674.Machine.PolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def occurs (c : Digest) (π : Proof) (L : Log) (j : Fin L.length) : Prop :=
  ∀ (k : Nat), k < L.length → (pass (crTape c π L) (pos π L k) 4 ↔ k = j.val)

theorem occurs_of_unique (c : Digest) (π : Proof) (L : Log) (j : Fin L.length)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (len : L[j.val].1.size = 1648) (tag : carries (crTape c π L) L[j.val].2)
    (nd : (L.map Prod.snd).Nodup) : occurs c π L j := by
  intro k hk
  rw [check_log c π L hk (hq _ (List.getElem_mem hk)) ht]
  constructor
  · rintro ⟨_,hit⟩
    have eq := carries_unique _ hit tag
    have h := List.nodup_iff_injective_get.mp nd
    let i : Fin (L.map Prod.snd).length := ⟨k,by simpa using hk⟩
    let a : Fin (L.map Prod.snd).length := ⟨j.val,by simp⟩
    exact congrArg Fin.val (h (a₁ := i) (a₂ := a) (by simpa [i,a] using eq))
  · rintro rfl
    exact ⟨len,tag⟩

theorem prefix_sem (c : Digest) (π : Proof) (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (posL π.size + 1))
    (j : Fin L.length) (ho : occurs c π L j) (k : Nat) (hk : k ≤ L.length) :
    let t := iterL (semXIR (crTape c π L) step) 207 k s
    rd t.M 209 = toWord (pos π L k) ∧
    (j.val < k → rd t.M 221 = toWord (pos π L j.val + 5)) := by
  let I := crTape c π L
  induction k with
  | zero => simpa [iterL,pos,entryOff] using hp
  | succ k ih =>
    let t := iterL (semXIR I step) 207 k s
    have hi : Inv t.M := iterL_inv (by decide)
      (fun _ h => inv_sem I step_static.1 h) k s hs
    obtain ⟨hc,hr⟩ := ih (by omega)
    have hlt : k < L.length := hk
    obtain ⟨hc',yes,no⟩ := step_sem c π L hlt (hq _ (List.getElem_mem hlt)) ht t hi hc
    dsimp only
    rw [iterL_succ',rd_decS (by decide),rd_decS (by decide)]
    refine ⟨hc',fun hj => ?_⟩
    by_cases eq : k = j.val
    · exact (yes ((ho k hlt).mpr eq)).trans (by rw [eq])
    · exact (no (mt (ho k hlt).mp eq)).trans (hr (by omega))

def enter (u : St) : St := ⟨entryT 207 206 u.M,u.o⟩

private theorem run_loop (I : Array Word) (s : St) (a b : XIR) (n : Nat)
    (h : (rd (entryT 207 206 (semXIR I a s).M) 207).toNat = n) :
    semXIR I (.seq a (.loopT 207 206 ⟨0,1,5⟩ b)) s =
    iterL (semXIR I b) 207 n (enter (semXIR I a s)) := by
  subst n
  rfl

attribute [local irreducible] step DomainLog.start
set_option maxHeartbeats 400000 in
theorem scan_sem (c : Digest) (π : Proof) (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (hp : π.size < 2^64) (s : St) (hs : Inv s.M) (j : Fin L.length) (ho : occurs c π L j) :
    let t := semXIR (crTape c π L) scan s
    Inv t.M ∧ rd t.M 221 = toWord (pos π L j.val + 5) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let v := semXIR I DomainLog.start s
  let w := enter v
  have hv : Inv v.M := inv_sem I DomainLog.start_static.1 hs
  have hw : Inv w.M := inv_of_frame hv (size_entryT 207 206 v.M) (fun i hi => entryT_frame (c := 207) (n := 206) v.M (by omega))
  have hc : rd w.M 209 = toWord (posL π.size + 1) :=
    (entryT_frame (n := 206) v.M (by decide : 207 ≠ 209)).trans (DomainLog.start_sem c π L s hs hp ht).1
  have n := (DomainLog.count_sem c π L s hs hp ht).1
  dsimp only
  refine ⟨inv_sem I scan_static.1 hs,?_⟩
  rw [scan,run_loop I s DomainLog.start step L.length n]
  refine ⟨(prefix_sem c π L hq ht w hw hc j ho L.length le_rfl).2 j.isLt,?_⟩
  intro z hz
  have low : z ≠ 207 := by unfold regs at hz; omega
  have e := iterL_frame (f := semXIR I step) (by decide : 4 ≤ 207) low (fun _ h => inv_sem I step_static.1 h)
    (fun x _ => hframe I step x step_static.2.1 z hz) L.length w hw
  exact e.trans ((entryT_frame (n := 206) v.M low.symm).trans
    (hframe I DomainLog.start s DomainLog.start_static.2.1 z hz))

end Packed674.Machine.PolyLog
end

section
/- From word 221, copy the polynomial after the preceding transcript digest.
   The source and destination are disjoint address spaces. -/
namespace Packed674.Machine.PolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def addr (i : Nat) : List Prim :=
  [.const 222 (toWord i), .op .add 222 221 222, .const 223 (toWord (highBase 2+i))]

def copyOne (i : Nat) : XIR :=
  .seq (.blk (addr i)) (.seq (.input 222 222) (.store 223 222))

def copy : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (copy n) (copyOne n)

theorem copy_static (n : Nat) : WF (copy n) ∧ NoLoopT (copy n) ∧ ¬ Writes (copy n) 221 ∧
    hasOut (copy n) = false ∧ sizeIR (copy n) = 1+14*n ∧ ∀ t, cost (copy n) t = 1+13*n := by
  induction n with
  | zero => simp [copy,WF,NoLoopT,Writes,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨w,nl,nw,o,z,c⟩ := ih
    simp [copy,copyOne,addr,WF,NoLoopT,Writes,hasOut,sizeIR,cost,blkSteps,cTmp,Prim.dst,w,nl,nw,o,z,c]
    omega

theorem copyOne_sem (I : Array Word) (s : St) (hs : Inv s.M) (i src : Nat)
    (hp : rd s.M 221 = toWord src)
    (top : highBase 2+i < s.M.size) (big : highBase 2+i < 2^64) (small : src+i < 2^64) :
    let t := semXIR I (copyOne i) s
    rd t.M (highBase 2+i) = I.getD (src+i) 0 ∧
    ∀ z, regs ≤ z → z ≠ highBase 2+i → rd t.M z = rd s.M z := by
  let u := semXIR I (.blk (addr i)) s
  let v := semXIR I (.input 222 222) u
  have hu : Inv u.M := inv_sem I (by simp [WF,addr,Prim.dst]) hs
  have hv : Inv v.M := inv_sem I (by simp [WF]) hu
  have e : rd u.M 222 = toWord (src+i) ∧ rd u.M 223 = toWord (highBase 2+i) := by
    unfold u
    rw [kc_blk_rd (by simp [addr,Prim.dst]) I s hs.1]
    simp [addr,kcEval,kcStep,upd,XOp.eval,hp,toWord_add]
  have he : rd v.M = upd (rd u.M) 222 (I.getD (src+i) 0) := by
    change rd (Prim.run u.M (.const 222 (I.getD (rd u.M 222).toNat 0))) = _
    rw [e.1,toNat_toWord small]
    exact rd_run_kcStep u.M (.const 222 _) (lt_of_lt_of_le (by decide : 222 < regs) hu.1)
  have haddr : rd v.M 223 = toWord (highBase 2+i) := by rw [he]; simp [upd,e.2]
  have low : regs ≤ highBase 2+i := (by decide : regs ≤ highBase 2).trans (Nat.le_add_right ..)
  obtain ⟨write,keep,_⟩ := store_sem I v hv (by decide : 223 ≠ cTmp)
    (by decide : 222 ≠ cTmp) haddr low big (by simpa only [v,u,size_sem] using top)
  dsimp only [copyOne,semXIR_seq]
  refine ⟨write.trans (by rw [he]; simp [upd]),?_⟩
  intro z hz ne
  rw [keep _ ne (by unfold regs at hz; unfold cTmp;omega)]
  exact hframe I (.seq (.blk (addr i)) (.input 222 222)) s
    (by simp [Lo,addr,Prim.dst,regs]) z hz

theorem copy_sem (I : Array Word) (s : St) (hs : Inv s.M) (src : Nat)
    (hp : rd s.M 221 = toWord src) (n : Nat)
    (top : highBase 2+n ≤ s.M.size) (big : highBase 2+n ≤ 2^64) (small : src+n ≤ 2^64) :
    let t := semXIR I (copy n) s
    Inv t.M ∧ (∀ i < n, rd t.M (highBase 2+i) = I.getD (src+i) 0) ∧
    ∀ z, regs ≤ z → (z < highBase 2 ∨ highBase 2+n ≤ z) → rd t.M z = rd s.M z := by
  have low : regs ≤ highBase 2 := by decide
  induction n with
  | zero => exact ⟨hs,by simp,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨hu,old,rest⟩ := ih (by omega) (by omega) (by omega)
    let u := semXIR I (copy n) s
    have ptr := (frame I _ s (copy_static n).1 hs 221 (by decide) (copy_static n).2.2.1).trans hp
    obtain ⟨write,keep⟩ := copyOne_sem I u hu n src ptr (by unfold u;rw [size_sem];omega)
      (by omega) (by omega)
    refine ⟨inv_sem I (copy_static (n+1)).1 hs,?_,?_⟩
    · intro i hi
      rw [copy,semXIR_seq]
      by_cases h : i = n
      · subst i;exact write
      · exact (keep _ (by omega) (by omega)).trans (old i (by omega))
    · intro z hz range
      rw [copy,semXIR_seq]
      exact (keep z hz (by omega)).trans (rest z hz (by omega))

end Packed674.Machine.PolyLog
end

section
namespace Packed674.Machine.PolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

open Lvm.Bip LeanVM.Parameters

def tokenAt := Packed674.Columns14.JointInput.highOffset 2 + 1024

theorem token_word (π : Proof) (c : Digest) (L : Log) (d : Digest)
    (ok : tokenAt + 32 ≤ π.size) (eq : π.extract tokenAt (tokenAt+32) = ⟨d.toArray⟩) :
    carries (crTape c π L) d := by
  intro i hi
  have al : tokenAt % 8 = 0 := by decide
  have loc : ticketWord+i = 5+(tokenAt/8+i) := by unfold ticketWord tokenAt;omega
  rw [loc,input_limb _ _ _ _ (by omega),
    show 8*(tokenAt/8+i) = tokenAt+8*i by omega,← little_slice π _ _ (8*i) ok (by omega),eq]
  have len : 8*i+8 ≤ (ByteArray.mk d.toArray).size := by
    change 8*i+8 ≤ d.toArray.size
    rw [d.size_toArray]; omega
  rw [Layer.row_le _ _ len,DomainLog.le8 _ _ len,cr_pk_getD']
  rfl

theorem query_limb (c : Digest) (π : Proof) (L : Log) (j : Fin L.length)
    (len : L[j.val].1.size = 1648) (i : Nat) (hi : i < 202) :
    (crTape c π L).getD (pos π L j.val+5+i) 0 = toWord (Layer.little L[j.val].1 (32+8*i) 8) := by
  have room : 32+8*i+8 ≤ L[j.val].1.size := by omega
  rw [show pos π L j.val+5+i = posL π.size+1+entryOff L j.val+1+(4+i) by unfold pos;omega,
    crTape,getD_toArray,tape_query4 c π L (pL := posL π.size) rfl j.isLt (by omega),
    cr_pk_getD',Layer.row_le _ _ room,DomainLog.le8 _ _ room,
    show 8*(4+i) = 32+8*i by omega]

def logged (π : Proof) (L : Log) (p : Array FE2) : Prop :=
  tokenAt+32 ≤ π.size ∧ (L.map Prod.snd).Nodup ∧
  ∃ j : Fin L.length, L[j.val].1.size = 1648 ∧
    π.extract tokenAt (tokenAt+32) = ⟨L[j.val].2.toArray⟩ ∧
    ∀ i < 101, (readE L[j.val].1 (32+16*i)).toE2 = highE p i

def Source (k : Fin 3) (π : Proof) (L : Log) (p : Array FE2) : Prop :=
  if k = 2 then logged π L p else Packed674.Columns14.JointInput.HighBytes k π p

/-- The actual verifier query supplies all 101 values to the machine.
Answer uniqueness is the existing good-log condition. -/
theorem source_of_taggedQuery {π q : Proof} {L : Log} {d : Digest}
    (fits : tokenAt+32 ≤ π.size) (nd : (L.map Prod.snd).Nodup)
    (h : (Columns14.Trial.taggedQuery q (π.extract tokenAt (tokenAt+32))).runLog L =
      some (some d)) :
    Source 2 π L (Array.ofFn fun i : Fin 101 => readE q (32+16*i.val)) := by
  obtain ⟨mem,len,tag⟩ := Columns14.Trial.taggedQuery_log h
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp mem
  rw [Source,ite_eq_left rfl]
  refine ⟨fits,nd,⟨j,hj⟩,?_⟩
  dsimp only
  rw [he]
  refine ⟨len,tag.symm,fun i hi => ?_⟩
  unfold highE
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn]

def load (k : Fin 3) : XIR :=
  if k = 2 then .seq scan (copy 202) else Packed674.Columns14.JointInput.readHigh k

theorem load_static (k : Fin 3) (t : Nat) :
    SafeStage (load k) ∧ hasOut (load k) = false ∧
    sizeIR (load k) ≤ 5548 ∧ cost (load k) t ≤ 5548 + 19*t := by
  unfold load
  split
  · obtain ⟨wf,nl,_,ho,hz,hc⟩ := copy_static 202
    obtain ⟨_,o,z,c⟩ := scan_static
    have cp : SafeStage (copy 202) := ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
    refine ⟨safe.seq cp,by simp [hasOut,ho,o],?_,?_⟩
    · rw [sizeIR,z,hz];decide
    · rw [cost,c,hc];omega
  · obtain ⟨a,b,x,y⟩ := Packed674.Columns14.JointInput.readHigh_static k t
    exact ⟨a,b,x,by omega⟩

attribute [local irreducible] scan copy

theorem Source.read {k : Fin 3} {π : Proof} {L : Log} {p : Array FE2} (h : Source k π L p)
    {c : Digest} (r : Layer.Reader c π L) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c π L) (load k) s
    Inv t.M ∧ (∀ i < Packed674.Columns14.JointInput.highCount k, rdE2 t.M (highBase k+2*i) = highE p i) ∧
      ∀ z, regs ≤ z → (z < highBase k ∨ highBase k+2*Packed674.Columns14.JointInput.highCount k ≤ z) → rd t.M z = rd s.M z := by
  by_cases last : k = 2
  · subst k
    rw [Source,ite_eq_left rfl] at h
    obtain ⟨fits,nd,j,len,token,values⟩ := h
    have size : π.size < 2^64 := by have a := r.hp;have b := r.dom.hs;omega
    have hit := occurs_of_unique c π L j r.dom.hq r.dom.ht len (token_word π c L _ fits token) nd
    let I := crTape c π L
    let u := semXIR I scan s
    obtain ⟨hu,ptr,frame⟩ := scan_sem c π L r.dom.hq r.dom.ht size s hs j hit
    have bound := room c π L j.isLt r.dom.ht
    have top : highBase 2+202 ≤ u.M.size := by
      unfold u; rw [size_sem]; exact le_trans (by decide) hz
    obtain ⟨inv,out,rest⟩ := copy_sem I u hu _ ptr 202 top (by decide) (by omega)
    rw [load,ite_eq_left rfl,semXIR_seq]
    have cnt : Packed674.Columns14.JointInput.highCount 2 = 101 := by decide
    refine ⟨inv,?_,fun z low range => (rest z low (by omega)).trans (frame z low)⟩
    intro i hi
    unfold Lvm6.X.rdE2 rdK
    rw [Nat.add_assoc (highBase 2),out _ (by omega),out _ (by omega),
      query_limb c π L j len _ (by omega),query_limb c π L j len _ (by omega),
      show 32+8*(2*i) = 32+16*i by omega,show 32+8*(2*i+1) = 32+16*i+8 by omega]
    exact values _ (by omega)
  · rw [Source,ite_eq_right last] at h
    rw [load,ite_eq_right last]
    exact h.read c L s hs hz

end Packed674.Machine.PolyLog
end

section
end

/- Tagged stage -/
section
namespace Packed674.Columns14.Tagged
open Packed674.Columns14.JointInput
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle LeanVM.Parameters Lvm.Nb
open Machine
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

def stageInputs (k : Fin 3) : XIR :=
  .seq (JointInput.readRoot k) (.seq (beginRoot k) (.seq (findCut k) (PolyLog.load k)))

theorem stageInputs_static (k : Fin 3) (t : Nat) :
    SafeStage (stageInputs k) ∧ hasOut (stageInputs k) = false ∧
    sizeIR (stageInputs k) ≤ 6400 ∧ cost (stageInputs k) t ≤ 13650 + 19*t := by
  obtain ⟨a,b,c,d⟩ := JointInput.readRoot_static k t
  obtain ⟨e,_,f,g,h,i⟩ := beginRoot_static k t
  obtain ⟨j,l,m,n⟩ := findCut_static k t
  obtain ⟨o,p,q,r⟩ := PolyLog.load_static k t
  have init : SafeStage (beginRoot k) := ⟨e,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' f s⟩
  refine ⟨a.seq (init.seq (j.seq o)),by simp only [stageInputs,hasOut,b,g,l,p,Bool.or_self],?_,?_⟩
  · rw [show lookMchgDynSize 0 = 368 by decide] at m
    simp only [stageInputs,sizeIR]; omega
  · rw [show lookMchgDynCost 0 = 7610 by decide] at n
    simp only [stageInputs,cost]; omega

variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}

theorem stageInputs_sem {j : Fin L.length} {p : Array FE2} (h : JointInput.RootBytes k pi root)
    (high : PolyLog.Source k pi L p) (e : RootEntry (tree k) L root j) (bound : j.val < r.cutoff)
    (s : St) (hs : X.Inv s.M) (pre : BeforeRoot k r s.M) :
    let t := semXIR (crTape c pi L) (stageInputs k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := e.successor} root t.M ∧
    (∀ i < JointInput.highCount k, rdE2 t.M (highBase k+2*i) = highE p i) ∧
    ∀ a, regs ≤ a → (a < headerAddr k ∨ headerAddr k+5 ≤ a) →
      (a < highBase k ∨ highBase k+2*JointInput.highCount k ≤ a) → rd t.M a = rd s.M a := by
  let I := crTape c pi L
  let u := semXIR I (JointInput.readRoot k) s
  let v := semXIR I (beginRoot k) u
  let w := semXIR I (findCut k) v
  obtain ⟨inv,st,f⟩ := h.read s hs pre
  obtain ⟨ready,target,sv⟩ := beginRoot_sem u inv st
  obtain ⟨iw,sw,g⟩ := findCut_sem r e bound v ready target pre.base pre.slot sv.mem sv.rootWords
  obtain ⟨it,hp,fr⟩ := high.read r w iw sw.mem
  dsimp only [stageInputs,semXIR_seq]
  refine ⟨it,sw.keep (size_sem ..) ?_,hp,?_⟩
  · have low : RowFold.coeffBase ≤ highBase k := by fin_cases k <;> decide
    have top : highBase k+2*JointInput.highCount k ≤ XB.mem6B := by fin_cases k <;> decide
    exact fun a ha h => fr a ha (by omega)
  · intro a ha hdr range
    exact (fr a ha range).trans ((g a ha (by omega)).trans
      ((hframeK I _ u (beginRoot_static k 0).2.1 a ha).trans (f a ha (by omega))))

end Packed674.Columns14.Tagged
end


/- Trial specialization of ColumnWire, ColumnChain and ColumnProgram.
Use the verifier's nonce slots and a separate replay plan for 15/12/9. -/
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine RowFold LeanVM.Parameters
open Machine.Chain (Span initialSpans frontSpans four bridge validSpan piece lengthTest
  guardedScan startReplay startReplay_sem lengthTest_sem scanReplay virtual_eq Outside delta digest_field)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

open Machine.Chain (draws)

def schedule : List Span :=
  let d := Front.logicalSize - Internal.logicalSize
  [(0,0),(0,56)] ++ draws 120 40 29 ++ msgsAux [] Internal.schedule 256 96 ++
    [(6984-d,56)] ++ four (7040-d) ++ bridge (7856-d) 2 3840 ++ four (11912-d) ++
    bridge (12728-d) 2 3072 ++ four (16016-d)

theorem live : schedule.all (fun m => decide (m.1 + m.2 ≤ 1949 * 8)) := by decide +kernel

theorem lengths : schedule.length = 274 := by decide +kernel
theorem aligned : schedule.all (fun m => decide (validSpan m)) := by decide +kernel

attribute [local irreducible] schedule

def span (p : Nat) := schedule.getD p (0,0)

theorem span_valid (p : Nat) : validSpan (span p) := by
  unfold span
  by_cases h : p < schedule.length
  · rw [List.getD_eq_getElem _ _ h]
    exact of_decide_eq_true (List.all_eq_true.mp aligned _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

def target (v : Proof) (p : Nat) (st : Digest) :=
  if p = 0 then V.q0Q else digestBytes st ++ piece v (span p)

def replayEntry (p : Nat) : List Word :=
  [toWord (32+(span p).2),toWord (5+(span p).1/8),0,0]

def replayTab : List Word := (List.range 327).flatMap replayEntry

theorem replayEntry_length (p : Nat) : (replayEntry p).length = 4 := rfl

theorem replayTab_length : replayTab.length = 1308 := by
  have h : ∀ n : Nat, ((List.range n).flatMap replayEntry).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [replayEntry_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_comm _ _
  exact h 327

theorem replayTab_spec (c : Digest) (v : Proof) (L : Log) (hv : 17888 ≤ v.size) :
    TabW (crTape c v L) (target v) 326 replayTab := by
  refine ⟨replayTab_length,fun p hp hpN => ?_⟩
  have addr := getD_flatMap4 replayEntry replayEntry_length 327 p 1 (by omega) (by decide)
  change replayTab.getD (4*p+1) 0 = toWord (5 + (span p).1 / 8) at addr
  obtain ⟨a,b,e⟩ := span_valid p
  rw [addr, toNat_toWord (by omega)]
  refine ⟨by omega, fun hlt st => ?_⟩
  have len := getD_flatMap4 replayEntry replayEntry_length 327 p 0 (by omega) (by decide)
  change replayTab.getD (4*p) 0 = toWord (32 + (span p).2) at len
  have sz : (target v p st).size = 32 + (span p).2 := by
    rw [target, ite_eq_right hp.ne', ByteArray.size_append,
      show (digestBytes st).size = 32 from st.size_toArray,piece,extract_size v (e.trans hv)]
  rw [len,sz]
  refine ⟨rfl, by omega,fun j hj => ?_⟩
  rw [target,ite_eq_right hp.ne',ByteArray.data_append,Array.toList_append,
    show (digestBytes st).data.toList = st.toList from rfl,packBytes_appendK _ _ (k := 4) (by simp)]
  split_ifs with h4
  · rfl
  · have eq : piece v (span p) =
        v.extract (8*((span p).1/8)) (8*((span p).1/8)+8*((span p).2/8)) := by
      unfold piece; congr 1 <;> omega
    rw [crTape,getD_toArray,Nat.add_assoc,tape_getD_proof c v L (by omega),
      ← List.getD_eq_getElem _ 0,eq,extract_words v (by omega) (by omega)]

theorem chain_state (v : Proof) (p : Nat) (st : Digest) (hp : 0 < p) :
    stateIn (target v p st) = some st := by
  have hd : (target v p st).data.toList =
      st.toList ++ (piece v (span p)).data.toList := by
    rw [target,ite_eq_right hp.ne',ByteArray.data_append,Array.toList_append]; rfl
  have hz : (target v p st).size = 32 + (piece v (span p)).size := by
    rw [target,ite_eq_right hp.ne',ByteArray.size_append,show (digestBytes st).size = 32 from st.size_toArray]
  have hl : (target v p st).data.toList.length = (target v p st).size := Array.length_toList
  have cap : 32 + (piece v (span p)).size ≤ queryCap := by
    obtain ⟨_,_,h⟩ := span_valid p
    rw [piece,ByteArray.size_extract]; unfold queryCap; omega
  rw [stateIn,ite_eq_left ⟨by omega,hz.trans_le cap⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn,List.getD_eq_getElem _ _ (by omega),List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega),Vector.getElem_toList]

def Answers (L : Log) (v : Proof) (M : Array Word) : Prop :=
  ∀ p < 326, ∀ a, fmAns (target v) zeroDL L p = some a → ∀ m < 4,
    rd M (ansB + 4*p + m) = (packBytes a.toList).getD m 0

theorem scanned (c : Digest) (π : Proof) (L : Log) (s : St)
    (len : 17888 ≤ π.size) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L)
    (hInv : Inv s.M) (hScratch : DenseScratchZero s)
    (hsz : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL π.size)) :
    let t := semXIR (crTape c π L) (Dense.denseChainDyn 326 replayTab sd6) s
    Answers L (Dense.virtualOf π s) t.M ∧
    ∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd t.M y = rd s.M y := by
  let v := Dense.virtualOf π s
  have hv : v.size = π.size := Dense.virtualOf_size s len
  have hVt : (extractorInput c v L).length ≤ 2 ^ 64 :=
    (tape_length_eq c π v L hv).trans_le ht
  have model := Dense.virtualOf_model c π L s len hInv hScratch
  have heq := Dense.denseChainDyn_exact _ _ s _ 326 replayTab (by decide)
    (by rw [replayTab_length]; decide) model hsz hPL
  dsimp only [crTape]
  rw [heq]
  have hpLv : 5 + (v.size + 7) / 8 = posL π.size := by rw [hv]; rfl
  have tab := replayTab_spec c v L (by omega)
  have seed : SeedOK sd6 (crTape c v L) (target v 0 zeroDL) := seedOK_sd6 _
  obtain ⟨_,hans,hheap⟩ := chainIR_sem c v L hpLv hq hVt (by decide : 326 < 2^11)
    tab seed rfl s hInv hsz
  refine ⟨fun p hpN a ha m hm => ?_,hheap⟩
  have hsc := scanC_answers (N := 326) (st₀ := zeroDL) (chain_state v) hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := 326) (st₀ := zeroDL) (L := L) (chain_state v) hS).1
  have hpl : p < (scanC (target v) 326 zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  rw [hans p hpl m hm,List.getD_eq_getElem?_getD (l := (scanC (target v) 326 zeroDL L).2.2),hsc,Option.getD_some]

theorem guarded_sem (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (len : 17888 ≤ π.size) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L)
    (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL π.size)) :
    let t := semXIR (crTape c π L) (guardedScan replayTab) s
    Answers L (Dense.virtualOf π s) t.M ∧
    ∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd t.M y = rd s.M y := by
  let I := crTape c π L
  let u := semXIR I lengthTest s
  let v := semXIR I startReplay u
  obtain ⟨hu,short,fu⟩ := lengthTest_sem c π L s hs (by unfold outCap at hp; omega)
  have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  obtain ⟨hv,off,zero,fv⟩ := startReplay_sem c π L u hp hu size
  have sz : chEnd ≤ v.M.size := by unfold v; rw [size_sem]; exact le_trans (by decide) size
  have keep (i : Nat) (hi : regs ≤ i) : rd v.M i = rd s.M i := by
    by_cases h : i = pLSlot
    · subst i; exact off.trans hPL.symm
    · exact (fv i hi h).trans (fu i hi)
  have virt : Dense.virtualOf π v = Dense.virtualOf π s :=
    virtual_eq π (fun i _ => keep _ (denseRegion_high i))
  obtain ⟨ans,fr⟩ := scanned c π L v len hq ht hS hv zero sz off
  rw [virt] at ans
  dsimp only [guardedScan,semXIR_seq]
  rw [semXIR,ite_eq_left (short.mpr len),scanReplay,semXIR_seq]
  exact ⟨ans,fun y hr hn => (fr y hr hn).trans (keep y hr)⟩

def startAt : Fin 3 → Nat | 0 => 153 | 1 => 205 | 2 => 257
def atPair (k : Fin 3) (j : Nat) := startAt k + delta j

def pairCopies (k : Fin 3) (j : Nat) : List (Bool × Nat × Nat) :=
  let p := atPair k j
  let a := challenge k j
  [(true,ansB+4*p,a),(true,ansB+4*p+1,a+1),
   (true,ansB+4*(p+1),a+2),(true,ansB+4*(p+1)+1,a+2+1)]

def copies := [0,1,2].flatMap fun k : Fin 3 => (List.range 4).flatMap (pairCopies k)

theorem copies_static : copies.length = 48 ∧ copies.all (cpOK (challenge 0 0) XB.mem6B) ∧
    (copies.map fun e => e.2.2).Nodup := by decide +kernel

theorem copies_member (k : Fin 3) (j : Nat) (hj : j < 4) (e : Bool × Nat × Nat)
    (he : e ∈ pairCopies k j) : e ∈ copies := by
  have hk : k ∈ ([0,1,2] : List (Fin 3)) := by fin_cases k <;> decide
  exact List.mem_flatMap.mpr ⟨k,hk,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,he⟩⟩

theorem outside_copy {z : Nat} (h : Outside z) : z ∉ copies.map (fun e => e.2.2) := by
  intro m
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hk
  rw [List.mem_range] at hj
  specialize h k
  simp only [pairCopies,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> simp only [challenge] at h <;> omega

def Queried (L : Log) (v : Proof) (p : Nat) (ab : FE2 × FE2) :=
  ∃ a b, fmAns (target v) zeroDL L p = some a ∧ fmAns (target v) zeroDL L (p+1) = some b ∧
    Wire.fieldOf a = ab.1.toE2 ∧ Wire.fieldOf b = ab.2.toE2

def Captured (L : Log) (v : Proof) (p : Nat) (cs : Array (FE2 × FE2)) :=
  cs.size = 4 ∧ ∀ j : Fin 4, Queried L v (p+delta j.val) cs[j.val]!

variable {L : Log} {v : Proof} {s : St} {I : Array Word}

theorem copied_level {k : Fin 3} {cs : Array (FE2 × FE2)}
    (answers : Answers L v s.M) (h : Captured L v (startAt k) cs)
    (put : ∀ e ∈ copies, rd (semXIR I (cpsIR copies) s).M e.2.2 = cpV I s.M e) :
    Challenges k cs (semXIR I (cpsIR copies) s).M := by
  refine ⟨h.1,?_⟩
  intro j hj
  obtain ⟨a,b,ha,hb,ea,eb⟩ := h.2 ⟨j,hj⟩
  let p := atPair k j
  have bound : p+1 < 274 := by
    have d : delta j ≤ 15 := by unfold delta; split <;> decide
    have top : startAt k ≤ 257 := by fin_cases k <;> decide
    unfold p atPair; omega
  have ra := answers p (by omega) a ha
  have rb := answers (p+1) (by omega) b hb
  have each (e : Bool × Nat × Nat) (he : e ∈ pairCopies k j) := put e (copies_member k j hj e he)
  have x := each (true,ansB+4*p,challenge k j) (by simp [pairCopies,p])
  have y := each (true,ansB+4*p+1,challenge k j+1) (by simp [pairCopies,p])
  have z := each (true,ansB+4*(p+1),challenge k j+2) (by simp [pairCopies,p])
  have w := each (true,ansB+4*(p+1)+1,challenge k j+2+1) (by simp [pairCopies,p])
  simp only [cpV,ite_true] at x y z w
  exact ⟨(digest_field (x.trans (ra 0 (by decide))) (y.trans (ra 1 (by decide)))).trans ea,
    (digest_field (z.trans (rb 0 (by decide))) (w.trans (rb 1 (by decide)))).trans eb⟩


def stage : XIR := .seq PrivatePrefix.code (.seq (guardedScan replayTab) (cpsIR copies))

theorem stage_static : SafeStage stage ∧ hasOut stage = false ∧ sizeIR stage ≤ 88000 ∧
    ∀ t, cost stage t ≤ 113000 + 240*t :=
  chain_static_of_parts _ _ _ PrivatePrefix.code_static replayTab_length copies_static.1

end Packed674.Columns14.SharedChain

end

namespace Packed674.Columns14.Tagged
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

/-- Assemble the shortened setup and emission stages around the shared
indexed decoder. Its Merkle query width is supplied by Layer.payloadSize. -/
def prepareInputs (chain : XIR) (k : Fin 3) : XIR :=
  if k = 2 then .seq chain (stageInputs k) else stageInputs k

end Packed674.Columns14.Tagged
