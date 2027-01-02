import PrivateChain
import Opening76
namespace Packed674.Columns14.PublicInput
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle LeanVM.Parameters Lvm.Nb
open Machine
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000
def rootOffset : Fin 3 → Nat | 0 => 3768 | 1 => 4888 | 2 => 9504
def highOffset : Fin 3 → Nat | 0 => 4824 | 1 => 9440 | 2 => 13288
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
def readRawHigh (l : Fin 3) : XIR :=
  cpsIR (tapeRange (highOffset l/8) (highBase l) (2*highCount l))
theorem readRawHigh_static (l : Fin 3) (t : Nat) :
    SafeStage (readRawHigh l) ∧ hasOut (readRawHigh l) = false ∧
    sizeIR (readRawHigh l) ≤ 5548 ∧ cost (readRawHigh l) t ≤ 5548 := by
  refine ⟨⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩,
    hasOut_cpsIR _,(sizeIR_cpsIR _).trans ?_,(cost_cpsIR t _).trans ?_⟩ <;>
    simp only [tapeRange,List.length_map,List.length_range] <;> fin_cases l <;> decide
theorem readRawHigh_sem (l : Fin 3) (c : Digest) (pi : Proof) (L : Log)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (len : highOffset l + 16 * highCount l ≤ pi.size) :
    let t := semXIR (crTape c pi L) (readRawHigh l) s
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
  unfold readRawHigh Lvm6.X.rdE2 rdK
  rw [Nat.add_assoc (highBase l),out _ (by omega),out _ (by omega),
    Nat.add_assoc 5,Nat.add_assoc 5,input_limb _ _ _ _ (by omega),input_limb _ _ _ _ (by omega),
    show 8*(highOffset l/8+2*i) = highOffset l+16*i by omega,
    show 8*(highOffset l/8+(2*i+1)) = highOffset l+16*i+8 by omega]
  rfl
structure HighBytes (l : Fin 3) (pi : Proof) (p : Array FE2) : Prop where
  len : highOffset l + 16 * highCount l ≤ pi.size
  data : ∀ i < highCount l, (readE pi (highOffset l + 16*i)).toE2 = highE p i
theorem HighBytes.read {l : Fin 3} {pi : Proof} {p : Array FE2} (h : HighBytes l pi p)
    (c : Digest) (L : Log) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c pi L) (readRawHigh l) s
    X.Inv t.M ∧ (∀ i < highCount l, rdE2 t.M (highBase l+2*i) = highE p i) ∧
      ∀ z, regs ≤ z → (z < highBase l ∨ highBase l+2*highCount l ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,out,frame⟩ := readRawHigh_sem l c pi L s hs hz h.len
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
