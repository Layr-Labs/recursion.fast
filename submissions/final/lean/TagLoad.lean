import TagCopy
import TagLocate
import PackedBundle0345

namespace Packed674.Machine.PolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

open Lvm.Bip LeanVM.Parameters

def tokenAt := highOffset 2 + 1024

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
    (len : L[j.val].1.size = 2144) (i : Nat) (hi : i < 264) :
    (crTape c π L).getD (pos π L j.val+5+i) 0 = toWord (Layer.little L[j.val].1 (32+8*i) 8) := by
  have room : 32+8*i+8 ≤ L[j.val].1.size := by omega
  rw [show pos π L j.val+5+i = posL π.size+1+entryOff L j.val+1+(4+i) by unfold pos;omega,
    crTape,getD_toArray,tape_query4 c π L (pL := posL π.size) rfl j.isLt (by omega),
    cr_pk_getD',Layer.row_le _ _ room,DomainLog.le8 _ _ room,
    show 8*(4+i) = 32+8*i by omega]

def logged (π : Proof) (L : Log) (p : Array FE2) : Prop :=
  tokenAt+32 ≤ π.size ∧ (L.map Prod.snd).Nodup ∧
  ∃ j : Fin L.length, L[j.val].1.size = 2144 ∧
    π.extract tokenAt (tokenAt+32) = ⟨L[j.val].2.toArray⟩ ∧
    ∀ i < 132, (readE L[j.val].1 (32+16*i)).toE2 = highE p i

def Source (k : Fin 3) (π : Proof) (L : Log) (p : Array FE2) : Prop :=
  if k = 2 then logged π L p else HighBytes k π p

def load (k : Fin 3) : XIR :=
  if k = 2 then .seq scan (copy 264) else readHigh k

theorem load_static (k : Fin 3) (t : Nat) :
    SafeStage (load k) ∧ hasOut (load k) = false ∧
    sizeIR (load k) ≤ 5548 ∧ cost (load k) t ≤ 5548 + 19*t := by
  unfold load
  split
  · obtain ⟨wf,nl,_,ho,hz,hc⟩ := copy_static 264
    obtain ⟨_,o,z,c⟩ := scan_static
    have cp : SafeStage (copy 264) := ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
    refine ⟨safe.seq cp,by simp [hasOut,ho,o],?_,?_⟩
    · rw [sizeIR,z,hz];decide
    · rw [cost,c,hc];omega
  · obtain ⟨a,b,x,y⟩ := readHigh_static k t
    exact ⟨a,b,x,by omega⟩

attribute [local irreducible] scan copy

theorem Source.read {k : Fin 3} {π : Proof} {L : Log} {p : Array FE2} (h : Source k π L p)
    {c : Digest} (r : Layer.Reader c π L) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c π L) (load k) s
    Inv t.M ∧ (∀ i < highCount k, rdE2 t.M (highBase k+2*i) = highE p i) ∧
      ∀ z, regs ≤ z → (z < highBase k ∨ highBase k+2*highCount k ≤ z) → rd t.M z = rd s.M z := by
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
    have top : highBase 2+264 ≤ u.M.size := by
      unfold u; rw [size_sem]; exact le_trans (by decide) hz
    obtain ⟨inv,out,rest⟩ := copy_sem I u hu _ ptr 264 top (by decide) (by omega)
    rw [load,ite_eq_left rfl,semXIR_seq]
    have cnt : highCount 2 = 132 := by decide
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
