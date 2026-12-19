-- M-c7m: the static facts of the stage-2 chain (`Lvm6XChain.ChainOK6`, `msg6_ok`, `msg6_cap`, `fsQ6_data`,
-- `stateIn_fsQ6` over `msgs2`, raw size 165,408). New; written by hand.
import SmallCapsHist2
import SmallCapsExtract2Facts

set_option autoImplicit false

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Multiproof.SmallCaps2 (msgs2 msg2 nCh2)

def msgOk2 (m : ℕ × ℕ) : Bool := m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ 165408 && 32 + m.2 ≤ queryCap

/-- **The static facts of the chain** at stage 2. -/
structure ChainOK2 : Prop where
  msgs : msgs2.all msgOk2 = true
  nCh : nCh2 < 2 ^ 11
  pz : 165408 < 2 ^ 32

theorem chainOK2 : ChainOK2 := ⟨by decide +kernel, by decide +kernel, by decide⟩

theorem fsQM2_def {π : Proof} {p : ℕ} {d : Digest} : fsQM msgs2 π p d =
    if p = 0 then Lvm.FS.toQ V.q06 else digestBytes d ++ π.extract (msg2 p).1 ((msg2 p).1 + (msg2 p).2) := rfl

theorem msg2_ok {p : ℕ} (hp0 : 0 < p) (hpN : p < nCh2) :
    (msg2 p).1 % 8 = 0 ∧ (msg2 p).2 % 8 = 0 ∧ (msg2 p).1 + (msg2 p).2 ≤ 165408 ∧
      32 + (msg2 p).2 ≤ queryCap := by
  have hl : p - 1 < msgs2.length := by simp only [nCh2] at hpN; omega
  have h := List.all_eq_true.mp chainOK2.msgs _ (List.getElem_mem hl)
  rw [msg2, List.getD_eq_getElem _ _ hl]
  simp only [msgOk2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem msg2_cap (p : ℕ) : 32 + (msg2 p).2 ≤ queryCap := by
  rw [msg2]
  by_cases h : p - 1 < msgs2.length
  · rw [List.getD_eq_getElem _ _ h]
    have h' := List.all_eq_true.mp chainOK2.msgs _ (List.getElem_mem h)
    simp only [msgOk2, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.2
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem fsQ2_data {π : Proof} (p : ℕ) (hp0 : 0 < p) (d : Digest) :
    (fsQM msgs2 π p d).data.toList =
      d.toList ++ (π.extract (msg2 p).1 ((msg2 p).1 + (msg2 p).2)).data.toList := by
  rw [fsQM2_def, if_neg (by omega), ByteArray.data_append, Array.toList_append]
  rfl

theorem stateIn_fsQ2 (π : Proof) {p : ℕ} (hp0 : 0 < p) (d : Digest) :
    stateIn (fsQM msgs2 π p d) = some d := by
  have hc := msg2_cap p
  have hd := fsQ2_data (π := π) p hp0 d
  have hz : (fsQM msgs2 π p d).size = 32 + (π.extract (msg2 p).1 ((msg2 p).1 + (msg2 p).2)).size := by
    rw [fsQM2_def, if_neg (by omega), ByteArray.size_append, digestBytes_size]
  generalize msg2 p = m at hc hd hz
  have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by
    rw [ByteArray.size_extract]; omega
  generalize fsQM msgs2 π p d = q at hd hz ⊢
  generalize π.extract m.1 (m.1 + m.2) = x at hd hz he
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [stateIn, if_pos ⟨by omega, by omega⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]

theorem chainCut2_lt : Multiproof.SmallCapsX2.chainCut2 < nCh2 := by
  have := Multiproof.SmallCapsX2.chainCut2_eq
  omega

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.stateIn_fsQ2
