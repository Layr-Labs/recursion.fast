import FocusIndex
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Apply the two nontrivial masks to the high half of a 256-bit label.
The low half is unchanged for all Focus widths. -/
def trimRegs (b : ℕ) : XIR :=
  .blk [.const crK (toWord (2 ^ min 64 (b-128) - 1)), .op .and rQ2 rQ2 crK,
        .const crK (toWord (2 ^ min 64 (b-192) - 1)), .op .and rQ3 rQ3 crK]

theorem trim_wf (b : ℕ) : WF (trimRegs b) ∧ Lo (trimRegs b) ∧ NoLoopT (trimRegs b) := by
  simp +decide [trimRegs,WF,Lo,NoLoopT,Prim.dst,crK,rQ2,rQ3,regs]

theorem trim_cost (b t : ℕ) : cost (trimRegs b) t = 7 := by rfl

theorem mask_low (w : Word) (n : ℕ) (hn : n ≤ 64) :
    (w &&& toWord (2^n-1)).toNat = w.toNat % 2^n := by
  have h : 2^n-1 < 2^64 := by
    have : 2^n ≤ (2:ℕ)^64 := Nat.pow_le_pow_right (by decide) hn
    omega
  simp only [toWord,BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,
    Nat.and_two_pow_sub_one_eq_mod]

theorem trim_correct (b : ℕ) (I : Array Word) (s : St) (inv : Inv s.M) :
    let m := (semXIR I (trimRegs b) s).M
    (Lvm.X.rd m rQ2).toNat = (Lvm.X.rd s.M rQ2).toNat % 2^min 64 (b-128) ∧
    (Lvm.X.rd m rQ3).toNat = (Lvm.X.rd s.M rQ3).toNat % 2^min 64 (b-192) := by
  have reg := inv.1
  change 256 ≤ s.M.size at reg
  simp only [trimRegs,semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run]
  simp (disch := first | decide | (simp only [size_set,crK,rQ2,rQ3]; omega)) only
    [rd_set_self,rd_set_ne,XOp.eval]
  exact ⟨mask_low _ _ (min_le_left _ _),mask_low _ _ (min_le_left _ _)⟩
#print axioms trim_correct

def lane (x off : ℕ) := x / 2^off % 2^64
lemma lane_mask (x off b : ℕ) :
    lane x off % 2^min 64 (b-off) = lane (x % 2^b) off := by
  unfold lane
  by_cases h : b ≤ off
  · rw [Nat.sub_eq_zero_of_le h,Nat.min_eq_right (Nat.zero_le _),pow_zero,Nat.mod_one,
      Nat.div_eq_of_lt ((Nat.mod_lt x (by positivity : 0 < 2^b)).trans_le
        (Nat.pow_le_pow_right (by decide) h)),Nat.zero_mod]
  have eq : x % 2^b / 2^off = x / 2^off % 2^(b-off) := by
    conv => lhs; arg 1; arg 2; rw [show b = off + (b-off) by omega,pow_add]
    exact Nat.mod_mul_right_div_self x _ _
  rw [eq]
  rcases le_total 64 (b-off) with le|le
  · rw [min_eq_left le,Nat.mod_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le)]
  · rw [min_eq_right le,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le),
      Nat.mod_eq_of_lt ((Nat.mod_lt _ (by positivity : 0 < 2^(b-off))).trans_le
        (Nat.pow_le_pow_right (by decide) le))]

theorem trim_digest (b : ℕ) (I : Array Word) (s : St) (inv : Inv s.M) (a : Digest)
    (h2 : (Lvm.X.rd s.M rQ2).toNat = lane (asWord a).val 128)
    (h3 : (Lvm.X.rd s.M rQ3).toNat = lane (asWord a).val 192) :
    let m := (semXIR I (trimRegs b) s).M
    (Lvm.X.rd m rQ2).toNat = lane (asWord (masked b a)).val 128 ∧
    (Lvm.X.rd m rQ3).toNat = lane (asWord (masked b a)).val 192 := by
  obtain ⟨p,q⟩ := trim_correct b I s inv
  rw [h2,lane_mask] at p
  rw [h3,lane_mask] at q
  rw [mask_keep]
  exact ⟨p,q⟩
#print axioms trim_digest
end Lvm6.FocusWire
