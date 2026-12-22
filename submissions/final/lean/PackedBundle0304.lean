import PackedBundle0303Part1

section ScopePackedJointCharge


namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6.Params17BS Binding Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 600000
attribute [local irreducible] Finset.univ

def retroUnits (q : ByteArray) : Nat :=
  match classify q with
  | some (_,_,_,_,w) => if w < 31 then 1893 else 0
  | none => 0

structure RetroLaw (retro : Log → Prop) : Prop where
  empty : ¬retro []
  first : ∀ q a, ¬retro [(q,a)]
  step : ∀ {L : Log} {q : ByteArray}, L.length < logCap → ¬FullBad L →
    ¬ragBadTop28 L → ¬ragBadMchg L → ¬retro L → q ∉ L.map Prod.fst →
    ((satisfying fun a => retro (L ++ [(q,a)])).card : ℝ≥0) ≤
      ((retroUnits q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256

def bindingCost (retro : Log → Prop) (L : Log) : ℝ≥0 :=
  if ragBadTop28 L ∨ retro L then 1 else PTop (ragMTop L) + ragSumHMchg L

def topUnits (q : ByteArray) : Nat := if ragIsTopMchg q then 1024 else 0
def jointUnits (L : Log) (q : ByteArray) :=
  topUnits q + ragStepDeltaH q + (if L = [] then 0 else retroUnits q)

theorem drift_one (t d : Nat) : drift t d ≤ 1 := by
  unfold drift bytes
  split_ifs <;> decide

theorem jointUnits_le (L : Log) (q : ByteArray) :
    jointUnits L q ≤ (if L = [] then 1026 else 1895) := by
  unfold jointUnits topUnits ragIsTopMchg ragStepDeltaH retroUnits
  cases h : classify q with
  | none => simp
  | some v =>
    obtain ⟨b,t,d,j,w⟩ := v
    have d₁ := drift_one t d
    have d₂ := drift_one t (d+1)
    simp only [show mchgTopBytes = 31 by decide,decide_eq_true_eq]
    split_ifs <;> omega

theorem jointUnits_none (L : Log) {q : ByteArray} (h : classify q = none) :
    jointUnits L q = 0 := by
  simp [jointUnits,topUnits,ragIsTopMchg,ragStepDeltaH,retroUnits,h]

end
end Packed674.Machine

end ScopePackedJointCharge

section ScopePackedJointChargeStep


namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6.Params17BS Binding Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 600000
attribute [local irreducible] Finset.univ

theorem top_charge {L : Log} {q : ByteArray} (hl : L.length < logCap) (old : ¬ragBadTop28 L) :
    (∑ a : Digest, ((if ragBadTop28 (L ++ [(q,a)]) then 1 else 0 : ℝ≥0) +
      PTop (ragMTop (L ++ [(q,a)])))) ≤
      (PTop (ragMTop L) + (topUnits q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  let m := ragMTop L
  have bound : (satisfying fun a => ragBadTop28 (L ++ [(q,a)])).card ≤
      if ragIsTopMchg q then m * 2 ^ (8 * (32 - mchgTopBytes)) else 0 := by
    apply (ragCard_badTop28_snoc old).trans
    unfold ragIsTopMchg
    cases hm : classify q with
    | none => exact le_rfl
    | some v =>
      obtain ⟨b,t,d,j,w⟩ := v
      by_cases hw : w = mchgTopBytes ∧ 1 ≤ d
      · simp [hw,m]
      · simp [hw]
  rw [sum_add_distrib,sum_boole]
  simp only [ragMTop_snoc,sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans (add_le_add (Nat.cast_le.mpr bound) le_rfl)
  unfold topUnits
  cases h : ragIsTopMchg q with
  | false => simp [mul_comm]
  | true =>
    have step := PTop_step_real (m := m) ((ragMTop_le_length L).trans_lt hl)
    rw [← NNReal.coe_le_coe]
    simp only [ite_true]
    push_cast
    change _ + _ * (PTop (m + 1) : ℝ) ≤ ((PTop m : ℝ) + _) * _
    norm_num [show mchgTopBytes = 31 by decide,logCap] at step ⊢
    linarith only [step]

variable {retro : Log → Prop} {L : Log} {q : ByteArray}

theorem retro_charge (hr : RetroLaw retro) (hl : L.length < logCap) (hb : ¬FullBad L)
    (ht : ¬ragBadTop28 L) (hm : ¬ragBadMchg L) (hn : ¬retro L) (hf : q ∉ L.map Prod.fst) :
    (∑ a : Digest, (if retro (L ++ [(q,a)]) then 1 else 0 : ℝ≥0)) ≤
      (((if L = [] then 0 else retroUnits q : Nat) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  by_cases e : L = []
  · subst L; simp [hr.first]
  rw [sum_boole,ite_eq_right e]
  exact hr.step hl hb ht hm hn hf

theorem binding_step (hr : RetroLaw retro) (hl : L.length < logCap) (hb : ¬FullBad L)
    (hs : bindingCost retro L < 1) (hf : q ∉ L.map Prod.fst) :
    (∑ a : Digest, bindingCost retro (L ++ [(q,a)])) ≤
      (bindingCost retro L + (jointUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  have clean : ¬(ragBadTop28 L ∨ retro L) := by
    intro h; rw [bindingCost,ite_eq_left h] at hs; exact lt_irrefl _ hs
  obtain ⟨ht,hn⟩ := not_or.mp clean
  rw [bindingCost,ite_eq_right clean] at hs
  have hm := ragNot_badMchg_of_sumHMchg_lt_one (lt_of_le_of_lt le_add_self hs)
  let top := fun X : Log => (if ragBadTop28 X then 1 else 0 : ℝ≥0) + PTop (ragMTop X)
  apply le_trans (b := ∑ a : Digest, (top (L ++ [(q,a)]) + ragSumHMchg (L ++ [(q,a)]) +
    (if retro (L ++ [(q,a)]) then 1 else 0 : ℝ≥0)))
  · apply sum_le_sum
    intro a _
    unfold bindingCost top
    split
    next bad =>
      rcases bad with bad|bad
      · rw [ite_eq_left bad]
        exact le_trans (le_trans le_self_add le_self_add) le_self_add
      · rw [ite_eq_left bad]
        exact le_add_self
    next good =>
      rw [ite_eq_right (not_or.mp good).1,ite_eq_right (not_or.mp good).2,zero_add,add_zero]
  rw [sum_add_distrib,sum_add_distrib]
  apply le_trans (add_le_add (add_le_add (top_charge hl ht) (ragSumHMchg_step hl))
    (retro_charge hr hl hb ht hm hn hf))
  rw [bindingCost,ite_eq_right clean,jointUnits,Nat.cast_add,Nat.cast_add]
  exact le_of_eq (by ring)

end
end Packed674.Machine

end ScopePackedJointChargeStep
