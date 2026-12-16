import FocusUniform
import LvmFSGen
namespace Lvm.Bip.FocusTail
open RecursionFast Lvm6 Lvm6.FocusWire.Frozen Lvm.FS Lvm.FS.Scheme Finset Classical
open scoped NNReal
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem other_step (lab : Label) (pin : Pins) (L : Log) (q : ByteArray) (nr : ¬FocusWire.relevant q)
    (hl : L.length < logCap) (h : potential lab pin L < 1) (hq : q ∉ L.map Prod.fst) :
    (∑ a : Digest, potential lab pin (L ++ [(q,a)])) ≤
      (potential lab pin L + 1 / 2^139)*2^256 := by
  obtain ⟨fb,no,ok,small⟩ := safe hl.le h
  have stay (a : Digest) : hazard (retro lab) (L ++ [(q,a)]) = charge L := by
    have good : ¬retro lab (L ++ [(q,a)]) := fun bad => nr (fresh ok bad).1.1
    simp [hazard,good,charge,FocusWire.history,nr]
  have cast (a : Digest) : (potential lab pin (L ++ [(q,a)]) : ℝ) =
      cost lab pin (L ++ [(q,a)]) :=
    Real.coe_toNNReal _ (cost_nn _ _ _ (by simp; omega))
  rw [← NNReal.coe_le_coe,NNReal.coe_sum]
  simp_rw [cast]
  push_cast
  rw [potential,Real.coe_toNNReal _ (cost_nn lab pin L hl.le)]
  have hf : (∑ a : Digest, if FullBad (L ++ [(q,a)]) then (1:ℝ) else 0) ≤ (fullBadCount:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast full_bad_step_frac fb hq hl
  have hp : (∑ a : Digest, if late pin (L ++ [(q,a)]) then (1:ℝ) else 0) ≤ 2^96 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have sub : (univ.filter fun a : Digest => late pin (L ++ [(q,a)])) ⊆ guesses pin L q :=
      fun _ ha => late_step no (mem_filter.mp ha).2
    have hc := (card_le_card sub).trans (card_image_le.trans (by rw [card_range]; exact hl :
      (range (L.length+1)).card ≤ 2^96))
    exact_mod_cast hc
  have spare : (fullBadCount:ℝ) + 2^96 ≤ 2^256 / 2^139 := by unfold fullBadCount; norm_num
  unfold cost
  rw [sum_add_distrib,sum_add_distrib]
  rw [show hazard (retro lab) L = charge L by simp [hazard,ok],ite_eq_right fb,ite_eq_right no]
  simp_rw [stay]
  rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul]
  push_cast
  linarith

/-- Remaining obligations for the interactive transcript. Its potential may
increase in expectation on challenge queries only. The two kinds of query
therefore share a single budget. -/
structure Interactive (lab : Label) (pin : Pins) where
  W : Log → ℝ≥0
  init : W [] = 0
  step : ∀ L q, L.length < logCap → ¬BadOff L →
    potential lab pin L + W L < 1 → q ∉ L.map Prod.fst →
    (∑ a : Digest, W (L ++ [(q,a)])) ≤
    (W L + if FocusWire.relevant q then 0 else 2046 / 2^139) * 2^256

variable {lab : Label} {pin : Pins}

def joint (x : Interactive lab pin) (L : Log) : ℝ≥0 :=
  if BadOff L then 0 else potential lab pin L + x.W L

theorem joint_empty (x : Interactive lab pin) : joint x [] = 0 := by
  have zero : charge [] = 0 := empty_total _
  simp [joint,not_badOff_nil,potential,cost,hazard,zero,not_fullBad_nil,late,FocusWire.history,retro,x.init]

theorem joint_step (x : Interactive lab pin) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (h : joint x L < 1) (hq : q ∉ L.map Prod.fst) :
    (∑ a : Digest, joint x (L ++ [(q,a)])) ≤
      (joint x L + 2047 / 2^139)*2^256 := by
  by_cases bad : BadOff L
  · have z (a : Digest) : joint x (L ++ [(q,a)]) = 0 := ite_eq_left (badOff_mono bad)
    simp only [z,sum_const_zero]
    exact bot_le
  rw [joint,ite_eq_right bad] at h ⊢
  have small : potential lab pin L < 1 := lt_of_le_of_lt le_self_add h
  have upper (a : Digest) : joint x (L ++ [(q,a)]) ≤
      potential lab pin (L ++ [(q,a)]) + x.W (L ++ [(q,a)]) := by
    unfold joint
    split
    · exact bot_le
    · exact le_rfl
  refine (sum_le_sum (fun a _ => upper a)).trans ?_
  rw [sum_add_distrib]
  have hs := x.step L q hl bad h hq
  by_cases rel : FocusWire.relevant q
  · rw [ite_eq_left rel] at hs
    refine (add_le_add (pot_step lab pin L q hl small hq) hs).trans ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  · rw [ite_eq_right rel] at hs
    refine (add_le_add (other_step lab pin L q rel hl small hq) hs).trans ?_
    exact le_of_eq (by ring)
#print axioms joint_step
end
end Lvm.Bip.FocusTail
