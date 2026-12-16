import FocusLoad
import LvmFSGen
namespace Lvm.Bip.FocusTail
open RecursionFast Lvm6 Lvm6.FocusWire.Frozen Lvm.FS Lvm.FS.Scheme Finset Classical
open scoped NNReal
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def cost (lab : Label) (pin : Pins) (L : Log) : ℝ :=
  hazard (retro lab) L + (if FullBad L then 1 else 0) + (if late pin L then 1 else 0)

def potential (lab : Label) (pin : Pins) (L : Log) := (cost lab pin L).toNNReal

theorem cost_nn (lab : Label) (pin : Pins) (L : Log) (hl : L.length ≤ logCap) :
    0 ≤ cost lab pin L := by
  unfold cost hazard
  exact add_nonneg (add_nonneg (add_nonneg (charge_nn L hl) (by split <;> norm_num))
    (by split <;> norm_num)) (by split <;> norm_num)

theorem safe {lab : Label} {pin : Pins} {L : Log} (hl : L.length ≤ logCap)
    (h : potential lab pin L < 1) :
    ¬ FullBad L ∧ ¬ late pin L ∧ ¬ retro lab L ∧ charge L < 1 := by
  rw [← NNReal.coe_lt_coe,potential,Real.coe_toNNReal _ (cost_nn lab pin L hl)] at h
  have nn := charge_nn L hl
  unfold cost hazard at h
  rw [NNReal.coe_one] at h
  split at h <;> split at h <;> split at h <;> grind

theorem pot_step (lab : Label) (pin : Pins) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (h : potential lab pin L < 1) (hq : q ∉ L.map Prod.fst) :
    (∑ a : Digest, potential lab pin (L ++ [(q,a)])) ≤
      (potential lab pin L + 2046 / 2^139)*2^256 := by
  obtain ⟨fb,no,ok,small⟩ := safe hl.le h
  have hs := hazard_step (covered_retro lab) L q hl ok small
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
  linarith
#print axioms pot_step
end
end Lvm.Bip.FocusTail

namespace Lvm.Bip.FocusTail
open RecursionFast Lvm6 Lvm6.FocusWire.Frozen Lvm.FS Lvm.FS.Scheme Finset Classical
open scoped NNReal
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def failed (lab : Label) (pin : Pins) (L : Log) :=
  BadOff L ∨ FullBad L ∨ late pin L ∨ retro lab L ∨ 1 ≤ charge L

/-- Only the Merkle and draw events. This applies to any oracle program.
The application to a false witness requires a separate reduction. -/
theorem oracle_bound (lab : Label) (pin : Pins) {α : Type} (G : OProg α) (n : ℕ)
    (hG : ∀ H, (G.queries H).length ≤ n) (hn : n ≤ logCap) :
    prob (fun _ L => failed lab pin L) G [] ≤ (n : ℝ≥0) * (2047 / 2^139) := by
  have init : potential lab pin [] = 0 := by
    have zero : charge [] = 0 := empty_total _
    simp [potential,cost,hazard,zero,not_fullBad_nil,late,FocusWire.history,retro]
  -- Use the generic potential lemma only to bound a log event.
  let k : KState (fun _ _ => True) (fun _ _ => .ret false) (fun _ _ _ => none)
      (2046 / 2^139) :=
    { μ := potential lab pin
      empty := init
      step := pot_step lab pin
      final := fun _ _ _ _ _ h => by simp [OProg.runLog] at h }
  have h₂ := PaperTheorem.prob_le_of_pot k
    (fun (_ : α) L => FullBad L ∨ late pin L ∨ retro lab L ∨ 1 ≤ charge L)
    (fun _ L hb hl => not_lt.mp fun h => by
      obtain ⟨a,b,c,d⟩ := safe (lab:=lab) (pin:=pin) hl h
      exact hb.elim a fun h => h.elim b fun h => h.elim c (not_le.mpr d))
    G n hG hn
  refine (prob_or_le (fun (_ : α) L => BadOff L) _ G []).trans ?_
  refine (add_le_add (prob_badOff_le G n hG hn) h₂).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← NNReal.coe_le_coe]; push_cast; norm_num
#print axioms oracle_bound
end
end Lvm.Bip.FocusTail
