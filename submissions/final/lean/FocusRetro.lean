import FocusSnapshot
namespace Lvm6.FocusWire.Frozen
noncomputable section
open Classical Weighted Weighted.Tree HashBits Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Charge the collision potential and the event of hitting a label on an
already drawn path against the same answer. No independence is used. -/
theorem joint_low {l : List Entry} (e : Entry) (hs : l.length < 2^96)
    {t j : ℕ} (tree : e.address.tree = t) (depth : e.address.depth = j+1)
    (ht : t < 3) (hj : j < Focus.height t)
    (low : bits t (j+1) < 224) (xs : Finset ℕ)
    (cap : xs.card ≤ Focus.mchgLMax t (j+1)) :
    (∑ a : Word, (total widths ({e with answer := a} :: l) +
      if keep (bits t (j+1)) a ∈ xs then (1:ℝ) else 0)) ≤
      2^256 * (total widths l + 2045/2^139) := by
  have nh : ¬ high widths e.address := by
    simp only [high,width,tree,depth,Nat.add_sub_cancel,Nat.succ_ne_zero,false_or,not_le]
    simpa [bits] using low
  have step := total_step (ws:=widths) (l:=l) e hs
  rw [ite_eq_right nh] at step
  have bound : (2:ℝ)^139 * ((hits (bits t (j+1)) xs).card:ℝ) ≤ 1788 * 2^256 := by
    exact_mod_cast retro_count ht hj low.ne xs cap
  have cost : ((hits (bits t (j+1)) xs).card:ℝ) ≤ 1788 * 2^256 / 2^139 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact bound
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine (add_le_add step cost).trans ?_
  split <;> linarith
#print axioms joint_low
end
end Lvm6.FocusWire.Frozen

namespace Lvm6.FocusWire.Frozen
noncomputable section
open RecursionFast Weighted Weighted.Tree HashBits Finset Classical Lvm Lvm.FS
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A first failure can be covered by a set of labels chosen before the
answer, at a low node. This is a deterministic obligation on the draw code. -/
def Covered (bad : Log → Prop) : Prop :=
  ∀ (L : Log) (q : ByteArray), L.length < 2^96 → ¬bad L → charge L < 1 →
  (∀ a, ¬bad (L ++ [(q,a)])) ∨
  ∃ (t j : ℕ) (xs : Finset ℕ), relevant q = true ∧
    (project (q,default)).address.tree = t ∧
    (project (q,default)).address.depth = j+1 ∧ t < 3 ∧ j < Focus.height t ∧
    bits t (j+1) < 224 ∧ xs.card ≤ Focus.mchgLMax t (j+1) ∧
    ∀ a, bad (L ++ [(q,a)]) → keep (bits t (j+1)) (digestWord a) ∈ xs

def hazard (bad : Log → Prop) (L : Log) : ℝ :=
  charge L + if bad L then 1 else 0

theorem hazard_step {bad : Log → Prop} (cover : Covered bad) (L : Log)
    (q : ByteArray) (hs : L.length < 2^96) (ok : ¬ bad L) (safe : charge L < 1) :
    (∑ a : Digest, hazard bad (L ++ [(q,a)])) ≤
      (charge L + 2045/2^139)*2^256 := by
  rcases cover L q hs ok safe with none | ⟨t,j,xs,hr,tr,dep,ht,hj,low,cap,hit⟩
  · simp only [hazard,none,↓reduceIte,add_zero]
    refine (charge_step L q hs).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply add_le_add_right
    split <;> norm_num
  · let e := project (q,default)
    have extend (a : Digest) : history (L ++ [(q,a)]) =
        {e with answer := digestWord a} :: history L := by
      simp only [history,List.filter_append,List.filter_cons,hr,↓reduceIte,List.filter_nil,
        List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.nil_append,List.singleton_append]
      rfl
    let f := fun a : HashBits.Word => total widths ({e with answer := a} :: history L) +
      if keep (bits t (j+1)) a ∈ xs then (1:ℝ) else 0
    have comp (a : Digest) : hazard bad (L ++ [(q,a)]) ≤ f (digestWord a) := by
      simp only [hazard,charge,extend,f]
      apply add_le_add_right
      split
      · rw [ite_eq_left (hit a (by assumption))]
      · split <;> norm_num
    refine (sum_le_sum (fun a _ => comp a)).trans ?_
    rw [Equiv.sum_comp digestWord f,mul_comm]
    exact joint_low e (lt_of_le_of_lt (history_len L) hs) tr dep ht hj low xs cap
#print axioms hazard_step
end
end Lvm6.FocusWire.Frozen

namespace Lvm6.FocusWire.Frozen
noncomputable section
open RecursionFast Weighted Weighted.Tree HashBits Finset Classical Lvm Lvm.FS
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def breach (bad : Log → Prop) (L : Log) := bad L ∨ 1 ≤ charge L

theorem adaptive_bound {bad : Log → Prop} (cover : Covered bad)
    (ask : Log → Option ByteArray) (m : ℕ) (L : Log) (budget : L.length + m ≤ 2^96) :
    rowRisk (breach bad) ask m L ≤ hazard bad L + m*(2045/2^139) := by
  induction m generalizing L with
  | zero =>
    rw [rowRisk,Nat.cast_zero,zero_mul,add_zero]
    have nn := charge_nn L budget
    unfold hazard breach
    split <;> split <;> first | linarith | grind
  | succ m ih =>
    rw [rowRisk]
    have nn := charge_nn L (by omega)
    split
    · apply le_add_of_le_of_nonneg _ (by positivity)
      unfold hazard
      rename_i h
      unfold breach at h
      split <;> grind
    · rename_i h
      have ok : ¬bad L := fun hb => h (.inl hb)
      have safe : charge L < 1 := lt_of_not_ge fun hc => h (.inr hc)
      cases hq : ask L with
      | none =>
        simp only [hazard,ok,↓reduceIte,add_zero]
        positivity
      | some q =>
        have step := hazard_step cover L q (by omega) ok safe
        have next (a : Digest) := ih (L ++ [(q,a)]) (by simp; omega)
        simp only
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^256)]
        refine (sum_le_sum (fun a _ => next a)).trans ?_
        rw [sum_add_distrib,sum_const,card_univ,fintype_card_digest,nsmul_eq_mul]
        push_cast
        rw [show hazard bad L = charge L by simp [hazard,ok]]
        exact (add_le_add_left step _).trans_eq (by ring)

theorem adaptive_security {bad : Log → Prop} (cover : Covered bad) (emptyCase : ¬bad [])
    (ask : Log → Option ByteArray) (m : ℕ) (budget : m ≤ 2^96) :
    rowRisk (breach bad) ask m [] ≤ m*(2045/2^139) := by
  have zero : charge [] = 0 := empty_total _
  simpa only [hazard,emptyCase,↓reduceIte,zero,zero_add] using adaptive_bound cover ask m [] (by simpa)
#print axioms adaptive_security
end
end Lvm6.FocusWire.Frozen
