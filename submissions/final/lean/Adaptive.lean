import Volume
/-!
All trees may share a single account. Choices, including their target sets,
may depend on the whole past. Time indexes fresh oracle answers. The
recursive real-valued computation below is the exact uniform average
of the indicator of a crossing at any prefix, with arbitrary early stops.
-/
namespace Weighted
noncomputable section
open Finset HashBits
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Classical

structure Move where
  tree : ℕ
  record : Record
  bound : record.bits ≤ 256

def logCredit (rs : List Move) := credit (rs.map Move.record)
def localRecords (i : ℕ) (rs : List Move) :=
  (rs.filter fun m => m.tree == i).map Move.record

lemma local_le (i : ℕ) (rs : List Move) :
    credit (localRecords i rs) ≤ logCredit rs := by
  induction rs with
  | nil => simp [localRecords,logCredit,credit]
  | cons m rs ih =>
    change _ ≤ gain m.record.bits * logCredit rs
    by_cases h : m.tree = i
    · have he : localRecords i (m::rs) = m.record :: localRecords i rs := by
        simp [localRecords,h]
      rw [he]
      exact mul_le_mul_of_nonneg_left ih (zero_le_one.trans (gainOne _))
    · have he : localRecords i (m::rs) = localRecords i rs := by
        simp [localRecords,h]
      rw [he]
      exact ih.trans (le_mul_of_one_le_left (zero_le_one.trans (creditOne _)) (gainOne _))

theorem local_safe {n : ℕ} {rs : List Move} (i : ℕ)
    (safe : potential n (logCredit rs) < 1) :
    potential n (credit (localRecords i rs)) < 1 :=
  lt_of_le_of_lt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub (local_le i rs) le_rfl) (by positivity)) limitPos.le) safe

-- Empty targets model irrelevant fresh queries. Repeated queries with no
-- fresh answers are deterministic and can be handled between two actions.
structure Action (n : ℕ) where
  move : Move
  targets : Finset ℕ
  budget : targets.card ≤ n

abbrev Policy := (l : List Word) → Option (Action l.length)

def update {n : ℕ} (u : Action n) (rs : List Move) (a : Word) : List Move :=
  if keep u.move.record.bits a ∈ u.targets then u.move :: rs else rs

theorem update_step {n : ℕ} (u : Action n) (rs : List Move) (hn : n < 2^96) :
    (∑ a : Word, potential (n+1) (logCredit (update u rs a))) ≤
      (2:ℝ)^256*(potential n (logCredit rs)+257/2^139) := by
  refine le_trans ?_ (step hn u.move.bound _ u.budget (creditOne (rs.map Move.record)))
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  unfold next update
  split <;> simp [credit,logCredit,mul_comm]

lemma skip {n : ℕ} (hn : n < 2^96) {w : ℝ} (hw : 1 ≤ w) :
    potential (n+1) w ≤ potential n w := by
  have hp := Npos
  have h : ((↑(n+1 : ℕ):ℝ)/N) ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul]
    unfold N
    exact_mod_cast (show n+1 ≤ 2^96 from hn)
  unfold potential raw
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) ?_ 8) (sub_nonneg.mpr hw)) limitPos.le
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right (by push_cast; linarith) hp.le)

def crossing (policy : Policy) : ℕ → List Word → List Move → ℝ
 | 0, l, rs => if 1 ≤ potential l.length (logCredit rs) then 1 else 0
 | m+1, l, rs =>
     if 1 ≤ potential l.length (logCredit rs) then 1 else
     match policy l with
     | none => 0
     | some u =>
       (∑ a : Word, crossing policy m (a::l) (update u rs a)) / 2^256

theorem crossing_bound (p : Policy) (m : ℕ) (l : List Word) (rs : List Move)
    (budget : l.length + m ≤ 2^96) :
    crossing p m l rs ≤ potential l.length (logCredit rs) + m*(257/2^139) := by
  induction m generalizing l rs with
  | zero =>
    rw [crossing,Nat.cast_zero,zero_mul,add_zero]
    split
    · assumption
    · exact potNonneg (creditOne _ ) _
  | succ m ih =>
    rw [crossing]
    split
    · exact le_add_of_le_of_nonneg (by assumption) (by positivity)
    · cases he : p l with
      | none => exact add_nonneg (potNonneg (creditOne _) _) (by positivity)
      | some u =>
        have hstep := update_step u rs (by omega)
        have hle : ∀ a, crossing p m (a::l) (update u rs a) ≤
            potential (l.length+1) (logCredit (update u rs a)) + m*(257/2^139) :=
          fun a => ih (a::l) _ (by simp only [List.length_cons]; omega)
        simp only
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^256)]
        refine (sum_le_sum (fun a _ => hle a)).trans ?_
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        exact (add_le_add_left hstep _).trans_eq (by ring)

theorem adaptive (p : Policy) (m : ℕ) (budget : m ≤ 2^96) :
    crossing p m [] [] ≤ m*(257/2^139) := by
  simpa [logCredit,credit,potZero] using
    crossing_bound p m [] [] (by simpa using budget)
#print axioms adaptive
#print axioms local_safe
end
end Weighted
