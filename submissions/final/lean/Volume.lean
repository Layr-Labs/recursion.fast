import Capital
/-!
A hit at depth d covers at most 2^(h-d) leaves.  The local bit check
below turns that loss into a lower bound on the capital multiplier.
Multiplication handles arbitrary mixtures of depths, including repeated
nodes and overlapping subtrees. Top-band hits are handled separately.
-/
namespace Weighted
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def num (b : ℕ) := 2^(189-b) + 2^(b-189)
def den (b : ℕ) := 2^(189-b)
def check (k b v : ℕ) : Bool :=
  decide (num b * 2^189 = den b * (2^189+2^b)) &&
  decide (2^v * den b ^ k ≤ num b ^ k)

theorem charge {b v k : ℕ} (h : check k b v = true) : (2:ℝ)^v ≤ (gain b)^k := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have he : (num b:ℝ)*2^189 = (den b:ℝ)*(2^189+2^b) := by exact_mod_cast h.1
  have hd : (0:ℝ) < den b := by unfold den; positivity
  have he' : gain b = num b / (den b:ℝ) := by
    rw [gain,eq_div_iff hd.ne']
    apply mul_right_cancel₀ (by positivity : (2:ℝ)^189 ≠ 0)
    rw [he]; ring
  rw [he',div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast h.2

structure Record where
  bits : ℕ
  below : Finset ℕ

def credit (xs : List Record) := (xs.map fun r => gain r.bits).prod
def mass (xs : List Record) := (xs.map fun r => r.below.card).sum
def leaves (xs : List Record) := xs.foldr (fun r s => r.below ∪ s) ∅

lemma creditOne (xs : List Record) : 1 ≤ credit xs := by
  induction xs with
  | nil => simp [credit]
  | cons r rs ih =>
    change 1 ≤ gain r.bits * credit rs
    exact one_le_mul_of_one_le_of_one_le (gainOne _) ih

lemma cover (xs : List Record) : (leaves xs).card ≤ mass xs := by
  induction xs with
  | nil => simp [leaves,mass]
  | cons r rs ih =>
    change (r.below ∪ leaves rs).card ≤ r.below.card + mass rs
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

lemma accumulated (k : ℕ) (xs : List Record)
    (hc : ∀ r ∈ xs, ∃ v, r.below.card ≤ v ∧ check k r.bits v = true) :
    (2:ℝ)^mass xs ≤ credit xs ^ k := by
  induction xs with
  | nil => simp [mass,credit]
  | cons r rs ih =>
    obtain ⟨v,hv,hg⟩ := hc r (by simp)
    change (2:ℝ)^(r.below.card + mass rs) ≤ (gain r.bits * credit rs)^k
    rw [pow_add,mul_pow]
    apply mul_le_mul ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hv).trans (charge hg))
      (ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))) (by positivity)
    exact (show (0:ℝ) ≤ 1 by norm_num).trans (one_le_pow₀ (gainOne _))

theorem ambiguous {k s : ℕ} {xs : List Record} (hs : s ≤ 2^96)
    (hc : ∀ r ∈ xs, ∃ v, r.below.card ≤ v ∧ check k r.bits v = true)
    (safe : potential s (credit xs) < 1) :
    (leaves xs).card ≤ 45*k - 1 := by
  by_contra! h
  have hh : 45*k ≤ mass xs := by have := cover xs; omega
  have hpos : 0 < k := by
    by_contra! hk
    have eq := Nat.eq_zero_of_le_zero hk
    have he := accumulated k xs hc
    rw [eq,pow_zero] at he
    have hm : 0 < mass xs := by have := cover xs; omega
    exact (not_lt.mpr he) (one_lt_pow₀ (by norm_num) hm.ne')
  have hbig : ((2:ℝ)^45)^k ≤ credit xs ^ k := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh).trans (accumulated k xs hc)
  have hcredit : (2:ℝ)^45 ≤ credit xs := by
    by_contra! ht
    exact (not_lt.mpr hbig) (pow_lt_pow_left₀ ht (zero_le_one.trans (creditOne _)) hpos.ne')
  exact (not_lt.mpr (endpoint (by unfold N; exact_mod_cast hs) hcredit)) safe

-- A queried node has at most one target per earlier entry. This also covers
-- a parent naming two children because the queried child fixes the side.
theorem target_count {E : Type} (log : List E) (expose : E → Option ℕ) :
    (log.filterMap expose).toFinset.card ≤ log.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le ..)

-- The adversary chooses b and the affected subtree before seeing this answer.
-- Only hits are recorded. The history can select any earlier targets.
theorem record_step {E : Type} (log : List E) (expose : E → Option ℕ)
    (xs : List Record) (r : Record) (hb : r.bits ≤ 256) (hs : log.length < 2^96) :
    (∑ a : HashBits.Word, potential (log.length+1)
      (credit (if HashBits.keep r.bits a ∈ (log.filterMap expose).toFinset
        then r::xs else xs))) ≤
      (2:ℝ)^256*(potential log.length (credit xs) + 257/2^139) := by
  refine le_trans ?_ (step hs hb _ (target_count log expose) (creditOne xs))
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  unfold next
  split <;> simp [credit,mul_comm]
#print axioms record_step
#print axioms ambiguous
end
end Weighted
