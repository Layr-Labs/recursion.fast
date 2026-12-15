import Risk180

/- Count all occurrences beyond the first for every 180-bit output, even
   across distinct addresses. This controls the number of alternatives
   reachable at a given address when all decoder branches are combined. -/
open RecursionFast RecursionFast.PaperTheorem Multiproof.TruncatedMerkle
open scoped NNReal
open Addressed180
open Risk180 (rate rateGe ratePos growth genericAvg)
noncomputable section
namespace Excess180
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 40000

def labels (l : Log) : Finset Label := (l.map (fun e => front e.2)).toFinset
def repeats (l : Log) : ℕ := l.length - (labels l).card

lemma size (l : Log) : (labels l).card ≤ l.length := by
  simpa only [labels,List.length_map] using (List.toFinset_card_le (l.map fun e => front e.2))

lemma more (l : Log) (q : ByteArray) (a : Digest) :
    repeats (l ++ [(q,a)]) = repeats l + if front a ∈ labels l then 1 else 0 := by
  have eq : labels (l ++ [(q,a)]) = insert (front a) (labels l) := by
    ext x; simp [labels]
  unfold repeats
  rw [eq, List.length_append, List.length_singleton]
  have := size l
  split
  · rename_i h
    rw [Finset.insert_eq_of_mem h]
    omega
  · rename_i h
    rw [Finset.card_insert_of_notMem h]
    omega

def moment (l : Log) : ℝ := (33/32 : ℝ) ^ repeats l
lemma pos (l : Log) : 0 ≤ moment l := by unfold moment; positivity

lemma drift (l : Log) (q : ByteArray) (hl : l.length ≤ logCap) :
    (∑ a : Digest, moment (l ++ [(q,a)])) ≤ (2:ℝ)^256 * (rate * moment l) := by
  classical
  let B := satisfying fun a : Digest => front a ∈ labels l
  have h (a : Digest) : moment (l ++ [(q,a)]) =
      moment l + if a ∈ B then moment l / 32 else 0 := by
    have e : a ∈ B ↔ front a ∈ labels l := by simp [B,satisfying]
    unfold moment
    rw [more,pow_add]
    by_cases hb : front a ∈ labels l <;> simp only [e,hb,ite_true,ite_false,pow_one,pow_zero] <;> ring
  have hc : (B.card : ℝ) ≤ (2:ℝ)^96 * 2^76 := by
    have ho : (labels l).card ≤ 2^96 := (size l).trans hl
    exact_mod_cast (hitCount (labels l)).trans (Nat.mul_le_mul_right _ ho)
  calc
    _ = (2:ℝ)^256 * moment l + (B.card : ℝ) * (moment l / 32) := by
      simp only [h]
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      have he : Finset.univ.filter (fun a => a ∈ B) = B := by ext a; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rw [he,Finset.sum_const,Finset.sum_const,Finset.card_univ,fintype_card_digest]
      simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ 2^256 * moment l + (2:ℝ)^96 * 2^76 * (moment l / 32) := by
      have := pos l
      gcongr
    _ ≤ _ := by
      unfold rate
      linarith only [pos l]

variable {X : Type}
def bad (_ : X) (l : Log) := 8192 ≤ repeats l

lemma threshold : (2:ℝ)^352 ≤ (33/32:ℝ)^8192 := by
  have h : (2:ℝ)^11 ≤ (33/32:ℝ)^256 := by norm_num
  rw [show 352 = 11*32 by rfl, show 8192 = 256*32 by rfl, pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

lemma finished (x : X) (l : Log) (n : ℕ) :
    (prob bad (.ret x) l : ℝ) * 2^352 ≤ rate^n * moment l := by
  rw [prob]
  split
  · rename_i hb
    rw [NNReal.coe_one,one_mul]
    exact (threshold.trans (pow_le_pow_right₀ (by norm_num) (show 8192 ≤ repeats l from hb))).trans
      (le_mul_of_one_le_left (pos l) (one_le_pow₀ rateGe))
  · rw [NNReal.coe_zero,zero_mul]
    exact mul_nonneg (pow_nonneg ratePos _) (pos l)

lemma game (p : OProg X) (n : ℕ) (l : Log) (hl : l.length + n ≤ logCap)
    (h : ∀ H, Consistent H l → (p.queries H).length ≤ n) :
    (prob bad p l : ℝ) * 2^352 ≤ rate^n * moment l := by
  induction n generalizing p l with
  | zero =>
    cases p with
    | ret x => exact finished _ _ _
    | query q c => exact (bound_zero h).elim
  | succ n ih =>
    cases p with
    | ret x => exact finished _ _ _
    | query q c =>
      rw [prob]
      cases hf : l.find? (fun e => decide (e.1 = q)) with
      | some e =>
        apply (ih (c e.2) l (by omega) (bound_found hf h)).trans
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rateGe (Nat.le_succ _)) (pos _)
      | none =>
        apply genericAvg 352 n _ (fun a => moment (l ++ [(q,a)])) _ _ (drift l q (by omega))
        exact fun a => ih (c a) _ (by simp only [List.length_append,List.length_singleton]; omega) (bound_fresh hf h a)

theorem adaptive (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob bad p [] : ℝ) ≤ (n:ℝ)/2^157 := by
  by_cases hz : n = 0
  · subst n
    cases p with
    | query q c => exact (bound_zero (L:=[]) (c:=c) (q:=q) (fun H _ => h H)).elim
    | ret x => simp [prob,bad,repeats]
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  have g := game p n [] (by simpa) (fun H _ => h H)
  rw [show moment [] = 1 by simp [moment,repeats], mul_one] at g
  have hh := g.trans (growth n hn)
  refine le_trans ?_ (div_le_div_of_nonneg_right hp (by positivity))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^195 by positivity)
  rw [mul_assoc, ←pow_add,one_mul]
  exact hh

#print axioms adaptive
end Excess180
