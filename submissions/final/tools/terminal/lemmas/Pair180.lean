import Excess180
/- Each log position can start a commitment. For each fresh query, its
   address can select a different path for each earlier commitment, and
   each path can demand many labels. Bound two hits for the same start. -/
open RecursionFast RecursionFast.PaperTheorem Multiproof.TruncatedMerkle
open scoped NNReal
open Addressed180
noncomputable section
namespace Pair180
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 40000

abbrev Plan := Log → ByteArray → Finset Label
def scan (P : Plan) (l : Log) : Log × ℕ :=
  l.foldl (fun s e => (s.1 ++ [e], s.2 + if front e.2 ∈ P s.1 e.1 then 1 else 0)) ([], 0)
def hits (P : Plan) (l : Log) := (scan P l).2

lemma hist (P : Plan) (l : Log) : (scan P l).1 = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    unfold scan at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]

lemma next (P : Plan) (l : Log) (q : ByteArray) (a : Digest) :
    hits P (l ++ [(q,a)]) = hits P l + if front a ∈ P l q then 1 else 0 := by
  have h := hist P l
  unfold hits scan at *
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,h]

def eps : ℝ := 1/2^167
lemma epos : 0 ≤ eps := by unfold eps; positivity
def reserve (n k : ℕ) : ℝ :=
  if k = 0 then (n * eps)^2 else if k = 1 then n * eps else 1
def extra (n k : ℕ) : ℝ :=
  if k = 0 then n * eps else if k = 1 then 1 else 0

lemma step (n k : ℕ) : reserve n (k+1) ≤ reserve n k + extra n k ∧
    0 ≤ extra n k ∧ 0 ≤ reserve n k ∧
    reserve n k + eps * extra n k ≤ reserve (n+1) k := by
  have := epos
  rcases k with _|(_|k)
  all_goals simp [reserve,extra]
  all_goals repeat' first | apply And.intro | positivity | nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg eps)]

lemma drift (P : Plan) (hp : ∀ l q, (P l q).card ≤ 8192) (n : ℕ) (l : Log) (q : ByteArray) :
    (∑ a : Digest, reserve n (hits P (l ++ [(q,a)]))) ≤ (2:ℝ)^256 * reserve (n+1) (hits P l) := by
  classical
  let B := satisfying fun a : Digest => front a ∈ P l q
  let k := hits P l
  obtain ⟨hs,he,_,hr⟩ := step n k
  have h (a : Digest) : reserve n (hits P (l ++ [(q,a)])) ≤
      reserve n k + if a ∈ B then extra n k else 0 := by
    have e : a ∈ B ↔ front a ∈ P l q := by simp [B,satisfying]
    rw [next]
    by_cases hb : front a ∈ P l q
    · simp only [e,hb,ite_true]; exact hs
    · simp only [e,hb,ite_false,add_zero]; exact le_rfl
  have hc : (B.card : ℝ) ≤ (2:ℝ)^256 * eps := by
    have ho : B.card ≤ 8192 * 2^76 := (hitCount (P l q)).trans (Nat.mul_le_mul_right _ (hp l q))
    apply le_trans (b:=(8192:ℝ)*2^76) (by exact_mod_cast ho)
    norm_num [eps]
  calc
    _ ≤ ∑ a : Digest, (reserve n k + if a ∈ B then extra n k else 0) := Finset.sum_le_sum fun a _ => h a
    _ = (2:ℝ)^256 * reserve n k + (B.card : ℝ) * extra n k := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      have hf : Finset.univ.filter (fun a => a ∈ B) = B := by ext a; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rw [hf,Finset.sum_const,Finset.sum_const,Finset.card_univ,fintype_card_digest]
      simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ 2^256 * reserve n k + (2:ℝ)^256 * eps * extra n k := by gcongr
    _ ≤ _ := by
      rw [mul_assoc,← mul_add]
      exact mul_le_mul_of_nonneg_left hr (by positivity)

lemma avg {I : Type} [Fintype I] (f : I → ℝ≥0) (g : I → ℝ) (z : ℝ)
    (ih : ∀ a, (f a : ℝ) ≤ g a) (hd : (∑ a : I, g a) ≤ (2:ℝ)^256*z) :
    ((((2:ℝ≥0)^256)⁻¹ * ∑ a : I, f a : ℝ≥0) : ℝ) ≤ z := by
  simp only [NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_sum]
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (Finset.sum_le_sum fun a _ => ih a).trans hd

variable {X : Type}
def bad (P : Plan) (_ : X) (l : Log) := 2 ≤ hits P l
lemma finished (P : Plan) (x : X) (l : Log) (n : ℕ) :
    (prob (bad P) (.ret x) l : ℝ) ≤ reserve n (hits P l) := by
  rw [prob]
  split
  · rename_i h
    change 2 ≤ hits P l at h
    rw [NNReal.coe_one,reserve,ite_eq_right (by omega),ite_eq_right (by omega)]
  · rw [NNReal.coe_zero]
    exact (step n _).2.2.1

lemma game (P : Plan) (hp : ∀ l q, (P l q).card ≤ 8192)
    (p : OProg X) (n : ℕ) (l : Log)
    (h : ∀ H, Consistent H l → (p.queries H).length ≤ n) :
    (prob (bad P) p l : ℝ) ≤ reserve n (hits P l) := by
  induction n generalizing p l with
  | zero =>
    cases p with
    | ret x => exact finished _ _ _ _
    | query q c => exact (bound_zero h).elim
  | succ n ih =>
    cases p with
    | ret x => exact finished _ _ _ _
    | query q c =>
      rw [prob]
      cases hf : l.find? (fun e => decide (e.1 = q)) with
      | some e =>
        apply (ih (c e.2) l (bound_found hf h)).trans
        obtain ⟨_,he,_,hr⟩ := step n (hits P l)
        exact (le_add_of_nonneg_right (mul_nonneg epos he)).trans hr
      | none =>
        apply avg _ (fun a => reserve n (hits P (l ++ [(q,a)]))) _ _ (drift P hp n l q)
        exact fun a => ih (c a) _ (bound_fresh hf h a)

def many (P : ℕ → Plan) (x : X) (l : Log) := ∃ i ∈ Finset.range logCap, bad (P i) x l
theorem adaptive (P : ℕ → Plan) (hp : ∀ i l q, (P i l q).card ≤ 8192) (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob (many P) p [] : ℝ) ≤ (n:ℝ)/2^142 := by
  have hu := prob_exists_le (Finset.range logCap) (fun i => bad (P i)) p []
  have hm : (prob (many P) p [] : ℝ) ≤ ((∑ i ∈ Finset.range logCap, prob (bad (P i)) p [] : ℝ≥0) : ℝ) := by
    exact_mod_cast hu
  rw [NNReal.coe_sum] at hm
  apply hm.trans
  calc
    _ ≤ ∑ _i ∈ Finset.range logCap, ((n:ℝ)*eps)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have g := game (P i) (hp i) p n [] (fun H _ => h H)
      simpa only [show hits (P i) [] = 0 from rfl, reserve,ite_true] using g
    _ = (2:ℝ)^96 * ((n:ℝ)*eps)^2 := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hcap : (logCap:ℝ) = 2^96 := by exact_mod_cast (show logCap = 2^96 from rfl)
      rw [hcap]
    _ ≤ (2:ℝ)^96 * ((n:ℝ)*eps * (2^96*eps)) := by
      have hx : (n:ℝ) ≤ 2^96 := by unfold logCap at hn; exact_mod_cast hn
      have := epos
      rw [sq];gcongr
    _ = _ := by unfold eps; ring
#print axioms adaptive
end Pair180
