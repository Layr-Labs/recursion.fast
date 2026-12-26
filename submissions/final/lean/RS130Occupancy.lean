import RS130Guess

namespace Lvm6.Balanced.Adaptive.DensePrefix.Guess
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Pair score in natural logarithms. -/
def pairs (v : ℝ) (i : Nat) :=
  if 3 ≤ i then v + bonus i else if 2 ≤ i then v else 0

theorem pairs_mono {v : ℝ} (hv : 0 ≤ v) : Monotone (pairs v) := by
  apply monotone_nat_of_le_succ
  intro i
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold pairs bonus
  split_ifs <;> first | omega | linarith

/-- The grid's constant tail overcounts exactly one bit at occupancy three. -/
theorem correct_three {t : Nat} (ht : 3 ≤ t) (p v : ℝ) :
    binMean t p (numericScore 0 (v + 5/2*Real.log 2) v True) =
    binMean t p (pairs v) + binMass t p 3 * Real.log 2 := by
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have he (i : Nat) : numericScore 0 (v + 5/2*Real.log 2) v True i =
      pairs v i + (if i = 3 then Real.log 2 else 0) := by
    have le : v ≤ v + 5/2*Real.log 2 := by linarith
    simp only [numericScore,pairs,bonus,mul_zero,zero_add,le,and_true,true_and]
    split_ifs <;> first | omega | ring
  rw [binMean_sum,binMean_sum]
  simp only [he,mul_add,sum_add_distrib,mul_ite,mul_zero]
  rw [sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le ht))]

def triples (t : Nat) := (t * (t-1) / 2) * (t-2) / 3

theorem triples_eq (t : Nat) : triples t = t.choose 3 := by
  unfold triples
  rw [← Nat.choose_two_right, ← Nat.choose_succ_right_eq t 2, Nat.mul_div_cancel _ (by decide)]

/-- Numerators over the shared denominator G^t. Here b is the magnitude
of the negative star intercept. The two subtractions
saturate at zero, which is also a lower bound for the expected score. -/
def exactValue (G l t a b v w : Nat) (pre : Bool) : Nat :=
  let den := G^t
  let z := (G-l)^t
  let o := t*l*(G-l)^(t-1)
  let d := t*(t-1)/2*l^2*(G-l)^(t-2)
  let r := triples t*l^3*(G-l)^(t-3)
  let pair := (v + 5*2^47)*den - ((v + 5*2^47)*(z+o) + 5*2^47*d + scale*r)
  let star := a*t*l*G^(t-1) + b*(z+o+d) + v*d - (b*den + a*(o+2*d))
  w * (if pre then max pair star else pair) / den

def payoff (a b v : ℝ) (inside : Prop) (i : Nat) : ℝ :=
  if inside ∧ 3 ≤ i ∧ v + bonus i ≤ (i : ℝ)*a+b then (i : ℝ)*a+b else pairs v i

private theorem pair_le (a b v : ℝ) (inside : Prop) (i : Nat) :
    pairs v i ≤ payoff a b v inside i := by
  unfold payoff
  split
  · next h => simpa only [pairs,h.2.1,ite_true] using h.2.2
  · exact le_rfl

private theorem payoff_mono {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (b : ℝ) (inside : Prop) :
    Monotone (payoff a b v inside) := by
  intro i j ij
  rw [payoff]
  split
  · next h =>
      have u := h.2.1.trans ij
      have m := add_le_add_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ij : (i:ℝ) ≤ j) ha) b
      unfold payoff
      simp only [h.1,u,true_and,pairs,ite_true]
      split <;> linarith
  · exact (pairs_mono hv ij).trans (pair_le _ _ _ _ _)

private theorem pair_bound {t : Nat} (ht : 3 ≤ t) {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (a b v : ℝ) (inside : Prop) :
    (v + 5/2*Real.log 2) - ((v + 5/2*Real.log 2)*(binMass t p 0 + binMass t p 1) +
      5/2*Real.log 2 * binMass t p 2 + Real.log 2 * binMass t p 3) ≤
      binMean t p (payoff a b v inside) := by
  refine le_trans ?_ (binMean_mono_score t hp h1 (pair_le a b v inside))
  have h := binMean_corrected (t := t) (by omega) p 0 (v + 5/2*Real.log 2)
    (v + 5/2*Real.log 2) (v + 5/2*Real.log 2) (5/2*Real.log 2)
  have he : binMean t p (fun i => (i:ℝ)*0+(v + 5/2*Real.log 2) -
      (if i = 0 then v + 5/2*Real.log 2 else 0) -
      (if i = 1 then v + 5/2*Real.log 2 else 0) -
      (if i = 2 then 5/2*Real.log 2 else 0)) =
      binMean t p (numericScore 0 (v + 5/2*Real.log 2) v True) := by
    congr 1
    funext i
    have le : v ≤ v + 5/2*Real.log 2 := le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    simp only [numericScore,mul_zero,zero_add,le,and_true,true_and]
    split_ifs <;> first | omega | ring
  rw [he,correct_three ht] at h
  linarith only [h]

private theorem star_bound {t : Nat} (ht : 3 ≤ t) {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (a b v : ℝ) :
    a*t*p + b*(binMass t p 0 + binMass t p 1 + binMass t p 2) + v*binMass t p 2 -
      (b + a*(binMass t p 1 + 2*binMass t p 2)) ≤
      binMean t p (payoff a (-b) v True) := by
  have h := binMean_corrected (t := t) (by omega) p a (-b) (-b) (a-b) (2*a-b-v)
  refine le_trans (le_of_eq (Eq.trans ?_ h.symm)) (binMean_mono_score t hp h1 ?_)
  · ring
  intro i
  by_cases small : i < 3
  · interval_cases i <;> norm_num [payoff,pairs]
  have ge : 3 ≤ i := by omega
  simp only [payoff,pairs,ge,true_and,ite_true,show i ≠ 0 by omega,show i ≠ 1 by omega,
    show i ≠ 2 by omega,ite_false,sub_zero]
  split <;> linarith

private theorem mass_eq {G l t i : Nat} (hg : 0 < G) (hi : i ≤ t) :
    (G:ℝ)^t * binMass t ((l:ℝ)/G) i =
      (t.choose i:ℝ)*l^i*((G:ℝ)-l)^(t-i) := by
  have hG : (G:ℝ) ≠ 0 := by positivity
  unfold binMass
  rw [show 1-(l:ℝ)/G = (G-l)/G by field_simp,div_pow,div_pow]
  field_simp
  ring_nf
  rw [← pow_add,Nat.add_sub_of_le hi]

private theorem sat_le {x y : Nat} {s : ℝ} (nonneg : 0 ≤ s)
    (h : ((x:ℝ) - y)*unitLog ≤ s) : ((x-y:Nat):ℝ)*unitLog ≤ s := by
  by_cases le : y ≤ x
  · rwa [Nat.cast_sub le]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge le),Nat.cast_zero,zero_mul]
    exact nonneg

/-- Integer division rounds down once after weighting. Monotonicity carries
the lower endpoint estimate across the entire cell. -/
theorem exactValue_le {G l t : Nat} (hg : 0 < G) (hl : l ≤ G) (ht : 3 ≤ t)
    {q : ℝ} (low : (l:ℝ)/G ≤ q) (high : q ≤ 1) (a b v w : Nat) (pre : Bool) :
    (exactValue G l t a b v w pre : ℝ)*unitLog ≤ (w:ℝ) *
      binMean t q (payoff (a*unitLog) (-(b*unitLog)) (v*unitLog) (pre = true)) := by
  let p := (l:ℝ)/G
  let f := payoff (a*unitLog) (-(b*unitLog)) (v*unitLog) (pre = true)
  have hp : 0 ≤ p := by unfold p; positivity
  have h1 : p ≤ 1 := low.trans high
  have up := unitLog_pos
  have hn : 0 ≤ binMean t p f := by
    rw [binMean_sum]
    have h0 := sub_nonneg.mpr h1
    exact sum_nonneg fun i _ => mul_nonneg (by unfold binMass; positivity)
      (le_trans (by unfold pairs bonus; have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
                    split_ifs <;> positivity) (pair_le _ _ _ _ _))
  have cast (n : Nat) (z : (n:ℝ)*unitLog ≤ (G:ℝ)^t * binMean t p f) :
      (((w*n/G^t : Nat):ℝ))*unitLog ≤ (w:ℝ)*binMean t q f := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (binMean_mono t hp low high (payoff_mono (by positivity) (by positivity) _ _))
      (Nat.cast_nonneg w))
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (G:ℝ)^t by positivity)
    have h : ((w*n/G^t:Nat):ℝ)*(G:ℝ)^t ≤ (w:ℝ)*n := by
      exact_mod_cast Nat.div_mul_le_self (w*n) (G^t)
    linarith only [mul_le_mul_of_nonneg_right h up.le,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg w)]
  have m0 := mass_eq (l := l) (t := t) hg (show 0 ≤ t by omega)
  have m1 := mass_eq (l := l) (t := t) hg (show 1 ≤ t by omega)
  have m2 := mass_eq (l := l) (t := t) hg (show 2 ≤ t by omega)
  have m3 := mass_eq (l := l) (t := t) hg ht
  simp only [Nat.choose_zero_right,Nat.choose_one_right,Nat.cast_one,pow_zero,pow_one,
    Nat.sub_zero,one_mul] at m0 m1
  have mean : (l:ℝ)*G^(t-1) = (G:ℝ)^t * p := by
    unfold p
    have H : (0:ℝ) < G := by positivity
    field_simp
    ring_nf
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
  have nn := mul_nonneg (show (0:ℝ) ≤ (G:ℝ)^t by positivity) hn
  unfold exactValue
  apply cast
  have pair := mul_le_mul_of_nonneg_left
    (pair_bound ht hp h1 (a*unitLog) (-(b*unitLog)) (v*unitLog) (pre = true))
    (show (0:ℝ) ≤ (G:ℝ)^t by positivity)
  have star := mul_le_mul_of_nonneg_left
    (star_bound ht hp h1 (a*unitLog) (b*unitLog) (v*unitLog))
    (show (0:ℝ) ≤ (G:ℝ)^t by positivity)
  change _ ≤ (G:ℝ)^t * binMean t p f at pair
  have log : Real.log 2 = (2:ℝ)^48 * unitLog := by unfold unitLog; field_simp
  rw [log] at pair
  cases pre <;> simp only [Bool.false_eq_true,ite_true,ite_false,Nat.cast_max]
  · apply sat_le nn
    simp only [← Nat.choose_two_right,triples_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_sub hl,← m0,← m1,← m2,← m3,scale]
    unfold p at pair ⊢
    linarith only [pair]
  · rw [max_mul_of_nonneg _ _ up.le]
    apply max_le
    · apply sat_le nn
      simp only [← Nat.choose_two_right,triples_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
        Nat.cast_ofNat,Nat.cast_sub hl,← m0,← m1,← m2,← m3,scale]
      unfold p at pair ⊢
      linarith only [pair]
    · apply sat_le nn
      simp only [← Nat.choose_two_right,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
        Nat.cast_sub hl,← m0,← m1,← m2,mul_assoc ((a:ℝ)*t) (l:ℝ),mean]
      simp only [f] at *
      unfold p at star ⊢
      linarith only [star]

end
end Lvm6.Balanced.Adaptive.DensePrefix.Guess
