import RecursionFast.Contract
import BalancedProof8

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

variable {F I J B : Type} [Field F] [Fintype J] {d m N : Nat} {ε : ℝ}

def prefixFreq (P : Finset J) (p : J → ℝ) (j : J) : ℝ :=
  if j ∈ P then p j else 0

def Witness (embed : I ↪ F) (u : J → I) (P : Finset J) (p : J → ℝ)
    (d m N : Nat) (ε : ℝ) : Prop :=
  (∀ t, BandMarks embed u P p t d m N ε) ∧
  (∑ j, p j) = m ∧ ((d+1 : Nat) : ℝ) ≤ ∑ j, prefixFreq P p j ∧
  (∑ j, p j ^ 2) ≤ d + ((m : ℝ)-d)/N ∧
  (∀ j, 0 ≤ p j ∧ p j ≤ 1) ∧
  ∀ i ∈ P, ∀ j ∉ P, p j ≤ p i

theorem witness_of_marks [Fintype B] [Nonempty B]
    (embed : I ↪ F) (u : J → I) (support : Finset J) (inj : Set.InjOn u ↑support)
    (marks : B → Finset J) (valid : ∀ i, marks i ⊆ support)
    (size : ∀ i, (marks i).card = m)
    (overlap : ∀ i j, i ≠ j → (marks i ∩ marks j).card ≤ d)
    (shared : ∀ t, ∀ e : Fin t ↪ B, ∃ W : RSSpace F (Fin t) (d+1), rsSeparate W ∧
        ∀ j i k, j ∈ marks (e i) → j ∈ marks (e k) →
          W ≤ LinearMap.ker (rsRow (d+1) (embed (u j)) i k))
    (p r : ℕ) (hp : 0 < p) (pos : 0 < N) (ak : d+1 ≤ m)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p + 1 / ((d+1 : Nat) : ℝ) ≤ ε)
    (suff : Fintype.card J * (d+1) ≤ r * m)
    (keep : N * r ^ (p+1) ≤ Fintype.card B * (d+1) ^ (p+1)) :
    ∃ P q, Witness embed u P q d m N (ε * (d+1 : Nat)) := by
  let w := fun i j => if j ∈ marks i then (1:ℝ) else 0
  have mass (i) : ∑ j, w i j = (m : ℝ) := by
    unfold w
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,size]
  obtain ⟨S,_,ne,hn,P,_,reaches,loss,sorted⟩ :=
    choose_sorted univ univ_nonempty univ w p hp (by positivity) margin
      (fun i _ j _ => by unfold w; split <;> simp) mass (Nat.cast_le.mpr ak) r N
      (by rw [card_univ]; exact_mod_cast suff) (by rw [card_univ]; exact_mod_cast keep)
  have ps : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
  let raw := fun i : ↥S => marks i.val
  have freq : sublistFreq S marks = fun j => (markCount raw j : ℝ) / Fintype.card ↥S := by
    funext j
    rw [Fintype.card_coe,sublistFreq,← sum_attach S (fun i => if j ∈ marks i then (1:ℝ) else 0),
      ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have mon := normalized_moments raw pos (by simpa using hn : N ≤ Fintype.card ↥S)
    (Nat.le_of_succ_le ak) (fun _ => size _) (fun i j h => overlap _ _ (mt Subtype.ext h))
  refine ⟨P,sublistFreq S marks,fun t => BandMarks.of_sublist embed u P support inj marks
    valid (fun i => (size i).le) S hn loss (shared t),by rw [freq]; exact mon.1,?_,
    by rw [freq]; exact mon.2,?_,?_⟩
  · unfold prefixFreq
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    unfold sublistFreq
    rw [← sum_div,le_div_iff₀ ps,sum_comm]
    exact reaches
  · rw [freq]
    intro j
    have pb : (0 : ℝ) < Fintype.card ↥S := by rwa [Fintype.card_coe]
    exact ⟨by positivity, (div_le_one pb).mpr (Nat.cast_le.mpr (markCount_le raw j))⟩
  · intro i hi j hj
    exact div_le_div_of_nonneg_right (sorted i hi j (mem_univ _) hj) ps.le

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

structure Trial where
  t : ℕ
  g : ℝ
  r : ℝ
  x : ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  v : ℝ
  K : ℝ

def Trial.Valid (T : Trial) (N : ℕ) : Prop :=
  0 < T.t ∧ T.t ≤ N ∧ 0 < T.g ∧ 0 < T.r ∧ 0 < T.x ∧ T.x ≤ 1 ∧ 0 ≤ T.z ∧
  T.a ≤ Real.log (T.r/T.x) ∧ T.b ≤ Real.log (T.g*T.x) ∧ T.v ≤ Real.log (1+T.z) ∧
  T.a ≤ T.K ∧ T.v ≤ T.K ∧ 0 ≤ T.v ∧ 3*T.a+T.b-T.v ≤ T.K

def Trial.cost (T : Trial) (n q d m N : ℕ) (ε : ℝ) :=
  bandCost n q T.t d m N T.g T.r T.x T.z T.K ε

def Trial.score (T : Trial) (inside : Prop) (u : ℝ) : ℝ :=
  binMean T.t u (fun c => if inside ∧ 3 ≤ c ∧ T.v ≤ (c : ℝ)*T.a+T.b
    then (c : ℝ)*T.a+T.b else if 2 ≤ c then T.v else 0)

theorem Trial.eq_score {J : Type} (T : Trial) (P : Finset J) (j : J) (u : ℝ) :
    T.score (j ∈ P) u = binMean T.t u (roundedScore T.a T.b T.v P j) := by
  unfold Trial.score
  congr 1
  funext c
  unfold roundedScore useStar
  split_ifs <;> rfl

structure Mixture where
  count : ℕ
  trial : Fin count → Trial
  w : Fin count → ℝ
  D : ℝ
  H : ℝ
  B : ℝ
  lo : ℝ
  hi : ℝ

def Mixture.Valid (M : Mixture) (n q d m N : ℕ) (ε : ℝ) : Prop :=
  (∀ i, (M.trial i).Valid N) ∧ (∀ i, 0 ≤ M.w i) ∧ 0 < ∑ i, M.w i ∧
  M.H ≤ 0 ∧ 0 ≤ M.B ∧
  (∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ inside : Prop,
    (inside → M.lo ≤ u) → (¬inside → u ≤ M.hi) →
    u ≤ M.D + M.H * (if inside then u else 0) + M.B*u^2 +
      ∑ i, M.w i * (M.trial i).score inside u) ∧
  n*M.D + M.H*((d+1 : Nat) : ℝ) + M.B*(d + ((m:ℝ)-d)/N) +
    ∑ i, M.w i * ((M.trial i).cost n q d m N ε + Real.log ((2:ℝ)^261)) ≤ m

variable {F I J : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {d m N : Nat} {ε : ℝ}

theorem mixture_bound (embed : I ↪ F) (bad : Finset (J → I)) (ne : bad.Nonempty)
    (P : (J → I) → Finset J) (p : (J → I) → J → ℝ)
    (wit : ∀ u ∈ bad, Witness embed u (P u) (p u) d m N ε)
    (M : Mixture) (ok : M.Valid (Fintype.card J) (Fintype.card I) d m N ε)
    (band : ∀ u ∈ bad, ∀ j, (j ∈ P u → M.lo ≤ p u j) ∧ (j ∉ P u → p u j ≤ M.hi)) :
    Real.log ((2:ℝ)^261) ≤ Real.log ((Fintype.card (J → I) : ℝ) / bad.card) := by
  obtain ⟨trials,weights,pos,hH,hB,point,budget⟩ := ok
  refine conditional_dual bad ne p (fun u => prefixFreq (P u) (p u))
    (fun i u j => (M.trial i).score (j ∈ P u) (p u j)) M.w
    (fun i => (M.trial i).cost (Fintype.card J) (Fintype.card I) d m N ε)
    m (↑(d+1 : Nat)) (d + ((m:ℝ)-d)/N) M.D M.H M.B _ _
    (fun u hu => (wit u hu).2.1) (fun u hu => (wit u hu).2.2.1)
    (fun u hu => (wit u hu).2.2.2.1) weights pos hH hB ?_ ?_ budget
  · intro u hu j
    obtain ⟨lo,hi⟩ := (wit u hu).2.2.2.2.1 j
    have h := point (p u j) lo hi (j ∈ P u) (band u hu j).1 (band u hu j).2
    unfold prefixFreq
    by_cases hj : j ∈ P u
    · simp only [if_pos hj] at h ⊢
      exact h
    · simp only [if_neg hj] at h ⊢
      exact h
  · intro i
    obtain ⟨ht,cap,hg,hr,hx,le,hz,ha,hb,hv,hK,hp,h0,hs⟩ := trials i
    letI : NeZero (M.trial i).t := ⟨ht.ne'⟩
    simp_rw [Trial.eq_score]
    exact iid_conditional (t := (M.trial i).t) (d := d) (m := m) (N := N) (ε := ε) embed hg hr hx le hz ha hb hv hK hp h0 hs cap P p bad ne
      (fun u hu => (wit u hu).1 _)

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

/-- The input represents a lower bound y/S on a positive mantissa.
Only downward rounding is used. -/
def rsBinary (S : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, y =>
    let w := y*y/S
    if 2*S ≤ w then 2^k + rsBinary S k (w/2) else rsBinary S k w

theorem rs_binary_floor {S a b : Nat} (hs : 0 < S) (h : S ≤ a/b) (hb : 0 < b) :
    (↑(a/b) : ℝ) / S ≤ (a : ℝ) / (b*S : ℕ) := by
  have sp : 0 < (S : ℝ) := by exact_mod_cast hs
  have bp : 0 < (b : ℝ) := by exact_mod_cast hb
  rw [Nat.cast_mul,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ bp).mpr (by exact_mod_cast Nat.div_mul_le_self a b)) sp.le

theorem rs_binary_bound {S : Nat} (hs : 0 < S) (k y : Nat) (hy : S ≤ y) :
    (rsBinary S k y : ℝ) * Real.log 2 ≤ (2:ℝ)^k * Real.log ((y : ℝ)/S) := by
  have sp : 0 < (S : ℝ) := by exact_mod_cast hs
  have yp : 0 < (y : ℝ) := by exact_mod_cast hs.trans_le hy
  induction k generalizing y with
  | zero =>
    simp only [rsBinary,Nat.cast_zero,zero_mul,pow_zero,one_mul]
    exact Real.log_nonneg ((one_le_div sp).mpr (by exact_mod_cast hy))
  | succ k ih =>
    let w := y*y/S
    have hw : S ≤ w := (Nat.le_div_iff_mul_le hs).mpr (Nat.mul_le_mul hy hy)
    have wp : 0 < (w : ℝ) := by exact_mod_cast hs.trans_le hw
    have lw : Real.log ((w : ℝ)/S) ≤ 2 * Real.log ((y : ℝ)/S) := by
      have h := rs_binary_floor hs hw hs
      rw [Nat.cast_mul,Nat.cast_mul,← sq (y : ℝ),← sq (S : ℝ),← div_pow] at h
      simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (div_pos wp sp) h
    rw [rsBinary,pow_succ]
    change (↑(if 2*S ≤ w then 2^k + rsBinary S k (w/2) else rsBinary S k w) : ℝ) * _ ≤ _
    split
    · next h =>
      have hw2 : S ≤ w/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
      have wp2 : 0 < (↑(w/2) : ℝ) := by exact_mod_cast hs.trans_le hw2
      have f := rs_binary_floor hs hw2 (by decide : 0 < 2)
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm,div_mul_eq_div_div] at f
      have log := Real.log_le_log (div_pos wp2 sp) f
      rw [Real.log_div (div_pos wp sp).ne' (by norm_num)] at log
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_mul]
      have h1 := ih (w/2) hw2 wp2
      have h2 := mul_le_mul_of_nonneg_left (log.trans (sub_le_sub lw (le_refl (Real.log 2)))) (show 0 ≤ (2:ℝ)^k by positivity)
      linarith
    · rw [mul_assoc]
      exact (ih w hw wp).trans (mul_le_mul_of_nonneg_left lw (by positivity))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

theorem rs_log_lo (y p q c : Nat) {u : ℝ} (hy : 2^100 ≤ y)
    (bits : rsBinary (2^100) 48 y = c)
    (arg : (y : ℝ) / (↑(2^100 : Nat) : ℝ) * 2^p ≤ u * 2^q) :
    ((c : ℝ) / 2^48 + p - q) * Real.log 2 ≤ Real.log u := by
  have sp : 0 < (2^100 : Nat) := by positivity
  have yp : 0 < (y : ℝ) := by exact_mod_cast sp.trans_le hy
  have left : 0 < (y : ℝ) / (↑(2^100 : Nat) : ℝ) * 2^p := by positivity
  have up : 0 < u := pos_of_mul_pos_left (left.trans_le arg) (by positivity)
  have h := Real.log_le_log left arg
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul up.ne' (by positivity),
    Real.log_pow,Real.log_pow] at h
  have b := rs_binary_bound sp 48 y hy
  rw [bits] at b
  norm_num at b ⊢
  linarith

theorem rs_log_hi (y p q c : Nat) {u : ℝ} (hy : 2^100 ≤ y)
    (bits : rsBinary (2^100) 48 y = c) (hu : 0 < u)
    (arg : (y : ℝ) / (↑(2^100 : Nat) : ℝ) * 2^p ≤ u⁻¹ * 2^q) :
    Real.log u ≤ -((c : ℝ) / 2^48 + p - q) * Real.log 2 := by
  have h := rs_log_lo y p q c hy bits arg
  rw [Real.log_inv] at h
  linarith

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive.DensePrefix
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

/-- Raw nonnegative fractions. Denominators are encoded as predecessors. -/
structure Ratio where
  num : Nat
  pred : Nat

namespace Ratio
def den (x : Ratio) := x.pred+1
def val (x : Ratio) : ℝ := x.num / (x.den : ℝ)
def nat (a : Nat) : Ratio := ⟨a,0⟩
def add (x y : Ratio) : Ratio := ⟨x.num*y.den+x.den*y.num,x.den*y.den-1⟩
def mul (x y : Ratio) : Ratio := ⟨x.num*y.num,x.den*y.den-1⟩
def pow (x : Ratio) (n : Nat) : Ratio := ⟨x.num^n,x.den^n-1⟩
def inv (x : Ratio) : Ratio := ⟨x.den,x.num-1⟩
def le (x y : Ratio) : Bool := decide (x.num*y.den ≤ y.num*x.den)
theorem pos (x : Ratio) : 0 < x.den := Nat.succ_pos _
theorem den_pos (x : Ratio) : (0 : ℝ) < x.den := by exact_mod_cast x.pos

theorem positive {x : Ratio} (h : 0 < x.num) : 0 < x.val :=
  div_pos (by exact_mod_cast h) x.den_pos

theorem le_val {x y : Ratio} (h : x.le y = true) : x.val ≤ y.val := by
  rw [val,val,div_le_div_iff₀ x.den_pos y.den_pos]
  unfold le at h
  exact_mod_cast of_decide_eq_true h

@[simp] theorem val_nat (a : Nat) : (nat a).val = (a : ℝ) := by simp [val,nat,den]

@[simp] theorem val_add (x y : Ratio) : (x.add y).val = x.val+y.val := by
  have E : (x.add y).den = x.den*y.den := Nat.sub_add_cancel (Nat.mul_pos x.pos y.pos)
  have hx := x.den_pos
  have hy := y.den_pos
  rw [val,E,val,val]
  change ((↑(x.num*y.den+x.den*y.num : Nat) : ℝ) / _) = _
  push_cast
  field_simp

@[simp] theorem val_mul (x y : Ratio) : (x.mul y).val = x.val*y.val := by
  have E : (x.mul y).den = x.den*y.den := Nat.sub_add_cancel (Nat.mul_pos x.pos y.pos)
  rw [val,E,val,val,div_mul_div_comm]
  simp only [mul,Nat.cast_mul]

@[simp] theorem val_pow (x : Ratio) (n : Nat) : (x.pow n).val = x.val^n := by
  have E : (x.pow n).den = x.den^n := Nat.sub_add_cancel (pow_pos x.pos n)
  rw [val,E,val,div_pow]
  simp only [pow,Nat.cast_pow]

theorem val_inv {x : Ratio} (h : 0 < x.num) : x.inv.val = x.val⁻¹ := by
  have E : x.inv.den = x.num := Nat.sub_add_cancel h
  rw [val,E,val,inv_div]
  rfl
end Ratio
end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

def unitLog : ℝ := Real.log 2 / 2^48
theorem unitLog_pos : 0 < unitLog := div_pos (Real.log_pos (by norm_num)) (by positivity)

/-- The mantissa is a witness. Both its direction and its 48 binary
digits are checked by the kernel. -/
structure LogBits where
  y : Nat
  p : Nat
  q : Nat

def LogBits.lower (c : LogBits) : ℤ :=
  (rsBinary (2^100) 48 c.y : ℤ) + ((c.p : ℤ) - c.q)*2^48

def LogBits.arg (c : LogBits) : Ratio := ⟨c.y*2^c.p,2^100*2^c.q-1⟩

theorem LogBits.value (c : LogBits) :
    c.arg.val = (c.y : ℝ) / ↑(2^100 : Nat) * 2^c.p / 2^c.q := by
  have E : c.arg.den = 2^100*2^c.q := Nat.sub_add_cancel (show 0 < (2:Nat)^100*2^c.q by positivity)
  rw [Ratio.val,E]
  change ((↑(c.y*2^c.p : Nat) : ℝ) / _) = _
  push_cast
  field_simp

theorem LogBits.sound (c : LogBits) (hy : 2^100 ≤ c.y) :
    (c.lower : ℝ)*unitLog ≤ Real.log c.arg.val := by
  have h := rs_log_lo c.y c.p c.q _ (u := c.arg.val) hy rfl (by
    rw [value,div_mul_cancel₀ _ (by positivity)])
  refine le_trans (le_of_eq ?_) h
  unfold lower unitLog
  push_cast
  ring

theorem LogBits.lower_bound (c : LogBits) (hy : 2^100 ≤ c.y) {x : Ratio}
    (h : c.arg.le x = true) : (c.lower : ℝ)*unitLog ≤ Real.log x.val := by
  have p : 0 < c.y := (by positivity : 0 < 2^100).trans_le hy
  exact (c.sound hy).trans (Real.log_le_log (by rw [value]; positivity) (Ratio.le_val h))

theorem LogBits.upper_bound (c : LogBits) (hy : 2^100 ≤ c.y) {u : ℝ} (pos : 0 < u)
    (h : c.arg.val*u ≤ 1) : Real.log u ≤ -(c.lower : ℝ)*unitLog := by
  have p : 0 < c.y := (by positivity : 0 < 2^100).trans_le hy
  have up : c.arg.val ≤ u⁻¹ := by rw [← one_div]; exact (le_div_iff₀ pos).mpr h
  have log := (c.sound hy).trans (Real.log_le_log (by rw [value]; positivity) up)
  rw [Real.log_inv] at log
  linarith

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

/-- Each unique test is stored once. The mixture weights are separate. -/
structure RawTrial where
  t : Nat
  z : Ratio
  x : Ratio
  g : Ratio
  r : Ratio
  la : LogBits
  lb : LogBits
  lv : LogBits
  lx : LogBits
  lu : LogBits

namespace RawTrial
def A (R : RawTrial) := R.la.lower
def B (R : RawTrial) := R.lb.lower
def V (R : RawTrial) := R.lv.lower
def K (R : RawTrial) := max (max R.A R.V) (3*R.A + R.B - R.V)
def trial (R : RawTrial) : Trial :=
  ⟨R.t,R.g.val,R.r.val,R.x.val,R.z.val,R.A*unitLog,R.B*unitLog,R.V*unitLog,R.K*unitLog⟩

def good (R : RawTrial) (N : Nat) : Bool :=
  decide (2 ≤ R.t) && decide (R.t ≤ N) &&
  decide (0 < R.g.num) && decide (0 < R.r.num) && decide (0 < R.x.num) &&
  R.x.le (.nat 1) && decide (2^100 ≤ R.la.y) && decide (2^100 ≤ R.lb.y) &&
  decide (2^100 ≤ R.lv.y) && decide (2^100 ≤ R.lx.y) && decide (2^100 ≤ R.lu.y) &&
  R.la.arg.le (R.r.mul R.x.inv) && R.lb.arg.le (R.g.mul R.x) &&
  R.lv.arg.le ((Ratio.nat 1).add R.z) && R.lx.arg.le R.x &&
  decide (0 ≤ R.A) && decide (0 ≤ R.V)

theorem valid (R : RawTrial) (N : Nat) (ok : R.good N = true) :
    R.trial.Valid N ∧ 2 ≤ R.t ∧ 0 ≤ R.A ∧ 0 ≤ R.V ∧
    (R.lx.lower : ℝ)*unitLog ≤ Real.log R.x.val ∧ 2^100 ≤ R.lu.y := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨ht,cap,hg,hr,hx,le,ya,yb,yv,yx,yu,aa,ab,av,ax,ha,hv⟩ := ok
  refine ⟨?_,ht,ha,hv,LogBits.lower_bound _ yx ax,yu⟩
  have ratio := LogBits.lower_bound _ ya aa
  rw [Ratio.val_mul,Ratio.val_inv hx,← div_eq_mul_inv] at ratio
  have product := LogBits.lower_bound _ yb ab
  rw [Ratio.val_mul] at product
  have pair := LogBits.lower_bound _ yv av
  rw [Ratio.val_add,Ratio.val_nat,Nat.cast_one] at pair
  have one := Ratio.le_val le
  rw [Ratio.val_nat,Nat.cast_one] at one
  have hk : R.A ≤ R.K := le_trans (le_max_left _ _) (le_max_left _ _)
  have vk : R.V ≤ R.K := le_trans (le_max_right _ _) (le_max_left _ _)
  have sk : 3*R.A + R.B - R.V ≤ R.K := le_max_right _ _
  have ps := unitLog_pos
  refine ⟨by change 0 < R.t; omega,cap,Ratio.positive hg,Ratio.positive hr,Ratio.positive hx,
    one,show 0 ≤ R.z.val by unfold Ratio.val; positivity,ratio,product,pair,
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr hk) ps.le,
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr vk) ps.le,
    mul_nonneg (show (0:ℝ) ≤ R.V by exact_mod_cast hv) ps.le,?_⟩
  have h := mul_le_mul_of_nonneg_right (show ((↑(3*R.A + R.B - R.V : ℤ)) : ℝ) ≤ R.K by exact_mod_cast sk) ps.le
  push_cast at h
  simp only [trial]
  linarith only [h]

end RawTrial
end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
set_option autoImplicit false
set_option maxRecDepth 1500
set_option maxHeartbeats 850000
noncomputable section
namespace RawTrial

def mass (R : RawTrial) (d : Nat) : ℝ :=
  starMass R.t R.g.val R.r.val +
    (1 + (R.t.choose 2 : ℝ)*R.z.val*(R.x.val + (d : ℝ)/2^64))

def plus (R : RawTrial) (d : Nat) : Ratio :=
  let one := Ratio.nat 1
  let pair := ((Ratio.nat (R.t*(R.t-1)/2)).mul R.z).mul (R.x.add ⟨d,2^64-1⟩)
  (one.add pair).add (R.g.mul ((one.add R.r).pow R.t))

def minus (R : RawTrial) : Ratio :=
  R.g.mul (((Ratio.nat 1).add ((Ratio.nat R.t).mul R.r)).add
    ((Ratio.nat (R.t*(R.t-1)/2)).mul (R.r.pow 2)))

def checkMass (R : RawTrial) (d : Nat) : Bool :=
  (R.lu.arg.mul (R.plus d)).le ((Ratio.nat 1).add (R.lu.arg.mul R.minus))

theorem mass_pos (R : RawTrial) (d : Nat) : 0 < R.mass d := by
  have hn (r : Ratio) : 0 ≤ r.val := by unfold Ratio.val; positivity
  have star := sum_nonneg (s := (univ : Finset (RSChoice (Fin R.t))))
    (fun c _ => starWeight_nonneg (hn R.g) (hn R.r) c)
  rw [starWeight_sum,Fintype.card_fin] at star
  have hz := hn R.z
  have hx := hn R.x
  unfold mass
  apply add_pos_of_nonneg_of_pos star
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hz) (add_nonneg hx (by positivity)))

private theorem alg (g x y z p : ℝ) :
    g*(x-1-y-z)+p = (p+g*x)-g*(1+y+z) := by ring

private theorem frac (d k : Nat) (hk : 0 < k) :
    (Ratio.mk d (k-1)).val = (d : ℝ)/k := by
  rw [Ratio.val,show (Ratio.mk d (k-1)).den = k from Nat.sub_add_cancel hk]

theorem mass_eq (R : RawTrial) (d : Nat) :
    R.mass d = (R.plus d).val - R.minus.val := by
  simp only [plus,minus,← Nat.choose_two_right,Ratio.val_mul,Ratio.val_pow,Ratio.val_add,Ratio.val_nat,
    Nat.cast_one,frac d (2^64) (by decide),Nat.cast_pow,Nat.cast_ofNat]
  exact alg _ _ _ _ _

theorem mass_bound (R : RawTrial) (d : Nat) (hy : 2^100 ≤ R.lu.y)
    (ok : R.checkMass d = true) :
    Real.log (R.mass d) ≤ -(R.lu.lower : ℝ)*unitLog := by
  refine LogBits.upper_bound R.lu hy (R.mass_pos d) ?_
  unfold checkMass at ok
  have h := Ratio.le_val ok
  rw [mass_eq,mul_sub,sub_le_iff_le_add]
  rw [Ratio.val_mul,Ratio.val_add,Ratio.val_nat,Nat.cast_one,Ratio.val_mul] at h
  exact h

end RawTrial
end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 850000
noncomputable section

structure Layer where
  n : Nat
  d : Nat
  m : Nat
  N : Nat
  e : Nat

def Layer.loss (L : Layer) : ℝ := ((L.e : ℝ)/1000) * (L.d+1 : Nat)

def RawTrial.testFee (R : RawTrial) (L : Layer) (fee : ℤ) : Bool :=
  decide (R.K * (↑(R.t*L.e*(L.d+1)*L.N + L.m*(R.t*(R.t-1)/2)*1000 : Nat) : ℤ) ≤
    fee * (1000*L.N))

def RawTrial.price (R : RawTrial) (L : Layer) (fee : ℤ) :=
  -(R.lu.lower)*(L.n : ℤ) - R.lx.lower*↑((R.t-1)*(L.d+1)) + fee

theorem RawTrial.fee_le (R : RawTrial) (L : Layer) (fee : ℤ)
    (pos : 0 < L.N) (ok : R.testFee L fee = true) :
    (R.K : ℝ) * (R.t*L.loss + (L.m : ℝ)*R.t.choose 2/L.N) ≤ fee := by
  have pn : (0 : ℝ) < L.N := by exact_mod_cast pos
  simp only [testFee,← Nat.choose_two_right] at ok
  have h := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true ok)
  push_cast at h
  unfold Layer.loss
  push_cast
  field_simp
  linarith only [h]

theorem RawTrial.cost_le (R : RawTrial) (L : Layer) (fee : ℤ)
    (pos : 0 < L.N) (ok : R.good L.N = true) (check : R.checkMass L.d = true)
    (feeOk : R.testFee L fee = true) :
    R.trial.cost L.n (2^64) L.d L.m L.N L.loss ≤ (R.price L fee : ℝ)*unitLog := by
  obtain ⟨_,_,_,_,hx,hy⟩ := R.valid _ ok
  have hu := R.mass_bound _ hy check
  have a := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg L.n)
  have b := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg ((R.t-1)*(L.d+1)))
  have c := mul_le_mul_of_nonneg_right (R.fee_le L fee pos feeOk) unitLog_pos.le
  simp only [Trial.cost,trial,bandCost,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,price,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
  unfold mass at a
  linarith only [a,b,c]

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {p q a b v : ℝ} {J : Type}

def binMass (n : Nat) (p : ℝ) (i : Nat) :=
  (n.choose i : ℝ) * (p^i * (1-p)^(n-i))

theorem binMean_sum (n : Nat) (p : ℝ) (s : Nat → ℝ) :
    binMean n p s = ∑ i ∈ range (n+1), binMass n p i * s i := by
  simp only [binMean,binMass,mul_assoc]

theorem binMean_step (n : Nat) (p : ℝ) (s : Nat → ℝ) :
    binMean (n+1) p s =
      p * binMean n p (fun i => s (i+1)) + (1-p) * binMean n p s := by
  have step (i : Nat) (hi : i ∈ range (n+1)) :
      binMass (n+1) p (i+1) * s (i+1) =
        p * (binMass n p i * s (i+1)) + (1-p) * (binMass n p (i+1) * s (i+1)) := by
    have le := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold binMass
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ,pow_succ p]
    by_cases h : i = n
    · subst i
      rw [Nat.choose_succ_self,Nat.cast_zero]
      ring
    · rw [show n-i = n-(i+1)+1 by omega,pow_succ (1-p)]
      ring
  have tail : (∑ i ∈ range (n+1), (1-p) * (binMass n p (i+1) * s (i+1))) +
      binMass (n+1) p 0 * s 0 = (1-p) * binMean n p s := by
    rw [← mul_sum,sum_range_succ,binMean_sum,sum_range_succ']
    simp only [binMass,Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero,
      Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero,pow_succ (1-p) n]
    ring
  rw [binMean_sum,sum_range_succ',sum_congr rfl step,sum_add_distrib,add_assoc,tail,
      ← mul_sum,binMean_sum n p (fun i => s (i+1))]

theorem binMean_mono_score (n : Nat) (hp : 0 ≤ p) (h1 : p ≤ 1) {s r : Nat → ℝ}
    (h : ∀ i, s i ≤ r i) : binMean n p s ≤ binMean n p r := by
  have hv := sub_nonneg.mpr h1
  rw [binMean_sum,binMean_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by unfold binMass; positivity)

theorem binMean_mono (n : Nat) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    {s : Nat → ℝ} (mono : Monotone s) : binMean n p s ≤ binMean n q s := by
  induction n generalizing s with
  | zero => simp [binMean]
  | succ n ih =>
    rw [binMean_step,binMean_step]
    have up := binMean_mono_score n hp (hpq.trans hq) (s := s) (r := fun i => s (i+1))
      (fun i => mono (Nat.le_succ i))
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (ih (s := fun i => s (i+1))
        (fun _ _ h => mono (Nat.succ_le_succ h))) (hp.trans hpq))
      (mul_le_mul_of_nonneg_left (ih mono) (sub_nonneg.mpr hq)))
    linarith only [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr up)]

theorem roundedScore_mono (ha : 0 ≤ a) (hv : 0 ≤ v) (P : Finset J) (j : J) :
    Monotone (roundedScore a b v P j) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases small : i < 3
  · interval_cases i <;> norm_num [roundedScore,useStar] <;> (try split_ifs) <;>
      first | linarith | grind
  have h2 : 2 ≤ i := by omega
  have h3 : 3 ≤ i := by omega
  have h2' : 2 ≤ i+1 := by omega
  have h3' : 3 ≤ i+1 := by omega
  simp only [roundedScore,useStar,h2,h3,h2',h3',true_and,ite_true,Nat.cast_add,Nat.cast_one]
  by_cases hj : j ∈ P
  · simp only [hj,true_and]
    split_ifs <;> linarith
  · simp [hj]

theorem binMean_affine (n : Nat) (p a b : ℝ) :
    binMean n p (fun i => (i : ℝ)*a+b) = (n : ℝ)*p*a+b := by
  induction n generalizing b with
  | zero => simp [binMean]
  | succ n ih =>
    have eq : (fun i : Nat => ((i+1 : Nat) : ℝ)*a+b) =
        (fun i : Nat => (i : ℝ)*a+(a+b)) := by
      funext i
      rw [Nat.cast_add,Nat.cast_one]
      ring
    rw [binMean_step,eq,ih,ih,Nat.cast_add,Nat.cast_one]
    ring

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {p a b v : ℝ} {J : Type} {t : Nat}

theorem binMean_corrected (h : 2 ≤ t) (p a b y z w : ℝ) :
    binMean t p (fun i => (i : ℝ)*a+b - (if i = 0 then y else 0) -
        (if i = 1 then z else 0) - (if i = 2 then w else 0)) =
      (t : ℝ)*p*a+b - binMass t p 0*y - binMass t p 1*z - binMass t p 2*w := by
  have point (c : Nat) (hc : c ≤ t) (x : ℝ) :
      (∑ i ∈ range (t+1), binMass t p i * (if i = c then x else 0)) =
        binMass t p c * x := by
    simp only [mul_ite,mul_zero]
    rw [sum_ite_eq',if_pos (mem_range.mpr (Nat.lt_succ_of_le hc))]
  rw [binMean_sum]
  simp only [mul_sub,sum_sub_distrib]
  rw [point 0 (by omega),point 1 (by omega),point 2 h,
      ← binMean_sum t p (fun i => (i : ℝ)*a+b),binMean_affine]

def pairLower (t : Nat) (p v : ℝ) :=
  v*(1-(1-p)^(t-2)*((1-p)^2+t*p*(1-p)))

def starCoeff (t : Nat) (p a b v : ℝ) :=
  -a*(t*p*(1-p)+2*(t.choose 2 : ℝ)*p^2) -
  b*((1-p)^2+t*p*(1-p)+(t.choose 2 : ℝ)*p^2) + v*(t.choose 2 : ℝ)*p^2

def starLower (t : Nat) (p a b v : ℝ) :=
  a*t*p+b+(1-p)^(t-2)*starCoeff t p a b v

theorem binMass_small (ht : 2 ≤ t) (p : ℝ) :
    binMass t p 0 = (1-p)^(t-2)*(1-p)^2 ∧
    binMass t p 1 = (1-p)^(t-2)*t*p*(1-p) ∧
    binMass t p 2 = (1-p)^(t-2)*(t.choose 2 : ℝ)*p^2 := by
  simp only [binMass,Nat.choose_zero_right,Nat.choose_one_right,Nat.cast_one,
    pow_zero,pow_one,Nat.sub_zero,one_mul]
  constructor
  · rw [← pow_add,Nat.sub_add_cancel ht]
  · constructor
    · rw [show t-1 = t-2+1 by omega,pow_succ]
      ring
    · ring

theorem pairLower_le (ht : 2 ≤ t) (hp : 0 ≤ p) (h1 : p ≤ 1) (a b v : ℝ)
    (P : Finset J) (j : J) :
    pairLower t p v ≤ binMean t p (roundedScore a b v P j) := by
  have h := binMean_corrected ht p 0 v v v 0
  obtain ⟨z,o,two⟩ := binMass_small ht p
  refine le_trans (le_of_eq (Eq.trans ?_ h.symm)) (binMean_mono_score t hp h1 ?_)
  · rw [z,o,pairLower]
    ring
  · intro i
    by_cases small : i < 2
    · interval_cases i <;> norm_num [roundedScore,useStar]
    have ge : 2 ≤ i := by omega
    simp only [roundedScore,ge,ite_true,show i ≠ 0 by omega,show i ≠ 1 by omega,
      ite_false,mul_zero,zero_add,sub_zero,ite_self]
    split
    · next hs => exact hs.2.2
    · exact le_rfl

theorem starLower_le (ht : 2 ≤ t) (hp : 0 ≤ p) (h1 : p ≤ 1) (a b v : ℝ)
    (P : Finset J) (j : J) (hj : j ∈ P) :
    starLower t p a b v ≤ binMean t p (roundedScore a b v P j) := by
  have h := binMean_corrected ht p a b b (a+b) (2*a+b-v)
  obtain ⟨z,o,two⟩ := binMass_small ht p
  refine le_trans (le_of_eq (Eq.trans ?_ h.symm)) (binMean_mono_score t hp h1 ?_)
  · rw [z,o,two,starLower,starCoeff]
    ring
  · intro i
    by_cases small : i < 3
    · interval_cases i <;> norm_num [roundedScore,useStar] <;> linarith
    have ge : 3 ≤ i := by omega
    simp only [roundedScore,useStar,hj,ge,show 2 ≤ i by omega,true_and,ite_true,
      show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,ite_false,sub_zero]
    split <;> linarith

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {p q a b v lo hi : ℝ} {J : Type} {t : Nat}

/-- Lower endpoint evaluation using an enclosure of the power. The sign
of the star coefficient can change within one band. -/
def intervalScore (t : Nat) (p a b v lo hi : ℝ) (pre : Prop) : ℝ :=
  let pair := v*(1-hi*((1-p)^2+t*p*(1-p)))
  let coeff := starCoeff t p a b v
  let star := a*t*p+b+min (lo*coeff) (hi*coeff)
  if pre then max pair star else pair

theorem intervalScore_le (ht : 2 ≤ t) (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (b : ℝ)
    (low : lo ≤ (1-p)^(t-2)) (high : (1-p)^(t-2) ≤ hi)
    (P : Finset J) (j : J) :
    intervalScore t p a b v lo hi (j ∈ P) ≤
      binMean t q (roundedScore a b v P j) := by
  have h1 := pq.trans hq
  have nonneg := sub_nonneg.mpr h1
  refine le_trans ?_ (binMean_mono t hp pq hq (roundedScore_mono ha hv P j))
  have pair : v*(1-hi*((1-p)^2+t*p*(1-p))) ≤
      binMean t p (roundedScore a b v P j) := by
    refine le_trans ?_ (pairLower_le ht hp h1 a b v P j)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_right high (by positivity)) _) hv
  simp only [intervalScore]
  split
  · next hj =>
    refine max_le pair (le_trans ?_ (starLower_le ht hp h1 a b v P j hj))
    unfold starLower
    refine add_le_add le_rfl ?_
    rcases le_total 0 (starCoeff t p a b v) with h|h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right low h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right high h)
  · exact pair

theorem intervalScore_prop (ht : 2 ≤ t) (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (b : ℝ)
    (low : lo ≤ (1-p)^(t-2)) (high : (1-p)^(t-2) ≤ hi) (inside : Prop) :
    intervalScore t p a b v lo hi inside ≤
      binMean t q (fun c => if inside ∧ 3 ≤ c ∧ v ≤ (c : ℝ)*a+b then (c : ℝ)*a+b
        else if 2 ≤ c then v else 0) := by
  let P := univ.filter fun _ : Unit => inside
  have mem : () ∈ P ↔ inside := by simp only [P,mem_filter,mem_univ,true_and]
  have eq : roundedScore a b v P () =
      (fun c : Nat => if inside ∧ 3 ≤ c ∧ v ≤ (c : ℝ)*a+b then (c : ℝ)*a+b
        else if 2 ≤ c then v else 0) := by
    funext c
    simp only [roundedScore,useStar,mem]
  have h := intervalScore_le ht hp pq hq ha hv b low high P ()
  rwa [eq,propext mem] at h

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

/-- Fixed point repeated squaring with truncation after every multiplication.
The accumulator and the base use denominator P throughout. -/
def downPowAux (P : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, z, _ => z
  | fuel+1, a, z, e => if e = 0 then z else
      downPowAux P fuel (a*a/P) (if e%2 = 1 then z*a/P else z) (e/2)

def downPow (P a z e : Nat) : Nat := downPowAux P e a z e

def scaled (P a : Nat) := (a : ℝ) / P

variable {P a z : Nat} {x y δ : ℝ}

theorem scaled_mul (hp : 0 < P) (a z : Nat) :
    scaled P (z*a/P) ≤ scaled P z * scaled P a ∧
    scaled P z * scaled P a ≤ scaled P (z*a/P) + 1/(P:ℝ) := by
  have pos : (0 : ℝ) < P := by exact_mod_cast hp
  have l : ((z*a/P : Nat) : ℝ)*P ≤ (z:ℝ)*a := by exact_mod_cast Nat.div_mul_le_self (z*a) P
  have h : (z:ℝ)*a ≤ ((z*a/P : Nat) : ℝ)*P + P := by
    have d := Nat.mod_add_div (z*a) P
    have r := Nat.mod_lt (z*a) hp
    rw [Nat.mul_comm P] at d
    exact_mod_cast (show z*a ≤ z*a/P*P + P by omega)
  unfold scaled
  constructor <;> field_simp <;> linarith only [l,h]

theorem scaled_le (hp : 0 < P) (ha : a ≤ P) : scaled P a ≤ 1 :=
  (div_le_one (by exact_mod_cast hp : (0:ℝ) < P)).mpr (by exact_mod_cast ha)

theorem power_gap_le (hy : 0 ≤ y) (hx : x ≤ 1) (le : y ≤ x)
    (close : x ≤ y+δ) (n : Nat) : x^n ≤ y^n + n*δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have gap : 0 ≤ δ := by linarith only [close,le]
    have a := mul_le_mul_of_nonneg_right ih (hy.trans le)
    have b := mul_le_mul_of_nonneg_left close (pow_nonneg hy n)
    have c := mul_le_mul_of_nonneg_right (show y^n ≤ 1 from pow_le_one₀ hy (le.trans hx)) gap
    have d := mul_le_mul_of_nonneg_left hx (mul_nonneg (Nat.cast_nonneg n) gap)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [a,b,c,d]

theorem downPowAux_bound (hp : 0 < P) (fuel e : Nat) (fit : e ≤ fuel)
    (ha : a ≤ P) (hz : z ≤ P) :
    scaled P (downPowAux P fuel a z e) ≤ scaled P z * scaled P a ^ e ∧
    scaled P z * scaled P a ^ e ≤ scaled P (downPowAux P fuel a z e) + 2*e*(1/(P:ℝ)) := by
  induction fuel generalizing e a z with
  | zero =>
    have eq : e = 0 := by omega
    simp [eq,downPowAux]
  | succ fuel ih =>
    rw [downPowAux]
    split
    · next eq => simp [eq]
    · next ne =>
      let a' := a*a/P
      let z' := if e%2 = 1 then z*a/P else z
      let δ := 1/(P:ℝ)
      have hd : 0 ≤ δ := by unfold δ; positivity
      have ha0 : 0 ≤ scaled P a := by unfold scaled; positivity
      have hz0 : 0 ≤ scaled P z := by unfold scaled; positivity
      have hb0 : 0 ≤ scaled P a' := by unfold scaled; positivity
      have hb : a' ≤ P := (Nat.div_le_of_le_mul (by
        exact Nat.mul_le_mul ha ha))
      have hc : z' ≤ P := by
        unfold z'
        split
        · exact Nat.div_le_of_le_mul (Nat.mul_le_mul hz ha)
        · exact hz
      have hc0 : 0 ≤ scaled P z' := by unfold scaled; positivity
      have sq : scaled P a' ≤ scaled P a ^ 2 ∧ scaled P a ^ 2 ≤ scaled P a' + δ := by
        rw [sq]
        exact scaled_mul hp a a
      have hacc : scaled P z' ≤ scaled P z * scaled P a ^ (e%2) ∧
          scaled P z * scaled P a ^ (e%2) ≤ scaled P z' + δ := by
        unfold z'
        rcases (show e%2 = 0 ∨ e%2 = 1 by omega) with h|h
        · simp [h,hd]
        · simpa only [h,ite_true,pow_one] using scaled_mul hp a z
      have pw := power_gap_le hb0 (show scaled P a ^ 2 ≤ 1 from pow_le_one₀ ha0 (scaled_le hp ha)) sq.1 sq.2 (e/2)
      have recur := ih (e/2) (by omega) hb hc
      have eq : scaled P a ^ e = scaled P a ^ (e%2) * (scaled P a ^ 2)^(e/2) := by
        rw [← pow_mul,← pow_add,Nat.mod_add_div]
      rw [eq,← mul_assoc]
      constructor
      · exact recur.1.trans (mul_le_mul hacc.1 (pow_le_pow_left₀ hb0 sq.1 _)
          (pow_nonneg hb0 _) (mul_nonneg hz0 (pow_nonneg ha0 _)))
      · have err1 := mul_le_mul_of_nonneg_right hacc.2
          (pow_nonneg (pow_nonneg ha0 2) (e/2))
        have err2 := mul_le_mul_of_nonneg_left pw hc0
        have err3 := mul_le_mul_of_nonneg_left
          (show (scaled P a ^ 2)^(e/2) ≤ 1 from pow_le_one₀ (pow_nonneg ha0 2)
            (pow_le_one₀ ha0 (scaled_le hp ha))) hd
        have err4 := mul_le_mul_of_nonneg_right (scaled_le hp hc)
          (mul_nonneg (Nat.cast_nonneg (e/2)) hd)
        have bound : 3*((e/2 : Nat) : ℝ) + 1 ≤ 2*(e : ℝ) := by
          exact_mod_cast (show 3*(e/2)+1 ≤ 2*e by omega)
        have err5 := mul_le_mul_of_nonneg_right bound hd
        change _ ≤ scaled P (downPowAux P fuel a' z' (e/2)) + 2*e*δ
        unfold δ at *
        linarith only [err1,err2,err3,err4,err5,recur.2]

theorem downPow_bound (hp : 0 < P) (e : Nat) (ha : a ≤ P) (hz : z ≤ P) :
    scaled P (downPow P a z e) ≤ scaled P z * scaled P a ^ e ∧
    scaled P z * scaled P a ^ e ≤ scaled P (downPow P a z e) + 2*e*(1/(P:ℝ)) :=
  downPowAux_bound hp e e le_rfl ha hz

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

/-- Starting with the exact grid point leaves at most 2t units of power
error. No real exponentiation is needed to evaluate either endpoint. -/
theorem grid_power {P G j : Nat} (hG : 0 < G) (hP : 0 < P) (dvd : G ∣ P)
    (hj : j ≤ G) (t : Nat) :
    let z := downPow P ((G-j)*(P/G)) P (t-2)
    scaled P z ≤ (1-(j:ℝ)/G)^(t-2) ∧
      (1-(j:ℝ)/G)^(t-2) ≤ scaled P (z+2*t) := by
  let a := (G-j)*(P/G)
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hg : (0:ℝ) < G := by exact_mod_cast hG
  have eq := Nat.mul_div_cancel' dvd
  have ha : a ≤ P := (Nat.mul_le_mul_right (P/G) (Nat.sub_le G j)).trans_eq eq
  have exactA : scaled P a = 1-(j:ℝ)/G := by
    have mul : (G:ℝ) * ((P/G : Nat) : ℝ) = P := by exact_mod_cast eq
    unfold scaled a
    rw [Nat.cast_mul,Nat.cast_sub hj]
    field_simp
    linarith only [mul,congrArg (fun x : ℝ => x*j) mul,congrArg (fun x : ℝ => x*G) mul]
  have h := downPow_bound hP (t-2) ha (le_refl P)
  rw [exactA,show scaled P P = 1 by exact div_self hp.ne',one_mul] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have ht : ((t-2 : Nat) : ℝ) ≤ t := Nat.cast_le.mpr (Nat.sub_le _ _)
  unfold scaled
  push_cast
  field_simp
  linarith only [ht]

theorem grid_score {P G j t : Nat} (hG : 0 < G) (hP : 0 < P) (dvd : G ∣ P)
    (hj : j ≤ G) (ht : 2 ≤ t) {q a v : ℝ} (pq : (j:ℝ)/G ≤ q) (hq : q ≤ 1)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (b : ℝ) (inside : Prop) :
    let z := downPow P ((G-j)*(P/G)) P (t-2)
    intervalScore t ((j:ℝ)/G) a b v (scaled P z) (scaled P (z+2*t)) inside ≤
      binMean t q (fun c => if inside ∧ 3 ≤ c ∧ v ≤ (c : ℝ)*a+b then (c : ℝ)*a+b
        else if 2 ≤ c then v else 0) := by
  obtain ⟨lower,upper⟩ := grid_power hG hP dvd hj t
  exact intervalScore_prop ht (by positivity) pq hq ha hv b lower upper inside

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

/-- All signed arithmetic is done before the final floor, including the
minimum over the two endpoints of the power interval. -/
def gridPair (G P j t high : Nat) (V : ℤ) : ℤ :=
  V * ((G:ℤ)^2*P - high * (((G:ℤ)-j)^2 + (t:ℤ)*j*((G:ℤ)-j)))

def gridCoeff (G j t : Nat) (A B V : ℤ) : ℤ :=
  let c0 := ((G:ℤ)-j)^2
  let c1 := (t:ℤ)*j*((G:ℤ)-j)
  let c2 := ((t*(t-1)/2 : Nat) : ℤ)*(j:ℤ)^2
  (-A)*(c1+2*c2)-B*(c0+c1+c2)+V*c2

def gridStar (G P j t low high : Nat) (A B V : ℤ) : ℤ :=
  let coeff := gridCoeff G j t A B V
  A*t*j*G*P + B*(G:ℤ)^2*P + min (low*coeff) (high*coeff)

def gridValue (G P j t : Nat) (A B V : ℤ) (inside : Bool) : ℤ :=
  let z := downPow P ((G-j)*(P/G)) P (t-2)
  let pair := gridPair G P j t (z+2*t) V
  if inside then max pair (gridStar G P j t z (z+2*t) A B V) else pair

variable {G P j t : Nat} {s : ℝ}

theorem gridPair_eq (hg : 0 < G) (hp : 0 < P) (j t high : Nat) (V : ℤ) (s : ℝ) :
    (gridPair G P j t high V : ℝ)*s =
    ((G:ℝ)^2*P) * ((V*s)*(1-scaled P high*((1-(j:ℝ)/G)^2+t*((j:ℝ)/G)*(1-(j:ℝ)/G)))) := by
  have hG : (0:ℝ) < G := by exact_mod_cast hg
  have hP : (0:ℝ) < P := by exact_mod_cast hp
  unfold gridPair scaled
  push_cast
  field_simp

theorem gridCoeff_eq (hg : 0 < G) (j t : Nat) (A B V : ℤ) (s : ℝ) :
    (gridCoeff G j t A B V : ℝ)*s =
      (G:ℝ)^2 * starCoeff t ((j:ℝ)/G) (A*s) (B*s) (V*s) := by
  have hG : (0:ℝ) < G := by exact_mod_cast hg
  simp only [gridCoeff,starCoeff,← Nat.choose_two_right]
  push_cast
  field_simp <;> ring

theorem gridStar_eq (hg : 0 < G) (hp : 0 < P) (j t low high : Nat)
    (A B V : ℤ) (hs : 0 ≤ s) :
    (gridStar G P j t low high A B V : ℝ)*s =
      ((G:ℝ)^2*P)*((A*s)*t*((j:ℝ)/G)+B*s +
        min (scaled P low * starCoeff t ((j:ℝ)/G) (A*s) (B*s) (V*s))
          (scaled P high * starCoeff t ((j:ℝ)/G) (A*s) (B*s) (V*s))) := by
  have hG : (0:ℝ) < G := by exact_mod_cast hg
  have hP : (0:ℝ) < P := by exact_mod_cast hp
  have cp (z : Nat) :
      ((z:ℝ) * (gridCoeff G j t A B V : ℝ))*s =
        ((G:ℝ)^2*P)*(scaled P z * starCoeff t ((j:ℝ)/G) (A*s) (B*s) (V*s)) := by
    rw [mul_assoc,gridCoeff_eq hg]
    unfold scaled
    field_simp
  simp only [gridStar,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_min]
  rw [add_mul,min_mul_of_nonneg _ _ hs,cp,cp,mul_add ((G:ℝ)^2*P),
    mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  field_simp

def numericScore (a b v : ℝ) (inside : Prop) (c : Nat) : ℝ :=
  if inside ∧ 3 ≤ c ∧ v ≤ (c : ℝ)*a+b then (c : ℝ)*a+b else if 2 ≤ c then v else 0

theorem gridValue_le (hG : 0 < G) (hP : 0 < P) (dvd : G ∣ P) (hj : j ≤ G)
    (ht : 2 ≤ t) {q : ℝ} (pq : (j:ℝ)/G ≤ q) (hq : q ≤ 1) (hs : 0 ≤ s)
    (A B V : ℤ) (ha : 0 ≤ A) (hv : 0 ≤ V) (inside : Bool) :
    (gridValue G P j t A B V inside : ℝ)*s ≤ ((G:ℝ)^2*P) *
      binMean t q (numericScore (A*s) (B*s) (V*s) (inside = true)) := by
  have h := grid_score hG hP dvd hj ht pq hq
    (mul_nonneg (Int.cast_nonneg ha) hs) (mul_nonneg (Int.cast_nonneg hv) hs)
    (B*s) (inside = true)
  dsimp only at h
  have den : (0:ℝ) ≤ (G:ℝ)^2*P := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h den)
  cases inside
  · simp only [gridValue,intervalScore,Bool.false_eq_true,ite_false]
    exact gridPair_eq hG hP _ _ _ _ _
  · simp only [gridValue,intervalScore,ite_true,Int.cast_max]
    rw [max_mul_of_nonneg _ _ hs,mul_max_of_nonneg _ _ den,gridPair_eq hG hP,
      gridStar_eq hG hP _ _ _ _ _ _ _ hs]

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

def gridWeighted (G P j t : Nat) (A B V w : ℤ) (inside : Bool) : ℤ :=
  (w * gridValue G P j t A B V inside) / ((G:ℤ)^2*P)

theorem gridWeighted_le {G P j t : Nat} {s : ℝ} (hG : 0 < G) (hP : 0 < P)
    (dvd : G ∣ P) (hj : j ≤ G) (ht : 2 ≤ t) {q : ℝ} (pq : (j:ℝ)/G ≤ q)
    (hq : q ≤ 1) (hs : 0 ≤ s) (A B V w : ℤ) (ha : 0 ≤ A) (hv : 0 ≤ V)
    (hw : 0 ≤ w) (inside : Bool) :
    (gridWeighted G P j t A B V w inside : ℝ)*s ≤ (w:ℝ) *
      binMean t q (numericScore (A*s) (B*s) (V*s) (inside = true)) := by
  have den : (0:ℝ) < (G:ℝ)^2*P := by positivity
  have denZ : (0:ℤ) < (G:ℤ)^2*P := by positivity
  have lower : (gridWeighted G P j t A B V w inside : ℝ)*((G:ℝ)^2*P) ≤
      (w:ℝ)*(gridValue G P j t A B V inside : ℝ) := by
    unfold gridWeighted
    exact_mod_cast Int.ediv_mul_le (w*gridValue G P j t A B V inside) denZ.ne'
  apply le_of_mul_le_mul_right _ den
  have h := mul_le_mul_of_nonneg_left (gridValue_le hG hP dvd hj ht pq hq hs A B V ha hv inside)
    (Int.cast_nonneg hw)
  linarith only [mul_le_mul_of_nonneg_right lower hs,h]

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

/-- The list contains the right endpoint of each interval. Reusing the
last right endpoint as the next left endpoint rules out gaps by construction.
Even a singleton band must supply a successful interval test. -/
def checkGrid (G lo hi : Nat) (test : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | h :: rest => (decide (lo ≤ h ∧ h ≤ G) && test lo h) &&
      (if rest.isEmpty then h == hi else checkGrid G h hi test rest)

theorem grid_cover {G lo hi : Nat} {test : Nat → Nat → Bool} {ends : List Nat} {q : ℝ}
    (hG : 0 < G) (ok : checkGrid G lo hi test ends = true)
    (low : (lo:ℝ)/G ≤ q) (high : q ≤ (hi:ℝ)/G) :
    ∃ l h : Nat, l ≤ h ∧ h ≤ G ∧ (l:ℝ)/G ≤ q ∧ q ≤ (h:ℝ)/G ∧ test l h = true := by
  induction ends generalizing lo with
  | nil => simp [checkGrid] at ok
  | cons h rest ih =>
    rw [checkGrid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨lh,hg⟩,good⟩,tail⟩ := ok
    by_cases inCell : q ≤ (h:ℝ)/G
    · exact ⟨lo,h,lh,hg,low,inCell,good⟩
    split at tail
    · have heq : h = hi := eq_of_beq tail
      exact (inCell (by rw [heq]; exact high)).elim
    · exact ih tail (le_of_not_ge inCell)

/-- A dual witness uses all columns in the dense prefix down to the
lower cutoff, and all other columns up to the upper cutoff. -/
def checkBandGrid (G lo hi : Nat) (test : Bool → Nat → Nat → Bool)
    (front rest : List Nat) : Bool :=
  checkGrid G lo G (test true) front && checkGrid G 0 hi (test false) rest

theorem band_grid_cover {G lo hi : Nat} {test : Bool → Nat → Nat → Bool}
    {front rest : List Nat} {q : ℝ} (hG : 0 < G)
    (ok : checkBandGrid G lo hi test front rest = true)
    (hq : 0 ≤ q) (h1 : q ≤ 1) (inside : Prop)
    (low : inside → (lo:ℝ)/G ≤ q) (high : ¬inside → q ≤ (hi:ℝ)/G) :
    ∃ (pre : Bool) (l h : Nat), (pre = true ↔ inside) ∧ l ≤ h ∧ h ≤ G ∧
      (l:ℝ)/G ≤ q ∧ q ≤ (h:ℝ)/G ∧ test pre l h = true := by
  have pos : (0:ℝ) < G := by exact_mod_cast hG
  rw [checkBandGrid,Bool.and_eq_true] at ok
  obtain ⟨yes,no⟩ := ok
  by_cases mem : inside
  · obtain ⟨l,h,bounds⟩ := grid_cover hG yes (low mem) (by rwa [div_self pos.ne'])
    exact ⟨true,l,h,by simp [mem],bounds⟩
  · obtain ⟨l,h,bounds⟩ := grid_cover hG no (by simpa using hq) (high mem)
    exact ⟨false,l,h,by simp [mem],bounds⟩

end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
set_option autoImplicit false

/-- Kernel checks of different chunks can be cached separately. Their
composition only requires equality of the adjacent boundary points. -/
theorem checkGrid_join {G lo mid hi : Nat} {test : Nat → Nat → Bool}
    {left right : List Nat} (a : checkGrid G lo mid test left = true)
    (b : checkGrid G mid hi test right = true) :
    checkGrid G lo hi test (left ++ right) = true := by
  have ne : right.isEmpty = false := by
    cases right with
    | nil => simp [checkGrid] at b
    | cons => rfl
  induction left generalizing lo with
  | nil => simp [checkGrid] at a
  | cons h rest ih =>
    rw [checkGrid,Bool.and_eq_true] at a
    rw [List.cons_append,checkGrid,Bool.and_eq_true]
    refine ⟨a.1,?_⟩
    cases rest with
    | nil =>
      have eq : h = mid := by simpa using a.2
      simpa only [List.nil_append,ne,Bool.false_eq_true,ite_false,eq] using b
    | cons k ks =>
      exact ih a.2

end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

/-- The checker compares the increasing left side at h to lower bounds
for all increasing terms on the right at l. The intercept and total are
already expressed in squared scale units. -/
def cellCheck (S G : Nat) (D H B total : ℤ) (pre : Bool) (l h : Nat) : Bool :=
  decide (((S:ℤ)-(if pre then H else 0))*h*(↑(S/G : Nat) : ℤ) ≤
    D + B*S*l*l/((G:ℤ)^2) + total)

theorem cellCheck_sound {S G l h : Nat} {D H B total : ℤ} {q score : ℝ} {pre : Bool}
    (hS : 0 < S) (hG : 0 < G) (dvd : G ∣ S) (hH : H ≤ 0) (hB : 0 ≤ B)
    (low : (l:ℝ)/G ≤ q) (high : q ≤ (h:ℝ)/G)
    (ok : cellCheck S G D H B total pre l h = true)
    (cost : (total:ℝ)/(S:ℝ)^2 ≤ score) :
    q ≤ (D:ℝ)/(S:ℝ)^2 + ((H:ℝ)/S) * (if pre then q else 0) +
      ((B:ℝ)/S) * q^2 + score := by
  let slope : ℤ := if pre then H else 0
  let curv : ℤ := B*S*l*l/((G:ℤ)^2)
  have gs : (0:ℝ) < G := by exact_mod_cast hG
  have ss : (0:ℝ) < S := by exact_mod_cast hS
  have step : ((S/G : Nat) : ℝ) = (S:ℝ)/G := by
    rw [eq_div_iff gs.ne']
    exact_mod_cast Nat.div_mul_cancel dvd
  have sneg : (slope:ℝ) ≤ 0 := by
    exact_mod_cast (show slope ≤ 0 by unfold slope; split <;> omega)
  have bpos : (0:ℝ) ≤ B := by exact_mod_cast hB
  unfold cellCheck at ok
  have cmp : ((S:ℝ)-slope)*h*((S/G : Nat) : ℝ) ≤ (D:ℝ) + curv + total := by
    have bound : ((S:ℤ)-slope)*h*(↑(S/G : Nat) : ℤ) ≤ D+curv+total := of_decide_eq_true ok
    simpa only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast] using
      (Int.cast_le (R := ℝ)).mpr bound
  rw [step] at cmp
  have lower : ((S:ℝ)-slope)*S*q ≤ ((S:ℝ)-slope)*h*((S:ℝ)/G) := by
    refine le_trans (mul_le_mul_of_nonneg_left high (mul_nonneg (by linarith) ss.le)) ?_
    exact le_of_eq (by ring)
  have upper : (curv:ℝ) ≤ B*(S:ℝ)*q^2 := by
    have d : (0:ℤ) < (G:ℤ)^2 := by positivity
    have div : (curv:ℝ)*(G:ℝ)^2 ≤ (B:ℝ)*S*l*l := by
      exact_mod_cast Int.ediv_mul_le (B*S*l*l) d.ne'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) low 2) (mul_nonneg bpos ss.le))
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact div.trans_eq (by ring)
  have hs : (H:ℝ)*(if pre then q else 0) = (slope:ℝ)*q := by
    cases pre <;> simp [slope]
  refine le_trans ?_ (add_le_add le_rfl cost)
  field_simp
  linarith only [lower,cmp,upper,congrArg (fun x : ℝ => x*S) hs]

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 850000
noncomputable section

def scale : Nat := 2^48
def grid : Nat := 2^30
def precision : Nat := 2^160

structure Entry where
  raw : RawTrial
  fee : ℤ
  t : Nat
  w : ℤ
  A : ℤ
  b : ℤ
  V : ℤ
  cost : ℤ

def Entry.check (E : Entry) (L : Layer) : Bool :=
  E.raw.good L.N && E.raw.checkMass L.d && E.raw.testFee L E.fee &&
    decide (0 < E.w) && decide (E.t = E.raw.t) && decide (E.A = E.raw.A) &&
    decide (E.b = E.raw.B) && decide (E.V = E.raw.V) &&
    decide (E.cost = E.raw.price L E.fee)

def Entry.weight (E : Entry) : ℝ := (E.w : ℝ)/((scale : ℝ)^2*unitLog)
def Entry.charge (E : Entry) : ℤ := E.w*(E.cost+261*scale)
def Entry.value (E : Entry) (pre : Bool) (l : Nat) : ℤ :=
  gridWeighted grid precision l E.t E.A E.b E.V E.w pre

structure RawBand where
  D : ℤ
  H : ℤ
  B : ℤ
  lo : Nat
  hi : Nat
  tests : List Entry
  front : List Nat
  rest : List Nat

def RawBand.mix (M : RawBand) : Mixture :=
  ⟨M.tests.length,fun i => (M.tests.get i).raw.trial,fun i => (M.tests.get i).weight,
    (M.D:ℝ)/(scale:ℝ)^2,(M.H:ℝ)/scale,(M.B:ℝ)/scale,(M.lo:ℝ)/grid,(M.hi:ℝ)/grid⟩

def RawBand.cell (M : RawBand) (pre : Bool) (l h : Nat) : Bool :=
  cellCheck scale grid M.D M.H M.B ((M.tests.map fun E => E.value pre l).sum) pre l h

def RawBand.budget (M : RawBand) (L : Layer) : Bool :=
  decide (((L.n:ℤ)*M.D + M.H*(L.d+1)*scale + (M.tests.map Entry.charge).sum)*L.N +
    M.B*scale*((L.d:ℤ)*L.N + L.m - L.d) ≤ (L.m:ℤ)*scale^2*L.N)

def RawBand.check (M : RawBand) (L : Layer) : Bool :=
  decide (0 < L.N) && decide (0 < M.tests.length) && decide (M.H ≤ 0) &&
  decide (0 ≤ M.B) && M.tests.all (fun E => E.check L) && M.budget L &&
  checkBandGrid grid M.lo M.hi M.cell M.front M.rest

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 850000
noncomputable section

theorem scale_pos : (0 : ℝ) < scale := by unfold scale; positivity

theorem entry_sum (tests : List Entry) (f : Entry → ℤ) :
    ((tests.map f).sum : ℝ) = ∑ i : Fin tests.length, (f (tests.get i) : ℝ) := by
  have eq : (tests.map f).sum = ∑ i : Fin tests.length, f (tests.get i) := by
    rw [← Fin.sum_ofFn]
    apply congrArg List.sum
    apply List.ext_getElem
    · simp
    intro i hi _
    simp
  rw [eq,Int.cast_sum]

variable {E : Entry} {L : Layer}

theorem Entry.sound (ok : E.check L = true) (pos : 0 < L.N) :
    E.raw.trial.Valid L.N ∧ 0 < E.weight ∧
    E.weight * (E.raw.trial.cost L.n (2^64) L.d L.m L.N L.loss + Real.log ((2:ℝ)^261)) ≤
      (E.charge : ℝ)/(scale:ℝ)^2 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨good,mass,fee,w,_,_,_,_,cost⟩ := ok
  have sp := scale_pos
  have wp : (0 : ℝ) < E.w := by exact_mod_cast w
  have up := unitLog_pos
  have pw : 0 < E.weight := by unfold weight; positivity
  refine ⟨(E.raw.valid _ good).1,pw,?_⟩
  have eq : Real.log ((2:ℝ)^261) = 261 * (scale : ℝ) * unitLog := by
    rw [Real.log_pow]
    unfold scale unitLog
    push_cast
    ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (add_le_add (E.raw.cost_le L E.fee pos good mass fee) le_rfl) pw.le).trans_eq ?_
  unfold charge weight
  rw [cost]
  push_cast
  field_simp

theorem Entry.score (ok : E.check L = true) {l : Nat} {u : ℝ}
    (hl : l ≤ grid) (low : (l:ℝ)/grid ≤ u) (high : u ≤ 1) (pre : Bool) :
    (E.value pre l : ℝ)/(scale:ℝ)^2 ≤ E.weight * E.raw.trial.score (pre = true) u := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨good,_,_,w,t,a,b,v,_⟩ := ok
  obtain ⟨_,ht,ha,hv,_⟩ := E.raw.valid _ good
  have sp := scale_pos
  have up := unitLog_pos
  have h := gridWeighted_le (P := precision) (by decide : 0 < grid) (by decide)
    (by decide) hl ht low high up.le E.raw.A E.raw.B E.raw.V E.w ha hv w.le pre
  unfold value weight
  rw [t,a,b,v,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm (_^2) unitLog,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 850000
noncomputable section

theorem RawBand.budget_le (M : RawBand) (L : Layer) (pos : 0 < L.N)
    (ok : M.budget L = true) :
    (L.n:ℝ)*M.mix.D + M.mix.H * ((L.d+1:Nat):ℝ) +
    M.mix.B*(L.d + ((L.m:ℝ)-L.d)/L.N) +
    ((M.tests.map Entry.charge).sum : ℝ)/(scale:ℝ)^2 ≤ L.m := by
  have sp := scale_pos
  have pn : (0 : ℝ) < L.N := by exact_mod_cast pos
  unfold budget at ok
  have h := (of_decide_eq_true ok)
  have cast {x y : ℤ} (le : x ≤ y) : (x:ℝ) ≤ y := by exact_mod_cast le
  have b := cast h
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_one] at b
  simp only [mix,Nat.cast_succ]
  field_simp
  linarith only [b]

theorem RawBand.valid (M : RawBand) (L : Layer) (ok : M.check L = true) :
    M.mix.Valid L.n (2^64) L.d L.m L.N L.loss := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc,List.all_eq_true] at ok
  obtain ⟨pn,count,hH,hB,tests,budget,cells⟩ := ok
  have checked (i : Fin M.tests.length) := tests _ (List.get_mem M.tests i)
  have sound (i : Fin M.tests.length) := Entry.sound (checked i) pn
  have sp := scale_pos
  letI : Nonempty (Fin M.tests.length) := ⟨⟨0,count⟩⟩
  refine ⟨fun i => (sound i).1,fun i => (sound i).2.1.le,?_,?_,?_,?_,?_⟩
  · exact sum_pos (fun i _ => (sound i).2.1) (univ_nonempty : (univ : Finset (Fin M.tests.length)).Nonempty)
  · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hH : (M.H:ℝ) ≤ 0) sp.le
  · exact div_nonneg (by exact_mod_cast hB : (0:ℝ) ≤ M.B) sp.le
  · intro u h0 h1 inside low high
    obtain ⟨pre,l,h,e,lh,hg,a,b,c⟩ := band_grid_cover (by decide : 0 < grid)
      cells h0 h1 inside low high
    rw [← propext e]
    unfold cell at c
    have sc : (((M.tests.map fun E => E.value pre l).sum : ℤ) : ℝ)/(scale:ℝ)^2 ≤
        ∑ i : Fin M.tests.length, (M.tests.get i).weight *
          (M.tests.get i).raw.trial.score (pre = true) u := by
      rw [entry_sum,sum_div]
      exact sum_le_sum fun i _ => Entry.score (checked i) (lh.trans hg) a h1 pre
    have cmp := cellCheck_sound (by decide : 0 < scale) (by decide : 0 < grid)
      (by decide) hH hB a b c sc
    cases pre <;> simp only [Bool.false_eq_true,ite_true,ite_false,mix] at cmp ⊢ <;> exact cmp
  · refine le_trans (add_le_add le_rfl ?_) (M.budget_le L pn budget)
    rw [entry_sum,sum_div]
    exact sum_le_sum fun i _ => (sound i).2.2

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (Position)
open Table (Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
open Wire (Answers Front)
open Table (rest)
open RecursionFast.PaperTheorem
noncomputable section
open Lvm.FS

/-- Two distinct tuples differ in at least one lane. On the common
agreement set this lane difference vanishes at distinct field points. -/
theorem tuple_overlap {ι : Type} {m d : Nat} {P Q : Tup E2 m}
    (x : ι → E2) (S : Finset ι) (inj : Set.InjOn x ↑S)
    (hp : DegLE d P) (hq : DegLE d Q) (ne : P ≠ Q)
    (same : ∀ i ∈ S, ∀ b, (P b).eval (x i) = (Q b).eval (x i)) :
    S.card ≤ d := by
  have sep : ∃ b, P b ≠ Q b := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨b,hb⟩ := sep
  have roots : S.image x ⊆ (P b - Q b).roots.toFinset := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (sub_ne_zero.mpr hb)).mpr
    change (P b - Q b).eval (x i) = 0
    rw [eval_sub,same i hi b,sub_self]
  rw [← card_image_of_injOn inj]
  exact (card_le_card roots).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le (hp b) (hq b)))))

def embed : Word ↪ E2 where
  toFun w := algebraMap K E2 (wK w)
  inj' := fun _ _ h => wK_inj.mp ((algebraMap K E2).injective h)

abbrev Label (l : Fin 3) := Fin (2^listBits l+1)

/-- The marked witness permits any sublist chosen after inspecting the
domain. All shared marks lie in the kernel of every lane vector. Different
pairs can use different lane vectors to separate their polynomials. -/
theorem MarkedFamily.shared {l : Fin 3} {x : Position l → Word} (h : MarkedFamily x) :
    ∃ D : Finset (Position l), ∃ raw : Label l → Finset (Position l),
      Set.InjOn x ↑D ∧ (∀ t, raw t ⊆ D) ∧ (∀ t, (raw t).card = agreement l) ∧
      (∀ a b, a ≠ b → (raw a ∩ raw b).card ≤ Samples.degree l) ∧
      ∀ {A : Type} (e : A ↪ Label l),
        ∃ U : RSSpace E2 A (Samples.degree l + 1), rsSeparate U ∧
          ∀ j a c, j ∈ raw (e a) → j ∈ raw (e c) →
            U ≤ LinearMap.ker (rsRow (Samples.degree l + 1) (embed (x j)) a c) := by
  obtain ⟨m,_,P,W,D,raw,inj,rows⟩ := h
  refine ⟨D,raw,inj,fun t => (rows t).2.1,fun t => (rows t).2.2.1,?_,?_⟩
  · intro t u ne
    refine tuple_overlap (fun i => embed (x i)) _ ?_
      (rows t).1 (rows u).1 (fun eq => ne (P.injective eq)) ?_
    · intro i hi j hj eq
      exact inj ((rows t).2.1 (mem_inter.mp hi).1) ((rows t).2.1 (mem_inter.mp hj).1)
        (embed.injective eq)
    · intro i hi b
      obtain ⟨ht,hu⟩ := mem_inter.mp hi
      exact ((rows t).2.2.2 i ht b).trans ((rows u).2.2.2 i hu b).symm
  intro A e
  let lane (b : Fin m → Bool) (a : A) : degreeLT E2 (Samples.degree l+1) :=
    ⟨P (e a) b,mem_degreeLT.mpr (degree_le_natDegree.trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le ((rows (e a)).1 b)))⟩
  refine ⟨Submodule.span E2 (Set.range lane),?_,?_⟩
  · intro a c ne
    by_contra absent
    apply ne
    apply e.injective
    apply P.injective
    funext b
    have eq : lane b a = lane b c := of_not_not fun hne =>
      absent ⟨lane b,Submodule.subset_span (Set.mem_range_self b),hne⟩
    exact congrArg Subtype.val eq
  · intro j a c ha hc
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (P (e a) b).eval (embed (x j)) - (P (e c) b).eval (embed (x j)) = 0
    exact sub_eq_zero.mpr (((rows (e a)).2.2.2 j ha b).trans ((rows (e c)).2.2.2 j hc b).symm)

open Deferred

/-- Count full iid words, including possible repetitions. No conditioning
on a collision-free domain or union bound over supports is needed. -/
theorem marked_of_word_bound [Fintype Word]
    (h : ∀ l : Fin 3,
      (univ.filter (fun x : Position l → Word => MarkedFamily x)).card * 2^256 ≤
        Fintype.card (Position l → Word)) : MarkedBound := by
  intro l
  let e := Equiv.subtypeEquiv (emptyPoints l)
    (p := fun z => MarkedFamily (emptyPoints l z)) (q := fun w => MarkedFamily w) (fun _ => Iff.rfl)
  rw [markedSet,← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr (emptyPoints l)]
  simpa only [Fintype.card_subtype] using h l

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (Position)
open Table (Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
open Wire (Answers Front)
open Table (rest)
open RecursionFast.PaperTheorem
noncomputable section
open Lvm.FS
open DensePrefix

def power (l : Fin 3) : Nat := if l = 0 then 8 else if l = 1 then 4 else 3

def retained (l : Fin 3) : Nat := 2^(if l = 0 then 19 else if l = 1 then 23 else 22 : Nat)

def allowance (l : Fin 3) : ℝ :=
  ((if l = 0 then 44 else if l = 1 then 83 else 110 : Nat) : ℝ) / 1000

def initialWidth (l : Fin 3) : Nat :=
  (2^Roots.height l * (Samples.degree l + 1) + agreement l - 1) / agreement l

def Witnessed (l : Fin 3) (x : Position l → Word) : Prop :=
  ∃ P q, Witness embed x P q (Samples.degree l) (agreement l) (retained l)
    (allowance l * ((Samples.degree l+1 : Nat) : ℝ))

theorem MarkedFamily.witnessed {l : Fin 3} {x : Position l → Word} (h : MarkedFamily x) :
    Witnessed l x := by
  obtain ⟨D,raw,inj,sub,size,overlap,shared⟩ := h.shared
  unfold Witnessed
  refine witness_of_marks (ε := allowance l) embed x D inj raw sub size ?_
    (fun _ e => shared e) (power l) (initialWidth l) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j h
    refine le_trans (card_le_card ?_) (overlap i j h)
    intro b hb
    simp only [mem_inter] at hb ⊢
    exact hb
  · fin_cases l <;> decide
  · fin_cases l <;> decide
  · fin_cases l <;> decide
  · fin_cases l
    · exact compact43_margins.1.1
    · exact compact43_margins.2.1.1
    · exact compact43_margins.2.2.1
  · rw [show Fintype.card (Position l) = 2^Roots.height l from Fintype.card_fin _]
    fin_cases l <;> decide +kernel
  · rw [show Fintype.card (Label l) = 2^listBits l+1 from Fintype.card_fin _]
    fin_cases l <;> decide +kernel

/-- Sufficient counting goal for all three layers. The failure probability
here is for the original iid domain, with no union over chart masks. -/
theorem marked_of_witnesses [Fintype Word]
    (bound : ∀ l : Fin 3, (univ.filter (Witnessed l)).card * 2^256 ≤
      Fintype.card (Position l → Word)) : MarkedBound := by
  apply marked_of_word_bound
  intro l
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (bound l)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.witnessed⟩

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (Position)
open Table (Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
open Wire (Answers Front)
open Table (rest)
open RecursionFast.PaperTheorem
noncomputable section
open Lvm.FS
open DensePrefix

/-- Different bands may use different trials. The cover is checked on a
single scalar, the smallest selected frequency, or one for an empty prefix. -/
structure Cover (n q d m N : Nat) (ε : ℝ) where
  count : Nat
  small : count ≤ 32
  mix : Fin count → Mixture
  valid : ∀ i, (mix i).Valid n q d m N ε
  covers : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ∃ i, (mix i).lo ≤ y ∧ y ≤ (mix i).hi

/-- The finite certificate only needs adjacent endpoints, the first lower
endpoint and the last upper endpoint to certify coverage. -/
def Cover.from_chain {n q d m N k : Nat} {ε : ℝ} (mix : Fin (k+1) → Mixture)
    (small : k+1 ≤ 32) (ok : ∀ i, (mix i).Valid n q d m N ε)
    (first : (mix 0).lo ≤ 0) (last : 1 ≤ (mix (Fin.last k)).hi)
    (edges : ∀ i : Fin k, (mix i.succ).lo ≤ (mix i.castSucc).hi) :
    Cover n q d m N ε := by
  refine ⟨k+1,small,mix,ok,?_⟩
  intro y lo hi
  let S := univ.filter fun i => y ≤ (mix i).hi
  have ne : S.Nonempty := ⟨Fin.last k,mem_filter.mpr ⟨mem_univ _,hi.trans last⟩⟩
  obtain ⟨i,mem,least⟩ := S.exists_min_image Fin.val ne
  refine ⟨i,?_,(mem_filter.mp mem).2⟩
  cases i using Fin.cases with
  | zero => exact first.trans lo
  | succ j =>
    by_contra! h
    have prev : j.castSucc ∈ S := mem_filter.mpr ⟨mem_univ _,h.le.trans (edges j)⟩
    exact (Nat.not_succ_le_self j.val) (least _ prev)

variable {F I J : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {d m N : Nat} {ε : ℝ}

theorem cutoff (P : Finset J) (p : J → ℝ)
    (rangeP : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (sorted : ∀ i ∈ P, ∀ j ∉ P, p j ≤ p i) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ ∀ j, (j ∈ P → y ≤ p j) ∧ (j ∉ P → p j ≤ y) := by
  rcases P.eq_empty_or_nonempty with h|h
  · subst P
    exact ⟨1,zero_le_one,le_rfl,fun j => ⟨(fun hj => by simp at hj),fun _ => (rangeP j).2⟩⟩
  obtain ⟨i,hi,least⟩ := P.exists_min_image p h
  exact ⟨p i,(rangeP i).1,(rangeP i).2,fun j => ⟨least j,sorted i hi j⟩⟩

theorem count_witnesses [instJ : DecidableEq J] (v : I ↪ F)
    (C : Cover (Fintype.card J) (Fintype.card I) d m N ε)
    (bad : Finset (J → I))
    (wit : ∀ x ∈ bad, ∃ P p, Witness v x P p d m N ε) :
    bad.card * 2^256 ≤ Fintype.card (J → I) := by
  have he : instJ = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst instJ
  choose! P p good using wit
  let event := fun i => bad.filter fun x => ∀ j,
    (j ∈ P x → (C.mix i).lo ≤ p x j) ∧ (j ∉ P x → p x j ≤ (C.mix i).hi)
  refine band_union bad univ (by rw [card_univ,Fintype.card_fin]; exact C.small) event ?_ ?_
  · intro x hx
    obtain ⟨y,lo,hi,split⟩ := cutoff (P x) (p x) (good x hx).2.2.2.2.1 (good x hx).2.2.2.2.2
    obtain ⟨i,left,right⟩ := C.covers y lo hi
    refine ⟨i,mem_univ _,mem_filter.mpr ⟨hx,fun j => ?_⟩⟩
    exact ⟨fun h => left.trans ((split j).1 h),fun h => ((split j).2 h).trans right⟩
  · intro i _ ne
    exact mixture_bound v _ ne P p (fun x hx => good x (mem_filter.mp hx).1)
      (C.mix i) (C.valid i) (fun _ hx => (mem_filter.mp hx).2)

abbrev LayerCover (l : Fin 3) :=
  Cover (2^Roots.height l) (2^64) (Samples.degree l) (agreement l) (retained l)
    (allowance l * ((Samples.degree l+1 : Nat) : ℝ))

theorem marked_of_mixtures (C : ∀ l, LayerCover l) : MarkedBound := by
  let eqv : Word ≃ LatePoint.Coordinate := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
  let _ : Fintype Word := Fintype.ofEquiv LatePoint.Coordinate eqv.symm
  have hw : Fintype.card Word = 2^64 := (Fintype.card_congr eqv).trans (Fintype.card_fin _)
  apply marked_of_witnesses
  intro l
  have c : Cover (Fintype.card (Position l)) (Fintype.card Word) (Samples.degree l)
      (agreement l) (retained l) (allowance l * ((Samples.degree l+1 : Nat) : ℝ)) := by
    rw [hw,show Fintype.card (Position l) = 2^Roots.height l from Fintype.card_fin _]
    exact C l
  refine count_witnesses (I := Word) (J := Position l) embed c (univ.filter (Witnessed l)) ?_
  intro x hx
  exact (mem_filter.mp hx).2

open scoped NNReal

theorem combined_pruning (C : ∀ l, LayerCover l) (vk : Digest) (A : OProg (Digest × Proof))
    (Q : Nat) (ha : ∀ H, (A.queries H).length ≤ Q) :
    Deferred.payoff (fun _ L => pruningLoss L)
      (A.bind fun x => (Lvm6.Balanced.Wire.probe.V vk x.1 x.2).bind fun _ => .ret x) [] ≤
      (Q + Lvm6.Balanced.Wire.probe.qV) * ((1 : ℝ≥0) / 2^168) +
        (Deferred.slack + 3 / 2^256) := by
  rw [← Nat.cast_add]
  apply pruning_bound (marked_of_mixtures C)
  intro H
  rw [RecursionFast.OProg.queries_bind,RecursionFast.OProg.queries_bind,List.length_append,List.length_append]
  exact Nat.add_le_add (ha H) (Lvm6.Balanced.Wire.queries_probe H vk _ _)

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open DensePrefix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

/-- Layer targets coincide definitionally with the marked-family bound. -/
def frozenLayer (l : Fin 3) : Layer :=
  ⟨2^Roots.height l,Samples.degree l,agreement l,retained l,
    if l = 0 then 44 else if l = 1 then 83 else 110⟩

/-- Overlap is permitted. Every new band must start no later than the
previous upper endpoint, and the final one must reach the full grid. -/
def bandsChain (prev : Nat) : List RawBand → Bool
  | [] => false
  | m :: rest => decide (m.lo ≤ prev) &&
      (if rest.isEmpty then decide (grid ≤ m.hi) else bandsChain m.hi rest)

def bandsOK (bands : List RawBand) : Bool :=
  decide (bands.length ≤ 32) && bandsChain 0 bands

theorem bandsChain_covers {prev : Nat} {bands : List RawBand} {y : ℝ}
    (chain : bandsChain prev bands = true) (low : (prev:ℝ)/grid ≤ y) (high : y ≤ 1) :
    ∃ b ∈ bands, b.mix.lo ≤ y ∧ y ≤ b.mix.hi := by
  have pos : (0:ℝ) < grid := by exact_mod_cast (show 0 < grid by decide)
  induction bands generalizing prev with
  | nil => simp [bandsChain] at chain
  | cons m rest ih =>
    rw [bandsChain,Bool.and_eq_true,decide_eq_true_eq] at chain
    have left : m.mix.lo ≤ y := le_trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr chain.1) pos.le) low
    by_cases right : y ≤ m.mix.hi
    · exact ⟨m,List.mem_cons_self,left,right⟩
    have h := chain.2
    split at h
    · have cover : grid ≤ m.hi := of_decide_eq_true h
      have reach : 1 ≤ (m.hi:ℝ)/grid := (one_le_div pos).mpr (Nat.cast_le.mpr cover)
      exact (right (high.trans reach)).elim
    · obtain ⟨b,hb,hit⟩ := ih h (le_of_not_ge right)
      exact ⟨b,List.mem_cons_of_mem _ hb,hit⟩

/-- Supply the small adjacency proof separately from the independently
checked band certificates. No arithmetic check is repeated in this step. -/
def layerCover (l : Fin 3) (bands : List RawBand) (adj : bandsOK bands = true)
    (checks : bands.all (fun b => b.check (frozenLayer l)) = true) : LayerCover l := by
  rw [bandsOK,Bool.and_eq_true,decide_eq_true_eq] at adj
  rw [List.all_eq_true] at checks
  refine ⟨bands.length,adj.1,fun i => (bands.get i).mix,?_,?_⟩
  · intro i
    exact RawBand.valid (bands.get i) (frozenLayer l) (checks _ (List.get_mem bands i))
  · intro y low high
    obtain ⟨b,mem,hit⟩ := bandsChain_covers adj.2 (by simpa using low) high
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
    exact ⟨i,by rw [hi]; exact hit⟩

/-- Assemble the three independent layer results. -/
def allLayerCovers (first : LayerCover 0) (second : LayerCover 1) (third : LayerCover 2) :
    ∀ l, LayerCover l
  | ⟨0,_⟩ => first
  | ⟨1,_⟩ => second
  | ⟨2,_⟩ => third

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePrefix
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def layer0 : Layer := ⟨8388608,65541,252000,524288,44⟩
def test0_0 : RawTrial := ⟨84,⟨2617924770741899,99999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨1221841105453803,199999999999999999⟩,⟨17857143,499999999⟩,⟨1448633032777885360963852432519,43,0⟩,⟨1982701798314917204976774638007,0,56⟩,⟨1931687530077809454001277044638,34,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1479736365209339754956531140445,0,1⟩⟩
def band0_0 : RawBand := ⟨1269827739934263545592991936,-190684880151314,0,0,32911176,[⟨test0_0,2965471352192408186851,84,163876779014,12157617790175644,-15580959921866415,9741202843256496,78298066844918558587679⟩],[10259255, 13591623, 15757080, 17366916, 18653140, 19730284, 20663549, 21493688, 22247968, 22945644, 23600944, 24224818, 24826022, 25411825, 25988490, 26561624, 27136438, 27717958, 28311207, 28921372, 29553970, 30215023, 30911257, 31650328, 32441102, 33293993, 34221396, 35238231, 36362652, 37616964, 39028824, 40632828, 42472609, 44603615, 47096797, 50043471, 53561688, 57804458, 62970164, 69315384, 77170190, 86955871, 99205260, 114586790, 133935031, 158291766, 188961301, 227581987, 276215550, 337457981, 414578290, 511693018, 633985973, 787984929, 981910070, 1073741824],[17209374, 25657073, 30173281, 32076083, 32770667, 32911176]⟩
theorem band0_0_ok : band0_0.check layer0 = true := by decide +kernel
def test0_1 : RawTrial := ⟨88,⟨3123660237817039,124999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨318920787642459,49999999999999999⟩,⟨34090909,999999999⟩,⟨1382786061992808901542952463517,43,0⟩,⟨2070072176672635489692397199503,0,56⟩,⟨1843883551441263225934450089177,34,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1450629610312246586382436924140,0,1⟩⟩
def band0_1 : RawBand := ⟨237093842614231631765686237,-449958499607189,0,32911175,37428168,[⟨test0_1,3102883861274927086839,88,320282005315,12138726819127860,-15563448417652968,9722311876540999,82045244133311990729091⟩],[33054989, 33264514, 33570255, 34017406, 34673489, 35640549, 37075173, 39222351, 42474451, 47476287, 55313884, 67847971, 88273839, 121995935, 177974835, 270994709, 425573300, 682449027, 1073741824],[3213220, 4433866, 5394109, 6284494, 7195433, 8195951, 9357616, 10767230, 12534557, 14790345, 17658273, 21174527, 25153730, 29111411, 32443473, 34801394, 36242293, 37037044, 37428168]⟩
theorem band0_1_ok : band0_1.check layer0 = true := by decide +kernel
def test0_2 : RawTrial := ⟨76,⟨5786991598482093,199999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨3481851849958139,624999999999999999⟩,⟨19736842105263157,499999999999999999⟩,⟨1601120707629749665337910776157,43,0⟩,⟨1808018772605064034263774846617,0,56⟩,⟨2135023059551917257992161831168,34,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1541600521589661849770563671301,0,1⟩⟩
def band0_2 : RawBand := ⟨239365528911593269975641683,-439315800374234,0,37428167,42392883,[⟨test0_2,2690232372291160410589,76,368114915082,12198259933294355,-15618412434188307,9781844989622391,70799126378660069511801⟩],[37572008, 37783067, 38093198, 38549849, 39224251, 40224500, 41717047, 43963102, 47382288, 52666939, 60990289, 74382236, 96378357, 133060661, 194666428, 298282999, 472573948, 765744747, 1073741824],[3244007, 4339074, 5108881, 5741617, 6310729, 6856181, 7405682, 7982965, 8612259, 9321678, 10146644, 11133920, 12346431, 13868188, 15806345, 18282303, 21395504, 25140828, 29293877, 33372305, 36818592, 39315055, 40901642, 41819555, 42320153, 42392883]⟩
theorem band0_2_ok : band0_2.check layer0 = true := by decide +kernel
def test0_3 : RawTrial := ⟨72,⟨3054245565865549,99999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨662743792920447,124999999999999999⟩,⟨5208333333333333,124999999999999999⟩,⟨1690071858053624615197564468943,43,0⟩,⟨1720712526930256181170906131499,0,56⟩,⟨2253635451745146656597310675731,34,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1574513806219646738163197538317,0,1⟩⟩
def band0_3 : RawBand := ⟨227497096337379657881315922,-492324549786303,0,42392882,47794721,[⟨test0_3,2552382708099773373418,72,404784844447,12220215688543286,-15638510751124167,9803800744870583,67047222887537984561974⟩],[42536815, 42746374, 43051830, 43497796, 44150439, 45108740, 46522502, 48621919, 51767494, 56536404, 63874197, 75360429, 93659474, 123240032, 171462905, 250289568, 379184765, 589952480, 934597055, 1073741824],[3083160, 4075425, 4744954, 5272583, 5726770, 6142506, 6541618, 6940288, 7352637, 7792918, 8277317, 8825875, 9464948, 10230664, 11173933, 12367595, 13915822, 15963648, 18697439, 22310532, 26886719, 32182035, 37474702, 41848988, 44819898, 46537865, 47430417, 47794721]⟩
theorem band0_3_ok : band0_3.check layer0 = true := by decide +kernel
def test0_4 : RawTrial := ⟨69,⟨15935194256689821,499999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨12750622574005531,2499999999999999999⟩,⟨43478261,999999999⟩,⟨1763553248477050745241430491612,43,0⟩,⟨1655251714434738541640010185907,0,56⟩,⟨2351619601817814488033151120874,34,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1600136073448353438260084633726,0,1⟩⟩
def band0_4 : RawBand := ⟨222184873834730569499135863,-552810779972866,0,47794720,53320511,[⟨test0_4,2448884002480663272458,69,440591313326,12237498406640895,-15654260814943798,9821083461749391,64232168254880014987866⟩],[47959846, 48197538, 48540037, 49034274, 49748943, 50785349, 52294393, 54503768, 57762537, 62615653, 69929912, 81105670, 98422330, 125572592, 168450732, 236349247, 343915140, 514326125, 784299313, 1073741824],[3011166, 3966569, 4605443, 5105102, 5532359, 5921147, 6292460, 6661712, 7042236, 7447422, 7892484, 8396385, 8984385, 9691779, 10569676, 11694020, 13179374, 15198050, 17999275, 21901795, 27182347, 33743307, 40676355, 46479422, 50245150, 52228937, 53145704, 53320511]⟩
theorem band0_4_ok : band0_4.check layer0 = true := by decide +kernel
def test0_5 : RawTrial := ⟨62,⟨3546865818424509,99999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨1851940807219871,399999999999999999⟩,⟨967741935483871,19999999999999999⟩,⟨1962664093223564260294326177479,43,0⟩,⟨1502587510134495023433117807043,0,56⟩,⟨1308562520362199287485087701931,35,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1663292341056299196833677562211,0,1⟩⟩
def band0_5 : RawBand := ⟨241319476682958142759555823,-552528441328603,0,53320510,59256808,[⟨test0_5,2206976511407527818222,62,487938592732,12280937916833936,-15693555174646324,9864522973159386,57659736126284866983922⟩],[53491804, 53738347, 54093532, 54605924, 55346516, 56419821, 57981151, 60264144, 63625651, 68620445, 76127200, 87560524, 105219109, 132829370, 176350737, 245181871, 354112209, 526509120, 799350509, 1073741824],[3270488, 4284430, 4947055, 5452260, 5872259, 6242762, 6584750, 6912362, 7236430, 7566369, 7911407, 8281590, 8688819, 9148140, 9679533, 10310574, 11080538, 12046845, 13295183, 14954898, 17220071, 20369593, 24754862, 30666891, 37959333, 45585649, 51897640, 55958232, 58088399, 59072438, 59256808]⟩
theorem band0_5_ok : band0_5.check layer0 = true := by decide +kernel
def test0_6 : RawTrial := ⟨59,⟨7454429855671849,199999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨110709477151303,24999999999999999⟩,⟨1016949152542373,19999999999999999⟩,⟨2062460572540016852181006293652,43,0⟩,⟨1437200817413108326773192561292,0,56⟩,⟨1375099597666875775388934945468,35,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1691911736668007501131534706303,0,1⟩⟩
def band0_6 : RawBand := ⟨243373258646080142737117637,-598724574383797,0,59256807,65239879,[⟨test0_6,2103108324278046044379,59,528242149710,12301078369314529,-15711622308734514,9884663425639425,54841184952683601224675⟩],[59454251, 59735800, 60137639, 60711879, 61533928, 62713606, 64412208, 66869226, 70445027, 75690215, 83459437, 95097304, 112734656, 139739376, 181371820, 245748449, 345360767, 499502431, 738023834, 1073741824],[3298322, 4315677, 4979349, 5485092, 5905729, 6277283, 6620973, 6951193, 7279096, 7614538, 7967378, 8348590, 8771473, 9253221, 9817198, 10496441, 11339266, 12418421, 13846109, 15797949, 18547393, 22499226, 28160622, 35870918, 45093800, 53873211, 60087182, 63416600, 64893407, 65239879]⟩
theorem band0_6_ok : band0_6.check layer0 = true := by decide +kernel
def test0_7 : RawTrial := ⟨56,⟨3926887156112849,99999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨845399924405007,199999999999999999⟩,⟨53571429,999999999⟩,⟨2172949549166828041445778648779,43,0⟩,⟨1371844459096467628916800170810,0,56⟩,⟨1448765647539910530894688968958,35,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1721533252988279519106813823202,0,1⟩⟩
def band0_7 : RawBand := ⟨242845863369118668536991035,-640084678231548,0,65239878,71598016,[⟨test0_7,1999112014350408171712,56,571626677153,12322270096442738,-15730521874047601,9905855149518420,52021496978934099378892⟩],[65428339, 65694956, 66072409, 66607306, 67366370, 68445611, 69984125, 72185198, 75349179, 79925534, 86596229, 96409455, 110990959, 132866657, 165933041, 216129094, 292440919, 408482868, 584941527, 853272601, 1073741824],[3291175, 4286132, 4924008, 5401327, 5790692, 6127533, 6432207, 6717950, 6994379, 7269292, 7549751, 7842857, 8156448, 8499860, 8884906, 9327267, 9848602, 10479886, 11266867, 12279213, 13626071, 15482416, 18131457, 22021168, 27789361, 36065129, 46659334, 57435938, 65322273, 69466213, 71196008, 71598016]⟩
theorem band0_7_ok : band0_7.check layer0 = true := by decide +kernel
def test0_8 : RawTrial := ⟨53,⟨829832757518187,19999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨100643259537863,24999999999999999⟩,⟨28301887,499999999⟩,⟨2295946691928658889328105992646,43,0⟩,⟨1306523873085005478016820125759,0,56⟩,⟨1530771250228760628753660776756,35,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1752210462494219926608546869725,0,1⟩⟩
def band0_8 : RawBand := ⟨251469318023970740376162538,-676858690465694,0,71598015,78333553,[⟨test0_8,1894978089977077916559,53,616718892916,12344628911060028,-15750333048549811,9928213964405877,49200627079466494047391⟩],[71689784, 71818460, 71998938, 72252175, 72607708, 73107253, 73809914, 74799767, 76197068, 78175032, 80985369, 84997740, 90761487, 99102699, 111275773, 129194535, 155771190, 195396149, 254624015, 343212407, 475726016, 673944935, 970448370, 1073741824],[3408044, 4442793, 5110568, 5614438, 6029563, 6392844, 6725771, 7042670, 7354379, 7670200, 7999161, 8351045, 8737456, 9173171, 9678075, 10280151, 11020340, 11960723, 13198672, 14891673, 17300308, 20856759, 26243118, 34345197, 45629193, 58542269, 69144993, 75062188, 77509041, 78333553]⟩
theorem band0_8_ok : band0_8.check layer0 = true := by decide +kernel
def test0_9 : RawTrial := ⟨48,⟨1145342087199581,24999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨9226461548261421,2499999999999999999⟩,⟨1,15⟩,⟨2535107787080437085043245076563,43,0⟩,⟨2395509114521341565961747814620,0,57⟩,⟨1690226588790413432841714192277,35,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1805843105753652758379454058609,0,1⟩⟩
def band0_9 : RawBand := ⟨275665730108490269711387166,-660874677917014,0,78333552,85011480,[⟨test0_9,1721086455694166139727,48,670730343776,12384867994810381,-15785630343736000,9968453051133246,44496418527774057423547⟩],[78550468, 78855734, 79285613, 79891515, 80746575, 81955314, 83668019, 86102477, 89577380, 94564449, 101770692, 112268476, 127698719, 150578859, 184750073, 236010014, 313038081, 428827177, 602886083, 864538623, 1073741824],[3735967, 4848783, 5552545, 6071454, 6487997, 6842091, 7156314, 7444952, 7717936, 7982819, 8245889, 8512885, 8789533, 9082026, 9397541, 9744876, 10135321, 10583926, 11111445, 11747399, 12535085, 13539957, 14863989, 16670533, 19226704, 22969837, 28582738, 36954967, 48619092, 62238875, 73960618, 80936780, 84002733, 85011480]⟩
theorem band0_9_ok : band0_9.check layer0 = true := by decide +kernel
def test0_10 : RawTrial := ⟨48,⟨1145342087199581,24999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨461323077413071,124999999999999999⟩,⟨1,15⟩,⟨2535107787080437085043245076563,43,0⟩,⟨2395509114521341306327097847132,0,57⟩,⟨1690226588790413432841714192277,35,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1805843105753652763498899748293,0,1⟩⟩
def band0_10 : RawBand := ⟨260546186444000678800862438,-749227739706112,0,85011479,92023135,[⟨test0_10,1721086455694166139727,48,710212275503,12384867994810381,-15785630343736000,9968453051133246,44496418527774057423547⟩],[85094017, 85208111, 85365855, 85584006, 85885805, 86303531, 86882105, 87684199, 88797552, 90345543, 92502659, 95517403, 99746646, 105707605, 114156761, 126208865, 143512877, 168503939, 204753581, 257457442, 334145561, 445747623, 608160239, 844516626, 1073741824],[3531059, 4589782, 5267183, 5774287, 6188882, 6548942, 6876387, 7185632, 7487371, 7790559, 8103650, 8435567, 8796658, 9199867, 9662374, 10208110, 10871836, 11706059, 12793207, 14267740, 16357141, 19457357, 24260095, 31896831, 43759230, 59901432, 76076568, 86341355, 90560510, 91904579, 92023135]⟩
theorem band0_10_ok : band0_10.check layer0 = true := by decide +kernel
def test0_11 : RawTrial := ⟨44,⟨3123660237817039,62499⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨8557045332686741,2499999999999999999⟩,⟨34090909,499999999⟩,⟨1382786061992808901542952463517,44,0⟩,⟨2221705469708049025579648681552,0,57⟩,⟨1843883551404369737787030985945,35,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1851172488642375617945306290242,0,1⟩⟩
def band0_11 : RawBand := ⟨281492190533798053037125798,-734513618981064,0,92023134,98891024,[⟨test0_11,1581638284989502673415,44,764900844414,12420201795838516,-15816216746250227,10003786853243530,40730427450132067962915⟩],[92259103, 92586449, 93040789, 93671829, 94549125, 95770356, 97473326, 99853608, 103190794, 107888071, 114532444, 123986663, 137528537, 157057630, 185391873, 226680549, 286982550, 375116215, 503940445, 692242641, 967483705, 1073741824],[3814930, 4936597, 5639618, 6153669, 6562948, 6908016, 7211672, 7488205, 7747409, 7996582, 8241640, 8487807, 8740115, 9003818, 9284812, 9590124, 9928554, 10311591, 10754778, 11279851, 11918192, 12716617, 13747370, 15125939, 17043554, 19826797, 24042117, 30644847, 41017512, 56177102, 74089702, 88503879, 95854015, 98517460, 98891024]⟩
theorem band0_11_ok : band0_11.check layer0 = true := by decide +kernel
def test0_12 : RawTrial := ⟨42,⟨2617924770741899,49999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨32890836164480913,9999999999999999999⟩,⟨71428571,999999999⟩,⟨1448633012497023064320355752173,44,0⟩,⟨2134900183675749472669239372921,0,57⟩,⟨1931687530040915965853857941406,35,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1874701403600457136561182942594,0,1⟩⟩
def band0_12 : RawBand := ⟨289748358029812347847417785,-764175003500622,0,98891023,106542735,[⟨test0_12,1511790826477377216452,42,814299221973,12439092761201144,-15832401262778679,10022677819959396,38846510198398101470520⟩],[98963005, 99062162, 99198772, 99387017, 99646480, 100004231, 100497740, 101178972, 102120171, 103422109, 105225951, 107730524, 111217744, 116090478, 122929388, 132578464, 146272770, 165825454, 193893249, 234343175, 292761204, 377189398, 499223257, 675614168, 930574194, 1073741824],[3926822, 5082728, 5809191, 6342352, 6768782, 7130242, 7450289, 7743792, 8021072, 8289972, 8557029, 8828229, 9109577, 9407621, 9730020, 10086271, 10488720, 10954074, 11505775, 12177869, 13021552, 14116641, 15592353, 17665980, 20715512, 25410419, 32902698, 44867659, 62387669, 82389012, 97162145, 103870849, 106059183, 106542735]⟩
theorem band0_12_ok : band0_12.check layer0 = true := by decide +kernel
def test0_13 : RawTrial := ⟨39,⟨2819303599260507,49999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨30887125926445463,9999999999999999999⟩,⟨76923077,999999999⟩,⟨1560066332071104536691496714834,44,0⟩,⟨2004842032103597935124195179814,0,57⟩,⟨2080278878502764132550415909105,35,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1911138044264035370888845488785,0,1⟩⟩
def band0_13 : RawBand := ⟨304157364726220865189034834,-765028638399745,0,106542734,115037401,[⟨test0_13,1406851391279462072504,39,875293016128,12469186718576137,-15857925428368558,10052771774491258,36019429706881435675952⟩],[106591299, 106658203, 106750378, 106877385, 107052414, 107293677, 107626338, 108085213, 108718547, 109593342, 110802920, 112477751, 114801135, 118032159, 122539709, 128853356, 137739886, 150318089, 168228470, 193877556, 230778589, 284020395, 360932353, 472069107, 632664513, 864729057, 1073741824],[4122100, 5307258, 6034503, 6554070, 6957321, 7287923, 7570079, 7818594, 8043220, 8250785, 8446339, 8633819, 8816463, 8997086, 9178282, 9362583, 9552601, 9751172, 9961518, 10187446, 10433605, 10705845, 11011727, 11361271, 11768094, 12251180, 12837726, 13567851, 14502660, 15738505, 17433049, 19854027, 23470604, 29113838, 38184593, 52545216, 72705575, 93696896, 107351445, 112919650, 114635798, 115037401]⟩
theorem band0_13_ok : band0_13.check layer0 = true := by decide +kernel
def test0_14 : RawTrial := ⟨38,⟨5786991598482093,99999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨3021994000849721,999999999999999999⟩,⟨78947369,999999999⟩,⟨1601120719371301593873547600135,44,0⟩,⟨1961535886536164973401547060959,0,57⟩,⟨2135023059515023769844742727936,35,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1923600390905681654082093417673,0,1⟩⟩
def band0_14 : RawBand := ⟨285024247857448055664018657,-833769090820496,0,115037400,124979105,[⟨test0_14,1371823906277173493033,38,939545862876,12479734912982950,-15866793251539118,10063319966326030,35076738339289830496589⟩],[115047309, 115060820, 115079243, 115104365, 115138621, 115185335, 115249040, 115335923, 115454427, 115616080, 115836631, 116137608, 116548468, 117109562, 117876259, 118924697, 120359865, 122327061, 125028279, 128745879, 133877099, 140984699, 150871393, 164688513, 184091992, 211460554, 250193634, 305118009, 383062138, 493692451, 650718329, 873596974, 1073741824],[3862798, 4932581, 5566342, 6002051, 6326254, 6580073, 6786090, 6957929, 7104377, 7231392, 7343178, 7442798, 7532543, 7614166, 7689035, 7758235, 7822640, 7882965, 7939801, 7993642, 8044908, 8093956, 8141096, 8186598, 8230700, 8273615, 8315535, 8356635, 8397075, 8437005, 8476568, 8515899, 8555129, 8594387, 8633802, 8673503, 8713622, 8754296, 8795667, 8837886, 8881115, 8925528, 8971316, 9018687, 9067875, 9119139, 9172772, 9229108, 9288528, 9351471, 9418449, 9490059, 9567007, 9650130, 9740434, 9839134, 9947715, 10068008, 10202297, 10353463, 10525193, 10722268, 10950991, 11219817, 11540318, 11928685, 12408147, 13012988, 13795448, 14838053, 16276493, 18343702, 21457053, 26389536, 34568696, 48341042, 69875237, 95787500, 114634697, 122271795, 124378362, 124880781, 124979105]⟩
theorem band0_14_ok : band0_14.check layer0 = true := by decide +kernel
def test0_15 : RawTrial := ⟨28,⟨7853774312225697,99999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨1473650353977069,624999999999999999⟩,⟨53571429,499999999⟩,⟨2172949549166828041445778648779,44,0⟩,⟨1530442775317204475727277113760,0,57⟩,⟨1448765647521463602353538680246,36,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨2057786672779493489319363400082,0,1⟩⟩
def test0_16 : RawTrial := ⟨173,⟨6355655512783801,499999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨8108121039630179,9999999999999999999999999⟩,⟨14450867,124999999⟩,⟨2344608349552877735540967926388,44,0⟩,⟨2207408894004068656719533411642,0,79⟩,⟨1875858410787318312061620855458,33,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨2046032996181763923643475109754,0,2⟩⟩
def band0_15 : RawBand := ⟨214157137901727283755785699,-967707945128346,0,124979104,137079625,[⟨test0_15,1020013909694342190965,28,1034729903660,12603745073153394,-15967571040054092,10187330126223906,25639994776924793065553⟩,⟨test0_16,6393836256597960935717,173,58661539838,12634620702818225,-22011287800928504,9447818433750271,161795311945664601244053⟩],[125044948, 125132164, 125247702, 125400778, 125603623, 125872479, 126228935, 126701720, 127329123, 128162278, 129269648, 130743200, 132706986, 135329201, 138839324, 143552765, 149906698, 158512536, 170232965, 186294370, 208448169, 239195844, 282092189, 342146096, 426363902, 544529068, 710337442, 942999085, 1073741824],[2902370, 3882332, 4543097, 5053737, 5478754, 5850381, 6187374, 6501886, 6802512, 7095833, 7387289, 7681719, 7983742, 8298054, 8629699, 8984342, 9368580, 9790321, 10259273, 10787587, 11390737, 12088741, 12907882, 13883198, 15062132, 16510041, 18318715, 20619956, 23607775, 27574952, 32970982, 40479333, 51057035, 65695803, 84381980, 104340993, 120511432, 130136096, 134624839, 136444383, 137079625]⟩
theorem band0_15_ok : band0_15.check layer0 = true := by decide +kernel
def test0_17 : RawTrial := ⟨25,⟨8796227229692781,99999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨4320639971154873,1999999999999999999⟩,⟨3,24⟩,⟨2433703475597219601641515273500,44,0⟩,⟨1402234808182916203936275198311,0,57⟩,⟨1622617525221825691755396841036,36,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨2101771202680375224929703568715,0,1⟩⟩
def test0_18 : RawTrial := ⟨210,⟨26179247707419,2499⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨1085562664750451,199999999999999999999999999999999999⟩,⟨119047619,499999999⟩,⟨2414388367682279971629590707186,45,0⟩,⟨2030940999988124036347069969307,0,116⟩,⟨1545350024150792525050637842173,33,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1813352723991426689043868093568,0,2⟩⟩
def band0_16 : RawBand := ⟨184603569042622951571036488,-1048591563390370,0,137079624,152796563,[⟨test0_17,913824090275288923605,25,1161951157263,12649765871766279,-16003099135090971,10233350928084897,22805191815535532098997⟩,⟨test0_18,7965667724469794127697,210,57306583597,12928005113640350,-32459696798081932,9369113163558182,196542732048590349521893⟩],[137134050, 137205842, 137300549, 137425496, 137590361, 137807932, 138095121, 138474313, 138975171, 139637058, 140512311, 141670686, 143205445, 145241767, 147948490, 151554694, 156373388, 162835713, 171540745, 183328289, 199384912, 221396339, 251761051, 293879681, 352536419, 434406195, 548766954, 708536939, 931748954, 1073741824],[2501844, 3386703, 3998132, 4478164, 4881362, 5235105, 5555298, 5852126, 6132609, 6401885, 6663919, 6921919, 7178604, 7436379, 7697457, 7963954, 8237961, 8521606, 8817112, 9126849, 9453392, 9799582, 10168596, 10564031, 10990002, 11451272, 11953413, 12503021, 13108004, 13777977, 14524817, 15363453, 16313014, 17398542, 18653576, 20124158, 21875158, 24000472, 26639730, 30005863, 34429894, 40428804, 48786684, 60567908, 76777554, 97155505, 118450601, 135372434, 145373034, 150070171, 152004498, 152754311, 152796563]⟩
theorem band0_16_ok : band0_16.check layer0 = true := by decide +kernel
def test0_19 : RawTrial := ⟨21,⟨2617924770741899,24999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨949649543344939,499999999999999999⟩,⟨2857142857142857,19999999999999999⟩,⟨1448633021188821119021631841452,45,0⟩,⟨2465619267781480743733637633868,0,58⟩,⟨1931687530022469221780148389790,36,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨2163427974453331144667611332891,0,1⟩⟩
def test0_20 : RawTrial := ⟨191,⟨2878346606574863,249999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨3825351860448719,499999999999999999999999999999999999⟩,⟨52356021,199999999⟩,⟨1327281565376468927137029251366,46,0⟩,⟨1431343244390613498373547837817,0,115⟩,⟨1699075942768913228178166309460,33,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1925816788528600618093031180730,0,2⟩⟩
def band0_17 : RawBand := ⟨181669728944244672875907241,-1068809668936382,0,152796562,175248071,[⟨test0_19,771651835116499956441,21,1334964594888,12720567740348295,-16055390968509153,10304152796666175,19022435429476942559593⟩,⟨test0_20,7255237400152004646519,191,71391791535,12966515588776812,-32320304379827369,9407623638082011,178802393078616963151055⟩],[152841651, 152900991, 152979090, 153081886, 153217203, 153395352, 153629931, 153938883, 154345907, 154882341, 155589685, 156523004, 157755544, 159385045, 161542458, 164404107, 168208870, 173282750, 180074451, 189207412, 201556422, 218360433, 241387138, 273167941, 317322186, 378988107, 465388679, 586609240, 756734910, 995502066, 1073741824],[2462083, 3315832, 3898424, 4350734, 4726621, 5052955, 5345230, 5613270, 5863757, 6101490, 6330084, 6552373, 6770665, 6986908, 7202798, 7419861, 7639510, 7863085, 8091890, 8327218, 8570373, 8822692, 9085556, 9360411, 9648776, 9952260, 10272573, 10611539, 10971109, 11353376, 11760596, 12195208, 12659866, 13157483, 13691286, 14264898, 14882451, 15548740, 16269435, 17051379, 17902992, 18834839, 19860416, 20997274, 22268625, 23705703, 25351292, 27265101, 29532121, 32275813, 35679070, 40017214, 45707514, 53373332, 63890047, 78283034, 97161571, 119404333, 141109759, 157584592, 167307041, 172061855, 174148380, 175017431, 175248071]⟩
theorem band0_17_ok : band0_17.check layer0 = true := by decide +kernel
def test0_21 : RawTrial := ⟨18,⟨3054245565865549,24999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨533243066204457,312499999999999999⟩,⟨8333333333333333,49999999999999999⟩,⟨1690071858053624655759289062230,45,0⟩,⟨2215174029465347692960776706612,0,58⟩,⟨2253635451689806424376182020883,36,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨2212097930925969062495725554451,0,1⟩⟩
def test0_22 : RawTrial := ⟨219,⟨5020677642518711,499999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨4707584372129087,999999999999999999999999999999999999⟩,⟨45662100456621,199999999999999⟩,⟨2315166928840581581308188464401,45,0⟩,⟨1761450798320915800161831211845,0,116⟩,⟨1481842488917783150437902408132,33,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1764541511589180111377487638104,0,2⟩⟩
def band0_18 : RawBand := ⟨125800427882623997336977580,-1252061288233605,0,175248070,209186089,[⟨test0_21,664504790664009719028,18,1581438343810,12783165641964598,-16098887295590301,10366750698281924,16182935208471125357192⟩,⟨test0_22,8302219315835231997713,219,80102388577,12910964184696587,-32517507297416173,9352072234453648,204941939217495067162265⟩],[175439934, 175686798, 176004492, 176413441, 176940029, 177618376, 178492681, 179620313, 181075925, 182956965, 185391133, 188546560, 192645865, 197985773, 204964783, 214122554, 226196280, 242201482, 263547057, 292196527, 330888009, 383423918, 455041718, 552892829, 686700639, 869708566, 1073741824],[1704913, 2276357, 2660468, 2956079, 3200660, 3412789, 3603145, 3778505, 3943508, 4101531, 4255175, 4406547, 4557439, 4709445, 4864043, 5022657, 5186703, 5357626, 5536929, 5726200, 5927133, 6141539, 6371357, 6618650, 6885590, 7174427, 7487436, 7826837, 8194693, 8592773, 9022402, 9484297, 9978419, 10503863, 11058810, 11640572, 12245734, 12870378, 13510372, 14161676, 14820626, 15484161, 16149981, 16816632, 17483526, 18150928, 18819914, 19492334, 20170789, 20858633, 21560012, 22279957, 23024529, 23801050, 24618430, 25487639, 26422371, 27439994, 28562919, 29820607, 31252554, 32912824, 34877062, 37253543, 40200860, 43956452, 48882257, 55534591, 64757030, 77750120, 95921606, 120019485, 148137442, 174463397, 193016685, 203011728, 207487385, 209186089]⟩
theorem band0_18_ok : band0_18.check layer0 = true := by decide +kernel
def test0_23 : RawTrial := ⟨14,⟨3141509724890279,19999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨14563911610509799,9999999999999999999⟩,⟨107142857,499999999⟩,⟨2172949528885965744802281968433,45,0⟩,⟨1890648046576073151071447893697,0,58⟩,⟨1448765647512240322550404272986,37,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨2280502937558870338065049665635,0,1⟩⟩
def test0_24 : RawTrial := ⟨170,⟨12935628278959973,4999999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨1216682865326103,999999999999999999999999999999999999⟩,⟨294117647,999999999⟩,⟨1491239874454950310368916270326,46,0⟩,⟨1820999336407242690638118579728,0,118⟩,⟨1527169436075829048703034462217,31,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨1984904913403846730926241438240,0,1⟩⟩
def band0_19 : RawBand := ⟨144256674162780888447593599,-1326803136662009,0,209186088,264128707,[⟨test0_23,520789815580041038620,14,1965990586809,12885220046073946,-16163215367599173,10468805102931976,12393386463041175052128⟩,⟨test0_24,6469931186198283621598,170,120207387978,13013814049957415,-33066955960397704,8801357443479976,156956979616835691224146⟩],[209466517, 209826102, 210287300, 210879015, 211638490, 212613792, 213867080, 215478936, 217554146, 220229492, 223684354, 228155294, 233956361, 241507679, 251376136, 264333771, 281441955, 304172546, 334580506, 375544534, 431091262, 506814627, 610406507, 752354940, 946944135, 1073741824],[1955042, 2596241, 3023193, 3350192, 3620369, 3855060, 4066546, 4262680, 4448919, 4629345, 4807231, 4985380, 5166348, 5352606, 5546667, 5751195, 5969113, 6203706, 6458737, 6738564, 7048268, 7393780, 7781989, 8220813, 8719174, 9286827, 9933944, 10670366, 11504474, 12441715, 13483017, 14623534, 15852269, 17153004, 18506500, 19893404, 21297008, 22705168, 24111147, 25513570, 26915906, 28325846, 29754855, 31218044, 32734455, 34327838, 36028040, 37873213, 39913194, 42214671, 44869115, 48005152, 51808092, 56550981, 62643616, 70706942, 81673024, 96871117, 117925282, 145990149, 179746051, 213365690, 239117432, 254139523, 261265316, 264128707]⟩
theorem band0_19_ok : band0_19.check layer0 = true := by decide +kernel
def test0_25 : RawTrial := ⟨8,⟨1374410504639497,4999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨11301774390699109,9999999999999999999⟩,⟨3,7⟩,⟨1901330840310327813782433807422,46,0⟩,⟨1467166118970341647827034675889,0,58⟩,⟨1267669941569751460071707967592,38,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨2391428650009731381793062304751,0,1⟩⟩
def test0_26 : RawTrial := ⟨69,⟨796759712834491,62499⟩,⟨1776492364672619,4999999999999999999999999999999⟩,⟨626596195659533,499999999999999999999999⟩,⟨9057971,31249999⟩,⟨1837034625379901902691699811952,49,0⟩,⟨1364709785152446650786815686597,0,81⟩,⟨1881295681542795843921164672715,33,0⟩,⟨2028395702871000113448466634314,0,52⟩,⟨2166895277756013484346883136029,0,1⟩⟩
def test0_27 : RawTrial := ⟨156,⟨2819303599260507,999999⟩,⟨1776492364672619,499999999999999999999999999999⟩,⟨4418271881067489,2499999999999999999999999999999999999⟩,⟨320512821,999999999⟩,⟨1625069096752436488080454772967,46,0⟩,⟨1322558308788909624061981129951,0,117⟩,⟨1664223103362992325881103096410,31,0⟩,⟨1267747314294375070905291646446,0,48⟩,⟨2021255249043254917551895410506,0,1⟩⟩
def band0_20 : RawBand := ⟨169698590824587493960771804,-1338403427328053,0,264128706,388643762,[⟨test0_25,302691439876379444906,8,2907961443520,13112470254498787,-16266192592357499,10696055310814266,6700361613749476997366⟩,⟨test0_26,2790162314145092146955,69,152339261531,13942925364791609,-22769513752617827,9448993782046921,67707919759418279722155⟩,⟨test0_27,5946186241555882859692,156,93309899246,13048713771963370,-32915353275459326,8836257164774542,143974096564553276260232⟩],[264344541, 264617307, 264962083, 265397978, 265949230, 266646617, 267529279, 268647075, 270063660, 271860521, 274142328, 277044088, 280740823, 285460829, 291504097, 299268293, 309285959, 322278611, 339236543, 361537970, 391128342, 430790569, 484548465, 558253881, 660400846, 803176021, 1003735477, 1073741824],[2299844, 3043312, 3533221, 3904956, 4209478, 4471913, 4706660, 4922877, 5126886, 5323380, 5516091, 5708190, 5902552, 6101949, 6309204, 6527332, 6759677, 7010066, 7282980, 7583761, 7918858, 8296126, 8725175, 9217765, 9788214, 10453746, 11234632, 12153879, 13236099, 14505118, 15980021, 17669822, 19567934, 21648626, 23867794, 26168826, 28491766, 30782288, 32997606, 35108456, 37098062, 38959580, 40693229, 42303784, 43798650, 45186519, 46476480, 47677479, 48798006, 49845939, 50828483, 51752163, 52622857, 53445841, 54225842, 54967094, 55673392, 56348141, 56994401, 57614929, 58212215, 58788516, 59345882, 59886184, 60411134, 60922307, 61421156, 61909029, 62387183, 62856795, 63318975, 63774774, 64225195, 64671200, 65113718, 65553653, 65991892, 66429310, 66866777, 67305165, 67745356, 68188246, 68634755, 69085832, 69542465, 70005689, 70476597, 70956347, 71446177, 71947418, 72461509, 72990013, 73534639, 74097264, 74679960, 75285028, 75915032, 76572848, 77261712, 77985288, 78747744, 79553845, 80409067, 81319738, 82293214, 83338091, 84464482, 85684359, 87011991, 88464507, 90062627, 91831615, 93802534, 96013917, 98514006, 101363774, 104641039, 108446073, 112909269, 118201534, 124548129, 132246334, 141685984, 153368146, 167908188, 185991178, 208218952, 234769238, 264855287, 296253838, 325555421, 349540742, 366764538, 377832417, 384390338, 388077247, 388643762]⟩
theorem band0_20_ok : band0_20.check layer0 = true := by decide +kernel
def test0_28 : RawTrial := ⟨30,⟨29320757432309273,999999⟩,⟨1776492364672619,4999999999999999999999999999999⟩,⟨500940188739113,99999999999999999999999⟩,⟨666666667,999999999⟩,⟨2112589823623325815486219682570,50,0⟩,⟨1363792946087088461431635265479,0,79⟩,⟨2163490033678292461231350143539,34,0⟩,⟨2028395702871000113448466634314,0,52⟩,⟨2363902573314677048110464857171,0,1⟩⟩
def band0_21 : RawBand := ⟨316419687362299576226565292,-1798187675182793,404975184721294,388643761,1073741824,[⟨test0_28,1238526383057169631831,30,1486595764494,14281155228731846,-22206836705181276,9787223645116380,28934380600697386305183⟩],[390281149, 392293854, 394769248, 397815726, 401568111, 406194628, 411905978, 418967292, 427714076, 438573789, 452095543, 468991763, 490197869, 516959832, 550966110, 594552501, 651031235, 725240669, 824505965, 960409894, 1073741824],[4288286, 5583081, 6435450, 7100338, 7673248, 8203570, 8723711, 9260331, 9840578, 10497460, 11276755, 12248421, 13528156, 15322050, 18026882, 22474197, 30566106, 46936473, 82100269, 147326399, 216964258, 262606820, 293410528, 316660678, 335760102, 352494271, 367944363, 382868132, 397887167, 413602511, 430692314, 450027158, 472845100, 501062079, 537884979, 589147553, 666562646, 796820468, 1052237940, 1073741824]⟩
theorem band0_21_ok : band0_21.check layer0 = true := by decide +kernel
end Lvm6.Balanced.Adaptive.DensePrefix
namespace Lvm6.Balanced.Adaptive.DensePruning
open DensePrefix
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def rows0 : List RawBand := [band0_0,band0_1,band0_2,band0_3,band0_4,band0_5,band0_6,band0_7,band0_8,band0_9,band0_10,band0_11,band0_12,band0_13,band0_14,band0_15,band0_16,band0_17,band0_18,band0_19,band0_20,band0_21]
noncomputable def cover0 : LayerCover 0 := by
  refine layerCover 0 rows0 (by decide +kernel) ?_
  change rows0.all (fun b => b.check layer0) = true
  simp only [rows0,List.all_cons,List.all_nil,band0_0_ok,band0_1_ok,band0_2_ok,band0_3_ok,band0_4_ok,band0_5_ok,band0_6_ok,band0_7_ok,band0_8_ok,band0_9_ok,band0_10_ok,band0_11_ok,band0_12_ok,band0_13_ok,band0_14_ok,band0_15_ok,band0_16_ok,band0_17_ok,band0_18_ok,band0_19_ok,band0_20_ok,band0_21_ok,Bool.true_and]
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePrefix
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def layer1 : Layer := ⟨4194304,4099,23500,8388608,83⟩
def test1_0 : RawTrial := ⟨708,⟨621344557495703,49999⟩,⟨555518088127513,4999999999999999999999999999999⟩,⟨1250691831505743,199999999999999⟩,⟨353107,999999999⟩,⟨1832094500736416924400267716789,41,0⟩,⟨1983251827538489237961169604139,0,51⟩,⟨1833885445542060844282828409200,33,0⟩,⟨1268579055258270422992354400990,0,53⟩,⟨2468727637892283237294625565088,0,2⟩⟩
def band1_0 : RawBand := ⟨182739993868624170533016576,-149077729766997,0,0,3391128,[⟨test1_0,2824703749288710214702,708,26799605817,11690032049312992,-14173472400953320,9438629003481107,47293066128393262207938⟩],[1619076, 2600626, 3814664, 5640203, 8719699, 14236896, 24311693, 42750226, 76497414, 138263324, 251310598, 458215769, 836904686, 1073741824],[2476588, 3391128]⟩
theorem band1_0_ok : band1_0.check layer1 = true := by decide +kernel
def test1_1 : RawTrial := ⟨631,⟨55773305446207,15999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨2838952660578291,19999999999999999⟩,⟨792393,499999999⟩,⟨2055664228862684138202161578374,42,0⟩,⟨1440574353631744661919132059015,0,55⟩,⟨2057671784012319083538963207553,31,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1893839907910078558296233408299,0,1⟩⟩
def band1_1 : RawBand := ⟨65562939618220911773837455,-395907717346959,0,3391127,5265355,[⟨test1_1,2587365265016043945568,631,49981947550,12018263035411927,-15429195252902643,8922434677001933,40890033723820423093192⟩],[3642712, 4042178, 4699188, 5829601, 7878784, 11782919, 19462938, 34718285, 65045285, 125334524, 245187867, 483453004, 957117520, 1073741824],[888543, 1474423, 2189427, 3115980, 4192871, 5154538, 5265355]⟩
theorem band1_1_ok : band1_1.check layer1 = true := by decide +kernel
def test1_2 : RawTrial := ⟨494,⟨1113137516971047,249999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨11127232316380777,99999999999999999⟩,⟨4048582995951417,1999999999999999999⟩,⟨1312878717120015744336041205746,43,0⟩,⟨2258523817528579536625854999757,0,56⟩,⟨1314160825537351212945846574595,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2004105896771068264734409863773,0,1⟩⟩
def band1_2 : RawBand := ⟨71417039346527518855077057,-510910266350284,0,5265354,7336268,[⟨test1_2,2041211729135108796369,494,67192645627,12117660015967008,-15528067278430141,9021831643724914,32026224830422906582909⟩],[5522597, 5920000, 6545771, 7556123, 9237887, 12130023, 17243057, 26422683, 42971520, 72815519, 126636089, 223695930, 398733332, 714395214, 1073741824],[967881, 1576013, 2319321, 3341509, 4704888, 6204070, 7336268]⟩
theorem band1_2_ok : band1_2.check layer1 = true := by decide +kernel
def test1_3 : RawTrial := ⟨443,⟨4965146125360697,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨9480364805151563,4999999999999999999⟩,⟨6772009,999999999⟩,⟨2196034142596564575290020549809,44,0⟩,⟨2463046088299095398535431923171,0,62⟩,⟨1465452478104737982440548060083,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2048506123520246170109748205748,0,1⟩⟩
def band1_3 : RawBand := ⟨69661397192128068606273378,-696542098434816,0,7336267,9424227,[⟨test1_3,1904156020038133646634,443,82438483332,12608036385978155,-17181714894153246,9066080732508586,28791374983580742172930⟩],[7571481, 7924031, 8457876, 9277303, 10556888, 12595452, 15910014, 21388691, 30526281, 45805732, 71362162, 114108127, 185605498, 305192786, 505215797, 839776482, 1073741824],[944087, 1538564, 2295219, 3422817, 5123227, 7270512, 9065696, 9424227]⟩
theorem band1_3_ok : band1_3.check layer1 = true := by decide +kernel
def test1_4 : RawTrial := ⟨378,⟨2909470547003689,499999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨8529937421909077,99999999999999999⟩,⟨2645503,999999999⟩,⟨1715772944879913589489758573735,43,0⟩,⟨1731343992975613398821920848516,0,56⟩,⟨1717448274553477105122270217469,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2108029052641795660229072424953,0,1⟩⟩
def band1_4 : RawBand := ⟨74458756797761996359822999,-764975219514033,0,9424226,11546175,[⟨test1_4,1575156761962724807531,378,99227779473,12226344541542144,-15636009478912148,9130516114863575,24512989682560687863655⟩],[9660234, 10002253, 10500895, 11233614, 12320909, 13953042, 16433179, 20244167, 26147086, 35326191, 49615321, 71862104, 106498329, 160423794, 244380859, 375094404, 578603554, 895448868, 1073741824],[1009104, 1621750, 2388202, 3536744, 5352590, 7914745, 10435557, 11546175]⟩
theorem band1_4_ok : band1_4.check layer1 = true := by decide +kernel
def test1_5 : RawTrial := ⟨328,⟨6705974797362161,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨7054860809582621,4999999999999999999⟩,⟨9146341,999999999⟩,⟨1482992500145141938981674555185,45,0⟩,⟨1832888045731618442863870431703,0,62⟩,⟨1979254413922124780628078375852,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2156223550649549688855517765915,0,1⟩⟩
def band1_5 : RawBand := ⟨79708179278158429804479358,-830799348179830,0,11546174,13768021,[⟨test1_5,1422824438391567258503,328,116609627560,12730086980620632,-17301714701233966,9188131345944990,21321693591232392744075⟩],[11773332, 12101564, 12578153, 13274647, 14301045, 15829210, 18131262, 21640777, 27045760, 35424276, 48446847, 68698766, 100194649, 149177235, 225355246, 343827745, 528076884, 814622248, 1073741824],[1080247, 1715495, 2495437, 3659422, 5546423, 8420914, 11657693, 13739837, 13768021]⟩
theorem band1_5_ok : band1_5.check layer1 = true := by decide +kernel
def test1_6 : RawTrial := ⟨295,⟨3728067344974219,499999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨12717757297818699,9999999999999999999⟩,⟨2542373,249999999⟩,⟨1648886736924199500908464656583,45,0⟩,⟨1652068407077971895866489087533,0,62⟩,⟨2200662534768532765506945580089,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2189257588984958815120908390360,0,1⟩⟩
def band1_6 : RawBand := ⟨80294272721133694771965316,-914916653229773,0,13768020,16196659,[⟨test1_6,1283828824854746326664,295,134588219119,12773147304255507,-17343892387246620,9231191630048404,19176496637040000017200⟩],[13951279, 14211160, 14580762, 15108441, 15865622, 16959110, 18550594, 20887318, 24349135, 29517905, 37276465, 48951641, 66532512, 93008542, 132880419, 192925925, 283352136, 419530514, 624609888, 933451498, 1073741824],[1088190, 1704936, 2446280, 3547104, 5379420, 8415486, 12421739, 15504230, 16196659]⟩
theorem band1_6_ok : band1_6.check layer1 = true := by decide +kernel
def test1_7 : RawTrial := ⟨200,⟨10997798667673943,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨8710994569537189,9999999999999999999⟩,⟨3,199⟩,⟨2432107823464829168814624157111,45,0⟩,⟨2263159861531322626280420750501,0,63⟩,⟨1622988619321694836980720670661,33,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2290267444147009239410463572730,0,1⟩⟩
def test1_8 : RawTrial := ⟨1547,⟨7109113553764671,2499999⟩,⟨1666554264382539,24999999999999999999999999999999⟩,⟨5311324416519813,9999999999999999999999999⟩,⟨1616031,124999999⟩,⟨1746827394694085042892740396106,47,0⟩,⟨1736326835181234897424291581496,0,85⟩,⟨1678591979050925501449217116566,31,0⟩,⟨1522294866309924507590825281188,0,54⟩,⟨2295437190730227970513731926460,0,2⟩⟩
def band1_7 : RawBand := ⟨54520190208071722350464623,-1197455386156741,0,16196658,18925161,[⟨test1_7,880803004293809633134,200,160512006176,12930974514057009,-17497559409104194,9389018858782886,12995766192171062346354⟩,⟨test1_8,7077799722730143084467,1547,8908054580,13359528574275505,-23797616768484010,8839748225761595,104300988453390130149387⟩],[16382281, 16629949, 16961199, 17405614, 18004216, 18814512, 19918102, 21432235, 23527377, 26453626, 30579462, 36446459, 44843603, 56907774, 74266815, 99253432, 135220539, 186993635, 261518770, 368794482, 523213235, 745492358, 1065453553, 1073741824],[738886, 1222060, 1753354, 2381528, 3153230, 4144285, 5484020, 7361333, 9947178, 13117945, 16159736, 18239371, 18925161]⟩
theorem band1_7_ok : band1_7.check layer1 = true := by decide +kernel
def test1_9 : RawTrial := ⟨172,⟨12788137985667377,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨7530263578118257,9999999999999999999⟩,⟨17441861,999999999⟩,⟨1414016219796202958373673643852,46,0⟩,⟨1956400057502724403788115436269,0,63⟩,⟨1887196068954691469370218758438,33,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2321841758488940934011579841329,0,1⟩⟩
def test1_10 : RawTrial := ⟨1433,⟨3069867039127409,1999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨16565434362607581,99999999999999999999999999⟩,⟨6978367,499999999⟩,⟨2262952130094505270972453644718,45,0⟩,⟨1805137222821945638841574817531,0,85⟩,⟨1812129652735785866513086352570,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1432461175305669662499772236410,0,1⟩⟩
def band1_8 : RawBand := ⟨53019909495674315261730307,-1268739997836453,0,18925160,21964130,[⟨test1_9,760990735892608405886,172,185081462542,12992221070629713,-17556707739602082,9450265402897222,11172374131545300862066⟩,⟨test1_10,6328596897480929779749,1433,11110215442,12901700800337328,-23781834473616281,8589357822029176,93234244643857625706181⟩],[19111667, 19357831, 19683377, 20114993, 20689076, 21455730, 22484658, 23873936, 25763132, 28352859, 31933493, 36926190, 43939304, 53843609, 67873431, 87770385, 115995417, 156035423, 212836197, 293413806, 407721247, 569877846, 799913287, 1073741824],[718553, 1185538, 1700972, 2307740, 3036411, 3934611, 5092551, 6663979, 8863672, 11863193, 15470393, 18851874, 21127571, 21964130]⟩
theorem band1_8_ok : band1_8.check layer1 = true := by decide +kernel
def test1_11 : RawTrial := ⟨145,⟨3033875494530743,199999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3195944973511797,4999999999999999999⟩,⟨20689655172413793,999999999999999999⟩,⟨1677315740320571832175231061922,46,0⟩,⟨1660644907071493541798304027835,0,63⟩,⟨2238604992111878697046609487221,33,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2353124029940829491371905681612,0,1⟩⟩
def test1_12 : RawTrial := ⟨1433,⟨3069867039127409,1999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3166347506105819,99999999999999999999999999999999999999⟩,⟨6978367,199999999⟩,⟨1414345081309065794357783527948,47,0⟩,⟨1517489827402114010711937801879,0,127⟩,⟨1812129652735785866513086352570,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1432461175305669735644188487965,0,1⟩⟩
def band1_9 : RawBand := ⟨49930155458751815463028585,-1340914225031517,0,21964129,25491091,[⟨test1_11,644885292926302167964,145,215927648405,13061564013156872,-17623264691939151,9519608357872595,9413224519888082476892⟩,⟨test1_12,6511115902464296616618,1433,12495893544,13273790480058910,-35674270928262049,8589357822029176,93416763648840992543050⟩],[22138169, 22367555, 22670356, 23070864, 23601958, 24308490, 25252219, 26519077, 28229968, 30556885, 33746832, 38156775, 44303226, 52929990, 65098208, 82307890, 106671626, 141170347, 190020997, 259194210, 357144461, 495843406, 692243080, 970347804, 1073741824],[676679, 1118053, 1601868, 2155578, 2784241, 3497637, 4329585, 5349453, 6673527, 8476640, 10976182, 14306494, 18205778, 21818682, 24300270, 25491091]⟩
theorem band1_9_ok : band1_9.check layer1 = true := by decide +kernel
def test1_13 : RawTrial := ⟨129,⟨17050850647556501,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨5717432209061567,9999999999999999999⟩,⟨11627907,499999999⟩,⟨1885354905681430089724249995922,46,0⟩,⟨1485417420856223485285094839930,0,63⟩,⟨2516261425223730395673811890814,33,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2372062637025875646401736052290,0,1⟩⟩
def test1_14 : RawTrial := ⟨1328,⟨1656294980071377,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3133630707776579,99999999999999999999999999999999999999⟩,⟨18825301,499999999⟩,⟨1526172061372675733883837098649,47,0⟩,⟨1501810118035390771310865241377,0,127⟩,⟨1955407976089171049285785981548,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1479655508437797440194254393033,0,1⟩⟩
def band1_10 : RawBand := ⟨50846493337663865646547463,-1406098171187924,0,25491090,29584404,[⟨test1_13,575773170607940846614,129,246571473125,13109043729432241,-17668547039016895,9567088073332845,8370311224130548183574⟩,⟨test1_14,6045476429373181855943,1328,13943089160,13304691776922143,-35678488669967616,8620259119677068,86594942630427183815979⟩],[25667468, 25898072, 26199960, 26595815, 27115966, 27801243, 28707039, 29909187, 31512519, 33663413, 36568173, 40519684, 45935278, 53408850, 63780222, 78226317, 98384946, 126531976, 165837352, 220725076, 297372681, 404406731, 553873734, 762595959, 1054064754, 1073741824],[689098, 1134300, 1625199, 2193881, 2845909, 3586525, 4443625, 5482709, 6820628, 8644834, 11220986, 14810541, 19345740, 23975345, 27436359, 29318193, 29584404]⟩
theorem band1_10_ok : band1_10.check layer1 = true := by decide +kernel
def test1_15 : RawTrial := ⟨107,⟨20556633023689613,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨4790317654634307,9999999999999999999⟩,⟨28037383177570093,999999999999999999⟩,⟨2272997965854980494476819040983,46,0⟩,⟨2489096865670349992579084505615,0,64⟩,⟨1516811793694460693818404927210,34,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2398606548994352117465438929216,0,1⟩⟩
def test1_16 : RawTrial := ⟨1230,⟨1117662466227027,624999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨31165205027557,999999999999999999999999999999999999⟩,⟨40650407,999999999⟩,⟨1647769548195490931629769658976,47,0⟩,⟨1493609956172588361228583419360,0,127⟩,⟨2111204709049367269353817414730,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1526598259023154471622816372649,0,1⟩⟩
def band1_11 : RawBand := ⟨50270410014885121648520390,-1464118092867092,0,29584403,34335015,[⟨test1_15,480302077397624018950,107,288297648182,13184974494060534,-17740392408808066,9643018838769241,6935683003266812867358⟩,⟨test1_16,5610199092891108963571,1230,16716749249,13335822026758394,-35680712031566714,8651389360122841,80225562758994234635551⟩],[29775939, 30023874, 30345198, 30762264, 31304634, 32011647, 32936041, 34149114, 35748164, 37867291, 40693129, 44487658, 49620839, 56616158, 66212090, 79442572, 97742245, 123090305, 158216769, 206897209, 274361916, 367859164, 497434104, 677008000, 925873900, 1073741824],[681291, 1124555, 1622493, 2207416, 2873176, 3600250, 4385249, 5254695, 6266300, 7513888, 9141265, 11358395, 14429544, 18548411, 23497459, 28335238, 31915931, 33934028, 34335015]⟩
theorem band1_11_ok : band1_11.check layer1 = true := by decide +kernel
def test1_17 : RawTrial := ⟨99,⟨5554443771552497,249999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨5566621298385243,12499999999999999999⟩,⟨946969696969697,31249999999999999⟩,⟨2456674569156393178426337886854,46,0⟩,⟨2313977589820987221035440790661,0,64⟩,⟨1639382443684010249849822047666,34,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2408406771163896904905835012386,0,1⟩⟩
def test1_18 : RawTrial := ⟨1305,⟨1685486385850413,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3128305563541943,99999999999999999999999999999999999999⟩,⟨598659,15624999⟩,⟨1553070119986806576398287022156,47,0⟩,⟨1499258012750065501986307029207,0,127⟩,⟨1989871105148862767032823084442,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1490411531704121156336432543473,0,1⟩⟩
def band1_12 : RawBand := ⟨47938205965429602425458524,-1593388441868421,0,34335014,39809114,[⟨test1_17,445440564663969400448,99,327246597746,13216530756809912,-17770016941598853,9674575101517142,6413802631270377937592⟩,⟨test1_18,5943381383706571230451,1305,16459635177,13311786451199824,-35679179334514065,8627353792131253,85100298435773549391251⟩],[34546594, 34816938, 35162719, 35605552, 36173580, 36903636, 37844221, 39059637, 40635789, 42688366, 45374411, 48908628, 53586127, 59813534, 68150414, 79362906, 94492319, 114944847, 142614535, 180055757, 230720828, 299280404, 392054686, 517596119, 687477805, 917360374, 1073741824],[649683, 1083724, 1578310, 2158886, 2808560, 3499625, 4226559, 5014931, 5918368, 7023116, 8465862, 10465085, 13354961, 17556728, 23287039, 29841447, 35391073, 38682593, 39809114]⟩
theorem band1_12_ok : band1_12.check layer1 = true := by decide +kernel
def test1_19 : RawTrial := ⟨85,⟨129385866678517,4999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨38637306527089077,99999999999999999999⟩,⟨1764705882352941,49999999999999999⟩,⟨1430651660861664073884612829781,47,0⟩,⟨2007633011173739180094209495980,0,64⟩,⟨1909398375572753069870072838330,34,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2425751248545603461005527192556,0,1⟩⟩
def test1_20 : RawTrial := ⟨1156,⟨19027333335076027,9999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨194681378649789,6249999999999999999999999999999999999⟩,⟨8650519,199999999⟩,⟨1753249578077595879715426145745,47,0⟩,⟨1492834307622838785536145758153,0,127⟩,⟨2246351031179374975486767050244,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1564066983634876578866515828844,0,1⟩⟩
def band1_13 : RawBand := ⟨50053177965517500779496184,-1634189161435333,0,39809113,46159596,[⟨test1_19,384218476563535917674,85,377137743568,13278445592574604,-17827685343155807,9736489937279250,5500228980612133436058⟩,⟨test1_20,5281036189515664933530,1156,19405868616,13361018792674403,-35680922969607140,8676586132441293,75414416371160132567854⟩],[40038489, 40330097, 40701169, 41173910, 41777051, 42547944, 43535421, 44803733, 46438024, 48551992, 51298649, 54885414, 59595146, 65814982, 74074987, 85098492, 99866268, 119698698, 146365155, 182235645, 230491229, 295408743, 382741334, 500228605, 658282529, 870910185, 1073741824],[678347, 1126486, 1643382, 2266049, 2981254, 3749483, 4547749, 5389465, 6319364, 7411280, 8779371, 10603811, 13169253, 16892783, 22232248, 29213791, 36610738, 42292143, 45391789, 46159596]⟩
theorem band1_13_ok : band1_13.check layer1 = true := by decide +kernel
def test1_21 : RawTrial := ⟨73,⟨1506547762695061,49999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3358717014530919,9999999999999999999⟩,⟨4109589,99999999⟩,⟨1665827259687500639839953745866,47,0⟩,⟨1745222884218270415813043483946,0,64⟩,⟨2223272081134227008912831650285,34,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2440818012653564050190508550177,0,1⟩⟩
def test1_22 : RawTrial := ⟨1015,⟨2167053924664817,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨6300032517851921,199999999999999999999999999999999999999⟩,⟨12315271,249999999⟩,⟨1996804463145968678843789683864,47,0⟩,⟨1509662985459959696912679282478,0,127⟩,⟨1279202853141327430217416184854,31,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1640800911463380688273594250558,0,1⟩⟩
def band1_14 : RawBand := ⟨52782652107400005900926986,-1671168660989629,0,46159595,53496226,[⟨test1_21,331495320126777114265,73,434188487447,13340248029438828,-17884567010352418,9798292378202084,4716848509053617699961⟩,⟨test1_22,4652538708648498573213,1015,22961632035,13413840860561173,-35676370822940014,8729408196728505,66243038797929569179397⟩],[46406439, 46718832, 47114519, 47616241, 48253250, 49063341, 50095597, 51414142, 53103309, 55274816, 58077776, 61712672, 66450787, 72660901, 80845274, 91686883, 106109839, 125355838, 151083087, 185500293, 231552616, 293175577, 375633937, 485972380, 633617470, 831182997, 1073741824],[715338, 1181294, 1723667, 2393935, 3188690, 4060122, 4964652, 5900732, 6906307, 8049817, 9435361, 11223522, 13667593, 17156896, 22210119, 29220983, 37684059, 45561013, 50783042, 53329229, 53496226]⟩
theorem band1_14_ok : band1_14.check layer1 = true := by decide +kernel
def test1_23 : RawTrial := ⟨65,⟨33839380515919823,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨30223004581810453,99999999999999999999⟩,⟨23076923,499999999⟩,⟨1870852165659848531229636098253,47,0⟩,⟨1570417483753860416852212360324,0,64⟩,⟨2496905568033972833086713819008,34,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2450966934742288579547321345872,0,1⟩⟩
def test1_24 : RawTrial := ⟨972,⟨90516861462337,39999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨31743270097229657,999999999999999999999999999999999999999⟩,⟨5144033,99999999⟩,⟨2085140483910209263957499591129,47,0⟩,⟨1521314049330815292964476804644,0,127⟩,⟨1335793102791218652602265924901,31,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1665722986696603084940085531554,0,1⟩⟩
def band1_15 : RawBand := ⟨53321581436716592478245089,-1747151157314883,0,53496225,62297357,[⟨test1_23,296200224017560351003,65,498188011801,13387382915784656,-17927425278774815,9845427261839218,4194412081303247120411⟩,⟨test1_24,4460488504175678120073,972,24664954229,13431419401513225,-35673248848070638,8746986733611792,63444915153981271655165⟩],[53756127, 54082878, 54493973, 55011655, 55664290, 56488193, 57530060, 58850247, 60527217, 62663620, 65394654, 68899574, 73417517, 79269075, 86885284, 96845731, 109927418, 127166214, 149934377, 180041630, 219872311, 272572932, 342303131, 434565907, 556642426, 718166685, 931885805, 1073741824],[722642, 1192871, 1743976, 2432741, 3257996, 4164677, 5096317, 6042260, 7035044, 8136506, 9439074, 11083760, 13296196, 16444101, 21099139, 27980660, 37394428, 47914910, 56318346, 60908252, 62297357]⟩
theorem band1_15_ok : band1_15.check layer1 = true := by decide +kernel
def test1_25 : RawTrial := ⟨64,⟨3436812083648107,99999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨298026787844819,999999999999999999⟩,⟨3,63⟩,⟨1900084237081897788136425122743,47,0⟩,⟨1548576935796070310812791063242,0,64⟩,⟨1267959858766675359902632153175,35,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2452241487354818519789233163307,0,1⟩⟩
def test1_26 : RawTrial := ⟨1240,⟨17738384947861197,9999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3117557173928893,99999999999999999999999999999999999999⟩,⟨2016129,49999999⟩,⟨1634481038004774189097686462417,47,0⟩,⟨1494106786655233691726937771784,0,127⟩,⟨2094178864631070017462501665504,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1521672162265444053120777748289,0,1⟩⟩
def band1_16 : RawBand := ⟨45079032740667142350342334,-1975560223458640,0,62297356,73198436,[⟨test1_25,291779254364164459280,64,568494113807,13393678896789517,-17933112503083491,9851723241490286,4129096379698064580916⟩,⟨test1_26,5654647512623674747801,1240,19848587456,13332533879503144,-35680576975796677,8648101224320965,80875608597737698538589⟩],[62522608, 62801478, 63146882, 63574927, 64105736, 64764509, 65582889, 66600734, 67868427, 69449910, 71426679, 73903076, 77013288, 80930604, 85879569, 92151781, 100126120, 110294185, 123291804, 139937858, 161282788, 188670950, 223822628, 268941835, 326855680, 401192475, 496609371, 619084170, 776289834, 978075188, 1073741824],[610934, 1026185, 1517651, 2116209, 2790451, 3475428, 4131077, 4758861, 5382973, 6037552, 6766225, 7629619, 8721135, 10197353, 12337977, 15662619, 21126079, 30230107, 44009810, 59371240, 69387097, 73117964, 73198436]⟩
theorem band1_16_ok : band1_16.check layer1 = true := by decide +kernel
def test1_27 : RawTrial := ⟨46,⟨956330318928169,19999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨444975458519791,1999999999999999999⟩,⟨3260869565217391,49999999999999999⟩,⟨1321797730143928772727116286445,48,0⟩,⟨2312136895619695269767693400132,0,65⟩,⟨1764118064356590181819180573419,35,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2475412251486709864819890762386,0,1⟩⟩
def test1_28 : RawTrial := ⟨812,⟨5417634811662041,9999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨838784906833569,249999999999999999999999999999999999999⟩,⟨12315271,199999999⟩,⟨2496005578932460848554737104830,47,0⟩,⟨1286375609543933586087763338230,0,130⟩,⟨1279202854912214507116046924766,29,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2340478830251690844954021504129,0,1⟩⟩
def band1_17 : RawBand := ⟨50832229186563136478882290,-1989938893382441,0,73198435,86576830,[⟨test1_27,211800453003539309651,46,686089176131,13527784284112440,-18051815072369970,9985828628809886,2952933174773124098815⟩,⟨test1_28,3744056446522999987622,812,36521289512,13504455563572100,-36585792424381791,8166458243869360,52547740289728228898458⟩],[73505239, 73883201, 74349099, 74923804, 75633346, 76510283, 77595486, 78940463, 80610432, 82688389, 85280544, 88523611, 92594614, 97724058, 104213537, 112459025, 122981181, 136463957, 153802668, 176163037, 205054293, 242422842, 290776895, 353353478, 434337512, 539143871, 674780155, 850315320, 1073741824],[688905, 1118115, 1629268, 2311262, 3215801, 4303679, 5443042, 6526549, 7535755, 8502606, 9473586, 10500975, 11646977, 12994052, 14661990, 16836179, 19814182, 24075495, 30349585, 39528004, 51969284, 65930702, 77402533, 83986481, 86576830]⟩
theorem band1_17_ok : band1_17.check layer1 = true := by decide +kernel
def test1_29 : RawTrial := ⟨34,⟨6469293333925849,99999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨8311299577915047,999999999999999999⟩,⟨29411764705882353,999999999999999999⟩,⟨2384419434769440366351803729451,46,0⟩,⟨1349573192514551302546544740215,0,59⟩,⟨2386747969410600736181580918874,35,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2491104232037603554788787795954,0,1⟩⟩
def test1_30 : RawTrial := ⟨337,⟨13053766964598153,9999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨1497825967398183,249999999999999999999999999⟩,⟨185459940652819,3124999999999999⟩,⟨2405645720538901370480514029102,47,0⟩,⟨2089193754465310620566165174425,0,90⟩,⟨1541116790900825227911748604235,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2450781655634661781205753653053,0,1⟩⟩
def test1_31 : RawTrial := ⟨1400,⟨196389261922749,124999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3154701874063441,99999999999999999999999999999999999999⟩,⟨17857143,499999999⟩,⟨1447683239834340331269796135492,47,0⟩,⟨1511908592833293402227657288032,0,127⟩,⟨1854844137379587085820264843321,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1446965990603590523446241319770,0,1⟩⟩
def band1_18 : RawBand := ⟨45610849534050259597609473,-2041559643402394,0,86576829,105397723,[⟨test1_29,152798393308417141539,34,842105339261,13204407989318435,-16581593468425447,10108579616991416,2163057206766722623359⟩,⟨test1_30,1549128128922987266002,337,46554168056,13489481948697506,-25129863796835427,8523574310389506,21769983669706841596050⟩,⟨test1_31,6364848270448155909339,1400,13054687666,13283251362598341,-35675767228340621,8598818697699720,91273031026731950386975⟩],[86893361, 87276277, 87739731, 88300998, 88981207, 89806268, 90808042, 92025843, 93508364, 95316169, 97524949, 100229779, 103550736, 107640314, 112693236, 118959402, 126760862, 136513840, 148756838, 164185787, 183697094, 208439630, 239877849, 279870741, 330774509, 395578371, 478081558, 583118700, 716844497, 887094644, 1073741824],[618142, 1022277, 1484845, 2045568, 2708336, 3453611, 4259625, 5115495, 6019391, 6972678, 7976870, 9033781, 10147512, 11327067, 12589014, 13960325, 15482091, 17215247, 19249888, 21720413, 24829261, 28880984, 34320038, 41734094, 51703154, 64277316, 78117573, 90440232, 98978192, 103711704, 105397723]⟩
theorem band1_18_ok : band1_18.check layer1 = true := by decide +kernel
def test1_32 : RawTrial := ⟨27,⟨8146517531610329,99999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨1351075607836997,199999999999999999⟩,⟨7407407407407407,199999999999999999⟩,⟨1501301125595573478425119670707,47,0⟩,⟨2193851159260609429796542141326,0,60⟩,⟨1502767239994484757130274121858,36,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2500350103312049271477217008189,0,1⟩⟩
def test1_33 : RawTrial := ⟨268,⟨1641462487712529,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨547701208902469,99999999999999999999999999⟩,⟨3731343283582089,49999999999999999⟩,⟨1512504865338823886108623311141,48,0⟩,⟨1909857970582154803932817419692,0,90⟩,⟨1937896859895960069955838317529,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2467675380975292552401579204340,0,1⟩⟩
def test1_34 : RawTrial := ⟨1297,⟨3391765202058271,1999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3126629140310897,99999999999999999999999999999999999999⟩,⟨38550501,999999999⟩,⟨1562649584676478672286955623055,47,0⟩,⟨1498454577500261979591936708413,0,127⟩,⟨2002144789676037715120316766278,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1494189505579954484847293711979,0,1⟩⟩
def band1_19 : RawBand := ⟨46276053011399102002844104,-2119024722622935,0,105397722,132213387,[⟨test1_32,122196610031543697134,27,1042440720442,13298019625142451,-16665765061944164,10202191252814139,1706080757717846758726⟩,⟨test1_33,1240092056841267557391,268,60621783525,13582513816899077,-25166309441933504,8616606178527383,17308609172739719149955⟩,⟨test1_34,5907861394825098566095,1297,15197044642,13314283508768632,-35679397007846933,8629850848748350,84580392494668640842639⟩],[105740093, 106152167, 106648356, 107246149, 107966809, 108836246, 109886115, 111155209, 112691229, 114553062, 116813721, 119564169, 122918320, 127019612, 132049672, 138239744, 145885732, 155367874, 167176200, 181942938, 200482937, 223842978, 253361010, 290737503, 338123997, 398237731, 474513304, 571300575, 694116182, 849959791, 1047713408, 1073741824],[627157, 1035053, 1504016, 2077112, 2758519, 3523882, 4345882, 5212906, 6127381, 7097173, 8129646, 9229287, 10397878, 11636375, 12947739, 14340017, 15829324, 17442888, 19222844, 21231876, 23562270, 26350587, 29800936, 34219827, 40061069, 47958370, 58659649, 72653988, 89283440, 105924390, 119099405, 127284491, 131492447, 132213387]⟩
theorem band1_19_ok : band1_19.check layer1 = true := by decide +kernel
def test1_35 : RawTrial := ⟨21,⟨65463087307583,624⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨10856903566952309,1999999999999999999⟩,⟨744047619047619,15624999999999999⟩,⟨1930244304337165883460097980446,47,0⟩,⟨1762923580159296826612732049292,0,60⟩,⟨1932129308559067020222515322342,36,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2508329936538090488963238547717,0,1⟩⟩
def test1_36 : RawTrial := ⟨197,⟨22330555670403943,9999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨511245529413903,99999999999999999999999999⟩,⟨10152284263959391,99999999999999999⟩,⟨2057620832034542471783485426299,48,0⟩,⟨1782735428377533640535526689878,0,90⟩,⟨1318163346112424318880922996122,31,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2485303644037889945087667606112,0,1⟩⟩
def test1_37 : RawTrial := ⟨1113,⟨1976244145134581,4999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨77989131710609,24999999999999999999999999999999999999⟩,⟨4492363,99999999⟩,⟨1820985199690655059883928570385,47,0⟩,⟨2392110683554367791737943216373,0,131⟩,⟨1866509827312550473954659920180,28,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2275578526580097497336909017610,0,1⟩⟩
def band1_20 : RawBand := ⟨45266729108228653820874053,-2295015861981243,0,132213386,173193547,[⟨test1_35,95768832273771716670,21,1331010202876,13400074029793242,-16754569210295145,10304245657463823,1314170312471679889774⟩,⟨test1_36,919679770212204213205,197,80240431796,13707499225560356,-25194280382248379,8741591587123122,12715416328479672966213⟩,⟨test1_37,5089557525380938458779,1113,21540307989,13376412044362822,-36615355125483004,8038414725506451,72003921435439005344315⟩],[132598284, 133057642, 133606078, 134261169, 135044083, 135980364, 137100908, 138443180, 140052748, 141985220, 144308718, 147107040, 150483748, 154567457, 159518731, 165539081, 172882724, 181871924, 192916880, 206541280, 223414630, 244392395, 270564738, 303314613, 344386696, 395970943, 460808331, 542329480, 644836131, 773732127, 935811283, 1073741824],[613478, 995806, 1434595, 1985541, 2669931, 3466084, 4325590, 5212076, 6116643, 7048358, 8023051, 9057511, 10167108, 11364913, 12661642, 14066385, 15588236, 17238857, 19035910, 21007341, 23196806, 25671071, 28531007, 31928855, 36095841, 41385391, 48335154, 57734226, 70618005, 87949523, 109576363, 132684424, 152202578, 164823157, 171342446, 173193547]⟩
theorem band1_20_ok : band1_20.check layer1 = true := by decide +kernel
def test1_38 : RawTrial := ⟨13,⟨2114961282244989,12499⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨36872925691928513,9999999999999999999⟩,⟨76923077,999999999⟩,⟨1559043478139062174538111106362,48,0⟩,⟨2394942527430404109543180499667,0,61⟩,⟨1560565979984339578648637217922,37,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2519049285083998206372251671213,0,1⟩⟩
def test1_39 : RawTrial := ⟨145,⟨3033875494530743,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨10272486520075287,1999999999999999999999999999⟩,⟨68965517,499999999⟩,⟨1397763112041638957866506934632,49,0⟩,⟨1791030395694922499562599864941,0,90⟩,⟨1790883994161739605924252111146,31,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2498375105086518181016958087661,0,1⟩⟩
def test1_40 : RawTrial := ⟨1338,⟨4109790234556781,2499999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3136168159063371,99999999999999999999999999999999999999⟩,⟨4671151,124999999⟩,⟨1514765718891408031565013392815,47,0⟩,⟨1503026205817230904870076526999,0,127⟩,⟨1940793566710183633416542081083,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1475027248545835024219749223541,0,1⟩⟩
def band1_21 : RawBand := ⟨42476576967214794812529990,-2368677589939906,0,173193546,249107212,[⟨test1_38,60145096098065634284,13,1927403342276,13594820290998835,-16911626308800551,10498991918261856,791209347190801030716⟩,⟨test1_39,682921431289365443150,145,152542374559,13831951338611383,-25192395285283192,8866043701547436,9349242508746568838670⟩,⟨test1_40,6089854225822671573679,1338,16803064441,13301645388779184,-35678159978481691,8617212724648795,87244748833814616403883⟩],[173587138, 174052082, 174601496, 175250982, 176019122, 176928086, 178004377, 179279749, 180792348, 182588137, 184722686, 187263440, 190292610, 193910893, 198242282, 203440340, 209696434, 217250597, 226405919, 237547662, 251168619, 267902630, 288568461, 314226376, 346249454, 386410902, 436987719, 500881559, 581762330, 684250502, 814164201, 978853389, 1073741824],[575664, 951621, 1382576, 1900224, 2492676, 3120194, 3749526, 4372613, 5000372, 5652929, 6355373, 7137387, 8034368, 9088571, 10348903, 11867477, 13690634, 15843586, 18313005, 21039167, 23929116, 26887378, 29844862, 32770643, 35668194, 38566089, 41510459, 44561547, 47794237, 51302065, 55204669, 59659235, 64876989, 71145750, 78858032, 88538285, 100846631, 116500376, 136000792, 159054892, 183868892, 207155423, 225676898, 238188953, 245597395, 249107212]⟩
theorem band1_21_ok : band1_21.check layer1 = true := by decide +kernel
def test1_41 : RawTrial := ⟨11,⟨624874924299656,3124⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨1632965143778483,499999999999999999⟩,⟨90909091,999999999⟩,⟨1842505928709800751726858580246,48,0⟩,⟨2121262468468934340494340737047,0,61⟩,⟨1844305249070724813040628629095,37,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2521743452886755618663999829836,0,1⟩⟩
def test1_42 : RawTrial := ⟨73,⟨6026191050780243,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨1481739943892537,199999999999999999999999999⟩,⟨136986301369863,499999999999999⟩,⟨1388189396954811030595800120221,50,0⟩,⟨1291722930392987664549188388393,0,89⟩,⟨1778617665143499636125842401560,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2516702711352880741465541827269,0,1⟩⟩
def test1_43 : RawTrial := ⟨949,⟨46355315775232637,99999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨31907263309505793,9999999999999999999999999999999999999999⟩,⟨52687039,999999999⟩,⟨2135675995784942825761228112267,47,0⟩,⟨2446677625828355671191978187940,0,131⟩,⟨2189067899920337775015353018775,28,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2310486350061929855845947902766,0,1⟩⟩
def band1_22 : RawBand := ⟨42943397126893745342101905,-2689279420603463,350736727930131,249107211,1073741824,[⟨test1_41,51145532956974908854,11,1352700769835,13662658040193745,-16960903540637000,10566829667456397,660370626837835927118⟩,⟨test1_42,350638876852775462497,73,336739214287,14110635360375453,-25043633837880368,9144727721823755,4683845245821294601281⟩,⟨test1_43,4357684038512342038838,949,31104951267,13441143856703423,-36606195963645703,8103146539149440,61404602034506740541414⟩],[249977820, 250985236, 252151441, 253502110, 255067280, 256882166, 258988140, 261433934, 264277111, 267585880, 271441352, 275940363, 281199025, 287357232, 294584423, 303086999, 313117950, 324989459, 339089525, 355904101, 376046856, 400299630, 429668161, 465460095, 509396494, 563775454, 631720109, 717568908, 827515087, 970698558, 1073741824],[581991, 939899, 1362664, 1925514, 2677926, 3600963, 4593365, 5558720, 6471660, 7354436, 8245155, 9187816, 10233989, 11449317, 12923564, 14784918, 17218835, 20487214, 24929953, 30904359, 38607772, 47838853, 57980980, 68363036, 78606775, 88644663, 98578958, 108572789, 118799410, 129422774, 140589185, 152420794, 165007728, 178398750, 192592275, 207530909, 223102976, 239153277, 255502575, 271972064, 288407189, 304695715, 320777595, 336647274, 352351161, 367983632, 383684532, 399640530, 416092402, 433350800, 451824653, 472069792, 494872460, 521397145, 553461200, 594077934, 648617667, 727542829, 853698799, 1073741824]⟩
theorem band1_22_ok : band1_22.check layer1 = true := by decide +kernel
end Lvm6.Balanced.Adaptive.DensePrefix
namespace Lvm6.Balanced.Adaptive.DensePruning
open DensePrefix
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def rows1 : List RawBand := [band1_0,band1_1,band1_2,band1_3,band1_4,band1_5,band1_6,band1_7,band1_8,band1_9,band1_10,band1_11,band1_12,band1_13,band1_14,band1_15,band1_16,band1_17,band1_18,band1_19,band1_20,band1_21,band1_22]
noncomputable def cover1 : LayerCover 1 := by
  refine layerCover 1 rows1 (by decide +kernel) ?_
  change rows1.all (fun b => b.check layer1) = true
  simp only [rows1,List.all_cons,List.all_nil,band1_0_ok,band1_1_ok,band1_2_ok,band1_3_ok,band1_4_ok,band1_5_ok,band1_6_ok,band1_7_ok,band1_8_ok,band1_9_ok,band1_10_ok,band1_11_ok,band1_12_ok,band1_13_ok,band1_14_ok,band1_15_ok,band1_16_ok,band1_17_ok,band1_18_ok,band1_19_ok,band1_20_ok,band1_21_ok,band1_22_ok,Bool.true_and]
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePrefix
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def layer2 : Layer := ⟨4194304,259,2080,4194304,110⟩
def test2_0 : RawTrial := ⟨5514,⟨16013882428952627,9999999⟩,⟨3510104533423417,499999999999999999999999999999999⟩,⟨3080130950954827,999999999999999⟩,⟨45339,999999999⟩,⟨1861493995393510173151434776092,42,0⟩,⟨1975143028963189831592728146909,0,56⟩,⟨1890585542258117328659344824545,30,0⟩,⟨1282505880700237248235855317384,0,57⟩,⟨1666689100564554769522827159167,0,1⟩⟩
def band2_0 : RawBand := ⟨9555007707358848450295648,-53717623304472,0,0,439734,[⟨test2_0,1979215065178082179786,5514,5008881005,11977971673612425,-15582511012534192,8606569157736214,25684149061793633788558⟩],[108741, 176769, 276076, 477464, 1017926, 2801176, 9042409, 30926418, 107659639, 376713961, 1073741824],[129494, 213464, 304523, 400189, 439734]⟩
theorem band2_0_ok : band2_0.check layer2 = true := by decide +kernel
def test2_1 : RawTrial := ⟨4653,⟨1897712179523851,999999⟩,⟨3510104533423417,499999999999999999999999999999999⟩,⟨3249136782892133,1249999999999999⟩,⟨53729,999999999⟩,⟨2205964200324178038625762347750,42,0⟩,⟨1666814812503444231294530751969,0,56⟩,⟨2240423098859825869681837133029,30,0⟩,⟨1282505880700237248235855317384,0,57⟩,⟨1760910317654556902308232788740,0,1⟩⟩
def band2_1 : RawBand := ⟨7445072743153659284285019,-445689199688439,0,439733,814154,[⟨test2_1,1667811305046849219204,4653,7662314179,12046918523220939,-15651433905061383,8675513098131368,21688514161061646294708⟩],[469816, 518957, 602154, 749927, 1028146, 1583289, 2734287, 5147685, 10212036, 20839277, 43139913, 89936476, 188136292, 394202788, 826621123, 1073741824],[100899, 165583, 246771, 361928, 519664, 693674, 814154]⟩
theorem band2_1_ok : band2_1.check layer2 = true := by decide +kernel
def test2_2 : RawTrial := ⟨3509,⟨6291005109236591,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨9973441346928881,199999999999999999⟩,⟨284981,999999999⟩,⟨1462566499871076668094691554359,44,0⟩,⟨2046559548520829446003665345589,0,61⟩,⟨1485421585932211662881199857028,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2264467998001538147872127956975,0,1⟩⟩
def band2_2 : RawBand := ⟨7320233356882189103384408,-741597283038961,0,814153,1247126,[⟨test2_2,1286723876604414008078,3509,11882923939,12442979948806496,-16975462128546368,8227151957007918,15851578470165587366494⟩],[835358, 868389, 920390, 1003498, 1139062, 1365965, 1756782, 2447202, 3685241, 5914915, 9932118, 17169955, 30210441, 53705620, 96037128, 172306247, 309721112, 557302903, 1003373591, 1073741824],[99207, 155462, 221955, 317362, 467411, 697249, 979335, 1197564, 1247126]⟩
theorem band2_2_ok : band2_2.check layer2 = true := by decide +kernel
def test2_3 : RawTrial := ⟨1977,⟨223319544039567,199999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2811367693851349,99999999999999999⟩,⟨5058168942842691,9999999999999999999⟩,⟨1297965205836532722006075598696,45,0⟩,⟨2307581184112012197985674037203,0,62⟩,⟨1318245913358320189707506961916,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2375279875386056840096038289244,0,1⟩⟩
def test2_4 : RawTrial := ⟨15496,⟨1424570013442901,4999999⟩,⟨42121254401081,9999999999999999999999999999999⟩,⟨30081877718456717,99999999999999999999999999⟩,⟨40333,31249999⟩,⟨1379967895855048503929187174616,48,0⟩,⟨1988407598122532015584243955692,0,90⟩,⟨1345468341519149602271594660263,28,0⟩,⟨1539007056840284551732862647771,0,58⟩,⟨1433658552032033336457425174950,0,1⟩⟩
def band2_3 : RawBand := ⟨5170790572925395728447565,-1176756902564852,0,1247125,1773279,[⟨test2_3,729005855045726130279,1977,17216737145,12675970716499843,-17208191054989688,8460142045854934,8935813926936552825415⟩,⟨test2_4,6809510668860819603871,15496,1029291010,13545273247802795,-25149942187939669,7905492485756475,73233897281605652772027⟩],[1266983, 1294520, 1332884, 1386662, 1462661, 1571192, 1728233, 1959111, 2304737, 2831877, 3649132, 4930325, 6948843, 10132755, 15155441, 23078849, 35578216, 55296268, 86401970, 135471964, 212881061, 334995776, 527634679, 831527187, 1073741824],[70077, 114755, 162753, 217838, 282702, 361316, 460504, 590850, 765523, 992623, 1257075, 1508200, 1690828, 1773279]⟩
theorem band2_3_ok : band2_3.check layer2 = true := by decide +kernel
def test2_5 : RawTrial := ⟨1407,⟨3922376852933759,2499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨10010056470940403,499999999999999999⟩,⟨7107320540156361,9999999999999999999⟩,⟨1823793327603997971013945731147,45,0⟩,⟨1643258405135683770957996119850,0,62⟩,⟨1852290099528401933150577384432,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2419328366191300507152241875872,0,1⟩⟩
def test2_6 : RawTrial := ⟨13074,⟨270156180857411,799999⟩,⟨42121254401081,9999999999999999999999999999999⟩,⟨2544050621339359,9999999999999999999999999⟩,⟨764877,499999999⟩,⟨1635611199696777351269191633648,48,0⟩,⟨1681613638890574745869799427575,0,90⟩,⟨1594720621748751179533570730696,28,0⟩,⟨1539007056840284551732862647771,0,58⟩,⟨1538127203848379632279983960169,0,1⟩⟩
def band2_4 : RawBand := ⟨5030447259530855325276666,-1346900961440521,0,1773278,2454058,[⟨test2_5,521926967312797868247,1407,23616469926,12814087825520108,-17346063702450540,8598259154770345,6362122665375453556111⟩,⟨test2_6,5667574709760686716800,13074,1490309355,13614289544910108,-25217993617782845,7974508814721533,61741240470101306010308⟩],[1793113, 1819748, 1855618, 1904110, 1969989, 2060056, 2184182, 2356950, 2600314, 2947881, 3451724, 4192828, 5296266, 6952309, 9446594, 13206856, 18876233, 27424031, 40311665, 59742530, 89038715, 133208980, 199805102, 300212999, 451599380, 679846728, 1023978424, 1073741824],[68175, 111063, 157697, 211527, 273440, 343840, 424528, 519980, 638088, 790689, 992863, 1257333, 1578862, 1914902, 2196541, 2381925, 2454058]⟩
theorem band2_4_ok : band2_4.check layer2 = true := by decide +kernel
def test2_7 : RawTrial := ⟨1097,⟨5030796929879489,2499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨15618359114369007,999999999999999999⟩,⟨911577,999999999⟩,⟨2339176966627558426477124164503,45,0⟩,⟨1281960794308249558324813768614,0,62⟩,⟨2375726681559232783120803997317,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2443977421053057518224598659744,0,1⟩⟩
def test2_8 : RawTrial := ⟨11515,⟨19170765895189923,49999999⟩,⟨42121254401081,9999999999999999999999999999999⟩,⟨280663336409489,1249999999999999999999999⟩,⟨347373,199999999⟩,⟨1857054040297553197580895050300,48,0⟩,⟨1484144349908430903675043785933,0,90⟩,⟨1810627651010074126929631520212,28,0⟩,⟨1539007056840284551732862647771,0,58⟩,⟨1613822337328041203133651302934,0,1⟩⟩
def band2_5 : RawBand := ⟨5159395080601544516911083,-1496938422681812,0,2454057,3283174,[⟨test2_7,409052882172746734350,1097,30813619802,12915153881096819,-17446890072221627,8699325222878590,4961899053027167615278⟩,⟨test2_8,4949823953857229577535,11515,1836206855,13665851806369697,-25268719590826701,8026071143467730,54356196738611780699943⟩],[2475401, 2503486, 2540515, 2589462, 2654380, 2740842, 2856608, 3012627, 3224574, 3515215, 3918043, 4482781, 5283459, 6429752, 8082292, 10473565, 13938382, 18960004, 26238095, 36786607, 52075108, 74233520, 106348847, 152895243, 220357331, 318133607, 459845796, 665236566, 962919980, 1073741824],[69922, 113369, 160993, 216815, 281674, 354882, 436423, 528791, 637832, 773488, 950997, 1191549, 1518190, 1938042, 2408686, 2830530, 3119648, 3276001, 3283174]⟩
theorem band2_5_ok : band2_5.check layer2 = true := by decide +kernel
def test2_9 : RawTrial := ⟨850,⟨3246343665928117,1249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨189236675159711,15624999999999999⟩,⟨1176471,999999999⟩,⟨1509457711803440789728113337072,46,0⟩,⟨1988175042449324834768581061714,0,63⟩,⟨1533042452575807047684816385975,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2463979623816174666250575242413,0,1⟩⟩
def test2_10 : RawTrial := ⟨10592,⟨10420665090781343,49999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨6894828931143917,99999999999999999999999999⟩,⟨1888217,999999999⟩,⟨2422655307447746317298130579493,46,0⟩,⟨1519157188563179874623494849450,0,90⟩,⟨1968407991601356281494182998305,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1862701846333369328091287039251,0,1⟩⟩
def band2_6 : RawBand := ⟨5055913226030922041716425,-1635847215386055,0,3283173,4275077,[⟨test2_9,318815223816154511131,850,39769197168,13018744927918557,-17550165313213186,8802916114937463,3845808126179955315455⟩,⟨test2_10,4369452318595731044404,10592,2285486106,13210868154424793,-25259250846569284,7778524987914770,48286342353071196994832⟩],[3307721, 3339445, 3380508, 3433765, 3503012, 3593335, 3711612, 3867245, 4073236, 4347785, 4716671, 5216778, 5901231, 6846666, 8163117, 10007048, 12598671, 16246298, 21382058, 28613411, 38795468, 53132244, 73319044, 101742930, 141764989, 198117777, 277464936, 389189163, 546501700, 768004547, 1073741824],[68520, 110777, 157589, 213370, 278761, 351467, 428640, 509500, 596033, 692656, 806309, 947402, 1131533, 1381403, 1726314, 2191526, 2765860, 3361348, 3842450, 4140838, 4275077]⟩
theorem band2_6_ok : band2_6.check layer2 = true := by decide +kernel
def test2_11 : RawTrial := ⟨601,⟨2295667317836023,624999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨857558487144539,99999999999999999⟩,⟨16638935108153079,9999999999999999999⟩,⟨2134839610598024365111550534732,46,0⟩,⟨1407774467593305592698904678339,0,63⟩,⟨2168196480103914186873809126536,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2484477939386362334930564263675,0,1⟩⟩
def test2_12 : RawTrial := ⟨7583,⟨29111350294489247,99999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨497291121065159,9999999999999999999999999⟩,⟨2637479,999999999⟩,⟨1691993689716800163646751444000,47,0⟩,⟨2191391226437405977952568396406,0,91⟩,⟨1374744653740100440770137891080,28,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2014542678791126939799999013677,0,1⟩⟩
def band2_7 : RawBand := ⟨5819594397948871289555058,-1650918279279923,0,4275076,5417951,[⟨test2_11,227370177594291057949,601,51589929878,13159509816559837,-17690347888931549,8943681145661806,2720087822029305746813⟩,⟨test2_12,3084791952102272847277,7583,3499464767,13346577101753106,-25391944929799672,7914233756155359,34540199364667422985957⟩],[4298086, 4327449, 4364963, 4412958, 4474473, 4553494, 4655289, 4786877, 4957706, 5180636, 5473379, 5860637, 6377272, 7072981, 8019080, 9318061, 11116528, 13622142, 17125912, 22033257, 28909398, 38544806, 52046776, 70966910, 97479447, 134631118, 186691269, 259642478, 361868054, 505115417, 705846074, 987127320, 1073741824],[78870, 125295, 176844, 240754, 320970, 416632, 521792, 629908, 738352, 848572, 964489, 1091664, 1237412, 1411488, 1627023, 1901185, 2254139, 2703153, 3247758, 3848564, 4422661, 4883136, 5194163, 5377386, 5417951]⟩
theorem band2_7_ok : band2_7.check layer2 = true := by decide +kernel
def test2_13 : RawTrial := ⟨613,⟨36011642623672423,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨8745979858197321,999999999999999999⟩,⟨1631321,999999999⟩,⟨2093047821728628102639211316850,46,0⟩,⟨1435746636879857977969445821075,0,63⟩,⟨2125752177079177594957874056813,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2483482249669375877771389991191,0,1⟩⟩
def test2_14 : RawTrial := ⟨10390,⟨10623261274451971,49999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1400385426519729,199999999999999999999999999999999999999⟩,⟨4812319,999999999⟩,⟨1543597765310029396768727118251,48,0⟩,⟨1357021155282552337942530842274,0,133⟩,⟨2006677328694295329355500332415,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1872174849708443188458205935958,0,1⟩⟩
def band2_8 : RawBand := ⟨4773849650859085041455238,-1972522288579862,0,5417950,6774023,[⟨test2_13,231792519014018902722,613,59978428186,13151481471736666,-17682358233905699,8935652893021592,2774357442141059801810⟩,⟨test2_14,4402307142118704374513,10390,2584537595,13590777099522624,-37408506836504441,7786344186250226,47482953914544746221157⟩],[5447504, 5484894, 5532239, 5592255, 5668437, 5765302, 5888717, 6046352, 6248298, 6507932, 6843114, 7277865, 7844686, 8587740, 9567113, 10864398, 12589824, 14891316, 17966290, 22077651, 27575884, 34929108, 44763195, 57915151, 75504375, 99027932, 130487976, 172562154, 228831513, 304085288, 404728529, 539327251, 719337511, 960080463, 1073741824],[64697, 105127, 151047, 207233, 274027, 347221, 421159, 492873, 562723, 632986, 706945, 788861, 884571, 1002716, 1156940, 1369765, 1678998, 2145890, 2854226, 3858788, 5034572, 6017275, 6568478, 6774023]⟩
theorem band2_8_ok : band2_8.check layer2 = true := by decide +kernel
def test2_15 : RawTrial := ⟨447,⟨493850937993539,99999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1597237600959817,249999999999999999⟩,⟨139821,62499999⟩,⟨1435165927401993892994044289423,47,0⟩,⟨2097629814893060160308291412887,0,64⟩,⟨1457590698491662911845077369057,32,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2497327192449400225198261883673,0,1⟩⟩
def test2_16 : RawTrial := ⟨4249,⟨2597686153013791,4999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨14220890905338009,499999999999999999999999999⟩,⟨2353494939985879,499999999999999999⟩,⟨1509812433477774259147204787519,48,0⟩,⟨2506663340003444000073597243818,0,92⟩,⟨2453445209123749529230861299422,28,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2214564295126155000691449617033,0,1⟩⟩
def test2_17 : RawTrial := ⟨12009,⟨18382160819644597,99999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨7963612073316207,999999999999999999999999999999999999999⟩,⟨520443,124999999⟩,⟨1335496922413077984801101751740,48,0⟩,⟨1543402245024918816331521071595,0,133⟩,⟨1736146012192917969727126788848,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1798852661188820121663088774462,0,1⟩⟩
def band2_9 : RawBand := ⟨4801835588172960912734902,-2066368007326327,0,6774022,8299254,[⟨test2_15,170427114285642000979,447,74552669027,13279724924801114,-17809877962926276,9063896338339934,2023413636653707120651⟩,⟨test2_16,1711263909782585722861,4249,2651761672,13581790299289812,-25618835947839998,8149447019209298,19345887382374523078989⟩,⟨test2_17,5131507102832879479467,12009,1706705898,13531971288553036,-37356245124935323,7727538331023080,54913317779439929562955⟩],[6812773, 6860903, 6920738, 6995209, 7088022, 7203888, 7348825, 7530564, 7759107, 8047482, 8412791, 8877648, 9472166, 10236675, 11225387, 12511246, 14192169, 16398906, 19304854, 23138623, 28200812, 34886968, 43718621, 55384323, 70793518, 91147484, 118032984, 153545971, 200454982, 262416972, 344262403, 452371818, 595173262, 783799316, 1032954977, 1073741824],[65077, 106151, 152840, 210075, 278983, 356962, 439642, 523754, 608137, 693219, 780379, 871655, 969760, 1078319, 1202343, 1349035, 1529117, 1758987, 2064036, 2482916, 3069875, 3883921, 4940417, 6120889, 7160821, 7853951, 8217448, 8299254]⟩
theorem band2_9_ok : band2_9.check layer2 = true := by decide +kernel
def test2_18 : RawTrial := ⟨361,⟨6114996379033573,999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨5167853944634783,999999999999999999⟩,⟨110803324099723,39999999999999999⟩,⟨1777061781121070191416049990505,47,0⟩,⟨1696717587096070912882745100067,0,64⟩,⟨1804828371746234781472796813702,32,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2504560751625454095915352739384,0,1⟩⟩
def test2_19 : RawTrial := ⟨3902,⟨5657390294287851,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨13113671376326923,499999999999999999999999999⟩,⟨5125576627370579,999999999999999999⟩,⟨1644078172692737742662429989715,48,0⟩,⟨2311497887910272112075762866990,0,92⟩,⟨1335813517674032542117213432399,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2237688347241641901605275504542,0,1⟩⟩
def test2_20 : RawTrial := ⟨13074,⟨4221190325897047,24999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨4298563336171789,499999999999999999999999999999999999999⟩,⟨14939,3906249⟩,⟨2453416158025862983950969040667,47,0⟩,⟨1666181687995417956120675220434,0,133⟩,⟨1594720626471117709626880773088,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1753673261924083265451254164104,0,1⟩⟩
def band2_10 : RawBand := ⟨4768518599759228466914305,-2167252938396610,0,8299253,10031178,[⟨test2_18,138434460455074079062,361,90077635029,13366496987581256,-17896013146123474,9150668316639076,1634148743709865961462⟩,⟨test2_19,1570942935708904117897,3902,3955763403,13616386266433935,-25651751688531973,8184042986289589,17766198969812474914205⟩,⟨test2_20,5618941851457978258413,13074,1436526461,13497466768284087,-37325161387863291,7693033839213389,59807430290904990615249⟩],[8342832, 8396324, 8462038, 8542845, 8642329, 8764982, 8916458, 9103911, 9336445, 9625721, 9986772, 10439117, 11008269, 11727784, 12642020, 13809793, 15309141, 17243377, 19748609, 23003021, 27238557, 32756230, 39946751, 49318181, 61532185, 77451003, 98198399, 125239003, 160481703, 206414401, 266279643, 344303521, 445994006, 578529775, 751266981, 976399731, 1073741824],[64625, 105509, 151627, 207639, 274921, 352055, 436213, 524853, 616346, 709848, 805126, 902513, 1002930, 1107947, 1219888, 1342039, 1479025, 1637447, 1826944, 2061912, 2364181, 2766792, 3317854, 4079273, 5105085, 6376551, 7717506, 8838106, 9565145, 9948882, 10031178]⟩
theorem band2_10_ok : band2_10.check layer2 = true := by decide +kernel
def test2_21 : RawTrial := ⟨304,⟨7261558200102367,999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2179269747744247,499999999999999999⟩,⟨1644736842105263,499999999999999999⟩,⟨2110260865081270491451951434828,47,0⟩,⟨1431002248762429012957974555142,0,64⟩,⟨2143233691393313294076656455780,32,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2509378222767126598144750356677,0,1⟩⟩
def test2_22 : RawTrial := ⟨3292,⟨52388216054809,78124⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨17449797578889,781249999999999999999999⟩,⟨3037667071688943,499999999999999999⟩,⟨1948722062529484549894694741722,48,0⟩,⟨1968518824206748682186624899602,0,92⟩,⟨1583336678166389371726499988310,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2279531225588649631580944361999,0,1⟩⟩
def band2_11 : RawBand := ⟨4717240456830256303159511,-2269292328460156,0,10031177,12042734,[⟨test2_21,117127293642819449268,304,106805558306,13436282378653720,-17965177322064637,9220453707701055,1376036991087610034128⟩,⟨test2_22,1325262212161326111202,3292,4857824692,13685417847461935,-25716974376531366,8253074567205377,14989765533362358839854⟩,⟨test2_20,5618941851457978258413,13074,1526389125,13497466768284087,-37325161387863291,7693033839213389,59807430290904990615249⟩],[10078477, 10136068, 10206238, 10291805, 10396252, 10523895, 10680107, 10871604, 11106822, 11396415, 11753918, 12196633, 12746812, 13433249, 14293397, 15376170, 16745604, 18485534, 20705451, 23547695, 27196256, 31887749, 37925627, 45699069, 55707999, 68595552, 85189671, 106556397, 134068373, 169493023, 215106099, 273837877, 349461406, 446834895, 572213815, 733652762, 941522901, 1073741824],[63930, 104447, 149989, 204846, 269988, 343871, 424080, 508867, 597408, 689383, 784645, 883151, 985062, 1090892, 1201663, 1319051, 1445572, 1584860, 1742128, 1924924, 2144389, 2417301, 2769312, 3239635, 3886209, 4785481, 6008474, 7542642, 9180521, 10559895, 11454142, 11921864, 12042734]⟩
theorem band2_11_ok : band2_11.check layer2 = true := by decide +kernel
def test2_23 : RawTrial := ⟨257,⟨1717909488584529,199999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨369122471875627,99999999999999999⟩,⟨9727626459143969,2499999999999999999⟩,⟨2496184058306250192433078296177,47,0⟩,⟨2423816913300989575362034599148,0,65⟩,⟨2535186934512433260700433074219,32,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2513364486493533068750794246435,0,1⟩⟩
def test2_24 : RawTrial := ⟨2778,⟨3973206790552771,4999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨19058439625554437,999999999999999999999999999⟩,⟨3599712023038157,499999999999999999⟩,⟨2309284747965105472834514565501,48,0⟩,⟨1679679994912062007654933760096,0,92⟩,⟨1876293860082831270539851091873,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2316023266526621294702622803470,0,1⟩⟩
def band2_12 : RawBand := ⟨4656918799406974127756296,-2369463607626277,0,12042733,14360134,[⟨test2_23,99480967798993935303,257,125895414345,13504484599872829,-18032659600153351,9288655928911518,1163126004424455487431⟩,⟨test2_24,1119104651379083468419,2778,5978847010,13754356061622477,-25781410783685790,8322012781271365,12650676154882620730759⟩,⟨test2_20,5618941851457978258413,13074,1615002946,13497466768284087,-37325161387863291,7693033839213389,59807430290904990615249⟩],[12094744, 12157606, 12233629, 12325633, 12437074, 12572194, 12736221, 12935623, 13178433, 13474679, 13836939, 14281080, 14827229, 15501059, 16335488, 17372912, 18668107, 20291960, 22336156, 24918966, 28192277, 32350129, 37639302, 44372908, 52948247, 63870175, 77781119, 95499133, 118066119, 146809118, 183418349, 230046600, 289435824, 365078376, 461422381, 584133303, 740427100, 939494555, 1073741824],[63113, 103257, 148303, 202152, 265248, 335668, 411084, 490284, 573210, 660352, 752265, 849341, 951788, 1059732, 1173404, 1293348, 1420642, 1557115, 1705610, 1870356, 2057550, 2276315, 2540275, 2870138, 3297805, 3872327, 4666346, 5775041, 7282906, 9159785, 11125153, 12730517, 13735540, 14245168, 14360134]⟩
theorem band2_12_ok : band2_12.check layer2 = true := by decide +kernel
def test2_25 : RawTrial := ⟨218,⟨40504838400571,3999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨31375120967211023,9999999999999999999⟩,⟨1146789,249999999⟩,⟨1471374559901056685469946446370,48,0⟩,⟨2060225389984227824718733185528,0,65⟩,⟨1494364775592166287806930429673,33,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2516681864580992275143843658606,0,1⟩⟩
def test2_26 : RawTrial := ⟨1977,⟨223319544039567,199999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨13957948459669059,999999999999999999999999999⟩,⟨5058168942842691,499999999999999999⟩,⟨1622456507295665902507594498371,49,0⟩,⟨2460315456915345848779853757002,0,93⟩,⟨1318245913358320189707506961916,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2375279875386056853455686282347,0,1⟩⟩
def test2_27 : RawTrial := ⟨11481,⟨19227538479497603,99999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨3824900474787173,499999999999999999999999999999999999999⟩,⟨4355021,999999999⟩,⟨1396915018201879288040784233808,48,0⟩,⟨1482583512465122823784217938492,0,133⟩,⟨1815989674718050194067158464905,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1822125771988100685934468019236,0,1⟩⟩
def band2_13 : RawBand := ⟨4712108750043843074539391,-2460309875127323,0,14360133,17007957,[⟨test2_25,84773642495322099059,218,146662270779,13571318084759424,-18098659444258810,9355489410542278,986387293940625339511⟩,⟨test2_26,798968644733898163635,1977,7702618944,13892485326353394,-25907889621279073,8460142045854934,9005776716624724858771⟩,⟨test2_27,4892142178069639490310,11481,2115484321,13550229896221185,-37372570880961174,7745796969415768,52488818107367498302822⟩],[14415861, 14482856, 14563437, 14660417, 14777218, 14918012, 15087898, 15293131, 15541411, 15842256, 16207484, 16651840, 17193814, 17856712, 18670056, 19671416, 20908783, 22443622, 24354731, 26743047, 29737505, 33502108, 38244465, 44226330, 51777036, 61310974, 73350257, 88553587, 107752570, 131997327, 162613962, 201277097, 250101470, 311757604, 389617873, 487940962, 612104799, 768900712, 966904889, 1073741824],[63860, 104326, 150397, 206607, 273311, 347061, 423355, 499640, 575670, 652474, 731559, 814569, 903185, 999115, 1104114, 1220026, 1348862, 1492934, 1655091, 1839103, 2050267, 2296350, 2589074, 2946482, 3396744, 3984093, 4776977, 5874851, 7397327, 9413882, 11779308, 14025739, 15653202, 16566521, 16995440, 17007957]⟩
theorem band2_13_ok : band2_13.check layer2 = true := by decide +kernel
def test2_28 : RawTrial := ⟨183,⟨6031458177134207,499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨264061224212121,99999999999999999⟩,⟨273224043715847,49999999999999999⟩,⟨1752784980832530884747629460146,48,0⟩,⟨1733939573334779036975090430860,0,65⟩,⟨1780172246305613120577310042139,33,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2519666463589180697816106033491,0,1⟩⟩
def band2_14 : RawBand := ⟨4707710908472626655829935,-2534078559421925,0,17007956,20008109,[⟨test2_28,71514184894626912822,183,172875445049,13642386146466150,-18168675938084472,9426557475491226,827712528642442589902⟩,⟨test2_26,798968644733898163635,1977,8920787617,13892485326353394,-25907889621279073,8460142045854934,9005776716624724858771⟩,⟨test2_17,5131507102832879479467,12009,1949589690,13531971288553036,-37356245124935323,7727538331023080,54913317779439929562955⟩],[17072942, 17150545, 17243260, 17354094, 17486679, 17645411, 17835627, 18063825, 18337944, 18667721, 19065148, 19545062, 20125905, 20830715, 21688411, 22735457, 24018013, 25594691, 27540044, 29948911, 32941737, 36670979, 41328769, 47156152, 54454536, 63600300, 75063690, 89433042, 107445294, 130024036, 158326974, 193805317, 238278183, 294025878, 363906814, 451504071, 561309118, 698952108, 871490559, 1073741824],[63801, 104392, 150352, 205836, 271009, 342918, 418105, 494908, 573550, 655267, 741649, 834309, 934713, 1044063, 1163219, 1292672, 1432618, 1583134, 1744459, 1917329, 2103340, 2305332, 2527858, 2777847, 3065634, 3406650, 3824180, 4353799, 5050092, 5995206, 7303879, 9104736, 11452585, 14149617, 16664234, 18474358, 19500011, 19992095, 20008109]⟩
theorem band2_14_ok : band2_14.check layer2 = true := by decide +kernel
def test2_29 : RawTrial := ⟨169,⟨653110560009207,49999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2441860671366729,999999999999999999⟩,⟨147929,24999999⟩,⟨1897986179424492338389047225471,48,0⟩,⟨1603430743489771086290307048371,0,65⟩,⟨1927642136519888465543485821204,33,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2520862286261126916606509642413,0,1⟩⟩
def test2_30 : RawTrial := ⟨2195,⟨2514252497529749,2499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2298390200121143,999999999999999999999999999999999999999⟩,⟨22779043,999999999⟩,⟨1826649473502331618096124554602,50,0⟩,⟨1781774683222640262128989501758,0,135⟩,⟨2374644347122339666629418263092,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2358854360909211418302853583015,0,1⟩⟩
def test2_31 : RawTrial := ⟨14532,⟨1898838505394233,12499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨591566842446159,62499999999999999999999999999999999999⟩,⟨3440683,999999999⟩,⟨2207264559951328195392871639393,47,0⟩,⟨1834394913881840373142091409607,0,133⟩,⟨1434721819725695835034661148353,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1695379808875099286408901008144,0,1⟩⟩
def band2_15 : RawBand := ⟨4395607997106201230728561,-2684765532066454,0,20008108,23378692,[⟨test2_29,66191589478727852135,169,197056118504,13674705232688833,-18200452093281498,9458876545468032,764223139735555435527⟩,⟨test2_30,909803415231377686992,2195,9106217301,14222098155959204,-37860873237719569,8417665200774080,10021586521199444064088⟩,⟨test2_31,6296379021187603287696,14532,1517978065,13454532711555920,-37286104333108545,7650099710145870,66515939086538733379452⟩],[20077129, 20159475, 20257759, 20375120, 20515338, 20682973, 20883539, 21123719, 21411637, 21757197, 22172517, 22672478, 23275426, 24004070, 24886632, 25958317, 27263188, 28856537, 30807856, 33204505, 36156183, 39800290, 44308323, 49893529, 56820250, 65415632, 76084531, 89328464, 105769380, 126179107, 151515723, 182968576, 222014120, 270485225, 330657212, 405354665, 498084018, 613198156, 756100747, 933499900, 1073741824],[59571, 98216, 141229, 191101, 246940, 306488, 368238, 432204, 499505, 571815, 651022, 739002, 837393, 947329, 1069186, 1202453, 1345857, 1497772, 1656781, 1822206, 1994469, 2175303, 2367924, 2577324, 2810831, 3079146, 3398171, 3792180, 4299281, 4980668, 5935223, 7317646, 9340713, 12189610, 15729841, 19190066, 21630088, 22889610, 23378692]⟩
theorem band2_15_ok : band2_15.check layer2 = true := by decide +kernel
def test2_32 : RawTrial := ⟨141,⟨3914031370267943,249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨5110954336252627,2499999999999999999⟩,⟨14184397163120567,1999999999999999999⟩,⟨2274891145335837851017676573137,48,0⟩,⟨1342428977609599268120402687605,0,65⟩,⟨2310436319629284456301681286804,33,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2523257340033496945315814703258,0,1⟩⟩
def test2_33 : RawTrial := ⟨1948,⟨1416525726919353,1249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1093695551299933,499999999999999999999999999999999999999⟩,⟨25667351,999999999⟩,⟨2058262640372975500334723486087,50,0⟩,⟨1695725159597997247571257202243,0,135⟩,⟨1337870724165894129281172999312,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2377482176140792680377086772864,0,1⟩⟩
def test2_34 : RawTrial := ⟨13348,⟨1653816071944201,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2190026713667961,249999999999999999999999999999999999999⟩,⟨93647,24999999⟩,⟨2403054326664351601283306255348,47,0⟩,⟨1697768357082787051367434128858,0,133⟩,⟨1561985126840818687333425625158,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1742414328584953433722029709659,0,1⟩⟩
def band2_16 : RawBand := ⟨4613370269208141586535520,-2726669946021879,0,23378691,27132800,[⟨test2_32,55508536258722827494,141,229649669019,13748262532770449,-18272598711676201,9532433861787799,637205348254844040854⟩,⟨test2_33,808474271964467189357,1948,10851212969,14270575823563561,-37880974083916859,8466142865384841,8894889557779686263225⟩,⟨test2_34,5745354472485696835850,13348,1672247359,13489044275342115,-37317535131800155,7684611266534723,61067403753420921809782⟩],[23462217, 23561453, 23679402, 23819661, 23986543, 24185235, 24421984, 24704334, 25041424, 25444355, 25926664, 26504913, 27199451, 28035377, 29043774, 30263285, 31742114, 33540558, 35734172, 38417686, 41709771, 45758757, 50749428, 56911103, 64527396, 73948319, 85605608, 100032211, 117886793, 139984104, 167332367, 201179361, 243069371, 294913648, 359077612, 438488773, 536770302, 658406339, 808946585, 995259509, 1073741824],[62522, 102814, 147959, 201155, 262001, 328271, 398271, 472045, 551085, 637689, 734496, 844091, 968538, 1108797, 1264212, 1432384, 1609676, 1792224, 1976974, 2162305, 2348150, 2535835, 2727874, 2927891, 3140738, 3372863, 3633006, 3933375, 4291600, 4733964, 5300771, 6055109, 7096193, 8575463, 10699553, 13663457, 17412416, 21314020, 24379463, 26173392, 27014209, 27132800]⟩
theorem band2_16_ok : band2_16.check layer2 = true := by decide +kernel
def test2_35 : RawTrial := ⟨124,⟨8901264890448063,499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨9015387842107121,4999999999999999999⟩,⟨2016129,249999999⟩,⟨1293385670807252909741825941378,49,0⟩,⟨2367956566895780622992855104572,0,66⟩,⟨1313594843004920635071174886989,34,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2524713701482760124167129313403,0,1⟩⟩
def test2_36 : RawTrial := ⟨1701,⟨202777198415557,156249⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1044732787978801,499999999999999999999999999999999999999⟩,⟨14697237,499999999⟩,⟨2357140309010258933507630795597,50,0⟩,⟨1619810624196987600314242057284,0,135⟩,⟨1532141193641126187452206919225,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2396406540012882949851088926375,0,1⟩⟩
def test2_37 : RawTrial := ⟨13152,⟨335692471537579,1999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨8643531299967497,999999999999999999999999999999999999999⟩,⟨3801703,999999999⟩,⟨2438865858714866860565087306822,47,0⟩,⟨1675175220803762992977434693023,0,133⟩,⟨1585262885585468389912804714541,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1750453376621748145545348696192,0,1⟩⟩
def band2_17 : RawBand := ⟨4528122418014380090871320,-2817944679013923,0,27132799,31489736,[⟨test2_35,48994054550331029695,124,262850287255,13800435332406636,-18323602862386735,9584606667918179,560058311255542438795⟩,⟨test2_36,707193759632396239840,1701,12475305760,14325635299018435,-37899573163656035,8521202336522289,7768135004544374174960⟩,⟨test2_37,5654885808680602270106,13152,1793163164,13495051273799910,-37322975374406649,7690618333048383,60166073951364334462582⟩],[27221925, 27327349, 27452097, 27599772, 27774675, 27981946, 28227739, 28519442, 28865943, 29277966, 29768489, 30353270, 31051509, 31886686, 32887619, 34089808, 35537130, 37283971, 39397891, 41962915, 45083555, 48889648, 53542107, 59239713, 66227170, 74804828, 85340711, 98285651, 114192368, 133739224, 157759432, 187276765, 223549268, 268122890, 322897379, 390207247, 472921270, 574564755, 699469792, 852959888, 1041576857, 1073741824],[61367, 101103, 145908, 198831, 258918, 323025, 388626, 455223, 523908, 596607, 675685, 763790, 863747, 978364, 1110063, 1260336, 1429173, 1614765, 1813788, 2022308, 2236927, 2455667, 2678351, 2906614, 3143810, 3395049, 3667512, 3971185, 4320204, 4735164, 5247052, 5903900, 6781903, 8002851, 9756166, 12305302, 15901014, 20457647, 25118812, 28631827, 30572208, 31429629, 31489736]⟩
theorem band2_17_ok : band2_17.check layer2 = true := by decide +kernel
def test2_38 : RawTrial := ⟨101,⟨218565712161497,9999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨7383262545797349,4999999999999999999⟩,⟨9900990099009901,999999999999999999⟩,⟨1587919066793827454526647588376,49,0⟩,⟨1939267099389727570855622172693,0,66⟩,⟨1612730302286267959424303026195,34,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2526686750827430421655219058044,0,1⟩⟩
def test2_39 : RawTrial := ⟨1435,⟨3076674136349993,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨251049522177503,1249999999999999999999999999999999999999⟩,⟨17421603,499999999⟩,⟨1397036826679533509147785437203,51,0⟩,⟨2491141469447274637670323971983,0,139⟩,⟨1452918286743478452961012404089,28,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2511856391405417779476476522340,0,1⟩⟩
def band2_18 : RawBand := ⟨4195590368947035064841076,-2978883398912420,0,31489735,36546302,[⟨test2_38,40139363240800067010,101,307798032332,13883747661369248,-18404704556113709,9667918990379240,455641024242362764754⟩,⟨test2_39,598117228408048255722,1435,17372357759,14394690234477820,-38850682233097466,7936692613827530,6489104247193999159698⟩,⟨test2_37,5654885808680602270106,13152,1864865156,13495051273799910,-37322975374406649,7690618333048383,60166073951364334462582⟩],[31585276, 31697427, 31829119, 31983816, 32165618, 32379385, 32630888, 32926995, 33275896, 33687384, 34173201, 34747468, 35427224, 36233100, 37190168, 38329010, 39687063, 41310313, 43255418, 45592352, 48407669, 51808489, 55927289, 60927598, 67010682, 74423391, 83467461, 94510800, 108001514, 124485526, 144628617, 169243584, 199323346, 236081169, 280999662, 335890592, 402967957, 484937289, 585104782, 707510642, 857092049, 1039882296, 1073741824],[56860, 92600, 132473, 179725, 234006, 292359, 351632, 410450, 469226, 529392, 592910, 662137, 739875, 829481, 934942, 1060796, 1211729, 1391664, 1602334, 1841813, 2104039, 2380200, 2661504, 2941653, 3217818, 3490290, 3761667, 4036191, 4319458, 4618504, 4942264, 5302438, 5714919, 6202088, 6796487, 7546707, 8526632, 9848937, 11680735, 14246863, 17772205, 22271555, 27206222, 31502579, 34372957, 35902949, 36546302]⟩
theorem band2_18_ok : band2_18.check layer2 = true := by decide +kernel
def test2_40 : RawTrial := ⟨85,⟨1298537466371247,49999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2499251925340657,1999999999999999999⟩,⟨11764705882352941,999999999999999999⟩,⟨1886821479366783180483696405732,49,0⟩,⟨1641116309299600726077729876239,0,66⟩,⟨1916303065055676318100381803646,34,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2528061126714998820638849301624,0,1⟩⟩
def test2_41 : RawTrial := ⟨1119,⟨1972755757668561,999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2130517316275277,249999999999999999999999999⟩,⟨17873101,999999999⟩,⟨1433242411961907124268805404730,50,0⟩,⟨1502153328507747066479682972246,0,93⟩,⟨2329018918406122754222434333820,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2442211587647387615734024698546,0,1⟩⟩
def band2_19 : RawBand := ⟨4863489976658181430146382,-2880434392449597,0,36546301,42539392,[⟨test2_40,33946353716327798680,85,357289371282,13953784418932583,-18472493310039841,9737955747939632,382969073854584110440⟩,⟨test2_41,456384565520070809744,1119,19165326685,14123605228028274,-26108246669873633,8691261946986203,5100596811695310892232⟩,⟨test2_14,4402307142118704374513,10390,2539493417,13590777099522624,-37408506836504441,7786344186250226,47482953914544746221157⟩],[36646777, 36764127, 36901227, 37061460, 37248808, 37467966, 37724479, 38024909, 38377038, 38790117, 39275172, 39845385, 40516562, 41307725, 42241846, 43346772, 44656389, 46212084, 48064588, 50276278, 52924049, 56102857, 59930041, 64550530, 70143020, 76927214, 85172273, 95206762, 107430602, 122329818, 140495044, 162644721, 189653765, 222588518, 262749110, 311720884, 371437004, 444254764, 533048648, 641323798, 773354378, 934352300, 1073741824],[65912, 107669, 155713, 215202, 286564, 365201, 444862, 522062, 596620, 670057, 744480, 822198, 905694, 997707, 1101324, 1220030, 1357647, 1518079, 1704789, 1919987, 2163713, 2433228, 2723234, 3027077, 3338468, 3652922, 3968420, 4285387, 4606353, 4935647, 5279306, 5645287, 6044036, 6489518, 7000912, 7605310, 8342015, 9269293, 10474652, 12089008, 14300801, 17351124, 21455344, 26566972, 32049159, 36772083, 39955306, 41697587, 42529897, 42539392]⟩
theorem band2_19_ok : band2_19.check layer2 = true := by decide +kernel
def test2_42 : RawTrial := ⟨78,⟨3537682200049871,124999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨718952002999987,624999999999999999⟩,⟨12820513,999999999⟩,⟨2056151640916591451195943578657,49,0⟩,⟨1510703385458602596673260252515,0,66⟩,⟨2088278981143794217754179142420,34,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2528662886437597894008489106973,0,1⟩⟩
def test2_43 : RawTrial := ⟨713,⟨1548046067904011,499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨5990520611874609,999999999999999999999999999⟩,⟨14025245441795231,499999999999999999⟩,⟨2249366420002476409306181711338,50,0⟩,⟨2111853400082625791384337721126,0,94⟩,⟨1827610216842307908681940194939,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2475215768246540373116431581730,0,1⟩⟩
def test2_44 : RawTrial := ⟨2831,⟨779764638937167,4999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨654358093392163,2499999999999999999999999999999999999999⟩,⟨4415401,249999999⟩,⟨1416282485958987570965689200291,50,0⟩,⟨1623283892535273244743836132144,0,138⟩,⟨1472933767622264218098326778604,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2489445658715399265585653772612,0,1⟩⟩
def band2_20 : RawBand := ⟨4606765435131744967057540,-3069061685558074,0,42539391,49489734,[⟨test2_42,31226788816254967744,78,401830912691,13988684145925231,-18506117483949973,9772855469245836,351164813892282998036⟩,⟨test2_43,293538807422291056477,713,18926309839,14306630405948461,-26251382997800867,8874287125217484,3251487102010795573117⟩,⟨test2_44,1171196568198617321094,2831,5542679944,14118771291408494,-38743128286135986,7660773669492010,12796923618099476409214⟩,⟨test2_20,5618941851457978258413,13074,1612990922,13497466768284087,-37325161387863291,7693033839213389,59807430290904990615249⟩],[42652690, 42784546, 42938040, 43116778, 43324988, 43567630, 43850533, 44180560, 44565803, 45015825, 45541952, 46157630, 46878866, 47724770, 48718222, 49886706, 51263336, 52888134, 54809609, 57086713, 59791235, 63010725, 66852018, 71445440, 76949761, 83557975, 91504004, 101070524, 112598225, 126497034, 143259934, 163480091, 187871893, 217296464, 252792333, 295612236, 347267378, 409580777, 484751603, 575432792, 684824672, 816787912, 975979770, 1073741824],[62433, 101623, 145115, 196670, 256799, 323821, 395632, 471173, 550576, 634626, 724261, 820275, 923166, 1033096, 1149942, 1273417, 1403216, 1539158, 1681289, 1829938, 1985739, 2149634, 2322861, 2506955, 2703752, 2915414, 3144475, 3393925, 3667341, 3969100, 4304708, 4681315, 5108517, 5599616, 6173622, 6858508, 7696595, 8753594, 10133721, 12003794, 14625565, 18374147, 23649638, 30479751, 37840604, 43826711, 47394970, 49062916, 49489734]⟩
theorem band2_20_ok : band2_20.check layer2 = true := by decide +kernel
def test2_45 : RawTrial := ⟨60,⟨1839594744025933,49999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1790151168620009,1999999999999999999⟩,⟨8333333333333333,499999999999999999⟩,⟨1336498547884804719430154590273,50,0⟩,⟨2350980506723904914303274732992,0,67⟩,⟨1357381337732398254125571747474,35,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2530211584839352933423239473289,0,1⟩⟩
def test2_46 : RawTrial := ⟨601,⟨3673067708537637,4999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1327030631914333,2499999999999999999999999999⟩,⟨6655574043261231,199999999999999999⟩,⟨1334274756623765107909849774575,51,0⟩,⟨1497028700426140638871129339534,0,97⟩,⟨1734557185972078037094235044100,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2525438614315234053885023434797,0,1⟩⟩
def test2_47 : RawTrial := ⟨2979,⟨14820501462444577,99999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨13479433958011007,49999999999999999999999999999999999999999⟩,⟨4196039,249999999⟩,⟨1345920007288322000263917036369,50,0⟩,⟨1671939893881528953729071151091,0,138⟩,⟨1399756796756109573116442601066,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2487093158892924213654024946326,0,1⟩⟩
def test2_48 : RawTrial := ⟨13757,⟨1002904745234753,6249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2250916665119353,249999999999999999999999999999999999999⟩,⟨3634513,999999999⟩,⟨2331610246448853815774929594126,47,0⟩,⟨1744971905876646138457764085998,0,133⟩,⟨1515546810855138757814604094710,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1725874518094119916341314708300,0,1⟩⟩
def band2_21 : RawBand := ⟨4348339773350710270191601,-3181133091444969,0,49489733,57859997,[⟨test2_45,24199779536284446173,60,481522050966,14095225690580131,-18607999561292877,9879397019582581,269348145496818804649⟩,⟨test2_46,248389132459948811827,601,29895831572,14376024426413387,-27235534304476620,8290116489671795,2713255153110110226067⟩,⟨test2_47,1232159722170008076459,2979,5513286629,14098078270027896,-38731135298318948,7640080649871868,13465859815471311842419⟩,⟨test2_48,5934821505177302815165,13757,1497588841,13476788118089127,-37306398805816216,7672355197874846,62948807540052202999341⟩],[49618944, 49768240, 49940792, 50140285, 50371011, 50637972, 50947006, 51304941, 51719774, 52200893, 52759344, 53408153, 54162728, 55041342, 56065737, 57261869, 58660828, 60299983, 62224407, 64488642, 67158893, 70315726, 74057381, 78503789, 83801398, 90128885, 97703835, 106790466, 117708547, 130843785, 146660183, 165715125, 188678096, 216353912, 249711171, 289916599, 338376193, 396784542, 467184126, 552036747, 654309613, 777579101, 926155818, 1073741824],[58930, 95176, 134762, 181201, 235219, 295661, 360823, 429708, 502316, 579283, 661459, 749628, 844352, 945925, 1054407, 1169730, 1291840, 1420838, 1557090, 1701294, 1854512, 2018172, 2194049, 2384230, 2591061, 2817060, 3064799, 3336750, 3635117, 3961683, 4317739, 4704141, 5121555, 5570887, 6053874, 6573786, 7136232, 7750107, 8428817, 9192020, 10068252, 11098996, 12344984, 13895684, 15882508, 18493516, 21977716, 26602551, 32492843, 39314516, 46058007, 51481733, 55018129, 56969984, 57859997]⟩
theorem band2_21_ok : band2_21.check layer2 = true := by decide +kernel
def test2_49 : RawTrial := ⟨56,⟨9854971842996069,249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨8383845583730089,9999999999999999999⟩,⟨17857143,999999999⟩,⟨1431962741332278381394858595128,50,0⟩,⟨2202077442870589782179031587383,0,67⟩,⟨1454337147567791356826470271556,35,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2530555997695315677861720289401,0,1⟩⟩
def test2_50 : RawTrial := ⟨507,⟨217703520003069,249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨4747748703114093,9999999999999999999999999999⟩,⟨1972386587771203,49999999999999999⟩,⟨1581655086254206706871847600906,51,0⟩,⟨1338988697781547110531417362772,0,97⟩,⟨2056151614491652055252219309009,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2526978680653694387166811444030,0,1⟩⟩
def test2_51 : RawTrial := ⟨2389,⟨18480650421357217,99999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2391710879319187,9999999999999999999999999999999999999999⟩,⟨20929259,999999999⟩,⟨1678315455708298875375180498124,50,0⟩,⟨1483295532371996094136992009951,0,138⟩,⟨1745448092073695119629747695798,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2496497934891863505902492063212,0,1⟩⟩
def band2_22 : RawBand := ⟨4317760138575742920462241,-3291597011976064,0,57859996,68269741,[⟨test2_49,22630571134434384635,56,546092551896,14123242495223415,-18634570058879423,9907413820976468,251158926111785853495⟩,⟨test2_50,210375597018078975114,507,29518691808,14445092543321331,-27280839981165668,8359184606493280,2289080982273477374130⟩,⟨test2_51,989450157761217965698,2389,7802539955,14187705881624747,-38779750787670976,7729708268828419,10799464846693514991698⟩,⟨test2_48,5934821505177302815165,13757,1565434309,13476788118089127,-37306398805816216,7672355197874846,62948807540052202999341⟩],[57996041, 58153106, 58334481, 58543983, 58786048, 59065834, 59389347, 59763591, 60196744, 60698374, 61279694, 61953873, 62736414, 63645610, 64703102, 65934565, 67370546, 69047494, 71009026, 73307483, 76005838, 79180020, 82921740, 87341892, 92574605, 98782020, 106159857, 114943845, 125417115, 137918762, 152853910, 170705796, 192050548, 217575344, 248100565, 284606473, 328265017, 380477651, 442920395, 517597652, 606906551, 713713894, 841448181, 994209665, 1073741824],[58516, 94655, 134058, 179923, 232541, 290403, 351748, 415817, 483016, 554506, 631805, 716512, 810092, 913664, 1027808, 1152432, 1286787, 1429645, 1579603, 1735407, 1896192, 2061605, 2231817, 2407485, 2589685, 2779859, 2979777, 3191521, 3417489, 3660410, 3923378, 4209903, 4523988, 4870246, 5254092, 5682041, 6162194, 6705001, 7324470, 8040072, 8879779, 9884978, 11118559, 12678371, 14719327, 17487375, 21360730, 26856767, 34456733, 43989612, 53808195, 61415501, 65794505, 67813765, 68269741]⟩
theorem band2_22_ok : band2_22.check layer2 = true := by decide +kernel
def test2_52 : RawTrial := ⟨43,⟨256687638701293,4999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨3271408702246383,4999999999999999999⟩,⟨5813953488372093,249999999999999999⟩,⟨1864881694722983396573166019711,50,0⟩,⟨1718518128150494140385199869197,0,67⟩,⟨1894020471239923565761065339007,35,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2531675987315061741336678736576,0,1⟩⟩
def test2_53 : RawTrial := ⟨428,⟨10315484545939811,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2145975621811121,4999999999999999999999999999⟩,⟨2336448598130841,49999999999999999⟩,⟨1873596095165614070175942078022,51,0⟩,⟨2420883903509976701137030963862,0,98⟩,⟨2435674926076481462342148330160,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2528274445115368990417269313019,0,1⟩⟩
def band2_23 : RawBand := ⟨4291893235329202857750354,-3350726875211318,0,68269740,81537517,[⟨test2_52,17507053525077141528,43,663594255222,14230509837955806,-18735253696405115,10014681166955128,192020154810213145344⟩,⟨test2_53,178319178605738190108,428,41742491485,14513877976850751,-27321825521100206,8427970039950038,1932484816632274356904⟩,⟨test2_51,989450157761217965698,2389,7894545509,14187705881624747,-38779750787670976,7729708268828419,10799464846693514991698⟩,⟨test2_48,5934821505177302815165,13757,1566533108,13476788118089127,-37306398805816216,7672355197874846,62948807540052202999341⟩],[68426659, 68606847, 68813804, 69051571, 69324820, 69638957, 70000245, 70415951, 70894521, 71445786, 72081214, 72814209, 73660475, 74638456, 75769876, 77080392, 78600402, 80366035, 82420370, 84814939, 87611582, 90884727, 94724187, 99238576, 104559441, 110846218, 118292104, 127130927, 137645080, 150174621, 165127702, 182992692, 204352578, 229902514, 260471489, 297049016, 340817533, 393191170, 455861817, 530853946, 620590045, 727968881, 856459137, 1010211465, 1073741824],[58165, 93978, 132977, 178377, 230522, 287936, 348826, 412352, 478829, 549333, 625298, 708244, 799574, 900381, 1011277, 1132280, 1262829, 1401949, 1548527, 1701607, 1860629, 2025551, 2196884, 2375671, 2563440, 2762164, 2974233, 3202427, 3449886, 3720064, 4016646, 4343417, 4704083, 5102057, 5540250, 6020940, 6545800, 7116164, 7733559, 8400489, 9121429, 9903992, 10760325, 11708907, 12777069, 14004780, 15450516, 17200398, 19382081, 22184381, 25879744, 30832480, 37438512, 45886217, 55677210, 65299963, 72928220, 77795129, 80415474, 81537517]⟩
theorem band2_23_ok : band2_23.check layer2 = true := by decide +kernel
def test2_54 : RawTrial := ⟨36,⟨6131982480086443,99999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1388259737461607,2499999999999999999⟩,⟨1736111111111111,62499999999999999⟩,⟨2227497579808007812256982401730,50,0⟩,⟨1458545686309993106093600090959,0,67⟩,⟨2262302229529401308466046352238,35,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2532279469379206670304917247160,0,1⟩⟩
def test2_55 : RawTrial := ⟨361,⟨2445998551613429,1999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨981092516172537,2499999999999999999999999999⟩,⟨27700831024930747,499999999999999999⟩,⟨2221327226401337498700323868867,51,0⟩,⟨2213548985474209434699256076728,0,98⟩,⟨1443862698341461003693004421960,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2529374426464089848762575911216,0,1⟩⟩
def test2_56 : RawTrial := ⟨2162,⟨2042103323618057,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2282992574221771,9999999999999999999999999999999999999999⟩,⟨11563367,499999999⟩,⟨1854530784499088557473580387251,50,0⟩,⟨1415870419398492935660924791301,0,138⟩,⟨1928712067446856311343812632121,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2500135357575077532331220558830,0,1⟩⟩
def band2_24 : RawBand := ⟨4263103856824676693523747,-3450049300986233,0,81537516,98729860,[⟨test2_54,14730490381730960911,36,791366262863,14302663064034619,-18801860384980686,10086834393032654,160158316890572267643⟩,⟨test2_55,151033688495693676456,361,49846233976,14583011597434806,-27358184374093082,8497103660472469,1629956405138478335560⟩,⟨test2_56,896261170785180681453,2162,9276171663,14228249623513476,-38798642496867100,7770252017354911,9773766692415414233425⟩,⟨test2_48,5934821505177302815165,13757,1599453226,13476788118089127,-37306398805816216,7672355197874846,62948807540052202999341⟩],[81715964, 81920247, 82154158, 82422062, 82728987, 83080732, 83483991, 83946504, 84477231, 85086564, 85786573, 86591309, 87517161, 88583293, 89812167, 91230185, 92868467, 94763803, 96959822, 99508424, 102471538, 105923279, 109952586, 114666437, 120193747, 126690049, 134343063, 143379240, 154071352, 166747205, 181799574, 199697575, 220999883, 246370476, 276597824, 312618530, 355546285, 406706787, 467679263, 540345592, 626948532, 730160975, 853168442, 999767404, 1073741824],[57775, 93411, 132224, 177312, 228837, 285137, 344322, 405569, 469280, 536667, 609375, 689248, 778163, 877836, 989576, 1114021, 1250941, 1399232, 1557158, 1722783, 1894429, 2071007, 2252163, 2438276, 2630380, 2830074, 3039453, 3261069, 3497917, 3753434, 4031495, 4336386, 4672736, 5045384, 5459176, 5918693, 6427962, 6990216, 7607833, 8282559, 9016093, 9811038, 10672158, 11607887, 12632109, 13766409, 15043190, 16510336, 18238488, 20332505, 22949174, 26322855, 30796250, 36835659, 44960521, 55435786, 67628264, 79555021, 88848989, 94615286, 97619482, 98729860]⟩
theorem band2_24_ok : band2_24.check layer2 = true := by decide +kernel
def test2_57 : RawTrial := ⟨30,⟨1839594744025933,24999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨5882896303987527,12499999999999999999⟩,⟨3333333333333333,99999999999999999⟩,⟨1336498547884804639240241717185,51,0⟩,⟨2472296154861959055393901256660,0,68⟩,⟨1357381337713951510051862195858,36,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2532796968758079345316723798291,0,1⟩⟩
def test2_58 : RawTrial := ⟨304,⟨2904623280040947,1999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨36359069557954763,99999999999999999999999999999⟩,⟨1644736842105263,24999999999999999⟩,⟨1318913040675794057157469646767,52,0⟩,⟨2050840777146524006538569426611,0,98⟩,⟨1714586954059124049894416279104,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2530310985288648084751476002638,0,1⟩⟩
def test2_59 : RawTrial := ⟨1702,⟨1621264463007579,6249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨10449139806718349,49999999999999999999999999999999999999999⟩,⟨29377203,999999999⟩,⟨2355755349025027825713675704192,50,0⟩,⟨1296073244174699528668683064365,0,138⟩,⟨2449985596636619321565541539815,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2507538945202652893021457858890,0,1⟩⟩
def band2_25 : RawBand := ⟨4463622481330526303342637,-3521022802010792,0,98729859,121770721,[⟨test2_57,12338310530654450073,30,957619080942,14376700667290787,-18869042551960326,10160871996287719,132835824489525579821⟩,⟨test2_58,127731943047588323802,304,57002101363,14652796988507270,-27389187663948590,8566889051492506,1372492517547216234486⟩,⟨test2_59,707603768098845743991,1702,11623292449,14325396631267798,-38834542374187159,7867399019829391,7695432037170453006635⟩,⟨test2_17,5131507102832879479467,12009,1981134455,13531971288553036,-37356245124935323,7727538331023080,54913317779439929562955⟩],[98939566, 99179290, 99453386, 99766858, 100125461, 100535822, 101005577, 101543540, 102159895, 102866430, 103676812, 104606915, 105675216, 106903269, 108316280, 109943800, 111820568, 113987541, 116493151, 119394840, 122760938, 126672966, 131228441, 136544290, 142760981, 150047483, 158607164, 168684725, 180574248, 194628432, 211269105, 230999197, 254416535, 282230111, 315279746, 354560235, 401250976, 456751806, 522725661, 601148910, 694370790, 805183834, 936907531, 1073741824],[60493, 97619, 138647, 187506, 244774, 308193, 374481, 441587, 509305, 578671, 651344, 729298, 814708, 909890, 1017209, 1138903, 1276814, 1432054, 1604722, 1793816, 1997445, 2213315, 2439308, 2673956, 2916691, 3167889, 3428793, 3701393, 3988316, 4292737, 4618310, 4969102, 5349509, 5764140, 6217653, 6714551, 7258959, 7854428, 8503855, 9209587, 9973793, 10799131, 11689701, 12652255, 13697678, 14842830, 16113008, 17545502, 19195031, 21142358, 23508121, 26474915, 30321172, 35467270, 42516591, 52214346, 65116354, 80713464, 96508317, 109014222, 116673461, 120515973, 121770721]⟩
theorem band2_25_ok : band2_25.check layer2 = true := by decide +kernel
def test2_60 : RawTrial := ⟨23,⟨959788562100487,9999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨3722255170788977,9999999999999999999⟩,⟨43478261,999999999⟩,⟨1743258980731696195492840205655,51,0⟩,⟨1955354274203127242631000166784,0,68⟩,⟨1770497397012583796365736342139,36,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2533400985426705971877740760712,0,1⟩⟩
def test2_61 : RawTrial := ⟨195,⟨1132058304015959,499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨809608904842863,2499999999999999999999999999⟩,⟨51282051,499999999⟩,⟨2056151600821635014651800391954,52,0⟩,⟨1826646254460513175937038038539,0,98⟩,⟨1336498548475100775458337651599,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2532103881288349062785268394519,0,1⟩⟩
def test2_62 : RawTrial := ⟨1119,⟨1972755757668561,4999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨19776721566912171,99999999999999999999999999999999999999999⟩,⟨87271,1953124⟩,⟨1791552994904905687063935162561,51,0⟩,⟨2453032513153597192344110749483,0,139⟩,⟨1863215138502791389673663638013,28,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2516985427676922924095878349447,0,1⟩⟩
def test2_63 : RawTrial := ⟨10868,⟨81248203637509,399999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨7285673869261577,999999999999999999999999999999999999999⟩,⟨2300331,499999999⟩,⟨1475706739754112407052983320787,48,0⟩,⟨1412013204914334398110693828687,0,133⟩,⟨1918418977700433420679768621522,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1849912446282556800044270911248,0,1⟩⟩
def band2_26 : RawBand := ⟨4505147494238765975698774,-3616948471812996,0,121770720,155823910,[⟨test2_60,9529785938341644608,23,1206292896829,14484598088399323,-18964299750472841,10268769416176718,100941845349433147224⟩,⟨test2_61,82863386058680524102,195,75003047111,14833109068138589,-27436199112843893,8747201133257023,879839564670972023182⟩,⟨test2_62,468408123386400594616,1119,20507355896,14495694903205792,-38856942404685178,8037697291377346,5061254402636000440048⟩,⟨test2_63,4616132891162113903784,10868,2394633322,13572511960152202,-37392375401812080,7768079045294674,49675542319550241157716⟩],[121983473, 122226040, 122502650, 122818144, 123178071, 123588797, 124057631, 124592974, 125204494, 125903332, 126702345, 127616395, 128662694, 129861213, 131235176, 132811653, 134622276, 136704112, 139100716, 141863426, 145052938, 148741240, 153013982, 157973378, 163741759, 170465898, 178322260, 187523314, 198325055, 211035859, 226026763, 243743243, 264718583, 289589021, 319111110, 354182122, 395864738, 445417518, 504332495, 574380794, 657666904, 756692614, 874432436, 1014423008, 1073741824],[61056, 98296, 139890, 190403, 250796, 318102, 387236, 454499, 518909, 581278, 643161, 706381, 772931, 845043, 925327, 1016937, 1123749, 1250493, 1402758, 1586692, 1808186, 2071398, 2376866, 2720124, 3092051, 3481279, 3877381, 4273044, 4664557, 5051172, 5434154, 5815983, 6199834, 6589284, 6988181, 7400601, 7830860, 8283552, 8763604, 9276328, 9827484, 10423341, 11070752, 11777246, 12551167, 13401893, 14340186, 15378750, 16533104, 17822914, 19274007, 20921398, 22813861, 25020912, 27643633, 30831600, 34809193, 39914792, 46651863, 55729066, 67997800, 84057486, 103273829, 122772773, 138498397, 148440380, 153614009, 155823910]⟩
theorem band2_26_ok : band2_26.check layer2 = true := by decide +kernel
def test2_64 : RawTrial := ⟨16,⟨6898480290097249,49999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨6870202722048671,24999999999999999999⟩,⟨1,15⟩,⟨2505934777284008949168930948123,51,0⟩,⟨1443606592328531546119297630988,0,68⟩,⟨1272545004098759136258233064059,37,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2534005290253575578505122223579,0,1⟩⟩
def test2_65 : RawTrial := ⟨141,⟨6262450192428709,1999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1022606592371617,3124999999999999999999999999⟩,⟨1773049645390071,12499999999999999⟩,⟨1421806965834898757123438949571,53,0⟩,⟨1845770707875098353286156171903,0,98⟩,⟨1848349056175664272357890586683,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2532993046487724994923290590359,0,1⟩⟩
def test2_66 : RawTrial := ⟨552,⟨7998238017504057,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2789605423715319,9999999999999999999999999999999999999999⟩,⟨4528985507246377,49999999999999999⟩,⟨1815894766147832647402766437056,52,0⟩,⟨1730062482826298328993927532824,0,138⟩,⟨1888530559154929115721885658763,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2526241180555595291274605995992,0,1⟩⟩
def band2_27 : RawBand := ⟨4288441228534964041725542,-3754685690043097,0,155823909,211470778,[⟨test2_64,6696459146620436260,16,1633132649085,14631967676568808,-19087516092697314,10416139005563164,69022967143936855232⟩,⟨test2_65,60420207473130041745,141,104502350474,14964777142623999,-27431969649168135,8878869205459312,635557928315655199553⟩,⟨test2_66,234491504592632367354,552,26814829184,14782650163646489,-38717258255592225,8324652547138246,2498061102798011420150⟩,⟨test2_51,989450157761217965698,2389,6780572105,14187705881624747,-38779750787670976,7729708268828419,10799464846693514991698⟩,⟨test2_37,5654885808680602270106,13152,1697064876,13495051273799910,-37322975374406649,7690618333048383,60166073951364334462582⟩],[156097100, 156406798, 156757948, 157156183, 157607925, 158120501, 158702281, 159362836, 160113123, 160965705, 161935005, 163037613, 164292643, 165722164, 167351712, 169210908, 171334196, 173761747, 176540546, 179725725, 183382189, 187586613, 192429897, 198020186, 204486590, 211983764, 220697528, 230851737, 242716618, 256618802, 272953242, 292197159, 314926101, 341832134, 373744246, 411651300, 456728443, 510368692, 574222134, 650245203, 740761615, 848535445, 976857024, 1073741824],[58119, 93623, 132335, 177664, 230030, 287656, 348077, 409731, 472366, 536623, 603576, 674468, 750576, 833143, 923318, 1022100, 1130299, 1248519, 1377189, 1516646, 1667259, 1829569, 2004425, 2193091, 2397320, 2619385, 2862079, 3128664, 3422771, 3748227, 4108815, 4507972, 4948473, 5432175, 5959902, 6531534, 7146289, 7803135, 8501213, 9240180, 10020396, 10842966, 11709654, 12622719, 13584723, 14598351, 15666282, 16791147, 17975599, 19222519, 20535363, 21918658, 23378640, 24924046, 26567080, 28324628, 30219837, 32284256, 34560861, 37108444, 40008103, 43372958, 47362708, 52205142, 58226548, 65889951, 75828100, 88823559, 105615114, 126337557, 149596114, 172046715, 189929890, 201657697, 208239169, 211470778]⟩
theorem band2_27_ok : band2_27.check layer2 = true := by decide +kernel
def test2_67 : RawTrial := ⟨13,⟨16980874560239383,99999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨4676566185317763,19999999999999999999⟩,⟨76923077,999999999⟩,⟨1542113710639965370124886090641,52,0⟩,⟨2456667600549439949033730176011,0,69⟩,⟨1566209235811729006045545288580,37,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2534264366299332935455722440207,0,1⟩⟩
def test2_68 : RawTrial := ⟨84,⟨2627992491465619,499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨4159322602006291,9999999999999999999999999999⟩,⟨119047619,499999999⟩,⟨2386604548839652417386026065196,53,0⟩,⟨2346074446130989505898306887747,0,98⟩,⟨1551292957661439319281160287292,32,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2533932287480622444226988526221,0,1⟩⟩
def test2_69 : RawTrial := ⟨845,⟨653110560009207,1249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨837799518055651,3999999999999999999999999999999999999999⟩,⟨5917159763313609,99999999999999999⟩,⟨2372482629381310060307771401360,51,0⟩,⟨1298970010234996371999963390795,0,138⟩,⟨2467381939278929059450521256289,28,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2521449741955988565828022895866,0,1⟩⟩
def band2_28 : RawBand := ⟨4334495167797117253793692,-3865387320482298,397669282826062,211470777,1073741824,[⟨test2_67,5472084524764154814,13,1185441364975,14716286400334564,-19153092716811572,10500457728922286,55333326537583338350⟩,⟨test2_68,36482905639521727194,84,236039781388,15175104795398777,-27334572143784377,9089196858344095,377457582090442005510⟩,⟨test2_69,355657243968102053024,845,31787901581,14609744849588425,-38833635779166902,8151747233349676,3822894729439795323216⟩,⟨test2_14,4402307142118704374513,10390,2615418956,13590777099522624,-37408506836504441,7786344186250226,47482953914544746221157⟩],[211720285, 211998714, 212309451, 212656288, 213043472, 213475763, 213958499, 214497668, 215099995, 215773037, 216525293, 217366332, 218306937, 219359276, 220537094, 221855942, 223333440, 224989585, 226847115, 228931935, 231273620, 233906017, 236867959, 240204119, 243966041, 248213379, 253015406, 258452850, 264620140, 271628168, 279607703, 288713626, 299130218, 311077788, 324821043, 340679718, 359042191, 380383086, 405286299, 434475553, 468855657, 509569365, 558077550, 616275061, 686662369, 772606352, 878747108, 1011652094, 1073741824],[58743, 93528, 131968, 178883, 236106, 301563, 369826, 435711, 496930, 553639, 607058, 658678, 710003, 762538, 817875, 877822, 944564, 1020879, 1110423, 1218105, 1350561, 1516655, 1727787, 1997430, 2338863, 2760055, 3256510, 3807087, 4379162, 4941412, 5473729, 5968401, 6426070, 6851451, 7250644, 7629848, 7994889, 8351136, 8703590, 9057031, 9416195, 9785957, 10171532, 10578695, 11014035, 11485255, 12001534, 12573971, 13216120, 13944625, 14779937, 15747053, 16876123, 18202639, 19766703, 21610645, 23774189, 26286760, 29157808, 32368146, 35866957, 39578064, 43414463, 47295118, 51157192, 54960650, 58686609, 62332629, 65907604, 69427575, 72912794, 76385878, 79870759, 83392163, 86975407, 90646367, 94431525, 98358008, 102453572, 106746474, 111265177, 116037840, 121091539, 126451182, 132138105, 138168367, 144550842, 151285264, 158360487, 165753258, 173427844, 181336760, 189422717, 197621668, 205866624, 214091728, 222236035, 230246539, 238080163, 245704654, 253098506, 260250149, 267156689, 273822443, 280257473, 286476250, 292496519, 298338396, 304023696, 309575468, 315017727, 320375346, 325674099, 330940836, 336203795, 341493043, 346841083, 352283637, 357860675, 363617759, 369607809, 375893473, 382550348, 389671441, 397373472, 405805982, 415164831, 425712746, 437811611, 451975045, 468957622, 489913759, 516697294, 552466494, 603012878, 680002887, 810031800, 1064968973, 1073741824]⟩
theorem band2_28_ok : band2_28.check layer2 = true := by decide +kernel
end Lvm6.Balanced.Adaptive.DensePrefix
namespace Lvm6.Balanced.Adaptive.DensePruning
open DensePrefix
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def rows2 : List RawBand := [band2_0,band2_1,band2_2,band2_3,band2_4,band2_5,band2_6,band2_7,band2_8,band2_9,band2_10,band2_11,band2_12,band2_13,band2_14,band2_15,band2_16,band2_17,band2_18,band2_19,band2_20,band2_21,band2_22,band2_23,band2_24,band2_25,band2_26,band2_27,band2_28]
noncomputable def cover2 : LayerCover 2 := by
  refine layerCover 2 rows2 (by decide +kernel) ?_
  change rows2.all (fun b => b.check layer2) = true
  simp only [rows2,List.all_cons,List.all_nil,band2_0_ok,band2_1_ok,band2_2_ok,band2_3_ok,band2_4_ok,band2_5_ok,band2_6_ok,band2_7_ok,band2_8_ok,band2_9_ok,band2_10_ok,band2_11_ok,band2_12_ok,band2_13_ok,band2_14_ok,band2_15_ok,band2_16_ok,band2_17_ok,band2_18_ok,band2_19_ok,band2_20_ok,band2_21_ok,band2_22_ok,band2_23_ok,band2_24_ok,band2_25_ok,band2_26_ok,band2_27_ok,band2_28_ok,Bool.true_and]
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
set_option autoImplicit false
set_option maxRecDepth 10000

/-- All three domain bounds, with the mixtures instantiated. -/
theorem compact43_marked : MarkedBound :=
  marked_of_mixtures (allLayerCovers cover0 cover1 cover2)

end Lvm6.Balanced.Adaptive.DensePruning

namespace RecursionFast.Challenge
open RecursionFast
open scoped NNReal

/-- The declared claim (rendered): the knowledge error, the completeness error, the verifier query
bound and the fuel `fuel_base + fuel_per_word · t` for an input tape of `t` words. -/
noncomputable def declared : Declared where
  ε := ((1 : ℝ≥0) / 340282366920938463463374607431768211456)
  δ := ((0 : ℝ≥0) / 1)
  qV := 16384
  fuel t := 281474976710656 + 8192 * t

def submission : Submission := Lvm6.Balanced.Wire.balanced

theorem declared_eq : declared = Lvm6.XB.declared6B := rfl

open Lvm6.Balanced.Adaptive
open Lvm6.Balanced.Adaptive.DensePruning

theorem certified :
    CertificateR declared submission := by
  rw [declared_eq]
  exact certifiedCompact43 compact43_marked

end RecursionFast.Challenge
