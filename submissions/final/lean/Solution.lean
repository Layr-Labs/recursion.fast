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
def layer1 : Layer := ⟨8388608,4099,23500,8388608,83⟩
def test1_0 : RawTrial := ⟨708,⟨621344557495703,49999⟩,⟨555518088127513,4999999999999999999999999999999⟩,⟨1250691831505743,199999999999999⟩,⟨353107,999999999⟩,⟨1832094500736416924400267716789,41,0⟩,⟨1983251827538489237961169604139,0,51⟩,⟨1833885445542060844282828409200,33,0⟩,⟨1268579055258270422992354400990,0,53⟩,⟨2468727637892283237294625565088,0,2⟩⟩
def band1_0 : RawBand := ⟨87453493792669478275888936,-149077729766997,0,0,3391128,[⟨test1_0,2824703749288710214702,708,26799605817,11690032049312992,-14173472400953320,9438629003481107,48518980039603395367874⟩],[774838, 1031439, 1211195, 1359729, 1495142, 1627805, 1765690, 1916730, 2090571, 2300658, 2567540, 2924833, 3430744, 4191255, 5407472, 7469922, 11130987, 17787734, 29965591, 52254052, 93047587, 167710098, 304361421, 554467986, 1012226406, 1073741824],[1185215, 1817814, 2340277, 2750837, 3041810, 3228105, 3338422, 3391128]⟩
theorem band1_0_ok : band1_0.check layer1 = true := by decide +kernel
def test1_1 : RawTrial := ⟨631,⟨55773305446207,15999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨2838952660578291,19999999999999999⟩,⟨792393,499999999⟩,⟨2055664228862684138202161578374,42,0⟩,⟨1440574353631744661919132059015,0,55⟩,⟨2057671784012319083538963207553,31,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1893839907910078558296233408299,0,1⟩⟩
def band1_1 : RawBand := ⟨29821121283850950031339827,-395907717346959,0,3391127,5265355,[⟨test1_1,2587365265016043945568,631,49981947550,12018263035411927,-15429195252902643,8922434677001933,41386877175087261391816⟩],[3441431, 3520335, 3645093, 3844733, 4169915, 4713223, 5653040, 7350739, 10560712, 16843083, 29309455, 54091400, 103357222, 201296316, 395996531, 783055184, 1073741824],[404151, 549721, 658926, 755368, 849227, 947250, 1055599, 1181278, 1333287, 1523784, 1769072, 2089340, 2504328, 3020227, 3607268, 4187303, 4665989, 4994711, 5188902, 5265355]⟩
theorem band1_1_ok : band1_1.check layer1 = true := by decide +kernel
def test1_2 : RawTrial := ⟨494,⟨1113137516971047,249999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨11127232316380777,99999999999999999⟩,⟨4048582995951417,1999999999999999999⟩,⟨1312878717120015744336041205746,43,0⟩,⟨2258523817528579536625854999757,0,56⟩,⟨1314160825537351212945846574595,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2004105896771068264734409863773,0,1⟩⟩
def band1_2 : RawBand := ⟨32500881697707993411454243,-510910266350284,0,5265354,7336268,[⟨test1_2,2041211729135108796369,494,67192645627,12117660015967008,-15528067278430141,9021831643724914,32426679632161485895549⟩],[5335247, 5442582, 5608355, 5866523, 6273436, 6925649, 7994662, 9795489, 12918509, 18464815, 28436341, 46415525, 78839076, 137311602, 242760766, 432927445, 775873416, 1073741824],[440469, 587789, 691492, 777309, 855397, 931475, 1009779, 1094292, 1189533, 1301325, 1437795, 1610841, 1838289, 2146757, 2574039, 3165992, 3954837, 4904720, 5860088, 6614204, 7079461, 7317159, 7336268]⟩
theorem band1_2_ok : band1_2.check layer1 = true := by decide +kernel
def test1_3 : RawTrial := ⟨443,⟨4965146125360697,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨9480364805151563,4999999999999999999⟩,⟨6772009,999999999⟩,⟨2196034142596564575290020549809,44,0⟩,⟨2463046088299095398535431923171,0,62⟩,⟨1465452478104737982440548060083,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2048506123520246170109748205748,0,1⟩⟩
def band1_3 : RawBand := ⟨31262041099536993294546105,-696542098434816,0,7336267,9424227,[⟨test1_3,1904156020038133646634,443,82438483332,12608036385978155,-17181714894153246,9066080732508586,29154507195803361722626⟩],[7421706, 7549414, 7741054, 8030252, 8470134, 9146487, 10201278, 11875039, 14581876, 19035356, 26446047, 38831845, 59547793, 94197509, 152153005, 249090004, 411227893, 682421507, 1073741824],[423679, 561280, 656390, 733925, 803593, 870762, 939331, 1012923, 1095655, 1192932, 1312559, 1466580, 1674481, 1968841, 2404646, 3070722, 4085792, 5515652, 7151960, 8469967, 9181032, 9424227]⟩
theorem band1_3_ok : band1_3.check layer1 = true := by decide +kernel
def test1_4 : RawTrial := ⟨378,⟨2909470547003689,499999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨8529937421909077,99999999999999999⟩,⟨2645503,999999999⟩,⟨1715772944879913589489758573735,43,0⟩,⟨1731343992975613398821920848516,0,56⟩,⟨1717448274553477105122270217469,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2108029052641795660229072424953,0,1⟩⟩
def band1_4 : RawBand := ⟨33511005710501437556785755,-764975219514033,0,9424226,11546175,[⟨test1_4,1575156761962724807531,378,99227779473,12226344541542144,-15636009478912148,9130516114863575,24827336844679836792679⟩],[9510964, 9636458, 9818449, 10083227, 10470167, 11039010, 11881750, 13142213, 15048079, 17961846, 22458328, 29438396, 40299878, 57209551, 83536362, 124524822, 188340141, 287694813, 442381038, 683213479, 1058167776, 1073741824],[454158, 595029, 688267, 760762, 822597, 878892, 932840, 986837, 1043030, 1103682, 1171511, 1250116, 1344612, 1462689, 1616471, 1825902, 2125029, 2573388, 3273922, 4386311, 6068063, 8194814, 10082431, 11142276, 11546175]⟩
theorem band1_4_ok : band1_4.check layer1 = true := by decide +kernel
def test1_5 : RawTrial := ⟨328,⟨6705974797362161,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨7054860809582621,4999999999999999999⟩,⟨9146341,999999999⟩,⟨1482992500145141938981674555185,45,0⟩,⟨1832888045731618442863870431703,0,62⟩,⟨1979254413922124780628078375852,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2156223550649549688855517765915,0,1⟩⟩
def band1_5 : RawBand := ⟨36019572167475307990709139,-830799348179830,0,11546174,13768021,[⟨test1_5,1422824438391567258503,328,116609627560,12730086980620632,-17301714701233966,9188131345944990,21597539287779923217547⟩],[11623496, 11735070, 11896347, 12130033, 12469777, 12965986, 13695178, 14775265, 16390708, 18833569, 22568521, 28331014, 37270758, 51168317, 72781364, 106394094, 158668813, 239966769, 366401837, 563034411, 868838567, 1073741824],[488156, 634050, 727225, 796875, 853751, 903096, 947935, 990254, 1031525, 1072980, 1115783, 1161162, 1210544, 1265719, 1329068, 1403922, 1495143, 1610121, 1760554, 1965730, 2258763, 2698479, 3390707, 4516417, 6316662, 8842750, 11419729, 13038193, 13680059, 13768021]⟩
theorem band1_5_ok : band1_5.check layer1 = true := by decide +kernel
def test1_6 : RawTrial := ⟨295,⟨3728067344974219,499999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨12717757297818699,9999999999999999999⟩,⟨2542373,249999999⟩,⟨1648886736924199500908464656583,45,0⟩,⟨1652068407077971895866489087533,0,62⟩,⟨2200662534768532765506945580089,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2189257588984958815120908390360,0,1⟩⟩
def band1_6 : RawBand := ⟨36136905490917736687190822,-914916653229773,0,13768020,16196659,[⟨test1_6,1283828824854746326664,295,134588219119,12773147304255507,-17343892387246620,9231191630048404,19426446112374401311536⟩],[13810483, 13870644, 13955937, 14076978, 14248980, 14493854, 14843361, 15343919, 16064058, 17106113, 18624711, 20855829, 24161506, 29096166, 36501666, 47644361, 64423036, 89690957, 127743468, 185049079, 271349114, 401313631, 597035170, 891784243, 1073741824],[489746, 628768, 713245, 773015, 818941, 856199, 887647, 915021, 939456, 961736, 982431, 1001973, 1020704, 1038910, 1056837, 1074712, 1092750, 1111169, 1130198, 1150090, 1171133, 1193666, 1218102, 1244955, 1274882, 1308739, 1347672, 1393247, 1447662, 1514088, 1597239, 1704368, 1847066, 2044648, 2330774, 2766700, 3467353, 4645137, 6634480, 9660468, 13021908, 15200252, 16013322, 16196659]⟩
theorem band1_6_ok : band1_6.check layer1 = true := by decide +kernel
def test1_7 : RawTrial := ⟨200,⟨10997798667673943,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨8710994569537189,9999999999999999999⟩,⟨3,199⟩,⟨2432107823464829168814624157111,45,0⟩,⟨2263159861531322626280420750501,0,63⟩,⟨1622988619321694836980720670661,33,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2290267444147009239410463572730,0,1⟩⟩
def test1_8 : RawTrial := ⟨1547,⟨7109113553764671,2499999⟩,⟨1666554264382539,24999999999999999999999999999999⟩,⟨5311324416519813,9999999999999999999999999⟩,⟨1616031,124999999⟩,⟨1746827394694085042892740396106,47,0⟩,⟨1736326835181234897424291581496,0,85⟩,⟨1678591979050925501449217116566,31,0⟩,⟨1522294866309924507590825281188,0,54⟩,⟨2295437190730227970513731926460,0,2⟩⟩
def band1_7 : RawBand := ⟨22514002292453947137274171,-1197455386156741,0,16196658,18925161,[⟨test1_7,880803004293809633134,200,160512006176,12930974514057009,-17497559409104194,9389018858782886,13168889417349948981874⟩,⟨test1_8,7077799722730143084467,1547,8908054580,13359528574275505,-23797616768484010,8839748225761595,105650862977717084420107⟩],[16299726, 16437180, 16620742, 16866313, 17195599, 17638453, 18236312, 19047300, 20153920, 21674722, 23782020, 26728508, 30886263, 36801783, 45270792, 57439602, 74949713, 100153873, 136434129, 188657990, 263831982, 372041695, 527804902, 752019309, 1073741824],[305121, 414057, 491426, 554516, 610029, 661438, 710900, 759963, 809884, 861808, 916878, 976319, 1041514, 1114083, 1195969, 1289546, 1397747, 1524236, 1673647, 1851935, 2066936, 2329309, 2654172, 3063962, 3593354, 4297284, 5262253, 6615302, 8504395, 10985197, 13785499, 16247730, 17855121, 18668328, 18925161]⟩
theorem band1_7_ok : band1_7.check layer1 = true := by decide +kernel
def test1_9 : RawTrial := ⟨172,⟨12788137985667377,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨7530263578118257,9999999999999999999⟩,⟨17441861,999999999⟩,⟨1414016219796202958373673643852,46,0⟩,⟨1956400057502724403788115436269,0,63⟩,⟨1887196068954691469370218758438,33,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2321841758488940934011579841329,0,1⟩⟩
def test1_10 : RawTrial := ⟨1433,⟨3069867039127409,1999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨16565434362607581,99999999999999999999999999⟩,⟨6978367,499999999⟩,⟨2262952130094505270972453644718,45,0⟩,⟨1805137222821945638841574817531,0,85⟩,⟨1812129652735785866513086352570,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1432461175305669662499772236410,0,1⟩⟩
def band1_8 : RawBand := ⟨21916905612242336576888165,-1268739997836453,0,18925160,21964130,[⟨test1_9,760990735892608405886,172,185081462542,12992221070629713,-17556707739602082,9450265402897222,11322176453723517944946⟩,⟨test1_10,6328596897480929779749,1433,11110215442,12901700800337328,-23781834473616281,8589357822029176,94206652055641054179013⟩],[19035130, 19180224, 19371887, 19625451, 19961568, 20408238, 21003724, 21800801, 22873023, 24324055, 26301616, 29018219, 32781513, 38037394, 45428990, 55875233, 70677276, 91671097, 121452414, 163700185, 223632896, 308653473, 429263710, 600361459, 843080820, 1073741824],[297029, 401219, 474462, 533694, 585446, 633078, 678657, 723649, 769230, 816458, 866376, 920090, 978839, 1044060, 1117459, 1201090, 1297438, 1409515, 1540965, 1696189, 1880521, 2100526, 2364561, 2683854, 3074501, 3560982, 4182084, 5000303, 6114808, 7671518, 9840821, 12690291, 15918187, 18778121, 20664489, 21628514, 21964130]⟩
theorem band1_8_ok : band1_8.check layer1 = true := by decide +kernel
def test1_11 : RawTrial := ⟨145,⟨3033875494530743,199999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3195944973511797,4999999999999999999⟩,⟨20689655172413793,999999999999999999⟩,⟨1677315740320571832175231061922,46,0⟩,⟨1660644907071493541798304027835,0,63⟩,⟨2238604992111878697046609487221,33,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2353124029940829491371905681612,0,1⟩⟩
def test1_12 : RawTrial := ⟨1433,⟨3069867039127409,1999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3166347506105819,99999999999999999999999999999999999999⟩,⟨6978367,199999999⟩,⟨1414345081309065794357783527948,47,0⟩,⟨1517489827402114010711937801879,0,127⟩,⟨1812129652735785866513086352570,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1432461175305669735644188487965,0,1⟩⟩
def band1_9 : RawBand := ⟨20247299241866087174151311,-1340914225031517,0,21964129,25491091,[⟨test1_11,644885292926302167964,145,215927648405,13061564013156872,-17623264691939151,9519608357872595,9540232316555567734620⟩,⟨test1_12,6511115902464296616618,1433,12495893544,13273790480058910,-35674270928262049,8589357822029176,94389171060624421015882⟩],[22068377, 22205739, 22386903, 22626127, 22942515, 23361803, 23918897, 24661517, 25655515, 26992716, 28802583, 31269600, 34659018, 39354283, 45909772, 55122389, 68126690, 86524558, 112572400, 149456118, 201683973, 275639356, 380361228, 528648884, 738626309, 1035957322, 1073741824],[274402, 369610, 435971, 489167, 535211, 577162, 616867, 655597, 694332, 733910, 775113, 818729, 865596, 916639, 972907, 1035602, 1106108, 1186005, 1277077, 1381290, 1500752, 1637644, 1794156, 1972457, 2174777, 2403668, 2662519, 2956375, 3293126, 3685226, 4152262, 4724978, 5451653, 6407698, 7707532, 9509546, 11980996, 15155256, 18678429, 21785641, 23878653, 24995203, 25491091]⟩
theorem band1_9_ok : band1_9.check layer1 = true := by decide +kernel
def test1_13 : RawTrial := ⟨129,⟨17050850647556501,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨5717432209061567,9999999999999999999⟩,⟨11627907,499999999⟩,⟨1885354905681430089724249995922,46,0⟩,⟨1485417420856223485285094839930,0,63⟩,⟨2516261425223730395673811890814,33,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2372062637025875646401736052290,0,1⟩⟩
def test1_14 : RawTrial := ⟨1328,⟨1656294980071377,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3133630707776579,99999999999999999999999999999999999999⟩,⟨18825301,499999999⟩,⟨1526172061372675733883837098649,47,0⟩,⟨1501810118035390771310865241377,0,127⟩,⟨1955407976089171049285785981548,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1479655508437797440194254393033,0,1⟩⟩
def band1_10 : RawBand := ⟨20566832326093984001063511,-1406098171187924,0,25491090,29584404,[⟨test1_13,575773170607940846614,129,246571473125,13109043729432241,-17668547039016895,9567088073332845,8483665784058226586134⟩,⟨test1_14,6045476429373181855943,1328,13943089160,13304691776922143,-35678488669967616,8620259119677068,87512139331477508463915⟩],[25599022, 25740106, 25924671, 26166363, 26483278, 26899524, 27447401, 28170475, 29127980, 30401178, 32102645, 34389870, 37485150, 41704329, 47497382, 55503870, 66626403, 82127553, 103763034, 133973551, 176160637, 235072514, 317339622, 432220990, 592646330, 816671253, 1073741824],[278732, 373275, 438038, 489102, 532593, 571593, 607929, 642826, 677198, 711796, 747296, 784355, 823657, 865948, 912073, 963012, 1019916, 1084149, 1157322, 1241323, 1338326, 1450776, 1581325, 1732728, 1907713, 2108887, 2338781, 2600160, 2896702, 3234110, 3621723, 4074815, 4618060, 5291074, 6157461, 7318861, 8932705, 11218619, 14396972, 18449590, 22751800, 26224983, 28309326, 29302589, 29584404]⟩
theorem band1_10_ok : band1_10.check layer1 = true := by decide +kernel
def test1_15 : RawTrial := ⟨107,⟨20556633023689613,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨4790317654634307,9999999999999999999⟩,⟨28037383177570093,999999999999999999⟩,⟨2272997965854980494476819040983,46,0⟩,⟨2489096865670349992579084505615,0,64⟩,⟨1516811793694460693818404927210,34,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2398606548994352117465438929216,0,1⟩⟩
def test1_16 : RawTrial := ⟨1230,⟨1117662466227027,624999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨31165205027557,999999999999999999999999999999999999⟩,⟨40650407,999999999⟩,⟨1647769548195490931629769658976,47,0⟩,⟨1493609956172588361228583419360,0,127⟩,⟨2111204709049367269353817414730,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1526598259023154471622816372649,0,1⟩⟩
def band1_11 : RawBand := ⟨20169086949155003511158235,-1464118092867092,0,29584403,34335015,[⟨test1_15,480302077397624018950,107,288297648182,13184974494060534,-17740392408808066,9643018838769241,7030083848502701191966⟩,⟨test1_16,5610199092891108963571,1230,16716749249,13335822026758394,-35680712031566714,8651389360122841,81089563037377300460831⟩],[29710157, 29872912, 30083719, 30357040, 30711867, 31173253, 31774430, 32559768, 33588962, 34943033, 36732992, 39112450, 42295951, 46585439, 52407778, 60366439, 71310312, 86423345, 107343434, 136328788, 176497611, 232166274, 309315749, 416234817, 564410642, 769762928, 1054354301, 1073741824],[273342, 365102, 427766, 477159, 519299, 557218, 592727, 627056, 661144, 695788, 731733, 769737, 810621, 855319, 904928, 960762, 1024411, 1097800, 1183235, 1283423, 1401420, 1540478, 1703739, 1893780, 2112110, 2358838, 2632791, 2932220, 3255966, 3604725, 3982167, 4395935, 4858843, 5390760, 6021820, 6797813, 7788863, 9102163, 10896446, 13383466, 16768941, 21048035, 25688326, 29681000, 32323916, 33726281, 34335015]⟩
theorem band1_11_ok : band1_11.check layer1 = true := by decide +kernel
def test1_17 : RawTrial := ⟨99,⟨5554443771552497,249999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨5566621298385243,12499999999999999999⟩,⟨946969696969697,31249999999999999⟩,⟨2456674569156393178426337886854,46,0⟩,⟨2313977589820987221035440790661,0,64⟩,⟨1639382443684010249849822047666,34,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2408406771163896904905835012386,0,1⟩⟩
def test1_18 : RawTrial := ⟨1305,⟨1685486385850413,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3128305563541943,99999999999999999999999999999999999999⟩,⟨598659,15624999⟩,⟨1553070119986806576398287022156,47,0⟩,⟨1499258012750065501986307029207,0,127⟩,⟨1989871105148862767032823084442,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1490411531704121156336432543473,0,1⟩⟩
def band1_12 : RawBand := ⟨18781909533558995445976896,-1593388441868421,0,34335014,39809114,[⟨test1_17,445440564663969400448,99,327246597746,13216530756809912,-17770016941598853,9674575101517142,6501258585593169009336⟩,⟨test1_18,5943381383706571230451,1305,16459635177,13311786451199824,-35679179334514065,8627353792131253,86005158646842189032851⟩],[34487271, 34681791, 34930488, 35248747, 35656499, 36179671, 36852150, 37718483, 38837611, 40288092, 42175457, 44642602, 47884454, 52168511, 57863127, 65475511, 75701341, 89488301, 108118322, 133318691, 167417510, 213559535, 275998553, 360490544, 474824446, 629540188, 838900321, 1073741824],[254542, 341158, 401169, 449238, 490978, 529262, 565856, 602019, 638773, 677055, 717810, 762067, 811007, 866029, 928818, 1001410, 1086239, 1186138, 1304249, 1443780, 1607563, 1797440, 2013647, 2254532, 2516925, 2797186, 3092546, 3402245, 3728226, 4075554, 4452900, 4873498, 5357004, 5932875, 6646301, 7568451, 8813651, 10565669, 13106840, 16805531, 21917256, 28026681, 33655677, 37378475, 39209597, 39809114]⟩
theorem band1_12_ok : band1_12.check layer1 = true := by decide +kernel
def test1_19 : RawTrial := ⟨85,⟨129385866678517,4999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨38637306527089077,99999999999999999999⟩,⟨1764705882352941,49999999999999999⟩,⟨1430651660861664073884612829781,47,0⟩,⟨2007633011173739180094209495980,0,64⟩,⟨1909398375572753069870072838330,34,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2425751248545603461005527192556,0,1⟩⟩
def test1_20 : RawTrial := ⟨1156,⟨19027333335076027,9999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨194681378649789,6249999999999999999999999999999999999⟩,⟨8650519,199999999⟩,⟨1753249578077595879715426145745,47,0⟩,⟨1492834307622838785536145758153,0,127⟩,⟨2246351031179374975486767050244,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1564066983634876578866515828844,0,1⟩⟩
def band1_13 : RawBand := ⟨19740998473594355397409980,-1634189161435333,0,39809113,46159596,[⟨test1_19,384218476563535917674,85,377137743568,13278445592574604,-17827685343155807,9736489937279250,5575462816989058841242⟩,⟨test1_20,5281036189515664933530,1156,19405868616,13361018792674403,-35680922969607140,8676586132441293,76237117372319108645678⟩],[39978127, 40192974, 40466271, 40814221, 41257697, 41823689, 42547255, 43474176, 44664601, 46198106, 48180755, 50755012, 54113654, 58519192, 64330628, 72039527, 82317340, 96075973, 114545047, 139373591, 172770003, 217696908, 278136367, 359444696, 468827614, 615978870, 813939324, 1073741824],[267540, 356679, 417515, 465580, 506780, 544105, 579365, 613821, 648473, 684212, 721924, 762564, 807227, 857229, 914192, 980148, 1057654, 1149906, 1260814, 1394962, 1557336, 1752668, 1984338, 2253061, 2556033, 2887373, 3240074, 3608569, 3990670, 4388393, 4808114, 5260806, 5762963, 6338733, 7023956, 7873286, 8972436, 10458485, 12550262, 15579603, 19966663, 25966570, 33016892, 39378480, 43511898, 45527773, 46159596]⟩
theorem band1_13_ok : band1_13.check layer1 = true := by decide +kernel
def test1_21 : RawTrial := ⟨73,⟨1506547762695061,49999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3358717014530919,9999999999999999999⟩,⟨4109589,99999999⟩,⟨1665827259687500639839953745866,47,0⟩,⟨1745222884218270415813043483946,0,64⟩,⟨2223272081134227008912831650285,34,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2440818012653564050190508550177,0,1⟩⟩
def test1_22 : RawTrial := ⟨1015,⟨2167053924664817,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨6300032517851921,199999999999999999999999999999999999999⟩,⟨12315271,249999999⟩,⟨1996804463145968678843789683864,47,0⟩,⟨1509662985459959696912679282478,0,127⟩,⟨1279202853141327430217416184854,31,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1640800911463380688273594250558,0,1⟩⟩
def band1_14 : RawBand := ⟨21014511834168792791097999,-1671168660989629,0,46159595,53496226,[⟨test1_21,331495320126777114265,73,434188487447,13340248029438828,-17884567010352418,9798292378202084,4781535982833310760057⟩,⟨test1_22,4652538708648498573213,1015,22961632035,13413840860561173,-35676370822940014,8729408196728505,66984163398888312133381⟩],[46344376, 46578204, 46874287, 47249499, 47725464, 48329984, 49098959, 50078972, 51330816, 52934341, 54995174, 57654080, 61100033, 65588408, 71466047, 79205194, 89448296, 103065589, 121227992, 145500789, 177969370, 221413462, 279546207, 357334264, 461423323, 600706043, 787081790, 1036473237, 1073741824],[284799, 377710, 440129, 488714, 529757, 566408, 600537, 633414, 666009, 699155, 733646, 770313, 810090, 854084, 903664, 960564, 1027023, 1105955, 1201156, 1317514, 1461145, 1639296, 1859714, 2129166, 2451086, 2823216, 3237091, 3680742, 4143470, 4619763, 5110745, 5623960, 6173067, 6778545, 7470068, 8291295, 9308412, 10624763, 12404829, 14909183, 18527151, 23734674, 30772576, 38889853, 46051939, 50620011, 52828627, 53496226]⟩
theorem band1_14_ok : band1_14.check layer1 = true := by decide +kernel
def test1_23 : RawTrial := ⟨65,⟨33839380515919823,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨30223004581810453,99999999999999999999⟩,⟨23076923,499999999⟩,⟨1870852165659848531229636098253,47,0⟩,⟨1570417483753860416852212360324,0,64⟩,⟨2496905568033972833086713819008,34,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2450966934742288579547321345872,0,1⟩⟩
def test1_24 : RawTrial := ⟨972,⟨90516861462337,39999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨31743270097229657,999999999999999999999999999999999999999⟩,⟨5144033,99999999⟩,⟨2085140483910209263957499591129,47,0⟩,⟨1521314049330815292964476804644,0,127⟩,⟨1335793102791218652602265924901,31,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1665722986696603084940085531554,0,1⟩⟩
def band1_15 : RawBand := ⟨21135182805485166255741822,-1747151157314883,0,53496225,62297357,[⟨test1_23,296200224017560351003,65,498188011801,13387382915784656,-17927425278774815,9845427261839218,4252032191791469422619⟩,⟨test1_24,4460488504175678120073,972,24664954229,13431419401513225,-35673248848070638,8746986733611792,64160363895344083976957⟩],[53695603, 53946243, 54261504, 54658324, 55158238, 55788707, 56584876, 57591922, 58868202, 60489530, 62555011, 65195053, 68582403, 72947315, 78598261, 85949823, 95559473, 108174900, 124793653, 146738241, 175753530, 214138342, 264925602, 332124124, 421037137, 538681452, 694341287, 900300956, 1073741824],[286435, 378951, 440645, 488329, 528331, 563805, 596609, 627987, 658875, 690059, 722274, 756271, 792883, 833088, 878084, 929389, 988966, 1059395, 1144089, 1247557, 1375673, 1535840, 1736795, 1987626, 2295548, 2662564, 3082639, 3542192, 4025019, 4518651, 5018047, 5525816, 6050982, 6608227, 7218486, 7911320, 8729705, 9738633, 11040207, 12799758, 15288656, 18942007, 24381317, 32188327, 42023992, 51586073, 58089237, 61244275, 62297357]⟩
theorem band1_15_ok : band1_15.check layer1 = true := by decide +kernel
def test1_25 : RawTrial := ⟨64,⟨3436812083648107,99999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨298026787844819,999999999999999999⟩,⟨3,63⟩,⟨1900084237081897788136425122743,47,0⟩,⟨1548576935796070310812791063242,0,64⟩,⟨1267959858766675359902632153175,35,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2452241487354818519789233163307,0,1⟩⟩
def test1_26 : RawTrial := ⟨1240,⟨17738384947861197,9999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3117557173928893,99999999999999999999999999999999999999⟩,⟨2016129,49999999⟩,⟨1634481038004774189097686462417,47,0⟩,⟨1494106786655233691726937771784,0,127⟩,⟨2094178864631070017462501665504,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1521672162265444053120777748289,0,1⟩⟩
def band1_16 : RawBand := ⟨16637255725653166272063344,-1975560223458640,0,62297356,73198436,[⟨test1_25,291779254364164459280,64,568494113807,13393678896789517,-17933112503083491,9851723241490286,4185831004278210617652⟩,⟨test1_26,5654647512623674747801,1240,19848587456,13332533879503144,-35680576975796677,8648101224320965,81745113834694558659677⟩],[62474538, 62693886, 62965530, 63302083, 63719273, 64236752, 64879128, 65677296, 66670163, 67906898, 69449876, 71378566, 73794662, 76828884, 80649962, 85476446, 91592077, 99365501, 109275111, 121939861, 138157244, 158950634, 185629957, 219871361, 263822037, 320235963, 392647498, 485593177, 604895982, 758030151, 954589434, 1073741824],[225476, 298553, 347365, 385126, 416816, 444914, 470880, 495689, 520070, 544630, 569930, 596537, 625069, 656242, 690920, 730178, 775384, 828301, 891211, 967057, 1059569, 1173303, 1313441, 1485125, 1692088, 1934674, 2208077, 2502306, 2804723, 3103883, 3392250, 3666669, 3927349, 4176561, 4417669, 4654608, 4891707, 5133743, 5386176, 5655553, 5950136, 6280881, 6662999, 7118547, 7680890, 8402708, 9370946, 10735720, 12767437, 15967378, 21250486, 30048010, 43375005, 58425458, 68554081, 72483795, 73198436]⟩
theorem band1_16_ok : band1_16.check layer1 = true := by decide +kernel
def test1_27 : RawTrial := ⟨46,⟨956330318928169,19999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨444975458519791,1999999999999999999⟩,⟨3260869565217391,49999999999999999⟩,⟨1321797730143928772727116286445,48,0⟩,⟨2312136895619695269767693400132,0,65⟩,⟨1764118064356590181819180573419,35,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2475412251486709864819890762386,0,1⟩⟩
def test1_28 : RawTrial := ⟨812,⟨5417634811662041,9999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨838784906833569,249999999999999999999999999999999999999⟩,⟨12315271,199999999⟩,⟨2496005578932460848554737104830,47,0⟩,⟨1286375609543933586087763338230,0,130⟩,⟨1279202854912214507116046924766,29,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2340478830251690844954021504129,0,1⟩⟩
def band1_17 : RawBand := ⟨21493066150607136795237743,-1989938893382441,0,73198435,86576830,[⟨test1_27,211800453003539309651,46,686089176131,13527784284112440,-18051815072369970,9985828628809886,2993649824575741684479⟩,⟨test1_28,3744056446522999987622,812,36521289512,13504455563572100,-36585792424381791,8166458243869360,52683925591484337763994⟩],[73455966, 73773213, 74164217, 74646417, 75241521, 75976620, 76885629, 78011155, 79406946, 81141119, 83300451, 85996106, 89371329, 93611785, 98959444, 105731111, 114342870, 125341784, 139446106, 157595187, 181010753, 211273133, 250419704, 301076377, 366633336, 451474508, 561272627, 703369051, 887264676, 1073741824],[291285, 383013, 443386, 489623, 528165, 562207, 593627, 623687, 653345, 683423, 714711, 748050, 784410, 824985, 871319, 925479, 990315, 1069847, 1169846, 1298674, 1468416, 1696091, 2004046, 2417148, 2952989, 3604890, 4331426, 5072729, 5782953, 6444687, 7061275, 7645396, 8212664, 8779547, 9363491, 9984136, 10665338, 11438214, 12345877, 13451082, 14848995, 16688877, 19210562, 22801744, 28067579, 35829275, 46747948, 60114519, 72733947, 81179373, 85297246, 86576830]⟩
theorem band1_17_ok : band1_17.check layer1 = true := by decide +kernel
def test1_29 : RawTrial := ⟨34,⟨6469293333925849,99999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨8311299577915047,999999999999999999⟩,⟨29411764705882353,999999999999999999⟩,⟨2384419434769440366351803729451,46,0⟩,⟨1349573192514551302546544740215,0,59⟩,⟨2386747969410600736181580918874,35,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2491104232037603554788787795954,0,1⟩⟩
def test1_30 : RawTrial := ⟨337,⟨13053766964598153,9999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨1497825967398183,249999999999999999999999999⟩,⟨185459940652819,3124999999999999⟩,⟨2405645720538901370480514029102,47,0⟩,⟨2089193754465310620566165174425,0,90⟩,⟨1541116790900825227911748604235,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2450781655634661781205753653053,0,1⟩⟩
def test1_31 : RawTrial := ⟨1400,⟨196389261922749,124999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3154701874063441,99999999999999999999999999999999999999⟩,⟨17857143,499999999⟩,⟨1447683239834340331269796135492,47,0⟩,⟨1511908592833293402227657288032,0,127⟩,⟨1854844137379587085820264843321,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1446965990603590523446241319770,0,1⟩⟩
def band1_18 : RawBand := ⟨17991387139077636729114226,-2041559643402394,0,86576829,105397723,[⟨test1_29,152798393308417141539,34,842105339261,13204407989318435,-16581593468425447,10108579616991416,2193010900782585489279⟩,⟨test1_30,1549128128922987266002,337,46554168056,13489481948697506,-25129863796835427,8523574310389506,21827732539804007473298⟩,⟨test1_31,6364848270448155909339,1400,13054687666,13283251362598341,-35675767228340621,8598818697699720,92228278567864920026911⟩],[86848006, 87176045, 87573039, 88053729, 88636118, 89342242, 90199140, 91240091, 92506193, 94048396, 95930139, 98230787, 101050147, 104514413, 108784031, 114064094, 120618042, 128785600, 139005969, 151847311, 168043466, 188538742, 214541983, 247592503, 289643260, 343169684, 411313470, 498068993, 608519922, 749138167, 928163287, 1073741824],[243828, 324423, 378832, 421268, 457115, 489070, 518729, 547163, 575177, 603443, 632582, 663218, 696029, 731788, 771418, 816049, 867094, 926338, 996043, 1079065, 1178958, 1300018, 1447195, 1625754, 1840605, 2095347, 2391347, 2727384, 3100225, 3505933, 3941183, 4404002, 4893828, 5411141, 5956987, 6532584, 7139120, 7777767, 8449910, 9157558, 9903895, 10693946, 11535357, 12439358, 13422034, 14506138, 15723809, 17120778, 18762992, 20747098, 23216922, 26388405, 30583396, 36261335, 43999798, 54289250, 66948771, 80359789, 91781863, 99407737, 103552511, 105397723]⟩
theorem band1_18_ok : band1_18.check layer1 = true := by decide +kernel
def test1_32 : RawTrial := ⟨27,⟨8146517531610329,99999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨1351075607836997,199999999999999999⟩,⟨7407407407407407,199999999999999999⟩,⟨1501301125595573478425119670707,47,0⟩,⟨2193851159260609429796542141326,0,60⟩,⟨1502767239994484757130274121858,36,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2500350103312049271477217008189,0,1⟩⟩
def test1_33 : RawTrial := ⟨268,⟨1641462487712529,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨547701208902469,99999999999999999999999999⟩,⟨3731343283582089,49999999999999999⟩,⟨1512504865338823886108623311141,48,0⟩,⟨1909857970582154803932817419692,0,90⟩,⟨1937896859895960069955838317529,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2467675380975292552401579204340,0,1⟩⟩
def test1_34 : RawTrial := ⟨1297,⟨3391765202058271,1999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3126629140310897,99999999999999999999999999999999999999⟩,⟨38550501,999999999⟩,⟨1562649584676478672286955623055,47,0⟩,⟨1498454577500261979591936708413,0,127⟩,⟨2002144789676037715120316766278,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1494189505579954484847293711979,0,1⟩⟩
def band1_19 : RawBand := ⟨18235613918052843146378813,-2119024722622935,0,105397722,132213387,[⟨test1_32,122196610031543697134,27,1042440720442,13298019625142451,-16665765061944164,10202191252814139,1729724508267679880518⟩,⟨test1_33,1240092056841267557391,268,60621783525,13582513816899077,-25166309441933504,8616606178527383,17354657594967498668419⟩,⟨test1_34,5907861394825098566095,1297,15197044642,13314283508768632,-35679397007846933,8629850848748350,85480940721863527658383⟩],[105695533, 106053966, 106485528, 107005381, 107631935, 108387590, 109299663, 110401559, 111734254, 113348190, 115305711, 117684216, 120580266, 124114959, 128441006, 133752057, 140294999, 148386123, 158432217, 170957750, 186639307, 206348284, 231202711, 262629412, 302439303, 352921894, 416968740, 498236653, 601359108, 732213601, 898257941, 1073741824],[247138, 327727, 381579, 423171, 457963, 488674, 516894, 543673, 569782, 595846, 622424, 650059, 679323, 710857, 745409, 783889, 827427, 877453, 935795, 1004799, 1087468, 1187598, 1309858, 1459723, 1643115, 1865600, 2131156, 2440890, 2792482, 3180978, 3600706, 4047233, 4518441, 5014593, 5537796, 6091290, 6678788, 7303936, 7969925, 8679266, 9433775, 10234797, 11083666, 11982385, 12934460, 13945860, 15026103, 16189558, 17457139, 18858713, 20436715, 22251746, 24391376, 26984045, 30220711, 34387016, 39905019, 47366194, 57483485, 70780995, 86809706, 103293024, 116856618, 125639214, 130316313, 132213387]⟩
theorem band1_19_ok : band1_19.check layer1 = true := by decide +kernel
def test1_35 : RawTrial := ⟨21,⟨65463087307583,624⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨10856903566952309,1999999999999999999⟩,⟨744047619047619,15624999999999999⟩,⟨1930244304337165883460097980446,47,0⟩,⟨1762923580159296826612732049292,0,60⟩,⟨1932129308559067020222515322342,36,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2508329936538090488963238547717,0,1⟩⟩
def test1_36 : RawTrial := ⟨197,⟨22330555670403943,9999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨511245529413903,99999999999999999999999999⟩,⟨10152284263959391,99999999999999999⟩,⟨2057620832034542471783485426299,48,0⟩,⟨1782735428377533640535526689878,0,90⟩,⟨1318163346112424318880922996122,31,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2485303644037889945087667606112,0,1⟩⟩
def test1_37 : RawTrial := ⟨1113,⟨1976244145134581,4999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨77989131710609,24999999999999999999999999999999999999⟩,⟨4492363,99999999⟩,⟨1820985199690655059883928570385,47,0⟩,⟨2392110683554367791737943216373,0,131⟩,⟨1866509827312550473954659920180,28,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2275578526580097497336909017610,0,1⟩⟩
def band1_20 : RawBand := ⟨18945777871488938647358192,-2295015861981243,0,132213386,173193547,[⟨test1_35,95768832273771716670,21,1331010202876,13400074029793242,-16754569210295145,10304245657463823,1332386871795380416878⟩,⟨test1_36,919679770212204213205,197,80240431796,13707499225560356,-25194280382248379,8741591587123122,12749340662179906788421⟩,⟨test1_37,5089557525380938458779,1113,21540307989,13376412044362822,-36615355125483004,8038414725506451,72188003744891127112251⟩],[132559314, 132972155, 133465026, 134053685, 134757094, 135598110, 136604344, 137809228, 139253355, 140986166, 143068091, 145573286, 148593146, 152240845, 156657236, 162018541, 168546399, 176520984, 186298091, 198331210, 213199727, 231644346, 254610671, 283301682, 319240014, 364342265, 421010551, 492250434, 581826166, 694461844, 836094580, 1014189442, 1073741824],[256763, 338859, 393056, 434491, 468843, 498922, 526361, 552228, 577299, 602196, 627468, 653646, 681287, 711014, 743563, 779837, 820979, 868465, 924237, 990878, 1071843, 1171738, 1296620, 1454187, 1653600, 1904487, 2214678, 2586889, 3016059, 3489997, 3993933, 4515901, 5049511, 5593745, 6151433, 6727758, 7329224, 7963040, 8636745, 9357956, 10134163, 10972567, 11879985, 12862892, 13927680, 15081221, 16331798, 17690459, 19172859, 20801717, 22610164, 24646504, 26981314, 29718460, 33012549, 37096688, 42325445, 49235438, 58608362, 71456537, 88691490, 110088273, 132817694, 151943466, 164319876, 170748049, 173193547]⟩
theorem band1_20_ok : band1_20.check layer1 = true := by decide +kernel
def test1_38 : RawTrial := ⟨13,⟨2114961282244989,12499⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨36872925691928513,9999999999999999999⟩,⟨76923077,999999999⟩,⟨1559043478139062174538111106362,48,0⟩,⟨2394942527430404109543180499667,0,61⟩,⟨1560565979984339578648637217922,37,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2519049285083998206372251671213,0,1⟩⟩
def test1_39 : RawTrial := ⟨145,⟨3033875494530743,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨10272486520075287,1999999999999999999999999999⟩,⟨68965517,499999999⟩,⟨1397763112041638957866506934632,49,0⟩,⟨1791030395694922499562599864941,0,90⟩,⟨1790883994161739605924252111146,31,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2498375105086518181016958087661,0,1⟩⟩
def test1_40 : RawTrial := ⟨1338,⟨4109790234556781,2499999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨3136168159063371,99999999999999999999999999999999999999⟩,⟨4671151,124999999⟩,⟨1514765718891408031565013392815,47,0⟩,⟨1503026205817230904870076526999,0,127⟩,⟨1940793566710183633416542081083,30,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨1475027248545835024219749223541,0,1⟩⟩
def band1_21 : RawBand := ⟨16419279189971719225502910,-2368677589939906,0,173193546,249107212,[⟨test1_38,60145096098065634284,13,1927403342276,13594820290998835,-16911626308800551,10498991918261856,802162645759011839548⟩,⟨test1_39,682921431289365443150,145,152542374559,13831951338611383,-25192395285283192,8866043701547436,9374232155909477182990⟩,⟨test1_40,6089854225822671573679,1338,16803064441,13301645388779184,-35678159978481691,8617212724648795,88167281481365780098987⟩],[173549630, 173970260, 174467287, 175054795, 175749546, 176571521, 177544578, 178697268, 180063837, 181685479, 183611898, 185903286, 188632826, 191889901, 195784231, 200451239, 206059068, 212817814, 220991729, 230915405, 243015272, 257838088, 276088463, 298677720, 326786356, 361941885, 406112910, 461819670, 532263189, 621482295, 734559436, 877902092, 1059615586, 1073741824],[222522, 294310, 341826, 378151, 408203, 434414, 458189, 480437, 501805, 522795, 543832, 565304, 587595, 611111, 636303, 663694, 693908, 727709, 766047, 810115, 861417, 921850, 993781, 1080100, 1184201, 1309803, 1460508, 1639018, 1846097, 2079668, 2334662, 2604019, 2880495, 3158339, 3434132, 3706758, 3976933, 4246674, 4518922, 4797338, 5086270, 5390845, 5717179, 6072694, 6466551, 6910219, 7418184, 8008785, 8705077, 9535480, 10533701, 11737012, 13181668, 14894543, 16881897, 19119773, 21553298, 24109090, 26715777, 29321376, 31900263, 34451072, 36990946, 39550345, 42170121, 44901026, 47805438, 50961226, 54468021, 58456542, 63102018, 68642875, 75405260, 83830861, 94496000, 108086524, 125248568, 146193471, 170030322, 194267662, 215467878, 231174577, 241191050, 246902971, 249107212]⟩
theorem band1_21_ok : band1_21.check layer1 = true := by decide +kernel
def test1_41 : RawTrial := ⟨11,⟨624874924299656,3124⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨1632965143778483,499999999999999999⟩,⟨90909091,999999999⟩,⟨1842505928709800751726858580246,48,0⟩,⟨2121262468468934340494340737047,0,61⟩,⟨1844305249070724813040628629095,37,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2521743452886755618663999829836,0,1⟩⟩
def test1_42 : RawTrial := ⟨73,⟨6026191050780243,999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨1481739943892537,199999999999999999999999999⟩,⟨136986301369863,499999999999999⟩,⟨1388189396954811030595800120221,50,0⟩,⟨1291722930392987664549188388393,0,89⟩,⟨1778617665143499636125842401560,32,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2516702711352880741465541827269,0,1⟩⟩
def test1_43 : RawTrial := ⟨949,⟨46355315775232637,99999999⟩,⟨555518088127513,2499999999999999999999999999999⟩,⟨31907263309505793,9999999999999999999999999999999999999999⟩,⟨52687039,999999999⟩,⟨2135675995784942825761228112267,47,0⟩,⟨2446677625828355671191978187940,0,131⟩,⟨2189067899920337775015353018775,28,0⟩,⟨1268579055258270422992354400990,0,52⟩,⟨2310486350061929855845947902766,0,1⟩⟩
def band1_22 : RawBand := ⟨18909177620896989870876860,-2689279420603463,350736727930131,249107211,1073741824,[⟨test1_41,51145532956974908854,11,1352700769835,13662658040193745,-16960903540637000,10566829667456397,669503260281593122382⟩,⟨test1_42,350638876852775462497,73,336739214287,14110635360375453,-25043633837880368,9144727721823755,4696385899642666214465⟩,⟨test1_43,4357684038512342038838,949,31104951267,13441143856703423,-36606195963645703,8103146539149440,61562754781063696623590⟩],[249946958, 250918656, 252043489, 253346191, 254855691, 256605885, 258636579, 260994631, 263735355, 266924245, 270639119, 274972792, 280036437, 285963845, 292916852, 301092325, 310731205, 322130318, 335657936, 351774439, 371060037, 394252345, 422297964, 456424398, 498242288, 549894421, 614279741, 695402623, 798939643, 933197839, 1073741824],[256267, 338516, 393668, 436782, 473541, 506820, 538376, 569466, 601138, 634396, 670326, 710216, 755705, 808982, 873076, 952289, 1052836, 1183753, 1358023, 1593496, 1912170, 2334841, 2868375, 3491256, 4156019, 4815013, 5442676, 6035715, 6603130, 7158785, 7718394, 8299151, 8920688, 9606882, 10388579, 11307618, 12422869, 13819253, 15620782, 18007520, 21231642, 25614527, 31483546, 39003877, 47967083, 57790553, 67847000, 77775552, 87502148, 97114839, 106763218, 116609748, 126810633, 137507843, 148823413, 160852639, 173655612, 187248301, 201595717, 216610339, 232158469, 248075178, 264185632, 280328175, 296374032, 312240164, 327894567, 343355744, 358689264, 374004335, 389452802, 405232505, 421596943, 438874001, 457498469, 478067176, 501433871, 528878628, 562426527, 605488122, 664256472, 751082562, 893774615, 1073741824]⟩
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
def layer2 : Layer := ⟨8388608,259,2080,4194304,110⟩
def test2_0 : RawTrial := ⟨5514,⟨16013882428952627,9999999⟩,⟨3510104533423417,499999999999999999999999999999999⟩,⟨3080130950954827,999999999999999⟩,⟨45339,999999999⟩,⟨1861493995393510173151434776092,42,0⟩,⟨1975143028963189831592728146909,0,56⟩,⟨1890585542258117328659344824545,30,0⟩,⟨1282505880700237248235855317384,0,57⟩,⟨1666689100564554769522827159167,0,1⟩⟩
def band2_0 : RawBand := ⟨4350895419711192880763791,-53717623304472,0,0,439734,[⟨test2_0,1979215065178082179786,5514,5008881005,11977971673612425,-15582511012534192,8606569157736214,26398610219581385466510⟩],[49515, 64545, 74643, 82758, 90025, 97081, 104414, 112526, 122068, 134034, 150134, 173634, 211496, 280592, 428679, 816204, 2051346, 6354106, 21441033, 74341235, 259828405, 910213259, 1073741824],[58965, 80908, 97377, 111673, 125124, 138477, 152253, 166874, 182710, 200086, 219257, 240352, 263295, 287716, 312900, 337825, 361327, 382354, 400204, 414635, 425816, 434183, 439734]⟩
theorem band2_0_ok : band2_0.check layer2 = true := by decide +kernel
def test2_1 : RawTrial := ⟨4653,⟨1897712179523851,999999⟩,⟨3510104533423417,499999999999999999999999999999999⟩,⟨3249136782892133,1249999999999999⟩,⟨53729,999999999⟩,⟨2205964200324178038625762347750,42,0⟩,⟨1666814812503444231294530751969,0,56⟩,⟨2240423098859825869681837133029,30,0⟩,⟨1282505880700237248235855317384,0,57⟩,⟨1760910317654556902308232788740,0,1⟩⟩
def band2_1 : RawBand := ⟨3155488356579214637396585,-445689199688439,0,439733,814154,[⟨test2_1,1667811305046849219204,4653,7662314179,12046918523220939,-15651433905061383,8675513098131368,22309311403757574282932⟩],[447313, 459556, 479531, 512627, 568746, 667152, 847719, 1197366, 1908413, 3392660, 6506719, 13041386, 26753997, 55529099, 115911946, 242621774, 508514842, 1066475694, 1073741824],[42764, 56447, 65696, 73026, 79392, 85290, 91039, 96890, 103079, 109866, 117571, 126626, 137643, 151531, 169680, 194256, 228619, 277739, 347872, 443397, 558407, 669726, 750742, 795666, 814154]⟩
theorem band2_1_ok : band2_1.check layer2 = true := by decide +kernel
def test2_2 : RawTrial := ⟨3509,⟨6291005109236591,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨9973441346928881,199999999999999999⟩,⟨284981,999999999⟩,⟨1462566499871076668094691554359,44,0⟩,⟨2046559548520829446003665345589,0,61⟩,⟨1485421585932211662881199857028,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2264467998001538147872127956975,0,1⟩⟩
def band2_2 : RawBand := ⟨3387544982367960269299596,-741597283038961,0,814153,1247126,[⟨test2_2,1286723876604414008078,3509,11882923939,12442979948806496,-16975462128546368,8227151957007918,16043997198248860914270⟩],[820694, 830853, 846684, 871483, 910630, 973127, 1074501, 1242462, 1528022, 2026597, 2914994, 4512704, 7391078, 12577073, 21920734, 38755305, 69086327, 123734044, 222193405, 399588659, 719203534, 1073741824],[45909, 59407, 67866, 74050, 78972, 83121, 86772, 90096, 93211, 96204, 99147, 102103, 105132, 108297, 111669, 115332, 119391, 123984, 129297, 135590, 143239, 152806, 165157, 181679, 204675, 238093, 288830, 368677, 495239, 683271, 911726, 1103072, 1205115, 1243546, 1247126]⟩
theorem band2_2_ok : band2_2.check layer2 = true := by decide +kernel
def test2_3 : RawTrial := ⟨1977,⟨223319544039567,199999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2811367693851349,99999999999999999⟩,⟨5058168942842691,9999999999999999999⟩,⟨1297965205836532722006075598696,45,0⟩,⟨2307581184112012197985674037203,0,62⟩,⟨1318245913358320189707506961916,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2375279875386056840096038289244,0,1⟩⟩
def test2_4 : RawTrial := ⟨15496,⟨1424570013442901,4999999⟩,⟨42121254401081,9999999999999999999999999999999⟩,⟨30081877718456717,99999999999999999999999999⟩,⟨40333,31249999⟩,⟨1379967895855048503929187174616,48,0⟩,⟨1988407598122532015584243955692,0,90⟩,⟨1345468341519149602271594660263,28,0⟩,⟨1539007056840284551732862647771,0,58⟩,⟨1433658552032033336457425174950,0,1⟩⟩
def band2_3 : RawBand := ⟨2238344192779576551540322,-1176756902564852,0,1247125,1773279,[⟨test2_3,729005855045726130279,1977,17216737145,12675970716499843,-17208191054989688,8460142045854934,9046859949173921702471⟩,⟨test2_4,6809510668860819603871,15496,1029291010,13545273247802795,-25149942187939669,7905492485756475,74204881575950530180283⟩],[1259312, 1276199, 1299666, 1332404, 1378316, 1443150, 1535538, 1668723, 1863490, 2153147, 2591849, 3267916, 4323793, 5984974, 8604607, 12737080, 19256155, 29540153, 45763407, 71355981, 111728883, 175418108, 275889394, 434385267, 684416323, 1073741824],[30335, 41236, 49007, 55360, 60958, 66144, 71130, 76066, 81072, 86255, 91719, 97572, 103931, 110929, 118718, 127478, 137420, 148795, 161903, 177107, 194854, 215711, 240426, 270028, 305992, 350506, 406872, 480057, 577236, 707582, 879261, 1090578, 1317699, 1517292, 1656768, 1736587, 1773279]⟩
theorem band2_3_ok : band2_3.check layer2 = true := by decide +kernel
def test2_5 : RawTrial := ⟨1407,⟨3922376852933759,2499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨10010056470940403,499999999999999999⟩,⟨7107320540156361,9999999999999999999⟩,⟨1823793327603997971013945731147,45,0⟩,⟨1643258405135683770957996119850,0,62⟩,⟨1852290099528401933150577384432,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2419328366191300507152241875872,0,1⟩⟩
def test2_6 : RawTrial := ⟨13074,⟨270156180857411,799999⟩,⟨42121254401081,9999999999999999999999999999999⟩,⟨2544050621339359,9999999999999999999999999⟩,⟨764877,499999999⟩,⟨1635611199696777351269191633648,48,0⟩,⟨1681613638890574745869799427575,0,90⟩,⟨1594720621748751179533570730696,28,0⟩,⟨1539007056840284551732862647771,0,58⟩,⟨1538127203848379632279983960169,0,1⟩⟩
def band2_4 : RawBand := ⟨2139483743325999462507105,-1346900961440521,0,1773278,2454058,[⟨test2_5,521926967312797868247,1407,23616469926,12814087825520108,-17346063702450540,8598259154770345,6441872289646225796495⟩,⟨test2_6,5667574709760686716800,13074,1490309355,13614289544910108,-25217993617782845,7974508814721533,62592426171813811612356⟩],[1786340, 1803873, 1827452, 1859243, 1902250, 1960683, 2040523, 2150397, 2302969, 2517170, 2821807, 3261333, 3904841, 4859400, 6288827, 8439989, 11682462, 16571112, 23941796, 35054679, 51809727, 77071545, 115159139, 172584333, 259165096, 389704114, 586519604, 883261051, 1073741824],[28995, 38891, 45700, 51093, 55705, 59858, 63744, 67491, 71197, 74943, 78802, 82847, 87154, 91806, 96897, 102538, 108858, 116008, 124167, 133542, 144368, 156905, 171430, 188227, 207575, 229746, 255022, 283740, 316375, 353662, 396766, 447515, 508731, 584709, 681842, 809202, 978245, 1199429, 1472434, 1771724, 2045855, 2248912, 2372647, 2438104, 2454058]⟩
theorem band2_4_ok : band2_4.check layer2 = true := by decide +kernel
def test2_7 : RawTrial := ⟨1097,⟨5030796929879489,2499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨15618359114369007,999999999999999999⟩,⟨911577,999999999⟩,⟨2339176966627558426477124164503,45,0⟩,⟨1281960794308249558324813768614,0,62⟩,⟨2375726681559232783120803997317,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2443977421053057518224598659744,0,1⟩⟩
def test2_8 : RawTrial := ⟨11515,⟨19170765895189923,49999999⟩,⟨42121254401081,9999999999999999999999999999999⟩,⟨280663336409489,1249999999999999999999999⟩,⟨347373,199999999⟩,⟨1857054040297553197580895050300,48,0⟩,⟨1484144349908430903675043785933,0,90⟩,⟨1810627651010074126929631520212,28,0⟩,⟨1539007056840284551732862647771,0,58⟩,⟨1613822337328041203133651302934,0,1⟩⟩
def band2_5 : RawBand := ⟨2181768129924240958632649,-1496938422681812,0,2454057,3283174,[⟨test2_7,409052882172746734350,1097,30813619802,12915153881096819,-17446890072221627,8699325222878590,5024383277312666548526⟩,⟨test2_8,4949823953857229577535,11515,1836206855,13665851806369697,-25268719590826701,8026071143467730,55125559243014147852071⟩],[2469014, 2488689, 2514608, 2548814, 2594065, 2654110, 2734094, 2841161, 2985358, 3181013, 3448859, 3819300, 4337378, 5070132, 6117050, 7624295, 9803951, 12961593, 17537914, 24170600, 33783693, 47716443, 67909895, 97177304, 139596067, 201075763, 290181451, 419326911, 606504073, 877789568, 1073741824],[29568, 39342, 45908, 50991, 55242, 58986, 62412, 65644, 68770, 71860, 74974, 78168, 81496, 85016, 88792, 92898, 97421, 102463, 108150, 114635, 122102, 130774, 140915, 152831, 166859, 183351, 202645, 225028, 250707, 279813, 312450, 348802, 389279, 434688, 486438, 546813, 619389, 709689, 826162, 981395, 1192735, 1479423, 1850001, 2276933, 2683203, 2987096, 3167803, 3258777, 3283174]⟩
theorem band2_5_ok : band2_5.check layer2 = true := by decide +kernel
def test2_9 : RawTrial := ⟨850,⟨3246343665928117,1249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨189236675159711,15624999999999999⟩,⟨1176471,999999999⟩,⟨1509457711803440789728113337072,46,0⟩,⟨1988175042449324834768581061714,0,63⟩,⟨1533042452575807047684816385975,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2463979623816174666250575242413,0,1⟩⟩
def test2_10 : RawTrial := ⟨10592,⟨10420665090781343,49999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨6894828931143917,99999999999999999999999999⟩,⟨1888217,999999999⟩,⟨2422655307447746317298130579493,46,0⟩,⟨1519157188563179874623494849450,0,90⟩,⟨1968407991601356281494182998305,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1862701846333369328091287039251,0,1⟩⟩
def band2_6 : RawBand := ⟨2154486413126829449700892,-1635847215386055,0,3283173,4275077,[⟨test2_9,318815223816154511131,850,39769197168,13018744927918557,-17550165313213186,8802916114937463,3894409338181516399359⟩,⟨test2_10,4369452318595731044404,10592,2285486106,13210868154424793,-25259250846569284,7778524987914770,48811422737809936350480⟩],[3301948, 3326208, 3357592, 3398256, 3451047, 3519751, 3609443, 3726986, 3881762, 4086743, 4360085, 4727496, 5225748, 5907791, 6849992, 8161990, 9999694, 12582553, 16217834, 21336207, 28543078, 38690663, 52978901, 73097357, 101425012, 141311574, 197473576, 276552101, 387898080, 544678027, 765430964, 1073741824],[29198, 38711, 45053, 49933, 53996, 57562, 60816, 63881, 66843, 69771, 72724, 75757, 78925, 82288, 85913, 89878, 94277, 99224, 104861, 111365, 118957, 127908, 138549, 151268, 166493, 184658, 206131, 231122, 259598, 291259, 325613, 362144, 400498, 440622, 482828, 527830, 576791, 631435, 694263, 768929, 860863, 978257, 1133491, 1344773, 1636496, 2033475, 2539908, 3103530, 3611100, 3967224, 4167396, 4264204, 4275077]⟩
theorem band2_6_ok : band2_6.check layer2 = true := by decide +kernel
def test2_11 : RawTrial := ⟨601,⟨2295667317836023,624999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨857558487144539,99999999999999999⟩,⟨16638935108153079,9999999999999999999⟩,⟨2134839610598024365111550534732,46,0⟩,⟨1407774467593305592698904678339,0,63⟩,⟨2168196480103914186873809126536,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2484477939386362334930564263675,0,1⟩⟩
def test2_12 : RawTrial := ⟨7583,⟨29111350294489247,99999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨497291121065159,9999999999999999999999999⟩,⟨2637479,999999999⟩,⟨1691993689716800163646751444000,47,0⟩,⟨2191391226437405977952568396406,0,91⟩,⟨1374744653740100440770137891080,28,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2014542678791126939799999013677,0,1⟩⟩
def band2_7 : RawBand := ⟨2534315326590955580752062,-1650918279279923,0,4275076,5417951,[⟨test2_11,227370177594291057949,601,51589929878,13159509816559837,-17690347888931549,8943681145661806,2754578123452136887677⟩,⟨test2_12,3084791952102272847277,7583,3499464767,13346577101753106,-25391944929799672,7914233756155359,34931807252701947023077⟩],[4291601, 4312685, 4339609, 4374026, 4418079, 4474558, 4547118, 4640578, 4761344, 4918011, 5122237, 5390016, 5743566, 6214124, 6846083, 7703032, 8876358, 10497043, 12751247, 15900661, 20310275, 26488577, 35146059, 47277671, 64277541, 88099236, 121480266, 168256667, 233803826, 325654203, 454362936, 634720801, 887453919, 1073741824],[34346, 44893, 51596, 56516, 60418, 63676, 66499, 69018, 71319, 73464, 75499, 77460, 79377, 81276, 83181, 85114, 87098, 89158, 91320, 93613, 96073, 98741, 101668, 104916, 108564, 112711, 117487, 123060, 129652, 137558, 147172, 159018, 173788, 192372, 215856, 245442, 282225, 326791, 378770, 436672, 498315, 561651, 625420, 689321, 753846, 820071, 889542, 964279, 1046904, 1140883, 1250902, 1383403, 1547278, 1754585, 2020776, 2363045, 2794077, 3308509, 3866425, 4393742, 4817401, 5108227, 5284288, 5382180, 5417951]⟩
theorem band2_7_ok : band2_7.check layer2 = true := by decide +kernel
def test2_13 : RawTrial := ⟨613,⟨36011642623672423,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨8745979858197321,999999999999999999⟩,⟨1631321,999999999⟩,⟨2093047821728628102639211316850,46,0⟩,⟨1435746636879857977969445821075,0,63⟩,⟨2125752177079177594957874056813,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2483482249669375877771389991191,0,1⟩⟩
def test2_14 : RawTrial := ⟨10390,⟨10623261274451971,49999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1400385426519729,199999999999999999999999999999999999999⟩,⟨4812319,999999999⟩,⟨1543597765310029396768727118251,48,0⟩,⟨1357021155282552337942530842274,0,133⟩,⟨2006677328694295329355500332415,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1872174849708443188458205935958,0,1⟩⟩
def band2_8 : RawBand := ⟨1976322411670864635512558,-1972522288579862,0,5417950,6774023,[⟨test2_13,231792519014018902722,613,59978428186,13151481471736666,-17682358233905699,8935652893021592,2809530475395673481938⟩,⟨test2_14,4402307142118704374513,10390,2584537595,13590777099522624,-37408506836504441,7786344186250226,47999394242714829934181⟩],[5442769, 5474167, 5513916, 5564285, 5628184, 5709364, 5812678, 5944444, 6112934, 6329055, 6607293, 6967030, 7434377, 8044710, 8846123, 9904034, 11307165, 13175155, 15668273, 19000205, 23455546, 29413909, 37382518, 48039613, 62292248, 81353502, 106845730, 140938644, 186533982, 247512486, 329064199, 438130205, 583993404, 779068602, 1039959171, 1073741824],[26784, 35343, 40979, 45271, 48811, 51891, 54680, 57287, 59789, 62246, 64710, 67227, 69845, 72613, 75588, 78835, 82435, 86488, 91119, 96490, 102809, 110346, 119445, 130540, 144156, 160883, 181298, 205818, 234487, 266800, 301702, 337853, 374025, 409392, 443597, 476665, 508875, 540662, 572565, 605218, 639369, 675933, 716077, 761360, 813950, 876991, 955211, 1055986, 1191213, 1380603, 1657184, 2074714, 2709609, 3626026, 4752787, 5779329, 6415953, 6699361, 6774023]⟩
theorem band2_8_ok : band2_8.check layer2 = true := by decide +kernel
def test2_15 : RawTrial := ⟨447,⟨493850937993539,99999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1597237600959817,249999999999999999⟩,⟨139821,62499999⟩,⟨1435165927401993892994044289423,47,0⟩,⟨2097629814893060160308291412887,0,64⟩,⟨1457590698491662911845077369057,32,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2497327192449400225198261883673,0,1⟩⟩
def test2_16 : RawTrial := ⟨4249,⟨2597686153013791,4999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨14220890905338009,499999999999999999999999999⟩,⟨2353494939985879,499999999999999999⟩,⟨1509812433477774259147204787519,48,0⟩,⟨2506663340003444000073597243818,0,92⟩,⟨2453445209123749529230861299422,28,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2214564295126155000691449617033,0,1⟩⟩
def test2_17 : RawTrial := ⟨12009,⟨18382160819644597,99999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨7963612073316207,999999999999999999999999999999999999999⟩,⟨520443,124999999⟩,⟨1335496922413077984801101751740,48,0⟩,⟨1543402245024918816331521071595,0,133⟩,⟨1736146012192917969727126788848,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1798852661188820121663088774462,0,1⟩⟩
def band2_9 : RawBand := ⟨1980733499109723856287635,-2066368007326327,0,6774022,8299254,[⟨test2_15,170427114285642000979,447,74552669027,13279724924801114,-17809877962926276,9063896338339934,2049117834049382469643⟩,⟨test2_16,1711263909782585722861,4249,2651761672,13581790299289812,-25618835947839998,8149447019209298,19576261266440200915277⟩,⟨test2_17,5131507102832879479467,12009,1706705898,13531971288553036,-37356245124935323,7727538331023080,55497805231229812905803⟩],[6808189, 6850624, 6903371, 6969001, 7050759, 7152761, 7280247, 7439930, 7640459, 7893057, 8212393, 8617782, 9134846, 9797793, 10652520, 11760767, 13205547, 15098067, 17586379, 20866269, 25195446, 30912778, 38464562, 48439668, 61615758, 79020021, 102009266, 132375700, 172486643, 225469083, 295453449, 387895615, 510002230, 671292539, 884340486, 1073741824],[26843, 35560, 41368, 45842, 49575, 52863, 55877, 58731, 61508, 64275, 67091, 70014, 73104, 76428, 80065, 84111, 88685, 93937, 100062, 107310, 116005, 126560, 139490, 155410, 174998, 198899, 227569, 261078, 298989, 340406, 384220, 429402, 475208, 521233, 567375, 613762, 660699, 708629, 758125, 809905, 864862, 924131, 989183, 1061973, 1145172, 1242528, 1359445, 1503919, 1688058, 1930482, 2259797, 2718303, 3361124, 4236003, 5321560, 6450130, 7362987, 7929205, 8214509, 8299254]⟩
theorem band2_9_ok : band2_9.check layer2 = true := by decide +kernel
def test2_18 : RawTrial := ⟨361,⟨6114996379033573,999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨5167853944634783,999999999999999999⟩,⟨110803324099723,39999999999999999⟩,⟨1777061781121070191416049990505,47,0⟩,⟨1696717587096070912882745100067,0,64⟩,⟨1804828371746234781472796813702,32,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2504560751625454095915352739384,0,1⟩⟩
def test2_19 : RawTrial := ⟨3902,⟨5657390294287851,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨13113671376326923,499999999999999999999999999⟩,⟨5125576627370579,999999999999999999⟩,⟨1644078172692737742662429989715,48,0⟩,⟨2311497887910272112075762866990,0,92⟩,⟨1335813517674032542117213432399,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2237688347241641901605275504542,0,1⟩⟩
def test2_20 : RawTrial := ⟨13074,⟨4221190325897047,24999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨4298563336171789,499999999999999999999999999999999999999⟩,⟨14939,3906249⟩,⟨2453416158025862983950969040667,47,0⟩,⟨1666181687995417956120675220434,0,133⟩,⟨1594720626471117709626880773088,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1753673261924083265451254164104,0,1⟩⟩
def band2_10 : RawBand := ⟨1953340738178965900195347,-2167252938396610,0,8299253,10031178,[⟨test2_18,138434460455074079062,361,90077635029,13366496987581256,-17896013146123474,9150668316639076,1654926621157347715062⟩,⟨test2_19,1570942935708904117897,3902,3955763403,13616386266433935,-25651751688531973,8184042986289589,17978880228765165675933⟩,⟨test2_20,5618941851457978258413,13074,1436526461,13497466768284087,-37325161387863291,7693033839213389,60435241971688210433745⟩],[8338446, 8386553, 8445644, 8518292, 8607702, 8717884, 8853873, 9022026, 9230407, 9489313, 9811974, 10215507, 10722211, 11361325, 12171408, 13203517, 14525395, 16226849, 18426512, 21280189, 24991227, 29823817, 36120740, 44327301, 55023063, 68963115, 87131535, 110810895, 141672801, 181895900, 234319678, 302644908, 391694901, 507755999, 659021351, 856169293, 1073741824],[26472, 35109, 40868, 45300, 48991, 52232, 55192, 57982, 60681, 63353, 66053, 68833, 71745, 74846, 78202, 81890, 86003, 90659, 96005, 102229, 109570, 118334, 128905, 141754, 157436, 176563, 199734, 227430, 259889, 297018, 338402, 383417, 431380, 481669, 533782, 587347, 642117, 697958, 754853, 812903, 872339, 933537, 997039, 1063583, 1134154, 1210057, 1293033, 1385436, 1490507, 1612804, 1758883, 1938383, 2165745, 2462830, 2862502, 3411956, 4170338, 5185716, 6431529, 7731122, 8809870, 9510774, 9884196, 10031178]⟩
theorem band2_10_ok : band2_10.check layer2 = true := by decide +kernel
def test2_21 : RawTrial := ⟨304,⟨7261558200102367,999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2179269747744247,499999999999999999⟩,⟨1644736842105263,499999999999999999⟩,⟨2110260865081270491451951434828,47,0⟩,⟨1431002248762429012957974555142,0,64⟩,⟨2143233691393313294076656455780,32,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2509378222767126598144750356677,0,1⟩⟩
def test2_22 : RawTrial := ⟨3292,⟨52388216054809,78124⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨17449797578889,781249999999999999999999⟩,⟨3037667071688943,499999999999999999⟩,⟨1948722062529484549894694741722,48,0⟩,⟨1968518824206748682186624899602,0,92⟩,⟨1583336678166389371726499988310,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2279531225588649631580944361999,0,1⟩⟩
def band2_11 : RawBand := ⟨1916617882048372389553650,-2269292328460156,0,10031177,12042734,[⟨test2_21,117127293642819449268,304,106805558306,13436282378653720,-17965177322064637,9220453707701055,1393541880311247927248⟩,⟨test2_22,1325262212161326111202,3292,4857824692,13685417847461935,-25716974376531366,8253074567205377,15170891878141564807726⟩,⟨test2_20,5618941851457978258413,13074,1526389125,13497466768284087,-37325161387863291,7693033839213389,60435241971688210433745⟩],[10074288, 10126778, 10190727, 10268696, 10363844, 10480084, 10622275, 10796480, 11010298, 11273302, 11597620, 11998712, 12496406, 13116288, 13891560, 14865513, 16094769, 17653473, 19638593, 22176479, 25430882, 29612837, 34993238, 41919406, 50837140, 62319610, 77104527, 96141710, 120654146, 152216564, 192856597, 245185044, 312563590, 399320770, 511030042, 654867835, 840074582, 1073741824],[25975, 34430, 40051, 44361, 47936, 51059, 53896, 56553, 59107, 61617, 64133, 66700, 69364, 72173, 75179, 78443, 82038, 86052, 90595, 95805, 101855, 108965, 117409, 127529, 139734, 154498, 172327, 193707, 219013, 248422, 281857, 319011, 359447, 402720, 448471, 496455, 546528, 598616, 652680, 708701, 766673, 826616, 888594, 952745, 1019309, 1088663, 1161362, 1238186, 1320204, 1408871, 1506164, 1614794, 1738533, 1882728, 2055118, 2267153, 2536098, 2888301, 3363770, 4020749, 4933700, 6165696, 7687982, 9280109, 10594210, 11435656, 11875040, 12042734]⟩
theorem band2_11_ok : band2_11.check layer2 = true := by decide +kernel
def test2_23 : RawTrial := ⟨257,⟨1717909488584529,199999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨369122471875627,99999999999999999⟩,⟨9727626459143969,2499999999999999999⟩,⟨2496184058306250192433078296177,47,0⟩,⟨2423816913300989575362034599148,0,65⟩,⟨2535186934512433260700433074219,32,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2513364486493533068750794246435,0,1⟩⟩
def test2_24 : RawTrial := ⟨2778,⟨3973206790552771,4999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨19058439625554437,999999999999999999999999999⟩,⟨3599712023038157,499999999999999999⟩,⟨2309284747965105472834514565501,48,0⟩,⟨1679679994912062007654933760096,0,92⟩,⟨1876293860082831270539851091873,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2316023266526621294702622803470,0,1⟩⟩
def band2_12 : RawBand := ⟨1875638276581514176429413,-2369463607626277,0,12042733,14360134,[⟨test2_23,99480967798993935303,257,125895414345,13504484599872829,-18032659600153351,9288655928911518,1177927374698052059079⟩,⟨test2_24,1119104651379083468419,2778,5978847010,13754356061622477,-25781410783685790,8322012781271365,12804752105811435138439⟩,⟨test2_20,5618941851457978258413,13074,1615002946,13497466768284087,-37325161387863291,7693033839213389,60435241971688210433745⟩],[12090742, 12148766, 12218933, 12303840, 12406665, 12531306, 12682561, 12866355, 13090035, 13362753, 13695966, 14104094, 14605386, 15223066, 15986850, 16934943, 18116650, 19595744, 21454748, 23800253, 26769415, 30537831, 35329192, 41427508, 49193053, 59083337, 71680249, 87724607, 108159899, 134187814, 167338911, 209562624, 263341900, 331839203, 419082485, 530202046, 671732220, 851995622, 1073741824],[25419, 33684, 39170, 43369, 46844, 49872, 52614, 55175, 57627, 60027, 62422, 64854, 67365, 69996, 72794, 75812, 79111, 82766, 86868, 91529, 96889, 103124, 110453, 119145, 129524, 141966, 156882, 174679, 195698, 220139, 247999, 279063, 312970, 349323, 387798, 428206, 470509, 514792, 561230, 610046, 661480, 715762, 773094, 833641, 897537, 964896, 1035842, 1110546, 1189274, 1272443, 1360686, 1454930, 1556495, 1667236, 1789744, 1927653, 2086121, 2272590, 2498014, 2778842, 3140201, 3620728, 4278828, 5196757, 6468420, 8138147, 10071239, 11887236, 13201345, 13947115, 14304336, 14360134]⟩
theorem band2_12_ok : band2_12.check layer2 = true := by decide +kernel
def test2_25 : RawTrial := ⟨218,⟨40504838400571,3999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨31375120967211023,9999999999999999999⟩,⟨1146789,249999999⟩,⟨1471374559901056685469946446370,48,0⟩,⟨2060225389984227824718733185528,0,65⟩,⟨1494364775592166287806930429673,33,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2516681864580992275143843658606,0,1⟩⟩
def test2_26 : RawTrial := ⟨1977,⟨223319544039567,199999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨13957948459669059,999999999999999999999999999⟩,⟨5058168942842691,499999999999999999⟩,⟨1622456507295665902507594498371,49,0⟩,⟨2460315456915345848779853757002,0,93⟩,⟨1318245913358320189707506961916,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2375279875386056853455686282347,0,1⟩⟩
def test2_27 : RawTrial := ⟨11481,⟨19227538479497603,99999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨3824900474787173,499999999999999999999999999999999999999⟩,⟨4355021,999999999⟩,⟨1396915018201879288040784233808,48,0⟩,⟨1482583512465122823784217938492,0,133⟩,⟨1815989674718050194067158464905,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1822125771988100685934468019236,0,1⟩⟩
def band2_13 : RawBand := ⟨1892710357525954610313110,-2460309875127323,0,14360133,17007957,[⟨test2_25,84773642495322099059,218,146662270779,13571318084759424,-18098659444258810,9355489410542278,998942056329855530103⟩,⟨test2_26,798968644733898163635,1977,7702618944,13892485326353394,-25907889621279073,8460142045854934,9116822738862093735827⟩,⟨test2_27,4892142178069639490310,11481,2115484321,13550229896221185,-37372570880961174,7745796969415768,53051410873698911896934⟩],[14411939, 14474217, 14549121, 14639260, 14747807, 14878624, 15036430, 15227004, 15457450, 15736537, 16075134, 16486774, 16988396, 17601308, 18352450, 19276047, 20415756, 21827444, 23582716, 25773343, 28516698, 31962338, 36299932, 41768943, 48670820, 57384780, 68388346, 82283700, 99830943, 121989858, 149972460, 185309300, 229933180, 286284869, 357446608, 447310694, 560792379, 704098714, 885068053, 1073741824],[25651, 33826, 39183, 43236, 46555, 49418, 51986, 54362, 56617, 58804, 60968, 63147, 65378, 67698, 70147, 72770, 75619, 78758, 82264, 86234, 90792, 96095, 102347, 109808, 118811, 129769, 143177, 159590, 179554, 203484, 231502, 263299, 298130, 334995, 372913, 411148, 449289, 487218, 525031, 562960, 601327, 640509, 680926, 723037, 767343, 814391, 864784, 919190, 978350, 1043093, 1114346, 1193156, 1280716, 1378411, 1487890, 1611184, 1750894, 1910488, 2094762, 2310572, 2567993, 2882188, 3276436, 3786942, 4469893, 5409341, 6716854, 8494102, 10711638, 13044781, 14960646, 16164331, 16775195, 17007957]⟩
theorem band2_13_ok : band2_13.check layer2 = true := by decide +kernel
def test2_28 : RawTrial := ⟨183,⟨6031458177134207,499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨264061224212121,99999999999999999⟩,⟨273224043715847,49999999999999999⟩,⟨1752784980832530884747629460146,48,0⟩,⟨1733939573334779036975090430860,0,65⟩,⟨1780172246305613120577310042139,33,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2519666463589180697816106033491,0,1⟩⟩
def band2_14 : RawBand := ⟨1882793631927053679884311,-2534078559421925,0,17007956,20008109,[⟨test2_28,71514184894626912822,183,172875445049,13642386146466150,-18168675938084472,9426557475491226,838248578343229257422⟩,⟨test2_26,798968644733898163635,1977,8920787617,13892485326353394,-25907889621279073,8460142045854934,9116822738862093735827⟩,⟨test2_17,5131507102832879479467,12009,1949589690,13531971288553036,-37356245124935323,7727538331023080,55497805231229812905803⟩],[17069114, 17142145, 17229394, 17333686, 17458431, 17607753, 17786655, 18001221, 18258877, 18568718, 18941931, 19392334, 19937078, 20597551, 21400558, 22379848, 23578090, 25049415, 26862645, 29105340, 31888780, 35353997, 39678994, 45087407, 51859132, 60343761, 70977931, 84307672, 101016710, 121961840, 148217011, 181128433, 222383609, 274097860, 338922787, 420182228, 522042687, 649726965, 809781956, 1010414332, 1073741824],[25516, 33706, 39095, 43188, 46549, 49457, 52072, 54497, 56803, 59044, 61265, 63505, 65801, 68191, 70716, 73421, 76359, 79594, 83204, 87285, 91959, 97379, 103741, 111291, 120335, 131248, 144464, 160454, 179666, 202426, 228825, 258635, 291327, 326201, 362585, 399985, 438154, 477077, 516924, 558002, 600714, 645537, 693006, 743701, 798238, 857254, 921387, 991252, 1067410, 1150341, 1240425, 1337942, 1443100, 1556097, 1677216, 1806949, 1946148, 2096201, 2259248, 2438465, 2638473, 2865956, 3130638, 3446845, 3836034, 4330821, 4981120, 5862231, 7080910, 8763322, 10985403, 13611742, 16173957, 18120319, 19277555, 19852130, 20008109]⟩
theorem band2_14_ok : band2_14.check layer2 = true := by decide +kernel
def test2_29 : RawTrial := ⟨169,⟨653110560009207,49999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2441860671366729,999999999999999999⟩,⟨147929,24999999⟩,⟨1897986179424492338389047225471,48,0⟩,⟨1603430743489771086290307048371,0,65⟩,⟨1927642136519888465543485821204,33,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2520862286261126916606509642413,0,1⟩⟩
def test2_30 : RawTrial := ⟨2195,⟨2514252497529749,2499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2298390200121143,999999999999999999999999999999999999999⟩,⟨22779043,999999999⟩,⟨1826649473502331618096124554602,50,0⟩,⟨1781774683222640262128989501758,0,135⟩,⟨2374644347122339666629418263092,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2358854360909211418302853583015,0,1⟩⟩
def test2_31 : RawTrial := ⟨14532,⟨1898838505394233,12499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨591566842446159,62499999999999999999999999999999999999⟩,⟨3440683,999999999⟩,⟨2207264559951328195392871639393,47,0⟩,⟨1834394913881840373142091409607,0,133⟩,⟨1434721819725695835034661148353,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1695379808875099286408901008144,0,1⟩⟩
def band2_15 : RawBand := ⟨1711884777158132591726365,-2684765532066454,0,20008108,23378692,[⟨test2_29,66191589478727852135,169,197056118504,13674705232688833,-18200452093281498,9458876545468032,773951033948971625479⟩,⟨test2_30,909803415231377686992,2195,9106217301,14222098155959204,-37860873237719569,8417665200774080,10144451642886292600664⟩,⟨test2_31,6296379021187603287696,14532,1517978065,13454532711555920,-37286104333108545,7650099710145870,67201329949706464911228⟩],[20073677, 20151905, 20245270, 20356752, 20489935, 20649143, 20839599, 21067630, 21340920, 21668829, 22062799, 22536866, 23108314, 23798512, 24633988, 25647799, 26881282, 28386275, 30227904, 32488046, 35269561, 38701390, 42944638, 48199839, 54715765, 62800384, 72834770, 85290830, 100753625, 119949102, 143778349, 173359955, 210082535, 255669914, 312262047, 382515472, 469728012, 577993584, 712394371, 879239391, 1073741824],[23200, 30808, 35880, 39773, 42999, 45811, 48357, 50730, 52997, 55208, 57405, 59624, 61899, 64265, 66758, 69419, 72293, 75433, 78901, 82772, 87136, 92101, 97795, 104370, 112000, 120879, 131211, 143190, 156978, 172669, 190263, 209653, 230642, 252983, 276432, 300803, 325998, 352018, 378964, 407027, 436482, 467684, 501065, 537137, 576497, 619823, 667868, 721441, 781365, 848416, 923234, 1006227, 1097483, 1196732, 1303378, 1416623, 1535658, 1659874, 1789050, 1923499, 2064176, 2212785, 2371930, 2545360, 2738393, 2958617, 3217071, 3530226, 3923359, 4436308, 5133120, 6116964, 7547449, 9637414, 12550957, 16095013, 19452387, 21745689, 22904892, 23378692]⟩
theorem band2_15_ok : band2_15.check layer2 = true := by decide +kernel
def test2_32 : RawTrial := ⟨141,⟨3914031370267943,249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨5110954336252627,2499999999999999999⟩,⟨14184397163120567,1999999999999999999⟩,⟨2274891145335837851017676573137,48,0⟩,⟨1342428977609599268120402687605,0,65⟩,⟨2310436319629284456301681286804,33,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2523257340033496945315814703258,0,1⟩⟩
def test2_33 : RawTrial := ⟨1948,⟨1416525726919353,1249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1093695551299933,499999999999999999999999999999999999999⟩,⟨25667351,999999999⟩,⟨2058262640372975500334723486087,50,0⟩,⟨1695725159597997247571257202243,0,135⟩,⟨1337870724165894129281172999312,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2377482176140792680377086772864,0,1⟩⟩
def test2_34 : RawTrial := ⟨13348,⟨1653816071944201,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2190026713667961,249999999999999999999999999999999999999⟩,⟨93647,24999999⟩,⟨2403054326664351601283306255348,47,0⟩,⟨1697768357082787051367434128858,0,133⟩,⟨1561985126840818687333425625158,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1742414328584953433722029709659,0,1⟩⟩
def band2_16 : RawBand := ⟨1815707922472983220384580,-2726669946021879,0,23378691,27132800,[⟨test2_32,55508536258722827494,141,229649669019,13748262532770449,-18272598711676201,9532433861787799,645315780214789093014⟩,⟨test2_33,808474271964467189357,1948,10851212969,14270575823563561,-37880974083916859,8466142865384841,9004357115520369723833⟩,⟨test2_34,5745354472485696835850,13348,1672247359,13489044275342115,-37317535131800155,7684611266534723,61706185789050123758454⟩],[23458670, 23553690, 23666625, 23800915, 23960685, 24150891, 24377500, 24647713, 24970247, 25355685, 25816916, 26369700, 27033379, 27831786, 28794409, 29957872, 31367826, 33081338, 35169891, 37723107, 40853293, 44700916, 49441119, 55291459, 62521207, 71462800, 82526288, 96217720, 113162345, 134133447, 160087879, 192209827, 231964871, 281166853, 342060636, 417424528, 510697041, 626133776, 769001589, 945818889, 1073741824],[24607, 32626, 37954, 42032, 45405, 48341, 50997, 53472, 55836, 58143, 60437, 62758, 65143, 67629, 70258, 73075, 76132, 79490, 83224, 87424, 92200, 97688, 104054, 111498, 120257, 130602, 142827, 157224, 174043, 193444, 215451, 239937, 266656, 295320, 325688, 357642, 391228, 426668, 464355, 504850, 548878, 597330, 651264, 711886, 780508, 858452, 946890, 1046618, 1157804, 1279796, 1411094, 1549562, 1692834, 1838776, 1985848, 2133277, 2281072, 2429948, 2581249, 2736909, 2899486, 3072293, 3259646, 3467282, 3703032, 3977896, 4307790, 4716409, 5239967, 5934959, 6890205, 8242485, 10184825, 12923725, 16490439, 20406827, 23712633, 25785785, 26806344, 27132800]⟩
theorem band2_16_ok : band2_16.check layer2 = true := by decide +kernel
def test2_35 : RawTrial := ⟨124,⟨8901264890448063,499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨9015387842107121,4999999999999999999⟩,⟨2016129,249999999⟩,⟨1293385670807252909741825941378,49,0⟩,⟨2367956566895780622992855104572,0,66⟩,⟨1313594843004920635071174886989,34,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2524713701482760124167129313403,0,1⟩⟩
def test2_36 : RawTrial := ⟨1701,⟨202777198415557,156249⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1044732787978801,499999999999999999999999999999999999999⟩,⟨14697237,499999999⟩,⟨2357140309010258933507630795597,50,0⟩,⟨1619810624196987600314242057284,0,135⟩,⟨1532141193641126187452206919225,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2396406540012882949851088926375,0,1⟩⟩
def test2_37 : RawTrial := ⟨13152,⟨335692471537579,1999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨8643531299967497,999999999999999999999999999999999999999⟩,⟨3801703,999999999⟩,⟨2438865858714866860565087306822,47,0⟩,⟨1675175220803762992977434693023,0,133⟩,⟨1585262885585468389912804714541,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1750453376621748145545348696192,0,1⟩⟩
def band2_17 : RawBand := ⟨1763136112438073283746517,-2817944679013923,0,27132799,31489736,[⟨test2_35,48994054550331029695,124,262850287255,13800435332406636,-18323602862386735,9584606667918179,567185962643256220555⟩,⟨test2_36,707193759632396239840,1701,12475305760,14325635299018435,-37899573163656035,8521202336522289,7864098777588498724080⟩,⟨test2_37,5654885808680602270106,13152,1793163164,13495051273799910,-37322975374406649,7690618333048383,60797015780792690255478⟩],[27218522, 27319920, 27439901, 27581929, 27750134, 27949452, 28185791, 28466238, 28799316, 29195301, 29666621, 30228354, 30898858, 31700562, 32660975, 33813954, 35201315, 36874859, 38898906, 41353436, 44337937, 47976049, 52421102, 57862655, 64534238, 72722653, 82779413, 95135102, 110317493, 128974183, 151900490, 180073576, 214694195, 257237892, 309517899, 373762412, 452709560, 549724105, 668940848, 815440859, 995468032, 1073741824],[23894, 31630, 36748, 40651, 43868, 46660, 49177, 51515, 53742, 55909, 58058, 60226, 62448, 64759, 67196, 69801, 72621, 75713, 79145, 83000, 87379, 92409, 98243, 105071, 113119, 122650, 133953, 147321, 163008, 181170, 201804, 224711, 249517, 275750, 302951, 330767, 359001, 387617, 416721, 446536, 477382, 509669, 543898, 580670, 620703, 664855, 714144, 769768, 833104, 905682, 989107, 1084907, 1194300, 1317907, 1455488, 1605819, 1766833, 1936026, 2111010, 2290011, 2472187, 2657737, 2847902, 3044943, 3252197, 3474269, 3717429, 3990312, 4305091, 4679422, 5139695, 5726509, 6503859, 7573948, 9097969, 11312302, 14489699, 18718331, 23452863, 27472623, 29953383, 31133587, 31489736]⟩
theorem band2_17_ok : band2_17.check layer2 = true := by decide +kernel
def test2_38 : RawTrial := ⟨101,⟨218565712161497,9999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨7383262545797349,4999999999999999999⟩,⟨9900990099009901,999999999999999999⟩,⟨1587919066793827454526647588376,49,0⟩,⟨1939267099389727570855622172693,0,66⟩,⟨1612730302286267959424303026195,34,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2526686750827430421655219058044,0,1⟩⟩
def test2_39 : RawTrial := ⟨1435,⟨3076674136349993,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨251049522177503,1249999999999999999999999999999999999999⟩,⟨17421603,499999999⟩,⟨1397036826679533509147785437203,51,0⟩,⟨2491141469447274637670323971983,0,139⟩,⟨1452918286743478452961012404089,28,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2511856391405417779476476522340,0,1⟩⟩
def band2_18 : RawBand := ⟨1712051444291194514947727,-2978883398912420,0,31489735,36546302,[⟨test2_38,40139363240800067010,101,307798032332,13883747661369248,-18404704556113709,9667918990379240,461438128075228204498⟩,⟨test2_39,598117228408048255722,1435,17372357759,14394690234477820,-38850682233097466,7936692613827530,6504927916180831383954⟩,⟨test2_37,5654885808680602270106,13152,1864865156,13495051273799910,-37322975374406649,7690618333048383,60797015780792690255478⟩],[31582370, 31691109, 31818793, 31968778, 32145035, 32352271, 32596073, 32883087, 33221235, 33619985, 34090684, 34646970, 35305288, 36085537, 37011884, 38113784, 39427272, 40996584, 42876192, 45133343, 47851199, 51132679, 55105094, 59925661, 65787997, 72929726, 81641480, 92277759, 105270379, 121145351, 140544034, 164249280, 193217342, 228616654, 271875031, 324737279, 389335571, 468275447, 564740908, 682622841, 826675956, 1002710565, 1073741824],[23202, 30686, 35625, 39385, 42479, 45160, 47573, 49812, 51942, 54012, 56063, 58130, 60246, 62445, 64763, 67239, 69918, 72855, 76114, 79775, 83936, 88718, 94271, 100779, 108464, 117585, 128431, 141294, 156427, 173978, 193920, 216007, 239789, 264700, 290184, 315802, 341286, 366536, 391593, 416603, 441787, 467429, 493868, 521503, 550808, 582350, 616822, 655080, 698194, 747513, 804734, 871979, 951846, 1047399, 1162015, 1298985, 1460800, 1648173, 1859161, 2088983, 2330955, 2578245, 2825529, 3069819, 3310424, 3548483, 3786471, 4027882, 4277135, 4539704, 4822470, 5134335, 5487213, 5897588, 6388985, 6995927, 7770253, 8790940, 10178066, 12107591, 14808601, 18486979, 23086163, 27961194, 32028412, 34641155, 35998138, 36546302]⟩
theorem band2_18_ok : band2_18.check layer2 = true := by decide +kernel
def test2_40 : RawTrial := ⟨85,⟨1298537466371247,49999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2499251925340657,1999999999999999999⟩,⟨11764705882352941,999999999999999999⟩,⟨1886821479366783180483696405732,49,0⟩,⟨1641116309299600726077729876239,0,66⟩,⟨1916303065055676318100381803646,34,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2528061126714998820638849301624,0,1⟩⟩
def test2_41 : RawTrial := ⟨1119,⟨1972755757668561,999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2130517316275277,249999999999999999999999999⟩,⟨17873101,999999999⟩,⟨1433242411961907124268805404730,50,0⟩,⟨1502153328507747066479682972246,0,93⟩,⟨2329018918406122754222434333820,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2442211587647387615734024698546,0,1⟩⟩
def band2_19 : RawBand := ⟨1922370932709542686344807,-2880434392449597,0,36546301,42539392,[⟨test2_40,33946353716327798680,85,357289371282,13953784418932583,-18472493310039841,9737955747939632,387839965971134725480⟩,⟨test2_41,456384565520070809744,1119,19165326685,14123605228028274,-26108246669873633,8691261946986203,5164312108724515630280⟩,⟨test2_14,4402307142118704374513,10390,2539493417,13590777099522624,-37408506836504441,7786344186250226,47999394242714829934181⟩],[36643229, 36756434, 36888690, 37043257, 37223972, 37435358, 37682755, 37972479, 38312017, 38710265, 39177819, 39727337, 40373989, 41136015, 42035425, 43098877, 44358781, 45854691, 47635052, 49759389, 52301043, 55350552, 59019788, 63446957, 68802547, 75296319, 83185468, 92784195, 104475149, 118723465, 136094337, 157275082, 183102512, 214596383, 252999962, 299829237, 356932796, 426564803, 511473984, 615012132, 741266418, 895220734, 1073741824],[26052, 34178, 39411, 43303, 46434, 49086, 51420, 53537, 55504, 57371, 59177, 60952, 62725, 64520, 66364, 68282, 70304, 72462, 74794, 77346, 80175, 83352, 86966, 91133, 96002, 101769, 108690, 117100, 127432, 140230, 156142, 175872, 200048, 229002, 262510, 299661, 339020, 379058, 418575, 456887, 493773, 529331, 563841, 597675, 631251, 665015, 699439, 735029, 772343, 812012, 854765, 901463, 953134, 1011018, 1076610, 1151706, 1238426, 1339205, 1456709, 1593637, 1752366, 1934448, 2140042, 2367503, 2613387, 2873015, 3141451, 3414511, 3689447, 3965191, 4242274, 4522623, 4809391, 5106916, 5420854, 5758519, 6129499, 6546650, 7027669, 7597566, 8292572, 9166285, 10299084, 11811413, 13878301, 16730514, 20596961, 25506265, 30957955, 35884467, 39374414, 41361844, 42335899, 42539392]⟩
theorem band2_19_ok : band2_19.check layer2 = true := by decide +kernel
def test2_42 : RawTrial := ⟨78,⟨3537682200049871,124999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨718952002999987,624999999999999999⟩,⟨12820513,999999999⟩,⟨2056151640916591451195943578657,49,0⟩,⟨1510703385458602596673260252515,0,66⟩,⟨2088278981143794217754179142420,34,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2528662886437597894008489106973,0,1⟩⟩
def test2_43 : RawTrial := ⟨713,⟨1548046067904011,499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨5990520611874609,999999999999999999999999999⟩,⟨14025245441795231,499999999999999999⟩,⟨2249366420002476409306181711338,50,0⟩,⟨2111853400082625791384337721126,0,94⟩,⟨1827610216842307908681940194939,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2475215768246540373116431581730,0,1⟩⟩
def test2_44 : RawTrial := ⟨2831,⟨779764638937167,4999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨654358093392163,2499999999999999999999999999999999999999⟩,⟨4415401,249999999⟩,⟨1416282485958987570965689200291,50,0⟩,⟨1623283892535273244743836132144,0,138⟩,⟨1472933767622264218098326778604,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2489445658715399265585653772612,0,1⟩⟩
def band2_20 : RawBand := ⟨1856047123004217130500092,-3069061685558074,0,42539391,49489734,[⟨test2_42,31226788816254967744,78,401830912691,13988684145925231,-18506117483949973,9772855469245836,355630329948414139668⟩,⟨test2_43,293538807422291056477,713,18926309839,14306630405948461,-26251382997800867,8874287125217484,3292338949558175612797⟩,⟨test2_44,1171196568198617321094,2831,5542679944,14118771291408494,-38743128286135986,7660773669492010,12828011700126203095934⟩,⟨test2_20,5618941851457978258413,13074,1612990922,13497466768284087,-37325161387863291,7693033839213389,60435241971688210433745⟩],[42649559, 42777770, 42927019, 43100811, 43303253, 43539163, 43814203, 44135036, 44509515, 44946919, 45458231, 46056486, 46757194, 47578860, 48543630, 49678090, 51014253, 52590791, 54454552, 56662444, 59283744, 62402918, 66123035, 70569840, 75896571, 82289579, 89974859, 99225650, 110371409, 123808630, 140014150, 159561625, 183141825, 211587295, 245902033, 287297095, 337233402, 397473310, 470142812, 557806566, 663558409, 791130545, 945025261, 1073741824],[25154, 33213, 38482, 42448, 45670, 48422, 50861, 53086, 55164, 57145, 59067, 60961, 62854, 64772, 66741, 68785, 70933, 73215, 75667, 78329, 81252, 84494, 88129, 92246, 96957, 102400, 108745, 116202, 125022, 135501, 147970, 162775, 180241, 200618, 224023, 250406, 279560, 311180, 344956, 380657, 418179, 457558, 498954, 542625, 588899, 638145, 690746, 747071, 807451, 872156, 941377, 1015219, 1093707, 1176801, 1264425, 1356503, 1452997, 1553939, 1659461, 1769815, 1885387, 2006710, 2134470, 2269517, 2412874, 2565752, 2729575, 2906004, 3096982, 3304796, 3532162, 3782357, 4059414, 4368417, 4715950, 5110787, 5564966, 6095492, 6727084, 7496698, 8461099, 9709571, 11384612, 13711956, 17028317, 21745361, 28080310, 35420879, 42031708, 46395923, 48589469, 49489734]⟩
theorem band2_20_ok : band2_20.check layer2 = true := by decide +kernel
def test2_45 : RawTrial := ⟨60,⟨1839594744025933,49999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1790151168620009,1999999999999999999⟩,⟨8333333333333333,499999999999999999⟩,⟨1336498547884804719430154590273,50,0⟩,⟨2350980506723904914303274732992,0,67⟩,⟨1357381337732398254125571747474,35,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2530211584839352933423239473289,0,1⟩⟩
def test2_46 : RawTrial := ⟨601,⟨3673067708537637,4999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1327030631914333,2499999999999999999999999999⟩,⟨6655574043261231,199999999999999999⟩,⟨1334274756623765107909849774575,51,0⟩,⟨1497028700426140638871129339534,0,97⟩,⟨1734557185972078037094235044100,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2525438614315234053885023434797,0,1⟩⟩
def test2_47 : RawTrial := ⟨2979,⟨14820501462444577,99999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨13479433958011007,49999999999999999999999999999999999999999⟩,⟨4196039,249999999⟩,⟨1345920007288322000263917036369,50,0⟩,⟨1671939893881528953729071151091,0,138⟩,⟨1399756796756109573116442601066,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2487093158892924213654024946326,0,1⟩⟩
def test2_48 : RawTrial := ⟨13757,⟨1002904745234753,6249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2250916665119353,249999999999999999999999999999999999999⟩,⟨3634513,999999999⟩,⟨2331610246448853815774929594126,47,0⟩,⟨1744971905876646138457764085998,0,133⟩,⟨1515546810855138757814604094710,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1725874518094119916341314708300,0,1⟩⟩
def band2_21 : RawBand := ⟨1815612156256002233526939,-3181133091444969,0,49489733,57859997,[⟨test2_45,24199779536284446173,60,481522050966,14095225690580131,-18607999561292877,9879397019582581,272770822727821780905⟩,⟨test2_46,248389132459948811827,601,29895831572,14376024426413387,-27235534304476620,8290116489671795,2719893830748088092307⟩,⟨test2_47,1232159722170008076459,2979,5513286629,14098078270027896,-38731135298318948,7640080649871868,13498558196288811265139⟩,⟨test2_48,5934821505177302815165,13757,1497588841,13476788118089127,-37306398805816216,7672355197874846,63603834690801108373037⟩],[49616153, 49762224, 49931047, 50126227, 50351959, 50613133, 50915456, 51265599, 51671374, 52141950, 52688111, 53322569, 54060354, 54919285, 55920553, 57089443, 58456225, 60057267, 61936410, 64146681, 66752417, 69831885, 73480496, 77814714, 82976755, 89140165, 96516353, 105362153, 115988556, 128770853, 144160666, 162700574, 185042245, 211968951, 244423215, 283540239, 330687976, 387515144, 456008931, 538564494, 638068716, 758001157, 902555732, 1073741824],[24606, 32540, 37749, 41685, 44893, 47642, 50085, 52320, 54414, 56415, 58361, 60283, 62209, 64165, 66177, 68270, 70473, 72818, 75341, 78084, 81097, 84441, 88190, 92433, 97281, 102869, 109362, 116956, 125884, 136409, 148816, 163389, 180376, 199950, 222170, 246967, 274165, 303536, 334868, 368022, 402965, 439775, 478629, 519786, 563562, 610308, 660387, 714151, 771919, 833958, 900472, 971599, 1047423, 1127996, 1213370, 1303637, 1398970, 1499656, 1606129, 1718994, 1839046, 1967284, 2104920, 2253383, 2414314, 2589549, 2781080, 2990998, 3221403, 3474297, 3751469, 4054396, 4384209, 4741751, 5127771, 5543246, 5989834, 6470420, 6989762, 7555262, 8177960, 8873924, 9666316, 10588554, 11689211, 13039509, 14744298, 16956312, 19888654, 23805682, 28941235, 35270251, 42180855, 48475764, 53109408, 55914824, 57389866, 57859997]⟩
theorem band2_21_ok : band2_21.check layer2 = true := by decide +kernel
def test2_49 : RawTrial := ⟨56,⟨9854971842996069,249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨8383845583730089,9999999999999999999⟩,⟨17857143,999999999⟩,⟨1431962741332278381394858595128,50,0⟩,⟨2202077442870589782179031587383,0,67⟩,⟨1454337147567791356826470271556,35,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2530555997695315677861720289401,0,1⟩⟩
def test2_50 : RawTrial := ⟨507,⟨217703520003069,249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨4747748703114093,9999999999999999999999999999⟩,⟨1972386587771203,49999999999999999⟩,⟨1581655086254206706871847600906,51,0⟩,⟨1338988697781547110531417362772,0,97⟩,⟨2056151614491652055252219309009,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2526978680653694387166811444030,0,1⟩⟩
def test2_51 : RawTrial := ⟨2389,⟨18480650421357217,99999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2391710879319187,9999999999999999999999999999999999999999⟩,⟨20929259,999999999⟩,⟨1678315455708298875375180498124,50,0⟩,⟨1483295532371996094136992009951,0,138⟩,⟨1745448092073695119629747695798,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2496497934891863505902492063212,0,1⟩⟩
def band2_22 : RawBand := ⟨1784779079920034952971844,-3291597011976064,0,57859996,68269741,[⟨test2_49,22630571134434384635,56,546092551896,14123242495223415,-18634570058879423,9907413820976468,254349774646353830455⟩,⟨test2_50,210375597018078975114,507,29518691808,14445092543321331,-27280839981165668,8359184606493280,2294681308255267647666⟩,⟨test2_51,989450157761217965698,2389,7802539955,14187705881624747,-38779750787670976,7729708268828419,10825734710437321496658⟩,⟨test2_48,5934821505177302815165,13757,1565434309,13476788118089127,-37306398805816216,7672355197874846,63603834690801108373037⟩],[57993337, 58147280, 58325048, 58530382, 58767626, 59041833, 59358886, 59725641, 60150105, 60641642, 61211224, 61871734, 62638331, 63528897, 64564581, 65770463, 67176370, 68817879, 70737546, 72986420, 75625898, 78729989, 82388066, 86708184, 91821037, 97884635, 105089757, 113666258, 123890322, 136092850, 150669290, 168091413, 188921680, 213830901, 243619813, 279245106, 321850485, 372803604, 433740054, 506615886, 593770404, 698001255, 822654234, 971730683, 1073741824],[24188, 31977, 37082, 40930, 44058, 46730, 49097, 51254, 53265, 55178, 57029, 58848, 60660, 62488, 64355, 66283, 68296, 70420, 72685, 75123, 77774, 80684, 83908, 87514, 91582, 96210, 101517, 107646, 114764, 123064, 132762, 144084, 157248, 172436, 189759, 209231, 230757, 254153, 279188, 305645, 333372, 362314, 392525, 424169, 457510, 492905, 530797, 571711, 616246, 665063, 718866, 778369, 844244, 917060, 997207, 1084834, 1179810, 1281730, 1389974, 1503806, 1622495, 1745426, 1872180, 2002583, 2136718, 2274922, 2417769, 2566057, 2720795, 2883200, 3054703, 3236958, 3431865, 3641594, 3868619, 4115765, 4386266, 4683852, 5012871, 5378480, 5786939, 6246069, 6765970, 7360145, 8047262, 8853965, 9819412, 11002740, 12495476, 14442007, 17071490, 20738762, 25941601, 33188471, 42463218, 52368549, 60412634, 65249311, 67545911, 68269741]⟩
theorem band2_22_ok : band2_22.check layer2 = true := by decide +kernel
def test2_52 : RawTrial := ⟨43,⟨256687638701293,4999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨3271408702246383,4999999999999999999⟩,⟨5813953488372093,249999999999999999⟩,⟨1864881694722983396573166019711,50,0⟩,⟨1718518128150494140385199869197,0,67⟩,⟨1894020471239923565761065339007,35,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2531675987315061741336678736576,0,1⟩⟩
def test2_53 : RawTrial := ⟨428,⟨10315484545939811,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2145975621811121,4999999999999999999999999999⟩,⟨2336448598130841,49999999999999999⟩,⟨1873596095165614070175942078022,51,0⟩,⟨2420883903509976701137030963862,0,98⟩,⟨2435674926076481462342148330160,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2528274445115368990417269313019,0,1⟩⟩
def band2_23 : RawBand := ⟨1782580245925720951250489,-3350726875211318,0,68269740,81537517,[⟨test2_52,17507053525077141528,43,663594255222,14230509837955806,-18735253696405115,10014681166955128,194457342084496300800⟩,⟨test2_53,178319178605738190108,428,41742491485,14513877976850751,-27321825521100206,8427970039950038,1937211995548473232040⟩,⟨test2_51,989450157761217965698,2389,7894545509,14187705881624747,-38779750787670976,7729708268828419,10825734710437321496658⟩,⟨test2_48,5934821505177302815165,13757,1566533108,13476788118089127,-37306398805816216,7672355197874846,63603834690801108373037⟩],[68424023, 68601184, 68804664, 69038434, 69307085, 69615929, 69971120, 70379796, 70850253, 71392144, 72016728, 72737160, 73568848, 74529885, 75641572, 76929059, 78422133, 80156181, 82173382, 84524173, 87269056, 90480825, 94247295, 98674638, 103891425, 110053479, 117349631, 126008469, 136306141, 148575306, 163215395, 180704502, 201613477, 226623047, 256544941, 292347945, 335189585, 386454096, 447797553, 521201556, 609037293, 714142143, 839911332, 990407612, 1073741824],[24158, 31935, 37031, 40871, 43992, 46658, 49019, 51171, 53177, 55085, 56931, 58744, 60550, 62372, 64233, 66155, 68162, 70279, 72536, 74966, 77608, 80508, 83721, 87314, 91368, 95981, 101272, 107382, 114480, 122760, 132438, 143741, 156889, 172065, 189381, 208851, 230379, 253774, 278800, 305232, 332907, 361758, 391829, 423268, 456323, 491331, 528709, 568951, 612619, 660332, 712749, 770538, 834335, 904686, 981988, 1066434, 1157979, 1256345, 1361071, 1471604, 1587402, 1708041, 1833295, 1963189, 2098024, 2238382, 2385127, 2539401, 2702625, 2876503, 3063029, 3264494, 3483484, 3722859, 3985713, 4275290, 4594866, 4947592, 5336327, 5763491, 6231006, 6740384, 7293013, 7890660, 8536175, 9234367, 9993056, 10824363, 11746402, 12785696, 13980801, 15387913, 17089589, 19208023, 21923967, 25499094, 30287062, 36684631, 44918429, 54588729, 64290689, 72175200, 77323376, 80142779, 81522808, 81537517]⟩
theorem band2_23_ok : band2_23.check layer2 = true := by decide +kernel
def test2_54 : RawTrial := ⟨36,⟨6131982480086443,99999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1388259737461607,2499999999999999999⟩,⟨1736111111111111,62499999999999999⟩,⟨2227497579808007812256982401730,50,0⟩,⟨1458545686309993106093600090959,0,67⟩,⟨2262302229529401308466046352238,35,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2532279469379206670304917247160,0,1⟩⟩
def test2_55 : RawTrial := ⟨361,⟨2445998551613429,1999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨981092516172537,2499999999999999999999999999⟩,⟨27700831024930747,499999999999999999⟩,⟨2221327226401337498700323868867,51,0⟩,⟨2213548985474209434699256076728,0,98⟩,⟨1443862698341461003693004421960,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2529374426464089848762575911216,0,1⟩⟩
def test2_56 : RawTrial := ⟨2162,⟨2042103323618057,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2282992574221771,9999999999999999999999999999999999999999⟩,⟨11563367,499999999⟩,⟨1854530784499088557473580387251,50,0⟩,⟨1415870419398492935660924791301,0,138⟩,⟨1928712067446856311343812632121,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2500135357575077532331220558830,0,1⟩⟩
def band2_24 : RawBand := ⟨1765041005602440405239197,-3450049300986233,0,81537516,98729860,[⟨test2_54,14730490381730960911,36,791366262863,14302663064034619,-18801860384980686,10086834393032654,162189548390369534075⟩,⟨test2_55,151033688495693676456,361,49846233976,14583011597434806,-27358184374093082,8497103660472469,1633942715973952865864⟩,⟨test2_56,896261170785180681453,2162,9276171663,14228249623513476,-38798642496867100,7770252017354911,9797556733630100040017⟩,⟨test2_48,5934821505177302815165,13757,1599453226,13476788118089127,-37306398805816216,7672355197874846,63603834690801108373037⟩],[81713410, 81914770, 82145333, 82409400, 82711925, 83058621, 83456083, 83911935, 84435001, 85035512, 85725353, 86518352, 87430638, 88481065, 89691725, 91088579, 92702216, 94568790, 96731159, 99240291, 102156984, 105553975, 109518527, 114155580, 119591571, 125979028, 133502044, 142382716, 152888621, 165341412, 180126615, 197704839, 218624777, 243538645, 273220971, 308591728, 350744705, 400981777, 460853706, 532208414, 617248178, 718597645, 839384837, 983337700, 1073741824],[23920, 31618, 36662, 40462, 43550, 46187, 48522, 50649, 52631, 54516, 56338, 58127, 59908, 61704, 63536, 65427, 67400, 69480, 71694, 74075, 76661, 79496, 82632, 86134, 90078, 94557, 99684, 105592, 112439, 120407, 129696, 140517, 153071, 167523, 183970, 202411, 222738, 244749, 268191, 292817, 318437, 344952, 372366, 400786, 430417, 461551, 494566, 529926, 568183, 609983, 656066, 707261, 764465, 828607, 900579, 981143, 1070819, 1169778, 1277775, 1394152, 1517935, 1648002, 1783280, 1922915, 2066389, 2213570, 2364717, 2520458, 2681760, 2849909, 3026500, 3213442, 3412971, 3627671, 3860497, 4114782, 4394231, 4702874, 5044971, 5424862, 5846754, 6314485, 6831303, 7399758, 8021790, 8699101, 9433840, 10229573, 11092506, 12032944, 13067085, 14219401, 15526067, 17040195, 18840034, 21041835, 23819473, 27431918, 32252942, 38773478, 47487002, 58494432, 70822318, 82233235, 90601365, 95538127, 98029129, 98729860]⟩
theorem band2_24_ok : band2_24.check layer2 = true := by decide +kernel
def test2_57 : RawTrial := ⟨30,⟨1839594744025933,24999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨5882896303987527,12499999999999999999⟩,⟨3333333333333333,99999999999999999⟩,⟨1336498547884804639240241717185,51,0⟩,⟨2472296154861959055393901256660,0,68⟩,⟨1357381337713951510051862195858,36,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2532796968758079345316723798291,0,1⟩⟩
def test2_58 : RawTrial := ⟨304,⟨2904623280040947,1999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨36359069557954763,99999999999999999999999999999⟩,⟨1644736842105263,24999999999999999⟩,⟨1318913040675794057157469646767,52,0⟩,⟨2050840777146524006538569426611,0,98⟩,⟨1714586954059124049894416279104,30,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2530310985288648084751476002638,0,1⟩⟩
def test2_59 : RawTrial := ⟨1702,⟨1621264463007579,6249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨10449139806718349,49999999999999999999999999999999999999999⟩,⟨29377203,999999999⟩,⟨2355755349025027825713675704192,50,0⟩,⟨1296073244174699528668683064365,0,138⟩,⟨2449985596636619321565541539815,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2507538945202652893021457858890,0,1⟩⟩
def band2_25 : RawBand := ⟨1852836393052528970148178,-3521022802010792,0,98729859,121770721,[⟨test2_57,12338310530654450073,30,957619080942,14376700667290787,-18869042551960326,10160871996287719,134519016869474504749⟩,⟨test2_58,127731943047588323802,304,57002101363,14652796988507270,-27389187663948590,8566889051492506,1375848283825691453430⟩,⟨test2_59,707603768098845743991,1702,11623292449,14325396631267798,-38834542374187159,7867399019829391,7714185788802519910699⟩,⟨test2_17,5131507102832879479467,12009,1981134455,13531971288553036,-37356245124935323,7727538331023080,55497805231229812905803⟩],[98936947, 99173677, 99444348, 99753901, 100108017, 100513238, 100977101, 101508304, 102116897, 102814510, 103614625, 104532899, 105587553, 106799838, 108194599, 109800957, 111653138, 113791484, 116263685, 119126286, 122446536, 126304642, 130796527, 136037183, 142164734, 149345313, 157778869, 167706003, 179415914, 193255518, 209639841, 229063845, 252116036, 279494471, 312026065, 350690285, 396648241, 451277928, 516216234, 593408521, 685167154, 794240833, 923896944, 1073741824],[25110, 33062, 38222, 42080, 45194, 47837, 50165, 52276, 54235, 56091, 57880, 59632, 61372, 63124, 64910, 66752, 68674, 70703, 72867, 75201, 77745, 80548, 83670, 87184, 91181, 95776, 101111, 107364, 114755, 123550, 134064, 146646, 161655, 179403, 200080, 223672, 249913, 278311, 308256, 339162, 370587, 402284, 434198, 466432, 499211, 532856, 567768, 604423, 643380, 685287, 730900, 781096, 836887, 899424, 969984, 1049933, 1140650, 1243407, 1359208, 1488620, 1631634, 1787626, 1955449, 2133659, 2320805, 2515707, 2717652, 2926494, 3142665, 3367150, 3601434, 3847462, 4107602, 4384625, 4681680, 5002270, 5350202, 5729514, 6144356, 6598839, 7096851, 7641885, 8236923, 8884446, 9586638, 10345823, 11165160, 12049577, 13006939, 14049495, 15195738, 16472973, 17921103, 19598482, 21591211, 24028061, 27104168, 31116923, 36513018, 43923594, 54094360, 67480666, 83296528, 98751978, 110489662, 117425199, 120826316, 121770721]⟩
theorem band2_25_ok : band2_25.check layer2 = true := by decide +kernel
def test2_60 : RawTrial := ⟨23,⟨959788562100487,9999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨3722255170788977,9999999999999999999⟩,⟨43478261,999999999⟩,⟨1743258980731696195492840205655,51,0⟩,⟨1955354274203127242631000166784,0,68⟩,⟨1770497397012583796365736342139,36,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2533400985426705971877740760712,0,1⟩⟩
def test2_61 : RawTrial := ⟨195,⟨1132058304015959,499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨809608904842863,2499999999999999999999999999⟩,⟨51282051,499999999⟩,⟨2056151600821635014651800391954,52,0⟩,⟨1826646254460513175937038038539,0,98⟩,⟨1336498548475100775458337651599,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2532103881288349062785268394519,0,1⟩⟩
def test2_62 : RawTrial := ⟨1119,⟨1972755757668561,4999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨19776721566912171,99999999999999999999999999999999999999999⟩,⟨87271,1953124⟩,⟨1791552994904905687063935162561,51,0⟩,⟨2453032513153597192344110749483,0,139⟩,⟨1863215138502791389673663638013,28,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2516985427676922924095878349447,0,1⟩⟩
def test2_63 : RawTrial := ⟨10868,⟨81248203637509,399999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨7285673869261577,999999999999999999999999999999999999999⟩,⟨2300331,499999999⟩,⟨1475706739754112407052983320787,48,0⟩,⟨1412013204914334398110693828687,0,133⟩,⟨1918418977700433420679768621522,27,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨1849912446282556800044270911248,0,1⟩⟩
def band2_26 : RawBand := ⟨1866283299397658673870599,-3616948471812996,0,121770720,155823910,[⟨test2_60,9529785938341644608,23,1206292896829,14484598088399323,-18964299750472841,10268769416176718,102218902183411253080⟩,⟨test2_61,82863386058680524102,195,75003047111,14833109068138589,-27436199112843893,8747201133257023,881988902375990841742⟩,⟨test2_62,468408123386400594616,1119,20507355896,14495694903205792,-38856942404685178,8037697291377346,5073603732739564941040⟩,⟨test2_63,4616132891162113903784,10868,2394633322,13572511960152202,-37392375401812080,7768079045294674,50212357520416037384788⟩],[121980890, 122220513, 122493764, 122805426, 123160978, 123566707, 124029830, 124558642, 125162687, 125852963, 126642160, 127544944, 128578298, 129761924, 131118727, 132675401, 134463131, 136518450, 138884276, 141611180, 144758935, 148398414, 152613917, 157506020, 163195061, 169825394, 177570543, 186639417, 197283713, 209806646, 224573096, 242021247, 262675806, 287162974, 316227579, 350753157, 391786195, 440566014, 498561672, 567516826, 649503187, 746983516, 862885908, 1000691808, 1073741824],[25292, 33148, 38175, 41884, 44840, 47317, 49471, 51399, 53165, 54815, 56384, 57898, 59380, 60850, 62325, 63822, 65359, 66953, 68624, 70394, 72288, 74336, 76574, 79045, 81804, 84918, 88472, 92574, 97363, 103018, 109767, 117900, 127779, 139841, 154580, 172494, 193981, 219180, 247819, 279152, 312092, 345489, 378405, 410253, 440783, 469995, 498045, 525171, 551652, 577788, 603888, 630277, 657299, 685329, 714789, 746165, 780034, 817093, 858201, 904428, 957125, 1018005, 1089242, 1173578, 1274418, 1395864, 1542600, 1719502, 1930841, 2179064, 2463478, 2779516, 3119313, 3473583, 3833869, 4194060, 4550782, 4903005, 5251380, 5597635, 5944150, 6293699, 6649316, 7014240, 7391910, 7785991, 8200410, 8639407, 9107585, 9609964, 10152039, 10739841, 11380014, 12079916, 12847770, 13692901, 14626111, 15660264, 16811191, 18099065, 19550465, 21201484, 23102427, 25325006, 27973511, 31202293, 35242887, 40444149, 47323548, 56603567, 69133539, 85456986, 104792504, 124106470, 139396010, 148905142, 153800866, 155823910]⟩
theorem band2_26_ok : band2_26.check layer2 = true := by decide +kernel
def test2_64 : RawTrial := ⟨16,⟨6898480290097249,49999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨6870202722048671,24999999999999999999⟩,⟨1,15⟩,⟨2505934777284008949168930948123,51,0⟩,⟨1443606592328531546119297630988,0,68⟩,⟨1272545004098759136258233064059,37,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2534005290253575578505122223579,0,1⟩⟩
def test2_65 : RawTrial := ⟨141,⟨6262450192428709,1999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨1022606592371617,3124999999999999999999999999⟩,⟨1773049645390071,12499999999999999⟩,⟨1421806965834898757123438949571,53,0⟩,⟨1845770707875098353286156171903,0,98⟩,⟨1848349056175664272357890586683,31,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2532993046487724994923290590359,0,1⟩⟩
def test2_66 : RawTrial := ⟨552,⟨7998238017504057,9999999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨2789605423715319,9999999999999999999999999999999999999999⟩,⟨4528985507246377,49999999999999999⟩,⟨1815894766147832647402766437056,52,0⟩,⟨1730062482826298328993927532824,0,138⟩,⟨1888530559154929115721885658763,29,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2526241180555595291274605995992,0,1⟩⟩
def band2_27 : RawBand := ⟨1786990000633520295613164,-3754685690043097,0,155823909,211470778,[⟨test2_64,6696459146620436260,16,1633132649085,14631967676568808,-19087516092697314,10416139005563164,69893791565948685504⟩,⟨test2_65,60420207473130041745,141,104502350474,14964777142623999,-27431969649168135,8878869205459312,637109269122004196161⟩,⟨test2_66,234491504592632367354,552,26814829184,14782650163646489,-38717258255592225,8324652547138246,2504158591003868581366⟩,⟨test2_51,989450157761217965698,2389,6780572105,14187705881624747,-38779750787670976,7729708268828419,10825734710437321496658⟩,⟨test2_37,5654885808680602270106,13152,1697064876,13495051273799910,-37322975374406649,7690618333048383,60797015780792690255478⟩],[156094736, 156401754, 156749865, 157144651, 157592478, 158100607, 158677334, 159332142, 160075889, 160921021, 161881827, 162974740, 164218692, 165635538, 167250563, 169093090, 171197214, 173602687, 176355998, 179511684, 183133935, 187298563, 192095423, 197631392, 204034037, 211456131, 220081196, 230130282, 241870200, 255623432, 271779913, 290810844, 313284600, 339884782, 371430462, 408898945, 453451902, 506466537, 569574191, 644708879, 734167413, 840681654, 967503494, 1073741824],[24218, 31923, 36926, 40663, 43673, 46221, 48457, 50475, 52338, 54092, 55771, 57403, 59010, 60613, 62230, 63879, 65579, 67349, 69211, 71188, 73307, 75600, 78104, 80864, 83935, 87382, 91287, 95748, 100887, 106850, 113813, 121982, 131591, 142889, 156122, 171494, 189127, 209016, 231004, 254798, 280024, 306300, 333307, 360830, 388770, 417134, 446015, 475578, 506043, 537675, 570781, 605708, 642841, 682606, 725468, 771927, 822516, 877789, 938308, 1004626, 1077272, 1156729, 1243431, 1337761, 1440070, 1550712, 1670091, 1798719, 1937279, 2086685, 2248137, 2423165, 2613664, 2821910, 3050553, 3302583, 3581243, 3889895, 4231826, 4610011, 5026866, 5484051, 5982381, 6521891, 7102052, 7722094, 8381352, 9079559, 9817032, 10594733, 11414231, 12277582, 13187174, 14145567, 15155363, 16219132, 17339428, 18518911, 19760595, 21068223, 22446778, 23903128, 25446821, 27091066, 28853984, 30760254, 32843385, 35148939, 37739237, 40700336, 44152476, 48265703, 53282830, 59551422, 67562492, 77978796, 91595081, 109093497, 130404417, 153776372, 175621216, 192411899, 203086947, 208951128, 211470778]⟩
theorem band2_27_ok : band2_27.check layer2 = true := by decide +kernel
def test2_67 : RawTrial := ⟨13,⟨16980874560239383,99999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨4676566185317763,19999999999999999999⟩,⟨76923077,999999999⟩,⟨1542113710639965370124886090641,52,0⟩,⟨2456667600549439949033730176011,0,69⟩,⟨1566209235811729006045545288580,37,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2534264366299332935455722440207,0,1⟩⟩
def test2_68 : RawTrial := ⟨84,⟨2627992491465619,499999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨4159322602006291,9999999999999999999999999999⟩,⟨119047619,499999999⟩,⟨2386604548839652417386026065196,53,0⟩,⟨2346074446130989505898306887747,0,98⟩,⟨1551292957661439319281160287292,32,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2533932287480622444226988526221,0,1⟩⟩
def test2_69 : RawTrial := ⟨845,⟨653110560009207,1249999⟩,⟨14040418133693667,999999999999999999999999999999999⟩,⟨837799518055651,3999999999999999999999999999999999999999⟩,⟨5917159763313609,99999999999999999⟩,⟨2372482629381310060307771401360,51,0⟩,⟨1298970010234996371999963390795,0,138⟩,⟨2467381939278929059450521256289,28,0⟩,⟨1282505880700237156892002984203,0,56⟩,⟨2521449741955988565828022895866,0,1⟩⟩
def band2_28 : RawBand := ⟨1846533551820089570049288,-3865387320482298,397669282826062,211470777,1073741824,[⟨test2_67,5472084524764154814,13,1185441364975,14716286400334564,-19153092716811572,10500457728922286,56030021690158850926⟩,⟨test2_68,36482905639521727194,84,236039781388,15175104795398777,-27334572143784377,9089196858344095,378377476091343559686⟩,⟨test2_69,355657243968102053024,845,31787901581,14609744849588425,-38833635779166902,8151747233349676,3832225752407683735888⟩,⟨test2_14,4402307142118704374513,10390,2615418956,13590777099522624,-37408506836504441,7786344186250226,47999394242714829934181⟩],[211717996, 211993871, 212301757, 212645411, 213029041, 213457361, 213935659, 214469867, 215066645, 215733478, 216478784, 217312037, 218243916, 219286467, 220453299, 221759805, 223223424, 224863945, 226703867, 228768817, 231088049, 233695036, 236628171, 239931614, 243656302, 247861174, 252614652, 257996448, 264099773, 271034054, 278928287, 287935197, 298236430, 310049059, 323633792, 339305395, 357446029, 378522478, 403108665, 431915490, 465831057, 505976013, 553781431, 611101120, 680377686, 764894294, 869166528, 999570783, 1073741824],[25025, 32655, 37462, 40953, 43689, 45942, 47865, 49552, 51066, 52450, 53735, 54946, 56101, 57216, 58303, 59374, 60439, 61507, 62588, 63691, 64826, 66003, 67234, 68532, 69911, 71390, 72988, 74731, 76648, 78777, 81164, 83867, 86959, 90535, 94716, 99660, 105571, 112715, 121432, 132152, 145392, 161732, 181732, 205778, 233860, 265384, 299168, 333715, 367630, 399926, 430100, 458030, 483830, 507731, 530006, 550929, 570758, 589729, 608057, 625940, 643562, 661100, 678729, 696627, 714982, 733997, 753899, 774950, 797458, 821794, 848412, 877878, 910909, 948429, 991640, 1042132, 1102027, 1174185, 1262483, 1372169, 1510270, 1685920, 1910290, 2195451, 2551276, 2980105, 3471319, 4000900, 4538991, 5060575, 5551251, 6006407, 6427565, 6819128, 7186429, 7534794, 7869198, 8194202, 8514018, 8832622, 9153887, 9481720, 9820208, 10173775, 10547360, 10946624, 11378197, 11849980, 12371518, 12954457, 13613094, 14365026, 15231856, 16239881, 17420570, 18810479, 20450050, 22380529, 24638303, 27246584, 30205925, 33487140, 37031131, 40757945, 44582335, 48429268, 52243602, 55992456, 59662408, 63254618, 66780047, 70255733, 73702253, 77142164, 80599146, 84097588, 87662446, 91319244, 95094128, 99013902, 103106004, 107398358, 111919062, 116695854, 121755310, 127121742, 132815775, 138852641, 145240281, 151977430, 159051927, 166439577, 174103862, 181996768, 190060798, 198232055, 206444042, 214631677, 222734977, 230701981, 238490634, 246069605, 253418155, 260525304, 267388571, 274012522, 280407331, 286587467, 292570587, 298376652, 304027269, 309545245, 314954321, 320279068, 325544932, 330778404, 336007322, 341261306, 346572344, 351975557, 357510197, 363220948, 369159640, 375387535, 381978438, 389022984, 396634696, 404958705, 414184637, 424566172, 436451657, 450333742, 466933189, 487347236, 513327375, 547835573, 596253169, 669291053, 790977515, 1024795934, 1073741824]⟩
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
