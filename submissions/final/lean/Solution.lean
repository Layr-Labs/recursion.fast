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

def power (l : Fin 3) : Nat := if l = 0 then 7 else if l = 1 then 4 else 3

def retained (l : Fin 3) : Nat := 2^(if l = 0 then 17 else if l = 1 then 23 else 22 : Nat)

def allowance (l : Fin 3) : ℝ :=
  ((if l = 0 then 50 else if l = 1 then 83 else 110 : Nat) : ℝ) / 1000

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
    if l = 0 then 50 else if l = 1 then 83 else 110⟩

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
def layer0 : Layer := ⟨16777216,65541,280000,131072,50⟩
def test0_0 : RawTrial := ⟨155,⟨133754539103,9⟩,⟨51890251165464,9999999999999999999999999999⟩,⟨331876942537,999999999999⟩,⟨877815263094,99999999999999⟩,⟨1950370389740509926596810947782,40,0⟩,⟨2457888642954991815167716165278,0,50⟩,⟨1973868601371588141299171485286,33,0⟩,⟨1851506031246030991248588758598,0,48⟩,⟨1955433773932064543002684148261,0,2⟩⟩
def band0_0 : RawBand := ⟨707025869044419085979431784,-196827598388762,0,0,18368000,[⟨test0_0,6099405654223904024398,155,94009212441,11433961373653932,-13804866373429348,9468499812255923,147409152007721522717798⟩],[4194304, 6291456, 7340032, 8388608, 9437184, 9961472, 10485760, 11010048, 11534336, 12058624, 12582912, 13107200, 13631488, 14155776, 14680064, 15204352, 15728640, 16252928, 16777216, 17301504, 17825792, 18350080, 18874368, 19398656, 19922944, 20447232, 20971520, 22020096, 23068672, 24117248, 25165824, 26214400, 27262976, 29360128, 31457280, 33554432, 35651584, 37748736, 41943040, 46137344, 50331648, 54525952, 58720256, 67108864, 75497472, 83886080, 92274688, 100663296, 117440512, 134217728, 150994944, 167772160, 201326592, 234881024, 268435456, 301989888, 335544320, 402653184, 469762048, 536870912, 603979776, 671088640, 805306368, 939524096, 1073741824],[9184000, 13776000, 16072000, 17220000, 17794000, 18368000]⟩
theorem band0_0_ok : band0_0.check layer0 = true := by decide +kernel
def test0_1 : RawTrial := ⟨157,⟨137242884259,9⟩,⟨27062417556867,9999999999999999999999999999⟩,⟨716106814352,9999999999999⟩,⟨135420366984,9999999999999⟩,⟨1442305116768729214859512674157,42,0⟩,⟨2212757052826630860358852741622,0,53⟩,⟨2025347489638385278363655942963,33,0⟩,⟨1931238650854184279027974864788,0,49⟩,⟨2244585942367306367181381136733,0,2⟩⟩
def band0_1 : RawBand := ⟨111263257854361575802589617,-462564062322973,0,18367999,21251141,[⟨test0_1,6420053337930199013318,157,189976446462,11874365078861630,-14691955730653916,9478954777735082,151244015951091529945734⟩],[18625658, 18883318, 19398637, 20429276, 21459914, 22490553, 24551830, 26613107, 30735661, 34858215, 43103323, 51348431, 67838647, 84328863, 117309295, 150289727, 216250591, 282211455, 414133183, 546054911, 809898367, 1073741824],[1328196, 1660245, 1992294, 2324343, 2490367, 2656392, 2822416, 2988441, 3154465, 3320490, 3486514, 3652539, 3818563, 3984588, 4316637, 4648686, 4980735, 5312785, 5644834, 5976883, 6640981, 7305079, 7969177, 9297373, 10625570, 11953766, 13281962, 14610158, 15938355, 17266551, 18594748, 19922944, 20587042, 20919091, 21251141]⟩
theorem band0_1_ok : band0_1.check layer0 = true := by decide +kernel
def test0_2 : RawTrial := ⟨148,⟨210999766008,9⟩,⟨19488949309715,9999999999999999999999999999⟩,⟨438144703932,9999999999999⟩,⟨163752824189,9999999999999⟩,⟨2421810296790741026419342501154,42,0⟩,⟨1949958303420282117911049399991,0,54⟩,⟨1556903473338657414507077514035,34,0⟩,⟨1390777896777707163220868292399,0,49⟩,⟨2052970716451649235012110399312,0,2⟩⟩
def band0_2 : RawBand := ⟨105155864009029261915786640,-536397317651067,0,21251140,24586836,[⟨test0_2,6142097582386542137664,148,208717884568,12084826583210306,-15024772245846832,9653612829152089,144823544771622816862548⟩],[21508095, 21765051, 22278962, 22792873, 23306785, 24334608, 25362431, 27418077, 29473723, 33585014, 37696306, 45918889, 54141473, 70586640, 87031807, 119922141, 152812475, 218593143, 284373811, 415935146, 547496482, 810619153, 1073741824],[768338, 1536677, 1920846, 2112930, 2305015, 2497099, 2689184, 2881269, 3073354, 3265438, 3457523, 3649607, 3841692, 4033776, 4225861, 4417946, 4610031, 4994200, 5378370, 5762539, 6146709, 6915047, 7683386, 9220063, 10756740, 12293418, 13830095, 15366772, 18440127, 19976804, 21513481, 23050158, 23818497, 24202666, 24586836]⟩
theorem band0_2_ok : band0_2.check layer0 = true := by decide +kernel
def test0_3 : RawTrial := ⟨141,⟨102006822076,9⟩,⟨19137618175941,9999999999999999999999999999⟩,⟨228519730182,9999999999999⟩,⟨197749334897,9999999999999⟩,⟨1489144695466016565230090008111,43,0⟩,⟨1997381007735272447196195044215,0,55⟩,⟨1505354992634292081385716632780,33,0⟩,⟨1365706069274971641469910002567,0,49⟩,⟨1459531656930537014355249274394,0,1⟩⟩
def band0_3 : RawBand := ⟨93680457013957267318315082,-664095961779113,0,24586835,28446119,[⟨test0_3,5879433799927263703291,141,241479378829,12168818176208551,-15296489531162215,9358464992068953,135920141973938587467299⟩],[24714905, 24842976, 25099117, 25355258, 25611400, 26123682, 26635965, 27660530, 28685096, 30734227, 32783358, 36881619, 40979881, 49176404, 57372928, 73765974, 90159021, 122945114, 155731208, 221303395, 286875582, 418019955, 549164329, 811453076, 1073741824],[888941, 1333411, 1555646, 1777882, 1888999, 2000117, 2111234, 2222352, 2333469, 2389028, 2444587, 2500146, 2555705, 2611264, 2666823, 2722381, 2777940, 2833499, 2889058, 2944616, 3000175, 3055734, 3111293, 3166851, 3222410, 3333528, 3444646, 3555764, 3666881, 3777999, 3889116, 4000234, 4222469, 4444705, 4666940, 4889175, 5333646, 5778116, 6222587, 7111529, 8000470, 8889411, 10667294, 12445176, 14223059, 17778824, 21334589, 24890354, 26668236, 27557177, 28001648, 28223883, 28446119]⟩
theorem band0_3_ok : band0_3.check layer0 = true := by decide +kernel
def test0_4 : RawTrial := ⟨123,⟨945659727351,99⟩,⟨37374409680949,9999999999999999999999999999⟩,⟨181925200704,9999999999999⟩,⟨230028301647,9999999999999⟩,⟨1773971668723109179837250923941,42,0⟩,⟨1552696366806059163539003034522,0,54⟩,⟨1395547437848201922857758128865,33,0⟩,⟨1333563499584543760817360192698,0,48⟩,⟨1514745257552822623078769405614,0,1⟩⟩
def band0_4 : RawBand := ⟨105953299643349905285319585,-658803630926084,0,28446118,32911176,[⟨test0_4,5011908647019227239306,123,279383291411,11958415357067580,-15117283933896492,9327707495851445,116390444295462824277222⟩],[28573717, 28701317, 28956516, 29211715, 29466914, 29977312, 30487711, 31508507, 32529304, 34570897, 36612490, 38654083, 40695676, 44778863, 52945235, 61111608, 77444353, 93777099, 126442590, 159108081, 224439062, 289770044, 420432007, 551093971, 812417897, 1073741824],[1028474, 1542711, 1799829, 2056948, 2185507, 2314066, 2442625, 2571185, 2635464, 2699744, 2764023, 2828303, 2892582, 2956862, 3021142, 3085422, 3149701, 3213981, 3278260, 3342540, 3406819, 3471099, 3535379, 3599659, 3663938, 3728218, 3856778, 3985337, 4113897, 4242456, 4371015, 4499574, 4628134, 4885252, 5142371, 5399489, 5656608, 6170845, 6685082, 7199319, 8227794, 9256268, 10284742, 12341691, 14398639, 16455588, 20569485, 24683382, 28797279, 30854227, 31882701, 32396938, 32654057, 32782616, 32911176]⟩
theorem band0_4_ok : band0_4.check layer0 = true := by decide +kernel
def test0_5 : RawTrial := ⟨107,⟨832147257078,99⟩,⟨36491163628891,9999999999999999999999999999⟩,⟨132020462989,9999999999999⟩,⟨267946129591,9999999999999⟩,⟨2116408632671391959334271039986,42,0⟩,⟨2200281725530515632207169646417,0,55⟩,⟨2456065197568308741931938799943,32,0⟩,⟨1302048227337258045117558534260,0,48⟩,⟨1738144470324153797482162668898,0,1⟩⟩
def band0_5 : RawBand := ⟨123375250051292227352367696,-661195824848004,0,32911175,37428168,[⟨test0_5,4364086298970878069204,107,320282005315,12030088804838683,-15257201619600779,9275780342669610,100726023094458359602156⟩],[33165284, 33419393, 33927611, 34435829, 34944047, 35960483, 36976919, 39009791, 41042664, 45108408, 49174153, 57305642, 65437132, 81700111, 97963090, 130489048, 163015006, 228066921, 293118837, 423222668, 553326499, 813534161, 1073741824],[1169630, 1754445, 2046852, 2339260, 2485463, 2631667, 2777871, 2924075, 3070278, 3143380, 3216482, 3289584, 3362686, 3435788, 3508890, 3581991, 3655093, 3728195, 3801297, 3874399, 3947501, 4020603, 4093705, 4166807, 4239909, 4313011, 4386113, 4532317, 4678521, 4824724, 4970928, 5117132, 5263336, 5555743, 5848151, 6140558, 6432966, 7017781, 7602596, 8187411, 9357042, 10526672, 11696302, 14035563, 16374823, 18714084, 23392605, 28071126, 32749647, 35088907, 36258537, 36843352, 37135760, 37428168]⟩
theorem band0_5_ok : band0_5.check layer0 = true := by decide +kernel
def test0_6 : RawTrial := ⟨93,⟨650708753433,99⟩,⟨69722945404786,9999999999999999999999999999⟩,⟨114843697776,9999999999999⟩,⟨305438069537,9999999999999⟩,⟨2525324458471861881392302082689,41,0⟩,⟨1828530569091093568913831452847,0,54⟩,⟨1920553254871327521203789737492,32,0⟩,⟨2487797823941110662472702271406,0,48⟩,⟨1821933829266567998718781897145,0,1⟩⟩
def band0_6 : RawBand := ⟨141308493932108034039003282,-639844650802793,0,37428167,42392883,[⟨test0_6,3710514693582493047243,93,368114915082,11820347881444041,-15050881450654734,9175905452203283,85778941991544504523715⟩],[37681173, 37934179, 38187185, 38440192, 38946204, 39452217, 40464242, 41476267, 43500317, 45524367, 49572467, 53620567, 61716767, 69812968, 86005369, 102197770, 134582572, 166967374, 231736977, 296506581, 426045788, 555584995, 814663409, 1073741824],[1324777, 1987166, 2318360, 2649555, 2815152, 2980749, 3146346, 3311943, 3394741, 3477540, 3560338, 3643137, 3725935, 3808734, 3891533, 3974332, 4057130, 4139929, 4222727, 4305526, 4388324, 4471123, 4553922, 4636721, 4719519, 4802318, 4885116, 4967915, 5050713, 5133512, 5216311, 5299110, 5464707, 5630304, 5795901, 5961498, 6127095, 6292692, 6623887, 6955081, 7286276, 7948665, 8611053, 9273442, 10598220, 11922997, 13247775, 15897330, 18546885, 21196441, 26495551, 31794662, 34444217, 37093772, 39743327, 41068105, 41730494, 42061688, 42227285, 42392883]⟩
theorem band0_6_ok : band0_6.check layer0 = true := by decide +kernel
def test0_7 : RawTrial := ⟨88,⟨756471688182,99⟩,⟨60254277348359,9999999999999999999999999999⟩,⟨735051733956,99999999999999⟩,⟨354747436847,9999999999999⟩,⟨1696958152366773429133527005368,42,0⟩,⟨2022810114281468176161223469221,0,55⟩,⟨2232710341239206841834358618193,32,0⟩,⟨2149944458027759130188212353850,0,48⟩,⟨1851072451319571025213988089026,0,1⟩⟩
def band0_7 : RawBand := ⟨139007446393638500396148754,-713782607962962,0,42392882,47794721,[⟨test0_7,3541069984952049863817,88,404784844447,11940391956622403,-15291352235985801,9237062682236048,81501467198027852621149⟩],[42518779, 42644676, 42896470, 43148264, 43400058, 43903646, 44407235, 45414411, 46421588, 47428764, 48435941, 50450295, 52464648, 54479002, 58507709, 62536415, 66565122, 74622536, 82679949, 90737363, 106852190, 122967017, 139081844, 171311499, 235770808, 300230117, 429148735, 558067353, 815904588, 1073741824],[1493585, 1866981, 2240377, 2613773, 2800471, 2987170, 3080519, 3173868, 3267217, 3360566, 3453915, 3547264, 3593938, 3640613, 3687287, 3733962, 3780636, 3827311, 3873985, 3920660, 3967334, 4014009, 4060683, 4107358, 4154032, 4200707, 4247381, 4294056, 4340730, 4387405, 4434080, 4480755, 4527429, 4574104, 4620778, 4667453, 4714127, 4760802, 4807476, 4854151, 4947500, 5040849, 5134198, 5227547, 5320896, 5414245, 5507594, 5600943, 5787641, 5974340, 6161038, 6347736, 6721132, 7094528, 7467925, 8214717, 8961510, 9708302, 10455095, 11948680, 13442265, 14935850, 17923020, 20910190, 23897360, 29871700, 35846040, 41820380, 44807550, 46301135, 47047928, 47421324, 47608022, 47794721]⟩
theorem band0_7_ok : band0_7.check layer0 = true := by decide +kernel
def test0_8 : RawTrial := ⟨84,⟨941519010043,99⟩,⟨45408108312244,9999999999999999999999999999⟩,⟨459884020442,99999999999999⟩,⟨409404180729,9999999999999⟩,⟨1299357376860647406872092133339,43,0⟩,⟨1907484654194903447848641038962,0,56⟩,⟨1389436817651221477406454883287,33,0⟩,⟨1620215445469814177101038517420,0,48⟩,⟨1875009673857706824356968107986,0,1⟩⟩
def band0_8 : RawBand := ⟨136535158913149161675593149,-796292217959332,0,47794720,53320511,[⟨test0_8,3424756271808590752962,84,440591313326,12113456085530690,-15596665172728272,9325925496382437,78436670577309688090694⟩],[47919957, 48045195, 48295670, 48546145, 48796621, 49297571, 49798522, 50299472, 50800423, 51802325, 52804226, 53806128, 55809931, 57813734, 59817537, 63825143, 67832749, 71840355, 79855567, 87870778, 95885990, 111916414, 127946837, 143977261, 176038108, 208098955, 240159802, 304281496, 368403190, 432524884, 560768272, 689011660, 817255048, 1073741824],[1666265, 2082831, 2499398, 2707681, 2915964, 3020105, 3124247, 3228389, 3332531, 3384601, 3436672, 3488743, 3540814, 3592884, 3644955, 3697026, 3749097, 3801167, 3853238, 3905309, 3957380, 4009451, 4061522, 4113593, 4165664, 4217734, 4269805, 4321876, 4373947, 4426017, 4478088, 4530159, 4582230, 4634300, 4686371, 4738442, 4790513, 4842584, 4894655, 4998797, 5102938, 5207080, 5311221, 5415363, 5519504, 5623646, 5831930, 6040213, 6248496, 6456779, 6665063, 7081629, 7498196, 8331329, 9164462, 9997595, 11663861, 13330127, 16662659, 19995191, 26660255, 33325319, 39990383, 46655447, 49987979, 51654245, 52487378, 52903944, 53112227, 53216369, 53320511]⟩
theorem band0_8_ok : band0_8.check layer0 = true := by decide +kernel
def test0_9 : RawTrial := ⟨76,⟨979170280113,99⟩,⟨49863993113877,9999999999999999999999999999⟩,⟨378858461449,99999999999999⟩,⟨460006895031,9999999999999⟩,⟨1329496016137015684783888785157,43,0⟩,⟨1725612860360163612291127014547,0,56⟩,⟨1445000285093734302577064557936,33,0⟩,⟨1779206728022170501741194938697,0,48⟩,⟨1929441696573435469040424815613,0,1⟩⟩
def band0_9 : RawBand := ⟨148758246211978129599901230,-803441249397399,0,53320510,59256808,[⟨test0_9,3093098173734726268576,76,487938592732,12122767606563193,-15637355931989347,9341848407888391,70691242102176182584784⟩],[53445073, 53569636, 53694199, 53818762, 54067888, 54317015, 54815267, 55313520, 55811772, 56310025, 57306530, 58303035, 59299540, 61292551, 63285561, 65278572, 69264593, 73250613, 77236634, 85208676, 93180717, 101152759, 117096842, 133040925, 148985008, 180873174, 212761340, 244649506, 308425838, 372202170, 435978502, 563531167, 691083831, 818636495, 1073741824],[1851775, 2314718, 2546190, 2777662, 3009134, 3124870, 3240606, 3356342, 3472078, 3529946, 3587814, 3645682, 3703550, 3761417, 3819285, 3877153, 3935021, 3992889, 4021823, 4050757, 4079691, 4108625, 4137559, 4166493, 4195427, 4224361, 4253295, 4282229, 4311163, 4340097, 4369031, 4397965, 4426899, 4455833, 4484767, 4513701, 4542635, 4571569, 4600503, 4629437, 4658371, 4687305, 4716239, 4745173, 4774107, 4803041, 4831975, 4860909, 4889843, 4918777, 4947711, 4976645, 5005579, 5034513, 5092381, 5150249, 5208117, 5265985, 5323853, 5381721, 5439589, 5497457, 5555325, 5671061, 5786797, 5902533, 6018269, 6134005, 6249741, 6481213, 6712685, 6944157, 7175629, 7407101, 7870044, 8332988, 9258876, 10184763, 11110651, 12962426, 14814202, 18517752, 22221303, 29628404, 37035505, 44442606, 51849707, 55553257, 57405032, 58330920, 58793864, 59025336, 59141072, 59256808]⟩
theorem band0_9_ok : band0_9.check layer0 = true := by decide +kernel
def test0_10 : RawTrial := ⟨72,⟨118025531705,9⟩,⟨39578978440551,9999999999999999999999999999⟩,⟨265164362187,99999999999999⟩,⟨518464630490,9999999999999⟩,⟨1887836186726634246805748577325,43,0⟩,⟨1917295507984566320650415309290,0,57⟩,⟨1741749422168075985562110001152,33,0⟩,⟨1412225141473383621764796216566,0,48⟩,⟨1955105171664531125117995555015,0,1⟩⟩
def band0_10 : RawBand := ⟨150298493865908567876760998,-864887829734661,0,59256807,65239879,[⟨test0_10,2960947791643028977992,72,528242149710,12265152885733853,-15876056879225620,9417696711937066,67399584193874262796932⟩],[59318726, 59380645, 59504484, 59628322, 59752161, 59999838, 60247515, 60742869, 61238223, 61733577, 62228931, 63219639, 64210347, 65201055, 67182471, 69163887, 71145303, 75108135, 79070967, 83033799, 90959463, 98885127, 106810791, 122662120, 138513448, 154364777, 186067434, 217770090, 249472747, 312878061, 376283374, 439688688, 566499315, 693309942, 820120569, 1073741824],[1019373, 2038746, 2548432, 2803275, 3058119, 3185540, 3312962, 3440383, 3504094, 3567805, 3631515, 3695226, 3758937, 3822648, 3886359, 3918214, 3950070, 3981925, 4013781, 4045636, 4077492, 4109347, 4141202, 4173057, 4204913, 4236768, 4268624, 4300479, 4332335, 4364190, 4396045, 4427900, 4443828, 4459756, 4475683, 4491611, 4507539, 4523467, 4539394, 4555322, 4571250, 4587178, 4619033, 4650888, 4682743, 4714599, 4746454, 4778310, 4810165, 4842021, 4873876, 4905732, 4937587, 4969443, 5001298, 5033154, 5065009, 5096865, 5128720, 5160575, 5224286, 5287997, 5351708, 5415418, 5479129, 5542840, 5606551, 5670261, 5733972, 5861394, 5988816, 6116238, 6243659, 6371081, 6625924, 6880767, 7135611, 7645297, 8154984, 8664670, 9174357, 10193730, 11213103, 12232476, 14271222, 16309969, 20387461, 24464954, 32619939, 40774924, 48929909, 57084894, 61162386, 63201132, 64220505, 64730192, 64985035, 65112457, 65239879]⟩
theorem band0_10_ok : band0_10.check layer0 = true := by decide +kernel
def test0_17 : RawTrial := ⟨49,⟨531119037264,99⟩,⟨31105141033373,9999999999999999999999999999⟩,⟨434932325189,99999999999999⟩,⟨527859461408,9999999999999⟩,⟨2445658917823742685430116620758,43,0⟩,⟨2471514602210570402347244046708,0,57⟩,⟨1567586712788590226371518492835,32,0⟩,⟨2219737038558754544466860670430,0,49⟩,⟨2378653837273239412758025410056,0,1⟩⟩
def test0_18 : RawTrial := ⟨154,⟨285651142052,99⟩,⟨15430160432230,9999999999999999999999999999⟩,⟨882109093665,99999999999999999⟩,⟨610234375044,9999999999999⟩,⟨1424872445689609830903526430093,45,0⟩,⟨1273127857325537137640556800077,0,66⟩,⟨1686186724365046622279103141642,31,0⟩,⟨2202266087498306413660736122418,0,50⟩,⟨2025373586242169354058253078206,0,1⟩⟩
def test0_19 : RawTrial := ⟨378,⟨191980868070,99⟩,⟨16044400544544,9999999999999999999999999999⟩,⟨107477005866,9999999999999999999999⟩,⟨65345279,1073741823⟩,⟨1366597470961383833163234645979,45,0⟩,⟨1691290650935173126525327635828,0,86⟩,⟨2266510042995559802663108136140,30,0⟩,⟨2289933365805067029252578087923,0,50⟩,⟨1441200317610185254034811527270,0,1⟩⟩
def band0_11 : RawBand := ⟨123530423002509705099887880,-966677496927281,0,65239878,66774417,[⟨test0_17,2017470431212831990967,49,588095391078,12370280870722960,-15772946200961624,9093439836961764,45126989071054702082487⟩,⟨test0_18,6736311510838311208436,154,30808530074,12713851918723483,-18575597643594692,8841581391670033,147147579108147540881124⟩,⟨test0_19,17660829752342773285736,378,18870649682,12696894623918277,-24089763566826163,8680214109150944,363328283920466023415106⟩],[65362986, 65486094, 65609202, 65732310, 65978526, 66224743, 66470959, 66717175, 67209608, 67702040, 68194473, 69179338, 70164203, 71149068, 73118799, 75088529, 77058259, 80997720, 84937180, 88876641, 96755563, 104634484, 112513406, 128271249, 144029092, 159786935, 191302621, 222818306, 254333992, 317365364, 380396735, 443428107, 569490851, 695553594, 821616337, 1073741824],[1043350, 1565025, 2086700, 2347537, 2608375, 2738793, 2869212, 2999631, 3130050, 3260468, 3390887, 3456096, 3521306, 3586515, 3651725, 3716934, 3782144, 3847353, 3912563, 3945167, 3977772, 4010377, 4042982, 4075586, 4108191, 4140796, 4173401, 4206005, 4238610, 4271214, 4303819, 4336423, 4369028, 4401633, 4434238, 4466842, 4499447, 4532052, 4564657, 4597261, 4629866, 4662471, 4695076, 4727680, 4760285, 4792889, 4825494, 4858098, 4890703, 4923308, 4955913, 4988517, 5021122, 5053727, 5086332, 5118936, 5151541, 5184146, 5216751, 5249355, 5281960, 5314564, 5347169, 5379773, 5412378, 5444983, 5477588, 5510192, 5542797, 5575402, 5608007, 5640611, 5673216, 5705821, 5738426, 5803635, 5868844, 5934053, 5999263, 6064472, 6129682, 6194891, 6260101, 6325310, 6390519, 6455728, 6520938, 6586147, 6651357, 6781776, 6912194, 7042613, 7173032, 7303451, 7433869, 7564288, 7694707, 7825126, 8085964, 8346802, 8607639, 8868477, 9129314, 9390152, 9911827, 10433502, 10955177, 11476852, 11998527, 12520203, 13563553, 14606903, 15650253, 16693604, 18780304, 20867005, 22953705, 25040406, 29213807, 33387208, 37560609, 41734010, 45907411, 50080812, 54254213, 58427614, 60514314, 62601015, 63644365, 64687716, 65731066, 66252741, 66513579, 66643998, 66709207, 66774417]⟩
theorem band0_11_ok : band0_11.check layer0 = true := by decide +kernel
def test0_20 : RawTrial := ⟨48,⟨590554783241,99⟩,⟨27383114766171,9999999999999999999999999999⟩,⟨428043950449,99999999999999⟩,⟨541480944938,9999999999999⟩,⟨1424885899314072148020346270592,44,0⟩,⟨2141314852716965795841304210772,0,57⟩,⟨1743010071967427198199861828648,32,0⟩,⟨1954124368456002993533173668817,0,49⟩,⟨2378008477840749729515997032324,0,1⟩⟩
def test0_21 : RawTrial := ⟨182,⟨346124106067,99⟩,⟨73166488041225,99999999999999999999999999999⟩,⟨132918699611,99999999999999999⟩,⟨625753612197,9999999999999⟩,⟨1540674595794890855240956938820,46,0⟩,⟨1455450890805564994339420004032,0,70⟩,⟨2043156097345319333458672133079,31,0⟩,⟨2088534024804731745954714075618,0,51⟩,⟨1909765864499666179748740727748,0,1⟩⟩
def test0_22 : RawTrial := ⟨366,⟨206901266525,99⟩,⟨15519113436181,9999999999999999999999999999⟩,⟨127810616533,9999999999999999999999⟩,⟨67013607,1073741823⟩,⟨1448925242026949543278866599082,45,0⟩,⟨1945418452537954443605442491502,0,86⟩,⟨2442659016932939898695177994240,30,0⟩,⟨2214961884463139301978838642608,0,50⟩,⟨1441200319354270087259796063234,0,1⟩⟩
def band0_12 : RawBand := ⟨128129551867714585194717125,-962728115060565,0,66774416,68345050,[⟨test0_20,1985581351735812805958,48,601928262387,12432380776220158,-15831182948398865,9136515544834905,44367312356168777325142⟩,⟨test0_21,8228124620914870273041,182,31533192158,13027057403123969,-19647147871329733,8919559846899291,178050616596983247591457⟩,⟨test0_22,17072487109680206408263,366,15490349786,12720649647784571,-24032918035512104,8710607757635963,352183128981695690305341⟩],[66897336, 67020257, 67143178, 67266099, 67511940, 67757782, 68249465, 68741149, 69232832, 69724515, 70707882, 71691248, 72674615, 74641348, 76608081, 78574814, 82508281, 86441747, 90375214, 98242147, 106109080, 113976013, 129709879, 145443744, 161177610, 192645342, 224113073, 255580805, 318516268, 381451731, 444387194, 570258120, 696129046, 821999972, 1073741824],[1067891, 1601836, 2135782, 2402754, 2669727, 2803213, 2936700, 3070186, 3203673, 3337159, 3470646, 3537389, 3604132, 3670875, 3737619, 3804362, 3871105, 3937848, 4004592, 4037963, 4071335, 4104706, 4138078, 4171449, 4204821, 4238193, 4271565, 4304936, 4338308, 4371679, 4405051, 4438422, 4471794, 4505165, 4538537, 4571908, 4605280, 4638651, 4672023, 4705394, 4738766, 4772138, 4805510, 4838881, 4872253, 4905624, 4938996, 4972367, 5005739, 5039111, 5072483, 5105854, 5139226, 5172597, 5205969, 5239340, 5272712, 5306084, 5339456, 5372827, 5406199, 5439570, 5472942, 5506313, 5539685, 5573057, 5606429, 5639800, 5673172, 5739915, 5806658, 5873402, 5940145, 6006888, 6073631, 6140375, 6207118, 6273861, 6340604, 6407348, 6474091, 6540834, 6674320, 6807806, 6941293, 7074779, 7208266, 7341752, 7475239, 7608725, 7742212, 8009185, 8276158, 8543131, 8810103, 9077076, 9611022, 10144967, 10678913, 11212858, 11746804, 12814696, 13882587, 14950479, 16018370, 17086262, 19222044, 21357827, 23493610, 25629393, 29900959, 34172525, 38444090, 42715656, 46987221, 51258787, 55530352, 59801918, 61937701, 64073484, 65141375, 66209267, 67277158, 67811104, 68078077, 68211563, 68278306, 68345050]⟩
theorem band0_12_ok : band0_12.check layer0 = true := by decide +kernel
def test0_26 : RawTrial := ⟨46,⟨652983541409,99⟩,⟨26052881838147,9999999999999999999999999999⟩,⟨479423541263,99999999999999⟩,⟨549359552851,9999999999999⟩,⟨1519429899775359287462422479388,44,0⟩,⟨2281836088719397297559429162602,0,57⟩,⟨1927267243929763320520978244567,32,0⟩,⟨1859195774591815633520391742769,0,49⟩,⟨2378653837273446546066631261660,0,1⟩⟩
def test0_27 : RawTrial := ⟨166,⟨348632605974,99⟩,⟨95056592515859,99999999999999999999999999999⟩,⟨261721700292,99999999999999999⟩,⟨641588233316,9999999999999⟩,⟨2431777914197934560262577629098,45,0⟩,⟨1861620884417936867581036324830,0,69⟩,⟨2057963667199192361098271396986,31,0⟩,⟨1356693023447503718937297759001,0,50⟩,⟨1958601582871118060764531768355,0,1⟩⟩
def test0_28 : RawTrial := ⟨361,⟨215487967098,99⟩,⟨14853994232609,9999999999999999999999999999⟩,⟨101973070728,9999999999999999999999⟩,⟨68685031,1073741823⟩,⟨1551560587688870970210396778827,45,0⟩,⟨1485620699567807277351506302063,0,86⟩,⟨1272016442196935920898526685429,31,0⟩,⟨2120032899595883039012111541357,0,50⟩,⟨1441200310251427812305767392078,0,1⟩⟩
def band0_13 : RawBand := ⟨122587724906265054914537483,-985838399376393,0,68345049,69952626,[⟨test0_26,1905617488031978304431,46,616086502332,12458468923948131,-15805372193741229,9177322585141645,42560233572635599203933⟩,⟨test0_27,7412704857194999401840,166,32274899316,12930919426250756,-19265723061534108,8922492276209306,161072450389273675856284⟩,⟨test0_28,16851468332862455188751,361,19768821071,12748441607155145,-24142415934947873,8727120440574153,347843975460124692723599⟩],[68467778, 68590507, 68713236, 68835965, 69081423, 69326881, 69817797, 70308714, 70799630, 71290547, 72272380, 73254212, 74236045, 76199711, 78163376, 80127042, 84054373, 87981704, 91909035, 99763698, 107618360, 115473022, 131182347, 146891671, 162600996, 194019645, 225438294, 256856943, 319694242, 382531540, 445368839, 571043436, 696718033, 822392630, 1073741824],[1093009, 1639514, 2186019, 2459271, 2732524, 2869150, 3005776, 3142402, 3279029, 3347342, 3415655, 3483968, 3552281, 3620594, 3688907, 3757220, 3825534, 3893847, 3928003, 3962160, 3996316, 4030473, 4064629, 4098786, 4132942, 4167099, 4201255, 4235412, 4269568, 4303725, 4337882, 4372039, 4406195, 4440352, 4474508, 4508665, 4542821, 4576978, 4611134, 4645291, 4679447, 4713604, 4747760, 4781917, 4816073, 4850230, 4884386, 4918543, 4952699, 4986856, 5021012, 5055169, 5089325, 5123482, 5157638, 5191795, 5225951, 5260108, 5294264, 5328421, 5362577, 5396734, 5430891, 5465048, 5499204, 5533361, 5567517, 5601674, 5635830, 5669987, 5738300, 5806613, 5874926, 5943239, 6011553, 6079866, 6148179, 6216492, 6284805, 6353118, 6421431, 6489744, 6558058, 6694684, 6831310, 6967936, 7104563, 7241189, 7377815, 7514441, 7651068, 7924320, 8197573, 8470825, 8744078, 9017330, 9290582, 9837087, 10383592, 10930097, 11476602, 12023107, 13116117, 14209126, 15302136, 16395146, 17488156, 19674175, 21860195, 24046214, 26232234, 30604273, 34976313, 39348352, 43720391, 48092430, 52464469, 56836508, 61208547, 63394566, 65580586, 66673596, 67766606, 68859616, 69406121, 69679373, 69815999, 69884312, 69952626]⟩
theorem band0_13_ok : band0_13.check layer0 = true := by decide +kernel
def test0_29 : RawTrial := ⟨45,⟨723935964929,99⟩,⟨26424957019997,9999999999999999999999999999⟩,⟨472497061819,99999999999999⟩,⟨564162677848,9999999999999⟩,⟨1538401942563542487715851443056,44,0⟩,⟨2280986532376184357934824602814,0,57⟩,⟨2136681835623025753117415429898,32,0⟩,⟨1885747946832243780586570048896,0,49⟩,⟨2372459561388264619712820223890,0,1⟩⟩
def test0_30 : RawTrial := ⟨196,⟨284059412114,99⟩,⟨96556955745666,99999999999999999999999999999⟩,⟨305692634216,999999999999999999⟩,⟨656772132382,9999999999999⟩,⟨2450647875398176163500430296577,45,0⟩,⟨1766964374668189085832180978168,0,72⟩,⟨1676790809228807399231505228103,31,0⟩,⟨1378106923027132744964325513984,0,50⟩,⟨1913907917038603144879400208787,0,1⟩⟩
def test0_31 : RawTrial := ⟨338,⟨219179677690,99⟩,⟨17788887555137,9999999999999999999999999999⟩,⟨256443412710,9999999999999999999999⟩,⟨70389535,1073741823⟩,⟨1327728256389515484172424202985,45,0⟩,⟨2237121313962173058533312093772,0,85⟩,⟨1293808455152080490636881218764,31,0⟩,⟨1269457435943752346819387000763,0,49⟩,⟨1474664828489357589053592449345,0,1⟩⟩
def band0_14 : RawBand := ⟨118639335776381212748390355,-1007690344573320,0,69952625,71598016,[⟨test0_29,1864345968390327058340,45,630577768690,12463507994000635,-15805523411547151,9219210413818333,41626340243708671342412⟩,⟨test0_30,8835707493964118269528,196,31299531729,12934058357799933,-20131339214702724,8839312255408153,190189886693541683408562⟩,⟨test0_31,15594199615590781351386,338,20233813001,12685177254444817,-23694708122168925,8734018470954236,323912201867366586105636⟩],[70075157, 70197690, 70442756, 70687821, 70932887, 71423018, 71913150, 72403281, 72893413, 73873676, 74853939, 75834202, 77794728, 79755253, 81715779, 85636831, 89557882, 93478934, 101321037, 109163140, 117005243, 132689449, 148373655, 164057861, 195426274, 226794686, 258163099, 320899924, 383636749, 446373574, 571847224, 697320874, 822794524, 1073741824],[1118719, 1678078, 1957758, 2237438, 2517117, 2656957, 2796797, 2936637, 3076477, 3146397, 3216317, 3286237, 3356157, 3426076, 3495996, 3565916, 3635836, 3705756, 3775676, 3845596, 3880556, 3915516, 3950476, 3985436, 4020396, 4055356, 4090316, 4125276, 4160236, 4195196, 4230156, 4265116, 4300076, 4335036, 4369996, 4404956, 4439916, 4474876, 4509835, 4544795, 4579755, 4614715, 4649675, 4684635, 4719595, 4754555, 4789515, 4824475, 4894395, 4964315, 5034235, 5104155, 5174075, 5243995, 5313915, 5383835, 5453755, 5523675, 5593595, 5663514, 5733434, 5803354, 5873274, 6013114, 6152954, 6292794, 6432634, 6572474, 6712314, 6852153, 6991993, 7271673, 7551353, 7831033, 8110712, 8390392, 8670072, 8949752, 9509111, 10068471, 10627830, 11187190, 11746549, 12305909, 13424628, 14543347, 15662066, 16780785, 17899504, 20136942, 22374380, 24611818, 26849256, 31324132, 35799008, 40273884, 44748760, 49223636, 53698512, 58173388, 62648264, 64885702, 67123140, 68241859, 69360578, 70479297, 71038656, 71318336, 71458176, 71528096, 71598016]⟩
theorem band0_14_ok : band0_14.check layer0 = true := by decide +kernel
def test0_35 : RawTrial := ⟨44,⟨858889121494,99⟩,⟨31216647520950,9999999999999999999999999999⟩,⟨472376806599,99999999999999⟩,⟨577502730351,9999999999999⟩,⟨1333053373892883721979500571306,44,0⟩,⟨1346958297923762423183437942507,0,56⟩,⟨2534993250198035516248614911344,32,0⟩,⟨2227694407414555495916414978533,0,49⟩,⟨2350836562671328143244483065549,0,1⟩⟩
def test0_36 : RawTrial := ⟨197,⟨292517405807,99⟩,⟨12261870200097,9999999999999999999999999999⟩,⟨210248246993,999999999999999999⟩,⟨673323022201,9999999999999⟩,⟨1978410968245552997271430497385,45,0⟩,⟨1543292878533806942389927322550,0,72⟩,⟨1726717991638989963929740734627,31,0⟩,⟨1750072595134840985413661930033,0,50⟩,⟨1879532848156428957978674408500,0,1⟩⟩
def test0_37 : RawTrial := ⟨330,⟨245254438847,99⟩,⟨16510228113324,9999999999999999999999999999⟩,⟨251781665843,9999999999999999999999⟩,⟨72215759,1073741823⟩,⟨1467671287193399088740339725628,45,0⟩,⟨2038573498947586657426392114196,0,85⟩,⟨1447726677822890654277445500272,31,0⟩,⟨2356418498079075212333538020586,0,50⟩,⟨1451640968384955644090635149382,0,1⟩⟩
def band0_15 : RawBand := ⟨123468463498793450982100825,-988925007103209,0,71598015,74890099,[⟨test0_35,1813823577619226479966,44,652573152711,12405327694997628,-15737956115525903,9288624903654803,40554077528708751804952⟩,⟨test0_36,8823806162440024033393,197,27517596753,12847132957009827,-20186300321879802,8851227025347830,189975164810801081912153⟩,⟨test0_37,15238061760537754072345,330,20939595078,12725869805343498,-23732449277758931,8779663919623003,317084971143127609224969⟩],[71720347, 71842679, 72087343, 72332007, 72576671, 73065999, 73555327, 74044655, 74533983, 75512639, 76491295, 77469951, 79427263, 81384575, 83341887, 87256512, 91171136, 95085760, 102915009, 110744257, 118573506, 134232003, 149890500, 165548997, 196865991, 228182985, 259499979, 322133967, 384767955, 447401943, 572669919, 697937895, 823205871, 1073741824],[1170157, 1755236, 2047775, 2340315, 2632854, 2779124, 2925394, 3071663, 3217933, 3291068, 3364203, 3437338, 3510473, 3583607, 3656742, 3729877, 3803012, 3876147, 3912714, 3949282, 3985849, 4022417, 4058984, 4095552, 4132119, 4168686, 4205253, 4241821, 4278388, 4314956, 4351523, 4388091, 4424658, 4461226, 4497793, 4534361, 4570928, 4607496, 4644063, 4680631, 4717198, 4753765, 4790332, 4826900, 4863467, 4900035, 4936602, 4973170, 5009737, 5046304, 5082871, 5119439, 5156006, 5192574, 5229141, 5265709, 5302276, 5338843, 5375410, 5411978, 5485113, 5558248, 5631383, 5704518, 5777653, 5850788, 5923922, 5997057, 6070192, 6143327, 6216462, 6289597, 6362732, 6435867, 6582136, 6728406, 6874676, 7020946, 7167215, 7313485, 7459755, 7606025, 7898564, 8191104, 8483643, 8776183, 9068722, 9361262, 9946340, 10531419, 11116498, 11701577, 12286656, 12871735, 14041893, 15212050, 16382208, 17552366, 18722524, 21062839, 23403155, 25743470, 28083786, 32764417, 37445049, 42125680, 46806311, 51486942, 56167574, 60848205, 65528836, 67869151, 70209467, 71379625, 72549783, 73719941, 74305020, 74597559, 74743829, 74816964, 74890099]⟩
theorem band0_15_ok : band0_15.check layer0 = true := by decide +kernel
def test0_41 : RawTrial := ⟨41,⟨774804214231,99⟩,⟨32548074517762,9999999999999999999999999999⟩,⟨545648314703,99999999999999⟩,⟨598247398453,9999999999999⟩,⟨1324449105228880009956242304630,44,0⟩,⟨1622248732034549097440103442633,0,56⟩,⟨2286818407839289518804027425423,32,0⟩,⟨2322708212874873116026974499165,0,49⟩,⟨2375015863685125994486953718205,0,1⟩⟩
def test0_42 : RawTrial := ⟨171,⟨336588433031,99⟩,⟨83452626091635,99999999999999999999999999999⟩,⟨613610035375,999999999999999999⟩,⟨706638787747,9999999999999⟩,⟨1525377129624886762865772515831,46,0⟩,⟨1532716101941002609226531917372,0,71⟩,⟨1986867418924306543749762876702,31,0⟩,⟨2382151360790784804921445138205,0,51⟩,⟨1970228709696901969179661848103,0,1⟩⟩
def test0_43 : RawTrial := ⟨310,⟨194918879946,99⟩,⟨18111864063445,9999999999999999999999999999⟩,⟨349269177473,9999999999999999999999⟩,⟨75823948,1073741823⟩,⟨1404730898059537559061432857785,45,0⟩,⟨1551110056541478891847012148653,0,84⟩,⟨2301195965019298223157471650775,30,0⟩,⟨1292505809757793360945673810276,0,49⟩,⟨1631001885037621030629095498830,0,1⟩⟩
def band0_16 : RawBand := ⟨121215536995477496671313877,-1024223521380724,0,74890098,76592477,[⟨test0_41,1688166079631546511891,41,674822406059,12402698116569901,-15662439235398575,9246786435707587,37647336487449692637187⟩,⟨test0_42,7702250808457004261664,171,35351894790,13023005230349278,-19907617964693982,8908215329061972,166513821976001749950196⟩,⟨test0_43,14210364921206567654789,310,26052234156,12708070706140253,-23561948321011077,8686381589499710,296383702288231595026399⟩],[75133958, 75377818, 75621678, 75865539, 76353259, 76840980, 77328700, 77816421, 78791862, 79767303, 80742744, 82693627, 84644509, 86595391, 90497156, 94398920, 98300685, 106104214, 113907743, 121711272, 137318330, 152925388, 168532446, 199746563, 230960679, 262174796, 324603029, 387031262, 449459495, 574315961, 699172426, 824028892, 1073741824],[1196757, 1795135, 2094324, 2393514, 2543108, 2692703, 2842297, 2991892, 3141486, 3216283, 3291081, 3365878, 3440676, 3515473, 3590271, 3665068, 3739865, 3814662, 3889460, 3964257, 4001656, 4039055, 4076453, 4113852, 4151251, 4188650, 4226048, 4263447, 4300845, 4338244, 4375642, 4413041, 4450440, 4487839, 4525237, 4562636, 4600035, 4637434, 4674832, 4712231, 4749630, 4787029, 4861826, 4936623, 5011420, 5086218, 5161015, 5235812, 5310609, 5385407, 5460204, 5535001, 5609798, 5684596, 5759393, 5834191, 5908988, 5983786, 6133380, 6282975, 6432570, 6582165, 6731759, 6881354, 7030949, 7180544, 7479733, 7778922, 8078111, 8377301, 8676490, 8975680, 9574059, 10172437, 10770816, 11369195, 11967574, 13164331, 14361089, 15557846, 16754604, 17951361, 19148119, 21541633, 23935148, 26328663, 28722178, 33509208, 38296238, 43083267, 47870297, 52657327, 57444357, 62231387, 67018417, 69411932, 71805447, 73002204, 74198962, 74797340, 75395719, 75994098, 76293287, 76442882, 76517679, 76592477]⟩
theorem band0_16_ok : band0_16.check layer0 = true := by decide +kernel
def test0_44 : RawTrial := ⟨41,⟨761702424174,99⟩,⟨31105141033373,9999999999999999999999999999⟩,⟨476172019713,99999999999999⟩,⟨620154547864,9999999999999⟩,⟨1436638548039821550841443351366,44,0⟩,⟨1352930136169312652872450962221,0,56⟩,⟨2248148748945057282249077492285,32,0⟩,⟨2219737038558754544466860670430,0,49⟩,⟨2378653837273467252857717267085,0,1⟩⟩
def test0_45 : RawTrial := ⟨170,⟨248403891897,99⟩,⟨13238984926454,9999999999999999999999999999⟩,⟨466323891900,999999999999999999⟩,⟨724449903707,9999999999999⟩,⟨1971530194804636078793381397965,45,0⟩,⟨1847870843968605822625567344571,0,71⟩,⟨1466317767226255125365811461488,31,0⟩,⟨1889531069005045346817990666293,0,50⟩,⟨2041352923461797194089225628988,0,1⟩⟩
def test0_46 : RawTrial := ⟨407,⟨166135256079,99⟩,⟨15867624398175,9999999999999999999999999999⟩,⟨266335652108,9999999999999999999999999⟩,⟨77406960,1073741823⟩,⟨1636884331560968502953647397772,45,0⟩,⟨2122219847812099577526336074309,0,95⟩,⟨1961378913506679306600565398568,30,0⟩,⟨2264703031102006399491317948808,0,50⟩,⟨1441200310860805263585667275563,0,1⟩⟩
def band0_17 : RawBand := ⟨107214014531021106141395356,-1096388922517778,0,76592476,78333553,[⟨test0_44,1692660299302908434200,41,690162255632,12435716461462613,-15736159698129346,9239860937078343,37689678088359763617944⟩,⟨test0_45,7550635431872869582059,170,36155502885,12845718168912111,-19831683495911695,8784845460001451,163120811944544417003745⟩,⟨test0_46,19286512538010908130250,407,22145744291,12770180579557254,-26530869514829882,8621497223999383,391367475358556110651878⟩],[76835920, 77079365, 77322809, 77566254, 78053143, 78540033, 79026922, 79513811, 80487590, 81461368, 82435147, 84382705, 86330262, 88277819, 92172934, 96068048, 99963163, 107753393, 115543622, 123333851, 138914310, 154494768, 170075227, 201236144, 232397061, 263557978, 325879813, 388201647, 450523481, 575167150, 699810818, 824454487, 1073741824],[1223961, 1529951, 1835942, 2141932, 2294927, 2447923, 2600918, 2753913, 2906908, 2983406, 3059904, 3136401, 3212899, 3289396, 3365894, 3442391, 3518889, 3595387, 3671885, 3748382, 3824880, 3901377, 3977875, 4054372, 4092621, 4130870, 4169119, 4207368, 4245617, 4283866, 4322114, 4360363, 4398612, 4436861, 4475109, 4513358, 4551607, 4589856, 4666353, 4742851, 4819349, 4895847, 4972344, 5048842, 5125339, 5201837, 5278334, 5354832, 5431329, 5507827, 5584324, 5660822, 5737319, 5813817, 5890314, 5966812, 6043310, 6119808, 6272803, 6425798, 6578793, 6731789, 6884784, 7037779, 7190774, 7343770, 7496765, 7649760, 7802755, 7955751, 8261741, 8567732, 8873722, 9179713, 9485703, 9791694, 10097684, 10403674, 11015655, 11627636, 12239617, 12851598, 13463579, 14687541, 15911502, 17135464, 18359426, 19583388, 22031311, 24479235, 26927158, 29375082, 34270929, 39166776, 44062623, 48958470, 53854317, 58750164, 63646011, 68541858, 70989781, 73437705, 74661667, 75885629, 77109591, 77721572, 78027562, 78180557, 78257055, 78333553]⟩
theorem band0_17_ok : band0_17.check layer0 = true := by decide +kernel
def test0_50 : RawTrial := ⟨40,⟨800764086952,99⟩,⟨31105141033373,9999999999999999999999999999⟩,⟨481621379215,99999999999999⟩,⟨634396262424,9999999999999⟩,⟨1469630640410259041534166389757,44,0⟩,⟨1368413201926767359384036458180,0,56⟩,⟨2363438428362547279167761804165,32,0⟩,⟨2219737038558754544466860670430,0,49⟩,⟨2378653837273552585880498125445,0,1⟩⟩
def test0_51 : RawTrial := ⟨172,⟨212390338121,99⟩,⟨12335436646009,9999999999999999999999999999⟩,⟨294283408639,999999999999999999⟩,⟨741728978879,9999999999999⟩,⟨2166409150320677306714055801429,45,0⟩,⟨2173099235877141287373403883725,0,72⟩,⟨2507462536250495373977918153687,30,0⟩,⟨1760572349153688964864653564842,0,50⟩,⟨2087411560515683974266062408608,0,1⟩⟩
def test0_52 : RawTrial := ⟨398,⟨162196448931,99⟩,⟨17572232774450,9999999999999999999999999999⟩,⟨251827508151,9999999999999999999999999⟩,⟨79382701,1073741823⟩,⟨1515824128254072896011915030690,45,0⟩,⟨2222180182482219979394106034182,0,95⟩,⟨1914877686361172861300740917821,30,0⟩,⟨2507992868302581042877923646310,0,50⟩,⟨1462014665084906151834218562283,0,1⟩⟩
def band0_18 : RawBand := ⟨103157665197486929476763816,-1119145556941576,0,78333552,81604235,[⟨test0_50,1652068565172442568297,40,712488563408,12444936590626825,-15731538840021015,9260169296340967,36760023747881001019257⟩,⟨test0_51,7666964561400954378805,172,37325110290,12883995931713677,-20047324252673783,8721240661002746,165230452387465478377503⟩,⟨test0_52,18765209382002784038495,398,22862144962,12738979077563052,-26512179102687940,8611753677621271,381507505468390086741373⟩],[78455061, 78576571, 78698081, 78819591, 79062610, 79305630, 79548649, 79791669, 80277708, 80763747, 81249786, 82221865, 83193943, 84166022, 86110179, 88054335, 89998492, 93886806, 97775119, 101663433, 109440060, 117216687, 124993314, 140546569, 156099823, 171653077, 202759586, 233866094, 264972603, 327185620, 389398637, 451611654, 576037688, 700463722, 824889756, 1073741824],[1275066, 1593832, 1912599, 2071982, 2231365, 2390748, 2550132, 2629823, 2709515, 2789206, 2868898, 2948589, 3028281, 3107973, 3187665, 3227510, 3267356, 3307202, 3347048, 3386893, 3426739, 3466585, 3506431, 3546276, 3586122, 3625968, 3665814, 3705660, 3745506, 3785352, 3825198, 3865043, 3904889, 3944735, 3984581, 4024426, 4064272, 4104118, 4143964, 4183809, 4223655, 4263501, 4303347, 4343193, 4383039, 4422885, 4462731, 4502576, 4542422, 4582268, 4622114, 4661959, 4701805, 4741651, 4781497, 4821342, 4861188, 4901034, 4940880, 4980726, 5020572, 5060418, 5100264, 5140109, 5179955, 5219801, 5259647, 5299492, 5339338, 5419030, 5498721, 5578413, 5658105, 5737797, 5817488, 5897180, 5976871, 6056563, 6136254, 6215946, 6295638, 6375330, 6534713, 6694096, 6853479, 7012863, 7172246, 7331629, 7491012, 7650396, 7809779, 7969162, 8287929, 8606695, 8925462, 9244228, 9562995, 9881762, 10200529, 10838062, 11475595, 12113128, 12750661, 13388194, 14025727, 15300793, 16575859, 17850925, 19125991, 20401058, 22951190, 25501322, 28051454, 30601587, 35701852, 40802117, 45902381, 51002646, 56102911, 61203176, 66303440, 71403705, 73953837, 76503970, 77779036, 79054102, 80329168, 80966701, 81285468, 81444851, 81524543, 81604235]⟩
theorem band0_18_ok : band0_18.check layer0 = true := by decide +kernel
def test0_53 : RawTrial := ⟨38,⟨888472244413,99⟩,⟨31105141033373,9999999999999999999999999999⟩,⟨511928841793,99999999999999⟩,⟨658541444162,9999999999999⟩,⟨1525564921556327484528187558797,44,0⟩,⟨1454524686380040954789753983595,0,56⟩,⟨1311153608890048515065147702640,33,0⟩,⟨2219737038558754544466860670430,0,49⟩,⟨2378653837273445049292187495436,0,1⟩⟩
def test0_54 : RawTrial := ⟨186,⟨234793758658,99⟩,⟨92743334783942,99999999999999999999999999999⟩,⟨588231983123,9999999999999999999⟩,⟨775993735743,9999999999999⟩,⟨1507284639818284110971557897592,46,0⟩,⟨1306323042303662900559936631830,0,74⟩,⟨1385977720932200522331984976936,31,0⟩,⟨1323677105842376117548844902087,0,50⟩,⟨2036306582520767852740372963618,0,1⟩⟩
def test0_55 : RawTrial := ⟨350,⟨173097425818,99⟩,⟨19065592663514,9999999999999999999999999999⟩,⟨252259509276,999999999999999999999999⟩,⟨83076403,1073741823⟩,⟨1462100635666425612507981716087,45,0⟩,⟨1509478836640166585993064248759,0,91⟩,⟨2043573706065436571071716597432,30,0⟩,⟨1360566156953601631936403651667,0,49⟩,⟨1554595235521236212602097535557,0,1⟩⟩
def band0_19 : RawBand := ⟨108385800104142389891233332,-1113496555909161,0,81604234,85011480,[⟨test0_53,1570366629459913414470,38,742237296988,12460105267406825,-15706756698155194,9302376309969323,34900196599472700483446⟩,⟨test0_54,8413564427065278132413,186,38883556024,13018159895012571,-20816945054641850,8761963312510757,180341843905036839907153⟩,⟨test0_55,16254756815312893318259,350,23816714473,12724325557408970,-25543321198362196,8638167862519415,334416546806425382970789⟩],[81725344, 81846455, 82088676, 82330897, 82573118, 83057560, 83542002, 84026444, 84510886, 85479771, 86448655, 87417539, 89355308, 91293076, 93230845, 97106383, 100981920, 104857458, 112608533, 120359608, 128110683, 143612833, 159114982, 174617132, 205621432, 236625731, 267630031, 329638631, 391647230, 453655830, 577673029, 701690227, 825707426, 1073741824],[1328304, 1660380, 1992456, 2158494, 2324532, 2490570, 2656608, 2739627, 2822646, 2905665, 2988684, 3071703, 3154722, 3237741, 3320760, 3362269, 3403779, 3445288, 3486798, 3528307, 3569817, 3611326, 3652836, 3694345, 3735855, 3777364, 3818874, 3860383, 3901893, 3943402, 3984912, 4026421, 4067931, 4109440, 4150950, 4192459, 4233969, 4275478, 4316988, 4358497, 4400007, 4441516, 4483026, 4524535, 4566045, 4607554, 4649064, 4690573, 4732083, 4773592, 4815102, 4856611, 4898121, 4981140, 5064159, 5147178, 5230197, 5313217, 5396236, 5479255, 5562274, 5645293, 5728312, 5811331, 5894350, 5977369, 6143407, 6309445, 6475483, 6641521, 6807559, 6973597, 7139635, 7305673, 7637749, 7969826, 8301902, 8633978, 8966054, 9298130, 9630206, 9962282, 10626435, 11290587, 11954739, 12618891, 13283043, 14611347, 15939652, 17267956, 18596261, 19924565, 21252870, 23909478, 26566087, 29222696, 31879305, 37192522, 42505740, 47818957, 53132175, 58445392, 63758610, 69071827, 74385045, 77041653, 79698262, 81026566, 82354871, 83683175, 84347327, 84679403, 84845441, 84928460, 85011480]⟩
theorem band0_19_ok : band0_19.check layer0 = true := by decide +kernel
def test0_56 : RawTrial := ⟨50,⟨216367926831,9⟩,⟨25037460217220,9999999999999999999999999999⟩,⟨166294175886,99999999999999⟩,⟨762257632526,9999999999999⟩,⟨2193770876132788686727538967812,44,0⟩,⟨1521271140002929249306155389889,0,58⟩,⟨1596513508878015430213440530022,34,0⟩,⟨1786732866312225304659509899606,0,49⟩,⟨2101947940521853922005476039359,0,1⟩⟩
def test0_57 : RawTrial := ⟨243,⟨481236416279,99⟩,⟨36744103403618,9999999999999999999999999999⟩,⟨648304340205,999999999999999999999⟩,⟨809011994780,9999999999999⟩,⟨1586525523600923274586148526692,44,0⟩,⟨1825306530165133796629093843328,0,79⟩,⟨1420359201902806471773882930954,32,0⟩,⟨1311073420084074945451688098447,0,48⟩,⟨2383021931770342768471522878681,0,2⟩⟩
def band0_20 : RawBand := ⟨113424729360547472298801568,-1184541834182735,0,85011479,92023135,[⟨test0_56,2098813842695093210564,50,699015101644,12607617655259446,-16251486908932855,9663814962571747,47222954352904033694790⟩,⟨test0_57,10718730489265266802178,243,39628991186,12476016247029070,-22088472499328507,9053388924907666,229943170753894423447566⟩],[85071826, 85132173, 85252868, 85373562, 85494257, 85735646, 85977035, 86218424, 86459813, 86942592, 87425370, 87908149, 88873706, 89839263, 90804820, 92735934, 94667048, 96598162, 98529276, 100460390, 104322618, 108184846, 112047074, 115909302, 123633757, 131358213, 146807125, 162256036, 177704948, 208602772, 239500595, 270398418, 332194065, 393989711, 455785358, 579376651, 702967944, 826559237, 1073741824],[1437861, 1797326, 1977058, 2156791, 2336523, 2426389, 2516256, 2606122, 2695989, 2785855, 2830788, 2875722, 2920655, 2965588, 3010521, 3055454, 3100387, 3145320, 3190253, 3212720, 3235187, 3257653, 3280120, 3302586, 3325053, 3347519, 3369986, 3392452, 3414919, 3437385, 3459852, 3482318, 3504785, 3527251, 3549718, 3572185, 3594652, 3617118, 3639585, 3662051, 3684518, 3706984, 3729451, 3751917, 3774384, 3796850, 3819317, 3841783, 3864250, 3886716, 3909183, 3931650, 3954117, 3976583, 3999050, 4021516, 4043983, 4066449, 4088916, 4111383, 4133850, 4156316, 4178783, 4223716, 4268649, 4313583, 4358516, 4403449, 4448382, 4493315, 4538248, 4583181, 4628114, 4673048, 4762914, 4852781, 4942647, 5032514, 5122380, 5212246, 5391979, 5571712, 5751445, 5931177, 6110910, 6470375, 6829840, 7189306, 7908237, 8627168, 9346098, 10065029, 11502891, 12940752, 14378614, 17254337, 23005783, 28757229, 34508675, 46011567, 57514459, 69017351, 80520243, 86271689, 89147412, 90585273, 91304204, 91663669, 91843402, 91933268, 92023135]⟩
theorem band0_20_ok : band0_20.check layer0 = true := by decide +kernel
def test0_58 : RawTrial := ⟨46,⟨236105420205,9⟩,⟨30163430741993,9999999999999999999999999999⟩,⟨155452379513,99999999999999⟩,⟨828893375024,9999999999999⟩,⟨1980148174426822902675612967060,44,0⟩,⟨1713236921096150974407788141994,0,58⟩,⟨1742150504448701847261964926976,34,0⟩,⟨2152534346530276435454161239277,0,49⟩,⟨2108188832036475353804740780459,0,1⟩⟩
def test0_59 : RawTrial := ⟨269,⟨160611615337,99⟩,⟨24648773143312,9999999999999999999999999999⟩,⟨877828058135,99999999999999999999999⟩,⟨881188232140,9999999999999⟩,⟨1288021589013084385646148879065,45,0⟩,⟨2122188512849866236591065905819,0,86⟩,⟨1896167273748094263156924093562,30,0⟩,⟨1758995229841234109619460655213,0,49⟩,⟨1794438646012181880080671074156,0,1⟩⟩
def band0_21 : RawBand := ⟨109751271290615311944194428,-1254659880053815,0,92023134,98891024,[⟨test0_58,1922067385390683451158,46,753818005103,12566014397440409,-16203228766623370,9699265188760035,43223577500238877111762⟩,⟨test0_59,12147462720717500682886,269,42735910870,12672847769998163,-23997600720361034,8607766302374661,254430379891825685777174⟩],[92262811, 92502488, 92742165, 92981843, 93461198, 93940553, 94419907, 94899262, 95857972, 96816681, 97775391, 99692811, 101610230, 103527649, 107362488, 111197326, 115032165, 118867004, 122701843, 130371520, 138041197, 145710874, 153380552, 168719906, 184059261, 214737970, 245416679, 276095388, 337452806, 398810224, 460167642, 582882479, 705597315, 828312151, 1073741824],[772586, 1545172, 1931465, 2124611, 2317758, 2510904, 2607477, 2704051, 2800624, 2897197, 2993770, 3042057, 3090344, 3138630, 3186917, 3235203, 3283490, 3331776, 3380063, 3428350, 3476637, 3524923, 3573210, 3621496, 3669783, 3718069, 3766356, 3814643, 3862930, 3911216, 3959503, 4007789, 4056076, 4104362, 4152649, 4249223, 4345796, 4442369, 4538942, 4635516, 4732089, 4828662, 4925235, 5021809, 5214955, 5408102, 5601248, 5794395, 5987542, 6180689, 6566982, 6953275, 7339568, 7725861, 8498447, 9271033, 10043619, 10816205, 12361378, 13906550, 15451722, 18542067, 24722756, 30903445, 37084134, 49445512, 61806890, 74168268, 86529646, 92710335, 95800679, 97345851, 98118437, 98504730, 98697877, 98891024]⟩
theorem band0_21_ok : band0_21.check layer0 = true := by decide +kernel
def test0_60 : RawTrial := ⟨44,⟨280180454934,9⟩,⟨25037460217220,9999999999999999999999999999⟩,⟨124488849860,99999999999999⟩,⟨902332230557,9999999999999⟩,⟨1298452179109117583355861525867,45,0⟩,⟨2277665992030925494622724979848,0,59⟩,⟨2067366858722991216595652155801,34,0⟩,⟨1786732866312225304659509899606,0,49⟩,⟨2111915613761891380472239146538,0,1⟩⟩
def test0_61 : RawTrial := ⟨285,⟨240141392601,99⟩,⟨18505370290017,9999999999999999999999999999⟩,⟨363485759290,999999999999999999999999⟩,⟨953189114074,9999999999999⟩,⟨1855799509733922122105356096385,45,0⟩,⟨2111126961289991009742842544048,0,91⟩,⟨1417544580051049575818395249541,31,0⟩,⟨1320587352454809144982197012767,0,49⟩,⟨1591844515294311231479862962219,0,1⟩⟩
def band0_22 : RawBand := ⟨125319876478152092251704543,-1220363536645954,0,98891023,106542735,[⟨test0_60,1853417452014559789414,44,811148147726,12676123042819376,-16369064949315862,9768768441586416,41576297652115510290204⟩,⟨test0_61,13083046893315125054413,285,32405861430,12821152454967586,-25407097776640859,8771108445762839,272673068671830360490773⟩],[99129023, 99367024, 99843025, 100319026, 100795028, 101271029, 101747030, 102699033, 103651035, 104603038, 106507044, 108411049, 110315055, 114123066, 117931077, 121739088, 129355110, 136971132, 144587154, 159819198, 175051241, 190283285, 220747373, 251211460, 281675548, 342603723, 403531898, 464460073, 586316423, 708172773, 830029123, 1073741824],[1664730, 2080912, 2289003, 2497095, 2705186, 2913277, 3017322, 3121368, 3225414, 3329460, 3433505, 3537551, 3589573, 3641596, 3693619, 3745642, 3797664, 3849687, 3901710, 3953733, 4005756, 4057779, 4109802, 4161825, 4213847, 4265870, 4317893, 4369916, 4421938, 4473961, 4525984, 4578007, 4630029, 4682052, 4734075, 4786098, 4838121, 4890144, 4942167, 4994190, 5098235, 5202281, 5306326, 5410372, 5514417, 5618463, 5722509, 5826555, 6034646, 6242737, 6450828, 6658920, 6867011, 7075102, 7491285, 7907467, 8323650, 8739832, 9156015, 9988380, 10820745, 11653110, 13317841, 14982571, 16647301, 19976762, 23306222, 26635683, 33294604, 39953525, 53271367, 66589209, 79907051, 93224893, 99883814, 103213274, 104878004, 105710369, 106126552, 106334643, 106542735]⟩
theorem band0_22_ok : band0_22.check layer0 = true := by decide +kernel
def test0_62 : RawTrial := ⟨40,⟨308866147824,9⟩,⟨31105141033373,9999999999999999999999999999⟩,⟨125509739354,99999999999999⟩,⟨975286686834,9999999999999⟩,⟨2259331088551550755473543465422,44,0⟩,⟨1426424919776917149137401270458,0,58⟩,⟨2279029912850535104882123839897,34,0⟩,⟨2219737038558754544466860670430,0,49⟩,⟨2118067119971742212711589017566,0,1⟩⟩
def test0_63 : RawTrial := ⟨259,⟨240175441719,99⟩,⟨16620094810403,9999999999999999999999999999⟩,⟨468858215975,999999999999999999999999⟩,⟨103648124732,999999999999⟩,⟨2246868799465614066529619471598,45,0⟩,⟨2445705720959193253797368490566,0,91⟩,⟨1417745570568067667729019337441,31,0⟩,⟨2372099197070197949540553778040,0,50⟩,⟨1717012411773120898051051606693,0,1⟩⟩
def band0_23 : RawBand := ⟨141281907645905221402143738,-1180047201737331,0,106542734,115037401,[⟨test0_62,1675251927618188737323,40,874901563540,12619575514020852,-16277628474859524,9808350983931494,37573717212029273558075⟩,⟨test0_63,11868738052294504045794,259,34952849134,12898804371519422,-25347358237284380,8771166019230165,248205905767263008819670⟩],[106778866, 107014999, 107487264, 107959529, 108431794, 109376324, 110320855, 111265385, 112209915, 114098976, 115988036, 117877097, 121655219, 125433340, 129211462, 136767705, 144323948, 151880191, 166992677, 182105162, 197217648, 227442620, 257667591, 287892563, 348342506, 408792449, 469242392, 590142279, 711042165, 831942051, 1073741824],[1797459, 2246823, 2696188, 2920870, 3145553, 3370235, 3482576, 3594918, 3707259, 3819600, 3931941, 3988111, 4044282, 4100452, 4156623, 4212793, 4268964, 4325134, 4381305, 4437476, 4493647, 4549817, 4605988, 4662158, 4718329, 4774499, 4830670, 4886841, 4943012, 4999182, 5055353, 5111523, 5167694, 5223864, 5280035, 5336206, 5392377, 5448547, 5504718, 5560888, 5617059, 5673229, 5729400, 5841742, 5954083, 6066424, 6178765, 6291107, 6403448, 6515789, 6628130, 6740472, 6965154, 7189837, 7414519, 7639201, 7863883, 8088566, 8537931, 8987296, 9436661, 9886026, 10784756, 11683485, 12582215, 14379675, 16177134, 17974593, 21569512, 25164431, 28759350, 35949187, 43139025, 57518700, 71898375, 86278050, 100657725, 107847563, 111442482, 113239941, 114138671, 114588036, 114812718, 115037401]⟩
theorem band0_23_ok : band0_23.check layer0 = true := by decide +kernel
def test0_64 : RawTrial := ⟨38,⟨219723581065,9⟩,⟨32756135500549,9999999999999999999999999999⟩,⟨966237331271,999999999999999⟩,⟨106532863610,999999999999⟩,⟨2343530981418325773507971621082,44,0⟩,⟨2312841025426291090391473889476,0,59⟩,⟨1621273866819798576200029306880,34,0⟩,⟨2337555940756117125240233529386,0,49⟩,⟨2227557771121088496869711702763,0,1⟩⟩
def test0_65 : RawTrial := ⟨259,⟨131341269837,99⟩,⟨41924534631414,9999999999999999999999999999⟩,⟨497541773745,9999999999999999999999999⟩,⟨112670297844,999999999999⟩,⟨1936515373051275276130290980395,44,0⟩,⟨1309353664919407943304695959727,0,92⟩,⟨1550604027420058395988665963642,30,0⟩,⟨1495917383011418541957625461161,0,48⟩,⟨1823071651005917129210608535683,0,1⟩⟩
def band0_24 : RawBand := ⟨105229531918519745839223934,-1411538657487937,0,115037400,124979105,[⟨test0_64,1592337561070594829824,38,947696938175,12634434061432612,-16362841564020953,9670064566196368,35318363292494654512070⟩,⟨test0_65,11554198280297040647948,259,53727413788,12556966261336069,-25882553629600334,8526066523332274,241129462505230637406504⟩],[115271458, 115505517, 115739575, 115973634, 116441751, 116909869, 117377986, 117846104, 118782339, 119718573, 120654808, 122527278, 124399747, 126272217, 128144686, 130017156, 133762095, 137507034, 141251973, 144996913, 152486791, 159976669, 167466547, 174956426, 189936182, 204915939, 219895696, 234875453, 264834966, 294794479, 324753992, 354713506, 414632532, 474551559, 534470585, 594389612, 714227665, 834065718, 953903771, 1073741824],[976399, 1464598, 1708698, 1952798, 2196897, 2318947, 2440997, 2563047, 2685097, 2746122, 2807147, 2868172, 2929197, 2990222, 3051247, 3112272, 3173297, 3234322, 3295347, 3356372, 3417397, 3478422, 3539447, 3600472, 3661497, 3722522, 3783547, 3844572, 3905597, 3966621, 4027646, 4088671, 4149696, 4210721, 4271746, 4332771, 4393796, 4515846, 4637896, 4759946, 4881996, 5004045, 5126095, 5370195, 5614295, 5858395, 6102494, 6346594, 6834794, 7322994, 7811194, 8787593, 9763992, 10740391, 11716791, 13669589, 15622388, 19527985, 23433582, 31244776, 39055970, 46867164, 62489552, 78111940, 93734328, 109356716, 117167910, 121073507, 123026306, 124002705, 124490905, 124735005, 124979105]⟩
theorem band0_24_ok : band0_24.check layer0 = true := by decide +kernel
def test0_66 : RawTrial := ⟨34,⟨282161899711,9⟩,⟨31105141033373,9999999999999999999999999999⟩,⟨999133211991,999999999999999⟩,⟨116175791470,999999999999⟩,⟨1345653441950083540849964049068,45,0⟩,⟨2271040509041253012875000359222,0,59⟩,⟨2081987340601994214221466199654,34,0⟩,⟨2219737038558754544466860670430,0,49⟩,⟨2233945847084647676644198489862,0,1⟩⟩
def test0_67 : RawTrial := ⟨285,⟨135673982572,99⟩,⟨28496882553987,9999999999999999999999999999⟩,⟨177864338462,999999999999999999999999999⟩,⟨123567324105,999999999999⟩,⟨1562269848261946630604620475715,45,0⟩,⟨1628978537695727426420658003752,0,101⟩,⟨1601755670919224573894447102689,30,0⟩,⟨2033605493724533348317430351074,0,49⟩,⟨1812980043762267834319660083680,0,1⟩⟩
def band0_25 : RawBand := ⟨90905879457276386773723982,-1510077476136528,0,124979104,137079625,[⟨test0_66,1429215739722776354001,34,1034729903660,12690622952085216,-16370247920760426,9771630162660915,31630410855232522152769⟩,⟨test0_67,13011701111390278723790,285,58661539838,12751234862029452,-28327132061857994,8539246246027226,268452121366430395941046⟩],[125210735, 125442367, 125905630, 126368893, 126832156, 127295419, 127758682, 128685208, 129611734, 130538260, 132391312, 134244364, 136097416, 137950468, 139803521, 143509625, 147215730, 150921834, 154627939, 162040147, 169452356, 176864565, 184276774, 199101191, 213925609, 228750026, 243574444, 273223279, 302872114, 332520949, 362169784, 421467454, 480765124, 540062794, 599360464, 717955804, 836551144, 955146484, 1073741824],[1070934, 1338667, 1606401, 1740268, 1874135, 2008002, 2141869, 2275735, 2342668, 2409602, 2476535, 2543469, 2610402, 2677336, 2744269, 2811202, 2878135, 2945069, 3012002, 3078936, 3145869, 3212803, 3279736, 3346669, 3413602, 3480536, 3547469, 3614403, 3681336, 3748270, 3882137, 4016004, 4149871, 4283738, 4417604, 4551471, 4685338, 4819205, 5086938, 5354672, 5622405, 5890139, 6425607, 6961074, 7496541, 8032008, 8567476, 9638410, 10709345, 11780279, 12851214, 14993083, 17134953, 21418691, 25702429, 34269906, 42837382, 51404859, 68539812, 85674765, 102809718, 119944671, 128512148, 132795886, 134937755, 136008690, 136544157, 136811891, 137079625]⟩
theorem band0_25_ok : band0_25.check layer0 = true := by decide +kernel
def test0_68 : RawTrial := ⟨30,⟨300896373821,9⟩,⟨36101781175633,9999999999999999999999999999⟩,⟨103229134642,99999999999999⟩,⟨127989130136,999999999999⟩,⟨1277303844890654436488578938424,45,0⟩,⟨1361664863719548964520231086529,0,58⟩,⟨2220223360307077224785330464358,34,0⟩,⟨1288154597137441375844453502358,0,48⟩,⟨2264299145439920997609818767034,0,1⟩⟩
def test0_69 : RawTrial := ⟨304,⟨140333417979,99⟩,⟨19717620070178,9999999999999999999999999999⟩,⟨468078961514,999999999999999999999999999999⟩,⟨147204341,1073741823⟩,⟨2505047785995159480425715577371,45,0⟩,⟨1518702490514895214323713960077,0,110⟩,⟨1656764574907006783580005162024,30,0⟩,⟨1407096387540713862433566656492,0,49⟩,⟨1810956141200072434339688417784,0,1⟩⟩
def band0_26 : RawBand := ⟨91367257659489395445943461,-1527481059493556,0,137079624,152796563,[⟨test0_68,1257345309019292914069,30,1161951157263,12669454583183003,-16296496346283917,9797735144579338,27695362280323758141371⟩,⟨test0_69,14167698192560127585161,304,57306583597,12942974055401173,-30888871943306808,8552958162404610,289522210701102851803619⟩],[137536978, 137994333, 138451687, 138909042, 139823751, 140738460, 141653169, 142567878, 144397297, 146226715, 148056133, 149885551, 151714970, 155373806, 159032643, 162691480, 166350317, 173667990, 180985664, 188303337, 195621011, 210256358, 224891705, 239527052, 254162399, 283433092, 312703786, 341974480, 371245174, 429786561, 488327949, 546869336, 605410724, 722493499, 839576274, 956659049, 1073741824],[1193723, 1492153, 1790584, 1939799, 2089015, 2238230, 2387446, 2462053, 2536661, 2611268, 2685876, 2760483, 2835091, 2909699, 2984307, 3058914, 3133522, 3208130, 3282738, 3357345, 3431953, 3506561, 3581169, 3655776, 3730384, 3879599, 4028814, 4178030, 4327245, 4476461, 4625676, 4774892, 4924107, 5073322, 5371753, 5670184, 5968615, 6267045, 6565476, 7162338, 7759199, 8356061, 8952923, 9549785, 10743508, 11937231, 13130954, 14324677, 15518400, 16712123, 19099570, 21487016, 23874462, 28649355, 33424247, 38199140, 47748925, 57298710, 76398281, 95497851, 114597422, 133696992, 143246777, 148021670, 150409116, 151602839, 152199701, 152796563]⟩
theorem band0_26_ok : band0_26.check layer0 = true := by decide +kernel
def test0_70 : RawTrial := ⟨26,⟨258109046460,9⟩,⟨57611647183613,9999999999999999999999999999⟩,⟨104317909484,99999999999999⟩,⟨143588391452,999999999999⟩,⟨1795927477447699875282848857275,44,0⟩,⟨2195879390118545461409841851203,0,58⟩,⟨1904508609336518305334803038208,34,0⟩,⟨2055652262895036651612784233443,0,48⟩,⟨2304079979166484991690037864807,0,1⟩⟩
def test0_71 : RawTrial := ⟨250,⟨128487587564,99⟩,⟨37908783034065,9999999999999999999999999999⟩,⟨716862130920,99999999999999999999999999999⟩,⟨155658255046,999999999999⟩,⟨1479387948259621730373613181800,45,0⟩,⟨1397412400155905825213707778653,0,105⟩,⟨1516913693623122234198357033615,30,0⟩,⟨1352630577966502714744322412901,0,48⟩,⟨1905903310101407774440458865017,0,1⟩⟩
def band0_27 : RawBand := ⟨103483538551441439555453926,-1500594391043259,0,152796562,175248071,[⟨test0_70,1076000265000009996467,26,1334964594888,12526360400218133,-16102439855775887,9735448669176602,23543981019323347342545⟩,⟨test0_71,11274992367439442557310,250,71391791535,12729098757547942,-29515296977538837,8517146211773376,233284761199973606979926⟩],[153246242, 153695922, 154145602, 154595283, 155494643, 156394004, 157293364, 158192725, 159991446, 161790167, 163588888, 165387609, 167186331, 170783773, 174381216, 177978658, 181576101, 188770985, 195965870, 203160755, 210355640, 224745409, 239135179, 253524949, 267914719, 296694258, 325473798, 354253337, 383032877, 440591956, 498151035, 555710114, 613269193, 728387350, 843505508, 958623666, 1073741824],[1369125, 1711406, 1882547, 2053688, 2224828, 2395969, 2567110, 2652680, 2738251, 2823821, 2909391, 2994961, 3080532, 3166102, 3251672, 3337242, 3422813, 3508383, 3593953, 3679523, 3765094, 3850664, 3936235, 4021805, 4107376, 4192946, 4278516, 4364086, 4449657, 4535227, 4620798, 4791939, 4963079, 5134220, 5305361, 5476502, 5647642, 5818783, 6161064, 6503345, 6845627, 7187908, 7530190, 8214753, 8899315, 9583878, 10268441, 10953004, 12322129, 13691255, 15060380, 16429506, 19167757, 21906008, 24644259, 27382510, 32859012, 38335514, 43812017, 54765021, 65718026, 87624035, 109530044, 131436053, 153342062, 164295066, 169771568, 172509819, 173878945, 174563508, 174905789, 175248071]⟩
theorem band0_27_ok : band0_27.check layer0 = true := by decide +kernel
def test0_72 : RawTrial := ⟨22,⟨308442514438,9⟩,⟨57680151069090,9999999999999999999999999999⟩,⟨100164922237,99999999999999⟩,⟨166855246683,999999999999⟩,⟨2084458415197354914840377443077,44,0⟩,⟨2110966601829283023409786816613,0,58⟩,⟨2275904050189486700509472699187,34,0⟩,⟨2058096563207247690710968567533,0,48⟩,⟨2336355885296666983179418405919,0,1⟩⟩
def test0_73 : RawTrial := ⟨266,⟨128937152830,99⟩,⟨23968796784658,9999999999999999999999999999⟩,⟨131223947962,99999999999999999999999999999999⟩,⟨182599991176,999999999999⟩,⟨1372379697831917354793837957575,46,0⟩,⟨1324946638766797029603424648867,0,118⟩,⟨1522221223483174175432909206323,30,0⟩,⟨1710470495392058021827169443141,0,49⟩,⟨1947992848057788135488220479680,0,1⟩⟩
def band0_28 : RawBand := ⟨84823289045911631938493082,-1665920754449533,0,175248070,209186089,[⟨test0_72,913676121475010314004,22,1581438343810,12586861616296903,-16118454392056181,9807793628545268,19795585817565802944754⟩,⟨test0_73,12292140252845520986880,266,80102388577,12980084156679109,-33196095592992975,8518564574252049,251527207350189120181562⟩],[175686787, 176125505, 176564222, 177002940, 177880375, 178757811, 179635246, 180512681, 182267552, 184022422, 185777293, 187532163, 189287034, 192796775, 196306516, 199816257, 203325999, 210345481, 217364964, 224384446, 231403929, 245442894, 259481859, 273520824, 287559789, 315637718, 343715648, 371793578, 399871508, 456027367, 512183227, 568339087, 624494947, 736806666, 849118385, 961430104, 1073741824],[817133, 1225699, 1429982, 1634266, 1838549, 1940690, 2042832, 2144973, 2247115, 2349257, 2400328, 2451399, 2502469, 2553540, 2604611, 2655682, 2706752, 2757823, 2808894, 2859965, 2911035, 2962106, 3013177, 3064248, 3115319, 3166390, 3268532, 3370673, 3472815, 3574956, 3677098, 3779239, 3881381, 3983523, 4085665, 4289948, 4494231, 4698514, 4902798, 5107081, 5311364, 5719931, 6128498, 6537065, 6945631, 7354198, 8171331, 8988464, 9805597, 10622730, 11439863, 13074130, 14708396, 16342662, 17976928, 19611195, 21245461, 22879728, 26148261, 29416793, 32685326, 39222391, 45759456, 52296522, 65370652, 78444783, 104593044, 130741305, 156889566, 183037827, 196111958, 202649023, 205917556, 207551822, 208368955, 208777522, 209186089]⟩
theorem band0_28_ok : band0_28.check layer0 = true := by decide +kernel
def test0_74 : RawTrial := ⟨17,⟨364159407003,9⟩,⟨67014731249269,9999999999999999999999999999⟩,⟨116642963721,99999999999999⟩,⟨199853094544,999999999999⟩,⟨2148920526191361635242157256213,44,0⟩,⟨1428032677271027927228613608820,0,57⟩,⟨1343511076640528455935335176601,35,0⟩,⟨2391165513820729215975873578881,0,48⟩,⟨2380239999962263087851861412677,0,1⟩⟩
def test0_75 : RawTrial := ⟨197,⟨164279767343,99⟩,⟨21449056683684,9999999999999999999999999999⟩,⟨891762412389,9999999999999999999999999999999⟩,⟨226013398560,999999999999⟩,⟨1898216546389824083042859415767,46,0⟩,⟨2517946141273612449526741882052,0,113⟩,⟨1939473168966107897474742296248,30,0⟩,⟨1530655833125366828127699517209,0,49⟩,⟨2104136367176508517297374082692,0,1⟩⟩
def band0_29 : RawBand := ⟨96656838357731499330411324,-1704199893062030,0,209186088,264128707,[⟨test0_74,705572315396381270040,17,1965990586809,12599229496621496,-15995696050585040,9875226160705895,15033691342706948743512⟩,⟨test0_75,9005590765069229354417,197,120207387978,13111804564309595,-31527986732377422,8616936356788461,186470824865378643619185⟩],[209608234, 210030380, 210452526, 210874673, 211718965, 212563258, 213407550, 214251843, 215940429, 217629014, 219317600, 221006185, 222694771, 226071941, 229449112, 232826283, 236203454, 242957795, 249712137, 256466479, 263220821, 276729504, 290238188, 303746871, 317255555, 344272921, 371290288, 398307655, 425325022, 479359755, 533394489, 587429222, 641463956, 749533423, 857602890, 965672357, 1073741824],[1031752, 1547628, 1805566, 1934535, 2063505, 2192474, 2321443, 2385927, 2450412, 2514896, 2579381, 2643865, 2708350, 2772834, 2837319, 2901803, 2966288, 3030773, 3095258, 3159742, 3224227, 3288711, 3353196, 3417680, 3482165, 3546649, 3611134, 3675618, 3740103, 3804587, 3869072, 3933556, 3998041, 4127011, 4255980, 4384949, 4513918, 4642887, 4771856, 4900825, 5158763, 5416701, 5674639, 5932577, 6190516, 6706392, 7222269, 7738145, 8254022, 9285774, 10317527, 11349280, 12381033, 14444538, 16508044, 18571549, 20635055, 24762066, 28889077, 33016088, 37143099, 41270110, 49524132, 57778154, 66032176, 82540220, 99048264, 132064353, 165080441, 198096530, 231112618, 247620662, 255874684, 260001695, 262065201, 263096954, 263612830, 264128707]⟩
theorem band0_29_ok : band0_29.check layer0 = true := by decide +kernel
def test0_76 : RawTrial := ⟨10,⟨463047579024,9⟩,⟨50699682845648,9999999999999999999999999999⟩,⟨491085356713,99999999999999⟩,⟨205866159810,999999999999⟩,⟨1462949996639823887075336495059,45,0⟩,⟨2274267528351568223011465854031,0,56⟩,⟨1708344036878198944694092483788,35,0⟩,⟨1809025134059376057895562090333,0,48⟩,⟨2472240022879770932080138846787,0,1⟩⟩
def test0_77 : RawTrial := ⟨76,⟨158886982684,99⟩,⟨10145561416880,9999999999999999999999999999⟩,⟨281579693323,9999999999999999999999⟩,⟨304225591092,999999999999⟩,⟨1350452875282914983692929145868,48,0⟩,⟨1400962832672102787896248459138,0,85⟩,⟨1875806405158619874961760882524,30,0⟩,⟨1448022912344858917209014007407,0,50⟩,⟨2444506699917861925502654521430,0,1⟩⟩
def test0_78 : RawTrial := ⟨325,⟨105972280204,99⟩,⟨19666067770127,9999999999999999999999999999⟩,⟨94576,99999999999999999999999999999999999999999999⟩,⟨325258656,1073741823⟩,⟨1387398536241913926135996272496,47,0⟩,⟨1806621871732905925899429353385,0,179⟩,⟨2502199723104383284394122459217,29,0⟩,⟨1403417492475640108038352405006,0,49⟩,⟨1907597094819066660887334742465,0,1⟩⟩
def band0_30 : RawBand := ⟨94345352047594237610552775,-1710775387853914,0,264128706,388643762,[⟨test0_76,418219818109946155841,10,2907961443520,12724561389690580,-15525246380000698,9972782665008543,8474360185111680985515⟩,⟨test0_77,3453807343184356098224,76,152339261531,13536493647309713,-23884767010053397,8603382245374557,72618335610770937219502⟩,⟨test0_78,15621088724599767179136,325,52927666770,13265979016392576,-50240148435986587,8438912478118072,309569082777606671717792⟩],[264919343, 265709981, 267291257, 268872532, 270453808, 272035083, 273616359, 276778910, 279941461, 283104012, 289429115, 295754217, 302079320, 308404422, 314729525, 327379730, 340029935, 352680140, 365330345, 390630755, 415931165, 441231575, 466531985, 517132805, 567733625, 618334445, 668935265, 770136904, 871338544, 1073741824],[759069, 1138604, 1518139, 1707906, 1897674, 2087441, 2277209, 2466976, 2561860, 2656744, 2751627, 2846511, 2941395, 3036279, 3131162, 3226046, 3320929, 3415813, 3510696, 3605580, 3700464, 3795348, 3890231, 3985115, 4079999, 4174883, 4269766, 4364650, 4554418, 4744185, 4933953, 5123720, 5313488, 5503255, 5693023, 5882790, 6072558, 6262325, 6452092, 6641859, 6831627, 7021394, 7211162, 7400929, 7590697, 7970232, 8349767, 8729302, 9108837, 9488372, 9867907, 10247442, 10626977, 11006512, 11386047, 11765582, 12145117, 12524651, 12714418, 12904186, 13093953, 13283721, 13473488, 13663256, 13853023, 14042791, 14232558, 14422326, 14612093, 14801861, 14991628, 15181396, 15371163, 15560931, 15750698, 15940466, 16130233, 16320001, 16509768, 16699536, 16889303, 17079071, 17268838, 17458606, 17648373, 17838141, 18027908, 18217676, 18312559, 18407443, 18502326, 18597210, 18692093, 18786977, 18881861, 18976745, 19071628, 19166512, 19261396, 19356280, 19451163, 19546047, 19640931, 19735815, 19830698, 19925582, 20020466, 20115350, 20210233, 20305117, 20400001, 20494885, 20589768, 20684652, 20779536, 20874420, 20969303, 21064187, 21159071, 21253955, 21348838, 21443722, 21538606, 21633490, 21728373, 21823257, 21918141, 22013025, 22107908, 22202792, 22297676, 22392560, 22487443, 22582327, 22677211, 22772095, 22866978, 22961862, 23056746, 23151630, 23246513, 23341397, 23436281, 23531165, 23626048, 23720932, 23815816, 23910700, 24005583, 24100467, 24195351, 24290235, 24385118, 24480002, 24574885, 24669769, 24859536, 25049304, 25239071, 25428839, 25618606, 25808374, 25998141, 26187909, 26377676, 26567444, 26757211, 26946979, 27136746, 27326514, 27516281, 27706048, 27895815, 28085583, 28275350, 28465118, 28654885, 28844653, 29034420, 29224188, 29413955, 29603723, 29983258, 30362793, 30742327, 31121862, 31501397, 31880932, 32260467, 32640002, 33019537, 33399072, 33778607, 34158142, 34537677, 34917212, 35676282, 36435352, 37194421, 37953491, 38712561, 39471631, 40230701, 40989771, 41748841, 42507911, 44026050, 45544190, 47062330, 48580470, 50098609, 51616749, 54653028, 57689307, 60725587, 63761866, 66798146, 72870705, 78943263, 85015822, 97160940, 109306057, 121451175, 145741410, 170031645, 194321881, 242902351, 291482821, 315773056, 340063291, 364353526, 376498644, 382571203, 385607482, 387125622, 387884692, 388264227, 388643762]⟩
theorem band0_30_ok : band0_30.check layer0 = true := by decide +kernel
def test0_79 : RawTrial := ⟨43,⟨799695945204,99⟩,⟨91689188427639,99999999999999999999999999999⟩,⟨403167871144,999999999999999999999⟩,⟨490000000000,999999999999⟩,⟨2406787381647639358520495921085,48,0⟩,⟨2266017476216293234322038732831,0,82⟩,⟨2360285830368979157358576129802,32,0⟩,⟨1308631826294297603158947987865,0,50⟩,⟨2429466680840746363421477647183,0,1⟩⟩
def band0_31 : RawBand := ⟨152435612516265820838103665,-2647152062965657,404975184721294,388643761,1073741824,[⟨test0_79,1967130446223323525980,43,1486595764494,13771149596623155,-22845071543473577,9259627259946852,40963781274217467794504⟩],[389981843, 391319925, 392658007, 393996089, 396672253, 399348418, 402024582, 404700746, 407376910, 410053075, 415405403, 420757732, 426110060, 431462389, 436814717, 442167046, 452871703, 463576360, 474281018, 484985675, 495690332, 506394989, 517099647, 538508961, 559918276, 581327590, 602736905, 645555534, 688374163, 731192792, 774011421, 816830050, 902467308, 988104566, 1073741824],[1048576, 2097152, 2621440, 2883584, 3145728, 3407872, 3538944, 3670016, 3801088, 3932160, 4063232, 4194304, 4325376, 4456448, 4587520, 4718592, 4980736, 5242880, 5505024, 5767168, 6291456, 6815744, 7340032, 8388608, 9437184, 10485760, 12582912, 16777216, 25165824, 33554432, 67108864, 134217728, 201326592, 234881024, 251658240, 268435456, 276824064, 285212672, 293601280, 301989888, 310378496, 314572800, 318767104, 322961408, 327155712, 331350016, 335544320, 337641472, 339738624, 341835776, 343932928, 346030080, 348127232, 350224384, 352321536, 354418688, 356515840, 358612992, 360710144, 362807296, 364904448, 367001600, 369098752, 370147328, 371195904, 372244480, 373293056, 374341632, 375390208, 376438784, 377487360, 378535936, 379584512, 381681664, 383778816, 385875968, 387973120, 390070272, 392167424, 394264576, 396361728, 398458880, 400556032, 402653184, 404750336, 406847488, 408944640, 411041792, 413138944, 415236096, 419430400, 423624704, 427819008, 432013312, 436207616, 440401920, 444596224, 452984832, 461373440, 469762048, 478150656, 486539264, 503316480, 520093696, 536870912, 570425344, 603979776, 671088640, 738197504, 805306368, 939524096, 1073741824]⟩
theorem band0_31_ok : band0_31.check layer0 = true := by decide +kernel
end Lvm6.Balanced.Adaptive.DensePrefix
namespace Lvm6.Balanced.Adaptive.DensePruning
open DensePrefix
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def rows0 : List RawBand := [band0_0,band0_1,band0_2,band0_3,band0_4,band0_5,band0_6,band0_7,band0_8,band0_9,band0_10,band0_11,band0_12,band0_13,band0_14,band0_15,band0_16,band0_17,band0_18,band0_19,band0_20,band0_21,band0_22,band0_23,band0_24,band0_25,band0_26,band0_27,band0_28,band0_29,band0_30,band0_31]
noncomputable def cover0 : LayerCover 0 := by
  refine layerCover 0 rows0 (by decide +kernel) ?_
  change rows0.all (fun b => b.check layer0) = true
  simp only [rows0,List.all_cons,List.all_nil,band0_0_ok,band0_1_ok,band0_2_ok,band0_3_ok,band0_4_ok,band0_5_ok,band0_6_ok,band0_7_ok,band0_8_ok,band0_9_ok,band0_10_ok,band0_11_ok,band0_12_ok,band0_13_ok,band0_14_ok,band0_15_ok,band0_16_ok,band0_17_ok,band0_18_ok,band0_19_ok,band0_20_ok,band0_21_ok,band0_22_ok,band0_23_ok,band0_24_ok,band0_25_ok,band0_26_ok,band0_27_ok,band0_28_ok,band0_29_ok,band0_30_ok,band0_31_ok,Bool.true_and]
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePrefix
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def layer1 : Layer := ⟨8388608,4099,23500,8388608,83⟩
def test1_0 : RawTrial := ⟨842,⟨877547560984,99⟩,⟨26307034406658,99999999999999999999999999999⟩,⟨497986953767,9999999999⟩,⟨231926,1073741823⟩,⟨1893247581034810887139381591162,39,0⟩,⟨2337217991087907614212409381014,0,47⟩,⟨1295031621745963819617280872939,33,0⟩,⟨1501866166353557232562260731657,0,52⟩,⟨1980802546548997885855490241996,0,2⟩⟩
def band1_0 : RawBand := ⟨104575630930191955697460867,-151986343298863,0,0,3083200,[⟨test1_0,3203887973931202036998,842,20085470372,11140415330455727,-12980884198117745,9297352153486221,56637227128474600971830⟩],[524288, 786432, 1048576, 1310720, 1572864, 1835008, 2097152, 2359296, 2621440, 2883584, 3145728, 3670016, 4194304, 4718592, 5242880, 6291456, 7340032, 8388608, 10485760, 12582912, 16777216, 20971520, 25165824, 33554432, 50331648, 67108864, 100663296, 134217728, 201326592, 268435456, 402653184, 536870912, 805306368, 1073741824],[770800, 1541600, 1927000, 2312400, 2697800, 2890500, 3083200]⟩
theorem band1_0_ok : band1_0.check layer1 = true := by decide +kernel
def test1_1 : RawTrial := ⟨714,⟨230432920597,99⟩,⟨23079481419916,99999999999999999999999999999⟩,⟨315372089065,999999999999⟩,⟨1396489,1073741823⟩,⟨1624244300352864536816340677601,42,0⟩,⟨1662143951254306751086194380336,0,54⟩,⟨1360235876561589705645169982832,31,0⟩,⟨1317605464217007271678512813557,0,52⟩,⟨1921534606597527650048201957683,0,1⟩⟩
def band1_1 : RawBand := ⟨35981275607694119711145567,-254956981633309,0,3083199,3391128,[⟨test1_1,2905690383348026255549,714,39041642267,11922607707453613,-15089623501054909,8754350197446447,46591502481565044076969⟩],[3605981, 4128764, 5174329, 7265459, 11447719, 19812240, 36541281, 69999363, 136915527, 270747855, 538412511, 1073741824],[423891, 635836, 741809, 847782, 953754, 1059727, 1165700, 1271673, 1377645, 1483618, 1589591, 1695564, 1907509, 2119455, 2331400, 2543346, 2755291, 2967237, 3179182, 3285155, 3391128]⟩
theorem band1_1_ok : band1_1.check layer1 = true := by decide +kernel
def test1_2 : RawTrial := ⟨564,⟨796736921336,99⟩,⟨97428914420476,999999999999999999999999999999⟩,⟨448428116828,999999999999⟩,⟨1411370,1073741823⟩,⟨1944298321439046513385086877165,43,0⟩,⟨1995400271069423772526522896929,0,55⟩,⟨2351552333408820099033564614492,32,0⟩,⟨2224883092951532694036946554444,0,54⟩,⟨1759244977359513367110550136495,0,1⟩⟩
def band1_2 : RawBand := ⟨30626235790616849087044741,-304999455386019,0,3391127,5265355,[⟨test1_2,2361798329503390196845,564,51029328114,12277120079016214,-15296892429599156,9258121892113472,38164663262218057818325⟩],[3521785, 3652443, 3913759, 4175075, 4436391, 4959023, 5481655, 6526919, 7572184, 9662712, 11753241, 20115356, 36839586, 70288045, 137184964, 270978801, 538566475, 1073741824],[329084, 493626, 575897, 617033, 658169, 699304, 740440, 781575, 822711, 863846, 884414, 904982, 925549, 946117, 966685, 987253, 1028388, 1069524, 1110659, 1151795, 1192930, 1234066, 1275202, 1316338, 1357473, 1398609, 1480880, 1563151, 1645422, 1727693, 1809964, 1974507, 2139049, 2303592, 2468134, 2632677, 2961761, 3290846, 3619931, 3949016, 4278100, 4607185, 4771727, 4936270, 5100812, 5183083, 5224219, 5265355]⟩
theorem band1_2_ok : band1_2.check layer1 = true := by decide +kernel
def test1_3 : RawTrial := ⟨559,⟨176783083539,99⟩,⟨29832134984078,99999999999999999999999999999⟩,⟨380474268022,9999999999999⟩,⟨3467524,1073741823⟩,⟨1560073368244903965780369421871,43,0⟩,⟨2073571164676746595380228677598,0,57⟩,⟨2087086272287886876367689990799,30,0⟩,⟨1703113832980722908522017467320,0,52⟩,⟨2102923701950184623578970662845,0,1⟩⟩
def band1_3 : RawBand := ⟨22703408349758191734352580,-661487569871275,0,5265354,7336268,[⟨test1_3,2323765679634985766300,559,67192645627,12187713573365154,-15844237583253730,8646723564366629,36172221779512362485068⟩],[5297961, 5330568, 5395783, 5460997, 5526212, 5656641, 5787071, 6047929, 6308788, 6830505, 7352222, 8395656, 9439090, 11525958, 13612826, 17786562, 21960298, 30307770, 38655243, 55350188, 72045133, 105435022, 138824912, 205604691, 272384471, 405944030, 539503589, 806622706, 1073741824],[229258, 343887, 401201, 429858, 458516, 487173, 515830, 544487, 558816, 573145, 587473, 601802, 616130, 630459, 644787, 659116, 673445, 687774, 702102, 716431, 730759, 745088, 759416, 773745, 788074, 802403, 816731, 831060, 859718, 888375, 917033, 945690, 974347, 1031662, 1088976, 1146291, 1203605, 1260920, 1375550, 1490179, 1604808, 1834067, 2063325, 2292583, 2751100, 3209617, 3668134, 4585167, 5502201, 6419234, 6877751, 7107009, 7221638, 7278953, 7307610, 7336268]⟩
theorem band1_3_ok : band1_3.check layer1 = true := by decide +kernel
def test1_4 : RawTrial := ⟨443,⟨428674961092,99⟩,⟨11476134926990,99999999999999999999999999999⟩,⟨154922032193,9999999999999⟩,⟨5263720,1073741823⟩,⟨1539029785992284394989836184238,45,0⟩,⟨1299206370684354530462160263364,0,59⟩,⟨2530450335973183368469926683607,31,0⟩,⟨1310342967658300548411736139035,0,53⟩,⟨2128663981428844730708209659560,0,1⟩⟩
def band1_4 : RawBand := ⟨29119663533455218942032311,-715016697030684,0,7336267,9424227,[⟨test1_4,1924863699118690184119,443,82438483332,12745148664892982,-16597038735007286,9006421541099996,29530713892542940273967⟩],[7466443, 7596619, 7856972, 8117325, 8377678, 8898384, 9419090, 10460501, 11501913, 13584736, 15667560, 19833206, 23998853, 32330146, 40661440, 57324027, 73986614, 107311787, 140636961, 207287308, 273937656, 407238350, 540539045, 807140434, 1073741824],[294507, 441760, 515387, 589014, 625827, 662640, 699453, 736267, 773080, 791487, 809894, 828300, 846707, 865114, 883521, 901927, 920334, 957147, 993960, 1030774, 1067587, 1104401, 1141214, 1178028, 1251654, 1325281, 1398908, 1472535, 1619788, 1767042, 2061549, 2356056, 2945070, 3534084, 4123098, 4712113, 5890141, 7068170, 8246198, 8835212, 9129719, 9276973, 9350600, 9424227]⟩
theorem band1_4_ok : band1_4.check layer1 = true := by decide +kernel
def test1_5 : RawTrial := ⟨378,⟨492755435187,99⟩,⟨11824878358839,99999999999999999999999999999⟩,⟨800060307293,99999999999999⟩,⟨7011329,1073741823⟩,⟨1989544036064203592016530508338,45,0⟩,⟨1382670550155245541273681419400,0,60⟩,⟨1454357344906982035096267883806,32,0⟩,⟨1350162428334528021545814418954,0,53⟩,⟨2183442560639059859764938882284,0,1⟩⟩
def band1_5 : RawBand := ⟨32265481786902244257239487,-793333198346775,0,9424226,11546175,[⟨test1_5,1655428377889369234195,378,99227779473,12849411690746130,-16853229705828789,9062994530341591,25183827307704684847227⟩],[9554147, 9684069, 9943912, 10203755, 10463598, 10983284, 11502971, 12542343, 13581716, 15660461, 17739207, 21896697, 26054188, 34369169, 42684150, 59314112, 75944075, 109204000, 142463925, 208983775, 275503625, 408543325, 541583025, 807662424, 1073741824],[360817, 451021, 541226, 631430, 676532, 721635, 766737, 789288, 811839, 834390, 856941, 879492, 902044, 924595, 947146, 969697, 992248, 1014799, 1037350, 1059901, 1082453, 1105004, 1127555, 1172657, 1217759, 1262862, 1307964, 1353066, 1443271, 1533475, 1623680, 1804089, 1984498, 2164907, 2525725, 2886543, 3608179, 4329815, 5773087, 7216359, 8659631, 10102903, 10824539, 11185357, 11365766, 11455970, 11546175]⟩
theorem band1_5_ok : band1_5.check layer1 = true := by decide +kernel
def test1_6 : RawTrial := ⟨353,⟨415989180310,99⟩,⟨24838633346387,99999999999999999999999999999⟩,⟨295785273021,99999999999999⟩,⟨9439916,1073741823⟩,⟨1275235296123030260233400012332,45,0⟩,⟨2147501844627909549839047147448,0,61⟩,⟨2455566703505747521641097933619,31,0⟩,⟨1418035285344006437266789684973,0,52⟩,⟨2185079519109789319509243022907,0,1⟩⟩
def band1_6 : RawBand := ⟨30527050661898474327413005,-946509370035493,0,11546174,13768021,[⟨test1_6,1524055530989365290936,353,116609627560,12668796413648972,-16955911235472709,8994222937248346,23088444159570400735032⟩],[11611005, 11675836, 11805499, 11935161, 12064824, 12324149, 12583474, 13102124, 13620774, 14658074, 15695375, 16732675, 17769976, 19844577, 21919178, 23993779, 28142981, 32292182, 36441384, 44739788, 61336595, 77933402, 111127016, 144320630, 210707858, 277095086, 409869542, 542643999, 808192911, 1073741824],[215125, 430250, 537812, 591593, 645375, 672265, 699156, 726047, 752938, 779828, 806719, 820164, 833610, 847055, 860501, 873946, 887391, 900836, 914282, 927727, 941172, 954617, 968063, 994953, 1021844, 1048735, 1075626, 1102516, 1129407, 1156297, 1183188, 1236969, 1290751, 1344532, 1398313, 1505876, 1613439, 1721002, 1936127, 2151252, 2581503, 3011754, 3442005, 4302506, 5163007, 6884010, 8605012, 10326015, 12047018, 12907519, 13337770, 13552895, 13660458, 13768021]⟩
theorem band1_6_ok : band1_6.check layer1 = true := by decide +kernel
def test1_7 : RawTrial := ⟨314,⟨536989675945,99⟩,⟨19217873912007,99999999999999999999999999999⟩,⟨181097954117,99999999999999⟩,⟨11506303,1073741823⟩,⟨2009001949709302317247508168778,45,0⟩,⟨2034595976360094569542262517167,0,62⟩,⟨1584913779876210515791687398195,32,0⟩,⟨2194293295970083985516607888230,0,53⟩,⟨2218721864933751874166126931706,0,1⟩⟩
def band1_7 : RawBand := ⟨31772825046314699015927778,-1032891846915615,0,13768020,16196659,[⟨test1_7,1375205370665949700883,314,134588219119,12853363918205318,-17259317907366985,9097903779479870,20688117340901455584139⟩],[13832715, 13897411, 13962106, 14026802, 14156193, 14285585, 14544367, 14803150, 15061932, 15320715, 15838281, 16355846, 16873411, 17908542, 18943672, 19978803, 22049065, 24119326, 26189587, 30330110, 34470632, 38611155, 46892201, 55173246, 63454291, 80016382, 96578472, 113140563, 146264745, 179388926, 212513108, 278761471, 345009833, 411258196, 543754922, 676251647, 808748373, 1073741824],[253072, 379608, 506145, 569413, 632681, 664315, 695949, 727583, 743400, 759218, 775035, 790852, 806669, 822486, 838303, 846211, 854120, 862028, 869937, 877845, 885754, 893662, 901571, 909479, 917388, 925296, 933205, 941113, 949022, 956930, 964839, 972747, 980656, 988564, 996473, 1004382, 1012291, 1020199, 1028108, 1043925, 1059742, 1075559, 1091376, 1107193, 1123010, 1138827, 1154644, 1170461, 1202095, 1233729, 1265363, 1296997, 1328631, 1391899, 1455167, 1518436, 1644972, 1771509, 1898045, 2024582, 2277654, 2530727, 3036873, 4049164, 5061455, 6073746, 8098329, 10122911, 12147494, 14172076, 15184367, 15690513, 15943586, 16070122, 16133390, 16196659]⟩
theorem band1_7_ok : band1_7.check layer1 = true := by decide +kernel
def test1_8 : RawTrial := ⟨244,⟨322631654605,99⟩,⟨28623773739098,99999999999999999999999999999⟩,⟨227092675551,99999999999999⟩,⟨122154481851,9999999999999⟩,⟨1537560725459076001386584962338,45,0⟩,⟨1900025017351904276416960346639,0,61⟩,⟨1904481140614580840138779761049,31,0⟩,⟨1634128601026602662644356541160,0,52⟩,⟨2361758122376953708715779788784,0,1⟩⟩
def test1_9 : RawTrial := ⟨1851,⟨633647583589,999⟩,⟨14310357256428,99999999999999999999999999999⟩,⟨301112293197,999999999999999999999999⟩,⟨15051697,1073741823⟩,⟨1764634992757579568221770182255,46,0⟩,⟨2163854808295793338327724077711,0,95⟩,⟨1496158057707200967502927570665,29,0⟩,⟨1633953950082788261666039232874,0,53⟩,⟨1756937171425102798521695600064,0,1⟩⟩
def band1_8 : RawBand := ⟨18668759929163284305933605,-1381352755670690,0,16196658,18925161,[⟨test1_8,1059296740546032371603,244,160512006176,12744760859044263,-17005631244491729,8891017882074957,15780638338271556618067⟩,⟨test1_9,8303147755354253553525,1851,6267740209,13082172347008654,-26522979888897010,8230076522664206,121924930747774196104373⟩],[16228931, 16261205, 16325752, 16390299, 16454847, 16583942, 16713037, 16842131, 16971226, 17229416, 17487605, 17745795, 18262175, 18778554, 19294934, 20327693, 21360452, 22393211, 24458729, 26524247, 28589765, 32720801, 36851836, 40982872, 49244944, 57507015, 65769087, 82293230, 98817373, 115341516, 148389803, 181438089, 214486376, 280582949, 346679522, 412776095, 544969241, 677162386, 809355532, 1073741824],[147852, 221778, 295705, 332668, 369631, 406594, 425076, 443558, 462039, 480521, 499002, 508243, 517484, 526724, 535965, 545206, 554447, 563688, 572929, 582170, 591411, 600651, 609892, 619133, 628374, 637614, 646855, 656096, 665337, 674577, 683818, 693059, 702300, 711540, 720781, 730022, 739263, 748503, 757744, 766985, 776226, 785466, 794707, 803948, 813189, 822429, 831670, 850152, 868634, 887116, 905597, 924079, 942560, 961042, 979523, 998005, 1034969, 1071932, 1108895, 1145858, 1182822, 1256748, 1330674, 1404600, 1478527, 1626380, 1774233, 1922086, 2069939, 2365645, 2661350, 2957056, 3548467, 4139878, 4731290, 5914112, 7096935, 9462580, 11828225, 14193870, 16559515, 17742338, 18333749, 18629455, 18777308, 18851234, 18888197, 18925161]⟩
theorem band1_8_ok : band1_8.check layer1 = true := by decide +kernel
def test1_12 : RawTrial := ⟨218,⟨245693146493,99⟩,⟨30000737679817,99999999999999999999999999999⟩,⟨153610157817,99999999999999⟩,⟨145265287860,9999999999999⟩,⟨1744534959795440496732507359162,45,0⟩,⟨1347042105005891648544167671371,0,61⟩,⟨1450316350676951955998140174172,31,0⟩,⟨1712739345319822617458737900065,0,52⟩,⟨2410182796501475941583043152321,0,1⟩⟩
def test1_13 : RawTrial := ⟨2128,⟨100907869601,99⟩,⟨10303558292757,99999999999999999999999999999⟩,⟨437189777363,9999999999999999999999999999⟩,⟨275563,16777215⟩,⟨1435831728418067883299312789712,47,0⟩,⟨1853089217462075035455760767132,0,108⟩,⟨2382619708668899038958671343124,29,0⟩,⟨2352916767999805976588135642526,0,54⟩,⟨1414390810368223911917998968636,0,1⟩⟩
def band1_9 : RawBand := ⟨20371718680020560156999398,-1429812935313873,0,18925160,20388101,[⟨test1_12,950127633713820299171,218,177947717927,12796045351685560,-17145305733608660,8780389665399495,14036076303724688456787⟩,⟨test1_13,9700954974074492761193,2128,5870037913,13279913270605381,-30245112476300950,8419026764132483,142050316981644924783801⟩],[19053921, 19182683, 19440207, 19697730, 19955254, 20470301, 20985348, 21500395, 22015442, 23045537, 24075631, 25105726, 27165915, 29226103, 31286292, 35406670, 39527047, 43647425, 51888180, 60128935, 68369690, 84851201, 101332711, 117814222, 150777243, 183740263, 216703284, 282629326, 348555367, 414481409, 546333492, 678185575, 810037658, 1073741824],[159282, 238923, 318564, 398205, 438025, 477846, 517666, 557487, 597307, 637128, 676948, 716769, 756589, 796410, 836230, 876051, 915871, 955692, 995512, 1035333, 1075153, 1114974, 1154794, 1194615, 1234435, 1274256, 1314076, 1353897, 1433538, 1513179, 1592820, 1672461, 1752102, 1831743, 1911384, 2070666, 2229948, 2389230, 2548512, 2867076, 3185640, 3822768, 4459896, 5097025, 6371281, 7645537, 10194050, 12742562, 15291075, 17839588, 19113844, 19750972, 20069536, 20228818, 20308459, 20388101]⟩
theorem band1_9_ok : band1_9.check layer1 = true := by decide +kernel
def test1_14 : RawTrial := ⟨203,⟨249133876555,99⟩,⟨31532707660733,99999999999999999999999999999⟩,⟨139800254654,99999999999999⟩,⟨156867006433,9999999999999⟩,⟨1792338797719248432400043768999,45,0⟩,⟨1288541851514046532843137535193,0,61⟩,⟨1470626836078690451390687975833,31,0⟩,⟨1800199370142108793114110859525,0,52⟩,⟨2420345799784315024408947555186,0,1⟩⟩
def test1_15 : RawTrial := ⟨2239,⟨806558907719,999⟩,⟨11337099738608,99999999999999999999999999999⟩,⟨384739726765,999999999999999999999999999999⟩,⟨296983,16777215⟩,⟨1406369686556825388191133699981,47,0⟩,⟨2296772964253428006662643167716,0,115⟩,⟨1904433378497261625544673656307,29,0⟩,⟨1294467955512448710059970290772,0,53⟩,⟨1471849748576021059926481050075,0,1⟩⟩
def band1_10 : RawBand := ⟨17741646042566931363679645,-1532812722007346,0,20388100,21964130,[⟨test1_14,885456286438002870820,203,191703320608,12807023117971242,-17163335768064848,8786037065001037,13047679818511954130420⟩,⟨test1_15,10205121889790803890274,2239,6527460046,13271494127850743,-32128271293281920,8328057744459464,148865707428408445345330⟩],[20516683, 20645266, 20902432, 21159598, 21416765, 21931098, 22445431, 22959763, 23474096, 24502762, 25531427, 26560093, 28617425, 30674756, 32732088, 36846751, 40961414, 45076077, 53305403, 61534729, 69764055, 86222707, 102681359, 119140011, 152057315, 184974619, 217891923, 283726531, 349561138, 415395746, 547064962, 678734177, 810403393, 1073741824],[171594, 257391, 300290, 343189, 386087, 428986, 471885, 514784, 536233, 557682, 579131, 600581, 622030, 643480, 664929, 686379, 707828, 729277, 750726, 772176, 793625, 815074, 836523, 857973, 900871, 943770, 986669, 1029568, 1072466, 1115365, 1158264, 1201163, 1244061, 1286960, 1329859, 1372758, 1458555, 1544352, 1630149, 1715947, 1801744, 1887542, 1973339, 2059137, 2230731, 2402326, 2573921, 2745516, 3088705, 3431895, 4118274, 4804653, 5491032, 6863790, 8236548, 10982065, 13727581, 16473097, 19218613, 20591371, 21277750, 21620940, 21792535, 21878332, 21964130]⟩
theorem band1_10_ok : band1_10.check layer1 = true := by decide +kernel
def test1_16 : RawTrial := ⟨177,⟨435665967006,99⟩,⟨29637409683708,99999999999999999999999999999⟩,⟨177641618131,99999999999999⟩,⟨165121297844,9999999999999⟩,⟨2007301510833338548436559270263,45,0⟩,⟨1538913700000402089840029300378,0,61⟩,⟨1285858975492727352597482422927,32,0⟩,⟨1691996983554140608684887698965,0,52⟩,⟨2407867888069403674088235162761,0,1⟩⟩
def test1_17 : RawTrial := ⟨1888,⟨862953763572,999⟩,⟨10303558292757,99999999999999999999999999999⟩,⟨110214586929,9999999999999999999999999999⟩,⟨20521565,1073741823⟩,⟨1670756445882709174123706617759,47,0⟩,⟨1868638959282778180799479968584,0,110⟩,⟨2037591967040497743352492306989,29,0⟩,⟨2352916767999805976588135642526,0,54⟩,⟨1649808741364058083694074174705,0,1⟩⟩
def band1_11 : RawBand := ⟨18332350543456116623420863,-1500591788192466,0,21964129,25491091,[⟨test1_16,774738082737354293185,177,215927648405,12853020060422621,-17091229497600636,9012990679148725,11427643645854942174465⟩,⟨test1_17,8638275894321939756308,1888,7704579358,13341447854258072,-30804669105276745,8355502499635380,125753861946930347100260⟩],[22028324, 22092519, 22220910, 22349301, 22477692, 22606082, 22734473, 22991255, 23248036, 23504818, 24018382, 24531945, 25045508, 26072635, 27099761, 28126888, 30181142, 32235395, 34289648, 38398155, 42506661, 46615168, 54832181, 63049194, 71266207, 87700234, 104134260, 120568287, 153436340, 186304393, 219172446, 284908552, 350644658, 416380764, 547852976, 679325188, 810797400, 1073741824],[199149, 298723, 348510, 398298, 423191, 448085, 472978, 497872, 522765, 535212, 547659, 560106, 572553, 585000, 597447, 609893, 622340, 634787, 647234, 659680, 672127, 684574, 697021, 709467, 721914, 734361, 746808, 759255, 771702, 784149, 796596, 809042, 821489, 833936, 846383, 858829, 871276, 883723, 896170, 908616, 921063, 933510, 945957, 958404, 970851, 983298, 995745, 1020638, 1045532, 1070425, 1095319, 1120212, 1145106, 1170000, 1194894, 1219787, 1244681, 1269574, 1294468, 1344255, 1394043, 1443830, 1493618, 1543405, 1593193, 1642980, 1692767, 1792342, 1891916, 1991491, 2091065, 2190640, 2290214, 2389789, 2588938, 2788087, 2987236, 3186386, 3584684, 3982982, 4779579, 5576175, 6372772, 7965965, 9559158, 12745545, 15931931, 19118318, 22304704, 23897897, 24694494, 25092792, 25291941, 25391516, 25441303, 25491091]⟩
theorem band1_11_ok : band1_11.check layer1 = true := by decide +kernel
def test1_21 : RawTrial := ⟨149,⟨204042999275,99⟩,⟨27138690057952,99999999999999999999999999999⟩,⟨819640935967,999999999999999⟩,⟨190072415139,9999999999999⟩,⟨2523364410486977650625206548693,45,0⟩,⟨1300384604798578587188123225772,0,62⟩,⟨2408914553281729916361611673600,30,0⟩,⟨1549345310730966586086939275333,0,52⟩,⟨2489856549189264757943197092853,0,1⟩⟩
def test1_22 : RawTrial := ⟨415,⟨858734404562,999⟩,⟨41225911981132,99999999999999999999999999999⟩,⟨810499068868,999999999999999999⟩,⟨23827015,1073741823⟩,⟨1939319025729232415221260774301,45,0⟩,⟨2000239715693583965537856575913,0,72⟩,⟨2027629287256488719258536510488,29,0⟩,⟨2353583510190785378642532528462,0,52⟩,⟨2405223335919858908975062565784,0,1⟩⟩
def test1_23 : RawTrial := ⟨2676,⟨139735842435,99⟩,⟨66628062774451,999999999999999999999999999999⟩,⟨139987881723,99999999999999999999999999999999999999⟩,⟨373145,16777215⟩,⟨1503350751292278429334229744273,48,0⟩,⟨1318367761389130502597732151470,0,143⟩,⟨1649709648107086296280851703398,30,0⟩,⟨1521515981828848729415799024506,0,54⟩,⟨2031522649608559351616051574852,0,2⟩⟩
def band1_12 : RawBand := ⟨13846240006962840626895948,-1721511453734936,0,25491090,27461586,[⟨test1_21,656819502362634256784,149,232279386633,12945932482134743,-17441095560807110,8704958762014464,9550535707453154176928⟩,⟨test1_22,1816275200399416285784,415,18222413119,12839028731999628,-20080983353971563,8353512114223064,26413514080820046787120⟩,⟨test1_23,12502736523974624947696,2676,5672176310,13580048621019977,-40234991391823864,8551225266975416,181507702483939540403904⟩],[25555070, 25619050, 25747010, 25874970, 26002931, 26130891, 26258851, 26514772, 26770692, 27026613, 27538454, 28050295, 28562136, 29073977, 29585819, 30609501, 31633183, 32656865, 33680548, 35727912, 37775277, 39822642, 41870007, 45964736, 50059466, 54154195, 58248925, 66438383, 74627842, 82817301, 91006760, 107385677, 123764595, 140143513, 156522431, 189280266, 222038102, 254795937, 287553773, 353069444, 418585115, 484100786, 549616457, 680647798, 811679140, 942710482, 1073741824],[107271, 160907, 214543, 268179, 294997, 321815, 348633, 375451, 388860, 402269, 415678, 429087, 442495, 455904, 469313, 482722, 496131, 509540, 522949, 536358, 549767, 563176, 576585, 589994, 603403, 616812, 630221, 643630, 657039, 670448, 683857, 697266, 703970, 710675, 717379, 724084, 730788, 737493, 744197, 750902, 757606, 764311, 771015, 777720, 784424, 791129, 797833, 804538, 811242, 817947, 824651, 831356, 844765, 858174, 871582, 884991, 898400, 911809, 925218, 938627, 952036, 965445, 978854, 992263, 1005672, 1019081, 1032490, 1045899, 1059308, 1072717, 1086126, 1099535, 1112944, 1126353, 1139762, 1153171, 1166580, 1179989, 1193398, 1206807, 1220216, 1233625, 1247034, 1260443, 1273852, 1287261, 1300670, 1314079, 1327488, 1340897, 1354306, 1367715, 1381124, 1394533, 1407942, 1421351, 1434760, 1448169, 1461578, 1474987, 1488396, 1501805, 1515214, 1528623, 1542032, 1555441, 1568850, 1582259, 1609077, 1635895, 1662713, 1689531, 1716349, 1743166, 1769984, 1796802, 1823620, 1850438, 1877256, 1904074, 1930892, 1984528, 2038164, 2091800, 2145436, 2199071, 2252707, 2359979, 2467251, 2574523, 2681794, 2789066, 3003610, 3218154, 3432698, 3861785, 4290872, 5149047, 6007221, 6865396, 8581745, 10298094, 13730793, 17163491, 20596189, 24028887, 25745236, 26603411, 27032498, 27247042, 27354314, 27407950, 27434768, 27461586]⟩
theorem band1_12_ok : band1_12.check layer1 = true := by decide +kernel
def test1_24 : RawTrial := ⟨139,⟨205739848977,99⟩,⟨26036963770286,99999999999999999999999999999⟩,⟨796638662336,999999999999999⟩,⟨205360187836,9999999999999⟩,⟨1420841652006163462910779457969,46,0⟩,⟨2425163435511506336490387674784,0,63⟩,⟨2428947418679710280325876133396,30,0⟩,⟨1486447858648374541052080222833,0,52⟩,⟨2493731702691508036011460692476,0,1⟩⟩
def test1_25 : RawTrial := ⟨424,⟨872130608515,999⟩,⟨36389989614939,99999999999999999999999999999⟩,⟨307751703895,999999999999999999⟩,⟨25815972,1073741823⟩,⟨2380435625714745249266227345149,45,0⟩,⟨1340823606828604155015172216888,0,73⟩,⟨2059260179529155243256247452958,29,0⟩,⟨2077501148620621168442503923408,0,52⟩,⟨2407428124094723804531768630037,0,1⟩⟩
def test1_26 : RawTrial := ⟨2684,⟨117008089912,99⟩,⟨69170114451593,999999999999999999999999999999⟩,⟨105356141712,9999999999999999999999999999999999999999⟩,⟨402213,16777215⟩,⟨1560908651375543191953743538951,48,0⟩,⟨1318491298743096752347380358248,0,150⟩,⟨1381387706243158258066616358010,30,0⟩,⟨1579566180083892491910249947490,0,54⟩,⟨2232757291591939483141721060219,0,2⟩⟩
def band1_13 : RawBand := ⟨13588445166146352587067302,-1778211133099433,0,27461585,29584404,[⟨test1_24,614995771725104015092,139,250234895302,12994176508551827,-17469484115114385,8708321835896694,8916172734991744646252⟩,⟨test1_25,1867762172359637862936,424,19631030136,12922253975907543,-20524884437978756,8359798073300472,27080576028808131888172⟩,⟨test1_26,12554611637167194467127,2684,5699497084,13595305820499616,-42205278178707051,8479141259209254,181566688905748233110079⟩],[27525444, 27589304, 27653164, 27717024, 27844744, 27972464, 28100183, 28227903, 28483343, 28738782, 28994222, 29249661, 29505101, 30015980, 30526859, 31037738, 31548617, 32570375, 33592133, 34613891, 35635649, 37679165, 39722681, 41766197, 43809713, 47896745, 51983777, 56070809, 60157842, 68331906, 76505970, 84680034, 92854099, 109202227, 125550356, 141898485, 158246614, 190942871, 223639129, 256335386, 289031644, 354424159, 419816674, 485209189, 550601704, 681386734, 812171764, 942956794, 1073741824],[115564, 173346, 231128, 260019, 288910, 317801, 346692, 361137, 375583, 390028, 404474, 418919, 433365, 447810, 462256, 476701, 491147, 498369, 505592, 512815, 520038, 527260, 534483, 541706, 548929, 556151, 563374, 570597, 577820, 585042, 592265, 599488, 606711, 613933, 621156, 628379, 635602, 642824, 650047, 657270, 664493, 671715, 678938, 686161, 693384, 700606, 707829, 715052, 722275, 729497, 736720, 743943, 751166, 758388, 765611, 772834, 780057, 787279, 794502, 801725, 808948, 816170, 823393, 830616, 837839, 845061, 852284, 859507, 866730, 873952, 881175, 888398, 895621, 902843, 910066, 917289, 924512, 931734, 938957, 946180, 953403, 960625, 967848, 975071, 982294, 989516, 996739, 1003962, 1011185, 1018407, 1025630, 1032853, 1040076, 1047298, 1054521, 1061744, 1068967, 1076189, 1083412, 1090635, 1097858, 1105080, 1112303, 1119526, 1126749, 1133971, 1141194, 1148417, 1155640, 1162862, 1170085, 1177308, 1184531, 1191753, 1198976, 1206199, 1213422, 1220644, 1227867, 1235090, 1242313, 1249535, 1256758, 1263981, 1271204, 1278426, 1285649, 1292872, 1300095, 1307317, 1314540, 1321763, 1328986, 1336208, 1343431, 1350654, 1357877, 1365099, 1372322, 1379545, 1386768, 1401213, 1415659, 1430104, 1444550, 1458995, 1473441, 1487886, 1502332, 1516777, 1531223, 1545668, 1560114, 1574559, 1589005, 1603450, 1617896, 1632341, 1646787, 1661232, 1675678, 1690123, 1704569, 1733460, 1762351, 1791242, 1820133, 1849025, 1877916, 1906807, 1935698, 1964589, 1993480, 2022371, 2080153, 2137935, 2195717, 2253499, 2311281, 2369063, 2426845, 2542409, 2657973, 2773537, 2889101, 3004665, 3235793, 3466921, 3698050, 4160306, 4622562, 5547075, 6471588, 7396101, 9245126, 11094151, 14792202, 18490252, 22188303, 25886353, 27735378, 28659891, 29122147, 29353275, 29468839, 29526621, 29555512, 29584404]⟩
theorem band1_13_ok : band1_13.check layer1 = true := by decide +kernel
def test1_27 : RawTrial := ⟨131,⟨517890003119,99⟩,⟨36521129981415,99999999999999999999999999999⟩,⟨131552076511,99999999999999⟩,⟨223167749836,9999999999999⟩,⟨2201592766738552042476645223995,45,0⟩,⟨1404336604224494347898794443740,0,61⟩,⟨1528541495634161417549005864304,32,0⟩,⟨2084987940039560568878957403118,0,52⟩,⟨2440449452037808502962399435584,0,1⟩⟩
def test1_28 : RawTrial := ⟨1602,⟨597207682769,999⟩,⟨15197017855291,99999999999999999999999999999⟩,⟨367113545672,9999999999999999999999999999999⟩,⟨27828426,1073741823⟩,⟨1536102406366080708914681374091,47,0⟩,⟨2350162205303779627918756256366,0,118⟩,⟨1410116774571469917215092597850,29,0⟩,⟨1735192693598028372474710599904,0,53⟩,⟨1935588272234732850401789840076,0,1⟩⟩
def band1_14 : RawBand := ⟨16689349072909281462199461,-1683447472168988,0,29584403,34335015,[⟨test1_27,574958650063782431675,131,288297648182,12890537944311866,-17128390824477731,9083197094401158,8398507399019986129283⟩,⟨test1_28,7302436661450346131629,1602,11780094095,13307325475517796,-32963364742541083,8206025062080891,105309367394038748772261⟩],[29648133, 29711863, 29839324, 29966784, 30094245, 30221705, 30349166, 30604087, 30859008, 31113929, 31623772, 32133614, 32643457, 33153299, 33663142, 34682827, 35702512, 36722197, 37741882, 39781252, 41820622, 43859992, 45899362, 49978102, 54056842, 58135582, 62214322, 70371801, 78529281, 86686761, 94844241, 111159200, 127474160, 143789120, 160104080, 192733999, 225363919, 257993838, 290623758, 355883596, 421143435, 486403274, 551663113, 682182790, 812702468, 1073741824],[134121, 201181, 268242, 301772, 335302, 368832, 385597, 402363, 419128, 435893, 452658, 469423, 477805, 486188, 494570, 502953, 511335, 519718, 528101, 536484, 544866, 553249, 561631, 570014, 578396, 586779, 595161, 603544, 611926, 620309, 628691, 637074, 645456, 653839, 662222, 670605, 678987, 687370, 695752, 704135, 712517, 720900, 729282, 737665, 754430, 771195, 787960, 804726, 821491, 838256, 855021, 871786, 888551, 905316, 922081, 938847, 972377, 1005908, 1039438, 1072969, 1106499, 1140029, 1173559, 1207090, 1274150, 1341211, 1408271, 1475332, 1542392, 1609453, 1676513, 1743574, 1877695, 2011816, 2145938, 2280059, 2414180, 2548301, 2682422, 2816543, 2950664, 3218907, 3487149, 3755391, 4023633, 4291876, 4828360, 5364845, 6437814, 7510783, 8583753, 10729691, 12875630, 17167507, 21459384, 25751261, 30043138, 32189076, 33262045, 33798530, 34066772, 34200893, 34267954, 34301484, 34335015]⟩
theorem band1_14_ok : band1_14.check layer1 = true := by decide +kernel
def test1_32 : RawTrial := ⟨112,⟨403193337202,99⟩,⟨26752335289218,99999999999999999999999999999⟩,⟨752831383896,999999999999999⟩,⟨259236082686,9999999999999⟩,⟨1745635306621164675238751503253,46,0⟩,⟨2354771157252496408589374965635,0,63⟩,⟨2380033377739150334428501497610,31,0⟩,⟨1527288352641304736946549026417,0,52⟩,⟨2487001115831192564906657444543,0,1⟩⟩
def test1_33 : RawTrial := ⟨636,⟨579229884681,999⟩,⟨34635283323634,99999999999999999999999999999⟩,⟨444924382271,9999999999999999999999⟩,⟨32409259,1073741823⟩,⟨1569893722428178659192096909126,46,0⟩,⟨1511416448442960562025180384093,0,86⟩,⟨1367667899008185320977081447743,29,0⟩,⟨1977325128394953441932027767729,0,52⟩,⟨2361103494499686991780930974703,0,1⟩⟩
def test1_34 : RawTrial := ⟨2739,⟨901137450036,999⟩,⟨76154738431729,999999999999999999999999999999⟩,⟨129769792650,999999999999999999999999999999999999999999999999⟩,⟨506512,16777215⟩,⟨1785388309243058398268058394136,48,0⟩,⟨2399823713439446911725370768349,0,177⟩,⟨2127750647615496223263835478294,29,0⟩,⟨1739066795444977678476100547550,0,54⟩,⟨2486356935949534741777427272274,0,2⟩⟩
def band1_15 : RawBand := ⟨15575472428073810020238687,-1839270108354001,0,34335014,36970887,[⟨test1_32,498668869211120431502,112,312786665354,13077776379894515,-17481445426396085,8981535675995180,7190918276009655408586⟩,⟨test1_33,2828481267615802515039,636,17291806981,13034686701269585,-24135425389466383,8193612948258735,40707584685810141981831⟩,⟨test1_34,12866178682603106938875,2739,4848956576,13649870244334693,-49561896803567159,8373084528192420,184480630028779779115219⟩],[34461894, 34588775, 34842536, 35096297, 35350059, 35603820, 35857582, 36365105, 36872627, 37380150, 38395196, 39410241, 40425287, 41440333, 42455379, 44485470, 46515562, 48545653, 50575745, 54635927, 58696110, 62756293, 66816476, 74936841, 83057207, 91177573, 99297939, 115538670, 131779402, 148020133, 164260865, 196742327, 229223790, 261705253, 294186716, 359149641, 424112567, 489075493, 554038419, 683964270, 813890121, 943815972, 1073741824],[144417, 216626, 288835, 324939, 361043, 397147, 433252, 451304, 469356, 487408, 505461, 523513, 541565, 559617, 577670, 595722, 613774, 631826, 649878, 667930, 685982, 704034, 722087, 740139, 758191, 776243, 794296, 812348, 830400, 848452, 866505, 884557, 902609, 920661, 938713, 956765, 974817, 992869, 1010922, 1028974, 1047026, 1065078, 1083131, 1101183, 1119235, 1137287, 1155340, 1173392, 1191444, 1209496, 1227548, 1263652, 1299757, 1335861, 1371966, 1408070, 1444175, 1480279, 1516383, 1552487, 1588592, 1624696, 1660801, 1696905, 1733010, 1769114, 1805218, 1877427, 1949636, 2021845, 2094053, 2166262, 2238471, 2310680, 2382888, 2455097, 2599515, 2743932, 2888350, 3032767, 3177185, 3466020, 3754855, 4043690, 4621360, 5199030, 5776700, 6932040, 8087380, 9242721, 11553401, 13864082, 18485443, 23106804, 27728165, 32349526, 34660206, 35815546, 36393216, 36682051, 36826469, 36898678, 36970887]⟩
theorem band1_15_ok : band1_15.check layer1 = true := by decide +kernel
def test1_35 : RawTrial := ⟨104,⟨416387419546,99⟩,⟨20197564050320,99999999999999999999999999999⟩,⟨751532994179,999999999999999⟩,⟨279632540373,9999999999999⟩,⟨2494069089692141218052476735689,46,0⟩,⟨1774746544344096478781810453274,0,63⟩,⟨2457917493031060039887964623339,31,0⟩,⟨2306154135128004942085681585048,0,53⟩,⟨2493884889460509383283214182064,0,1⟩⟩
def test1_36 : RawTrial := ⟨624,⟨565709393935,999⟩,⟨38596447602406,99999999999999999999999999999⟩,⟨149716993955,9999999999999999999999⟩,⟨34975523,1073741823⟩,⟨1520326197189683725441136737065,46,0⟩,⟨2267031829736915796168541126215,0,88⟩,⟨1335743542842755518159041467514,29,0⟩,⟨2203467631487217628224756257579,0,52⟩,⟨2360281922736383691977753435362,0,1⟩⟩
def test1_37 : RawTrial := ⟨2809,⟨103800389012,99⟩,⟨70337237480627,999999999999999999999999999999⟩,⟨260751337683,9999999999999999999999999999999999999999999999999999⟩,⟨546207,16777215⟩,⟨2084547678685503424543425633451,48,0⟩,⟨1824234224276956831134936262994,0,189⟩,⟨2450917392256680277775165958389,29,0⟩,⟨1606218558488576772298813612805,0,54⟩,⟨2274601622316626224979553083652,0,2⟩⟩
def band1_16 : RawBand := ⟨14961976030257325625468139,-1894635613450300,0,36970886,39809114,[⟨test1_35,468164394221875725196,104,336799056306,13222665411403628,-17596279858322563,8994611506600252,6721594708171549611236⟩,⟨test1_36,2772203354082390178333,624,18619285661,13021658351025371,-24533739666788979,8184021713632860,39828927335920833980013⟩,⟨test1_37,13259585753472539588516,2809,4803351221,13712778912581686,-53050958567374689,8430503388039046,189874223534626754726788⟩],[37097444, 37224003, 37477121, 37730239, 37983357, 38236475, 38489593, 38995829, 39502064, 40008300, 41020772, 42033243, 43045715, 44058186, 45070658, 47095601, 49120544, 51145487, 53170431, 57220317, 61270204, 65320090, 69369977, 77469750, 85569523, 93669296, 101769069, 117968615, 134168161, 150367707, 166567253, 198966344, 231365436, 263764528, 296163620, 360961803, 425759987, 490558171, 555356355, 684952722, 814549089, 944145456, 1073741824],[155504, 233256, 272132, 311008, 349884, 388760, 408198, 427636, 447074, 466512, 485950, 505388, 524826, 544264, 563702, 583140, 602578, 622017, 641455, 660893, 680331, 699769, 719207, 738645, 758083, 777521, 796959, 816397, 835835, 855273, 874711, 894149, 913587, 933025, 952463, 971901, 991339, 1010777, 1030215, 1049653, 1069091, 1088529, 1107967, 1127405, 1146843, 1166281, 1185719, 1205157, 1224595, 1244034, 1263472, 1282910, 1302348, 1321786, 1341224, 1360662, 1380100, 1399538, 1418976, 1438414, 1457852, 1477290, 1496728, 1516166, 1535604, 1555042, 1593918, 1632794, 1671670, 1710546, 1749422, 1788298, 1827174, 1866051, 1904927, 1943803, 1982679, 2021555, 2060431, 2099307, 2177060, 2254812, 2332564, 2410316, 2488069, 2565821, 2643573, 2799077, 2954581, 3110086, 3265590, 3421095, 3732104, 4043112, 4354121, 4976139, 5598156, 6220173, 7464208, 8708243, 9952278, 12440347, 14928417, 19904557, 24880696, 29856835, 34832974, 37321044, 38565079, 39187096, 39498105, 39653609, 39731361, 39770237, 39809114]⟩
theorem band1_16_ok : band1_16.check layer1 = true := by decide +kernel
def test1_41 : RawTrial := ⟨96,⟨482431065864,99⟩,⟨22762808070927,99999999999999999999999999999⟩,⟨777237763624,999999999999999⟩,⟨300847583049,9999999999999⟩,⟨2380896168333968613304189022908,46,0⟩,⟨2068564290849904098945799080476,0,63⟩,⟨1423885185127167803813657407651,32,0⟩,⟨1299526611949566493151528672619,0,52⟩,⟨2492816122173243268233280538587,0,1⟩⟩
def test1_42 : RawTrial := ⟨702,⟨548107756508,999⟩,⟨29877671031745,99999999999999999999999999999⟩,⟨211584501307,999999999999999999999999⟩,⟨37757216,1073741823⟩,⟨2120181883379076840096780157701,46,0⟩,⟨1587266141091032996750891504451,0,94⟩,⟨1294182851528311167381240004214,29,0⟩,⟨1705713481739429882816371857732,0,52⟩,⟨2352864189566490006006921269023,0,1⟩⟩
def test1_43 : RawTrial := ⟨2761,⟨888613644127,999⟩,⟨77380339389140,999999999999999999999999999999⟩,⟨924667081603,9999999999999999999999999999999999999999999999999999999⟩,⟨590305,16777215⟩,⟨2047791378339689918299441221018,48,0⟩,⟨1821900853543494446951047825731,0,197⟩,⟨2098179646984183018261825712029,29,0⟩,⟨1767054573663266720900593203039,0,54⟩,⟨2484026064790440025027193208138,0,2⟩⟩
def band1_17 : RawBand := ⟨16345287937878923631888022,-1892188363878776,0,39809113,42866917,[⟨test1_41,431521218384540242435,96,362662267298,13203807509766185,-17534069161821380,9054395758926385,6186154562491783260695⟩,⟨test1_42,3152083649911329207830,702,19310457232,13156712053566700,-26367341016931352,8171186010846734,45127388371341512030430⟩,⟨test1_43,13023596542433889142845,2761,4232114778,13705554681590556,-55303278132113450,8367401299839633,185927304936878936495677⟩],[40061537, 40313962, 40566387, 40818812, 41323662, 41828512, 42333362, 42838212, 43847912, 44857612, 45867312, 46877012, 47886712, 49906111, 51925511, 53944911, 55964311, 60003110, 64041910, 68080710, 72119510, 80197109, 88274708, 96352307, 104429907, 120585105, 136740304, 152895502, 169050701, 201361098, 233671495, 265981892, 298292290, 362913084, 427533879, 492154673, 556775468, 686017057, 815258646, 944500235, 1073741824],[167448, 251172, 293034, 334897, 376759, 418621, 439552, 460483, 481414, 502346, 523277, 544208, 565139, 586070, 607001, 627932, 648863, 669795, 690726, 711657, 732588, 753519, 774450, 795381, 816312, 837244, 858175, 879106, 900037, 920968, 941899, 962830, 983761, 1004693, 1025624, 1046555, 1067486, 1088417, 1109348, 1130279, 1151210, 1172142, 1214004, 1255866, 1297728, 1339591, 1381453, 1423315, 1465177, 1507039, 1548901, 1590763, 1632625, 1674488, 1716350, 1758212, 1841937, 1925661, 2009386, 2093110, 2176835, 2260559, 2344284, 2428008, 2511733, 2679182, 2846630, 3014079, 3181528, 3348977, 3683875, 4018773, 4353670, 4688568, 5358364, 6028159, 6697955, 8037546, 9377137, 10716729, 13395911, 16075093, 21433458, 26791822, 32150187, 37508552, 40187734, 41527325, 42197121, 42532019, 42699468, 42783192, 42866917]⟩
theorem band1_17_ok : band1_17.check layer1 = true := by decide +kernel
def test1_44 : RawTrial := ⟨89,⟨472919792142,99⟩,⟨21325222256058,99999999999999999999999999999⟩,⟨781737612922,999999999999999⟩,⟨324509752502,9999999999999⟩,⟨1370641752660684879976863586361,47,0⟩,⟨1949143741325957401649426123787,0,63⟩,⟨1395812859980810541518351258091,32,0⟩,⟨2434909940912045190845137476961,0,53⟩,⟨2497312947246766238143577888477,0,1⟩⟩
def test1_45 : RawTrial := ⟨656,⟨594219879025,999⟩,⟨31525777106981,99999999999999999999999999999⟩,⟨175554545155,999999999999999999999999⟩,⟨40771213,1073741823⟩,⟨2169740161398078397670331010043,46,0⟩,⟨1389623140259310338655942812176,0,94⟩,⟨1403062022442440898298376303411,29,0⟩,⟨1799803705468040127782653660423,0,52⟩,⟨2356466473758078647068074804537,0,1⟩⟩
def test1_46 : RawTrial := ⟨2849,⟨945078466473,999⟩,⟨72199445381047,999999999999999999999999999999⟩,⟨197816882525,99999999999999999999999999999999999999999999999999999999999⟩,⟨637230,16777215⟩,⟨2369202764981121309343010440575,48,0⟩,⟨2383339208287533312153623291979,0,213⟩,⟨2231503439238152702895522635055,29,0⟩,⟨1648743869355988850675234471090,0,54⟩,⟨2352772698157726178114225533563,0,2⟩⟩
def band1_18 : RawBand := ⟨15804026489223672955526528,-1948214451906148,0,42866916,46159596,[⟨test1_44,401778756488629793504,89,390518953215,13261044555345559,-17558216705800436,9046309745500747,5740047086823523266816⟩,⟨test1_45,2947080976424764962282,656,21589086459,13166094810255814,-26421342094105429,8203988349900299,42120870089804856087642⟩,⟨test1_46,13501575780889913368715,2849,4266179384,13764758137806734,-59697794990210159,8392418182933833,192354181474958597419659⟩],[43118594, 43370272, 43621950, 43873629, 44376986, 44880343, 45383700, 45887057, 46893771, 47900484, 48907198, 49913912, 50920626, 52934053, 54947481, 56960908, 58974336, 63001191, 67028046, 71054901, 75081756, 83135466, 91189176, 99242886, 107296597, 123404017, 139511438, 155618858, 171726279, 203941120, 236155961, 268370802, 300585643, 365015324, 429445006, 493874688, 558304370, 687163733, 816023097, 944882460, 1073741824],[180310, 270465, 315543, 360621, 405698, 428237, 450776, 473315, 495854, 518393, 540932, 563470, 586009, 608548, 631087, 653626, 676165, 698704, 721243, 743781, 766320, 788859, 811398, 833937, 856476, 879015, 901554, 924092, 946631, 969170, 991709, 1014248, 1036787, 1059326, 1081865, 1104403, 1126942, 1149481, 1172020, 1194559, 1217098, 1239637, 1262176, 1284714, 1307253, 1329792, 1352331, 1374870, 1397409, 1442487, 1487564, 1532642, 1577719, 1622797, 1667874, 1712952, 1758030, 1803108, 1848185, 1893263, 1938341, 1983419, 2073574, 2163730, 2253885, 2344041, 2434196, 2524352, 2614507, 2704663, 2884974, 3065284, 3245595, 3425906, 3606217, 3966839, 4327461, 4688083, 5048705, 5769949, 6491192, 7212436, 8654924, 10097411, 11539899, 14424873, 17309848, 23079798, 28849747, 34619697, 40389646, 43274621, 44717108, 45438352, 45798974, 45979285, 46069440, 46114518, 46159596]⟩
theorem band1_18_ok : band1_18.check layer1 = true := by decide +kernel
def test1_47 : RawTrial := ⟨79,⟨810522047659,99⟩,⟨26929449587657,99999999999999999999999999999⟩,⟨103495269906,99999999999999⟩,⟨341536812504,9999999999999⟩,⟨2284703304491338257543736336626,46,0⟩,⟨1629323329375696248968960192559,0,62⟩,⟨2392238844977482145791684420567,32,0⟩,⟨1537399791592996638620457754590,0,52⟩,⟨2487001115831088259833318234562,0,1⟩⟩
def test1_48 : RawTrial := ⟨469,⟨446939139279,999⟩,⟨42631014087864,99999999999999999999999999999⟩,⟨475687344252,9999999999999999999999⟩,⟨44024757,1073741823⟩,⟨1732571634383843788386031572630,46,0⟩,⟨1988961855060421103991975666166,0,86⟩,⟨2110610415936124212635037476061,28,0⟩,⟨2433800659784766593790023318756,0,52⟩,⟨2439932236834214755440434711470,0,1⟩⟩
def test1_49 : RawTrial := ⟨2409,⟨760784759843,999⟩,⟨99007725487288,999999999999999999999999999999⟩,⟨168185350925,9999999999999999999999999999999999999999999999999999999⟩,⟨688358,16777215⟩,⟨1866315913347313567873762033598,48,0⟩,⟨1696000409553794286392799670226,0,199⟩,⟨1796352227641491045122985494052,29,0⟩,⟨2260936764188749687170452236091,0,54⟩,⟨1466782742952069962631882518185,0,1⟩⟩
def band1_19 : RawBand := ⟨13861048016197941300311325,-1981701190603037,0,46159595,53496226,[⟨test1_47,354630793971646273946,79,437144913627,13187060345662721,-17349522027285117,9265087834338766,5075915358776281478066⟩,⟨test1_48,2090755171314618830302,469,24166712672,13074725983866321,-24023929103743781,8088325080489164,29798006475087461490206⟩,⟨test1_49,11315741100559854373100,2409,6776812883,13667872069119948,-55895306683464363,8304331779744169,160923229208050499499788⟩],[46285032, 46410469, 46535906, 46661344, 46912218, 47163093, 47413967, 47664842, 48166591, 48668340, 49170089, 49671838, 50173588, 51177086, 52180584, 53184082, 54187581, 56194577, 58201574, 60208570, 62215567, 66229560, 70243553, 74257546, 78271539, 86299525, 94327511, 102355497, 110383484, 126439456, 142495428, 158551400, 174607373, 206719317, 238831262, 270943207, 303055152, 367279041, 431502930, 495726819, 559950709, 688398487, 816846266, 945294045, 1073741824],[104484, 208969, 261211, 287332, 313454, 339575, 365696, 378756, 391817, 404878, 417939, 430999, 444060, 457120, 470181, 483241, 496302, 509362, 522423, 535483, 548544, 555074, 561604, 568134, 574665, 581195, 587725, 594255, 600786, 607316, 613847, 620377, 626908, 633438, 639968, 646498, 653029, 659559, 666089, 679150, 692210, 705271, 718332, 731393, 744453, 757514, 770574, 783635, 796695, 809756, 822817, 835878, 848938, 861999, 875059, 888120, 901180, 914241, 927301, 940362, 953422, 966483, 979543, 992604, 1005664, 1018725, 1031786, 1044847, 1057907, 1070968, 1084028, 1097089, 1110149, 1123210, 1136271, 1149332, 1162392, 1175453, 1188513, 1201574, 1214634, 1227695, 1240756, 1253817, 1266877, 1279938, 1292998, 1306059, 1319119, 1332180, 1345241, 1358302, 1371362, 1384423, 1397483, 1410544, 1423604, 1436665, 1449726, 1462787, 1475847, 1488908, 1501968, 1515029, 1528089, 1541150, 1554211, 1567272, 1580332, 1593393, 1606453, 1619514, 1632574, 1645635, 1658696, 1665226, 1671757, 1678287, 1684817, 1691347, 1697878, 1704408, 1710938, 1717468, 1723999, 1730529, 1737059, 1743589, 1750120, 1756650, 1763180, 1769710, 1776241, 1782771, 1789301, 1795831, 1802362, 1808892, 1815422, 1821952, 1828483, 1835013, 1841543, 1848073, 1854604, 1861134, 1867665, 1874195, 1880726, 1887256, 1893786, 1900316, 1906847, 1913377, 1919907, 1926437, 1932968, 1946028, 1959089, 1972150, 1985211, 1998271, 2011332, 2024392, 2037453, 2050513, 2063574, 2076635, 2089696, 2102756, 2115817, 2128877, 2141938, 2154998, 2168059, 2181119, 2194180, 2207240, 2220301, 2233361, 2246422, 2259482, 2272543, 2285604, 2298665, 2311725, 2324786, 2337846, 2350907, 2377028, 2403150, 2429271, 2455392, 2481513, 2507635, 2533756, 2559877, 2585998, 2612119, 2638240, 2664361, 2690482, 2716604, 2768846, 2821089, 2873331, 2925574, 2977816, 3030059, 3082301, 3134544, 3239029, 3343514, 3447998, 3552483, 3656968, 3761453, 3970422, 4179392, 4388361, 4597331, 5015271, 5433210, 5851149, 6269088, 6687028, 7522906, 8358785, 10030542, 11702299, 13374056, 16717570, 20061084, 26748113, 33435141, 40122169, 46809197, 50152711, 51824468, 52660347, 53078286, 53287256, 53391741, 53443983, 53470104, 53496226]⟩
theorem band1_19_ok : band1_19.check layer1 = true := by decide +kernel
def test1_50 : RawTrial := ⟨68,⟨853793429021,99⟩,⟨19243293376840,99999999999999999999999999999⟩,⟨966951929211,999999999999999⟩,⟨397393895518,9999999999999⟩,⟨1860079732430984969189231945422,47,0⟩,⟨2175572589785087905383564808290,0,63⟩,⟨2519953420609594057151357921525,32,0⟩,⟨2197195685772701548541093485272,0,53⟩,⟨2498592314599941847119213938542,0,1⟩⟩
def test1_51 : RawTrial := ⟨420,⟨306140508817,999⟩,⟨54229252017834,99999999999999999999999999999⟩,⟨217805232981,9999999999999999999999⟩,⟨51367815,1073741823⟩,⟨1589195675093624458076248247249,46,0⟩,⟨2316920399333224329403356814916,0,87⟩,⟨1445707682608426382874807350853,28,0⟩,⟨1547971496392471912870358100882,0,51⟩,⟨2466556659968874586782044109775,0,1⟩⟩
def test1_52 : RawTrial := ⟨2219,⟨541226666003,999⟩,⟨10957326493862,99999999999999999999999999999⟩,⟨124204226570,9999999999999999999999999999999999999999999999999999999999⟩,⟨803109,16777215⟩,⟨1967477475034332210668426382026,48,0⟩,⟨1419415807210815038607901523716,0,209⟩,⟨1277935335945108886964898883436,29,0⟩,⟨2502211033054467931972419703630,0,54⟩,⟨1741043741689036971773086878440,0,1⟩⟩
def band1_20 : RawBand := ⟨13789916050301337742983027,-2073860263663952,0,53496225,62297357,[⟨test1_50,309820549861015066731,68,507933956030,13385037920237281,-17513587534582221,9286208486305336,4396171197684030860999⟩,⟨test1_51,1866919114752006452773,420,28080148228,13039649070339027,-24243425297075431,7934672272737039,26482031182650213455489⟩,⟨test1_52,10431521014068991541880,2219,7874215780,13689307487890351,-58782350269748626,8166055670881966,147423169575816464514504⟩],[53558495, 53620766, 53745308, 53869849, 53994391, 54118932, 54243474, 54492558, 54741641, 54990725, 55239808, 55488892, 55987058, 56485225, 56983392, 57481559, 58477892, 59474226, 60470559, 61466893, 63459560, 65452227, 67444894, 69437562, 73422896, 77408230, 81393564, 85378899, 93349567, 101320236, 109290905, 117261574, 133202911, 149144249, 165085586, 181026924, 212909599, 244792274, 276674949, 308557624, 372322974, 436088324, 499853674, 563619024, 691149724, 818680424, 946211124, 1073741824],[121674, 182511, 243349, 273767, 304186, 319395, 334604, 349813, 365023, 380232, 395441, 410650, 418255, 425860, 433464, 441069, 448674, 456279, 463883, 471488, 479093, 486698, 494302, 501907, 509511, 517116, 524720, 532325, 539930, 547535, 555139, 562744, 570348, 577953, 585557, 593162, 600767, 608372, 615976, 623581, 631185, 638790, 646394, 653999, 661604, 669209, 676813, 684418, 692023, 699628, 707232, 714837, 722442, 730047, 737651, 745256, 752860, 760465, 768069, 775674, 783279, 790884, 798488, 806093, 813697, 821302, 828906, 836511, 851721, 866930, 882139, 897348, 912558, 927767, 942977, 958186, 973396, 988605, 1003814, 1019023, 1034233, 1049442, 1064651, 1079860, 1095070, 1110279, 1125488, 1140697, 1155907, 1171116, 1186326, 1201535, 1216745, 1231954, 1247163, 1262372, 1277582, 1292791, 1308000, 1323209, 1338419, 1353628, 1368837, 1384046, 1399256, 1414465, 1429675, 1444884, 1460094, 1475303, 1490512, 1505721, 1520931, 1536140, 1551349, 1566558, 1581768, 1596977, 1612186, 1627395, 1642605, 1657814, 1673024, 1688233, 1703443, 1718652, 1726256, 1733861, 1741465, 1749070, 1756675, 1764280, 1771884, 1779489, 1787093, 1794698, 1802302, 1809907, 1817512, 1825117, 1832721, 1840326, 1847930, 1855535, 1863139, 1870744, 1878349, 1885954, 1893558, 1901163, 1908768, 1916373, 1923977, 1931582, 1939187, 1946792, 1954396, 1962001, 1969605, 1977210, 1984814, 1992419, 2000024, 2007629, 2015233, 2022838, 2030442, 2038047, 2045651, 2053256, 2060861, 2068466, 2076070, 2083675, 2091279, 2098884, 2106488, 2114093, 2121698, 2129303, 2136907, 2144512, 2152117, 2159722, 2167326, 2174931, 2182536, 2190141, 2197745, 2205350, 2212954, 2220559, 2228163, 2235768, 2243373, 2250978, 2258582, 2266187, 2273791, 2281396, 2289000, 2296605, 2304210, 2311815, 2319419, 2327024, 2334628, 2342233, 2349837, 2357442, 2365047, 2372652, 2380256, 2387861, 2395466, 2403071, 2410675, 2418280, 2425885, 2433490, 2441094, 2448699, 2456303, 2463908, 2471512, 2479117, 2486722, 2494327, 2501931, 2509536, 2517140, 2524745, 2532349, 2539954, 2555164, 2570373, 2585582, 2600791, 2616001, 2631210, 2646420, 2661629, 2676839, 2692048, 2707257, 2722466, 2737676, 2752885, 2768094, 2783303, 2798513, 2813722, 2828931, 2844140, 2859350, 2889769, 2920188, 2950606, 2981025, 3011443, 3041862, 3072280, 3102699, 3133118, 3163537, 3193955, 3224374, 3285211, 3346048, 3406886, 3467723, 3528560, 3589397, 3650235, 3711072, 3771909, 3893584, 4015258, 4136933, 4258607, 4380282, 4623631, 4866980, 5110329, 5353678, 5840376, 6327074, 6813772, 7300470, 7787169, 8760565, 9733961, 11680754, 13627546, 15574339, 19467923, 23361508, 31148678, 38935847, 46723017, 54510187, 58403772, 60350564, 61323960, 61810658, 62054007, 62175682, 62236519, 62266938, 62282147, 62297357]⟩
theorem band1_20_ok : band1_20.check layer1 = true := by decide +kernel
def test1_53 : RawTrial := ⟨75,⟨179504490485,9⟩,⟨24819555355833,99999999999999999999999999999⟩,⟨226284803352,999999999999999⟩,⟨516193555777,9999999999999⟩,⟨1873304394151444229048919430055,47,0⟩,⟨1313314304700108126451093086443,0,64⟩,⟨1324509358497157514977993555968,34,0⟩,⟨1416946124624019933374376367243,0,52⟩,⟨2460214690446899223617047946009,0,1⟩⟩
def test1_54 : RawTrial := ⟨1574,⟨506565004325,999⟩,⟨15270424002415,99999999999999999999999999999⟩,⟨445051783529,999999999999999999999999999999999999999999999999999⟩,⟨60338479,1073741823⟩,⟨1657307772093243889651971419162,48,0⟩,⟨2112420679329184713266015539889,0,184⟩,⟨2392185602541463348956775002931,28,0⟩,⟨1743574193927081431090759086360,0,53⟩,⟨2035385469151870953456372546900,0,1⟩⟩
def band1_21 : RawBand := ⟨15706849428997170210725758,-2145640270623514,0,62297356,73198436,[⟨test1_53,341797133343098019539,75,568494113807,13387914841911660,-18000027784139116,9587966822988955,4871265463757386665163⟩,⟨test1_54,7342351365915203604201,1574,13862492430,13619640862138353,-51584021835822527,8139178889491849,103467435377909916506533⟩],[62420823, 62544290, 62667757, 62791225, 63038159, 63285094, 63532028, 63778963, 64272833, 64766702, 65260571, 65754440, 66248310, 67236048, 68223787, 69211526, 70199265, 72174742, 74150220, 76125697, 78101175, 82052130, 86003085, 89954040, 93904995, 101806905, 109708815, 117610725, 125512635, 141316454, 157120274, 172924094, 188727914, 220335553, 251943193, 283550833, 315158473, 378373752, 441589031, 504804310, 568019590, 694450148, 820880707, 947311265, 1073741824],[142965, 214448, 250189, 285931, 321672, 339542, 357413, 375283, 393154, 411025, 428896, 437831, 446766, 455701, 464637, 473572, 482508, 491443, 500379, 509314, 518249, 527184, 536120, 545055, 553991, 562926, 571862, 580797, 589732, 598667, 607603, 616538, 625473, 634408, 643344, 652279, 661214, 670149, 679085, 688020, 696956, 705891, 714827, 723762, 732697, 750568, 768439, 786310, 804180, 822051, 839922, 857793, 875663, 893534, 911405, 929276, 947146, 965017, 1000759, 1036500, 1072242, 1107983, 1143725, 1179466, 1215207, 1250948, 1286690, 1322431, 1358173, 1393914, 1429656, 1465397, 1501139, 1572622, 1644105, 1715588, 1787070, 1858553, 1930036, 2001519, 2073002, 2108743, 2144485, 2180226, 2215968, 2251709, 2287451, 2323192, 2358933, 2394674, 2430416, 2466157, 2501899, 2537640, 2573382, 2609123, 2644864, 2680605, 2716347, 2752088, 2787830, 2823571, 2859313, 2895054, 2930795, 2966536, 3002278, 3038019, 3073761, 3109502, 3145244, 3180985, 3216727, 3252468, 3288210, 3323951, 3359693, 3395434, 3431176, 3466917, 3502658, 3538399, 3574141, 3609882, 3645624, 3681365, 3717107, 3752848, 3788590, 3824331, 3860073, 3931556, 4003039, 4074521, 4146004, 4217487, 4288970, 4360453, 4431936, 4574902, 4717867, 4860833, 5003798, 5146764, 5432695, 5718627, 6004558, 6290490, 6862353, 7434215, 8006078, 9149804, 11437255, 13724706, 18299609, 27449413, 36599218, 54898827, 64048631, 68623533, 70910984, 72054710, 72626573, 72912504, 73055470, 73126953, 73198436]⟩
theorem band1_21_ok : band1_21.check layer1 = true := by decide +kernel
def test1_55 : RawTrial := ⟨50,⟨951235935289,99⟩,⟨46986840551777,99999999999999999999999999999⟩,⟨669411500245,999999999999999⟩,⟨554024610226,9999999999999⟩,⟨2124088360798317402308359160703,46,0⟩,⟨1838775507130491094344140766080,0,62⟩,⟨1403776468306927815563962923089,33,0⟩,⟨1341237195301331082318422776229,0,51⟩,⟨2502899416828172759118610357311,0,1⟩⟩
def test1_56 : RawTrial := ⟨445,⟨499189332699,999⟩,⟨43223672377863,99999999999999999999999999999⟩,⟨248532107649,99999999999999999999999999⟩,⟨71546006,1073741823⟩,⟨1388524771918791723860240352716,47,0⟩,⟨1726248436930136495732934558673,0,100⟩,⟨2357354978066188291697430709141,28,0⟩,⟨2467635466863331890118979366480,0,52⟩,⟨2438842683347013387744735260857,0,1⟩⟩
def test1_57 : RawTrial := ⟨2691,⟨627343906819,999⟩,⟨10303558292757,99999999999999999999999999999⟩,⟨151175395795,9999999999999999999999999999999999999999999999999999999999999999999999999999⟩,⟨928012,16777215⟩,⟨2417721308653026735295307898024,48,0⟩,⟨1872995555394254445676053800473,0,269⟩,⟨1481273921758454974767068990144,29,0⟩,⟨2352916767999805976588135642526,0,54⟩,⟨1447857307070337195926645577539,0,1⟩⟩
def band1_22 : RawBand := ⟨13233869637776993132025544,-2260013703689729,0,73198435,86576830,[⟨test1_55,223919327705528228255,50,700861662843,13157459580317108,-17300412404675267,9330094983284459,3147096444024600047151⟩,⟨test1_56,2012635010885171738035,445,38745784066,13266308524547743,-28022105366742604,8133222792376894,28297015085376628981395⟩,⟨test1_57,12752229019250230443819,2691,5867813841,13772990233620566,-75558244752200718,8226016488167367,179527528709178849621131⟩],[73320571, 73442708, 73686981, 73931254, 74175528, 74419801, 74664074, 75152621, 75641167, 76129714, 76618260, 77106807, 78083900, 79060993, 80038086, 81015180, 82969366, 84923552, 86877738, 88831925, 90786111, 92740297, 96648670, 100557042, 104465415, 112282160, 120098905, 127915650, 135732396, 151365886, 166999377, 182632867, 198266358, 229533339, 260800320, 292067301, 323334282, 385868243, 448402205, 510936167, 573470129, 698538052, 823605976, 948673900, 1073741824],[169095, 211368, 253642, 274779, 295916, 317053, 338190, 359326, 380463, 401600, 412168, 422737, 433305, 443874, 454442, 465011, 475579, 486148, 496716, 507285, 517853, 528422, 538990, 549559, 560127, 570696, 581264, 591833, 602401, 612970, 623538, 634107, 644675, 655244, 665812, 676381, 686949, 697517, 708085, 718654, 729222, 739791, 750359, 760928, 771496, 782065, 792633, 803202, 813770, 824339, 834907, 845476, 856044, 866612, 877180, 887749, 898317, 908886, 919454, 930023, 940591, 951160, 961728, 972297, 982865, 993434, 1004002, 1014571, 1025139, 1035707, 1046275, 1056844, 1067412, 1077981, 1088549, 1099118, 1109686, 1120255, 1130823, 1141392, 1151960, 1162529, 1173097, 1183666, 1194234, 1204803, 1215371, 1225940, 1236508, 1247077, 1257645, 1268214, 1278782, 1289351, 1299919, 1310488, 1321056, 1331625, 1342193, 1352762, 1363330, 1373898, 1384466, 1395035, 1405603, 1416172, 1426740, 1437309, 1447877, 1458446, 1469014, 1479583, 1490151, 1500720, 1511288, 1521857, 1532425, 1542993, 1553561, 1564130, 1574698, 1585267, 1595835, 1606404, 1616972, 1627541, 1638109, 1648678, 1659246, 1669815, 1680383, 1690952, 1701520, 1712088, 1722656, 1733225, 1743793, 1754362, 1764930, 1775499, 1786067, 1796636, 1807204, 1817773, 1828341, 1838910, 1849478, 1860047, 1870615, 1881184, 1891752, 1902321, 1912889, 1923458, 1934026, 1944595, 1955163, 1965732, 1986869, 2008006, 2029143, 2050279, 2071416, 2092553, 2113690, 2134827, 2155964, 2177101, 2198238, 2219375, 2240512, 2261649, 2282786, 2303923, 2325060, 2346197, 2367334, 2409607, 2451881, 2494155, 2536429, 2578703, 2620977, 2663251, 2705525, 2747798, 2790072, 2874620, 2959167, 3043715, 3128262, 3212810, 3297358, 3381906, 3551001, 3720097, 3889192, 4058288, 4227383, 4396478, 4734669, 5072860, 5411051, 5749241, 6087432, 6763814, 7440195, 8116577, 8792958, 9469340, 10822103, 12174866, 13527629, 16233155, 18938681, 21644207, 27055259, 32466311, 43288415, 54110518, 64932622, 75754726, 81165778, 83871304, 85224067, 85900448, 86238639, 86407734, 86492282, 86534556, 86576830]⟩
theorem band1_22_ok : band1_22.check layer1 = true := by decide +kernel
def test1_58 : RawTrial := ⟨41,⟨188355333141,9⟩,⟨29993175725464,99999999999999999999999999999⟩,⟨665549306180,999999999999999⟩,⟨648128994941,9999999999999⟩,⟨1946385088942858552903828204122,47,0⟩,⟨2333952323183641577284679119453,0,63⟩,⟨1389817050221918998017004168806,34,0⟩,⟨1712307634043715935871873417352,0,52⟩,⟨2505051933922388510924048044458,0,1⟩⟩
def test1_59 : RawTrial := ⟨510,⟨318349918027,999⟩,⟨49327428698578,99999999999999999999999999999⟩,⟨596388354906,9999999999999999999999999999999⟩,⟨85775401,1073741823⟩,⟨1458693943746049402084623199703,47,0⟩,⟨1549054508427079133591201635114,0,115⟩,⟨1503364987437370336376339711393,28,0⟩,⟨1408049175943263997578704135027,0,51⟩,⟨2447570467815113569209425717153,0,1⟩⟩
def test1_60 : RawTrial := ⟨2469,⟨462736992942,999⟩,⟨10519972589381,99999999999999999999999999999⟩,⟨151198551704,9999999999999999999999999999999999999999999999999999999999999999999999999999⟩,⟨1011454,16777215⟩,⟨1290450680390032173188526332006,49,0⟩,⟨1912628572777464818989479237143,0,269⟩,⟨2185213670575554864025735247429,28,0⟩,⟨2402337056883835929054054307938,0,54⟩,⟨1724093864308567389569338091027,0,1⟩⟩
def band1_23 : RawBand := ⟨14733589485516754238479861,-2244249044875372,0,86576829,105397723,[⟨test1_58,187039823358300725645,41,842105339261,13403455590541827,-17485051619375750,9607511586234504,2608321857922972764173⟩,⟨test1_59,2310713167191441302424,510,32806167756,13286328235188578,-32288211101002203,7950552932231996,32299577338551842896828⟩,⟨test1_60,11712142045817306671453,2469,6484340211,13799512790300739,-75549741602181761,8102430931033171,164201086633477547592429⟩],[87058843, 87540857, 88022871, 88504885, 89468913, 90432942, 91396970, 92360998, 93325026, 94289055, 96217111, 98145168, 100073225, 102001282, 105857395, 109713508, 113569621, 117425735, 125137961, 132850188, 140562414, 148274641, 163699094, 179123547, 194548000, 209972453, 240821359, 271670265, 302519171, 333368077, 395065889, 456763701, 518461513, 580159326, 703554950, 826950575, 950346199, 1073741824],[102927, 205854, 257317, 308781, 334513, 360245, 385977, 411709, 437440, 463172, 488904, 514636, 540368, 566100, 591832, 617564, 643295, 669027, 694759, 720491, 746223, 771955, 797687, 823419, 849150, 874882, 900614, 926346, 952078, 977810, 1003542, 1029274, 1055005, 1080737, 1106469, 1132201, 1157933, 1183665, 1209397, 1235129, 1260860, 1286592, 1312324, 1338056, 1363788, 1389520, 1415252, 1440984, 1466715, 1492447, 1518179, 1543911, 1569643, 1595375, 1621107, 1646839, 1672570, 1698302, 1724034, 1749766, 1775497, 1801229, 1826961, 1852693, 1878424, 1904156, 1929888, 1955620, 1981352, 2007084, 2032816, 2058548, 2084279, 2110011, 2135743, 2161475, 2187207, 2212939, 2238671, 2264403, 2290134, 2315866, 2341598, 2367330, 2393062, 2418794, 2444526, 2470258, 2495989, 2521721, 2547453, 2573185, 2598917, 2624649, 2650381, 2676113, 2701844, 2727576, 2753308, 2779040, 2804772, 2830504, 2856236, 2881968, 2907699, 2933431, 2959163, 2984895, 3010627, 3036359, 3062091, 3087823, 3113554, 3139286, 3165018, 3190750, 3216482, 3242214, 3267946, 3293678, 3319409, 3345141, 3370873, 3396605, 3422336, 3448068, 3473800, 3499532, 3525263, 3550995, 3576727, 3602459, 3628191, 3653923, 3679655, 3705387, 3731118, 3756850, 3782582, 3808314, 3834046, 3859778, 3885510, 3911242, 3936973, 3962705, 3988437, 4014169, 4039901, 4065633, 4091365, 4117097, 4142828, 4168560, 4194292, 4220024, 4271488, 4322952, 4374415, 4425879, 4477343, 4528807, 4580270, 4631734, 4683198, 4734662, 4786125, 4837589, 4889053, 4940517, 4991980, 5043444, 5094908, 5146372, 5197835, 5249299, 5300763, 5352227, 5403690, 5455154, 5506618, 5558082, 5609545, 5661009, 5712473, 5763937, 5815400, 5866864, 5918328, 5969792, 6021255, 6072719, 6124183, 6175647, 6227110, 6278574, 6330038, 6381502, 6484429, 6587357, 6690284, 6793211, 6896138, 6999066, 7101993, 7204921, 7307848, 7410776, 7513703, 7616631, 7719558, 7822486, 7925413, 8028341, 8131268, 8234196, 8440051, 8645906, 8851761, 9057616, 9263471, 9469326, 9675181, 9881036, 10086890, 10292745, 10704455, 11116165, 11527875, 11939585, 12351295, 13174715, 13998134, 14821554, 15644973, 16468393, 18115232, 19762072, 23055751, 26349430, 32936787, 39524145, 52698861, 65873576, 79048292, 92223007, 98810365, 102104044, 103750883, 104574303, 104986013, 105191868, 105294795, 105397723]⟩
theorem band1_23_ok : band1_23.check layer1 = true := by decide +kernel
def test1_61 : RawTrial := ⟨33,⟨141887973719,9⟩,⟨33504794857769,99999999999999999999999999999⟩,⟨603503434551,999999999999999⟩,⟨787873123505,9999999999999⟩,⟨2118064068438601280387266011051,47,0⟩,⟨2364155304037778965529623897623,0,63⟩,⟨2093896910812869839413901996851,33,0⟩,⟨1912785646213492580472834984599,0,52⟩,⟨2516688312686418564309093198994,0,1⟩⟩
def test1_62 : RawTrial := ⟨265,⟨362435932666,999⟩,⟨50412215122438,99999999999999999999999999999⟩,⟨699112970854,9999999999999999999999999⟩,⟨989404603841,9999999999999⟩,⟨1767778779152955650655380224119,47,0⟩,⟨1769833026471168635867075918849,0,95⟩,⟨1711555305331884457996077850689,28,0⟩,⟨1439014354353922686096341114807,0,51⟩,⟨2499676939297536502620632188705,0,1⟩⟩
def test1_63 : RawTrial := ⟨1754,⟨520829397430,999⟩,⟨15902706277779,99999999999999999999999999999⟩,⟨586272638769,9999999999999999999999999999999999999999999999999999999999999999999999999999⟩,⟨91120807,1073741823⟩,⟨2403291355618907280781997381556,48,0⟩,⟨1401357934539690988887961946649,0,266⟩,⟨2459547294438992216756816476897,28,0⟩,⟨1815768067419252901474697634925,0,53⟩,⟨1932689858854166918471084224801,0,1⟩⟩
def band1_24 : RawBand := ⟨15541744980099691634058702,-2358350502282670,0,105397722,132213387,[⟨test1_61,150924815558113332241,33,1042440720442,13437781198346298,-17479830337312068,9492471477062817,2074442158499908074001⟩,⟨test1_62,1206501839642018049215,265,60621783525,13364370136631458,-26604604942020355,8003220447248687,16737069703096729604191⟩,⟨test1_63,8278764511036350277061,1754,11037058901,13770559304653832,-74831623286751393,8150455753359024,115375876382407495859057⟩],[105515928, 105634134, 105870546, 106106958, 106343370, 106579782, 106816194, 107289019, 107761843, 108234667, 108707491, 109180316, 110125964, 111071613, 112017261, 112962910, 114854207, 116745504, 118636801, 120528098, 122419395, 124310692, 128093286, 131875880, 135658475, 139441069, 143223663, 150788851, 158354039, 165919228, 181049604, 196179981, 211310357, 226440734, 256701487, 286962240, 317222993, 347483747, 408005253, 468526760, 529048266, 589569773, 710612785, 831655798, 952698811, 1073741824],[129114, 193671, 258229, 290507, 322786, 355064, 371203, 387343, 403482, 419621, 435760, 451900, 459969, 468039, 476109, 484179, 492248, 500318, 508388, 516458, 524527, 532597, 540666, 548736, 556805, 564875, 572945, 581015, 589084, 597154, 605223, 613293, 621362, 629432, 637502, 645572, 653641, 661711, 669780, 677850, 685919, 693989, 702059, 710129, 718198, 726268, 734338, 742408, 750477, 758547, 774687, 790826, 806965, 823104, 839244, 855383, 871523, 887662, 903802, 919941, 936080, 952219, 968359, 984498, 1000638, 1032917, 1065195, 1097474, 1129752, 1162031, 1194309, 1226588, 1258867, 1291146, 1323424, 1355703, 1387981, 1420260, 1452538, 1484817, 1517096, 1549375, 1581653, 1613932, 1646210, 1678489, 1710767, 1743046, 1775325, 1807604, 1839882, 1872161, 1904440, 1936719, 1968997, 2001276, 2033555, 2065834, 2098112, 2130391, 2162669, 2194948, 2227226, 2259505, 2291784, 2324063, 2356341, 2388620, 2420898, 2437037, 2453177, 2469316, 2485455, 2501594, 2517734, 2533873, 2550013, 2566152, 2582292, 2598431, 2614570, 2630709, 2646849, 2662988, 2679127, 2695266, 2711406, 2727545, 2743684, 2759823, 2775963, 2792102, 2808242, 2824381, 2840521, 2856660, 2872799, 2888938, 2905078, 2921217, 2937357, 2945426, 2953496, 2961566, 2969636, 2977705, 2985775, 2993844, 3001914, 3009983, 3018053, 3026123, 3034193, 3042262, 3050332, 3058402, 3066472, 3074541, 3082611, 3090681, 3098751, 3106820, 3114890, 3122959, 3131029, 3139098, 3147168, 3155238, 3163308, 3171377, 3179447, 3187516, 3195586, 3203655, 3211725, 3219795, 3227865, 3235934, 3244004, 3252073, 3260143, 3268212, 3276282, 3284352, 3292422, 3300491, 3308561, 3316631, 3324701, 3332770, 3340840, 3348910, 3356980, 3365049, 3373119, 3381188, 3389258, 3397327, 3405397, 3413467, 3421537, 3429606, 3437676, 3445745, 3453815, 3461884, 3469954, 3478024, 3486094, 3494163, 3502233, 3510302, 3518372, 3526441, 3534511, 3542581, 3550651, 3558720, 3566790, 3582930, 3599069, 3615209, 3631348, 3647487, 3663626, 3679766, 3695905, 3712044, 3728183, 3744323, 3760462, 3776601, 3792740, 3808880, 3825019, 3841159, 3857298, 3873438, 3889577, 3905716, 3921855, 3937995, 3954134, 3970274, 3986413, 4002553, 4034831, 4067110, 4099389, 4131668, 4163946, 4196225, 4228503, 4260782, 4293060, 4325339, 4357618, 4389897, 4422175, 4454454, 4519011, 4583568, 4648126, 4712683, 4777240, 4841797, 4906355, 4970912, 5035470, 5100027, 5164585, 5293699, 5422814, 5551928, 5681043, 5810157, 5939272, 6068387, 6197502, 6455731, 6713960, 6972189, 7230419, 7488648, 7746877, 8263336, 8779794, 9296253, 9812711, 10329170, 11362087, 12395004, 13427921, 14460838, 16526673, 18592507, 20658341, 24790009, 28921677, 33053346, 41316682, 49580019, 66106693, 82633366, 99160040, 115686713, 123950050, 128081718, 130147552, 131180469, 131696928, 131955157, 132084272, 132148829, 132181108, 132213387]⟩
theorem band1_24_ok : band1_24.check layer1 = true := by decide +kernel
def test1_64 : RawTrial := ⟨26,⟨277407006351,9⟩,⟨31990994383326,99999999999999999999999999999⟩,⟨508933778962,999999999999999⟩,⟨996987531034,9999999999999⟩,⟨1403530199610800304302832578219,48,0⟩,⟨1903611455534815270496657130681,0,63⟩,⟨2046902420238113855202467931750,34,0⟩,⟨1826362916838854214935244698619,0,52⟩,⟨2516583251487459133402879717512,0,1⟩⟩
def test1_65 : RawTrial := ⟨250,⟨283350650282,999⟩,⟨69639905045671,99999999999999999999999999999⟩,⟨390831470925,999999999999999999999999999⟩,⟨127314719092,999999999999⟩,⟨1646683811775682609017555752891,47,0⟩,⟨1749471297035388556080138887370,0,102⟩,⟨1338085618513401667609035666358,28,0⟩,⟨1987867875933921368485684562062,0,51⟩,⟨2504959272838623168372399004250,0,1⟩⟩
def test1_66 : RawTrial := ⟨1438,⟨397118849495,999⟩,⟨17724412252312,99999999999999999999999999999⟩,⟨142086228925,999999999999999999999999999999999999999999999999999999999999999999999999999⟩,⟨111144574,1073741823⟩,⟨1315062312561838316153870197475,49,0⟩,⟨1892658449752410555184896160553,0,265⟩,⟨1875340749293309616191434150379,28,0⟩,⟨2023770119334523810349936483673,0,53⟩,⟨2169654863655714799397609092474,0,1⟩⟩
def band1_25 : RawBand := ⟨16579943849370459928504679,-2433609465092121,0,132213386,173193547,[⟨test1_64,119919037204097310325,26,1331010202876,13552148387420180,-17567815409481048,9764728686578622,1630224393585059255941⟩,⟨test1_65,1135685069909121599601,250,56544476601,13335554365580610,-28579628795946807,7903258133390400,15645433015124252143677⟩,⟨test1_66,6796529153154575560340,1438,15636862188,13807184716500086,-74428103971979465,8040331472275527,94101259699206858623984⟩],[132673116, 133132847, 133592577, 134052308, 134971769, 135891231, 136810692, 137730153, 138649614, 139569076, 141407998, 143246921, 145085844, 146924767, 150602612, 154280458, 157958303, 161636149, 168991840, 176347531, 183703222, 191058913, 198414603, 205770294, 220481676, 235193058, 249904440, 279327203, 308749967, 338172731, 367595495, 426441022, 485286550, 544132077, 602977605, 720668659, 838359714, 956050769, 1073741824],[169134, 253701, 295984, 338268, 359409, 380551, 401693, 422835, 443976, 465118, 486260, 507402, 528543, 549685, 570827, 591969, 613111, 634253, 655395, 676537, 697678, 718820, 739962, 761104, 782245, 803387, 845671, 887954, 930238, 972521, 1014805, 1057088, 1099372, 1183939, 1268506, 1353074, 1437641, 1522208, 1606775, 1691342, 1775909, 1860476, 2029611, 2198745, 2367880, 2537014, 2621581, 2706149, 2790716, 2875283, 2959850, 3044417, 3128984, 3213551, 3298118, 3382686, 3467253, 3551820, 3636387, 3720954, 3805521, 3890088, 3932371, 3974655, 4016939, 4059223, 4101506, 4143790, 4186073, 4228357, 4270640, 4312924, 4355207, 4397491, 4439774, 4482058, 4524341, 4566625, 4608908, 4651192, 4672334, 4693476, 4714618, 4735760, 4756901, 4778043, 4799185, 4820327, 4841468, 4862610, 4883752, 4904894, 4926035, 4947177, 4968319, 4989461, 5010603, 5031745, 5052887, 5074029, 5095170, 5116312, 5137454, 5158596, 5179737, 5200879, 5222021, 5243163, 5264304, 5285446, 5306588, 5327730, 5348872, 5370014, 5391156, 5412298, 5433439, 5454581, 5475723, 5496865, 5518006, 5539148, 5560290, 5581432, 5602573, 5623715, 5644857, 5665999, 5687140, 5708282, 5729424, 5750566, 5771707, 5792849, 5813991, 5835133, 5856274, 5877416, 5898558, 5919700, 5940841, 5961983, 5983125, 6004267, 6025409, 6046551, 6067693, 6088835, 6109976, 6131118, 6152260, 6173402, 6194543, 6215685, 6236827, 6257969, 6279110, 6300252, 6321394, 6342536, 6363677, 6384819, 6405961, 6427103, 6448244, 6469386, 6490528, 6511670, 6532811, 6553953, 6575095, 6596237, 6638520, 6680804, 6723088, 6765372, 6807655, 6849939, 6892222, 6934506, 6976789, 7019073, 7061356, 7103640, 7145923, 7188207, 7230490, 7272774, 7315057, 7357341, 7399625, 7441909, 7484192, 7526476, 7611043, 7695610, 7780178, 7864745, 7949312, 8033879, 8118447, 8203014, 8287581, 8372148, 8456715, 8541282, 8625849, 8794984, 8964118, 9133252, 9302386, 9471521, 9640655, 9809789, 9978923, 10148058, 10317192, 10486327, 10824596, 11162864, 11501133, 11839401, 12177670, 12515938, 12854207, 13530745, 14207282, 14883819, 15560356, 16236894, 17589968, 18943043, 20296118, 21649193, 24355342, 27061491, 29767640, 32473789, 37886087, 43298386, 54122982, 64947579, 86596773, 108245966, 129895160, 151544353, 162368950, 167781248, 170487397, 171840472, 172517009, 172855278, 173024412, 173108979, 173193547]⟩
theorem band1_25_ok : band1_25.check layer1 = true := by decide +kernel
def test1_70 : RawTrial := ⟨17,⟨161247829042,9⟩,⟨45499511511610,99999999999999999999999999999⟩,⟨364121706925,999999999999999⟩,⟨141859633633,999999999999⟩,⟨1404144730225230392933653187420,48,0⟩,⟨1937057877432096050753583706851,0,63⟩,⟨2379597947970809493181070678425,33,0⟩,⟨1298781456483872668781326177126,0,51⟩,⟨2528426542110108097750597232708,0,1⟩⟩
def test1_71 : RawTrial := ⟨202,⟨374680021781,999⟩,⟨44975784210419,99999999999999999999999999999⟩,⟨273130283522,9999999999999999999999999999⟩,⟨173683063594,999999999999⟩,⟨1739155846228250784227128995321,48,0⟩,⟨2526723400953118781622829509485,0,107⟩,⟨1769376381381829514921004893208,28,0⟩,⟨1283831684839233187492770667691,0,51⟩,⟨2514754048127685353659613731084,0,1⟩⟩
def test1_72 : RawTrial := ⟨1496,⟨407056918005,999⟩,⟨18577519239057,99999999999999999999999999999⟩,⟨870105691392,9999999999999999999999999999999999999999999999999999999999999999999999999999⟩,⟨106835493,1073741823⟩,⟨2412057981831042941601425223119,48,0⟩,⟨2429618815278172138704523629362,0,266⟩,⟨1922271950929395891724538588692,28,0⟩,⟨2121177717611574622304535919282,0,53⟩,⟨2131582683423247770609731750216,0,1⟩⟩
def band1_26 : RawBand := ⟨20013285118078705458014777,-2456842385943929,0,173193546,207710764,[⟨test1_70,78406725351892553345,17,1738467730104,13552326150281656,-17560742500789851,9544411329362396,1028712548789322396993⟩,⟨test1_71,938343591074433670135,202,96957511354,13639216229131429,-29837723778317678,8016712404109243,12791958783325477489795⟩,⟨test1_72,7054334104741826333708,1496,15155927489,13772037900550976,-74608159038809951,8050368784640257,97804728771829113320076⟩],[174952429, 176711312, 178470195, 180229079, 183746845, 187264612, 190782378, 194300145, 201335679, 208371212, 215406746, 222442279, 229477813, 243548879, 257619946, 271691013, 285762080, 313904213, 342046347, 370188481, 398330615, 454614882, 510899150, 567183417, 623467685, 736036219, 848604754, 961173289, 1073741824],[202842, 304263, 354974, 405685, 456395, 507106, 557816, 608527, 659237, 709948, 760659, 811370, 912791, 1014212, 1115633, 1217055, 1318476, 1419897, 1521318, 1622740, 1825582, 2028425, 2231267, 2434110, 2636952, 2839795, 2941216, 3042637, 3144058, 3245480, 3346901, 3448322, 3549743, 3651165, 3752586, 3854007, 3955428, 4056850, 4158271, 4259692, 4361113, 4462535, 4563956, 4665377, 4766798, 4868220, 4918930, 4969641, 5020351, 5071062, 5121772, 5172483, 5223194, 5273905, 5324615, 5375326, 5426036, 5476747, 5527457, 5578168, 5628879, 5679590, 5730300, 5781011, 5882432, 5983853, 6085275, 6186696, 6288118, 6389539, 6490961, 6592382, 6693803, 6795224, 6896646, 6998067, 7099488, 7200909, 7302331, 7403752, 7505173, 7606594, 7708016, 7809437, 7910858, 8012279, 8113701, 8215122, 8316543, 8417964, 8519386, 8722228, 8925071, 9127913, 9330756, 9533598, 9736441, 9939283, 10142126, 10344968, 10547811, 10750653, 10953496, 11156338, 11359181, 11562023, 11764866, 11967708, 12170551, 12373393, 12576236, 12779079, 12981922, 13184764, 13387607, 13590449, 13793292, 13996134, 14198977, 14401819, 14604662, 14807504, 15010347, 15213189, 15416032, 15618874, 15821717, 16024559, 16227402, 16430244, 16633087, 16835929, 17038772, 17241614, 17444457, 17647299, 17850142, 17951563, 18052984, 18154405, 18255827, 18357248, 18458669, 18560090, 18661512, 18762933, 18864354, 18965775, 19067197, 19168618, 19270040, 19371461, 19472883, 19574304, 19675725, 19777146, 19878568, 19979989, 20081410, 20182831, 20284253, 20385674, 20487095, 20588516, 20689938, 20791359, 20892780, 20994201, 21095623, 21197044, 21298465, 21399886, 21450597, 21501308, 21552018, 21602729, 21653439, 21704150, 21754860, 21805571, 21856282, 21906993, 21957703, 22008414, 22059124, 22109835, 22160545, 22211256, 22261967, 22312678, 22363388, 22414099, 22464810, 22515521, 22566231, 22616942, 22667653, 22718364, 22769074, 22819785, 22870495, 22921206, 22971916, 23022627, 23073338, 23124049, 23174759, 23225470, 23276180, 23326891, 23377601, 23428312, 23479023, 23529734, 23580444, 23631155, 23681865, 23732576, 23783286, 23833997, 23884708, 23935419, 23986129, 24036840, 24087550, 24138261, 24188971, 24239682, 24290393, 24341104, 24391814, 24442525, 24493235, 24543946, 24594656, 24645367, 24696078, 24746789, 24797499, 24848210, 24898920, 24949631, 25000341, 25051052, 25101763, 25152474, 25203184, 25253895, 25304605, 25355316, 25406026, 25456737, 25507448, 25558159, 25608869, 25659580, 25710291, 25761002, 25862423, 25963845, 26065266, 26166687, 26268108, 26369530, 26470951, 26572372, 26673793, 26775215, 26876636, 26978057, 27079478, 27180900, 27282321, 27383742, 27485163, 27586585, 27688006, 27789427, 27890848, 27992270, 28093691, 28195112, 28296533, 28397955, 28600797, 28803640, 29006482, 29209325, 29412167, 29615010, 29817852, 30020695, 30223537, 30426380, 30629222, 30832065, 31034907, 31237750, 31643435, 32049120, 32454806, 32860491, 33266176, 33671861, 34077546, 34483231, 34888916, 35700287, 36511657, 37323027, 38134397, 38945768, 39757138, 40568508, 42191248, 43813988, 45436729, 47059469, 48682210, 51927691, 55173171, 58418652, 64909613, 71400574, 77891536, 90873459, 103855382, 116837304, 129819227, 142801150, 155783073, 168764995, 181746918, 188237879, 194728841, 201219802, 204465283, 206088023, 206899393, 207305078, 207507921, 207609342, 207710764]⟩
theorem band1_26_ok : band1_26.check layer1 = true := by decide +kernel
def test1_73 : RawTrial := ⟨12,⟨697611575132,9⟩,⟨39057119027226,99999999999999999999999999999⟩,⟨258032346202,99999999999999⟩,⟨102730808012,999999999999⟩,⟨2369137510423144501135945490809,47,0⟩,⟨1472901358649807923718852520987,0,60⟩,⟨1286866218950187405384831152947,36,0⟩,⟨2229767320614014110613271390660,0,52⟩,⟨2526192900043043941840805663570,0,1⟩⟩
def test1_74 : RawTrial := ⟨143,⟨471388305897,999⟩,⟨47861847328004,99999999999999999999999999999⟩,⟨193821004303,99999999999999999999999999⟩,⟨215462574414,999999999999⟩,⟨2027412697201558941549179983298,48,0⟩,⟨1490697178570800867280582258851,0,100⟩,⟨2226068340907062811239237195661,28,0⟩,⟨1366214223350772400273510919573,0,51⟩,⟨2520436290032236798667904862458,0,1⟩⟩
def test1_75 : RawTrial := ⟨1450,⟨437921259601,999⟩,⟨18192861664187,99999999999999999999999999999⟩,⟨106969123538,999999999999999999999999999999999999999999999999999999999999999999999999999⟩,⟨110224757,1073741823⟩,⟨1270597632515961631989657455948,49,0⟩,⟨1462540401498902431521708325911,0,265⟩,⟨2068024683198185703939378350391,28,0⟩,⟨2077257586714368421037064404872,0,53⟩,⟨2131206706934123778828106229924,0,1⟩⟩
def band1_27 : RawBand := ⟨21384010134415972634612133,-2523971036893818,0,207710763,249107212,[⟨test1_73,55062782413132551422,12,2084941774665,13483271976277783,-16827558239470746,10139208555447640,717095294024439215782⟩,⟨test1_74,667144106749965382954,143,165010593345,13701493291931736,-28081680359311889,8109952936269537,9027084076336511011346⟩,⟨test1_75,6846648828084132971750,1450,16721807861,13793216823278960,-74532795101081103,8080047773947594,94873980793817123324746⟩],[211093696, 214476630, 217859564, 221242498, 224625431, 228008365, 234774233, 241540100, 248305968, 255071836, 261837704, 275369439, 288901174, 302432909, 315964645, 343028115, 370091586, 397155057, 424218528, 478345469, 532472410, 586599351, 640726293, 748980175, 857234058, 965487941, 1073741824],[243268, 364902, 425719, 486537, 547354, 608171, 668988, 729806, 851440, 973075, 1094709, 1216343, 1337977, 1459612, 1581246, 1702881, 1946150, 2189418, 2432687, 2675956, 2797590, 2919225, 3040859, 3162493, 3284127, 3405762, 3527396, 3649031, 3770665, 3892300, 4013934, 4135568, 4257202, 4378837, 4439654, 4500471, 4561288, 4622106, 4682923, 4743740, 4804557, 4865375, 4926192, 4987009, 5047826, 5108643, 5169460, 5230277, 5291094, 5351912, 5412729, 5473546, 5534363, 5595181, 5716815, 5838450, 5960084, 6081718, 6203352, 6324987, 6446621, 6568256, 6689890, 6811525, 6933159, 7054793, 7176427, 7298062, 7541331, 7784600, 8027868, 8271137, 8514406, 8757675, 9000943, 9244212, 9730750, 10217287, 10703825, 11190362, 11676900, 12163437, 12649975, 13623050, 14596125, 15569200, 16542275, 17515350, 18488425, 19461500, 20434575, 21407650, 22380725, 23353800, 24326875, 25299950, 26273025, 27246100, 28219175, 29192250, 29678787, 30165325, 30651863, 31138401, 31624938, 32111476, 32598013, 33084551, 33571088, 34057626, 34544163, 35030701, 35517238, 35760507, 36003776, 36247044, 36490313, 36733582, 36976851, 37220119, 37463388, 37706657, 37949926, 38193194, 38436463, 38679732, 38923001, 39166269, 39409538, 39652807, 39774441, 39896076, 40017710, 40139344, 40260978, 40382613, 40504247, 40625882, 40747516, 40869151, 40990785, 41112419, 41234053, 41355688, 41477322, 41598957, 41720591, 41842226, 41963860, 42085494, 42207128, 42328763, 42450397, 42572032, 42693666, 42815301, 42936935, 43058569, 43180203, 43301838, 43362655, 43423472, 43484289, 43545107, 43605924, 43666741, 43727558, 43788376, 43849193, 43910010, 43970827, 44031644, 44092461, 44153278, 44214095, 44274913, 44335730, 44396547, 44457364, 44518182, 44578999, 44639816, 44700633, 44761451, 44822268, 44883085, 44943902, 45004719, 45065536, 45126353, 45187170, 45247988, 45308805, 45369622, 45430439, 45491257, 45552074, 45612891, 45673708, 45734526, 45795343, 45856160, 45916977, 45977795, 46038612, 46099429, 46160246, 46221064, 46281881, 46342698, 46403515, 46464333, 46525150, 46585967, 46646784, 46707602, 46768419, 46829236, 46890053, 46950870, 47011687, 47072504, 47133321, 47194139, 47254956, 47315773, 47376590, 47437408, 47498225, 47559042, 47619859, 47680677, 47802311, 47923945, 48045579, 48167214, 48288848, 48410483, 48532117, 48653752, 48775386, 48897020, 49018654, 49140289, 49261923, 49383558, 49505192, 49626827, 49748461, 49870095, 49991729, 50113364, 50234998, 50356633, 50478267, 50599902, 50721536, 50843170, 50964804, 51086439, 51208073, 51329708, 51572977, 51816245, 52059514, 52302783, 52546052, 52789320, 53032589, 53275858, 53519127, 53762395, 54005664, 54248933, 54492202, 54735470, 54978739, 55222008, 55465277, 55951814, 56438352, 56924889, 57411427, 57897964, 58384502, 58871039, 59357577, 59844114, 60330652, 61303727, 62276803, 63249878, 64222953, 65196028, 66169103, 67142178, 68115253, 70061403, 72007553, 73953703, 75899853, 77846003, 79792153, 81738303, 85630603, 89522903, 93415204, 97307504, 101199804, 108984405, 116769005, 124553606, 132338206, 140122806, 155692007, 171261208, 186830409, 202399609, 217968810, 225753410, 233538011, 237430311, 241322611, 245214911, 247161061, 249107212]⟩
theorem band1_27_ok : band1_27.check layer1 = true := by decide +kernel
def test1_76 : RawTrial := ⟨11,⟨529278982932,9⟩,⟨31990994383326,99999999999999999999999999999⟩,⟨482137605679,999999999999999⟩,⟨187424257025,999999999999⟩,⟨1319252230774555574809567646774,49,0⟩,⟨1803383283354828313941229815854,0,63⟩,⟨1952694788384871472085466506854,35,0⟩,⟨1826362916838854214935244698619,0,52⟩,⟨2529329944754689615974393574502,0,1⟩⟩
def test1_77 : RawTrial := ⟨100,⟨580519935758,999⟩,⟨52693744506361,99999999999999999999999999999⟩,⟨630564425124,9999999999999999999999999⟩,⟨270375809964,999999999999⟩,⟨2310832924118486886452423575919,48,0⟩,⟨1668544067299425330557881903537,0,95⟩,⟨1370713945991792664906349657718,29,0⟩,⟨1504140505334821723460766425710,0,51⟩,⟨2525924717798532938153565102377,0,1⟩⟩
def test1_78 : RawTrial := ⟨1552,⟨413975460153,999⟩,⟨13373786215121,99999999999999999999999999999⟩,⟨463256198844,9999999999999999999999999999999999999999999999999999999999999999999999999999⟩,⟨102980603,1073741823⟩,⟨1614845445177486239721047026247,49,0⟩,⟨1862447436489078555063060125817,0,267⟩,⟨1954943842479432052125300831551,28,0⟩,⟨1527016441461937542116621252428,0,53⟩,⟨2148860940266946780106289138695,0,1⟩⟩
def band1_28 : RawBand := ⟨17591543582586347543016561,-2844541952167957,350736727930131,249107211,1073741824,[⟨test1_76,51691783365625818897,11,1352700769835,13808476478809851,-17589779742930879,10027070160141650,653749252170391681201⟩,⟨test1_77,468260733825637412504,100,336739214287,13754628213716023,-26628536920490651,8194516362841472,6279472775504890423844⟩,⟨test1_78,7383081663380615594585,1552,15446362630,13890575881218994,-74997588191262767,8057212767481005,102331883280890596763137⟩],[250717825, 252328439, 253939053, 255549668, 258770897, 261992126, 265213355, 268434584, 271655813, 274877042, 281319500, 287761958, 294204416, 300646874, 307089331, 313531789, 326416705, 339301621, 352186537, 365071452, 377956368, 403726200, 429496032, 455265864, 481035695, 506805527, 558345190, 609884853, 661424517, 712964180, 764503843, 867583170, 970662497, 1073741824],[131072, 262144, 327680, 393216, 425984, 458752, 491520, 524288, 557056, 589824, 622592, 655360, 720896, 786432, 851968, 917504, 983040, 1048576, 1114112, 1179648, 1310720, 1441792, 1572864, 1703936, 1835008, 1966080, 2097152, 2228224, 2359296, 2490368, 2621440, 2686976, 2752512, 2818048, 2883584, 2949120, 3014656, 3080192, 3145728, 3211264, 3276800, 3342336, 3407872, 3473408, 3538944, 3604480, 3670016, 3735552, 3801088, 3866624, 3932160, 3997696, 4063232, 4128768, 4194304, 4259840, 4325376, 4390912, 4456448, 4521984, 4587520, 4653056, 4718592, 4784128, 4849664, 4915200, 4980736, 5111808, 5242880, 5373952, 5505024, 5636096, 5767168, 6029312, 6291456, 6553600, 6815744, 7340032, 7864320, 8388608, 9437184, 10485760, 11534336, 12582912, 14680064, 16777216, 20971520, 25165824, 29360128, 33554432, 41943040, 46137344, 50331648, 54525952, 58720256, 62914560, 67108864, 69206016, 71303168, 73400320, 75497472, 77594624, 79691776, 81788928, 83886080, 85983232, 87031808, 88080384, 89128960, 90177536, 91226112, 92274688, 93323264, 94371840, 95420416, 96468992, 97517568, 98566144, 99614720, 100663296, 101711872, 102760448, 103809024, 104333312, 104857600, 105381888, 105906176, 106430464, 106954752, 107479040, 108003328, 108527616, 109051904, 109576192, 110100480, 110624768, 111149056, 111673344, 112197632, 112721920, 113246208, 113770496, 114294784, 114819072, 115343360, 115867648, 116391936, 116916224, 117440512, 117964800, 118489088, 119013376, 119537664, 120061952, 120586240, 121110528, 121634816, 122159104, 122683392, 123207680, 123731968, 124256256, 124780544, 125304832, 125829120, 126353408, 126877696, 127401984, 127926272, 128450560, 128974848, 129499136, 130023424, 130547712, 131072000, 131596288, 132120576, 132644864, 133169152, 133693440, 134217728, 134742016, 135266304, 135790592, 136314880, 137363456, 138412032, 139460608, 140509184, 141557760, 142606336, 143654912, 144703488, 145752064, 146800640, 147849216, 148897792, 149946368, 150994944, 152043520, 153092096, 154140672, 155189248, 156237824, 157286400, 158334976, 159383552, 160432128, 161480704, 162529280, 163577856, 164626432, 165675008, 166723584, 167772160, 168820736, 169869312, 170917888, 171966464, 173015040, 174063616, 175112192, 176160768, 178257920, 180355072, 182452224, 184549376, 186646528, 188743680, 190840832, 192937984, 195035136, 197132288, 199229440, 201326592, 203423744, 205520896, 207618048, 209715200, 211812352, 213909504, 216006656, 218103808, 220200960, 222298112, 224395264, 226492416, 228589568, 230686720, 232783872, 234881024, 236978176, 239075328, 241172480, 243269632, 245366784, 247463936, 249561088, 251658240, 253755392, 255852544, 257949696, 260046848, 262144000, 264241152, 266338304, 268435456, 270532608, 271581184, 272629760, 273678336, 274726912, 275775488, 276824064, 277872640, 278921216, 279969792, 281018368, 282066944, 283115520, 284164096, 285212672, 286261248, 287309824, 288358400, 289406976, 290455552, 291504128, 292552704, 293601280, 294649856, 295698432, 296747008, 297795584, 298844160, 299892736, 300941312, 301989888, 303038464, 304087040, 305135616, 306184192, 307232768, 308281344, 308805632, 309329920, 309854208, 310378496, 310902784, 311427072, 311951360, 312475648, 312999936, 313524224, 314048512, 314572800, 315097088, 315621376, 316145664, 316669952, 317194240, 317718528, 318242816, 318767104, 319291392, 319815680, 320339968, 320864256, 321388544, 321912832, 322437120, 322961408, 323485696, 324009984, 324534272, 325058560, 325582848, 326107136, 326631424, 327155712, 327680000, 328204288, 328728576, 328990720, 329252864, 329515008, 329777152, 330039296, 330301440, 330563584, 330825728, 331087872, 331350016, 331612160, 331874304, 332136448, 332398592, 332660736, 332922880, 333185024, 333447168, 333709312, 333971456, 334233600, 334495744, 334757888, 335020032, 335282176, 335544320, 335806464, 336068608, 336330752, 336592896, 336855040, 337117184, 337379328, 337641472, 337903616, 338165760, 338427904, 338690048, 338952192, 339214336, 339476480, 339738624, 340000768, 340262912, 340525056, 340787200, 341049344, 341311488, 341573632, 341835776, 341966848, 342097920, 342228992, 342360064, 342491136, 342622208, 342753280, 342884352, 343015424, 343146496, 343277568, 343408640, 343539712, 343670784, 343801856, 343932928, 344064000, 344195072, 344326144, 344457216, 344588288, 344719360, 344850432, 344981504, 345112576, 345243648, 345374720, 345505792, 345636864, 345767936, 345899008, 346030080, 346161152, 346292224, 346423296, 346554368, 346685440, 346816512, 346947584, 347078656, 347209728, 347340800, 347471872, 347602944, 347734016, 347865088, 347996160, 348127232, 348258304, 348389376, 348520448, 348651520, 348782592, 348913664, 349044736, 349175808, 349306880, 349437952, 349569024, 349700096, 349831168, 349962240, 350093312, 350224384, 350355456, 350486528, 350617600, 350748672, 350879744, 351010816, 351141888, 351272960, 351404032, 351535104, 351600640, 351666176, 351731712, 351797248, 351862784, 351928320, 351993856, 352059392, 352124928, 352190464, 352256000, 352321536, 352387072, 352452608, 352518144, 352583680, 352649216, 352714752, 352780288, 352845824, 352911360, 352976896, 353042432, 353107968, 353173504, 353239040, 353304576, 353370112, 353435648, 353501184, 353566720, 353632256, 353697792, 353763328, 353828864, 353894400, 353959936, 354025472, 354091008, 354156544, 354222080, 354287616, 354353152, 354418688, 354484224, 354549760, 354615296, 354680832, 354746368, 354811904, 354877440, 354942976, 355008512, 355074048, 355139584, 355205120, 355270656, 355336192, 355401728, 355467264, 355532800, 355598336, 355663872, 355729408, 355794944, 355860480, 355926016, 355991552, 356057088, 356122624, 356188160, 356253696, 356319232, 356384768, 356450304, 356515840, 356581376, 356646912, 356712448, 356777984, 356843520, 356909056, 356974592, 357040128, 357105664, 357171200, 357236736, 357302272, 357367808, 357433344, 357498880, 357564416, 357629952, 357695488, 357761024, 357826560, 357892096, 357957632, 358023168, 358088704, 358154240, 358219776, 358285312, 358350848, 358416384, 358481920, 358547456, 358612992, 358678528, 358744064, 358809600, 358875136, 358940672, 359006208, 359071744, 359137280, 359202816, 359268352, 359333888, 359399424, 359464960, 359530496, 359596032, 359661568, 359727104, 359792640, 359858176, 359923712, 359989248, 360054784, 360120320, 360185856, 360251392, 360316928, 360349696, 360382464, 360415232, 360448000, 360480768, 360513536, 360546304, 360579072, 360611840, 360644608, 360677376, 360710144, 360742912, 360775680, 360808448, 360841216, 360873984, 360906752, 360939520, 360972288, 361005056, 361037824, 361070592, 361103360, 361136128, 361168896, 361201664, 361234432, 361267200, 361299968, 361332736, 361365504, 361398272, 361431040, 361463808, 361496576, 361529344, 361562112, 361594880, 361627648, 361660416, 361693184, 361725952, 361758720, 361791488, 361824256, 361857024, 361889792, 361922560, 361955328, 361988096, 362020864, 362053632, 362086400, 362119168, 362151936, 362184704, 362217472, 362250240, 362283008, 362315776, 362348544, 362381312, 362414080, 362446848, 362479616, 362512384, 362545152, 362577920, 362610688, 362643456, 362676224, 362708992, 362741760, 362774528, 362807296, 362840064, 362872832, 362905600, 362938368, 362971136, 363003904, 363036672, 363069440, 363102208, 363134976, 363167744, 363200512, 363233280, 363266048, 363298816, 363331584, 363364352, 363397120, 363429888, 363462656, 363495424, 363528192, 363560960, 363593728, 363626496, 363659264, 363692032, 363724800, 363757568, 363790336, 363823104, 363855872, 363888640, 363921408, 363954176, 363986944, 364019712, 364052480, 364085248, 364118016, 364150784, 364183552, 364216320, 364249088, 364281856, 364314624, 364347392, 364380160, 364412928, 364445696, 364478464, 364511232, 364544000, 364576768, 364609536, 364642304, 364675072, 364707840, 364740608, 364773376, 364806144, 364838912, 364871680, 364904448, 364937216, 364969984, 365002752, 365035520, 365068288, 365101056, 365133824, 365166592, 365199360, 365232128, 365264896, 365297664, 365330432, 365363200, 365395968, 365428736, 365461504, 365494272, 365527040, 365559808, 365592576, 365625344, 365658112, 365690880, 365723648, 365756416, 365789184, 365821952, 365854720, 365887488, 365920256, 365953024, 365985792, 366018560, 366051328, 366084096, 366116864, 366149632, 366182400, 366215168, 366247936, 366280704, 366313472, 366346240, 366379008, 366411776, 366444544, 366477312, 366510080, 366542848, 366575616, 366608384, 366641152, 366673920, 366706688, 366739456, 366772224, 366804992, 366837760, 366870528, 366903296, 366936064, 366968832, 367001600, 367034368, 367067136, 367099904, 367132672, 367165440, 367198208, 367230976, 367263744, 367296512, 367329280, 367362048, 367394816, 367427584, 367460352, 367493120, 367525888, 367558656, 367591424, 367624192, 367656960, 367689728, 367722496, 367755264, 367788032, 367820800, 367853568, 367886336, 367919104, 367951872, 367984640, 368017408, 368050176, 368082944, 368115712, 368148480, 368181248, 368214016, 368246784, 368279552, 368312320, 368345088, 368377856, 368410624, 368443392, 368476160, 368508928, 368541696, 368574464, 368607232, 368640000, 368672768, 368705536, 368738304, 368771072, 368803840, 368836608, 368869376, 368902144, 368934912, 368967680, 369000448, 369033216, 369065984, 369098752, 369131520, 369164288, 369197056, 369229824, 369262592, 369295360, 369328128, 369360896, 369393664, 369426432, 369459200, 369491968, 369524736, 369557504, 369590272, 369623040, 369655808, 369688576, 369721344, 369754112, 369786880, 369819648, 369852416, 369885184, 369917952, 369950720, 369983488, 370016256, 370049024, 370081792, 370114560, 370147328, 370180096, 370212864, 370245632, 370278400, 370311168, 370343936, 370376704, 370409472, 370442240, 370475008, 370507776, 370540544, 370573312, 370606080, 370638848, 370671616, 370704384, 370737152, 370769920, 370802688, 370835456, 370868224, 370900992, 370933760, 370966528, 370999296, 371032064, 371064832, 371130368, 371195904, 371261440, 371326976, 371392512, 371458048, 371523584, 371589120, 371654656, 371720192, 371785728, 371851264, 371916800, 371982336, 372047872, 372113408, 372178944, 372244480, 372310016, 372375552, 372441088, 372506624, 372572160, 372637696, 372703232, 372768768, 372834304, 372899840, 372965376, 373030912, 373096448, 373161984, 373227520, 373293056, 373358592, 373424128, 373489664, 373555200, 373620736, 373686272, 373751808, 373817344, 373882880, 373948416, 374013952, 374079488, 374145024, 374210560, 374276096, 374341632, 374407168, 374472704, 374538240, 374603776, 374669312, 374734848, 374800384, 374865920, 374931456, 374996992, 375062528, 375128064, 375193600, 375259136, 375324672, 375390208, 375455744, 375521280, 375586816, 375652352, 375717888, 375783424, 375848960, 375914496, 375980032, 376045568, 376111104, 376176640, 376242176, 376307712, 376373248, 376438784, 376504320, 376569856, 376635392, 376700928, 376766464, 376832000, 376897536, 376963072, 377028608, 377094144, 377159680, 377225216, 377290752, 377356288, 377421824, 377487360, 377552896, 377618432, 377683968, 377749504, 377815040, 377880576, 377946112, 378011648, 378077184, 378142720, 378208256, 378273792, 378339328, 378404864, 378470400, 378535936, 378601472, 378667008, 378732544, 378798080, 378863616, 378929152, 378994688, 379060224, 379125760, 379191296, 379322368, 379453440, 379584512, 379715584, 379846656, 379977728, 380108800, 380239872, 380370944, 380502016, 380633088, 380764160, 380895232, 381026304, 381157376, 381288448, 381419520, 381550592, 381681664, 381812736, 381943808, 382074880, 382205952, 382337024, 382468096, 382599168, 382730240, 382861312, 382992384, 383123456, 383254528, 383385600, 383516672, 383647744, 383778816, 383909888, 384040960, 384172032, 384303104, 384434176, 384565248, 384696320, 384827392, 384958464, 385089536, 385220608, 385351680, 385482752, 385613824, 385744896, 385875968, 386007040, 386138112, 386269184, 386400256, 386531328, 386662400, 386793472, 386924544, 387055616, 387186688, 387317760, 387448832, 387710976, 387973120, 388235264, 388497408, 388759552, 389021696, 389283840, 389545984, 389808128, 390070272, 390332416, 390594560, 390856704, 391118848, 391380992, 391643136, 391905280, 392167424, 392429568, 392691712, 392953856, 393216000, 393478144, 393740288, 394002432, 394264576, 394526720, 394788864, 395051008, 395313152, 395575296, 395837440, 396099584, 396361728, 396623872, 396886016, 397148160, 397410304, 397672448, 397934592, 398458880, 398983168, 399507456, 400031744, 400556032, 401080320, 401604608, 402128896, 402653184, 403177472, 403701760, 404226048, 404750336, 405274624, 405798912, 406323200, 406847488, 407371776, 407896064, 408420352, 408944640, 409468928, 409993216, 410517504, 411041792, 412090368, 413138944, 414187520, 415236096, 416284672, 417333248, 418381824, 419430400, 420478976, 421527552, 422576128, 423624704, 424673280, 425721856, 426770432, 427819008, 428867584, 429916160, 432013312, 434110464, 436207616, 438304768, 440401920, 442499072, 444596224, 446693376, 448790528, 450887680, 452984832, 457179136, 461373440, 465567744, 469762048, 473956352, 478150656, 482344960, 486539264, 494927872, 503316480, 511705088, 520093696, 528482304, 536870912, 553648128, 570425344, 587202560, 603979776, 637534208, 671088640, 738197504, 805306368, 939524096, 1073741824]⟩
theorem band1_28_ok : band1_28.check layer1 = true := by decide +kernel
end Lvm6.Balanced.Adaptive.DensePrefix
namespace Lvm6.Balanced.Adaptive.DensePruning
open DensePrefix
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def rows1 : List RawBand := [band1_0,band1_1,band1_2,band1_3,band1_4,band1_5,band1_6,band1_7,band1_8,band1_9,band1_10,band1_11,band1_12,band1_13,band1_14,band1_15,band1_16,band1_17,band1_18,band1_19,band1_20,band1_21,band1_22,band1_23,band1_24,band1_25,band1_26,band1_27,band1_28]
noncomputable def cover1 : LayerCover 1 := by
  refine layerCover 1 rows1 (by decide +kernel) ?_
  change rows1.all (fun b => b.check layer1) = true
  simp only [rows1,List.all_cons,List.all_nil,band1_0_ok,band1_1_ok,band1_2_ok,band1_3_ok,band1_4_ok,band1_5_ok,band1_6_ok,band1_7_ok,band1_8_ok,band1_9_ok,band1_10_ok,band1_11_ok,band1_12_ok,band1_13_ok,band1_14_ok,band1_15_ok,band1_16_ok,band1_17_ok,band1_18_ok,band1_19_ok,band1_20_ok,band1_21_ok,band1_22_ok,band1_23_ok,band1_24_ok,band1_25_ok,band1_26_ok,band1_27_ok,band1_28_ok,Bool.true_and]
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
