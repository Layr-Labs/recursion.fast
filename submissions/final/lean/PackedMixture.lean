import PackedRS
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
