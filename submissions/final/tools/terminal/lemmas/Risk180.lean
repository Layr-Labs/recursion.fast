import RecursionFast.Library.PaperTheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Branch180

/- A bound on distinct addresses damaged by repeated outputs or backward references.
   For each fresh query first expose at most two child labels (pad unused slots at
   a dummy address), then draw one fresh 180-bit label at the query's own address.
   Damaged addresses are absorbing. The adversary can spend the entire log budget
   on addresses of its choice and adapt to all earlier answers. -/
open RecursionFast RecursionFast.PaperTheorem Multiproof.TruncatedMerkle
open scoped NNReal
open Addressed180
noncomputable section
namespace Risk180
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 40000
abbrev Cell := Option (Finset Label)
def expose (c : Cell) (v : Label) : Cell := c.map (insert v)
def answer (c : Cell) (a : Digest) : Cell :=
  c.bind fun s => if front a ∈ s then none else some (insert (front a) s)

def charge : Cell → ℝ
  | none => 2
  | some s => 1 + min (s.card : ℝ) (2^91) / 2^91

lemma rangeC (c : Cell) : 1 ≤ charge c ∧ charge c ≤ 2 := by
  cases c with
  | none => norm_num [charge]
  | some s =>
    simp only [charge]
    have hm := min_le_right (s.card : ℝ) (2^91)
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · linear_combination (1/2^91)*hm

lemma stepRef (c : Cell) (v : Label) : charge (expose c v) ≤ charge c + 1/2^91 := by
  cases c with
  | none => norm_num [expose,charge]
  | some s =>
    simp only [expose, Option.map_some,charge]
    have hi : ((insert v s).card : ℝ) ≤ (s.card : ℝ) + 1 := by exact_mod_cast Finset.card_insert_le v s
    rcases le_total (s.card : ℝ) (2^91) with h | h
    · rw [min_eq_left h]
      have aux := min_le_left ((insert v s).card : ℝ) (2^91)
      linear_combination (1/2^91)*hi + (1/2^91)*aux
    · rw [min_eq_right h]
      have aux := min_le_right ((insert v s).card : ℝ) (2^91)
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      exact add_le_add le_rfl (div_le_div_of_nonneg_right aux (by positivity))

lemma stepAnswer (c : Cell) :
    (∑ a : Digest, charge (answer c a)) ≤ (2:ℝ)^256 * ((1+2/2^91) * charge c) := by
  classical
  rcases c with _|s
  · simp [answer,charge,Finset.sum_const,Finset.card_univ]; norm_num
  by_cases h : (s.card : ℝ) ≤ 2^91
  · let B := satisfying fun a : Digest => front a ∈ s
    let b : ℝ := charge (some s) + 1/2^91
    let u : ℝ := 1 - (s.card : ℝ)/2^91
    have hu : 0 ≤ u := by unfold u; linarith
    have e : charge (some s) = 1 + (s.card : ℝ) / 2^91 := by simp only [charge,min_eq_left h]
    have single (a : Digest) :
        charge (answer (some s) a) ≤ b + (if a ∈ B then u else 0) := by
      have mem : a ∈ B ↔ front a ∈ s := mem_satisfying _ _
      by_cases p : front a ∈ s
      · simp only [mem, p, ite_true,answer,Option.bind_some]
        change (2:ℝ) ≤ b + u
        unfold b u
        linarith
      · simp only [mem,p,ite_false,add_zero,answer,Option.bind_some]
        exact stepRef (some s) _
    calc
      _ ≤ ∑ a : Digest, (b + if a ∈ B then u else 0) := Finset.sum_le_sum fun a _ => single a
      _ = 2^256*b + (B.card : ℝ)*u := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        have he : Finset.univ.filter (fun a => a ∈ B) = B := by ext a; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        rw [he,Finset.sum_const,Finset.sum_const,Finset.card_univ,fintype_card_digest]
        simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      _ ≤ 2^256*b + (s.card : ℝ)*2^76*u := by
        have hc : (B.card : ℝ) ≤ (s.card : ℝ)*2^76 := by exact_mod_cast hitCount s
        gcongr
      _ ≤ _ := by
        unfold b u
        have v : 1 ≤ charge (some s) := (rangeC _).1
        nlinarith only [e,v, sq_nonneg ((s.card : ℝ)-2^90)]
  · have hc : charge (some s) = 2 := by
      rw [charge,min_eq_right (le_of_not_ge h)]
      norm_num
    calc
      _ ≤ ∑ _a : Digest, (2:ℝ) := Finset.sum_le_sum fun _ _ => (rangeC _).2
      _ ≤ _ := by simp [hc,Finset.sum_const, Finset.card_univ]; norm_num

variable {A : Type} [Fintype A] [DecidableEq A]
abbrev DB (A : Type) := A → Cell
structure Route (A : Type) where
  atQ : ByteArray → A
  left : ByteArray → A × Label
  right : ByteArray → A × Label

def w (d : DB A) : ℝ := ∏ i, charge (d i)
def push (d : DB A) (r : A × Label) : DB A :=
  Function.update d r.1 (expose (d r.1) r.2)

omit [DecidableEq A] in
lemma wPos (d : DB A) : 0 ≤ w d :=
  Finset.prod_nonneg fun _ _ => (show (0:ℝ) ≤ 1 by norm_num).trans (rangeC _).1

def rest (d : DB A) (i : A) := ∏ j ∈ (Finset.univ.erase i), charge (d j)

lemma restPos (d : DB A) (i : A) : 0 ≤ rest d i :=
  Finset.prod_nonneg fun _ _ => (show (0:ℝ) ≤ 1 by norm_num).trans (rangeC _).1

lemma splitW (d : DB A) (i : A) : w d = charge (d i) * rest d i :=
  (Finset.mul_prod_erase _ (fun j => charge (d j)) (Finset.mem_univ i)).symm

lemma updateW (d : DB A) (i : A) (v : Cell) :
    w (Function.update d i v) = charge v * rest d i := by
  rw [splitW _ i, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma pushW (d : DB A) (r : A × Label) :
    w (push d r) ≤ (1+1/2^91)* w d := by
  rw [push, updateW, splitW d r.1, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (restPos d _)
  linarith only [(rangeC (d r.1)).1,stepRef (d r.1) r.2]

def ask (d : DB A) (i : A) (a : Digest) : DB A := Function.update d i (answer (d i) a)

lemma askW (d : DB A) (i : A) :
    (∑ a : Digest, w (ask d i a)) ≤ (2:ℝ)^256*((1+2/2^91)*w d) := by
  simp only [ask,updateW]
  rw [← Finset.sum_mul, splitW d i, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [mul_assoc]; exact stepAnswer (d i)) (restPos _ _)

def state (r : Route A) (l : Log) : DB A :=
  l.foldl (fun d e => ask (push (push d (r.left e.1)) (r.right e.1)) (r.atQ e.1) e.2)
    (fun _ => some ∅)

def rate : ℝ := (1+2/2^91)*(1+1/2^91)*(1+1/2^91)
lemma rateGe : 1 ≤ rate := by norm_num [rate]
lemma ratePos : 0 ≤ rate := le_trans (by norm_num) rateGe
lemma drift (r : Route A) (l : Log) (q : ByteArray) :
    (∑ a : Digest, w (state r (l ++ [(q,a)]))) ≤ (2:ℝ)^256 * (rate * w (state r l)) := by
  have h (a : Digest) : state r (l ++ [(q,a)]) =
      ask (push (push (state r l) (r.left q)) (r.right q)) (r.atQ q) a := by
    simp [state,List.foldl_append]
  simp only [h]
  apply le_trans (askW _ _)
  have e := pushW (state r l) (r.left q)
  have g := pushW (push (state r l) (r.left q)) (r.right q)
  unfold rate
  linarith only [e,g]

def count (d : DB A) : ℕ := (Finset.univ.filter fun i => (d i).isNone).card
omit [DecidableEq A] in
lemma lower (d : DB A) : (2:ℝ)^count d ≤ w d := by
  let s := Finset.univ.filter fun i => (d i).isNone
  calc
    _ = ∏ _i ∈ s, (2:ℝ) := by rw [Finset.prod_const]; rfl
    _ = ∏ i ∈ s, charge (d i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' : (d i).isNone = true := (Finset.mem_filter.mp hi).2
      rw [Option.isNone_iff_eq_none.mp hi']; rfl
    _ ≤ _ := by
      unfold w
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => (d i).isNone = true)]
      apply le_mul_of_one_le_right
      · exact Finset.prod_nonneg fun i _ => (show (0:ℝ) ≤ 1 by norm_num).trans (rangeC _).1
      · let t := Finset.univ.filter (fun i => ¬(d i).isNone = true)
        have v : (∏ _i ∈ t, (1:ℝ)) ≤ ∏ i ∈ t, charge (d i) :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => (rangeC _).1
        rw [Finset.prod_const_one] at v
        exact v

variable {X : Type}

def bad (r : Route A) (m : ℕ) (_ : X) (l : Log) := m ≤ count (state r l)

lemma finished (r : Route A) (m n : ℕ) (l : Log) (x : X) :
    (prob (bad r m) (.ret x) l : ℝ) * 2^m ≤ rate^n * w (state r l) := by
    rw [prob]
    split
    · rename_i hb
      rw [NNReal.coe_one,one_mul]
      have h : m ≤ count (state r l) := hb
      calc
        _ ≤ (2:ℝ) ^ count (state r l) := by gcongr; norm_num
        _ ≤ _ := (lower _).trans (le_mul_of_one_le_left (wPos _) (one_le_pow₀ rateGe))
    · rw [NNReal.coe_zero,zero_mul]
      exact mul_nonneg (pow_nonneg ratePos _) (wPos _)

lemma genericAvg {I : Type} [Fintype I] (m n : ℕ) (f : I → ℝ≥0) (g : I → ℝ) (z : ℝ)
    (ih : ∀ a, (f a : ℝ) * 2^m ≤ rate^n * g a)
    (hd : (∑ a : I, g a) ≤ (2:ℝ)^256 * (rate*z)) :
    ((((2:ℝ≥0)^256)⁻¹ * ∑ a : I, f a : ℝ≥0) : ℝ) * 2^m ≤ rate^(n+1) * z := by
      simp only [NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_sum]
      rw [mul_assoc,Finset.sum_mul]
      calc
        _ ≤ ((2:ℝ)^256)⁻¹ * ∑ a : I, (rate^n * g a) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun a _ => ih a
        _ ≤ ((2:ℝ)^256)⁻¹ * (rate^n * (2^256 * (rate * z))) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
            (pow_nonneg ratePos _)) (by positivity)
        _ = _ := by
          rw [pow_succ rate n]
          have id (x y z : ℝ) : x⁻¹ * (y * (x * z)) = x⁻¹*x*(y*z) := by ring
          rw [id, inv_mul_cancel₀ (by positivity), one_mul, mul_assoc]


lemma freshAvg (r : Route A) (m n : ℕ) (l : Log) (q : ByteArray) (f : Digest → ℝ≥0)
    (ih : ∀ a, (f a : ℝ) * 2^m ≤ rate^n * w (state r (l ++ [(q,a)]))) :
    ((((2:ℝ≥0)^256)⁻¹ * ∑ a : Digest, f a : ℝ≥0) : ℝ) * 2^m ≤
      rate^(n+1) * w (state r l) := by
  exact genericAvg m n f (fun a => w (state r (l ++ [(q,a)]))) _ ih (drift r l q)

lemma game (r : Route A) (m : ℕ) (p : OProg X) (n : ℕ) (l : Log)
    (h : ∀ H, Consistent H l → (p.queries H).length ≤ n) :
    (prob (bad r m) p l : ℝ) * 2^m ≤ rate^n * w (state r l) := by
  induction n generalizing p l with
  | zero =>
    cases p with
    | ret x => exact finished _ _ _ _ _
    | query q c => exact (bound_zero h).elim
  | succ n ih =>
    cases p with
    | ret x => exact finished _ _ _ _ _
    | query q c =>
      rw [prob]
      cases hf : l.find? (fun e => decide (e.1 = q)) with
      | some e =>
        apply (ih (c e.2) l (bound_found hf h)).trans
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rateGe (Nat.le_succ _)) (wPos _)
      | none =>
        apply freshAvg
        exact fun a => ih (c a) _ (bound_fresh hf h a)

lemma growth (n : ℕ) (hn : n ≤ logCap) : rate^n ≤ (2:ℝ)^195 := by
  have h := Real.add_one_le_exp (rate-1)
  rw [sub_add_cancel] at h
  have hx : (n:ℝ) ≤ 2^96 := by unfold logCap at hn; exact_mod_cast hn
  calc
    _ ≤ (Real.exp (rate-1))^n := pow_le_pow_left₀ ratePos h _
    _ = Real.exp ((n:ℝ)*(rate-1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((65:ℕ)*(2:ℝ)) := by
      apply Real.exp_le_exp.mpr
      apply (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr rateGe)).trans
      norm_num [rate]
    _ = Real.exp 2 ^ 65 := Real.exp_nat_mul _ _
    _ ≤ ((2:ℝ)^3)^65 := by
      have ht : Real.exp 2 ≤ (2:ℝ)^3 := by
        rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
        have he := Real.exp_one_lt_d9
        have hp := Real.exp_pos 1
        nlinarith
      exact pow_le_pow_left₀ (Real.exp_pos _).le ht _
    _ = _ := by rw [← pow_mul]

theorem tail_bound (r : Route A) (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob (bad r 240) p [] : ℝ) ≤ 1/2^45 := by
  have g := game r 240 p n [] (fun H _ => h H)
  have ini : w (state r []) = 1 := by simp [w,state,charge]
  rw [ini,mul_one] at g
  have hm := g.trans (growth n hn)
  norm_num at hm ⊢
  linarith

/-- Linear per-query form. The large log allowance determines the split at
2^90 calls. Smaller positive budgets have a much smaller moment. -/
theorem adaptive (r : Route A) (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob (bad r 240) p [] : ℝ) ≤ (n:ℝ)/2^135 := by
  by_cases large : 2^90 ≤ n
  · apply (tail_bound r p n h hn).trans
    have hx : (2:ℝ)^90 ≤ n := by exact_mod_cast large
    apply le_trans _ (div_le_div_of_nonneg_right hx (by positivity))
    norm_num
  have small : (n:ℝ) ≤ 2^90 := by exact_mod_cast (le_of_not_ge large)
  by_cases hn0 : n = 0
  · subst n
    cases p with
    | query q c => exact (bound_zero (L:=[]) (c:=c) (q:=q) (fun H _ => h H)).elim
    | ret x => simp [prob,bad,count,state]
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0)
  have hx := Real.add_one_le_exp (rate-1)
  rw [sub_add_cancel] at hx
  have sm : rate^n ≤ 32 := by
    calc
      _ ≤ (Real.exp (rate-1))^n := pow_le_pow_left₀ ratePos hx _
      _ = Real.exp ((n:ℝ)*(rate-1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((3:ℕ)*(1:ℝ)) := by
        apply Real.exp_le_exp.mpr
        apply (mul_le_mul_of_nonneg_right small (sub_nonneg.mpr rateGe)).trans
        norm_num [rate]
      _ = Real.exp 1 ^ 3 := Real.exp_nat_mul _ _
      _ ≤ (3:ℝ)^3 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  have g := game r 240 p n [] (fun H _ => h H)
  have ini : w (state r []) = 1 := by simp [w,state,charge]
  rw [ini,mul_one] at g
  apply le_trans _ (div_le_div_of_nonneg_right hp (by positivity))
  have hm := g.trans sm
  norm_num at hm ⊢
  linarith

#print axioms Risk180.adaptive
end Risk180
end
