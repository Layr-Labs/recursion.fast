import RS130Occupancy

/- Adapted from the finite dual and band cover in Solution.lean. Grid cells use
   exact binomial numerators, with signs checked once per band and trial. -/
namespace Lvm6.Balanced.Adaptive.DensePrefix.Guess
open Finset
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
noncomputable section

def boosted (T : Trial) (inside : Prop) (u : ℝ) : ℝ :=
  binMean T.t u (fun c => if inside ∧ 3 ≤ c ∧ T.v + bonus c ≤ (c : ℝ)*T.a+T.b
    then (c : ℝ)*T.a+T.b else if 3 ≤ c then T.v + bonus c else if 2 ≤ c then T.v else 0)

theorem boosted_eq {J : Type} (T : Trial) (P : Finset J) (j : J) (u : ℝ) :
    boosted T (j ∈ P) u = binMean T.t u (roundedScore T.a T.b T.v P j) := by
  unfold boosted
  congr 1
  funext c
  unfold roundedScore useStar
  split_ifs <;> rfl

section
theorem width_dual {Ω I J : Type*} [Fintype I] [Fintype J]
    (bad : Finset Ω) (ne : bad.Nonempty)
    (u pre extra : Ω → I → ℝ) (score : J → Ω → I → ℝ) (w K : J → ℝ)
    (a k moment D H B cap target loss : ℝ)
    (bound : ∀ o ∈ bad, ∑ i, extra o i ≤ cap)
    (first : ∀ o ∈ bad, ∑ i, u o i = a)
    (prefixMass : ∀ o ∈ bad, k ≤ ∑ i, pre o i)
    (second : ∀ o ∈ bad, ∑ i, u o i ^ 2 ≤ moment)
    (weights : ∀ j, 0 ≤ w j) (pos : 0 < ∑ j, w j)
    (signH : H ≤ 0) (signB : 0 ≤ B)
    (dual : ∀ o ∈ bad, ∀ i, u o i ≤
      D + extra o i + H * pre o i + B * u o i ^ 2 + ∑ j, w j * score j o i)
    (tests : ∀ j, (∑ o ∈ bad, ∑ i, score j o i) / bad.card ≤ K j + loss)
    (budget : (Fintype.card I : ℝ)*D + cap + H*k + B*moment +
      ∑ j, w j * (K j + target) ≤ a) : target ≤ loss := by
  let c := (Fintype.card I : ℝ)*D + cap + H*k + B*moment
  have point (o) (ho : o ∈ bad) :
      a - c ≤ ∑ j, w j * ∑ i, score j o i := by
    have h := sum_le_sum (s := univ) (fun i _ => dual o ho i)
    rw [first o ho, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← mul_sum,
      sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))] at h
    simp_rw [← mul_sum] at h
    rw [sub_le_iff_le_add,add_comm]
    exact h.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl (bound o ho))
      (mul_le_mul_of_nonpos_left (prefixMass o ho) signH))
      (mul_le_mul_of_nonneg_left (second o ho) signB)) le_rfl)
  have size : (0 : ℝ) < bad.card := by exact_mod_cast card_pos.mpr ne
  have avg := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,sum_comm] at avg
  have h : a-c ≤ ∑ j, w j * (K j + loss) := by
    apply le_of_mul_le_mul_left _ size
    refine avg.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sum,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (weights j)
    rw [mul_comm (bad.card : ℝ)]
    exact (div_le_iff₀ size).mp (tests j)
  change c + _ ≤ a at budget
  simp only [mul_add,sum_add_distrib,← sum_mul] at budget h
  apply le_of_mul_le_mul_left _ pos
  linarith only [budget,h]

structure Mixture where
  count : ℕ
  trial : Fin count → Trial
  w : Fin count → ℝ
  D : ℝ
  C : ℝ
  H : ℝ
  B : ℝ
  lo : ℝ
  hi : ℝ

def Mixture.Valid (M : Mixture) (n q d m N W : ℕ) (ε : ℝ) : Prop :=
  (∀ i, (M.trial i).Valid N ∧ 16 ≤ (M.trial i).z ∧ 3/2*Real.log 2 ≤ (M.trial i).K) ∧ (∀ i, 0 ≤ M.w i) ∧ 0 < ∑ i, M.w i ∧
  0 ≤ M.C ∧ M.H ≤ 0 ∧ 0 ≤ M.B ∧
  (∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ inside : Prop,
    (inside → M.lo ≤ u) → (¬inside → u ≤ M.hi) →
    u ≤ M.D + (if inside then M.C else 0) + M.H * (if inside then u else 0) + M.B*u^2 +
      ∑ i, M.w i * boosted (M.trial i) inside u) ∧
  n*M.D + M.C*W + M.H*((d+1 : Nat) : ℝ) + M.B*(d + ((m:ℝ)-d)/N) +
    ∑ i, M.w i * ((M.trial i).cost n q d m N ε + Real.log ((2:ℝ)^264)) ≤ m

variable {F I J : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {d m N W : Nat} {ε : ℝ}

theorem mixture_bound (embed : I ↪ F) (bad : Finset (J → I)) (ne : bad.Nonempty)
    (P : (J → I) → Finset J) (p : (J → I) → J → ℝ)
    (width : ∀ u ∈ bad, (P u).card ≤ W)
    (wit : ∀ u ∈ bad, Witness embed u (P u) (p u) d m N ε)
    (M : Mixture) (ok : M.Valid (Fintype.card J) (Fintype.card I) d m N W ε)
    (band : ∀ u ∈ bad, ∀ j, (j ∈ P u → M.lo ≤ p u j) ∧ (j ∉ P u → p u j ≤ M.hi)) :
    Real.log ((2:ℝ)^264) ≤ Real.log ((Fintype.card (J → I) : ℝ) / bad.card) := by
  obtain ⟨trials,weights,pos,hC,hH,hB,point,budget⟩ := ok
  refine width_dual bad ne p (fun u => prefixFreq (P u) (p u))
    (fun u j => if j ∈ P u then M.C else 0)
    (fun i u j => boosted (M.trial i) (j ∈ P u) (p u j)) M.w
    (fun i => (M.trial i).cost (Fintype.card J) (Fintype.card I) d m N ε)
    m (↑(d+1 : Nat)) (d + ((m:ℝ)-d)/N) M.D M.H M.B (M.C*W) _ _ ?_
    (fun u hu => (wit u hu).2.1) (fun u hu => (wit u hu).2.2.1)
    (fun u hu => (wit u hu).2.2.2.1) weights pos hH hB ?_ ?_ budget
  · intro u hu
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (width u hu)) hC
  · intro u hu j
    obtain ⟨lo,hi⟩ := (wit u hu).2.2.2.2.1 j
    have h := point (p u j) lo hi (j ∈ P u) (band u hu j).1 (band u hu j).2
    unfold prefixFreq
    by_cases hj : j ∈ P u
    · simp only [ite_eq_left hj] at h ⊢
      exact h
    · simp only [ite_eq_right hj] at h ⊢
      exact h
  · intro i
    obtain ⟨⟨ht,cap,hg,hr,hx,le,hz,ha,hb,hv,hK,hp,h0,hs⟩,hz1,hk2⟩ := trials i
    let : NeZero (M.trial i).t := ⟨ht.ne'⟩
    simp_rw [boosted_eq]
    exact iid_conditional (t := (M.trial i).t) (d := d) (m := m) (N := N) (ε := ε) embed hg hr hx le hz ha hb hv hz1 hK hp h0 hs hk2 cap P p bad ne
      (fun u hu => (wit u hu).1 _)
end
/-- Clipping allowance in millionths so the upward rounding is less than one mark. -/
def fineLoss (L : Layer) : ℝ := ((L.e : ℝ)/1000000) * (L.d+1 : Nat)

def fineFee (R : RawTrial) (L : Layer) (fee : ℤ) : Bool :=
  decide (R.K * (↑(R.t*L.e*(L.d+1)*L.N + L.m*(R.t*(R.t-1)/2)*1000000 : Nat) : ℤ) ≤
    fee * (1000000*L.N))
theorem fineFee_le (R : RawTrial) (L : Layer) (fee : ℤ)
    (pos : 0 < L.N) (ok : fineFee R L fee = true) :
    (R.K : ℝ) * (R.t*(fineLoss L) + (L.m : ℝ)*R.t.choose 2/L.N) ≤ fee := by
  have pn : (0 : ℝ) < L.N := by exact_mod_cast pos
  simp only [fineFee,← Nat.choose_two_right] at ok
  have h := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true ok)
  push_cast at h
  unfold fineLoss
  push_cast
  field_simp
  linarith only [h]

theorem fineCost_le (R : RawTrial) (L : Layer) (fee : ℤ)
    (pos : 0 < L.N) (ok : R.good L.N = true) (check : R.checkMass L.d = true)
    (feeOk : fineFee R L fee = true) :
    R.trial.cost L.n (2^64) L.d L.m L.N (fineLoss L) ≤ (R.price L fee : ℝ)*unitLog := by
  obtain ⟨_,_,_,_,hx,hy⟩ := R.valid _ ok
  have hu := R.mass_bound _ hy check
  have a := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg L.n)
  have b := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg ((R.t-1)*(L.d+1)))
  have c := mul_le_mul_of_nonneg_right (fineFee_le R L fee pos feeOk) unitLog_pos.le
  simp only [Trial.cost,RawTrial.trial,bandCost,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,RawTrial.price,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
  unfold RawTrial.mass at a
  linarith only [a,b,c]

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
  E.raw.good L.N && E.raw.checkMass L.d && fineFee E.raw L E.fee &&
    decide (0 < E.w) && decide (E.t = E.raw.t) && decide (E.A = E.raw.A) &&
    decide (E.b = E.raw.B) && decide (E.V = E.raw.V) &&
    decide (E.cost = E.raw.price L E.fee) &&
    decide (16 * E.raw.z.den ≤ E.raw.z.num) && decide (3 * 2^47 ≤ E.raw.K) &&
    decide (3 ≤ E.raw.t) && decide (E.b ≤ 0)

def Entry.weight (E : Entry) : ℝ := (E.w : ℝ)/((scale : ℝ)^2*unitLog)
def Entry.charge (E : Entry) : ℤ := E.w*(E.cost+264*scale)
/-- Evaluate each occupied-cell numerator with a single large power.
All operations have natural operands, including the two truncated subtractions. -/
def exactFactored (l t a b v w : Nat) (pre : Bool) : Nat :=
  let den := grid^t
  let q := grid-l
  let p := q^(t-3)
  let z := p*q^3
  let o := t*l*(p*q^2)
  let d := t*(t-1)/2*l^2*(p*q)
  let r := triples t*l^3*p
  let pair := (v + 5*2^47)*den - ((v + 5*2^47)*(z+o) + 5*2^47*d + scale*r)
  let star := a*t*l*grid^(t-1) + b*(z+o+d) + v*d - (b*den + a*(o+2*d))
  (w * (if pre then max pair star else pair)) >>> (30*t)

theorem exactFactored_eq (l t a b v w : Nat) (pre : Bool) (ht : 3 ≤ t) :
    exactFactored l t a b v w pre = exactValue grid l t a b v w pre := by
  have e0 : ∀ q : Nat, q^(t-3)*q^3 = q^t := fun q => by
    rw [← pow_add, Nat.sub_add_cancel ht]
  have e1 : ∀ q : Nat, q^(t-3)*q^2 = q^(t-1) := fun q => by
    rw [← pow_add, show t-3+2=t-1 by omega]
  have e2 : ∀ q : Nat, q^(t-3)*q = q^(t-2) := fun q => by
    rw [← pow_succ, show t-3+1=t-2 by omega]
  simp only [exactFactored, exactValue, Nat.shiftRight_eq_div_pow,
    pow_mul 2 30 t, e0, e1, e2]
  rfl


/-- Keep coefficients small until the final multiplication by the common power.
Using the Nat primitives directly also saves kernel unfolding per grid cell. -/
def factoredNat (l t a b v w : Nat) (pre : Bool) : Nat :=
  let den := Nat.pow grid t
  let q := Nat.sub grid l
  let p := Nat.pow q (Nat.sub t 3)
  let z := Nat.pow q 3
  let o := Nat.mul (Nat.mul t l) (Nat.pow q 2)
  let d := Nat.mul (Nat.mul (Nat.div (Nat.mul t (Nat.sub t 1)) 2) (Nat.pow l 2)) q
  let r := Nat.mul (triples t) (Nat.pow l 3)
  let c := Nat.mul 5 (Nat.pow 2 47)
  let pair := Nat.sub (Nat.mul (Nat.add v c) den)
    (Nat.mul p (Nat.add (Nat.add (Nat.mul (Nat.add v c) (Nat.add z o)) (Nat.mul c d)) (Nat.mul scale r)))
  let star := Nat.sub (Nat.add (Nat.mul (Nat.mul (Nat.mul a t) l) (Nat.pow grid (Nat.sub t 1)))
    (Nat.mul p (Nat.add (Nat.mul b (Nat.add (Nat.add z o) d)) (Nat.mul v d))))
    (Nat.add (Nat.mul b den) (Nat.mul p (Nat.mul a (Nat.add o (Nat.mul 2 d)))))
  Nat.shiftRight (Nat.mul w (if pre then max pair star else pair)) (Nat.mul 30 t)

theorem factoredNat_eq (l t a b v w : Nat) (pre : Bool) :
    factoredNat l t a b v w pre = exactFactored l t a b v w pre := by
  let q := grid-l
  let p := q^(t-3)
  let z := q^3
  let o := t*l*q^2
  let d := t*(t-1)/2*l^2*q
  let r := triples t*l^3
  let c : Nat := 5*2^47
  let pair := (v+c)*grid^t - p*((v+c)*(z+o) + c*d + scale*r)
  let star := a*t*l*grid^(t-1) + p*(b*(z+o+d) + v*d) - (b*grid^t + p*(a*(o+2*d)))
  change (w * (if pre then max pair star else pair)) >>> (30*t) = _
  have ep : pair = (v+c)*grid^t - ((v+c)*(p*q^3+t*l*(p*q^2)) +
      c*(t*(t-1)/2*l^2*(p*q)) + scale*(triples t*l^3*p)) := by
    unfold pair z o d r
    congr 1
    ring
  have es : star = a*t*l*grid^(t-1) + b*(p*q^3+t*l*(p*q^2)+t*(t-1)/2*l^2*(p*q)) +
      v*(t*(t-1)/2*l^2*(p*q)) -
      (b*grid^t + a*(t*l*(p*q^2)+2*(t*(t-1)/2*l^2*(p*q)))) := by
    unfold star z o d
    congr 1 <;> ring
  rw [ep,es]
  rfl

def Entry.value (E : Entry) (pre : Bool) (l : Nat) : Nat :=
  factoredNat l E.t E.A.toNat (-E.b).toNat E.V.toNat E.w.toNat pre

def scoreSum (pre : Bool) (l : Nat) (tests : List Entry) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun e _ acc => Nat.add (e.value pre l) acc) tests

theorem scoreSum_eq (pre : Bool) (l : Nat) (tests : List Entry) :
    scoreSum pre l tests = (tests.map fun E => E.value pre l).sum := by
  induction tests with
  | nil => rfl
  | cons e tests ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    rfl

structure RawBand where
  D : ℤ
  C : ℤ
  H : ℤ
  B : ℤ
  lo : Nat
  hi : Nat
  tests : List Entry
  front : List Nat
  rest : List Nat

def RawBand.mix (M : RawBand) : Mixture :=
  ⟨M.tests.length,fun i => (M.tests.get i).raw.trial,fun i => (M.tests.get i).weight,
    (M.D:ℝ)/(scale:ℝ)^2,(M.C:ℝ)/scale,(M.H:ℝ)/scale,(M.B:ℝ)/scale,(M.lo:ℝ)/grid,(M.hi:ℝ)/grid⟩

/-- Check each cell in natural numbers. The sign checks in RawBand.check
justify the conversions in cell_sound. -/
def RawBand.cell (M : RawBand) (pre : Bool) (l h : Nat) : Bool :=
  Nat.ble (Nat.mul (Nat.mul (Nat.add scale (if pre then (-M.H).toNat else 0)) h) (Nat.div scale grid))
    (Nat.add (Nat.add (Nat.add M.D.toNat (if pre then Nat.mul M.C.toNat scale else 0))
      (Nat.div (Nat.mul (Nat.mul (Nat.mul M.B.toNat scale) l) l) (Nat.pow grid 2))) (scoreSum pre l M.tests))

theorem RawBand.cell_sound (M : RawBand) (pre : Bool) (l h : Nat)
    (hD : 0 ≤ M.D) (hH : M.H ≤ 0) (hC : 0 ≤ M.C) (hB : 0 ≤ M.B)
    (ok : M.cell pre l h = true) :
    cellCheck scale grid (M.D + if pre then M.C*scale else 0) M.H M.B
      ((M.tests.map fun E => E.value pre l).sum : Nat) pre l h = true := by
  unfold cell at ok
  rw [scoreSum_eq] at ok
  rw [Nat.ble_eq] at ok
  change (scale + (if pre then (-M.H).toNat else 0))*h*(scale/grid) ≤
    M.D.toNat + (if pre then M.C.toNat*scale else 0) +
    M.B.toNat*scale*l*l/grid^2 + (M.tests.map fun E => E.value pre l).sum at ok
  have cmp := Int.ofNat_le.mpr ok
  unfold cellCheck
  apply decide_eq_true
  cases pre <;> simp only [Bool.false_eq_true,ite_true,ite_false,
    Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
    Int.natCast_ediv,Int.toNat_of_nonneg hD,Int.toNat_of_nonneg hB,
    Int.toNat_of_nonneg hC,Int.toNat_of_nonneg (neg_nonneg.mpr hH),
    sub_eq_add_neg,neg_zero,add_zero] at cmp ⊢ <;> exact cmp

def RawBand.budget (M : RawBand) (L : Layer) (W : Nat) : Bool :=
  decide (((L.n:ℤ)*M.D + M.C*W*scale + M.H*(L.d+1)*scale + (M.tests.map Entry.charge).sum)*L.N +
    M.B*scale*((L.d:ℤ)*L.N + L.m - L.d) ≤ (L.m:ℤ)*scale^2*L.N)

/-- Evaluate directly through the list recursor so the kernel does not need
to construct course-of-values recursion data for all remaining endpoints. -/
def cellGrid (lo hi : Nat) (test : Nat → Nat → Bool) (ends : List Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun h rest next l => (Nat.ble l h && Nat.ble h grid && test l h) &&
      (if rest.isEmpty then h == hi else next h)) ends lo

theorem cellGrid_eq (lo hi : Nat) (test : Nat → Nat → Bool) (ends : List Nat) :
    cellGrid lo hi test ends = checkGrid grid lo hi test ends := by
  induction ends generalizing lo with
  | nil => rfl
  | cons h rest ih =>
    change ((Nat.ble lo h && Nat.ble h grid && test lo h) &&
      (if rest.isEmpty then h == hi else cellGrid h hi test rest)) = _
    have hb : (Nat.ble lo h && Nat.ble h grid) = decide (lo ≤ h ∧ h ≤ grid) := by
      apply Bool.eq_iff_iff.mpr
      simp
    rw [hb, ih, checkGrid]

def RawBand.check (M : RawBand) (L : Layer) (W : Nat) : Bool :=
  decide (0 < L.N) && decide (0 < M.tests.length) && decide (M.H ≤ 0) &&
  decide (0 ≤ M.D) && decide (0 ≤ M.C) && decide (0 ≤ M.B) && M.tests.all (fun E => E.check L) && M.budget L W &&
  (cellGrid M.lo grid (M.cell true) M.front && cellGrid 0 M.hi (M.cell false) M.rest)

theorem entry_sum {α : Type} [AddCommMonoid α] (tests : List Entry) (f : Entry → α) :
    (tests.map f).sum = ∑ i : Fin tests.length, f (tests.get i) := by
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  intro i hi _
  simp

variable {E : Entry} {L : Layer}

theorem Entry.sound (ok : E.check L = true) (pos : 0 < L.N) :
    (E.raw.trial.Valid L.N ∧ 16 ≤ E.raw.trial.z ∧ 3/2*Real.log 2 ≤ E.raw.trial.K) ∧ 0 < E.weight ∧
    E.weight * (E.raw.trial.cost L.n (2^64) L.d L.m L.N (fineLoss L) + Real.log ((2:ℝ)^264)) ≤
      (E.charge : ℝ)/(scale:ℝ)^2 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨good,mass,fee,w,_,_,_,_,cost,zz,kk,_,_⟩ := ok
  have sp := scale_pos
  have wp : (0 : ℝ) < E.w := by exact_mod_cast w
  have up := unitLog_pos
  have pw : 0 < E.weight := by unfold weight; positivity
  refine ⟨⟨(E.raw.valid _ good).1,?_,?_⟩,pw,?_⟩
  · change 16 ≤ (E.raw.z.num:ℝ) / E.raw.z.den
    apply (le_div_iff₀ (by unfold Ratio.den; positivity)).mpr
    exact_mod_cast zz
  · change _ ≤ (E.raw.K:ℝ) * unitLog
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr kk) up.le)
    unfold unitLog
    push_cast
    exact le_of_eq (by ring)
  have eq : Real.log ((2:ℝ)^264) = 264 * (scale : ℝ) * unitLog := by
    rw [Real.log_pow]
    unfold scale unitLog
    push_cast
    ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (add_le_add (fineCost_le E.raw L E.fee pos good mass fee) le_rfl) pw.le).trans_eq ?_
  unfold charge weight
  rw [cost]
  push_cast
  field_simp

theorem Entry.score (ok : E.check L = true) {l : Nat} {u : ℝ}
    (hl : l ≤ grid) (low : (l:ℝ)/grid ≤ u) (high : u ≤ 1) (pre : Bool) :
    (E.value pre l : ℝ)/(scale:ℝ)^2 ≤ E.weight * boosted E.raw.trial (pre = true) u := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨good,_,_,w,t,a,b,v,_,_,_,ht3,hb⟩ := ok
  obtain ⟨_,_,ha,hv,_⟩ := E.raw.valid _ good
  have sp := scale_pos
  have up := unitLog_pos
  rw [b] at hb
  have h := exactValue_le (by decide : 0 < grid) hl ht3 low high
    E.raw.A.toNat (-E.raw.B).toNat E.raw.V.toNat E.w.toNat pre
  have cast (z : ℤ) (hz : 0 ≤ z) : (z.toNat : ℝ) = z := by
    exact_mod_cast Int.toNat_of_nonneg hz
  rw [cast _ ha,cast _ (neg_nonneg.mpr hb),cast _ hv,cast _ w.le,
    Int.cast_neg,neg_mul,neg_neg] at h
  unfold value weight
  rw [t,a,b,v,factoredNat_eq,exactFactored_eq _ _ _ _ _ _ _ ht3,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm (_^2) unitLog,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem RawBand.budget_le (M : RawBand) (L : Layer) (W : Nat) (pos : 0 < L.N)
    (ok : M.budget L W = true) :
    (L.n:ℝ)*M.mix.D + M.mix.C*W + M.mix.H * ((L.d+1:Nat):ℝ) +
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

theorem RawBand.valid (M : RawBand) (L : Layer) (W : Nat) (ok : M.check L W = true) :
    M.mix.Valid L.n (2^64) L.d L.m L.N W (fineLoss L) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc,List.all_eq_true] at ok
  obtain ⟨pn,count,hH,hD,hC,hB,tests,budget,cells⟩ := ok
  rw [cellGrid_eq, cellGrid_eq] at cells
  have coverage : checkBandGrid grid M.lo M.hi M.cell M.front M.rest = true :=
    by rw [checkBandGrid, Bool.and_eq_true]; exact cells
  have checked (i : Fin M.tests.length) := tests _ (List.get_mem M.tests i)
  have sound (i : Fin M.tests.length) := Entry.sound (checked i) pn
  have sp := scale_pos
  let : Nonempty (Fin M.tests.length) := ⟨⟨0,count⟩⟩
  refine ⟨fun i => (sound i).1,fun i => (sound i).2.1.le,?_,?_,?_,?_,?_,?_⟩
  · exact sum_pos (fun i _ => (sound i).2.1) (univ_nonempty : (univ : Finset (Fin M.tests.length)).Nonempty)
  · exact div_nonneg (by exact_mod_cast hC : (0:ℝ) ≤ M.C) sp.le
  · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hH : (M.H:ℝ) ≤ 0) sp.le
  · exact div_nonneg (by exact_mod_cast hB : (0:ℝ) ≤ M.B) sp.le
  · intro u h0 h1 inside low high
    obtain ⟨pre,l,h,e,lh,hg,a,b,c⟩ := band_grid_cover (by decide : 0 < grid)
      coverage h0 h1 inside low high
    rw [← propext e]
    have cellOk := M.cell_sound pre l h hD hH hC hB c
    have sc : ((((M.tests.map fun E => E.value pre l).sum : ℕ) : ℤ) : ℝ)/(scale:ℝ)^2 ≤
        ∑ i : Fin M.tests.length, (M.tests.get i).weight *
          boosted (M.tests.get i).raw.trial (pre = true) u := by
      rw [Int.cast_natCast,entry_sum,Nat.cast_sum,sum_div]
      exact sum_le_sum fun i _ => Entry.score (checked i) (lh.trans hg) a h1 pre
    have cmp := cellCheck_sound (by decide : 0 < scale) (by decide : 0 < grid)
      (by decide) hH hB a b cellOk sc
    cases pre <;> simp only [Bool.false_eq_true,ite_true,ite_false,mix,Int.cast_add,
      Int.cast_mul,Int.cast_natCast,add_zero] at cmp ⊢
    · exact cmp
    · rw [add_div, show (M.C:ℝ)*scale/(scale:ℝ)^2 = (M.C:ℝ)/scale by field_simp] at cmp
      exact cmp
  · refine le_trans (add_le_add le_rfl ?_) (M.budget_le L W pn budget)
    rw [entry_sum,Int.cast_sum,sum_div]
    exact sum_le_sum fun i _ => (sound i).2.2

theorem band_union {Ω T : Type*} [Fintype Ω] (bad : Finset Ω)
    (bands : Finset T) (small : bands.card ≤ 64) (event : T → Finset Ω)
    (cover : ∀ o ∈ bad, ∃ t ∈ bands, o ∈ event t)
    (bound : ∀ t ∈ bands, (event t).Nonempty →
      Real.log ((2 : ℝ)^264) ≤ Real.log ((Fintype.card Ω : ℝ) / (event t).card)) :
    bad.card * 2^258 ≤ Fintype.card Ω := by
  have count (t) (ht : t ∈ bands) : (event t).card * 2^264 ≤ Fintype.card Ω := by
    rcases (event t).eq_empty_or_nonempty with h|h
    · simp [h]
    have hb : (0 : ℝ) < (event t).card := by exact_mod_cast card_pos.mpr h
    have hn := hb.trans_le (Nat.cast_le.mpr (card_le_univ (event t)))
    have p := (Real.log_le_log_iff (by positivity) (div_pos hn hb)).mp (bound t ht h)
    rw [le_div_iff₀ hb,mul_comm] at p
    exact_mod_cast p
  have incl : bad ⊆ bands.biUnion event := fun o ho => mem_biUnion.mpr (cover o ho)
  have size := (card_le_card incl).trans card_biUnion_le
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 64)
  rw [Nat.mul_assoc,show 2^258 * 64 = (2:Nat)^264 by decide]
  refine (Nat.mul_le_mul_right _ size).trans ?_
  rw [sum_mul]
  refine (sum_le_sum count).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ small
/-- Different bands may use different trials. The cover is checked on a
single scalar, the smallest selected frequency, or one for an empty prefix. -/
structure Cover (n q d m N W : Nat) (ε : ℝ) where
  count : Nat
  small : count ≤ 64
  mix : Fin count → Mixture
  valid : ∀ i, (mix i).Valid n q d m N W ε
  covers : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ∃ i, (mix i).lo ≤ y ∧ y ≤ (mix i).hi
variable {F I J : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {d m N W : Nat} {ε : ℝ}

omit [Fintype J] in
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
    (C : Cover (Fintype.card J) (Fintype.card I) d m N W ε)
    (bad : Finset (J → I))
    (wit : ∀ x ∈ bad, ∃ P p, P.card ≤ W ∧ Witness v x P p d m N ε) :
    bad.card * 2^258 ≤ Fintype.card (J → I) := by
  have he : instJ = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst instJ
  choose! P p data using wit
  have good := fun x hx => (data x hx).2
  let event := fun i => bad.filter fun x => ∀ j,
    (j ∈ P x → (C.mix i).lo ≤ p x j) ∧ (j ∉ P x → p x j ≤ (C.mix i).hi)
  refine band_union bad univ (by rw [card_univ,Fintype.card_fin]; exact C.small) event ?_ ?_
  · intro x hx
    obtain ⟨y,lo,hi,split⟩ := cutoff (P x) (p x) (good x hx).2.2.2.2.1 (good x hx).2.2.2.2.2
    obtain ⟨i,left,right⟩ := C.covers y lo hi
    refine ⟨i,mem_univ _,mem_filter.mpr ⟨hx,fun j => ?_⟩⟩
    exact ⟨fun h => left.trans ((split j).1 h),fun h => ((split j).2 h).trans right⟩
  · intro i _ ne
    exact mixture_bound v _ ne P p (fun x hx => (data x (mem_filter.mp hx).1).1) (fun x hx => good x (mem_filter.mp hx).1)
      (C.mix i) (C.valid i) (fun _ hx => (mem_filter.mp hx).2)
/-- Overlap is permitted. Every new band must start no later than the
previous upper endpoint, and the final one must reach the full grid. -/
def bandsChain (prev : Nat) : List RawBand → Bool
  | [] => false
  | m :: rest => decide (m.lo ≤ prev) &&
      (if rest.isEmpty then decide (grid ≤ m.hi) else bandsChain m.hi rest)

def bandsOK (bands : List RawBand) : Bool :=
  decide (bands.length ≤ 64) && bandsChain 0 bands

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
def layerCover (L : Layer) (W : Nat) (bands : List RawBand) (adj : bandsOK bands = true)
    (checks : bands.all (fun b => b.check L W) = true) : Cover L.n (2^64) L.d L.m L.N W (fineLoss L) := by
  rw [bandsOK,Bool.and_eq_true,decide_eq_true_eq] at adj
  rw [List.all_eq_true] at checks
  refine ⟨bands.length,adj.1,fun i => (bands.get i).mix,?_,?_⟩
  · intro i
    exact RawBand.valid (bands.get i) L W (checks _ (List.get_mem bands i))
  · intro y low high
    obtain ⟨b,mem,hit⟩ := bandsChain_covers adj.2 (by simpa using low) high
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
    exact ⟨i,by rw [hi]; exact hit⟩

end
end Lvm6.Balanced.Adaptive.DensePrefix.Guess
