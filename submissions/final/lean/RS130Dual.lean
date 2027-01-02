import RS130Occupancy
section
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
end
section
namespace Lvm6.Balanced.Adaptive.DensePrefix.Guess
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 32768
noncomputable section
def testWidth_0 : RawTrial := ⟨155,⟨133754539103,9⟩,⟨51890251165464,9999999999999999999999999999⟩,⟨331876942537,999999999999⟩,⟨877815263094,99999999999999⟩,⟨1950370389740509926596810947782,40,0⟩,⟨2457888642954991815167716165278,0,50⟩,⟨1973868601371588141299171485286,33,0⟩,⟨1851506031246030991248588758598,0,48⟩,⟨1955433773932064543002684148261,0,2⟩⟩
def testWidth_1 : RawTrial := ⟨157,⟨137242884259,9⟩,⟨27062417556867,9999999999999999999999999999⟩,⟨716106814352,9999999999999⟩,⟨135420366984,9999999999999⟩,⟨1442305116768729214859512674157,42,0⟩,⟨2212757052826630860358852741622,0,53⟩,⟨2025347489638385278363655942963,33,0⟩,⟨1931238650854184279027974864788,0,49⟩,⟨2244585942367306367181381136733,0,2⟩⟩
def testWidth_2 : RawTrial := ⟨148,⟨210999766008,9⟩,⟨19488949309715,9999999999999999999999999999⟩,⟨438144703932,9999999999999⟩,⟨163752824189,9999999999999⟩,⟨2421810296790741026419342501154,42,0⟩,⟨1949958303420282117911049399991,0,54⟩,⟨1556903473338657414507077514035,34,0⟩,⟨1390777896777707163220868292399,0,49⟩,⟨2052970716451649235012110399312,0,2⟩⟩
def testWidth_3 : RawTrial := ⟨141,⟨102006822076,9⟩,⟨19137618175941,9999999999999999999999999999⟩,⟨228519730182,9999999999999⟩,⟨197749334897,9999999999999⟩,⟨1489144695466016565230090008111,43,0⟩,⟨1997381007735272447196195044215,0,55⟩,⟨1505354992634292081385716632780,33,0⟩,⟨1365706069274971641469910002567,0,49⟩,⟨1459531656930537014355249274394,0,1⟩⟩
def testWidth_4 : RawTrial := ⟨123,⟨945659727351,99⟩,⟨37374409680949,9999999999999999999999999999⟩,⟨181925200704,9999999999999⟩,⟨230028301647,9999999999999⟩,⟨1773971668723109179837250923941,42,0⟩,⟨1552696366806059163539003034522,0,54⟩,⟨1395547437848201922857758128865,33,0⟩,⟨1333563499584543760817360192698,0,48⟩,⟨1514745257552822623078769405614,0,1⟩⟩
def testWidth_5 : RawTrial := ⟨107,⟨832147257078,99⟩,⟨36491163628891,9999999999999999999999999999⟩,⟨132020462989,9999999999999⟩,⟨267946129591,9999999999999⟩,⟨2116408632671391959334271039986,42,0⟩,⟨2200281725530515632207169646417,0,55⟩,⟨2456065197568308741931938799943,32,0⟩,⟨1302048227337258045117558534260,0,48⟩,⟨1738144470324153797482162668898,0,1⟩⟩
def testWidth_6 : RawTrial := ⟨93,⟨650708753433,99⟩,⟨69722945404786,9999999999999999999999999999⟩,⟨114843697776,9999999999999⟩,⟨305438069537,9999999999999⟩,⟨2525324458471861881392302082689,41,0⟩,⟨1828530569091093568913831452847,0,54⟩,⟨1920553254871327521203789737492,32,0⟩,⟨2487797823941110662472702271406,0,48⟩,⟨1821933829266567998718781897145,0,1⟩⟩
def testWidth_7 : RawTrial := ⟨88,⟨756471688182,99⟩,⟨60254277348359,9999999999999999999999999999⟩,⟨735051733956,99999999999999⟩,⟨354747436847,9999999999999⟩,⟨1696958152366773429133527005368,42,0⟩,⟨2022810114281468176161223469221,0,55⟩,⟨2232710341239206841834358618193,32,0⟩,⟨2149944458027759130188212353850,0,48⟩,⟨1851072451319571025213988089026,0,1⟩⟩
def testWidth_8 : RawTrial := ⟨84,⟨941519010043,99⟩,⟨45408108312244,9999999999999999999999999999⟩,⟨459884020442,99999999999999⟩,⟨409404180729,9999999999999⟩,⟨1299357376860647406872092133339,43,0⟩,⟨1907484654194903447848641038962,0,56⟩,⟨1389436817651221477406454883287,33,0⟩,⟨1620215445469814177101038517420,0,48⟩,⟨1875009673857706824356968107986,0,1⟩⟩
def testWidth_9 : RawTrial := ⟨76,⟨979170280113,99⟩,⟨49863993113877,9999999999999999999999999999⟩,⟨378858461449,99999999999999⟩,⟨460006895031,9999999999999⟩,⟨1329496016137015684783888785157,43,0⟩,⟨1725612860360163612291127014547,0,56⟩,⟨1445000285093734302577064557936,33,0⟩,⟨1779206728022170501741194938697,0,48⟩,⟨1929441696573435469040424815613,0,1⟩⟩
def testWidth_10 : RawTrial := ⟨72,⟨118025531705,9⟩,⟨39578978440551,9999999999999999999999999999⟩,⟨265164362187,99999999999999⟩,⟨518464630490,9999999999999⟩,⟨1887836186726634246805748577325,43,0⟩,⟨1917295507984566320650415309290,0,57⟩,⟨1741749422168075985562110001152,33,0⟩,⟨1412225141473383621764796216566,0,48⟩,⟨1955105171664531125117995555015,0,1⟩⟩
def testWidth_19 : RawTrial := ⟨378,⟨191980868070,99⟩,⟨16044400544544,9999999999999999999999999999⟩,⟨107477005866,9999999999999999999999⟩,⟨65345279,1073741823⟩,⟨1366597470961383833163234645979,45,0⟩,⟨1691290650935173126525327635828,0,86⟩,⟨2266510042995559802663108136140,30,0⟩,⟨2289933365805067029252578087923,0,50⟩,⟨1441200317610185254034811527270,0,1⟩⟩
def testWidth_46 : RawTrial := ⟨407,⟨166135256079,99⟩,⟨15867624398175,9999999999999999999999999999⟩,⟨266335652108,9999999999999999999999999⟩,⟨77406960,1073741823⟩,⟨1636884331560968502953647397772,45,0⟩,⟨2122219847812099577526336074309,0,95⟩,⟨1961378913506679306600565398568,30,0⟩,⟨2264703031102006399491317948808,0,50⟩,⟨1441200310860805263585667275563,0,1⟩⟩
def testWidth_52 : RawTrial := ⟨398,⟨162196448931,99⟩,⟨17572232774450,9999999999999999999999999999⟩,⟨251827508151,9999999999999999999999999⟩,⟨79382701,1073741823⟩,⟨1515824128254072896011915030690,45,0⟩,⟨2222180182482219979394106034182,0,95⟩,⟨1914877686361172861300740917821,30,0⟩,⟨2507992868302581042877923646310,0,50⟩,⟨1462014665084906151834218562283,0,1⟩⟩
def testWidth_56 : RawTrial := ⟨50,⟨216367926831,9⟩,⟨25037460217220,9999999999999999999999999999⟩,⟨166294175886,99999999999999⟩,⟨762257632526,9999999999999⟩,⟨2193770876132788686727538967812,44,0⟩,⟨1521271140002929249306155389889,0,58⟩,⟨1596513508878015430213440530022,34,0⟩,⟨1786732866312225304659509899606,0,49⟩,⟨2101947940521853922005476039359,0,1⟩⟩
def testWidth_58 : RawTrial := ⟨46,⟨236105420205,9⟩,⟨30163430741993,9999999999999999999999999999⟩,⟨155452379513,99999999999999⟩,⟨828893375024,9999999999999⟩,⟨1980148174426822902675612967060,44,0⟩,⟨1713236921096150974407788141994,0,58⟩,⟨1742150504448701847261964926976,34,0⟩,⟨2152534346530276435454161239277,0,49⟩,⟨2108188832036475353804740780459,0,1⟩⟩
def testWidth_62 : RawTrial := ⟨40,⟨308866147824,9⟩,⟨31105141033373,9999999999999999999999999999⟩,⟨125509739354,99999999999999⟩,⟨975286686834,9999999999999⟩,⟨2259331088551550755473543465422,44,0⟩,⟨1426424919776917149137401270458,0,58⟩,⟨2279029912850535104882123839897,34,0⟩,⟨2219737038558754544466860670430,0,49⟩,⟨2118067119971742212711589017566,0,1⟩⟩
def testWidth_64 : RawTrial := ⟨38,⟨219723581065,9⟩,⟨32756135500549,9999999999999999999999999999⟩,⟨966237331271,999999999999999⟩,⟨106532863610,999999999999⟩,⟨2343530981418325773507971621082,44,0⟩,⟨2312841025426291090391473889476,0,59⟩,⟨1621273866819798576200029306880,34,0⟩,⟨2337555940756117125240233529386,0,49⟩,⟨2227557771121088496869711702763,0,1⟩⟩
def testWidth_66 : RawTrial := ⟨34,⟨282161899711,9⟩,⟨31105141033373,9999999999999999999999999999⟩,⟨999133211991,999999999999999⟩,⟨116175791470,999999999999⟩,⟨1345653441950083540849964049068,45,0⟩,⟨2271040509041253012875000359222,0,59⟩,⟨2081987340601994214221466199654,34,0⟩,⟨2219737038558754544466860670430,0,49⟩,⟨2233945847084647676644198489862,0,1⟩⟩
def testWidth_68 : RawTrial := ⟨30,⟨300896373821,9⟩,⟨36101781175633,9999999999999999999999999999⟩,⟨103229134642,99999999999999⟩,⟨127989130136,999999999999⟩,⟨1277303844890654436488578938424,45,0⟩,⟨1361664863719548964520231086529,0,58⟩,⟨2220223360307077224785330464358,34,0⟩,⟨1288154597137441375844453502358,0,48⟩,⟨2264299145439920997609818767034,0,1⟩⟩
def testWidth_69 : RawTrial := ⟨304,⟨140333417979,99⟩,⟨19717620070178,9999999999999999999999999999⟩,⟨468078961514,999999999999999999999999999999⟩,⟨147204341,1073741823⟩,⟨2505047785995159480425715577371,45,0⟩,⟨1518702490514895214323713960077,0,110⟩,⟨1656764574907006783580005162024,30,0⟩,⟨1407096387540713862433566656492,0,49⟩,⟨1810956141200072434339688417784,0,1⟩⟩
def testWidth_70 : RawTrial := ⟨26,⟨258109046460,9⟩,⟨57611647183613,9999999999999999999999999999⟩,⟨104317909484,99999999999999⟩,⟨143588391452,999999999999⟩,⟨1795927477447699875282848857275,44,0⟩,⟨2195879390118545461409841851203,0,58⟩,⟨1904508609336518305334803038208,34,0⟩,⟨2055652262895036651612784233443,0,48⟩,⟨2304079979166484991690037864807,0,1⟩⟩
def testWidth_72 : RawTrial := ⟨22,⟨308442514438,9⟩,⟨57680151069090,9999999999999999999999999999⟩,⟨100164922237,99999999999999⟩,⟨166855246683,999999999999⟩,⟨2084458415197354914840377443077,44,0⟩,⟨2110966601829283023409786816613,0,58⟩,⟨2275904050189486700509472699187,34,0⟩,⟨2058096563207247690710968567533,0,48⟩,⟨2336355885296666983179418405919,0,1⟩⟩
def testWidth_74 : RawTrial := ⟨17,⟨364159407003,9⟩,⟨67014731249269,9999999999999999999999999999⟩,⟨116642963721,99999999999999⟩,⟨199853094544,999999999999⟩,⟨2148920526191361635242157256213,44,0⟩,⟨1428032677271027927228613608820,0,57⟩,⟨1343511076640528455935335176601,35,0⟩,⟨2391165513820729215975873578881,0,48⟩,⟨2380239999962263087851861412677,0,1⟩⟩
def testWidth_75 : RawTrial := ⟨197,⟨164279767343,99⟩,⟨21449056683684,9999999999999999999999999999⟩,⟨891762412389,9999999999999999999999999999999⟩,⟨226013398560,999999999999⟩,⟨1898216546389824083042859415767,46,0⟩,⟨2517946141273612449526741882052,0,113⟩,⟨1939473168966107897474742296248,30,0⟩,⟨1530655833125366828127699517209,0,49⟩,⟨2104136367176508517297374082692,0,1⟩⟩
def testWidth_76 : RawTrial := ⟨10,⟨463047579024,9⟩,⟨50699682845648,9999999999999999999999999999⟩,⟨491085356713,99999999999999⟩,⟨205866159810,999999999999⟩,⟨1462949996639823887075336495059,45,0⟩,⟨2274267528351568223011465854031,0,56⟩,⟨1708344036878198944694092483788,35,0⟩,⟨1809025134059376057895562090333,0,48⟩,⟨2472240022879770932080138846787,0,1⟩⟩
def testWidth_77 : RawTrial := ⟨76,⟨158886982684,99⟩,⟨10145561416880,9999999999999999999999999999⟩,⟨281579693323,9999999999999999999999⟩,⟨304225591092,999999999999⟩,⟨1350452875282914983692929145868,48,0⟩,⟨1400962832672102787896248459138,0,85⟩,⟨1875806405158619874961760882524,30,0⟩,⟨1448022912344858917209014007407,0,50⟩,⟨2444506699917861925502654521430,0,1⟩⟩
def testWidth_78 : RawTrial := ⟨325,⟨105972280204,99⟩,⟨19666067770127,9999999999999999999999999999⟩,⟨94576,99999999999999999999999999999999999999999999⟩,⟨325258656,1073741823⟩,⟨1387398536241913926135996272496,47,0⟩,⟨1806621871732905925899429353385,0,179⟩,⟨2502199723104383284394122459217,29,0⟩,⟨1403417492475640108038352405006,0,49⟩,⟨1907597094819066660887334742465,0,1⟩⟩
def testWidth_79 : RawTrial := ⟨43,⟨799695945204,99⟩,⟨91689188427639,99999999999999999999999999999⟩,⟨403167871144,999999999999999999999⟩,⟨490000000000,999999999999⟩,⟨2406787381647639358520495921085,48,0⟩,⟨2266017476216293234322038732831,0,82⟩,⟨2360285830368979157358576129802,32,0⟩,⟨1308631826294297603158947987865,0,50⟩,⟨2429466680840746363421477647183,0,1⟩⟩
namespace W65548
def layer : Layer := ⟨8388608,32773,130000,7162,81951⟩
def widthCap : Nat := 65548
def band0 : RawBand := ⟨144814696556618034110780688,209716124112824,-2218532608776497,320974779215468,0,1073741824,[⟨testWidth_75,11532420520317641999281,197,84103992030,13111804564309595,-31527986732377422,8616936356788461,100273102410714925564785⟩,⟨testWidth_76,352157729483130534339,10,1447619609059,12724561389690580,-15525246380000698,9972782665008543,4380588805423649116205⟩,⟨testWidth_79,1816176971751211845394,43,372700864797,13771149596623155,-22845071543473577,9259627259946852,21316274050144361719806⟩],[90293085, 137605940, 174185734, 204573919, 230788971, 253970864, 274845594, 293910326, 311522990, 327951159, 343400961, 358035206, 371985288, 385359280, 398247621, 410727213, 422864443, 434717465, 446337951, 457772465, 469063564, 480250692, 491370930, 502459631, 513550979, 524678486, 535875458, 547175433, 558612615, 570222311, 582041386, 594108750, 606465887, 619157449, 632231922, 645742399, 659747474, 674312301, 689509847, 705422404, 722143415, 739779711, 758454262, 778309602, 799512124, 822257514, 846777703, 873349843, 902308037, 934058848, 969102079, 1008059023, 1051711480, 1073741824],[1962605, 2634458, 3102138, 3478756, 3807824, 4111845, 4404903, 4697326, 4997855, 5314877, 5657304, 6035337, 6461268, 6950398, 7522139, 8201305, 9019530, 10016585, 11241151, 12750381, 14607715, 16879358, 19631787, 22934327, 26869619, 31549737, 37130154, 43811365, 51818522, 61354199, 72534810, 85345752, 99655977, 115291920, 132118308, 150074085, 169156339, 189375920, 210709878, 233067619, 256281394, 280125440, 304358954, 328779199, 353268609, 377826059, 402582963, 427813239, 453950159, 481625155, 511748659, 545667652, 585471372, 634608206, 699220158, 791318929, 937351181, 1073741824]⟩
def rows := [band0]
theorem covered : bandsOK rows = true := by decide +kernel
theorem checked : rows.all (fun b => b.check layer widthCap) = true := by
  decide +kernel
def certifiedCover := layerCover layer widthCap rows covered checked
end W65548
namespace W114709
def layer : Layer := ⟨8388608,32773,130000,229213,81951⟩
def widthCap : Nat := 114709
def band0 : RawBand := ⟨85490356703006378632993265,118769500910637,-2132755097512450,0,0,318767104,[⟨testWidth_76,342088926137376193982,10,2429684795188,12724561389690580,-15525246380000698,9972782665008543,4370520002077894775848⟩,⟨testWidth_77,2785024167209817351213,76,176464611709,13536493647309713,-23884767010053397,8603382245374557,37370442739377775766827⟩,⟨testWidth_78,11976075420500958115126,325,51639370779,13265979016392576,-50240148435986587,8438912478118072,158963438377173720509270⟩],[52958457, 78142993, 96773619, 111589460, 123851510, 134275041, 143311885, 151267361, 158357810, 164742133, 170540407, 175845510, 180730692, 185254688, 189465275, 193401805, 197097051, 200578576, 203869767, 206990625, 209958382, 212787979, 215492453, 218083240, 220570427, 222962951, 225268768, 227494989, 229647996, 231733539, 233756816, 235722541, 237635004, 239498123, 241315483, 243090376, 244825835, 246524658, 248189436, 249822574, 251426309, 253002728, 254553781, 256081297, 257586995, 259072492, 260539316, 261988912, 263422650, 264841835, 266247708, 267641457, 269024218, 270397082, 271761099, 273117282, 274466611, 275810035, 277148478, 278482839, 279813997, 281142813, 282470131, 283796782, 285123587, 286451356, 287780894, 289113001, 290448473, 291788105, 293132692, 294483034, 295839933, 297204197, 298576644, 299958099, 301349400, 302751397, 304164956, 305590959, 307030308, 308483924, 309952751, 311437758, 312939940, 314460323, 315999962, 317559947, 319141404, 320745498, 322373435, 324026465, 325705886, 327413047, 329149350, 330916256, 332715286, 334548026, 336416132, 338321334, 340265440, 342250342, 344278021, 346350552, 348470110, 350638977, 352859550, 355134344, 357466005, 359857314, 362311197, 364830735, 367419172, 370079927, 372816605, 375633008, 378533147, 381521257, 384601810, 387779530, 391059408, 394446722, 397947051, 401566296, 405310701, 409186871, 413201797, 417362879, 421677949, 426155300, 430803710, 435632472, 440651424, 445870980, 451302160, 456956626, 462846714, 468985471, 475386691, 482064951, 489035648, 496315040, 503920283, 511869468, 520181663, 528876951, 537976469, 547502447, 557478246, 567928398, 578878647, 590355986, 602388700, 615006410, 628240115, 642122243, 656686705, 671968950, 688006032, 704836680, 722501381, 741042465, 760504209, 780932942, 802377165, 824887677, 848517714, 873323086, 899362330, 926696862, 955391131, 985512782, 1017132823, 1050325790, 1073741824],[1158610, 1530207, 1770701, 1948865, 2090662, 2208861, 2310708, 2400714, 2481880, 2556310, 2625540, 2690733, 2752798, 2812467, 2870345, 2926947, 2982724, 3038081, 3093393, 3149014, 3205291, 3262568, 3321198, 3381547, 3444005, 3508990, 3576961, 3648423, 3723940, 3804147, 3889763, 3981605, 4080608, 4187846, 4304552, 4432145, 4572257, 4726761, 4897796, 5087789, 5299470, 5535865, 5800264, 6096152, 6427091, 6796536, 7207592, 7662716, 8163400, 8709880, 9300943, 9933891, 10604697, 11308343, 12039275, 12791890, 13560968, 14341984, 15131284, 15926134, 16724682, 17525855, 18329238, 19134946, 19943505, 20755753, 21572757, 22395749, 23226073, 24065151, 24914455, 25775489, 26649776, 27538854, 28444273, 29367600, 30310424, 31274369, 32261108, 33272382, 34310026, 35375998, 36472415, 37601597, 38766117, 39968864, 41213115, 42502620, 43841709, 45235417, 46689634, 48211297, 49808617, 51491373, 53271275, 55162431, 57181949, 59350716, 61694427, 64244947, 67042132, 70136287, 73591505, 77490216, 81939381, 87078863, 93092495, 100222013, 108782798, 119176996, 131891885, 147456430, 166307878, 188512709, 213354789, 239024470, 262885379, 282523911, 296859797, 306313732, 312097456, 315464302, 317365484, 318420189, 318767104]⟩
def band1 : RawBand := ⟨87218085171254375042506661,0,-1821862241708334,0,318767104,335544320,[⟨testWidth_76,342088926137376193982,10,2486435427692,12724561389690580,-15525246380000698,9972782665008543,4370520002077894775848⟩,⟨testWidth_77,2785024167209817351213,76,189752035446,13536493647309713,-23884767010053397,8603382245374557,37370442739377775766827⟩,⟨testWidth_78,11976075420500958115126,325,52945990893,13265979016392576,-50240148435986587,8438912478118072,158963438377173720509270⟩],[319163934, 319643440, 320222932, 320923383, 321770222, 322794303, 324033103, 325532194, 327347064, 329545386, 332209845, 335441685, 339365180, 344133302, 349934935, 357004113, 365631887, 376181617, 389108697, 404985956, 424536210, 448673587, 478555275, 515645102, 561790050, 619310821, 691109158, 780799035, 892875426, 1032937188, 1073741824],[1182025, 1580473, 1852259, 2065779, 2247044, 2409122, 2559743, 2704075, 2845960, 2988548, 3134668, 3287074, 3448632, 3622484, 3812208, 4021981, 4256758, 4522461, 4826162, 5176238, 5582431, 6055740, 6608021, 7251195, 7996020, 8850580, 9818891, 10900210, 12089532, 13379287, 14761678, 16230835, 17784202, 19423011, 21152047, 22979035, 24913888, 26967993, 29153636, 31483638, 33971272, 36630563, 39477039, 42529026, 45809540, 49348861, 53187912, 57382673, 62010057, 67175920, 73026228, 79762772, 87665015, 97119079, 108651672, 122956573, 140875368, 163242697, 190448069, 221636881, 253963296, 283067428, 305341016, 319959653, 328473019, 333055740, 335412259, 335544320]⟩
def band2 : RawBand := ⟨84423723161629796211722668,0,-1866682049807129,0,335544320,369098752,[⟨testWidth_76,342088926137376193982,10,2645654362521,12724561389690580,-15525246380000698,9972782665008543,4370520002077894775848⟩,⟨testWidth_77,2785024167209817351213,76,173395256671,13536493647309713,-23884767010053397,8603382245374557,37370442739377775766827⟩,⟨testWidth_78,11976075420500958115126,325,55162135777,13265979016392576,-50240148435986587,8438912478118072,158963438377173720509270⟩],[335906703, 336344689, 336874116, 337514168, 338288096, 339224099, 340356407, 341726607, 343385282, 345394042, 347828041, 350779122, 354359756, 358708005, 363993796, 370426899, 378267104, 387837241, 399539869, 413878651, 431485625, 453155764, 479890267, 512949942, 553919817, 604786029, 668026794, 746721935, 844690389, 966669412, 1073741824],[1144154, 1527059, 1786755, 1989622, 2160849, 2313041, 2453605, 2587443, 2718144, 2848597, 2981340, 3118789, 3263409, 3417853, 3585102, 3768599, 3972403, 4201350, 4461220, 4758895, 5102466, 5501233, 5965494, 6506017, 7133083, 7855105, 8677022, 9598946, 10615688, 11717592, 12892569, 14128627, 15416053, 16748707, 18124409, 19544696, 21014298, 22540591, 24133157, 25803493, 27564891, 29432474, 31423404, 33557292, 35856857, 38348937, 41065989, 44048285, 47347128, 51029559, 55185319, 59937260, 65457127, 71989772, 79890463, 89681641, 102134898, 118372338, 139932344, 168599908, 205525252, 249132571, 293023199, 328259999, 350409602, 361816957, 367004432, 369098752]⟩
def band3 : RawBand := ⟨77448087524107504958303356,0,-1876499198517572,308666397789381,369098752,1073741824,[⟨testWidth_76,342088926137376193982,10,1392368029396,12724561389690580,-15525246380000698,9972782665008543,4370520002077894775848⟩,⟨testWidth_78,11976075420500958115126,325,63101814618,13265979016392576,-50240148435986587,8438912478118072,158963438377173720509270⟩,⟨testWidth_79,1597511369802543118223,43,379047346112,13771149596623155,-22845071543473577,9259627259946852,21097608448195692992635⟩],[369653959, 370316881, 371108581, 372054310, 373184370, 374535164, 376150486, 378083104, 380396717, 383168391, 386491602, 390480072, 395272639, 401039489, 407990212, 416384309, 426545057, 438877997, 453895912, 472253016, 494792467, 522613523, 557168369, 600405066, 654984689, 724622572, 814646240, 932948895, 1073741824],[1049617, 1395343, 1626798, 1805234, 1953791, 2083955, 2202384, 2313387, 2420018, 2524628, 2629177, 2735422, 2845052, 2959790, 3081482, 3212182, 3354240, 3510399, 3683899, 3878591, 4099052, 4350683, 4639761, 4973390, 5359277, 5805233, 6318319, 6903625, 7562853, 8293089, 9086338, 9930251, 10810031, 11710912, 12620367, 13529444, 14433131, 15330025, 16221695, 17112025, 18006698, 18912874, 19839055, 20795128, 21792557, 22844727, 23967435, 25179550, 26503871, 27968207, 29606711, 31461469, 33584280, 36038461, 38900263, 42259167, 46215887, 50876557, 56341757, 62690427, 69961723, 78141482, 87161066, 96911875, 107270339, 118122439, 129378684, 140977199, 152878099, 165053888, 177479579, 190124623, 202947595, 215893944, 228896725, 241879871, 254763237, 267468419, 279924294, 292071444, 303864957, 315275517, 326289014, 336905095, 347135123, 356999945, 366527774, 375752369, 384711596, 393446407, 402000212, 410418631, 418749582, 427043705, 435355120, 443742547, 452270867, 461013228, 470053890, 479492090, 489447373, 500067077, 511537075, 524097567, 538066943, 553878957, 572142695, 593743282, 620019063, 653090956, 696516311, 756695031, 846208966, 992823294, 1073741824]⟩
def rows := [band0, band1, band2, band3]
theorem covered : bandsOK rows = true := by decide +kernel
theorem checked : rows.all (fun b => b.check layer widthCap) = true := by
  decide +kernel
def certifiedCover := layerCover layer widthCap rows covered checked
end W114709
namespace W8388608
def layer : Layer := ⟨8388608,32773,130000,8131372,38773⟩
def widthCap : Nat := 8388608
def band0 : RawBand := ⟨615740812243805957362676184,0,-163020263384356,0,0,16777216,[⟨testWidth_0,2254279658840902982062,155,91041465251,11433961373653932,-13804866373429348,9468499812255923,72915323751552518887110⟩],[5284341, 7037693, 8209409, 9109386, 9855297, 10505707, 11094592, 11643931, 12169281, 12682599, 13193836, 13711944, 14245581, 14803689, 15396024, 16033721, 16729945, 17500699, 18365872, 19350623, 20487251, 21817723, 23397110, 25298222, 27617798, 30484590, 34069629, 38598799, 44367720, 51759177, 61264302, 73510389, 89299370, 109660325, 135918067, 169780493, 213450053, 269767060, 342394430, 436055922, 556843374, 712612926, 913495990, 1073741824],[8344844, 12383707, 14768357, 15955595, 16477998, 16693548, 16777216]⟩
def band1 : RawBand := ⟨192673152346092739722686827,0,-334522883136069,0,16777216,18874368,[⟨testWidth_0,2254279658840902982062,155,161411661427,11433961373653932,-13804866373429348,9468499812255923,72915323751552518887110⟩],[16889394, 17049666, 17279228, 17609198, 18085819, 18778919, 19796065, 21306949, 23586410, 27091254, 32596254, 41425712, 55821957, 79504338, 118564841, 183008303, 289330316, 464745636, 754154516, 1073741824],[2611208, 3762755, 4768826, 5783257, 6883139, 8119269, 9518453, 11069307, 12704739, 14301932, 15718618, 16852418, 17677542, 18233379, 18587270, 18804189, 18874368]⟩
def band2 : RawBand := ⟨153771321159525775412282299,0,-433107277824896,0,18874368,20971520,[⟨testWidth_1,2371345757858736833887,157,173889740952,11874365078861630,-14691955730653916,9478954777735082,74789701839671653695519⟩],[18994149, 19166709, 19415822, 19776507, 20300881, 21067563, 22197174, 23878536, 26413751, 30296150, 36342768, 45909503, 61219787, 85857814, 125562246, 189554849, 292693576, 458925242, 726845621, 1073741824],[2083990, 2933105, 3640698, 4334012, 5080916, 5939309, 6970599, 8241187, 9809776, 11691794, 13802793, 15924862, 17773973, 19156773, 20060171, 20594010, 20889659, 20971520]⟩
def band3 : RawBand := ⟨132401838281257889919095727,0,-512165222601241,0,20971520,23068672,[⟨testWidth_1,2371345757858736833887,157,186038120262,11874365078861630,-14691955730653916,9478954777735082,74789701839671653695519⟩],[21091111, 21261510, 21504686, 21852481, 22351411, 23070119, 24111191, 25630267, 27867410, 31198815, 36220973, 43882998, 55684580, 73963789, 102332922, 146376813, 214757605, 320922924, 485751008, 741656587, 1073741824],[1794379, 2486025, 3040466, 3566672, 4120119, 4747777, 5503391, 6457227, 7702544, 9350974, 11494553, 14104923, 16902601, 19390286, 21178478, 22242875, 22797877, 23065803, 23068672]⟩
def band4 : RawBand := ⟨125930920773080650933697869,0,-540437262825727,0,23068672,25165824,[⟨testWidth_2,2274900497910575875748,148,198666464203,12084826583210306,-15024772245846832,9653612829152089,71621689884726326249144⟩],[23171248, 23316785, 23523516, 23817646, 24237064, 24836978, 25698650, 26943173, 28753605, 31410899, 35352193, 41263622, 50222504, 63905422, 84889526, 117112550, 166603292, 242615859, 359363162, 538674734, 814078439, 1073741824],[1706682, 2321592, 2785504, 3198960, 3606413, 4038836, 4526433, 5105880, 5827239, 6762082, 8011625, 9706673, 11974495, 14829541, 17996592, 20888217, 22984338, 24216496, 24841414, 25132675, 25165824]⟩
def band5 : RawBand := ⟨122581058510600099195380100,0,-597243549816292,0,25165824,27262976,[⟨testWidth_3,2182270972156699628334,141,219927379974,12168818176208551,-15296489531162215,9358464992068953,67208405106786239127638⟩],[25255168, 25382054, 25562417, 25819112, 26185074, 26708057, 27457868, 28537597, 30101367, 32382759, 35740562, 40731679, 48224056, 59564212, 76818344, 103128208, 143266283, 204503204, 297929813, 440466883, 657929729, 989703697, 1073741824],[1661283, 2234868, 2651315, 3007829, 3344543, 3686239, 4053927, 4470408, 4964820, 5578092, 6370571, 7432375, 8893834, 10922066, 13662544, 17064043, 20651435, 23646590, 25587927, 26612143, 27087222, 27262976]⟩
def band6 : RawBand := ⟨143782502397412083948348445,0,-532394372572199,0,27262976,29360128,[⟨testWidth_4,1870556246289084716262,123,243289091082,11958415357067580,-15117283933896492,9327707495851445,57564761489125714998850⟩],[27369267, 27521539, 27739921, 28053600, 28505137, 29157081, 30102292, 31480401, 33504604, 36505922, 41006640, 47840460, 58341996, 74630690, 100026129, 139686112, 201638042, 298412714, 449583755, 685726985, 1054604680, 1073741824],[1948616, 2608147, 3075473, 3464018, 3818693, 4164828, 4521138, 4905068, 5336091, 5838751, 6446340, 7205829, 8184291, 9475554, 11201062, 13487506, 16388747, 19739510, 23061515, 25768078, 27574686, 28602289, 29128895, 29360128]⟩
def band7 : RawBand := ⟨135774757826767685849835872,0,-593989522630218,0,29360128,31457280,[⟨testWidth_4,1870556246289084716262,123,254326955274,11958415357067580,-15117283933896492,9327707495851445,57564761489125714998850⟩],[29477668, 29643975, 29879511, 30213547, 30688164, 31364261, 32330731, 33718710, 35724086, 38643431, 42931462, 49291611, 58814202, 73178360, 94941101, 127967509, 178102918, 254212129, 369751507, 545148778, 811414731, 1073741824],[1840091, 2459718, 2899014, 3265507, 3602057, 3933318, 4278181, 4655130, 5085906, 5599353, 6236631, 7058951, 8158743, 9672981, 11788088, 14699475, 18451275, 22650626, 26421970, 29033896, 30472429, 31152390, 31448557, 31457280]⟩
def band8 : RawBand := ⟨125363204513074788540837389,0,-659545100172157,0,31457280,33554432,[⟨testWidth_4,1870556246289084716262,123,266349792204,11958415357067580,-15117283933896492,9327707495851445,57564761489125714998850⟩],[31561951, 31708141, 31912462, 32198305, 32598725, 33160657, 33951157, 35066772, 36647802, 38900267, 42129914, 46794591, 53583391, 63532361, 78188195, 99839390, 131857014, 179213102, 249256651, 352856845, 506090089, 732734713, 1067960832, 1073741824],[1698988, 2257866, 2647064, 2966211, 3254316, 3533082, 3818361, 4124904, 4469405, 4873544, 5368122, 5999538, 6840422, 8006642, 9680835, 12128741, 15645156, 20280046, 25337938, 29464042, 31906038, 33032268, 33483559, 33554432]⟩
def band9 : RawBand := ⟨115209165224719427591694052,0,-725971357627592,0,33554432,35651584,[⟨testWidth_4,1870556246289084716262,123,278474633959,11958415357067580,-15117283933896492,9327707495851445,57564761489125714998850⟩],[33638367, 33754072, 33913644, 34133852, 34437991, 34858530, 35440904, 36249022, 37373355, 38942940, 41143358, 44243731, 48637040, 54899303, 63874067, 76789842, 95422886, 122330560, 161196390, 217336112, 298427163, 415559175, 584750572, 829139176, 1073741824],[1561375, 2059806, 2398172, 2668420, 2905693, 3128583, 3349586, 3579161, 3827982, 4108787, 4438586, 4841928, 5356315, 6041620, 6996692, 8387474, 10486775, 13693126, 18376956, 24265085, 29792951, 33315306, 34904941, 35489240, 35651584]⟩
def band10 : RawBand := ⟨140209635122364609957988879,0,-650089617141427,0,35651584,37748736,[⟨testWidth_5,1636820128933616194718,107,303491760107,12030088804838683,-15257201619600779,9275780342669610,49822081503369492375222⟩],[35743685, 35872928, 36054394, 36309386, 36668084, 37173420, 37886793, 38896617, 40331306, 42379273, 45320066, 49572974, 55772187, 64880110, 78351996, 98368777, 128172251, 172572263, 238722091, 337276365, 484108872, 702869400, 1028792928, 1073741824],[1900194, 2501092, 2902810, 3217363, 3486979, 3733187, 3969431, 4205755, 4451063, 4714565, 5007047, 5342360, 5739499, 6225816, 6842203, 7651586, 8752568, 10299379, 12522608, 15717970, 20103479, 25421690, 30587482, 34333544, 36387990, 37316632, 37695662, 37748736]⟩
def band11 : RawBand := ⟨132649446853456390138993758,0,-707273906627447,0,37748736,39845888,[⟨testWidth_5,1636820128933616194718,107,315352908996,12030088804838683,-15257201619600779,9275780342669610,49822081503369492375222⟩],[37837409, 37960435, 38131200, 38368376, 38698071, 39156906, 39796463, 40689788, 41941019, 43699806, 46183138, 49708511, 54744101, 61983363, 72452767, 87662873, 109819251, 142127659, 189250327, 257981424, 358229703, 504447616, 717714899, 1028777566, 1073741824],[1797735, 2360203, 2733668, 3024378, 3272232, 3497457, 3712586, 3926885, 4148479, 4385700, 4648257, 4948613, 5303928, 5739113, 6291912, 7021603, 8023974, 9456135, 11571594, 14742644, 19360799, 25371134, 31561966, 36104586, 38473060, 39448592, 39805983, 39845888]⟩
def band12 : RawBand := ⟨123771247530942061462495339,0,-767006944197986,0,39845888,41943040,[⟨testWidth_5,1636820128933616194718,107,327907898482,12030088804838683,-15257201619600779,9275780342669610,49822081503369492375222⟩],[39915588, 40011195, 40142376, 40322441, 40569742, 40909635, 41377251, 42021439, 42910427, 44140043, 45845769, 48220548, 51541183, 56207288, 62797919, 72151927, 85479129, 104513107, 131726820, 170646872, 226311112, 305923385, 419786687, 582636598, 815548282, 1073741824],[1677413, 2190468, 2524611, 2779540, 2992295, 3181252, 3357346, 3528154, 3699758, 3877800, 4068248, 4278145, 4516527, 4795751, 5133599, 5556789, 6107098, 6852321, 7906112, 9462868, 11850854, 15570847, 21135815, 28294743, 35077233, 39319122, 41150997, 41789072, 41943040]⟩
def band13 : RawBand := ⟨150623584456640764483622994,0,-660163142489962,0,41943040,44040192,[⟨testWidth_6,1397730137510753301680,93,356449740701,11820347881444041,-15050881450654734,9175905452203283,42435597199807815268008⟩],[41999281, 42077800, 42187453, 42340645, 42554781, 42854332, 43273805, 43862044, 44688543, 45852819, 47498539, 49835095, 53170880, 57964749, 64904870, 75026715, 89883494, 111785786, 144143239, 191975900, 262690749, 367234552, 521790592, 750283996, 1073741824],[2041330, 2654163, 3043446, 3331499, 3563427, 3761108, 3936946, 4098810, 4252188, 4401268, 4549551, 4700241, 4856546, 5021939, 5200445, 5396990, 5617878, 5871478, 6169262, 6527428, 6969501, 7530592, 8264483, 9255397, 10636856, 12618281, 15507233, 19668135, 25262501, 31679606, 37358318, 41046576, 42886156, 43665395, 43970455, 44040192]⟩
def band14 : RawBand := ⟨158113303010122410009374317,0,-653740771786652,0,44040192,46137344,[⟨testWidth_7,1335973137288229456003,88,372128337670,11940391956622403,-15291352235985801,9237062682236048,40319642071578671096151⟩],[44086595, 44151537, 44242445, 44369743, 44548077, 44798063, 45148791, 45641439, 46334553, 47311846, 48693889, 50655888, 53455086, 57473356, 63283368, 71749976, 84181041, 102543641, 129768669, 170194095, 230240080, 319432115, 451917651, 648711202, 941027653, 1073741824],[2142834, 2778425, 3177086, 3467874, 3698268, 3891165, 4059401, 4210954, 4351205, 4484050, 4612513, 4739111, 4866095, 4995627, 5129931, 5271439, 5422954, 5587849, 5770340, 5975861, 6211613, 6487393, 6816866, 7219577, 7724198, 8373856, 9234941, 10411476, 12067069, 14451820, 17909110, 22771054, 28973459, 35501418, 40701511, 43786092, 45247199, 45856236, 46095555, 46137344]⟩
def band15 : RawBand := ⟨152116762263980925685469031,0,-700577103224186,0,46137344,48234496,[⟨testWidth_7,1335973137288229456003,88,384091979337,11940391956622403,-15291352235985801,9237062682236048,40319642071578671096151⟩],[46187332, 46256656, 46352815, 46486237, 46671436, 46928649, 47286150, 47783561, 48476615, 49444097, 50798080, 52699208, 55379779, 59178854, 64595626, 72369553, 83597659, 99900743, 123654623, 158319244, 208927836, 282817801, 390699465, 548210077, 778180509, 1073741824],[2061566, 2671319, 3053783, 3333097, 3554874, 3741104, 3904127, 4051638, 4188857, 4319605, 4446896, 4573297, 4701170, 4832862, 4970871, 5118030, 5277717, 5454135, 5652706, 5880649, 6147853, 6468250, 6862021, 7359244, 8006058, 8875241, 10084316, 11825117, 14404229, 18263916, 23849542, 31045587, 38378532, 43728375, 46525792, 47689136, 48120658, 48234496]⟩
def band16 : RawBand := ⟨145692141410022413218995864,0,-748347377411582,0,48234496,50331648,[⟨testWidth_7,1335973137288229456003,88,396358368048,11940391956622403,-15291352235985801,9237062682236048,40319642071578671096151⟩],[48281708, 48346591, 48435774, 48558387, 48727015, 48959031, 49278453, 49718567, 50325639, 51164231, 52324879, 53935316, 56177042, 59309977, 63709233, 69919600, 78734905, 91310512, 109318836, 135164200, 172289876, 225629817, 302266983, 412376946, 570579611, 797880417, 1073741824],[1974496, 2554287, 2916286, 3179583, 3387851, 3562098, 3714083, 3851113, 3978123, 4098703, 4215659, 4331355, 4447941, 4567523, 4692319, 4824813, 4967938, 5125317, 5301593, 5502913, 5737663, 6017616, 6359791, 6789540, 7345838, 8090570, 9125106, 10619639, 12861438, 16313636, 21593165, 29039477, 37569967, 44458857, 48190826, 49687486, 50202427, 50331648]⟩
def band17 : RawBand := ⟨152553941519893958323298130,0,-745827590229121,0,50331648,52428800,[⟨testWidth_8,1293697990784388989952,84,409767869483,12113456085530690,-15596665172728272,9325925496382437,38802994519564924823428⟩],[50376788, 50438961, 50524610, 50642624, 50805284, 51029573, 51339018, 51766281, 52356837, 53174243, 54307753, 55883462, 58080786, 61157052, 65484345, 71604483, 80309810, 92758853, 110637297, 136380283, 173488631, 226994875, 304147561, 415397079, 575812173, 807121061, 1073741824],[2067491, 2671814, 3047264, 3318795, 3532200, 3709468, 3862866, 3999967, 4125831, 4244078, 4357467, 4468245, 4578367, 4689655, 4803925, 4923104, 5049353, 5185216, 5333804, 5499061, 5686133, 5901927, 6155965, 6461731, 6838866, 7316837, 7941247, 8784933, 9967703, 11690697, 14290068, 18289361, 24312514, 32463368, 41127857, 47498253, 50696140, 51932081, 52353872, 52428800]⟩
def band18 : RawBand := ⟨146697800596837072574013638,0,-791840987567723,0,52428800,54525952,[⟨testWidth_8,1293697990784388989952,84,421973122236,12113456085530690,-15596665172728272,9325925496382437,38802994519564924823428⟩],[52471883, 52530720, 52611084, 52720870, 52870887, 53075947, 53356375, 53740108, 54265635, 54986146, 55975428, 57336332, 59213054, 61809088, 65413624, 70440328, 77483776, 87400009, 101418600, 121295771, 149525573, 189641435, 246654735, 327683799, 442844841, 606515318, 839128923, 1073741824],[1988125, 2565835, 2923468, 3181322, 3383413, 3550841, 3695355, 3824195, 3942183, 4052758, 4158528, 4261604, 4363809, 4466829, 4572329, 4682061, 4797978, 4922361, 5057988, 5208364, 5378047, 5573138, 5802029, 6076586, 6414082, 6840449, 7395923, 8145154, 9195716, 10732134, 13075371, 16765801, 22573407, 31013038, 40832922, 48591481, 52525785, 53970463, 54425605, 54525952]⟩
def band19 : RawBand := ⟨166630461807064808136756450,0,-719414625316362,0,54525952,56623104,[⟨testWidth_9,1171329485072185735760,76,444293937255,12122767606563193,-15637355931989347,9341848407888391,34973410404880818964864⟩],[54539147, 54557396, 54582636, 54617546, 54665837, 54732645, 54825085, 54953023, 55130146, 55375470, 55715462, 56187040, 56841861, 57752499, 59021439, 60794344, 63279842, 66779336, 71732101, 78783213, 88884182, 103437871, 124501048, 155065859, 199464832, 263974277, 357705192, 493894385, 691774629, 979290767, 1073741824],[2258263, 2899395, 3285537, 3555089, 3758681, 3920495, 4053880, 4166928, 4264884, 4351325, 4428789, 4499140, 4563783, 4623806, 4680069, 4733266, 4783968, 4832655, 4879737, 4925572, 4970479, 5014749, 5058651, 5102443, 5146375, 5190696, 5235662, 5281537, 5328603, 5377165, 5427559, 5480162, 5535402, 5593773, 5655849, 5722310, 5793966, 5871799, 5957007, 6051074, 6155860, 6273725, 6407710, 6561791, 6741253, 6953253, 7207675, 7518475, 7905835, 8399716, 9045855, 9916095, 11126325, 12866985, 15449949, 19356452, 25183808, 33183510, 42204842, 49597709, 53814653, 55632262, 56305762, 56540044, 56619681, 56623104]⟩
def band20 : RawBand := ⟨125773165713667785983616434,0,-885462344151910,0,56623104,58720256,[⟨testWidth_10,1122685835082969492402,72,451736116789,12265152885733853,-15876056879225620,9417696711937066,33344872494724218739950⟩,⟨testWidth_19,6113316780706685918088,378,13130813049,12696894623918277,-24089763566826163,8680214109150944,178962689676424297567586⟩],[56653478, 56694309, 56749201, 56823006, 56922257, 57055756, 57235373, 57477133, 57802706, 58241451, 58833247, 59632441, 60713407, 62178446, 64169133, 66882764, 70596338, 75701559, 82755552, 92553105, 106226950, 125383506, 152285742, 190106903, 243295261, 318098075, 423299197, 571251872, 779329445, 1071965427, 1073741824],[1704544, 2240163, 2580872, 2829824, 3025888, 3188101, 3327216, 3449905, 3560602, 3662420, 3757650, 3848051, 3935030, 4019761, 4103266, 4186473, 4270263, 4355510, 4443118, 4534055, 4629396, 4730368, 4838412, 4955255, 5083010, 5224313, 5382512, 5561931, 5768261, 6009127, 6294948, 6640265, 7065827, 7601966, 8294160, 9212402, 10467107, 12235756, 14804198, 18613970, 24244252, 32081273, 41377905, 49687350, 54909053, 57335650, 58278223, 58616074, 58720256]⟩
def band21 : RawBand := ⟨126316421513562454258412595,0,-909464818951019,0,58720256,60817408,[⟨testWidth_10,1122685835082969492402,72,464266763451,12265152885733853,-15876056879225620,9417696711937066,33344872494724218739950⟩,⟨testWidth_19,6113316780706685918088,378,12007860931,12696894623918277,-24089763566826163,8680214109150944,178962689676424297567586⟩],[58752671, 58796083, 58854229, 58932118, 59036470, 59176305, 59363740, 59615071, 59952244, 60404871, 61013001, 61830967, 62932761, 64419625, 66430853, 69159305, 72873797, 77951405, 84923749, 94542205, 107867638, 126391119, 152195785, 188179832, 238373862, 308392682, 406066653, 542318664, 732385787, 997523239, 1073741824],[1711906, 2245046, 2582766, 2828875, 3022369, 3182298, 3319400, 3440327, 3549496, 3650009, 3744150, 3833678, 3920008, 4004327, 4087679, 4171022, 4255281, 4341387, 4430318, 4523142, 4621066, 4725492, 4838094, 4960915, 5096501, 5248086, 5419859, 5617349, 5847997, 6122030, 6453822, 6864065, 7383335, 8058088, 8961001, 10209078, 11995211, 14640015, 18658267, 24756656, 33431409, 43722486, 52546632, 57642223, 59780395, 60534880, 60783070, 60817408]⟩
def band22 : RawBand := ⟨165692447055594556580166450,0,-781785145977685,0,60817408,62914560,[⟨testWidth_10,1122685835082969492402,72,483483983544,12265152885733853,-15876056879225620,9417696711937066,33344872494724218739950⟩],[60822769, 60830107, 60840151, 60853899, 60872718, 60898479, 60933745, 60982027, 61048135, 61138662, 61262650, 61432510, 61665292, 61984450, 62422305, 63023503, 63849900, 64987533, 66556662, 68726378, 71736051, 75927008, 81789297, 90030101, 101671865, 118189357, 141697408, 175210512, 223015079, 291213382, 388506409, 527306564, 725321609, 1007813785, 1073741824],[2245551, 2872970, 3245896, 3502693, 3693868, 3843491, 3964815, 4065852, 4151780, 4226115, 4291341, 4349269, 4401255, 4448337, 4491324, 4530858, 4567455, 4601537, 4633451, 4663486, 4691887, 4718861, 4744586, 4769215, 4792883, 4815707, 4837792, 4859231, 4880107, 4900497, 4920470, 4940090, 4959416, 4978504, 4997407, 5016176, 5034860, 5053506, 5072161, 5090872, 5109686, 5128650, 5147814, 5167228, 5186945, 5207020, 5227512, 5248485, 5270007, 5292151, 5314998, 5338637, 5363167, 5388696, 5415347, 5443258, 5472585, 5503506, 5536224, 5570974, 5608027, 5647701, 5690368, 5736468, 5786525, 5841168, 5901159, 5967427, 6041119, 6123662, 6216857, 6323002, 6445069, 6586964, 6753903, 6952988, 7194087, 7491234, 7864909, 8345859, 8981711, 9848719, 11073076, 12869516, 15607183, 19896556, 26581491, 36171824, 47211783, 55940220, 60441949, 62140182, 62690823, 62859752, 62910666, 62914560]⟩
def band23 : RawBand := ⟨160518767250969740365415568,0,-822168021185898,0,62914560,65011712,[⟨testWidth_10,1122685835082969492402,72,495957671291,12265152885733853,-15876056879225620,9417696711937066,33344872494724218739950⟩],[62919895, 62927145, 62936998, 62950389, 62968588, 62993323, 63026943, 63072642, 63134764, 63219221, 63334061, 63490246, 63702721, 63991880, 64385596, 64922036, 65653593, 66652417, 68018261, 69889719, 72460443, 76002712, 80901741, 87705389, 97195179, 110485569, 129159625, 155453358, 192512070, 244757981, 318418180, 422270103, 568688691, 775121102, 1066165709, 1073741824],[2175434, 2781257, 3140818, 3388181, 3572222, 3716210, 3832945, 3930160, 4012847, 4084396, 4147200, 4203002, 4253108, 4298516, 4340005, 4378192, 4413574, 4446557, 4477474, 4506605, 4534184, 4560412, 4585460, 4609477, 4632592, 4654920, 4676562, 4697610, 4718145, 4738241, 4757968, 4777389, 4796563, 4815548, 4834396, 4853160, 4871891, 4890638, 4909451, 4928381, 4947478, 4966795, 4986387, 5006311, 5026627, 5047399, 5068697, 5090596, 5113178, 5136533, 5160760, 5185971, 5212290, 5239857, 5268831, 5299393, 5331751, 5366146, 5402858, 5442213, 5484597, 5530467, 5580369, 5634964, 5695053, 5761622, 5835893, 5919399, 6014088, 6122466, 6247808, 6394463, 6568310, 6777464, 7033379, 7352642, 7759963, 8293340, 9013262, 10019633, 11483489, 13705855, 17216743, 22879231, 31697508, 43453991, 54648468, 61300704, 63906807, 64719857, 64952811, 65011712]⟩
def band24 : RawBand := ⟨155331067297211320520187115,0,-862742253968838,0,65011712,67108864,[⟨testWidth_10,1122685835082969492402,72,508487826209,12265152885733853,-15876056879225620,9417696711937066,33344872494724218739950⟩],[65015585, 65020811, 65027864, 65037382, 65050227, 65067563, 65090960, 65122538, 65165161, 65222695, 65300364, 65405227, 65546830, 65738088, 65996490, 66345749, 66818063, 67457242, 68323044, 69497247, 71092205, 73263006, 76224855, 80278031, 85843646, 93514462, 104125913, 118853286, 139342713, 167888833, 207682581, 263163632, 340517510, 448367432, 598736179, 808386402, 1073741824],[2105128, 2688478, 3033569, 3270261, 3445843, 3582803, 3693502, 3785399, 3863308, 3930492, 3989255, 4041273, 4087800, 4129794, 4168001, 4203012, 4235302, 4265258, 4293198, 4319387, 4344047, 4367366, 4389506, 4410605, 4430784, 4450148, 4468789, 4486790, 4504223, 4521154, 4537642, 4553741, 4569500, 4584965, 4600178, 4615178, 4630003, 4644689, 4659269, 4673777, 4688244, 4702702, 4717182, 4731715, 4746334, 4761070, 4775956, 4791026, 4806316, 4821863, 4837707, 4853890, 4870457, 4887457, 4904942, 4922970, 4941604, 4960914, 4980977, 5001879, 5023716, 5046596, 5070642, 5095993, 5122808, 5151270, 5181590, 5214013, 5248825, 5286364, 5327029, 5371297, 5419741, 5473057, 5532095, 5597908, 5671811, 5755465, 5851000, 5961181, 6089659, 6241340, 6422944, 6643887, 6917690, 7264324, 7714225, 8315441, 9146801, 10342976, 12142963, 14981283, 19631997, 27274232, 38744137, 51909863, 61356679, 65415166, 66665264, 67002168, 67089401, 67108864]⟩
def band25 : RawBand := ⟨158535930941013706108002751,0,-889823853381658,0,67108864,68157440,[⟨testWidth_10,1122685835082969492402,72,515173848532,12265152885733853,-15876056879225620,9417696711937066,33344872494724218739950⟩],[67157570, 67222867, 67310414, 67427807, 67585248, 67796447, 68079843, 68460266, 68971200, 69657888, 70581609, 71825614, 73503418, 75770465, 78840623, 83009556, 88687762, 96446832, 107083196, 121704337, 141844052, 169617856, 207937965, 260815508, 333781870, 434469115, 573408774, 765133444, 1029696847, 1073741824],[2148562, 2763100, 3139052, 3406974, 3614459, 3784224, 3928841, 4055990, 4170722, 4276566, 4376126, 4471426, 4564124, 4655657, 4747341, 4840456, 4936316, 5036341, 5142141, 5255610, 5379060, 5515393, 5668358, 5842921, 6045833, 6286513, 6578475, 6941708, 7406782, 8022210, 8868163, 10082913, 11914893, 14822939, 19640313, 27662181, 39804988, 53587193, 63048466, 66850034, 67947579, 68157440]⟩
def band26 : RawBand := ⟨156069498545797109699851308,0,-909842513971475,0,68157440,69206016,[⟨testWidth_10,1122685835082969492402,72,521332601717,12265152885733853,-15876056879225620,9417696711937066,33344872494724218739950⟩],[68204244, 68266779, 68350339, 68462006, 68611256, 68810779, 69077579, 69434467, 69912082, 70551650, 71408762, 72558584, 74103083, 76181119, 78982616, 82768509, 87898798, 94871711, 104377651, 117372194, 135173501, 159592503, 193110600, 239127395, 302305738, 389046102, 508135823, 671639421, 896120816, 1073741824],[2115136, 2718668, 3087298, 3349614, 3552465, 3718197, 3859169, 3982924, 4094415, 4197097, 4293512, 4385631, 4475059, 4563180, 4651252, 4740488, 4832123, 4927482, 5028052, 5135574, 5252154, 5380421, 5523749, 5686579, 5874908, 6097048, 6364837, 6695647, 7115823, 7666804, 8416454, 9480879, 11067704, 13562123, 17683949, 24666943, 35888211, 50301914, 61954541, 67229721, 68800512, 69193424, 69206016]⟩
def band27 : RawBand := ⟨89416341956521315821028437,0,-1061440201803938,0,69206016,71303168,[⟨testWidth_46,6621525649835702475307,407,31967299636,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_56,801301091285926344816,50,564166587992,12607617655259446,-16251486908932855,9663814962571747,23365378322219293220594⟩],[69216259, 69229626, 69247070, 69269836, 69299548, 69338328, 69388948, 69455028, 69541302, 69653959, 69801100, 69993335, 70244576, 70573091, 71002913, 71565731, 72303454, 73271708, 74544661, 76221744, 78437117, 81373135, 85279661, 90501891, 97520377, 107008051, 119909921, 137551353, 161781067, 195158270, 241204869, 304761472, 392494624, 513601823, 680778720, 911550425, 1073741824],[1211817, 1616868, 1883370, 2082447, 2241335, 2373598, 2487009, 2586448, 2675177, 2755487, 2829048, 2897114, 2960653, 3020427, 3077049, 3131019, 3182753, 3232601, 3280862, 3327794, 3373623, 3418551, 3462757, 3506406, 3549649, 3592626, 3635471, 3678310, 3721265, 3764457, 3808004, 3852024, 3896637, 3941966, 3988136, 4035277, 4083526, 4133026, 4183930, 4236399, 4290608, 4346743, 4405008, 4465622, 4528824, 4594877, 4664068, 4736713, 4813161, 4893799, 4979056, 5069408, 5165387, 5267587, 5376674, 5493397, 5618600, 5753236, 5898387, 6055284, 6225332, 6410146, 6611586, 6831813, 7073351, 7339173, 7632813, 7958516, 8321445, 8727961, 9186022, 9705747, 10300233, 10986743, 11788477, 12737218, 13877325, 15271736, 17010787, 19224344, 22095686, 25868393, 30819023, 37137884, 44663149, 52591200, 59624983, 64772242, 67944267, 69671489, 70544073, 70967476, 71168808, 71263611, 71303168]⟩
def band28 : RawBand := ⟨90698845461165331199883811,0,-1087296607879312,0,71303168,73400320,[⟨testWidth_46,6621525649835702475307,407,31967774171,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_56,801301091285926344816,50,573910763373,12607617655259446,-16251486908932855,9663814962571747,23365378322219293220594⟩],[71328672, 71361849, 71405010, 71461164, 71534230, 71629314, 71753073, 71914189, 72124000, 72397325, 72753561, 73218148, 73824524, 74616771, 75653212, 77011353, 78794738, 81142556, 84243215, 88353673, 93827018, 101151705, 111006755, 124337827, 142459241, 167187473, 201015438, 247347687, 310830994, 397820287, 517019771, 680356178, 904172432, 1073741824],[1229198, 1646642, 1925655, 2137660, 2309993, 2456272, 2584320, 2699061, 2803810, 2900914, 2992104, 3078703, 3161755, 3242107, 3320465, 3397434, 3473545, 3549277, 3625071, 3701346, 3778505, 3856949, 3937081, 4019314, 4104080, 4191836, 4283071, 4378314, 4478143, 4583195, 4694176, 4811873, 4937169, 5071060, 5214673, 5369290, 5536377, 5717617, 5914950, 6130627, 6367274, 6627977, 6916392, 7236894, 7594776, 7996529, 8450238, 8966146, 9557485, 10241707, 11042339, 11991820, 13135874, 14540284, 16301221, 18560271, 21523439, 25475428, 30756981, 37627490, 45922670, 54655211, 62222474, 67506431, 70568979, 72132068, 72874260, 73214073, 73367007, 73400320]⟩
def band29 : RawBand := ⟨92203255348973599457017188,0,-1110038551864485,0,73400320,75497472,[⟨testWidth_46,6621525649835702475307,407,31756676524,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_56,801301091285926344816,50,584090321498,12607617655259446,-16251486908932855,9663814962571747,23365378322219293220594⟩],[73442622, 73497505, 73568717, 73661127, 73781063, 73936757, 74138921, 74401514, 74742746, 75186412, 75763673, 76515440, 77495598, 78775404, 80449536, 82644490, 85530348, 89337367, 94379455, 101087326, 110054903, 122103145, 138365702, 160401037, 190337839, 231067915, 286512795, 361997978, 464768366, 604686665, 795180549, 1054531330, 1073741824],[1249587, 1679524, 1970530, 2194666, 2379522, 2538873, 2680661, 2809921, 2930079, 3043596, 3152329, 3257740, 3361027, 3463210, 3565191, 3667797, 3771812, 3878004, 3987145, 4100033, 4217511, 4340484, 4469940, 4606974, 4752808, 4908822, 5076588, 5257906, 5454855, 5669849, 5905713, 6165775, 6453989, 6775098, 7134852, 7540319, 8000318, 8526054, 9132060, 9837616, 10668932, 11662559, 12870772, 14370125, 16274853, 18756880, 22071489, 26575179, 32683995, 40650033, 50051654, 59375438, 66713444, 71284062, 73661900, 74771146, 75260590, 75471074, 75497472]⟩
def band30 : RawBand := ⟨93717234132896689473028233,0,-1130856376540638,0,75497472,77594624,[⟨testWidth_46,6621525649835702475307,407,31406249717,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_56,801301091285926344816,50,594655723072,12607617655259446,-16251486908932855,9663814962571747,23365378322219293220594⟩],[75556378, 75632623, 75731322, 75859107, 76024583, 76238922, 76516645, 76876648, 77343562, 77949559, 78736766, 79760519, 81093784, 82833211, 85107501, 88089060, 92010324, 97186682, 104048567, 113185949, 125408930, 141828344, 163960592, 193863260, 234314888, 289062471, 363166198, 463470678, 599239742, 783012579, 1031761849, 1073741824],[1270105, 1711470, 2013065, 2247744, 2443432, 2614107, 2767870, 2909902, 3043772, 3172097, 3296902, 3419837, 3542316, 3665607, 3790897, 3919345, 4052122, 4190450, 4335637, 4489113, 4652469, 4827503, 5016269, 5221142, 5444890, 5690772, 5962657, 6265184, 6603970, 6985906, 7419561, 7915775, 8488532, 9156286, 9944010, 10886439, 12033275, 13457644, 15269823, 17638921, 20824023, 25206560, 31278358, 39449417, 49481339, 59812045, 68106677, 73228868, 75805314, 76951825, 77432182, 77594624]⟩
def band31 : RawBand := ⟨95141747321402477177987391,0,-1150505266720592,0,77594624,79691776,[⟨testWidth_46,6621525649835702475307,407,30964970879,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_56,801301091285926344816,50,605540924682,12607617655259446,-16251486908932855,9663814962571747,23365378322219293220594⟩],[77669017, 77765098, 77889206, 78049546, 78256743, 78524571, 78870905, 79318975, 79899030, 80650544, 81625180, 82890781, 84536810, 86681805, 89483684, 93154066, 97978241, 104342948, 112774715, 123991973, 138974377, 159053004, 186026557, 222313510, 271158559, 336918448, 425452838, 544649355, 705127221, 921183412, 1073741824],[1289411, 1740682, 2051151, 2294525, 2499092, 2679051, 2842677, 2995308, 3140671, 3281553, 3420169, 3558388, 3697873, 3840187, 3986866, 4139483, 4299704, 4469348, 4650443, 4845294, 5056562, 5287360, 5541373, 5823009, 6137605, 6491695, 6893390, 7352914, 7883392, 8502036, 9231981, 10105195, 11167202, 12484879, 14159453, 16347986, 19297081, 23387274, 29157571, 37186698, 47563675, 58944400, 68599110, 74707720, 77742477, 79044061, 79564016, 79691776]⟩
def band32 : RawBand := ⟨96323722755031608286914153,0,-1169011216636594,0,79691776,81788928,[⟨testWidth_46,6621525649835702475307,407,30403899880,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_56,801301091285926344816,50,617049794363,12607617655259446,-16251486908932855,9663814962571747,23365378322219293220594⟩],[79776953, 79886745, 80028287, 80210795, 80446185, 80749874, 81141838, 81647997, 82302048, 83147903, 84242952, 85662460, 87505545, 89903356, 93030341, 97119834, 102485636, 109551756, 118892975, 131289207, 147796806, 169840474, 199331712, 238825353, 291733159, 362617263, 457586345, 584824048, 755294613, 983687714, 1073741824],[1305429, 1763477, 2079421, 2327829, 2537340, 2722359, 2891306, 3049644, 3201223, 3348955, 3495197, 3641979, 3791156, 3944518, 4103876, 4271137, 4448381, 4637936, 4842465, 5065072, 5309428, 5579937, 5881947, 6222038, 6608420, 7051493, 7564669, 8165610, 8878147, 9735349, 10784559, 12095850, 13776439, 15995213, 19022767, 23287507, 29414757, 38095881, 49429512, 61726580, 71726966, 77631437, 80346337, 81430272, 81788928]⟩
def band33 : RawBand := ⟨89884080861895545671619832,0,-1184978104807080,0,81788928,83886080,[⟨testWidth_46,6621525649835702475307,407,34977019803,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_58,734745881145620146803,46,642332109263,12566014397440409,-16203228766623370,9699265188760035,21387333868805481623855⟩],[81884038, 82006021, 82162497, 82363263, 82620927, 82951734, 83376640, 83922726, 84625065, 85529199, 86694453, 88198404, 90142958, 92662680, 95936286, 100202590, 105782650, 113110419, 122774735, 135575860, 152599866, 175314437, 205691517, 246367855, 300863286, 373882100, 471722214, 602821257, 778484985, 1013862336, 1073741824],[1218156, 1651338, 1954589, 2196766, 2404315, 2590583, 2763432, 2928027, 3088071, 3246432, 3405488, 3567339, 3733948, 3907234, 4089151, 4281747, 4487218, 4707961, 4946623, 5206157, 5489882, 5801560, 6145489, 6526635, 6950824, 7425022, 7957759, 8559780, 9245040, 10032232, 10947167, 12026506, 13323697, 14918521, 16932410, 19552303, 23064077, 27884892, 34541569, 43445927, 54274948, 65295051, 74047647, 79419783, 82121112, 83327663, 83836038, 83886080]⟩
def band34 : RawBand := ⟨88323131553806450961726571,0,-1186383612285561,0,83886080,88080384,[⟨testWidth_46,6621525649835702475307,407,32632339656,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_58,734745881145620146803,46,664673786027,12566014397440409,-16203228766623370,9699265188760035,21387333868805481623855⟩],[83911245, 83943589, 83985162, 84038601, 84107297, 84195615, 84309173, 84455206, 84643038, 84884694, 85195696, 85596108, 86111902, 86776765, 87634493, 88742196, 90174606, 92029928, 94437843, 97570534, 101657955, 107009023, 114040960, 123319544, 135613474, 151966199, 173788804, 202979093, 242077005, 294474957, 364708038, 458849049, 585036620, 754179731, 980900886, 1073741824],[1197001, 1599453, 1866434, 2067870, 2230495, 2367608, 2486834, 2592962, 2689206, 2777833, 2860508, 2938495, 3012784, 3084171, 3153312, 3220760, 3286995, 3352441, 3417482, 3482473, 3547751, 3613641, 3680465, 3748547, 3818219, 3889825, 3963728, 4040317, 4120011, 4203267, 4290588, 4382530, 4479712, 4582830, 4692668, 4810112, 4936172, 5072001, 5218923, 5378465, 5552394, 5742767, 5951993, 6182910, 6438884, 6723947, 7042975, 7401941, 7808271, 8271356, 8803314, 9420138, 10143472, 11003414, 12043040, 13325861, 14948294, 17060596, 19901073, 23846433, 29461929, 37457614, 48277849, 61051984, 72911893, 81020641, 85215779, 87024289, 87735940, 88005359, 88080384]⟩
def band35 : RawBand := ⟨79002256496614137556079523,0,-1212441819690580,0,88080384,92274688,[⟨testWidth_46,6621525649835702475307,407,39327648171,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_62,641608525576540903472,40,712339951120,12619575514020852,-16277628474859524,9808350983931494,18592428246677184489792⟩],[88116823, 88163292, 88222556, 88298145, 88394565, 88517574, 88674532, 88874851, 89130582, 89457167, 89874425, 90407830, 91090198, 91963913, 93083888, 94521541, 96370182, 98752368, 101830037, 105818573, 111006410, 117782370, 126673606, 138397600, 153932028, 174606229, 202218281, 239184415, 288735498, 355186627, 444310869, 563845583, 724167322, 939193227, 1073741824],[1070680, 1433992, 1678508, 1866128, 2020429, 2153125, 2270941, 2378120, 2477531, 2571224, 2660731, 2747243, 2831724, 2914979, 2997703, 3080515, 3163985, 3248649, 3335025, 3423626, 3514968, 3609576, 3707995, 3810792, 3918564, 4031938, 4151579, 4278189, 4412506, 4555307, 4707402, 4869631, 5042858, 5227961, 5425825, 5637331, 5863347, 6104722, 6362284, 6636850, 6929239, 7240304, 7570982, 7922357, 8295751, 8692835, 9115777, 9567419, 10051515, 10573028, 11138537, 11756793, 12439499, 13202441, 14067151, 15063410, 16233063, 17635901, 19358747, 21529267, 24335831, 28051970, 33052614, 39777072, 48534530, 59044423, 69950577, 79200937, 85506379, 89082513, 90876918, 91718001, 92099140, 92269157, 92274688]⟩
def band36 : RawBand := ⟨76496299536586311329765238,0,-1265963861620901,0,92274688,96468992,[⟨testWidth_46,6621525649835702475307,407,42072717230,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_64,610238094485056987069,38,757090741390,12634434061432612,-16362841564020953,9670064566196368,17474754319270742658435⟩],[92341837, 92427210, 92535765, 92673816, 92849411, 93072812, 93357119, 93719071, 94180091, 94767642, 95517011, 96473658, 97696342, 99261309, 101267958, 103846568, 107168920, 111463008, 117033470, 124289973, 133786397, 146274218, 162773729, 184666653, 213814061, 252706565, 304662005, 374096517, 466898708, 590933926, 756713849, 978287877, 1073741824],[1036718, 1395189, 1641854, 1835965, 2000116, 2145607, 2279017, 2404599, 2525339, 2643488, 2760851, 2878963, 2999201, 3122853, 3251174, 3385421, 3526879, 3676882, 3836821, 4008149, 4192374, 4391040, 4605702, 4837883, 5089021, 5360411, 5653142, 5968045, 6305655, 6666213, 7049703, 7455945, 7884730, 8335997, 8810042, 9307743, 9830803, 10382009, 10965534, 11587306, 12255499, 12981220, 13779508, 14670809, 15683196, 16855754, 18243778, 19926774, 22020651, 24695539, 28199079, 32877554, 39164182, 47453766, 57740731, 69075567, 79512954, 87276376, 92012656, 94512989, 95723656, 96284080, 96468992]⟩
def band37 : RawBand := ⟨78944129736520831022659288,0,-1303210903243809,0,96468992,100663296,[⟨testWidth_46,6621525649835702475307,407,41900424898,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_64,610238094485056987069,38,777478319983,12634434061432612,-16362841564020953,9670064566196368,17474754319270742658435⟩],[96580160, 96721050, 96899639, 97126063, 97413211, 97777493, 98239826, 98826915, 99572925, 100521669, 101729497, 103269141, 105234865, 107749422, 110973526, 115118813, 120465644, 127387555, 136384640, 148128595, 163522374, 183777388, 210511432, 245872598, 292700160, 354741687, 436950076, 545882434, 690226205, 881492831, 1073741824],[1069892, 1449713, 1717571, 1933876, 2121823, 2293189, 2455013, 2612038, 2767791, 2925130, 3086550, 3254367, 3430834, 3618220, 3818852, 4035140, 4269573, 4524693, 4803041, 5107083, 5439113, 5801160, 6194908, 6621671, 7082441, 7578046, 8109416, 8677966, 9286077, 9937667, 10638876, 11398904, 12231132, 13154706, 14196908, 15396820, 16811110, 18523283, 20658454, 23406390, 27054763, 32026883, 38888085, 48205294, 60045194, 73135623, 84802735, 92872751, 97334548, 99457056, 100388125, 100663296]⟩
def band38 : RawBand := ⟨71055091386238615547371138,0,-1283117771570450,0,100663296,109051904,[⟨testWidth_46,6621525649835702475307,407,43026487651,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_66,548416936106247449029,34,846631566356,12690622952085216,-16370247920760426,9771630162660915,15650357406772359804981⟩],[100675510, 100691008, 100710674, 100735629, 100767297, 100807484, 100858486, 100923217, 101005379, 101109677, 101242092, 101410233, 101623782, 101895076, 102239844, 102678170, 103235741, 103945473, 104849649, 106002752, 107475237, 109358607, 111772306, 114873157, 118868386, 124033713, 130738537, 139480941, 150935934, 166020889, 185982244, 212507343, 247866175, 295092851, 358227873, 442653464, 555554598, 706536169, 908442343, 1073741824],[962976, 1277429, 1482454, 1634840, 1756147, 1857032, 1943566, 2019538, 2087472, 2149133, 2205803, 2258444, 2307798, 2354449, 2398866, 2441435, 2482476, 2522261, 2561023, 2598965, 2636268, 2673094, 2709590, 2745893, 2782129, 2818420, 2854883, 2891631, 2928776, 2966429, 3004702, 3043709, 3083567, 3124397, 3166324, 3209479, 3254000, 3300032, 3347728, 3397251, 3448774, 3502481, 3558567, 3617240, 3678720, 3743242, 3811053, 3882413, 3957594, 4036882, 4120570, 4208960, 4302358, 4401070, 4505397, 4615628, 4732034, 4854858, 4984309, 5120548, 5263683, 5413757, 5570740, 5734525, 5904922, 6081660, 6264388, 6452685, 6646068, 6844008, 7045946, 7251309, 7459531, 7670069, 7882419, 8096131, 8310818, 8526166, 8741940, 8957984, 9174225, 9390672, 9607415, 9824624, 10042547, 10261510, 10481918, 10704257, 10929098, 11157101, 11389028, 11625753, 11868279, 12117759, 12375526, 12643126, 12922369, 13215384, 13524703, 13853360, 14205029, 14584206, 14996456, 15448752, 15949943, 16511419, 17148062, 17879624, 18732775, 19744172, 20965132, 22468808, 24361213, 26797838, 30007257, 34319478, 40182634, 48112405, 58449102, 70804435, 83516189, 94174984, 101356921, 105392605, 107404753, 108343960, 108768326, 108957197, 109040688, 109051904]⟩
def band39 : RawBand := ⟨73642128116584263723890087,0,-1364540563553936,0,109051904,117440512,[⟨testWidth_46,6621525649835702475307,407,43533880056,12770180579557254,-26530869514829882,8621497223999383,192678861875546011164743⟩,⟨testWidth_66,548416936106247449029,34,886992417688,12690622952085216,-16370247920760426,9771630162660915,15650357406772359804981⟩],[109120865, 109207751, 109317232, 109455198, 109629086, 109848288, 110124674, 110473259, 110913058, 111468182, 112169255, 113055251, 114175892, 115594796, 117393645, 119677736, 122583435, 126288245, 131024482, 137097881, 144912888, 155006805, 168095315, 185132061, 207384917, 236531930, 274782045, 325031138, 391071216, 477874165, 591969506, 741938576, 939060754, 1073741824],[998036, 1339279, 1572147, 1753982, 1906604, 2040891, 2163149, 2277427, 2386544, 2492600, 2597260, 2701918, 2807807, 2916068, 3027800, 3144098, 3266079, 3394906, 3531803, 3678062, 3835050, 4004201, 4187002, 4384965, 4599587, 4832293, 5084371, 5356894, 5650647, 5966065, 6303199, 6661722, 7040988, 7440141, 7858276, 8294625, 8748765, 9220820, 9711664, 10223115, 10758144, 11321127, 11918172, 12557583, 13250545, 14012142, 14862910, 15831234, 16957114, 18298189, 19939527, 22009726, 24707317, 28342605, 33396724, 40575863, 50750690, 64475330, 80775802, 96261493, 107277076, 113241861, 115921272, 117012552, 117438210, 117440512]⟩
def band40 : RawBand := ⟨90486811082935187413982055,0,-1333099087502966,0,117440512,125829120,[⟨testWidth_68,483077987101834711101,30,953609508941,12669454583183003,-16296496346283917,9797735144579338,13703261345386547998307⟩,⟨testWidth_69,5009490022830641928384,304,61464146093,12942974055401173,-30888871943306808,8552958162404610,142699244930619940075290⟩],[117584973, 117768375, 118001257, 118297036, 118672809, 119150387, 119757631, 120530197, 121513810, 122767267, 124366410, 126409442, 129024087, 132377320, 136688682, 142248608, 149443736, 158791794, 170989367, 186976359, 208021175, 235830511, 272688293, 321632411, 386687720, 473185128, 588198939, 741131205, 944483138, 1073741824],[1226324, 1639877, 1921787, 2142968, 2330379, 2497539, 2652416, 2800300, 2945081, 3089901, 3237531, 3390612, 3551837, 3724098, 3910626, 4115129, 4341937, 4596150, 4883787, 5211906, 5588673, 6023320, 6525927, 7106974, 7776644, 8543991, 9416247, 10398702, 11495613, 12712379, 14058881, 15553728, 17229356, 19138536, 21363668, 24031116, 27333715, 31564479, 37159799, 44729026, 54982893, 68353750, 84126427, 99720769, 111898861, 119387275, 123221469, 124980596, 125744340, 125829120]⟩
def band41 : RawBand := ⟨71388468065520928196486227,0,-1487628454837098,0,125829120,134217728,[⟨testWidth_52,6458918262974750159180,398,51192615306,12738979077563052,-26512179102687940,8611753677621271,187846498142041461985386⟩,⟨testWidth_68,483077987101834711101,30,1007631817027,12669454583183003,-16296496346283917,9797735144579338,13703261345386547998307⟩],[126068619, 126366283, 126736330, 127196499, 127768951, 128481408, 129368609, 130474170, 131852988, 133574350, 135725992, 138419429, 141796986, 146041137, 151386930, 158138546, 166691300, 177560663, 191420076, 209149383, 231895683, 261148639, 298833696, 347430109, 410125531, 491021817, 595405485, 730096145, 903893208, 1073741824],[967494, 1318955, 1576001, 1793209, 1992185, 2184724, 2378837, 2581003, 2797224, 3033607, 3296705, 3593679, 3932256, 4320402, 4765617, 5273814, 5847912, 6486560, 7183618, 7928961, 8710595, 9517385, 10341409, 11179320, 12032751, 12908207, 13816957, 14775326, 15805684, 16938441, 18215527, 19696181, 21466500, 23655271, 26460288, 30191330, 35335640, 42636881, 53109009, 67703789, 86124137, 105190594, 119994227, 128492701, 132383871, 133955974, 134217728]⟩
def band42 : RawBand := ⟨85470424677909674760276638,0,-1389334250033867,0,134217728,150994944,[⟨testWidth_69,5009490022830641928384,304,63921554334,12942974055401173,-30888871943306808,8552958162404610,142699244930619940075290⟩,⟨testWidth_70,413928566089119202832,26,1139825161033,12526360400218133,-16102439855775887,9735448669176602,11648917529793214118446⟩],[134302554, 134409700, 134545052, 134716056, 134932135, 135205223, 135550443, 135986978, 136539190, 137238063, 138123071, 139244616, 140667222, 142473758, 144771055, 147697450, 151432993, 156213357, 162348914, 170250964, 180467778, 193733805, 211035958, 233701110, 263508723, 302832822, 354820913, 423626872, 514727549, 635357199, 795088508, 1006596182, 1073741824],[1158340, 1536567, 1786678, 1976630, 2132069, 2265654, 2384629, 2493579, 2595637, 2693089, 2787703, 2880930, 2974026, 3068138, 3164369, 3263826, 3367667, 3477140, 3593628, 3718693, 3854126, 4002001, 4164740, 4345175, 4546618, 4772925, 5028542, 5318518, 5648455, 6024357, 6452352, 6938250, 7486957, 8101829, 8784115, 9532733, 10344564, 11215343, 12141027, 13119354, 14151344, 15242606, 16404557, 17655827, 19024272, 20550176, 22291482, 24332374, 26797355, 29874290, 33851419, 39173257, 46510504, 56793323, 71019533, 89433086, 109994857, 128134378, 140225129, 146536915, 149351198, 150509250, 150969252, 150994944]⟩
def band43 : RawBand := ⟨88793446860379197676334114,0,-1516588230583504,0,150994944,167772160,[⟨testWidth_69,5009490022830641928384,304,64786006342,12942974055401173,-30888871943306808,8552958162404610,142699244930619940075290⟩,⟨testWidth_70,413928566089119202832,26,1227617606014,12526360400218133,-16102439855775887,9735448669176602,11648917529793214118446⟩],[151270785, 151615755, 152047275, 152587209, 153263027, 154109287, 155169531, 156498727, 158166422, 160260844, 162894272, 166210098, 170392180, 175677269, 182371583, 190872885, 201699799, 215530380, 233252172, 256026013, 285365925, 323238206, 372185592, 435487561, 517373169, 623303718, 760340600, 937618180, 1073741824],[1203375, 1618088, 1907851, 2141709, 2346208, 2535035, 2716691, 2897317, 3081988, 3275424, 3482456, 3708392, 3959345, 4242565, 4566758, 4942380, 5381830, 5899408, 6510877, 7232445, 8079177, 9063221, 10192816, 11473381, 12911583, 14522281, 16337586, 18418122, 20868839, 23865047, 27698962, 32863785, 40197249, 51079028, 67484557, 91036451, 119633316, 144822698, 159510693, 165562175, 167621366, 167772160]⟩
def band44 : RawBand := ⟨83511052614955562461412049,0,-1498362906406583,0,167772160,201326592,[⟨testWidth_69,5009490022830641928384,304,63783844874,12942974055401173,-30888871943306808,8552958162404610,142699244930619940075290⟩,⟨testWidth_72,351930057344467408665,22,1462118929453,12586861616296903,-16118454392056181,9807793628545268,9793723687683532271863⟩],[167800534, 167836198, 167881027, 167937377, 168008212, 168097259, 168209208, 168349959, 168526938, 168749497, 169029415, 169381539, 169824598, 170382234, 171084330, 171968703, 173083295, 174489005, 176263379, 178505453, 181342144, 184936750, 189500334, 195307058, 202714934, 212193931, 224363977, 240045914, 260328897, 286657771, 320943846, 365703132, 424229859, 500821777, 601083820, 732338616, 904167412, 1073741824],[1131785, 1489462, 1718125, 1885402, 2016789, 2124801, 2216520, 2296340, 2367169, 2431032, 2489391, 2543340, 2593718, 2641185, 2686271, 2729410, 2770965, 2811243, 2850511, 2889004, 2926931, 2964486, 3001846, 3039181, 3076654, 3114424, 3152651, 3191497, 3231128, 3271717, 3313447, 3356514, 3401128, 3447519, 3495938, 3546664, 3600005, 3656307, 3715957, 3779393, 3847109, 3919667, 3997707, 4081958, 4173254, 4272547, 4380924, 4499628, 4630071, 4773854, 4932779, 5108856, 5304301, 5521512, 5763028, 6031451, 6329334, 6659024, 7022472, 7421020, 7855193, 8324545, 8827600, 9361930, 9924376, 10511403, 11119525, 11745740, 12387917, 13045091, 13717680, 14407641, 15118613, 15856103, 16627774, 17443909, 18318142, 19268609, 20319731, 21505017, 22871536, 24487212, 26453057, 28924231, 32147253, 36526820, 42744973, 51959374, 66051742, 87560837, 117916219, 152534998, 179820293, 193831688, 199060284, 200730308, 201234404, 201326592]⟩
def band45 : RawBand := ⟨106582141499535532137521362,0,-1594479565828602,0,201326592,234881024,[⟨testWidth_74,272204607384379399546,17,1702832800646,12599229496621496,-15995696050585040,9875226160705895,7436900269481648774842⟩,⟨testWidth_75,3286417111171265891458,197,124428815283,13111804564309595,-31527986732377422,8616936356788461,92027099001568549456962⟩],[201925292, 202671463, 203601805, 204762350, 206210946, 208020445, 210282841, 213114660, 216664040, 221120092, 226725370, 233792570, 242726996, 254056823, 268473784, 286887459, 310496757, 340882187, 380122167, 430936704, 496864658, 582489303, 693739166, 838295934, 1026132847, 1073741824],[1444457, 1928701, 2265961, 2540252, 2784134, 3015020, 3244637, 3482669, 3738670, 4023465, 4350567, 4737941, 5210423, 5803106, 6565838, 7568307, 8903171, 10680628, 13003814, 15922332, 19395714, 23325398, 27652960, 32442514, 37912833, 44463692, 52741437, 63757166, 79015012, 100422492, 129296644, 163631491, 195881860, 217993601, 229252528, 233956269, 234881024]⟩
def band46 : RawBand := ⟨112661890696900774223568907,0,-1764626175223788,0,234881024,268435456,[⟨testWidth_74,272204607384379399546,17,1883530685186,12599229496621496,-15995696050585040,9875226160705895,7436900269481648774842⟩,⟨testWidth_75,3286417111171265891458,197,126327891594,13111804564309595,-31527986732377422,8616936356788461,92027099001568549456962⟩],[236301573, 238054642, 240219404, 242894532, 246203301, 250300146, 255379135, 261684960, 269527227, 279299057, 291501260, 306773575, 325934687, 350032797, 380408504, 418771827, 467295930, 528732446, 606557537, 705162099, 830099847, 988404018, 1073741824],[1526853, 2077142, 2490066, 2855160, 3211387, 3585070, 4000985, 4488435, 5086965, 5853604, 6872512, 8265887, 10199127, 12862264, 16408848, 20888651, 26299381, 32797542, 40927203, 51843813, 67677734, 91992491, 129236984, 179425378, 228162517, 256810695, 267326072, 268435456]⟩
def band47 : RawBand := ⟨69831056092948223261675052,0,-1792704912622550,7360591759117,268435456,402653184,[⟨testWidth_76,161706047810028239978,10,2800594157440,12724561389690580,-15525246380000698,9972782665008543,4190137123750546821844⟩,⟨testWidth_77,1307926922974422333392,76,135896891285,13536493647309713,-23884767010053397,8603382245374557,35893345495142380749006⟩,⟨testWidth_78,5489916981120438066747,325,62769334515,13265979016392576,-50240148435986587,8438912478118072,152477279937793200460891⟩],[268474420, 268522692, 268582499, 268656598, 268748409, 268862170, 269003138, 269177832, 269394340, 269662700, 269995376, 270407852, 270919377, 271553899, 272341244, 273318604, 274532426, 276040821, 277916654, 280251537, 283161021, 286791406, 291328756, 297010936, 304143845, 313123489, 324466242, 338850550, 357174554, 380635494, 410838136, 449940188, 500841992, 567425640, 654848657, 769910572, 921548182, 1073741824],[946387, 1237794, 1421587, 1554757, 1658630, 1743605, 1815530, 1878012, 1933431, 1983436, 2029218, 2071665, 2111462, 2149149, 2185162, 2219864, 2253563, 2286526, 2318991, 2351175, 2383281, 2415503, 2448033, 2481063, 2514792, 2549426, 2585189, 2622322, 2661092, 2701799, 2744781, 2790426, 2839183, 2891575, 2948217, 3009839, 3077311, 3151679, 3234209, 3326440, 3430254, 3547965, 3682424, 3837153, 4016499, 4225805, 4471584, 4761645, 5105104, 5512154, 5993408, 6558641, 7214839, 7963780, 8799857, 9709221, 10671120, 11661291, 12656123, 13635972, 14586743, 15499853, 16371252, 17200164, 17987942, 18737188, 19451144, 20133301, 20787162, 21416112, 22023353, 22611883, 23184493, 23743784, 24292186, 24831985, 25365347, 25894346, 26420989, 26947242, 27475054, 28006384, 28543227, 29087641, 29641777, 30207910, 30788475, 31386110, 32003699, 32644431, 33311861, 34009991, 34743367, 35517191, 36337473, 37211209, 38146616, 39153427, 40243280, 41430223, 42731390, 44167912, 45766163, 47559501, 49590727, 51915644, 54608299, 57768878, 61535862, 66105183, 71761028, 78926213, 88244938, 100715782, 117886949, 142062667, 176206049, 222539491, 278429093, 332272760, 370218908, 389851364, 398061979, 401147041, 402256245, 402648544, 402653184]⟩
def band48 : RawBand := ⟨167552586391542327388798807,0,-2087689326612336,312829603600270,402653184,1073741824,[⟨testWidth_76,161706047810028239978,10,1558447303841,12724561389690580,-15525246380000698,9972782665008543,4190137123750546821844⟩,⟨testWidth_77,1307926922974422333392,76,522022715104,13536493647309713,-23884767010053397,8603382245374557,35893345495142380749006⟩],[405936268, 409852052, 414527391, 420116557, 426807945, 434832721, 444476080, 456092047, 470123175, 487127065, 507812577, 533090031, 564142050, 602525663, 650323157, 710371638, 786624504, 884742849, 1013104404, 1073741824],[2270760, 3019228, 3553376, 4008495, 4441031, 4887745, 5383256, 5970801, 6715267, 7726255, 9205902, 11555804, 15621262, 23192317, 37480732, 60918728, 89349404, 117897944, 146839937, 177489073, 210665722, 246536500, 284658946, 324212734, 364397687, 404816868, 445683594, 487878585, 533017506, 583715971, 644299072, 722502574, 833732283, 1013082517, 1073741824]⟩
def rows := [band0, band1, band2, band3, band4, band5, band6, band7, band8, band9, band10, band11, band12, band13, band14, band15, band16, band17, band18, band19, band20, band21, band22, band23, band24, band25, band26, band27, band28, band29, band30, band31, band32, band33, band34, band35, band36, band37, band38, band39, band40, band41, band42, band43, band44, band45, band46, band47, band48]
theorem covered : bandsOK rows = true := by decide +kernel
theorem checked : rows.all (fun b => b.check layer widthCap) = true := by
  decide +kernel
def certifiedCover := layerCover layer widthCap rows covered checked
end W8388608
end
end Lvm6.Balanced.Adaptive.DensePrefix.Guess
end
