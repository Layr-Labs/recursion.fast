import PackedBEEPIncidence
import PackedBundle0333
import PackedBundle0331

section ScopePackedBEEPTriples


-- Adapted from the #901 BEEP proofs (3d5149f), using the packed verifier sample.
namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m d : Nat}

/-- Each slot is sampled independently. Repeated probe values are allowed. -/
def probeZeros (k : Nat) (P : Tup E2 m) : Finset (Fin k → Probe m) :=
  Fintype.piFinset fun _ => tensorZeros P

theorem mem_probeZeros {k : Nat} {P : Tup E2 m} {z : Fin k → Probe m} :
    z ∈ probeZeros k P ↔ ∀ i, probeValue P (z i) = 0 := by
  simp only [probeZeros,Fintype.mem_piFinset,tensorZeros,mem_filter,mem_univ,true_and]

theorem probe_power (k : Nat) (P : Tup E2 m) (deg : DegLE (d+1) P) (nz : P ≠ 0) :
    (probeZeros k P).card ≤ ((d+1+m) * Fintype.card E2 ^ m)^k := by
  rw [probeZeros,Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left (tensor_bound P deg nz) k

/-- Cross-multiplied probability bound, including the empty sequence. -/
theorem probe_power_rate (k : Nat) (P : Tup E2 m) (deg : DegLE (d+1) P) (nz : P ≠ 0) :
    (probeZeros k P).card * Fintype.card E2 ^ k ≤
      (d+1+m)^k * Fintype.card (Fin k → Probe m) := by
  refine (Nat.mul_le_mul_right _ (probe_power k P deg nz)).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_fin,probe_card,pow_succ,
    ← mul_pow,← mul_pow,mul_assoc]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat}

def scalar (a : E2 × E2) (z : E2) : E2 := a.1 + a.2 * z

def reconSites (dom : Fin n ↪ E2) (a b : E2 × E2) : Finset (Fin n) :=
  univ.filter fun i => scalar a (dom i) ≠ scalar b (dom i)

/-- Distinct affine challenges have at most one singular column. -/
theorem recon_large (dom : Fin n ↪ E2) (a b : E2 × E2) (ne : a ≠ b) :
    n - 1 ≤ (reconSites dom a b).card := by
  have small : (univ \ reconSites dom a b).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    have same (k : Fin n) (hk : k ∈ univ \ reconSites dom a b) :
        a.1 + a.2 * dom k = b.1 + b.2 * dom k := by
      by_contra he
      exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
    have si := same i hi
    have sj := same j hj
    by_contra h
    have zero : (a.2 - b.2) * (dom i - dom j) = 0 := by linear_combination si - sj
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right
      (sub_ne_zero.mpr (fun z => h (dom.injective z))))
    rw [eq] at si
    exact ne (Prod.ext (add_right_cancel si) eq)
  have total := card_sdiff_add_card_eq_card (subset_univ (reconSites dom a b))
  rw [card_univ,Fintype.card_fin] at total
  omega

def reconSlope (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) : Wd E2 n m :=
  fun j i => ((P j).eval (dom i) - (Q j).eval (dom i)) / (scalar a (dom i) - scalar b (dom i))

/-- The two folded values determine both halves on reconSites. The value
of the word on a singular column is immaterial. -/
def reconWord (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) : Wd E2 n (m+1) :=
  fun v i =>
    let f := reconSlope dom a b P Q (Fin.tail v) i
    if v 0 then (P (Fin.tail v)).eval (dom i) - scalar a (dom i) * f else f

theorem recon_left (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) :
    reconSites dom a b ⊆ agree dom P (foldQ dom a.1 a.2 (reconWord dom a b P Q)) := by
  intro i _
  apply (mem_agree _ _ _ _).mpr
  intro j
  simp [foldQ,reconWord,scalar]

theorem recon_right (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) :
    reconSites dom a b ⊆ agree dom Q (foldQ dom b.1 b.2 (reconWord dom a b P Q)) := by
  intro i hi
  apply (mem_agree _ _ _ _).mpr
  intro j
  have ne : scalar a (dom i) - scalar b (dom i) ≠ 0 :=
    sub_ne_zero.mpr (mem_filter.mp hi).2
  have eq : reconSlope dom a b P Q j i * (scalar a (dom i) - scalar b (dom i)) =
      (P j).eval (dom i) - (Q j).eval (dom i) := div_mul_cancel₀ _ ne
  simp [foldQ,reconWord,scalar]
  unfold scalar at eq
  linear_combination eq

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m d : Nat}

/-- The cross product of the three folded equations, with the second
challenge as origin. It contains neither the live targets nor the advice. -/
def triplePoly (a b c : E2 × E2) (P Q R : Tup E2 m) : Tup E2 m :=
  fun j => (lin a.1 a.2 - lin b.1 b.2) * (R j - Q j) -
    (lin c.1 c.2 - lin b.1 b.2) * (P j - Q j)

theorem triple_degree (a b c : E2 × E2) {P Q R : Tup E2 m}
    (hp : DegLE d P) (hq : DegLE d Q) (hr : DegLE d R) :
    DegLE (d+1) (triplePoly a b c P Q R) := by
  have ld (t : E2 × E2) : (lin t.1 t.2).natDegree ≤ 1 := by
    unfold lin
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  intro j
  have term (t : E2 × E2) (U : Tup E2 m) (hu : DegLE d U) :
      ((lin t.1 t.2 - lin b.1 b.2) * (U j - Q j)).natDegree ≤ d+1 := by
    rw [Nat.add_comm d]
    exact natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_sub_le _ _).trans (max_le (ld t) (ld b)))
      ((natDegree_sub_le _ _).trans (max_le (hu j) (hq j))))
  exact (natDegree_sub_le _ _).trans (max_le (term a R hr) (term c P hp))

theorem sample_lin (s : Sample E2 (Fin m → Bool)) (t : E2 × E2) (U : Tup E2 m) :
    s.read (fun j => lin t.1 t.2 * U j) = (t.1 + t.2 * s.z) * s.read U := by
  have h := map_fold s.read 0 U t.1 t.2
  rw [s.shift,map_zero,zero_add] at h
  simp only [Pi.zero_apply,zero_add] at h
  rw [h]
  ring

/-- All three equations use the same target, input coordinate and advice.
Eliminating them works even for a repeated scalar at the sample point. -/
theorem triple_read (s : Sample E2 (Fin m → Bool)) (a b c : E2 × E2)
    (P Q R : Tup E2 m)
    (hp : s.read P = s.target + (a.1 + a.2 * s.z - s.u) * s.advice)
    (hq : s.read Q = s.target + (b.1 + b.2 * s.z - s.u) * s.advice)
    (hr : s.read R = s.target + (c.1 + c.2 * s.z - s.u) * s.advice) :
    s.read (triplePoly a b c P Q R) = 0 := by
  let mul (t : E2 × E2) (U : Tup E2 m) : Tup E2 m := fun j => lin t.1 t.2 * U j
  have eq : triplePoly a b c P Q R =
      (mul a (R-Q) - mul b (R-Q)) - (mul c (P-Q) - mul b (P-Q)) := by
    funext j
    simp only [triplePoly,mul,Pi.sub_apply,sub_mul]
  rw [eq,map_sub,map_sub,map_sub]
  unfold mul
  rw [sample_lin s a (R-Q),sample_lin s b (R-Q),sample_lin s c (P-Q),
    sample_lin s b (P-Q),map_sub,map_sub,hp,hq,hr]
  ring

variable {a b c : E2 × E2} {P Q R : Tup E2 m} {cs : List Check} {advice : Nat → FE2}

theorem triple_zero (hp : Updated (sampleAt m cs advice) a P)
    (hq : Updated (sampleAt m cs advice) b Q) (hr : Updated (sampleAt m cs advice) c R)
    (j : LiveIndex cs) :
    tensor j.val.1.z.toE2 (axes m j.val.1.weights.tail) (triplePoly a b c P Q R) = 0 :=
  triple_read (sampleAt m cs advice j) a b c P Q R (hp j) (hq j) (hr j)

theorem triple_zero_mem (hp : Updated (sampleAt m cs advice) a P)
    (hq : Updated (sampleAt m cs advice) b Q) (hr : Updated (sampleAt m cs advice) c R)
    (j : LiveIndex cs) :
    (j.val.1.z.toE2,axes m j.val.1.weights.tail) ∈ tensorZeros (triplePoly a b c P Q R) :=
  mem_filter.mpr ⟨mem_univ _,triple_zero hp hq hr j⟩

theorem triple_zero_count (hp : DegLE d P) (hq : DegLE d Q) (hr : DegLE d R)
    (nz : triplePoly a b c P Q R ≠ 0) :
    (tensorZeros (triplePoly a b c P Q R)).card ≤ (d+1+m) * Fintype.card E2 ^ m :=
  tensor_bound _ (triple_degree a b c hp hq hr) nz

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)

abbrev ChallengePair := E2 × E2

theorem recon_third (a b c : ChallengePair) (P Q R : Tup E2 m)
    (zero : triplePoly a b c P Q R = 0) :
    reconSites dom a b ⊆ agree dom R (foldQ dom c.1 c.2 (reconWord dom a b P Q)) := by
  intro i hi
  have ne : a.1 + a.2 * dom i ≠ b.1 + b.2 * dom i := (mem_filter.mp hi).2
  apply (mem_agree _ _ _ _).mpr
  intro j
  have hp := (mem_agree _ _ _ _).mp (recon_left dom a b P Q hi) j
  have hq := (mem_agree _ _ _ _).mp (recon_right dom a b P Q hi) j
  have h := congrArg (fun T : Tup E2 m => (T j).eval (dom i)) zero
  simp only [triplePoly,eval_sub,eval_mul,eval_lin,Pi.zero_apply,eval_zero] at h
  unfold foldQ at hp hq ⊢
  rw [hp,hq] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a.1 + a.2 * dom i - (b.1 + b.2 * dom i)) * _ = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr ne)
  linear_combination h

def collinear (S : Finset ChallengePair) (pick : ChallengePair → Tup E2 m)
    (a b : ChallengePair) : Finset ChallengePair :=
  S.filter fun c => triplePoly a b c (pick a) (pick b) (pick c) = 0

theorem collinear_ends (S : Finset ChallengePair) (pick : ChallengePair → Tup E2 m)
    (a : ChallengePair) (ha : a ∈ S) (b : ChallengePair) (hb : b ∈ S) :
    a ∈ collinear S pick a b ∧ b ∈ collinear S pick a b := by
  constructor
  · refine mem_filter.mpr ⟨ha,?_⟩
    funext j
    simp [triplePoly]
  · refine mem_filter.mpr ⟨hb,?_⟩
    funext j
    simp [triplePoly]

variable (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData)

theorem loss_triples (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (pick : ChallengePair → Tup E2 m)
    (picked : ∀ t ∈ roundLoss dom Q W σ A d B r, Pretends dom Q W σ A d B r t (pick t)) :
    let S := roundLoss dom Q W σ A d B r
    S.card * (S.card-1) * (S.card-2 * Fintype.card E2) ≤
      (outsideTriples S (collinear S pick)).card := by
  intro S
  apply triple_lower
  intro a ha b _ ne
  have hv := (loss_witness dom Q W σ A d B r ha).1
  refine partial_word dom Q W σ A d B r (reconWord dom a b (pick a) (pick b))
    (reconSites dom a b) _ ((show d+2 ≤ n-1 by omega).trans (recon_large dom a b ne)) size hv ?_
  intro c hc
  obtain ⟨mem,zero⟩ := mem_filter.mp hc
  exact ⟨pick c,picked c mem,recon_third dom _ _ _ _ _ _ zero⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)

abbrev TripleKey := ChallengePair × ChallengePair × ChallengePair
abbrev ProbeVector (m k : Nat) := Fin k → Probe m

variable (Q : Wd E2 n (m+1)) (A d : Nat)

def foldList (a : ChallengePair) : Finset (Tup E2 m) :=
  tupleList dom (foldQ dom a.1 a.2 Q) A d

def messages (t : TripleKey) : Finset (Tup E2 m × Tup E2 m × Tup E2 m) :=
  foldList dom Q A d t.1 ×ˢ foldList dom Q A d t.2.1 ×ˢ foldList dom Q A d t.2.2

def obstruction (t : TripleKey) (p : Tup E2 m × Tup E2 m × Tup E2 m) :=
  triplePoly t.1 t.2.1 t.2.2 p.1 p.2.1 p.2.2

def tripleSeeds (k : Nat) (t : TripleKey) : Finset (ProbeVector m k) :=
  ((messages dom Q A d t).filter fun p => obstruction t p ≠ 0).biUnion fun p =>
    probeZeros k (obstruction t p)

theorem triple_upper (k L : Nat) (t : TripleKey)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L) :
    (tripleSeeds dom Q A d k t).card ≤
      L^3 * ((d+1+m) * Fintype.card E2 ^ m)^k := by
  have count : (messages dom Q A d t).card ≤ L^3 := by
    rw [messages,card_product,card_product,show L^3 = L*(L*L) by ring]
    exact Nat.mul_le_mul (cap _) (Nat.mul_le_mul (cap _) (cap _))
  refine le_trans (card_biUnion_le_card_mul _ _ _ ?_)
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans count))
  intro p hp
  obtain ⟨mem,nz⟩ := mem_filter.mp hp
  rw [messages,mem_product,mem_product] at mem
  apply probe_power k _ _ nz
  exact triple_degree _ _ _ ((mem_tupleList _ _ _ _ _).mp mem.1).1
    ((mem_tupleList _ _ _ _ _).mp mem.2.1).1 ((mem_tupleList _ _ _ _ _).mp mem.2.2).1

def readAt (r : RoundData) (z : Probe m) : Prop :=
  ∃ j : LiveIndex r.cs, z = (j.val.1.z.toE2,axes m j.val.1.weights.tail)

theorem hits_seeds {k : Nat} {W : Tup E2 (m+1) →ₗ[E2] E2} {σ : E2}
    {B : Tup E2 (m+1) → Prop} {r : RoundData}
    {a b c : ChallengePair} {P R T : Tup E2 m} {z : ProbeVector m k}
    (probes : ∀ i, readAt r (z i))
    (p : Pretends dom Q W σ A d B r a P) (q : Pretends dom Q W σ A d B r b R)
    (s : Pretends dom Q W σ A d B r c T) (nz : triplePoly a b c P R T ≠ 0) :
    z ∈ tripleSeeds dom Q A d k (a,b,c) := by
  refine mem_biUnion.mpr ⟨(P,R,T),mem_filter.mpr ⟨?_,nz⟩,mem_probeZeros.mpr ?_⟩
  · rw [messages,mem_product,mem_product]
    exact ⟨(mem_tupleList _ _ _ _ _).mpr ⟨p.1,p.2.1⟩,
      (mem_tupleList _ _ _ _ _).mpr ⟨q.1,q.2.1⟩,(mem_tupleList _ _ _ _ _).mpr ⟨s.1,s.2.1⟩⟩
  intro i
  obtain ⟨j,hj⟩ := probes i
  rw [hj]
  exact triple_zero p.2.2.1.2 q.2.2.1.2 s.2.2.1.2 j

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)

variable (Q : Wd E2 n (m+1)) (A d : Nat) {k : Nat}

/-- All claims, live targets, advice, predicates and weights can depend
on the probes. The word and both cutoffs are fixed before sampling. -/
def UnsafeSeed (t : Nat) (z : ProbeVector m k) : Prop :=
  ∃ (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2) (B : Tup E2 (m+1) → Prop) (r : RoundData),
    (∀ i, readAt r (z i)) ∧ t ≤ (roundLoss dom Q W σ A d B r).card

def incident (z : ProbeVector m k) : Finset TripleKey :=
  (distinctThree univ).filter fun u => z ∈ tripleSeeds dom Q A d k u

def tripleFloor (t : Nat) := t * (t-1) * (t-2 * Fintype.card E2)

theorem risky_lower (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    {t : Nat} {z : ProbeVector m k} (h : UnsafeSeed dom Q A d t z) :
    tripleFloor t ≤ (incident dom Q A d z).card := by
  obtain ⟨W,σ,B,r,probes,ht⟩ := h
  let S := roundLoss dom Q W σ A d B r
  have witnesses : ∀ a ∈ S, ∃ P, Pretends dom Q W σ A d B r a P :=
    fun a ha => (loss_witness dom Q W σ A d B r ha).2
  choose! pick picked using witnesses
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul ht (Nat.sub_le_sub_right ht 1))
    (Nat.sub_le_sub_right ht _)) ((loss_triples dom Q W σ A d B r big size pick picked).trans
      (card_le_card ?_))
  rintro ⟨a,b,c⟩ hx
  have ends := fun a ha b hb (_ : a ≠ b) => collinear_ends S pick a ha b hb
  have ne := outside_distinct ends hx
  obtain ⟨⟨ha,hb,hc⟩,_,out⟩ := mem_outsideTriples.mp hx
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,ne⟩,?_⟩
  exact hits_seeds dom Q A d probes (picked a ha) (picked b hb) (picked c hc)
    (fun zero => out (mem_filter.mpr ⟨hc,zero⟩))

def riskySeeds (t k : Nat) : Finset (ProbeVector m k) :=
  univ.filter (UnsafeSeed dom Q A d t)

def tripleCount (q : Nat) := q^2 * (q^2-1) * (q^2-2)

theorem risky_count (t k L : Nat) (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L) :
    (riskySeeds dom Q A d t k).card * tripleFloor t ≤
      tripleCount (Fintype.card E2) * (L^3 * ((d+1+m) * Fintype.card E2 ^ m)^k) := by
  have eq : tripleCount (Fintype.card E2) =
      (distinctThree (univ : Finset ChallengePair)).card := by
    rw [distinct_three_card,card_univ,Fintype.card_prod,tripleCount,sq]
  rw [eq]
  apply incidence_bound _ _ (incident dom Q A d)
  · intro z _ u hu
    exact (mem_filter.mp hu).1
  · intro z hz
    exact risky_lower dom Q A d big size (mem_filter.mp hz).2
  · intro u _
    refine le_trans (card_le_card ?_) (triple_upper dom Q A d k L u cap)
    intro z hz
    exact (mem_filter.mp (mem_filter.mp hz).2).2

end
end Lvm6.Balanced.Adaptive

end ScopePackedBEEPTriples

section ScopePackedBEEPProbes


-- Adapted from the #901 BEEP proofs (3d5149f), using the packed verifier sample.
namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)
open scoped NNReal

/-- A bad prefix consumes this mass before any retry or grinding charge. -/
def seedRate (d m k L t : Nat) : ℝ≥0 :=
  ((tripleCount (Fintype.card E2) * L^3 * (d+1+m)^k : Nat) : ℝ≥0) /
    ((tripleFloor t * Fintype.card E2 ^ k : Nat) : ℝ≥0)

variable (Q : Wd E2 n (m+1)) (A d : Nat)

theorem risky_rate (t k L : Nat) (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (pos : 2 * Fintype.card E2 < t)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L) :
    density (riskySeeds dom Q A d t k) ≤ seedRate d m k L t := by
  have qpos : 0 < Fintype.card E2 := Fintype.card_pos
  have tp : 0 < tripleFloor t := by
    unfold tripleFloor
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  rw [density,seedRate,div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity)]
  have h := Nat.mul_le_mul_right (Fintype.card E2 ^ k) (risky_count dom Q A d t k L big size cap)
  have he : tripleCount (Fintype.card E2) * (L^3 * ((d+1+m) * Fintype.card E2 ^ m)^k) *
        Fintype.card E2 ^ k =
      tripleCount (Fintype.card E2) * L^3 * (d+1+m)^k * Fintype.card (ProbeVector m k) := by
    rw [Fintype.card_fun,Fintype.card_fin,probe_card,pow_succ (Fintype.card E2) m,mul_pow,mul_pow]
    ring
  rw [he,mul_assoc _ (tripleFloor t)] at h
  exact_mod_cast h

theorem safe_loss {W : Tup E2 (m+1) →ₗ[E2] E2} {σ : E2} {B : Tup E2 (m+1) → Prop}
    {r : RoundData} {k t : Nat} {z : ProbeVector m k}
    (safe : z ∉ riskySeeds dom Q A d t k) (reads : ∀ i, readAt r (z i)) :
    (roundLoss dom Q W σ A d B r).card < t := by
  by_contra! h
  exact safe (mem_filter.mpr ⟨mem_univ _,W,σ,B,r,reads,h⟩)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m k j : Nat}

/-- After a fold each retained probe has lost its leading axis.
The fresh probes occupy the final slots of the new vector. -/
def probeShift (z : ProbeVector (m+1) k) (w : ProbeVector m j) : ProbeVector m (k+j) :=
  Fin.append (fun i => strip (z i)) w

/-- Keeping the discarded axes gives a bijection even when no probes arrive. -/
def probeShiftEquiv (m k j : Nat) :
    (ProbeVector (m+1) k × ProbeVector m j) ≃ (ProbeVector m (k+j) × (Fin k → E2)) where
  toFun p := (probeShift p.1 p.2,fun i => (p.1 i).2 0)
  invFun p := (fun i => ((p.1 (Fin.castAdd j i)).1,
      Fin.cons (p.2 i) (p.1 (Fin.castAdd j i)).2),
    fun i => p.1 (Fin.natAdd k i))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      simp only [probeShift,Fin.append_left,strip,Fin.cons_self_tail,Prod.mk.eta]
    · funext i
      simp only [probeShift,Fin.append_right]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp only [probeShift,strip,Fin.tail_cons,Prod.mk.eta,Fin.append_castAdd_natAdd]
    · funext i
      simp only [Fin.cons_zero]

def shiftPreimage (m k j : Nat) (S : Finset (ProbeVector m (k+j))) :
    Finset (ProbeVector (m+1) k × ProbeVector m j) :=
  univ.filter fun p => probeShift p.1 p.2 ∈ S

theorem shift_preimage_card (m k j : Nat) (S : Finset (ProbeVector m (k+j))) :
    (shiftPreimage m k j S).card = S.card * Fintype.card E2 ^ k := by
  calc
    _ = (S ×ˢ (univ : Finset (Fin k → E2))).card := by
      apply Finset.card_equiv (probeShiftEquiv m k j)
      intro p
      simp only [shiftPreimage,mem_filter,mem_product,mem_univ,true_and,and_true,
        probeShiftEquiv,Equiv.coe_fn_mk]
    _ = _ := by rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin]

theorem shift_uniform (m k j : Nat) (S : Finset (ProbeVector m (k+j))) :
    (shiftPreimage m k j S).card * Fintype.card (ProbeVector m (k+j)) =
      S.card * Fintype.card (ProbeVector (m+1) k × ProbeVector m j) := by
  have extra : Fintype.card (Fin k → E2) = Fintype.card E2 ^ k := by
    rw [Fintype.card_fun,Fintype.card_fin]
  rw [shift_preimage_card,Fintype.card_congr (probeShiftEquiv m k j),Fintype.card_prod,extra]
  ring

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m k j : Nat}

/-- Membership depends only on the probe coordinates in a check. -/
def readIn (cs : List Check) (z : Probe m) : Prop :=
  ∃ c ∈ cs, z = (c.z.toE2,axes m c.weights.tail)

theorem readAt_iff (r : RoundData) (z : Probe m) :
    readAt r z ↔ readIn r.cs z := by
  have eq : r.cs.zipIdx.map Prod.fst = r.cs := by simp
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i.val.1,?_,hi⟩
    simpa only [eq] using List.mem_map_of_mem (f := Prod.fst) i.property
  · rintro ⟨c,hc,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc : c ∈ r.cs.zipIdx.map Prod.fst)
    exact ⟨⟨i,hi⟩,h⟩

theorem readIn_append (cs ds : List Check) (z : Probe m) :
    readIn (cs ++ ds) z ↔ readIn cs z ∨ readIn ds z := by
  simp only [readIn,List.mem_append,or_and_right,exists_or]

/-- Passing to the next folded word consumes only the first remaining
lane coordinate of a live probe, regardless of the fold and advice. -/
theorem readAt_strip {r : RoundData} {z : Probe (m+1)} (a b : FE2)
    (h : readAt r z) : readIn (advance r.cs a b r.advice) (strip z) := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨updateOne a b (r.advice i.val.2) i.val.1,?_,?_⟩
  · exact List.mem_map_of_mem (f := fun ci : Check × Nat =>
      updateOne a b (r.advice ci.2) ci.1) i.property
  · simp only [strip,axes,Fin.tail_cons,updateOne]

theorem readAt_next {r r' : RoundData} {a b : FE2} {fresh : List Check}
    {z : ProbeVector (m+1) k} {w : ProbeVector m j}
    (step : r'.cs = advance r.cs a b r.advice ++ fresh)
    (old : ∀ i, readAt r (z i)) (new : ∀ i, readIn fresh (w i)) :
    ∀ i, readAt r' (Fin.append (fun t => strip (z t)) w i) := by
  intro i
  rw [readAt_iff,step,readIn_append]
  refine Fin.addCases (fun l => ?_) (fun u => ?_) i
  · rw [Fin.append_left]
    exact Or.inl (readAt_strip a b (old l))
  · rw [Fin.append_right]
    exact Or.inr (new u)
end
end Lvm6.Balanced.Adaptive
namespace Lvm6.Balanced.Adaptive
open Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Joint draw of a fold challenge and the fresh sample coordinates. -/
def progressFiber (shift : α → γ → δ) (badNext : β → Finset δ) (a : α) : Finset (β × γ) :=
  univ.filter fun x => shift a x.2 ∈ badNext x.1

def progressHeavy (shift : α → γ → δ) (badNext : β → Finset δ) (p : ℝ≥0) : Finset α :=
  univ.filter fun a => p < density (progressFiber shift badNext a)

omit [Fintype δ] in
/-- Count each bad successor with its full multiplicity in the previous
sample coordinates and fresh coordinates, before conditioning on a fold. -/
theorem progress_count (shift : α → γ → δ) (badNext : β → Finset δ) (C : Nat)
    (uniform : ∀ S : Finset δ, (univ.filter fun x : α × γ => shift x.1 x.2 ∈ S).card =
      S.card * C) :
    (∑ a, (progressFiber shift badNext a).card) = ∑ b, (badNext b).card * C := by
  calc
    _ = ∑ b, (univ.filter fun x : α × γ => shift x.1 x.2 ∈ badNext b).card := by
      simp only [progressFiber,card_filter,Fintype.sum_prod_type]
      rw [sum_comm]
    _ = _ := sum_congr rfl fun b _ => uniform (badNext b)

variable [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]

/-- Markov bound on previous sample states with excessive conditional
transition probability. Each challenge may have its own successor set. -/
theorem progress_mass (shift : α → γ → δ) (badNext : β → Finset δ) (C : Nat)
    (r p : ℝ≥0)
    (uniform : ∀ S : Finset δ, (univ.filter fun x : α × γ => shift x.1 x.2 ∈ S).card =
      S.card * C)
    (size : Fintype.card α * Fintype.card γ = Fintype.card δ * C)
    (bound : ∀ b, density (badNext b) ≤ r) (pos : 0 < p) :
    density (progressHeavy shift badNext p) ≤ r / p := by
  have posBC : (0 : ℝ≥0) < Fintype.card (β × γ) := by exact_mod_cast Fintype.card_pos
  have posD : (0 : ℝ≥0) < Fintype.card δ := by exact_mod_cast Fintype.card_pos
  have posA : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have high : (∑ a, density (progressFiber shift badNext a)) ≤ (Fintype.card α : ℝ≥0) * r := by
    unfold density
    rw [← sum_div,← Nat.cast_sum,progress_count shift badNext C uniform]
    apply (div_le_iff₀ posBC).mpr
    have per (b : β) : ((badNext b).card : ℝ≥0) * C ≤ r * Fintype.card δ * C :=
      mul_le_mul_of_nonneg_right
        ((div_le_iff₀ posD).mp (bound b)) bot_le
    simp only [Nat.cast_sum,Nat.cast_mul]
    refine (sum_le_sum (fun b _ => per b)).trans_eq ?_
    have scale : (Fintype.card α : ℝ≥0) * Fintype.card γ = (Fintype.card δ : ℝ≥0) * C := by
      exact_mod_cast size
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,
      mul_assoc r (Fintype.card δ : ℝ≥0) (C : ℝ≥0),← scale]
    ring
  have low : ((progressHeavy shift badNext p).card : ℝ≥0) * p ≤
      ∑ a, density (progressFiber shift badNext a) := by
    calc
      _ = ∑ _a ∈ progressHeavy shift badNext p, p := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ a ∈ progressHeavy shift badNext p, density (progressFiber shift badNext a) :=
        sum_le_sum fun a ha => (mem_filter.mp ha).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bot_le)
  apply (le_div_iff₀ pos).mpr
  rw [density,div_mul_eq_mul_div]
  exact (div_le_iff₀ posA).mpr
    ((low.trans high).trans_eq (mul_comm _ _))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)
open scoped NNReal
variable {k j : Nat}

theorem union_density {α : Type} [Fintype α] [DecidableEq α] (S T : Finset α) :
    density (S ∪ T) ≤ density S + density T := by
  unfold density
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le S T)) bot_le

theorem pair_product {α : Type} [Fintype α] [Nonempty α] (S : Finset ChallengePair) :
    density (S ×ˢ (univ : Finset α)) = (S.card : ℝ≥0) / 2^256 := by
  unfold density
  rw [card_product,card_univ,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero)]
  rw [Fintype.card_prod,card_E2,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← pow_add]

variable (Q : Wd E2 n (m+2)) (A d : Nat) (t : Nat)
    (next : ChallengePair → Finset (ProbeVector m (k+j))) (p : ℝ≥0)

def riskyStep : Finset (ProbeVector (m+1) k) :=
  riskySeeds dom Q A d t k ∪ progressHeavy (probeShift (j := j)) next p

theorem step_rate (L : Nat) (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (pos : 2 * Fintype.card E2 < t)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L)
    (r : ℝ≥0) (bound : ∀ b, density (next b) ≤ r) (pp : 0 < p) :
    density (riskyStep dom Q A d t next p) ≤ seedRate d (m+1) k L t + r / p := by
  refine (union_density _ _).trans (add_le_add (risky_rate dom Q A d t k L big size pos cap) ?_)
  refine progress_mass _ next (Fintype.card E2 ^ k) r p ?_ ?_ bound pp
  · intro S
    rw [← shift_preimage_card m k j S]
    congr 1
    ext x
    simp only [shiftPreimage,mem_filter]
  have eq := Fintype.card_congr (probeShiftEquiv m k j)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun (α := Fin k) (β := E2),
    Fintype.card_fin] at eq
  exact eq

def transitionLoss (immediate : Finset ChallengePair) (z : ProbeVector (m+1) k) :
    Finset (ChallengePair × ProbeVector m j) :=
  (immediate ×ˢ univ) ∪ progressFiber probeShift next z

theorem transition_rate (W : Tup E2 (m+2) →ₗ[E2] E2) (σ : E2)
    (B : Tup E2 (m+2) → Prop) (r : RoundData) {z : ProbeVector (m+1) k}
    (safe : z ∉ riskyStep dom Q A d t next p) (reads : ∀ i, readAt r (z i)) :
    density (transitionLoss next (roundLoss dom Q W σ A d B r) z) ≤
      (t : ℝ≥0) / 2^256 + p := by
  rw [riskyStep,mem_union,not_or] at safe
  refine (union_density _ _).trans (add_le_add ?_ ?_)
  · rw [pair_product]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (safe_loss dom Q A d safe.1 reads).le) bot_le
  · exact le_of_not_gt (fun h => safe.2 (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem transition_clear (immediate : Finset ChallengePair) (z : ProbeVector (m+1) k)
    (a : ChallengePair) (w : ProbeVector m j)
    (clear : (a,w) ∉ transitionLoss next immediate z) :
    a ∉ immediate ∧ probeShift z w ∉ next a := by
  simpa only [transitionLoss,progressFiber,mem_union,mem_product,mem_univ,and_true,
    mem_filter,true_and,not_or] using clear

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)
open scoped NNReal

/-- m lane variables remain after this fold, with k live probes.
A block ends before the next independent seed or at the terminal fold. -/
inductive ProbePath : Nat → Nat → Type where
  | last {m k : Nat} (c : Nat) : ProbePath m k
  | step {m k : Nat} (j c g : Nat) (tail : ProbePath m (k+j)) : ProbePath (m+1) k

namespace ProbePath

def cutoff (c : Nat) := (c+2) * Fintype.card E2
def reserve (g : Nat) : ℝ≥0 := g / (Fintype.card E2 : ℝ≥0)

def mass (d L : Nat) : {m k : Nat} → ProbePath m k → ℝ≥0
  | m,k,.last c => seedRate d m k L (cutoff c)
  | m+1,k,.step _ c g tail => seedRate d (m+1) k L (cutoff c) + mass d L tail / reserve g

def valid : {m k : Nat} → ProbePath m k → Prop
  | _,_,.last c => 0 < c
  | _,_,.step _ c g tail => 0 < c ∧ 0 < g ∧ valid tail

def lists (d L : Nat) : {m k : Nat} → ProbePath m k → Wd E2 n (m+1) → Nat → Prop
  | _,_,.last _,Q,A => ∀ a, (foldList dom Q A d a).card ≤ L
  | _,_,.step _ _ _ tail,Q,A => (∀ a, (foldList dom Q A d a).card ≤ L) ∧
      ∀ a : ChallengePair, lists d L tail (foldQ dom a.1 a.2 Q) (A+1)

def bad (d : Nat) : {m k : Nat} → ProbePath m k → Wd E2 n (m+1) → Nat →
    Finset (ProbeVector m k)
  | _,k,.last c,Q,A => riskySeeds dom Q A d (cutoff c) k
  | _,_,.step _ c g tail,Q,A => riskyStep dom Q A d (cutoff c)
      (fun a => bad d tail (foldQ dom a.1 a.2 Q) (A+1)) (reserve g)

theorem cutoff_pos {c : Nat} (hc : 0 < c) : 2 * Fintype.card E2 < cutoff c :=
  Nat.mul_lt_mul_of_pos_right (by omega) Fintype.card_pos

theorem path_bound {d L k : Nat} (path : ProbePath m k) (Q : Wd E2 n (m+1)) (A : Nat)
    (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2) (ok : valid path)
    (cap : lists dom d L path Q A) : density (bad dom d path Q A) ≤ mass d L path := by
  induction path generalizing A with
  | last c =>
    rw [mass,bad]
    exact risky_rate dom Q A d _ _ L big size (cutoff_pos ok) cap
  | step j c g tail ih =>
    rw [mass,bad]
    rw [valid] at ok
    rw [lists] at cap
    exact step_rate dom Q A d _ _ _ L big size (cutoff_pos ok.1) cap.1 _
      (fun a => ih _ _ ok.2.2 (cap.2 a)) (div_pos (by exact_mod_cast ok.2.1)
        (by exact_mod_cast Fintype.card_pos))

end ProbePath
end
end Lvm6.Balanced.Adaptive

end ScopePackedBEEPProbes

section ScopePackedLayerRun


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}

-- The finite family covers every possible selection of duplicate coordinates.
theorem recover_layer (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (x : Position k → Word) (visible : Position k → Bool)
    (data : Position k → ByteArray) (cov : Coverage k r root s.M visible x data)
    (hr : ¬ Repeats 16 x) (cs : Array (FE2 × FE2)) (P : E2[X]) (tb : Tables k cs P s.M)
    (S : Finset (Position k)) (loss : Nat)
    (miss : (S \ ((List.finRange _).filter (accepts visible x data cs P)).toFinset).card ≤ loss)
    (enough : Rows.quota k + 15 + loss ≤ S.card)
    (B : Tup E2 4 → Prop) (A : Nat → Nat)
    (good : ∀ R ∈ Charts.choices x, ¬ pulls (Charts.domain x) (m := 0) A (Recovery.degree k) 0 4 (cs.toList.map roundOf)
      (lanesWord (Charts.rows x data R)) B (fun _ => P)) :
    let t := semXIR (crTape c π L) (.seq (load probe restore k) (Decoder.columns k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ T : Tup E2 4, DegLE (Recovery.degree k) T ∧ ¬ B T ∧
      ∀ a < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k a+j) =
        Samples.project k a ((lanesPoly T (Recovery.slot a)).coeff j) := by
  refine load_recover k r root s hs cov.staged x _ data probe (probe_static k 0).1
    (probe_ok cov tb) hr S loss miss enough ?_ B A cs (fun _ => P) tb.ch.1
    (fun _ => Nat.le_of_lt_succ tb.tab.1) good ?_
  · intro j hj
    exact (cov.hit j (Bool.and_eq_true_iff.mp hj).1).2
  · intro j hj
    exact ⟨RowFold.pointK (x j),rfl,(of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2).symm⟩

end
end Packed674.Machine

end ScopePackedLayerRun

section ScopePackedChartAgreement



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

namespace Charts
variable {k : Fin 3} (x : Position k → Word)

def representative (R : Finset (Position k)) (i : Fin (univ.image x).card) :=
  chooseRow x R ((coords x).symm i)

theorem index_rep (R : Finset (Position k)) (i : Fin (univ.image x).card) :
    index x (representative x R i) = i := by
  apply (coords x).symm.injective
  rw [index,Equiv.symm_apply_apply]
  apply Subtype.ext
  change x (chooseRow x R _) = _
  unfold chooseRow
  split
  next h => exact h.choose_spec.2
  next => exact (mem_filter.mp (min'_mem _ (exists_row x ((coords x).symm i)))).2

theorem retained (hr : ¬ Repeats 16 x) (R S : Finset (Position k)) :
    S.card ≤ (univ.filter fun i => representative x R i ∈ S).card + 15 := by
  let f := representative x R
  let hit := univ.filter fun i => f i ∈ S
  have large := agreement_allowance x hr univ
  have small : (univ \ redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ redundant x)
      (fun i hi j hj => representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  have inj : Function.Injective f := Function.LeftInverse.injective (index_rep x R)
  have miss : (univ \ hit).image f ⊆ univ \ S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have b := card_le_card miss
  rw [card_image_of_injective _ inj,card_sdiff_of_subset (subset_univ _),
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at b
  have c := card_le_univ S
  rw [← card_univ] at c
  change S.card ≤ hit.card + 15
  omega

theorem folded_agreement (hr : ¬ Repeats 16 x) (R S : Finset (Position k))
    (large : agreement k + 21 ≤ S.card) (data : Position k → ByteArray)
    (cs : Array (FE2 × FE2)) (count : cs.size = 4) (P : E2[X])
    (hit : ∀ j ∈ S, RowFold.result (x j) cs (data j) = P.eval (embed (x j))) :
    agreement k + 6 ≤ (agree (domain x) (fun _ => P)
      (foldsQ (domain x) (m := 0) 4 (cs.toList.map roundOf) (lanesWord (rows x data R)))).card := by
  have h := retained x hr R S
  refine le_trans (b := (univ.filter fun i => representative x R i ∈ S).card)
    (by omega) (card_le_card ?_)
  intro i hi
  have e := (at_index x (representative x R i)).symm
  rw [index_rep] at e
  apply (mem_agree _ _ _ _).mpr
  intro b
  rw [lane0_eq b,← packed_fold _ _ _ (RowFold.pointK (x (representative x R i))) e.symm cs count]
  rw [← e]
  exact (hit _ (mem_filter.mp hi).2).symm

end Charts
end
end Packed674.Machine

end ScopePackedChartAgreement

section ScopePackedBEEPOverflow



namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
noncomputable section

def atom (z : E2) (i : Nat) : E2 :=
  ((novel i).map (algebraMap K E2)).eval z

theorem atom_zero (z : E2) : atom z 0 = 1 := by simp [atom,novel]

theorem atom_add (z : E2) {v i : Nat} (hv : v < 64) (hi : i < 2^v) :
    atom z (2^v+i) = atom z i * factorVal z v := by
  rw [atom,Lvm6.Subfield32.X.novel_two_pow_add hv hi,Polynomial.map_mul,eval_mul]
  rfl

theorem message_at (z : E2) (n : Nat) (a : Nat → E2) :
    (Basis.message n a).eval z = ∑ i ∈ Finset.range n, a i * atom z i := by
  simp only [Basis.message,eval_finsetSum,eval_mul,eval_C,atom]

theorem overflow_spec (z : FE2) (i : Nat) (hi : i < 16) (v : Array FE2) :
    (overflow (factors z) i v).toE2 = factorVal z.toE2 i *
      (Basis.message 4 (fun j => v[j]!.toE2)).eval z.toE2 := by
  have a1 : atom z.toE2 1 = factorVal z.toE2 0 := by
    simpa only [atom_zero,one_mul,Nat.reducePow,Nat.add_zero] using atom_add z.toE2 (v:=0) (i:=0) (by decide) (by decide)
  have a2 : atom z.toE2 2 = factorVal z.toE2 1 := by
    simpa only [atom_zero,one_mul,Nat.reducePow,Nat.add_zero] using atom_add z.toE2 (v:=1) (i:=0) (by decide) (by decide)
  have a3 : atom z.toE2 3 = factorVal z.toE2 0 * factorVal z.toE2 1 := by
    exact (atom_add z.toE2 (v:=1) (i:=1) (by decide) (by decide)).trans (congrArg (· * _) a1)
  simp only [overflow,FE2.toE2_add,FE2.fe2_mul_eq,factors_spec z i hi,
    factors_spec z 0 (by decide),factors_spec z 1 (by decide),message_at,Finset.sum_range_succ,
    Finset.sum_range_zero,atom_zero,a1,a2,a3]
  ring

end
end Packed674.BEEP

end ScopePackedBEEPOverflow

section ScopePackedExtReverse


-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open RowFold (coeffBase terms Table)
open Samples (inc inc_sem)
open Decoder (retreat retreat_sem)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Traverse the input from the end, preserving the order of the two
base-field words within each coefficient. -/
def reverseStart (l : Fin 3) (src : Nat) : XIR := .blk [
  .const 62 (toWord (src+2*terms l)),.const 198 (toWord coeffBase),.const 199 (toWord (terms l))]
def reverseWord (r : Nat) : XIR := .seq (.load 65 r) (.seq (.store 198 65) (inc 198))
def reversePair : XIR := .seq retreat (.seq (.blk [.op .add 63 62 cOne])
  (.seq (reverseWord 62) (reverseWord 63)))
def reverseTarget (l : Fin 3) (src : Nat) : XIR :=
  .seq (reverseStart l src) (.loopK 200 199 (toWord (terms l)) reversePair)

theorem reverseTarget_static (l : Fin 3) (src : Nat) :
    WF (reverseTarget l src) ∧ NoLoopT (reverseTarget l src) ∧
    hasOut (reverseTarget l src) = false ∧ sizeIR (reverseTarget l src) = 42 ∧
    (∀ t, cost (reverseTarget l src) t = 14+26*terms l) ∧
    ∀ z, 200 < z → ¬ Writes (reverseTarget l src) z := by
  have hb : terms l < 2^64 := by have := (RowFold.terms_bound l).1; omega
  simp [reverseTarget,reverseStart,reversePair,retreat,reverseWord,inc,WF,Writes,Prim.dst,regs,cTmp,
    NoLoopT,hasOut,sizeIR,cost,blkSteps,toNat_toWord hb]
  constructor
  · omega
  · intro z hz; omega

theorem reverseWord_sem (I : Array Word) (s : St) (hs : Inv s.M) {r p q : Nat}
    (hp : rd s.M r = toWord p) (hq : rd s.M 198 = toWord q)
    (hl : regs ≤ q) (hb : q < 2^64) (hm : p < 2^64) (hz : q < s.M.size) :
    let t := semXIR I (reverseWord r) s
    Inv t.M ∧ rd t.M 198 = toWord (q+1) ∧ rd t.M q = rd s.M p ∧
    ∀ z, 12 ≤ z → z ≠ 65 → z ≠ 198 → z ≠ q → rd t.M z = rd s.M z := by
  let a := semXIR I (.load 65 r) s
  let b := semXIR I (.store 198 65) a
  obtain ⟨ea,fa,ia⟩ := load_sem I s hs (d := 65) (by decide) (by decide) hp hm
  have size : q < a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨eb,fb,ib⟩ := store_sem I a ia (v := 65) (by decide) (by decide)
    ((fa 198 (by decide)).trans hq) hl hb size
  unfold regs at hl
  obtain ⟨it,et,ft⟩ := inc_sem I b ib (by decide) (by decide)
    ((fb 198 (by omega) (by decide)).trans ((fa 198 (by decide)).trans hq))
  exact ⟨it,et,(ft q (by omega)).trans (eb.trans ea),fun z hz' h1 h2 h3 =>
    (ft z h2).trans ((fb z h3 (by unfold cTmp; omega)).trans (fa z h1))⟩

theorem reversePair_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 62 = toWord (p+2)) (hq : rd s.M 198 = toWord q)
    (hl : regs ≤ q) (hm : q+2 ≤ p) (hb : p+2 < 2^64) (hz : q+1 < s.M.size) :
    let t := semXIR I reversePair s
    Inv t.M ∧ rd t.M 62 = toWord p ∧ rd t.M 198 = toWord (q+2) ∧
    rdE2 t.M q = rdE2 s.M p ∧
    ∀ z, regs ≤ z → z ≠ q → z ≠ q+1 → rd t.M z = rd s.M z := by
  let a := semXIR I retreat s
  let addr := XIR.blk [.op .add 63 62 cOne]
  let b := semXIR I addr a
  let c := semXIR I (reverseWord 62) b
  obtain ⟨ia,ea,fa⟩ := retreat_sem I s hs hp hb
  have ib : Inv b.M := inv_sem I (by simp [addr,WF,Prim.dst]) ia
  have hone : rd a.M cOne = toWord 1 := ia.2 0 (by decide)
  have eb : rd b.M 63 = toWord (p+1) ∧ ∀ z, z ≠ 63 → rd b.M z = rd a.M z := by
    unfold b addr
    rw [kc_blk_rd (by simp [Prim.dst]) I a ia.1]
    change rd a.M 62 = _ at ea
    simp [kcEval,kcStep,upd,ea,hone,add_toWord]
    intro z h; simp [h]
  have size : b.M.size = s.M.size := by unfold b a; rw [size_sem,size_sem]
  have eq62 : rd b.M 62 = toWord p := (eb.2 _ (by decide)).trans ea
  have eq198 : rd b.M 198 = toWord q := (eb.2 _ (by decide)).trans ((fa _ (by decide)).trans hq)
  obtain ⟨ic,ec,lc,fc⟩ := reverseWord_sem I b ib eq62 eq198 hl (by omega) (by omega) (by omega)
  have size' : c.M.size = b.M.size := size_sem ..
  have hl' : regs ≤ q+1 := by omega
  unfold regs at hl
  have eq63 : rd c.M 63 = toWord (p+1) :=
    (fc 63 (by decide) (by decide) (by decide) (by omega)).trans eb.1
  obtain ⟨it,et,lt,ft⟩ := reverseWord_sem I c ic eq63 ec hl' (by omega) (by omega) (by omega)
  have fb (z : Nat) (hr : regs ≤ z) : rd b.M z = rd s.M z := by
    unfold regs at hr
    exact (eb.2 z (by omega)).trans (fa z (by omega))
  refine ⟨it,?_,et,?_,?_⟩
  · exact (ft 62 (by decide) (by decide) (by decide) (by omega)).trans
      ((fc 62 (by decide) (by decide) (by decide) (by omega)).trans eq62)
  · apply QuadraticAlgebra.ext <;> apply congrArg wK
    · exact (ft q (by omega) (by omega) (by omega) (by omega)).trans
        (lc.trans (fb p (by unfold regs; omega)))
    · exact lt.trans ((fc (p+1) (by omega) (by omega) (by omega) (by omega)).trans
        (fb _ (by unfold regs; omega)))
  · intro z hr h1 h2
    have := fb z hr
    unfold regs at hr
    exact (ft z (by omega) (by omega) (by omega) h2).trans
      ((fc z (by omega) (by omega) (by omega) h1).trans this)

structure Reversing (l : Fin 3) (src : Nat) (M : Mem) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  input : rd s.M 62 = toWord (src+2*(terms l-j))
  output : rd s.M 198 = toWord (coeffBase+2*j)
  copied : ∀ i < j, rdE2 s.M (coeffBase+2*i) = rdE2 M (src+2*(terms l-1-i))
  keep : ∀ z, regs ≤ z → (z < coeffBase ∨ coeffBase+2*j ≤ z) → rd s.M z = rd M z

theorem reverse_entry (l : Fin 3) (src : Nat) (M : Mem) (t : St)
    (ht : Inv t.M) (hz : t.M.size = M.size)
    (hp : rd t.M 62 = toWord (src+2*terms l)) (hq : rd t.M 198 = toWord coeffBase)
    (hf : ∀ z, regs ≤ z → rd t.M z = rd M z) :
    Reversing l src M 0 ⟨entryK 200 199 (toWord (terms l)) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide)]; exact hp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hq
  · intro z hr _
    rw [entryK_frame _ (by unfold regs at hr; omega) (by unfold regs at hr; unfold cTmp; omega)]
    exact hf z hr

theorem reverse_start (l : Fin 3) (src : Nat) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (reverseStart l src) s
    Inv t.M ∧ rd t.M 199 = toWord (terms l) ∧
    Reversing l src s.M 0 ⟨entryK 200 199 (toWord (terms l)) t.M,t.o⟩ := by
  let t := semXIR I (reverseStart l src) s
  have ht : Inv t.M := inv_sem I (by simp [reverseStart,WF,Prim.dst]) hs
  have he : rd t.M 62 = toWord (src+2*terms l) ∧ rd t.M 198 = toWord coeffBase ∧
      rd t.M 199 = toWord (terms l) := by
    unfold t reverseStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  exact ⟨ht,he.2.2,reverse_entry l src s.M t ht (size_sem I (reverseStart l src) s) he.1 he.2.1
    (hframe I (reverseStart l src) s (by simp [reverseStart,Lo,Prim.dst,regs]))⟩

theorem reverse_step (l : Fin 3) (src : Nat) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (hl : coeffBase+2*terms l ≤ src) (hb : src+2*terms l ≤ XB.mem6B)
    (j : Nat) (s : St) (hj : j < terms l) (h : Reversing l src M j s) :
    Reversing l src M (j+1) (decS 200 (semXIR I reversePair s)) := by
  let p := src+2*(terms l-1-j)
  let q := coeffBase+2*j
  have hr : regs ≤ coeffBase := by decide
  have hq : regs ≤ q := Nat.le_add_right_of_le hr
  have hp : rd s.M 62 = toWord (p+2) := by
    rw [h.input,show src+2*(terms l-j) = p+2 by unfold p; omega]
  have hm : q+2 ≤ p := by unfold p q; omega
  have hh : XB.mem6B < 2^64 := by decide
  have ha : p+2 < 2^64 := by unfold p; omega
  have hs : q+1 < s.M.size := by rw [h.size]; unfold q; omega
  obtain ⟨ht,ep,eq,et,hf⟩ := reversePair_sem I s h.inv hp h.output hq hm ha hs
  have old : rdE2 s.M p = rdE2 M p :=
    rdE2_of_frame (h.keep p (by omega) (.inr (by unfold q at hm; omega)))
      (h.keep (p+1) (by omega) (.inr (by unfold q at hm; omega)))
  refine ⟨inv_decS ht (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),ep,show terms l-(j+1) = terms l-1-j by omega]
  · rw [rd_decS (by decide),eq,show coeffBase+2*(j+1) = coeffBase+2*j+2 by omega]
  · intro i hi
    have hu : regs ≤ coeffBase+2*i := Nat.le_add_right_of_le hr
    rw [rdE2_of_frame (rd_decS (by unfold regs at hu; omega : 200 ≠ coeffBase+2*i) _)
      (rd_decS (by unfold regs at hu; omega : 200 ≠ coeffBase+2*i+1) _)]
    by_cases same : i = j
    · subst i; exact et.trans old
    · exact (rdE2_of_frame (hf _ hu (by omega) (by omega))
        (hf _ (by omega) (by omega) (by omega))).trans (h.copied i (by omega))
  · intro z hr' ho
    exact (rd_decS (by unfold regs at hr'; omega) _).trans ((hf z hr' (by omega) (by omega)).trans
      (h.keep z hr' (by omega)))

theorem reverseTarget_sem (l : Fin 3) (src : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (hl : coeffBase+2*terms l ≤ src)
    (hb : src+2*terms l ≤ XB.mem6B) (a : Nat → E2)
    (h : ∀ i < terms l, rdE2 s.M (src+2*i) = expanded l a i) :
    let t := semXIR I (reverseTarget l src) s
    Inv t.M ∧ Table l (message (terms l) a) t.M ∧
    (∀ z, regs ≤ z → (z < coeffBase ∨ coeffBase+2*terms l ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  obtain ⟨ht,hn,h0⟩ := reverse_start l src I s hs
  have bound : terms l < 2^64 := by have := (RowFold.terms_bound l).1; omega
  have he := loopK_run I (c := 200) (n := 199) reversePair (Reversing l src s.M)
    _ ht (by decide) (by decide) (by decide) hn bound h0 (reverse_step l src I s.M hz hl hb)
  obtain ⟨hw,_,_,_,_,hf⟩ := reverseTarget_static l src
  exact ⟨he.inv,expanded_table l a _ (fun j hj => (he.copied j hj).trans (h _ (by omega))),
    he.keep,frame I _ s hw hs 209 (by decide) (hf 209 (by decide))⟩

end Lvm6.Balanced.Basis

end ScopePackedExtReverse

section ScopePackedExtTransfer


namespace Packed674.Machine.Transfer
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

variable (b : Layout)

theorem mono (h : Fits b) : StrictMono (address b) :=
  fun _ _ e => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left e h.pos) _

theorem step (h : Fits b) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (j : Nat) (s : St) (hj : j < b.count) (m : Moving b M j s) :
    Moving b M (j+1) (decS 196 (semXIR I (body b) s)) := by
  let a := semXIR I (fetch b) s
  let d := semXIR I (.store 200 198) a
  let t := decS 196 (semXIR I (advance b) d)
  have so : origin b j ≤ origin b b.count :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hj.le) _
  have sl : b.src ≤ origin b j := Nat.le_add_right _ _
  have low (i : Nat) : regs ≤ address b i := h.low.trans (Nat.le_add_right _ _)
  have hi := (mono b h hj).trans_le h.apart
  have limit := h.high
  have hh : XB.mem6B < 2^64 := by decide
  obtain ⟨ea,fa,ia⟩ := fetch_sem b I s m.inv j m.src (by omega)
  have size : a.M.size = M.size := (size_sem I (fetch b) s).trans m.size
  obtain ⟨eb,fb,ib⟩ := store_sem I a ia (v := 198) (by decide) (by decide)
    ((fa 200 (by decide)).trans m.dst) (low j) (by omega) (by omega)
  have orig : value b s.M j = value b M j := by
    unfold value
    rw [m.keep _ (by have := low j; omega) (fun i hi' => by have := mono b h hi'; omega)]
  have l := low j
  unfold regs at l
  obtain ⟨ic,ec,ed,fc⟩ := advance_sem b I d ib j
    ((fb 199 (by omega) (by decide)).trans ((fa 199 (by decide)).trans m.src))
    ((fb 200 (by omega) (by decide)).trans ((fa 200 (by decide)).trans m.dst))
  have keep (z : Nat) (hr : regs ≤ z) : rd t.M z = rd d.M z := by
    exact (rd_decS (by unfold regs at hr; omega) _).trans (fc z hr)
  have same (z : Nat) (hr : regs ≤ z) (ne : z ≠ address b j) : rd t.M z = rd s.M z := by
    refine (keep z hr).trans ?_
    unfold regs at hr
    exact (fb z ne (by unfold cTmp; omega)).trans (fa z (by omega))
  rw [body,semXIR_seq,semXIR_seq]
  refine ⟨inv_decS ic (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,m.size]
  · rw [rd_decS (by decide),ec]
  · rw [rd_decS (by decide),ed]
  · intro i hi'
    by_cases eq : i = j
    · subst i; exact (keep _ (low j)).trans (eb.trans (ea.trans orig))
    · exact (same _ (low i) ((mono b h).injective.ne eq)).trans (m.written i (by omega))
  · intro z hr ho
    exact (same _ hr (ho j (by omega))).trans (m.keep z hr fun i hi' => ho i (by omega))

theorem copy_sem (h : Fits b) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I (copy b) s
    X.Inv t.M ∧ (∀ j < b.count, rd t.M (address b j) = value b s.M j) ∧
    ∀ z, regs ≤ z → (∀ j < b.count, z ≠ address b j) → rd t.M z = rd s.M z := by
  have limit : b.count < 2^64 := by
    have := h.high
    have := h.apart
    have e := Nat.le_mul_of_pos_left b.count h.pos
    unfold address origin at *
    have := (by decide : XB.mem6B < 2^64)
    omega
  obtain ⟨ht,hn,h0⟩ := start_sem b I s hs
  have he := loopK_run I (c := 196) (n := 197) (body b) (Moving b s.M)
    _ ht (by decide) (by decide) (by decide) hn limit h0 (step b h I s.M hz)
  exact ⟨he.inv,he.written,he.keep⟩

end Packed674.Machine.Transfer

end ScopePackedExtTransfer

section ScopePackedAccepted



namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Packed674.Machine
set_option maxRecDepth 5000
set_option maxHeartbeats 260000

theorem expand_size {pi front : ByteArray} (h : expand pi = some front) :
    front.size = logicalSize := by
  simp only [expand,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,v,_,_,guarded,he⟩ := h
  change some v.1 = some front at he
  cases he
  unfold guard at guarded
  split at guarded
  next ok => exact ok.2.2
  next => cases guarded

structure Accepted (L : Log) (vk c : Digest) (pi : Proof) : Prop where
  start : ∃ front a st u initial,
    expand pi = some front ∧ front.size = logicalSize ∧
    hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (front.extract 0 840) = true ∧
    (q0Q,a) ∈ L ∧ (digestBytes a ++ front.extract 0 840,st) ∈ L ∧
    Wire.Anchored L st ∧
    Wire.Success L (Wire.seed .first) {pi,st,k := packedSize} initial u ∧
    (afterSeed front u initial).runLog L = some true

theorem accepted {L : Log} {vk c : Digest} {pi : Proof}
    (h : (verify vk c pi).runLog L = some true) : Accepted L vk c pi := by
  unfold verify at h
  cases he : expand pi with
  | none => rw [he] at h; cases h
  | some front =>
    rw [he] at h
    dsimp only at h
    split at h
    next valid =>
      obtain ⟨a,ha,h₁⟩ := Layer.query_inv h
      obtain ⟨st,hst,h₂⟩ := Layer.query_inv h₁
      obtain ⟨⟨initial,u⟩,seed,rest⟩ := Wire.bind_inv h₂
      cases initial with
      | none => cases rest
      | some v =>
        have len := expand_size he
        have sz : 8 ≤ (front.extract 0 840).size := by simp [ByteArray.size_extract,len,logicalSize]
        obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
        exact ⟨front,a,st,u,v,he,len,valid,ha,hst,⟨_,chain_start hi sz valid,hst⟩,seed,rest⟩
    next => cases h
end Packed674.Front

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Balanced Lvm6.Balanced.PackedTable Adaptive.DensePruning
open LeanVM.Parameters Polynomial Finset
open Lvm.T Lvm.Nb Lvm6.CombinedCert
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000
attribute [local irreducible] risk

-- The extraction argument can use the same domain completion at all
-- three levels. Its list bound is uniform over received words and lists.
structure LiveTranscript (book : Log → Ledger) (L : Log) (vk c : Digest) (pi : Proof) : Prop where
  cap : L.length ≤ logCap
  valid : ¬ BadOff L
  clean : ¬ FullBad L
  unique : (L.map Prod.fst).Nodup
  live : (book L).failed = false
  front : Front.Accepted L vk c pi
  bits : isS pi = true ∧ Cert.isB pi = true ∧ V.flagB = true
  domain : ∃ x : ∀ k, Position k → Word,
    (∀ k, ¬ Repeats 16 (x k)) ∧ (∀ k, ¬ MarkedFamily (x k)) ∧
    (∀ l : Layer, ∀ k : Fin 3, k.val = l.idx → ∀ i : Position k, ∀ v,
      (l.point i.val).runLog L = some v → (x k i).toNat = v) ∧
    ∀ k (rows : Position k → ByteArray) (C : Finset (Fin 16 → E2[X])),
      (∀ P ∈ C, LeanVM.Protocol.Whir.AffineCombiner.DegLE (Recovery.degree k) P ∧
        agreement k + 15 ≤ (matchesAt (x k) rows P).card) → C.card ≤ 2^listBits k

def Recovers (terminal : XIR) (book : Log → Ledger) (vk : Digest) : Prop :=
  ∀ L c pi, LiveTranscript book L vk c pi →
    ∃ w, Rel (accV succinct vk) c w ∧
      (InDomFinal c pi L →
        decodeWit (semXIR (extractorInput c pi L).toArray terminal
          (initStFinal (extractorInput c pi L))).o.toList = some w)

theorem Recovers.extract {terminal : XIR} {book : Log → Ledger} {vk : Digest}
    (h : Recovers terminal book vk) :
    TerminalExtraction terminal (withDomain risk (fun L => (book L).value)) vk := by
  intro L c pi hl hb hf hs hS hB flag hv
  have front := Front.accepted hv
  have ne : L ≠ [] := by
    obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := front.start
    intro he
    rw [he] at hm
    cases hm
  rw [withDomain,ite_eq_right ne] at hs
  have hu : (L.map Prod.fst).Nodup := by
    by_contra e
    exact hf (.inl e)
  exact h L c pi ⟨hl,hb,hf,hu,(Ledger.live (lt_of_le_of_lt le_self_add hs)).1,
    front,⟨hS,hB,flag⟩,logged_lists (L := L) (lt_of_le_of_lt le_add_self hs)⟩

theorem certificate_of_ledger (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 617200)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 243973895543042 + 309*t)
    (book : Digest → Log → Ledger) (law : ∀ vk, Accounted (book vk))
    (recover : ∀ vk, Recovers (indexed (ingest setup) finish) (book vk) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) :=
  certificate_of_probe setup finish hs ho hf hout hz hc (fun vk L => (book vk L).value)
    (fun vk => (law vk).law) (fun vk => (recover vk).extract)

end
end Packed674.Machine

end ScopePackedAccepted

section ScopePackedCoverage


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L} {root : Digest}

def readable (k : Fin 3) (r : Reader c π L) (root : Digest) (j : Position k) :=
  ((tree k).prefixRow (L.take r.cutoff) root j.val).isSome = true

def rawRow (k : Fin 3) (r : Reader c π L) (root : Digest) (j : Position k) : ByteArray :=
  ((tree k).prefixRow (L.take r.cutoff) root j.val).getD .empty

def present (k : Fin 3) (r : Reader c π L) (root : Digest) (M : Mem) (j : Position k) :=
  (DomainLog.point M k.val j.val).isSome && decide (readable k r root j)

theorem raw_reads (j : Position k) (h : readable k r root j) :
    (tree k).Reads r root j.val (rawRow k r root j) := by
  have range : j.val < (tree k).count := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
  rcases path_split (tree k) r j.val range root with ⟨dead,_⟩|⟨row,hit,op⟩
  · simp [readable,dead] at h
  · simpa only [rawRow,hit,Option.getD_some] using op

theorem coverage {M : Mem} {x : Position k → Word} (st : Staged k r root M)
    (point : ∀ j : Position k, ∀ z, DomainLog.point M k.val j.val = some z → z = (x j).toNat) :
    Coverage k r root M (present k r root M) x (rawRow k r root) := by
  constructor
  · exact st
  · intro j h
    obtain ⟨somePoint,read⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp somePoint
    exact ⟨hz.trans (congrArg some (point j z hz)),raw_reads j (of_decide_eq_true read)⟩
  · intro j h
    by_cases hp : (DomainLog.point M k.val j.val).isSome
    · right
      have range : j.val < (tree k).count := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
      rcases path_split (tree k) r j.val range root with ⟨_,fail⟩|⟨row,hit,op⟩
      · intro s hs out hj
        have stage := st.outside out
        let I := crTape c π L
        have prime := prime_sem I s hs stage j.val hj
        obtain ⟨ready,digest,_⟩ := prepared (tree k) r root j.val _ prime range
        rw [locate,semXIR_seq,route_sem _ _ _ _ prime.inv j.val range prime.position,← stage.base,
          ← stage.slot,← leaf_depth _ _ range]
        exact fail _ ready digest
      · simp [present,hp,readable,hit] at h
    · exact .inl (Option.not_isSome_iff_eq_none.mp hp)

theorem raw_eq (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Position k) {row : ByteArray} (op : (tree k).Reads r root j.val row) :
    (tree k).prefixRow (L.take r.cutoff) root j.val = some row := by
  let I := crTape c π L
  let b := XIR.blk [.const cursor (toWord j.val)]
  let v := semXIR I b s
  have wf : WF b := by simp [b,WF,Prim.dst,cursor]
  have hv : X.Inv v.M := inv_sem I wf hs
  have outside : Rows.Outside s.M v.M := by
    refine ⟨size_sem ..,frame I b s wf hs 209 (by decide)
      (by simp [b,Writes,Prim.dst,cursor]),fun a ha _ => ?_⟩
    exact hframe I b s (by simp [b,Lo,Prim.dst,cursor,regs]) a ha
  have pos : rd v.M cursor = toWord j.val := by
    unfold v b
    rw [kc_blk_rd (by simp [Prim.dst,cursor]) I s hs.1]
    simp [kcEval,kcStep,upd]
  rcases path_split (tree k) r j.val op.range root with ⟨_,fail⟩|⟨data,hit,read⟩
  · have prime := prime_sem I v hv (st.outside outside) j.val pos
    obtain ⟨ready,digest,_⟩ := prepared (tree k) r root j.val _ prime op.range
    have e := (fail _ ready digest).symm.trans (op.run _ ready digest).1.ok
    exact False.elim ((by decide : (0 : Word) ≠ 1) e)
  rw [hit]
  apply congrArg some
  obtain ⟨_,i,hi,u,eqi,xi,_⟩ := locate_reads v hv (st.outside outside) j.val pos _ read
  obtain ⟨_,m,hm,w,eqm,xm,_⟩ := locate_reads v hv (st.outside outside) j.val pos _ op
  have addr := congrArg BitVec.toNat (xi.symm.trans xm)
  rw [toNat_toWord (posE_lt4 c π L r.dom.hs r.dom.ht hi),
      toNat_toWord (posE_lt4 c π L r.dom.hs r.dom.ht hm)] at addr
  have same : i = m := by
    unfold posE4 at addr
    rcases lt_trichotomy i m with lt|eq|gt
    · have := entryOff_lt L lt hm.le; omega
    · exact eq
    · have := entryOff_lt L gt hi.le; omega
  subst m
  have equal := congrArg (fun q : ByteArray => q.extract 0 256) (eqi.symm.trans eqm)
  rw [ByteArray.extract_append_left_exact _ _ _ _ read.size.ge,
    ByteArray.extract_append_left_exact _ _ _ _ op.size.ge] at equal
  have e (x : ByteArray) (h : x.size = 256) : x.extract 0 256 = x := by
    rw [← h,ByteArray.extract_self]
  rwa [e _ read.size,e _ op.size] at equal

theorem raw_authenticated (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Position k) {row : ByteArray} (op : (tree k).Opened root (L.take r.cutoff) j.val row)
    (clear : (tree k).Clear r root j.val) (point : (DomainLog.point s.M k.val j.val).isSome) :
    present k r root s.M j = true ∧ rawRow k r root j = row := by
  have read := reads_of_opened _ r _ _ _ op clear
  have hit := raw_eq s hs st j read
  simp [present,point,readable,hit,rawRow]

end
end Packed674.Machine

end ScopePackedCoverage

section ScopePackedBEEPSplit


namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

theorem split_at (z : FE2) (bits : Nat) (lo : Nat → E2) (tail : Array FE2)
    (small : 4 ≤ 2^bits) (large : bits < 16) (a : Nat → E2)
    (low : ∀ i < 2^bits, a i = lo i)
    (high : ∀ i < 4, a (2^bits+i) = tail[i]!.toE2) :
    (Basis.message (2^bits+4) a).eval z.toE2 =
      (Basis.message (2^bits) lo).eval z.toE2 + (overflow (factors z) bits tail).toE2 := by
  rw [overflow_spec _ _ large,message_at,message_at,message_at,Finset.sum_range_add,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
  · rw [low i (Finset.mem_range.mp hi)]
  · have h := Finset.mem_range.mp hi
    rw [high i h,atom_add _ (by omega) (by omega)]
    ring

end Packed674.BEEP

end ScopePackedBEEPSplit

section ScopePackedExtShift


-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters BinaryField
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Both reads precede the write, so this also works when the pointers coincide. -/
def shiftOps (w : K) : List SOp := [
  .ld 88 190,.ld 89 191,.cst 90 (BF64.toBitVec w),.mul 88 88 90,.op .xor 89 89 88]

def shiftCell (w : K) : XIR := .seq (sIR (shiftOps w))
  (.seq (.store 191 89) (.seq (Samples.inc 190) (Samples.inc 191)))

theorem shiftOps_ok (w : K) : ∀ o ∈ shiftOps w, o.Ok := by
  simp [shiftOps,SOp.Ok,Trk,regs]

theorem shiftOps_frame (w : K) (z : Nat) (hz : 90 < z) : ¬ Writes (sIR (shiftOps w)) z := by
  simp [writes_sIR_iff,shiftOps,SOp.Wr,SOp.dst,SOp.isMul]; omega

theorem shiftCell_static (w : K) :
    WF (shiftCell w) ∧ NoLoopT (shiftCell w) ∧ hasOut (shiftCell w) = false ∧
    sizeIR (shiftCell w) = 33 ∧ (∀ t, cost (shiftCell w) t = 32) ∧
    ∀ z, 191 < z → ¬ Writes (shiftCell w) z := by
  refine ⟨⟨wf_sIR _ (shiftOps_ok w),by simp [Samples.inc,WF,Prim.dst,cTmp]⟩,
    ⟨noLoopT_sIR _,by simp [Samples.inc,NoLoopT]⟩,?_,?_,?_,?_⟩
  · simp [shiftCell,Samples.inc,hasOut,hasOut_sIR]
  · simp [shiftCell,Samples.inc,sizeIR,sizeIR_sIR,shiftOps,sSize,blkSteps]
  · intro t; simp [shiftCell,Samples.inc,cost,cost_sIR,shiftOps,sCost,blkSteps]
  · intro z hz
    simp [shiftCell,Samples.inc,Writes,Prim.dst,cTmp,shiftOps_frame w z (by omega)]; omega

theorem shiftOps_sem (w : K) (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 190 = toWord p) (hq : rd s.M 191 = toWord q)
    (hl : regs ≤ p) (hr : regs ≤ q) (bp : p < 2^64) (bq : q < 2^64) :
    let t := semXIR I (sIR (shiftOps w)) s
    Inv t.M ∧ rdK t.M 89 = rdK s.M q + rdK s.M p * w ∧
    ∀ z, 90 < z → rd t.M z = rd s.M z := by
  have load : sLd (rd s.M) (shiftOps w) (rd s.M) := by
    simp [shiftOps,sLd,SOp.LdOk,SOp.step,hp,hq,toNat_toWord bp,toNat_toWord bq,hl,hr]
  obtain ⟨he,hf,hi,_⟩ := sIR_sem I _ _ s _ hs (shiftOps_ok w)
    (fun _ _ => rfl) (fun _ _ => rfl) load
  refine ⟨hi,?_,?_⟩
  · have enc : wK (BF64.toBitVec w) = w := by
      apply BF64.toBitVec_injective
      rw [wK,BF64.toBitVec_ofBitVec]
    unfold Lvm.X.rdK
    rw [he 89 (by simp [Trk,regs])]
    simp [shiftOps,sRun,SOp.step,hp,hq,toNat_toWord bp,toNat_toWord bq,
      eval_xor,wK_xor,mulKW_spec,enc]
  · intro z hz
    by_cases h : z < regs
    · exact frame I _ s (wf_sIR _ (shiftOps_ok w)) hs z h (shiftOps_frame w z hz)
    · exact hf z (by omega)

theorem shiftCell_sem (w : K) (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 190 = toWord p) (hq : rd s.M 191 = toWord q)
    (hl : regs ≤ p) (hr : regs ≤ q) (bp : p < 2^64) (bq : q < 2^64) (hz : q < s.M.size) :
    let t := semXIR I (shiftCell w) s
    Inv t.M ∧ rd t.M 190 = toWord (p+1) ∧ rd t.M 191 = toWord (q+1) ∧
    rdK t.M q = rdK s.M q + rdK s.M p * w ∧
    ∀ z, 191 < z → z ≠ q → rd t.M z = rd s.M z := by
  let a := semXIR I (sIR (shiftOps w)) s
  let b := semXIR I (.store 191 89) a
  let c := semXIR I (Samples.inc 190) b
  obtain ⟨ia,ea,fa⟩ := shiftOps_sem w I s hs hp hq hl hr bp bq
  have ptr : rd a.M 191 = toWord q := (fa 191 (by decide)).trans hq
  have size : q < a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨eb,fb,ib⟩ := store_sem I a ia (v := 89) (by decide) (by decide) ptr hr bq size
  unfold regs at hr
  have src : rd b.M 190 = toWord p :=
    (fb 190 (by omega) (by decide)).trans ((fa 190 (by decide)).trans hp)
  obtain ⟨ic,ec,fc⟩ := Samples.inc_sem I b ib (by decide) (by decide) src
  have dst : rd c.M 191 = toWord q :=
    (fc 191 (by decide)).trans ((fb 191 (by omega) (by decide)).trans ptr)
  obtain ⟨it,et,ft⟩ := Samples.inc_sem I c ic (by decide) (by decide) dst
  dsimp only [shiftCell,semXIR_seq]
  refine ⟨it,(ft 190 (by decide)).trans ec,et,?_,?_⟩
  · exact (congrArg wK ((ft q (by omega)).trans ((fc q (by omega)).trans eb))).trans ea
  · intro z h1 h2
    exact (ft z (by omega)).trans ((fc z (by omega)).trans
      ((fb z h2 (by unfold cTmp; omega)).trans (fa z (by omega))))

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters BinaryField
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

def shiftStart (a b n : Nat) : XIR := .blk [
  .const 190 (toWord a),.op .add 190 195 190,.const 191 (toWord b),.op .add 191 196 191,
  .const 192 (toWord n)]

def shiftRun (a b n : Nat) (w : K) : XIR :=
  .seq (shiftStart a b n) (.loopK 193 192 (toWord n) (shiftCell w))

theorem shiftRun_static (a b n : Nat) (w : K) (hn : n < 2^64) :
    WF (shiftRun a b n w) ∧ NoLoopT (shiftRun a b n w) ∧ hasOut (shiftRun a b n w) = false ∧
    sizeIR (shiftRun a b n w) = 54 ∧ (∀ t, cost (shiftRun a b n w) t = 18+35*n) ∧
    ∀ z, 193 < z → ¬ Writes (shiftRun a b n w) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := shiftCell_static w
  simp [shiftRun,shiftStart,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,cTmp,regs,
    hw,hl,ho,hz,hc,toNat_toWord hn,hf 193 (by decide)]
  constructor
  · omega
  · intro z he; exact ⟨by omega,by omega,by omega,hf z (by omega)⟩

structure Shifting (M : Mem) (p q : Nat) (w : K) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  src : rd s.M 190 = toWord (p+j)
  dst : rd s.M 191 = toWord (q+j)
  out : ∀ i < j, rdK s.M (q+i) = rdK M (q+i) + rdK M (p+i)*w
  keep : ∀ z, 193 < z → (z < q ∨ q+j ≤ z) → rd s.M z = rd M z

theorem shift_begin (M : Mem) (t : St) (ht : Inv t.M) (hz : t.M.size = M.size)
    (n p q : Nat) (w : K) (hp : rd t.M 190 = toWord p) (hq : rd t.M 191 = toWord q)
    (hf : ∀ z, 193 < z → rd t.M z = rd M z) :
    Shifting M p q w 0 ⟨entryK 193 192 (toWord n) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide)]; exact hp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hq
  · intro z h _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf z h

theorem shift_entry (a b n p q : Nat) (w : K) (I : Array Word) (s : St) (hs : Inv s.M)
    (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q) :
    let t := semXIR I (shiftStart a b n) s
    Inv t.M ∧ rd t.M 192 = toWord n ∧
    Shifting s.M (p+a) (q+b) w 0 ⟨entryK 193 192 (toWord n) t.M,t.o⟩ := by
  let t := semXIR I (shiftStart a b n) s
  have ht : Inv t.M := inv_sem I (by simp [shiftStart,WF,Prim.dst]) hs
  have he : rd t.M 190 = toWord (p+a) ∧ rd t.M 191 = toWord (q+b) ∧ rd t.M 192 = toWord n ∧
      ∀ z, 193 < z → rd t.M z = rd s.M z := by
    unfold t shiftStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,hp,hq,add_toWord]
    intro z h; simp [show z ≠ 190 by omega,show z ≠ 191 by omega,show z ≠ 192 by omega]
  exact ⟨ht,he.2.2.1,shift_begin s.M t ht (size_sem ..) n _ _ w he.1 he.2.1 he.2.2.2⟩

structure Windows (p q n : Nat) : Prop where
  src : regs ≤ p
  dst : regs ≤ q
  upper : p+n ≤ XB.mem6B
  bound : q+n ≤ XB.mem6B
  apart : p+n ≤ q ∨ q+n ≤ p

theorem shift_step (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    {p q n : Nat} (win : Windows p q n) (w : K)
    (j : Nat) (s : St) (hj : j < n) (h : Shifting M p q w j s) :
    Shifting M p q w (j+1) (decS 193 (semXIR I (shiftCell w) s)) := by
  obtain ⟨hl,hr,bp,bq,sep⟩ := win
  have hh : XB.mem6B < 2^64 := by decide
  have size := h.size
  obtain ⟨ht,sp,sq,eq,hf⟩ := shiftCell_sem w I s h.inv h.src h.dst
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have rg : 193 < regs := by decide
  refine ⟨inv_decS ht (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),sp,Nat.add_assoc]
  · rw [rd_decS (by decide),sq,Nat.add_assoc]
  · intro i hi
    unfold Lvm.X.rdK
    rw [rd_decS (by omega)]
    by_cases e : i = j
    · subst i
      exact eq.trans (by unfold Lvm.X.rdK; rw [h.keep (q+j) (by omega) (.inr le_rfl),
        h.keep (p+j) (by omega) (by omega)])
    · rw [hf _ (by omega) (by omega)]
      exact h.out i (by omega)
  · intro z hr ho
    rw [rd_decS (by omega),hf _ (by omega) (by omega),h.keep _ hr (by omega)]

theorem shiftRun_sem (a b n : Nat) (w : K) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {p q : Nat}
    (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q) (win : Windows (p+a) (q+b) n) :
    Shifting s.M (p+a) (q+b) w n (semXIR I (shiftRun a b n w) s) := by
  obtain ⟨ht,hn,h0⟩ := shift_entry a b n p q w I s hs hp hq
  have hb : n < 2^64 := by
    have := win.upper
    have : XB.mem6B < 2^64 := by decide
    omega
  exact loopK_run I (c := 193) (n := 192) (shiftCell w) (Shifting s.M (p+a) (q+b) w)
    _ ht (by decide) (by decide) (by decide) hn hb h0 (shift_step I s.M hz win w)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- After n passes, the output contains the low block plus the first
n shifted and scaled copies of the high block. -/
noncomputable def mergePrefix (v : Nat) (lo hi : Nat → E2) (n t : Nat) : E2 :=
  (if t < 2^v then lo t else 0) +
    ∑ d ∈ Finset.range n, if 2^d ≤ t ∧ t-2^d < 2^v then
      hi (t-2^d) * algebraMap K E2 (factor v d) else 0

theorem mergePrefix_zero (v : Nat) (lo hi : Nat → E2) (t : Nat) :
    mergePrefix v lo hi 0 t = if t < 2^v then lo t else 0 := by
  simp [mergePrefix]

theorem mergePrefix_finish (v : Nat) (lo hi : Nat → E2) (t : Nat) :
    mergePrefix v lo hi (v+1) t = merge v lo hi t := rfl

theorem mergePrefix_step (v : Nat) (lo hi : Nat → E2) (n t : Nat) :
    mergePrefix v lo hi (n+1) t = mergePrefix v lo hi n t +
      if 2^n ≤ t ∧ t-2^n < 2^v then hi (t-2^n) * algebraMap K E2 (factor v n) else 0 := by
  rw [mergePrefix,Finset.sum_range_succ,← add_assoc,mergePrefix]

def MergeState (M : Mem) (dst v : Nat) (lo hi : Nat → E2) (n : Nat) : Prop :=
  ∀ t < 2^(v+1), rdE2 M (dst+2*t) = mergePrefix v lo hi n t

/-- The machine updates both base-field limbs using the same scalar.
The frame need only cover the remaining words in the destination block. -/
def Shifted (M N : Mem) (src dst v n : Nat) : Prop :=
  (∀ i < 2*2^v, rdK N (dst+2*2^n+i) =
    rdK M (dst+2*2^n+i) + rdK M (src+2*2^v+i)*factor v n) ∧
  ∀ z, dst ≤ z → z < dst+2*2^(v+1) → (z < dst+2*2^n ∨ dst+2*2^n+2*2^v ≤ z) →
    rd N z = rd M z

variable {M N : Mem} {src dst v n : Nat} {lo hi : Nat → E2}

theorem MergeState.zero (h : ∀ t < 2^(v+1),
    rdE2 M (dst+2*t) = if t < 2^v then lo t else 0) :
    MergeState M dst v lo hi 0 := by
  intro t ht
  rw [mergePrefix_zero,h t ht]

theorem MergeState.finish (h : MergeState M dst v lo hi (v+1)) :
    ∀ t < 2^(v+1), rdE2 M (dst+2*t) = merge v lo hi t := by
  intro t ht
  rw [h t ht,mergePrefix_finish]

theorem Shifted.at_offset (ha : Shifted M N src dst v n) (i : Nat) (hi' : i < 2^v) :
    rdE2 N (dst+2*2^n+2*i) = rdE2 M (dst+2*2^n+2*i) +
      rdE2 M (src+2*2^v+2*i) * algebraMap K E2 (factor v n) := by
  have hr := ha.1 (2*i) (by omega)
  have he := ha.1 (2*i+1) (by omega)
  rw [← Nat.add_assoc,← Nat.add_assoc] at he
  apply QuadraticAlgebra.ext <;> simp [Lvm6.X.rdE2,hr,he]

theorem MergeState.step (h : MergeState M dst v lo hi n)
    (hs : ∀ i < 2^v, rdE2 M (src+2*2^v+2*i) = hi i)
    (ha : Shifted M N src dst v n) :
    MergeState N dst v lo hi (n+1) := by
  intro t ht
  rw [mergePrefix_step,← h t ht]
  split
  next hin =>
    have he := ha.at_offset (t-2^n) hin.2
    rw [hs _ hin.2,show dst+2*2^n+2*(t-2^n) = dst+2*t by omega] at he
    exact he
  next hout =>
    rw [add_zero]
    exact rdE2_of_frame (ha.2 _ (by omega) (by omega) (by omega))
      (ha.2 _ (by omega) (by omega) (by omega))

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- After v merge stages each contiguous block is the monomial expansion
of the corresponding block of the original normalized coefficient vector. -/
def Layer (M : Mem) (src h v : Nat) (a : Nat → E2) : Prop :=
  ∀ b < 2^(h-v), ∀ i < 2^v,
    rdE2 M (src+2*(b*2^v+i)) = forward v (fun j => a (b*2^v+j)) i

variable {M : Mem} {src h v : Nat} {a : Nat → E2}

theorem Layer.zero (read : ∀ i < 2^h, rdE2 M (src+2*i) = a i) :
    Layer M src h 0 a := by
  intro b hb i hi
  have he : i = 0 := by simpa using hi
  subst i
  simpa [forward] using read b hb

theorem Layer.finish (layer : Layer M src h h a) :
    ∀ i < 2^h, rdE2 M (src+2*i) = forward h a i := by
  intro i hi
  simpa using layer 0 (by simp) i hi

theorem Layer.total (hv : v < h) :
    2^(h-(v+1))*(2*2^(v+1)) = 2*2^h := by
  rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hv]

theorem Layer.block_bound (hv : v < h) (b : Nat) (hb : b < 2^(h-(v+1))) :
    b*(2*2^(v+1))+2*2^(v+1) ≤ 2*2^h := by
  rw [← Nat.succ_mul,← Layer.total hv]
  exact Nat.mul_le_mul_right _ hb

/-- Consecutive source blocks 2b and 2b+1 share one destination
window. The two right sides are exactly the inputs to forward at v+1. -/
theorem Layer.pair (layer : Layer M src h v a) (hv : v < h)
    (b : Nat) (hb : b < 2^(h-(v+1))) :
    let p := src+2*(b*2^(v+1))
    let lo := forward v (fun j => a (b*2^(v+1)+j))
    let hi := forward v (fun j => a (b*2^(v+1)+(2^v+j)))
    (∀ i < 2^v, rdE2 M (p+2*i) = lo i) ∧
    (∀ i < 2^v, rdE2 M (p+2*2^v+2*i) = hi i) := by
  have he : 2^(h-v) = 2^(h-(v+1))*2 := by
    rw [← pow_succ,show h-(v+1)+1 = h-v by omega]
  have h0 : (2*b)*2^v = b*2^(v+1) := by rw [pow_succ]; ring
  have h1 : (2*b+1)*2^v = b*2^(v+1)+2^v := by rw [Nat.succ_mul,h0]
  constructor
  · intro i hi
    have e := layer (2*b) (by omega) i hi
    rw [h0,mul_add,← Nat.add_assoc] at e
    exact e
  · intro i hi
    have e := layer (2*b+1) (by omega) i hi
    rw [h1,mul_add,mul_add] at e
    simpa only [Nat.add_assoc] using e

/-- The blockwise merge equations suffice for the next layer without
any assumption on cells outside the destination. -/
theorem Layer.of_merges (read : ∀ b < 2^(h-(v+1)),
    let p := src+2*(b*2^(v+1))
    let lo := forward v (fun j => a (b*2^(v+1)+j))
    let hi := forward v (fun j => a (b*2^(v+1)+(2^v+j)))
    ∀ i < 2^(v+1), rdE2 M (p+2*i) = merge v lo hi i) :
    Layer M src h (v+1) a := by
  intro b hb i hi
  rw [mul_add,← Nat.add_assoc,forward]
  exact read b hb i hi

end Lvm6.Balanced.Basis

end ScopePackedExtShift

section ScopePackedExtColumns


namespace Packed674.Machine.Transfer
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

variable (f : Nat → Layout)
def many : Nat → XIR
  | 0 => .blk []
  | k+1 => .seq (many k) (copy (f k))

structure Valid (n width : Nat) : Prop where
  fits : ∀ i < n, Fits (f i)
  columns : ∀ i < n, (f i).count = width
  separate : ∀ i < n, ∀ j < width, ∀ k < n, ∀ l < width,
    address (f i) j < origin (f k) l
  injective : ∀ i < n, ∀ j < width, ∀ k < n, ∀ l < width,
    address (f i) j = address (f k) l → i = k

variable {f} {n width : Nat}

theorem many_static (h : Valid f n width) (hw : width < 2^64) (t : Nat) (k : Nat) (hk : k ≤ n) :
    WF (many f k) ∧ NoLoopT (many f k) ∧ hasOut (many f k) = false ∧
      sizeIR (many f k) ≤ 2+49*k ∧ cost (many f k) t ≤ 2+(33+32*width)*k := by
  induction k with
  | zero => simp [many,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps]
  | succ k ih =>
    obtain ⟨a,b,c,d,e⟩ := ih (by omega)
    have count := h.columns k hk
    obtain ⟨u,v,w,x,y,_⟩ := static (f k) t (by omega)
    rw [count] at y
    refine ⟨⟨a,u⟩,⟨b,v⟩,?_,?_,?_⟩
    · simp [many,hasOut,c,w]
    · rw [many,sizeIR]; omega
    · rw [many,cost,Nat.mul_succ]; omega

theorem many_sem (h : Valid f n width) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (k : Nat) (hk : k ≤ n) :
    let t := semXIR I (many f k) s
    X.Inv t.M ∧ (∀ i < k, ∀ j < width, rd t.M (address (f i) j) = value (f i) s.M j) ∧
    ∀ z, regs ≤ z → (∀ i < k, ∀ j < width, z ≠ address (f i) j) → rd t.M z = rd s.M z := by
  induction k with
  | zero =>
    exact ⟨hs,fun _ e => False.elim (by omega),fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨hi,out,keep⟩ := ih (by omega)
    let a := semXIR I (many f k) s
    have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
    obtain ⟨ht,read,fr⟩ := copy_sem _ (h.fits k hk) I a hi size
    have count := h.columns k hk
    rw [many,semXIR_seq]
    refine ⟨ht,?_,?_⟩
    · intro i e j hj
      by_cases last : i = k
      · subst i
        refine (read j (by omega)).trans ?_
        have low := (h.fits k hk).low
        have high := h.separate k hk j hj k hk j hj
        have le : (f k).dst ≤ address (f k) j := Nat.le_add_right _ _
        have eq := keep (origin (f k) j) (by omega) (fun u hu v hv =>
          (h.separate u (by omega) v hv k hk j hj).ne')
        simp only [value,a,eq]
      · have low := (h.fits i (by omega)).low
        have le : (f i).dst ≤ address (f i) j := Nat.le_add_right _ _
        exact (fr _ (low.trans le) (fun u hu he =>
          last (h.injective i (by omega) j hj k hk u (by omega) he))).trans (out i (by omega) j hj)
    · intro z hz' ho
      exact (fr _ hz' (fun j hj => ho k (by omega) j (by omega))).trans
        (keep _ hz' (fun i e => ho i (by omega)))

end Packed674.Machine.Transfer

end ScopePackedExtColumns

section ScopePackedFrontPrefix


namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

abbrev UnpackState := ByteArray × Nat × Nat

theorem loop_prefix {xs : Array (Nat × Nat)} {init last : UnpackState}
    {f : Nat × Nat → UnpackState → Option (ForInStep UnpackState)}
    (loop : forIn xs init f = some last)
    (step : ∀ a s z, f a s = some z → ∃ t b, z = .yield t ∧ t.1 = s.1 ++ b) :
    ∃ b, last.1 = init.1 ++ b := by
  rw [← Array.forIn_toList] at loop
  generalize xs.toList = ys at loop
  induction ys generalizing init with
  | nil =>
    rw [List.forIn_nil] at loop
    exact ⟨.empty,by cases loop; simp⟩
  | cons a ys ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp loop
    obtain ⟨t,b,rfl,hb⟩ := step a init z hz
    obtain ⟨d,hd⟩ := ih h
    exact ⟨b ++ d,by rw [hd,hb,ByteArray.append_assoc]⟩

def frontHeader (pi : Proof) : ByteArray :=
  pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray) 1) 131072 ++ pi.extract 8 824

theorem expand_prefix {pi front : Proof} (h : expand pi = some front) :
    packedSize ≤ pi.size ∧ ∃ b, front = frontHeader pi ++ b := by
  simp only [expand,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,hg,_,_,v,loop,_,_,he⟩ := h
  change some v.1 = some front at he
  cases he
  constructor
  · unfold guard at hg
    split at hg
    · assumption
    · cases hg
  apply loop_prefix loop
  rintro ⟨tag,n⟩ ⟨out,off,bit⟩ z hz
  dsimp only at hz
  split at hz
  · cases hz
    exact ⟨_,_,rfl,rfl⟩
  · simp only [guard] at hz
    split at hz
    · cases hz
      exact ⟨_,_,rfl,pushU64LE_eq _ _⟩
    · cases hz

end Packed674.Front

end ScopePackedFrontPrefix

section ScopePackedSeed


namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 5000
set_option maxHeartbeats 350000
variable {L : Log} {c t : Cursor}

theorem take_ok {b : ByteArray} {n : Nat} (h : Success L (takeBytes n) c b t) :
    c.k + n ≤ c.pi.size ∧ b = c.pi.extract c.k (c.k+n) ∧ b.size = n ∧
      t = {c with k := c.k+n,pending := c.pending ++ b} := by
  unfold takeBytes at h
  obtain ⟨x,u,hget,h⟩ := success_bind h
  change some (some c,c) = some (some x,u) at hget
  cases hget
  obtain ⟨a,v,hg,h⟩ := success_bind h
  by_cases hn : c.k+n ≤ c.pi.size
  · simp only [guard,hn,ite_true] at hg
    change some (some PUnit.unit,c) = some (some a,v) at hg
    cases hg
    obtain ⟨_,w,hset,h⟩ := success_bind h
    change some (some PUnit.unit,{c with k := c.k+n,pending := c.pending ++ c.pi.extract c.k (c.k+n)}) =
      some (some _,w) at hset
    cases hset
    change some (some (c.pi.extract c.k (c.k+n)),_) = some (some b,t) at h
    cases h
    exact ⟨hn,rfl,by rw [ByteArray.size_extract]; omega,rfl⟩
  · simp only [guard,hn,ite_false] at hg
    change some (none,c) = some (some a,v) at hg
    cases hg

theorem advance_ok {d : Digest} (h : Success L advance c d t) :
    (digestBytes c.st ++ c.pending,d) ∈ L ∧ t = {c with st := d,pending := .empty} := by
  unfold advance at h
  obtain ⟨x,u,hget,h⟩ := success_bind h
  change some (some c,c) = some (some x,u) at hget
  cases hget
  obtain ⟨y,v,hask,h⟩ := success_bind h
  obtain ⟨he,rfl⟩ := success_oracle hask
  obtain ⟨a,ha,hr⟩ := Layer.query_inv he
  change some a = some y at hr
  have hy := Option.some.inj hr
  subst y
  obtain ⟨_,w,hset,h⟩ := success_bind h
  change some (some PUnit.unit,{c with st := a,pending := .empty}) = some (some _,w) at hset
  cases hset
  change some (some a,_) = some (some d,t) at h
  cases h
  exact ⟨ha,rfl⟩

theorem group_ok {price : Nat} {x : FE2} (h : Success L (group price) c x t) :
    c.k + 8 ≤ c.pi.size ∧
    (digestBytes c.st ++ (c.pending ++ c.pi.extract c.k (c.k+8)),t.st) ∈ L ∧
    ticket t.st < fee price ∧ fieldOf t.st = x.toE2 ∧
    t.pi = c.pi ∧ t.k = c.k+8 ∧ t.pending = .empty := by
  obtain ⟨b,u,d,hb,hd,pass,eq⟩ := group_success h
  obtain ⟨hn,rfl,_,rfl⟩ := take_ok hb
  obtain ⟨mem,rfl⟩ := advance_ok hd
  exact ⟨hn,mem,pass,eq,rfl,rfl,rfl⟩

def seedPrice : Layer → Nat | .first => 33597 | .middle => 1666 | .last => 33

def seedQuery (c : Cursor) :=
  digestBytes c.st ++ ((c.pending ++ c.pi.extract c.k (c.k+32)) ++ c.pi.extract (c.k+32) (c.k+40))

theorem seed_logged {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (seed l) c initial t) :
    c.k + 40 ≤ c.pi.size ∧ ∃ i : Nat, ∃ d, L[i]? = some (seedQuery c,d) ∧ ticket d < fee (seedPrice l) := by
  unfold seed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,_⟩ := success_bind h
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨hn,mem,pass,_⟩ := group_ok hz
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨by simpa only [Nat.add_assoc] using hn,i,v.st,?_,?_⟩
  · simpa only [seedQuery,Nat.add_assoc] using hi
  · cases l <;> exact pass

def seedRoot (c : Cursor) : Digest :=
  Vector.ofFn fun i => (c.pi.extract c.k (c.k+32))[i.val]!

theorem seed_root {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (seed l) c initial t) : initial.1 = seedRoot c := by
  unfold seed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨ss,v,_,h⟩ := success_bind h
  have eq := (take_ok hcap).2.1
  change some (some ((Vector.ofFn fun i : Fin 32 => cap[i.val]!),ss),v) = some (some initial,t) at h
  have e := Option.some.inj (congrArg Prod.fst (Option.some.inj h))
  exact (congrArg Prod.fst e).symm.trans (by rw [eq]; rfl)

theorem seed_cutoff {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (seed l) c initial t) (ha : Anchored L c.st)
    (hu : (L.map Prod.fst).Nodup) :
    initial.1 = seedRoot c ∧ Chain L (seedQuery c) ∧ c.k + 40 ≤ c.pi.size ∧
    ∃ i : Fin L.length, L[i.val].1 = seedQuery c ∧ ticket L[i.val].2 < fee (seedPrice l) ∧
      ∀ j : Fin L.length, L[j.val].1 = seedQuery c → j = i := by
  obtain ⟨hn,i,d,hi,hp⟩ := seed_logged h
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨seed_root h,ha.extend _,hn,⟨i,lt⟩,congrArg Prod.fst e,?_,?_⟩
  · simpa only [e] using hp
  · intro j hj
    have eq : (L.map Prod.fst)[j.val]'(by simp) = (L.map Prod.fst)[i]'(by simpa using lt) := by
      simpa only [List.getElem_map,e] using hj
    exact Fin.ext (hu.getElem_inj_iff.mp eq)

end Packed674.Wire

end ScopePackedSeed

section ScopePackedScanLive




namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Balanced Lvm6.Balanced.DomainLog
open Layer Adaptive.DensePruning
open scoped Classical
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3}

-- Only the presence flags need initialization. Stale data limbs are harmless.
theorem scan_exact (r : Reader c π L) (hp : π.size < 2^64) (hd : (L.map Prod.fst).Nodup)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (clear : ∀ g < groups k.val, rd s.M (DomainLog.slot k.val g + 4) = 0) (j : Position k) :
    DomainLog.point (semXIR (extractorInput c π L).toArray (scan k.val) s).M k.val j.val =
      ((tree k).point j.val).runLog L := by
  have hi : (tree k).idx = k.val := by fin_cases k <;> decide
  have hj : j.val < (tree k).count := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
  have hg : j.val/4 < groups k.val := by
    have := j.isLt
    fin_cases k <;> simp [domainSize,groups] at * <;> omega
  rw [← Layer.extract_point c π L r.dom.hq r.dom.ht hp hd (tree k) j.val hj,hi,
    point_spec c π L r.dom.hq r.dom.ht hp hd k.isLt hg]
  unfold DomainLog.point
  rw [scan_sem c π L r.dom.hq r.dom.ht hp s hs hz k.isLt hg (by decide : 4 < 5),
    scan_sem c π L r.dom.hq r.dom.ht hp s hs hz k.isLt hg (by omega : j.val%4 < 5),
    fold_lookup _ _ _ _ hd,fold_lookup _ _ _ _ hd,clear _ hg]
  cases lookup L k.val (j.val/4) <;> simp [show j.val%4 ≠ 4 by omega]

theorem scan_live {book : Log → Ledger} {vk : Digest} (live : LiveTranscript book L vk c π)
    (r : Reader c π L) (hp : π.size < 2^64) :
    ∃ x : ∀ l, Position l → Word, (∀ l, ¬ Repeats 16 (x l)) ∧ (∀ l, ¬ MarkedFamily (x l)) ∧
      ∀ (l : Fin 3) (s : St), Inv s.M → XB.mem6B ≤ s.M.size →
      (∀ g < groups l.val, rd s.M (DomainLog.slot l.val g + 4) = 0) →
      ∀ M : Mem, (∀ j : Position l, DomainLog.point M l.val j.val =
        DomainLog.point (semXIR (extractorInput c π L).toArray (scan l.val) s).M l.val j.val) →
      ∀ j : Position l, ∀ z, DomainLog.point M l.val j.val = some z → z = (x l j).toNat := by
  obtain ⟨x,hr,hm,read,_⟩ := live.domain
  refine ⟨x,hr,hm,?_⟩
  intro l s hs hz clear M keep j z h
  rw [keep j,scan_exact r hp live.unique s hs hz clear] at h
  exact (read (tree l) l (by fin_cases l <;> decide) j z h).symm

end Packed674.Machine

end ScopePackedScanLive

section ScopePackedExtPasses


-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open LeanVM.Parameters Lvm6.Subfield32.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000

/-- The subfield basis changes the initial row. Each later step uses
the same vanishing-polynomial recurrence as the reference table. -/
def subfieldRow (n : Nat) : Nat → List K
  | 0 => (List.range n).map basisVec
  | i+1 => QC.wStep i (subfieldRow n i)

theorem subfieldRow_length (n : Nat) : ∀ i, (subfieldRow n i).length = n
  | 0 => by simp [subfieldRow]
  | i+1 => by simp [subfieldRow,QC.wStep,subfieldRow_length n i]

theorem subfieldRow_getD (n : Nat) : ∀ i, i ≤ n → ∀ j < n,
    (subfieldRow n i).getD j 0 = vanishingAt i (basisVec j)
  | 0, _, j, hj => by
    rw [subfieldRow,QC.getD_map_lt _ _ 0 _ (by simpa using hj),
      ← eval_vanishing,vanishing_zero,Polynomial.eval_X]
    simp [List.getD_eq_getElem?_getD,hj]
  | i+1, hi, j, hj => by
    rw [subfieldRow,QC.wStep,QC.getD_map_lt _ _ 0 _ (by rw [subfieldRow_length]; exact hj),
      QC.wMul,subfieldRow_getD n i (by omega) j hj,subfieldRow_getD n i (by omega) i (by omega),
      vanishingAt_succ]
    ring

/-- Advance both the values on the basis vectors and the coefficients of
the sparse polynomial. Each step reads the preceding rows only once. -/
def factorRows (n : Nat) : Nat → List K × List K
  | 0 => (subfieldRow n 0, (List.range n).map fun d => if d = 0 then 1 else 0)
  | v+1 =>
    let rows := factorRows n v
    let r := rows.1.getD v 0
    (QC.wStep v rows.1, (List.range n).map fun d =>
      rows.2.getD d 0 * r + if d = 0 then 0 else (rows.2.getD (d-1) 0)^2)

theorem factorRows_spec (n v : Nat) (hv : v ≤ n) :
    (factorRows n v).1 = subfieldRow n v ∧
    ∀ d < n, (factorRows n v).2.getD d 0 = weight v d := by
  induction v with
  | zero =>
    refine ⟨rfl,fun d hd => ?_⟩
    simp [factorRows,weight,List.getD_eq_getElem?_getD,hd]
  | succ v ih =>
    obtain ⟨hr,hc⟩ := ih (by omega)
    rw [factorRows]
    dsimp only
    rw [hr,subfieldRow_getD n v (by omega) v (by omega)]
    refine ⟨rfl,fun d hd => ?_⟩
    rw [QC.getD_map_lt _ _ 0 _ (by simpa using hd),
      show (List.range n).getD d 0 = d by simp [List.getD_eq_getElem?_getD,hd],
      hc d hd,hc (d-1) (by omega),weight,root]

/-- At most 17 entries per row for all passes used by the extractor. -/
def fastFactor (v d : Nat) : K :=
  let rows := factorRows (max v d + 1) v
  rows.2.getD d 0 * (rows.1.getD v 0)⁻¹

theorem fastFactor_eq (v d : Nat) : fastFactor v d = factor v d := by
  obtain ⟨hr,hc⟩ := factorRows_spec (max v d + 1) v (by omega)
  unfold fastFactor
  dsimp only
  rw [hr,hc d (by omega),subfieldRow_getD _ v (by omega) v (by omega),factor,root]

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters BinaryField
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000


/-- The first pass copies the low half into an empty window. Subsequent
passes add the high half shifted by each power of two in the sparse basis. -/
def passes (v : Nat) : Nat → XIR
  | 0 => shiftRun 0 0 (2*2^v) 1
  | n+1 => .seq (passes v n) (shiftRun (2*2^v) (2*2^n) (2*2^v) (fastFactor v n))

theorem passes_static (v n : Nat) (hv : v < 17) :
    WF (passes v n) ∧ NoLoopT (passes v n) ∧ hasOut (passes v n) = false ∧
    sizeIR (passes v n) = 54+55*n ∧
    (∀ t, cost (passes v n) t = 18+35*(2*2^v)+n*(19+35*(2*2^v))) ∧
    ∀ z, 193 < z → ¬ Writes (passes v n) z := by
  have hb : 2*2^v < 2^64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hv.le
    omega
  induction n with
  | zero =>
    simpa [passes] using shiftRun_static 0 0 (2*2^v) 1 hb
  | succ n ih =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := ih
    obtain ⟨aw,al,ao,az,ac,af⟩ := shiftRun_static (2*2^v) (2*2^n) (2*2^v) (fastFactor v n) hb
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,fun z hz => not_or.mpr ⟨hf z hz,af z hz⟩⟩
    · simp [passes,hasOut,ho,ao]
    · rw [passes,sizeIR,hz,az]; omega
    · intro t; rw [passes,cost,hc,ac,Nat.succ_mul n]; omega

structure BlockState (M : Mem) (p q v : Nat) (lo hi : Nat → E2) (n : Nat) (s : St) : Prop where
  inv : Inv s.M
  state : MergeState s.M q v lo hi n
  keep : ∀ z, 193 < z → (z < q ∨ q+2*2^(v+1) ≤ z) → rd s.M z = rd M z

theorem block_init (v : Nat) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {p q : Nat} (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q)
    (win : Windows p q (2*2^(v+1))) (lo hi : Nat → E2)
    (read : ∀ i < 2^v, rdE2 s.M (p+2*i) = lo i)
    (empty : ∀ i < 2*2^(v+1), rd s.M (q+i) = 0) :
    BlockState s.M p q v lo hi 0 (semXIR I (passes v 0) s) := by
  obtain ⟨hl,hr,bp,bq,sep⟩ := win
  have pow : 2^(v+1) = 2^v*2 := pow_succ _ _
  have rg : 193 < regs := by decide
  have h := shiftRun_sem 0 0 (2*2^v) 1 I s hs hz hp hq
    ⟨hl,hr,by omega,by omega,by omega⟩
  let t := semXIR I (passes v 0) s
  have cell (i : Nat) (hi' : i < 2*2^v) : rdK t.M (q+i) = rdK s.M (p+i) := by
    refine (h.out i hi').trans ?_
    simp only [Nat.add_zero,mul_one]
    rw [Lvm.X.rdK,empty i (by omega)]
    exact zero_add _
  refine ⟨h.inv,MergeState.zero ?_,fun z he ho => h.keep z he (by omega)⟩
  intro i hi'
  split
  · rw [← read i (by omega)]
    unfold Lvm6.X.rdE2
    rw [Nat.add_assoc q,Nat.add_assoc p,cell _ (by omega),cell _ (by omega)]
  · unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [passes,Nat.add_assoc q,h.keep _ (by omega) (.inr (by omega)),h.keep _ (by omega) (.inr (by omega)),
      empty _ (by omega),empty _ (by omega)]
    rfl

theorem passes_sem (v : Nat) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {p q : Nat} (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q)
    (win : Windows p q (2*2^(v+1))) (lo hi : Nat → E2)
    (read : ∀ i < 2^v, rdE2 s.M (p+2*i) = lo i)
    (upper : ∀ i < 2^v, rdE2 s.M (p+2*2^v+2*i) = hi i)
    (empty : ∀ i < 2*2^(v+1), rd s.M (q+i) = 0) (n : Nat) (hn : n ≤ v+1) :
    BlockState s.M p q v lo hi n (semXIR I (passes v n) s) := by
  induction n with
  | zero => exact block_init v I s hs hz hp hq win lo hi read empty
  | succ n ih =>
    let u := semXIR I (passes v n) s
    have h := ih (by omega)
    obtain ⟨hl,hr,bp,bq,sep⟩ := win
    have pow : 2^(v+1) = 2^v*2 := pow_succ _ _
    have rg : 196 < regs := by decide
    have off := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ v by omega)
    have size : u.M.size = s.M.size := size_sem ..
    have shift := shiftRun_sem (2*2^v) (2*2^n) (2*2^v) (factor v n) I u h.inv (size.symm ▸ hz)
      ((h.keep 195 (by decide) (.inl (by omega))).trans hp)
      ((h.keep 196 (by decide) (.inl (by omega))).trans hq)
      ⟨by omega,by omega,by omega,by omega,by omega⟩
    rw [passes,semXIR_seq,fastFactor_eq]
    refine ⟨shift.inv,h.state.step (src := p) ?_ ⟨shift.out,fun z he _ ho => shift.keep z (by omega) ho⟩,?_⟩
    · intro i hi'
      rw [← upper i hi']
      unfold Lvm6.X.rdE2 Lvm.X.rdK
      rw [h.keep _ (by omega) (by omega),h.keep _ (by omega) (by omega)]
    · intro z he ho
      exact (shift.keep z he (by omega)).trans (h.keep z he ho)
end Lvm6.Balanced.Basis

end ScopePackedExtPasses

section ScopePackedExtChildren


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.NodeB LeanVM.Parameters
open Transfer
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

-- The two children occupy physical q32 blocks 58..61. Decoding the
-- first four fold bits gives lane 10..13 and inner index 4*j+3.
def childColumn (i : Nat) : Layout :=
  ⟨Basis.slot 0 (20+i/2)+3, XB.tBA + i/4*32768 + i%4, 4, 4, 8192, i%2 == 1⟩

def install := many childColumn 16

theorem child_valid : Valid childColumn 16 8192 := by
  constructor
  · intro i hi
    constructor <;> norm_num [childColumn,origin,Transfer.address,Basis.slot,Basis.dim,Basis.bits,Basis.buffer,
      XB.mem6B,XB.tBA,regs] <;> omega
  · intro i _; rfl
  · intro i hi j hj k hk l hl
    norm_num [childColumn,Transfer.address,origin,Basis.slot,Basis.dim,Basis.bits,Basis.buffer,XB.tBA]
    omega
  · intro i hi j hj k hk l hl
    simp only [Transfer.address,childColumn]; omega

theorem install_static (t : Nat) :
    WF install ∧ NoLoopT install ∧ hasOut install = false ∧
      sizeIR install ≤ 786 ∧ cost install t ≤ 4194834 :=
  many_static child_valid (by decide) t 16 le_rfl

-- It is enough to reconstruct one K word per adjacent q32 pair.
-- The output routine combines the pair as lo + g*hi.
def padded (q : Stack) : Stack :=
  fun i => if i%2 = 0 then unpackStack32 q (i/2) else 0

theorem padded_unpack (q : Stack) : unpackStack32 (padded q) = unpackStack32 q := by
  funext i
  change padded q (2*i) + LeanVM.Parameters.g * padded q (2*i+1) = _
  rw [padded,ite_eq_left (by omega),padded,ite_eq_right (by omega),
    show 2*i/2 = i by omega,mul_zero,add_zero]

theorem padded_wit (q : Stack) (h : Hdr) : witOfB h (padded q) = witOfB h q := by
  simp only [witOfB,childB0,childB1,wsB0,wsB1,sigB0,sigB1,padded_unpack]

def ChildData (q : Stack) (M : Mem) :=
  ∀ i < 8, ∀ j < 8192,
    rdK M (Basis.slot 0 (20+i)+(4*j+3)) =
      unpackStack32 q (29*32768 + i/2*16384 + 2*j + i%2)

theorem install_sem (q : Stack) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (data : ChildData q s.M) :
    let t := semXIR I install s
    X.Inv t.M ∧ XB.HeapHoldsB t.M (padded q) := by
  obtain ⟨hi,out,_⟩ := many_sem child_valid I s hs hz 16 le_rfl
  refine ⟨hi,?_⟩
  intro w lo high
  unfold XB.halfStrideB at lo high
  let i := 4 * (w / 32768 - 58) + w % 4
  let j := w % 32768 / 4
  have b : i < 16 := by unfold i; omega
  have c : j < 8192 := by unfold j; omega
  have eq : colB6 + w = Transfer.address (childColumn i) j := by
    rw [Transfer.address,childColumn,XB.tBA_eq]
    dsimp only [i,j,XB.halfStrideB]; omega
  rw [install,eq,out i b j c]
  simp only [value,childColumn,origin,beq_iff_eq,stW,padded]
  have ix : i%2 = w%2 := by unfold i; omega
  by_cases even : w%2 = 0
  · rw [ite_eq_right (show ¬i%2 = 1 by omega),ite_eq_left even]
    have h := data (i/2) (by omega) j c
    rw [show 29*32768 + i/2/2*16384 + 2*j + i/2%2 = w/2 by unfold i j; omega,
      show 4*j+3 = 3+4*j by omega,← Nat.add_assoc] at h
    rw [← h]
    rfl
  · rw [ite_eq_left (show i%2 = 1 by omega),ite_eq_right even]
    rfl

end Packed674.Machine

end ScopePackedExtChildren

section ScopePackedExtChainTab



namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 20000

abbrev Span := Nat × Nat

def draws (a n k : Nat) : List Span := (a,n) :: List.replicate k (a+n,0)

def four (a : Nat) : List Span :=
  draws a 168 5 ++ draws (a+168) 200 4 ++ draws (a+368) 216 3 ++ draws (a+584) 232 1

def bridge (a extra rows : Nat) : List Span :=
  draws a 104 29 ++ [(a+104,96)] ++ draws (a+200) 8 extra ++ [(a+208,rows+8)]

def frontSpans := msgsAux [] Front.schedule 976 96

def initialSpans : List Span := [(0,0),(0,840)] ++ draws 840 40 29

def schedule : List Span := initialSpans ++ frontSpans ++ [(7360,56)] ++
  four 7416 ++ bridge 8232 2 4096 ++ four 12544 ++ bridge 13360 2 3072 ++ four 16648

def validSpan (m : Span) : Prop := m.1 % 8 = 0 ∧ m.2 % 8 = 0 ∧ m.1+m.2 ≤ 18264
instance (m : Span) : Decidable (validSpan m) := by unfold validSpan; infer_instance

theorem lengths : frontSpans.length = 179 ∧ schedule.length = 333 := by decide +kernel
theorem aligned : schedule.all (fun m => decide (validSpan m)) := by decide +kernel

attribute [local irreducible] schedule

def span (p : Nat) := schedule.getD p (0,0)

theorem span_valid (p : Nat) : validSpan (span p) := by
  unfold span
  by_cases h : p < schedule.length
  · rw [List.getD_eq_getElem _ _ h]
    exact of_decide_eq_true (List.all_eq_true.mp aligned _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

def piece (v : Proof) (m : Span) := v.extract m.1 (m.1+m.2)

def target (v : Proof) (p : Nat) (st : Digest) :=
  if p = 0 then V.q0Q else digestBytes st ++ piece v (span p)

def replayEntry (p : Nat) : List Word :=
  [toWord (32+(span p).2),toWord (5+(span p).1/8),0,0]

def replayTab : List Word := (List.range 334).flatMap replayEntry

theorem replayEntry_length (p : Nat) : (replayEntry p).length = 4 := rfl

theorem replayTab_length : replayTab.length = 1336 := by
  have h : ∀ n : Nat, ((List.range n).flatMap replayEntry).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [replayEntry_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_comm _ _
  exact h 334

theorem replayTab_spec (c : Digest) (v : Proof) (L : Log) (hv : 18264 ≤ v.size) :
    TabW (crTape c v L) (target v) 333 replayTab := by
  refine ⟨replayTab_length,fun p hp hpN => ?_⟩
  have addr := getD_flatMap4 replayEntry replayEntry_length 334 p 1 (by omega) (by decide)
  change replayTab.getD (4*p+1) 0 = toWord (5 + (span p).1 / 8) at addr
  obtain ⟨a,b,e⟩ := span_valid p
  rw [addr, toNat_toWord (by omega)]
  refine ⟨by omega, fun hlt st => ?_⟩
  have len := getD_flatMap4 replayEntry replayEntry_length 334 p 0 (by omega) (by decide)
  change replayTab.getD (4*p) 0 = toWord (32 + (span p).2) at len
  have sz : (target v p st).size = 32 + (span p).2 := by
    rw [target, ite_eq_right hp.ne', ByteArray.size_append,
      show (digestBytes st).size = 32 from st.size_toArray,piece,extract_size v (e.trans hv)]
  rw [len,sz]
  refine ⟨rfl, by omega,fun j hj => ?_⟩
  rw [target,ite_eq_right hp.ne',ByteArray.data_append,Array.toList_append,
    show (digestBytes st).data.toList = st.toList from rfl,packBytes_appendK _ _ (k := 4) (by simp)]
  split_ifs with h4
  · rfl
  · have eq : piece v (span p) =
        v.extract (8*((span p).1/8)) (8*((span p).1/8)+8*((span p).2/8)) := by
      unfold piece; congr 1 <;> omega
    rw [crTape,getD_toArray,Nat.add_assoc,tape_getD_proof c v L (by omega),
      ← List.getD_eq_getElem _ 0,eq,extract_words v (by omega) (by omega)]

end Packed674.Machine.Chain

end ScopePackedExtChainTab
