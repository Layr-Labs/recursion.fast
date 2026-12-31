import Lvm6UnifiedPot
import PackedBundle0308

section ScopePackedRecovery

namespace Lvm6.Balanced

open Finset Polynomial LeanVM.Protocol.Whir.AffineCombiner
open scoped Classical

variable {F : Type} [Field F] {ρ J : Type}

structure Sample (F : Type) (ρ : Type) [Field F] where
  z : F
  u : F
  target : F
  advice : F
  read : (ρ → F[X]) →ₗ[F] F
  shift : ∀ p, read (fun i ↦ X * p i) = z * read p

def Valid (s : Sample F ρ) (p : (ρ → F[X]) × (ρ → F[X])) : Prop :=
  s.read p.2 + s.u * s.read p.1 = s.target

def After (s : Sample F ρ) (p : (ρ → F[X]) × (ρ → F[X])) (t : F × F) : Prop :=
  s.read (fun r ↦ p.2 r + lin t.1 t.2 * p.1 r) =
    s.target + (t.1 + t.2 * s.z - s.u) * s.advice

variable [Fintype F]

theorem false_update_le (s : Sample F ρ) (p : (ρ → F[X]) × (ρ → F[X]))
    (h : ¬ Valid s p) :
    (univ.filter (After s p)).card ≤ Fintype.card F := by
  rw [← card_univ]
  refine card_le_card_of_injOn Prod.snd (fun _ _ ↦ mem_univ _) ?_
  intro a ha b hb he
  have ea := (mem_filter.mp ha).2
  have eb := (mem_filter.mp hb).2
  unfold After at ea eb
  rw [map_fold, s.shift, he] at ea
  rw [map_fold, s.shift] at eb
  have hz : (a.1 - b.1) * (s.read p.1 - s.advice) = 0 := by
    linear_combination ea - eb
  rcases mul_eq_zero.mp hz with hx | hx
  · exact Prod.ext (sub_eq_zero.mp hx) he
  · exfalso
    apply h
    unfold Valid
    rw [← sub_eq_zero.mp hx] at eb
    linear_combination eb

theorem stack_le (pairs : Finset ((ρ → F[X]) × (ρ → F[X]))) (samples : J → Sample F ρ)
    (L R : (ρ → F[X]) →ₗ[F] F) (c u v x y : F)
    (bad : ∀ p ∈ pairs, ¬ (L p.1 + R p.2 = c ∧ ∀ j, Valid (samples j) p)) :
    (univ.filter fun t : F × F ↦ ∃ p ∈ pairs,
      ClaimHolds L R t.1 t.2 c u v x y (fun r ↦ p.2 r + lin t.1 t.2 * p.1 r) ∧
      ∀ j, After (samples j) p t).card ≤ pairs.card * (2 * Fintype.card F) := by
  let pass := fun p : (ρ → F[X]) × (ρ → F[X]) ↦ univ.filter fun t : F × F ↦
    ClaimHolds L R t.1 t.2 c u v x y (fun r ↦ p.2 r + lin t.1 t.2 * p.1 r) ∧
    ∀ j, After (samples j) p t
  refine le_trans (card_le_card (t := pairs.biUnion pass) ?_) ?_
  · intro t ht
    obtain ⟨p,hp,h⟩ := (mem_filter.mp ht).2
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  refine card_biUnion_le_card_mul _ _ _ ?_
  intro p hp
  by_cases hc : L p.1 + R p.2 = c
  · obtain ⟨j,hj⟩ := not_forall.mp (fun h ↦ bad p hp ⟨hc,h⟩)
    have hsub : pass p ⊆ univ.filter (After (samples j) p) := by
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2.2 j⟩
    exact (card_le_card hsub).trans ((false_update_le _ _ hj).trans (by omega))
  refine le_trans (card_le_card ?_) (card_quad_zero_le (L p.2 - u)
    ((L p.1 + R p.2 - L p.2) - (c - u)) ((R p.1 - L p.1) - v)
    (L (fun r ↦ X * p.1 r) - x)
    ((R (fun r ↦ X * p.1 r) - L (fun r ↦ X * p.1 r)) - (y - x)) ?_)
  · intro t ht
    have hh := (mem_filter.mp ht).2.1
    simp only [ClaimHolds, map_fold] at hh
    exact mem_filter.mpr ⟨mem_univ _,by linear_combination hh⟩
  · rintro ⟨ha,hb,-,-,-⟩
    apply hc
    linear_combination hb + ha

end Lvm6.Balanced

namespace Lvm6.Balanced
open Polynomial Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner
variable {F : Type} [Field F] {m : ℕ}

/-- A tensor check over the remaining lane variables, with a univariate
evaluation on each lane. The low lane has weight u and the high lane one. -/
noncomputable def tensor (z : F) : {m : ℕ} → (Fin m → F) → (Tup F m →ₗ[F] F)
  | 0, _ => {
      toFun := fun p ↦ (p Fin.elim0).eval z
      map_add' := by intros; simp
      map_smul' := by intros; simp [smul_eq_C_mul] }
  | m + 1, us =>
    let next := tensor z (Fin.tail us)
    let half := fun b : Bool ↦ (show Tup F (m+1) →ₗ[F] Tup F m from {
      toFun := fun p v ↦ p (Fin.cons b v)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl })
    next.comp (half true) + us 0 • next.comp (half false)

theorem tensor_shift (z : F) (us : Fin m → F) (p : Tup F m) :
    tensor z us (fun i ↦ X * p i) = z * tensor z us p := by
  induction m with
  | zero => simp [tensor]
  | succ m ih =>
    simp only [tensor, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
    rw [ih (Fin.tail us) (fun i ↦ p (Fin.cons true i)),
        ih (Fin.tail us) (fun i ↦ p (Fin.cons false i))]
    ring

noncomputable def live (z u target advice : F) (us : Fin m → F) : Sample F (Fin m → Bool) :=
  ⟨z,u,target,advice,tensor z us,tensor_shift z us⟩

end Lvm6.Balanced

namespace Lvm6.Balanced
open Finset Polynomial Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ} {J : Type}

def Incoming (s : J → Sample F (Fin m → Bool)) (P : Tup F (m+1)) : Prop :=
  ∀ j, Valid (s j) ((fun r ↦ P (Fin.cons false r)), (fun r ↦ P (Fin.cons true r)))

def Updated (s : J → Sample F (Fin m → Bool)) (t : F × F) (P : Tup F m) : Prop :=
  ∀ j, (s j).read P = (s j).target + (t.1 + t.2 * (s j).z - (s j).u) * (s j).advice

end Lvm6.Balanced

/-! A counting bound for uniform 64-bit domain points sampled with replacement.
A witness gives r distinct repeated positions, each with a smaller equal mate.
Overwrite the repeats with r freely chosen symbols. The two index arrays and
this modified word recover the original by induction on position. -/
namespace Lvm6.Balanced
open scoped Classical
variable {n r : ℕ} {S : Type}

def Repeats (r : ℕ) (w : Fin n → S) : Prop :=
  ∃ a b : Fin r → Fin n, Function.Injective a ∧ ∀ i, b i < a i ∧ w (a i) = w (b i)

noncomputable def overwrite (a : Fin r → Fin n) (w : Fin n → S) (v : Fin r → S)
    (j : Fin n) : S :=
  if h : ∃ i, a i = j then v h.choose else w j

theorem recover {a b : Fin r → Fin n} {w w' : Fin n → S} {v v' : Fin r → S}
    (hi : Function.Injective a)
    (h : ∀ i, b i < a i ∧ w (a i) = w (b i))
    (h' : ∀ i, b i < a i ∧ w' (a i) = w' (b i))
    (e : overwrite a w v = overwrite a w' v') : w = w' ∧ v = v' := by
  constructor
  · funext j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases hj : ∃ i, a i = j
      · obtain ⟨i,rfl⟩ := hj
        exact (h i).2.trans ((ih (b i) (h i).1).trans (h' i).2.symm)
      · simpa only [overwrite, dite_eq_right hj] using congrFun e j
  · funext i
    have hj : ∃ k, a k = a i := ⟨i,rfl⟩
    simpa only [overwrite, dite_eq_left hj, hi hj.choose_spec] using congrFun e (a i)

theorem repeat_count (n r : ℕ) (S : Type) [Fintype S] :
    Fintype.card {w : Fin n → S // Repeats r w} * Fintype.card S ^ r ≤
      n ^ r * n ^ r * Fintype.card S ^ n := by
  let Bad := {w : Fin n → S // Repeats r w}
  have hw (w : Bad) := w.property
  unfold Repeats at hw
  choose a b hi he using hw
  let enc : Bad × (Fin r → S) → ((Fin r → Fin n) × (Fin r → Fin n)) × (Fin n → S) :=
    fun p ↦ ((a p.1,b p.1), overwrite (a p.1) p.1.val p.2)
  have hinj : Function.Injective enc := by
    rintro ⟨w,v⟩ ⟨w',v'⟩ h
    simp only [enc, Prod.mk.injEq] at h
    obtain ⟨⟨ha,hb⟩,eq⟩ := h
    have h' := he w'
    rw [← ha, ← hb] at h'
    rw [← ha] at eq
    obtain ⟨e₁,e₂⟩ := recover (hi w) (he w) h' eq
    exact Prod.ext (Subtype.ext e₁) e₂
  simpa only [Bad,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective enc hinj

theorem repeat_16 (n : ℕ) (hn : n ≤ 2^23) (S : Type) [Fintype S]
    (hs : Fintype.card S = 2^64) :
    Fintype.card {w : Fin n → S // Repeats 16 w} * 2^288 ≤ Fintype.card S ^ n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^736 by positivity)
  rw [Nat.mul_assoc, show (2:ℕ)^288 * 2^736 = Fintype.card S ^ 16 by rw [hs, ← pow_add, ← pow_mul]]
  apply (repeat_count n 16 S).trans
  rw [Nat.mul_comm (Fintype.card S ^ n)]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Nat.pow_le_pow_left hn 16)
    (Nat.pow_le_pow_left hn 16)).trans (by rw [← pow_mul, ← pow_add]))

noncomputable def redundant (w : Fin n → S) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∃ j, j < i ∧ w i = w j

theorem redundant_bound (w : Fin n → S) (h : ¬ Repeats 16 w) :
    (redundant w).card ≤ 15 := by
  by_contra! hlarge
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 16) ≤ Fintype.card ↥(redundant w) by simp only [Fintype.card_fin,Fintype.card_coe]; omega)
  have ex (i : Fin 16) := (Finset.mem_filter.mp (a i).property).2
  choose b hb using ex
  exact h ⟨fun i ↦ (a i).val,b,fun _ _ he ↦ a.injective (Subtype.ext he),hb⟩

theorem representative_inj (w : Fin n → S) :
    Set.InjOn w {i | i ∉ redundant w} := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,h,he.symm⟩))
  · exact h
  · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,h,he⟩))

theorem agreement_allowance (w : Fin n → S) (h : ¬ Repeats 16 w)
    (matchesAt : Finset (Fin n)) :
    matchesAt.card ≤ (matchesAt \ redundant w).card + 15 := by
  have hc := Finset.card_le_card (show matchesAt ⊆
      (matchesAt \ redundant w) ∪ redundant w from by
    intro i hi
    by_cases hr : i ∈ redundant w
    · exact Finset.mem_union_right _ hr
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hr⟩))
  exact hc.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (redundant_bound w h) _))

end Lvm6.Balanced
namespace Lvm6.Balanced.Locate
open Finset Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {F : Type*} [Field F] {n m : Nat} (dom : Fin n ↪ F)

/-- As the affine descent is unwound, each lift can invalidate one
additional position in the final agreement set, jointly across all lanes. -/
theorem one_more {S R : Finset (Fin n)} {r d : Nat} (prior : (S \ R).card ≤ r)
    {Q : Wd F n (m+1)} {T : Tup F (m+1)} (near : NearT dom Q d R T) :
    (S \ agree dom T Q).card ≤ r+1 := by
  classical
  let lost := R.filter fun x => ∃ v, (T v).eval (dom x) ≠ Q v x
  have sub : S \ agree dom T Q ⊆ (S \ R) ∪ lost := by
    intro x hx
    obtain ⟨hs,ha⟩ := mem_sdiff.mp hx
    by_cases h : x ∈ R
    · apply mem_union_right
      exact mem_filter.mpr ⟨h, not_forall.mp (mt (mem_agree dom T Q x).mpr ha)⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hs,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add prior near.2))

/-- The selected positions need not be random. Any subset of the
folded agreement set retains the same absolute error budget. -/
theorem descend {S : Finset (Fin n)} {r d A : Nat} (Q : Wd F n (m+1))
    (a b : F) (B : Tup F (m+1) → Prop) (U : Tup F m)
    (miss : (S \ agree dom U (foldQ dom a b Q)).card ≤ r)
    (good : ¬ pullT dom Q A d a b B U) :
    ∃ T : Tup F (m+1), DegLE d T ∧ (S \ agree dom T Q).card ≤ r+1 ∧ ¬ B T := by
  classical
  simp only [pullT, not_forall] at good
  obtain ⟨_,T,near,h⟩ := good
  exact ⟨T,near.1,one_more dom miss near,h⟩

/-- A nonzero error locator and bounded numerators need only satisfy
the key equations on the selected sites. -/
structure Fits {ι : Type*} (S : Finset (Fin n)) (Q : ι → Fin n → F)
    (r d : Nat) (E : F[X]) (N : ι → F[X]) : Prop where
  nz : E ≠ 0
  deg : E.natDegree ≤ r
  num : ∀ i, (N i).natDegree ≤ d+r
  eqn : ∀ x ∈ S, ∀ i, (N i).eval (dom x) = E.eval (dom x) * Q i x

variable {ι : Type*} [Fintype ι] {S : Finset (Fin n)} {Q : ι → Fin n → F}
    {T : ι → F[X]} {r d : Nat}

/-- Induction invariant for the reverse pass. Only the bad-descent
predicate is pulled through the folds. Sample constraints are checked
separately by the forward soundness proof. -/
def Lift {l : Nat} (base : Wd F n l) (d : Nat) (B : Tup F l → Prop)
    (Q : Wd F n m) (P : Tup F m → Prop) (j : Nat) : Prop :=
  ∀ (U : Tup F m) (S : Finset (Fin n)) (e : Nat), DegLE d U →
    (S \ agree dom U Q).card ≤ e → ¬ P U →
    ∃ T : Tup F l, DegLE d T ∧ (S \ agree dom T base).card ≤ e+j ∧ ¬ B T

theorem lift_start (base : Wd F n m) (d : Nat) (B : Tup F m → Prop) :
    Lift dom base d B base B 0 :=
  fun U _ _ hd h hB => ⟨U,hd,h,hB⟩

theorem lift_step {l j : Nat} {base : Wd F n l} {B : Tup F l → Prop}
    {current : Wd F n (m+1)} {P : Tup F (m+1) → Prop}
    (prev : Lift dom base d B current P j) (A : Nat) (a b : F) :
    Lift dom base d B (foldQ dom a b current) (pullT dom current A d a b P) (j+1) := by
  intro U points errs _ miss good
  obtain ⟨V,hv,hv',hp⟩ := descend dom current a b P U miss good
  obtain ⟨T,ht,ht',hb⟩ := prev V points (errs+1) hv hv' hp
  exact ⟨T,ht,ht'.trans (by omega),hb⟩

end Lvm6.Balanced.Locate
namespace Lvm6.Balanced.Solver
open Finset Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 320000
noncomputable section

/-- Two polynomial pairs suffice to interpolate a single received lane.
The shift d accounts for the desired quotient degree. -/
structure Row (F : Type*) [Field F] where
  num : F[X]
  den : F[X]
  w : Nat

variable {F : Type*} [Field F]

def Bounded (d : Nat) (u : Row F) : Prop :=
  u.num.natDegree ≤ u.w ∧ (u.den ≠ 0 → d + u.den.natDegree ≤ u.w)

def residual (u : Row F) (x y : F) := u.num.eval x - u.den.eval x * y
def det (u v : Row F) := u.num * v.den - u.den * v.num

def shift (x : F) (u : Row F) : Row F :=
  ⟨(X-C x)*u.num,(X-C x)*u.den,u.w+1⟩

def combine (a b : F) (u v : Row F) : Row F :=
  ⟨C a*v.num - C b*u.num,C a*v.den - C b*u.den,v.w⟩

theorem shift_bound {d : Nat} {u : Row F} (h : Bounded d u) (x : F) :
    Bounded d (shift x u) := by
  obtain ⟨hn,he⟩ := h
  have small : ∀ p : F[X], ((X-C x)*p).natDegree ≤ 1 + p.natDegree := fun p =>
    natDegree_mul_le.trans (by rw [natDegree_X_sub_C])
  refine ⟨(small _).trans (by dsimp [shift]; omega),?_⟩
  simp only [shift]
  intro nz
  have := he (right_ne_zero_of_mul nz)
  have := small u.den
  omega

theorem combine_bound {d : Nat} {u v : Row F} (hu : Bounded d u) (hv : Bounded d v)
    (hw : u.w ≤ v.w) (a b : F) : Bounded d (combine a b u v) := by
  have lin (p q : F[X]) :
      (C a*p-C b*q).natDegree ≤ max p.natDegree q.natDegree :=
    (natDegree_sub_le _ _).trans (max_le_max (natDegree_C_mul_le _ _) (natDegree_C_mul_le _ _))
  refine ⟨(lin _ _).trans (max_le hv.1 (hu.1.trans hw)),?_⟩
  simp only [combine]
  intro hn
  by_cases hv0 : v.den = 0
  · have hu0 : u.den ≠ 0 := by intro e; simp [hv0,e] at hn
    have hh := hu.2 hu0
    have h := lin v.den u.den
    rw [hv0,natDegree_zero,max_eq_right (Nat.zero_le _)] at h
    rw [hv0]; omega
  · by_cases hu0 : u.den = 0
    · have h := lin v.den u.den
      rw [hu0,natDegree_zero,max_eq_left (Nat.zero_le _)] at h
      rw [hu0]
      exact (Nat.add_le_add_left h _).trans (hv.2 hv0)
    · have h := lin v.den u.den
      have := hu.2 hu0
      have := hv.2 hv0
      omega

theorem shift_eval (u : Row F) (x z t : F) :
    residual (shift x u) z t = (z-x) * residual u z t := by
  simp [residual,shift]; ring

theorem combine_eval (u v : Row F) (a b z t : F) :
    residual (combine a b u v) z t = a * residual v z t - b * residual u z t := by
  simp [residual,combine]; ring

theorem shift_det (u v : Row F) (x : F) :
    det (shift x u) v = (X-C x)*det u v := by
  simp only [shift,det]; ring

theorem combine_det (u v : Row F) (a b : F) :
    det u (combine a b u v) = C a * det u v := by
  simp only [combine,det]; ring

abbrev Pair (K : Type*) [Field K] := Row K × Row K
def initialPair (d : Nat) : Pair F := (⟨1,0,0⟩,⟨0,1,d⟩)

/-- Each step raises at most one weight. When both discrepancies are
nonzero the pivot is the lower-weight row. No inversion is needed. -/
def step [DecidableEq F] (u v : Row F) (x y : F) : Pair F :=
  let a := residual u x y
  let b := residual v x y
  if a = 0 then
    if b = 0 then (u,v) else (shift x v,u)
  else if b = 0 then (shift x u,v)
  else if u.w ≤ v.w then (shift x u,combine a b u v)
  else (shift x v,combine b a v u)

structure Valid (d k : Nat) (p : Pair F) : Prop where
  left : Bounded d p.1
  right : Bounded d p.2
  weight : p.1.w + p.2.w ≤ d + k
  independent : det p.1 p.2 ≠ 0

def Holds (p : Pair F) (x y : F) : Prop :=
  residual p.1 x y = 0 ∧ residual p.2 x y = 0

theorem init_valid (d : Nat) : Valid d 0 (initialPair d : Pair F) := by
  constructor <;> simp [initialPair,Bounded,det]

theorem det_swap {u v : Row F} (h : det u v ≠ 0) : det v u ≠ 0 := by
  rw [show det v u = -det u v by unfold det; ring]
  exact neg_ne_zero.mpr h

variable [DecidableEq F]

theorem valid_step {u v : Row F} {d k : Nat} (h : Valid d k (u,v)) (x y : F) :
    Valid d (k+1) (step u v x y) := by
  obtain ⟨hl,hr,hw,hi⟩ := h
  dsimp only at hl hr hw hi
  have hn := X_sub_C_ne_zero x
  have hs := det_swap hi
  unfold step
  dsimp only
  split
  · split
    · exact ⟨hl,hr,by dsimp only; omega,hi⟩
    · refine ⟨shift_bound hr x,hl,by simp only [shift]; omega,?_⟩
      rw [shift_det]; exact mul_ne_zero hn hs
  · rename_i ha
    split
    · refine ⟨shift_bound hl x,hr,by simp only [shift]; omega,?_⟩
      rw [shift_det]; exact mul_ne_zero hn hi
    · rename_i hb
      split
      · rename_i huv
        refine ⟨shift_bound hl x,combine_bound hl hr huv _ _,by simp only [shift,combine]; omega,?_⟩
        rw [shift_det,combine_det]
        exact mul_ne_zero hn (mul_ne_zero (C_ne_zero.mpr ha) hi)
      · rename_i hvu
        refine ⟨shift_bound hr x,combine_bound hr hl (by omega) _ _,by simp only [shift,combine]; omega,?_⟩
        rw [shift_det,combine_det]
        exact mul_ne_zero hn (mul_ne_zero (C_ne_zero.mpr hb) hs)

theorem step_new (u v : Row F) (x y : F) : Holds (step u v x y) x y := by
  simp only [step,Holds]
  split_ifs <;> simp_all [shift_eval,combine_eval,mul_comm]

theorem step_old (u v : Row F) (x y z t : F) (h : Holds (u,v) z t) :
    Holds (step u v x y) z t := by
  obtain ⟨hu,hv⟩ := h
  simp only [step,Holds]
  split_ifs <;> simp [shift_eval,combine_eval,hu,hv]

variable {n : Nat} (dom : Fin n ↪ F) (q : Fin n → F)

def run (d : Nat) (xs : List (Fin n)) : Pair F :=
  xs.foldl (fun p i => step p.1 p.2 (dom i) (q i)) (initialPair d)

theorem run_spec (d : Nat) (xs : List (Fin n)) :
    Valid d xs.length (run dom q d xs) ∧ ∀ i ∈ xs, Holds (run dom q d xs) (dom i) (q i) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨init_valid d,by simp⟩
  | append_singleton ys j ih =>
    rw [show run dom q d (ys ++ [j]) = step (run dom q d ys).1 (run dom q d ys).2 (dom j) (q j)
          by simp [run,List.foldl_append],List.length_append,List.length_singleton]
    refine ⟨valid_step ih.1 _ _,?_⟩
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact step_old _ _ _ _ _ _ (ih.2 i h)
    · rw [List.mem_singleton.mp h]
      exact step_new _ _ _ _

def pick (p : Pair F) := if p.1.w ≤ p.2.w then p.1 else p.2

omit [DecidableEq F] in
theorem pick_spec {d k r : Nat} {p : Pair F} (h : Valid d k p) (hk : k ≤ d+2*r+1) :
    Bounded d (pick p) ∧ (pick p).w ≤ d+r ∧
    ((pick p).den = 0 → (pick p).num ≠ 0) ∧
    ∀ x y, Holds p x y → residual (pick p) x y = 0 := by
  obtain ⟨hl,hr,hw,hi⟩ := h
  unfold pick
  split
  · exact ⟨hl,by omega,fun he hn => hi (by simp [det,he,hn]),fun _ _ h => h.1⟩
  · exact ⟨hr,by omega,fun he hn => hi (by simp [det,he,hn]),fun _ _ h => h.2⟩

/-- At the frozen sample count the lighter row cannot have denominator
zero. Otherwise its numerator has more distinct roots than its degree. -/
theorem solves {d r : Nat} (xs : List (Fin n)) (hd : xs.Nodup) (hc : xs.length = d+2*r+1) :
    let u := pick (run dom q d xs)
    Locate.Fits dom xs.toFinset (fun _ : Unit => q) r d u.den (fun _ => u.num) := by
  let u := pick (run dom q d xs)
  obtain ⟨h,hh⟩ := run_spec dom q d xs
  obtain ⟨hb,hw,hn,hr⟩ := pick_spec (r := r) h hc.le
  have eqn (i : Fin n) (hi : i ∈ xs.toFinset) :
      u.num.eval (dom i) = u.den.eval (dom i) * q i :=
    sub_eq_zero.mp (hr _ _ (hh i (List.mem_toFinset.mp hi)))
  have small : u.num.natDegree ≤ d+r := hb.1.trans hw
  have nz : u.den ≠ 0 := by
    intro he
    have hh := card_filter_eval_eq_zero_le dom (hn he) xs.toFinset (fun i hi => by
      change u.num.eval (dom i) = 0
      rw [eqn i hi,he,eval_zero,zero_mul])
    rw [List.toFinset_card_of_nodup hd,hc] at hh
    change d+2*r+1 ≤ u.num.natDegree at hh
    omega
  exact ⟨nz,Nat.le_of_add_le_add_left ((hb.2 nz).trans hw),fun _ => small,
    fun i hi _ => eqn i hi⟩

variable {ι : Type*} [Fintype ι] {d r : Nat} {T : ι → F[X]} {Q : ι → Fin n → F}

section Components
variable {E : Type*} [Field E] (embed : F →+* E) (proj : E →+ F)

/-- Coordinates in a fixed base-field basis commute with evaluation at
embedded base points. The coordinate projection need only be linear. -/
def component (p : E[X]) : F[X] :=
  ∑ i ∈ Finset.range (p.natDegree+1), C (proj (p.coeff i)) * X^i

omit [DecidableEq F] in
theorem component_coeff (p : E[X]) (k : Nat) :
    (component proj p).coeff k = proj (p.coeff k) := by
  rw [component,finsetSum_coeff]
  by_cases hk : k < p.natDegree+1
  · simp [hk]
  · have h : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hk,h]

omit [DecidableEq F] in
theorem component_deg (p : E[X]) : (component proj p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [component_coeff,coeff_eq_zero_of_natDegree_lt hi,map_zero]

omit [DecidableEq F] in
theorem component_eval (linear : ∀ a b, proj (a * embed b) = proj a * b)
    (p : E[X]) (x : F) : (component proj p).eval x = proj (p.eval (embed x)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (component_deg proj p)),eval_eq_sum_range,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [component_coeff,← map_pow,linear]

end Components
end
end Lvm6.Balanced.Solver

namespace Lvm6.Balanced.Select
open Finset
set_option autoImplicit false
variable {n : ℕ} {S : Type} [DecidableEq S] (w : Fin n → S)

/-- Scan only matching rows. Keep the first occurrence of each coordinate.
The accumulator is in reverse encounter order. -/
def scan (acc : List (Fin n)) : List (Fin n) → List (Fin n)
  | [] => acc
  | i :: xs => scan (if w i ∈ acc.map w then acc else i :: acc) xs

theorem scan_spec (xs acc : List (Fin n)) (ha : (acc.map w).Nodup) :
    ((scan w acc xs).map w).Nodup ∧
    (∀ i ∈ scan w acc xs, i ∈ acc ∨ i ∈ xs) ∧
    (∀ i, i ∈ acc ∨ i ∈ xs → w i ∈ (scan w acc xs).map w) := by
  induction xs generalizing acc with
  | nil => simp [scan,ha]; exact fun i hi => ⟨i,hi,rfl⟩
  | cons i xs ih =>
    rw [scan]
    split
    next h =>
      obtain ⟨hd,hsub,hall⟩ := ih acc ha
      refine ⟨hd,fun j hj => ?_,fun j hj => ?_⟩
      · specialize hsub j hj
        simp only [List.mem_cons]
        tauto
      · simp only [List.mem_cons] at hj
        rcases hj with hj|rfl|hj
        · exact hall _ (.inl hj)
        · obtain ⟨k,hk,eq⟩ := List.mem_map.mp h
          rw [← eq]
          exact hall _ (.inl hk)
        · exact hall _ (.inr hj)
    next h =>
      obtain ⟨hd,hsub,hall⟩ := ih (i :: acc) (by simp [h,ha])
      refine ⟨hd,fun j hj => ?_,fun j hj => hall j ?_⟩
      · specialize hsub j hj
        simp only [List.mem_cons] at *
        tauto
      · simp only [List.mem_cons] at *
        tauto

def pick (ok : Fin n → Bool) (xs : List (Fin n)) (k : ℕ) :=
  (scan w [] (xs.filter ok)).reverse.take k

theorem pick_spec (ok : Fin n → Bool) (xs : List (Fin n)) (k : ℕ)
    (enough : k ≤ ((xs.filter ok).toFinset.image w).card) :
    ((pick w ok xs k).map w).Nodup ∧ (pick w ok xs k).length = k ∧
      ∀ i ∈ pick w ok xs k, i ∈ xs ∧ ok i = true := by
  obtain ⟨hd,hsub,hall⟩ := scan_spec w (xs.filter ok) [] (by simp)
  have hc := Finset.card_le_card (show (xs.filter ok).toFinset.image w ⊆
      ((scan w [] (xs.filter ok)).map w).toFinset by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (hall i (.inr (List.mem_toFinset.mp hi))))
  rw [List.toFinset_card_of_nodup hd,List.length_map] at hc
  unfold pick
  refine ⟨?_,?_,fun i hi => ?_⟩
  · rw [List.map_take,List.map_reverse]
    exact (List.nodup_reverse.mpr hd).take
  · rw [List.length_take,List.length_reverse,min_eq_left (enough.trans hc)]
  · exact List.mem_filter.mp ((hsub i (List.mem_reverse.mp
      (List.mem_of_mem_take hi))).resolve_left (by simp))

theorem enough_visible (ok : Fin n → Bool) (xs : List (Fin n)) (k b : ℕ)
    (h : ¬ Repeats 16 w) (A : Finset (Fin n))
    (miss : (A \ (xs.filter ok).toFinset).card ≤ b) (size : k + 15 + b ≤ A.card) :
    k ≤ ((xs.filter ok).toFinset.image w).card := by
  let V := (xs.filter ok).toFinset
  have ha := agreement_allowance w h V
  have hi : Set.InjOn w ↑(V \ redundant w) := fun _ hx _ hy =>
    representative_inj w (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2
  have hc := Finset.card_le_card (Finset.image_mono
    (show V \ redundant w ⊆ V from Finset.sdiff_subset) (f := w))
  rw [Finset.card_image_of_injOn hi] at hc
  have hl := Finset.card_le_card (show A ⊆ (A \ V) ∪ V by
    intro i hi
    by_cases hv : i ∈ V
    · exact Finset.mem_union_right _ hv
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hv⟩))
  have hu := hl.trans (Finset.card_union_le _ _)
  change (A \ V).card ≤ b at miss
  change k ≤ (V.image w).card
  omega

/-- Reindex by selected positions so the decoder gets an embedding even
when some physical positions have identical domain values. -/
def points (xs : List (Fin n)) (h : (xs.map w).Nodup) : Fin xs.length ↪ S where
  toFun i := w (xs.get i)
  inj' := by
    intro i j he
    have eq := List.nodup_iff_injective_get.mp h
      (a₁ := ⟨i.val,by simp⟩) (a₂ := ⟨j.val,by simp⟩) (by simpa using he)
    exact Fin.ext (congrArg (@Fin.val (xs.map w).length) eq)

open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {F : Type} [Field F] [DecidableEq F] {ι : Type} [Fintype ι]

end Lvm6.Balanced.Select

namespace Packed674.Recovery
open Lvm6.Balanced LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Finset

def degree (i : Fin 3) : Nat := if i = 0 then 32773 else if i = 1 then 2051 else 131
def quota (i : Fin 3) : Nat := if i = 0 then 32782 else if i = 1 then 2060 else 140

theorem quota_eq (i : Fin 3) : quota i = degree i + 2 * 4 + 1 := by
  fin_cases i <;> decide

end Packed674.Recovery

end ScopePackedRecovery

section ScopePackedPotential

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal
open Classical
noncomputable section

def clean (f : Log → ℝ≥0) (L : Log) : ℝ≥0 := if FullBad L then 0 else f L

-- A terminal potential may spend the entire 1895 units precisely when
-- this query cannot introduce an inner node for any oracle answer.
def Quiet (L : Log) (q : ByteArray) : Prop :=
  ∀ a I, ¬ IsNode4 (L ++ [(q,a)]) L.length I

def joint (f : Log → ℝ≥0) (L : Log) : ℝ≥0 :=
  if FullBad L then 1 else f L + sumT4Opt L

theorem joint_small {f : Log → ℝ≥0} {L : Log} (h : joint f L < 1) :
    ¬ FullBad L ∧ f L < 1 ∧ μI_inner4 L < 1 := by
  unfold joint at h
  split at h
  · exact absurd h (lt_irrefl _)
  next hf =>
    refine ⟨hf,lt_of_le_of_lt le_self_add h,?_⟩
    unfold μI_inner4 Transcript.potential
    rw [ite_eq_right (not_fullBad4_of_not_fullBad hf)]
    exact lt_of_le_of_lt le_add_self h

end
end Packed674.Machine

end ScopePackedPotential
