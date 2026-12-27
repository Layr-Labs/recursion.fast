import PackedInner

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

theorem honest_update (s : Sample F ρ) (p : (ρ → F[X]) × (ρ → F[X]))
    (h : Valid s p) (ha : s.advice = s.read p.1) (t : F × F) : After s p t := by
  unfold After
  rw [map_fold, s.shift, ha, ← show _ = s.target from h]
  ring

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

theorem tensor_join (z u : F) (us : Fin m → F) (P G : Tup F m) :
    tensor z (Fin.cons u us) (joinT P G) = tensor z us G + u * tensor z us P := by
  simp [tensor, LinearMap.comp_apply, joinT]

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

theorem tensor_update (z u : F) (us : Fin m → F) (P G : Tup F m) (a b : F) :
    tensor z us (fun r ↦ G r + lin a b * P r) =
    tensor z (Fin.cons u us) (joinT P G) + (a + b*z - u) * tensor z us P := by
  rw [map_fold, tensor_shift, tensor_join]
  ring

end Lvm6.Balanced

namespace Lvm6.Balanced
open Finset Polynomial Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ} {J : Type}

def Incoming (s : J → Sample F (Fin m → Bool)) (P : Tup F (m+1)) : Prop :=
  ∀ j, Valid (s j) ((fun r ↦ P (Fin.cons false r)), (fun r ↦ P (Fin.cons true r)))

def Updated (s : J → Sample F (Fin m → Bool)) (t : F × F) (P : Tup F m) : Prop :=
  ∀ j, (s j).read P = (s j).target + (t.1 + t.2 * (s j).z - (s j).u) * (s j).advice

/-- Descent for one checked round. Only the size of the predecessor list and
the number of challenges without a checked lift enter the bound. -/
theorem descent (dom : Fin n ↪ F) (Q : Wd F n (m+1)) (W : Tup F (m+1) →ₗ[F] F)
    (s : J → Sample F (Fin m → Bool)) (B : Tup F (m+1) → Prop)
    (σ u v x y : F) (A d : ℕ) (pairs : Finset (Tup F m × Tup F m)) (exc : Finset (F × F))
    (near : ∀ p ∈ pairs, DegLE d (joinT p.1 p.2) ∧
      A-1 ≤ (agree dom (joinT p.1 p.2) Q).card)
    (lift : ∀ t ∉ exc, ∀ P : Tup F m, DegLE d P →
      A ≤ (agree dom P (foldQ dom t.1 t.2 Q)).card → Updated s t P →
      ∃ p ∈ pairs, NearT dom Q d (agree dom P (foldQ dom t.1 t.2 Q)) (joinT p.1 p.2) ∧
        P = fun r ↦ p.2 r + lin t.1 t.2 * p.1 r)
    (hv : TViol dom Q W σ (A-1) d (fun P ↦ B P ∧ Incoming s P)) :
    (univ.filter fun t : F × F ↦ ¬ TViol dom (foldQ dom t.1 t.2 Q) (foldFn W t.1)
      (foldClaim σ t.1 t.2 u v x y) A d
      (fun P ↦ pullT dom Q A d t.1 t.2 B P ∧ Updated s t P)).card ≤
        exc.card + pairs.card * (2 * Fintype.card F) := by
  let eligible := pairs.filter fun p ↦ B (joinT p.1 p.2)
  have bound := stack_le eligible s (W ∘ₗ inlT) (W ∘ₗ inrT) σ u v x y (by
    intro p hp h
    obtain ⟨hmem,hB⟩ := mem_filter.mp hp
    obtain ⟨hd,ha⟩ := near p hmem
    apply hv _ hd ha ⟨hB,?_⟩
    · rw [map_joinT]
      exact h.1
    · simpa only [Incoming, joinT_false, joinT_true] using h.2)
  refine le_trans (card_le_card ?_) ((card_union_le exc _).trans
    (Nat.add_le_add_left (bound.trans (Nat.mul_le_mul_right _ (card_filter_le _ _))) _))
  intro t ht
  by_cases he : t ∈ exc
  · exact mem_union_left _ he
  have hh := (mem_filter.mp ht).2
  simp only [TViol, not_forall, not_not, exists_prop] at hh
  obtain ⟨P,hd,ha,⟨hpull,hs⟩,hc⟩ := hh
  obtain ⟨p,hp,hn,heq⟩ := lift t he P hd ha hs
  have hB := hpull ha _ hn
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,p,mem_filter.mpr ⟨hp,hB⟩,?_,?_⟩)
  · rw [← heq, ClaimHolds, ← foldClaim, ← hc, foldFn_apply]
    rfl
  · rw [heq] at hs
    exact hs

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

-- A repeat always names a strictly earlier mate. Store the pair in either
-- order and also recover one free bit per repeat from the order. This works
-- without any restriction on whether different pairs share an index.
def mateOrder (x y : Fin n) (d : Bool) :=
  if d then (x,y) else (y,x)

theorem mateOrder_inj {x y u v : Fin n} {a b : Bool}
    (hxy : y < x) (huv : v < u)
    (e : mateOrder x y a = mateOrder u v b) : x = u ∧ y = v ∧ a = b := by
  cases a <;> cases b <;> simp [mateOrder] at e ⊢ <;> omega

theorem ordered_count (n r : ℕ) (S : Type) [Fintype S] :
    Fintype.card {w : Fin n → S // Repeats r w} * Fintype.card S ^ r * 2^r ≤
      (n*n) ^ r * Fintype.card S ^ n := by
  let Bad := {w : Fin n → S // Repeats r w}
  have hw (w : Bad) := w.property
  unfold Repeats at hw
  choose a b hi he using hw
  let enc : (Bad × (Fin r → S)) × (Fin r → Bool) →
      (Fin r → Fin n × Fin n) × (Fin n → S) :=
    fun p ↦ (fun i => mateOrder (a p.1.1 i) (b p.1.1 i) (p.2 i),
      overwrite (a p.1.1) p.1.1.val p.1.2)
  have hinj : Function.Injective enc := by
    rintro ⟨⟨w,v⟩,d⟩ ⟨⟨w',v'⟩,d'⟩ h
    simp only [enc, Prod.mk.injEq] at h
    have e (i : Fin r) := mateOrder_inj (he w i).1 (he w' i).1 (congrFun h.1 i)
    have ha := funext fun i => (e i).1
    have hb := funext fun i => (e i).2.1
    have hd := funext fun i => (e i).2.2
    have h' := he w'
    have eq := h.2
    rw [← ha,← hb] at h'
    rw [← ha] at eq
    obtain ⟨e₁,e₂⟩ := recover (hi w) (he w) h' eq
    exact Prod.ext (Prod.ext (Subtype.ext e₁) e₂) hd
  simpa only [Bad,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
    Fintype.card_le_of_injective enc hinj

theorem ordered_scale (n r : Nat) (hn : n ≤ 2^24) (S : Type) [Fintype S]
    (hs : Fintype.card S = 2^64) :
    Fintype.card {w : Fin n → S // Repeats r w} * 2^(17*r) ≤ Fintype.card S ^ n := by
  have hn' : n*n ≤ 2^48 :=
    (Nat.mul_le_mul hn hn).trans (by decide)
  have ex : (2:Nat)^(17*r) * 2^(48*r) = Fintype.card S ^ r * 2^r := by
    rw [hs,← pow_add,← pow_mul,← pow_add,show 17*r+48*r = 64*r+r by omega]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:Nat)^(48*r) by positivity)
  rw [Nat.mul_assoc,ex,← Nat.mul_assoc]
  apply (ordered_count n r S).trans
  rw [Nat.mul_comm (Fintype.card S ^ n),pow_mul 2 48]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn' r)



set_option exponentiation.threshold 4096 in
-- For the sixteen-repeat event we can also change the order of the
-- distinct repeated positions. The overwritten word recovers the
-- original word. Its chosen witness then recovers the permutation.
theorem permuted_count (n r : ℕ) (S : Type) [Fintype S] :
    Fintype.card {w : Fin n → S // Repeats r w} * Fintype.card S ^ r * 2^r *
      Nat.factorial r ≤ (n*n)^r * Fintype.card S^n := by
  let Bad := {w : Fin n → S // Repeats r w}
  have hw (w : Bad) := w.property
  unfold Repeats at hw
  choose a b hi he using hw
  let enc : ((Bad × (Fin r → S)) × (Fin r → Bool)) × Equiv.Perm (Fin r) →
      (Fin r → Fin n × Fin n) × (Fin n → S) :=
    fun ⟨⟨⟨w,v⟩,d⟩,σ⟩ ↦
      (fun i => mateOrder (a w (σ i)) (b w (σ i)) (d i), overwrite (a w ∘ σ) w.val v)
  have hinj : Function.Injective enc := by
    rintro ⟨⟨⟨w,v⟩,d⟩,σ⟩ ⟨⟨⟨w',v'⟩,d'⟩,τ⟩ h
    simp only [enc,Prod.mk.injEq] at h
    have e (i : Fin r) := mateOrder_inj (he w (σ i)).1 (he w' (τ i)).1 (congrFun h.1 i)
    have ha : a w ∘ σ = a w' ∘ τ := funext fun i => (e i).1
    have hb : b w ∘ σ = b w' ∘ τ := funext fun i => (e i).2.1
    have hd := funext fun i => (e i).2.2
    have h' : ∀ i, (b w' ∘ τ) i < (a w' ∘ τ) i ∧ w'.val ((a w' ∘ τ) i) = w'.val ((b w' ∘ τ) i) :=
      fun i => he w' (τ i)
    have eq := h.2
    rw [← ha,← hb] at h'
    rw [← ha] at eq
    obtain ⟨e₁,e₂⟩ := recover ((hi w).comp σ.injective) (b := b w ∘ σ)
      (fun i => he w (σ i)) h' eq
    have ew : w = w' := Subtype.ext e₁
    subst w'
    have es : σ = τ := Equiv.ext fun i => hi w (congrFun ha i)
    exact Prod.ext (Prod.ext (Prod.ext rfl e₂) hd) es
  simpa only [Bad,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_perm] using Fintype.card_le_of_injective enc hinj

theorem repeat_16 (n : ℕ) (hn : n ≤ 2^24) (S : Type) [Fintype S]
    (hs : Fintype.card S = 2^64) :
    Fintype.card {w : Fin n → S // Repeats 16 w} * 2^288 ≤ Fintype.card S ^ n := by
  have hn' : n*n ≤ 2^48 := (Nat.mul_le_mul hn hn).trans (by decide)
  have ex : (2:Nat)^288 * (2^48)^16 ≤ Fintype.card S ^ 16 * 2^16 * Nat.factorial 16 := by
    rw [hs]; decide
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ((2:Nat)^48)^16 by positivity)
  rw [Nat.mul_assoc]
  apply (Nat.mul_le_mul_left _ ex).trans
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  apply (permuted_count n 16 S).trans
  rw [Nat.mul_comm (Fintype.card S ^ n)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn' 16)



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

theorem locator_exists (hd : DegLE d T) (miss : (S \ agree dom T Q).card ≤ r) :
    ∃ E N, Fits dom S Q r d E N := by
  classical
  let bad := S \ agree dom T Q
  let E : F[X] := ∏ x ∈ bad, (X - C (dom x))
  have ne : E ≠ 0 := prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have small : E.natDegree ≤ r := by
    unfold E
    apply le_trans (natDegree_prod_le _ _)
    simpa [bad] using miss
  refine ⟨E, fun i => E * T i, ne,small,?_,?_⟩
  · intro i
    exact natDegree_mul_le.trans ((Nat.add_le_add small (hd i)).trans (by omega))
  · intro x hx i
    rw [eval_mul]
    by_cases h : x ∈ agree dom T Q
    · rw [(mem_agree dom T Q x).mp h i]
    · have hzero : E.eval (dom x) = 0 := by
        unfold E
        rw [eval_prod]
        exact prod_eq_zero (mem_sdiff.mpr ⟨hx,h⟩) (by simp)
      rw [hzero,zero_mul,zero_mul]

theorem exact_recovery (hd : DegLE d T) (miss : (S \ agree dom T Q).card ≤ r)
    (enough : d+2*r < S.card) {E : F[X]} {N : ι → F[X]} (f : Fits dom S Q r d E N)
    (i : ι) : N i / E = T i := by
  classical
  have ident : N i = T i * E := by
    by_contra hn
    have rd : (N i - T i * E).natDegree ≤ d+r :=
      (natDegree_sub_le _ _).trans (max_le (f.num i) (natDegree_mul_le.trans (Nat.add_le_add (hd i) f.deg)))
    have bound := card_filter_eval_eq_zero_le dom (sub_ne_zero.mpr hn)
      (S ∩ agree dom T Q) (by
        intro x hx
        obtain ⟨hS,hQ⟩ := mem_inter.mp hx
        rw [eval_sub,eval_mul,f.eqn x hS i,(mem_agree dom T Q x).mp hQ i,mul_comm,sub_self])
    have split := card_sdiff_add_card_inter S (agree dom T Q)
    omega
  rw [ident,mul_div_cancel_right₀ _ f.nz]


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

/-- Only use the chosen lanes in the linear system. No agreement loss
is charged for projecting the tuple, even if the lane map repeats. -/
theorem selected {κ : Type*} [Fintype κ] (lanes : κ → ι)
    (hd : DegLE d T) (miss : (S \ agree dom T Q).card ≤ r)
    (enough : d+2*r < S.card) :
    (∃ E N, Fits dom S (Q ∘ lanes) r d E N) ∧
    ∀ E N, Fits dom S (Q ∘ lanes) r d E N → ∀ i, N i / E = T (lanes i) := by
  have hd' : DegLE d (T ∘ lanes) := fun i => hd (lanes i)
  have miss' : (S \ agree dom (T ∘ lanes) (Q ∘ lanes)).card ≤ r := by
    refine le_trans (card_le_card ?_) miss
    intro x hx
    obtain ⟨hs,hx⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hs, fun h => hx ?_⟩
    exact (mem_agree _ _ _ _).mpr fun i => (mem_agree _ _ _ _).mp h (lanes i)
  exact ⟨locator_exists dom hd' miss',fun _ _ h => exact_recovery dom hd' miss' enough h⟩

/-- Once a folded agreement set has been located, all exact solutions
on sufficiently many of its distinct positions give the same selected
pre-fold polynomials. -/
theorem from_folded {l j : Nat} {base : Wd F n l} {B : Tup F l → Prop}
    {current : Wd F n m} {P : Tup F m → Prop}
    (h : Lift dom base d B current P j) (U : Tup F m) (hd : DegLE d U) (good : ¬ P U)
    (sub : S ⊆ agree dom U current) (many : d+2*j < S.card)
    {κ : Type*} [Fintype κ] (lanes : κ → Fin l → Bool) :
    ∃ T : Tup F l, DegLE d T ∧ ¬ B T ∧
      (∃ E N, Fits dom S (base ∘ lanes) j d E N) ∧
      ∀ E N, Fits dom S (base ∘ lanes) j d E N → ∀ i, N i / E = T (lanes i) := by
  obtain ⟨T,ht,miss,hb⟩ := h U S 0 hd (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp) good
  rw [zero_add] at miss
  exact ⟨T,ht,hb,selected dom lanes ht miss many⟩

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

def decode (d : Nat) (xs : List (Fin n)) : F[X] :=
  let u := pick (run dom q d xs)
  u.num / u.den

variable {ι : Type*} [Fintype ι] {d r : Nat} {T : ι → F[X]} {Q : ι → Fin n → F}

/-- Each lane can use a separate locator. The bad positions can differ
between lanes, and the algorithm never needs to know which they are. -/
theorem decode_lane (xs : List (Fin n)) (hd : xs.Nodup) (hc : xs.length = d+2*r+1)
    (ht : DegLE d T) (miss : (xs.toFinset \ agree dom T Q).card ≤ r) (i : ι) :
    decode dom (Q i) d xs = T i := by
  have many : d+2*r < xs.toFinset.card := by
    rw [List.toFinset_card_of_nodup hd,hc]; omega
  exact (Locate.selected dom (fun _ : Unit => i) ht miss many).2 _ _
    (solves dom (Q i) xs hd hc) ()

theorem decode_folded {l j m : Nat} {base : Wd F n l} {B : Tup F l → Prop}
    {current : Wd F n m} {P : Tup F m → Prop}
    (lift : Locate.Lift dom base d B current P j) (U : Tup F m)
    (hd : DegLE d U) (good : ¬ P U) (xs : List (Fin n)) (unique : xs.Nodup)
    (hc : xs.length = d+2*j+1) (sub : xs.toFinset ⊆ agree dom U current) :
    ∃ T : Tup F l, DegLE d T ∧ ¬ B T ∧
      ∀ i, decode dom (base i) d xs = T i := by
  obtain ⟨T,ht,miss,hb⟩ := lift U xs.toFinset 0 hd
    (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp) good
  rw [zero_add] at miss
  exact ⟨T,ht,hb,decode_lane dom xs unique hc ht miss⟩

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

/-- Recover a base-field component directly from its wire limb, even when
the reverse-fold agreement statement is over the extension field. -/
theorem decode_component (linear : ∀ a b, proj (a * embed b) = proj a * b)
    (xs : List (Fin n)) (hd : xs.Nodup) (hc : xs.length = d+2*r+1)
    (ext : Fin n ↪ E) (hdom : ∀ i, ext i = embed (dom i))
    {P : ι → E[X]} {W : ι → Fin n → E} (ht : DegLE d P)
    (miss : (xs.toFinset \ agree ext P W).card ≤ r) (i : ι) :
    decode dom (fun x => proj (W i x)) d xs = component proj (P i) := by
  classical
  apply decode_lane dom (T := component proj ∘ P) (Q := fun a j => proj (W a j))
    xs hd hc (fun a => (component_deg proj (P a)).trans (ht a)) _ i
  refine le_trans (card_le_card ?_) miss
  intro x hx
  obtain ⟨hs,hx⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hs, fun h => hx ?_⟩
  apply (mem_agree _ _ _ _).mpr
  intro a
  change (component proj (P a)).eval (dom x) = proj (W a x)
  rw [component_eval embed proj linear,← hdom,(mem_agree _ _ _ _).mp h a]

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

theorem decode_selected (x : Fin n → F) (xs : List (Fin n)) (ok : Fin n → Bool)
    (d r : ℕ) (Q : ι → Fin n → F) (T : ι → Polynomial F) (ht : DegLE d T)
    (enough : d+2*r+1 ≤ ((xs.filter ok).toFinset.image x).card) :
    let ys := pick x ok xs (d+2*r+1)
    let dom := points x ys (pick_spec x ok xs _ enough).1
    let received := fun i j => Q i (ys.get j)
    (univ \ agree dom T received).card ≤ r →
    ∀ i, Solver.decode dom (received i) d (List.finRange ys.length) = T i := by
  intro ys dom received miss
  apply Solver.decode_lane dom _ (List.nodup_finRange _) _ ht
  · simpa using miss
  · simpa using (pick_spec x ok xs _ enough).2.1
end Lvm6.Balanced.Select

namespace Packed674.Recovery
open Lvm6.Balanced LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Finset

def degree (i : Fin 3) : Nat := if i = 0 then 32773 else if i = 1 then 2051 else 131
def quota (i : Fin 3) : Nat := if i = 0 then 32782 else if i = 1 then 2060 else 140

theorem quota_eq (i : Fin 3) : quota i = degree i + 2 * 4 + 1 := by
  fin_cases i <;> decide

theorem recover {n : Nat} {F ι : Type} [Field F] [DecidableEq F] [Fintype ι]
    (i : Fin 3) (x : Fin n → F) (xs : List (Fin n)) (ok : Fin n → Bool)
    (Q : ι → Fin n → F) (T : ι → Polynomial F) (ht : DegLE (degree i) T)
    (enough : quota i ≤ ((xs.filter ok).toFinset.image x).card) :
    let ys := Select.pick x ok xs (quota i)
    let dom := Select.points x ys (Select.pick_spec x ok xs _ enough).1
    let received := fun k j => Q k (ys.get j)
    (univ \ agree dom T received).card ≤ 4 →
    ∀ k, Solver.decode dom (received k) (degree i) (List.finRange ys.length) = T k := by
  revert enough
  rw [quota_eq]
  intro enough
  exact Select.decode_selected x xs ok (degree i) 4 Q T ht enough

end Packed674.Recovery

end ScopePackedRecovery

section ScopePackedPotential


namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open Multiproof.TruncatedMerkle (satisfying)
open CombinedCert Lvm.Nb
open scoped NNReal
open Classical
noncomputable section

def clean (f : Log → ℝ≥0) (L : Log) : ℝ≥0 := if FullBad L then 0 else f L

-- A terminal potential may spend the entire 1895 units precisely when
-- this query cannot introduce an inner node for any oracle answer.
def Quiet (L : Log) (q : ByteArray) : Prop :=
  ∀ a I, ¬ IsNode4 (L ++ [(q,a)]) L.length I

structure TerminalLaw (f : Log → ℝ≥0) : Prop where
  empty : f [] = 0
  step : ∀ L q, L.length < logCap → ¬ FullBad L → f L < 1 → q ∉ L.map Prod.fst →
    ∑ a : Digest, clean f (L ++ [(q,a)]) ≤
      (f L + if Quiet L q then ε4_nn else 0) * 2^256

def joint (f : Log → ℝ≥0) (L : Log) : ℝ≥0 :=
  if FullBad L then 1 else f L + sumT4Opt L

theorem joint_small {f : Log → ℝ≥0} {L : Log} (h : joint f L < 1) :
    ¬ FullBad L ∧ f L < 1 ∧ μI_inner4 L < 1 := by
  unfold joint at h
  split at h
  · exact absurd h (lt_irrefl _)
  next hf =>
    refine ⟨hf,lt_of_le_of_lt le_self_add h,?_⟩
    unfold μI_inner4
    rw [ite_eq_right (not_fullBad4_of_not_fullBad hf)]
    exact lt_of_le_of_lt le_add_self h

theorem joint_step {f : Log → ℝ≥0} (law : TerminalLaw f) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (h : joint f L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, joint f (L ++ [(q,a)]) ≤
      (joint f L + (ε4_nn + (fullBadCount : ℝ≥0) / 2^256)) * 2^256 := by
  obtain ⟨hf,ht,_⟩ := joint_small h
  have hb : (∑ a : Digest, if FullBad (L ++ [(q,a)]) then (1 : ℝ≥0) else 0) ≤
      (fullBadCount : ℝ≥0) := by
    rw [Finset.sum_boole]
    exact_mod_cast full_bad_step_frac hf hq hl
  have hi : ∑ a : Digest, clean sumT4Opt (L ++ [(q,a)]) ≤
      (sumT4Opt L + if Quiet L q then 0 else ε4_nn) * 2^256 := by
    split
    · next hu =>
      rw [add_zero]
      calc
        _ ≤ ∑ _ : Digest, sumT4Opt L := by
          refine Finset.sum_le_sum fun a _ => ?_
          unfold clean
          split
          · exact zero_le
          next ha => exact sumT4Opt_le_of_no_new hf ha hq (hu a)
        _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,fintype_card_digest,nsmul_eq_mul,
            Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    · exact sumT4Opt_step L q hf hq
  have eq : ∀ M, joint f M = (if FullBad M then 1 else 0) + clean f M + clean sumT4Opt M := by
    intro M; unfold joint clean; split <;> simp
  simp_rw [eq (L ++ _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine (add_le_add (add_le_add hb (law.step L q hl hf ht hq)) hi).trans ?_
  simp only [joint,ite_eq_right hf,add_mul,div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0)^256 ≠ 0)]
  split <;> exact le_of_eq (by ring)

-- Adapted from #674 ks_of_unified with the WHIR potential removed.
theorem joint_ks {f : Log → ℝ≥0} (law : TerminalLaw f)
    {R : Digest → Wit → Prop} {V' : Digest → Proof → OProg Bool}
    {E' : Digest → Proof → Log → Option Wit} {qV : ℕ}
    (hqV : ∀ H c π, ((V' c π).queries H).length ≤ qV)
    (hfinal : ∀ L c π, L.length ≤ logCap → ¬ BadOff L → joint f L < 1 →
      (V' c π).runLog L = some true → ∃ w, E' c π L = some w ∧ R c w) :
    KS R V' E' ((2 : ℝ≥0)⁻¹ ^ 128) qV := by
  refine ⟨hqV, fun A Q hA hQ => ?_⟩
  set G : OProg (Digest × Proof) := A.bind fun x => (V' x.1 x.2).bind fun _ => .ret x
  set n := Q + qV
  have hG : ∀ H, (G.queries H).length ≤ n := fun H => by
    rw [OProg.queries_bind, OProg.queries_bind, List.length_append, List.length_append]
    simp only [OProg.queries, List.length_nil, add_zero]
    exact Nat.add_le_add (hA H) (hqV H _ _)
  let Win : (Digest × Proof) → Log → Prop := fun x L =>
    (V' x.1 x.2).runLog L = some true ∧ ¬ ∃ w, E' x.1 x.2 L = some w ∧ R x.1 w
  have hsplit : prob Win G [] ≤ prob (fun _ L => BadOff L) G [] +
      prob (fun x L => ¬ BadOff L ∧ Win x L) G [] := by
    refine (prob_mono (fun x L hw => ?_) G []).trans (prob_or_le _ _ G [])
    by_cases ho : BadOff L
    · exact Or.inl ho
    · exact Or.inr ⟨ho, hw⟩
  have h1 : prob (fun _ L => BadOff L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 :=
    prob_badOff_le G n hG hQ
  let kDummy : KState R (fun _ _ => .ret false) (fun _ _ _ => none) ((ε4_nn + (fullBadCount : ℝ≥0) / 2^256)) :=
    { μ := joint f
      empty := by simp [joint, not_fullBad_nil, law.empty, sumT4Opt_nil]
      step := fun L q hl hμ hq => joint_step law L q hl hμ hq
      final := fun _ _ _ _ _ h => by simp [OProg.runLog] at h }
  have h2 : prob (fun x L => ¬ BadOff L ∧ Win x L) G [] ≤ (n : ℝ≥0) * (ε4_nn + (fullBadCount : ℝ≥0) / 2^256) :=
    PaperTheorem.prob_le_of_pot kDummy (fun x L => ¬ BadOff L ∧ Win x L)
      (fun x L ⟨hno, hacc, hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno hlt hacc))
      G n hG hQ
  calc prob Win G []
      ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * (ε4_nn + (fullBadCount : ℝ≥0) / 2^256) := hsplit.trans (add_le_add h1 h2)
    _ ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * (2047 * (2 : ℝ≥0)⁻¹ ^ 139) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ε4_plus_fullBad_le zero_le)
    _ = ((Q : ℝ≥0) + (qV : ℝ≥0)) * (2 : ℝ≥0)⁻¹ ^ 128 := by
        have h2048 : (2 : ℝ≥0)⁻¹ ^ 139 + 2047 * (2 : ℝ≥0)⁻¹ ^ 139 = (2 : ℝ≥0)⁻¹ ^ 128 := by
          rw [← NNReal.coe_inj]; push_cast; norm_num
        rw [← mul_add, h2048]; simp [n]

def TerminalExtraction (terminal : XIR) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c π, L.length ≤ logCap → ¬ BadOff L → ¬ FullBad L → f L < 1 →
    isS π = true → Cert.isB π = true → V.flagB = true →
    (Front.verify vk c π).runLog L = some true →
    ∃ w, Rel (accV succinct vk) c w ∧
      (InDomFinal c π L →
        decodeWit (semXIR (extractorInput c π L).toArray terminal
          (initStFinal (extractorInput c π L))).o.toList = some w)

theorem packed_ks (terminal : XIR) (vk : Digest) {f : Log → ℝ≥0}
    (law : TerminalLaw f) (extract : TerminalExtraction terminal f vk) :
    KS (Rel (accV succinct vk)) (Vwith succinct vk)
      (extractor terminal (accV succinct)) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine joint_ks law ?_ ?_
  · intro H c π
    have h := queries H vk c π
    rw [verifier,VTw.VwithS_eq,VTw.VwithT_eq] at h
    exact h
  intro L c π hl ho hμ hacc
  obtain ⟨hf,ht,hi⟩ := joint_small hμ
  cases hs : isS π
  · obtain ⟨w, hw, hr⟩ := V_W_runLog succinct vk c π hs hacc
    exact ⟨w, by rw [witness_branch _ _ c π L hs, hw], hr⟩
  rw [V_S succinct vk c π hs] at hacc
  cases hb : Cert.isB π
  · rw [inner_unchanged vk c π hb,CombinedWire.VScFinal_notB vk c π hb] at hacc
    exact inner4_branch_extract terminal hl hf hi hs hb hacc
  · unfold succinct at hacc
    rw [ite_eq_left hb] at hacc
    split at hacc
    · next hg =>
      obtain ⟨flag,pos,key,guarded⟩ := hg
      obtain ⟨w,hw,hm⟩ := extract L c π hl ho hf ht hs hb flag (limit_accept L _ _ hacc)
      by_cases hd : InDomFinal c π L
      · refine ⟨w,?_,hw⟩
        rw [extractor,ite_eq_left hs,ite_eq_left hd,
          terminal_den _ _ hs hb pos (lt_of_le_of_lt hd.1 (by unfold outCap; decide))]
        exact hm hd
      · rw [extractor,ite_eq_left hs,ite_eq_right hd,hdrKeyFinal,ite_eq_left hb,key]
        exact search_spec_acc (fun _ _ hp => sFits_accV_final hp) ⟨w,hw⟩
    · simp [OProg.runLog] at hacc

end
end Packed674.Machine

end ScopePackedPotential
