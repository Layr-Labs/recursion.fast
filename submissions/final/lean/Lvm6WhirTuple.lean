-- New for lvm6 (WP W1, first slice). The fold round of the affine WHIR opening against the
-- agreement-set descent invariant, field-generic. Ported from leanVM `formal/lean_vm/LeanVM/Protocol/
-- Whir/Sound/{Tuple,FoldRound,FoldRoundCwyz}.lean` @ fdb317982 (Apache-2.0, see `LICENSE-leanVM`):
-- `TViol`, `foldQ`, `joinT`, `NearT`, `pullT`, `foldEsc` and `card_foldEsc_le` keep leanVM's
-- shape. Changed: the field is any finite field `F` (leanVM: its `E`), and a claim is a linear
-- functional on tuples (leanVM: `tclaim κ Φ`, a weight read through the novel basis's low part),
-- so the module needs neither the novel basis nor multiaffinity; `foldFn` is leanVM's
-- `tclaim_head`/`tclaim_joinT` taken as the definition of the folded weight.
import Lvm6Aff

/-!
# The fold round in descent form (BLUEPRINT T3, W1)

A level's word on `m` lane variables is `Q : (Fin m → Bool) → Fin n → F` over the evaluation
domain `dom : Fin n ↪ F`; a tuple is `U : (Fin m → Bool) → F[X]`; a claim is a pair `(W, σ)`,
`W` a linear functional on tuples.

* `TViol dom Q W σ a d B`: **the descent invariant** (leanVM's `TViol`, Annex B `thm:rbr`
  relativised): every tuple of degree `≤ d` agreeing with `Q` on `≥ a` columns and satisfying `B`
  violates `W U = σ`. With `B` true it is the Annex's invariant; the agreement-set extractor
  takes `B` = "the tuple's descent is bad", so `TViol` is the "`Bad = ∅`" invariant.
* `foldQ dom α β Q`: the affine fold `G + (α + β x) F` of the halves (`F` lanes with first bit
  `0`, `G` with first bit `1`), M1's `foldW`.
* `foldFn W α`: the folded weight `(1 − α) W(·, 0) + α W(0, ·)`; `foldClaim`: the verifier's next
  claim value (the Annex's form, characteristic free).
* `pullT dom Q A d α β B`: `B` pulled back through the fold (leanVM's `pullT`): if `U` agrees with
  the fold on `≥ A` columns, every near tuple (`NearT`, agreement loss one) of that agreement set
  satisfies `B`.
* **`card_foldEsc_le`**: from `TViol` at `A − 1`, at most `nAff + 2 jl n (A − 1) d |F|` pairs
  `(α, β)` break `TViol` at `A` for the fold with `pullT B` (M1's `card_foldBadR_le_nAff`).
* `tupleList`, `card_tupleList_le_jl`: the list and its Johnson count, for the level's tail.
-/

namespace Lvm6.Whir

open Finset Polynomial LeanVM.Protocol.Whir.AffineCombiner

section

variable {F : Type*} [Field F] {n m : ℕ}

/-- The tuples on `m` lane variables. -/
abbrev Tup (F : Type*) [Field F] (m : ℕ) : Type _ := (Fin m → Bool) → F[X]

/-- A word on `m` lane variables over `n` columns. -/
abbrev Wd (F : Type*) (n m : ℕ) : Type _ := (Fin m → Bool) → Fin n → F

/-! ## The invariant -/

/-- **The descent invariant**: every tuple of degree at most `d` agreeing with `Q` on at least
`a` columns and satisfying `B` violates the claim `(W, σ)`. -/
def TViol (dom : Fin n ↪ F) (Q : Wd F n m) (W : Tup F m → F) (σ : F) (a d : ℕ)
    (B : Tup F m → Prop) : Prop :=
  ∀ U : Tup F m, DegLE d U → a ≤ (agree dom U Q).card → B U → W U ≠ σ

/-- A higher threshold, a lower degree and a stronger predicate keep the invariant. -/
theorem TViol.mono {dom : Fin n ↪ F} {Q : Wd F n m} {W : Tup F m → F} {σ : F} {a a' d d' : ℕ}
    {B B' : Tup F m → Prop} (h : TViol dom Q W σ a d B) (ha : a ≤ a') (hd : d' ≤ d)
    (hB : ∀ U, B' U → B U) : TViol dom Q W σ a' d' B' :=
  fun U hU hag hb ↦ h U (fun r ↦ (hU r).trans hd) (ha.trans hag) (hB U hb)

/-! ## The fold -/

/-- **The affine fold**: lane `u` is `G_u + (α + β x) F_u`, `F_u`, `G_u` the lanes `(0, u)`, `(1, u)`. -/
def foldQ (dom : Fin n ↪ F) (α β : F) (Q : Wd F n (m + 1)) : Wd F n m :=
  fun u x ↦ Q (Fin.cons true u) x + (α + β * dom x) * Q (Fin.cons false u) x

/-- The verifier's claim after a fold round: `u₀ + α (σ − u₀) + α² w + β c₀ + α β (c₁ − c₀)`. -/
def foldClaim (σ α β u₀ w c₀ c₁ : F) : F :=
  u₀ + α * (σ - u₀) + α ^ 2 * w + β * c₀ + α * β * (c₁ - c₀)

/-- The tuple with halves `F` and `G`. -/
noncomputable def joinT (P G : Tup F m) : Tup F (m + 1) :=
  fun v ↦ if v 0 then G (Fin.tail v) else P (Fin.tail v)

@[simp] theorem joinT_false (P G : Tup F m) (u : Fin m → Bool) :
    joinT P G (Fin.cons false u) = P u := by simp [joinT]

@[simp] theorem joinT_true (P G : Tup F m) (u : Fin m → Bool) :
    joinT P G (Fin.cons true u) = G u := by simp [joinT]

theorem joinT_add (P G P' G' : Tup F m) : joinT (P + P') (G + G') = joinT P G + joinT P' G' := by
  funext v; simp only [joinT, Pi.add_apply]; split <;> rfl

theorem joinT_smul (c : F) (P G : Tup F m) : joinT (c • P) (c • G) = c • joinT P G := by
  funext v; simp only [joinT, Pi.smul_apply]; split <;> rfl

/-- The left half embedding `P ↦ (P, 0)`. -/
noncomputable def inlT : Tup F m →ₗ[F] Tup F (m + 1) where
  toFun P := joinT P 0
  map_add' P P' := by rw [← joinT_add, add_zero]
  map_smul' c P := by rw [RingHom.id_apply, ← joinT_smul, smul_zero]

/-- The right half embedding `G ↦ (0, G)`. -/
noncomputable def inrT : Tup F m →ₗ[F] Tup F (m + 1) where
  toFun G := joinT 0 G
  map_add' G G' := by rw [← joinT_add, add_zero]
  map_smul' c G := by rw [RingHom.id_apply, ← joinT_smul, smul_zero]

theorem joinT_eq (P G : Tup F m) : joinT P G = inlT P + inrT G := by
  simp only [inlT, inrT, LinearMap.coe_mk, AddHom.coe_mk, ← joinT_add, add_zero, zero_add]

/-- **The folded weight**: `(1 − α) W(·, 0) + α W(0, ·)`. -/
noncomputable def foldFn (W : Tup F (m + 1) →ₗ[F] F) (α : F) : Tup F m →ₗ[F] F :=
  (1 - α) • (W ∘ₗ inlT) + α • (W ∘ₗ inrT)

theorem foldFn_apply (W : Tup F (m + 1) →ₗ[F] F) (α : F) (P : Tup F m) :
    foldFn W α P = (1 - α) * W (inlT P) + α * W (inrT P) := by
  simp [foldFn]

/-- The weight against a joined tuple is the sum of the halves' weights. -/
theorem map_joinT (W : Tup F (m + 1) →ₗ[F] F) (P G : Tup F m) :
    W (joinT P G) = W (inlT P) + W (inrT G) := by
  rw [joinT_eq, map_add]

/-! ## Near tuples and the pull-back -/

section Near

variable (dom : Fin n ↪ F)

theorem degLE_joinT {P G : Tup F m} {d : ℕ} (hF : DegLE d P) (hG : DegLE d G) :
    DegLE d (joinT P G) := fun v ↦ by
  unfold joinT
  split
  · exact hG _
  · exact hF _

theorem forall_cube_succ {P : (Fin (m + 1) → Bool) → Prop} :
    (∀ v, P v) ↔ (∀ u, P (Fin.cons false u)) ∧ ∀ u, P (Fin.cons true u) := by
  refine ⟨fun h ↦ ⟨fun u ↦ h _, fun u ↦ h _⟩, fun h v ↦ ?_⟩
  rw [← Fin.cons_self_tail v]
  cases v 0
  · exact h.1 _
  · exact h.2 _

theorem exists_cube_succ {P : (Fin (m + 1) → Bool) → Prop} :
    (∃ v, P v) ↔ ∃ u, P (Fin.cons false u) ∨ P (Fin.cons true u) := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ hu.elim (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩⟩
  rw [← Fin.cons_self_tail v] at hv
  cases h0 : v 0
  · exact ⟨Fin.tail v, Or.inl (by rwa [h0] at hv)⟩
  · exact ⟨Fin.tail v, Or.inr (by rwa [h0] at hv)⟩

theorem agree_joinT (P G : Tup F m) (Q : Wd F n (m + 1)) :
    agree dom (joinT P G) Q =
      agree dom P (fun u ↦ Q (Fin.cons false u)) ∩ agree dom G (fun u ↦ Q (Fin.cons true u)) := by
  ext x
  simp only [mem_agree, Finset.mem_inter]
  rw [forall_cube_succ]
  simp

open Classical in
/-- **A near tuple** of `Q` on `S`: degree at most `d`, agreeing with `Q` on all of `S` but at
most one column (the agreement loss of `thm:mca-affine`). -/
def NearT (Q : Wd F n (m + 1)) (d : ℕ) (S : Finset (Fin n)) (T : Tup F (m + 1)) : Prop :=
  DegLE d T ∧ (S.filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).card ≤ 1

/-- **The pull-back of `B` through the fold** at threshold `A`. -/
def pullT (Q : Wd F n (m + 1)) (A d : ℕ) (α β : F) (B : Tup F (m + 1) → Prop) :
    Tup F m → Prop :=
  fun U ↦ A ≤ (agree dom U (foldQ dom α β Q)).card →
    ∀ T, NearT dom Q d (agree dom U (foldQ dom α β Q)) T → B T

/-- A near pair of the halves is a near tuple. -/
theorem nearT_joinT {Q : Wd F n (m + 1)} {d : ℕ} {S : Finset (Fin n)} {P G : Tup F m}
    (h : NearPair dom (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u)) d S (P, G)) :
    NearT dom Q d S (joinT P G) := by
  classical
  obtain ⟨hF, hG, hloss⟩ := h
  refine ⟨degLE_joinT hF hG, le_trans (le_of_eq (congrArg Finset.card ?_)) hloss⟩
  ext x
  simp only [Finset.mem_filter, exists_cube_succ, joinT_false, joinT_true]

theorem foldQ_eq (α β : F) (Q : Wd F n (m + 1)) :
    foldQ dom α β Q = foldW dom (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u)) α β :=
  rfl

end Near

/-! ## The round -/

section Round

variable [Fintype F] [DecidableEq F] (dom : Fin n ↪ F)

open Classical in
/-- The pairs `(α, β)` after which the fold escapes the invariant at `(A, d)` with the pulled-back
predicate, for the round's table `u₀ w c₀ c₁`. -/
noncomputable def foldEsc (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (A d : ℕ)
    (B : Tup F (m + 1) → Prop) (u₀ w c₀ c₁ : F) : Finset (F × F) :=
  univ.filter fun t ↦ ¬ TViol dom (foldQ dom t.1 t.2 Q) (foldFn W t.1)
    (foldClaim σ t.1 t.2 u₀ w c₀ c₁) A d (pullT dom Q A d t.1 t.2 B)

/-- **A fold round in descent form** (Annex B `lem:fold-list` with CWYZ26's MCA, leanVM's
`card_foldEsc_le` + `foldRoundBound_of_admissible`): from the invariant at `(A − 1, d)`, every table
leaves at most `nAff + 2 jl n (A − 1) d |F|` escaping pairs `(α, β)`. -/
theorem card_foldEsc_le (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F)
    {A d mm D Bb : ℕ} (hgap : n * d < (A - 1) * (A - 1)) (hadm : Admissible n d A mm D Bb)
    {B : Tup F (m + 1) → Prop} (hv : TViol dom Q W σ (A - 1) d B) (u₀ w c₀ c₁ : F) :
    ((foldEsc dom Q W σ A d B u₀ w c₀ c₁).card : ℚ) ≤
      nAff (Fintype.card F) n d A mm D Bb + 2 * jl n (A - 1) d * (Fintype.card F : ℚ) := by
  classical
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  have h := Lvm6.Aff.card_foldBadR_le_nAff dom (fun u ↦ Q (Fin.cons false u))
    (fun u ↦ Q (Fin.cons true u)) (d := d) (A := A) (m := mm) (D := D) (B := Bb)
    (by rwa [hn]) (by rwa [hn]) (W ∘ₗ inlT) (W ∘ₗ inrT) σ (fun p ↦ B (joinT p.1 p.2))
    (fun p hp hb ↦ by
      rw [mem_pairList] at hp
      have := hv (joinT p.1 p.2) (degLE_joinT hp.1 hp.2.1) (by rw [agree_joinT]; exact hp.2.2) hb
      rwa [map_joinT] at this) u₀ w c₀ c₁
  rw [hn] at h
  refine le_trans ?_ h
  refine Nat.cast_le.mpr (Finset.card_le_card fun t ht ↦ ?_)
  rw [foldEsc, Finset.mem_filter] at ht
  simp only [TViol, not_forall, not_not, exists_prop] at ht
  obtain ⟨P, hP, hag, hpull, hc⟩ := ht.2
  rw [foldBadR, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, P, ?_, fun p hnear ↦ ?_, ?_⟩
  · rw [mem_tupleList]
    exact ⟨hP, hag⟩
  · exact hpull hag _ (nearT_joinT dom (P := p.1) (G := p.2) hnear)
  · rw [ClaimHolds, ← foldClaim, ← hc, foldFn_apply]
    simp only [LinearMap.coe_comp, Function.comp_apply]

end Round

/-! ## Lists and the Johnson count -/

section Lists

variable [Fintype F] (dom : Fin n ↪ F)

omit [Fintype F] in
/-- Two distinct tuples of degree at most `d` agree on at most `d` common columns of a word. -/
theorem card_agree_inter_le {d : ℕ} {U V : Tup F m} (hU : DegLE d U) (hV : DegLE d V)
    (hne : U ≠ V) (Q : Wd F n m) : (agree dom U Q ∩ agree dom V Q).card ≤ d := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, U r ≠ V r := by
    by_contra h
    exact hne (funext fun r ↦ not_not.mp ((not_exists.mp h) r))
  have hD : U r - V r ≠ 0 := sub_ne_zero.mpr hr
  calc (agree dom U Q ∩ agree dom V Q).card
      ≤ (U r - V r).roots.toFinset.card :=
        Finset.card_le_card_of_injOn dom (fun x hx ↦ by
          rw [Finset.mem_coe, Finset.mem_inter, mem_agree, mem_agree] at hx
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hD, IsRoot, eval_sub,
            hx.1 r, hx.2 r, sub_self]) dom.injective.injOn
    _ ≤ (U r - V r).roots.card := Multiset.toFinset_card_le _
    _ ≤ (U r - V r).natDegree := card_roots' _
    _ ≤ d := (natDegree_sub_le _ _).trans (max_le (hU r) (hV r))

/-- **The Johnson count of a list**: with `a² > n d`, at most `jl n a d` tuples. -/
theorem card_tupleList_le_jl (Q : Wd F n m) (a d : ℕ) (hgap : n * d < a * a) :
    (tupleList dom Q a d).card ≤ jl n a d := by
  classical
  have h := card_le_jl (tupleList dom Q a d) (fun U ↦ agree dom U Q) a d
    (fun U hU ↦ ((mem_tupleList dom Q a d U).mp hU).2)
    (fun U hU V hV hne ↦ card_agree_inter_le dom ((mem_tupleList dom Q a d U).mp hU).1
      ((mem_tupleList dom Q a d V).mp hV).1 hne Q) (by simpa using hgap)
  simpa using h

end Lists

end

end Lvm6.Whir

/-!
The live sample equations share their two challenges with the running claim.
A candidate violating an incoming sample can satisfy its updated equation at
most once per slope. For a finite list, choose one failed equation for each
candidate before counting challenges. This avoids a factor for the number
of simultaneous samples. The list bound and exceptional pairs are separate.
-/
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
