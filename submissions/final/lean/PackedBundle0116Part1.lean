import PackedBundle0116
import PackedBundle0102
import PackedBundle0041
import PackedBundle0059
section ScopeLvm6WhirRound
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (I : ChalIface F)
def readF : VerifierProgram F := VerifierProgram.readScalar >>= fun x ↦ pure (I.rd x)
def readFs : ℕ → VerifierProgram (List F)
  | 0 => pure []
  | k + 1 => readF I >>= fun x ↦ readFs k >>= fun xs ↦ pure (x :: xs)
variable {εmax : ℝ≥0∞}
noncomputable def readFSpec {Inv : List (ℕ × ℕ × Word) → Prop} {T : ℝ≥0∞} (hT : T ≤ εmax) :
    Spec (readF I) (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εmax 0 T :=
  (Spec.readE (Post := fun _ h ↦ Inv (commits h))
      (fun h₀ x hI ↦ by rwa [commits_append_read]) hT).bind' fun x ↦
    Spec.ret (Post := fun (_ : F) h ↦ Inv (commits h)) (I.rd x)
noncomputable def readFsSpec {Inv : List (ℕ × ℕ × Word) → Prop} {T : ℝ≥0∞} (hT : T ≤ εmax)
    (h0 : (0 : ℝ≥0∞) ≤ εmax) :
    (k : ℕ) → Spec (readFs I k) (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εmax
      (if k = 0 then T else 0) T
  | 0 => Spec.ret (Post := fun (_ : List F) h ↦ Inv (commits h)) []
  | k + 1 => by
    refine ((readFSpec I (Inv := Inv) (T := if k = 0 then T else 0) ?_).bind' fun x ↦
      (readFsSpec hT h0 k).bind' fun xs ↦
        Spec.ret (Post := fun (_ : List F) h ↦ Inv (commits h)) (x :: xs)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl
    split_ifs
    · exact hT
    · exact h0
structure Rnd (F : Type) where
  u₀ : F
  w : F
  c₀ : F
  c₁ : F
  α : F
  β : F
instance : Inhabited (Rnd F) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
def roundP (g : ℕ) : VerifierProgram (Rnd F) :=
  readF I >>= fun u₀ ↦ readF I >>= fun w ↦ readF I >>= fun c₀ ↦ readF I >>= fun c₁ ↦
    I.grp g 1 >>= fun v ↦ pure ⟨u₀, w, c₀, c₁, v.getD 0 0, v.getD 1 0⟩
structure RoundPar where
  A : ℕ
  mm : ℕ
  D : ℕ
  Bb : ℕ
  N : ℕ
def RoundOK (q n d : ℕ) (p : RoundPar) : Prop :=
  n * d < (p.A - 1) * (p.A - 1) ∧ Admissible n d p.A p.mm p.D p.Bb ∧
    nAff q n d p.A p.mm p.D p.Bb + 2 * jl n (p.A - 1) d * (q : ℚ) ≤ p.N
variable {n m : ℕ} (dom : Fin n ↪ F)
def roundPost (Qf : List (ℕ × ℕ × Word) → Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F)
    (A d : ℕ) (B : List (ℕ × ℕ × Word) → Tup F (m + 1) → Prop) (r : Rnd F)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol dom (foldQ dom r.α r.β (Qf cs)) (foldFn W r.α) (foldClaim σ r.α r.β r.u₀ r.w r.c₀ r.c₁) A d
    (pullT dom (Qf cs) A d r.α r.β (B cs))
open Classical in
theorem card_roundBad_le {d : ℕ} {p : RoundPar} (hp : RoundOK (Fintype.card F) n d p)
    (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (B : Tup F (m + 1) → Prop)
    (hv : TViol dom Q W σ (p.A - 1) d B) (u₀ w c₀ c₁ : F) :
    (univ.filter fun u : Fin 2 → F ↦ ¬ TViol dom (foldQ dom (u 0) (u 1) Q) (foldFn W (u 0))
        (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁) p.A d (pullT dom Q p.A d (u 0) (u 1) B)).card
      ≤ p.N := by
  classical
  have h := card_foldEsc_le dom Q W σ hp.1 hp.2.1 hv u₀ w c₀ c₁
  have hN : ((foldEsc dom Q W σ p.A d B u₀ w c₀ c₁).card : ℚ) ≤ p.N := h.trans hp.2.2
  have hinj : (univ.filter fun u : Fin 2 → F ↦ ¬ TViol dom (foldQ dom (u 0) (u 1) Q) (foldFn W (u 0))
        (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁) p.A d (pullT dom Q p.A d (u 0) (u 1) B)).card ≤
      (foldEsc dom Q W σ p.A d B u₀ w c₀ c₁).card := by
    refine Finset.card_le_card_of_injOn (fun u ↦ (u 0, u 1)) (fun u hu ↦ ?_) (fun u _ v _ huv ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [foldEsc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact hu
    · simp only [Prod.mk.injEq] at huv
      funext i
      fin_cases i
      · exact huv.1
      · exact huv.2
  exact_mod_cast (Nat.cast_le.mpr hinj).trans hN
def roundsP (g : ℕ) : ℕ → VerifierProgram (List (Rnd F))
  | 0 => pure []
  | j + 1 => roundP I g >>= fun r ↦ roundsP g j >>= fun rs ↦ pure (r :: rs)
def foldsQ : (j : ℕ) → List (Rnd F) → Wd F n (m + j) → Wd F n m
  | 0, _, Q => Q
  | j + 1, rs, Q => foldsQ j rs.tail (foldQ dom (rs.headD default).α (rs.headD default).β Q)
noncomputable def foldsW : (j : ℕ) → List (Rnd F) → (Tup F (m + j) →ₗ[F] F) → (Tup F m →ₗ[F] F)
  | 0, _, W => W
  | j + 1, rs, W => foldsW j rs.tail (foldFn W (rs.headD default).α)
def foldsC : (j : ℕ) → List (Rnd F) → F → F
  | 0, _, σ => σ
  | j + 1, rs, σ =>
    let r := rs.headD default
    foldsC j rs.tail (foldClaim σ r.α r.β r.u₀ r.w r.c₀ r.c₁)
def pulls (Ar : ℕ → ℕ) (d : ℕ) : (t j : ℕ) → List (Rnd F) → Wd F n (m + j) →
    (Tup F (m + j) → Prop) → Tup F m → Prop
  | _, 0, _, _, B => B
  | t, j + 1, rs, Q, B =>
    let r := rs.headD default
    pulls Ar d (t + 1) j rs.tail (foldQ dom r.α r.β Q) (pullT dom Q (Ar t) d r.α r.β B)
def aOut (Ar : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | a, _, 0 => a
  | _, t, j + 1 => aOut Ar (Ar t) (t + 1) j
def roundsPost (par : ℕ → RoundPar) (d : ℕ) (j t : ℕ) (Qf : List (ℕ × ℕ × Word) → Wd F n (m + j))
    (W : Tup F (m + j) →ₗ[F] F) (σ : F) (a : ℕ) (B : List (ℕ × ℕ × Word) → Tup F (m + j) → Prop)
    (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol dom (foldsQ dom j rs (Qf cs)) (foldsW j rs W) (foldsC j rs σ) (aOut (fun s ↦ (par s).A) a t j) d
    (pulls dom (fun s ↦ (par s).A) d t j rs (Qf cs) (B cs))
theorem params_foldRoundOK : Lvm6.Params.foldRoundOK = foldRoundOK := rfl
theorem roundOK_of_foldRoundOK {κ R k Aend j mm D Bb budget : ℕ}
    (h : Lvm6.Params.foldRoundOK κ R k Aend j mm D Bb budget = true) :
    RoundOK (2 ^ 128) (roundN κ R) (roundD κ k) ⟨roundA k Aend j, mm, D, Bb, budget * 2 ^ 128⟩ := by
  rw [params_foldRoundOK] at h
  obtain ⟨hadm, hgap, hbud⟩ := foldRoundOK_sound h
  refine ⟨hgap, hadm, ?_⟩
  have hq : (0 : ℚ) < (2 : ℚ) ^ 128 := by positivity
  have hb : (qE : ℚ) = 2 ^ 128 := by norm_num [qE]
  rw [hb] at hbud
  push_cast
  have := (div_le_div_iff_of_pos_right (c := (2 : ℚ) ^ 128) hq).mpr hbud
  have e1 : ((2 : ℚ) ^ 128 * nAff (2 ^ 128) (roundN κ R) (roundD κ k) (roundA k Aend j) mm D Bb +
      2 * (jl (roundN κ R) (roundA k Aend j - 1) (roundD κ k) : ℚ) * (2 ^ 128) ^ 2) / 2 ^ 128 =
      nAff (2 ^ 128) (roundN κ R) (roundD κ k) (roundA k Aend j) mm D Bb +
        2 * (jl (roundN κ R) (roundA k Aend j - 1) (roundD κ k) : ℚ) * 2 ^ 128 := by
    field_simp
  have e2 : (budget : ℚ) * (2 ^ 128) ^ 2 / 2 ^ 128 = budget * 2 ^ 128 := by field_simp
  rw [e1, e2] at this
  exact_mod_cast this
end Lvm6.Whir
end ScopeLvm6WhirRound
section ScopeLvm6WhirLevel
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
def lane0 : Fin 0 → Bool := fun i ↦ i.elim0
theorem lane0_eq (r : Fin 0 → Bool) : r = lane0 := funext fun i ↦ i.elim0
noncomputable def evx {n : ℕ} (dom : Fin n ↪ F) (x : Fin n) : Tup F 0 →ₗ[F] F where
  toFun U := (U lane0).eval (dom x)
  map_add' U V := by simp
  map_smul' c U := by simp
structure TailIface (F : Type) [Field F] [Fintype F] [DecidableEq F] (n n' m' : ℕ) where
  dom : Fin n ↪ F
  dom' : Fin n' ↪ F
  d : ℕ
  d' : ℕ
  Msg : Type
  msgDec : DecidableEq Msg
  key : Tup F m' → Msg
  φ : Tup F m' →ₗ[F] Tup F 0
  φ_key : ∀ U V, key U = key V → φ U = φ V
  nh : ℕ
  hp : List F → Tup F 0
  cand_deg : ∀ U hi, DegLE d' U → DegLE d (φ U + hp hi)
  ko : ℕ
  ood : (Fin (ko + 1) → F) → Tup F m' →ₗ[F] F
  ood_key : ∀ z U V, key U = key V → ood z U = ood z V
  δ : ℕ
  ood_sep : ∀ U V, DegLE d' U → DegLE d' V → key U ≠ key V →
    (univ.filter fun z ↦ ood z U = ood z V).card ≤ δ * Fintype.card F ^ ko
  kq : ℕ
  t : ℕ
  pos : (Fin (kq + 1) → F) → Fin t → Fin n
  card_pos : ∀ S : Finset (Fin n), ((univ.filter fun v ↦ ∀ k, pos v k ∈ S).card : ℝ≥0∞) ≤
    (Fintype.card F : ℝ≥0∞) ^ (kq + 1) * ((S.card : ℝ≥0∞) / n) ^ t
variable {n n' m' : ℕ} (L : TailIface F n n' m')
noncomputable def TailIface.cand (hi : List F) (U : Tup F m') : Tup F 0 := L.φ U + L.hp hi
def nextB (A : ℕ) (f : Wd F n 0) (B : Tup F 0 → Prop) (hi : List F) : Tup F m' → Prop :=
  fun U ↦ A ≤ (agree L.dom (L.cand hi U) f).card → B (L.cand hi U)
variable (I : ChalIface F)
def qPos (qv : List F) : Fin L.t → Fin n := L.pos fun k ↦ qv.getD k 0
def tailPre (i : ℕ) (Rd : List (ℕ × ℕ × Word) → Prop) (cur : List (ℕ × ℕ × Word) → Wd F n 0)
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A : ℕ) (B : List (ℕ × ℕ × Word) → Tup F 0 → Prop)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  cs.length = i + 1 ∧ Rd cs ∧ TViol L.dom (cur cs) W σ A L.d (B cs)
omit [Fintype F] [DecidableEq F] in
theorem mem_agree0 {dom : Fin n ↪ F} {P : Tup F 0} {f : Wd F n 0} {x : Fin n} :
    x ∈ agree dom P f ↔ (P lane0).eval (dom x) = f lane0 x := by
  rw [mem_agree]
  exact ⟨fun h ↦ h lane0, fun h r ↦ by rw [lane0_eq r]; exact h⟩
noncomputable def qVals (f : Wd F n 0) (hi : List F) (ps : Fin L.t → Fin n) : Fin L.t → F :=
  fun k ↦ f lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k))
omit [Field F] [DecidableEq F] in
theorem commits_append_commit (h : List Ev) (ht w : ℕ) (word : Word) :
    commits (h ++ [Ev.commit ht w word]) = commits h ++ [(ht, w, word)] := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]
variable {εmax : ℝ≥0∞}
end Lvm6.Whir
end ScopeLvm6WhirLevel
section ScopeLvm6WhirSum
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  Polynomial
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
def cubeSum : ℕ → (List F → F) → F
  | 0, f => f []
  | n + 1, f => cubeSum n (fun x ↦ f (0 :: x)) + cubeSum n (fun x ↦ f (1 :: x))
def MA : ℕ → (List F → F) → Prop
  | 0, _ => True
  | n + 1, f => (∀ X x, f (X :: x) = (1 - X) * f (0 :: x) + X * f (1 :: x)) ∧
      ∀ X, MA n fun x ↦ f (X :: x)
noncomputable def cubeSumP : ℕ → (List F → F[X]) → F[X]
  | 0, f => f []
  | n + 1, f => cubeSumP n (fun x ↦ f (0 :: x)) + cubeSumP n (fun x ↦ f (1 :: x))
theorem eval_cubeSumP (r : F) : ∀ (n : ℕ) (f : List F → F[X]),
    (cubeSumP n f).eval r = cubeSum n fun x ↦ (f x).eval r
  | 0, _ => rfl
  | n + 1, f => by
    simp only [cubeSumP, cubeSum, eval_add, eval_cubeSumP r n]
theorem natDegree_cubeSumP_le {d : ℕ} : ∀ (n : ℕ) (f : List F → F[X]),
    (∀ x, (f x).natDegree ≤ d) → (cubeSumP n f).natDegree ≤ d
  | 0, _, h => h []
  | n + 1, f, h => (natDegree_add_le _ _).trans (max_le (natDegree_cubeSumP_le n _ fun x ↦ h _)
      (natDegree_cubeSumP_le n _ fun x ↦ h _))
noncomputable def affP (a b : F) : F[X] := C a + X * C (b - a)
theorem eval_affP (a b r : F) : (affP a b).eval r = (1 - r) * a + r * b := by
  simp [affP]; ring
theorem natDegree_affP_le (a b : F) : (affP a b).natDegree ≤ 1 := by
  unfold affP
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_mul_le.trans ?_
  simp
def roundPoly (c c₀ c₂ r : F) : F := c₀ + (c - 2 * c₀ - c₂) * r + c₂ * r ^ 2
noncomputable def roundPolyP (c c₀ c₂ : F) : F[X] := C c₀ + C (c - 2 * c₀ - c₂) * X + C c₂ * X ^ 2
theorem eval_roundPolyP (c c₀ c₂ r : F) : (roundPolyP c c₀ c₂).eval r = roundPoly c c₀ c₂ r := by
  simp [roundPolyP, roundPoly]
theorem natDegree_roundPolyP_le (c c₀ c₂ : F) : (roundPolyP c c₀ c₂).natDegree ≤ 2 := by
  unfold roundPolyP
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  · exact natDegree_C_mul_le _ _ |>.trans (by simp)
  · exact natDegree_C_mul_le _ _ |>.trans (by simp)
def SumBad (Φ M : List F → F) (n : ℕ) (τ : List F) (c : F) : Prop :=
  cubeSum n (fun x ↦ Φ (τ ++ x) * M (τ ++ x)) ≠ c
open Classical in
theorem card_sumBad_le {Φ M : List F → F} {n : ℕ} {τ : List F} {c : F}
    (hΦ : MA (n + 1) fun x ↦ Φ (τ ++ x)) (hM : MA (n + 1) fun x ↦ M (τ ++ x))
    (hb : SumBad Φ M (n + 1) τ c) (c₀ c₂ : F) :
    (univ.filter fun r ↦ ¬ SumBad Φ M n (τ ++ [r]) (roundPoly c c₀ c₂ r)).card ≤ 2 := by
  let tP : F[X] := cubeSumP n fun x ↦ affP (Φ (τ ++ 0 :: x)) (Φ (τ ++ 1 :: x)) *
    affP (M (τ ++ 0 :: x)) (M (τ ++ 1 :: x))
  have ht : ∀ r, tP.eval r = cubeSum n (fun x ↦ Φ (τ ++ [r] ++ x) * M (τ ++ [r] ++ x)) := by
    intro r
    rw [eval_cubeSumP]
    congr 1
    funext x
    have h1 := hΦ.1 r x
    have h2 := hM.1 r x
    simp only at h1 h2
    rw [eval_mul, eval_affP, eval_affP, List.append_assoc, List.singleton_append, h1, h2]
  have hdeg : tP.natDegree ≤ 2 := natDegree_cubeSumP_le n _ fun x ↦ by
    have h1 := natDegree_affP_le (Φ (τ ++ 0 :: x)) (Φ (τ ++ 1 :: x))
    have h2 := natDegree_affP_le (M (τ ++ 0 :: x)) (M (τ ++ 1 :: x))
    exact natDegree_mul_le.trans (by omega)
  set D := roundPolyP c c₀ c₂ - tP
  have hD : D ≠ 0 := by
    intro h0
    have e0 := congrArg (eval 0) h0
    have e1 := congrArg (eval 1) h0
    simp only [D, eval_sub, eval_zero, sub_eq_zero, eval_roundPolyP, ht] at e0 e1
    apply hb
    show cubeSum n (fun x ↦ Φ (τ ++ 0 :: x) * M (τ ++ 0 :: x)) +
      cubeSum n (fun x ↦ Φ (τ ++ 1 :: x) * M (τ ++ 1 :: x)) = c
    have h0' : cubeSum n (fun x ↦ Φ (τ ++ 0 :: x) * M (τ ++ 0 :: x)) = roundPoly c c₀ c₂ 0 := by
      rw [e0]; simp only [List.append_assoc, List.singleton_append]
    have h1' : cubeSum n (fun x ↦ Φ (τ ++ 1 :: x) * M (τ ++ 1 :: x)) = roundPoly c c₀ c₂ 1 := by
      rw [e1]; simp only [List.append_assoc, List.singleton_append]
    rw [h0', h1']
    simp only [roundPoly]; ring
  have hsub : (univ.filter fun r ↦ ¬ SumBad Φ M n (τ ++ [r]) (roundPoly c c₀ c₂ r)) ⊆
      D.roots.toFinset := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SumBad, not_not] at hr
    rw [Multiset.mem_toFinset, mem_roots hD]
    show eval r (roundPolyP c c₀ c₂ - tP) = 0
    rw [eval_sub, eval_roundPolyP, ht, hr, sub_self]
  calc _ ≤ D.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ D.roots.card := Multiset.toFinset_card_le _
    _ ≤ D.natDegree := card_roots' _
    _ ≤ 2 := (natDegree_sub_le _ _).trans (max_le (natDegree_roundPolyP_le c c₀ c₂) hdeg)
variable (I : ChalIface F)
def sumP (g : ℕ) (Φ M : List F → F) : (n : ℕ) → List F → F → VerifierProgram Bool
  | 0, τ, c => pure (decide (Φ τ * M τ = c))
  | n + 1, τ, c => readF I >>= fun c₀ ↦ readF I >>= fun c₂ ↦ I.grp g 0 >>= fun v ↦
      sumP g Φ M n (τ ++ [v.getD 0 0]) (roundPoly c c₀ c₂ (v.getD 0 0))
noncomputable def eSum (F : Type) [Fintype F] (g : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * 2 / (Fintype.card F : ℝ≥0∞)
variable {εmax : ℝ≥0∞}
noncomputable def sumSpec (g : ℕ) (hg : g ≤ I.gmax) (he : eSum F g < 1) (heT : eSum F g ≤ εmax)
    (Φ M : List F → F) : (n : ℕ) → (τ : List F) → (c : F) →
      (MA n fun x ↦ Φ (τ ++ x)) → (MA n fun x ↦ M (τ ++ x)) →
      Spec (sumP I g Φ M n τ c) (fun _ ↦ SumBad Φ M n τ c) (fun b _ ↦ b = false) εmax 0 0
  | 0, τ, c, _, _ =>
    (Spec.ret (Post := fun b (_ : List Ev) ↦ b = false) (decide (Φ τ * M τ = c))).mono
      (fun _ hb ↦ by simp only [SumBad, cubeSum, List.append_nil] at hb; simp [hb])
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, τ, c, hΦ, hM => by
    classical
    have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
    refine ((readFSpec I (Inv := fun _ ↦ SumBad Φ M (n + 1) τ c) h0).mono (fun _ h ↦ h)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c₀ ↦ ?_
    refine ((readFSpec I (Inv := fun _ ↦ SumBad Φ M (n + 1) τ c) h0).mono (fun _ h ↦ h)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c₂ ↦ ?_
    refine ((I.grpSpec g 0 hg (fun _ ↦ SumBad Φ M (n + 1) τ c)
      (fun u _ ↦ SumBad Φ M n (τ ++ [u 0]) (roundPoly c c₀ c₂ (u 0))) (eSum F g) he
      fun _ hb ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heT le_rfl le_rfl).bind' fun v ↦ ?_
    · unfold grpE eSum
      have hq : (Fintype.card F : ℝ≥0∞) ^ (0 + 1) = Fintype.card F := by simp
      rw [hq]
      gcongr
      have hc := card_sumBad_le hΦ hM hb c₀ c₂
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun u ↦ u 0)
        (t := univ.filter fun r ↦ ¬ SumBad Φ M n (τ ++ [r]) (roundPoly c c₀ c₂ r))
        (fun u hu ↦ ?_) (fun u _ u' _ h ↦ funext fun i ↦ by fin_cases i; exact h))) ?_
      · simpa using hu
      · exact_mod_cast hc
    · exact (sumSpec g hg he heT Φ M n (τ ++ [v.getD 0 0]) _
        (by simpa [List.append_assoc] using hΦ.2 (v.getD 0 0))
        (by simpa [List.append_assoc] using hM.2 (v.getD 0 0))).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Lvm6.Whir
end ScopeLvm6WhirSum
section ScopeLvm6Whir
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (I : ChalIface F) {n n' m' : ℕ}
  (L : TailIface F n n' m')
variable {εmax : ℝ≥0∞}
end Lvm6.Whir
end ScopeLvm6Whir
section ScopeLvm6WhirOod2
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {n n' m' : ℕ} (L : TailIface F n n' m')
def OodOK2 (z z' : Fin (L.ko + 1) → F) (g : Wd F n' m') (A' : ℕ) : Prop :=
  ∀ U ∈ tupleList L.dom' g A' L.d', ∀ V ∈ tupleList L.dom' g A' L.d', L.key U ≠ L.key V →
    L.ood z U ≠ L.ood z V ∨ L.ood z' U ≠ L.ood z' V
open Classical in
theorem card_ood2Bad_le (g : Wd F n' m') (A' : ℕ) (hgap : n' * L.d' < A' * A') :
    (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').card ≤
      (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
  set Ls := tupleList L.dom' g A' L.d'
  let agreeAt : Tup F m' → Tup F m' → Finset (Fin (L.ko + 1) → F) := fun U V ↦
    univ.filter fun z ↦ L.ood z U = L.ood z V
  let bad : Finset (Tup F m') → Finset ((Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F)) := fun s ↦
    univ.filter fun zz ↦ ∃ U ∈ s, ∃ V ∈ s, L.key U ≠ L.key V ∧ L.ood zz.1 U = L.ood zz.1 V ∧
      L.ood zz.2 U = L.ood zz.2 V
  have hsub : (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A') ⊆
      (Ls.powersetCard 2).biUnion bad := by
    intro zz hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OodOK2, not_forall, not_or, not_not,
      exists_prop] at hz
    obtain ⟨U, hU, V, hV, hk, he, he'⟩ := hz
    have hne : U ≠ V := fun h ↦ hk (h ▸ rfl)
    refine Finset.mem_biUnion.mpr ⟨{U, V}, Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hU (Finset.singleton_subset_iff.mpr hV), Finset.card_pair hne⟩, ?_⟩
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨U, by simp, V, by simp, hk, he, he'⟩
  have hbad : ∀ s ∈ Ls.powersetCard 2, (bad s).card ≤ (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
    intro s hs
    obtain ⟨hsL, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨U, V, hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hU := (mem_tupleList _ _ _ _ U).mp (hsL (by simp))
    have hV := (mem_tupleList _ _ _ _ V).mp (hsL (by simp))
    by_cases hk : L.key U = L.key V
    · refine (Finset.card_eq_zero.mpr ?_).trans_le (Nat.zero_le _)
      refine Finset.filter_eq_empty_iff.mpr fun z _ ⟨a, ha, b, hb, hab, _⟩ ↦ hab ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hk]
    · have hsep := L.ood_sep U V hU.1 hV.1 hk
      have hsub2 : bad {U, V} ⊆ agreeAt U V ×ˢ agreeAt U V := by
        intro zz hzz
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hzz
        obtain ⟨a, ha, b, hb, hab, he, he'⟩ := hzz
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        simp only [agreeAt, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact ⟨he, he'⟩
        · exact ⟨he.symm, he'.symm⟩
        · exact absurd rfl hab
      calc (bad {U, V}).card ≤ (agreeAt U V ×ˢ agreeAt U V).card := Finset.card_le_card hsub2
        _ = (agreeAt U V).card * (agreeAt U V).card := Finset.card_product _ _
        _ ≤ (L.δ * Fintype.card F ^ L.ko) * (L.δ * Fintype.card F ^ L.ko) := Nat.mul_le_mul hsep hsep
        _ = _ := (sq _).symm
  calc (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').card
      ≤ ((Ls.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Ls.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ Ls.powersetCard 2, (L.δ * Fintype.card F ^ L.ko) ^ 2 := Finset.sum_le_sum hbad
    _ = Ls.card.choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (card_tupleList_le_jl L.dom' g A' L.d' hgap))
def ood2Split (u : Fin ((L.ko + 1) + (L.ko + 1)) → F) : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) :=
  (Fin.appendEquiv (L.ko + 1) (L.ko + 1)).symm u
open Classical in
theorem card_ood2BadG_le (g : Wd F n' m') (A' : ℕ) (hgap : n' * L.d' < A' * A') :
    (univ.filter fun u : Fin ((L.ko + 1) + (L.ko + 1)) → F ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g A').card ≤
      (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
  have e : (univ.filter fun u : Fin ((L.ko + 1) + (L.ko + 1)) → F ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g A') =
      (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').map
        (Fin.appendEquiv (L.ko + 1) (L.ko + 1)).toEmbedding := by
    ext u
    simp [ood2Split]
  rw [e, Finset.card_map]
  exact card_ood2Bad_le L g A' hgap
noncomputable def glued2 (W : Tup F 0 →ₗ[F] F) (z z' : Fin (L.ko + 1) → F) (lam : F)
    (ps : Fin L.t → Fin n) : Tup F m' →ₗ[F] F :=
  W ∘ₗ L.φ + lam • L.ood z + lam ^ 2 • L.ood z' + ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) • (evx L.dom (ps k) ∘ₗ L.φ)
def gluedC2 {t : ℕ} (σ y y' lam : F) (c : Fin t → F) : F :=
  σ + lam * y + lam ^ 2 * y' + ∑ k : Fin t, lam ^ ((k : ℕ) + 3) * c k
noncomputable def coefQ2 (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (z z' : Fin (L.ko + 1) → F) (ps : Fin L.t → Fin n)
    (c : Fin L.t → F) (U : Tup F m') : Fin (L.t + 3) → F :=
  Fin.cons (W (L.φ U) - σ) (Fin.cons (L.ood z U - y) (Fin.cons (L.ood z' U - y')
    fun k ↦ evx L.dom (ps k) (L.φ U) - c k))
theorem glued2_sub (W : Tup F 0 →ₗ[F] F) (σ y y' lam : F) (z z' : Fin (L.ko + 1) → F)
    (ps : Fin L.t → Fin n) (c : Fin L.t → F) (U : Tup F m') :
    glued2 L W z z' lam ps U - gluedC2 σ y y' lam c =
      ∑ j : Fin (L.t + 3), coefQ2 L W σ y y' z z' ps c U j * lam ^ (j : ℕ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [glued2, gluedC2, coefQ2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_comp, Function.comp_apply, smul_eq_mul, Fin.cons_zero,
    Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, zero_add, pow_one]
  have hs : ∑ x : Fin L.t, ((evx L.dom (ps x)) (L.φ U) - c x) * lam ^ ((x : ℕ) + 1 + 1 + 1) =
      ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) * evx L.dom (ps k) (L.φ U) -
        ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) * c k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]
  ring
end Lvm6.Whir
end ScopeLvm6WhirOod2
