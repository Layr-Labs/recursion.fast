import Lvm6XDescProg
import Lvm6XDesc
import Lvm6WhirCode
import Lvm6XRead
import Lvm6WhirLanes

section
-- Lvm6XDescW
-- lvm6 X6b (X4 §4 items 1–2, X5 §3 `goodL`): the descent's hypotheses against W1's deployed instance. The
-- level domain `domE` is X4's `K(ptK j)` (`hdom`), `E2` has the `K`-basis `basisE2`, `descD_correct` at the deployed
-- levels (`descD_correctE`), and the price of X4's `GoodL`: W1's fold escapes together with the MCA exceptional pairs
-- cost no more than the escapes alone (`card_foldEsc_union_excSet_le`). New.

/-!
# The descent at W1's deployed levels

* **`domE_ptK`** (`hdom`): W1's position `p` of a level is `algebraMap K E2 (ptK p)` (definitional).
* **`basisE2`**: the `K`-basis `(1, X)` of `E2 = K[X]/(X² + gX + 1)` (Mathlib's `QuadraticAlgebra.basis`).
* **`descD_correctE`**: X4's `descD_correct` with `F = E2`, `dom = domE h`, `b = basisE2`: no deployed hypothesis
  left but the level's own (`GoodL`, the start tuple and its agreement).
* **`foldBadR_union_excSet_subset`**, **`card_foldBadR_union_le`**: `lem:fold-list`'s count already covers the
  exceptional pairs: `foldBadR ∪ excSet(g, f) ⊆ excSet(g, f) ∪ ⋃ B2`, so the union has at most
  `|excSet| + 2 jl n (A − 1) d |F|` pairs.
* **`card_foldEsc_union_excSet_le`**: W1's round escape `foldEsc` joined with the pairs X4's `GoodL` excludes at the
  same threshold is within W1's per-round bound `nAff + 2 jl n (A − 1) d |F|` (`card_foldEsc_le`). A round
  specification whose escape is this union (and whose invariant records `(α, β) ∉ excSet`) costs W1's ledger
  nothing extra; that is the form `goodL` needs (see `docs/lvm6/stages/X6b.md`).
-/

set_option autoImplicit false

namespace Lvm6.X

open Polynomial Finset Lvm.Nb Lvm.X Lvm6.FD Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner LeanVM.Parameters

/-! ## `hdom` and the `K`-basis -/

/-- **`hdom` at W1's levels**: position `p` of `domE h` is `K(ptK p)`. -/
theorem domE_ptK (h : ℕ) (hh : h ≤ 64) (p : Fin (2 ^ h)) : domE h hh p = algebraMap BF64 E2 (ptK p) := rfl

/-- **The `K`-basis of `E2`** (`re`, `im`). -/
noncomputable def basisE2 : Module.Basis (Fin 2) BF64 E2 := QuadraticAlgebra.basis 1 g

/-- **X4's level descent at a deployed level** (`F = E2`, `dom = domE h`, `b = basisE2`). -/
theorem descD_correctE {m N d h : ℕ} (hh : h ≤ 64) (hN : h + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ h)
    (j : ℕ) (ch : List (E2 × E2)) (Q : Wd E2 (2 ^ h) (m + j)) (a : ℕ) (Tc : CT E2 m) (T : Tup E2 m)
    (hj : d + 3 + j ≤ a) (hG : GoodL d (domE h hh) j ch Q a) (hR : RepT d Tc T) (hT : DegLE d T)
    (hA : a ≤ (agree (domE h hh) T (foldsQX (domE h hh) j ch Q)).card) :
    ∃ T₀ : Tup E2 (m + j), RepT d (descD basisE2 N d (domE h hh) j ch Q Tc) T₀ ∧ DegLE d T₀ ∧
      a - j ≤ (agree (domE h hh) T₀ Q).card :=
  descD_correct basisE2 hN hN64 hd (domE_ptK h hh) j ch Q a Tc T hj hG hR hT hA

/-- **At the five deployed levels** (`h = ht6 i`, the decoder's table dimension `ht6 i + 1`). -/
theorem descD_correct6 (i : ℕ) {m d : ℕ} (hd : d + 1 ≤ 2 ^ ht6 i) (j : ℕ) (ch : List (E2 × E2))
    (Q : Wd E2 (2 ^ ht6 i) (m + j)) (a : ℕ) (Tc : CT E2 m) (T : Tup E2 m) (hj : d + 3 + j ≤ a)
    (hG : GoodL d (domE (ht6 i) ((ht6_le i).trans (by norm_num))) j ch Q a) (hR : RepT d Tc T)
    (hT : DegLE d T)
    (hA : a ≤ (agree (domE (ht6 i) ((ht6_le i).trans (by norm_num))) T
      (foldsQX (domE (ht6 i) ((ht6_le i).trans (by norm_num))) j ch Q)).card) :
    ∃ T₀ : Tup E2 (m + j), RepT d (descD basisE2 (ht6 i + 1) d (domE (ht6 i) ((ht6_le i).trans (by norm_num)))
        j ch Q Tc) T₀ ∧ DegLE d T₀ ∧ a - j ≤ (agree (domE (ht6 i) ((ht6_le i).trans (by norm_num))) T₀ Q).card :=
  descD_correctE _ le_rfl (by have := ht6_le i; omega) hd j ch Q a Tc T hj hG hR hT hA

/-! ## The price of `GoodL` -/

section Price

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρ]

/-- **`lem:fold-list` with the exceptional pairs**: `card_foldBadR_le`'s count also covers `excSet(g, f)`. -/
theorem card_foldBadR_union_le (dom : ι ↪ F) (f g : ρ → ι → F) {A d : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F) (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList dom f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c) (u₀ v c₀ c₁ : F) :
    (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ∪ excSet dom g f d A).card ≤
      (excSet dom g f d A).card + 2 * jl (Fintype.card ι) (A - 1) d * Fintype.card F := by
  classical
  set pairs := (pairList dom f g (A - 1) d).filter Bp
  let B2 : (ρ → F[X]) × (ρ → F[X]) → Finset (F × F) := fun p ↦ univ.filter fun t ↦
    ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ fun r ↦ p.2 r + lin t.1 t.2 * p.1 r
  have hB2 : ∀ p ∈ pairs, (B2 p).card ≤ 2 * Fintype.card F := by
    intro p hp
    obtain ⟨hp, hBp⟩ := mem_filter.mp hp
    refine le_trans (card_le_card ?_) (card_quad_zero_le (Λ₀ p.2 - u₀)
      ((Λ₀ p.1 + Λ₁ p.2 - Λ₀ p.2) - (c - u₀)) ((Λ₁ p.1 - Λ₀ p.1) - v)
      (Λ₀ (fun r ↦ X * p.1 r) - c₀)
      ((Λ₁ (fun r ↦ X * p.1 r) - Λ₀ (fun r ↦ X * p.1 r)) - (c₁ - c₀)) ?_)
    · intro t ht
      have ht := (mem_filter.mp ht).2
      simp only [ClaimHolds, map_fold] at ht
      exact mem_filter.mpr ⟨mem_univ _, by linear_combination ht⟩
    · rintro ⟨ha₀, ha₁, -, -, -⟩
      apply hviol p hp hBp
      linear_combination ha₁ + ha₀
  have hsub : foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ∪ excSet dom g f d A ⊆
      excSet dom g f d A ∪ pairs.biUnion B2 := by
    intro t ht'
    rcases mem_union.mp ht' with ht | ht
    swap
    · exact mem_union_left _ ht
    obtain ⟨P, hP, hpull, hclaim⟩ := (mem_filter.mp ht).2
    rw [mem_tupleList] at hP
    by_cases hE : IsExceptional dom g f d A t.1 t.2
    · exact mem_union_left _ ((mem_excSet _ _ _ _ _ _).mpr hE)
    obtain ⟨U, V, hU, hV, hPUV, hloss⟩ : ∃ U V, IsWitness dom g f d t.1 t.2 P U V := by
      by_contra hw
      exact hE ⟨P, hP.1, hP.2, hw⟩
    let p : (ρ → F[X]) × (ρ → F[X]) := (V, U)
    set S := agree dom P (comb dom g f t.1 t.2) with hS
    have hagr : S.filter (fun x ↦ ¬ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x) ⊆ agree dom p.1 f ∩ agree dom p.2 g := by
      intro x hx
      obtain ⟨-, hx⟩ := mem_filter.mp hx
      simp only [not_exists, not_or, not_not] at hx
      exact mem_inter.mpr ⟨(mem_agree _ _ _ _).mpr fun r ↦ (hx r).2,
        (mem_agree _ _ _ _).mpr fun r ↦ (hx r).1⟩
    have hcardS : A ≤ S.card := hP.2
    have hsplit := card_filter_add_card_filter_not (s := S) (fun x ↦ ∃ r,
      (U r).eval (dom x) ≠ g r x ∨ (V r).eval (dom x) ≠ f r x)
    have hloss' : (S.filter fun x ↦ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x).card ≤ 1 := by
      convert hloss
    have hA1 : A - 1 ≤ (agree dom p.1 f ∩ agree dom p.2 g).card :=
      le_trans (by omega) (card_le_card hagr)
    have hdV : DegLE d V := fun r ↦ (hV r).trans (Nat.sub_le _ _)
    have hnear : NearPair dom f g d (agree dom P (foldW dom f g t.1 t.2)) p := by
      refine ⟨hdV, hU, le_trans (le_of_eq (congrArg Finset.card ?_)) hloss'⟩
      ext x
      simp only [mem_filter, hS, foldW]
      exact and_congr_right fun _ ↦ exists_congr fun r ↦ or_comm
    have hp : p ∈ pairs :=
      mem_filter.mpr ⟨(mem_pairList _ _ _ _ _ _).mpr ⟨hdV, hU, hA1⟩, hpull p hnear⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
    have hPeq : (fun r ↦ p.2 r + lin t.1 t.2 * p.1 r) = P := by
      funext r; exact (hPUV r).symm
    rw [hPeq]
    exact hclaim
  calc (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ∪ excSet dom g f d A).card
      ≤ (excSet dom g f d A).card + (pairs.biUnion B2).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (excSet dom g f d A).card + pairs.card * (2 * Fintype.card F) := by
        gcongr
        exact card_biUnion_le_card_mul _ _ _ hB2
    _ ≤ (excSet dom g f d A).card + jl (Fintype.card ι) (A - 1) d * (2 * Fintype.card F) := by
        gcongr
        exact (card_filter_le _ _).trans (card_pairList_le_jl dom f g (A - 1) d hgap)
    _ = _ := by ring

end Price

section Round

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ} (dom : Fin n ↪ F)

omit [DecidableEq F] in
/-- W1's round escape is among `lem:fold-list`'s relativised pairs (the inclusion inside `card_foldEsc_le`). -/
theorem foldEsc_subset_foldBadR (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (A d : ℕ)
    (B : Tup F (m + 1) → Prop) (u₀ w c₀ c₁ : F) :
    foldEsc dom Q W σ A d B u₀ w c₀ c₁ ⊆ foldBadR dom (fun u ↦ Q (Fin.cons false u))
      (fun u ↦ Q (Fin.cons true u)) A d (W ∘ₗ inlT) (W ∘ₗ inrT) σ u₀ w c₀ c₁ (fun p ↦ B (joinT p.1 p.2)) := by
  classical
  intro t ht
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

/-- **The price of `GoodL`**: from W1's invariant at `A − 1`, the round's escapes together with the exceptional
pairs that X4's `GoodL` excludes at threshold `A` are at most W1's per-round count `nAff + 2 jl n (A − 1) d |F|`
(the bound of `card_foldEsc_le`, unchanged). -/
theorem card_foldEsc_union_excSet_le (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F)
    {A d mm D Bb : ℕ} (hgap : n * d < (A - 1) * (A - 1)) (hadm : Admissible n d A mm D Bb)
    {B : Tup F (m + 1) → Prop} (hv : TViol dom Q W σ (A - 1) d B) (u₀ w c₀ c₁ : F) :
    ((foldEsc dom Q W σ A d B u₀ w c₀ c₁ ∪
        excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d A).card : ℚ) ≤
      nAff (Fintype.card F) n d A mm D Bb + 2 * jl n (A - 1) d * (Fintype.card F : ℚ) := by
  classical
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  have h := card_foldBadR_union_le dom (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u)) (d := d)
    (A := A) (by rwa [hn]) (W ∘ₗ inlT) (W ∘ₗ inrT) σ (fun p ↦ B (joinT p.1 p.2))
    (fun p hp hb ↦ by
      rw [mem_pairList] at hp
      have := hv (joinT p.1 p.2) (degLE_joinT hp.1 hp.2.1) (by rw [agree_joinT]; exact hp.2.2) hb
      rwa [map_joinT] at this) u₀ w c₀ c₁
  have hmca := Lvm6.Aff.card_excSet_le_nAff dom (by rwa [hn]) (fun u ↦ Q (Fin.cons true u))
    (fun u ↦ Q (Fin.cons false u))
  rw [hn] at h hmca
  have hsub := Finset.card_le_card (Finset.union_subset_union (foldEsc_subset_foldBadR dom Q W σ A d B u₀ w c₀ c₁)
    (le_refl (excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d A)))
  calc (((foldEsc dom Q W σ A d B u₀ w c₀ c₁ ∪
          excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d A).card : ℕ) : ℚ)
      ≤ ((excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d A).card : ℚ) +
          2 * jl n (A - 1) d * (Fintype.card F : ℚ) := by exact_mod_cast hsub.trans h
    _ ≤ _ := by gcongr

end Round

end Lvm6.X

end

-- lvm6 X6b (X4 §6 item 1): loaders that read the rows. X4's `LoadOk` fixes the lane's values for every state, which
-- a loader reading the heap cannot meet; `LoadOkB` takes them as a function of the heap below the scratch `B` (the
-- rows `read6IR` left), and the round's semantics is re-proved with it (`lanesIR_semB`, `roundIR_semB`,
-- `roundX_semB`). The loader of the round on the committed word (`ldRow`: one strided copy) meets it (`ldRow_ok`),
-- and its words are W1's `E2` lane components (`coord_laneVal`). New.

/-!
# Loaders from the rows

* **`LoadOkB I ld ℓ B M₀ y`**: from any state whose heap below `B` is `M₀`'s (and `fdEnd B ℓ` words), the loader
  writes `y` at `yA B ℓ` and no other heap word, keeps `Inv` and the output. `LoadOk → LoadOkB`.
* **`lanesIR_semB`**, **`roundIR_semB`**: X4's `lanesIR_sem`/`roundIR_sem` with `LoadOkB` (the round keeps the heap
  below `B`, so every lane's loader sees `M₀`). **`roundX_semB`**: after the agreement-set builder (`SbOk`).
* **`ldRow wB occ w B ℓ`** `= mcpIR (2^ℓ) (wB + w) occ (yA B ℓ)`: word `w` of every row (`read6IR`'s layout
  `wB + occ·p + w`). **`ldRow_ok`**: `LoadOkB … (fun p ↦ rdK M₀ (wB + occ·p + w))` when the rows lie below `B`.
* **`coord_laneVal`**: the `K`-components (`basisE2`) of W1's `E2` lane `s` of a row at levels `≥ 1` are the row's
  words `2s` and `2s + 1`: the round on the committed word loads lane `s`'s component `i` with `ldRow … (2s + i)`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

/-- **A loader reading the heap below `B`.** -/
def LoadOkB (I : Array Word) (ld : XIR) (ℓ B : ℕ) (M₀ : Mem) (y : ℕ → BF64) : Prop :=
  ∀ s : St, Inv s.M → fdEnd B ℓ ≤ s.M.size → (∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) →
    (∀ j < 2 ^ ℓ, rdK (semXIR I ld s).M (yA B ℓ + j) = y j) ∧ Inv (semXIR I ld s).M ∧ (semXIR I ld s).o = s.o ∧
    ∀ x, regs ≤ x → (x < yA B ℓ ∨ yA B ℓ + 2 ^ ℓ ≤ x) → rd (semXIR I ld s).M x = rd s.M x

theorem LoadOk.loadOkB {I : Array Word} {ld : XIR} {ℓ B : ℕ} {y : ℕ → BF64} (h : LoadOk I ld ℓ B y) (M₀ : Mem) :
    LoadOkB I ld ℓ B M₀ y :=
  fun s hM _ _ ↦ h s hM

/-- **The lanes on the machine**, with loaders reading the heap below `B`. -/
theorem lanesIR_semB (I : Array Word) {N ℓ B colB str : ℕ} {S : List ℕ} (ld : ℕ → XIR) (M₀ : Mem)
    (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ)
    (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) :
    ∀ (n l : ℕ) (s : St), Inv s.M → LamOk N ℓ B S s.M → (∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) →
      colB + str * (l + n) < 2 ^ 64 →
      colB + str * (l + n) ≤ s.M.size → (∀ i < n, LoadOkB I (ld (l + i)) ℓ B M₀ (ys (l + i))) →
      (∀ i < n, ∀ x < 2 ^ ℓ, rdK (semXIR I (lanesIR N ℓ S.length B colB str ld n l) s).M
          (colB + str * (l + i) + x) = fd1 N ℓ S (ys (l + i)) x) ∧
      Inv (semXIR I (lanesIR N ℓ S.length B colB str ld n l) s).M ∧
      (semXIR I (lanesIR N ℓ S.length B colB str ld n l) s).o = s.o ∧
      LamOk N ℓ B S (semXIR I (lanesIR N ℓ S.length B colB str ld n l) s).M ∧
      ∀ r, regs ≤ r → (r < B ∨ (fdEnd B ℓ ≤ r ∧ r < colB + str * l) ∨ colB + str * (l + n) ≤ r) →
        rd (semXIR I (lanesIR N ℓ S.length B colB str ld n l) s).M r = rd s.M r
  | 0, _, _, hM, hL, _, _, _, _ => ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hM, rfl, hL, fun _ _ _ ↦ rfl⟩
  | n + 1, l, s, hM, hL, h0, h64, hsz, hld => by
    have hB' : 256 ≤ B := hB
    have eY : yA B ℓ = B + 4096 + 2 ^ ℓ := rfl
    have eG : gA B ℓ = B + 4096 + 2 * 2 ^ ℓ := rfl
    have eO : outA B ℓ = B + 4096 + 3 * 2 ^ ℓ := rfl
    have eT : tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
    have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
    have e1 : str * (l + 1) = str * l + str := by ring
    have e2 : str * (l + (n + 1)) = str * l + str + str * n := by ring
    have e3 : str * (l + 1 + n) = str * l + str + str * n := by ring
    rw [e2] at h64 hsz
    simp only [lanesIR, semXIR_seq]
    -- the loader
    obtain ⟨a1, a2, a3, a4⟩ := (by simpa using hld 0 (by omega) : LoadOkB I (ld l) ℓ B M₀ (ys l)) s hM
      (by omega) h0
    have z1 := size_sem I (ld l) s
    have L1 : LamOk N ℓ B S (semXIR I (ld l) s).M := lamOk_of_frame' hN64 hL
      (fun x hx _ hx' ↦ a4 x hx (by omega)) hB hm
    have h01 : ∀ x, regs ≤ x → x < B → rd (semXIR I (ld l) s).M x = rd M₀ x := fun x hx hxB ↦ by
      rw [a4 x hx (by omega), h0 x hx hxB]
    generalize semXIR I (ld l) s = s1 at a1 a2 a3 a4 z1 L1 h01
    -- the lane
    obtain ⟨b1, b2, b3, b4⟩ := laneIR_sem I s1 a2 (y := ys l) hN hN64 hB (by omega) (by omega) hm hSn L1 a1
    have z2 := size_sem I (laneIR N ℓ S.length B) s1
    have h02 : ∀ x, regs ≤ x → x < B → rd (semXIR I (laneIR N ℓ S.length B) s1).M x = rd M₀ x := fun x hx hxB ↦ by
      rw [b4 x hx (by omega), h01 x hx hxB]
    generalize semXIR I (laneIR N ℓ S.length B) s1 = s2 at b1 b2 b3 b4 z2 h02
    -- the copy
    obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s2 b2 (n := 2 ^ ℓ) (src := outA B ℓ) (str := 1)
      (dst := colB + str * l) (by omega) (by omega) (by norm_num) (by simp only [regs]; omega)
      (by omega) (by omega) (fun i hi ↦ Or.inl (by omega)) (fun i _ ↦ by simp only [regs]; omega)
    have c4 := sem_o I (mcpIR (2 ^ ℓ) (outA B ℓ) 1 (colB + str * l)) s2 (hasOut_mcpIR _ _ _ _)
    have z3 := size_sem I (mcpIR (2 ^ ℓ) (outA B ℓ) 1 (colB + str * l)) s2
    have h03 : ∀ x, regs ≤ x → x < B →
        rd (semXIR I (mcpIR (2 ^ ℓ) (outA B ℓ) 1 (colB + str * l)) s2).M x = rd M₀ x := fun x hx hxB ↦ by
      rw [c2 x hx (Or.inl (by omega)), h02 x hx hxB]
    generalize semXIR I (mcpIR (2 ^ ℓ) (outA B ℓ) 1 (colB + str * l)) s2 = s3 at c1 c2 c3 c4 z3 h03
    have L3 : LamOk N ℓ B S s3.M := lamOk_of_frame' hN64 L1 (fun x hx hxE hx' ↦ by
      rw [c2 x hx (Or.inl (by omega)), b4 x hx (by omega)]) hB hm
    -- the remaining lanes
    obtain ⟨d1, d2, d3, d4, d5⟩ := lanesIR_semB I ld M₀ ys hN hN64 hB hm hSn hcol hstr n (l + 1) s3 c3 L3 h03
      (by rw [e3]; omega) (by rw [e3]; omega)
      (fun i hi ↦ by have := hld (i + 1) (by omega); rwa [show l + (i + 1) = l + 1 + i by omega] at this)
    refine ⟨fun i hi x hx ↦ ?_, d2, d3.trans (c4.trans (b3.trans a3)), d4, fun r hr hr' ↦ ?_⟩
    · rcases i with _ | i
      · simp only [Nat.add_zero]
        rw [← b1 x hx]
        refine rdK_eq ((d5 _ (by simp only [regs]; omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans ?_)
        rw [c1 x hx, Nat.one_mul]
      · have := d1 i (by omega) x hx
        rwa [show l + 1 + i = l + (i + 1) by omega] at this
    · rw [d5 r hr (by omega), c2 r hr (by omega), b4 r hr (by omega), a4 r hr (by omega)]

/-- **One descent round on the machine**, with loaders reading the heap below `B`. -/
theorem roundIR_semB (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B colB str n : ℕ} {S : List ℕ}
    (ld : ℕ → XIR) (M₀ : Mem) (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B)
    (hm : S.length ≤ 2 ^ ℓ) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hS : ∀ i < S.length, rd s.M (sA B + i) = toWord (S.getD i 0)) (hcol : fdEnd B ℓ ≤ colB)
    (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * n < 2 ^ 64) (hsz : colB + str * n ≤ s.M.size)
    (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) (hld : ∀ q < n, LoadOkB I (ld q) ℓ B M₀ (ys q)) :
    (∀ q < n, ∀ x < 2 ^ ℓ, rdK (semXIR I (roundIR N ℓ S.length B colB str ld n) s).M (colB + str * q + x) =
        fd1 N ℓ S (ys q) x) ∧
      Inv (semXIR I (roundIR N ℓ S.length B colB str ld n) s).M ∧
      (semXIR I (roundIR N ℓ S.length B colB str ld n) s).o = s.o ∧
      ∀ r, regs ≤ r → (r < B ∨ (fdEnd B ℓ ≤ r ∧ r < colB) ∨ colB + str * n ≤ r) →
        rd (semXIR I (roundIR N ℓ S.length B colB str ld n) s).M r = rd s.M r := by
  have hB' : 256 ≤ B := hB
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eS : sA B = B + 4096 := rfl
  have eT : tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
  rw [roundIR, semXIR_seq]
  obtain ⟨a1, a2, a3, a4⟩ := lamIR_sem I s hM hN hN64 hB (by omega) (by omega) hm hSn hS
  have z1 := size_sem I (lamIR N ℓ S.length B) s
  have h01 : ∀ x, regs ≤ x → x < B → rd (semXIR I (lamIR N ℓ S.length B) s).M x = rd M₀ x := fun x hx hxB ↦ by
    rw [a4 x hx (Or.inl hxB), h0 x hx hxB]
  generalize semXIR I (lamIR N ℓ S.length B) s = s1 at a1 a2 a3 a4 z1 h01
  obtain ⟨d1, d2, d3, -, d5⟩ := lanesIR_semB I ld M₀ ys hN hN64 hB hm hSn hcol hstr n 0 s1 a2 a1 h01
    (by simpa using h64) (by simpa [z1] using hsz) (fun i hi ↦ by simpa using hld i hi)
  refine ⟨fun q hq x hx ↦ by simpa using d1 q hq x hx, d2, d3.trans a3, fun r hr hr' ↦ ?_⟩
  rw [d5 r hr (by rw [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; exact hr'), a4 r hr (by omega)]

/-- **A round of `descX6` on the machine**: the builder (`SbOk`), then `roundIR_semB`. -/
theorem roundX_semB (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B colB str : ℕ} {r : RoundX} {S : List ℕ}
    {Pre : St → Prop} (hP : Pre s) (hsb : SbOk I r.sb B S Pre) (hmS : S.length = r.m) (M₀ : Mem)
    (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ)
    (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * r.n < 2 ^ 64)
    (hsz : colB + str * r.n ≤ s.M.size) (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x)
    (hld : ∀ q < r.n, LoadOkB I (r.ld q) ℓ B M₀ (ys q)) :
    (∀ q < r.n, ∀ x < 2 ^ ℓ, rdK (semXIR I (roundX N ℓ B colB str r) s).M (colB + str * q + x) =
        fd1 N ℓ S (ys q) x) ∧
      Inv (semXIR I (roundX N ℓ B colB str r) s).M ∧ (semXIR I (roundX N ℓ B colB str r) s).o = s.o ∧
      ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * r.n ≤ x) →
        rd (semXIR I (roundX N ℓ B colB str r) s).M x = rd s.M x := by
  obtain ⟨a1, a2, a3, a4⟩ := hsb s hP hM
  have z1 := size_sem I r.sb s
  have eS : sA B = B + 4096 := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have h01 : ∀ x, regs ≤ x → x < B → rd (semXIR I r.sb s).M x = rd M₀ x := fun x hx hxB ↦ by
    rw [a4 x hx (Or.inl (by omega)), h0 x hx hxB]
  rw [roundX, semXIR_seq, ← hmS]
  generalize semXIR I r.sb s = s1 at a1 a2 a3 a4 z1 h01
  obtain ⟨b1, b2, b3, b4⟩ := roundIR_semB I s1 a2 r.ld M₀ ys hN hN64 hB hm hSn a1 hcol hstr h64
    (by rw [z1]; exact hsz) h01 hld
  refine ⟨b1, b2, b3.trans a3, fun x hx hx' ↦ ?_⟩
  rw [b4 x hx (by omega), a4 x hx (by omega)]

/-! ## The loader of the committed word -/

/-- **Word `w` of every row** to the lane's values (`read6IR`'s layout: row `p` at `wB + occ·p`). -/
def ldRow (wB occ w B ℓ : ℕ) : XIR := mcpIR (2 ^ ℓ) (wB + w) occ (yA B ℓ)

/-- **`ldRow` is a part within `ldCap`** at every deployed level (`16 + 13·2^ℓ ≤ 2^26` for `ℓ ≤ 21`). -/
theorem ldRow_part (wB occ w B : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ 21) : PartOk (ldRow wB occ w B ℓ) ldCap where
  wf := wf_mcpIR ..
  noLoopT := noLoopT_mcpIR ..
  outs t := outs_mcpIR _ _ _ _ t
  cost t := by
    have hp : 2 ^ ℓ ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) hℓ
    rw [ldRow, cost_mcpIR _ _ _ _ t (lt_of_le_of_lt hp (by norm_num)), ldCap]
    omega

/-- **The loader of the committed word meets `LoadOkB`**: lane value `p` is word `w` of row `p` in `M₀`. -/
theorem ldRow_ok (I : Array Word) {wB occ w B ℓ : ℕ} (M₀ : Mem) (hwB : regs ≤ wB) (hw : w < occ)
    (hocc : occ ≤ 4096) (hrows : wB + occ * 2 ^ ℓ ≤ B) (h64 : fdEnd B ℓ < 2 ^ 64) :
    LoadOkB I (ldRow wB occ w B ℓ) ℓ B M₀ (fun p ↦ rdK M₀ (wB + occ * p + w)) := by
  intro s hM hsz h0
  have eY : yA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hsrc : ∀ i < 2 ^ ℓ, wB + w + occ * i < B := fun i hi ↦ by
    have : occ * (i + 1) ≤ occ * 2 ^ ℓ := Nat.mul_le_mul_left occ hi
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s hM (n := 2 ^ ℓ) (src := wB + w) (str := occ) (dst := yA B ℓ)
    (by omega) (by omega) (by omega) (by simp only [regs] at hwB ⊢; omega) (by omega) (by omega)
    (fun i hi ↦ Or.inl (by have := hsrc i hi; omega)) (fun i _ ↦ by simp only [regs] at hwB ⊢; omega)
  refine ⟨fun j hj ↦ ?_, c3, sem_o I _ s (hasOut_mcpIR _ _ _ _), fun x hx hx' ↦ c2 x hx hx'⟩
  show rdK (semXIR I (mcpIR (2 ^ ℓ) (wB + w) occ (yA B ℓ)) s).M (yA B ℓ + j) = rdK M₀ (wB + occ * j + w)
  unfold rdK
  rw [c1 j hj, h0 _ (by simp only [regs] at hwB ⊢; omega) (hsrc j hj),
    show wB + w + occ * j = wB + occ * j + w by ring]

/-- **W1's `E2` lane `s` of a row (levels `≥ 1`) has `K`-components the row's words `2s`, `2s + 1`.** -/
theorem coord_laneVal (row : List BF64) (s : ℕ) :
    basisE2.coord 0 (Lvm6.Whir.laneVal false row s) = row.getD (2 * s) 0 ∧
      basisE2.coord 1 (Lvm6.Whir.laneVal false row s) = row.getD (2 * s + 1) 0 := by
  simp [basisE2, Lvm6.Whir.laneVal, Module.Basis.coord_apply]

end Lvm6.X
