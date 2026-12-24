import PackedBundle0118
import PackedBundle0102
import LvmCpMultilinear
import LvmFieldE2
import PackedBundle0124Part1
import LvmFrontMech
import PackedBundle0078Part1
import Lvm6LeafBlock
import PackedBundle0002
import PackedBundle0078
import RecursionFast.Library.Fast

section ScopeLvmWhirEscapeJ




-- The packed certificate uses the affine combiner. Keep the original module dependencies.

end ScopeLvmWhirEscapeJ

section ScopeLvmE2Grind
-- New for lvm2 roll 7 (WP E2-S, phase G0). In-challenge grinding on an `E2` group (ARCH-7 §2.2,
-- PI-GRIND's `powOK` in lane 2) and the per-group soundness table at the frozen `max_group`.




/-!
# Grinding twins for the `E2` front

Every challenge is still one uniform `E` answer (24 bytes, three `K` lanes). An `E2` group reads
its challenge from lanes 0–1 (`e2OfE`) and accepts only if PI-GRIND's `powOK g c`
(`eToNat c < 2^(192 − g)`), which for `g ≤ 64` is "lane 2 `< 2^(64 − g)`" (`powOK_iff_lane2`).

* **`card_powOK_prod`** (the product-set lemma): for any set `P` of `E2` challenges,
  `#{c : E | powOK g c ∧ e2OfE c ∈ P} = |P| · 2^(64 − g)`: the accepted bad answers form the
  product set `P × [0, 2^(64−g))` under `E ≃ E2 × K` (`eSplit`).
* `avgE_powOK_prod`: the same as a probability, `2^-g · |P| / 2^128`.
* **`sz_escape_grind`**: the grinding twin of `sz_escape`: a nonzero `E2` polynomial of degree
  `≤ d` vanishes at an accepted challenge with probability `≤ 2^-g · d / 2^128`.

**The per-group table** (`grpEps L₀ c g = L₀ · c / 2^(128 + g)`, `L₀` the doom's candidate count,
`epsS = 7·2^-131` the frozen `max_group` of `kcertSJ`, `= Lvm.ASM.εS`):
* `table_arch7`: ARCH-7's `g = 1, 2, 3, 7` for `c = 1, 2, 3, 46` give `≤ 2^-129` at `L₀ = 1`;
* `table_min`: NOTE-FIELD's minimum `g = 1, 2, 2, 6` gives `≤ epsS` at `L₀ = 1` (not `≤ 2^-129` for
  `c = 3, 46`);
* **`table_cand_fails`**: at the certificate's current `L₀ = 98·304 = 29,792` (`candPairsJ_ncard_le`,
  `LkSJ`) none of ARCH-7's rows is `≤ epsS`;
* `table_cand_least`: there the least `g` with `≤ epsS` is `16, 17, 17, 21`.
-/

set_option autoImplicit false

namespace LeanVM.Parameters

open Finset LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

/-! ## The `E2` challenge inside an `E` answer -/

/-- **The `E2` challenge** of an answer: lanes 0 and 1. -/
def e2OfE (c : E) : E2 := ⟨c.limb 0, c.limb 1⟩

/-- `E ≃ E2 × K`: lanes 0–1 and lane 2. -/
def eSplit : E ≃ E2 × K where
  toFun c := (e2OfE c, c.limb 2)
  invFun p := E.ofLimbs p.1.re p.1.im p.2
  left_inv c := E.ext fun i ↦ by fin_cases i <;> simp [e2OfE]
  right_inv p := by
    obtain ⟨⟨a, b⟩, c⟩ := p
    simp [e2OfE]

theorem kToNat_lt (a : K) : kToNat a < 2 ^ 64 := a.toBitVec.isLt

/-- For `g ≤ 64`, `powOK g c` is "lane 2 `< 2^(64 − g)`". -/
theorem powOK_iff_lane2 {g : ℕ} (hg : g ≤ 64) (c : E) :
    powOK g c ↔ kToNat (c.limb 2) < 2 ^ (64 - g) := by
  have hlow : kToNat (c.limb 0) + 2 ^ 64 * kToNat (c.limb 1) < 2 ^ 128 := by
    have h0 := kToNat_lt (c.limb 0)
    have h1 := kToNat_lt (c.limb 1)
    have : 2 ^ 64 * kToNat (c.limb 1) ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by (clear * - c g h1; omega))
    (clear * - c g h0 h1; omega)
  have hsplit : 2 ^ (192 - g) = 2 ^ 128 * 2 ^ (64 - g) := by
    rw [← pow_add]
    congr 1
    (clear * - g hg c; omega)
  rw [powOK, eToNat, hsplit]
  set L := kToNat (c.limb 0) + 2 ^ 64 * kToNat (c.limb 1)
  set h := kToNat (c.limb 2)
  constructor
  · intro hl
    by_contra hh
    have : 2 ^ 128 * 2 ^ (64 - g) ≤ 2 ^ 128 * h := Nat.mul_le_mul_left _ (not_lt.mp hh)
    (clear * - g c hlow hl hh; omega)
  · intro hh
    have : 2 ^ 128 * (h + 1) ≤ 2 ^ 128 * 2 ^ (64 - g) := Nat.mul_le_mul_left _ hh
    rw [Nat.mul_succ] at this
    (clear * - L h g c hlow hh; omega)

/-- `2^k` words of `K` lie below `2^k`. -/
theorem card_kToNat_lt {k : ℕ} (hk : k ≤ 64) :
    (univ.filter fun a : K ↦ kToNat a < 2 ^ k).card = 2 ^ k := by
  have h1 : (univ.filter fun a : K ↦ kToNat a < 2 ^ k).card =
      (univ.filter fun x : Fin (2 ^ 64) ↦ (x : ℕ) < 2 ^ k).card := by
    rw [← Finset.card_map BF64.equivFin.toEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [h1, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.pow_le_pow_right (by norm_num) hk)

/-- **The product-set lemma**: the accepted answers whose `E2` challenge lies in `P` are
`|P| · 2^(64 − g)`. -/
theorem card_powOK_prod {g : ℕ} (hg : g ≤ 64) (P : E2 → Prop) [DecidablePred P] :
    (univ.filter fun c : E ↦ powOK g c ∧ P (e2OfE c)).card =
      (univ.filter P).card * 2 ^ (64 - g) := by
  rw [← card_kToNat_lt (k := 64 - g) (by (clear * - g hg; omega)), ← Finset.card_product, ← Finset.card_map eSplit.toEmbedding]
  congr 1
  ext ⟨y, a⟩
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  rw [powOK_iff_lane2 hg]
  simp only [eSplit, Equiv.coe_fn_symm_mk]
  have h0 : (E.ofLimbs y.re y.im a).limb 2 = a := by simp
  have h1 : e2OfE (E.ofLimbs y.re y.im a) = y := by
    simp only [e2OfE, limb_ofLimbs]
    rfl
  rw [h0, h1, and_comm]

/-- **The product-set lemma as a probability**: `2^-g · |P| / 2^128`. -/
theorem avgE_powOK_prod {g : ℕ} (hg : g ≤ 64) (P : E2 → Prop) [DecidablePred P] :
    avgE (fun c ↦ indE (powOK g c ∧ P (e2OfE c))) =
      (2 : ℝ≥0∞)⁻¹ ^ g * ((univ.filter P).card * ((2 : ℝ≥0∞) ^ 128)⁻¹) := by
  have h : (2 : ℝ≥0∞) ^ 192 = 2 ^ g * 2 ^ 128 * 2 ^ (64 - g) := by
    rw [← pow_add, ← pow_add]
    congr 1
    (clear * - g hg; omega)
  rw [← card_filter_eq_avgE, card_powOK_prod hg, card_E, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, h, ENNReal.mul_inv (by simp) (by simp), ENNReal.mul_inv (by simp) (by simp),
    ENNReal.inv_pow]
  have h2 : ((2 : ℝ≥0∞) ^ (64 - g))⁻¹ * 2 ^ (64 - g) = 1 :=
    ENNReal.inv_mul_cancel (by simp) (by simp)
  calc (2 : ℝ≥0∞)⁻¹ ^ g * (2 ^ 128)⁻¹ * (2 ^ (64 - g))⁻¹ * ((univ.filter P).card * 2 ^ (64 - g))
      = (2 : ℝ≥0∞)⁻¹ ^ g * (2 ^ 128)⁻¹ * (univ.filter P).card *
          ((2 ^ (64 - g))⁻¹ * 2 ^ (64 - g)) := by ring
    _ = _ := by rw [h2]; ring

open Polynomial in
/-- **The grinding twin of `sz_escape`**: a nonzero `E2` polynomial of degree `≤ d` vanishes at
an accepted challenge with probability at most `2^-g · d / 2^128`. This is the joint probability
(accepted and bad) over all of `E`, the quantity a group's escape charges; it is not conditional on
acceptance. -/
theorem sz_escape_grind {g : ℕ} (hg : g ≤ 64) {p : E2[X]} (hp : p ≠ 0) {d : ℕ}
    (hd : p.natDegree ≤ d) :
    avgE (fun c ↦ indE (powOK g c ∧ p.eval (e2OfE c) = 0)) ≤
      (2 : ℝ≥0∞)⁻¹ ^ g * (d * ((2 : ℝ≥0∞) ^ 128)⁻¹) := by
  classical
  rw [avgE_powOK_prod hg (fun y ↦ p.eval y = 0)]
  gcongr
  have hsub : (univ.filter fun y : E2 ↦ p.eval y = 0) ⊆ p.roots.toFinset := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hy)
  exact_mod_cast ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
    ((card_roots' p).trans hd)

/-! ## The per-group table at the frozen `max_group` -/

/-- A group's per-query bound: `L₀` candidates, numerator `c`, `g` grinding bits, over `|E2|`. -/
def grpEps (L₀ c g : ℕ) : ℚ := L₀ * c / 2 ^ (128 + g)

/-- The frozen `max_group`: `εI = εS = 25·2^-133`. -/
def epsS : ℚ := 25 / 2 ^ 133

/-- ARCH-7 §2.2's column (`g = 1, 2, 3, 7`): every row `≤ 2^-129` with one candidate. -/
theorem table_arch7 :
    grpEps 1 1 1 ≤ 1 / 2 ^ 129 ∧ grpEps 1 2 2 ≤ 1 / 2 ^ 129 ∧ grpEps 1 3 3 ≤ 1 / 2 ^ 129 ∧
      grpEps 1 46 7 ≤ 1 / 2 ^ 129 := by
  unfold grpEps
  norm_num

/-- With one candidate every ARCH-7 row is `≤ epsS`, and so is NOTE-FIELD's minimum
(`g = 1, 2, 2, 6`), which is not `≤ 2^-129` for `c = 3` and `c = 46`. -/
theorem table_min :
    (grpEps 1 1 1 ≤ epsS ∧ grpEps 1 2 2 ≤ epsS ∧ grpEps 1 3 3 ≤ epsS ∧ grpEps 1 46 7 ≤ epsS) ∧
    (grpEps 1 1 1 ≤ epsS ∧ grpEps 1 2 2 ≤ epsS ∧ grpEps 1 3 2 ≤ epsS ∧ grpEps 1 46 6 ≤ epsS) ∧
    (¬ grpEps 1 3 2 ≤ 1 / 2 ^ 129 ∧ ¬ grpEps 1 46 6 ≤ 1 / 2 ^ 129) := by
  unfold grpEps epsS
  norm_num

/-- **At the certificate's candidate count `L₀ = 98·304`** (the middle phases' `Doomed candPairs`,
`LkSJ`), none of ARCH-7's rows is `≤ epsS`. -/
theorem table_cand_fails :
    ¬ grpEps 29792 1 1 ≤ epsS ∧ ¬ grpEps 29792 2 2 ≤ epsS ∧ ¬ grpEps 29792 3 3 ≤ epsS ∧
      ¬ grpEps 29792 46 7 ≤ epsS := by
  unfold grpEps epsS
  norm_num

/-- At `L₀ = 98·304` the least grinding with `≤ epsS` is `g = 16, 17, 17, 21`. -/
theorem table_cand_least :
    (grpEps 29792 1 16 ≤ epsS ∧ ¬ grpEps 29792 1 15 ≤ epsS) ∧
    (grpEps 29792 2 17 ≤ epsS ∧ ¬ grpEps 29792 2 16 ≤ epsS) ∧
    (grpEps 29792 3 17 ≤ epsS ∧ ¬ grpEps 29792 3 16 ≤ epsS) ∧
    (grpEps 29792 46 21 ≤ epsS ∧ ¬ grpEps 29792 46 20 ≤ epsS) := by
  unfold grpEps epsS
  norm_num

/-- A group's bound in the certificate's units: `L₀` candidates times `sz_escape_grind`'s bound. -/
noncomputable def grpEpsE (L₀ c g : ℕ) : ℝ≥0∞ := L₀ * ((2 : ℝ≥0∞)⁻¹ ^ g * (c * ((2 : ℝ≥0∞) ^ 128)⁻¹))

theorem grpEpsE_eq (L₀ c g : ℕ) :
    grpEpsE L₀ c g = ENNReal.ofReal (grpEps L₀ c g) := by
  rw [grpEpsE, grpEps]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, pow_add, div_eq_mul_inv,
    ENNReal.mul_inv (by simp) (by simp), ENNReal.inv_pow, ENNReal.inv_pow]
  ring

/-- `epsS` is `εS = 25·2^-133` in the certificate's units. -/
theorem epsS_eq : (25 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 133 = ENNReal.ofReal epsS := by
  rw [epsS]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

/-- **ARCH-7's rows at `εS`, in the certificate's units** (one candidate): every `E2` group's
`sz_escape_grind` bound is `≤ εS`. -/
theorem table_arch7_εS :
    grpEpsE 1 1 1 ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 ∧ grpEpsE 1 2 2 ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 ∧
      grpEpsE 1 3 3 ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 ∧ grpEpsE 1 46 7 ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  simp only [grpEpsE_eq, epsS_eq]
  obtain ⟨h1, h2, h3, h4⟩ := (table_min).1
  exact ⟨ENNReal.ofReal_le_ofReal (by exact_mod_cast h1), ENNReal.ofReal_le_ofReal (by exact_mod_cast h2),
    ENNReal.ofReal_le_ofReal (by exact_mod_cast h3), ENNReal.ofReal_le_ofReal (by exact_mod_cast h4)⟩

end LeanVM.Parameters

end ScopeLvmE2Grind

section ScopeLvmWhirLevelFinal
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/LevelFinal.lean` (formal rev 40f877dc) as
-- `LvmWhirLevelFinal` for lvm (WP-7). Changed: the level is lvm's (no proof of work, positions `per` per challenge,
-- the opening of commitment `cidx c₀ n₀ i`, predicates on the opening's view); the glue is `glueLv`; and the doom
-- right after the residual is read is `ResC` — the residual's own doom `FinViol` (it violates the running claim, or
-- its encoding is not in the list of the folded word) — which leanVM's `AfterFold` implies and which the query step
-- needs (`exists_agreeSet_finViol`). `ResC` is the doom of a `Spec.ret` placed after the reads, so that an accepting
-- run that is not doomed there has `Enc(f) ∈ Λ(folded word)` (`LvmWhirDoom`, for the extractor).
/-
  LeanVM.Protocol.Whir.Sound.LevelFinal

  The specification of the final WHIR level: the fold rounds, the residual, the query group with
  `λ`, the tail rounds and the terminal check.
-/



-- ===== merged from `LvmWhirTail` (GOLF module merge: `LvmWhirTail.lean` is now a stub importing `LvmWhirLevelFinal`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Tail.lean` (formal rev 40f877dc) as `LvmWhirTail` for lvm (WP-7).
/-
  LeanVM.Protocol.Whir.Sound.Tail

  The final level's tail rounds and terminal check: the residual `f_final` violates the running
  claim, each tail round keeps it violated except at two challenges, and the terminal check
  rejects a violated claim.
-/

/-!
# The tail rounds

On the final level the prover sends the residual table `f_final` (`2^κ` entries), so no list is
involved: after the query group the verifier holds a claim about `f_final` itself, and the tail
(`LeanVM.Protocol.Verifier.tailRounds`, `crates/verifier/src/whir.rs:237-246` at leanVM
`40f877dc`) is a plain sumcheck on it.

* `tailMsg τ res n`: the residual folded by the tail challenges `τ` so far, as a message on `n`
  lane bits (the remaining variables) and no message bits.
* `TailInv`: the residual has `2^(|τ| + n)` entries, the running weight is multiaffine, the round
  polynomial sums to the target, and the folded residual violates the running claim.
* `tailSpec`: each tail round escapes with probability at most `eTail = 2/|E|`
  (`card_sumcheck_bad_le`), and the rounds return `TailDone`: the fully folded residual,
  `multilinear_eval(f_final, τ)`, times the running weight at `τ` differs from the final target.
* `tailDone_ne`: the terminal check `weight · multilinear_eval(residual, tail) = target` fails under
  `TailDone`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

section

/-- The residual table as an integer-indexed oracle. -/
def resO (res : List E) : ℕ → Unit → E := fun j _ ↦ res.getD j 0

/-- The residual folded by the tail challenges `τ`, on the `n` remaining variables. -/
def tailMsg (τ res : List E) (n : ℕ) : (Fin n → Bool) → (Fin 0 → Bool) → E :=
  fun u _ ↦ foldsN τ (resO res) (bitsToNat u) ()

variable (ℓ₀ : ℕ) (w : List E → E) (s : WhirStateT) (res : List E)

/-- **The tail invariant**: the folded residual violates the running claim. -/
def TailInv (τ : List E) (n : ℕ) (target : E) (quad : List E) : Prop :=
  res.length = 2 ^ (τ.length + n) ∧ IsMultiaffine (τ.length + n) (runW w ℓ₀ s) ∧
    QuadOK quad target ∧ claimSum (fun r ↦ runW w ℓ₀ s (τ ++ r)) (tailMsg τ res n) ≠ target

/-- After a tail challenge `c`. -/
def TailMid (τ : List E) (n : ℕ) (c : E) (quad : List E) : Prop :=
  res.length = 2 ^ (τ.length + 1 + n) ∧ IsMultiaffine (τ.length + 1 + n) (runW w ℓ₀ s) ∧
    claimSum (fun r ↦ runW w ℓ₀ s ((τ ++ [c]) ++ r)) (tailMsg (τ ++ [c]) res n) ≠ polyEval quad c

/-- At the end of the tail. -/
def TailDone (τ : List E) (t : E) : Prop :=
  res.length = 2 ^ τ.length ∧ claimSum (fun r ↦ runW w ℓ₀ s (τ ++ r)) (tailMsg τ res 0) ≠ t

variable {ℓ₀ w s res}

theorem foldRows_tailMsg (τ : List E) (n : ℕ) (c : E) :
    foldRows c (tailMsg τ res (n + 1)) = tailMsg (τ ++ [c]) res n := by
  funext u x
  simp [foldRows, tailMsg, bitsToNat_cons, foldsN, List.foldl_append, foldN, add_comm]

open Classical in
/-- A tail round escapes at at most two challenges. -/
theorem card_tailBad_le (τ : List E) (n : ℕ) (target : E) (quad : List E)
    (h : TailInv ℓ₀ w s res τ (n + 1) target quad) :
    (univ.filter fun c ↦ ¬ TailMid ℓ₀ w s res τ n c quad).card ≤ 2 := by
  obtain ⟨hlen, hma, ⟨c₀, c₁, c₂, rfl, hσ⟩, hviol⟩ := h
  have hΦ : IsMultiaffine (n + 1 + 0) fun r ↦ runW w ℓ₀ s (τ ++ r) := hma.append τ rfl
  have hc := card_sumcheck_bad_le _ hΦ (tailMsg τ res (n + 1)) target c₀ c₁ c₂ hσ hviol
  refine (Finset.card_le_card fun c hc' ↦ ?_).trans hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, TailMid, not_and, not_not] at hc' ⊢
  have := hc' (by rw [hlen]; congr 1; omega) (by
    rw [show τ.length + 1 + n = τ.length + (n + 1) by omega]; exact hma)
  rw [← this, foldRows_tailMsg]
  simp

variable (ℓ₀ w s res)

/-- **The tail rounds' specification.** -/
noncomputable def tailSpec {εmax : ENNReal} (hεT : eTail ≤ εmax) :
    (n : ℕ) → (τ : List E) → (target : E) → (quad : List E) →
      Spec (tailRoundsT n target quad) (fun _ ↦ TailInv ℓ₀ w s res τ n target quad)
        (fun x _ ↦ TailDone ℓ₀ w s res (τ ++ x.1) x.2) εmax eTail 0
  | 0, τ, target, quad => (Spec.ret ([], target)).mono
      (fun _ h ↦ ⟨by simpa using h.1, by simpa using h.2.2.2⟩) (fun _ _ h ↦ h) le_rfl zero_le
      le_rfl
  | n + 1, τ, target, quad =>
    ((Spec.sampleE (Pre := fun _ ↦ TailInv ℓ₀ w s res τ (n + 1) target quad)
        (Post := fun c _ ↦ TailMid ℓ₀ w s res τ n c quad) (εmax := εmax) (T := 0) eTail
        fun _ hp ↦ by
          rw [eTail, ENNReal.div_eq_inv_mul]
          gcongr
          exact_mod_cast card_tailBad_le τ n target quad hp).bind' fun c ↦
      Spec.ite (c := n = 0)
        (fun hn ↦ (Spec.ret ([c], polyEval quad c)).mono (fun _ h ↦ by
          subst hn
          exact ⟨by simpa using h.1, by simpa using h.2.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
        (fun _ ↦ (roundPolyInv (fun _ ↦ TailMid ℓ₀ w s res τ n c quad) (polyEval quad c)
            (T := eTail) hεT).bind' fun quad' ↦
          ((tailSpec hεT n (τ ++ [c]) (polyEval quad c) quad').mono
            (fun _ h ↦ ⟨by simpa using h.2.1, by simpa using h.2.2.1, h.1, by
              simpa using h.2.2.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun x ↦
            (Spec.ret (c :: x.1, x.2)).mono (fun _ h ↦ by simpa using h) (fun _ _ h ↦ h) le_rfl
              le_rfl le_rfl)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

/-- **The terminal check fails** at the end of the tail. -/
theorem tailDone_ne {τ : List E} {t : E} (h : TailDone ℓ₀ w s res τ t) :
    ¬ runW w ℓ₀ s τ * multilinearEval res τ = t := by
  obtain ⟨hlen, hviol⟩ := h
  rw [claimSum_zero] at hviol
  rw [multilinearEval_eq_foldsN res τ hlen]
  intro heq
  apply hviol
  rw [Fintype.sum_unique]
  simp only [bitsL_zero, List.append_nil, tailMsg]
  have hb : bitsToNat (Fin.elim0 : Fin 0 → Bool) = 0 := by simp [bitsToNat]
  rw [hb]
  exact heq

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirTail` =====

/-!
# The final level

`whirLevelsUd μ ℓ₀ per c₀ n₀ g dir w i [level] s` is, definitionally, `finProg`: the fold rounds, the
residual `f_final` (`2^κ` scalars), positions, `λ`, opening, the query intro polynomial, the glue
(`λ^(1+q)` for the consistency claims), with `dir` the direct check of the opened positions
against `Enc(f_final)` (a `require`: doom is kept), the tail rounds and the terminal check
`weight · multilinear_eval(f_final, tail) = target` (leanVM `crates/verifier/src/whir.rs:167-260`
at `40f877dc`, without the proof of work).

Doom: `AfterFold` after the fold rounds (`A(r−1, ℓ)`); after the residual `ResC`: the bookkeeping
(`FinBook`) and `FinViol` of the residual; after the query group `GlueFinC`: `f_final` violates the
glued claim (`escRet_queryFrag_le_finViol`); then the tail invariant (`TailInv`, `tailSpec`) and
the failing terminal check (`tailDone_ne`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

section

section Program

variable (μ ℓ₀ per c₀ n₀ g : ℕ) (dir : Bool) (w : List E → E) (i : ℕ) (level : Whir.Level)

/-- After the query group of the final level. -/
def finFinish (r : WhirStateT × List E) (residual : List E) (qs : List ℕ) (lam : E)
    (words : List (List K)) : VerifierProgram Unit :=
  (sumcheckRoundPoly 3 (enfOf i r.2 qs lam words) none).bind fun hq ↦
    (if dir then VerifierProgram.require (directOK (μ - r.1.folds.length) level.logInvRate residual
        qs (if i = 0 then words.map fun row ↦ row.reverse.map ofK else words.map extRow) r.2)
      else pure ()).bind fun _ ↦
    (tailRoundsT (μ - r.1.folds.length) (glueLv μ i r qs lam words hq).target
      (glueLv μ i r qs lam words hq).quad).bind fun x ↦
      VerifierProgram.require (runW w ℓ₀ (glueLv μ i r qs lam words hq) x.1 *
        multilinearEval residual x.1 = x.2)

/-- After the fold rounds of the final level. -/
def finTail (r : WhirStateT × List E) : VerifierProgram Unit :=
  (readScalars (2 ^ (μ - r.1.folds.length))).bind fun residual ↦
  (grindPre g).bind fun _ ↦ (powCheck g).bind fun _ ↦
  (samplePositions per (μ - r.1.folds.length + level.logInvRate) level.queries).bind fun qs ↦
  sampleChallenge.bind fun lam ↦ (queryOpenings (cidx c₀ n₀ i) qs).bind fun words ↦
    finFinish μ ℓ₀ dir w i level r residual qs lam words

/-- The final level, unfolded. -/
def finProg (s : WhirStateT) : VerifierProgram Unit :=
  (foldRoundsT level.fold s []).bind fun r ↦ finTail μ ℓ₀ per c₀ n₀ g dir w i level r

/-- **`whirLevelsUd` on the final level is `finProg`.** -/
theorem whirLevels_fin (s : WhirStateT) :
    whirLevelsUd μ ℓ₀ per c₀ n₀ g dir w i [level] s = finProg μ ℓ₀ per c₀ n₀ g dir w i level s := rfl

end Program

section Doom

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (ℓ pre : ℕ)

/-- `AfterFold` without its violation: the bookkeeping after the fold rounds. -/
def FinBook (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  (r.1.folds.length = pre + r.2.length ∧ r.2.length ≤ ℓ ∧ P.κ + pre + ℓ = μ ∧ GluedOK μ r.1 ∧
    QuadOK r.1.quad r.1.target) ∧ ShapeOK i P ℓ cs ∧ r.2.length = ℓ

/-- The level's word folded by all its challenges. -/
def foldedW (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) : Fin P.n → E :=
  fun v ↦ foldsN r.2 (laneO i cs P.n) 0 v

/-- **After the residual** `res`: the bookkeeping and the residual's doom `FinViol` (it violates
the running claim, or its encoding is not in the list of the folded word). -/
def ResC (r : WhirStateT × List E) (res : List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  (res.length = 2 ^ (μ - r.1.folds.length) ∧ FinBook μ i P ℓ pre r cs) ∧
    FinViol P (foldedW i P r cs) (runW w ℓ₀ r.1) r.1.target (resMsg res)

/-- After the query group of the final level: the residual violates the glued claim. -/
def GlueFinC (r : WhirStateT × List E) (res : List E) (g : List ℕ × E × List (List K))
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  (res.length = 2 ^ (μ - r.1.folds.length) ∧ FinBook μ i P ℓ pre r cs) ∧
    ∑ x : Fin P.κ → Bool, runW w ℓ₀ (glueLv μ i r g.1 g.2.1 g.2.2 []) (bitsL x) * resMsg res x ≠
      (glueLv μ i r g.1 g.2.1 g.2.2 []).target

end Doom

section Lemmas

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P : LevelCode} {ℓ pre : ℕ}

theorem finBook_κ {r : WhirStateT × List E} {cs : List (ℕ × ℕ × Word)}
    (h : FinBook μ i P ℓ pre r cs) : μ - r.1.folds.length = P.κ := by
  obtain ⟨⟨hl, -, hκ, -⟩, -, hr⟩ := h
  omega

/-- **The residual's doom from the fold rounds' doom.** -/
theorem resC_of_afterFold {r : WhirStateT × List E} {cs : List (ℕ × ℕ × Word)} {res : List E}
    (h : AfterFold μ ℓ₀ w i P ℓ pre r cs) (hres : res.length = 2 ^ (μ - r.1.folds.length)) :
    ResC μ ℓ₀ w i P ℓ pre r res cs := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5, hviol⟩, hsh⟩, hlf⟩ := h
  refine ⟨⟨hres, ⟨h1, h2, h3, h4, h5⟩, hsh, hlf⟩, finViol_of_viol P _ _ _ ?_ _⟩
  rwa [hlf, Nat.sub_self, rowsOf_zero] at hviol

/-- The tail's starting claim is the residual's inner product on the message cube. -/
theorem claimSum_tailMsg_nil {n κ : ℕ} (h : n = κ) (Φ : List E → E) (res : List E) :
    claimSum (fun r ↦ Φ ([] ++ r)) (tailMsg [] res n) =
      ∑ x : Fin κ → Bool, Φ (bitsL x) * resMsg res x := by
  subst h
  simp only [claimSum, List.nil_append, Fintype.sum_unique, bitsL_zero, List.append_nil]
  rfl

/-- **The tail invariant at the start of the tail.** -/
theorem tailInv_start (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) (r : WhirStateT × List E)
    (res : List E) (g : List ℕ × E × List (List K)) (hq : List E) (cs : List (ℕ × ℕ × Word))
    (hglue : GlueFinC μ ℓ₀ w i P ℓ pre r res g cs)
    (hhq : QuadOK hq (enfOf i r.2 g.1 g.2.1 g.2.2)) :
    TailInv ℓ₀ w (glueLv μ i r g.1 g.2.1 g.2.2 hq) res [] (μ - r.1.folds.length)
      (glueLv μ i r g.1 g.2.1 g.2.2 hq).target (glueLv μ i r g.1 g.2.1 g.2.2 hq).quad := by
  obtain ⟨⟨hres, hbook⟩, hviol⟩ := hglue
  have hκm := finBook_κ hbook
  obtain ⟨⟨h1, -, h3, hg, hquad⟩, -, hlf⟩ := hbook
  have hgl : GluedOK μ (glueLv μ i r g.1 g.2.1 g.2.2 hq) := gluedOK_glueLv hg _ _ _ _
  have hfl : (glueLv μ i r g.1 g.2.1 g.2.2 hq).folds = r.1.folds := glueLv_folds _ _ _ _ _
  refine ⟨by simpa using hres, ?_, ?_, ?_⟩
  · have := isMultiaffine_runW hw hℓ₀ _ (by rw [hfl, h1, hlf]; (clear * - hκm h3; omega)) hgl
    rw [hfl, List.length_nil, Nat.zero_add] at *; assumption
  · rw [glueLv, glue_one]
    exact quadOK_zipWith hquad hhq _
  · rw [claimSum_tailMsg_nil hκm]
    have hr : runW w ℓ₀ (glueLv μ i r g.1 g.2.1 g.2.2 hq) =
        runW w ℓ₀ (glueLv μ i r g.1 g.2.1 g.2.2 []) := by rw [glueLv_runW, glueLv_runW]
    have ht : (glueLv μ i r g.1 g.2.1 g.2.2 hq).target =
        (glueLv μ i r g.1 g.2.1 g.2.2 []).target := by rw [glueLv_target, glueLv_target]
    rw [hr, ht]
    exact hviol

end Lemmas

/-! ## The specification -/

/-- The arithmetic of the final level. -/
structure FinHyp (μ ℓ₀ per c₀ n₀ : ℕ) (w : List E → E) (P : LevelCode) (level : Whir.Level)
    (pre : ℕ) : Prop where
  hw : IsMultiaffine μ w
  hℓ₀ : ℓ₀ ≤ μ
  hP : P.κ + pre + level.fold = μ
  hR : P.R = level.logInvRate
  hc : c₀ < n₀
  hper : 1 ≤ per
  hpd : per * (P.κ + P.R) ≤ 192

/-- `n + 1` scalars keep a commitment invariant, with lead `0` (leanVM `readNInv` at `n + 1`,
before its lead is raised to the follower's). -/
noncomputable def readNInvSucc (I : CInv) {εmax T : ENNReal} (hT : T ≤ εmax) (n : ℕ) :
    Spec (readScalars (n + 1)) (fun h ↦ I (commits h))
      (fun xs h ↦ xs.length = n + 1 ∧ I (commits h)) εmax 0 T :=
  (readInv I (T := T) hT).bind' fun x ↦
    (readNInv I hT n).bind' fun xs ↦
      (Spec.ret (x :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl
        le_rfl le_rfl

variable {μ ℓ₀ per c₀ n₀ g : ℕ} {dir : Bool} {w : List E → E} {i : ℕ} {P : LevelCode} {level : Whir.Level}
  {pre : ℕ} {εmax : ENNReal}

/-- The query group of the final level, the tail and the terminal check, from the residual's
doom. -/
noncomputable def finQuerySpec (H : FinHyp μ ℓ₀ per c₀ n₀ w P level pre) (hg : g ≤ 192)
    (hQlt : eQueryFinal P level.queries < 1) (hεT : eTail ≤ εmax)
    (r : WhirStateT × List E) (res : List E) :
    Spec ((queryFragG g per (μ - r.1.folds.length + level.logInvRate) level.queries
        (cidx c₀ n₀ i)).bind fun g ↦ finFinish μ ℓ₀ dir w i level r res g.1 g.2.1 g.2.2)
      (fun h ↦ ResC μ ℓ₀ w i P level.fold pre r res (viewC c₀ n₀ (commits h)))
      (fun _ _ ↦ False) εmax ((2 : ENNReal)⁻¹ ^ g * eQueryFinal P level.queries) 0 :=
  ((Spec.ofNoMove (p := queryFragG g per (μ - r.1.folds.length + level.logInvRate) level.queries
        (cidx c₀ n₀ i))
      (Pre := fun h ↦ ResC μ ℓ₀ w i P level.fold pre r res (viewC c₀ n₀ (commits h)))
      (Post := fun g h ↦ GlueFinC μ ℓ₀ w i P level.fold pre r res g (viewC c₀ n₀ (commits h)))
      (εmax := εmax) (T := 0) (noMoves_queryFragG _ _ _ _ _).noMove
      ((grind_disc_le g _).trans_lt hQlt) fun h₀ hp ↦ by
        obtain ⟨⟨hres, hbook⟩, hD⟩ := hp
        have hκm := finBook_κ hbook
        have hd : μ - r.1.folds.length + level.logInvRate = P.κ + P.R := by rw [hκm, H.hR]
        have hlf : r.2.length = level.fold := hbook.2.2
        have hW' := commits_cidx H.hc (shapeOK_word hbook.2.1).1
        rw [hd]
        refine escRet_queryFragG_le_finViol g hg P per level.queries (cidx c₀ n₀ i) H.hper H.hpd h₀ hW'
          _ (runW w ℓ₀ r.1) r.1.target (resMsg res) hD
          (fun g cs ↦ GlueFinC μ ℓ₀ w i P level.fold pre r res g (viewC c₀ n₀ cs))
          fun qs lam hr hlen hv ↦ ⟨⟨hres, hbook⟩, ?_⟩
        rw [glueLv_runW, glueLv_target, enfOf_eq hbook.2.1 r.2 hlf qs hr lam, hκm]
        exact hv).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun g ↦
    (roundPolyInv (fun cs ↦ GlueFinC μ ℓ₀ w i P level.fold pre r res g (viewC c₀ n₀ cs))
        (enfOf i r.2 g.1 g.2.1 g.2.2) (T := eTail) hεT).bind' fun hq ↦
      (Spec.ite (c := dir = true)
          (fun _ ↦ Spec.require (Post := fun _ h ↦ QuadOK hq (enfOf i r.2 g.1 g.2.1 g.2.2) ∧
              GlueFinC μ ℓ₀ w i P level.fold pre r res g (viewC c₀ n₀ (commits h)))
            fun _ hp _ ↦ hp)
          (fun _ ↦ (Spec.ret (Post := fun _ h ↦ QuadOK hq (enfOf i r.2 g.1 g.2.1 g.2.2) ∧
              GlueFinC μ ℓ₀ w i P level.fold pre r res g (viewC c₀ n₀ (commits h))) ()).congr
            (VerifierProgram.pure_eq ()).symm)).bind' fun _ ↦
      ((tailSpec ℓ₀ w (glueLv μ i r g.1 g.2.1 g.2.2 hq) res hεT (μ - r.1.folds.length) []
          (glueLv μ i r g.1 g.2.1 g.2.2 hq).target (glueLv μ i r g.1 g.2.1 g.2.2 hq).quad).mono
        (fun h hp ↦ tailInv_start H.hw H.hℓ₀ r res g hq _ hp.2 hp.1)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun x ↦
        Spec.require fun _ hd hc ↦ tailDone_ne ℓ₀ w _ res (by simpa using hd) hc

/-- After the fold rounds of the final level: the residual (whose doom `ResC` is the doom of the
boundary after its last scalar), then the query group. -/
noncomputable def finTailSpec (H : FinHyp μ ℓ₀ per c₀ n₀ w P level pre) (hg : g ≤ 192)
    (hQlt : eQueryFinal P level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ g * eQueryFinal P level.queries ≤ εmax)
    (hεT : eTail ≤ εmax) (r : WhirStateT × List E) :
    Spec (finTail μ ℓ₀ per c₀ n₀ g dir w i level r)
      (fun h ↦ AfterFold μ ℓ₀ w i P level.fold pre r (viewC c₀ n₀ (commits h)))
      (fun _ _ ↦ False) εmax 0 0 :=
  Spec.congr (p := (readScalars (2 ^ (μ - r.1.folds.length) - 1 + 1)).bind fun res ↦
      (VerifierProgram.ret res).bind fun res ↦ (grindPre g).bind fun _ ↦
        (queryFragG g per (μ - r.1.folds.length + level.logInvRate) level.queries
          (cidx c₀ n₀ i)).bind fun g ↦ finFinish μ ℓ₀ dir w i level r res g.1 g.2.1 g.2.2)
    (by
      rw [Nat.sub_add_cancel Nat.one_le_two_pow]
      simp only [finTail, VerifierProgram.ret_bind]
      congr 1
      funext res
      congr 1
      funext _
      exact (query_bindG per g (cidx c₀ n₀ i) _ _ _).symm)
    ((readNInvSucc (fun cs ↦ AfterFold μ ℓ₀ w i P level.fold pre r (viewC c₀ n₀ cs))
        (T := (2 : ENNReal)⁻¹ ^ g * eQueryFinal P level.queries) hεQ
        (2 ^ (μ - r.1.folds.length) - 1)).bind fun res ↦
      ((Spec.ret (Post := fun res h ↦ ResC μ ℓ₀ w i P level.fold pre r res
          (viewC c₀ n₀ (commits h))) (εmax := εmax)
          (T := (2 : ENNReal)⁻¹ ^ g * eQueryFinal P level.queries) res).mono
        (fun _ hp ↦ resC_of_afterFold hp.2 (by
          rw [hp.1, Nat.sub_add_cancel Nat.one_le_two_pow])) (fun _ _ h ↦ h) le_rfl le_rfl
          le_rfl).bind fun res ↦
        (grindPreInv (fun cs ↦ ResC μ ℓ₀ w i P level.fold pre r res (viewC c₀ n₀ cs)) g
          hεQ).bind fun _ ↦ finQuerySpec H hg hQlt hεT r res)

/-- **The specification of the final level.** -/
noncomputable def finSpec (H : FinHyp μ ℓ₀ per c₀ n₀ w P level pre) (hg : g ≤ 192)
    (hεF : eFold P level.fold ≤ εmax) (hQlt : eQueryFinal P level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ g * eQueryFinal P level.queries ≤ εmax) (hεT : eTail ≤ εmax)
    (s : WhirStateT) :
    Spec (whirLevelsUd μ ℓ₀ per c₀ n₀ g dir w i [level] s)
      (fun h ↦ LevelPre μ ℓ₀ w i P level.fold pre s (viewC c₀ n₀ (commits h)))
      (fun _ _ ↦ False) εmax εmax 0 :=
  (((foldRoundsSpec μ ℓ₀ w i P level.fold pre (viewC c₀ n₀)
      (fun cs ↦ ShapeOK i P level.fold (viewC c₀ n₀ cs)) H.hw H.hℓ₀ hεF level.fold s []).bind'
      fun r ↦ finTailSpec H hg hQlt hεQ hεT r).mono
    (fun _ hp ↦ ⟨⟨hp.1, hp.2⟩, by simp⟩) (fun _ _ h ↦ h) le_rfl hεF le_rfl).congr
    (whirLevels_fin μ ℓ₀ per c₀ n₀ g dir w i level s).symm

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirLevelFinal

section ScopeLvmWhirMidJ




-- The packed certificate uses the affine combiner. Keep the original module dependencies.

end ScopeLvmWhirMidJ

section ScopeLvm6Format
/-
# The lvm6 wire format: shapes, header, codec and schedule (WP S; `FORMAT6.md` v2.2 §1–§7, §S)

The data every implementation of the lvm6 verifier must agree on byte for byte (`FORMAT6.md`,
normative; **Category B**: transcribed, the Lean is wrong if it deviates from that file):

* the codec (§1): little-endian lanes, `E` scalars `c₀ ‖ c₁` (16 bytes), digests as 32 bytes;
* a parsed **view** of the header, `Hdr` (with `vk`), its bytes `hdrBytes`, the parser `parseHdr`,
  `HdrWF`, the statement `stmtOf` and the statement check `stmtOk` (§2): what `node6` reads. The
  scheme's statement is the header's **bytes** (V1's `Lvm6.V.scheme6V`: `hdr6`, `hdrOkWith`, `enc6`,
  `q06`, `magic6` are V1's and are not restated here);
* the challenge `chal6`, the proof-of-work lane `powLane` and the grind test `powOK6` (§4), tied to
  the scheme's `chalOf` (`e2OfE_chalOf`, `powOK6_iff`); the query positions `posOf` (§5);
* the schedule (§6) as a list of V1's `Item`s (`Lvm6.V.Item`, with `B` and `pos`), generated from a
  `Shape` record by `sched6`; the levels as V1's `Lev`s (`Shape.levs`); `toV sh`, the `VShape` the
  scheme walks. The counts are V1's: `qSOf` (queries, with `q₀` and the seed), `bodyLen`,
  `piLenOf`, the length rule `fsLenOK`. **`sched6_P18`** (in `Lvm6P18Park` since INT11, with `P18`'s other
  counts) proves `sched6 P18` equal to V1's `sched18` (its fixed parts `s61 … s66`), so there is one schedule.

`P18` is the season's shape, `T15` refv's three-level test shape (not normative; its Keccak
constants are `P18`'s, so only `shapeOK` holds for it, not `stackOK`). The sub-schedules of
`FORMAT6.md` §T and §6.4 (sponge caller and link, typed phases, mini-bus) are the four lists of a
`SubT` record carried by the `Shape`; `subT18` has them all frozen (sponge: CB's §T freeze; typed
phases and mini-bus: FORMAT6 v2.3 §6.4), and `P18.phiVars = 43` (v2.3: `κ ∈ E^2`, `r_x ∈ E^20`,
`r_y ∈ E^21`).

Deviations from the sketch in §S: the view's `Hdr.b`, `Hdr.n` are `UInt64` (the 8-byte fields);
`fsLenOK` takes the shape; `hdrOk`, `enc6`, `q06` are V1's, on header bytes.
-/








set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-! ## Codec (§1) -/

/-- Byte strings. -/
abbrev Bytes : Type := List UInt8

/-- A lane as 8 bytes, little-endian. -/
def le64 (w : UInt64) : Bytes := (List.range 8).map (byteOf w)

/-- An `E` scalar `c₀ + c₁·y` as 16 bytes: `c₀` then `c₁`. -/
def eBytes (y : E2) : Bytes := le64 (K.lane y.re) ++ le64 (K.lane y.im)

/-- The lane at byte offset `o` (bytes past the end read as zero). -/
def rdU64 (p : Bytes) (o : ℕ) : UInt64 := K.lane (Lvm.FS.kOfBytes (p.drop o))

/-- The `E` scalar at byte offset `o`. -/
def rdE (p : Bytes) (o : ℕ) : E2 := ⟨Lvm.FS.kOfBytes (p.drop o), Lvm.FS.kOfBytes (p.drop (o + 8))⟩

/-- The digest at byte offset `o`. -/
def rdD (p : Bytes) (o : ℕ) : Digest := Lvm.FS.dg (p.drop o)

/-! ## The header (§2) -/

/-- The zero digest (`c'` in leaf mode). -/
def zeroD : Digest := Vector.replicate 32 0

/-- **The header** of an `S` proof: the mode `b` (0 leaf, 1 node), the leaf size `n`, the data
root `h`, the left child's statement `c'` and the accumulator input `accIn = (pt, y)`. -/
structure Hdr where
  /-- `0`: leaf mode (step 1); `1`: node mode. -/
  b : UInt64
  /-- The number of blocks of the leaf's data. -/
  n : UInt64
  /-- The claimed data root. -/
  h : Digest
  /-- The left child's statement (zero in leaf mode). -/
  c' : Digest
  /-- The signer's public key (checked against `V_S`'s argument). -/
  vk : Digest
  /-- The accumulator input: a point of `E^v` and a value. -/
  accIn : List E2 × E2

/-- The header's bytes: magic, `b`, `n`, `h`, `c'`, `vk`, `pt`, `y` (`|HDR| = 136 + 16v`). -/
def hdrBytes (x : Hdr) : Bytes :=
  V.magic6 ++ le64 x.b ++ le64 x.n ++ x.h.toList ++ x.c'.toList ++ x.vk.toList ++
    x.accIn.1.flatMap eBytes ++
    eBytes x.accIn.2

/-- The statement a header proves: `L = leafStmt h n`, and `nodeStmt c' L` in node mode. -/
def stmtOf (x : Hdr) : Digest :=
  if x.b = 0 then leafStmtF x.h x.n.toNat else nodeStmtF x.c' (leafStmtF x.h x.n.toNat)

/-- **The statement check** of §2: `c` is the header's statement. -/
def stmtOk (c : Digest) (x : Hdr) : Bool := decide (c = stmtOf x)

/-! ## Challenges (§4, §5) -/

/-- **The challenge** of an answer: lanes 0 and 1 as `c₀ + c₁·y`. -/
def chal6 (a : Digest) : E2 := ⟨Lvm.FS.kOfBytes a.toList, Lvm.FS.kOfBytes (a.toList.drop 8)⟩

/-- The proof-of-work lane of an answer: lane 2 (bytes 16–23). -/
def powLane (a : Digest) : UInt64 := rdU64 a.toList 16

/-- **A ground group of grind `g` passes** on the answer `a`: its PoW lane is below `2^(64−g)`. -/
def powOK6 (g : ℕ) (a : Digest) : Bool := decide ((powLane a).toNat < 2 ^ (64 - g))

/-- The positions a draw gives at a level of `2^ht` positions: `N = c₀ + 2^64·c₁`, then
`(N >> (j·ht)) mod 2^ht` for `j < ⌊128/ht⌋`. -/
def posOf (ht : ℕ) (a : Digest) : List ℕ :=
  let N := (rdU64 a.toList 0).toNat + 2 ^ 64 * (rdU64 a.toList 8).toNat
  (List.range (128 / ht)).map fun j => N / 2 ^ (j * ht) % 2 ^ ht

/-! ## Shapes and the schedule (§5, §6) -/

/-- One WHIR level (§5 table, §6.6). -/
structure Level where
  /-- `2^ht` positions. -/
  ht : ℕ
  /-- The cap is `2^lv` nodes. -/
  lv : ℕ
  /-- The bytes of a leaf. -/
  leafB : ℕ
  /-- The number of openings. -/
  nOpen : ℕ
  /-- The fold rounds `ℓ` of the level. -/
  fold : ℕ
  /-- The grind of a fold round. -/
  gFold : ℕ
  /-- The grind of the OOD sample after this level's commitment. -/
  gOod : ℕ
  /-- The grind of the level's position draws. -/
  gQuery : ℕ
deriving Inhabited, DecidableEq, Repr

/-- The grinds of the round groups outside WHIR (`P.groups`); one record serves both Keccak
batches. -/
structure Grinds where
  /-- Tree wiring point `ρ`. -/
  rho : ℕ
  /-- Tree fold challenge `u`. -/
  u : ℕ
  /-- Segment and lane point. -/
  seg : ℕ
  /-- Layer point `s` (pack product). -/
  layer : ℕ
  /-- Eq-mode pack and segment rounds. -/
  eqR : ℕ
  /-- Plain position rounds. -/
  posR : ℕ
  /-- Layer challenge `β`. -/
  beta : ℕ
  /-- Middle-state opening rounds. -/
  outR : ℕ
  /-- Input opening rounds. -/
  inR : ℕ
  /-- WHIR tail rounds. -/
  tail : ℕ
deriving Inhabited, DecidableEq, Repr

/-- **A schedule item** (§6): V1's `Lvm6.V.Item` (`E k`, `K k`, `cap i`, `G g`, `D k`, the bind `B`,
the position group `pos i g` = `G(g)`, `D(draws − 1)` of level `i`, `open i`). -/
abbrev Item : Type := V.Item

/-- **The sub-schedules not frozen yet** (`FORMAT6.md` §T): sponge caller and link, typed phases,
mini-bus. A parameter of the shape, so that `qSOf` and `bodyLen` stay kernel-checked. -/
structure SubT where
  /-- The sponge caller (instance point, output lanes against `Y`). -/
  spCaller : List Item
  /-- The sponge link. -/
  spLink : List Item
  /-- The typed phases. -/
  typed : List Item
  /-- The mini-bus. -/
  bus : List Item

/-- **A shape**: every constant of `FORMAT6.md`. -/
structure Shape where
  /-- `N★ = 2^logN` blocks. -/
  logN : ℕ
  /-- Tree batch: `2^κ` rows. -/
  κ : ℕ
  /-- Sponge batch: `2^κs` rows. -/
  κs : ℕ
  /-- The stack has `2^M` words. -/
  M : ℕ
  /-- Occupied lanes of a level-0 leaf. -/
  lanes : ℕ
  /-- `accIn.pt ∈ E^phiVars`. -/
  phiVars : ℕ
  /-- Keccak layers of the GKR (12). -/
  layers : ℕ
  /-- Scalars of a layer's pack product (47). -/
  prodLen : ℕ
  /-- Plain position rounds of a layer (11). -/
  posRounds : ℕ
  /-- The WHIR levels. -/
  levels : List Level
  /-- Scalars of the final polynomial. -/
  finalLen : ℕ
  /-- Tail sumcheck rounds. -/
  tail : ℕ
  /-- The grind of the ring-switching group. -/
  gRing : ℕ
  /-- The most stack claims `V_S` accepts. -/
  J₀ : ℕ
  /-- The level-0 list bound `L₀` (the batch group is priced at it). -/
  L₀ : ℕ
  /-- The grinds outside WHIR. -/
  gr : Grinds
  /-- The sub-schedules of §T. -/
  subT : SubT
  /-- The number of oracle queries of every accepted proof. -/
  qS : ℕ
  /-- The proof's length in bytes. -/
  piLen : ℕ
  /-- Whether §6.3 uses multi-segment (`D = 3, S = 8`) sponge GKR. -/
  spMulti : Bool := false
  /-- Whether §6.2 uses zero-midstate `16:1` packed RMFE (`D = 24, S = 1`, `Shape.tape`) tree GKR. -/
  treeTape : Bool := false

/-- `n` copies of a list of items. -/
def rep (n : ℕ) (l : List Item) : List Item := (List.replicate n l).flatten

/-- A sumcheck round `R(n, g)`: `n` scalars, then a ground group. -/
def rnd (n g : ℕ) : List Item := [.E n, .G g]

namespace Shape

variable (sh : Shape)

/-- Level `i`. -/
def lvl (i : ℕ) : Level := sh.levels.getD i default

/-- The variables left before level `i` folds. -/
def nu (i : ℕ) : ℕ := sh.M - ((sh.levels.take i).map (·.fold)).sum

/-- The words of a level's committed row: level 0's `2^ℓ` lanes (64), later levels `2^ℓ` scalars
as `2·2^ℓ` words. -/
def rowW (i : ℕ) : ℕ := if i = 0 then 2 ^ (sh.lvl 0).fold else 2 * 2 ^ (sh.lvl i).fold

/-- Level `i` as V1's `Lev`: height, cap, row width, occupied words (the lanes at level 0),
openings. -/
def lev (i : ℕ) : V.Lev :=
  ⟨(sh.lvl i).ht, (sh.lvl i).lv, sh.rowW i, if i = 0 then sh.lanes else sh.rowW i, (sh.lvl i).nOpen⟩

/-- The levels as V1's `Lev`s. -/
def levs : List V.Lev := (List.range sh.levels.length).map sh.lev

/-- One Keccak layer (`verify_layer`): product, `s`, eq-mode rounds over the pack coordinates and
the segment, plain position rounds, `t₀ t₁ t₂`, `β`. -/
def layer (κ : ℕ) : List Item :=
  [.E sh.prodLen, .G sh.gr.layer] ++ rep (κ - 3) (rnd 2 sh.gr.eqR) ++
    rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]

/-- The Keccak reduction of a batch of `2^κ` rows (§6.2 rows 6–10): segment and lane point,
`c_st`, the layers, the middle-state opening (6 slot rounds, `c_out`), the input opening
(4 low bits, the top row bit if `top`, 6 slot bits; then 64 slices). -/
def keccakCore (κ : ℕ) (top : Bool) : List Item :=
  [.G sh.gr.seg, .D 5, .E 1] ++ rep sh.layers (sh.layer κ) ++ rep 6 (rnd 2 sh.gr.outR) ++
    [.E 1] ++ rep (if top then 11 else 10) (rnd 2 sh.gr.inR) ++ [.E 64]

/-- One multi-segment Keccak layer (`D = 3, S = 8`, zero-RMFE): `κ + 3` eq-mode rounds (row + 3 seg bits). -/
def spLayerMulti (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 sh.gr.eqR) ++ rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]

/-- The multi-segment Keccak reduction core (`D = 3, S = 8`, zero-RMFE: 8 output rounds, 8 input rounds). -/
def spongeCoreMulti (κ : ℕ) : List Item :=
  [.G 4, .D 7, .E 1] ++ rep 3 (sh.spLayerMulti κ) ++ rep 8 (rnd 2 sh.gr.outR) ++
    [.E 1] ++ rep 8 (rnd 2 sh.gr.inR) ++ [.E 64]

/-- One zero-midstate `16:1` packed RMFE tree Keccak layer (`D = 24, S = 1`, `Shape.tape`,
`packBits = 4`): product (`E 47`), `s` (`G 6`), `κ − 4` eq-mode rounds (high row bits only),
plain position rounds, `t₀ t₁ t₂`, `β`. -/
def layerTape (κ : ℕ) : List Item :=
  [.E sh.prodLen, .G sh.gr.layer] ++ rep (κ - 4) (rnd 2 sh.gr.eqR) ++
    rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]

/-- The zero-midstate `16:1` packed RMFE Keccak reduction of a batch of `2^κ` rows (`D = 24, S = 1`,
no middle state): lane point (`G(3) D(4)`), 24 layers, input opening (`4` low row bits + top row
bit if `top` + `3` input-slot bits for slots `0..7`; then 64 slices). -/
def keccakCoreTape (κ : ℕ) (top : Bool) : List Item :=
  [.G sh.gr.seg, .D 4] ++ rep sh.layers (sh.layerTape κ) ++
    rep (if top then 8 else 7) (rnd 2 sh.gr.inR) ++ [.E 64]

/-- The Keccak reduction core used by §6.3 (12-layer or 3-layer multi-segment). -/
def spongeCore : List Item :=
  if sh.spMulti then sh.spongeCoreMulti sh.κs else sh.keccakCore sh.κs false

/-- §6.1: the stack's cap, a bind, its OOD point `z₀ ∈ E^M`, the value `y₀`. -/
def commitPart : List Item := [.cap 0, .B, .G (sh.lvl 0).gOod, .D (sh.M - 1), .E 1]

/-- §6.2 rows 1–5, then the reduction: `δ`, `ρ ∈ E^logN`, `D⁰ D¹`, `u`, `o₄ … o₂₄`. -/
def treePart : List Item :=
  [.K 4, .G sh.gr.rho, .D (sh.logN - 1), .E 8, .G sh.gr.u, .E 21] ++
    if sh.treeTape then sh.keccakCoreTape sh.κ true else sh.keccakCore sh.κ true

/-- §6.3: caller (§T), the reduction core, link (§T). -/
def spongePart : List Item := sh.subT.spCaller ++ sh.spongeCore ++ sh.subT.spLink

/-- §6.5: a bind, then one group: the two ring maps and `λ₀`. -/
def ringPart : List Item := [.B, .G sh.gRing, .D 32]

/-- §6.6, level `i`: fold rounds; then the high part, the next commitment, a bind, its OOD point
and value,
positions, `λ`, the openings; at the last level the final polynomial, positions, openings and
the tail rounds. -/
def levelPart (i : ℕ) : List Item :=
  rep (sh.lvl i).fold [.E 4, .G (sh.lvl i).gFold, .D 1] ++
    if i + 1 < sh.levels.length then
      [.E (sh.lvl i).fold, .B, .cap (i + 1), .B, .G (sh.lvl (i + 1)).gOod, .D (sh.nu (i + 1) - 1), .E 1,
        .pos i (sh.lvl i).gQuery, .D 1, .open i]
    else
      [.E sh.finalLen, .B, .pos i (sh.lvl i).gQuery, .open i] ++
        rep sh.tail (rnd 2 sh.gr.tail)

/-- §6.6, all levels. -/
def openPart : List Item := (List.range sh.levels.length).flatMap sh.levelPart

end Shape

/-- **The schedule** of a shape (§6, in `V_S`'s order: §6.1, §6.2, §6.3, §6.4, §6.5, §6.6). -/
def sched6 (sh : Shape) : List Item :=
  sh.commitPart ++ sh.treePart ++ sh.spongePart ++ sh.subT.typed ++ sh.subT.bus ++ sh.ringPart ++
    sh.openPart

/-- **The number of queries** of an accepted proof: `q₀`, the seed, and every query of the
schedule (V1's count). -/
def qSOf (sh : Shape) : ℕ := 2 + V.queriesOf sh.levs (sched6 sh)

/-- The length of `BODY` (V1's count). -/
def bodyLen (sh : Shape) : ℕ := V.bytesOf sh.levs (sched6 sh)

/-- The header's length: `136 + 16v`. -/
def hdrLen (sh : Shape) : ℕ := 136 + 16 * sh.phiVars

/-- **The seed query's length** (FORMAT6 v2.5: `a₀ ‖ HDR`, `168 + 16v`). -/
def seedLen (sh : Shape) : ℕ := 32 + hdrLen sh

/-- **The proof's length**. -/
def piLenOf (sh : Shape) : ℕ := hdrLen sh + bodyLen sh

/-- **The length rule** (§3) and the query cap (V1's `fsLenOK`). -/
def fsLenOK (sh : Shape) : Bool := V.fsLenOK sh.levs (sched6 sh)

/-- **The shape V1's scheme walks**: the leaf size, `v`, the levels and the schedule. -/
def toV (sh : Shape) : V.VShape := ⟨2 ^ sh.logN, sh.phiVars, sh.levs, sched6 sh⟩

/-- **Static consistency of the WHIR ladder** (refv's `Shape::check`): level 0 folds the 64 lanes
of a stack row and its leaf is the occupied lanes (at most 64), later leaves are `2^ℓ` scalars,
caps within the tree, positions fit one draw's 128 bits, the folds and tail use up the `M`
variables, the final polynomial is `2^tail + ℓ_last` scalars, and the levels' commitment shapes
`(ht, row width)` find their level (V1's `levsOK`: the scheme's caps and occupied words are keyed by
them; `T15` repeats a height). -/
def shapeOK (sh : Shape) : Bool :=
  !sh.levels.isEmpty && decide ((sh.lvl 0).fold = 5 ∨ (sh.lvl 0).fold = 6) &&
    decide (sh.lanes ≤ 2 ^ (sh.lvl 0).fold) &&
    decide ((sh.lvl 0).leafB = 8 * sh.lanes) &&
    (sh.levels.drop 1).all (fun lv => decide (lv.leafB = 16 * 2 ^ lv.fold)) &&
    sh.levels.all (fun lv => decide (lv.lv ≤ lv.ht) && decide (lv.ht ≤ 128) && decide (0 < lv.ht)) &&
    decide ((sh.levels.map (·.fold)).sum + sh.tail = sh.M) &&
    decide (sh.finalLen = 2 ^ sh.tail + (sh.lvl (sh.levels.length - 1)).fold) &&
    V.levsOK sh.levs

/-- **The Keccak batches fit the stack**: `κ = logN + 1`, `M = κ + 4` (zero-midstate `M = 22`) or
`M = κ + 6` (legacy 2-segment), `4 ≤ κs ≤ κ`. -/
def stackOK (sh : Shape) : Bool :=
  decide (sh.κ = sh.logN + 1) && decide (sh.M = sh.κ + (if sh.treeTape then 4 else 6)) &&
    decide (4 ≤ sh.κs) && decide (sh.κs ≤ sh.κ)

/-! ## The shapes -/

/-- The sub-schedules of `P18`, all frozen: the sponge caller and link of CB's §T freeze
(`Lvm6QKStmt.spCallerItems 13`, `linkItems 13`, copied here since that module imports this one:
13 draws and 25 scalars; 31 draws and 30 scalars), the typed phases and the mini-bus of FORMAT6
v2.3 §6.4a, §6.4b (84 draws and 176 scalars; 53 draws, 43 nonces, 194 scalars). -/
def subT18 : SubT where
  spCaller := rep 13 [.G 1] ++ [.E 25]
  spLink := rep 18 [.G 1] ++ rep 13 (rnd 2 2) ++ [.E 4]
  typed := rep 20 [.G 1] ++ rep 20 (rnd 2 2) ++ rnd 3 2 ++ rep 21 (rnd 2 2) ++ [.E 4, .E 4] ++
    rep 19 (rnd 2 2) ++ [.E 1] ++ rep 2 [.G 1] ++ rnd 44 6
  bus := [.G 16, .D 4, .E 2] ++ (List.range 6).flatMap fun k =>
    [.G 2] ++ rep (2 * k) (rnd 4 3) ++ [.E 4, .E 4, .E 4, .G (if k = 5 then 3 else 2), .D 1]

/-- The season's grinds outside WHIR (`P.groups`). -/
def grinds18 : Grinds := ⟨5, 1, 3, 6, 2, 2, 2, 2, 2, 2⟩

/-- **The season's shape** `P18` (`FORMAT6.md`): `N★ = 2^18`, `κ = 19`, `κs = 13`, `M = 25`,
46 lanes, the five WHIR levels of §5, `phiVars = 43`, the frozen sub-schedules `subT18`;
`qS = 4,349`, `|π| = 238,152`. -/
def P18 : Shape where
  logN := 18
  κ := 19
  κs := 13
  M := 25
  lanes := 46
  phiVars := 43
  layers := 12
  prodLen := 47
  posRounds := 11
  levels := [⟨21, 7, 368, 110, 6, 10, 18, 19⟩, ⟨20, 6, 256, 45, 4, 10, 18, 17⟩,
    ⟨19, 5, 256, 28, 4, 10, 18, 18⟩, ⟨18, 5, 256, 21, 4, 10, 18, 17⟩,
    ⟨17, 5, 256, 18, 4, 10, 18, 13⟩]
  finalLen := 12
  tail := 3
  gRing := 17
  J₀ := 1024
  L₀ := 111
  gr := grinds18
  subT := subT18
  qS := 4349
  piLen := 238152

/-- **refv's test shape** `T15` (`tools/refv/src/shape.rs`; not normative): `M = 15`, three levels
(folds 6, 3, 3; leaves of 368 and 128 bytes), grinds of 8–10 bits, no §T sub-schedules. Its
Keccak constants are `P18`'s (refv runs it for the opening), so `stackOK` does not hold. -/
def T15 : Shape where
  logN := 18
  κ := 19
  κs := 13
  M := 17
  lanes := 46
  phiVars := 44
  layers := 12
  prodLen := 47
  posRounds := 11
  levels := [⟨11, 3, 368, 13, 6, 8, 9, 10⟩, ⟨11, 2, 256, 7, 4, 8, 9, 10⟩, ⟨10, 2, 256, 14, 4, 8, 9, 10⟩]
  finalLen := 12
  tail := 3
  gRing := 9
  J₀ := 1024
  L₀ := 111
  gr := { grinds18 with tail := 8 }
  subT := ⟨[], [], [], []⟩
  qS := 1116
  piLen := 72832

/-! ## The header parser -/

/-- **The parsed view** of header bytes (§2 offsets: `b` 8, `n` 16, `h` 24, `c'` 56, `vk` 88,
`accIn` 120). -/
def hdrView (sh : Shape) (p : Bytes) : Hdr :=
  ⟨rdU64 p 8, rdU64 p 16, rdD p 24, rdD p 56, rdD p 88,
    ((List.range sh.phiVars).map fun i => rdE p (120 + 16 * i), rdE p (120 + 16 * sh.phiVars))⟩

/-- **The header parser** (§2): `HDR` is the first `hdrLen` bytes; it checks the magic,
`b ∈ {0, 1}`, `n = 2^logN` and `c' = 0` in leaf mode, and returns the header and `BODY`. -/
def parseHdr (sh : Shape) (π : Proof) : Option (Hdr × Bytes) :=
  let p := π.data.toList
  let x := hdrView sh p
  if hdrLen sh ≤ p.length ∧ p.take 8 = V.magic6 ∧ (x.b = 0 ∨ x.b = 1) ∧
      x.n.toNat = 2 ^ sh.logN ∧ (x.b = 0 → x.c' = zeroD) then
    some (x, p.drop (hdrLen sh))
  else none

/-- **What `parseHdr` guarantees** of a header (the hypotheses `node6` may use). -/
structure HdrWF (sh : Shape) (x : Hdr) : Prop where
  /-- Leaf or node mode. -/
  b_le : x.b = 0 ∨ x.b = 1
  /-- The season's leaf size. -/
  n_eq : x.n.toNat = 2 ^ sh.logN
  /-- No left child in leaf mode. -/
  c'_zero : x.b = 0 → x.c' = zeroD
  /-- `accIn.pt ∈ E^phiVars`. -/
  pt_len : x.accIn.1.length = sh.phiVars

theorem parseHdr_wf {sh : Shape} {π : Proof} {x : Hdr} {body : Bytes}
    (h : parseHdr sh π = some (x, body)) : HdrWF sh x := by
  simp only [parseHdr] at h
  split_ifs at h with hc
  obtain ⟨_, _, hb, hn, hc'⟩ := hc
  cases h
  exact ⟨hb, hn, hc', by simp [hdrView]⟩

theorem qS_T15 : qSOf T15 = T15.qS := by decide +kernel
theorem piLen_T15 : piLenOf T15 = T15.piLen := by decide +kernel
theorem fsLenOK_T15 : fsLenOK T15 = true := by decide +kernel
theorem shapeOK_T15 : shapeOK T15 = true := by decide +kernel

/-! ## The examples of `FORMAT6.md` §4, §5 (non-vacuity of the codec) -/

/-- The answer `00 01 … 1f`. -/
def ans0 : Digest := Vector.ofFn fun i => (i.val : ℕ).toUInt8

/-- §4: `χ = (0x0706050403020100, 0x0f0e0d0c0b0a0908)`, PoW lane `0x1716151413121110`: the group
passes at `g = 3` and fails at `g = 4`. -/
theorem ans0_chal :
    K.lane (chal6 ans0).re = 0x0706050403020100 ∧ K.lane (chal6 ans0).im = 0x0f0e0d0c0b0a0908 ∧
    powLane ans0 = 0x1716151413121110 ∧ powOK6 3 ans0 = true ∧ powOK6 4 ans0 = false := by
  decide +kernel

/-- §5: the positions of `00 01 … 1f` at level 0 (`ht = 21`). -/
theorem ans0_pos : posOf 21 ans0 = [131328, 532504, 115073, 1315344, 1097904, 493318] := by
  decide +kernel

/-! ## `chal6` and the PoW lane are lanes of season 1's challenge `chalOf` (the scheme's) -/

theorem chalOf_limb (a : Digest) (j : Fin 3) :
    (Lvm.FS.chalOf a).limb j = Lvm.FS.kOfBytes (a.toList.drop (8 * j)) := by
  simp only [Lvm.FS.chalOf, Lvm.FS.eOfBytes, E.limb]
  exact congrFun ((CompPoly.Extension.Ext.equivFn BF64.ext3Params).apply_symm_apply _) j

/-- **The scheme's challenge gives `chal6`**: `e2OfE` (lanes 0–1) of `chalOf a`. -/
theorem e2OfE_chalOf (a : Digest) : e2OfE (Lvm.FS.chalOf a) = chal6 a := by
  ext
  · simp [e2OfE, chal6, chalOf_limb]
  · simp [e2OfE, chal6, chalOf_limb]

/-- The PoW lane is lane 2 of `chalOf a`. -/
theorem lane2_chalOf (a : Digest) : K.lane ((Lvm.FS.chalOf a).limb 2) = powLane a := by
  simp [powLane, rdU64, chalOf_limb]

/-- **The grind test is season 1's `powOK`** on `chalOf a` (for `g ≤ 64`). -/
theorem powOK6_iff {g : ℕ} (hg : g ≤ 64) (a : Digest) :
    powOK6 g a = true ↔ LeanVM.Protocol.Verifier.powOK g (Lvm.FS.chalOf a) := by
  rw [powOK_iff_lane2 hg, powOK6, decide_eq_true_iff, ← lane2_chalOf]
  rfl

/-- A leaf-mode header of `T15`. -/
def hdrEx : Hdr := ⟨0, 262144, zeroD, zeroD, zeroD, (List.replicate 44 0, 0)⟩

/-- The parser accepts the bytes of a well-formed header (non-vacuity of `parseHdr`). -/
theorem parseHdr_ex : (parseHdr T15 ⟨(hdrBytes hdrEx).toArray⟩).isSome = true := by decide +kernel

end Lvm6

end ScopeLvm6Format

section ScopeLvmE2VBase
-- New for lvm2 S1 (E2-F, E2F-V): the shared base of the verifier's front over a field parameter (E2-G0 §2's
-- "shared base": `LvmVCore`'s `eqEval`/`multilinearEval`/`polyEval`, `LvmPolyLE`'s `PolyLE`/`RoundSplit`,
-- `LvmKeccakRounds`' families), generic in `F`, for the `E2` front. The `E3` originals are untouched.


/-!
# The front's base over a field `F`

The definitions of `LvmVCore` (Rust `multilinear.rs`, `transcript.rs`) and of the round families
(`LvmKeccakRounds`), with `E` replaced by a field parameter `F` (characteristic two where the
formulas use `1 + x` for `1 − x`, as the Rust does). At `F = E` each is its `E3` original by
unfolding; at `F = E2` they are the `E2` front's.

* lists: `sumF`, `prodF`, `dotF`, `powersF`, `polyEvalF`;
* multilinear: `eqKernelF`, `foldPairsF`, `multilinearEvalF`, `eqEvalF`, `eqAtF`, `selPtF`;
* rounds: `PolyLEF`, `RoundSplitF`, `PlainFamilyF`, `EqFamilyF`.
-/

set_option autoImplicit false

namespace Lvm.E2V

open Polynomial

section

variable {F : Type} [Field F]

/-! ## Lists -/

/-- `F::sum(values)`, from `0`, left to right. -/
def sumF (values : List F) : F := values.foldl (· + ·) 0

/-- The product from `1`, left to right. -/
def prodF (values : List F) : F := values.foldl (· * ·) 1

/-- `dot(left, right) = Σ x·y`. -/
def dotF (left right : List F) : F := (List.zipWith (· * ·) left right).foldl (· + ·) 0

/-- `acc, acc·base, …`, `count` terms. -/
def powersFromF (acc base : F) : ℕ → List F
  | 0 => []
  | count + 1 => acc :: powersFromF (acc * base) base count

/-- `powers(base, count)`: `1, base, …, base^(count−1)`. -/
def powersF (base : F) (count : ℕ) : List F := powersFromF 1 base count

/-- A polynomial's value from its coefficients, lowest first (Horner). -/
def polyEvalF (coefficients : List F) (point : F) : F :=
  coefficients.foldr (fun c acc ↦ acc * point + c) 0

/-! ## Multilinear -/

/-- `eq_kernel(point)`: the `2^|point|` equality weights, the first coordinate the lowest bit. -/
def eqKernelF (point : List F) : List F :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) [1]

/-- One fold: adjacent pairs `(a, b)` become `a·(1 + r) + b·r`. -/
def foldPairsF (r : F) : List F → List F
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairsF r rest
  | _ => []

/-- `multilinear_eval(mle, point)`, the first coordinate folding adjacent entries. -/
def multilinearEvalF (mle point : List F) : F :=
  (point.foldl (fun cur r ↦ foldPairsF r cur) mle).headD 0

/-- `eq_eval(left, right) = Π (1 + x + y)`. -/
def eqEvalF (left right : List F) : F :=
  (List.zipWith (fun x z ↦ 1 + x + z) left right).foldl (· * ·) 1

/-- `eq(pt, w)` at a cube point given by its index (bit `i` of `w` is coordinate `i`). -/
def eqAtF : List F → ℕ → F
  | [], _ => 1
  | r :: rs, w => (if w % 2 = 1 then r else 1 + r) * eqAtF rs (w / 2)

/-- `selector_point(selector, length)`: the low `length` bits of `selector`, lowest first. -/
def selPtF (selector length : ℕ) : List F :=
  (List.range length).map fun bit ↦ if (selector >>> bit) % 2 = 1 then 1 else 0

/-! ## Round families -/

/-- `f` is a polynomial function of degree at most `d`. -/
def PolyLEF (d : ℕ) (f : F → F) : Prop :=
  ∃ P : F[X], P.natDegree ≤ d ∧ ∀ x, f x = P.eval x

/-- A round's check: `c(0) + c(1) = claim` (plain), `(1 + r)·c(0) + r·c(1) = claim` (equality). -/
def RoundSplitF (mode : Option F) (claim v0 v1 : F) : Prop :=
  match mode with
  | none => v0 + v1 = claim
  | some r => (1 + r) * v0 + r * v1 = claim

/-- A family of plain sumcheck claims valid below `N` challenges (`LvmKeccakRounds.PlainFamily`). -/
def PlainFamilyF {β : Type} (Fm : β → List F → F) (d N : ℕ) : Prop :=
  ∀ q acc, acc.length < N →
    PolyLEF d (fun x ↦ Fm q (acc ++ [x])) ∧ Fm q acc = Fm q (acc ++ [0]) + Fm q (acc ++ [1])

/-- A family of equality-mode claims at the point `r` (`LvmKeccakRounds.EqFamily`). -/
def EqFamilyF {β : Type} (Fm : β → List F → F) (r : List F) (d : ℕ) : Prop :=
  ∀ q acc, (h : acc.length < r.length) →
    PolyLEF d (fun x ↦ Fm q (acc ++ [x])) ∧
      Fm q acc = (1 + r[acc.length]) * Fm q (acc ++ [0]) + r[acc.length] * Fm q (acc ++ [1])

end

end Lvm.E2V

end ScopeLvmE2VBase

section ScopeLvm6P18MemoS
-- New for lvm6 (KDQ, kernel diet): `sched6 P18` as a literal, checked once by the kernel.


/-!
# The `P18` schedule as a literal (KDQ)

The kernel keeps no cache between declarations, so every `decide` whose statement mentions `sched6 P18`
rebuilds the schedule (≈ 2.7 host-s each). `schedP18` is that schedule written out, and **`sched6_P18_eq`** (both in `Lvm6P18Memo` since INT11)
checks it once (`decide +kernel`, ≈ 2 host-s); a `decide` then rewrites with it and evaluates over the literal.

**`Memo.eq_of_beq`** is the generic memo lemma: a list equality from a `List.beq` check. `List.beq` is
`a == b && List.beq as bs`, a tail call for the kernel's reduction, whereas `List.hasDecEq` (the
`DecidableEq` instance) nests one frame per element and overflows the kernel's recursion at a few
thousand entries (`schedP18`'s 1756 entries are still within reach, and `DecidableEq` is the faster check there).

**`Memo.decide_le`**, **`Memo.decide_lt`**, **`Memo.beq_nat`** and **`Memo.beqBy_eq_decide`** turn a check into a
kernel-friendly copy (`Nat.ble`, `Nat.blt`, `Nat.beq`, an element test without `DecidableEq` instances).
-/

set_option autoImplicit false

namespace Lvm6

namespace Memo

/-- **A list memo** from a `List.beq` check (decided by `decide +kernel`). -/
theorem eq_of_beq {α : Type} [BEq α] [LawfulBEq α] {l m : List α} (h : List.beq l m = true) : l = m :=
  LawfulBEq.eq_of_beq h

/-! ### Kernel-friendly Boolean forms

A `decide` over `Nat` comparisons unfolds `Nat.decLe`, `decEq` and `Bool.decEq` before it reaches `Nat.ble`;
the forms below go to the kernel's `Nat.ble`/`Nat.blt`/`Nat.beq` (GMP) directly. A fast copy of a check is
proved equal to the original by rewriting with them, and the kernel decides the copy. -/

theorem decide_le (a b : ℕ) : decide (a ≤ b) = Nat.ble a b := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]

theorem decide_lt (a b : ℕ) : decide (a < b) = Nat.blt a b := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]

theorem beq_nat (a b : ℕ) : (a == b) = Nat.beq a b := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]

/-- List equality by an element test `f` (a tail call per element, like `List.beq`). -/
def beqBy {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: l, b :: m => f a b && beqBy f l m
  | _, _ => false

/-- **`beqBy f` decides list equality** when `f` decides element equality. -/
theorem beqBy_eq_decide {α : Type} [DecidableEq α] {f : α → α → Bool} (hf : ∀ a b, f a b = true ↔ a = b) :
    ∀ l m : List α, beqBy f l m = decide (l = m)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by
    rw [beqBy, beqBy_eq_decide hf l m, Bool.eq_iff_iff, Bool.and_eq_true, hf, decide_eq_true_iff,
      decide_eq_true_iff, List.cons.injEq]

end Memo

end Lvm6

end ScopeLvm6P18MemoS
