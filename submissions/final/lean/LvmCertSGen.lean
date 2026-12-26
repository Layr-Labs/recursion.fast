import LvmCompileCodec
import LvmWhirParams
import LvmWhirParams24
import LvmWhirParamsG
import LvmWhirParamsJ
import LvmWhirParamsJp
import LvmWhirSpec
import LvmMcaUd
import LvmFrontMech
import LvmCompileFinal
import LvmVerifier
import LvmVerifierS
import LvmXComputes
import LvmFSGen
import RecursionFast.Library.PaperTheorem

section
-- LvmWhirParamsJ23
-- New for lvm2 (roll 8 = B1, B1-S0 skeleton; B1-P3P4 §P3): `C_main` at ν = 23, rate 1/4 at level 0, Johnson
-- with OOD: levels (6,2,115) (4,3,77) (4,4,58), `g = 14`, final 2^9. Constants from B1-C's fold-bound model
-- (`fb23.out`, JB-DES's `jcode_jb`). Level 1 reuses `codeJ13R3`. L-D owns the numerics (`eps_main23Jq`).
/-
  LeanVM.Protocol.Whir.Sound (lvm2 roll 8: ν = 23)
-/


/-!
# `C_main` at ν = 23 (B1)

| opening | `μ` | levels `(ℓ, R, t)` | codes `(κ, R, A, L)` | `g` |
|---|---|---|---|---|
| `cfgMain23Jq n₀` (P20, B1) | 23 | (6,2,115) (4,3,77) (4,4,58) | `codeJ17R2` (17,2,263206,124), `codeJ13R3` (13,3,23261,231), `codeJ9R4` (9,4,2051,615) | 14 |

(`cfgMain23J` is P8's; hence `Jq`.) B1-P3P4 [exact]: worst group level 0's queries `2^-128.330 ≤ εS`; folds
`≤ 2^-130, 2^-132, 2^-130`; OOD `≤ 2^-173, 2^-170`; queries before the discount `2^-114.330, 2^-115.072,
2^-115.918`; level 2 needs 58 queries (57 gives `2^-127.92`). `L₀ = 124·304 = 37,696`.

* `codeJ17R2`, `codeJ9R4`, `codesMain23Jq`, **`cfgMain23Jq`**;
* **`eps_main23Jq`** (L-D: eight inequalities by `eFold_le_of`, `eOod_le_of`, `eQuery_le_mul_of`,
  `eQueryFinal_le_mul_of`);
* from it: **`whirEps_main23Jq`** (margin form, `+ 2^-131 ≤ 2^-128`), `ladderArith_main23Jq`,
  `stackedMain23JqSpec`; `candidates_main23Jq_ncard_le` (`≤ 124`), `L0_main23Jq`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd JBAgreement JB.CodingTheory.InterleavedJohnson

set_option exponentiation.threshold 512

section

/-! ## The codes -/

/-- `C_main` level 0 at ν = 23: `κ = 17`, `R = 2`, `η = 135955/2^28`. -/
noncomputable def codeJ17R2 : LevelCode where
  κ := 17
  R := 2
  h64 := by norm_num
  hκ := by norm_num
  hR := by norm_num
  thr := 263206
  listMax := 124
  mcaMax := 144115041830655840
  facts := codeFacts_johnson (domain _ _ _) (135955 / 2 ^ 28) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold johnsonThreshold; norm_num) (by norm_num [denominator])
    (by norm_num [listBound, denominator])

/-- `C_main` level 2 at ν = 23: `κ = 9`, `R = 4`, `η = 40437/2^28`. -/
noncomputable def codeJ9R4 : LevelCode where
  κ := 9
  R := 4
  h64 := by norm_num
  hκ := by norm_num
  hR := by norm_num
  thr := 2051
  listMax := 615
  mcaMax := 576450765148488047
  facts := codeFacts_johnson (domain _ _ _) (40437 / 2 ^ 28) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold johnsonThreshold; norm_num) (by norm_num [denominator])
    (by norm_num [listBound, denominator])

/-- The codes of `C_main` at ν = 23: `codeJ17R2`, `codeJ13R3`, `codeJ9R4`. -/
noncomputable def codesMain23Jq : ℕ → LevelCode
  | 0 => codeJ17R2
  | 1 => codeJ13R3
  | _ => codeJ9R4

/-- **`C_main` at ν = 23** (B1): `(6,2,115) (4,3,77) (4,4,58)`, `g = 14`, OOD; root `0` of `n₀`. -/
def cfgMain23Jq (n₀ : ℕ) : WhirConfig :=
  ⟨⟨23, [⟨6, 2, 115⟩, ⟨4, 3, 77⟩, ⟨4, 4, 58⟩], 8, 0, n₀, false, 14⟩, true⟩

/-! ## The escapes -/

/-- **The groups of `cfgMain23Jq` before the discount** (B1-P3P4, L-D): folds `≤ 2^-130, 2^-132, 2^-130`, OOD
`≤ 2^-173, 2^-170`, queries within `7·2^-117`. -/
theorem eps_main23Jq : eFold codeJ17R2 6 ≤ (2 : ENNReal)⁻¹ ^ 130 ∧
    eFold codeJ13R3 4 ≤ (2 : ENNReal)⁻¹ ^ 132 ∧ eFold codeJ9R4 4 ≤ (2 : ENNReal)⁻¹ ^ 130 ∧
    eOod codeJ13R3 17 ≤ (2 : ENNReal)⁻¹ ^ 173 ∧ eOod codeJ9R4 13 ≤ (2 : ENNReal)⁻¹ ^ 170 ∧
    eQuery codeJ17R2 codeJ13R3 115 ≤ 7 * (2 : ENNReal)⁻¹ ^ 117 ∧
    eQuery codeJ13R3 codeJ9R4 77 ≤ 7 * (2 : ENNReal)⁻¹ ^ 117 ∧
    eQueryFinal codeJ9R4 58 ≤ 7 * (2 : ENNReal)⁻¹ ^ 117 := by
  refine ⟨eFold_le_of _ _ _ ?_, eFold_le_of _ _ _ ?_, eFold_le_of _ _ _ ?_, eOod_le_of _ _ _ ?_,
    eOod_le_of _ _ _ ?_, eQuery_le_mul_of _ _ _ _ _ ?_, eQuery_le_mul_of _ _ _ _ _ ?_,
    eQueryFinal_le_mul_of _ _ _ _ ?_⟩ <;>
    norm_num [codeJ17R2, codeJ13R3, codeJ9R4, LevelCode.n, Nat.choose_two_right]

/-- **`εmax` of `C_main` at ν = 23**: every group within `7·2^-131`, so `+ 2^-131 ≤ 2^-128`. -/
theorem whirEps_main23Jq (n₀ : ℕ) :
    whirEpsJ codesMain23Jq (cfgMain23Jq n₀).grind (cfgMain23Jq n₀).levels + (2 : ENNReal)⁻¹ ^ 131 ≤
      (2 : ENNReal)⁻¹ ^ 128 := by
  obtain ⟨f0, f1, f2, o0, o1, q0, q1, q2⟩ := eps_main23Jq
  refine add_margin_le ?_
  simp only [whirEpsJ, cfgMain23Jq, levelEpsJ, codesMain23Jq, max_le_iff]
  exact ⟨⟨le_seven_of (by norm_num) f0, le_seven_of (by norm_num) o0⟩, disc7 q0,
    ⟨le_seven_of (by norm_num) f1, le_seven_of (by norm_num) o1⟩, disc7 q1,
    le_seven_of (by norm_num) f2, disc7 q2, le_seven_of (by norm_num) eTail_le⟩

theorem ladderArith_main23Jq (n₀ : ℕ) :
    LadderArithJ (cfgMain23Jq n₀).μ (cfgMain23Jq n₀).per codesMain23Jq 0 0 (cfgMain23Jq n₀).levels := by
  obtain ⟨-, -, -, o0, o1, q0, q1, q2⟩ := eps_main23Jq
  have h := seven_inv_lt_one
  have ho := inv_two_pow_lt_one (c := 170) (by norm_num)
  exact ⟨rfl, rfl, o0.trans_lt (inv_two_pow_lt_one (by norm_num)), q0.trans_lt h,
    by norm_num [cfgMain23Jq, codesMain23Jq, codeJ17R2],
    rfl, rfl, o1.trans_lt ho, q1.trans_lt h, by norm_num [cfgMain23Jq, codesMain23Jq, codeJ13R3],
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain23Jq, codesMain23Jq, codeJ9R4]⟩

/-! ## The stacked opening -/

/-- **`C_main`'s stacked opening at ν = 23**: groups escape at most `2^-128`. -/
noncomputable def stackedMain23JqSpec (n₀ : ℕ) (hn₀ : 0 < n₀) (claims : List StackClaim)
    (hcl : ∀ c ∈ claims, IsMultiaffine (cfgMain23Jq n₀).μ c.1) (T : ENNReal) :
    Spec (verifyStackedJ (cfgMain23Jq n₀) claims)
      (fun h ↦ StackedPreUd (cfgMain23Jq n₀).toUdConfig (codesMain23Jq 0) claims (commits h))
      (fun _ _ ↦ False) ((2 : ENNReal)⁻¹ ^ 128) (eBatch claims.length (codesMain23Jq 0)) T :=
  stackedSpecJ claims hcl rfl rfl rfl (by norm_num [cfgMain23Jq]) rfl hn₀ (by norm_num [cfgMain23Jq])
    (by norm_num [cfgMain23Jq]) (ladderArith_main23Jq n₀) (le_of_add_margin (whirEps_main23Jq n₀)) T

/-! ## The candidates -/

/-- `C_main`'s root candidates at ν = 23: at most `124` (the `C_main` factor of `L₀`). -/
theorem candidates_main23Jq_ncard_le (W : Word) :
    (Candidates 23 2 (codesMain23Jq 0).thr W).ncard ≤ 124 :=
  candidates_ncard_le (codesMain23Jq 0) (by norm_num) rfl rfl W

/-- **`L₀` at B1** (B1-P3P4): `124·304`. -/
theorem L0_main23Jq : 124 * 304 = 37696 := by norm_num

end
end LeanVM.Protocol.Whir.Sound

end

section
-- LvmWhirDoom
-- New for lvm (WP-7): the commitment-level doom of a unique-decoding root (lvm's `C_rec`) and the facts the
-- extractor (WP-13) and the certificate (WP-14) consume (BLUEPRINT §6.2 "Correctness", §7.2): not doomed after the
-- commitment and after the final residual `f`, the unique close codeword's message folds to `f`, and off the
-- luck event its agreement set is the one `E` computes. Built on WP-6's `LvmUdMany` (`foldAll`,
-- `agreeSet_foldAll_eq`) and `LvmRS` (`card_iList_le_one`), and leanVM's candidate bridge (`LvmWhirCandidates`).
/-
  LeanVM.Protocol.Whir.Sound (lvm: the extractor's doom facts)

  The doom of a committed level-0 word in the unique-decoding regime, the final residual's doom,
  and the extraction facts: under neither, the word's unique candidate satisfies the relation,
  its blocks fold to the residual, and the agreement set of the folded word with the residual's
  encoding is the word's agreement set with the candidate's encoding (off the luck event).
-/

-- (GOLF2: 21 declarations that `certified` does not use moved verbatim to `LvmXDec1UdOff`, outside its import closure.)

-- ===== merged from `LvmUdMany` (GOLF module merge: `LvmUdMany.lean` is now a stub importing `LvmWhirDoom`) =====
section
-- WP-6 (UD). New: the fold by `ℓ` challenges at once, as `ℓ` one-coordinate folds (leanVM's row
-- convention: `Whir/Sound/Code.lean` `consRows`, `foldN`, bit `0` first), and its counts by
-- induction on `ℓ` from the per-round counts of `LvmMcaUd`.

/-!
# Mutual correlated agreement for `ℓ` challenges (unique decoding)

For an interleaved word `O` with rows `Fin ℓ → Bool` (row `u` is the word `f_u`) and challenges
`α : Fin ℓ → F`, `foldAll α O` folds bit `0` at `α 0`, then bit `1` at `α 1`, and so on
(leanVM's `foldsN` on `rowsOf`, first challenge on the low bit). `foldAll_eq_sum`: it is the
eq-weighted sum `Σ_u eq(α, u) f_u`, `eq(α, u) = Π_i (u_i ? α_i : 1 − α_i)`.

Given a per-round fold-list count `M` (`∀ ρ O, |foldBad C A O| ≤ |ρ| · M`, which
`CodeFacts.card_foldBad_le` provides, `M = mcaUd n k A` in the unique-decoding range):

* `card_foldAllBad_le`: the `α ∈ F^ℓ` with `Λ(foldAll α O) ≠ foldAll α '' Λ(O)` are at most a
  `(2^ℓ − 1) · M / |F|` fraction;
* **`nonempty_iList_of_card_close`** (mutual correlated agreement): if more than that fraction of
  the `α` make `Σ_u eq(α, u) f_u` close to the code at threshold `A`, then all rows `f_u` agree
  with codewords on one common set of at least `A` coordinates;
* `card_foldAllLuck_le`: the `α` for which a column on which `O` and `U` differ agrees after the
  fold are at most an `ℓ · n / |F|` fraction (Schwartz–Zippel for multilinear columns, the
  extractor's luck); `agreeSet_foldAll_eq` off that event.

WHIR's soundness analysis does not use these: its fold challenges are separate rounds
(`LvmMcaUd`). They are the statement over `α ∈ F^ℓ` for the extractor and for comparison.
-/

namespace LeanVM.Protocol.Whir.Ud

open Finset

variable {F : Type*} [Field F] {ι M : Type*}

/-! ## Rows on `m + 1` bits, split on the low bit -/

/-- The rows of a word on `m + 1` bits, split on the low bit (leanVM `consRows`). -/
def splitLow {m : ℕ} (Q : (Fin (m + 1) → Bool) → ι → M) : Bool × (Fin m → Bool) → ι → M :=
  fun r ↦ Q (Fin.cons r.1 r.2)

/-- Rejoin split rows (leanVM `unconsRows`). -/
def joinLow {m : ℕ} (Q : Bool × (Fin m → Bool) → ι → M) : (Fin (m + 1) → Bool) → ι → M :=
  fun u ↦ Q (u 0, Fin.tail u)

section Reindex

variable [Fintype F] [Fintype ι] {ρ ρ' : Type*} [Fintype ρ] [Fintype ρ']

/-- Reindexing the rows keeps list membership. -/
theorem comp_mem_iList (C : Submodule F (ι → F)) {A : ℕ} {O U : ρ → ι → F} (f : ρ' → ρ)
    (hU : U ∈ iList C A O) : (fun r ↦ U (f r)) ∈ iList C A (fun r ↦ O (f r)) := by
  rw [mem_iList] at hU ⊢
  obtain ⟨hcw, S, hS, hag⟩ := hU
  exact ⟨fun r ↦ hcw (f r), S, hS, fun r x hx ↦ hag (f r) x hx⟩

omit [Field F] [Fintype F] in
/-- The agreement set does not see the row order. -/
theorem agreeSet_splitLow [DecidableEq F] {m : ℕ} (O U : (Fin (m + 1) → Bool) → ι → F) :
    agreeSet (splitLow O) (splitLow U) = agreeSet O U := by
  ext x
  simp only [mem_agreeSet, splitLow]
  constructor
  · intro h u
    simpa [Fin.cons_self_tail] using h (u 0, Fin.tail u)
  · intro h r
    exact h _

end Reindex

/-! ## The fold by `m` challenges -/

/-- **The fold by `α ∈ F^m`**: bit `0` at `α 0` first, then the rest. The result has the single
row `Fin 0 → Bool`. -/
def foldAll : {m : ℕ} → (Fin m → F) → ((Fin m → Bool) → ι → F) → (Fin 0 → Bool) → ι → F
  | 0, _, O => O
  | _ + 1, α, O => foldAll (Fin.tail α) (fold (α 0) (splitLow O))

theorem foldAll_zero (α : Fin 0 → F) (O : (Fin 0 → Bool) → ι → F) : foldAll α O = O := rfl

theorem foldAll_succ {m : ℕ} (α : Fin (m + 1) → F) (O : (Fin (m + 1) → Bool) → ι → F) :
    foldAll α O = foldAll (Fin.tail α) (fold (α 0) (splitLow O)) := rfl

theorem foldAll_cons {m : ℕ} (s : F) (α : Fin m → F) (O : (Fin (m + 1) → Bool) → ι → F) :
    foldAll (Fin.cons s α : Fin (m + 1) → F) O = foldAll α (fold s (splitLow O)) := by
  rw [foldAll_succ, Fin.tail_cons, Fin.cons_zero]

omit [Field F] in
/-- `Fin.consEquiv` on constant fibres is `Fin.cons`. -/
theorem consEquiv_apply' {α : Type*} {m : ℕ} (p : α × (Fin m → α)) :
    (Fin.consEquiv fun _ : Fin (m + 1) ↦ α) p = Fin.cons p.1 p.2 := rfl

/-- The weight `eq(α, u) = Π_i (u_i ? α_i : 1 − α_i)`. -/
def eqW {m : ℕ} (α : Fin m → F) (u : Fin m → Bool) : F :=
  ∏ i, if u i then α i else 1 - α i

/-- **The fold is the eq-weighted sum** `Σ_u eq(α, u) O[u, x]` (Annex B, `def:interleaved`). -/
theorem foldAll_eq_sum : ∀ {m : ℕ} (α : Fin m → F) (O : (Fin m → Bool) → ι → F)
    (v : Fin 0 → Bool) (x : ι), foldAll α O v x = ∑ u, eqW α u * O u x
  | 0, α, O, v, x => by
    rw [foldAll_zero, Fintype.sum_unique]
    simp only [eqW, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg (O · x) (Subsingleton.elim _ _)
  | m + 1, α, O, v, x => by
    rw [foldAll_succ, foldAll_eq_sum, ← (Fin.consEquiv fun _ ↦ Bool).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [fold, splitLow, eqW, consEquiv_apply', Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.tail, ite_true, Bool.false_eq_true, ite_false]
    ring

/-! ## Counts over `α ∈ F^m` -/

section Counts

variable [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

omit [Fintype F] [DecidableEq ι] in
/-- Folding never shrinks the agreement set. -/
theorem agreeSet_subset_foldAll : ∀ {m : ℕ} (α : Fin m → F) (O U : (Fin m → Bool) → ι → F),
    agreeSet O U ⊆ agreeSet (foldAll α O) (foldAll α U)
  | 0, _, _, _ => subset_rfl
  | m + 1, α, O, U => by
    rw [foldAll_succ, foldAll_succ, ← agreeSet_splitLow]
    exact (agreeSet_subset_agreeSet_fold _ _ _).trans (agreeSet_subset_foldAll _ _ _)

omit [Fintype F] [DecidableEq ι] in
/-- Off the luck event the agreement set of the fold is that of the word. -/
theorem agreeSet_foldAll_eq {m : ℕ} {α : Fin m → F} {O U : (Fin m → Bool) → ι → F}
    (h : agreeSet (foldAll α O) (foldAll α U) ⊆ agreeSet O U) :
    agreeSet (foldAll α O) (foldAll α U) = agreeSet O U :=
  Finset.Subset.antisymm h (agreeSet_subset_foldAll α O U)

end Counts

end LeanVM.Protocol.Whir.Ud
end
-- ===== end of `LvmUdMany` =====

/-!
# The commitment-level doom and the extractor's facts

Setting: a root committed as a level-0 word `W` (`2^(μ−6+R)` leaves of `2^6` `K`-words; lvm's
`C_rec`: `μ = 19`, `R = 2`), the level-0 code `RS[E, D_{μ−6,R}, 2^(μ−6)]` at a threshold `A` in
the unique-decoding range (`2^(μ−6+R) + 2^(μ−6) ≤ 2 A`, e.g. `udThr (μ−6) R`), the opening's
level-0 fold challenges `α ∈ E^6` and the final residual `f` (lvm's `C_rec` has one level, so its
residual is the fold of the root's word).

* `laneRows μ R W`: the root's lanes as rows indexed by six lane bits (`u ↦ laneWord (⟨u⟩)`), the
  word the opening folds (`rowsOf 6 (laneO 0 …)`, `rowsOf_laneO_zero`); `encRows μ R q`: the same
  for the encoding of a stack `q`.
* `CommitDoomUd μ R A Good W`: **the commitment's doom**: no candidate of `W` (a `K`-valued stack
  whose encoding agrees with `W` on `A` columns) satisfies `Good` (WP-14's relation on the decoded
  stack). Its negation is the existence of a good candidate.
* `FinalDoomUd μ R A h64 W α f`: **the final residual's doom**: the encoding of `f` is not in the
  list of the folded word `foldAll α (laneRows μ R W)` (it agrees with it on fewer than `A`
  columns). The WHIR specification's doom at the boundary after the residual, `ResC`, contains
  `FinViol` of the residual, whose negation gives `¬ FinalDoomUd` (`not_finalDoomUd`).
* `foldMsg α q`: the fold `Σ_u eq(α, u) · block_u(q)` of a stack's blocks.
* **`ud_extract`**: `¬ CommitDoomUd ∧ ¬ FinalDoomUd` ⇒ there is exactly one candidate `q`, it is
  good, `f = foldMsg α q`, `A ≤ |agreeSet (laneRows W) (encRows q)|`, and if `α` is not lucky for
  `(laneRows W, encRows q)` then `agreeSet (foldAll α (laneRows W)) (Enc f) =
  agreeSet (laneRows W) (encRows q)`: the set `E` computes from the log and `f` is the joint
  agreement set, on which every one of the 64 rows of `W` is the candidate's encoding
  (BLUEPRINT §6.2 step 5). No "not fold-bad" hypothesis is needed: with a list of at most one
  member, the folded list is the fold of the list (`foldAll_mem_iList`).
* `FoldAllLuck α O U` and `foldAllLuck_cons`: the luck event over `α ∈ E^m` splits into a first
  round's luck (`card_foldLuck_le`: at most `n` challenges) or the rest's: the per-round luck
  predicate of the certificate (`N₀/|E| = 2^-177` per round at P20, `N₀ = 2^15` columns, A13).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Ud Finset

section

/-! ## Folding a list member -/

/-- **The fold of row-wise encodings is the encoding of the folded messages** (`enc` linear). -/
theorem foldAll_enc {m κ R : ℕ} (α : Fin m → E) (g : (Fin m → Bool) → (Fin κ → Bool) → E) :
    foldAll α (fun u ↦ enc κ R (g u)) = fun _ ↦ enc κ R (∑ u, eqW α u • g u) := by
  funext v x
  rw [foldAll_eq_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

/-- **The opening's fold rounds are WP-6's `foldAll`**: folding an integer-indexed lane oracle by
the challenges `l` (first challenge, low bit) is `foldAll` of its rows by `l`. -/
theorem rowsOf_foldsN_eq_foldAll {ι : Type*} :
    ∀ (m : ℕ) (l : List E), l.length = m → ∀ (O : ℕ → ι → E),
      rowsOf 0 (foldsN l O) = foldAll (fun i : Fin m ↦ l.getD i 0) (rowsOf m O)
  | 0, l, hl, O => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hl
    rfl
  | m + 1, l, hl, O => by
    obtain ⟨s, l', rfl⟩ : ∃ s l', l = s :: l' := by
      cases l with
      | nil => simp at hl
      | cons s l' => exact ⟨s, l', rfl⟩
    have hl' : l'.length = m := by simpa using hl
    have h1 : foldsN (s :: l') O = foldsN l' (foldN s O) := rfl
    rw [h1, rowsOf_foldsN_eq_foldAll m l' hl' (foldN s O), rowsOf_foldN, foldAll_succ]
    rfl

/-! ## The level-0 rows -/

/-- The root's lanes as rows indexed by six lane bits. -/
def laneRows (μ R : ℕ) (W : Word) : (Fin laneBits → Bool) → Fin (2 ^ (μ - laneBits + R)) → E :=
  fun u ↦ laneWord μ R W (bitsEquiv laneBits u)

/-- A stack's lane-wise encoding as rows indexed by six lane bits. -/
noncomputable def encRows (μ R : ℕ) (q : Column μ) :
    (Fin laneBits → Bool) → Fin (2 ^ (μ - laneBits + R)) → E :=
  fun u ↦ enc (μ - laneBits) R (blockOf q (bitsEquiv laneBits u))

/-- The fold of a stack's blocks by `α ∈ E^6`: `Σ_u eq(α, u) · block_u(q)`. -/
noncomputable def foldMsg {μ : ℕ} (α : Fin laneBits → E) (q : Column μ) :
    (Fin (μ - laneBits) → Bool) → E :=
  ∑ u, eqW α u • blockOf q (bitsEquiv laneBits u)

/-! ## The doom predicates -/

/-- Luck over `α ∈ E^m`: a column on which `O` and `U` differ agrees after the fold. -/
def FoldAllLuck {ι : Type*} [Fintype ι] {m : ℕ} (α : Fin m → E)
    (O U : (Fin m → Bool) → ι → E) : Prop :=
  ¬ agreeSet (foldAll α O) (foldAll α U) ⊆ agreeSet O U

/-- **The luck event splits by rounds**: lucky for `cons s α` is lucky at the first round or for
`α` after it. -/
theorem foldAllLuck_cons {ι : Type*} [Fintype ι] {m : ℕ} (s : E) (α : Fin m → E)
    (O U : (Fin (m + 1) → Bool) → ι → E)
    (h : FoldAllLuck (Fin.cons s α : Fin (m + 1) → E) O U) :
    ¬ agreeSet (fold s (splitLow O)) (fold s (splitLow U)) ⊆
        agreeSet (splitLow O) (splitLow U) ∨
      FoldAllLuck α (fold s (splitLow O)) (fold s (splitLow U)) := by
  simp only [FoldAllLuck] at h ⊢
  by_contra hgood
  push Not at hgood
  apply h
  rw [foldAll_cons, foldAll_cons, ← agreeSet_splitLow]
  exact hgood.2.trans hgood.1

/-! ## The extractor's facts -/

/-- The encoding rows are the candidates' encoding `encStack`, reindexed by the lane bits. -/
theorem encRows_eq {μ R : ℕ} (q : Column μ) :
    encRows μ R q = fun u ↦ encStack μ R q (bitsEquiv laneBits u) := rfl

/-- The fold of the encoding rows is the encoding of the folded blocks. -/
theorem foldAll_encRows {μ R : ℕ} (α : Fin laneBits → E) (q : Column μ) :
    foldAll α (encRows μ R q) = fun _ ↦ enc (μ - laneBits) R (foldMsg α q) :=
  foldAll_enc α _

/-! ## From the WHIR specification's doom -/

/-- `ResC`'s bookkeeping and the negation of `ResC` give the negation of `FinViol`. -/
theorem not_finViol_of_not_resC {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P : LevelCode} {ℓ pre : ℕ}
    {r : WhirStateT × List E} {res : List E} {cs : List (ℕ × ℕ × Word)}
    (hbook : res.length = 2 ^ (μ - r.1.folds.length) ∧ FinBook μ i P ℓ pre r cs)
    (h : ¬ ResC μ ℓ₀ w i P ℓ pre r res cs) :
    ¬ FinViol P (foldedW i P r cs) (runW w ℓ₀ r.1) r.1.target (resMsg res) :=
  fun hv ↦ h ⟨hbook, hv⟩

end
end LeanVM.Protocol.Whir.Sound

end

-- WP-14 (ASM). New for lvm (BLUEPRINT §7.1–7.2, A15, A16): the `S` branch's scheme for WP-5's
-- compiler, the top-level shape of the IOP verifier `P_S`, the doom root, the witness of an
-- accepted `S` proof, and a generic `KCert` from a whole-program `Spec` (leanVM
-- `Spec.toCertOfLead`, `LV/formal/lean_vm/LeanVM/Protocol/Compile/SpecRules/Cert.lean`, ported as
-- `LvmSpecRulesCert`; the top-level shape follows leanVM `EndToEnd/Sound/Assemble.lean`'s
-- `realSpec`: the commitments' doom, then the phases, then the stacked openings).
-- ===== end of `LvmCompileKS` =====

-- ===== merged from `LvmSubmission` (GOLF module merge: `LvmSubmission.lean` is now a stub importing `LvmCertS`) =====
section
-- WP-14 (ASM). New for lvm (BLUEPRINT §7.1 "glue", A15); the pattern is FR's
-- `FRSubmission4Fin`/`FRNodeRows4RepF` (`certificate_sub4F`, `boundsOK`, `boundsOK_claim`) at
-- rf-k@8bff272b, with the `S` branch's soundness from WP-5's compiler (`kstate_of_kcert`,
-- `KState.congr`) instead of FR's per-chain potential.

/-!
# The submission and its certificate from named obligations

`subWith VS E ext` is the submission with

* `V := Vwith VS` (`'S'` → `VS`, otherwise the witness-sending decision, `LvmVerifier`);
* `P := encodeF` (the `W` kind; `δ = 0`, `LvmVerifier.complete`);
* `E`, `ext`: the extractor's specification and program (WP-13a: `Eden … (extIRWith piSz dec)`
  on the domain, the search/`W` branch outside it);
* `ε = 2^-128` and `δ = 0` as casts from `ℚ≥0` (gate rule 4), `qV = 16384`,
  `fuel t = 2^46 + 2^13 t` (`Lvm.X.fuel`).

**`certificate_subWith`**: the contract's `Certificate (subWith VS E ext)` from five obligations,
whose statements are final (they are generic in `VS`, `E`, `ext`; the final assembly instantiates
them):

| name | statement | owner |
|---|---|---|
| `hq` | `∀ H vk c π, isS π → |(VS vk c π).queries H| ≤ qVlvm` | WP-11a driver / WP-14 |
| `hc` | `Computes ext E Lvm.X.fuel` | WP-13a |
| `hsz` | `ext.body.size ≤ progCap` | WP-13a |
| `hEW` | `∀ c π L, isS π = false → E c π L = decode π` | WP-13a (FR `ext_W`) |
| `hS` | `∀ vk, SSound VS E vk` | WP-14 (`LvmCertS`), WP-13a (`E = Ex`) |

**`SSound VS E vk`**: a scheme `Sc` (WP-5 `Scheme`) and a knowledge certificate
`K : KCert Sc (Rel (accV VS vk))` with a message format (`Fmt K`) and `εFS K ≤ 2^-128`, such that `VS` accepting an `'S'` proof on a
log implies `Sc.V` accepting it (`KState.congrV`'s condition), and `E` equal to `Sc.Ex K.ext` on
accepted `'S'` proofs over logs of potential below `1` (`μ K L < 1`: no bad entry, and the replayed
history is outside doom and luck, `LvmCertSGood.final_good`), or else a witness of the relation
(FR's search branch outside the domain). The proof is `KState.congr` on `kstate_of_kcert K F`, then `KState.mono` and
`KState.ks`.

The current instance and its open obligations are in `LvmSubmissionS`.
-/

namespace Lvm.T

open RecursionFast
open RecursionFast.WitnessSending (encode decode encodeF)
open scoped NNReal

/-- The `S` proof size at `P20` (`sizes_P20`: 464,544 bytes). -/
def piSz : ℕ := Lvm.piSize Lvm.P20

/-- **The submission** with SNARK branch `VS`, extractor specification `E` and program `ext`. -/
def subWith (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg) : Submission where
  V := Vwith VS
  P := fun _ _ w => .ret (encodeF w)
  E := E
  ext := ext
  ε := ((1 / 2 ^ 128 : ℚ≥0) : ℝ≥0)
  δ := ((0 : ℚ≥0) : ℝ≥0)
  qV := qVlvm
  fuel := Lvm.X.fuel

section Facts
variable (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg)

theorem subWith_acc : (subWith VS E ext).acc = accV VS := acc_eq VS _ rfl rfl

theorem subWith_ε : (subWith VS E ext).ε = (2 : ℝ≥0)⁻¹ ^ 128 := by
  simp only [subWith]; push_cast; rw [one_div, inv_pow]

theorem subWith_δ : (subWith VS E ext).δ = 0 := by simp [subWith]

end Facts

/-- **The `S` branch's knowledge soundness** (see the module docstring). -/
def SSound (VS : SProg) (E : Digest → Proof → Log → Option Wit) (vk : Digest) : Prop :=
  ∃ (Sc : Lvm.FS.Scheme) (K : Lvm.FS.KCert Sc (Rel (accV VS vk))),
    Nonempty (Lvm.FS.Scheme.Fmt K) ∧ Lvm.FS.Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧
    (∀ L c π, isS π = true → (VS vk c π).runLog L = some true → (Sc.V c π).runLog L = some true) ∧
    (∀ L c π, isS π = true → L.length ≤ logCap → Lvm.FS.Scheme.μ K L < 1 →
      (Sc.V c π).runLog L = some true →
      (∃ w, E c π L = some w ∧ Rel (accV VS vk) c w) ∨ E c π L = Sc.Ex K.ext c π L)

/-- **Knowledge soundness of `Vwith VS`** under the key `vk`, from `SSound` and `E`'s `W` branch. -/
theorem ks_subWith (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg)
    (hq : ∀ H vk c π, isS π = true → ((VS vk c π).queries H).length ≤ qVlvm)
    (hEW : ∀ c π L, isS π = false → E c π L = decode π) (vk : Digest) (hS : SSound VS E vk) :
    KS (Rel ((subWith VS E ext).acc vk)) ((subWith VS E ext).V vk) (subWith VS E ext).E
      (subWith VS E ext).ε (subWith VS E ext).qV := by
  obtain ⟨Sc, K, ⟨F⟩, hε, hV, hE⟩ := hS
  rw [subWith_acc, subWith_ε]
  have k := (Lvm.FS.KState.congr (Lvm.FS.Scheme.kstate_of_kcert K F) (V' := Vwith VS vk) (E' := E) (by
    intro L c π hl hμ hacc
    replace hμ := (Lvm.FS.Scheme.muC_lt_one hμ).2
    cases h : isS π
    · left
      obtain ⟨w, hw, hR⟩ := V_W_runLog VS vk c π h hacc
      exact ⟨w, by rw [hEW c π L h, hw], hR⟩
    · rw [V_S VS vk c π h] at hacc
      have hv := hV L c π h hacc
      rcases hE L c π h hl hμ hv with hw | he
      · exact .inl hw
      · exact .inr ⟨hv, he⟩)).mono (max_le hε F.εCap_le)
  exact k.ks fun H c π => V_queries_le VS H (hq H) vk c π

/-- **The contract's `Certificate`** of `subWith VS E ext` from the five obligations. -/
theorem certificate_subWith (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg)
    (hq : ∀ H vk c π, isS π = true → ((VS vk c π).queries H).length ≤ qVlvm)
    (hc : Computes ext E Lvm.X.fuel) (hsz : ext.body.size ≤ progCap)
    (hEW : ∀ c π L, isS π = false → E c π L = decode π) (hS : ∀ vk, SSound VS E vk) :
    Certificate (subWith VS E ext) where
  secure vk := ks_subWith VS E ext hq hEW vk (hS vk)
  complete vk := by
    rw [subWith_δ]; exact complete VS _ rfl rfl rfl vk
  computes := hc
  cap := ⟨by rw [subWith_ε]; rfl, by rw [subWith_δ]; exact zero_le, show qVlvm ≤ 2 ^ 16 by decide,
    Lvm.X.fuel_le_budget, hsz⟩

/-! ## The declared claim -/

/-- The submission's numbers are within `D`'s, and `D`'s fuel within the budget. -/
def BoundsOK (D : Declared) (S : Submission) : Prop :=
  S.ε ≤ D.ε ∧ S.δ ≤ D.δ ∧ S.qV ≤ D.qV ∧ ∀ t, S.fuel t ≤ D.fuel t ∧ D.fuel t ≤ extractorBudget t

/-- **The certificate against a declared claim.** -/
theorem certificateR_of {D : Declared} {S : Submission} (hC : Certificate S) (hb : BoundsOK D S) :
    CertificateR D S := ⟨hC, hb⟩

/-- **The bounds at `claim.json`'s numbers** (the rendered forms of `render-challenge.py`):
`error 1/2^128`, `completeness_error 0`, `qV 16384`, `fuel_base 2^46`, `fuel_per_word 8192`. -/
theorem boundsOK_claim (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg) :
    BoundsOK ⟨(1 : ℝ≥0) / 340282366920938463463374607431768211456, (0 : ℝ≥0) / 1, 16384,
      fun t => 70368744177664 + 8192 * t⟩ (subWith VS E ext) := by
  refine ⟨?_, by simp [subWith], le_of_eq rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
  · simp only [subWith]; push_cast; norm_num
  · simp [subWith, Lvm.X.fuel, Lvm.X.fuelBase, Lvm.X.fuelPerWord]
  · simp only [extractorBudget]; omega

/-- **The obligations** of a submission `subWith VS E ext` (the five hypotheses of
`certificate_subWith`). -/
def OpenWith (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg) : Prop :=
  (∀ H vk c π, isS π = true → ((VS vk c π).queries H).length ≤ qVlvm) ∧ Computes ext E Lvm.X.fuel ∧
    ext.body.size ≤ progCap ∧ (∀ c π L, isS π = false → E c π L = decode π) ∧
    ∀ vk, SSound VS E vk

/-- The certificate of `subWith VS E ext` against `claim.json`, from its obligations. -/
theorem certificateR_claim (VS : SProg) (E : Digest → Proof → Log → Option Wit) (ext : XProg)
    (h : OpenWith VS E ext) :
    CertificateR ⟨(1 : ℝ≥0) / 340282366920938463463374607431768211456, (0 : ℝ≥0) / 1, 16384,
      fun t => 70368744177664 + 8192 * t⟩ (subWith VS E ext) :=
  certificateR_of (certificate_subWith VS E ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    (boundsOK_claim VS E ext)

end Lvm.T
end
