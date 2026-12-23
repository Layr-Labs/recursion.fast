import PackedBundle0134Part2
import PackedBundle0046

section ScopeLvmWhirDoom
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

end ScopeLvmWhirDoom

section ScopeLvmWhirParams
-- New for lvm (WP-7): the WHIR openings of lvm's parameter sets `P20` and `P8` (BLUEPRINT §3.1, A11, A13;
-- `docs/lvm/ref/params.py`), their unique-decoding codes, and their per-group error bounds, by `norm_num` on
-- natural numbers (no `decide` tables). Replaces leanVM's `Whir/Params/{Check,Deployed}`.
/-
  LeanVM.Protocol.Whir.Sound (lvm parameters)

  The configurations `cfgMain20`, `cfgRec20`, `cfgMain8`, `cfgRec8`, their codes, the arithmetic
  `LadderArithUd`, the escape bounds `whirEpsUd ≤ 2^-129` (P20) and `≤ 2^-20` (P8), and the
  stacked-opening specifications at those parameters.
-/



-- (GOLF2: 15 declarations that `certified` does not use moved verbatim to `LvmWhirSuffixROff`, outside its import closure.)

/-!
# lvm's WHIR parameters

| opening | `μ` | levels `(ℓ, R, t)` | `κ_i` | root `c₀` of `n₀` |
|---|---|---|---|---|
| `cfgMain20` (`C_main`, P20) | 26 | (6,1,311) (4,2,191) (4,3,156) (4,4,142) | 20 16 12 8 | 0 of 2 |
| `cfgRec20` (`C_rec`, P20) | 19 | (6,2,191) | 13 | 1 of 2 |
| `cfgMain8` (`C_main`, P8) | 23 | (6,1,49) (4,2,30) (4,3,25) (4,4,22) | 17 13 9 5 | 0 of 2 |
| `cfgRec8` (`C_rec`, P8) | 17 | (6,2,30) | 11 | 1 of 2 |

8 positions per challenge (BLUEPRINT §2.2). Neither commitment checks its opened positions directly
against the residual's encoding (`direct = false`; A20 drops A10's direct check of `C_rec`). Every level's code is `LevelCode.ud κ_i R_i`
(threshold `udThr`, list `1`, MCA `udMca`); the final residuals are `2^8`, `2^13`, `2^5`, `2^11`
scalars (`κ` of the last level). The schedule's commitments: `main0` (index 0), `rec0` (index 1);
`C_rec` is opened first and adds none, so both openings start with `n₀ = 2`.

Per-group bounds at P20 (BLUEPRINT §3.2 as amended by A13), each proved from a natural-number
inequality by `norm_num`:

* fold, per challenge: `eFold ≤ 2^-147` (`C_main` level 0; the others smaller);
* positions: `((A_i − 1)/n_i)^{t_i} ≤ 2^-129` (`(A − 1)/n < (1 + 2^-R)/2 = 1 − δ`, WP-6
  `udThr_query`), and the whole query group with its `λ` (`+ t/|E|`) `≤ 2^-129`;
* tail rounds `2/|E|`, batching `(J − 1)/|E|` (`eBatch_ud`);
* `whirEpsUd ≤ 2^-129` for both openings. At P8 (20-bit test set) `≤ 2^-20`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset

-- The positions' bounds raise `(A − 1)` to the query counts (up to 311): let `norm_num` evaluate them.
set_option exponentiation.threshold 512

section

/-! ## Inequalities in `ENNReal` from inequalities in `ℕ` -/

theorem two_pow_cast (k : ℕ) : ((2 ^ k : ℕ) : ENNReal) = 2 ^ k := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

theorem card_E_ennreal : (Fintype.card E : ENNReal) = 2 ^ 192 := by
  rw [card_E, two_pow_cast]

/-- `N / M ≤ 2^-c` from `N · 2^c ≤ M`. -/
theorem natCast_div_le_inv_pow {N M c : ℕ} (_hM : 0 < M) (h : N * 2 ^ c ≤ M) :
    (N : ENNReal) / M ≤ (2 : ENNReal)⁻¹ ^ c := by
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
  exact_mod_cast h

/-- `A / B + C / D ≤ 2^-c` from `(A D + C B) · 2^c ≤ B D`. -/
theorem natCast_div_add_div_le {A B C D c : ℕ} (hB : 0 < B) (hD : 0 < D)
    (h : (A * D + C * B) * 2 ^ c ≤ B * D) :
    (A : ENNReal) / B + (C : ENNReal) / D ≤ (2 : ENNReal)⁻¹ ^ c := by
  have hB0 : (B : ENNReal) ≠ 0 := by exact_mod_cast hB.ne'
  have hD0 : (D : ENNReal) ≠ 0 := by exact_mod_cast hD.ne'
  have h1 : (A : ENNReal) / B = ((A * D : ℕ) : ENNReal) / ((B * D : ℕ) : ENNReal) := by
    push_cast
    exact (ENNReal.mul_div_mul_right _ _ hD0 (ENNReal.natCast_ne_top D)).symm
  have h2 : (C : ENNReal) / D = ((C * B : ℕ) : ENNReal) / ((B * D : ℕ) : ENNReal) := by
    push_cast
    rw [mul_comm (B : ENNReal) (D : ENNReal)]
    exact (ENNReal.mul_div_mul_right _ _ hB0 (ENNReal.natCast_ne_top B)).symm
  rw [h1, h2, ENNReal.div_add_div_same, ← Nat.cast_add]
  exact natCast_div_le_inv_pow (Nat.mul_pos hB hD) h

/-- `(a / n)^t = a^t / n^t` in `ENNReal`, for naturals. -/
theorem natCast_div_pow (a n t : ℕ) :
    ((a : ENNReal) / n) ^ t = ((a ^ t : ℕ) : ENNReal) / ((n ^ t : ℕ) : ENNReal) := by
  push_cast
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_pow, ENNReal.inv_pow]

theorem inv_two_pow_lt_one {c : ℕ} (hc : 0 < c) : (2 : ENNReal)⁻¹ ^ c < 1 :=
  pow_lt_one₀ (by simp) (ENNReal.inv_lt_one.mpr (by norm_num)) hc.ne'

theorem inv_two_pow_anti {a b : ℕ} (h : a ≤ b) : (2 : ENNReal)⁻¹ ^ b ≤ (2 : ENNReal)⁻¹ ^ a :=
  pow_le_pow_right_of_le_one' (by simp [ENNReal.inv_le_one]) h

/-! ## The escapes of a unique-decoding level -/

/-- **The fold escape** of a UD level from its numerator: `(2 + 2^(ℓ−1)·udMca)·2^c ≤ 2^192`. -/
theorem eFold_ud_le {κ R : ℕ} {h64 hκ hR} (ℓ c : ℕ)
    (h : (2 * 1 + 2 ^ (ℓ - 1) * udMca κ R) * 2 ^ c ≤ 2 ^ 192) :
    eFold (LevelCode.ud κ R h64 hκ hR) ℓ ≤ (2 : ENNReal)⁻¹ ^ c := by
  rw [eFold, card_E_ennreal, ← two_pow_cast 192]
  exact natCast_div_le_inv_pow (by positivity) h

/-- **The final query group** of a UD level: positions and `λ`. -/
theorem eQueryFinal_ud_le {κ R : ℕ} {h64 hκ hR} (t c : ℕ)
    (h : ((udThr κ R - 1) ^ t * 2 ^ 192 + t * (2 ^ (κ + R)) ^ t) * 2 ^ c ≤
      (2 ^ (κ + R)) ^ t * 2 ^ 192) :
    eQueryFinal (LevelCode.ud κ R h64 hκ hR) t ≤ (2 : ENNReal)⁻¹ ^ c := by
  rw [eQueryFinal, card_E_ennreal]
  simp only [LevelCode.ud_thr, LevelCode.n, LevelCode.ud_κ, LevelCode.ud_R]
  rw [natCast_div_pow, ← two_pow_cast 192]
  exact natCast_div_add_div_le (by positivity) (by positivity) h

/-- **The query group of a level with a next UD level**: positions and `λ` (`L' = 1`). -/
theorem eQueryUd_ud_le {κ R κ' R' : ℕ} {h64 hκ hR h64' hκ' hR'} (t c : ℕ)
    (h : ((udThr κ R - 1) ^ t * 2 ^ 192 + t * (2 ^ (κ + R)) ^ t) * 2 ^ c ≤
      (2 ^ (κ + R)) ^ t * 2 ^ 192) :
    eQueryUd (LevelCode.ud κ R h64 hκ hR) (LevelCode.ud κ' R' h64' hκ' hR') t ≤
      (2 : ENNReal)⁻¹ ^ c := by
  have := eQueryFinal_ud_le (h64 := h64) (hκ := hκ) (hR := hR) t c h
  rwa [eQueryUd, LevelCode.ud_listMax, mul_one, ← eQueryFinal]

/-- The tail rounds: `2/|E| ≤ 2^-191`. -/
theorem eTail_le : eTail ≤ (2 : ENNReal)⁻¹ ^ 191 := by
  rw [eTail, card_E_ennreal, ← two_pow_cast 192,
    show (2 : ENNReal) = ((2 : ℕ) : ENNReal) by norm_num]
  exact natCast_div_le_inv_pow (by positivity) (by norm_num)

/-! ## The configurations -/

/-- `C_main` at P20: `μ = 26`, levels `(6,1,311) (4,2,191) (4,3,156) (4,4,142)`, root `0` of `2`. -/
def cfgMain20 : UdConfig := ⟨26, [⟨6, 1, 311⟩, ⟨4, 2, 191⟩, ⟨4, 3, 156⟩, ⟨4, 4, 142⟩], 8, 0, 2, false, 0⟩

/-- `C_rec` at P20: `μ = 19`, one level `(6,2,191)`, final `2^13` scalars, root `1` of `2`; no direct
final check (A20). -/
def cfgRec20 : UdConfig := ⟨19, [⟨6, 2, 191⟩], 8, 1, 2, false, 0⟩

/-- `C_main` at P8: `μ = 23`, levels `(6,1,49) (4,2,30) (4,3,25) (4,4,22)`, root `0` of `2`. -/
def cfgMain8 : UdConfig := ⟨23, [⟨6, 1, 49⟩, ⟨4, 2, 30⟩, ⟨4, 3, 25⟩, ⟨4, 4, 22⟩], 8, 0, 2, false, 0⟩

/-- The UD codes of `C_main` at P20: `κ = 20, 16, 12, 8`, `R = 1, 2, 3, 4`. -/
noncomputable def codesMain20 : ℕ → LevelCode
  | 0 => LevelCode.ud 20 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 16 2 (by norm_num) (by norm_num) (by norm_num)
  | 2 => LevelCode.ud 12 3 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 8 4 (by norm_num) (by norm_num) (by norm_num)

/-- The UD code of `C_rec` at P20: `κ = 13`, `R = 2`. -/
noncomputable def codesRec20 : ℕ → LevelCode
  | 0 => LevelCode.ud 13 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 9 3 (by norm_num) (by norm_num) (by norm_num)

/-- The UD codes of `C_main` at P8: `κ = 17, 13, 9, 5`, `R = 1, 2, 3, 4`. -/
noncomputable def codesMain8 : ℕ → LevelCode
  | 0 => LevelCode.ud 17 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 13 2 (by norm_num) (by norm_num) (by norm_num)
  | 2 => LevelCode.ud 9 3 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 5 4 (by norm_num) (by norm_num) (by norm_num)

/-- The UD code of `C_rec` at P8: `κ = 11`, `R = 2`. -/
noncomputable def codesRec8 : ℕ → LevelCode
  | _ => LevelCode.ud 11 2 (by norm_num) (by norm_num) (by norm_num)

/-! ## P20: per-group bounds (A13) -/

/-- The query groups (positions and `λ`) of `C_main` at P20. -/
theorem eQuery_main20 :
    eQueryUd (codesMain20 0) (codesMain20 1) 311 ≤ (2 : ENNReal)⁻¹ ^ 129 ∧
      eQueryUd (codesMain20 1) (codesMain20 2) 191 ≤ (2 : ENNReal)⁻¹ ^ 129 ∧
      eQueryUd (codesMain20 2) (codesMain20 3) 156 ≤ (2 : ENNReal)⁻¹ ^ 129 ∧
      eQueryFinal (codesMain20 3) 142 ≤ (2 : ENNReal)⁻¹ ^ 129 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num

/-- **Fold of `C_rec`'s level 1** (S4: `κ = 9`, `R = 3`, four folds): `≤ 2^-166` per challenge. -/
theorem eFold_rec20_1 : eFold (codesRec20 1) 4 ≤ (2 : ENNReal)⁻¹ ^ 166 :=
  eFold_ud_le _ _ (by simp only [udMca, mcaUd, udThr]; norm_num)

/-- The query group of `C_rec` at P20. -/
theorem eQuery_rec20 : eQueryFinal (codesRec20 0) 191 ≤ (2 : ENNReal)⁻¹ ^ 129 :=
  eQueryFinal_ud_le _ _ (by simp only [udThr]; norm_num)

/-- **The levels' arithmetic of `C_main` at P20.** -/
theorem ladderArith_main20 :
    LadderArithUd cfgMain20.μ cfgMain20.per codesMain20 0 0 cfgMain20.levels := by
  obtain ⟨q0, q1, q2, q3⟩ := eQuery_main20
  have h := inv_two_pow_lt_one (c := 129) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain20, codesMain20], le_rfl, rfl, rfl, q1.trans_lt h, by norm_num [cfgMain20, codesMain20], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain20, codesMain20], le_rfl, rfl, rfl, q3.trans_lt h, by norm_num [cfgMain20, codesMain20]⟩

/-- **The levels' arithmetic of `C_rec` at P20.** -/
theorem ladderArith_rec20 :
    LadderArithUd cfgRec20.μ cfgRec20.per codesRec20 0 0 cfgRec20.levels :=
  ⟨rfl, rfl, eQuery_rec20.trans_lt (inv_two_pow_lt_one (by norm_num)),
    by norm_num [cfgRec20, codesRec20]⟩

/-! ## P8: the test set, `2^-20` -/

/-- The query groups of P8 (for the arithmetic). -/
theorem eQuery_P8 :
    eQueryUd (codesMain8 0) (codesMain8 1) 49 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryUd (codesMain8 1) (codesMain8 2) 30 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryUd (codesMain8 2) (codesMain8 3) 25 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesMain8 3) 22 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesRec8 0) 30 ≤ (2 : ENNReal)⁻¹ ^ 20 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_, eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num

/-- **The levels' arithmetic of `C_main` at P8.** -/
theorem ladderArith_main8 :
    LadderArithUd cfgMain8.μ cfgMain8.per codesMain8 0 0 cfgMain8.levels := by
  obtain ⟨q0, q1, q2, q3, -⟩ := eQuery_P8
  have h := inv_two_pow_lt_one (c := 20) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain8, codesMain8], le_rfl, rfl, rfl, q1.trans_lt h, by norm_num [cfgMain8, codesMain8], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain8, codesMain8], le_rfl, rfl, rfl, q3.trans_lt h, by norm_num [cfgMain8, codesMain8]⟩

/-! ## The stacked openings at lvm's parameters -/

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirParams

section ScopeLvmWhirParams24
-- New for lvm2 (WP T-V): S2's WHIR openings (FRZ-0 §2.1, row `LvmWhirParams`): `C_main` at ν = 24 (P20)
-- and S2's P8 test set (`C_main` ν = 23 with three levels, `C_rec` ν = 18), their unique-decoding codes
-- and per-group error bounds, by `norm_num` on natural numbers, with v1's helpers from `LvmWhirParams`.
/-
  LeanVM.Protocol.Whir.Sound (lvm2 S2 parameters)

  The configurations `cfgMain24`, `cfgMain23`, `cfgRec18`, their codes, the arithmetic
  `LadderArithUd`, the escape bounds `whirEpsUd ≤ 2^-129` (P20) and `≤ 2^-20` (P8), and the
  stacked-opening specifications at those parameters. `C_rec` at P20 stays v1's `cfgRec20`.
-/



-- (GOLF2: 9 declarations that `certified` does not use moved verbatim to `LvmWhirSuffixROff`, outside its import closure.)

/-!
# lvm2's S2 WHIR parameters

| opening | `μ` | levels `(ℓ, R, t)` | `κ_i` | root `c₀` of `n₀` |
|---|---|---|---|---|
| `cfgMain24` (`C_main`, P20) | 24 | (6,1,311) (4,2,191) (4,3,156) | 18 14 10 | 0 of 2 |
| `cfgRec20` (`C_rec`, P20, v1) | 19 | (6,2,191) | 13 | 1 of 2 |
| `cfgMain23` (`C_main`, P8) | 23 | (6,1,49) (4,2,30) (4,3,25) | 17 13 9 | 0 of 2 |
| `cfgRec18` (`C_rec`, P8) | 18 | (6,2,30) | 12 | 1 of 2 |

As in v1: 8 positions per challenge, `direct = false`, every level's code `LevelCode.ud κ_i R_i`;
the final residuals are `2^10` (`cfgMain24`), `2^9` (`cfgMain23`) and `2^12` (`cfgRec18`) scalars.
`C_main` is root 0 and `C_rec` root 1 of `n₀ = 2`, exactly as v1.

Per-group bounds at P20 (A13):

* fold, per challenge: `eFold ≤ 2^-151, 2^-160, 2^-167` (exact `2^-152.0`, `2^-160.4`, `2^-167.2`;
  level 0's numerator `2^40 + 2^24 + 2` is just above `2^40`, hence 151);
* positions and query groups (with `λ`) `≤ 2^-129` at `t = 311, 191, 156`;
* `whirEpsUd ≤ 2^-129`. At P8 (20-bit test set) `≤ 2^-20`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset

-- The positions' bounds raise `(A − 1)` to the query counts (up to 311): let `norm_num` evaluate them.
set_option exponentiation.threshold 512

section

/-! ## The configurations -/

/-- `C_main` at S2 P20: `μ = 24`, levels `(6,1,311) (4,2,191) (4,3,156)`, root `0` of `2`. -/
def cfgMain24 : UdConfig := ⟨24, [⟨6, 1, 311⟩, ⟨4, 2, 191⟩, ⟨4, 3, 156⟩], 8, 0, 2, false, 0⟩

/-- `C_main` at S2 P8: `μ = 23`, levels `(6,1,49) (4,2,30) (4,3,25)`, root `0` of `2`. -/
def cfgMain23 : UdConfig := ⟨23, [⟨6, 1, 49⟩, ⟨4, 2, 30⟩, ⟨4, 3, 25⟩], 8, 0, 2, false, 0⟩

/-- `C_rec` at S2 P8: `μ = 18`, one level `(6,2,30)`, final `2^12` scalars, root `1` of `2`. -/
def cfgRec18 : UdConfig := ⟨18, [⟨6, 2, 30⟩], 8, 1, 2, false, 0⟩

/-- The UD codes of `C_main` at S2 P20: `κ = 18, 14, 10`, `R = 1, 2, 3`. -/
noncomputable def codesMain24 : ℕ → LevelCode
  | 0 => LevelCode.ud 18 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 14 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 10 3 (by norm_num) (by norm_num) (by norm_num)

/-- The UD codes of `C_main` at S2 P8: `κ = 17, 13, 9`, `R = 1, 2, 3`. -/
noncomputable def codesMain23 : ℕ → LevelCode
  | 0 => LevelCode.ud 17 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 13 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 9 3 (by norm_num) (by norm_num) (by norm_num)

/-- The UD codes of `C_rec` at S2 P8: `κ = 12`, `R = 2`; level 1 (S4) `κ = 8`, `R = 3`. -/
noncomputable def codesRec18 : ℕ → LevelCode
  | 0 => LevelCode.ud 12 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 8 3 (by norm_num) (by norm_num) (by norm_num)

/-! ## P20: per-group bounds (A13) -/

/-- The query groups (positions and `λ`) of `C_main` at S2 P20. -/
theorem eQuery_main24 :
    eQueryUd (codesMain24 0) (codesMain24 1) 311 ≤ (2 : ENNReal)⁻¹ ^ 129 ∧
      eQueryUd (codesMain24 1) (codesMain24 2) 191 ≤ (2 : ENNReal)⁻¹ ^ 129 ∧
      eQueryFinal (codesMain24 2) 156 ≤ (2 : ENNReal)⁻¹ ^ 129 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryFinal_ud_le _ _ ?_⟩ <;>
    simp only [udThr] <;> norm_num

/-- **The levels' arithmetic of `C_main` at S2 P20.** -/
theorem ladderArith_main24 :
    LadderArithUd cfgMain24.μ cfgMain24.per codesMain24 0 0 cfgMain24.levels := by
  obtain ⟨q0, q1, q2⟩ := eQuery_main24
  have h := inv_two_pow_lt_one (c := 129) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain24, codesMain24], le_rfl,
    rfl, rfl, q1.trans_lt h, by norm_num [cfgMain24, codesMain24], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain24, codesMain24]⟩

/-! ## S2 P8: the test set, `2^-20` -/

/-- The query groups of S2 P8 (for the arithmetic). -/
theorem eQuery_P8s2 :
    eQueryUd (codesMain23 0) (codesMain23 1) 49 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryUd (codesMain23 1) (codesMain23 2) 30 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesMain23 2) 25 ≤ (2 : ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesRec18 0) 30 ≤ (2 : ENNReal)⁻¹ ^ 20 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryFinal_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num

/-- **The levels' arithmetic of `C_main` at S2 P8.** -/
theorem ladderArith_main23 :
    LadderArithUd cfgMain23.μ cfgMain23.per codesMain23 0 0 cfgMain23.levels := by
  obtain ⟨q0, q1, q2, -⟩ := eQuery_P8s2
  have h := inv_two_pow_lt_one (c := 20) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain23, codesMain23], le_rfl,
    rfl, rfl, q1.trans_lt h, by norm_num [cfgMain23, codesMain23], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain23, codesMain23]⟩

/-- **The levels' arithmetic of `C_rec` at S2 P8.** -/
theorem ladderArith_rec18 :
    LadderArithUd cfgRec18.μ cfgRec18.per codesRec18 0 0 cfgRec18.levels :=
  ⟨rfl, rfl, eQuery_P8s2.2.2.2.trans_lt (inv_two_pow_lt_one (by norm_num)),
    by norm_num [cfgRec18, codesRec18]⟩

/-! ## The stacked openings at S2's parameters -/

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirParams24

section ScopeLvmWhirParamsG
-- New for lvm2 (WP PI-GRIND): S2's WHIR openings with in-answer grinding, the query counts lowered by the
-- discount `2^-g` (PI-OPT R4: g = 14 on every position group at P20; g = 4 on the P8 test set).
/-
  LeanVM.Protocol.Whir.Sound (lvm2 S2 parameters with grinding)

  The configurations `cfgMain24G`, `cfgRec20G` (P20, g = 14) and `cfgMain23G`, `cfgRec18G` (P8,
  g = 4), the escape bounds `whirEpsUd ≤ 2^-129` (P20) and `≤ 2^-20` (P8), the arithmetic and
  the stacked-opening specifications. The codes are `LvmWhirParams24`'s and v1's: grinding changes
  only the query counts.
-/



-- (GOLF2: 8 declarations that `certified` does not use moved verbatim to `LvmWhirSuffixROff`, outside its import closure.)

/-!
# S2's WHIR parameters with grinding

| opening | `μ` | levels `(ℓ, R, t)` | `g` | root `c₀` of `n₀` |
|---|---|---|---|---|
| `cfgMain24G` (`C_main`, P20) | 24 | (6,1,278) (4,2,170) (4,3,139) | 14 | 0 of 2 |
| `cfgRec20G` (`C_rec`, P20; S4) | 19 | (6,2,170) (4,3,139) | 14 | 1 of 2 |
| `cfgMain23G` (`C_main`, P8) | 23 | (6,1,39) (4,2,24) (4,3,20) | 4 | 0 of 2 |
| `cfgRec18G` (`C_rec`, P8; S4) | 18 | (6,2,24) (4,3,20) | 4 | 1 of 2 |

`t = udQueries (sec − g) R` (`sec = 129` at P20, `20` at P8). The query groups (positions and `λ`)
escape with at most `2^-(sec − g)` before the discount (`eQuery_main24G`, …), so at most `2^-sec`
after it (`disc_le`). The folds and the tail are unchanged.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset

set_option exponentiation.threshold 512

section

/-- The discount turns a `2^-c` escape into `2^-(g + c)`. -/
theorem disc_le {x : ENNReal} {c : ℕ} (g : ℕ) (h : x ≤ (2 : ENNReal)⁻¹ ^ c) :
    (2 : ENNReal)⁻¹ ^ g * x ≤ (2 : ENNReal)⁻¹ ^ (g + c) := by
  rw [pow_add]; gcongr

/-! ## The configurations -/

/-- `C_main` at S2 P20 with grinding: levels `(6,1,278) (4,2,170) (4,3,139)`, `g = 14`. -/
def cfgMain24G : UdConfig := ⟨24, [⟨6, 1, 278⟩, ⟨4, 2, 170⟩, ⟨4, 3, 139⟩], 8, 0, 3, false, 14⟩

/-- `C_rec` at P20 with grinding: one level `(6,2,170)`, `g = 14`. -/
def cfgRec20G : UdConfig := ⟨19, [⟨6, 2, 170⟩, ⟨4, 3, 139⟩], 8, 1, 2, false, 14⟩

/-- `C_main` at S2 P8 with grinding: levels `(6,1,39) (4,2,24) (4,3,20)`, `g = 4`. -/
def cfgMain23G : UdConfig := ⟨23, [⟨6, 1, 39⟩, ⟨4, 2, 24⟩, ⟨4, 3, 20⟩], 8, 0, 3, false, 4⟩

/-- `C_rec` at S2 P8 with grinding: one level `(6,2,24)`, `g = 4`. -/
def cfgRec18G : UdConfig := ⟨18, [⟨6, 2, 24⟩, ⟨4, 3, 20⟩], 8, 1, 2, false, 4⟩

/-! ## P20 -/

/-- The query groups at P20 with `g = 14`: `≤ 2^-115` before the discount. -/
theorem eQuery_main24G :
    eQueryUd (codesMain24 0) (codesMain24 1) 278 ≤ (2 : ENNReal)⁻¹ ^ 115 ∧
      eQueryUd (codesMain24 1) (codesMain24 2) 170 ≤ (2 : ENNReal)⁻¹ ^ 115 ∧
      eQueryFinal (codesMain24 2) 139 ≤ (2 : ENNReal)⁻¹ ^ 115 ∧
      eQueryFinal (codesRec20 0) 170 ≤ (2 : ENNReal)⁻¹ ^ 115 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryFinal_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num

/-- The query groups of `C_rec`'s two levels at P20 with `g = 14` (S4): `≤ 2^-115` before the
discount. -/
theorem eQuery_rec20G :
    eQueryUd (codesRec20 0) (codesRec20 1) 170 ≤ (2 : ENNReal)⁻¹ ^ 115 ∧
      eQueryFinal (codesRec20 1) 139 ≤ (2 : ENNReal)⁻¹ ^ 115 :=
  ⟨eQueryUd_ud_le _ _ (by simp only [udThr]; norm_num), eQueryFinal_ud_le _ _ (by simp only [udThr]; norm_num)⟩

/-- **The levels' arithmetic of `C_main` at S2 P20 with grinding.** -/
theorem ladderArith_main24G :
    LadderArithUd cfgMain24G.μ cfgMain24G.per codesMain24 0 0 cfgMain24G.levels := by
  obtain ⟨q0, q1, q2, -⟩ := eQuery_main24G
  have h := inv_two_pow_lt_one (c := 115) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain24G, codesMain24], le_rfl,
    rfl, rfl, q1.trans_lt h, by norm_num [cfgMain24G, codesMain24], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain24G, codesMain24]⟩

/-- **The levels' arithmetic of `C_rec` at P20 with grinding.** -/
theorem ladderArith_rec20G :
    LadderArithUd cfgRec20G.μ cfgRec20G.per codesRec20 0 0 cfgRec20G.levels := by
  obtain ⟨q0, q1⟩ := eQuery_rec20G
  have h := inv_two_pow_lt_one (c := 115) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgRec20G, codesRec20], le_rfl, rfl, rfl, q1.trans_lt h,
    by norm_num [cfgRec20G, codesRec20]⟩

/-! ## P8 -/

/-- The query groups at P8 with `g = 4`: `≤ 2^-16` before the discount. -/
theorem eQuery_P8G :
    eQueryUd (codesMain23 0) (codesMain23 1) 39 ≤ (2 : ENNReal)⁻¹ ^ 16 ∧
      eQueryUd (codesMain23 1) (codesMain23 2) 24 ≤ (2 : ENNReal)⁻¹ ^ 16 ∧
      eQueryFinal (codesMain23 2) 20 ≤ (2 : ENNReal)⁻¹ ^ 16 ∧
      eQueryFinal (codesRec18 0) 24 ≤ (2 : ENNReal)⁻¹ ^ 16 := by
  refine ⟨eQueryUd_ud_le _ _ ?_, eQueryUd_ud_le _ _ ?_, eQueryFinal_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num

/-- The query groups of `C_rec`'s two levels at S2 P8 with `g = 4` (S4). -/
theorem eQuery_rec18G :
    eQueryUd (codesRec18 0) (codesRec18 1) 24 ≤ (2 : ENNReal)⁻¹ ^ 16 ∧
      eQueryFinal (codesRec18 1) 20 ≤ (2 : ENNReal)⁻¹ ^ 16 :=
  ⟨eQueryUd_ud_le _ _ (by simp only [udThr]; norm_num), eQueryFinal_ud_le _ _ (by simp only [udThr]; norm_num)⟩

/-- **The levels' arithmetic of `C_main` at S2 P8 with grinding.** -/
theorem ladderArith_main23G :
    LadderArithUd cfgMain23G.μ cfgMain23G.per codesMain23 0 0 cfgMain23G.levels := by
  obtain ⟨q0, q1, q2, -⟩ := eQuery_P8G
  have h := inv_two_pow_lt_one (c := 16) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgMain23G, codesMain23], le_rfl,
    rfl, rfl, q1.trans_lt h, by norm_num [cfgMain23G, codesMain23], le_rfl,
    rfl, rfl, q2.trans_lt h, by norm_num [cfgMain23G, codesMain23]⟩

/-- **The levels' arithmetic of `C_rec` at S2 P8 with grinding.** -/
theorem ladderArith_rec18G :
    LadderArithUd cfgRec18G.μ cfgRec18G.per codesRec18 0 0 cfgRec18G.levels := by
  obtain ⟨q0, q1⟩ := eQuery_rec18G
  have h := inv_two_pow_lt_one (c := 16) (by norm_num)
  exact ⟨rfl, rfl, q0.trans_lt h, by norm_num [cfgRec18G, codesRec18], le_rfl, rfl, rfl, q1.trans_lt h,
    by norm_num [cfgRec18G, codesRec18]⟩

/-! ## The stacked openings -/

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirParamsG
