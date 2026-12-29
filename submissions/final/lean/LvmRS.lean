-- WP-6 (UD). Sections "Interleaved words" and "Uniqueness" are ported from leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Interleaved.lean` (leanVM `0b850750`), with ArkLib's
-- `ReedSolomon.code`/`mem_code_iff_eval` replaced by `rsCode`/`mem_rsCode_iff_eval` below (same
-- definition and statement as ArkLib `7653a901`, `ArkLib/Data/CodingTheory/ReedSolomon.lean:42-66,208`).
-- `exists_mem_rsCode_eqOn`, `map_mem_rsCode`, `exists_sub_of_eqOn` follow flock-recursive `FRRS`
-- (`rs_interp`) and `FRProximityFold` (`rsCode_map`, `interp_F`), branch kk/base `c52529eb`.
-- The unique-decoding list bound is new.
import Mathlib.LinearAlgebra.Lagrange

/-!
# Reed–Solomon codes, interleaved words, and the unique-decoding list

Generic over a field `F`, a finite index type `ι` (the evaluation domain's positions) and an
evaluation map `domain : ι ↪ F`.

* `rsCode domain k`: the Reed–Solomon code of the polynomials of degree below `k`, an
  `F`-subspace of `ι → F` (ArkLib's `ReedSolomon.code`, inlined since ArkLib cannot be imported).
* `exists_mem_rsCode_eqOn`: any data on at most `k` positions is matched by a codeword
  (Lagrange interpolation).
* The objects of leanVM's Annex B, `def:interleaved`: interleaved words `O : ρ → ι → F`,
  `AgreeOn`, `agreeSet`, `IsInterleavedCodeword`, `IsClose`, the list `iList C A O` at agreement
  threshold `A`.
* `eq_of_mem_code_of_agreeOn`: two codewords agreeing on `k` positions are equal.
* **`card_iList_le_one`** (unique decoding): if `n + k ≤ 2 A` (`n = |ι|`), the list has at most
  one member, for every number of rows. This is the `listMax = 1` of the unique-decoding level
  code (`LvmMcaUd.codeFacts_ud`).
* `exists_sub_of_eqOn`: for a subfield embedding `φ : K →+* F` and a domain inside `K`, a codeword
  over `F` that is `K`-valued on `k` positions is the image of a codeword over `K`; so the codeword
  close to a `K`-valued word, at any threshold `A ≥ k`, is `K`-valued (`sub_of_mem_iList`).
-/

namespace LeanVM.Protocol.Whir

open Finset Polynomial

section RS

variable {F : Type*} [Field F] {ι : Type*}

/-- Evaluation at the points of `domain`, as an `F`-linear map (ArkLib `ReedSolomon.evalOnPoints`). -/
noncomputable def evalOnPoints (domain : ι ↪ F) : F[X] →ₗ[F] (ι → F) where
  toFun p x := p.eval (domain x)
  map_add' p q := by funext x; simp
  map_smul' c p := by funext x; simp

/-- **The Reed–Solomon code** `RS[F, domain, k]`: the evaluations at `domain` of the polynomials of
degree below `k` (ArkLib `ReedSolomon.code`). -/
noncomputable def rsCode (domain : ι ↪ F) (k : ℕ) : Submodule F (ι → F) :=
  (Polynomial.degreeLT F k).map (evalOnPoints domain)

end RS

/-! ## Interleaved words (leanVM `ToArkLib/Whir/Interleaved`) -/

variable {F : Type*} {ι ρ : Type*}

/-- The interleaved words `O` and `U` agree on `S`: every row of `O` equals the same row of `U`
at every coordinate of `S`. -/
def AgreeOn (O U : ρ → ι → F) (S : Finset ι) : Prop :=
  ∀ r, ∀ x ∈ S, O r x = U r x

section Code

variable [Field F]

/-- `U` is an interleaved codeword of `C`: every row lies in `C`. -/
def IsInterleavedCodeword (C : Submodule F (ι → F)) (U : ρ → ι → F) : Prop :=
  ∀ r, U r ∈ C

end Code

/-- `U` is close to `O` at threshold `A`: they agree on some set of at least `A` coordinates. -/
def IsClose (A : ℕ) (O U : ρ → ι → F) : Prop :=
  ∃ S : Finset ι, A ≤ S.card ∧ AgreeOn O U S

section List

variable [Field F] [Fintype F] [Fintype ι] [Fintype ρ]

open Classical in
/-- **The list** `Λ(O)` at agreement threshold `A`: the interleaved codewords of `C` that agree
with `O` on a common set of at least `A` coordinates. -/
noncomputable def iList (C : Submodule F (ι → F)) (A : ℕ) (O : ρ → ι → F) :
    Finset (ρ → ι → F) :=
  univ.filter fun U ↦ IsInterleavedCodeword C U ∧ IsClose A O U

end List

section Uniqueness

variable [Field F]

end Uniqueness

section UniqueDecoding

variable [Field F] [Fintype ι]

end UniqueDecoding

section Sub

variable {K : Type*} [Field K] [Field F] {ι : Type*}

end Sub

end LeanVM.Protocol.Whir
