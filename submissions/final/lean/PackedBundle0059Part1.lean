import LvmKeccakRmfeLit
import PackedBundle0041
import PackedBundle0059
import LvmCpAmbientStacking

section ScopeLvmClaims
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Claims.lean` (formal rev 40f877dc),
-- with, from `Protocol/Verifier/Claims.lean`, `ColumnClaim.stackClaim` (lines 36-39) and the
-- `AllRet` machinery (lines 109-187), and, from `Statement/LeanVmVerifier.lean`, `ringSwitchClaim`
-- (lines 1974-1978), as `LvmClaims` for lvm (WP-2). The rest of `Verifier/Claims` (the claim-list
-- form of the leanISA verifier, `buildLayout_ok`, ...) is leanISA-specific and not ported.



-- (GOLF2: 6 declarations that `certified` does not use moved verbatim to `LvmMPMidTOff`, outside its import closure.)

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics LeanVM.Protocol.Compile

section


/-- A column claim as a claim on the stack, at its column's placement. -/
def ColumnClaim.stackClaim (c : ColumnClaim) (layout : Layout) : StackClaim :=
  let point := (layout.placement c.column).stackPoint c.point layout.stackLog
  (fun x ↦ eqEval point x, c.value)

/-! ## Every value a program returns -/

namespace Claims

/-- Every value a program can return satisfies `P`, whatever it reads and samples: an inductive
predicate, so that elaboration does not unfold it along a program. -/
inductive AllRetI {α : Type} (P : α → Prop) : VerifierProgram α → Prop
  | ret {a : α} : P a → AllRetI P (.ret a)
  | fail : AllRetI P .fail
  | read {k : E → VerifierProgram α} : (∀ x, AllRetI P (k x)) → AllRetI P (.read k)
  | sample {k : E → VerifierProgram α} : (∀ c, AllRetI P (k c)) → AllRetI P (.sample k)
  | grind {b : ℕ} {k : VerifierProgram α} : AllRetI P k → AllRetI P (.grind b k)
  | commit {h w : ℕ} {k : VerifierProgram α} : AllRetI P k → AllRetI P (.commit h w k)
  | query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} :
      (∀ r, AllRetI P (k r)) → AllRetI P (.query i ps k)

/-- Every value `p` can return satisfies `P`. -/
abbrev AllRet {α : Type} (p : VerifierProgram α) (P : α → Prop) : Prop := AllRetI P p

theorem AllRet.mono {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) {p : VerifierProgram α}
    (hp : AllRet p P) : AllRet p Q := by
  induction hp with
  | ret h => exact .ret (hPQ _ h)
  | fail => exact .fail
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih

theorem AllRet.bind {α β : Type} {Q : α → Prop} {P : β → Prop} {f : α → VerifierProgram β}
    (hf : ∀ a, Q a → AllRet (f a) P) (p : VerifierProgram α) (hp : AllRet p Q) : AllRet (p.bind f)
        P := by
  induction hp with
  | ret h => exact hf _ h
  | fail => exact .fail
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih

end Claims

end

end LeanVM.Protocol.Verifier

namespace LeanVM.Protocol.EndToEnd

open LeanVM.Parameters LeanVM.Protocol.Verifier

section

/-- The cube point of index `x` on `μ` coordinates, bit `0` first, with coordinates `0`/`1`
in `E`. -/
def boolPoint (μ x : ℕ) : List E :=
  (List.range μ).map fun i ↦ if x.testBit i then 1 else 0

/-- The meaning of a stack claim: the weight's values on the cube, paired with the stack, give
the value. -/
def StackClaim.Holds (μ : ℕ) (c : StackClaim) (q : Column μ) : Prop :=
  ∑ x : Fin (2 ^ μ), c.1 (boolPoint μ x) * ofK (q.values.getD x 0) = c.2

/-- A weight function is the multilinear extension of its values on the cube: at every point of
`μ` coordinates it is `Σ_x w(x) · eq(x, point)`. -/
def IsMultilinearFn (μ : ℕ) (w : List E → E) : Prop :=
  ∀ point : List E, point.length = μ →
    w point = ∑ x : Fin (2 ^ μ), w (boolPoint μ x) * eqEval (boolPoint μ x) point

/-- Every column claim of a list holds of the stack, each placed on the stack by the layout. -/
def ColumnClaimsHold (layout : Layout) (cs : List ColumnClaim) (q : Column layout.stackLog) :
    Prop :=
  ∀ c ∈ cs, StackClaim.Holds layout.stackLog (c.stackClaim layout) q

/-- Every claim of the list holds of the stack `q`, by a reading `H` of a claim (for leanISA,
`Front.WireHolds`: the `KECCAK` output lanes read as the derived columns they claim, every other
column on the stack). -/
def ClaimsHoldBy {layout : Layout} (H : ColumnClaim → Column layout.stackLog → Prop)
    (cs : List ColumnClaim) (q : Column layout.stackLog) : Prop :=
  ∀ c ∈ cs, H c q

end
end LeanVM.Protocol.EndToEnd

end ScopeLvmClaims

section ScopeLvmWhirSumcheck
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Sumcheck.lean` (formal rev 40f877dc) as `LvmWhirSumcheck` for lvm (WP-7; base: WP-2's 4.34.1 port, branch lvm/PB-whir).
/-
  LeanVM.Protocol.Whir.Sound.Sumcheck

  Weighted claims about messages on a cube, multiaffine weight functions on lists of field
  elements, and the sumcheck step of WHIR's round-by-round soundness: binding the first
  coordinate of a violated claim at a challenge keeps it violated except at two challenges.
-/






/-!
# Weighted claims and the sumcheck step

The deployed verifier (`LeanVM.Protocol.Verifier.verifyWhir`, a transcription of
`verify_whir`, `crates/verifier/src/whir.rs:141-265` at leanVM `40f877dc`) holds its weights as
functions `List E → E`, evaluated at points of the remaining variables (`GluedClaim.weightAt`,
`evaluate_basis`), and its running claim as a value. This module gives these the meaning of Annex B
(`doc/leanvm/body/b-polynomial-commitment-scheme.tex`, Theorem `thm:rbr`):

* `bitsL p` is the cube point `p : Fin n → Bool` as a list of `0`/`1` elements of `E`, coordinate
  `0` first.
* `IsMultiaffine n Φ`: on lists of length `n`, `Φ` is affine in each coordinate. This is what the
  sumcheck needs of a weight: its extension in one variable at a time.
* `claimSum Φ g`: the inner product of the weight `Φ` with a message `g` whose variables are split
  into `m` *lane* variables (rows of an interleaved word, bound first) and `κ` *message* variables:
  `Σ_u Σ_x Φ(u ++ x)·g(u, x)`. A claim `(Φ, σ)` holds of `g` when `claimSum Φ g = σ`.
* `foldRows s g`: the message with its first lane variable bound to `s`,
  `(1 − s)·g(0, ·) + s·g(1, ·)`, the decoded form of folding an interleaved word.

The sumcheck step (`card_sumcheck_bad_le`): if `g` violates `(Φ, σ)` and the prover's round
polynomial `h = [c₀, c₁, c₂]` satisfies `h(0) + h(1) = σ`, then at most `2` challenges `s` give
`h(s) = claimSum Φ(s, ·) (foldRows s g)`, i.e. let the folded message satisfy the folded claim
`(Φ(s, ·), h(s))`. The honest round polynomial `H` of `g` is quadratic (`honest`), has
`H(0) + H(1) = claimSum Φ g` and `H(s) = claimSum Φ(s, ·) (foldRows s g)`, so it differs from `h`,
and two distinct quadratics agree at at most two points.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset

section

/-! ## Cube points as lists -/

/-- A bit as an element of `E`. -/
def bitE (b : Bool) : E := if b then 1 else 0

/-- The cube point `p` as a list of `0`/`1` elements, coordinate `0` first. -/
def bitsL {n : ℕ} (p : Fin n → Bool) : List E := List.ofFn fun i ↦ bitE (p i)

@[simp] theorem length_bitsL {n : ℕ} (p : Fin n → Bool) : (bitsL p).length = n := by
  simp [bitsL]

@[simp] theorem bitsL_cons {n : ℕ} (b : Bool) (p : Fin n → Bool) :
    bitsL (Fin.cons b p : Fin (n + 1) → Bool) = bitE b :: bitsL p := by
  simp [bitsL, List.ofFn_succ]

@[simp] theorem bitsL_zero (p : Fin 0 → Bool) : bitsL p = [] := by
  simp [bitsL]

@[simp] theorem bitE_false : bitE false = 0 := rfl

@[simp] theorem bitE_true : bitE true = 1 := rfl

/-! ## Multiaffine weights -/

/-- `Φ` is affine in each coordinate on lists of length `n`. -/
def IsMultiaffine (n : ℕ) (Φ : List E → E) : Prop :=
  ∀ l : List E, l.length = n → ∀ k < n, ∀ X : E,
    Φ (l.set k X) = (1 - X) * Φ (l.set k 0) + X * Φ (l.set k 1)

namespace IsMultiaffine

variable {n : ℕ} {Φ Ψ : List E → E}

/-- Affine in the first coordinate. -/
theorem head (hΦ : IsMultiaffine (n + 1) Φ) (r : List E) (hr : r.length = n) (X : E) :
    Φ (X :: r) = (1 - X) * Φ (0 :: r) + X * Φ (1 :: r) := by
  have := hΦ (0 :: r) (by simp [hr]) 0 (Nat.succ_pos n) X
  simpa using this

/-- Binding a prefix keeps the weight multiaffine. -/
theorem append {m : ℕ} (hΦ : IsMultiaffine (m + n) Φ) (pre : List E) (hpre : pre.length = m) :
    IsMultiaffine n fun r ↦ Φ (pre ++ r) := by
  intro l hl k hk X
  have h := hΦ (pre ++ l) (by simp [hl, hpre]) (pre.length + k) (by omega) X
  simpa [List.set_append_right _ _ (Nat.le_add_right _ _)] using h

/-- Sums of multiaffine weights are multiaffine. -/
theorem add (hΦ : IsMultiaffine n Φ) (hΨ : IsMultiaffine n Ψ) :
    IsMultiaffine n fun r ↦ Φ r + Ψ r := by
  intro l hl k hk X
  simp only [hΦ l hl k hk X, hΨ l hl k hk X]
  ring

/-- Scalar multiples of multiaffine weights are multiaffine. -/
theorem const_mul (hΦ : IsMultiaffine n Φ) (c : E) : IsMultiaffine n fun r ↦ c * Φ r := by
  intro l hl k hk X
  simp only [hΦ l hl k hk X]
  ring

/-- Constants are multiaffine. -/
theorem const (c : E) : IsMultiaffine n fun _ ↦ c := by
  intro l _ k _ X
  ring

/-- Zero is multiaffine. -/
theorem zero : IsMultiaffine n fun _ ↦ 0 := const 0

/-- Finite sums of multiaffine weights are multiaffine. -/
theorem sum {ι : Type*} (s : Finset ι) (Φs : ι → List E → E)
    (h : ∀ i ∈ s, IsMultiaffine n (Φs i)) : IsMultiaffine n fun r ↦ ∑ i ∈ s, Φs i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end IsMultiaffine

/-! ## Claims -/

/-- The inner product of the weight `Φ` with a message on `m` lane variables and `κ` message
variables: `Σ_u Σ_x Φ(u ++ x)·g(u, x)`. -/
def claimSum {m κ : ℕ} (Φ : List E → E) (g : (Fin m → Bool) → (Fin κ → Bool) → E) : E :=
  ∑ u, ∑ x, Φ (bitsL u ++ bitsL x) * g u x

/-- The message with its first lane variable bound to `s`: `(1 − s)·g(0, ·) + s·g(1, ·)`. -/
def foldRows {m κ : ℕ} (s : E) (g : (Fin (m + 1) → Bool) → (Fin κ → Bool) → E) :
    (Fin m → Bool) → (Fin κ → Bool) → E :=
  fun u x ↦ (1 - s) * g (Fin.cons false u) x + s * g (Fin.cons true u) x

/-- A sum over the cube `Fin (m + 1) → Bool` splits on the first coordinate. -/
theorem sum_cube_succ {m : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin (m + 1) → Bool) → M) :
    ∑ u, f u = ∑ u : Fin m → Bool, (f (Fin.cons false u) + f (Fin.cons true u)) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) ↦ Bool)
    (fun p ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

/-! ## The honest round polynomial -/

section Honest

variable {m κ : ℕ} (Φ : List E → E) (g : (Fin (m + 1) → Bool) → (Fin κ → Bool) → E)

/-- The coefficients `H₀, H₁, H₂` of the honest round polynomial of `g` for the weight `Φ`:
`H(X) = Σ_{u,x} Φ(X, u, x)·((1 − X) g(0, u, x) + X g(1, u, x))` with `Φ` affine in `X`. -/
def honest : Fin 3 → E :=
  let a : (Fin m → Bool) → (Fin κ → Bool) → E := fun u x ↦ Φ (0 :: (bitsL u ++ bitsL x))
  let b : (Fin m → Bool) → (Fin κ → Bool) → E := fun u x ↦ Φ (1 :: (bitsL u ++ bitsL x))
  let c : (Fin m → Bool) → (Fin κ → Bool) → E := fun u x ↦ g (Fin.cons false u) x
  let d : (Fin m → Bool) → (Fin κ → Bool) → E := fun u x ↦ g (Fin.cons true u) x
  ![∑ u, ∑ x, a u x * c u x,
    ∑ u, ∑ x, (a u x * (d u x - c u x) + c u x * (b u x - a u x)),
    ∑ u, ∑ x, (b u x - a u x) * (d u x - c u x)]

/-- The honest polynomial at `s` is the folded claim: `H(s) = claimSum Φ(s, ·) (foldRows s g)`. -/
theorem honest_eval (hΦ : IsMultiaffine (m + 1 + κ) Φ) (s : E) :
    honest Φ g 0 + s * (honest Φ g 1 + s * honest Φ g 2) =
      claimSum (fun r ↦ Φ (s :: r)) (foldRows s g) := by
  simp only [honest, claimSum, foldRows, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hΦ' : IsMultiaffine (m + κ + 1) Φ := by rwa [show m + κ + 1 = m + 1 + κ by omega]
  rw [hΦ'.head (bitsL u ++ bitsL x) (by simp) s]
  ring

/-- The honest polynomial sums to the claim: `H(0) + H(1) = claimSum Φ g`. -/
theorem honest_sum (hΦ : IsMultiaffine (m + 1 + κ) Φ) :
    honest Φ g 0 + (honest Φ g 0 + 1 * (honest Φ g 1 + 1 * honest Φ g 2)) = claimSum Φ g := by
  have h1 := honest_eval Φ g hΦ 1
  rw [h1]
  simp only [honest, claimSum, Matrix.cons_val_zero, foldRows, sum_cube_succ, bitsL_cons,
    bitE_false, bitE_true, List.cons_append, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  ring

end Honest

/-! ## The sumcheck step -/

/-- The prover's quadratic `[c₀, c₁, c₂]` evaluated by `polyEval` is `c₀ + s (c₁ + s c₂)`. -/
theorem polyEval_three (c₀ c₁ c₂ s : E) :
    polyEval [c₀, c₁, c₂] s = c₀ + s * (c₁ + s * c₂) := by
  simp [polyEval]
  ring

/-- **The sumcheck step.** If the message `g` violates the claim `(Φ, σ)` and the prover's
quadratic `h = [c₀, c₁, c₂]` has `h(0) + h(1) = σ`, at most two challenges `s` let the folded
message satisfy the folded claim `(Φ(s, ·), h(s))`. -/
theorem card_sumcheck_bad_le {m κ : ℕ} (Φ : List E → E) (hΦ : IsMultiaffine (m + 1 + κ) Φ)
    (g : (Fin (m + 1) → Bool) → (Fin κ → Bool) → E) (σ c₀ c₁ c₂ : E)
    (hσ : polyEval [c₀, c₁, c₂] 0 + polyEval [c₀, c₁, c₂] 1 = σ) (hviol : claimSum Φ g ≠ σ) :
    (univ.filter fun s : E ↦
        polyEval [c₀, c₁, c₂] s = claimSum (fun r ↦ Φ (s :: r)) (foldRows s g)).card ≤ 2 := by
  have hne : ![c₀, c₁, c₂] ≠ honest Φ g := by
    intro heq
    apply hviol
    rw [← honest_sum Φ g hΦ, ← hσ, polyEval_three, polyEval_three, ← heq]
    simp
  refine le_of_eq_of_le ?_ (card_quadratic_eq_le _ _ hne)
  refine congrArg Finset.card ?_
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, polyEval_three, ← honest_eval Φ g hΦ]
  simp

end
end LeanVM.Protocol.Whir.Sound

end ScopeLvmWhirSumcheck

section ScopeLvmLayoutArith
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/LayoutArith.lean` (formal rev 40f877dc) as `LvmLayoutArith` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.LayoutArith

  The verifier's multilinear helpers are the multilinear algebra of the oracle protocol:
  `multilinear_eval` is the multilinear extension, `eq_eval` against a cube point is the Lagrange
  basis, `selector_point` is the cube point of an index, and a column claim placed on the stack
  means the stack's extension at the placed point.
-/





/-!
# The verifier's arithmetic as multilinear algebra

The verifier program (`LeanVM.Protocol.Verifier`, `crates/verifier/src/multilinear.rs` at leanVM
`40f877dc`) computes with lists of `E`; the oracle
protocol computes with CompPoly's tables `CMlPolynomialEval` and their extension `evalMle`. This
module proves the two agree where the verifier calls them:

* `multilinearEval_eq_evalMle`: `multilinear_eval(mle, point)` is `evalMle` of the table at the
  point, the first coordinate the lowest bit (both fold adjacent entries first);
* `eqEval_boolPoint`: `eq_eval(point, x)` at the cube point of index `x` is the Lagrange basis of
  `point` at `x` (characteristic two: `1 + z = 1 - z`);
* `selectorPoint_eq_boolPoint`: `selector_point(n, len)` is the cube point of `n`;
* `stackClaim_holds_eqEval_iff`: the stack claim `(eq_eval(point, ·), v)` holds of a stack exactly
  when the stack's extension at `point` is `v`.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol.Verifier CompPoly CMlPolynomialEval

section

/-! ## Integers -/

/-- `eOfNat 0` is zero. -/
theorem eOfNat_zero : eOfNat 0 = 0 := by
  unfold eOfNat
  rw [show K.ofBits 0 = 0 by decide +kernel]
  simp

/-- `eOfNat 1` is one. -/
theorem eOfNat_one : eOfNat 1 = 1 := by
  unfold eOfNat
  rw [show K.ofBits 1 = 1 by decide +kernel]
  simp

/-- `eOfNat b` of a bit is the bit as `0`/`1`. -/
theorem eOfNat_bit (n i : ℕ) : eOfNat ((n >>> i) % 2) = if n.testBit i then 1 else 0 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;>
    simp [h, eOfNat_zero, eOfNat_one]

/-- `selector_point(n, len)` is the cube point of `n` on `len` coordinates. -/
theorem selectorPoint_eq_boolPoint (n len : ℕ) : selectorPoint n len = boolPoint len n := by
  simp only [selectorPoint, boolPoint, eOfNat_bit]

/-- The cube point of `n` has `len` coordinates. -/
@[simp] theorem length_boolPoint (len n : ℕ) : (boolPoint len n).length = len := by
  simp [boolPoint]

/-- Coordinate `i` of the cube point of `n` is bit `i` of `n`. -/
theorem getElem_boolPoint (len n i : ℕ) (h : i < (boolPoint len n).length) :
    (boolPoint len n)[i] = if n.testBit i then 1 else 0 := by
  simp [boolPoint]

/-- The cube point of a table index is `boolVec`. -/
theorem boolPoint_eq_toList_boolVec {m : ℕ} (x : Fin (2 ^ m)) :
    boolPoint m x = (boolVec x : Vector E m).toList := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [boolPoint, boolVec]

/-! ## Multilinear evaluation -/

/-- One fold of `multilinear_eval` halves the table. -/
theorem length_foldPairs (r : E) (l : List E) : (foldPairs r l).length = l.length / 2 := by
  induction l using foldPairs.induct with
  | case1 a b rest ih => simp [foldPairs, ih]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - rest; omega))
  | case2 l h =>
    rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [foldPairs]
    · simp [foldPairs]
    · exact absurd rfl (h a b rest)

/-- Entry `i` of one fold of `multilinear_eval`: the pair `(2i, 2i + 1)` interpolated. -/
theorem getElem_foldPairs (r : E) (l : List E) (i : ℕ) (hi : i < (foldPairs r l).length) :
    (foldPairs r l)[i] = l[2 * i]'(by rw [length_foldPairs] at hi; omega) * (1 + r) +
      l[2 * i + 1]'(by rw [length_foldPairs] at hi; omega) * r := by
  induction l using foldPairs.induct generalizing i with
  | case1 a b rest ih =>
    rcases i with _ | i
    · simp [foldPairs]
    · simp only [foldPairs, List.getElem_cons_succ]
      rw [ih i (by simp [foldPairs] at hi; (clear * - hi; omega))]
      simp only [show 2 * (i + 1) = 2 * i + 1 + 1 by (clear * - i r a b rest; omega), List.getElem_cons_succ]
  | case2 l h =>
    exfalso
    rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [foldPairs] at hi
    · simp [foldPairs] at hi
    · exact h a b rest rfl

/-- One fold of `multilinear_eval` is one layer of `evalMle`. -/
theorem foldPairs_toList {n : ℕ} (v : Vector E (2 ^ (n + 1))) (r : E) :
    foldPairs r v.toList = (evalMleLayer v r).toList := by
  apply List.ext_getElem
  · simp [length_foldPairs, pow_succ]
  · intro i h1 h2
    rw [getElem_foldPairs]
    simp only [Vector.getElem_toList]
    have hi : i < 2 ^ n := by simpa using h2
    have := evalMleLayer_get v r ⟨i, hi⟩
    simp only [Vector.get_eq_getElem] at this
    rw [this, CharTwo.sub_eq_add]
    ring

/-- `multilinear_eval` folds the first coordinate, then evaluates the rest. -/
theorem multilinearEval_cons (mle : List E) (r : E) (rs : List E) :
    multilinearEval mle (r :: rs) = multilinearEval (foldPairs r mle) rs := rfl

/-- A vector is its head followed by its tail. -/
theorem Vector.toList_eq_head_cons {α : Type} {n : ℕ} (x : Vector α (n + 1)) :
    x.toList = x.head :: x.tail.toList := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rcases i with _ | i
  · simp [Vector.head]
  · simp [Nat.add_comm]

/-- **`multilinear_eval` is the multilinear extension**: on a table of `2^n` entries and a point
of `n` coordinates, the verifier's fold is CompPoly's `evalMle`. -/
theorem multilinearEval_eq_evalMle {n : ℕ} (v : Vector E (2 ^ n)) (x : Vector E n) :
    multilinearEval v.toList x.toList = evalMle v x := by
  induction n with
  | zero =>
    rw [evalMle_zero]
    have hx : x.toList = [] := by simp
    rw [hx]
    have : v.toList = [v.get ⟨0, by norm_num⟩] := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.length_cons, List.length_nil] at h2
      obtain rfl : i = 0 := by (clear * - h2; omega)
      simp [Vector.get_eq_getElem]
    rw [this]
    rfl
  | succ n ih =>
    rw [Vector.toList_eq_head_cons x, multilinearEval_cons, foldPairs_toList, ih, evalMle_succ]

/-! ## The equality kernel -/

/-- `eq_eval` is a product over the zipped coordinates. -/
theorem eqEval_eq_list_prod (left right : List E) :
    eqEval left right = (List.zipWith (fun x z ↦ 1 + x + z) left right).prod := by
  rw [eqEval, List.prod_eq_foldl]

/-- **`eq_eval` at a cube point is the Lagrange basis**: `eq_eval(z, x)`, `x` the cube point of
index `x`, is the Lagrange basis of `z` at `x`. -/
theorem eqEval_boolPoint {n : ℕ} (z : Vector E n) (x : Fin (2 ^ n)) :
    eqEval z.toList (boolPoint n x) = (lagrangeBasis z)[x] := by
  rw [eqEval_eq_list_prod, Fin.getElem_fin, lagrangeBasis_getElem_nat]
  have hl : List.zipWith (fun x z ↦ 1 + x + z) z.toList (boolPoint n x) =
      List.ofFn fun b : Fin n ↦ if x.val.testBit b then z[b] else 1 - z[b] := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_zipWith, Vector.getElem_toList, getElem_boolPoint, List.getElem_ofFn]
    simp only [Fin.getElem_fin]
    split_ifs
    · linear_combination CharTwo.add_self_eq_zero (1 : E)
    · rw [add_zero, CharTwo.sub_eq_add, add_comm]
  rw [hl, List.prod_ofFn]

/-! ## Equality claims on the stack -/

/-- **An equality claim on the stack**: the stack claim `(eq_eval(z, ·), v)` holds of `q` exactly
when the stack's extension at `z` is `v`. -/
theorem stackClaim_holds_eqEval_iff {μ : ℕ} (z : Vector E μ) (v : E) (q : Column μ) :
    StackClaim.Holds μ (fun x ↦ eqEval z.toList x, v) q ↔
      eval₂Mle q.values (algebraMap K E) z = v := by
  unfold StackClaim.Holds
  rw [eval₂Mle, evalMle_eq_sum]
  refine Eq.congr_left (Finset.sum_congr rfl fun x _ ↦ ?_)
  change eqEval z.toList (boolPoint μ x) * _ = _
  rw [eqEval_boolPoint, mul_comm]
  simp [CMlPolynomialEval.map, Vector.getD, x.isLt]

end
end LeanVM.Protocol.EndToEnd.Front

end ScopeLvmLayoutArith
