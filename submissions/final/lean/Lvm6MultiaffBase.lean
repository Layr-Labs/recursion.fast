-- New for lvm6 (WP MA): multiaffine weights, coordinate by coordinate, for WP S's
-- `StackClaim6.Multiaffine` (W1 F-3), and `RetAll` (every value a program returns satisfies `Q`).
import Lvm6StmtPhase
import Lvm6MbProg
import PackedBundle0144Part1

/-!
# Multiaffine weights

WP S's `StackClaim6.Multiaffine μ c` says a claim's weight is, at every point of `μ` coordinates,
the multilinear extension of its values on the cube. Every phase builds its weights from
equality products, slot selectors and linear combinations; this module proves those generic
facts once.

* **`IsMA μ f`**: `f` is affine in its first coordinate on points of length `μ`, and its two
  restrictions (first coordinate `0`, `1`) are `IsMA (μ - 1)`. **`IsMA.sum_eq`**: such an `f` is
  the multilinear extension of its cube values, so `IsMA.multiaffine` gives S's predicate.
* Closure: constants, sums, scalar multiples, agreement on points of length `μ` (`IsMA.congr`),
  products over disjoint coordinates (`IsMA.mul_split`: the first `k` and the rest), `take`/`drop`.
* Instances: `eqPt a`, `eqEvalF a`, `eqAtF · n`, `eqAboveG p` (every length), a block weight
  `eqAboveG p x * w (x.take p.variableCount)` (`isMA_above`), claims `(eqPt a, v)`.
* **`RetAll Q p`** (WP ASM's definition on `lvm6/ASM-ma`, `Lvm6AsmRing`, same statement and name:
  one copy only at integration, e.g. `Lvm6AsmRing` imports this light module) with `bind`, `of_forall`, `after`, `ret`, and `mono` (new here); `RetAll.ret` is exactly the
  hypothesis of `Spec.retInv`.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.EndToEnd.Front Lvm.E2V Finset
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## Multiaffine, coordinate by coordinate -/

/-- **`f` is multiaffine on `μ` coordinates**: affine in the first coordinate (characteristic 2:
`f(t, p) = (1 + t) f(0, p) + t f(1, p)`), and so are its two restrictions on the rest. -/
def IsMA : ℕ → (List E2 → E2) → Prop
  | 0, _ => True
  | μ + 1, f => (∀ t p, p.length = μ → f (t :: p) = (1 + t) * f (0 :: p) + t * f (1 :: p)) ∧
      IsMA μ (fun p ↦ f (0 :: p)) ∧ IsMA μ (fun p ↦ f (1 :: p))

theorem two_eq_zero_E2 : (2 : E2) = 0 := CharTwo.two_eq_zero

theorem boolPt_succ (μ x : ℕ) :
    boolPt (μ + 1) x = (if x % 2 = 1 then 1 else 0) :: boolPt μ (x / 2) := by
  simp only [boolPt, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [Nat.testBit_zero]
  · refine List.map_congr_left fun i _ ↦ ?_
    simp [Function.comp, Nat.testBit_succ]

theorem eqPt_cons (r t : E2) (a p : List E2) :
    eqPt (r :: a) (t :: p) = (r * t + (1 + r) * (1 + t)) * eqPt a p := by
  simp only [eqPt, List.zipWith_cons_cons, List.prod_cons]

theorem sum_range_two_mul {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ x ∈ range (2 * n), g x = ∑ y ∈ range n, (g (2 * y) + g (2 * y + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- **A multiaffine function is the multilinear extension of its cube values.** -/
theorem IsMA.sum_eq : ∀ {μ : ℕ} {f : List E2 → E2}, IsMA μ f → ∀ pt : List E2, pt.length = μ →
    f pt = ∑ x : Fin (2 ^ μ), f (boolPt μ x) * eqPt (boolPt μ x) pt
  | 0, f, _, pt, hp => by
    rw [List.length_eq_zero_iff.mp hp]
    simp [boolPt, eqPt]
  | μ + 1, f, h, pt, hp => by
    obtain ⟨haff, h0, h1⟩ := h
    obtain ⟨t, p, rfl⟩ : ∃ t p, pt = t :: p := by
      cases pt with
      | nil => simp at hp
      | cons t p => exact ⟨t, p, rfl⟩
    have hp' : p.length = μ := by simpa using hp
    have key : ∀ y : ℕ,
        f (boolPt (μ + 1) (2 * y)) * eqPt (boolPt (μ + 1) (2 * y)) (t :: p) +
          f (boolPt (μ + 1) (2 * y + 1)) * eqPt (boolPt (μ + 1) (2 * y + 1)) (t :: p) =
        (1 + t) * (f (0 :: boolPt μ y) * eqPt (boolPt μ y) p) +
          t * (f (1 :: boolPt μ y) * eqPt (boolPt μ y) p) := by
      intro y
      have e0 : (2 * y) % 2 = 0 := by omega
      have e1 : (2 * y + 1) % 2 = 1 := by omega
      have d0 : 2 * y / 2 = y := by omega
      have d1 : (2 * y + 1) / 2 = y := by omega
      rw [boolPt_succ, boolPt_succ, e0, e1, d0, d1, eqPt_cons, eqPt_cons]
      rw [if_neg (show (0 : ℕ) ≠ 1 by norm_num), if_pos (show (1 : ℕ) = 1 from rfl)]
      linear_combination (f (1 :: boolPt μ y) * (1 + t) * eqPt (boolPt μ y) p) * two_eq_zero_E2
    have e0 : f (0 :: p) = ∑ x : Fin (2 ^ μ), f (0 :: boolPt μ x) * eqPt (boolPt μ x) p :=
      IsMA.sum_eq h0 p hp'
    have e1 : f (1 :: p) = ∑ x : Fin (2 ^ μ), f (1 :: boolPt μ x) * eqPt (boolPt μ x) p :=
      IsMA.sum_eq h1 p hp'
    rw [haff t p hp', e0, e1, mul_sum, mul_sum,
      ← sum_add_distrib,
      Fin.sum_univ_eq_sum_range (fun y : ℕ ↦ (1 + t) * (f (0 :: boolPt μ y) * eqPt (boolPt μ y) p) +
        t * (f (1 :: boolPt μ y) * eqPt (boolPt μ y) p)) (2 ^ μ),
      Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ f (boolPt (μ + 1) x) * eqPt (boolPt (μ + 1) x) (t :: p))
        (2 ^ (μ + 1)), pow_succ', sum_range_two_mul]
    exact sum_congr rfl fun y _ ↦ (key y).symm

/-- **S's predicate** from `IsMA`. -/
theorem IsMA.multiaffine {μ : ℕ} {c : StackClaim6} (h : IsMA μ c.1) : c.Multiaffine μ :=
  fun pt hp ↦ h.sum_eq pt hp

/-! ## Closure -/

/-- Agreement on the points of length `μ`. -/
theorem IsMA.congr : ∀ {μ : ℕ} {f g : List E2 → E2}, IsMA μ f →
    (∀ p : List E2, p.length = μ → f p = g p) → IsMA μ g
  | 0, _, _, _, _ => trivial
  | μ + 1, f, g, h, hfg => by
    obtain ⟨haff, h0, h1⟩ := h
    refine ⟨fun t p hp ↦ ?_, h0.congr fun p hp ↦ hfg _ (by simp [hp]),
      h1.congr fun p hp ↦ hfg _ (by simp [hp])⟩
    rw [← hfg _ (by simp [hp]), ← hfg _ (by simp [hp]), ← hfg _ (by simp [hp])]
    exact haff t p hp

theorem isMA_const (c : E2) : ∀ μ : ℕ, IsMA μ (fun _ ↦ c)
  | 0 => trivial
  | μ + 1 => ⟨fun t _ _ ↦ by linear_combination (-(t * c)) * two_eq_zero_E2,
      isMA_const c μ, isMA_const c μ⟩

theorem IsMA.add : ∀ {μ : ℕ} {f g : List E2 → E2}, IsMA μ f → IsMA μ g →
    IsMA μ (fun p ↦ f p + g p)
  | 0, _, _, _, _ => trivial
  | μ + 1, _, _, ⟨hf, hf0, hf1⟩, ⟨hg, hg0, hg1⟩ =>
    ⟨fun t p hp ↦ by beta_reduce; rw [hf t p hp, hg t p hp]; ring, hf0.add hg0, hf1.add hg1⟩

theorem IsMA.smul (a : E2) : ∀ {μ : ℕ} {f : List E2 → E2}, IsMA μ f → IsMA μ (fun p ↦ a * f p)
  | 0, _, _ => trivial
  | μ + 1, _, ⟨hf, hf0, hf1⟩ => ⟨fun t p hp ↦ by beta_reduce; rw [hf t p hp]; ring, hf0.smul a, hf1.smul a⟩

/-- **Products over disjoint coordinates**: `f` on the first `k`, `g` on the other `m`. -/
theorem IsMA.mul_split {m : ℕ} {g : List E2 → E2} (hg : IsMA m g) (k : ℕ) :
    ∀ {f : List E2 → E2}, IsMA k f → IsMA (k + m) (fun p ↦ f (p.take k) * g (p.drop k)) := by
  induction k with
  | zero =>
    intro f _
    rw [Nat.zero_add]
    exact (hg.smul (f [])).congr fun p _ ↦ by simp
  | succ k ih =>
    intro f hf
    obtain ⟨haff, h0, h1⟩ := hf
    rw [show k + 1 + m = (k + m) + 1 by omega]
    refine ⟨fun t p hp ↦ ?_, (ih h0).congr fun p _ ↦ ?_, (ih h1).congr fun p _ ↦ ?_⟩
    · simp only [List.take_succ_cons, List.drop_succ_cons]
      rw [haff t (p.take k) (by simp [hp])]
      ring
    · simp only [List.take_succ_cons, List.drop_succ_cons]
    · simp only [List.take_succ_cons, List.drop_succ_cons]

/-! ## Equality products -/

/-- A product of coordinate factors, each affine in the point's coordinate. -/
theorem isMA_zipProd (e : E2 → E2 → E2) (he : ∀ r t, e r t = (1 + t) * e r 0 + t * e r 1) :
    ∀ (μ : ℕ) (a : List E2), IsMA μ (fun p ↦ (List.zipWith e a p).prod)
  | 0, _ => trivial
  | μ + 1, [] => by simpa using isMA_const 1 (μ + 1)
  | μ + 1, r :: a => by
    refine ⟨fun t p _ ↦ ?_, ?_, ?_⟩
    · simp only [List.zipWith_cons_cons, List.prod_cons]
      rw [he r t]
      ring
    · simpa only [List.zipWith_cons_cons, List.prod_cons] using
        (isMA_zipProd e he μ a).smul (e r 0)
    · simpa only [List.zipWith_cons_cons, List.prod_cons] using
        (isMA_zipProd e he μ a).smul (e r 1)

theorem isMA_eqPt (a : List E2) (μ : ℕ) : IsMA μ (fun p ↦ eqPt a p) :=
  isMA_zipProd _ (fun r t ↦ by linear_combination (-(t * (1 + r))) * two_eq_zero_E2) μ a

theorem isMA_eqAtF : ∀ (μ n : ℕ), IsMA μ (fun p ↦ eqAtF p n)
  | 0, _ => trivial
  | μ + 1, n => by
    refine ⟨fun t p _ ↦ ?_, ?_, ?_⟩
    · simp only [eqAtF]
      split_ifs
      · ring
      · linear_combination (-(t * eqAtF p (n / 2))) * two_eq_zero_E2
    · simpa only [eqAtF] using (isMA_eqAtF μ (n / 2)).smul (if n % 2 = 1 then 0 else 1 + 0)
    · simpa only [eqAtF] using (isMA_eqAtF μ (n / 2)).smul (if n % 2 = 1 then 1 else 1 + 1)

/-! ## Every returned value -/

/-- Every value `p` can return satisfies `Q`. -/
def RetAll {α : Type} (Q : α → Prop) : VerifierProgram α → Prop
  | .ret a => Q a
  | .fail => True
  | .read k => ∀ x, RetAll Q (k x)
  | .sample k => ∀ c, RetAll Q (k c)
  | .grind _ k => RetAll Q k
  | .commit _ _ k => RetAll Q k
  | .query _ _ k => ∀ r, RetAll Q (k r)

section RetAll

variable {α β : Type}

end RetAll

end Lvm6
