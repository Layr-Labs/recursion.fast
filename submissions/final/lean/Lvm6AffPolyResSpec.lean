-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from Verified-zkEVM/ArkLib `ArkLib/Data/Polynomial/ResultantSpecialization.lean` @
-- 31ff7dd (Apache License 2.0, see `LICENSE-ArkLib`). Changed: module system stripped (`module`, `public import`,
-- `@[expose] public section`); imports renamed ArkLib `Data.Polynomial.*` -> `Lvm6AffPoly*`; nothing else.
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Resultants with declared degrees under coefficient specialization

Let `φ : R →+* S` be a ring homomorphism and let `f, g : R[X]` have degrees at most `m` and `n`.
This file relates the value `φ (resultant f g m n)` to common roots, coprimality, and
separability of the mapped polynomials `f.map φ` and `g.map φ`. The declared degrees `m` and `n`
are fixed before `φ` is applied, so `φ` may lower the actual degree of `f` or `g`.

## Main statements

* `map_resultant_eq_zero_of_common_root`: a common root of `f.map φ` and `g.map φ` forces
  `φ (resultant f g m n) = 0`. Both `R` and `S` are arbitrary commutative rings.
* `eval_derivative_map_ne_zero_of_resultant_derivative_padded_ne_zero`: if
  `φ (resultant f f.derivative m (m - 1)) ≠ 0`, every root of `f.map φ` is a simple root.
* `natDegree_map_eq_of_resultant_derivative_padded_ne_zero`: the same hypothesis forces
  `(f.map φ).natDegree = m`. A specialization that lowers the degree of `f` therefore makes the
  padded derivative resultant vanish.
* `isCoprime_map_of_resultant_padded_ne_zero` and
  `separable_map_of_resultant_derivative_padded_ne_zero`: over a field target, a nonzero image of
  the resultant gives coprimality, and a nonzero image of the padded derivative resultant gives
  separability.
* `resultant_comm_sub_one`: `resultant g f (m - 1) m = resultant f g m (m - 1)`.

## Proof outline

Mathlib's `exists_mul_add_mul_eq_C_resultant` gives `p, q : R[X]` with
`f * p + g * q = C (resultant f g m n)`, provided `f.natDegree ≤ m`, `g.natDegree ≤ n` and
`m ≠ 0 ∨ n ≠ 0`. Mapping this identity through `φ` and evaluating at a common root gives the
first statement. Mapping it into a field and multiplying by the inverse of the constant gives
coprimality. The derivative statements take `g = f.derivative` and `n = m - 1`, which is a valid
degree bound because `f.derivative.natDegree ≤ f.natDegree - 1`. The bound need not be attained:
in characteristic `p` the derivative of `Y ^ p - Y` is `-1`. The actual-degree forms
`isCoprime_map_of_resultant_ne_zero` and `separable_map_of_resultant_derivative_ne_zero` in
`ArkLib.Data.Polynomial.FractionFieldResultant` are derived from the declared-degree forms here.
-/

section

namespace Polynomial

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K] {m n : ℕ}

/-- A common root of `f.map φ` and `g.map φ` forces `φ (resultant f g m n) = 0`.

The hypotheses `hf` and `hg` bound the degrees of `f` and `g` before `φ` is applied. They are
the hypotheses of the Bezout identity `f * p + g * q = C (resultant f g m n)`. The map `φ` may
lower either degree, including to `0`, and `m`, `n` stay fixed. The hypothesis `hmn` cannot be
dropped: `resultant f g 0 0 = 1`, since the Sylvester matrix is empty, but `f = g = 0` has every
point as a common root. `R` and `S` need not be domains or nontrivial; in the zero ring the
conclusion holds trivially. -/
theorem map_resultant_eq_zero_of_common_root (φ : R →+* S) (f g : R[X])
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0) (u : S)
    (hfu : (f.map φ).eval u = 0) (hgu : (g.map φ).eval u = 0) :
    φ (resultant f g m n) = 0 := by
  obtain ⟨p, q, -, -, hbezout⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg hmn
  have heval := congrArg (fun r : R[X] ↦ (r.map φ).eval u) hbezout
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, eval_add, eval_mul, eval_C, hfu, hgu,
    zero_mul, add_zero] at heval
  exact heval.symm

end Polynomial
