import Init

set_option autoImplicit false

namespace G3P

/-- v6's layer lanes at `κ−1` have the tape point width. -/
theorem tapeWidth (κ : Nat) : κ - 1 - 3 = κ - 4 := by omega

/-- The tree's input end uses the same top-bit position as the segment-free tape point. -/
theorem tapeEndWidth (P : Nat) : (P + 5) - 4 = P + 1 := by omega

/-- The indexed default is observed exactly when the tape has no segment coordinate. -/
theorem tapeSegmentDefault {α : Type} {xs : List α} {n : Nat} (h : xs.length = n) (d : α) :
    xs.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-- The ledger's admission predicate expands to these inequalities on the changed tree rows. -/
theorem treeGroupArithmetic :
    8 * 17 ≤ (7 : Nat) * 2 ^ 5 ∧ 8 * 1 ≤ (7 : Nat) * 2 ^ 1 ∧
    8 * 5 ≤ (7 : Nat) * 2 ^ 3 ∧ 8 * 46 ≤ (7 : Nat) * 2 ^ 6 ∧
    8 * 3 ≤ (7 : Nat) * 2 ^ 2 ∧ 8 * 2 ≤ (7 : Nat) * 2 ^ 2 := by decide

/-- The numerator comparison after multiplying the v6 error ledger by `2^139`. -/
theorem ledgerNumerators : 7 * (2 : Nat) ^ 8 + 2 ^ 7 + 1 = 1921 ∧ 1921 ≤ 2 ^ 11 := by
  decide

/-- The PR #78 compact branch's projected-Merkle budget, in units of `2^-256`. -/
theorem compactLedgerNumerators :
    7 * (2 : Nat) ^ 125 + (2 ^ 96 + 2 ^ 116) + (3 * 2 ^ 96 + 1) * 2 ^ 27 ≤ 2 ^ 128 := by
  decide

end G3P
