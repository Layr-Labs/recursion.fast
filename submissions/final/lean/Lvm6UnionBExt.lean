-- Shape B extractor constants and declared claim (`mem6B = 2^35`, `fuel6B t = 2^48 + 8192 * t`,
-- `pzB = 70,336` bytes for `081-43L-23` `26x25x23-TIGHT-b224`).
import Lvm6XBOut

/-!
# Shape-B extractor constants (`Lvm6.XB`)

* `pzB = 78040`, `mem6B = 2^34`, `fuel6B t = 2^48 + 8192 * t`, `declared6B`, `submissionOfB`.
* `DecOkB`, `decBOf`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb
open Lvm Lvm.T Lvm.FS
open Lvm6.X
open scoped NNReal

/-! ## Constants & declared claim at `2^48` -/

/-- The raw `S` proof size of Shape B (`081-43L-23`, `26x25x23-TIGHT-b224`: `M = 22`, `κ_s = 13`,
`43` lanes, `fold = [6, 4, 4]`, `ht = [26, 25, 23]`, `q = [21, 16, 14]`, `tail = 0`, `finalLen = 260`: `|π| = 70,336`). -/
def pzB : ℕ := 70368

/-- Base heap size for the 3-level Shape-B extractor (`2^35` words). -/
def mem6B : ℕ := 34359738368

/-- Declared extractor fuel (`2^48 + 8192 * t`). -/
def fuel6B (t : ℕ) : ℕ := 281474976710656 + 8192 * t

/-- Declared claim with `fuel_base = 2^48` and `fuel_per_word = 8192`. -/
noncomputable def declared6B : Declared where
  ε := (1 : ℝ≥0) / 340282366920938463463374607431768211456
  δ := (0 : ℝ≥0) / 1
  qV := qVlvm
  fuel t := 281474976710656 + 8192 * t

/-- Submission wrapper with `fuel := fuel6B`. -/
def submissionOfB (VS : SProg) (EX : Digest → Proof → Log → Option Wit) (extX : XProg) : Submission :=
  { submissionOf VS EX extX with fuel := fuel6B }

/-- The shape-B branch's obligations (within `2^48 − 2^36 + 8000 * t`). -/
structure DecOkB (decB : XIR) : Prop where
  wf : WF decB
  safe : ∀ c (π : Proof) (L : Log), π.size = pzB → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 →
    Safe (extractorInput c π L).toArray (extractorInput c π L).length decB
  cost : ∀ t, cost decB t ≤ 2 ^ 48 - 2 ^ 36 + 8000 * t
  outs : ∀ t, outs decB t ≤ outCap

/-- The shape-B branch with front `frontB` and descent `descB`. -/
def decBOf (frontB descB : XIR) : XIR := .seq frontB (.seq descB nodeOutIRB)

end Lvm6.XB
