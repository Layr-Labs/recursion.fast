-- New for v4c R2 round 1 (2026-12-17): the inline set decoded at start-up from its packed string (the exporter's
-- `tools/inlpack.py` codec, LEB128 as `LayP`).
import Lvm6LayP
import Lvm6DataInl

/-!
# The deployed inline set (`inl6`), decoded at start-up

* **`inlOfHex s`**: the items `(x, w, k)` of a packed set, or `none` on malformed data (not hex, short, trailing
  bytes, a negative running position). The codec (`tools/inlpack.py`): LEB128 naturals; `n`; then per item, with `x₋ w₋` the previous item's
  (`0` before the first), `zz(x − x₋)` and `2·zz(w − w₋) + k` (`zz d = 2d` for `d ≥ 0`, `−2d − 1` else).
* **`inl6`**: `inlOfHex Lvm6.Data.inlHex`, or `[(0, 0, false), (0, 0, false)]` on malformed data. The plan rejects
  an item repeated at once for every list (`Inl.plan_dup`), so the start-up check fails for every layout and table
  (`V.phiChk_dup`; `inlGuardB` also rejects word `0`): a malformed string fails start-up instead of passing as "no
  inlining".
-/

set_option autoImplicit false

namespace Lvm6.LayData

/-- The zigzag decoding of a natural (`0 ↦ 0`, `1 ↦ −1`, `2 ↦ 1`, …). -/
def unzz (u : ℕ) : ℤ := if u % 2 = 0 then ((u / 2 : ℕ) : ℤ) else -(((u + 1) / 2 : ℕ) : ℤ)

/-- The items of a packed inline set, read from position `0`. -/
def rInl (bs : ByteArray) : R (List (ℕ × ℕ × Bool)) := do
  let n ← rNat bs
  let mut out : Array (ℕ × ℕ × Bool) := Array.mkEmpty n
  let mut px : ℤ := 0
  let mut pw : ℤ := 0
  for _ in [0:n] do
    let dx ← rNat bs
    let u ← rNat bs
    px := px + unzz dx
    pw := pw + unzz (u / 2)
    if px < 0 ∨ pw < 0 then throw "negative"
    out := out.push (px.toNat, pw.toNat, u % 2 == 1)
  let i ← get
  if i != bs.size then throw "trailing"
  return out.toList

/-- **The inline set of a packed string** (`none` on malformed data). -/
def inlOfHex (s : String) : Option (List (ℕ × ℕ × Bool)) :=
  match ofHexStr s with
  | some bs => match (rInl bs).run' 0 with
    | .ok l => some l
    | .error _ => none
  | none => none

/-- **A decoded inline set**: `inlOfHex s`, or on malformed data `[(0, 0, false), (0, 0, false)]`, which the plan
rejects for every list (`Inl.plan_dup`). -/
def inlOfHexD (s : String) : List (ℕ × ℕ × Bool) := (inlOfHex s).getD [(0, 0, false), (0, 0, false)]

/-- Malformed data decodes to the repeated item. -/
theorem inlOfHexD_none {s : String} (h : inlOfHex s = none) : inlOfHexD s = [(0, 0, false), (0, 0, false)] := by
  unfold inlOfHexD
  rw [h]
  rfl

/-- **The deployed inline set**: `Lvm6.Data.inlHex` decoded (`inlOfHexD`). -/
def inl6 : List (ℕ × ℕ × Bool) := inlOfHexD Lvm6.Data.inlHex

end Lvm6.LayData
