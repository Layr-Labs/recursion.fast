/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the children of a
  shape-B stack at T24, in G3-R's reader.

  * `childB24 q k`: PR #78's `XB.childB` with G3-R's T24 plan (`Lvm6.Cert.lens24`, `leafLs24 = [144, 256]`).
  * **`childB24_view`**: `childB24 q (streamSlotB t) = signedChild24 (viewB24 t q)`: child `t` of a shape-B stack
    is G3-R's T24 signed child (`G3R24Read.signedChild24`, snapshot sha256 of the module file in `G3R_SNAPSHOT.txt`)
    of copy `t`'s T24 view (PR #78's `childB_view` at T24; `T24BView.childB_view24` with `lens24_fits`).
  * `witOfB24`: PR #78's shape-B witness `witOfB` with the T24 children (child A at slot 15, child B at slot 24).

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24BView
import G3R24Read

set_option autoImplicit false

namespace Lvm6.NodeB.R11F

open RecursionFast LeanVM.Parameters

/-- **The T24 child in B stream slot `k`** (`XB.childB` with the T24 plan). -/
def childB24 (q : Stack) (k : ℕ) : Signed :=
  Lvm6.X.leftOf6 Lvm6.Cert.lens24 Lvm6.Cert.leafLs24 (Lvm6.X.stW q) (k * Lvm6.X.stride6)
    (k * Lvm6.X.stride6 + 2 ^ 17)

/-- **Child `t` of a shape-B stack is G3-R's T24 signed child of copy `t`'s view.** -/
theorem childB24_view (t : ℕ) (q : Stack) :
    childB24 q (SPB.streamSlotB t) = Lvm6.Cert.signedChild24 (viewB24 t q) := by
  have hl : 6 + Lvm.X.lanesOf Lvm6.Cert.lens24 ≤ 2 ^ 18 := by
    unfold Lvm.X.lanesOf
    exact Lvm6.Cert.lens24_fits
  rw [Lvm6.Cert.signedChild24_eq, childB24, childB_view24 _ _ hl]
  rfl

/-- **The shape-B witness of a stack at T24** (`XB.witOfB` with the T24 children). -/
def witOfB24 (x : Hdr) (q : Stack) : Wit :=
  .node x.c' (leafStmt x.h x.n.toNat) (childB24 q 15) (childB24 q 24)

theorem childB24_15 (q : Stack) : childB24 q 15 = Lvm6.Cert.signedChild24 (viewB24 0 q) :=
  childB24_view 0 q

theorem childB24_24 (q : Stack) : childB24 q 24 = Lvm6.Cert.signedChild24 (viewB24 1 q) :=
  childB24_view 1 q

end Lvm6.NodeB.R11F
