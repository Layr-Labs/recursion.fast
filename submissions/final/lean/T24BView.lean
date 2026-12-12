/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the view layer.

  Twins of PR #78's `Lvm6NodeBReloc` / `Lvm6PhBClaims` / `Lvm6NodeBCopy` view facts for R11's frozen
  `NodeB.viewB24` / `T24B.vB24` (`T24B.lean`). The T24 node placement puts `STREAM`/`C_rec` at slot 14, `SP` at
  12–13, `com` at 8–11, `Y` at 15, the counts at 16 and `X` at 17; every Shape-B target is PR #78's.

  * `viewB24_of_vB24`, `vB24_com`, `vB24_rec`: the cell-reading law and the com / `C_rec` windows.
  * **`vB24_lt`**: every word a copy's view reads is on the `2^23` B stack.
  * **`view_sOfB24`**: `viewB24 t (sOfB (toPairB q)) = viewB24 t q` (PR #78's `view_sOfB`).
  * **`childB_view24`**: the child reader at B stream slot `streamSlotB t` is the child reader at slot 14 of copy
    `t`'s view, for any plan whose stream window fits (`6 + Lvm.X.lanesOf lens ≤ 2^18`). With G3-R's `signedChild24_eq`
    (`recOff24 = 14·2^18`, `QD.sB = 2^17`) and `lens24_fits`, this is PR #78's `childB_view` at T24.

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24B

set_option autoImplicit false

namespace Lvm6.NodeB.R11F

open RecursionFast Lvm LeanVM.Protocol LeanVM.Parameters Lvm6.Ty Lvm6.PhBTab
open Lvm6.V.T24B (vB24)

/-- The cell-reading law of the T24 view at a mapped word. -/
theorem viewB24_of_vB24 {t : ℕ} (q : Stack) {w i : ℕ} (h : vB24 t w = some i) : viewB24 t q w = q i := by
  unfold viewB24
  rw [h]
  rfl

theorem vB24_com (t : ℕ) {w : ℕ} (h1 : 2 * 2 ^ 20 ≤ w) (h2 : w < 3 * 2 ^ 20) :
    vB24 t w = some (w - 2 * 2 ^ 20 + (4 + t) * 2 ^ 20) := by
  unfold vB24
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]

theorem vB24_rec (t : ℕ) {n : ℕ} (hn : n < 2 ^ 18) :
    vB24 t (14 * 2 ^ 18 + n) = some (n + 2 ^ 18 * SPB.streamSlotB t) := by
  unfold vB24
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

/-- **The T24 index map stays in the B stack** (PR #78's `vB_lt`). -/
theorem vB24_lt {t w i : ℕ} (ht : t < 2) (h : vB24 t w = some i) : i < 2 ^ 23 := by
  unfold vB24 SPB.streamSlotB at h
  dsimp only at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> omega

/-- **The T24 view of the candidate's stack** (PR #78's `view_sOfB`). -/
theorem view_sOfB24 {t : ℕ} (ht : t < 2) (q : Stack) : viewB24 t (PhB.sOfB (toPairB q)) = viewB24 t q := by
  funext w
  refine elim_congr fun i hv ↦ ?_
  show (colOf 23 q).values.getD i 0 = q i
  exact colOf_getD q (vB24_lt ht hv)

/-- **A child of a shape-B stack read with plan `lens` is the slot-14 child of copy `t`'s T24 view**
(PR #78's `childB_view`, generic in the plan). -/
theorem childB_view24 (lens leafLs : List ℕ) (hl : 6 + Lvm.X.lanesOf lens ≤ 2 ^ 18) {t : ℕ} (q : Stack) :
    Lvm6.X.leftOf6 lens leafLs (Lvm6.X.stW q) (SPB.streamSlotB t * Lvm6.X.stride6)
        (SPB.streamSlotB t * Lvm6.X.stride6 + 2 ^ 17) =
      Lvm6.X.leftOf6 lens leafLs (Lvm6.X.stW (viewB24 t q)) (14 * Lvm6.X.stride6)
        (14 * Lvm6.X.stride6 + 2 ^ 17) := by
  have hw : ∀ u < 2 ^ 18, Lvm6.X.stW q (SPB.streamSlotB t * Lvm6.X.stride6 + u) =
      Lvm6.X.stW (viewB24 t q) (14 * Lvm6.X.stride6 + u) := by
    intro u hu
    have e1 : 14 * Lvm6.X.stride6 + u = 14 * 2 ^ 18 + u := by simp only [Lvm6.X.stride6]; norm_num
    have e2 : SPB.streamSlotB t * Lvm6.X.stride6 + u = u + 2 ^ 18 * SPB.streamSlotB t := by
      simp only [Lvm6.X.stride6]; ring
    simp only [Lvm6.X.stW]
    rw [e1, e2, viewB24_of_vB24 q (vB24_rec t hu)]
  refine Lvm6.X.leftOf6_congr (fun u hu ↦ hw u (by omega)) (fun j hj ↦ ?_)
  rw [Nat.add_assoc, Nat.add_assoc]
  exact hw _ (by omega)

end Lvm6.NodeB.R11F
