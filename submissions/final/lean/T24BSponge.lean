/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the relocated sponge
  link of each copy's view.

  Twin of PR #78's `Lvm6NodeBView` (`spOf_view_in`, `yOf_view`, `mOf_view`, `xOf_view`, `view_sp_eq0`,
  `view_sp_eq1`, `sGood6_view`) for R11's frozen `viewB24` (`T24B.lean`), with the node-side sponge relation taken
  from G3-R's `Lvm6.SP.SGood24` (`G3R24SpongeInputs`, snapshot sha256 `312ed53a…baa5`: `spOf24`, `yOf24`, `mOf24`,
  `xOf24`, the continuation rows `contRowsP placement24`).

  * `SGoodB24`: shape B's sponge relation with the T24 link rows `T24B.contRowsB24 = rowsH 13 (contRowsOf 4159)`
    (PR #78's `SGoodB` with `contRowsB24` for `contRowsB`; the region-validity and output relations are #78's).
  * **`sGood24_view`**: `SGoodB24 q → t < 2 → SGood24 (viewB24 t q)`: each copy's T24 view satisfies the T24 node's
    sponge relation (PR #78's `sGood6_view`).

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24BView
import G3R24SpongeInputs

set_option autoImplicit false

namespace Lvm6.NodeB.R11F

open LeanVM.Parameters
open LeanVM.Protocol.KeccakGkr (RegionValid inState)
open Lvm6.SP Lvm6.SPB Lvm6.KsH
open Lvm6.Node.T24 (placement24)

/-- **Shape B's sponge relation at T24**: PR #78's `SGoodB` with the T24 child's link rows `contRowsB24`. -/
def SGoodB24 (q : Stack) : Prop :=
  KB.RegionValidB 14 (spOfB q) ∧ Lvm.KG.OutRel 14 25 (spOfB q) (yOfB q) ∧
    Lvm.KG.SpongeLink 14 Lvm6.V.T24B.contRowsB24 (spOfB q) (fun i l ↦ yOfB q l i) (msgH 13 10 (mOfB q) (xOfB q))

theorem spOf24_view_in (t : ℕ) (q : Stack) {w : ℕ} (hw : w < 25 * 2 ^ 13) :
    spOf24 (viewB24 t q) w = ksHalf 13 t (spOfB q) w := by
  unfold spOf24 viewB24 Lvm6.V.T24B.vB24 ksHalf spOfB
  have e : w + 6 * 2 ^ 19 - 6 * 2 ^ 19 = w := by omega
  have hs : w / 2 ^ 13 < 25 := by omega
  rw [if_neg (by omega), if_pos (by omega)]
  dsimp only
  rw [e, if_pos hs, show (2 : ℕ) ^ (13 + 1) = 2 ^ 14 from rfl]
  rfl

theorem yOf24_view (t : ℕ) (q : Stack) (l : ℕ) (hl : l < 25) {x : ℕ} (hx : x < 2 ^ 13) :
    yOf24 (viewB24 t q) l x = yOfB q l (x + 2 ^ 13 * t) := by
  unfold yOf24 viewB24 Lvm6.V.T24B.vB24 yOfB
  have e : x + 2 ^ 13 * (15 * 32 + l) - 15 * 2 ^ 18 = x + 2 ^ 13 * l := by omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (by norm_num),
    Nat.div_eq_of_lt hx, zero_add]
  rfl

theorem mOf24_view (t : ℕ) (q : Stack) {x l : ℕ} (hx : x < 7168) (hl : l < 17) :
    mOf24 (viewB24 t q) x l = mOfB q t x l := by
  unfold mOf24 viewB24 Lvm6.V.T24B.vB24 mOfB
  have e : 17 * x + l + 14 * 2 ^ 18 - 14 * 2 ^ 18 + 2 ^ 18 * streamSlotB t =
      17 * x + l + 2 ^ 18 * streamSlotB t := by omega
  rw [if_pos (by omega)]
  rw [e]
  rfl

theorem xOf24_view (t : ℕ) (q : Stack) {i l : ℕ} (hi : i < 2 ^ 10) (hl : l < 17) :
    xOf24 (viewB24 t q) i l = xOfB q (i + 2 ^ 10 * t) l := by
  unfold xOf24 viewB24 Lvm6.V.T24B.vB24 xOfB
  have e : i + 2 ^ 10 * (17 * 2 ^ 8 + l) - 17 * 2 ^ 18 = i + 2 ^ 10 * l := by omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ (by norm_num),
    Nat.div_eq_of_lt hi, zero_add]
  rfl

theorem view24_sp_eq0 (t : ℕ) (q : Stack) (x : ℕ) (hx : x < 2 ^ 13) :
    inState 13 (spOf24 (viewB24 t q)) 0 x = inState 13 (ksHalf 13 t (spOfB q)) 0 x :=
  inState_congr 0 x fun l hl ↦ spOf24_view_in t q (w := x + 2 ^ 13 * (25 * 0 + l)) (by omega)

theorem view24_sp_eq1 (t : ℕ) (q : Stack) (x : ℕ) (hx : x < 2 ^ 13) :
    inState 13 (spOf24 (viewB24 t q)) 1 x = inState 14 (spOfB q) 4 (x + 2 ^ 13 * t) := by
  unfold inState
  refine congrArg Vector.ofFn (funext fun l ↦ ?_)
  have hl : l.1 < 25 := l.2
  unfold spOf24 viewB24 Lvm6.V.T24B.vB24 spOfB
  have e : x + 2 ^ 13 * (25 * 1 + l.1) + 6 * 2 ^ 19 - 6 * 2 ^ 19 = x + 2 ^ 13 * (25 + l.1) := by omega
  rw [if_neg (by omega), if_pos (by omega)]
  dsimp only
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2 ^ 13), Nat.div_eq_of_lt hx, zero_add,
    if_neg (by omega), show 75 + (25 + l.1) = 25 * 4 + l.1 by omega]
  rfl

/-- **The T24 sponge relation of each copy's view** (PR #78's `sGood6_view`). -/
theorem sGood24_view {q : Stack} (H : SGoodB24 q) {t : ℕ} (ht : t < 2) : SGood24 (viewB24 t q) := by
  obtain ⟨hrv, hout, hlink⟩ := H
  have hout' := outRel_half 13 25 (spOfB q) (yOfB q) hout t ht
  have hlink' := spongeLink_half 13 10 (by norm_num) (contRowsP placement24) contRows24_bounds (spOfB q)
    (fun i l ↦ yOfB q l i) (mOfB q) (xOfB q) hlink t ht
  refine ⟨fun x hx ↦ ?_, fun l hl x hx ↦ ?_, fun i hi l hl ↦ ?_⟩
  · rw [view24_sp_eq1 t q x hx, view24_sp_eq0 t q x hx, inState_halfM 13 t (spOfB q) 0 hx]
    exact KB.RegionValidB_half hrv (by rw [pow_succ]; interval_cases t <;> omega)
  · rw [yOf24_view t q l hl hx, view24_sp_eq0 t q x hx]
    exact hout' l hl x hx
  · have e := hlink' i hi l hl
    have hks : spOf24 (viewB24 t q) (i + 2 ^ 13 * l) = ksHalf 13 t (spOfB q) (i + 2 ^ 13 * l) :=
      spOf24_view_in t q (by omega)
    rw [hks, e]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hm : i ∈ contRowsP placement24
      · have h1 := (contRows24_bounds i hm).1
        rw [if_pos hm, if_pos hm, yHalf]
        show yOfB q l (i - 1 + 2 ^ 13 * t) = yOf24 (viewB24 t q) l (i - 1)
        rw [yOf24_view t q l hl (by omega)]
      · rw [if_neg hm, if_neg hm]
    · split_ifs with h17
      · unfold Lvm.KG.ksMsg
        rw [ksSplit_eq]
        split_ifs with hi'
        · rw [mOf24_view t q hi' h17]
        · rw [xHalf, xOf24_view t q (by omega) h17]
      · rfl

end Lvm6.NodeB.R11F
