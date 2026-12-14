-- Clean `M = 22` per-copy view of a shape-B stack as a P17-shaped stack (`viewB t q`) and `sGood6_view`.
-- Zero `comRuns`, zero `comDead`, zero mini-bus counts, zero segment remapping (`D = 3, S = 8` on both!).
import Lvm6PhBSp
import Lvm6VGuard6

/-!
# The view of copy `t` (`viewB`, `M = 22`)

`viewB t q` maps the five disjoint blocks of copy `t` from `placeB` to `place17`'s exact `M = 22` offsets:
* `SP` `[2^21, 2^21 + 200·2^12)`: word `x + 2^12·s` ← `q (x + 2^12·t + 2^13·s)` (half `t` of `SP`)
* `X` `[2^21 + 200·2^12, 2^21 + 200·2^12 + 17·2^10)`: word `i + 2^10·l` ← `q (i + 2^10·t + 2^11·(928 + l))`
* `STREAM` `[45·2^16, 46·2^16)`: word `n` ← `q (stB t n)` where `stB t n = n + 2^16·streamSlotB t`
* `Y` `[2^21 + 224·2^12, 2^21 + 224·2^12 + 25·2^12)`: word `x + 2^12·l` ← `q (x + 2^12·t + 2^13·(200 + l))`
* `com` `[3·2^20, 3·2^20 + 13·2^16)`: word `u` ← `q (comB t u)` where `comB t u = 2^21 + 2^16·(2·(u/2^16) + t) + u%2^16`
* zero elsewhere (including `com` half-slots `13..15`, which `layQ6` never references).
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm6.SP Lvm6.SPB Lvm6.KsH

/-- Copy `t`'s stream half-slot word (`streamSlotB t` = 30 or 31, full `2^16` window including `σ` at `31·2^11`). -/
def stB (t n : ℕ) : ℕ := n + 2 ^ 16 * streamSlotB t

/-- Copy `t`'s interleaved `com` word (`2^21 + 2^16·(2·(u/2^16) + t) + u%2^16`, half-slots `32..57`). -/
def comB (t u : ℕ) : ℕ := 2 ^ 21 + 2 ^ 16 * (2 * (u / 2 ^ 16) + t) + u % 2 ^ 16

/-- **Copy `t`'s P17-shaped view** of a shape-B stack `q`. -/
def viewB (t : ℕ) (q : Stack) (w : ℕ) : K :=
  if 2 ^ 21 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 then
    let u := w - 2 ^ 21
    q (u % 2 ^ 12 + 2 ^ 12 * t + 2 ^ 13 * (u / 2 ^ 12))
  else if 2 ^ 21 + 200 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 + 17 * 2 ^ 10 then
    let u := w - (2 ^ 21 + 200 * 2 ^ 12)
    q (u % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (928 + u / 2 ^ 10))
  else if 45 * 2 ^ 16 ≤ w ∧ w < 46 * 2 ^ 16 then
    q (stB t (w - 45 * 2 ^ 16))
  else if 2 ^ 21 + 224 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 224 * 2 ^ 12 + 25 * 2 ^ 12 then
    let u := w - (2 ^ 21 + 224 * 2 ^ 12)
    q (u % 2 ^ 12 + 2 ^ 12 * t + 2 ^ 13 * (200 + u / 2 ^ 12))
  else if 3 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 + 13 * 2 ^ 16 then
    q (comB t (w - 3 * 2 ^ 20))
  else 0

/-! ## Sponge placements of the view -/

theorem spOf_view (t : ℕ) (q : Stack) {u : ℕ} (hu : u < 200 * 2 ^ 12) :
    spOf (viewB t q) u = ksHalf 12 t (spOfB q) u := by
  unfold spOf viewB ksHalf spOfB
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]

theorem spOf_view_in (t : ℕ) (q : Stack) {x l : ℕ} (hx : x < 2 ^ 12) (hl : l < 25) :
    spOf (viewB t q) (x + 2 ^ 12 * l) = ksHalf 12 t (spOfB q) (x + 2 ^ 12 * l) :=
  spOf_view t q (by omega)

theorem yOf_view (t : ℕ) (q : Stack) {l x : ℕ} (hl : l < 25) (hx : x < 2 ^ 12) :
    yOf (viewB t q) l x = yOfB q l (x + 2 ^ 12 * t) := by
  unfold yOf viewB yOfB
  have h1 : x + 2 ^ 12 * (736 + l) = (2 ^ 21 + 224 * 2 ^ 12) + (x + 2 ^ 12 * l) := by ring
  rw [h1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩,
    Nat.add_sub_cancel_left]
  have hp : 0 < 2 ^ 12 := Nat.two_pow_pos 12
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]

theorem mOf_view (t : ℕ) (q : Stack) {x l : ℕ} (hx : x < 3072) (hl : l < 17) :
    mOf (viewB t q) x l = mOfB q t x l := by
  unfold mOf viewB mOfB stB
  have hlt : 17 * x + l < 2 ^ 16 := by omega
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  exact congrArg q (by omega)

theorem xOf_view (t : ℕ) (q : Stack) {i l : ℕ} (hi : i < 2 ^ 10) (hl : l < 17) :
    xOf (viewB t q) i l = xHalf 10 t (xOfB q) i l := by
  unfold xOf viewB xHalf xOfB
  have h1 : i + 2 ^ 10 * (2848 + l) = (2 ^ 21 + 200 * 2 ^ 12) + (i + 2 ^ 10 * l) := by ring
  rw [h1, if_neg (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  have hp : 0 < 2 ^ 10 := Nat.two_pow_pos 10
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi, zero_add]

theorem inState_congr {h : ℕ} {f g : ℕ → K} {m x : ℕ}
    (he : ∀ l < 25, f (x + 2 ^ h * (25 * m + l)) = g (x + 2 ^ h * (25 * m + l))) :
    inState h f m x = inState h g m x := by
  unfold inState
  congr 1
  funext l
  rw [he l.1 l.2]

theorem inState_half_seg (hh t m : ℕ) (col : ℕ → K) {x : ℕ} (hx : x < 2 ^ hh) :
    inState hh (ksHalf hh t col) m x = inState (hh + 1) col m (x + 2 ^ hh * t) := by
  unfold inState
  congr 1
  funext l
  unfold ksHalf
  have hp : 0 < 2 ^ hh := Nat.two_pow_pos hh
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hx, zero_add]

theorem view_inState {t : ℕ} (q : Stack) {m x : ℕ} (hm : m < 8) (hx : x < 2 ^ 12) :
    inState 12 (spOf (viewB t q)) m x = inState 13 (spOfB q) m (x + 2 ^ 12 * t) := by
  have he : ∀ l < 25, spOf (viewB t q) (x + 2 ^ 12 * (25 * m + l)) =
      ksHalf 12 t (spOfB q) (x + 2 ^ 12 * (25 * m + l)) :=
    fun l hl ↦ spOf_view t q (by omega)
  rw [inState_congr he, inState_half_seg 12 t m (spOfB q) hx]

/-! ## `SGood6` of each copy's view -/

/-- **Each copy's view satisfies P17's multi-segment sponge relation** (`SGood6`). -/
theorem sGood6_view {q : Stack} (h : SGoodB q) {t : ℕ} (ht : t < 2) : SGood6 (viewB t q) := by
  obtain ⟨hv, ho, hl⟩ := h
  have hst : ∀ m < 8, ∀ x < 2 ^ 12,
      inState 12 (spOf (viewB t q)) m x = inState 13 (spOfB q) m (x + 2 ^ 12 * t) := by
    intro m hm x hx
    rw [inState_congr (fun l hl ↦ spOf_view t q (by omega)), inState_half_seg 12 t m (spOfB q) hx]
  refine ⟨?_, ?_, ?_⟩
  · -- `KB.RegionValidB 12 (spOf (viewB t q))`
    intro m hm x hx
    rw [hst (m + 1) (by omega) x hx, hst m (by omega) x hx]
    exact hv m hm (x + 2 ^ 12 * t) (by omega)
  · -- `OutRel 12 25 (spOf (viewB t q)) (yOf (viewB t q))`
    intro l hl' x hx
    rw [yOf_view t q hl' hx, hst 0 (by norm_num) x hx]
    exact ho l hl' (x + 2 ^ 12 * t) (by omega)
  · -- `LinkRel (viewB t q)`
    have hhalf := spongeLink_half 12 10 (by norm_num) contRows6 contRows6_bounds (spOfB q)
      (fun i l ↦ yOfB q l i) (mOfB q) (xOfB q) hl t ht
    intro i hi l hl'
    have e := hhalf i hi l hl'
    rw [spOf_view_in t q hi hl', e]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs with hm
      · exact (yOf_view t q hl' (by have := contRows6_bounds i hm; omega)).symm
      · rfl
    · split_ifs with h17
      · unfold Lvm.KG.ksMsg
        rw [ksSplit_eq]
        split_ifs with hs
        · exact (mOf_view t q hs h17).symm
        · exact (xOf_view t q (by omega) h17).symm
      · rfl

end Lvm6.NodeB
