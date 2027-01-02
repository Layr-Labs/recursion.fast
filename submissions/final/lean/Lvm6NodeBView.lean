-- Clean `M = 22` per-copy view of a shape-B stack as a P17-shaped stack (`viewB t q`) and `sGood6_view`.
-- The two page tables place the non-bit result words. The sixteen bit planes share lane h32.
-- A level-zero opening expands from 300 bytes to 344 bytes before hashing.
import Lvm6PhBSp
import Lvm6VGuard6
import Subfield32Inverse

/-!
# The view of copy `t` (`viewB`, `M = 22`)

`viewB t q` maps the five disjoint blocks of copy `t` from `placeB` to `place17`'s exact `M = 22` offsets:
* `SP` `[2^21, 2^21 + 200·2^12)`: word `x + 2^12·s` ← `q (x + 2^12·t + 2^13·s)` (half `t` of `SP`)
* `X` `[2^21 + 200·2^12, 2^21 + 200·2^12 + 17·2^10)`: word `i + 2^10·l` ← `q (i + 2^10·t + 2^11·(928 + l))`
* `STREAM` `[45·2^16, 46·2^16)`: word `n` ← `q (stB t n)` where `stB t n = n + 2^16·streamSlotB t`
* `Y` `[2^21 + 224·2^12, 2^21 + 224·2^12 + 25·2^12)`: word `x + 2^12·l` ← `yOfB q l (x + 2^12·t)`: the stored cell
  `q (x + 2^12·t + 2^13·(200 + l))` on the rows `x ≥ 3008`, the next row's input state plus message below (the
  cells `x + 2^12·t + 2^13·(200 + l)` with `x < 3008` are not read as `Y`; `comMoves0/1` put `com` pages there)
* `com` `[3·2^20, 3·2^20 + 14·2^16)`: read the mapped 64-word page and add its selected bit-plane contribution from lane 32
* zero elsewhere (including `com` half-slots `14..15`).
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm6.SP Lvm6.SPB Lvm6.KsH

/-- Copy `t`'s stream half-slot word (`streamSlotB t` = 30 or 31, full `2^16` window including `σ` at `31·2^11`). -/
def stB (t n : ℕ) : ℕ := n + 2 ^ 16 * streamSlotB t

/-- Coalesced dyadic `B = 64`-word page moves `(srcPage, dstPage, lenPages)` for copy `0`'s non-bit `com` block (`766` moves). -/
def comMoves0 : List (ℕ × ℕ × ℕ) := [
  (146, 1017, 1), (209, 1021, 1), (249, 7417, 1), (6144, 13056, 256),
  (6400, 22784, 256), (6656, 23296, 256), (6912, 23808, 256), (7168, 24320, 256),
  (7424, 24832, 256), (7680, 25344, 256), (7936, 28928, 256), (8192, 29440, 256),
  (8448, 30464, 256), (8704, 12800, 256), (8960, 28800, 128), (9088, 30272, 64),
  (9152, 30240, 32), (9184, 7420, 4), (9188, 1018, 2), (9190, 7545, 1),
  (11750, 7673, 1), (12288, 25664, 32), (12320, 120, 8), (12328, 7418, 2),
  (12330, 7801, 1), (12356, 7929, 1), (12360, 8057, 1), (12368, 7546, 2),
  (12370, 8185, 1), (12376, 8313, 1), (12416, 31552, 64), (12480, 248, 8),
  (12488, 7548, 4), (12544, 376, 8), (12552, 7676, 4), (12556, 7674, 2),
  (12568, 504, 8), (12576, 8441, 1), (12584, 632, 8), (12592, 31536, 16),
  (12608, 8569, 1), (12672, 760, 8), (12680, 8697, 1), (12704, 25792, 32),
  (12751, 8701, 1), (12752, 32560, 16), (12768, 8703, 1), (12770, 7802, 2),
  (12772, 7804, 4), (12776, 888, 8), (12800, 1144, 8), (12808, 1272, 8),
  (12816, 1400, 8), (12824, 7930, 2), (12864, 1528, 8), (12872, 7932, 4),
  (12880, 1656, 8), (12928, 30336, 128), (13056, 23040, 256), (13521, 8825, 1),
  (13544, 8827, 1), (13564, 8829, 1), (13585, 8831, 1), (13605, 8953, 1),
  (13626, 8955, 1), (13647, 8957, 1), (13667, 8959, 1), (13688, 9081, 1),
  (13709, 9083, 1), (13729, 9085, 1), (13750, 9087, 1), (13770, 9209, 1),
  (13791, 9211, 1), (13812, 9213, 1), (13832, 9215, 1), (13853, 9337, 1),
  (13874, 9339, 1), (13894, 9341, 1), (13915, 9343, 1), (13935, 9465, 1),
  (13956, 9467, 1), (13977, 9469, 1)
]

/-- Coalesced dyadic `B = 64`-word page moves `(srcPage, dstPage, lenPages)` for copy `1`'s non-bit `com` block (`769` moves). -/
def comMoves1 : List (ℕ × ℕ × ℕ) := [
  (146, 9471, 1), (209, 9593, 1), (249, 9595, 1), (6144, 24064, 256),
  (6400, 25088, 256), (6656, 29184, 256), (6912, 23552, 256), (7168, 22528, 256),
  (7424, 24576, 256), (7680, 32576, 64), (7744, 31616, 64), (7808, 32640, 64),
  (7872, 25920, 32), (7904, 26048, 32), (7936, 26176, 32), (7968, 26304, 32),
  (8000, 26432, 32), (8032, 26560, 32), (8064, 26688, 32), (8096, 26816, 32),
  (8128, 26944, 32), (8160, 27072, 32), (8192, 27200, 32), (8224, 27328, 32),
  (8256, 27456, 32), (8288, 27584, 32), (8320, 27712, 32), (8352, 27840, 32),
  (8384, 27968, 32), (8416, 28096, 32), (8448, 28224, 32), (8480, 28352, 32),
  (8512, 28480, 32), (8544, 28608, 32), (8576, 28736, 32), (8608, 31680, 32),
  (8640, 32704, 32), (8672, 25728, 32), (8704, 25984, 32), (8736, 26240, 32),
  (8768, 26496, 32), (8800, 26752, 32), (8832, 27008, 32), (8864, 27264, 32),
  (8896, 27520, 32), (8928, 27776, 32), (8960, 28032, 32), (8992, 28288, 32),
  (9024, 28544, 32), (9056, 25856, 32), (9088, 26368, 32), (9120, 26880, 32),
  (9152, 27392, 32), (9184, 8060, 4), (9188, 8058, 2), (9190, 9597, 1),
  (11750, 9599, 1), (12288, 27904, 32), (12320, 1784, 8), (12328, 8186, 2),
  (12330, 9721, 1), (12356, 9723, 1), (12360, 9725, 1), (12368, 8314, 2),
  (12370, 9727, 1), (12376, 9849, 1), (12416, 28416, 32), (12448, 26112, 32),
  (12480, 1912, 8), (12488, 8188, 4), (12544, 2040, 8), (12552, 8316, 4),
  (12556, 8442, 2), (12568, 2168, 8), (12576, 9851, 1), (12584, 2296, 8),
  (12592, 2424, 8), (12600, 2552, 8), (12608, 9853, 1), (12672, 2680, 8),
  (12680, 9855, 1), (12704, 27136, 32), (12751, 9977, 1), (12752, 2808, 8),
  (12760, 2936, 8), (12768, 9979, 1), (12770, 8570, 2), (12772, 8444, 4),
  (12776, 3064, 8), (12800, 3192, 8), (12808, 3320, 8), (12816, 3448, 8),
  (12824, 8698, 2), (12864, 3576, 8), (12872, 8572, 4), (12880, 3704, 8),
  (12928, 28160, 32), (12960, 25600, 32), (12992, 27648, 32), (13024, 26624, 32),
  (13056, 28672, 32), (13088, 3832, 8), (13096, 3960, 8), (13104, 4088, 8),
  (13112, 4216, 8), (13120, 4344, 8), (13128, 4472, 8), (13136, 4600, 8),
  (13144, 4728, 8), (13152, 4856, 8), (13160, 4984, 8), (13168, 5112, 8),
  (13176, 5240, 8), (13184, 5368, 8), (13192, 5496, 8), (13200, 5624, 8),
  (13208, 5752, 8), (13216, 5880, 8), (13224, 6008, 8), (13232, 6136, 8),
  (13240, 6264, 8), (13248, 6392, 8), (13256, 6520, 8), (13264, 6648, 8),
  (13272, 6776, 8), (13280, 6904, 8), (13288, 7032, 8), (13296, 7160, 8),
  (13304, 7288, 8), (13521, 9981, 1), (13544, 9983, 1), (13564, 10105, 1),
  (13585, 10107, 1), (13605, 10109, 1), (13626, 10111, 1), (13647, 10233, 1),
  (13667, 10235, 1), (13688, 10237, 1), (13709, 10239, 1), (13729, 10361, 1),
  (13750, 10363, 1), (13770, 10365, 1), (13791, 10367, 1), (13812, 10489, 1),
  (13832, 10491, 1), (13853, 10493, 1), (13874, 10495, 1), (13894, 10617, 1),
  (13915, 10619, 1), (13935, 10621, 1), (13956, 10623, 1), (13977, 10745, 1)
]

/-- Fill `len` consecutive `B = 64` page entries (`0` = unmapped, `d + 1` = mapped to destination page `d`). -/
def fillComMove (a : Array ℕ) (s d : ℕ) : ℕ → Array ℕ
  | 0 => a
  | k + 1 => fillComMove (a.set! (s + k) (d + k + 1)) s d k

/-- Expand a move table into a 16384-entry `B = 64` page lookup table. -/
def buildComPages (ms : List (ℕ × ℕ × ℕ)) : Array ℕ :=
  ms.foldl (fun a m => fillComMove a m.1 m.2.1 m.2.2) (Array.replicate 16384 0)

/-- Top-level static `B = 64` page map for copy `0`'s `com` block (`O(1)` lookup). -/
def comPages0 : Array ℕ := buildComPages comMoves0

/-- Top-level static `B = 64` page map for copy `1`'s `com` block (`O(1)` lookup). -/
def comPages1 : Array ℕ := buildComPages comMoves1

/-- Destination `B = 64` page for copy `t`, source `com` page `p` (`none` if inactive or bit-only). -/
@[inline] def comPage (t p : ℕ) : Option ℕ :=
  let v := if t = 0 then comPages0.getD p 0 else comPages1.getD p 0
  if v = 0 then none else some (v - 1)

/-- Copy `t`'s repacked `com` word address (`< 64 * 43008 = 42 * 2^16 < 2^22`, or `none`). -/
def comBOpt (t u : ℕ) : Option ℕ :=
  match comPage t (u / 64) with
  | none => none
  | some d => if d < 43008 then some (64 * d + u % 64) else none

/-- The 8 `com` half-slots carrying `eqbit` pages (`2` copies × `8` half-slots = `16` planes in `W = h32`). -/
def wHalfs : List ℕ := [1, 2, 3, 4, 5, 10, 11, 12]

/-- Index `0..7` of an `eqbit`-carrying `com` half-slot (`none` otherwise). -/
def wSlot : ℕ → Option ℕ
  | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 3
  | 5 => some 4 | 10 => some 5 | 11 => some 6 | 12 => some 7
  | _ => none

/-- Plane index `0..15` in `W = h32` for copy `t` (`0` or `1`) and `com` half-slot `h`. -/
def wPlaneOpt (t h : ℕ) : Option ℕ :=
  (wSlot h).map fun idx => 8 * t + idx

/-- Bit plane `j` (`0..15`) decoded from `Subfield32` basis at `W = h32` offset `off < 2^16`. -/
def wBit (q : Stack) (j off : ℕ) : K :=
  if (Lvm6.Subfield32.decode (K.lane (q (32 * 2 ^ 16 + off))).toNat).testBit j then 1 else 0

/-- Additive `W = h32` contribution to copy `t`'s `com` block (`0` outside `com`). -/
def wViewB (t : ℕ) (q : Stack) (w : ℕ) : K :=
  if 3 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 + 14 * 2 ^ 16 then
    let u := w - 3 * 2 ^ 20
    (wPlaneOpt t (u / 2 ^ 16)).elim 0 fun j => wBit q j (u % 2 ^ 16)
  else 0

/-- **Copy `t`'s P17-shaped view** of a shape-B stack `q` (with additive `W = h32` bit-plane superposition on `com`).
`d2`: the sponge states and `Y` are read on the logical stack `Dup.dupS q` (copy 1's rows `3584 … 4095` are copy 0's
cells); `X`, the streams and `com` are read on `q`. -/
def viewB (t : ℕ) (q : Stack) (w : ℕ) : K :=
  if 2 ^ 21 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 then
    let u := w - 2 ^ 21
    Dup.dupS q (u % 2 ^ 12 + 2 ^ 12 * t + 2 ^ 13 * (u / 2 ^ 12))
  else if 2 ^ 21 + 200 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 + 17 * 2 ^ 10 then
    let u := w - (2 ^ 21 + 200 * 2 ^ 12)
    q (u % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (928 + u / 2 ^ 10))
  else if 45 * 2 ^ 16 ≤ w ∧ w < 46 * 2 ^ 16 then
    q (stB t (w - 45 * 2 ^ 16))
  else if 2 ^ 21 + 224 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 224 * 2 ^ 12 + 25 * 2 ^ 12 then
    let u := w - (2 ^ 21 + 224 * 2 ^ 12)
    yOfB (Dup.dupS q) (u / 2 ^ 12) (u % 2 ^ 12 + 2 ^ 12 * t)
  else if 3 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 + 14 * 2 ^ 16 then
    let u := w - 3 * 2 ^ 20
    (comBOpt t u).elim 0 q + (wPlaneOpt t (u / 2 ^ 16)).elim 0 fun j => wBit q j (u % 2 ^ 16)
  else 0

/-! ## Sponge placements of the view -/

theorem spOf_view (t : ℕ) (q : Stack) {u : ℕ} (hu : u < 200 * 2 ^ 12) :
    spOf (viewB t q) u = ksHalf 12 t (spOfB (Dup.dupS q)) u := by
  unfold spOf viewB ksHalf spOfB
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]

theorem spOf_view_in (t : ℕ) (q : Stack) {x l : ℕ} (hx : x < 2 ^ 12) (hl : l < 25) :
    spOf (viewB t q) (x + 2 ^ 12 * l) = ksHalf 12 t (spOfB (Dup.dupS q)) (x + 2 ^ 12 * l) :=
  spOf_view t q (by omega)

theorem yOf_view (t : ℕ) (q : Stack) {l x : ℕ} (hl : l < 25) (hx : x < 2 ^ 12) :
    yOf (viewB t q) l x = yOfB (Dup.dupS q) l (x + 2 ^ 12 * t) := by
  unfold yOf viewB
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
    inState 12 (spOf (viewB t q)) m x = inState 13 (spOfB (Dup.dupS q)) m (x + 2 ^ 12 * t) := by
  have he : ∀ l < 25, spOf (viewB t q) (x + 2 ^ 12 * (25 * m + l)) =
      ksHalf 12 t (spOfB (Dup.dupS q)) (x + 2 ^ 12 * (25 * m + l)) :=
    fun l hl ↦ spOf_view t q (by omega)
  rw [inState_congr he, inState_half_seg 12 t m (spOfB (Dup.dupS q)) hx]

/-! ## `SGood6` of each copy's view -/

/-- **Each copy's view satisfies P17's multi-segment sponge relation** (`SGood6`), from the relation on the logical
stack (`SGoodD`). -/
theorem sGood6_view {q : Stack} (h : SGoodD q) {t : ℕ} (ht : t < 2) : SGood6 (viewB t q) := by
  obtain ⟨hv, ho, hl0⟩ := h
  have hl : Lvm.KG.SpongeLink 13 contRowsB (spOfB (Dup.dupS q)) (fun i l ↦ yOfB (Dup.dupS q) l i)
      (msgH 12 10 (mOfB q) (xOfB q)) := by
    have h' := hl0
    rw [LinkRelB, mOfB_dup, xOfB_dup] at h'
    exact h'
  have hst : ∀ m < 8, ∀ x < 2 ^ 12,
      inState 12 (spOf (viewB t q)) m x = inState 13 (spOfB (Dup.dupS q)) m (x + 2 ^ 12 * t) := by
    intro m hm x hx
    rw [inState_congr (fun l hl ↦ spOf_view t q (by omega)), inState_half_seg 12 t m (spOfB (Dup.dupS q)) hx]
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
    have hhalf := spongeLink_half 12 10 (by norm_num) contRows6 contRows6_bounds (spOfB (Dup.dupS q))
      (fun i l ↦ yOfB (Dup.dupS q) l i) (mOfB q) (xOfB q) hl t ht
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
