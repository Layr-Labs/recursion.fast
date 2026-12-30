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
  (514, 1017, 1), (577, 1021, 1), (619, 25641, 1), (6144, 13056, 256),
  (6400, 22784, 256), (6656, 23296, 256), (6912, 23808, 256), (7168, 24320, 256),
  (7424, 24832, 256), (7680, 25344, 256), (7936, 28928, 256), (8192, 29440, 256),
  (8448, 30464, 256), (8704, 12800, 256), (8960, 23040, 256), (9216, 30240, 32),
  (9248, 31536, 16), (9264, 26020, 4), (9268, 1018, 2), (9270, 25645, 1),
  (9272, 120, 8), (9280, 30272, 64), (9344, 28800, 128), (9472, 32560, 16),
  (9488, 248, 8), (11993, 25705, 1), (12288, 25664, 32), (12320, 376, 8),
  (12328, 26084, 4), (12332, 25642, 2), (12334, 25709, 1), (12356, 25769, 1),
  (12360, 25706, 2), (12368, 25770, 2), (12372, 25773, 1), (12376, 25833, 1),
  (12416, 31552, 64), (12480, 504, 8), (12488, 26148, 4), (12544, 632, 8),
  (12552, 26212, 4), (12556, 25834, 2), (12568, 760, 8), (12576, 25837, 1),
  (12584, 888, 8), (12592, 1144, 8), (12600, 1272, 8), (12608, 25897, 1),
  (12672, 1400, 8), (12680, 25901, 1), (12704, 25792, 32), (12751, 25961, 1),
  (12752, 1528, 8), (12760, 1656, 8), (12768, 25898, 2), (12771, 25965, 1),
  (12772, 26276, 4), (12776, 1784, 8), (12784, 26340, 4), (12800, 1912, 8),
  (12808, 2040, 8), (12816, 2168, 8), (12824, 25962, 2), (12864, 2296, 8),
  (12872, 26404, 4), (12876, 26018, 2), (12880, 2424, 8), (12888, 26026, 2),
  (12928, 30336, 128), (13056, 24064, 256), (13860, 26017, 1), (13882, 26025, 1),
  (13903, 26029, 1), (13924, 26081, 1), (13944, 26089, 1), (13965, 26093, 1),
  (13985, 26145, 1), (14006, 26153, 1), (14027, 26157, 1), (14047, 26209, 1),
  (14068, 26217, 1), (14089, 26221, 1), (14109, 26273, 1), (14130, 26281, 1),
  (14150, 26285, 1), (14171, 26337, 1), (14192, 26345, 1), (14212, 26347, 1),
  (14233, 26349, 1), (14254, 26401, 1), (14274, 26403, 1), (14295, 26409, 1),
  (14315, 26411, 1)
]

/-- Coalesced dyadic `B = 64`-word page moves `(srcPage, dstPage, lenPages)` for copy `1`'s non-bit `com` block (`769` moves). -/
def comMoves1 : List (ℕ × ℕ × ℕ) := [
  (514, 26413, 1), (577, 26465, 1), (619, 26467, 1), (6144, 25088, 256),
  (6400, 29184, 256), (6656, 23552, 256), (6912, 22528, 256), (7168, 24576, 256),
  (7424, 32576, 64), (7488, 31616, 64), (7552, 32640, 64), (7616, 25920, 32),
  (7648, 26048, 32), (7680, 26176, 32), (7712, 26304, 32), (7744, 26432, 32),
  (7776, 26560, 32), (7808, 26688, 32), (7840, 26816, 32), (7872, 26944, 32),
  (7904, 27072, 32), (7936, 27200, 32), (7968, 27328, 32), (8000, 27456, 32),
  (8032, 27584, 32), (8064, 27712, 32), (8096, 27840, 32), (8128, 27968, 32),
  (8160, 28096, 32), (8192, 28224, 32), (8224, 28352, 32), (8256, 28480, 32),
  (8288, 28608, 32), (8320, 28736, 32), (8352, 31680, 32), (8384, 32704, 32),
  (8416, 25728, 32), (8448, 25984, 32), (8480, 26240, 32), (8512, 26496, 32),
  (8544, 26752, 32), (8576, 27008, 32), (8608, 27264, 32), (8640, 27520, 32),
  (8672, 27776, 32), (8704, 28032, 32), (8736, 28288, 32), (8768, 28544, 32),
  (8800, 25856, 32), (8832, 26368, 32), (8864, 26880, 32), (8896, 27392, 32),
  (8928, 27904, 32), (8960, 28416, 32), (8992, 26112, 32), (9024, 27136, 32),
  (9056, 28160, 32), (9088, 25600, 32), (9120, 27648, 32), (9152, 26624, 32),
  (9184, 28672, 32), (9216, 2552, 8), (9224, 2680, 8), (9232, 2808, 8),
  (9240, 2936, 8), (9248, 3064, 8), (9256, 3192, 8), (9264, 26468, 4),
  (9268, 26082, 2), (9270, 26473, 1), (9272, 3320, 8), (9280, 3448, 8),
  (9288, 3576, 8), (9296, 3704, 8), (9304, 3832, 8), (9312, 3960, 8),
  (9320, 4088, 8), (9328, 4216, 8), (9336, 4344, 8), (9344, 4472, 8),
  (9352, 4600, 8), (9360, 4728, 8), (9368, 4856, 8), (9376, 4984, 8),
  (9384, 5112, 8), (9392, 5240, 8), (9400, 5368, 8), (9408, 5496, 8),
  (9416, 5624, 8), (9424, 5752, 8), (9432, 5880, 8), (9440, 6008, 8),
  (9448, 6136, 8), (9456, 6264, 8), (9464, 6392, 8), (9472, 6520, 8),
  (9480, 6648, 8), (9488, 6776, 8), (11993, 26475, 1), (12288, 6904, 8),
  (12296, 7032, 8), (12304, 7160, 8), (12312, 7288, 8), (12320, 7416, 8),
  (12328, 26532, 4), (12332, 26090, 2), (12334, 26477, 1), (12356, 26529, 1),
  (12360, 26146, 2), (12368, 26154, 2), (12372, 26531, 1), (12376, 26537, 1),
  (12416, 7544, 8), (12424, 7672, 8), (12432, 7800, 8), (12440, 7928, 8),
  (12448, 8056, 8), (12456, 8184, 8), (12464, 8312, 8), (12472, 8440, 8),
  (12480, 8568, 8), (12488, 26596, 4), (12544, 8696, 8), (12552, 26660, 4),
  (12556, 26210, 2), (12568, 8824, 8), (12576, 26539, 1), (12584, 8952, 8),
  (12592, 9080, 8), (12600, 9208, 8), (12608, 26541, 1), (12672, 9336, 8),
  (12680, 26593, 1), (12704, 9464, 8), (12712, 9592, 8), (12720, 9720, 8),
  (12728, 9848, 8), (12751, 26595, 1), (12752, 9976, 8), (12760, 10104, 8),
  (12768, 26218, 2), (12771, 26601, 1), (12772, 26724, 4), (12776, 10232, 8),
  (12784, 26788, 4), (12800, 10360, 8), (12808, 10488, 8), (12816, 10616, 8),
  (12824, 26274, 2), (12864, 10744, 8), (12872, 26852, 4), (12876, 26282, 2),
  (12880, 10872, 8), (12888, 26338, 2), (12928, 11000, 8), (12936, 11128, 8),
  (12944, 11256, 8), (12952, 11384, 8), (12960, 11512, 8), (12968, 11640, 8),
  (12976, 11768, 8), (12984, 11896, 8), (12992, 12024, 8), (13000, 12152, 8),
  (13008, 12280, 8), (13016, 12408, 8), (13024, 12536, 8), (13032, 12664, 8),
  (13040, 12792, 8), (13048, 25720, 8), (13056, 25848, 8), (13064, 25976, 8),
  (13072, 26104, 8), (13080, 26232, 8), (13088, 26360, 8), (13096, 26488, 8),
  (13104, 26616, 8), (13112, 26744, 8), (13120, 26872, 8), (13128, 27000, 8),
  (13136, 27128, 8), (13144, 27256, 8), (13152, 27384, 8), (13160, 27512, 8),
  (13168, 27640, 8), (13176, 27768, 8), (13184, 27896, 8), (13192, 28024, 8),
  (13200, 28152, 8), (13208, 28280, 8), (13216, 28408, 8), (13224, 28536, 8),
  (13232, 28664, 8), (13240, 28792, 8), (13248, 31736, 8), (13256, 32760, 8),
  (13264, 25632, 8), (13272, 25696, 8), (13280, 25760, 8), (13288, 25824, 8),
  (13296, 25888, 8), (13304, 25952, 8), (13860, 26603, 1), (13882, 26605, 1),
  (13903, 26657, 1), (13924, 26659, 1), (13944, 26665, 1), (13965, 26667, 1),
  (13985, 26669, 1), (14006, 26721, 1), (14027, 26723, 1), (14047, 26729, 1),
  (14068, 26731, 1), (14089, 26733, 1), (14109, 26785, 1), (14130, 26787, 1),
  (14150, 26793, 1), (14171, 26795, 1), (14192, 26797, 1), (14212, 26849, 1),
  (14233, 26851, 1), (14254, 26857, 1), (14274, 26859, 1), (14295, 26861, 1),
  (14315, 26913, 1)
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
