-- Clean `M = 22` per-copy view of a shape-B stack as a P17-shaped stack (`viewB t q`) and `sGood6_view`.
-- Uses `B = 64`-word dyadic `com` repacking (`comMoves0`/`comMoves1`, 112 coalesced moves per copy = 224 total,
-- `0-STR` zero STREAM overlap) packing non-bit `com` pages into `h28[128..1024)`, `h29[544..1024)`, `h32..h41`,
-- and additive superposition of `16` `eqbit` planes stored in `Subfield32` basis at `W = h42` (`43L` `340 B` wire / `344 B` raw).
import Lvm6PhBSp
import Lvm6VGuard6
import Subfield32Inverse

/-!
# The view of copy `t` (`viewB`, `M = 22`)

`viewB t q` maps the five disjoint blocks of copy `t` from `placeB` to `place17`'s exact `M = 22` offsets:
* `SP` `[2^21, 2^21 + 200·2^12)`: word `x + 2^12·s` ← `q (x + 2^12·t + 2^13·s)` (half `t` of `SP`)
* `X` `[2^21 + 200·2^12, 2^21 + 200·2^12 + 17·2^10)`: word `i + 2^10·l` ← `q (i + 2^10·t + 2^11·(928 + l))`
* `STREAM` `[45·2^16, 46·2^16)`: word `n` ← `q (stB t n)` where `stB t n = n + 2^16·streamSlotB t`
* `Y` `[2^21 + 224·2^12, 2^21 + 224·2^12 + 25·2^12)`: word `x + 2^12·l` ← `q (x + 2^12·t + 2^13·(200 + l))`
* `com` `[3·2^20, 3·2^20 + 14·2^16)`: read the mapped 64-word page and add its selected bit-plane contribution from lane 42
* zero elsewhere (including `com` half-slots `14..15`).
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm6.SP Lvm6.SPB Lvm6.KsH

/-- Copy `t`'s stream half-slot word (`streamSlotB t` = 30 or 31, full `2^16` window including `σ` at `31·2^11`). -/
def stB (t n : ℕ) : ℕ := n + 2 ^ 16 * streamSlotB t

/-- Coalesced dyadic `B = 64`-word page moves `(srcPage, dstPage, lenPages)` for copy `0`'s non-bit `com` block (`112` moves, `0-STR`). -/
def comMoves0 : List (ℕ × ℕ × ℕ) := [
  (0, 37248, 128), (128, 38784, 64), (192, 39680, 32), (384, 36992, 128),
  (512, 36736, 128), (648, 40808, 8), (656, 40792, 8), (672, 39616, 32),
  (704, 39552, 32), (748, 40892, 4), (752, 40496, 16), (772, 40884, 4),
  (776, 40876, 4), (784, 40464, 16), (800, 39488, 32), (832, 38656, 64),
  (896, 40432, 16), (912, 40776, 8), (932, 40868, 4), (936, 40860, 4),
  (944, 40400, 16), (960, 40368, 16), (976, 40934, 2), (981, 40955, 1),
  (984, 40760, 8), (992, 40336, 16), (1024, 40304, 16), (1056, 40272, 16),
  (1216, 38528, 64), (1280, 38400, 64), (1344, 40240, 16), (1363, 40953, 1),
  (1366, 40951, 1), (1368, 40744, 8), (1376, 39424, 32), (1408, 39360, 32),
  (1440, 40208, 16), (1456, 40728, 8), (1504, 40712, 8), (1520, 40696, 8),
  (1536, 40680, 8), (1552, 40664, 8), (1600, 38272, 64), (1664, 39296, 32),
  (1712, 40176, 16), (1728, 40852, 4), (1744, 40144, 16), (1760, 39232, 32),
  (1792, 40112, 16), (1808, 40648, 8), (1816, 40930, 2), (5568, 38144, 64),
  (5632, 34816, 512), (6144, 41984, 1024), (7168, 36096, 256), (7424, 36480, 128),
  (7552, 39168, 32), (7584, 40080, 16), (7600, 40632, 8), (7608, 40926, 2),
  (7647, 40949, 1), (7648, 39104, 32), (7680, 38016, 64), (7744, 40048, 16),
  (7760, 40844, 4), (7764, 40947, 1), (7868, 40836, 4), (7872, 37888, 64),
  (7936, 35584, 256), (8192, 40016, 16), (8256, 37760, 64), (8320, 37632, 64),
  (8384, 39040, 32), (8416, 40616, 8), (8460, 40828, 4), (8464, 39984, 16),
  (8480, 38976, 32), (8512, 37504, 64), (8576, 28800, 128), (8704, 33792, 512),
  (9216, 32768, 512), (9728, 28928, 256), (9984, 38912, 32), (10016, 40600, 8),
  (10063, 40945, 1), (10064, 39952, 16), (10080, 39920, 16), (10096, 40820, 4),
  (10112, 38848, 32), (10144, 39888, 16), (10176, 40922, 2), (10180, 40918, 2),
  (10184, 40914, 2), (10192, 40910, 2), (10196, 40943, 1), (10200, 40941, 1),
  (13312, 37376, 64), (13376, 39856, 16), (13440, 39824, 16), (13464, 40584, 8),
  (13472, 40939, 1), (13480, 40568, 8), (13488, 39792, 16), (13504, 40937, 1),
  (13568, 39760, 16), (13584, 40552, 8), (13592, 40906, 2), (13632, 39728, 16),
  (13648, 40536, 8), (13656, 40902, 2), (13696, 40520, 8), (13704, 40898, 2)
]

/-- Coalesced dyadic `B = 64`-word page moves `(srcPage, dstPage, lenPages)` for copy `1`'s non-bit `com` block (`112` moves, `0-STR`). -/
def comMoves1 : List (ℕ × ℕ × ℕ) := [
  (0, 37120, 128), (128, 38720, 64), (192, 39648, 32), (384, 36864, 128),
  (512, 36608, 128), (648, 40800, 8), (656, 40784, 8), (672, 39584, 32),
  (704, 39520, 32), (748, 40888, 4), (752, 40480, 16), (772, 40880, 4),
  (776, 40872, 4), (784, 40448, 16), (800, 39456, 32), (832, 38592, 64),
  (896, 40416, 16), (912, 40768, 8), (932, 40864, 4), (936, 40856, 4),
  (944, 40384, 16), (960, 40352, 16), (976, 40932, 2), (981, 40954, 1),
  (984, 40752, 8), (992, 40320, 16), (1024, 40288, 16), (1056, 40256, 16),
  (1216, 38464, 64), (1280, 38336, 64), (1344, 40224, 16), (1363, 40952, 1),
  (1366, 40950, 1), (1368, 40736, 8), (1376, 39392, 32), (1408, 39328, 32),
  (1440, 40192, 16), (1456, 40720, 8), (1504, 40704, 8), (1520, 40688, 8),
  (1536, 40672, 8), (1552, 40656, 8), (1600, 38208, 64), (1664, 39264, 32),
  (1712, 40160, 16), (1728, 40848, 4), (1744, 40128, 16), (1760, 39200, 32),
  (1792, 40096, 16), (1808, 40640, 8), (1816, 40928, 2), (5568, 38080, 64),
  (5632, 34304, 512), (6144, 40960, 1024), (7168, 35840, 256), (7424, 36352, 128),
  (7552, 39136, 32), (7584, 40064, 16), (7600, 40624, 8), (7608, 40924, 2),
  (7647, 40948, 1), (7648, 39072, 32), (7680, 37952, 64), (7744, 40032, 16),
  (7760, 40840, 4), (7764, 40946, 1), (7868, 40832, 4), (7872, 37824, 64),
  (7936, 35328, 256), (8192, 40000, 16), (8256, 37696, 64), (8320, 37568, 64),
  (8384, 39008, 32), (8416, 40608, 8), (8460, 40824, 4), (8464, 39968, 16),
  (8480, 38944, 32), (8512, 37440, 64), (8576, 30336, 128), (8704, 33280, 512),
  (9216, 29184, 512), (9728, 30464, 256), (9984, 38880, 32), (10016, 40592, 8),
  (10063, 40944, 1), (10064, 39936, 16), (10080, 39904, 16), (10096, 40816, 4),
  (10112, 30240, 32), (10144, 39872, 16), (10176, 40920, 2), (10180, 40916, 2),
  (10184, 40912, 2), (10192, 40908, 2), (10196, 40942, 1), (10200, 40940, 1),
  (13312, 30272, 64), (13376, 39840, 16), (13440, 39808, 16), (13464, 40576, 8),
  (13472, 40938, 1), (13480, 40560, 8), (13488, 39776, 16), (13504, 40936, 1),
  (13568, 39744, 16), (13584, 40544, 8), (13592, 40904, 2), (13632, 39712, 16),
  (13648, 40528, 8), (13656, 40900, 2), (13696, 40512, 8), (13704, 40896, 2)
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

/-- The 8 `com` half-slots carrying `eqbit` pages (`2` copies × `8` half-slots = `16` planes in `W = h42`). -/
def wHalfs : List ℕ := [1, 2, 3, 4, 5, 10, 11, 12]

/-- Index `0..7` of an `eqbit`-carrying `com` half-slot (`none` otherwise). -/
def wSlot : ℕ → Option ℕ
  | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 3
  | 5 => some 4 | 10 => some 5 | 11 => some 6 | 12 => some 7
  | _ => none

/-- Plane index `0..15` in `W = h42` for copy `t` (`0` or `1`) and `com` half-slot `h`. -/
def wPlaneOpt (t h : ℕ) : Option ℕ :=
  (wSlot h).map fun idx => 8 * t + idx

/-- Bit plane `j` (`0..15`) decoded from `Subfield32` basis at `W = h42` offset `off < 2^16`. -/
def wBit (q : Stack) (j off : ℕ) : K :=
  if (Lvm6.Subfield32.decode (K.lane (q (42 * 2 ^ 16 + off))).toNat).testBit j then 1 else 0

/-- Additive `W = h42` contribution to copy `t`'s `com` block (`0` outside `com`). -/
def wViewB (t : ℕ) (q : Stack) (w : ℕ) : K :=
  if 3 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 + 14 * 2 ^ 16 then
    let u := w - 3 * 2 ^ 20
    (wPlaneOpt t (u / 2 ^ 16)).elim 0 fun j => wBit q j (u % 2 ^ 16)
  else 0

/-- **Copy `t`'s P17-shaped view** of a shape-B stack `q` (with additive `W = h42` bit-plane superposition on `com`). -/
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
  else if 3 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 + 14 * 2 ^ 16 then
    let u := w - 3 * 2 ^ 20
    (comBOpt t u).elim 0 q + (wPlaneOpt t (u / 2 ^ 16)).elim 0 fun j => wBit q j (u % 2 ^ 16)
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
