-- Clean `M = 21` (`K`-words) per-copy view of a shape-B stack (`viewB 0 q` -> `P17` `SGood6`,
-- `viewB 1 q` -> `Pure-Leaf_16` `SGoodLeaf`) using `B = 64`-word dyadic `com` repacking
-- (`comMoves0` 82 moves, `comMoves1` 114 moves, `0-STR` zero STREAM overlap, all dest pages `< 31744 = 31*1024`)
-- and additive superposition of `13` `eqbit` planes (`8` Copy 0 + `5` Copy 1) in `lo32(W = h31)`.
import Lvm6PhBSp
import Lvm6VGuard6
import Subfield32Inverse

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters
open LeanVM.Protocol.KeccakGkr (inState laneWord roundsFrom roundsFrom_zero lane_inState lane_eq)
open Lvm6.SP Lvm6.SPB Lvm6.KsH Lvm6.Tower32

/-- Copy `t`'s stream half-slot word (`streamSlotB 0 = 23`, `streamSlotB 1 = 24`, full `2^16` window). -/
def stB (t n : ℕ) : ℕ := n + 2 ^ 16 * streamSlotB t

/-- Coalesced dyadic `B = 64`-word page moves `(srcPage, dstPage, lenPages)` for Copy 0 (`P17`, `82` moves, `0-STR`). -/
def comMoves0 : List (ℕ × ℕ × ℕ) := [
  (0, 25600, 1024), (1024, 23296, 256), (1280, 22400, 128), (1408, 23072, 32), (1440, 20336, 8), (1448, 20984, 2),
  (4416, 23104, 64), (4480, 23168, 128), (4608, 112, 16), (4624, 240, 16), (4640, 368, 16), (4656, 496, 16),
  (4672, 624, 16), (4688, 752, 16), (4704, 880, 16), (4720, 1008, 16), (4736, 1136, 16), (4752, 1264, 16),
  (4768, 1392, 16), (4784, 1520, 16), (4800, 1648, 16), (4816, 1776, 16), (4832, 1904, 16), (4848, 2032, 16),
  (4864, 2160, 16), (4880, 2288, 16), (4896, 2416, 16), (4912, 2544, 16), (4928, 2672, 16), (4944, 2800, 16),
  (4960, 2928, 16), (4976, 3056, 16), (4992, 3184, 16), (5008, 3312, 16), (5024, 3440, 16), (5040, 3568, 16),
  (5056, 3696, 16), (5072, 3824, 16), (5088, 3952, 16), (5104, 4080, 16), (5120, 30720, 1024), (6144, 26624, 2048),
  (8192, 4208, 16), (8208, 4336, 16), (8224, 4464, 16), (8240, 4592, 16), (8256, 4720, 16), (8272, 4848, 16),
  (8288, 4976, 16), (8304, 5104, 16), (8320, 5232, 16), (8336, 5360, 16), (8352, 5488, 16), (8368, 5616, 16),
  (8384, 5744, 16), (8400, 20344, 8), (8408, 20728, 4), (8412, 21106, 1), (9184, 5872, 16), (12288, 6000, 16),
  (12304, 6128, 16), (12320, 6256, 16), (12352, 6384, 16), (12368, 6512, 16), (12416, 6640, 16), (12432, 6768, 16),
  (12448, 6896, 16), (12464, 7024, 16), (12480, 7152, 16), (12544, 7280, 16), (12560, 7408, 16), (12576, 7536, 16),
  (12592, 7664, 16), (12608, 21107, 1), (12672, 7792, 16), (12688, 20732, 4), (12736, 7920, 16), (12752, 8048, 16),
  (12800, 8176, 16), (12816, 8304, 16), (12832, 8432, 16), (12848, 8560, 16)
]

/-- Coalesced dyadic `B = 64`-word page moves `(srcPage, dstPage, lenPages)` for Copy 1 (`Pure-Leaf_16`, `114` moves, `0-STR`). -/
def comMoves1 : List (ℕ × ℕ × ℕ) := [
  (0, 8688, 16), (16, 8816, 16), (32, 8944, 16), (48, 9072, 16), (64, 9200, 16), (80, 9328, 16),
  (96, 9456, 16), (112, 9584, 16), (128, 9712, 16), (144, 9840, 16), (160, 9968, 16), (176, 10096, 16),
  (192, 10224, 16), (208, 10352, 16), (224, 10480, 16), (240, 10608, 16), (256, 10736, 16), (272, 10864, 16),
  (288, 10992, 16), (304, 11120, 16), (320, 11248, 16), (336, 11376, 16), (352, 11504, 16), (368, 11632, 16),
  (384, 11760, 16), (400, 11888, 16), (416, 12016, 16), (432, 12144, 16), (448, 12272, 16), (464, 12400, 16),
  (480, 12528, 16), (496, 12656, 16), (512, 12784, 16), (528, 12912, 16), (544, 13040, 16), (560, 13168, 16),
  (576, 13296, 16), (592, 13424, 16), (608, 13552, 16), (624, 13680, 16), (640, 13808, 16), (656, 13936, 16),
  (672, 14064, 16), (688, 14192, 16), (704, 14320, 16), (720, 14448, 16), (736, 14576, 16), (752, 14704, 16),
  (779, 21108, 1), (780, 20848, 4), (784, 20464, 8), (792, 20852, 4), (796, 20986, 2), (798, 21109, 1),
  (832, 14832, 16), (848, 14960, 16), (864, 15088, 16), (880, 15216, 16), (896, 15344, 16), (912, 15472, 16),
  (928, 15600, 16), (944, 15728, 16), (960, 15856, 16), (976, 15984, 16), (992, 16112, 16), (1008, 16240, 16),
  (1024, 28672, 1024), (2048, 29696, 1024), (3072, 16368, 16), (3088, 16496, 16), (3104, 16624, 16), (3120, 16752, 16),
  (3136, 16880, 16), (3152, 17008, 16), (3168, 17136, 16), (3184, 17264, 16), (3200, 17392, 16), (3216, 17520, 16),
  (3232, 17648, 16), (3248, 17776, 16), (3264, 17904, 16), (3280, 18032, 16), (3296, 18160, 16), (3312, 18288, 16),
  (3328, 18416, 16), (3344, 18544, 16), (3360, 18672, 16), (3376, 18800, 16), (3392, 18928, 16), (3408, 19056, 16),
  (3424, 19184, 16), (3440, 19312, 16), (3456, 19440, 16), (3472, 19568, 16), (3488, 20472, 8), (3496, 20856, 4),
  (3500, 20988, 2), (8207, 21110, 1), (8320, 19696, 16), (8336, 20860, 4), (8340, 21111, 1), (8384, 20990, 2),
  (8400, 21112, 1), (8404, 21113, 1), (8448, 19824, 16), (8464, 19952, 16), (8480, 20080, 16), (8496, 20208, 16),
  (8512, 20592, 8), (8520, 20976, 4), (8576, 20600, 8), (8584, 20980, 4), (8588, 21104, 2), (8592, 20720, 8)
]

/-- Fill `len` consecutive `B = 64` page entries (`0` = unmapped, `d + 1` = mapped to destination page `d`). -/
def fillComMove (a : Array ℕ) (s d : ℕ) : ℕ → Array ℕ
  | 0 => a
  | k + 1 => fillComMove (a.set! (s + k) (d + k + 1)) s d k

/-- Expand a move table into a 16384-entry `B = 64` page lookup table. -/
def buildComPages (ms : List (ℕ × ℕ × ℕ)) : Array ℕ :=
  ms.foldl (fun a m => fillComMove a m.1 m.2.1 m.2.2) (Array.replicate 16384 0)

def comPages0 : Array ℕ := buildComPages comMoves0
def comPages1 : Array ℕ := buildComPages comMoves1

/-- Destination `B = 64` page for copy `t`, source `com` page `p` (`none` if inactive or bit-only). -/
@[inline] def comPage (t p : ℕ) : Option ℕ :=
  let v := if t = 0 then comPages0.getD p 0 else comPages1.getD p 0
  if v = 0 then none else some (v - 1)

/-- Copy `t`'s repacked `com` word address (`< 64 * 31744 = 31 * 2^16 < 2^21`, or `none`). -/
def comBOpt (t u : ℕ) : Option ℕ :=
  match comPage t (u / 64) with
  | none => none
  | some d => if d < 31744 then some (64 * d + u % 64) else none

/-- Copy 0's `8` `com` half-slots carrying `eqbit` pages (planes `0..7` in `W = h31`). -/
def wHalfs0 : List ℕ := [1, 2, 3, 4, 8, 9, 10, 11]

/-- Copy 1's `5` `com` half-slots carrying `eqbit` pages (planes `8..12` in `W = h31`). -/
def wHalfs1 : List ℕ := [4, 5, 6, 7, 8]

/-- Total bit planes stored in `lo32(W = h31)`. -/
def nWPlanes : ℕ := 13

/-- Plane index `0..7` for Copy 0 `com` half-slot `h`. -/
def wSlot0 : ℕ → Option ℕ
  | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 3
  | 8 => some 4 | 9 => some 5 | 10 => some 6 | 11 => some 7
  | _ => none

/-- Plane index `0..4` for Copy 1 `com` half-slot `h`. -/
def wSlot1 : ℕ → Option ℕ
  | 4 => some 0 | 5 => some 1 | 6 => some 2 | 7 => some 3 | 8 => some 4
  | _ => none

/-- Plane index `0..12` in `lo32(W = h31)` for copy `t` (`0` or `1`) and `com` half-slot `h`. -/
def wPlaneOpt (t h : ℕ) : Option ℕ :=
  if t = 0 then wSlot0 h else (wSlot1 h).map (· + 8)

/-- Bit plane `j` (`0..12`) decoded from `Subfield32` basis at `W = h31` offset `off < 2^16`. -/
def wBit (q : Stack) (j off : ℕ) : K :=
  if (Lvm6.Subfield32.decode (K.lane (q (31 * 2 ^ 16 + off))).toNat).testBit j then 1 else 0

/-- Additive `W = h31` contribution to copy `t`'s `com` block (`0` outside `com`). -/
def wViewB (t : ℕ) (q : Stack) (w : ℕ) : K :=
  if 3 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 + 13 * 2 ^ 16 then
    let u := w - 3 * 2 ^ 20
    (wPlaneOpt t (u / 2 ^ 16)).elim 0 fun j => wBit q j (u % 2 ^ 16)
  else 0

/-- **Copy `t`'s P17-shaped view** of an unpacked `M = 21` shape-B `K`-stack `q`.
For `t = 0`, `SP` segment `0` reads `q`'s Copy-0 input state while segments `1..7` synthesize the `3`-round
intermediate Keccak states so `KB.RegionValidB 12` holds directly (`layQ6` never reads `SP`).
For `t = 1`, `SP` segment `0` reads `q`'s Copy-1 input state (`x + 4096`). -/
def viewB (t : ℕ) (q : Stack) (w : ℕ) : K :=
  if 2 ^ 21 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 then
    let u := w - 2 ^ 21
    let x := u % 2 ^ 12
    let s := u / 2 ^ 12
    let m := s / 25
    let l := s % 25
    if m = 0 then q (x + 2 ^ 12 * t + 2 ^ 13 * l)
    else if t = 0 then laneWord (roundsFrom 0 (3 * m) (inState 13 (spOfB q) 0 x)) l
    else 0
  else if 2 ^ 21 + 200 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 + 17 * 2 ^ 10 then
    let u := w - (2 ^ 21 + 200 * 2 ^ 12)
    q (u % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (704 + u / 2 ^ 10))
  else if 45 * 2 ^ 16 ≤ w ∧ w < 46 * 2 ^ 16 then
    q (stB t (w - 45 * 2 ^ 16))
  else if 2 ^ 21 + 224 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 224 * 2 ^ 12 + 25 * 2 ^ 12 then
    let u := w - (2 ^ 21 + 224 * 2 ^ 12)
    q (u % 2 ^ 12 + 2 ^ 12 * t + 2 ^ 13 * (150 + u / 2 ^ 12))
  else if 3 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 + 13 * 2 ^ 16 then
    let u := w - 3 * 2 ^ 20
    (comBOpt t u).elim 0 q + (wPlaneOpt t (u / 2 ^ 16)).elim 0 fun j => wBit q j (u % 2 ^ 16)
  else 0

/-! ## Sponge placements of the view -/

theorem spOf_view_in (t : ℕ) (q : Stack) {x l : ℕ} (hx : x < 2 ^ 12) (hl : l < 25) :
    spOf (viewB t q) (x + 2 ^ 12 * l) = spOfB q (x + 2 ^ 12 * t + 2 ^ 13 * l) := by
  unfold spOf viewB spOfB
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]
  have hp : 0 < 2 ^ 12 := Nat.two_pow_pos 12
  have hm : (x + 2 ^ 12 * l) % 2 ^ 12 = x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hd : (x + 2 ^ 12 * l) / 2 ^ 12 = l := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]
  dsimp only
  rw [hm, hd, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, if_pos rfl]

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
    xOf (viewB t q) i l = xOfB q (i + 2 ^ 10 * t) l := by
  unfold xOf viewB xOfB
  have h1 : i + 2 ^ 10 * (2848 + l) = (2 ^ 21 + 200 * 2 ^ 12) + (i + 2 ^ 10 * l) := by ring
  rw [h1, if_neg (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  have hp : 0 < 2 ^ 10 := Nat.two_pow_pos 10
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi, zero_add]

theorem inState_view_zero (t : ℕ) (q : Stack) {x : ℕ} (hx : x < 2 ^ 12) :
    inState 12 (spOf (viewB t q)) 0 x = inState 13 (spOfB q) 0 (x + 2 ^ 12 * t) := by
  refine Vector.ext fun l hl ↦ ?_
  rw [← lane_eq _ hl, ← lane_eq _ hl, lane_inState _ _ _ _ hl, lane_inState _ _ _ _ hl,
    Nat.mul_zero, Nat.zero_add, spOf_view_in t q hx hl]

theorem inState_view0_seg (q : Stack) {m x : ℕ} (hm : m < 8) (hx : x < 2 ^ 12) :
    inState 12 (spOf (viewB 0 q)) m x = roundsFrom 0 (3 * m) (inState 13 (spOfB q) 0 x) := by
  cases m with
  | zero =>
    rw [Nat.mul_zero, roundsFrom_zero, inState_view_zero 0 q hx, Nat.mul_zero, Nat.add_zero]
  | succ m' =>
    refine Vector.ext fun l hl ↦ ?_
    rw [← lane_eq _ hl, ← lane_eq _ hl, lane_inState _ _ _ _ hl]
    have hsp : spOf (viewB 0 q) (x + 2 ^ 12 * (25 * (m' + 1) + l)) =
        laneWord (roundsFrom 0 (3 * (m' + 1)) (inState 13 (spOfB q) 0 x)) l := by
      unfold spOf viewB
      have hu : x + 2 ^ 12 * (25 * (m' + 1) + l) < 200 * 2 ^ 12 := by omega
      rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel]
      have hp : 0 < 2 ^ 12 := Nat.two_pow_pos 12
      have hmod : (x + 2 ^ 12 * (25 * (m' + 1) + l)) % 2 ^ 12 = x := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hdiv : (x + 2 ^ 12 * (25 * (m' + 1) + l)) / 2 ^ 12 = 25 * (m' + 1) + l := by
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]
      have hm' : (25 * (m' + 1) + l) / 25 = m' + 1 := by omega
      have hl' : (25 * (m' + 1) + l) % 25 = l := by omega
      dsimp only
      rw [hmod, hdiv, hm', hl', ite_eq_right (by omega), ite_eq_left rfl]
    rw [hsp, laneWord, Lvm.KG.lane_ofLane']

/-! ## `SGood6` of Copy 0's view and `SGoodLeaf` of Copy 1's view -/

/-- **Copy 0 (`P17`) satisfies `SGood6` on `viewB 0 (unpackStack32 q32)`.** -/
theorem sGood6_view0 {q32 : Stack} (h : SGoodB q32) : SGood6 (viewB 0 (unpackStack32 q32)) := by
  set q := unpackStack32 q32
  obtain ⟨_, ho, hl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · -- `KB.RegionValidB 12 (spOf (viewB 0 q))`
    intro m hm x hx
    rw [inState_view0_seg q (by omega) hx, inState_view0_seg q (by omega) hx,
      show 3 * (m + 1) = 3 * m + 3 by ring,
      ← KBB.roundsFrom_add 0 (3 * m) 3 (by omega), Nat.zero_add]
  · -- `OutRel 12 25 (spOf (viewB 0 q)) (yOf (viewB 0 q))`
    intro l hl' x hx
    rw [yOf_view 0 q hl' hx, inState_view_zero 0 q hx]
    simpa only [Nat.mul_zero, Nat.add_zero] using ho l hl' x (by omega)
  · -- `LinkRel (viewB 0 q)`
    intro i hi l hl'
    have e := hl i (by omega) l hl'
    rw [spOf_view_in 0 q hi hl', Nat.mul_zero, Nat.add_zero, e]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hmem : i ∈ contRowsB ↔ i ∈ contRows6 := by
        simp only [contRowsB, List.mem_append, List.mem_map]
        constructor
        · rintro (h0 | ⟨r, hr, hrEq⟩)
          · exact h0
          · have := contRowsLeaf_bounds r hr; omega
        · exact Or.inl
      by_cases hc : i ∈ contRows6
      · have hcb : i ∈ contRowsB := hmem.mpr hc
        have hib : i - 1 < 2 ^ 12 := by have := contRows6_bounds i hc; omega
        simp only [hcb, hc, ↓reduceIte]
        rw [yOf_view 0 q hl' hib, Nat.mul_zero, Nat.add_zero]
      · have hcb : i ∉ contRowsB := fun h' ↦ hc (hmem.mp h')
        simp only [hcb, hc, ↓reduceIte]
    · by_cases h17 : l < 17
      · have hsp : Lvm.KG.ksSplitN 12 10 = 3072 := rfl
        simp only [h17, ↓reduceIte, msgB7, show i < 4096 by omega, Lvm.KG.ksMsg]
        rw [hsp]
        by_cases hlt : i < 3072
        · rw [ite_eq_left hlt, ite_eq_left hlt, mOf_view 0 (unpackStack32 q32) hlt h17]
        · rw [ite_eq_right hlt, ite_eq_right hlt,
            xOf_view 0 (unpackStack32 q32) (show i - 3072 < 2 ^ 10 by omega) h17]
          simp only [Nat.mul_zero, Nat.add_zero]
      · simp only [h17, ↓reduceIte]

/-- **Copy 1 (`Pure-Leaf_16`) satisfies `SGoodLeaf` on `viewB 1 (unpackStack32 q32)`.** -/
theorem sGoodLeaf_view1 {q32 : Stack} (h : SGoodB q32) :
    Lvm6.Leaf.Asm.SGoodLeaf (viewB 1 (unpackStack32 q32)) := by
  set q := unpackStack32 q32
  obtain ⟨_, ho, hl⟩ := h
  refine ⟨?_, ?_⟩
  · -- `OutRel` on `x < 3072`
    intro l hl' x hx
    rw [yOf_view 1 q hl' (by omega), inState_view_zero 1 q (by omega)]
    exact ho l hl' (x + 2 ^ 12 * 1) (by omega)
  · -- `LinkRel` on `i < 3072`
    intro i hi l hl'
    have e := hl (i + 2 ^ 12) (by omega) l hl'
    rw [spOf_view_in 1 q (by omega) hl', Nat.mul_one, e]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hmem : i + 2 ^ 12 ∈ contRowsB ↔ i ∈ Lvm6.Leaf.Asm.contRowsLeaf := by
        simp only [contRowsB, List.mem_append, List.mem_map]
        constructor
        · rintro (h0 | ⟨r, hr, hrEq⟩)
          · have := contRows6_bounds (i + 2 ^ 12) h0; omega
          · have : r = i := by omega
            rwa [← this]
        · exact fun h' ↦ Or.inr ⟨i, h', rfl⟩
      by_cases hc : i ∈ Lvm6.Leaf.Asm.contRowsLeaf
      · have hcb : i + 2 ^ 12 ∈ contRowsB := hmem.mpr hc
        have hib := contRowsLeaf_bounds i hc
        simp only [hcb, hc, ↓reduceIte]
        rw [yOf_view 1 q hl' (by omega), show i + 2 ^ 12 - 1 = i - 1 + 2 ^ 12 * 1 by omega]
      · have hcb : i + 2 ^ 12 ∉ contRowsB := fun h' ↦ hc (hmem.mp h')
        simp only [hcb, hc, ↓reduceIte]
    · by_cases h17 : l < 17
      · simp only [h17, ↓reduceIte, msgB7, show ¬ (i + 2 ^ 12 < 4096) by omega,
          show i + 2 ^ 12 - 4096 = i by omega, Lvm.KG.ksMsg]
        by_cases hlt : i < 2560
        · rw [if_pos hlt, if_pos hlt, mOf_view 1 (unpackStack32 q32) (by omega) h17]
        · rw [if_neg hlt, if_neg hlt, xOf_view 1 (unpackStack32 q32) (show i - 2560 < 2 ^ 10 by omega) h17]
          have eIdx : 1024 + (i + 2 ^ 12 - 6656) = i - 2560 + 2 ^ 10 * 1 := by omega
          rw [eIdx]
      · simp only [h17, ↓reduceIte]

end Lvm6.NodeB
