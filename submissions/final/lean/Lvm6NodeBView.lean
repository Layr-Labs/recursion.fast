-- New for H6 (shape B): the per-copy view of a shape-B stack as a P17-shaped stack (`viewB t q`), and the sponge
-- relation of each view from shape B's (`sGood6_view`): half `t` of the κ_s = 14 batch is P17's κ_s = 13 sponge on
-- child `t`'s stream.
import Lvm6PhBSp

/-!
# The view of copy `t` (`viewB`)

`viewB t q` places shape B's blocks of copy `t` at `place17`'s offsets (`placeB` tight spare-slot packing):
`STREAM` (slot 33: words `n < 2^17` ← slot `streamSlotB t` = 15 or 16, the signature words `2^17 ≤ n < 2^17 + 2^16`
← word 32768 of lane 39's half `t`, `stB`; the rest reads `0`), `SP` (slots 34–35 ← active SP rows `+ 8192·t`:
seg 0 sub-slots `0..24`, seg 1 ← seg 4 sub-slots `100..124` = 12 rounds), `com` (slots 36–39 ← `comB t`: half-block `k`
of copy `t` at the lane selected by `comB`, half-block 15 reads `0`),
`Y` (slot 40 ← Y rows `+ 8192·t` at sub-slots `200..224`), counts (slot 41 ← `225·2^14 + 8192·t`), `X` (slot 42 ←
X rows `+ 1024·t` at sub-blocks `1824..1840`); zero elsewhere.

* `spOf_view_in`, `yOf_view`, `mOf_view`, `xOf_view`: the P17 sponge placements of the view are shape B's of half `t`.
* `inState_congr`, `view_sp_eq0`, `view_sp_eq1`: P17 segments 0 and 1 match Shape B segments 0 and 4 (round 12).
* **`sGood6_view`**: `SGoodB q → t < 2 → SP.SGood6 (viewB t q)`.
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters
open LeanVM.Protocol.KeccakGkr (RegionValid inState)
open Lvm6.SP Lvm6.SPB Lvm6.KsH

/-- Copies use trace slots 15 and 16. The signature prefixes use the free space
in lane 39, starting at word 32768 of each half. -/
def stB (t n : ℕ) : ℕ := if n < 2 ^ 17 then n + 2 ^ 18 * streamSlotB t else 157 * 2 ^ 15 + 2 ^ 16 * t + (n - 2 ^ 17)

def comRuns : Array (ℕ × ℕ × ℕ) :=
  #[
    (14, 18688, 18752), (13, 20128, 20160), (11, 20104, 20360), (11, 22784, 22792), (12, 22592, 22608),
    (13, 20192, 20224), (11, 21760, 21768), (8, 14820, 14821), (8, 23228, 23229), (9, 23136, 23138),
    (10, 22992, 22996), (12, 22624, 22640), (12, 20112, 20368), (11, 21776, 21784), (10, 14480, 14484),
    (9, 14760, 14762), (9, 23140, 23142), (11, 22800, 22808), (9, 23144, 23146), (8, 23230, 23231),
    (8, 14822, 14823), (9, 14764, 14766), (9, 23148, 23150), (11, 22816, 22824), (10, 23000, 23004),
    (9, 23152, 23154), (8, 14824, 14825), (8, 23232, 23233), (15, 17920, 18048), (14, 18816, 18880),
    (13, 20256, 20288), (11, 21792, 21800), (9, 14768, 14770), (9, 23156, 23158), (10, 23008, 23012),
    (12, 21120, 21136), (13, 20320, 20384), (13, 22272, 22304), (13, 20416, 20448), (12, 21152, 21168),
    (11, 21808, 21816), (11, 22832, 22840), (11, 21824, 21832), (9, 14772, 14774), (9, 23160, 23162),
    (10, 23016, 23020), (11, 21840, 21848), (9, 14776, 14778), (9, 23164, 23166), (10, 23024, 23028),
    (11, 21856, 21864), (11, 22848, 22856), (12, 21184, 21200), (12, 21216, 21232), (10, 14488, 14492),
    (10, 23032, 23036), (11, 22864, 22872), (12, 21248, 21264), (10, 14496, 14500), (9, 14780, 14782),
    (9, 23168, 23170), (10, 14504, 14508), (9, 14784, 14786), (9, 23172, 23174), (10, 14512, 14516),
    (9, 14788, 14790), (9, 23176, 23178), (10, 14520, 14524), (10, 23040, 23044), (12, 21280, 21296),
    (11, 21872, 21880), (9, 14792, 14794), (8, 14826, 14827), (8, 23234, 23235), (10, 23048, 23052),
    (11, 21888, 21896), (11, 22880, 22888), (14, 18944, 19008), (8, 14828, 14829), (8, 23236, 23237),
    (9, 23180, 23182), (10, 23056, 23060), (11, 21904, 21912), (10, 14528, 14532), (8, 14830, 14831),
    (8, 23238, 23239), (9, 23184, 23186), (11, 21920, 21928), (13, 22336, 22368), (14, 19072, 19136),
    (14, 19200, 19264), (13, 20480, 20512), (12, 21312, 21328), (10, 14536, 14540), (8, 14832, 14833),
    (8, 23240, 23241), (9, 23188, 23190), (11, 22896, 22904), (13, 20544, 20576), (12, 21344, 21360),
    (11, 21936, 21944), (10, 14544, 14548), (10, 23064, 23068), (12, 21376, 21392), (11, 21952, 21960),
    (10, 14552, 14556), (8, 14834, 14835), (8, 23242, 23243), (9, 23192, 23194), (12, 21408, 21424),
    (12, 22656, 22672), (11, 21968, 21976), (10, 14560, 14564), (8, 14836, 14837), (8, 23244, 23245),
    (9, 23196, 23198), (12, 21440, 21456), (13, 20608, 20640), (14, 19328, 19392), (14, 19456, 19520),
    (13, 20672, 20704), (11, 21984, 21992), (10, 14568, 14572), (10, 23072, 23076), (12, 22688, 22704),
    (11, 22000, 22008), (10, 14576, 14580), (10, 23080, 23084), (12, 21472, 21488), (13, 20736, 20768),
    (14, 19584, 19648), (15, 18176, 18304), (12, 21504, 21520), (9, 14796, 14798), (9, 23200, 23202),
    (10, 23088, 23092), (11, 22912, 22920), (13, 22400, 22432), (14, 22016, 22080), (11, 20096, 20352),
    (11, 22928, 22936), (12, 22720, 22736), (13, 22464, 22496), (14, 22144, 22208), (16, 14848, 15104),
    (16, 15872, 16128), (16, 16896, 17152), (16, 17408, 17664), (14, 19712, 19776), (13, 20800, 20832),
    (12, 21536, 21552), (10, 14584, 14588), (8, 14838, 14839), (8, 23246, 23247), (9, 23204, 23206),
    (10, 14728, 14732), (8, 14840, 14841), (8, 23248, 23249), (9, 23208, 23210), (12, 21568, 21584),
    (9, 14800, 14802), (8, 14842, 14843), (8, 23250, 23251), (10, 23096, 23100), (11, 22944, 22952),
    (12, 21600, 21616), (8, 14844, 14845), (8, 23252, 23253), (9, 23212, 23214), (10, 23104, 23108),
    (11, 22960, 22968), (11, 14416, 14424), (9, 14804, 14806), (9, 23216, 23218), (10, 14736, 14740),
    (11, 14432, 14440), (11, 22976, 22984), (13, 20864, 20896), (15, 18432, 18560), (11, 14448, 14456),
    (9, 14808, 14810), (8, 14846, 14847), (8, 23254, 23255), (10, 23112, 23116), (12, 21632, 21648),
    (13, 20928, 20960), (13, 20992, 21024), (12, 21664, 21680), (11, 14464, 14472), (10, 14744, 14748),
    (10, 23120, 23124), (14, 19840, 19904), (12, 21696, 21712), (9, 14812, 14814), (9, 23220, 23222),
    (9, 14816, 14818), (9, 23224, 23226), (10, 23128, 23132), (10, 14752, 14756), (13, 21056, 21088),
    (14, 19968, 20032), (12, 21728, 21744), (12, 22752, 22768), (13, 22528, 22560)]

def comPages : Array (ℕ × ℕ × ℕ) :=
  comRuns.foldl (fun pages run =>
    (List.range (2 ^ (run.1 - 8))).foldl (fun acc delta =>
      acc.push (run.1, run.2.1 + delta, run.2.2 + delta)) pages) #[]

def comPage (t page : ℕ) : ℕ :=
  let dest := (comPages.getD page (16, 0, 0)).2
  if t = 0 then dest.1 else dest.2

def comB (t word : ℕ) : ℕ := 2 ^ 8 * (comPage t (word / 2 ^ 8) % 2 ^ 15) + word % 2 ^ 8

/-- **Copy `t`'s view** at `place17`'s offsets. -/
def viewB (t : ℕ) (q : Stack) (w : ℕ) : K :=
  if 33 * 2 ^ 18 ≤ w ∧ w < 34 * 2 ^ 18 then
    (if w - 33 * 2 ^ 18 < 2 ^ 17 + 2 ^ 16 then q (stB t (w - 33 * 2 ^ 18)) else 0)
  else if 17 * 2 ^ 19 ≤ w ∧ w < 18 * 2 ^ 19 then
    let s := (w - 17 * 2 ^ 19) / 2 ^ 13
    q ((w - 17 * 2 ^ 19) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (if s < 25 then s else 75 + s))
  else if 9 * 2 ^ 20 ≤ w ∧ w < 10 * 2 ^ 20 then
    (if (w - 9 * 2 ^ 20) / 2 ^ 16 = 15 then 0 else q (comB t (w - 9 * 2 ^ 20)))
  else if 40 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 then
    q ((w - 40 * 2 ^ 18) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (200 + (w - 40 * 2 ^ 18) / 2 ^ 13))
  else if 41 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 + 8192 then q (w - 41 * 2 ^ 18 + (225 * 2 ^ 14 + 8192 * t))
  else if 42 * 2 ^ 18 ≤ w ∧ w < 43 * 2 ^ 18 then
    q ((w - 42 * 2 ^ 18) % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (1824 + (w - 42 * 2 ^ 18) / 2 ^ 10))
  else 0

theorem spOf_view_in (t : ℕ) (q : Stack) {w : ℕ} (hw : w < 25 * 2 ^ 13) :
    spOf (viewB t q) w = ksHalf 13 t (spOfB q) w := by
  unfold spOf viewB ksHalf spOfB
  have e : w + 2 ^ 19 * 17 - 17 * 2 ^ 19 = w := by omega
  have hs : w / 2 ^ 13 < 25 := by omega
  rw [if_neg (by omega), if_pos (by omega)]
  dsimp only
  rw [e, if_pos hs, show (2 : ℕ) ^ (13 + 1) = 2 ^ 14 from rfl]

theorem yOf_view (t : ℕ) (q : Stack) (l : ℕ) (hl : l < 25) {x : ℕ} (hx : x < 2 ^ 13) :
    yOf (viewB t q) l x = yOfB q l (x + 2 ^ 13 * t) := by
  unfold yOf viewB yOfB
  have e : x + 2 ^ 13 * (40 * 32 + l) - 40 * 2 ^ 18 = x + 2 ^ 13 * l := by omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), e,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hx,
    zero_add]

theorem mOf_view (t : ℕ) (q : Stack) {x l : ℕ} (hx : x < 7168) (hl : l < 17) :
    mOf (viewB t q) x l = mOfB q t x l := by
  unfold mOf viewB mOfB stB
  have e : 17 * x + l + 2 ^ 18 * 33 - 33 * 2 ^ 18 = 17 * x + l := by omega
  rw [if_pos (by omega), e, if_pos (by omega), if_pos (by omega)]

theorem xOf_view (t : ℕ) (q : Stack) {i l : ℕ} (hi : i < 2 ^ 10) (hl : l < 17) :
    xOf (viewB t q) i l = xOfB q (i + 2 ^ 10 * t) l := by
  unfold xOf viewB xOfB
  have e : i + 2 ^ 10 * (42 * 2 ^ 8 + l) - 42 * 2 ^ 18 = i + 2 ^ 10 * l := by omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ (by norm_num),
    Nat.div_eq_of_lt hi, zero_add]

/-! ## The sponge predicates read only their domain -/

theorem inState_congr {h : ℕ} {col col' : ℕ → K} (m x : ℕ)
    (hc : ∀ l < 25, col (x + 2 ^ h * (25 * m + l)) = col' (x + 2 ^ h * (25 * m + l))) :
    inState h col m x = inState h col' m x := by
  unfold inState
  congr 1
  funext l
  rw [hc l l.2]

/-- `ksHalf` of the batch's permutation inputs at any segment. -/
theorem inState_halfM (hh t : ℕ) (col : ℕ → K) (m : ℕ) {x : ℕ} (hx : x < 2 ^ hh) :
    inState hh (ksHalf hh t col) m x = inState (hh + 1) col m (x + 2 ^ hh * t) := by
  unfold inState
  congr 1
  funext l
  unfold ksHalf
  have hp : 0 < 2 ^ hh := Nat.two_pow_pos hh
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]

/-! ## The view's sponge relation -/

theorem view_sp_eq0 (t : ℕ) (q : Stack) (x : ℕ) (hx : x < 2 ^ 13) :
    inState 13 (spOf (viewB t q)) 0 x = inState 13 (ksHalf 13 t (spOfB q)) 0 x :=
  inState_congr 0 x fun l hl ↦ spOf_view_in t q (w := x + 2 ^ 13 * (25 * 0 + l)) (by omega)

theorem view_sp_eq1 (t : ℕ) (q : Stack) (x : ℕ) (hx : x < 2 ^ 13) :
    inState 13 (spOf (viewB t q)) 1 x = inState 14 (spOfB q) 4 (x + 2 ^ 13 * t) := by
  unfold inState
  refine congrArg Vector.ofFn (funext fun l ↦ ?_)
  have hl : l.1 < 25 := l.2
  unfold spOf viewB spOfB
  have e : x + 2 ^ 13 * (25 * 1 + l.1) + 2 ^ 19 * 17 - 17 * 2 ^ 19 = x + 2 ^ 13 * (25 + l.1) := by omega
  rw [if_neg (by omega), if_pos (by omega)]
  dsimp only
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2 ^ 13), Nat.div_eq_of_lt hx, zero_add,
    if_neg (by omega), show 75 + (25 + l.1) = 25 * 4 + l.1 by omega]

/-- **The sponge relation of each copy's view.** -/
theorem sGood6_view {q : Stack} (H : SGoodB q) {t : ℕ} (ht : t < 2) : SGood6 (viewB t q) := by
  obtain ⟨hrv, hout, hlink⟩ := H
  have hout' := outRel_half 13 25 (spOfB q) (yOfB q) hout t ht
  have hlink' := spongeLink_half 13 10 (by norm_num) contRows6 contRows6_bounds (spOfB q)
    (fun i l ↦ yOfB q l i) (mOfB q) (xOfB q) hlink t ht
  refine ⟨fun x hx ↦ ?_, fun l hl x hx ↦ ?_, fun i hi l hl ↦ ?_⟩
  · rw [view_sp_eq1 t q x hx, view_sp_eq0 t q x hx, inState_halfM 13 t (spOfB q) 0 hx]
    exact KB.RegionValidB_half hrv (by rw [pow_succ]; interval_cases t <;> omega)
  · rw [yOf_view t q l hl hx, view_sp_eq0 t q x hx]
    exact hout' l hl x hx
  · have e := hlink' i hi l hl
    have hks : spOf (viewB t q) (i + 2 ^ 13 * l) = ksHalf 13 t (spOfB q) (i + 2 ^ 13 * l) :=
      spOf_view_in t q (by omega)
    rw [hks, e]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hm : i ∈ contRows6
      · have h1 := (contRows6_bounds i hm).1
        rw [if_pos hm, if_pos hm, yHalf]
        show yOfB q l (i - 1 + 2 ^ 13 * t) = yOf (viewB t q) l (i - 1)
        rw [yOf_view t q l hl (by omega)]
      · rw [if_neg hm, if_neg hm]
    · split_ifs with h17
      · unfold Lvm.KG.ksMsg
        rw [ksSplit_eq]
        split_ifs with hi'
        · rw [mOf_view t q hi' h17]
        · rw [xHalf, xOf_view t q (by omega) h17]
      · rfl

end Lvm6.NodeB
