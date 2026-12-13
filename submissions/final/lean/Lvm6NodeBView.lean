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

/-- Page map (128-word pages, 250 runs). Each triple gives log width, then destination pages for the two copies:
lanes 29, 31, 33-41, lane 28's spare ranges and both trace-lane tails from page 544; the runs on lanes 42-45 carry
no referenced word. The region and hot-read guards validate the expanded map. -/
def comRuns : Array (ℕ × ℕ × ℕ) :=
  let runs := "13 37376 37504,12 37440 37568,11 37472 37600,10 37488 37616,9 37496 37624,8 37500 37628,8 44300 44332,13 40256 40320,10 40208 40720,9 40216 40728,9 44296 44328,11 44544 44560,12 44160 44192,13 40384 40448,10 29456 29504,9 29464 29512,9 45408 45412,7 43520 43584,7 33713 33715,8 45432 45434,9 45248 45252,10 44960 44968,12 44224 44256,12 40224 40736,11 29520 29536,10 31664 31672,8 33584 33588,7 43522 43586,7 33587 33591,9 45256 45260,11 44576 44592,9 45264 45268,8 45436 45438,7 43582 43646,7 33717 33719,7 45508 45509,7 33748 33749,7 33750 33751,7 45510 45511,9 45272 45276,11 44608 44624,10 44976 44984,9 45280 45284,7 45516 45517,7 33721 33723,8 45440 45442,15 35840 36096,14 37632 37760,13 40512 40576,9 29552 29568,9 45416 45420,10 43568 43632,9 45232 45240,9 45288 45292,10 44992 45000,12 42240 42272,9 40640 40768,8 43580 43644,7 45040 45048,7 40647 40775,10 44640 44656,11 43552 43616,12 40672 40800,7 33712 33714,7 43521 43585,7 33586 33590,7 43523 43587,9 43524 43588,10 43528 43592,11 43536 43600,11 40656 40784,10 29560 29576,9 39688 39816,8 40644 40772,7 33716 33718,7 43583 43647,13 40832 40896,12 42304 42336,11 29584 29600,10 40648 40776,10 44648 44664,11 29616 29632,9 33600 33604,9 45296 45300,10 45008 45016,11 29648 29664,7 33752 33753,7 45512 45513,7 33754 33755,7 45514 45515,9 45304 45308,10 45024 45032,11 29680 31264,8 42372 42404,8 44674 44690,9 44676 44692,10 44680 44696,11 31280 31296,10 31680 31688,9 33608 33612,7 33756 33757,7 33720 33722,8 33380 33388,8 42368 42400,7 45042 45050,7 42371 42403,8 44672 44688,7 45044 45052,7 42375 42407,10 44288 44320,11 42384 42416,10 31696 31704,7 40646 40774,7 45041 45049,7 42370 42402,7 45043 45051,7 42374 42406,7 45045 45053,7 33626 33630,7 45047 45055,9 33568 33576,8 42708 42740,7 42462 42494,7 44711 44727,10 44712 44728,11 31312 31328,10 31712 31720,9 33616 33620,7 33758 33759,7 33382 33390,8 40204 40716,10 31728 31736,8 33624 33628,7 45046 45054,7 33627 33631,9 45312 45316,10 33312 33320,9 33632 33636,9 45320 45324,7 33760 33761,7 45520 45521,7 33762 33763,7 45522 45523,7 33764 33765,7 45524 45525,7 33766 33767,7 45526 45527,7 33768 33769,7 45528 45529,7 33770 33771,7 45530 45531,9 45328 45332,10 33328 33336,10 45056 45064,11 42432 42464,10 42448 42480,9 42456 42488,8 42460 42492,7 44710 44726,7 42463 42495,11 31344 31360,9 33640 33644,7 33772 33773,7 45532 45533,8 45452 45454,10 45072 45080,11 31376 31392,11 44736 44752,14 37888 38016,8 33724 33726,8 45456 45458,9 45336 45340,10 45088 45096,11 31408 31424,10 33344 33352,7 33774 33775,7 45534 45535,8 45460 45462,9 45344 45348,11 31440 31456,13 43648 43712,14 38144 38272,14 38400 38528,13 40960 41024,12 42496 42528,10 33360 33368,7 33776 33777,7 42706 42738,8 45464 45466,9 45352 45356,11 44768 44784,13 41088 41152,12 42560 42592,11 31472 31488,9 33376 33384,8 45444 45446,7 45518 45519,7 33383 33391,10 45104 45112,12 42624 42656,11 31504 31520,10 33392 33400,8 33728 33730,8 39692 39820,8 33572 33580,8 45362 45366,11 42688 42720,8 42704 42736,7 45536 45537,7 42707 42739,8 44708 44724,8 42710 42742,10 45216 45224,10 42376 42408,9 40220 40732,8 37502 37630,8 44302 44334,11 44304 44336,8 33732 33734,8 45472 45474,9 33648 33652,10 33408 33416,10 33424 33432,7 33778 33779,7 45538 45539,8 45476 45478,9 45368 45372,12 42752 42784,13 41216 41280,14 38656 38784,14 38912 39040,13 41344 41408,11 31536 31552,10 33440 33448,10 45120 45128,12 44352 44384,8 33736 33738,8 45480 45482,7 45540 45541,7 33780 33781,8 33740 33742,10 33456 33464,10 33472 33480,10 45136 45144,12 42816 42848,13 41472 41536,14 39168 39296,15 36352 36608,12 42880 42912,9 33656 33660,9 45376 45380,10 45152 45160,11 44800 44816,13 43776 43840,14 43008 43136,10 40192 40704,9 40200 40712,8 45448 45450,8 40206 40718,11 44832 44848,12 44416 44448,13 43904 43968,14 43264 43392,16 29696 30208,16 31744 32256,16 33792 34304,16 34816 35328,14 39424 39552,13 41600 41664,12 42944 42976,10 33488 33496,7 33782 33783,7 45542 45543,8 45484 45486,9 45384 45388,10 33504 33512,7 33784 33785,7 45544 45545,8 45488 45490,9 45392 45396,12 28832 28864,9 33664 33668,8 33744 33746,8 45492 45494,10 45168 45176,11 44864 44880,12 28896 28928,7 33786 33787,7 45546 45547,8 45496 45498,9 45400 45404,10 45184 45192,11 44896 44912,11 31568 31584,9 33672 33676,9 29468 29516,10 33520 33528,9 33680 33684,7 33788 33789,7 45548 45549,8 45500 45502,10 33536 33544,11 44928 44944,13 41728 41792,15 36864 37120,11 31600 31616,9 33688 33692,7 33790 33791,7 45550 45551,8 45504 45506,10 45200 45208,12 28960 28992,13 41856 41920,13 41984 42048,12 29024 29056,11 31632 31648,10 33552 33560,10 42712 42744,10 39680 39808,9 43576 43640,8 45468 45470,8 39694 39822,11 39696 39824,12 39712 39840,13 39744 39872,12 29088 29120,9 33696 33700,9 29556 29572,9 33704 33708,9 45424 45428,9 33592 33596,9 45236 45244,9 44704 44720,8 45360 45364,8 33574 33582,13 42112 42176,14 39936 40064,12 29152 29472,12 44480 44512,13 44032 44096"
  ((runs.splitOn ",").filterMap fun e =>
    match (e.splitOn " ").map String.toNat! with
    | [w, a, b] => some (w, a, b)
    | _ => none).toArray

def comPages : Array (ℕ × ℕ × ℕ) :=
  comRuns.foldl (fun pages run =>
    (List.range (2 ^ (run.1 - 7))).foldl (fun acc delta =>
      acc.push (run.1, run.2.1 + delta, run.2.2 + delta)) pages) #[]

def comPage (t page : ℕ) : ℕ :=
  let dest := (comPages.getD page (16, 0, 0)).2
  if t = 0 then dest.1 else dest.2

def comB (t word : ℕ) : ℕ := 2 ^ 7 * (comPage t (word / 2 ^ 7) % 2 ^ 16) + word % 2 ^ 7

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
