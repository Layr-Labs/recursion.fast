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

/-- Page map (128-word pages, 340 runs). Each triple gives log width, then destination pages for the two copies:
lanes 29, 31, 33-42 and lane 28's spare ranges. The runs on lanes 43-45 carry
no referenced word. The region and hot-read guards validate the expanded map. -/
def comRuns : Array (ℕ × ℕ × ℕ) :=
  let runs := "13 37376 37504,12 37440 37568,11 37472 37600,10 37488 37616,9 37496 37624,8 37500 37628,8 45324 45356,13 40256 40320,10 40208 40720,9 40216 40728,9 45320 45352,11 45568 45584,12 45184 45216,13 40384 40448,10 29456 29504,9 29464 29512,9 46432 46436,7 44544 44608,7 43889 43891,8 46456 46458,9 46272 46276,10 45984 45992,12 45248 45280,12 40224 40736,11 29520 29536,10 43408 43416,8 43760 43764,7 44546 44610,7 43763 43767,9 46280 46284,11 45600 45616,9 46288 46292,8 46460 46462,7 44606 44670,7 43893 43895,7 46532 46533,7 43924 43925,7 43926 43927,7 46534 46535,9 46296 46300,11 45632 45648,10 46000 46008,9 46304 46308,7 46540 46541,7 43897 43899,8 46464 46466,15 35840 36096,14 37632 37760,13 40512 40576,9 29552 29568,9 46440 46444,10 44592 44656,9 46256 46264,9 46312 46316,10 46016 46024,12 42240 42272,9 40640 40768,8 44604 44668,7 46064 46072,7 40647 40775,10 45664 45680,11 44576 44640,12 40672 40800,7 43888 43890,7 44545 44609,7 43762 43766,7 44547 44611,9 44548 44612,10 44552 44616,11 44560 44624,11 40656 40784,10 29560 29576,9 39688 39816,8 40644 40772,7 43892 43894,7 44607 44671,13 40832 40896,12 42304 42336,11 29584 29600,10 40648 40776,10 45672 45688,11 29616 29632,9 43776 43780,9 46320 46324,10 46032 46040,11 29648 29664,7 43928 43929,7 46536 46537,7 43930 43931,7 46538 46539,9 46328 46332,10 46048 46056,11 29680 43008,8 42372 42404,8 45698 45714,9 45700 45716,10 45704 45720,11 43024 43040,10 43424 43432,9 43784 43788,7 43932 43933,7 43896 43898,8 43556 43564,8 42368 42400,7 46066 46074,7 42371 42403,8 45696 45712,7 46068 46076,7 42375 42407,10 45312 45344,11 42384 42416,10 43440 43448,7 40646 40774,7 46065 46073,7 42370 42402,7 46067 46075,7 42374 42406,7 46069 46077,7 43802 43806,7 46071 46079,9 43744 43752,8 42708 42740,7 42462 42494,7 45735 45751,10 45736 45752,11 43056 43072,10 43456 43464,9 43792 43796,7 43934 43935,7 43558 43566,8 40204 40716,10 43472 43480,8 43800 43804,7 46070 46078,7 43803 43807,9 46336 46340,10 43488 43496,9 43808 43812,9 46344 46348,7 43936 43937,7 46544 46545,7 43938 43939,7 46546 46547,7 43940 43941,7 46548 46549,7 43942 43943,7 46550 46551,7 43944 43945,7 46552 46553,7 43946 43947,7 46554 46555,9 46352 46356,10 43504 43512,10 46080 46088,11 42432 42464,10 42448 42480,9 42456 42488,8 42460 42492,7 45734 45750,7 42463 42495,11 43088 43104,9 43816 43820,7 43948 43949,7 46556 46557,8 46476 46478,10 46096 46104,11 43120 43136,11 45760 45776,14 37888 38016,8 43900 43902,8 46480 46482,9 46360 46364,10 46112 46120,11 43152 43168,10 43520 43528,7 43950 43951,7 46558 46559,8 46484 46486,9 46368 46372,11 43184 43200,13 44672 44736,14 38144 38272,14 38400 38528,13 40960 41024,12 42496 42528,10 43536 43544,7 43952 43953,7 42706 42738,8 46488 46490,9 46376 46380,11 45792 45808,13 41088 41152,12 42560 42592,11 43216 43232,9 43552 43560,8 46468 46470,7 46542 46543,7 43559 43567,10 46128 46136,12 42624 42656,11 43248 43264,10 43568 43576,8 43904 43906,8 39692 39820,8 43748 43756,8 46386 46390,11 42688 42720,8 42704 42736,7 46560 46561,7 42707 42739,8 45732 45748,8 42710 42742,10 46240 46248,10 42376 42408,9 40220 40732,8 37502 37630,8 45326 45358,11 45328 45360,8 43908 43910,8 46496 46498,9 43824 43828,10 43584 43592,10 43600 43608,7 43954 43955,7 46562 46563,8 46500 46502,9 46392 46396,12 42752 42784,13 41216 41280,14 38656 38784,14 38912 39040,13 41344 41408,11 43280 43296,10 43616 43624,10 46144 46152,12 45376 45408,8 43912 43914,8 46504 46506,7 46564 46565,7 43956 43957,8 43916 43918,10 43632 43640,10 43648 43656,10 46160 46168,12 42816 42848,13 41472 41536,14 39168 39296,15 36352 36608,12 42880 42912,9 43832 43836,9 46400 46404,10 46176 46184,11 45824 45840,13 44800 44864,14 44032 44160,10 40192 40704,9 40200 40712,8 46472 46474,8 40206 40718,11 45856 45872,12 45440 45472,13 44928 44992,14 44288 44416,16 29696 30208,16 31744 32256,16 33792 34304,16 34816 35328,14 39424 39552,13 41600 41664,12 42944 42976,10 43664 43672,7 43958 43959,7 46566 46567,8 46508 46510,9 46408 46412,10 43680 43688,7 43960 43961,7 46568 46569,8 46512 46514,9 46416 46420,12 28832 28864,9 43840 43844,8 43920 43922,8 46516 46518,10 46192 46200,11 45888 45904,12 28896 28928,7 43962 43963,7 46570 46571,8 46520 46522,9 46424 46428,10 46208 46216,11 45920 45936,11 43312 43328,9 43848 43852,9 29468 29516,10 43696 43704,9 43856 43860,7 43964 43965,7 46572 46573,8 46524 46526,10 43712 43720,11 45952 45968,13 41728 41792,15 36864 37120,11 43344 43360,9 43864 43868,7 43966 43967,7 46574 46575,8 46528 46530,10 46224 46232,12 28960 28992,13 41856 41920,13 41984 42048,12 29024 29056,11 43376 43392,10 43728 43736,10 42712 42744,10 39680 39808,9 44600 44664,8 46492 46494,8 39694 39822,11 39696 39824,12 39712 39840,13 39744 39872,12 29088 29120,9 43872 43876,9 29556 29572,9 43880 43884,9 46448 46452,9 43768 43772,9 46260 46268,9 45728 45744,8 46384 46388,8 43750 43758,13 42112 42176,14 39936 40064,12 29152 29472,12 45504 45536,13 45056 45120"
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
