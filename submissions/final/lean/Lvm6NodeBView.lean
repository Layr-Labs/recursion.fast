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

/-- Page map (128-word pages, 391 runs). Each triple gives log width, then destination pages for the two copies:
lanes 29, 31, 33-42 and lane 28's spare ranges. The runs on lanes 43-45 carry
no referenced word. The region and hot-read guards validate the expanded map. -/
def comRuns : Array (ℕ × ℕ × ℕ) :=
  let runs := "14 38912 39424,13 41216 41728,7 40190 40222,7 46300 46316,7 40254 40318,7 46332 46380,7 40446 40702,7 46396 46428,7 40734 40766,7 46444 46460,7 40830 40958,7 46492 46508,7 41214 41342,7 46524 46540,7 41470 41726,7 46556 46572,7 41854 41982,7 44414 44478,7 42230 42238,7 44542 44734,7 42358 42366,7 44766 44798,7 42486 42494,7 44894 44926,7 42742 42746,7 44990 45022,7 42750 42870,7 45054 45246,7 42874 42878,7 45278 45310,7 42986 42990,7 45406 45438,7 42998 43002,7 45502 45534,7 43006 43242,7 45566 45758,7 43246 43254,7 45790 45822,7 43258 43262,7 45918 45950,7 43370 43374,7 46014 46046,7 43382 43386,7 46078 46174,7 43390 43498,7 46190 46206,7 43502 43510,7 46254 46270,7 43514 43518,7 46302 46318,7 43626 43630,7 46334 46382,7 43638 43642,7 46398 46430,7 43646 43754,7 46442 46446,7 43758 43766,7 46458 46462,7 43770 43774,7 46490 46494,7 43882 43886,7 46506 46510,7 43894 43898,7 46522 46526,7 43902 43946,7 46538 46542,7 43950 43958,7 46554 46558,7 43962 43966,7 46570 46574,7 40191 40223,7 44415 44479,7 40255 40319,7 44543 44735,7 40447 40703,7 44767 44799,7 40735 40767,7 44895 44927,8 42744 42872,7 40831 40959,7 44991 45023,11 28896 29152,12 28864 29120,10 42976 43232,8 42984 43000,8 46440 46456,9 44408 44472,11 44736 44864,12 44416 44672,8 43240 43256,7 41215 41343,7 45055 45247,8 43368 43384,7 41471 41727,7 45279 45311,8 43496 43512,7 41855 41983,7 45407 45439,8 43624 43640,7 42231 42239,7 45503 45535,8 43752 43768,7 42359 42367,7 45567 45759,8 43880 43896,7 42487 42495,7 45791 45823,8 43944 43960,7 42743 42747,7 45919 45951,8 28924 29180,7 42751 42871,7 46015 46047,8 29468 29500,7 42875 42879,7 46079 46175,8 29564 29692,7 42987 42991,7 46191 46207,8 36348 36860,7 42999 43003,7 46255 46271,8 37372 37884,7 43007 43243,7 46301 46303,8 38396 38908,7 43247 43255,7 46317 46319,8 39164 39420,7 43259 43263,7 46333 46335,8 39676 39932,7 43371 43375,7 46381 46383,8 40188 40220,7 43383 43387,7 46397 46399,8 40252 40316,7 43391 43499,7 46429 46431,8 40444 40700,7 43503 43511,7 46443 46445,8 40732 40764,7 43515 43519,7 46447 46459,8 40828 40956,7 43627 43631,7 46461 46463,8 41212 41340,7 43639 43643,7 46491 46493,8 41468 41724,7 43647 43755,7 46495 46507,8 41852 41980,7 43759 43767,7 46509 46511,8 42228 42236,7 43771 43775,7 46523 46525,8 42356 42364,7 43883 43887,7 46527 46539,8 42484 42492,7 43895 43899,7 46541 46543,8 42740 42748,7 43903 43947,7 46555 46557,8 42868 42876,7 43951 43959,7 46559 46571,8 42988 42996,7 43963 43967,7 46573 46575,9 42224 42352,10 43360 43488,15 35840 36352,13 42240 42752,10 43616 43744,10 46176 46240,11 44992 45248,12 29504 29632,10 43872 43936,10 46304 46368,11 45376 45504,12 36288 36800,10 28912 29168,10 46432 46496,11 45760 45888,12 44928 45184,12 37312 37824,10 29456 29488,10 46528 44272,11 46016 46144,13 43264 43520,13 29056 29568,11 29472 29536,10 29552 29680,9 42480 42736,9 44536 44728,11 29664 36320,9 42864 42992,9 44760 44792,10 44400 44464,11 36832 37344,9 43248 43376,9 44888 44920,10 44528 44720,10 36336 36848,9 43504 43632,9 44984 45016,11 46272 46400,12 38336 38848,10 37360 37872,8 43004 43244,8 46488 46504,9 43760 43888,8 43252 43260,8 46520 46536,9 43952 28920,8 43372 43380,8 46552 46568,9 45048 45240,12 39104 39360,10 38384 38896,10 44752 44784,11 46464 44256,12 39616 39872,8 43388 43500,8 44412 44476,9 45272 45304,10 44880 44912,11 44384 44448,14 40960 41472,8 43508 43516,8 44540 44732,9 45400 45432,10 44976 45008,11 37856 38368,12 45440 45696,13 36224 36736,13 37248 37760,8 43628 43636,8 44764 44796,9 45496 45528,10 45040 45232,11 38880 39136,10 39152 39408,8 43644 43756,8 44892 44924,9 45560 45752,11 39392 39648,14 41984 42496,14 43008 28928,13 38272 38784,12 40128 40256,9 29176 29464,9 45784 45816,10 45264 45296,11 44512 44704,13 39040 39296,12 40384 40640,11 39904 40160,9 29496 29560,9 45912 45944,10 45392 45424,13 39552 39808,11 40224 40288,11 44768 44896,11 40416 40672,9 29688 36344,8 43764 43772,8 44988 45020,10 45488 45520,8 43884 43892,8 45052 45244,9 36856 37368,10 39664 39920,10 40176 40208,8 43900 43948,8 45276 45308,9 46008 46040,12 40768 40896,13 40064 40320,14 36096 36608,14 37120 37632,13 40576 40832,11 40736 40800,10 40240 40304,10 45552 45744,12 45952 46208,8 43956 43964,8 45404 45436,9 37880 38392,10 40432 40688,10 40720 40752,10 45776 45808,12 41152 41280,13 41088 41344,14 38144 38656,15 36864 37376,12 41408 41664,9 38904 39160,9 46072 46168,10 45904 45936,11 44960 45024,13 44288 44800,14 44032 44544,11 40192 40704,11 45216 45280,12 46336 44224,13 45312 45824,14 45056 45568,16 29696 30208,16 31744 32256,16 33792 34304,16 34816 35328,14 39168 39680,13 41600 41856,12 41792 41920,9 39416 39672,8 28926 29182,8 45500 45532,10 46000 46032,8 29470 29502,8 45564 45756,9 39928 40184,10 46064 46160,12 42176 42304,9 40216 40248,8 29566 29694,8 45788 45820,10 46192 46256,11 45408 45472,12 42432 42688,8 36350 36862,8 45916 45948,9 46184 46200,10 46288 46320,11 45536 45728,11 40928 41184,10 40816 40944,9 40312 40440,8 37374 37886,8 46012 46044,9 40696 40728,8 38398 38910,8 46076 46172,9 40760 40824,9 46248 46264,11 45792 45920,13 42112 42368,15 37888 38400,12 42816 42944,11 41312 41440,9 40952 41208,8 39166 39422,8 46188 46204,10 46384 46416,13 42624 42880,14 39936 40448,11 41696 41824,10 41200 41328,10 46448 46480,12 43200 43328,13 43136 43392,12 43456 43584,11 41952 42208,9 41336 41464,9 46296 46312,9 41720 41848,9 46328 46376,10 46512 46544,10 41456 41712,11 42336 42464,12 43712 43840,12 43904 28832,8 39678 39934,8 46252 46268,9 41976 42232,10 41840 41968,11 42720 42848,13 43648 43776,9 42360 42488,9 46392 46424,10 46560 44280,11 45984 46048,12 44352 44480,13 46080 44160"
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
