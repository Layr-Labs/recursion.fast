-- New for every H(0) (Δ6 step 3, route D): `SmallCapsWordMap` at H(0): the H(0) openings' word groups start 920
-- lanes earlier (`groupBaseH`), so `physicalWordH`, `canonicalWordsH`, `logicalMemH` and their facts over
-- `planP17H`, `signedPlanH`, `toSignedH`.
import SmallCapsWordMap
import SmallCapsMapH

/-!
# The H(0) word map (`physicalWordH`, `canonicalWordsH`)

A copy of `SmallCapsWordMap` from `rawLanesChecked` on, at H(0):

* `o0 o1 o2`, `opensTabP17`, `planP17`, `signedPlan`, `toSigned`, `semanticTrace` become `o0H o1H o2H`,
  `opensTabP17H`, `planP17H`, `signedPlanH`, `toSignedH`, `semanticTraceH`;
* `groupBase`'s lanes 16,668, 33,825, 44,875 (at `i0` 992, 2,207, 2,896) become **`groupBaseH`**'s 15,748, 32,905,
  43,955 (at `i0` 946, 2,161, 2,850): the H(0) plan is 46 entries (920 lanes) shorter before the first opening;
* the stream bound 51,352 words (`hashedLen6 signedPlan / 8`) becomes 50,432 (`signedGeometryH / 8`);
* the kernel facts are re-checked at H(0) (`rawLanesCheckedH`, `outsideOffsetsCheckedH`, `groupBaseH_correct`,
  `rawGroupEndH`, the first entry of `rawWordsAtH_succ`);
* the generic pieces (`rowStride`, `rawStart`, `checkRawLanes`, `checkRawLanes_at`, `wordsAt`, `entry_window`,
  `entryWords_eq`) are the leader's and are not copied. `canonicalEntriesH` is `SmallCapsEntryView`'s
  `canonicalEntries` at H(0).

Controls: `Lvm6ControlsWordMapH`.
-/

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6 Lvm6.Q Multiproof.Plan

/-- **The H(0) openings' raw lanes are row-major groups** (`rawLanesChecked` at H(0)). -/
theorem rawLanesCheckedH : opensTabP17H.all (checkRawLanes planP17H) = true := by
  decide +kernel

/-- Whether H(0) plan index `i` lies outside the three H(0) openings. -/
def outsideOpeningsH (i : Nat) : Bool := !(decide (inside o0H i) || decide (inside o1H i) || decide (inside o2H i))

/-- An index with its plan and signed-plan byte offsets: outside the H(0) openings the two agree. -/
def outsideOffsetH (n : Nat × Nat × Nat) : Bool :=
  !outsideOpeningsH n.1 || n.2.1 == n.2.2

/-- Every H(0) plan index outside the openings has the same byte offset in the plan and the signed plan. -/
noncomputable def outsideOffsetsAgreeH : Bool :=
  (List.zipWith (fun n pair => (n, pair)) (List.range (planP17H.length+1))
    ((offsL planP17H 1).zip (offsL signedPlanH 1))).all outsideOffsetH

/-- **Outside the H(0) openings the offsets agree** (`outsideOffsetsChecked` at H(0)). -/
theorem outsideOffsetsCheckedH : outsideOffsetsAgreeH = true := by
  decide +kernel

private theorem offsets_lengthH (P : List PE6) (start : Nat) :
    (offsL P start).length = P.length + 1 := by
  induction P generalizing start with
  | nil => rfl
  | cons a rest ih => simp [offsL, ih]

/-- **Outside the H(0) openings, plan and signed plan agree on the byte offset** (`outsideOffset_agree` at H(0)). -/
theorem outsideOffset_agreeH {i : Nat} (hi : i ≤ planP17H.length)
    (outside : ∀ o ∈ opensTabP17H, ¬inside o i) :
    bOff6 planP17H i = bOff6 signedPlanH i := by
  have hs : i ≤ signedPlanH.length := by rwa [signedCountH, ← rawCountH]
  have h₁ : i < (offsL planP17H 1).length := by rw [offsets_lengthH]; omega
  have h₂ : i < (offsL signedPlanH 1).length := by rw [offsets_lengthH]; omega
  let a := (offsL planP17H 1)[i]'h₁
  let b := (offsL signedPlanH 1)[i]'h₂
  have get : (List.range (planP17H.length+1))[i]? = some i := List.getElem?_range (by omega)
  have hz : ((offsL planP17H 1).zip (offsL signedPlanH 1))[i]? = some (a,b) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂⟩
  have zipped : (List.zipWith (fun n pair => (n, pair)) (List.range (planP17H.length+1))
      ((offsL planP17H 1).zip (offsL signedPlanH 1)))[i]? = some (i,a,b) := by
    rw [List.getElem?_zipWith, get, hz]
  have checked := List.all_eq_true.mp outsideOffsetsCheckedH _ (List.mem_of_getElem? zipped)
  simp only [opensConcreteH] at outside
  have h0 : ¬inside o0H i := outside o0H (by simp)
  have h1 : ¬inside o1H i := outside o1H (by simp)
  have h2 : ¬inside o2H i := outside o2H (by simp)
  simp [outsideOffsetH, outsideOpeningsH, h0, h1, h2] at checked
  have getOff (p : List PE6) (hp : i ≤ p.length) :
      (offsL p 1).getD i 0 = bOff6 p i := by
    have e := offsL_getD p 1 i
    rwa [Nat.min_eq_left hp] at e
  rw [← getOff _ hi, ← getOff _ hs, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]
  exact checked

/-- **The first lane of an H(0) opening's word group**: the leader's `groupBase` lanes minus 920, keyed by the
H(0) openings' first entries 946, 2,161, 2,850. -/
def groupBaseH (o : Open6Q) : Nat :=
  if o.i0 = 1007 then 14301 else if o.i0 = 1755 then 24509 else 31923

/-- **`groupBaseH` is the opening's first lane** in the H(0) plan and signed plan (`groupBase_correct` at H(0)). -/
theorem groupBaseH_correct {o : Open6Q} (ho : o ∈ opensTabP17H) :
    eLane6 planP17H o.i0 = groupBaseH o ∧ eLane6 signedPlanH o.i0 = groupBaseH o := by
  simp only [opensConcreteH, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> decide +kernel

/-- **An H(0) group's row-major word `j` sent to its layer-major word** (`mapGroupWord` at `groupBaseH`). -/
def mapGroupWordH (o : Open6Q) (j : Nat) : Nat :=
  let base := groupBaseH o
  let r := (j-base)/rowStride o
  let slot := (j-base)%rowStride o
  let head := 5+o.row/8
  if slot < head then base+r*head+slot
  else
    let level := (slot-head)/13
    let word := (slot-head)%13
    base+o.t*head+(level*o.t+r)*13+word

/-- **Word `j` lies in the H(0) opening `o`'s word group.** -/
def groupContainsH (o : Open6Q) (j : Nat) : Prop :=
  groupBaseH o ≤ j ∧ j < groupBaseH o + o.t*rowStride o

instance groupContainsHDec (o : Open6Q) (j : Nat) : Decidable (groupContainsH o j) := by
  unfold groupContainsH
  infer_instance

/-- **The H(0) child's physical word of logical word `j`**: inside an H(0) opening's group, its layer-major word;
elsewhere `j` (`physicalWord` at H(0)). -/
def physicalWordH (j : Nat) : Nat :=
  if groupContainsH o0H j then mapGroupWordH o0H j
  else if groupContainsH o1H j then mapGroupWordH o1H j
  else if groupContainsH o2H j then mapGroupWordH o2H j
  else j

theorem physicalWordH_at {o : Open6Q} (ho : o ∈ opensTabP17H) {j : Nat}
    (h : groupContainsH o j) : physicalWordH j = mapGroupWordH o j := by
  simp only [opensConcreteH, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simp [physicalWordH, h]
  · have h0 : ¬groupContainsH o0H j := by
      unfold groupContainsH o1H groupBaseH rowStride at h
      unfold groupContainsH o0H groupBaseH rowStride
      norm_num at h ⊢
      omega
    simp [physicalWordH, h0, h]
  · have h0 : ¬groupContainsH o0H j := by
      unfold groupContainsH o2H groupBaseH rowStride at h
      unfold groupContainsH o0H groupBaseH rowStride
      norm_num at h ⊢
      omega
    have h1 : ¬groupContainsH o1H j := by
      unfold groupContainsH o2H groupBaseH rowStride at h
      unfold groupContainsH o1H groupBaseH rowStride
      norm_num at h ⊢
      omega
    simp [physicalWordH, h0, h1, h]

theorem rowWordBoundH (o : Open6Q) {row intra : Nat}
    (hr : row < o.t) (hi : intra < rowStride o) :
    groupContainsH o (groupBaseH o + row*rowStride o + intra) := by
  unfold groupContainsH
  have e := Nat.mul_le_mul_right (rowStride o) (show row+1 ≤ o.t by omega)
  rw [Nat.add_mul, Nat.one_mul] at e
  omega

theorem groupWord_leafH {o : Open6Q} (ho : o ∈ opensTabP17H) {row j : Nat} (hr : row < o.t)
    (hj : j < 5 + o.row/8) :
    physicalWordH (rawStart (groupBaseH o) o row 0+j) =
      entryStart (groupBaseH o) o row 0+j := by
  let width := rowStride o
  have hwidth : 0 < width := by unfold width rowStride; omega
  have hi : j < width := by unfold width rowStride; omega
  have lhs : rawStart (groupBaseH o) o row 0+j = groupBaseH o + row*width + j := by
    simp [rawStart, width]
  rw [lhs, physicalWordH_at ho (rowWordBoundH o hr hi)]
  have shift : groupBaseH o+row*width+j-groupBaseH o = row*width+j := by omega
  have hd : (row*width+j)/width = row := by
    rw [Nat.mul_comm row width, Nat.mul_add_div hwidth, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hm : (row*width+j)%width = j := by
    rw [Nat.mul_comm row width, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  unfold mapGroupWordH
  dsimp only
  change (if (groupBaseH o+row*width+j-groupBaseH o)%width < 5+o.row/8 then _ else _) = _
  rw [shift, hd, hm, if_pos hj]
  rfl

theorem groupWord_nodeH {o : Open6Q} (ho : o ∈ opensTabP17H) {row level j : Nat}
    (hr : row < o.t) (hl : level < o.path) (hj : j < 13) :
    physicalWordH (rawStart (groupBaseH o) o row (level+1)+j) =
      entryStart (groupBaseH o) o row (level+1)+j := by
  let width := rowStride o
  let head := 5 + o.row/8
  let intra := head + level*13+j
  have hwidth : 0 < width := by unfold width rowStride; omega
  have hi : intra < width := by unfold intra head width rowStride; omega
  have lhs : rawStart (groupBaseH o) o row (level+1)+j = groupBaseH o + row*width + intra := by
    simp [rawStart, width, head, intra, Nat.add_assoc, Nat.mul_comm]
  rw [lhs, physicalWordH_at ho (rowWordBoundH o hr hi)]
  have shift : groupBaseH o+row*width+intra-groupBaseH o = row*width+intra := by omega
  have hd : (row*width+intra)/width = row := by
    rw [Nat.mul_comm row width, Nat.mul_add_div hwidth, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hm : (row*width+intra)%width = intra := by
    rw [Nat.mul_comm row width, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have lower : ¬intra < head := by unfold intra; omega
  have inner : intra-head = level*13+j := by unfold intra; omega
  have lvl : (level*13+j)/13 = level := by
    rw [Nat.mul_comm level 13, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hj, Nat.add_zero]
  have word : (level*13+j)%13 = j := by
    rw [Nat.mul_comm level 13, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  unfold mapGroupWordH
  dsimp only
  change (if (groupBaseH o+row*width+intra-groupBaseH o)%width < head then _ else _) = _
  rw [shift, hd, hm, if_neg lower, inner, lvl, word]
  simp [entryStart, Geometry.layerWord, Nat.add_assoc]

/-- **An H(0) opening group ends at its last row** (`rawGroupEnd` at H(0)). -/
theorem rawGroupEndH {o : Open6Q} (ho : o ∈ opensTabP17H) :
    eLane6 planP17H (o.i0 + width o) = groupBaseH o + o.t*rowStride o := by
  simp only [opensConcreteH, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> decide +kernel

theorem rawStreamH : streamOkL6 planP17H = true := by
  rw [← planOfH_P17H_eq]
  exact streamOkP17H

theorem rawWordsAtH_succ {i : Nat} (hi : i < planP17H.length) :
    eLane6 planP17H (i+1) = eLane6 planP17H i + wordsAt planP17H i := by
  by_cases eq : i = 0
  · subst i
    decide +kernel
  · rw [eLane6_succ rawStreamH (by omega) hi, wordsAt, if_neg eq]
    omega

theorem word_outside_groupH {i j : Nat} (hi : i < planP17H.length)
    (bound : j < wordsAt planP17H i) {o : Open6Q} (ho : o ∈ opensTabP17H)
    (outside : ¬inside o i) : ¬groupContainsH o (eLane6 planP17H i+j) := by
  unfold inside at outside
  unfold groupContainsH
  have bounds := List.all_eq_true.mp opening_boundsH o ho
  simp only [decide_eq_true_eq, signedCountH] at bounds
  have endpoint : o.i0 + width o ≤ planP17H.length := by
    rw [rawCountH]
    exact bounds.2
  by_cases early : i < o.i0
  · have hb := bOff6_mono planP17H (i := i+1) (j := o.i0) (by omega) (by omega)
    have he := Nat.div_le_div_right (c := 8) hb
    change eLane6 planP17H (i+1) ≤ eLane6 planP17H o.i0 at he
    rw [rawWordsAtH_succ hi, (groupBaseH_correct ho).1] at he
    omega
  · have late : o.i0 + width o ≤ i := by omega
    have hb := bOff6_mono planP17H (i := o.i0+width o) (j := i) late hi.le
    have he := Nat.div_le_div_right (c := 8) hb
    change eLane6 planP17H (o.i0+width o) ≤ eLane6 planP17H i at he
    rw [rawGroupEndH ho] at he
    omega

theorem physicalWordH_unchanged {i j : Nat} (hi : i < planP17H.length)
    (bound : j < wordsAt planP17H i) (outside : ∀ o ∈ opensTabP17H, ¬ inside o i) :
    physicalWordH (eLane6 planP17H i+j) = eLane6 signedPlanH (toSignedH i)+j := by
  have ha := word_outside_groupH hi bound (o := o0H) (by simp [opensConcreteH])
    (outside _ (by simp [opensConcreteH]))
  have hb := word_outside_groupH hi bound (o := o1H) (by simp [opensConcreteH])
    (outside _ (by simp [opensConcreteH]))
  have hc := word_outside_groupH hi bound (o := o2H) (by simp [opensConcreteH])
    (outside _ (by simp [opensConcreteH]))
  rw [toSignedH_outside outside]
  have eq : eLane6 planP17H i = eLane6 signedPlanH i :=
    congrArg (fun k => k/8) (outsideOffset_agreeH hi.le outside)
  rw [← eq]
  simp [physicalWordH, ha, hb, hc]

/-- **`physicalWordH` sends each H(0) plan entry's words to its signed entry's words** (`physicalWord_matches`
at H(0)). -/
theorem physicalWordH_matches {i j : Nat} (hi : i < planP17H.length)
    (hj : j < wordsAt planP17H i) :
    physicalWordH (eLane6 planP17H i+j) = eLane6 signedPlanH (toSignedH i)+j := by
  by_cases opened : ∃ o ∈ opensTabP17H, inside o i
  · obtain ⟨o, ho, therein⟩ := opened
    obtain ⟨row, slot, hr, hs, eq⟩ := rowCoordinates therein
    have lim : 1 ≤ o.i0 ∧ o.i0 + openWidths o ≤ signedPlanH.length :=
      of_decide_eq_true (List.all_eq_true.mp opening_boundsH o ho)
    have boundRaw : o.i0 ≤ planP17H.length := by
      rw [rawCountH]
      rw [signedCountH] at lim
      omega
    have hLayout := List.all_eq_true.mp rawLanesCheckedH o ho
    have lane := checkRawLanes_at hLayout hr hs boundRaw
      (by omega : o.i0 + Geometry.rowIndex (1+o.path) row slot ≤ planP17H.length)
    have hPhys := List.all_eq_true.mp lanesCheckedH o ho
    have address := (signedSameEntryH i hi).1
    rw [eq, toSignedH_at ho hr hs] at address
    have signedLane := checkLanes_at hPhys hr hs (by omega) address.le
    rw [(groupBaseH_correct ho).1] at lane
    rw [(groupBaseH_correct ho).2] at signedLane
    have idxNeg : i ≠ 0 := by omega
    have within : row*(1+o.path)+slot < o.t*(1+o.path) := by
      have m := Nat.mul_le_mul_right (1+o.path) (show row+1 ≤ o.t by omega)
      rw [Nat.add_mul, Nat.one_mul] at m
      omega
    have kind := opensOK_at rawOpenOKH ho within
    rw [o.plan_getD hr (by omega)] at kind
    have atIdx : (planP17H.getD i default).len =
        if slot = 0 then o.row else 64 := by
      rw [eq, Geometry.rowIndex, kind]
      split <;> rfl
    rw [wordsAt, if_neg idxNeg, atIdx] at hj
    rw [eq, toSignedH_at ho hr hs, lane, signedLane]
    cases slot with
    | zero => exact groupWord_leafH ho hr (by simpa using hj)
    | succ level =>
      exact groupWord_nodeH ho hr (by omega) (by simpa using hj)
  · exact physicalWordH_unchanged hi hj (fun o ho bad => opened ⟨o, ho, bad⟩)

/-- **The H(0) child's words in logical order**: word `j` is the stream's physical word `physicalWordH j`
(`canonicalWords` at H(0)). -/
def canonicalWordsH (ws : List Word) : List Word :=
  let input := ws.toArray
  (List.range ws.length).map fun j => input.getD (physicalWordH j) 0

@[simp] theorem canonicalWordsH_length (ws : List Word) :
    (canonicalWordsH ws).length = ws.length := by simp [canonicalWordsH]

theorem canonicalWordsH_at (ws : List Word) {i : Nat} (hi : i < ws.length) :
    (canonicalWordsH ws).getD i 0 = ws.getD (physicalWordH i) 0 := by
  simp only [canonicalWordsH, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, Array.getD_eq_getD_getElem?, List.getElem?_toArray]

open Lvm.Replay Lvm.QLink Lvm6.Node.Split in
/-- A row-major word view agrees with the H(0) signed trace at each mapped entry (`canonicalEntries` at H(0)). -/
theorem canonicalEntriesH {raw physical : List Word}
    (agree : ∀ i < planP17H.length,
      entryAt (wordsBytes raw) (bOff6 planP17H i) (planP17H.getD i default).len =
      entryAt (wordsBytes physical) (bOff6 signedPlanH (toSignedH i))
        (signedPlanH.getD (toSignedH i) default).len) :
    decode6 planP17H raw = semanticTraceH physical := by
  apply List.ext_getElem
  · simp [decode6_length, semanticTraceH, Multiproof.Plan.toCanonical_length]
  · intro i hraw hsem
    have hi : i < planP17H.length := by simpa only [decode6_length] using hraw
    have hp : toSignedH i < signedPlanH.length := (signedSameEntryH i hi).1
    have hphysical : toSignedH i < (physicalTraceH physical).length := by
      simpa only [physicalTraceH, decode6_length] using hp
    rw [← List.getD_eq_getElem _ dflt hraw, decode6_getD _ _ hi, agree _ hi,
      ← decode6_getD _ _ hp, ← List.getD_eq_getElem _ default hsem]
    change (decode6 signedPlanH physical).getD (toSignedH i) dflt =
      (Multiproof.Plan.toCanonical planP17H.length toSignedH (physicalTraceH physical)).getD i default
    rw [Multiproof.Plan.toCanonical_at _ _ _ hi]
    change (physicalTraceH physical).getD (toSignedH i) dflt = _
    rw [List.getD_eq_getElem _ _ hphysical, List.getD_eq_getElem _ _ hphysical]

/-- **The H(0) logical words decode to the H(0) semantic trace** (`canonicalWords_decode` at H(0)). -/
theorem canonicalWordsH_decode (ws : List Word) (size : hashedLen6 signedPlanH ≤ 8*ws.length)
    (rawSize : hashedLen6 planP17H ≤ 8*ws.length) :
    decode6 planP17H (canonicalWordsH ws) = semanticTraceH ws := by
  apply canonicalEntriesH
  intro i hi
  have address := signedSameEntryH i hi
  have eqZero : toSignedH i = 0 ↔ i = 0 := by
    constructor
    · intro z
      by_contra neg
      by_cases opened : ∃ o ∈ opensTabP17H, inside o i
      · obtain ⟨o, ho, b⟩ := opened
        obtain ⟨row, slot, hr, hs, ei⟩ := rowCoordinates b
        have start := (of_decide_eq_true (List.all_eq_true.mp opening_boundsH o ho) :
          1 ≤ o.i0 ∧ o.i0 + openWidths o ≤ signedPlanH.length).1
        rw [ei, toSignedH_at ho hr hs] at z
        omega
      · rw [toSignedH_outside (fun o ho b => opened ⟨o,ho,b⟩)] at z
        exact neg z
    · rintro rfl
      exact signedScheduleMapH.zero
  obtain ⟨baseRaw, spanRaw⟩ := entry_window rawStreamH hi
  obtain ⟨baseSigned, spanSigned⟩ := entry_window signedStreamH address.1
  simp only [eqZero, address.2] at baseSigned spanSigned
  have lenEq : wordsAt signedPlanH (toSignedH i) = wordsAt planP17H i := by omega
  rw [baseRaw, baseSigned, address.2]
  have fitRaw := hB6 (ws := ws) rawSize hi
  have fitSigned := hB6 (ws := ws) size address.1
  rw [wordsBytes_length, baseRaw] at fitRaw
  rw [wordsBytes_length, baseSigned, address.2] at fitSigned
  apply entryWords_eq (n := wordsAt planP17H i) (by omega)
  · simp only [canonicalWordsH_length]
    omega
  · omega
  · intro j hj
    rw [canonicalWordsH_at _ (by omega), physicalWordH_matches hi hj]

/-- **`physicalWordH` stays inside a stream of at least 50,432 words** (`physicalWord_bounds` at H(0)). -/
theorem physicalWordH_bounds {size j : Nat} (stream : 37360 ≤ size) (hj : j < size) :
    physicalWordH j < size := by
  unfold physicalWordH
  split_ifs with h0 h1 h2
  · unfold groupContainsH groupBaseH rowStride o0H at h0
    norm_num at h0
    unfold mapGroupWordH groupBaseH rowStride o0H
    norm_num
    split_ifs <;> omega
  · unfold groupContainsH groupBaseH rowStride o1H at h1
    norm_num at h1
    unfold mapGroupWordH groupBaseH rowStride o1H
    norm_num
    split_ifs <;> omega
  · unfold groupContainsH groupBaseH rowStride o2H at h2
    norm_num at h2
    unfold mapGroupWordH groupBaseH rowStride o2H
    norm_num
    split_ifs <;> omega
  · exact hj

/-- **The H(0) logical memory**: `M` with its stream words read through `physicalWordH` (`logicalMem` at H(0)). -/
def logicalMemH (M : Lvm.Loop.Mem) : Lvm.Loop.Mem :=
  { M with k := fun j => M.k (physicalWordH j) }

theorem logicalMemH_view {M : Lvm.Loop.Mem} {ws : List Word}
    (h : ∀ j < ws.length, M.k j = Lvm.QLink.laneK ws j) (enough : 37360 ≤ ws.length) :
    ∀ j < (canonicalWordsH ws).length, (logicalMemH M).k j = Lvm.QLink.laneK (canonicalWordsH ws) j := by
  intro j hj
  rw [canonicalWordsH_length] at hj
  unfold logicalMemH
  dsimp only
  rw [h _ (physicalWordH_bounds enough hj)]
  unfold Lvm.QLink.laneK
  rw [canonicalWordsH_at ws hj]

end Multiproof.SmallCaps
