-- New for every H(0) (Δ6 step 4): the H(0) child's signed stream (`SmallCapsLink`, `SmallCapsSites`,
-- `SmallCapsPow`, `SmallCapsEvents`' cell views) over `signedPlanH`, `opensTabP17H` and `physicalWordH` (route D).
import SmallCapsWordMapH
import SmallCapsSiteChecksH
import SmallCapsEventsH
import SmallCapsPow
import SmallCapsSites
import SmallCapsTraceOrder

/-!
# The H(0) signed stream (Δ6 step 4, route D)

The leader's lemmas with the H(0) renames (`signedPlan` → `signedPlanH`, `opensTabP17` → `opensTabP17H`,
`planP17` → `planP17H`, `toSigned` → `toSignedH`, `physicalWord` → `physicalWordH`, the opening bounds at the
H(0) openings `o0H`, `o1H`, `o2H`):

* **`signedHeaderH`**, **`signedChildHeaderH`**: the semantic and physical traces have the same header.
* **`parent_at_openingH`**, **`signedSitesH`**, **`nodeParentEarlierH`**: the H(0) openings are sites of the signed
  plan, and every node entry's parent comes earlier.
* **`signedStreamSoundH`**: `Q_link`'s rows over the H(0) signed plan give the stream's bytes, the H(0) plan's
  link on the semantic trace, and the padding (`signedStreamSound` at H(0)).
* **`signedPowAddressH`**, **`signedAnswerH`**: a grind entry keeps its index and answer lane.
* **`fixedCellH`**, **`eval2Map_originalH`**, **`wordBeforeOpeningsH`**: cells the H(0) word map fixes read the
  same in `logicalMemH M` and `M`.
-/

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.Q Multiproof.Plan

/-! ## The header -/

/-- **The H(0) semantic and physical traces have the same header** (`signedHeader` at H(0)). -/
theorem signedHeaderH (ws : List Word) :
    Lvm6.Q.hdrOf6 (semanticTraceH ws) = Lvm6.Q.hdrOf6 (physicalTraceH ws) := by
  have h : toSignedH 1 = 1 := by
    apply toSignedH_outside
    intro o ho
    rw [opensConcreteH] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide +kernel
  have hraw : 1 < planP17H.length := by rw [rawCountH]; decide
  have hs : 1 < (physicalTraceH ws).length := by
    unfold physicalTraceH
    rw [decode6_length, signedCountH]
    decide
  have hc : 1 < (semanticTraceH ws).length := by simpa [semanticTraceH] using hraw
  have get (tr : Trace) (hi : 1 < tr.length) :
      tr.getD 1 dflt = tr.getD 1 default := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  unfold Lvm6.Q.hdrOf6 qOf
  rw [get _ hc, get _ hs]
  unfold semanticTraceH
  rw [toCanonical_at _ _ _ hraw, h]
  rfl

/-- **`ChildHdr6` reads the same on the H(0) semantic and physical traces** (`signedChildHeader` at H(0)). -/
theorem signedChildHeaderH (vk c : Digest) (ws : List Word) :
    ChildHdr6 vk c (semanticTraceH ws) ↔ ChildHdr6 vk c (physicalTraceH ws) := by
  unfold ChildHdr6
  rw [signedHeaderH]

/-! ## The H(0) opening sites -/

/-- Inside an H(0) opening, past its first layer, an entry's parent is `t` entries back. -/
theorem parent_at_openingH {o : Open6Q} (ho : o ∈ opensTabP17H) {i : Nat}
    (lo : o.i0 + o.t ≤ i) (hi : i < o.i0 + openWidths o) :
    parentEntry opensTabP17H i = i - o.t := by
  simp only [opensConcreteH, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with h | h | h
  · subst o
    change 1020 ≤ i at lo
    change i < 2130 at hi
    simp [parentEntry, opensConcreteH, o0H, lo, hi]
  · subst o
    change 2206 ≤ i at lo
    change i < 2836 at hi
    simp [parentEntry, opensConcreteH, o0H, o1H, lo, hi, show ¬ i < 2130 by omega]
  · subst o
    change 2879 ≤ i at lo
    change i < 3285 at hi
    simp [parentEntry, opensConcreteH, o0H, o1H, o2H, lo, hi, show ¬ i < 2130 by omega,
      show ¬ i < 2836 by omega]

/-- **The H(0) openings are the opening sites of the H(0) signed plan** (`signedSites` at H(0)). -/
theorem signedSitesH : OpeningSites signedPlanH opensTabP17H (parentEntry opensTabP17H) := by
  intro i hi he
  have memz : (signedPlanH.getD i default, i) ∈ signedPlanH.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have covered := (List.all_eq_true.mp coverageCheckedH) _ memz
  simp only [he, Bool.not_true, Bool.false_or] at covered
  obtain ⟨o, ho, hm⟩ := List.any_eq_true.mp covered
  have shape := List.all_eq_true.mp opening_boundsH _ ho
  simp only [decide_eq_true_eq] at shape
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨k, hk, x⟩ := List.mem_iff_getElem.mp ho
  have hoPos : opensTabP17H.getD k default = o := by
    rwa [List.getD_eq_getElem _ _ hk]
  let row := (i - o.i0) % o.t
  let slot := (i - o.i0) / o.t
  have ht : 0 < o.t := by
    by_contra! eq
    simp [openWidths, Nat.eq_zero_of_le_zero eq] at hm
    omega
  have hr : row < o.t := Nat.mod_lt _ ht
  have hs : slot ≤ o.path := by
    have lim : i - o.i0 < (1 + o.path) * o.t := by
      have upper := hm.2
      unfold openWidths at upper
      omega
    have := (Nat.div_lt_iff_lt_mul ht).2 lim
    dsimp [slot]
    omega
  have eqi : i = o.i0 + Geometry.layerIndex o.t row slot := by
    unfold Geometry.layerIndex row slot
    rw [Nat.div_add_mod', Nat.add_sub_of_le hm.1]
  have hkinds := (List.all_eq_true.mp kindsCheckedH) _ ho
  have hlanes := (List.all_eq_true.mp lanesCheckedH) _ ho
  refine ⟨k, o, row, slot, hk, hoPos, hr, hs, by omega, ?_, ?_, ?_⟩
  · rw [eqi]
    exact checkKinds_at hkinds hr hs
  · rw [eqi]
    exact checkLanes_at hlanes hr hs (by omega) (by omega)
  · intro hnonzero
    have positive : o.i0 + o.t ≤ i := by
      rw [eqi, Geometry.layerIndex]
      have := Nat.mul_le_mul_right o.t (Nat.one_le_iff_ne_zero.mpr hnonzero)
      simp only [Nat.one_mul] at this
      omega
    have previous := parent_at_openingH ho positive hm.2
    have parent_lt : parentEntry opensTabP17H i < i := by rw [previous]; omega
    refine ⟨parent_lt, ?_⟩
    have eqslot : slot - 1 + 1 = slot := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hnonzero)
    have priorEq : parentEntry opensTabP17H i = o.i0 + Geometry.layerIndex o.t row (slot - 1) := by
      rw [previous]
      calc
        i - o.t = o.i0 + Geometry.layerIndex o.t row slot - o.t := congrArg (· - o.t) eqi
        _ = _ := by simpa only [eqslot] using previous_slot o.i0 o.t row (slot - 1)
    rw [ansLane6, if_neg (by rw [priorEq]; omega), priorEq,
      checkLanes_at hlanes hr (by omega) (by omega) (by rw [← priorEq]; omega),
      checkKinds_at hkinds hr (by omega), entryAnswer, openingKind]
    split <;> norm_num

/-- Every node entry of the H(0) signed plan has an earlier parent (`nodeParentEarlier` at H(0)). -/
theorem nodeParentEarlierH :
    ∀ i < signedPlanH.length, ∀ pd sh ht lvl cap,
      (signedPlanH.getD i default).k = .node pd sh ht lvl cap → parentEntry opensTabP17H i < i := by
  intro i hi pd sh ht lvl cap e
  obtain ⟨k, o, row, slot, h₀, h₁, h₂, h₃, h₄, ek, el, ep⟩ :=
    signedSitesH i hi (by rw [e]; rfl)
  have slotPos : slot ≠ 0 := by
    rintro rfl
    rw [ek, openingKind, if_pos rfl] at e
    cases e
  exact (ep slotPos).1

/-- **`Q_link` over the H(0) signed plan** (`signedStreamSound` at H(0)): the stream's bytes are the physical
trace's, the semantic trace meets the H(0) plan, and the padding holds. -/
theorem signedStreamSoundH {lay : Layout6} {ws : List Word} {ctx : Ctx} {M : Mem}
    (hQ : QOk6 signedPlanH opensTabP17H lay) (hin : QIn6 signedPlanH opensTabP17H lay ws M)
    (hProj : ProjectedLinks signedPlanH lay opensTabP17H M)
    (hws : 2 ^ lay.m ≤ ws.length) {N : Nat} (hinj : GInj N)
    (hN : ctx.cells .K ≤ N) (hNs : lay.sb + 2 ^ lay.m ≤ N) {pt : Ptr}
    (h : SegsHold ctx M pt (linkProgram signedPlanH opensTabP17H lay pt).2)
    (hA : SegsAssert M pt (linkProgram signedPlanH opensTabP17H lay pt).2) :
    let c := Lvm.QSig.digAt M.k lay.cp
    (wordsBytes ws).take (hashedLen6 signedPlanH) = tagTrace :: traceBytes (physicalTraceH ws) ∧
    LinkOk6 planP17H c (semanticTraceH ws) ∧
    PadOkB (wordsBytes ws) (hashedLen6 signedPlanH) := by
  obtain ⟨lane, pad⟩ := linkProgram_lanes signedStreamH (by rw [signedCountH]; decide) signedSitesH
    hQ hin hProj hws hinj hN hNs h hA
  have linked := linkOkMapped_of_laneLinkMapped signedStreamH lane nodeParentEarlierH
  exact ⟨stream_of_laneLinkMapped signedStreamH (by rw [signedCountH]; decide) lane,
    canonical_linked signedScheduleMapH linked, pad⟩

/-! ## The H(0) grinds -/

/-- A grind entry's index and its last byte offsets agree in the H(0) plan and signed plan (the check). -/
noncomputable def powAddressesAgreeH : Bool :=
  (List.zipWith powOffsetsH planP17H.zipIdx ((offsL planP17H 1).zip (offsL signedPlanH 1))).all id
where
  /-- `powOffsets` with `toSignedH`. -/
  powOffsetsH (e : PE6 × Nat) (ends : Nat × Nat) : Bool :=
    match e.1.k with
    | .fs _ _ => decide (toSignedH e.2 = e.2 ∧ ends.1 = ends.2)
    | _ => true

theorem powAddressesCheckedH : powAddressesAgreeH = true := by
  decide +kernel

/-- **A grind entry of the H(0) plan keeps its index and answer lane** (`signedPowAddress` at H(0)). -/
theorem signedPowAddressH {i st grind : Nat} (hi : i < planP17H.length)
    (hk : (planP17H.getD i default).k = .fs st grind) :
    toSignedH i = i ∧ ansLane6 planP17H i = ansLane6 signedPlanH i := by
  have hs : i < signedPlanH.length := by rwa [signedCountH, ← rawCountH]
  have offsets_len (p : List PE6) (acc : Nat) : (offsL p acc).length = p.length+1 := by
    induction p generalizing acc with
    | nil => rfl
    | cons e es ih => simp [offsL, ih]
  have h₁ : i < (offsL planP17H 1).length := by rw [offsets_len]; omega
  have h₂ : i < (offsL signedPlanH 1).length := by rw [offsets_len]; omega
  have get : (planP17H.zipIdx)[i]? = some (planP17H.getD i default, i) := by
    rw [List.getElem?_zipIdx]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  let a := (offsL planP17H 1)[i]'h₁
  let b := (offsL signedPlanH 1)[i]'h₂
  have zipped : (List.zipWith powAddressesAgreeH.powOffsetsH planP17H.zipIdx
      ((offsL planP17H 1).zip (offsL signedPlanH 1)))[i]? =
      some (powAddressesAgreeH.powOffsetsH (planP17H.getD i default, i) (a,b)) := by
    rw [List.getElem?_zipWith, get]
    have hz : ((offsL planP17H 1).zip (offsL signedPlanH 1))[i]? = some (a,b) :=
      List.getElem?_zip_eq_some.mpr ⟨by simp [a, List.getElem?_eq_getElem h₁],
        by simp [b, List.getElem?_eq_getElem h₂]⟩
    simp [hz]
  have hmem := List.mem_of_getElem? zipped
  have check := (List.all_eq_true.mp powAddressesCheckedH) _ hmem
  simp only [id, powAddressesAgreeH.powOffsetsH, hk, decide_eq_true_eq] at check
  have sameEntry := (signedSameEntryH i hi).2
  rw [check.1] at sameEntry
  have ha : eLane6 planP17H i = eLane6 signedPlanH i := by
    rw [← eLaneF_eq, ← eLaneF_eq]
    simp only [eLaneF, Nat.min_eq_left hi.le, Nat.min_eq_left hs.le,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem h₂, Option.getD_some]
    exact congrArg (· / 8) check.2
  exact ⟨check.1, by simp only [ansLane6, ha, sameEntry]⟩

/-- **An H(0) answer on the semantic trace is the physical trace's at the signed index** (`signedAnswer`). -/
theorem signedAnswerH (ws : List Word) {i : Nat} (hi : i < planP17H.length) :
    aOf (semanticTraceH ws) i = aOf (physicalTraceH ws) (toSignedH i) := by
  have hc : i < (semanticTraceH ws).length := by simpa [semanticTraceH] using hi
  have hp : toSignedH i < (physicalTraceH ws).length := by
    simpa only [physicalTraceH, decode6_length] using (signedSameEntryH i hi).1
  have get (tr : Trace) (j : Nat) (h : j < tr.length) :
      tr.getD j dflt = tr.getD j default := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  unfold aOf
  rw [get _ _ hc, get _ _ hp]
  unfold semanticTraceH
  rw [toCanonical_at _ _ _ hi]
  rfl

/-! ## Cells the H(0) word map fixes -/

open Lvm.E2V Lvm.Q2 Lvm6.QK

/-- A cell the H(0) word map fixes (`fixedCell` at H(0)): an `E` cell, or a `K` cell at a fixed word. -/
def fixedCellH (c : Cell) : Bool :=
  match c.ty with
  | .K => decide (physicalWordH c.n = c.n)
  | .E => true

theorem cellView_originalH (M : Mem) (c : Cell) (fixed : fixedCellH c = true) :
    c.val (logicalMemH M) = c.val M := by
  obtain ⟨ty, n⟩ := c
  cases ty <;> simp [fixedCellH, Cell.val, Mem.rd, logicalMemH] at fixed ⊢
  exact congrArg (fun j => FE.ofK (M.k j)) fixed

/-- A pair cell the H(0) word map fixes (`fixedC2` at H(0)). -/
def fixedC2H (x : C2) : Bool := fixedCellH x.re && fixedCellH x.im

theorem eval2_originalH (M : Mem) (x : C2) (fixed : fixedC2H x = true) :
    ev2 (logicalMemH M) x = ev2 M x := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp fixed
  simp only [ev2, C2.val, cellView_originalH M x.re a, cellView_originalH M x.im b]

/-- **Fixed pair cells read the same in `logicalMemH M` and `M`** (`eval2Map_original` at H(0)). -/
theorem eval2Map_originalH (M : Mem) (xs : List C2) (okay : xs.all fixedC2H = true) :
    xs.map (ev2 (logicalMemH M)) = xs.map (ev2 M) := by
  apply List.map_congr_left
  intro x hm
  exact eval2_originalH M x (List.all_eq_true.mp okay _ hm)

/-- **The H(0) word map fixes the words before the first opening group** (`wordBeforeOpenings` at H(0)). -/
theorem wordBeforeOpeningsH {j : Nat} (small : j < 15748) : physicalWordH j = j := by
  unfold physicalWordH
  split_ifs with h0 h1 h2
  · simp [groupContainsH, groupBaseH, rowStride, o0H] at h0
    omega
  · simp [groupContainsH, groupBaseH, rowStride, o1H] at h1
    omega
  · simp [groupContainsH, groupBaseH, rowStride, o2H] at h2
    omega
  · rfl

end Multiproof.SmallCaps
