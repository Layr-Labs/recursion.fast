import SmallCapsSites
import MultiproofBridge
import MultiproofPlan
import Lvm6QltF

section
-- SmallCapsLink
section
-- SmallCapsMap
section
-- MultiproofCanonical
set_option autoImplicit false

namespace Multiproof.Plan

open RecursionFast Lvm Lvm.Replay Lvm6.Q

/-- Lookup of the signed trace in the order used by the mathematical verifier. -/
def toCanonical (n : Nat) (signedIndex : Nat → Nat) (tr : Trace) : Trace :=
  let src := tr.toArray
  (List.range n).map fun i => src.getD (signedIndex i) default

@[simp] theorem toCanonical_length (n : Nat) (f : Nat → Nat) (tr : Trace) :
    (toCanonical n f tr).length = n := by simp [toCanonical]

theorem toCanonical_at (n : Nat) (f : Nat → Nat) (tr : Trace) {i : Nat} (hi : i < n) :
    (toCanonical n f tr).getD i default = tr.getD (f i) default := by
  rw [toCanonical, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, Array.getD_eq_getD_getElem?,
    List.getElem?_toArray, ← List.getD_eq_getElem?_getD]

structure ScheduleMap (P S : List PE6) (f parent : Nat → Nat) : Prop where
  indices : ∀ i < P.length, f i < S.length
  sameEntry : ∀ i < P.length, S.getD (f i) default = P.getD i default
  zero : f 0 = 0
  fsRef : ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g → st < P.length ∧ f st = st
  nodeRefs : ∀ i < P.length, ∀ pd sh hh lvl cap, (P.getD i default).k = .node pd sh hh lvl cap →
    pd < P.length ∧ f pd = pd ∧ i ≠ 0 ∧ f (i - 1) = parent (f i) ∧
      (∀ a b c, cap = some (a, b, c) → a < P.length ∧ f a = a)

theorem canonical_linked {P S : List PE6} {f parent : Nat → Nat} {c : Digest} {tr : Trace}
    (layout : ScheduleMap P S f parent) (h : LinkOkMapped parent S c tr) :
    LinkOk6 P c (toCanonical P.length f tr) := by
  constructor
  · simp
  · intro i hi
    simp only [toCanonical_length] at hi
    have link := h.2 (f i) (by rw [h.1]; exact layout.indices i hi)
    rw [layout.sameEntry i hi] at link
    have asks : ∀ j < P.length, qOf (toCanonical P.length f tr) j = qOf tr (f j) := by
      intro j hj
      exact congrArg Prod.fst (toCanonical_at _ _ _ hj)
    have answers : ∀ j < P.length, aOf (toCanonical P.length f tr) j = aOf tr (f j) := by
      intro j hj
      exact congrArg Prod.snd (toCanonical_at _ _ _ hj)
    have hfirst : aOf (toCanonical P.length f tr) 0 = aOf tr 0 := by rw [answers 0 (by omega), layout.zero]
    refine ⟨by rw [asks i hi]; exact link.1, ?_⟩
    have main := link.2
    cases e : (P.getD i default).k with
    | q0 => rw [e] at main; simpa only [asks i hi] using main
    | seed => rw [e] at main; simpa only [asks i hi, hfirst] using main
    | fs st g =>
      have ref := layout.fsRef i hi st g e
      rw [e] at main
      simpa only [asks i hi, answers st ref.1, ref.2] using main
    | leaf => trivial
    | node pd sh ht lvl cap =>
      have ⟨hpd, epd, hi0, ep, hcap⟩ := layout.nodeRefs i hi pd sh ht lvl cap e
      have pos : posOf (toCanonical P.length f tr) pd sh ht = posOf tr pd sh ht := by
        simp only [posOf, answers pd hpd, epd]
      rw [e] at main
      refine ⟨?_, ?_⟩
      · simpa only [pos, asks i hi, answers (i - 1) (by omega), ep] using main.1
      · rcases cap with _ | ⟨ce, co, path⟩
        · trivial
        · obtain ⟨hle, eq⟩ := hcap ce co path rfl
          simpa only [pos, answers i hi, asks ce hle, eq] using main.2

end Multiproof.Plan

end

section
-- MultiproofReplace
set_option autoImplicit false

namespace Multiproof.Plan

open Lvm6.Q

def width (o : Open6Q) : Nat := (1 + o.path) * o.t

def replaceGroup (P : List PE6) (o : Open6Q) : List PE6 :=
  P.take o.i0 ++ openingLayerEntries o ++ P.drop (o.i0 + width o)

theorem replace_length (P : List PE6) (o : Open6Q) (fit : o.i0 + width o ≤ P.length) :
    (replaceGroup P o).length = P.length := by
  simp [replaceGroup, Nat.min_eq_left (show o.i0 ≤ P.length by omega), width]
  unfold width at fit
  omega

theorem replace_earlier (P : List PE6) (o : Open6Q) {i : Nat} (h : i < o.i0)
    (fit : o.i0 ≤ P.length) :
    (replaceGroup P o).getD i default = P.getD i default := by
  unfold replaceGroup
  rw [List.getD_append _ _ _ _ (by simp [Nat.min_eq_left fit]; omega)]
  rw [List.getD_append _ _ _ _ (by simp [Nat.min_eq_left fit, h])]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

theorem replace_later (P : List PE6) (o : Open6Q) {i : Nat} (h : o.i0 + width o ≤ i)
    (fit : o.i0 ≤ P.length) :
    (replaceGroup P o).getD i default = P.getD i default := by
  have leftLen : (P.take o.i0 ++ openingLayerEntries o).length = o.i0 + width o := by
    simp [Nat.min_eq_left fit, width]
  unfold replaceGroup
  rw [List.getD_append_right _ _ _ _ (by rwa [leftLen]), leftLen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    Nat.add_sub_of_le h]

theorem replace_inside (P : List PE6) (o : Open6Q) {i : Nat} (h₁ : o.i0 ≤ i)
    (h₂ : i < o.i0 + width o) (fit : o.i0 ≤ P.length) :
    (replaceGroup P o).getD i default = (openingLayerEntries o).getD (i - o.i0) default := by
  have leftLen : (P.take o.i0 ++ openingLayerEntries o).length = o.i0 + width o := by
    simp [Nat.min_eq_left fit, width]
  unfold replaceGroup
  rw [List.getD_append _ _ _ _ (by rwa [leftLen]),
    List.getD_append_right _ _ _ _ (by simpa [Nat.min_eq_left fit] using h₁),
    List.length_take, Nat.min_eq_left fit]

end Multiproof.Plan

end

set_option autoImplicit false

namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

def inside (o : Open6Q) (i : Nat) : Prop := o.i0 ≤ i ∧ i < o.i0 + width o

instance insideDecidable (o : Open6Q) (i : Nat) : Decidable (inside o i) := by
  unfold inside
  infer_instance

def o0 : Open6Q := ⟨992, 74, 216, 15, 20, 978, 6, 2, 32⟩
def o1 : Open6Q := ⟨2207, 45, 256, 14, 18, 2199, 7, 960, 32⟩
def o2 : Open6Q := ⟨2896, 29, 256, 14, 17, 2891, 7, 2185, 32⟩

theorem opensConcrete : opensTabP17 = [o0, o1, o2] := rfl

def sendWithin (o : Open6Q) (i : Nat) : Nat :=
  o.i0 + Geometry.toLayers o.t (1 + o.path) (i - o.i0)

def toSigned (i : Nat) : Nat :=
  if inside o0 i then sendWithin o0 i
  else if inside o1 i then sendWithin o1 i
  else if inside o2 i then sendWithin o2 i
  else i

theorem toSigned_inside {i : Nat} {o : Open6Q} (ho : o ∈ opensTabP17) (hi : inside o i) :
    toSigned i = sendWithin o i := by
  simp only [opensConcrete, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simp [toSigned, hi]
  · have h0 : ¬ inside o0 i := by
      change ¬ (992 ≤ i ∧ i < 2176)
      change 2207 ≤ i ∧ i < 2882 at hi
      omega
    simp [toSigned, h0, hi]
  · have h0 : ¬ inside o0 i := by
      change ¬ (992 ≤ i ∧ i < 2176)
      change 2896 ≤ i ∧ i < 3331 at hi
      omega
    have h1 : ¬ inside o1 i := by
      change ¬ (2207 ≤ i ∧ i < 2882)
      change 2896 ≤ i ∧ i < 3331 at hi
      omega
    simp [toSigned, h0, h1, hi]

theorem toSigned_outside {i : Nat} (hi : ∀ o ∈ opensTabP17, ¬ inside o i) :
    toSigned i = i := by
  simp only [opensConcrete] at hi
  simp [toSigned, hi o0 (by simp), hi o1 (by simp), hi o2 (by simp)]

theorem row_index_inside {o : Open6Q} {row slot : Nat}
    (hr : row < o.t) (hs : slot ≤ o.path) :
    inside o (o.i0 + Geometry.rowIndex (1 + o.path) row slot) := by
  unfold inside Geometry.rowIndex width
  constructor
  · omega
  · have h := Nat.mul_le_mul_right (1 + o.path) (show row + 1 ≤ o.t by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm o.t] at h
    omega

theorem lay_index_inside {o : Open6Q} {row slot : Nat}
    (hr : row < o.t) (hs : slot ≤ o.path) :
    inside o (o.i0 + Geometry.layerIndex o.t row slot) := by
  unfold inside Geometry.layerIndex width
  constructor
  · omega
  · have h := Nat.mul_le_mul_right o.t (show slot + 1 ≤ 1 + o.path by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega

theorem toSigned_at {o : Open6Q} (ho : o ∈ opensTabP17) {row slot : Nat}
    (hr : row < o.t) (hs : slot ≤ o.path) :
    toSigned (o.i0 + Geometry.rowIndex (1 + o.path) row slot) =
      o.i0 + Geometry.layerIndex o.t row slot := by
  rw [toSigned_inside ho (row_index_inside hr hs), sendWithin, Nat.add_sub_cancel_left,
    Geometry.toLayers_at _ (by omega)]

theorem rowCoordinates {o : Open6Q} {i : Nat} (h : inside o i) :
    ∃ row slot, row < o.t ∧ slot ≤ o.path ∧ i = o.i0 + Geometry.rowIndex (1 + o.path) row slot := by
  unfold inside width at h
  refine ⟨(i - o.i0) / (1 + o.path), (i - o.i0) % (1 + o.path), ?_, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]
    omega
  · have := Nat.mod_lt (i - o.i0) (show 0 < 1 + o.path by omega)
    omega
  · rw [Geometry.rowIndex, Nat.div_add_mod', Nat.add_sub_of_le h.1]

theorem signedReplaced :
    signedPlan = replaceGroup (replaceGroup (replaceGroup planP17 o0) o1) o2 := by
  exact Lvm6.Memo.eq_of_beq (by decide +kernel)

theorem rawCount : planP17.length = 3340 := by decide +kernel

theorem rawOutside_same {i : Nat} (hi : ∀ o ∈ opensTabP17, ¬ inside o i) :
    signedPlan.getD i default = planP17.getD i default := by
  have h0 : o0.i0 + width o0 ≤ planP17.length := by rw [rawCount]; decide +kernel
  have h1 : o1.i0 + width o1 ≤ (replaceGroup planP17 o0).length := by
    rw [replace_length _ _ h0, rawCount]
    decide +kernel
  have h2 : o2.i0 + width o2 ≤ (replaceGroup (replaceGroup planP17 o0) o1).length := by
    rw [replace_length _ _ h1, replace_length _ _ h0, rawCount]
    decide +kernel
  have one (P : List PE6) (o : Open6Q) (ho : o ∈ opensTabP17)
      (fit : o.i0 + width o ≤ P.length) : (replaceGroup P o).getD i default = P.getD i default := by
    have outside := hi o ho
    unfold inside at outside
    by_cases before : i < o.i0
    · exact replace_earlier P o before (by omega)
    · exact replace_later P o (by omega) (by omega)
  rw [signedReplaced, one _ o2 (by simp [opensConcrete]) h2,
    one _ o1 (by simp [opensConcrete]) h1, one _ o0 (by simp [opensConcrete]) h0]

theorem rawOpenOK : opensOK planP17 opensTabP17 = true := by
  rw [← planOf_P17_eq, ← opensP17_eq]
  exact opensOKP17

theorem signedSameEntry (i : Nat) (hi : i < planP17.length) :
    toSigned i < signedPlan.length ∧ signedPlan.getD (toSigned i) default = planP17.getD i default := by
  by_cases opened : ∃ o ∈ opensTabP17, inside o i
  · obtain ⟨o, ho, h⟩ := opened
    obtain ⟨r, y, hr, hy, ei⟩ := rowCoordinates h
    have addr : toSigned i = o.i0 + Geometry.layerIndex o.t r y := by
      rw [ei]
      exact toSigned_at ho hr hy
    have lim := (List.all_eq_true.mp opening_bounds) _ ho
    simp only [decide_eq_true_eq] at lim
    have a := lay_index_inside hr hy
    unfold inside width at a
    unfold openWidths at lim
    refine ⟨by rw [addr]; omega, ?_⟩
    rw [addr, checkKinds_at (List.all_eq_true.mp kindsChecked _ ho) hr hy, ei]
    unfold Geometry.rowIndex
    rw [opensOK_at rawOpenOK ho (by
      have hh := Nat.mul_le_mul_right (1 + o.path) (show r + 1 ≤ o.t by omega)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega), o.plan_getD hr (by omega)]
    rfl
  · have outside : ∀ o ∈ opensTabP17, ¬ inside o i := fun o ho h => opened ⟨o, ho, h⟩
    rw [toSigned_outside outside]
    exact ⟨by rw [signedCount, ← rawCount]; exact hi, rawOutside_same outside⟩

noncomputable def referenceIndices (x : PE6 × Nat) : Bool :=
  let (entry, i) := x
  match entry.k with
  | .fs st _ => decide (st < 3340 ∧ toSigned st = st)
  | .node pd _ _ _ cap =>
    decide (pd < 3340 ∧ toSigned pd = pd ∧ i ≠ 0 ∧
      toSigned (i - 1) = parentEntry opensTabP17 (toSigned i)) &&
    match cap with
    | none => true
    | some (ce, _, _) => decide (ce < 3340 ∧ toSigned ce = ce)
  | _ => true

theorem referencesChecked : planP17.zipIdx.all referenceIndices = true := by
  decide +kernel

theorem reference_at {i : Nat} (hi : i < planP17.length) :
    referenceIndices (planP17.getD i default, i) = true := by
  apply (List.all_eq_true.mp referencesChecked)
  rw [List.mem_zipIdx_iff_getElem?]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem signedScheduleMap :
    ScheduleMap planP17 signedPlan toSigned (parentEntry opensTabP17) := by
  refine ⟨fun i hi => (signedSameEntry i hi).1, fun i hi => (signedSameEntry i hi).2, ?_, ?_, ?_⟩
  · decide +kernel
  · intro i hi st g e
    have h := reference_at hi
    simpa only [referenceIndices, e, decide_eq_true_eq, rawCount] using h
  · intro i hi pd sh ht lvl cap e
    have h := reference_at hi
    simp only [referenceIndices, e, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [rawCount]
    refine ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, ?_⟩
    rintro ce co path rfl
    exact of_decide_eq_true h.2

end Multiproof.SmallCaps

end

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.Q Multiproof.Plan

noncomputable def semanticTrace (ws : List Word) : Trace :=
  toCanonical planP17.length toSigned (decode6 signedPlan ws)

noncomputable def physicalTrace (ws : List Word) : Trace := decode6 signedPlan ws

theorem signedHeader (ws : List Word) :
    Lvm6.Q.hdrOf6 (semanticTrace ws) = Lvm6.Q.hdrOf6 (physicalTrace ws) := by
  have h : toSigned 1 = 1 := by
    apply toSigned_outside
    intro o ho
    rw [opensConcrete] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide +kernel
  have hraw : 1 < planP17.length := by rw [rawCount]; decide
  have hs : 1 < (physicalTrace ws).length := by
    unfold physicalTrace
    rw [decode6_length, signedCount]
    decide
  have hc : 1 < (semanticTrace ws).length := by simpa [semanticTrace] using hraw
  have get (tr : Trace) (hi : 1 < tr.length) :
      tr.getD 1 dflt = tr.getD 1 default := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  unfold Lvm6.Q.hdrOf6 qOf
  rw [get _ hc, get _ hs]
  unfold semanticTrace
  rw [toCanonical_at _ _ _ hraw, h]
  rfl

theorem signedChildHeader (vk c : Digest) (ws : List Word) :
    ChildHdr6 vk c (semanticTrace ws) ↔ ChildHdr6 vk c (physicalTrace ws) := by
  unfold ChildHdr6
  rw [signedHeader]


theorem nodeParentEarlier :
    ∀ i < signedPlan.length, ∀ pd sh ht lvl cap,
      (signedPlan.getD i default).k = .node pd sh ht lvl cap → parentEntry opensTabP17 i < i := by
  intro i hi pd sh ht lvl cap e
  obtain ⟨k, o, row, slot, h₀, h₁, h₂, h₃, h₄, ek, el, ep⟩ :=
    signedSites i hi (by rw [e]; rfl)
  have slotPos : slot ≠ 0 := by
    rintro rfl
    rw [ek, openingKind, if_pos rfl] at e
    cases e
  exact (ep slotPos).1

theorem signedStreamSound {lay : Layout6} {ws : List Word} {ctx : Ctx} {M : Mem}
    (hQ : QOk6 signedPlan opensTabP17 lay) (hin : QIn6 signedPlan opensTabP17 lay ws M)
    (hProj : ProjectedLinks signedPlan lay opensTabP17 M)
    (hws : 2 ^ lay.m ≤ ws.length) {N : Nat} (hinj : GInj N)
    (hN : ctx.cells .K ≤ N) (hNs : lay.sb + 2 ^ lay.m ≤ N) {pt : Ptr}
    (h : SegsHold ctx M pt (linkProgram signedPlan opensTabP17 lay pt).2)
    (hA : SegsAssert M pt (linkProgram signedPlan opensTabP17 lay pt).2) :
    let c := Lvm.QSig.digAt M.k lay.cp
    (wordsBytes ws).take (hashedLen6 signedPlan) = tagTrace :: traceBytes (physicalTrace ws) ∧
    LinkOk6 planP17 c (semanticTrace ws) ∧
    PadOkB (wordsBytes ws) (hashedLen6 signedPlan) := by
  obtain ⟨lane, pad⟩ := linkProgram_lanes signedStream (by rw [signedCount]; decide) signedSites
    hQ hin hProj hws hinj hN hNs h hA
  have linked := linkOkMapped_of_laneLinkMapped signedStream lane nodeParentEarlier
  exact ⟨stream_of_laneLinkMapped signedStream (by rw [signedCount]; decide) lane,
    canonical_linked signedScheduleMap linked, pad⟩

end Multiproof.SmallCaps

end

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Multiproof.Plan

def powOffsets (e : PE6 × Nat) (ends : Nat × Nat) : Bool :=
  match e.1.k with
  | .fs _ _ => decide (toSigned e.2 = e.2 ∧ ends.1 = ends.2)
  | _ => true

noncomputable def powAddressesAgree : Bool :=
  (List.zipWith powOffsets planP17.zipIdx ((offsL planP17 1).zip (offsL signedPlan 1))).all id

theorem powAddressesChecked : powAddressesAgree = true := by
  decide +kernel

theorem signedPowAddress {i st grind : Nat} (hi : i < planP17.length)
    (hk : (planP17.getD i default).k = .fs st grind) :
    toSigned i = i ∧ ansLane6 planP17 i = ansLane6 signedPlan i := by
  have hs : i < signedPlan.length := by rwa [signedCount, ← rawCount]
  have offsets_len (p : List PE6) (acc : Nat) : (offsL p acc).length = p.length+1 := by
    induction p generalizing acc with
    | nil => rfl
    | cons e es ih => simp [offsL, ih]
  have h₁ : i < (offsL planP17 1).length := by rw [offsets_len]; omega
  have h₂ : i < (offsL signedPlan 1).length := by rw [offsets_len]; omega
  have get : (planP17.zipIdx)[i]? = some (planP17.getD i default, i) := by
    rw [List.getElem?_zipIdx]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  let a := (offsL planP17 1)[i]'h₁
  let b := (offsL signedPlan 1)[i]'h₂
  have zipped : (List.zipWith powOffsets planP17.zipIdx
      ((offsL planP17 1).zip (offsL signedPlan 1)))[i]? =
      some (powOffsets (planP17.getD i default, i) (a,b)) := by
    rw [List.getElem?_zipWith, get]
    have hz : ((offsL planP17 1).zip (offsL signedPlan 1))[i]? = some (a,b) :=
      List.getElem?_zip_eq_some.mpr ⟨by simp [a, List.getElem?_eq_getElem h₁],
        by simp [b, List.getElem?_eq_getElem h₂]⟩
    simp [hz]
  have hmem := List.mem_of_getElem? zipped
  have check := (List.all_eq_true.mp powAddressesChecked) _ hmem
  simp only [id, powOffsets, hk, decide_eq_true_eq] at check
  have sameEntry := (signedSameEntry i hi).2
  rw [check.1] at sameEntry
  have ha : eLane6 planP17 i = eLane6 signedPlan i := by
    rw [← eLaneF_eq, ← eLaneF_eq]
    simp only [eLaneF, Nat.min_eq_left hi.le, Nat.min_eq_left hs.le,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem h₂, Option.getD_some]
    exact congrArg (· / 8) check.2
  exact ⟨check.1, by simp only [ansLane6, ha, sameEntry]⟩

theorem signedAnswer (ws : List Word) {i : Nat} (hi : i < planP17.length) :
    aOf (semanticTrace ws) i = aOf (physicalTrace ws) (toSigned i) := by
  have hc : i < (semanticTrace ws).length := by simpa [semanticTrace] using hi
  have hp : toSigned i < (physicalTrace ws).length := by
    simpa only [physicalTrace, decode6_length] using (signedSameEntry i hi).1
  have get (tr : Trace) (j : Nat) (h : j < tr.length) :
      tr.getD j dflt = tr.getD j default := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  unfold aOf
  rw [get _ _ hc, get _ _ hp]
  unfold semanticTrace
  rw [toCanonical_at _ _ _ hi]
  rfl

end Multiproof.SmallCaps
