import Batteries.Tactic.OpenPrivate
import Lvm6Inner4SpD8Sound

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Node

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm.Bits Lvm.BitsTab Lvm.Wots Lvm.KSponge
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Ty (TInst6 WiringRelE NoE3 wiringRelE_iff)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8
open scoped NNReal ENNReal


/-! ### 2a. Static 4-ary Plan Helpers (`plan4OkB`, `eLane6_step`, `QIn4`, `PowLanes6`, `stream_of_laneLink4` & `traceDigest`) -/

/-- Extract the core byte-alignment facts of `plan4OkB P os = true`. -/
theorem plan4OkB_facts {P : List PE6} {os : List Open4Q} (h : plan4OkB P os = true) :
    2 ≤ P.length ∧
    P.getD 0 default = ⟨.q0, 7⟩ ∧
    (∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 ∧ (P.getD i default).len ≤ queryCap) ∧
    hashedLen6 P ≤ 8 * 2 ^ 16 := by
  simp only [plan4OkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h2, h0⟩, htail⟩, _⟩, _⟩, hlen⟩ := h
  refine ⟨h2, h0, fun i hi1 hi => ?_, hlen⟩
  have hm : P.getD i default ∈ P.tail := by
    cases P with
    | nil => simp at hi
    | cons a l =>
      have hi' : i - 1 < l.length := by simp at hi; omega
      have heq : (a :: l).getD i default = l[i - 1] := by
        cases i with
        | zero => omega
        | succ k =>
          have hk : k < l.length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rw [heq]; exact List.getElem_mem hi'
  exact htail _ hm

private theorem slenS_append4 (a b : List ℕ) : slenS (a ++ b) = slenS a + slenS b := by
  simp [slenS, List.map_append, List.sum_append]

/-- For `1 ≤ i ≤ P.length`, `bOff6 P i` is a multiple of 8 (`8 * eLane6 P i = bOff6 P i`). -/
theorem bOff6_mod8 {P : List PE6} (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0) :
    ∀ i ≤ P.length, 1 ≤ i → bOff6 P i % 8 = 0 ∧ 8 * eLane6 P i = bOff6 P i := by
  intro i
  induction i with
  | zero => intro _ h1; omega
  | succ k ih =>
    intro hk _
    cases k with
    | zero =>
      have hb1 : bOff6 P 1 = 48 := by simp [bOff6, lens6, slen1 h0 h2]
      simp [eLane6, hb1]
    | succ m =>
      obtain ⟨hm8, hmE⟩ := ih (by omega) (by omega)
      have hlen : (lens6 P).getD (m + 1) 0 = (P.getD (m + 1) default).len := by
        rw [Lvm6.Q.lens6_getD]
      have htake : (lens6 P).take (m + 2) = (lens6 P).take (m + 1) ++ [(P.getD (m + 1) default).len] := by
        have hlt : m + 1 < (lens6 P).length := by rw [Lvm6.Q.lens6_length]; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]
        have hget : (lens6 P)[m + 1] = (P.getD (m + 1) default).len := by
          rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
        simp [hget]
      have hstep : bOff6 P (m + 2) = bOff6 P (m + 1) + 40 + (P.getD (m + 1) default).len := by
        unfold bOff6
        rw [htake, slenS_append4]
        simp only [slenS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      have hdiv := hmod (m + 1) (by omega) (by omega)
      have hmod2 : bOff6 P (m + 2) % 8 = 0 := by omega
      exact ⟨hmod2, by change 8 * (bOff6 P (m + 2) / 8) = bOff6 P (m + 2); omega⟩

/-- Exact step equation `eLane6 P (i + 1) = eLane6 P i + 5 + len / 8` for `1 ≤ i < P.length`. -/
theorem eLane6_step4 {P : List PE6} (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i < P.length) :
    eLane6 P (i + 1) = eLane6 P i + 5 + (P.getD i default).len / 8 := by
  have h1 := (bOff6_mod8 h0 h2 hmod i (by omega) hi1).2
  have h2' := (bOff6_mod8 h0 h2 hmod (i + 1) (by omega) (by omega)).2
  have hlt : i < (lens6 P).length := by rw [Lvm6.Q.lens6_length]; omega
  have htake : (lens6 P).take (i + 1) = (lens6 P).take i ++ [(P.getD i default).len] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]
    have hget : (lens6 P)[i] = (P.getD i default).len := by
      rw [← Lvm6.Q.lens6_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    simp [hget]
  have hstep : bOff6 P (i + 1) = bOff6 P i + 40 + (P.getD i default).len := by
    unfold bOff6; rw [htake, slenS_append4]
    simp only [slenS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hd := hmod i hi1 hi
  omega

theorem bOff6_mono4 (P : List PE6) : ∀ {a b : ℕ}, a ≤ b → bOff6 P a ≤ bOff6 P b := by
  intro a b hab
  unfold bOff6
  have hpref : (lens6 P).take a <+: (lens6 P).take b := List.take_prefix_take_left (l := lens6 P) hab
  obtain ⟨rest, hr⟩ := hpref
  rw [← hr, slenS_append4]
  omega

theorem bOff6_end4 (P : List PE6) : bOff6 P P.length = hashedLen6 P := by
  rw [bOff6, hashedLen6_eq, List.take_of_length_le (by rw [Lvm6.Q.lens6_length])]

theorem eLane6_bound4 {P : List PE6} (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0)
    {ws : List Word} (hsz : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < P.length) :
    eLane6 P i + 5 + (P.getD i default).len / 8 ≤ ws.length := by
  have hstep := eLane6_step4 h0 h2 hmod hi1 hi
  have h8 := (bOff6_mod8 h0 h2 hmod (i + 1) (by omega) (by omega)).2
  have hle := bOff6_mono4 P (a := i + 1) (b := P.length) (by omega)
  have htot : bOff6 P P.length = hashedLen6 P := bOff6_end4 P
  omega

theorem ansLane6_bound4 {P : List PE6} (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0)
    {ws : List Word} (hsz : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi : i < P.length) :
    ansLane6 P i + 4 ≤ ws.length := by
  by_cases hi0 : i = 0
  · subst hi0
    have hb1 : bOff6 P 1 = 48 := by simp [bOff6, lens6, slen1 h0 h2]
    have hle := bOff6_mono4 P (a := 1) (b := P.length) (by omega)
    have htot : bOff6 P P.length = hashedLen6 P := bOff6_end4 P
    unfold ansLane6; simp only [↓reduceIte]; omega
  · have h1 := eLane6_bound4 h0 h2 hmod hsz (by omega) hi
    unfold ansLane6; rw [ite_eq_right hi0]; omega

/-- O(N) static check that every non-`.fs` entry `i > 0` in `P` lies inside `[o.i0, o.i0 + o.t * (1 + o.path4))`
for some `o ∈ os` with exact leaf length `o.row` at `(i - o.i0) % (1 + o.path4) = 0` and `128` otherwise! -/
def nonFsCovered4B (P : List PE6) (os : List Open4Q) : Bool :=
  P.zipIdx.all fun x =>
    let e := x.1
    let i := x.2
    if i == 0 then true
    else
      match e.k with
      | .fs _ _ => true
      | _ =>
        os.any fun o =>
          decide (o.i0 ≤ i ∧ i < o.i0 + o.t * (1 + o.path4)) &&
          if (i - o.i0) % (1 + o.path4) == 0 then e.len == o.row
          else e.len == nodePayloadBytes4W

/-- O(N) check that every opening `o ∈ os` has contiguous leaf/node lengths matching `o.row` and `128`. -/
def openSliceLens4B (P : List PE6) (os : List Open4Q) : Bool :=
  os.all fun o =>
    let slice := (P.drop o.i0).take (o.t * (1 + o.path4))
    decide (slice.length = o.t * (1 + o.path4)) &&
    slice.zipIdx.all fun x =>
      if x.2 % (1 + o.path4) == 0 then x.1.len == o.row
      else x.1.len == nodePayloadBytes4W

private theorem padLane_lt64 (H q : ℕ) : Lvm.QLink.padLane H q < 2 ^ 64 := by
  exact (RecursionFast.ofLE_lt _).trans_le (by simp)

private theorem qltEntries6_length_indep (P : List PE6) (lay₁ lay₂ : Layout6) :
    (qltEntries6 P lay₁).length = (qltEntries6 P lay₂).length := by
  have hfm : ∀ (l : List (PE6 × ℕ)),
      (l.filterMap fun x => match x.1.k with
        | .fs st _ => some (lay₁.sb + eLane6 P x.2, lay₁.sb + ansLane6 P st, x.1.len)
        | .seed => some (lay₁.sb + eLane6 P x.2, lay₁.sb + ansLane6 P 0, x.1.len)
        | _ => none).length =
      (l.filterMap fun x => match x.1.k with
        | .fs st _ => some (lay₂.sb + eLane6 P x.2, lay₂.sb + ansLane6 P st, x.1.len)
        | .seed => some (lay₂.sb + eLane6 P x.2, lay₂.sb + ansLane6 P 0, x.1.len)
        | _ => none).length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons]
      cases x.1.k <;> simp [ih]
  unfold qltEntries6
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]
  exact congrArg (fun n => 2 + n + (17 * Lvm.QLink.nBlk (hashedLen6 P) - hashedLen6 P / 8)) (hfm P.zipIdx)

/-- **Algebraic ZERO-OOM `QOk4` constructor**: derives full `QOk4 P os lay` directly from
`plan4OkB P os = true` + `qltEntries6F.length` (from `plans4_verified`), WITHOUT forcing
`qltEntries6F` entries inside `decide +kernel`! -/
theorem qOk4_of_plan4OkB {P : List PE6} {os : List Open4Q} {lay : Layout6}
    (hplan : plan4OkB P os = true) (hm : lay.m = 16)
    (hqlen : (qltEntries6F P ⟨0, 0, 0, 0, 16, 6, lay.aQ, 0⟩).length ≤ 2 ^ lay.aQ)
    (hhT : hashedLen6 P / 8 + 17 ≤ 2 ^ 16)
    (hhPad : 17 * Lvm.QLink.nBlk (hashedLen6 P) + 4 ≤ 2 ^ 16)
    (hopens : ∀ o ∈ os, 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧ o.row % 8 = 0 ∧ o.row < 2 ^ 64) :
    QOk4 P os lay := by
  obtain ⟨h2, h0, htail, hsz⟩ := plan4OkB_facts hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 := fun i h1 hi => (htail i h1 hi).1
  have hfsAll : ∀ x ∈ P.zipIdx, match x.1.k with
      | .fs st _ => 1 ≤ x.2 ∧ st < x.2 ∧ 32 ≤ x.1.len
      | _ => True := by
    simp only [plan4OkB, Bool.and_eq_true] at hplan
    have hall := List.all_eq_true.mp hplan.1.1.2
    intro x hx
    have h := hall x hx
    cases hk : x.1.k with
    | fs st g => rw [hk] at h; exact of_decide_eq_true h
    | _ => trivial
  have hws : hashedLen6 P ≤ 8 * (List.replicate (2 ^ 16) (0 : Word)).length := by
    rw [List.length_replicate]; exact hsz
  have hqlen' : (qltEntries6 P lay).length ≤ 2 ^ lay.aQ := by
    rw [qltEntries6_length_indep P lay ⟨0, 0, 0, 0, 16, 6, lay.aQ, 0⟩, ← qltEntries6F_eq]
    exact hqlen
  refine ⟨hqlen', ?_, by rw [hm]; exact hhT, by rw [hm]; exact hhPad, hopens⟩
  intro e he
  rw [hm]
  simp only [qltEntries6, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (hhead | hmid) | hpad
  · rcases hhead with rfl | rfl
    · dsimp only
      refine ⟨by omega, by omega, by omega, by omega, by unfold lane0C; decide⟩
    · dsimp only
      refine ⟨by omega, by omega, by omega, by omega, by unfold lane1C6; decide⟩
  · rw [List.mem_filterMap] at hmid
    obtain ⟨x, hxMem, hxEq⟩ := hmid
    have hxi := List.mem_zipIdx_iff_getElem?.mp hxMem
    have hiLt : x.2 < P.length := by
      have : P[x.2]? = some x.1 := by simpa using hxi
      exact (List.getElem?_eq_some_iff.mp this).1
    have hget : P.getD x.2 default = x.1 := by
      rw [List.getD_eq_getElem?_getD, show P[x.2]? = some x.1 by simpa using hxi]; rfl
    have hfs := hfsAll x hxMem
    cases hk : x.1.k with
    | fs st g =>
      rw [hk] at hxEq hfs
      simp only [Option.some.injEq] at hxEq
      subst hxEq
      have heB := eLane6_bound4 h0len h2 hmod hws hfs.1 hiLt
      have haB := ansLane6_bound4 h0len h2 hmod hws (by omega : st < P.length)
      have hcap := (htail x.2 hfs.1 hiLt).2
      rw [hget] at hcap
      simp only [List.length_replicate] at heB haB
      have hqc : queryCap < 2 ^ 64 := by unfold queryCap; decide
      dsimp only; omega
    | seed =>
      rw [hk] at hxEq
      simp only [Option.some.injEq] at hxEq
      subst hxEq
      have hi1 : 1 ≤ x.2 := by
        by_contra h0'
        have hx0 : x.2 = 0 := by omega
        rw [hx0, h0] at hget
        rw [← hget] at hk
        simp at hk
      have heB := eLane6_bound4 h0len h2 hmod hws hi1 hiLt
      have haB := ansLane6_bound4 h0len h2 hmod hws (by omega : 0 < P.length)
      have hcap := (htail x.2 hi1 hiLt).2
      rw [hget] at hcap
      simp only [List.length_replicate] at heB haB
      have hqc : queryCap < 2 ^ 64 := by unfold queryCap; decide
      dsimp only; omega
    | q0 | leaf | node _ _ _ _ _ => rw [hk] at hxEq; cases hxEq
  · rw [List.mem_map] at hpad
    obtain ⟨k, hk, rfl⟩ := hpad
    have hkLt := List.mem_range.mp hk
    have hpl := padLane_lt64 (hashedLen6 P) (hashedLen6 P / 8 + k)
    dsimp only; omega

/-- Fast O(N) static plan/opening checks for BOTH `Leaf4` (`planLeaf4_t8`) and `Pure4` (`planPure4_t7`)
(ZERO `qltEntries6F` forcing and ZERO `eLane6` calls inside `decide +kernel`!). -/
theorem plans4_static_facts :
    nonFsCovered4B planLeaf4_t8 opensLeaf4_t8 = true ∧
    nonFsCovered4B planPure4_t7 opensPure4_t7 = true ∧
    openSliceLens4B planLeaf4_t8 opensLeaf4_t8 = true ∧
    openSliceLens4B planPure4_t7 opensPure4_t7 = true ∧
    opensLeaf4_t8.all (fun o => decide (1 ≤ o.i0 ∧ 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧
      o.row % 8 = 0 ∧ o.row < 2 ^ 64 ∧ o.per * o.h ≤ 128 ∧ 0 < o.per ∧
      o.i0 + o.t * (1 + o.path4) ≤ planLeaf4_t8.length ∧ o.ce ≤ planLeaf4_t8.length)) = true ∧
    opensPure4_t7.all (fun o => decide (1 ≤ o.i0 ∧ 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧
      o.row % 8 = 0 ∧ o.row < 2 ^ 64 ∧ o.per * o.h ≤ 128 ∧ 0 < o.per ∧
      o.i0 + o.t * (1 + o.path4) ≤ planPure4_t7.length ∧ o.ce ≤ planPure4_t7.length)) = true ∧
    (List.range opensLeaf4_t8.length).all (fun k =>
      let o := opensLeaf4_t8.getD k default
      decide (o.pd0 + nDraws4 opensLeaf4_t8 k ≤ planLeaf4_t8.length)) = true ∧
    (List.range opensPure4_t7.length).all (fun k =>
      let o := opensPure4_t7.getD k default
      decide (o.pd0 + nDraws4 opensPure4_t7 k ≤ planPure4_t7.length)) = true ∧
    planLeaf4_t8.all (fun e => match e.k with | .fs _ g => decide (g ≤ 64) | _ => true) = true ∧
    planPure4_t7.all (fun e => match e.k with | .fs _ g => decide (g ≤ 64) | _ => true) = true ∧
    nBlkLeaf4_t8 = 1590 ∧
    nBlkPure4_t7 = 1163 := by
  decide +kernel

private theorem nBlk_eq4 (n : ℕ) : Lvm.QLink.nBlk n = Lvm.KSponge.nBlk n := rfl

theorem qOk4_leaf4 : QOk4 planLeaf4_t8 opensLeaf4_t8 lay6Leaf4 := by
  obtain ⟨_, hH, hN, hQ, hP, _, _, _, _, _⟩ := plans4_verified
  refine qOk4_of_plan4OkB hP rfl hQ (by rw [hH]; norm_num)
    (by rw [nBlk_eq4, hN]; norm_num) fun o ho => ?_
  have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.1 o ho
  simp only [decide_eq_true_eq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem qOk4_pure4 : QOk4 planPure4_t7 opensPure4_t7 lay6Pure4 := by
  obtain ⟨_, _, _, _, _, _, hH, hN, hQ, hP⟩ := plans4_verified
  refine qOk4_of_plan4OkB hP rfl hQ (by rw [hH]; norm_num)
    (by rw [nBlk_eq4, hN]; norm_num) fun o ho => ?_
  have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.2.1 o ho
  simp only [decide_eq_true_eq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Algebraic `eLane6` formula inside any opening `o ∈ os` verified by `openSliceLens4B`. -/
theorem eLane6_open_pos {P : List PE6} {os : List Open4Q}
    (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0)
    (hslice : openSliceLens4B P os = true) {o : Open4Q} (ho : o ∈ os) (hi0 : 1 ≤ o.i0)
    (hoBound : o.i0 + o.t * (1 + o.path4) ≤ P.length) :
    (∀ j ≤ o.t, eLane6 P (o.i0 + j * (1 + o.path4)) = eLane6 P o.i0 + posStride4 o * j) ∧
    (∀ j < o.t, ∀ lvl ≤ o.path4,
      eLane6 P (o.i0 + j * (1 + o.path4) + 1 + lvl) =
        eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * lvl) := by
  have hso := List.all_eq_true.mp hslice o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hso
  obtain ⟨hlenS, hallS⟩ := hso
  have hlenAt : ∀ d < o.t * (1 + o.path4),
      (P.getD (o.i0 + d) default).len = if d % (1 + o.path4) = 0 then o.row else nodePayloadBytes4W := by
    intro d hd
    have hmem : (((P.drop o.i0).take (o.t * (1 + o.path4)))[d]'(by rw [hlenS]; exact hd), d) ∈
        ((P.drop o.i0).take (o.t * (1 + o.path4))).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem (by rw [hlenS]; exact hd))
    have hc := hallS _ hmem
    have hget : ((P.drop o.i0).take (o.t * (1 + o.path4)))[d]'(by rw [hlenS]; exact hd) =
        P.getD (o.i0 + d) default := by
      rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]; rfl
    rw [hget] at hc
    by_cases hm0 : d % (1 + o.path4) = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hc ⊢; exact hc
    · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
      rw [ite_eq_right hm0]; exact hc
  have hstepNode : ∀ j < o.t, ∀ lvl ≤ o.path4,
      eLane6 P (o.i0 + j * (1 + o.path4) + 1 + lvl) =
        eLane6 P (o.i0 + j * (1 + o.path4)) + (5 + o.row / 8) + nodeStride4 * lvl := by
    intro j hj lvl
    induction lvl with
    | zero =>
      intro _
      have hd : j * (1 + o.path4) < o.t * (1 + o.path4) := Nat.mul_lt_mul_of_pos_right hj (by omega)
      have hst := eLane6_step4 h0 h2 hmod (i := o.i0 + j * (1 + o.path4)) (by omega) (by omega)
      have hlen0 := hlenAt (j * (1 + o.path4)) hd
      rw [Nat.mul_mod_left, ite_eq_left rfl] at hlen0
      rw [Nat.add_zero, hst, hlen0]; unfold nodeStride4; omega
    | succ lvl ih =>
      intro hlvl
      have hih := ih (by omega)
      have hd : j * (1 + o.path4) + 1 + lvl < o.t * (1 + o.path4) := by
        have : j * (1 + o.path4) + (1 + o.path4) ≤ o.t * (1 + o.path4) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
        omega
      have hst := eLane6_step4 h0 h2 hmod (i := o.i0 + j * (1 + o.path4) + 1 + lvl) (by omega) (by omega)
      have hlenL := hlenAt (j * (1 + o.path4) + 1 + lvl) hd
      have hne : (j * (1 + o.path4) + 1 + lvl) % (1 + o.path4) ≠ 0 := by
        rw [Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_right hne] at hlenL
      rw [show o.i0 + j * (1 + o.path4) + 1 + (lvl + 1) = (o.i0 + j * (1 + o.path4) + 1 + lvl) + 1 by omega,
        hst, show o.i0 + j * (1 + o.path4) + 1 + lvl = o.i0 + (j * (1 + o.path4) + 1 + lvl) by omega,
        hlenL, show o.i0 + (j * (1 + o.path4) + 1 + lvl) = o.i0 + j * (1 + o.path4) + 1 + lvl by omega, hih]
      unfold nodeStride4 nodePayloadBytes4W; omega
  have hpos : ∀ j ≤ o.t, eLane6 P (o.i0 + j * (1 + o.path4)) = eLane6 P o.i0 + posStride4 o * j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hih := ih (by omega)
      have hn := hstepNode j (by omega) o.path4 le_rfl
      rw [show o.i0 + (j + 1) * (1 + o.path4) = o.i0 + j * (1 + o.path4) + 1 + o.path4 by ring, hn, hih]
      unfold posStride4; ring
  exact ⟨hpos, fun j hj lvl hlvl => by rw [hstepNode j hj lvl hlvl, hpos j (by omega)]⟩

/-- Every entry `0 < i < P.length` of a covered 4-ary plan has `lw ws (eLane6 P i) = (P.getD i default).len`. -/
theorem lane_len_of_laneLink4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0)
    (hcov : nonFsCovered4B P os = true) (hslice : openSliceLens4B P os = true)
    (hi0 : ∀ o ∈ os, 1 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ P.length)
    (hL : LaneLink4 P os ws) {i : ℕ} (hi : 0 < i) (hiLt : i < P.length) :
    Lvm.QLink.lw ws (eLane6 P i) = (P.getD i default).len := by
  have hmem : (P[i], i) ∈ P.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hiLt)
  have hc := List.all_eq_true.mp hcov _ hmem
  have hget : P[i] = P.getD i default := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]; rfl
  rw [hget] at hc
  simp only [beq_false_of_ne (Nat.ne_of_gt hi), Bool.false_eq_true, ↓reduceIte] at hc
  cases hk : (P.getD i default).k with
  | fs st g => exact (hL.fsLen i hiLt st g hk).1
  | q0 | seed | leaf | node _ _ _ _ _ =>
    rw [hk] at hc
    obtain ⟨o, ho, hoc⟩ := List.any_eq_true.mp hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hoc
    obtain ⟨⟨hle1, hlt2⟩, hlenC⟩ := hoc
    obtain ⟨hPos, hNode⟩ := eLane6_open_pos h0 h2 hmod hslice ho (hi0 o ho).1 (hi0 o ho).2
    set d := i - o.i0
    set j := d / (1 + o.path4)
    set r := d % (1 + o.path4)
    have hjLt : j < o.t := by
      have : d < o.t * (1 + o.path4) := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this
    have hiEq : i = o.i0 + j * (1 + o.path4) + r := by
      have hdm : (1 + o.path4) * j + r = d := Nat.div_add_mod d (1 + o.path4)
      have hmc : j * (1 + o.path4) = (1 + o.path4) * j := Nat.mul_comm _ _
      omega
    have hlenC' : (if r == 0 then (P.getD i default).len == o.row else (P.getD i default).len == nodePayloadBytes4W) = true := hlenC
    by_cases hr0 : r = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hlenC'
      rw [hlenC', hiEq, hr0, Nat.add_zero, hPos j (by omega)]
      exact hL.openLeafLen o ho j hjLt
    · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hlenC'
      have hlvl : r - 1 < o.path4 := by have : r < 1 + o.path4 := Nat.mod_lt d (by omega); omega
      rw [hlenC', show i = o.i0 + j * (1 + o.path4) + 1 + (r - 1) by omega, hNode j hjLt (r - 1) (by omega)]
      exact (hL.openNode4 o ho j hjLt (r - 1) hlvl).1

/-- **Stream-to-trace identity for 4-ary plans**: `(wordsBytes ws).take (hashedLen6 P) = tagTrace :: traceBytes (decode6 P ws)`. -/
theorem stream_of_laneLink4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hcov : nonFsCovered4B P os = true)
    (hslice : openSliceLens4B P os = true) (hi0 : ∀ o ∈ os, 1 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ P.length)
    (hL : LaneLink4 P os ws) :
    (wordsBytes ws).take (hashedLen6 P) = tagTrace :: traceBytes (decode6 P ws) := by
  obtain ⟨h2, h0, htail, _⟩ := plan4OkB_facts hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 := fun i h1 hi => (htail i h1 hi).1
  have hlen : hashedLen6 P ≤ (wordsBytes ws).length := by rw [wordsBytes_length]; exact hL.size
  have hge48 : 48 ≤ hashedLen6 P := by
    have hb1 : bOff6 P 1 = 48 := by simp [bOff6, lens6, slen1 h0len h2]
    have hle := bOff6_mono4 P (a := 1) (b := P.length) (by omega)
    have htot : bOff6 P P.length = hashedLen6 P := bOff6_end4 P
    omega
  have htake16 : (wordsBytes ws).take 16 = enc64 lane0C ++ enc64 lane1C6 := by
    have h2w : 2 ≤ ws.length := by have := hL.size; omega
    have e : ws.take 2 = [ws.getD 0 0, ws.getD 1 0] := by
      rcases ws with _ | ⟨a, _ | ⟨b, ws⟩⟩ <;> simp_all
    rw [show (16 : ℕ) = 8 * 2 from rfl, wordsBytes_take, e, ← hL.c0, ← hL.c1]; rfl
  have hbyte0 : (wordsBytes ws).head? = some tagTrace := by
    have h := congrArg List.head? htake16
    rw [first16_6, List.head?_take] at h
    simpa [tagTrace] using h
  have hw : WfAt (wordsBytes ws) 1 (lens6 P) := by
    refine wfAt_of _ _ _ fun i hi => ?_
    rw [lens6_length] at hi
    rw [lens6_getD]
    by_cases hi0' : i = 0
    · subst hi0'
      rw [h0len]
      simp only [slenS, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      rw [drop_take_of_take (m := 16) (by omega), htake16, first16_6]; decide
    · have e := (bOff6_mod8 h0len h2 hmod i (by omega) (by omega)).2
      simp only [bOff6] at e
      rw [← e, show (8 : ℕ) = 8 * 1 from rfl, wordsBytes_slice]
      have hb := lane_len_of_laneLink4 h0len h2 hmod hcov hslice hi0 hL (by omega) hi
      have hle : eLane6 P i < ws.length := by
        have := eLane6_bound4 h0len h2 hmod hL.size (by omega) hi; omega
      rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hle, Option.toList_some]
      show wordBytes _ ++ [] = _
      rw [List.append_nil, wordBytes, ← hb, Lvm.QLink.lw, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hle, Option.getD_some]
  have ht := take_readEntries (wordsBytes ws) (lens6 P) 1 hw (by rw [← hashedLen6_eq]; exact hlen)
  rw [hashedLen6_eq, List.take_add, List.take_one, hbyte0, Option.toList_some, ht]
  rfl

/-- **Trace-digest extraction for BOTH children (`copy ∈ {0, 1}`)** from `SGoodInner4_half_digest` + `LaneLink4` + `PadOkB`! -/
theorem traceDigest_of_sGood4 {P : List PE6} {os : List Open4Q} {M : Mem}
    {q : Stack} {copy : ℕ} {isB2S isB2K : Bool}
    (hcopy : copy = 0 ∨ copy = 1)
    (hS : SGoodInner4 isB2S q)
    (hplan : plan4OkB P os = true) (hcov : nonFsCovered4B P os = true)
    (hslice : openSliceLens4B P os = true) (hi0 : ∀ o ∈ os, 1 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ P.length)
    (hL : LaneLink4 P os (wsOf M)) (hPad : PadOkB (wordsBytes (wsOf M)) (hashedLen6 P))
    (hB : Lvm.KSponge.nBlk (hashedLen6 P) = if copy = 0 then B0Of isB2S else 1590)
    (hBK : Lvm.KSponge.nBlk (hashedLen6 P) = if copy = 0 then (if isB2K then 1163 else 1590) else 1590)
    (hstream : ∀ j < 2 ^ 15, M.k (sbC + j) = FK.ofBF64 (q (2 ^ 15 * (10 + copy) + j)))
    (hmd : ∀ l < 4, M.k (sigI4.md + l) =
      FK.ofBF64 (yOf4 q l (if copy = 0 then (if isB2K then 1162 else 1589) else 2048 + 1589))) :
    digAt M.k sigI4.md = traceDigest (decode6 P (wsOf M)) := by
  have hcopyLt : copy < 2 := by rcases hcopy with rfl | rfl <;> decide
  have hBle : Lvm.KSponge.nBlk (hashedLen6 P) ≤ 1590 := by
    rw [hB]; split_ifs
    · cases isB2S <;> decide
    · exact le_rfl
  have hrowByte : ∀ x < 1590, ∀ b < 136,
      rowByte4 (mOf4 q copy x) b = (wordsBytes (wsOf M)).getD (136 * x + b) 0 := by
    intro x hx b hb
    have hj : 17 * x + b / 8 < 2 ^ 15 := by omega
    have hbyte := byte_of_lane (wsOf M) (17 * x + b / 8) (b % 8) (Nat.mod_lt b (by decide))
    rw [show 8 * (17 * x + b / 8) + b % 8 = 136 * x + b by omega] at hbyte
    rw [hbyte]
    have hlane : lw (wsOf M) (17 * x + b / 8) = (K.lane (mOf4 q copy x (b / 8))).toNat := by
      have h1 : laneK (wsOf M) (17 * x + b / 8) = M.k (sbC + (17 * x + b / 8)) := laneK_wsOf M (by omega)
      have h2 := hstream (17 * x + b / 8) hj
      rw [h2] at h1
      have h3 := congrArg (fun u : FK => u.val.toNat) h1
      simpa only [laneK_val, mOf4, FK.ofBF64, K.lane, Nat.add_comm] using h3
    rw [hlane, rowByte4]
    have hsh : (K.lane (mOf4 q copy x (b / 8)) >>> (8 * (b % 8)).toUInt64).toUInt8.toNat =
        (K.lane (mOf4 q copy x (b / 8))).toNat / 256 ^ (b % 8) % 256 := by
      rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hmod : (8 * (b % 8)).toUInt64.toNat % 64 = 8 * (b % 8) := by
        have : b % 8 < 8 := Nat.mod_lt b (by decide)
        interval_cases (b % 8) <;> decide
      rw [hmod, show (2 : ℕ) ^ (8 * (b % 8)) = 256 ^ (b % 8) by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]]
    apply UInt8.toNat_inj.mp
    rw [hsh]; simp [Nat.toUInt8]
  have hpadK : Lvm.KSponge.PadOk (fun i => rowByte4 (mOf4 q copy i)) (hashedLen6 P) := by
    intro p hp1 hp2
    have hr : RecursionFast.Keccak.rate = 136 := rfl
    rw [hr] at hp2
    have hpi : p / 136 < 1590 := by omega
    have hpm : p % 136 < 136 := Nat.mod_lt p (by decide)
    dsimp only
    rw [hr, hrowByte (p / 136) hpi (p % 136) hpm, show 136 * (p / 136) + p % 136 = p by omega]
    exact hPad p hp1 (by rw [show 136 = RecursionFast.Keccak.rate from rfl] at hp2; exact hp2)
  have hdig := SGoodInner4_half_digest hS copy hcopyLt (hashedLen6 P) hB hpadK
  have hrowIdx : 2048 * copy + (Lvm.KSponge.nBlk (hashedLen6 P) - 1) =
      if copy = 0 then (if isB2K then 1162 else 1589) else 2048 + 1589 := by
    rw [hBK]; rcases hcopy with rfl | rfl <;> (try cases isB2K) <;> decide
  have hmdDig : digAt M.k sigI4.md = Lvm.KSponge.stDigest (yState4 q (2048 * copy + (Lvm.KSponge.nBlk (hashedLen6 P) - 1))) := by
    rw [hrowIdx]
    exact Lvm6.QK.W.digAt_of_cells6 (Yt := fun i l => yOf4 q l i) hmd
  have hstreamEq : Lvm.KSponge.streamOf (fun i => rowByte4 (mOf4 q copy i)) (hashedLen6 P) =
      (wordsBytes (wsOf M)).take (hashedLen6 P) := by
    have hlenWs : hashedLen6 P ≤ (wordsBytes (wsOf M)).length := by rw [wordsBytes_length]; exact hL.size
    apply List.ext_getElem (by simp [Lvm.KSponge.streamOf, hlenWs])
    intro p hp1 _
    have hpL : p < hashedLen6 P := by simpa [Lvm.KSponge.streamOf] using hp1
    have hpi : p / 136 < 1590 := by
      have : p / 136 < Lvm.KSponge.nBlk (hashedLen6 P) := by
        unfold Lvm.KSponge.nBlk; have : RecursionFast.Keccak.rate = 136 := rfl; rw [this]; omega
      omega
    simp only [Lvm.KSponge.streamOf, List.getElem_ofFn, List.getElem_take]
    change rowByte4 (mOf4 q copy (p / 136)) (p % 136) = _
    rw [hrowByte (p / 136) hpi (p % 136) (Nat.mod_lt p (by decide)),
      show 136 * (p / 136) + p % 136 = p by omega, List.getD_eq_getElem _ _ (by omega)]
  rw [hmdDig, hdig, hstreamEq, stream_of_laneLink4 hplan hcov hslice hi0 hL]
  rfl

/-- Build `QIn4 P os lay (wsOf M) M` from static layout facts + `BITS` rows + flag = 1. -/
theorem qIn4_of_bits4 {P : List PE6} {os : List Open4Q} {lay : Layout6} {ly : Lay} {z : ℕ → FK}
    (hsb : lay.sb = sbC) (hfg : lay.fg = pbC + 1) (hqt : lay.qt = qtC) (hm : lay.m = 16)
    (hflag : (memOf ly z).k (pbC + 1) = 1)
    (hcst : ly.cst = [(zC, [0]), (qtC, qltData6 P lay)])
    (hper : ∀ o ∈ os, o.per * o.h ≤ 128 ∧ 0 < o.per)
    (hpdBound : ∀ k < os.length, ∀ qIdx < nDraws4 os k,
      ansLane6 P ((os.getD k default).pd0 + qIdx) + 2 ≤ 2 ^ 16)
    (hposBits : ∀ k < os.length, ∀ l < 2, ∀ qIdx < nDraws4 os k,
      ∃ wv : FK, (memOf ly z).k ((posSpec4 P os lay k l).wc qIdx) = wv ∧
        ∀ zz < 64, (memOf ly z).k ((posSpec4 P os lay k l).oc zz qIdx) = ⟨(BOut.bit zz).word wv.val⟩) :
    QIn4 P os lay (wsOf (memOf ly z)) (memOf ly z) := by
  set M := memOf ly z
  refine ⟨by rw [hfg]; exact hflag,
    fun x hx => by rw [hsb, laneK_wsOf M (hm ▸ hx)],
    fun j hj => by rw [hqt]; exact qlt_of_cst_aux hcst z hj,
    fun k hk j hj zz hzz => ?_⟩
  set o := os.getD k default
  have hoMem : o ∈ os := by
    have hoEq : o = os[k] := by
      simp only [o, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [hoEq]; exact List.getElem_mem hk
  obtain ⟨hph128, hperPos⟩ := hper o hoMem
  set qIdx := j / o.per
  set n := j % o.per * o.h + zz
  have hnLt : n < usedBits4 os k := by
    change n < o.per * o.h
    have hrem : j % o.per < o.per := Nat.mod_lt j hperPos
    have hmul : j % o.per * o.h + o.h ≤ o.per * o.h := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right o.h hrem
    omega
  have hn128 : n < 128 := lt_of_lt_of_le hnLt hph128
  have hqLt : qIdx < nDraws4 os k := by
    change qIdx < (o.t + o.per - 1) / o.per
    have hmd : o.per * qIdx ≤ j := Nat.mul_div_le j o.per
    have hj1 : j + 1 ≤ o.t := hj
    have hmul : o.per * (qIdx + 1) ≤ o.t + o.per - 1 := by
      have : o.per * (qIdx + 1) = o.per * qIdx + o.per := Nat.mul_succ _ _
      omega
    have h1 := Nat.div_le_div_right (c := o.per) hmul
    rwa [Nat.mul_div_right _ hperPos] at h1
  have hl2 : n / 64 < 2 := by omega
  have hzz64 : n % 64 < 64 := Nat.mod_lt n (by decide)
  obtain ⟨wv, hwc, hoc⟩ := hposBits k hk (n / 64) hl2 qIdx hqLt
  have hbitCell := hoc (n % 64) hzz64
  have hposEq : (posSpec4 P os lay k (n / 64)).oc (n % 64) qIdx = bitBase4 os lay k + o.h * j + zz := by
    simp only [posSpec4, posOut4, show 64 * (n / 64) + n % 64 = n by omega]
    have hdivN : n / o.h = j % o.per := by
      have hhPos : 0 < o.h := by omega
      rw [show n = zz + o.h * (j % o.per) by ring, Nat.add_mul_div_left _ _ hhPos, Nat.div_eq_of_lt hzz, zero_add]
    have hmodN : n % o.h = zz := by
      rw [show n = zz + o.h * (j % o.per) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzz]
    have hjRec : qIdx * o.per + j % o.per = j := by
      have hdm : o.per * qIdx + j % o.per = j := Nat.div_add_mod j o.per
      have hmc : qIdx * o.per = o.per * qIdx := Nat.mul_comm _ _
      omega
    rw [hdivN, hmodN, hjRec, ite_eq_left ⟨hnLt, hj⟩]
  rw [hposEq] at hbitCell
  change M.k (bitBase4 os lay k + o.h * j + zz) = _
  rw [hbitCell]
  have hbound : ansLane6 P (o.pd0 + qIdx) + n / 64 < 2 ^ 16 := by
    have hpd := hpdBound k hk qIdx hqLt
    change ansLane6 P (o.pd0 + qIdx) + 2 ≤ 2 ^ 16 at hpd
    omega
  have hwcEq : M.k (sbC + (ansLane6 P (o.pd0 + qIdx) + n / 64)) = wv := by
    change M.k (sbC + ansLane6 P (o.pd0 + qIdx) + n / 64) = wv at hwc
    rwa [← Nat.add_assoc]
  have hlw : Lvm.QLink.lw (wsOf M) (ansLane6 P (o.pd0 + qIdx) + n / 64) = wv.val.toNat := by
    rw [← laneK_val, laneK_wsOf M hbound, hwcEq]
  unfold ansBit6
  rw [hlw]
  change FK.mk ((BOut.bit (n % 64)).word wv.val) = if wv.val.toNat.testBit (n % 64) then 1 else 0
  have hwb := Lvm.QSig.SigH.w64_bit wv.val hzz64
  change w64 ((BOut.bit (n % 64)).word wv.val) = _
  rw [hwb, Lvm.QSig.SigH.ubit_testBit]

/-- Extract `PowLanes6 P (wsOf (memOf ly z))` from `powAnsOf P` auxiliary blocks + `ARowHolds`. -/
theorem powLanes4_of_rows {P : List PE6} {os : List Open4Q} {ly : Lay} {z : ℕ → FK}
    (hplan : plan4OkB P os = true)
    (hg64 : P.all (fun e => match e.k with | .fs _ g => decide (g ≤ 64) | _ => true) = true)
    (hpow : ∀ a ∈ powAnsOf P, ∃ bw, powBlk a.2 bw a.1 ∈ ly.aux)
    (hrow : ∀ b ∈ ly.aux, ∀ r ∈ b.rows, ARowHolds ly z 0 r)
    (hsz : hashedLen6 P ≤ 8 * (wsOf (memOf ly z)).length) :
    PowLanes6 P (wsOf (memOf ly z)) := by
  obtain ⟨h2, h0, htail, _⟩ := plan4OkB_facts hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 := fun i h1 hi => (htail i h1 hi).1
  intro i hi st g hk
  by_cases hg0 : g = 0
  · subst hg0; exact ((wsOf (memOf ly z)).getD _ 0).isLt
  have hgLe : g ≤ 64 := by
    have hm : P.getD i default ∈ P := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have h1 := List.all_eq_true.mp hg64 _ hm
    rw [hk] at h1; exact of_decide_eq_true h1
  have hmem : (sbC + ansLane6 P i, g) ∈ powAnsOf P := by
    unfold powAnsOf
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    have hpa : P.toArray.getD i default = P.getD i default := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
    rw [hpa, hk]
    simp only [if_pos (Nat.one_le_iff_ne_zero.mpr hg0), Lvm6.Q.ansLaneF_eq]
  obtain ⟨bw, hb⟩ := hpow _ hmem
  have h1 := powRange_sem ly z 0 g hgLe (fun j => .word (bw + j) 0)
    (.cell ⟨.K, sbC + ansLane6 P i + 2, []⟩) (fun j => ⟨bw + j, 0, rfl⟩) rfl (hrow _ hb)
  have hk2 : Lvm.kToNat ((memOf ly z).k (sbC + (ansLane6 P i + 2))) < 2 ^ (64 - g) := by
    have h1' : Lvm.kToNat ((memOf ly z).k (sbC + ansLane6 P i + 2)) < 2 ^ (64 - g) := h1
    rwa [← Nat.add_assoc]
  set M := memOf ly z
  have hb4 : ansLane6 P i + 4 ≤ (wsOf M).length := ansLane6_bound4 h0len h2 hmod hsz hi
  have hlen : (wsOf M).length = 2 ^ 16 := wsOf_length M
  have hlk : laneK (wsOf M) (ansLane6 P i + 2) = M.k (sbC + (ansLane6 P i + 2)) :=
    laneK_wsOf M (by omega)
  have heq : Lvm.QLink.lw (wsOf M) (ansLane6 P i + 2) = Lvm.kToNat (laneK (wsOf M) (ansLane6 P i + 2)) := by
    simp [Lvm.QLink.lw, laneK, Lvm.kToNat]
  rw [heq, hlk]
  exact hk2

/-- Generic `BITS` output extraction from `StaticOk*.bits` + `blkRows_of_wiringRelE`. -/
theorem bitsOuts4 {ly : Lay} {z : ℕ → FK} {specs : List BSpec}
    (hbits : ∀ S ∈ specs, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ ly.aux ∧ outBlk6 S w x ∈ ly.aux)
    (hrow : ∀ b ∈ ly.aux, ∀ r ∈ b.rows, ARowHolds ly z 0 r) :
    ∀ S ∈ specs, ∀ x < S.n, ∃ wv : FK, (S.rd = true → (memOf ly z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf ly z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  intro S hS x hx
  obtain ⟨w, hb, ho⟩ := hbits S hS x hx
  exact rowBlk6_sound ly z S w x (hrow _ hb) (hrow _ ho)

/-- Extract `posSpecs4` bit outputs from `bitsOuts4`. -/
theorem posBits_of_outs4 {P : List PE6} {os : List Open4Q} {lay : Layout6} {ly : Lay} {z : ℕ → FK}
    {specs : List BSpec} (hsub : ∀ S ∈ posSpecs4 P os lay, S ∈ specs)
    (houts : ∀ S ∈ specs, ∀ x < S.n, ∃ wv : FK, (S.rd = true → (memOf ly z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf ly z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩) :
    ∀ k < os.length, ∀ l < 2, ∀ qIdx < nDraws4 os k,
      ∃ wv : FK, (memOf ly z).k ((posSpec4 P os lay k l).wc qIdx) = wv ∧
        ∀ zz < 64, (memOf ly z).k ((posSpec4 P os lay k l).oc zz qIdx) = ⟨(BOut.bit zz).word wv.val⟩ := by
  intro k hk l hl qIdx hqIdx
  have hmem : posSpec4 P os lay k l ∈ specs := hsub _ (by
    unfold posSpecs4
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp)
  obtain ⟨wv, h1, h2⟩ := houts _ hmem qIdx hqIdx
  refine ⟨wv, h1 rfl, fun zz hzz => ?_⟩
  have hout : (posSpec4 P os lay k l).out zz = .bit zz := Lvm.SigBits.getD_bit hzz
  have h3 := h2 zz (by simp [posSpec4, hzz]) (by rw [hout]; exact hzz)
  rwa [hout] at h3

/-! ## 3. 4-ary `walk4` `runSeq` Simulation & Stream Split (`VInner4Fast_runSeq_of_walk4`) -/

/-! ### 3.1. Decoded Trace, Answer Bits, and `reassemble4` Byte-Lane Lemmas -/

private theorem plan4OkB_full {P : List PE6} {os : List Open4Q} (h : plan4OkB P os = true) :
    2 ≤ P.length ∧
    P.getD 0 default = ⟨.q0, 7⟩ ∧
    (∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 ∧ (P.getD i default).len ≤ queryCap) ∧
    (∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g → 1 ≤ i ∧ st < i ∧ 32 ≤ (P.getD i default).len) ∧
    (∀ o ∈ os, 2 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ P.length ∧ 0 < o.per ∧ 0 < o.path4 ∧
      o.h = 2 * o.path4 + 6 ∧ o.ce + 4 ≤ o.i0) ∧
    hashedLen6 P ≤ 8 * 2 ^ 16 := by
  obtain ⟨h2, h0, htail, hlen⟩ := plan4OkB_facts h
  simp only [plan4OkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hfsAll⟩, hosAll⟩, _⟩ := h
  refine ⟨h2, h0, htail, fun i hi st g hk => ?_, fun o ho => hosAll o ho, hlen⟩
  have hmem : (P.getD i default, i) ∈ P.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have h1 := hfsAll _ hmem
  simpa only [hk, decide_eq_true_eq] using h1

private theorem take16_of_laneLink4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws) :
    (wordsBytes ws).take 16 = enc64 lane0C ++ enc64 lane1C6 := by
  obtain ⟨h2, h0, _, _, _, _⟩ := plan4OkB_full hplan
  have h2ws : 2 ≤ ws.length := by
    have hge : 48 ≤ hashedLen6 P := by
      have h0e : bOff6 P 1 = 48 := by
        have hlen0 : (lens6 P).take 1 = [7] := by
          cases P with
          | nil => simp at h2
          | cons p0 ps =>
            simp only [List.getD_cons_zero] at h0
            simp [lens6, h0]
        simp only [bOff6, hlen0, Lvm.QLink.slenS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rfl
      have hm := bOff6_mono4 P (by omega : 1 ≤ P.length)
      rw [bOff6_end4, h0e] at hm; exact hm
    have := hlink.size; omega
  have e : ws.take 2 = [ws.getD 0 0, ws.getD 1 0] := by
    rcases ws with _ | ⟨a, _ | ⟨b, ws⟩⟩ <;> simp_all
  rw [show (16 : ℕ) = 8 * 2 from rfl, wordsBytes_take, e, ← hlink.c0, ← hlink.c1]
  rfl

theorem qOf_zero_of_laneLink4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws) :
    Lvm.Replay.qOf (decode6 P ws) 0 = ⟨q0Inner4.toArray⟩ := by
  obtain ⟨h2, h0, _, _, _, _⟩ := plan4OkB_full hplan
  apply Lvm6.Q.ba_of_bl
  change Lvm.Replay.bl (Lvm.Replay.qOf (decode6 P ws) 0) = Lvm.Replay.bl ⟨q0Inner4.toArray⟩
  rw [bl_qOf6 P ws (by omega), h0, Lvm.Replay.bl_mk]
  show ((wordsBytes ws).drop 9).take 7 = q0Inner4
  rw [Lvm.QLink.drop_take_of_take (m := 16) (by omega), take16_of_laneLink4 hplan hlink, Lvm6.Q.first16_6]
  decide

theorem aOf_lanes4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi : i < P.length) :
    (Lvm.Replay.aOf (decode6 P ws) i).toList = wordsBytes ((ws.drop (ansLane6 P i)).take 4) := by
  obtain ⟨h2, h0, htail, _, _, _⟩ := plan4OkB_full hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ j, 1 ≤ j → j < P.length → (P.getD j default).len % 8 = 0 := fun j h1 hj => (htail j h1 hj).1
  rw [aOf_toList6 P ws hi (Lvm6.Q.hB6 hsz hi), ← Lvm.QLink.wordsBytes_slice]
  congr 2
  by_cases hi0 : i = 0
  · subst hi0
    simp only [ansLane6, ↓reduceIte, bOff6, List.take_zero, Lvm.QLink.slenS, List.map_nil, List.sum_nil, h0len]
    rfl
  · have hbm := bOff6_mod8 h0len h2 hmod i hi.le (by omega)
    have hl8 := hmod i (by omega) hi
    simp only [ansLane6, hi0, ↓reduceIte, eLane6]
    omega

theorem aOf_getD4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length) {i x : ℕ}
    (hi : i < P.length) (hx : x < 32) :
    (Lvm.Replay.aOf (decode6 P ws) i).toList.getD x 0 = (wordsBytes ws).getD (8 * ansLane6 P i + x) 0 := by
  rw [aOf_lanes4 hplan hsz hi, ← Lvm.QLink.wordsBytes_slice, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD]

theorem drawN_lanes4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi : i < P.length) :
    Lvm6.Q.drawN (Lvm.Replay.aOf (decode6 P ws) i) =
      Lvm.QLink.lw ws (ansLane6 P i) + 2 ^ 64 * Lvm.QLink.lw ws (ansLane6 P i + 1) := by
  obtain ⟨h2, h0, htail, _, _, _⟩ := plan4OkB_full hplan
  have hb := ansLane6_bound4 (by rw [h0]) h2 (fun j h1 hj => (htail j h1 hj).1) hsz hi
  have hlen : ((ws.drop (ansLane6 P i)).take 4).length = 4 := by simp; omega
  have ha := aOf_lanes4 hplan hsz hi
  have u := fun k hk => Lvm.QLink.u64At_digest hlen ha (k := k) hk
  simp only [Lvm6.Q.drawN]
  rw [show (0 : ℕ) = 8 * 0 from rfl, u 0 (by omega), show (8 : ℕ) = 8 * 1 from rfl, u 1 (by omega)]
  simp only [Lvm.QLink.lw, Lvm.QLink.lw_of_slice (by omega : 0 < 4) (by omega),
    Lvm.QLink.lw_of_slice (by omega : 1 < 4) (by omega), Nat.add_zero]

theorem powLane_lanes4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi : i < P.length) :
    Lvm6.Q.powLane (Lvm.Replay.aOf (decode6 P ws) i) = Lvm.QLink.lw ws (ansLane6 P i + 2) := by
  obtain ⟨h2, h0, htail, _, _, _⟩ := plan4OkB_full hplan
  have hb := ansLane6_bound4 (by rw [h0]) h2 (fun j h1 hj => (htail j h1 hj).1) hsz hi
  have hlen : ((ws.drop (ansLane6 P i)).take 4).length = 4 := by simp; omega
  have ha := aOf_lanes4 hplan hsz hi
  have u := Lvm.QLink.u64At_digest hlen ha (k := 2) (by omega)
  simp only [Lvm6.Q.powLane, Lvm.QLink.lw]
  rw [show (16 : ℕ) = 8 * 2 from rfl, u]
  exact congrArg BitVec.toNat (Lvm.QLink.lw_of_slice (by omega : 2 < 4) (by omega))

theorem answerBits_eq_drawN_powLane (a : Digest) :
    Lvm.answerBits a = Lvm6.Q.drawN a + 2 ^ 128 * Lvm6.Q.powLane a := rfl

theorem drawN_lt_2_128 (a : Digest) : Lvm6.Q.drawN a < 2 ^ 128 := by
  unfold Lvm6.Q.drawN
  have h0 : Lvm.u64At (Lvm.digestBytes a) 0 < 2 ^ 64 := UInt64.toNat_lt_size _
  have h1 : Lvm.u64At (Lvm.digestBytes a) 8 < 2 ^ 64 := UInt64.toNat_lt_size _
  have h128 : (2 ^ 128 : ℕ) = 2 ^ 64 * 2 ^ 64 := by decide
  omega

theorem answerBits_mod_128 (a : Digest) : Lvm.answerBits a % 2 ^ 128 = Lvm6.Q.drawN a := by
  rw [answerBits_eq_drawN_powLane, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (drawN_lt_2_128 a)]

theorem pw_answerBits_iff {g : ℕ} (hg : g ≤ 64) (a : Digest) :
    Lvm6.V.pw g (Lvm.answerBits a) = true ↔ Lvm6.Q.powLane a < 2 ^ (64 - g) := by
  unfold Lvm6.V.pw
  rw [decide_eq_true_eq, answerBits_eq_drawN_powLane]
  have hpow : 2 ^ (192 - g) = 2 ^ 128 * 2 ^ (64 - g) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hd := drawN_lt_2_128 a
  rw [hpow]
  constructor
  · intro hlt
    by_contra hge
    have h1 : 2 ^ 128 * 2 ^ (64 - g) ≤ 2 ^ 128 * Lvm6.Q.powLane a :=
      Nat.mul_le_mul_left _ (Nat.le_of_not_lt hge)
    omega
  · intro hlt
    have h1 : 2 ^ 128 * (Lvm6.Q.powLane a + 1) ≤ 2 ^ 128 * 2 ^ (64 - g) :=
      Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_succ] at h1
    omega

theorem testBit_drawN4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    {e n : ℕ} (he : e < P.length) (hn : n < 128) :
    (Lvm6.Q.drawN (Lvm.Replay.aOf (decode6 P ws) e)).testBit n = ansBit6 P ws e n := by
  rw [drawN_lanes4 hplan hsz he, Lvm6.Q.testBit_two _ _ (Lvm.QLink.lw_lt _ _), ansBit6]
  split_ifs with h1
  · rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, Nat.add_zero]
  · rw [show n / 64 = 1 by omega, show n % 64 = n - 64 by omega]

theorem posList_eq_posL6_4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    {e ht cnt : ℕ} (he : e < P.length) (hfit : cnt * ht ≤ 128) :
    Lvm6.V.posList ht cnt (Lvm6.Q.drawN (Lvm.Replay.aOf (decode6 P ws) e)) =
      (List.range cnt).map fun j => posL6 P ws e (j * ht) ht := by
  unfold Lvm6.V.posList
  apply List.map_congr_left
  intro j hj
  have hjc := List.mem_range.mp hj
  have hmul : j * ht + ht ≤ cnt * ht := by
    have : (j + 1) * ht ≤ cnt * ht := Nat.mul_le_mul_right ht hjc
    rwa [Nat.add_mul, Nat.one_mul] at this
  exact (Lvm6.Q.posL6_eq P ws _ e (j * ht) ht fun n hn1 hn2 =>
    (testBit_drawN4 hplan hsz he (by omega)).symm).symm

theorem bodyTo4_append_drop (tr : Trace) (P : List PE6) :
    ∀ k ≤ P.length, ∃ rest, bodyTo4 tr P P.length = bodyTo4 tr P k ++ rest := by
  intro k hk
  have h : ∀ d, k + d ≤ P.length → ∃ rest, bodyTo4 tr P (k + d) = bodyTo4 tr P k ++ rest := by
    intro d
    induction d with
    | zero => intro _; exact ⟨[], by simp⟩
    | succ d ih =>
      intro hd
      obtain ⟨r, hr⟩ := ih (by omega)
      exact ⟨r ++ contrib4 tr (k + d) (P.getD (k + d) default), by
        rw [show k + (d + 1) = (k + d) + 1 by omega, bodyTo4_succ, hr, List.append_assoc]⟩
  have h1 := h (P.length - k) (by omega)
  rwa [show k + (P.length - k) = P.length by omega] at h1

theorem bodyTo4_at (tr : Trace) (P : List PE6) {k : ℕ} (hk : k < P.length) :
    ∃ rest, bodyTo4 tr P P.length = bodyTo4 tr P k ++ contrib4 tr k (P.getD k default) ++ rest := by
  obtain ⟨rest, hrest⟩ := bodyTo4_append_drop tr P (k + 1) (by omega)
  rw [bodyTo4_succ] at hrest
  exact ⟨rest, hrest⟩

theorem bodyTo4_len_le_size (tr : Trace) (P : List PE6) {k : ℕ} (hk : k ≤ P.length) :
    (bodyTo4 tr P k).length ≤ (reassemble4 P tr).size := by
  obtain ⟨rest, hr⟩ := bodyTo4_append_drop tr P k hk
  have hsz : (reassemble4 P tr).size = (bodyTo4 tr P P.length).length := by simp [reassemble4, ByteArray.size]
  rw [hsz, hr, List.length_append]; omega

theorem extract_reassemble4_at (tr : Trace) (P : List PE6) {k : ℕ} (hk : k < P.length) :
    (reassemble4 P tr).extract (bodyTo4 tr P k).length
      ((bodyTo4 tr P k).length + (Link4.contrib4 tr k (P.getD k default)).length) =
      ⟨(Link4.contrib4 tr k (P.getD k default)).toArray⟩ := by
  obtain ⟨rest, hr⟩ := bodyTo4_at tr P hk
  apply Lvm6.Q.ba_of_bl
  change Lvm.Replay.bl _ = Lvm.Replay.bl _
  rw [Lvm.Replay.bl_mk]
  refine Lvm6.Q.bl_extract_body (c := Link4.contrib4 tr k (P.getD k default)) (rest := rest) ?_ rfl
  rw [reassemble4, Lvm.Replay.bl_mk, hr, List.append_assoc, List.drop_left]

theorem extract_reassemble4_sub (tr : Trace) (P : List PE6) {k a len : ℕ} (hk : k < P.length)
    (hsub : a + len ≤ (Link4.contrib4 tr k (P.getD k default)).length) :
    Lvm.Replay.bl ((reassemble4 P tr).extract ((bodyTo4 tr P k).length + a) ((bodyTo4 tr P k).length + a + len)) =
      ((Link4.contrib4 tr k (P.getD k default)).drop a).take len := by
  obtain ⟨rest, hr⟩ := bodyTo4_at tr P hk
  have hdrop : (Lvm.Replay.bl (reassemble4 P tr)).drop ((bodyTo4 tr P k).length + a) =
      ((Link4.contrib4 tr k (P.getD k default)).drop a).take len ++
        (((Link4.contrib4 tr k (P.getD k default)).drop a).drop len ++ rest) := by
    rw [reassemble4, Lvm.Replay.bl_mk, hr, List.append_assoc, ← List.drop_drop, List.drop_left,
      List.drop_append_of_le_length (by omega), ← List.append_assoc, List.take_append_drop]
  exact Lvm6.Q.bl_extract_body hdrop (by rw [List.length_take, List.length_drop]; omega)

theorem extract_zero_empty (π : ByteArray) (a : ℕ) : π.extract a (a + 0) = ByteArray.empty := by
  apply Lvm6.Q.ba_of_bl
  change Lvm.Replay.bl (π.extract a (a + 0)) = Lvm.Replay.bl ByteArray.empty
  have h := Lvm6.Q.bl_extract_body (π := π) (a := a) (c := []) (rest := (Lvm.Replay.bl π).drop a)
    (by simp) rfl
  simpa using h

theorem extract_append_extract (π : ByteArray) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ π.size) :
    π.extract a b ++ π.extract b c = π.extract a c := by
  apply Lvm6.Q.ba_of_bl
  change Lvm.Replay.bl (π.extract a b ++ π.extract b c) = Lvm.Replay.bl (π.extract a c)
  have h1 := Lvm6.Q.bl_extract_body (π := π) (a := a) (n := b - a)
    (c := ((Lvm.Replay.bl π).drop a).take (b - a))
    (rest := ((Lvm.Replay.bl π).drop a).drop (b - a)) (by simp)
    (by rw [List.length_take, List.length_drop, Lvm6.Q.bl_size]; omega)
  have h2 := Lvm6.Q.bl_extract_body (π := π) (a := b) (n := c - b)
    (c := ((Lvm.Replay.bl π).drop b).take (c - b))
    (rest := ((Lvm.Replay.bl π).drop b).drop (c - b)) (by simp)
    (by rw [List.length_take, List.length_drop, Lvm6.Q.bl_size]; omega)
  have h3 := Lvm6.Q.bl_extract_body (π := π) (a := a) (n := c - a)
    (c := ((Lvm.Replay.bl π).drop a).take (c - a))
    (rest := ((Lvm.Replay.bl π).drop a).drop (c - a)) (by simp)
    (by rw [List.length_take, List.length_drop, Lvm6.Q.bl_size]; omega)
  rw [show a + (b - a) = b by omega] at h1
  rw [show b + (c - b) = c by omega] at h2
  rw [show a + (c - a) = c by omega] at h3
  rw [Lvm.Replay.bl_append, h1, h2, h3]
  have hca : c - a = (b - a) + (c - b) := by omega
  rw [hca, List.take_add, List.drop_drop, show a + (b - a) = b by omega]

theorem contrib4_fs_len {P : List PE6} {ws : List Word}
    (hsz : hashedLen6 P ≤ 8 * ws.length) {i st g : ℕ} (hi : i < P.length)
    (hk : (P.getD i default).k = .fs st g) :
    (Link4.contrib4 (decode6 P ws) i (P.getD i default)).length = (P.getD i default).len - 32 := by
  have he : P.getD i default = ⟨.fs st g, (P.getD i default).len⟩ := by cases h : P.getD i default; simp_all
  rw [he, Link4.contrib4, List.length_drop, Lvm6.Q.bl_size, qOf_size6 P ws hi (Lvm6.Q.hB6 hsz hi), he]

theorem qOf_fs_eq4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws) {i st g : ℕ}
    (hi : i < P.length) (hk : (P.getD i default).k = .fs st g) :
    let tr := decode6 P ws
    let π := reassemble4 P tr
    Lvm.Replay.qOf tr i = Lvm.digestBytes (Lvm.Replay.aOf tr st) ++
      π.extract (bodyTo4 tr P i).length ((bodyTo4 tr P i).length + ((P.getD i default).len - 32)) := by
  obtain ⟨h2, h0, htail, hfs, _, _⟩ := plan4OkB_full hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ j, 1 ≤ j → j < P.length → (P.getD j default).len % 8 = 0 := fun j h1 hj => (htail j h1 hj).1
  obtain ⟨h1i, hsti, h32i⟩ := hfs i hi st g hk
  have hsz := hlink.size
  have hlenC := contrib4_fs_len hsz hi hk
  have hext := extract_reassemble4_at (decode6 P ws) P hi
  rw [hlenC] at hext
  dsimp only
  rw [hext]
  apply Lvm6.Q.ba_of_bl
  change Lvm.Replay.bl _ = Lvm.Replay.bl _
  rw [Lvm.Replay.bl_append, Lvm.Replay.bl_mk]
  have hdig : Lvm.Replay.bl (Lvm.digestBytes (Lvm.Replay.aOf (decode6 P ws) st)) =
      (Lvm.Replay.aOf (decode6 P ws) st).toList := rfl
  have hdrop : Link4.contrib4 (decode6 P ws) i (P.getD i default) = (Lvm.Replay.bl (Lvm.Replay.qOf (decode6 P ws) i)).drop 32 := by
    have he : P.getD i default = ⟨.fs st g, (P.getD i default).len⟩ := by cases h : P.getD i default; simp_all
    conv_lhs => rw [he, Link4.contrib4]
  have htake : (Lvm.Replay.bl (Lvm.Replay.qOf (decode6 P ws) i)).take 32 = (Lvm.Replay.aOf (decode6 P ws) st).toList := by
    rw [aOf_lanes4 hplan hsz (by omega), bl_qOf6 P ws hi, List.take_take, Nat.min_eq_left h32i,
      show (32 : ℕ) = 8 * 4 from rfl]
    have hbm := bOff6_mod8 h0len h2 hmod i hi.le h1i
    rw [show bOff6 P i + 8 = 8 * (eLane6 P i + 1) by simp only [eLane6]; omega,
      Lvm.QLink.wordsBytes_slice]
    congr 1
    have hbi := eLane6_bound4 h0len h2 hmod hsz h1i hi
    have hba := ansLane6_bound4 h0len h2 hmod hsz (show st < P.length by omega)
    exact Lvm.QLink.slice_eq (by omega) hba (hlink.fsLen i hi st g hk).2
  rw [hdig, hdrop, ← htake]
  exact (List.take_append_drop 32 (Lvm.Replay.bl (Lvm.Replay.qOf (decode6 P ws) i))).symm

theorem pi_getD4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length) {i st g y : ℕ}
    (hi : i < P.length) (hk : (P.getD i default).k = .fs st g) (hy : 32 + y < (P.getD i default).len) :
    (Lvm.Replay.bl (reassemble4 P (decode6 P ws))).getD ((bodyTo4 (decode6 P ws) P i).length + y) 0 =
      (wordsBytes ws).getD (8 * eLane6 P i + 40 + y) 0 := by
  obtain ⟨h2, h0, htail, hfs, _, _⟩ := plan4OkB_full hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ j, 1 ≤ j → j < P.length → (P.getD j default).len % 8 = 0 := fun j h1 hj => (htail j h1 hj).1
  obtain ⟨h1i, _, _⟩ := hfs i hi st g hk
  obtain ⟨rest, hr⟩ := bodyTo4_at (decode6 P ws) P hi
  have hc : Link4.contrib4 (decode6 P ws) i (P.getD i default) = (Lvm.Replay.bl (Lvm.Replay.qOf (decode6 P ws) i)).drop 32 := by
    have he : P.getD i default = ⟨.fs st g, (P.getD i default).len⟩ := by cases h : P.getD i default; simp_all
    conv_lhs => rw [he, Link4.contrib4]
  have hlenC : y < (Link4.contrib4 (decode6 P ws) i (P.getD i default)).length := by
    rw [contrib4_fs_len hsz hi hk]; omega
  rw [reassemble4, Lvm.Replay.bl_mk, hr, List.append_assoc,
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hlenC, hc, bl_qOf6 P ws hi,
    List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take_of_lt (by omega),
    List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  have hbm := bOff6_mod8 h0len h2 hmod i hi.le h1i
  congr 1; simp only [eLane6]; omega

/-! ### 3.2. Stream-Word `EvM` Bridges (PT-28 Clean, Zero Legacy Imports) -/

private theorem wordsBytes_getD4 {ws : List Word} {j i : ℕ} (hj : j < ws.length) (hi : i < 8) :
    (wordsBytes ws).getD (8 * j + i) 0 = (wordBytes (ws.getD j 0)).getD i 0 := by
  rw [← Lvm.VEq.getD_drop_bytes, Lvm.QLink.wordsBytes_drop, List.drop_eq_getElem_cons hj,
    Lvm.QLink.wordsBytes_cons, List.getD_append _ _ _ _ (by rw [wordBytes_length]; exact hi),
    List.getD_eq_getElem ws 0 hj]

private theorem kOf_lane4 {ws : List Word} {j : ℕ} (hj : j < ws.length) {l : List UInt8}
    (h : ∀ i < 8, l.getD i 0 = (wordsBytes ws).getD (8 * j + i) 0) :
    Lvm.FS.kOfBytes l = FK.toBF64 (laneK ws j) := by
  apply BF64.ext
  apply BitVec.eq_of_toNat_eq
  rw [Lvm.VEq.toNat_kOfBytes]
  have hb : ∀ i : Fin 8, (l.getD i 0).toNat = (ws.getD j 0).toNat / 256 ^ (i : ℕ) % 256 := fun i => by
    rw [h i i.isLt, wordsBytes_getD4 hj i.isLt, ← ofLE_wordBytes, ofLE_div_mod]
  simp only [hb]
  show _ = (ws.getD j 0).toNat
  have hx := (ws.getD j 0).isLt
  generalize (ws.getD j 0).toNat = x at hx ⊢
  simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; omega

private theorem limb_lane4 {M : Mem} {ws : List Word} (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {B : List UInt8} {a : ℕ} (l : Fin 3) (ha : a + l < ws.length)
    (h : ∀ i < 8, B.getD (8 * l + i) 0 = (wordsBytes ws).getD (8 * (a + l) + i) 0) :
    (Lvm.FS.eOfBytes B).limb l = lk M (a + l) := by
  rw [Lvm6.V.limb_eOfBytes, lk, hM _ ha]
  exact kOf_lane4 ha fun i hi => by rw [Lvm.VEq.getD_drop_bytes]; exact h i hi

theorem evm_e4 {M : Mem} {ws : List Word} (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {a : ℕ} (ha : a + 2 ≤ ws.length) {B : List UInt8}
    (h : ∀ i < 16, B.getD i 0 = (wordsBytes ws).getD (8 * a + i) 0) :
    EvM M (.e a) (.read (Lvm.FS.eOfBytes B)) := by
  have h0 := limb_lane4 hM (B := B) (a := a) 0 (by simp; omega) fun i hi => by
    simpa using h i (by omega)
  have h1 := limb_lane4 hM (B := B) (a := a) 1 (by simp; omega) fun i hi => by
    have := h (8 + i) (by omega)
    simp only [Fin.val_one]; rw [show 8 * (a + 1) + i = 8 * a + (8 + i) by ring]; simpa using this
  simp only [Fin.val_zero, Nat.add_zero, Fin.val_one] at h0 h1
  show LeanVM.Parameters.e2OfE _ = ev2 M (ld2 a)
  rw [ev2_ld2]
  exact congrArg₂ (fun x y => (⟨x, y⟩ : E2)) h0 h1

theorem evm_k4 {M : Mem} {ws : List Word} (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {a : ℕ} (ha : a < ws.length) {B : List UInt8}
    (h : ∀ i < 8, B.getD i 0 = (wordsBytes ws).getD (8 * a + i) 0) :
    EvM M (.k a) (.read (Lvm.FS.eOfBytes B)) := by
  have h0 := limb_lane4 hM (B := B) (a := a) 0 (by simpa using ha) fun i hi => by
    simpa using h i hi
  simp only [Fin.val_zero, Nat.add_zero] at h0
  exact h0

theorem evm_d4 {M : Mem} {ws : List Word} (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {a g : ℕ} (ha : a + 3 ≤ ws.length) {B : List UInt8}
    (h : ∀ i < 24, B.getD i 0 = (wordsBytes ws).getD (8 * a + i) 0) :
    EvM M (.d a g) (.sample (Lvm.FS.eOfBytes B)) := by
  have hl : ∀ l : Fin 3, (Lvm.FS.eOfBytes B).limb l = lk M (a + l) := fun l =>
    limb_lane4 hM l (by have := l.isLt; omega) fun i hi => by
      have := h (8 * l + i) (by have := l.isLt; omega)
      rw [this]; congr 1; ring
  exact ⟨by simpa using hl 0, by simpa using hl 1, by simpa using hl 2⟩

/-! ### 3.3. Public 4-ary Plan Walker (`WS4Sim`, `walkPlan4Sim`, `schedOk4B`) & `walkA4` Bridge -/

structure WS4Sim where
  i    : ℕ
  st   : ℕ
  buf  : ℕ
  caps : List (ℕ × ℕ)
  pd0  : ℕ
  deriving DecidableEq, Inhabited

def stepPlan4 (L : List Lev4) (w : WS4Sim) : Item4 → List PE6 × WS4Sim
  | .E k => ([], { w with buf := w.buf + 16 * k })
  | .K k => ([], { w with buf := w.buf + 8 * k })
  | .cap4 idx =>
    let i0 := w.i
    ([⟨.fs w.st 0, 32 + w.buf + 32 * capChunkRoots4⟩,
      ⟨.fs (i0 + 0) 0, capChunkQueryBytes4⟩,
      ⟨.fs (i0 + 1) 0, capChunkQueryBytes4⟩,
      ⟨.fs (i0 + 2) 0, capChunkQueryBytes4⟩],
     { w with i := i0 + 4, st := i0 + 3, buf := 0, caps := (idx, i0) :: w.caps })
  | .G g =>
    ([⟨.fs w.st g, 32 + w.buf + 8⟩], { w with i := w.i + 1, st := w.i, buf := 0 })
  | .D 0 => ([], w)
  | .D (k + 1) =>
    let i0 := w.i
    (⟨.fs w.st 0, 32 + w.buf⟩ :: (List.range k).map (fun j => ⟨.fs (i0 + j) 0, 32⟩),
     { w with i := i0 + k + 1, st := i0 + k, buf := 0 })
  | .B =>
    ([⟨.fs w.st 0, 32 + w.buf⟩], { w with i := w.i + 1, st := w.i, buf := 0 })
  | .pos idx g =>
    let l := L.getD idx default
    let d := l.draws
    let i0 := w.i
    (⟨.fs w.st g, 32 + w.buf + 8⟩ :: (List.range (d - 1)).map (fun j => ⟨.fs (i0 + j) 0, 32⟩),
     { w with i := i0 + d, st := i0 + d - 1, buf := 0, pd0 := i0 })
  | .open4 idx =>
    let l := L.getD idx default
    let p4 := l.path4
    let ce := (w.caps.find? (·.1 == idx)).map Prod.snd |>.getD 0
    ((List.range l.nOpen).flatMap fun j =>
        ⟨.leaf, l.leafB⟩ :: (List.range p4).map fun lvl =>
          ⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
            (if lvl + 1 = p4 then some (ce, 32, 2 * p4) else none), nodePayloadBytes4W⟩,
     { w with i := w.i + l.nOpen * (1 + p4) })

def walkPlan4Sim (L : List Lev4) : WS4Sim → List Item4 → List PE6 × WS4Sim
  | w, [] => ([], w)
  | w, it :: r =>
    let (es, w') := stepPlan4 L w it
    let (es2, w2) := walkPlan4Sim L w' r
    (es ++ es2, w2)

theorem walkPlan4Sim_append (L : List Lev4) :
    ∀ (a b : List Item4) (w : WS4Sim),
      walkPlan4Sim L w (a ++ b) =
        ((walkPlan4Sim L w a).1 ++ (walkPlan4Sim L (walkPlan4Sim L w a).2 b).1,
         (walkPlan4Sim L (walkPlan4Sim L w a).2 b).2)
  | [], b, w => by simp [walkPlan4Sim]
  | it :: a, b, w => by
    simp only [List.cons_append, walkPlan4Sim, walkPlan4Sim_append L a b, List.append_assoc]

/-- Exact stream word lane at walk state `w`. -/
def laneW4 (P : List PE6) (w : WS4Sim) : ℕ := eLane6 P w.i + 5 + w.buf / 8

/-- O(N) static schedule-alignment checker guaranteeing every `cap4`/`D`/`pos`/`open4` precondition. -/
def schedOk4B (L : List Lev4) (os : List Open4Q) : WS4Sim → ℕ → ℕ → Option ℕ → List Item4 → Bool
  | w, _, _, _, [] => w.buf == 0
  | w, capCnt, openIdx, lastPos, it :: r =>
    let w' := (stepPlan4 L w it).2
    match it with
    | .E _ | .K _ => schedOk4B L os w' capCnt openIdx lastPos r
    | .cap4 idx =>
      let l := L.getD idx default
      (w.buf == 0) && (idx == capCnt) && (l.lv == capLog4) && decide (idx < L.length) &&
      schedOk4B L os w' (capCnt + 1) openIdx lastPos r
    | .G g => decide (g ≤ 64) && schedOk4B L os w' capCnt openIdx lastPos r
    | .D k => (w.buf == 0) && decide (1 ≤ k) && schedOk4B L os w' capCnt openIdx lastPos r
    | .B => schedOk4B L os w' capCnt openIdx lastPos r
    | .pos idx g =>
      let l := L.getD idx default
      decide (g ≤ 64 ∧ 1 ≤ l.draws ∧ 0 < l.per ∧ l.per * l.ht ≤ 128 ∧
        (l.draws - 1) * l.per < l.nOpen ∧ l.nOpen ≤ l.draws * l.per) &&
      schedOk4B L os w' capCnt openIdx (some idx) r
    | .open4 idx =>
      let l := L.getD idx default
      let o := os.getD openIdx default
      let ce := (w.caps.find? (·.1 == idx)).map Prod.snd |>.getD 0
      (w.buf == 0) && (lastPos == some idx) &&
      decide (idx < capCnt ∧ openIdx < os.length ∧
        o = ⟨w.i, l.nOpen, l.leafB, l.path4, l.ht, w.pd0, l.per, ce⟩ ∧
        1 ≤ l.path4 ∧ l.ht = 2 * l.path4 + 6 ∧ l.lv = capLog4 ∧ l.leafB % 8 = 0 ∧
        w.pd0 + l.draws ≤ w.i ∧ l.per * l.ht ≤ 128 ∧ l.nOpen ≤ l.draws * l.per ∧
        (w.caps.find? (·.1 == idx)).isSome) &&
      schedOk4B L os w' capCnt (openIdx + 1) lastPos r

/-- State transition of `schedOk4B` (`(capCnt, openIdx, lastPos)` after `its`). -/
def stepMeta4 (capCnt openIdx : ℕ) (lastPos : Option ℕ) : Item4 → ℕ × ℕ × Option ℕ
  | .cap4 _ => (capCnt + 1, openIdx, lastPos)
  | .pos idx _ => (capCnt, openIdx, some idx)
  | .open4 _ => (capCnt, openIdx + 1, lastPos)
  | _ => (capCnt, openIdx, lastPos)

def walkMeta4 : ℕ → ℕ → Option ℕ → List Item4 → ℕ × ℕ × Option ℕ
  | c, o, lp, [] => (c, o, lp)
  | c, o, lp, it :: r =>
    let m := stepMeta4 c o lp it
    walkMeta4 m.1 m.2.1 m.2.2 r

theorem stepPlan4_len_eq (L : List Lev4) (w : WS4Sim) (it : Item4) :
    (stepPlan4 L w it).1.length = Shape4.queriesI4 L it ∧
    (stepPlan4 L w it).2.i = w.i + (stepPlan4 L w it).1.length := by
  cases it with
  | E k => simp [stepPlan4, Shape4.queriesI4]
  | K k => simp [stepPlan4, Shape4.queriesI4]
  | cap4 idx =>
    simp [stepPlan4, Shape4.queriesI4, capChunkCount4, capRoots4, capChunkRoots4, capLog4]
  | G g => simp [stepPlan4, Shape4.queriesI4]
  | D k =>
    cases k with
    | zero => simp [stepPlan4, Shape4.queriesI4]
    | succ k => simp [stepPlan4, Shape4.queriesI4]; omega
  | B => simp [stepPlan4, Shape4.queriesI4]
  | pos idx g =>
    have hpos : 1 ≤ (L.getD idx default).draws := by unfold Lev4.draws; omega
    simp only [stepPlan4, Shape4.queriesI4, List.length_cons, List.length_map, List.length_range]
    exact ⟨by omega, by omega⟩
  | open4 idx =>
    simp only [stepPlan4, Shape4.queriesI4, List.length_flatMap, List.length_cons, List.length_map,
      List.length_range]
    have hs : ((List.range (L.getD idx default).nOpen).map fun _ => (L.getD idx default).path4 + 1).sum =
        (L.getD idx default).nOpen * (1 + (L.getD idx default).path4) := by
      rw [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; ring
    exact ⟨hs, by rw [hs]⟩

/-- Lookahead: if `w.buf > 0` and `schedOk4B` holds, the next plan entry is `.fs` holding `w.buf` bytes. -/
theorem first_fs4 {L : List Lev4} {os : List Open4Q} :
    ∀ (R : List Item4) (w : WS4Sim) (c o : ℕ) (lp : Option ℕ),
      schedOk4B L os w c o lp R = true → 0 < w.buf →
      ∃ st g len es, (walkPlan4Sim L w R).1 = ⟨.fs st g, len⟩ :: es ∧ 32 + w.buf ≤ len
  | [], w, _, _, _, hok, hb => by simp [schedOk4B] at hok; omega
  | it :: R, w, c, o, lp, hok, hb => by
    cases it with
    | E k =>
      obtain ⟨st, g, len, es, he, hl⟩ := first_fs4 R { w with buf := w.buf + 16 * k } c o lp hok (by dsimp only; omega)
      dsimp only at hl
      exact ⟨st, g, len, es, by simpa [walkPlan4Sim, stepPlan4] using he, by omega⟩
    | K k =>
      obtain ⟨st, g, len, es, he, hl⟩ := first_fs4 R { w with buf := w.buf + 8 * k } c o lp hok (by dsimp only; omega)
      dsimp only at hl
      exact ⟨st, g, len, es, by simpa [walkPlan4Sim, stepPlan4] using he, by omega⟩
    | cap4 idx =>
      simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq] at hok; omega
    | G g => exact ⟨w.st, g, 32 + w.buf + 8, _, rfl, by omega⟩
    | D k =>
      simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq] at hok; omega
    | B => exact ⟨w.st, 0, 32 + w.buf, _, rfl, le_rfl⟩
    | pos idx g => exact ⟨w.st, g, 32 + w.buf + 8, _, rfl, by omega⟩
    | open4 idx =>
      simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq] at hok; omega

/-- Algebraic proof that `walkA4` produces `laneW4 P w_k` at every item `k` of `s`! -/
theorem walkA4_eq_laneW4 {P : List PE6} {os : List Open4Q} {L : List Lev4}
    (hplan : plan4OkB P os = true) :
    ∀ (s : List Item4) (w : WS4Sim) (capCnt openIdx : ℕ) (lastPos : Option ℕ),
      2 ≤ w.i → w.buf % 8 = 0 → P.drop w.i = (walkPlan4Sim L w s).1 →
      schedOk4B L os w capCnt openIdx lastPos s = true →
      ∀ k < s.length,
        (walkA4 L s ((lens6 P).drop w.i) (laneW4 P w) (bOff6 P w.i)).getD k 0 =
          laneW4 P (walkPlan4Sim L w (s.take k)).2
  | [], _, _, _, _, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | it :: s, w, capCnt, openIdx, lastPos, h2, h8, hdrop, hok, k, hk => by
    cases k with
    | zero => simp [walkA4, walkPlan4Sim]
    | succ k' =>
      have hk' : k' < s.length := by simp at hk; omega
      have hStepLen := stepPlan4_len_eq L w it
      have hdrop' : P.drop (stepPlan4 L w it).2.i = (walkPlan4Sim L (stepPlan4 L w it).2 s).1 := by
        rw [hStepLen.2, ← List.drop_drop, hdrop, walkPlan4Sim, List.drop_left]
      have hbufMod : (stepPlan4 L w it).2.buf % 8 = 0 := by
        cases it with
        | D m => cases m <;> simp [stepPlan4] <;> omega
        | _ => simp [stepPlan4] <;> omega
      have hok' : schedOk4B L os (stepPlan4 L w it).2
          (stepMeta4 capCnt openIdx lastPos it).1
          (stepMeta4 capCnt openIdx lastPos it).2.1
          (stepMeta4 capCnt openIdx lastPos it).2.2 s = true := by
        cases it <;> simp only [schedOk4B, stepMeta4, Bool.and_eq_true] at hok ⊢
        all_goals first | exact hok | exact hok.2
      have hrec := walkA4_eq_laneW4 hplan s (stepPlan4 L w it).2 _ _ _ (by have := hStepLen.2; omega)
        hbufMod hdrop' hok' k' hk'
      have htake : (walkPlan4Sim L w ((it :: s).take (k' + 1))).2 =
          (walkPlan4Sim L (stepPlan4 L w it).2 (s.take k')).2 := rfl
      rw [htake, ← hrec]
      have hOffGen : ∀ n : ℕ, bOff6 P w.i + slenS (((lens6 P).drop w.i).take n) = bOff6 P (w.i + n) := fun n => by
        rw [bOff6, bOff6, Nat.add_assoc, ← slenS_append4, ← List.take_add]
      cases it with
      | E m =>
        have hlane : layStep4 L (.E m) (laneW4 P w) = laneW4 P (stepPlan4 L w (.E m)).2 := by
          simp only [layStep4, laneW4, stepPlan4]; omega
        simp only [walkA4, List.getD_cons_succ, stepPlan4, hlane]
      | K m =>
        have hlane : layStep4 L (.K m) (laneW4 P w) = laneW4 P (stepPlan4 L w (.K m)).2 := by
          simp only [layStep4, laneW4, stepPlan4]; omega
        simp only [walkA4, List.getD_cons_succ, stepPlan4, hlane]
      | cap4 idx =>
        have hw2i : (stepPlan4 L w (.cap4 idx)).2.i = w.i + Shape4.queriesI4 L (.cap4 idx) := by rw [hStepLen.2, hStepLen.1]
        have hlane : bOff6 P (stepPlan4 L w (.cap4 idx)).2.i / 8 + 5 = laneW4 P (stepPlan4 L w (.cap4 idx)).2 := by
          unfold laneW4 eLane6; rw [show (stepPlan4 L w (.cap4 idx)).2.buf = 0 from rfl]
        simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]
      | G g =>
        have hw2i : (stepPlan4 L w (.G g)).2.i = w.i + Shape4.queriesI4 L (.G g) := by rw [hStepLen.2, hStepLen.1]
        have hlane : bOff6 P (stepPlan4 L w (.G g)).2.i / 8 + 5 = laneW4 P (stepPlan4 L w (.G g)).2 := by
          unfold laneW4 eLane6; rw [show (stepPlan4 L w (.G g)).2.buf = 0 from rfl]
        simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]
      | D m =>
        simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        cases m with
        | zero => omega
        | succ m' =>
          have hw2i : (stepPlan4 L w (.D (m' + 1))).2.i = w.i + Shape4.queriesI4 L (.D (m' + 1)) := by rw [hStepLen.2, hStepLen.1]
          have hlane : bOff6 P (stepPlan4 L w (.D (m' + 1))).2.i / 8 + 5 = laneW4 P (stepPlan4 L w (.D (m' + 1))).2 := by
            unfold laneW4 eLane6; rw [show (stepPlan4 L w (.D (m' + 1))).2.buf = 0 from rfl]
          simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]
      | B =>
        have hw2i : (stepPlan4 L w .B).2.i = w.i + Shape4.queriesI4 L .B := by rw [hStepLen.2, hStepLen.1]
        have hlane : bOff6 P (stepPlan4 L w .B).2.i / 8 + 5 = laneW4 P (stepPlan4 L w .B).2 := by
          unfold laneW4 eLane6; rw [show (stepPlan4 L w .B).2.buf = 0 from rfl]
        simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]
      | pos idx g =>
        have hw2i : (stepPlan4 L w (.pos idx g)).2.i = w.i + Shape4.queriesI4 L (.pos idx g) := by rw [hStepLen.2, hStepLen.1]
        have hlane : bOff6 P (stepPlan4 L w (.pos idx g)).2.i / 8 + 5 = laneW4 P (stepPlan4 L w (.pos idx g)).2 := by
          unfold laneW4 eLane6; rw [show (stepPlan4 L w (.pos idx g)).2.buf = 0 from rfl]
        simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]
      | open4 idx =>
        simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq] at hok
        have hbuf0 : w.buf = 0 := hok.1.1.1
        have hw2i : (stepPlan4 L w (.open4 idx)).2.i = w.i + Shape4.queriesI4 L (.open4 idx) := by rw [hStepLen.2, hStepLen.1]
        have hlane : bOff6 P (stepPlan4 L w (.open4 idx)).2.i / 8 + 5 = laneW4 P (stepPlan4 L w (.open4 idx)).2 := by
          unfold laneW4 eLane6; rw [show (stepPlan4 L w (.open4 idx)).2.buf = 0 from hbuf0]
        simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]

open private walkPlanOnly4 WS4.mk in planOnly4

private theorem walkOnly_eq (L : List Lev4) (s : List Item4) (w : WS4Sim) :
    walkPlanOnly4 L (WS4.mk w.i w.st w.buf w.caps w.pd0) s = (walkPlan4Sim L w s).1 := by
  induction s generalizing w with
  | nil => rfl
  | cons it s ih =>
    rw [walkPlan4Sim]
    have h := ih (stepPlan4 L w it).2
    cases it with
    | D n => cases n <;> (simp only [walkPlanOnly4, stepPlan4] at h ⊢; rw [h] <;> rfl)
    | _ => simp only [walkPlanOnly4, stepPlan4] at h ⊢; rw [h] <;> rfl

private theorem planOnly_eq (L : List Lev4) (h : Nat) (s : List Item4) :
    (planOnly4 L h s).drop 2 = (walkPlan4Sim L ⟨2,1,0,[],0⟩ s).1 :=
  walkOnly_eq L s ⟨2,1,0,[],0⟩

theorem plans4_sched_static :
    planLeaf4_t8.drop 2 = (walkPlan4Sim PLeaf4_t8.levels ⟨2, 1, 0, [], 0⟩ schedLeaf4_t8).1 ∧
    schedOk4B PLeaf4_t8.levels opensLeaf4_t8 ⟨2, 1, 0, [], 0⟩ 0 0 none schedLeaf4_t8 = true ∧
    planPure4_t7.drop 2 = (walkPlan4Sim levsPure4_t7 ⟨2, 1, 0, [], 0⟩ schedPure4_t7).1 ∧
    schedOk4B levsPure4_t7 opensPure4_t7 ⟨2, 1, 0, [], 0⟩ 0 0 none schedPure4_t7 = true := by
  refine ⟨planOnly_eq _ _ _, ?_, planOnly_eq _ _ _, ?_⟩ <;> decide +kernel


end Lvm6.Inner4Ary.Node
