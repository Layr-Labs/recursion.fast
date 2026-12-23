-- Milestone B3-4a (Module 2): 4-ary `lv = 6` `linkProgram4` soundness (`openingLoops4_sound`,
-- `linkProgram4_sound` -> `LaneLink4 ∧ PadOkB`), word-aligned `128 B` 4-ary node sibling extraction
-- (`sibs4Of`, `nodeQuery4W_of_sibs4`), stream reassembly (`reassemble4`), `hdrOkWith4_of_childHdr4`,
-- and child proof replay (`climbN4W_runLog_of_link4`, `openN4W_runLog_of_link4`, `runLog_mono_of_notFullBad4`,
-- `accWith_VInner4Fast_of_childOk4`).
-- ZERO `sorry`, ZERO `axiom`, ZERO legacy 3-level imports (PT-28 clean).
import Lvm6Inner4Phases
import PackedBundle0154

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Link4

open RecursionFast LeanVM.Parameters
open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm6.Q
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases

/-! ## 1. 4-ary `lv = 6` `openingLoops4` & `linkProgram4` Circuit Soundness (`LaneLink4`) -/

/-- Lane-by-lane 4-ary `lv = 6` `Q_link` input specification in memory `M` for stream `ws`. -/
structure QIn4 (P : List PE6) (os : List Open4Q) (lay : Layout6) (ws : List Word) (M : Mem) : Prop where
  flag   : M.k lay.fg = 1
  stream : ∀ x < 2 ^ lay.m, M.k (lay.sb + x) = laneK ws x
  table  : ∀ j < (qltData6 P lay).length, M.k (lay.qt + j) = (qltData6 P lay).getD j 0
  bits   : ∀ k < os.length, ∀ j < (os.getD k default).t, ∀ z < (os.getD k default).h,
    let o := os.getD k default
    M.k (bitBase4 os lay k + o.h * j + z) =
      if ansBit6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + z) then 1 else 0

/-- Static check that `qltEntries6 P lay` fits in `2 ^ lay.aQ` with all lane bounds inside `2 ^ lay.m`. -/
structure QOk4 (P : List PE6) (os : List Open4Q) (lay : Layout6) : Prop where
  qlen   : (qltEntries6 P lay).length ≤ 2 ^ lay.aQ
  qbound : ∀ e ∈ qltEntries6 P lay,
    lay.sb ≤ e.1 ∧ lay.sb ≤ e.2.1 ∧ e.1 + 5 ≤ lay.sb + 2 ^ lay.m ∧
    e.2.1 + 4 ≤ lay.sb + 2 ^ lay.m ∧ e.2.2 < 2 ^ 64
  hT     : hashedLen6 P / 8 + 17 ≤ 2 ^ lay.m
  hPad   : 17 * Lvm.QLink.nBlk (hashedLen6 P) + 4 ≤ 2 ^ lay.m
  opens  : ∀ o ∈ os, 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧ o.row % 8 = 0 ∧ o.row < 2 ^ 64

/-- **4-ary `lv = 6` lane-level link conclusion** for a plan `P` and openings `os`:
every entry's length, `q0` constants, `fs` chain state words, `128 B` 4-ary internal node
predecessor-in-2-bit-slot words, and `4 x 544 B` chunked 6-bit cap-root words hold in `ws`. -/
structure LaneLink4 (P : List PE6) (os : List Open4Q) (ws : List Word) : Prop where
  size  : hashedLen6 P ≤ 8 * ws.length
  c0    : lw ws 0 = lane0C
  c1    : lw ws 1 = lane1C6
  fsLen : ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g →
    lw ws (eLane6 P i) = (P.getD i default).len ∧
    ∀ l < 4, lw ws (eLane6 P i + 1 + l) = lw ws (ansLane6 P st + l)
  openLeafLen : ∀ o ∈ os, ∀ j < o.t,
    lw ws (eLane6 P o.i0 + posStride4 o * j) = o.row
  openNode4 : ∀ o ∈ os, ∀ j < o.t, ∀ lvl < o.path4,
    let leafW := eLane6 P o.i0 + posStride4 o * j
    let nodeW := leafW + (5 + o.row / 8) + nodeStride4 * lvl
    let prevW := if lvl = 0 then leafW + 1 + o.row / 8 else leafW + (5 + o.row / 8) + nodeStride4 * (lvl - 1) + 17
    let slot  := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2
    lw ws nodeW = nodePayloadBytes4W ∧
    ∀ l < 4, lw ws (prevW + l) = lw ws (nodeW + 1 + 4 * slot + l)
  openCap4 : ∀ o ∈ os, ∀ j < o.t,
    let leafW := eLane6 P o.i0 + posStride4 o * j
    let topW  := leafW + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17
    let capIdx := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6
    ∀ l < 4, lw ws (topW + l) = lw ws (eLane6 P o.ce + 5 + capChunkOffset4 capIdx + l)

private theorem bitSum_eq_posL6_off {P : List PE6} {ws : List Word} {M : Mem}
    {bt e s n : ℕ} {sb J : List ℕ}
    (hb : ∀ y < n, M.k (bt + y + Loop.dot sb J) = if ansBit6 P ws e (s + y) then 1 else 0) :
    bitSum M bt sb J n = posL6 P ws e s n := by
  simp only [bitSum, posL6]
  congr 1
  apply List.map_congr_left
  intro y hy
  rw [hb y (List.mem_range.mp hy)]
  split <;> simp

private theorem unflat_one_eq {d k : ℕ} (hk : k < 2 ^ d) : Loop.unflat [d] k = [k] := by
  simp only [Loop.unflat, Nat.mod_eq_of_lt hk]

private theorem unflat_two_eq {d1 d2 a b : ℕ} (ha : a < 2 ^ d1) (hb : b < 2 ^ d2) :
    Loop.unflat [d1, d2] (a + 2 ^ d1 * b) = [a, b] := by
  have hp : 0 < 2 ^ d1 := Nat.two_pow_pos d1
  simp only [Loop.unflat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, zero_add, Nat.mod_eq_of_lt hb]

/-- **Circuit soundness of `openingLoops4` (`capLoop4` + `nodeLoop4` over exact `chunks`)**:
at every position `j < o.t`, discharges leaf length = `o.row`, 6-bit chunked cap-root equality,
and all `o.path4` 4-ary `128 B` internal node length + 2-bit slot equalities directly in `M.k`! -/
theorem openingLoops4_sound {c : Ctx} {M : Mem} {P : List PE6} {os : List Open4Q}
    {lay : Layout6} {ws : List Word}
    (hin : QIn4 P os lay ws M)
    {k : ℕ} (hk : k < os.length) {o : Open4Q} (hko : os.getD k default = o)
    (hp1 : 1 ≤ o.path4) (hh : o.h = 2 * o.path4 + 6)
    {q : Ptr}
    (h : SegsHold c M q (openingLoops4 (eLane6 P) lay (bitBase4 os lay k) o q).2)
    (hA : SegsAssert M q (openingLoops4 (eLane6 P) lay (bitBase4 os lay k) o q).2)
    {j : ℕ} (hj : j < o.t) :
    M.k (lay.sb + eLane6 P o.i0 + posStride4 o * j) = kOf o.row ∧
    (∀ l < 4,
      M.k (lay.sb + eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * j + nodeStride4 * (o.path4 - 1) + 17 + l) =
        M.k (lay.sb + eLane6 P o.ce + 5 +
          capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l)) ∧
    (∀ lvl < o.path4,
      let leafW := lay.sb + eLane6 P o.i0 + posStride4 o * j
      let nodeW := leafW + (5 + o.row / 8) + nodeStride4 * lvl
      let prevW := if lvl = 0 then leafW + 1 + o.row / 8
                   else leafW + (5 + o.row / 8) + nodeStride4 * (lvl - 1) + 17
      let slot  := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2
      M.k nodeW = kOf nodePayloadBytes4W ∧
      ∀ l < 4, M.k (prevW + l) = M.k (nodeW + 1 + 4 * slot + l)) := by
  have hbit : ∀ z < o.h, M.k (bitBase4 os lay k + o.h * j + z) =
      if ansBit6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + z) then 1 else 0 := by
    intro z hz
    have hb := hin.bits k hk j (by rw [hko]; exact hj) z (by rw [hko]; exact hz)
    simpa only [hko] using hb
  have hbitBool : ∀ z < o.h, M.k (bitBase4 os lay k + o.h * j + z) = 0 ∨
      M.k (bitBase4 os lay k + o.h * j + z) = 1 := by
    intro z hz; rw [hbit z hz]; split <;> simp
  unfold openingLoops4 at h hA
  simp only [hold_bind, assert_bind] at h hA
  obtain ⟨cc, hcc, hc1, hc2⟩ := chunks_cover hj
  obtain ⟨q1, h1, hA1⟩ := seqAll_both _ _ h.1 hA.1 _ (List.mem_map_of_mem hcc)
  simp only [hold_bind, assert_bind] at h1 hA1
  have hjd : j - cc.1 < 2 ^ cc.2 := by omega
  have hjdS : j - cc.1 < 2 ^ [cc.2].sum := by simpa using hjd
  have hu1 : Loop.unflat [cc.2] (j - cc.1) = [j - cc.1] := unflat_one_eq hjd
  have hdot1 : ∀ s, Loop.dot [s] (Loop.unflat [cc.2] (j - cc.1)) = s * (j - cc.1) := fun s => by
    rw [hu1]; simp [Loop.dot]
  have hdot0 : Loop.dot [0] (Loop.unflat [cc.2] (j - cc.1)) = 0 := by
    rw [hdot1]; ring
  have hjs : cc.1 + (j - cc.1) = j := by omega
  have hHj : o.h * cc.1 + o.h * (j - cc.1) = o.h * j := by rw [← Nat.mul_add, hjs]
  have hSj : posStride4 o * cc.1 + posStride4 o * (j - cc.1) = posStride4 o * j := by rw [← Nat.mul_add, hjs]
  -- 1. Cap loop (`capLoop4_spec`)
  have hcap := capLoop4_spec h1.1 hA1.1 hjdS
    (by rw [hdot0, Nat.add_zero]; exact hin.flag)
    (fun y hy => by
      rw [hdot1]
      have idxEq : bitBase4 os lay k + o.h * cc.1 + 2 * o.path4 + y + o.h * (j - cc.1) =
          bitBase4 os lay k + o.h * j + (2 * o.path4 + y) := by omega
      rw [idxEq]
      exact hbitBool (2 * o.path4 + y) (by omega))
  have hcapBS : bitSum M (bitBase4 os lay k + o.h * cc.1 + 2 * o.path4) [o.h]
      (Loop.unflat [cc.2] (j - cc.1)) 6 =
      posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6 := by
    refine bitSum_eq_posL6_off fun y hy => ?_
    rw [hdot1]
    have idxEq : bitBase4 os lay k + o.h * cc.1 + 2 * o.path4 + y + o.h * (j - cc.1) =
        bitBase4 os lay k + o.h * j + (2 * o.path4 + y) := by omega
    rw [idxEq, hbit (2 * o.path4 + y) (by omega), Nat.add_assoc]
  -- 2. First 4-ary node loop (`lvl = 0`)
  have hnd0 := nodeLoop4_spec h1.2.1 hA1.2.1 hjdS
    (by rw [hdot0, Nat.add_zero]; exact hin.flag)
    (by rw [hdot1, show bitBase4 os lay k + o.h * cc.1 + o.h * (j - cc.1) =
          bitBase4 os lay k + o.h * j + 0 by omega]; exact hbitBool 0 (by omega))
    (by rw [hdot1, show bitBase4 os lay k + o.h * cc.1 + 1 + o.h * (j - cc.1) =
          bitBase4 os lay k + o.h * j + 1 by omega]; exact hbitBool 1 (by omega))
  have hnd0BS : bitSum M (bitBase4 os lay k + o.h * cc.1) [o.h] (Loop.unflat [cc.2] (j - cc.1)) 2 =
      posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * 0) 2 := by
    refine bitSum_eq_posL6_off fun y hy => ?_
    rw [hdot1, show bitBase4 os lay k + o.h * cc.1 + y + o.h * (j - cc.1) =
      bitBase4 os lay k + o.h * j + y by omega, hbit y (by omega), Nat.mul_zero, Nat.add_zero]
  refine ⟨?_, fun l hl => ?_, fun lvl hlvl => ?_⟩
  · have hlen := hcap.1
    rw [hdot1, show lay.sb + eLane6 P o.i0 + posStride4 o * cc.1 + posStride4 o * (j - cc.1) =
      lay.sb + eLane6 P o.i0 + posStride4 o * j by omega] at hlen
    exact hlen
  · have hc := hcap.2 l hl
    rw [hdot1, hcapBS] at hc
    have hL : lay.sb + eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * cc.1 +
        nodeStride4 * (o.path4 - 1) + 17 + l + posStride4 o * (j - cc.1) =
        lay.sb + eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * j +
        nodeStride4 * (o.path4 - 1) + 17 + l := by omega
    rw [hL] at hc
    exact hc
  · dsimp only
    cases lvl with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte]
      refine ⟨?_, fun l hl => ?_⟩
      · have hL := hnd0.1
        rw [hdot1, show lay.sb + eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * cc.1 +
          posStride4 o * (j - cc.1) =
          lay.sb + eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) by omega] at hL
        exact hL
      · have hE := hnd0.2 l hl
        rw [hdot1, hnd0BS] at hE
        have hEq1 : lay.sb + eLane6 P o.i0 + posStride4 o * cc.1 + 1 + o.row / 8 + l +
            posStride4 o * (j - cc.1) =
            lay.sb + eLane6 P o.i0 + posStride4 o * j + 1 + o.row / 8 + l := by omega
        have hEq2 : lay.sb + eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * cc.1 + 1 +
            4 * posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * 0) 2 + l +
            posStride4 o * (j - cc.1) =
            lay.sb + eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + 1 +
            4 * posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) 2 + l := by
          simp only [Nat.mul_zero, Nat.add_zero]; omega
        rw [hEq1, hEq2] at hE
        exact hE
    | succ lvl' =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hlvl' : lvl' < o.path4 - 1 := by omega
      obtain ⟨lc, hlc, hlc1, hlc2⟩ := chunks_cover hlvl'
      obtain ⟨q2, h2, hA2⟩ := seqAll_both _ _ h1.2.2.1 hA1.2.2.1 _ (List.mem_map_of_mem hlc)
      have hld : lvl' - lc.1 < 2 ^ lc.2 := by omega
      have hjf : (lvl' - lc.1) + 2 ^ lc.2 * (j - cc.1) < 2 ^ [lc.2, cc.2].sum := by
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero, pow_add]
        have h1lt : 2 ^ lc.2 * (j - cc.1) + 2 ^ lc.2 ≤ 2 ^ lc.2 * 2 ^ cc.2 := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hjd
        omega
      have hu2 : Loop.unflat [lc.2, cc.2] ((lvl' - lc.1) + 2 ^ lc.2 * (j - cc.1)) = [lvl' - lc.1, j - cc.1] :=
        unflat_two_eq hld hjd
      have hdot2 : ∀ s1 s2, Loop.dot [s1, s2] (Loop.unflat [lc.2, cc.2] ((lvl' - lc.1) + 2 ^ lc.2 * (j - cc.1))) =
          s1 * (lvl' - lc.1) + s2 * (j - cc.1) := fun s1 s2 => by
        rw [hu2]; simp [Loop.dot]
      have hdot00 : Loop.dot [0, 0] (Loop.unflat [lc.2, cc.2] ((lvl' - lc.1) + 2 ^ lc.2 * (j - cc.1))) = 0 := by
        rw [hdot2]; ring
      have hls : lc.1 + (lvl' - lc.1) = lvl' := by omega
      have hnd := nodeLoop4_spec h2 hA2 hjf
        (by rw [hdot00, Nat.add_zero]; exact hin.flag)
        (by rw [hdot2, show bitBase4 os lay k + o.h * cc.1 + 2 * (lc.1 + 1) +
              (2 * (lvl' - lc.1) + o.h * (j - cc.1)) =
              bitBase4 os lay k + o.h * j + (2 * (lvl' + 1)) by omega]
            exact hbitBool (2 * (lvl' + 1)) (by omega))
        (by rw [hdot2, show bitBase4 os lay k + o.h * cc.1 + 2 * (lc.1 + 1) + 1 +
              (2 * (lvl' - lc.1) + o.h * (j - cc.1)) =
              bitBase4 os lay k + o.h * j + (2 * (lvl' + 1) + 1) by omega]
            exact hbitBool (2 * (lvl' + 1) + 1) (by omega))
      have hndBS : bitSum M (bitBase4 os lay k + o.h * cc.1 + 2 * (lc.1 + 1)) [2, o.h]
          (Loop.unflat [lc.2, cc.2] ((lvl' - lc.1) + 2 ^ lc.2 * (j - cc.1))) 2 =
          posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * (lvl' + 1)) 2 := by
        refine bitSum_eq_posL6_off fun y hy => ?_
        rw [hdot2, show bitBase4 os lay k + o.h * cc.1 + 2 * (lc.1 + 1) + y +
          (2 * (lvl' - lc.1) + o.h * (j - cc.1)) =
          bitBase4 os lay k + o.h * j + (2 * (lvl' + 1) + y) by omega,
          hbit (2 * (lvl' + 1) + y) (by omega), Nat.add_assoc]
      have hns : nodeStride4 * lc.1 + nodeStride4 + nodeStride4 * (lvl' - lc.1) =
          nodeStride4 * (lvl' + 1) := by
        have : lc.1 + 1 + (lvl' - lc.1) = lvl' + 1 := by omega
        calc nodeStride4 * lc.1 + nodeStride4 + nodeStride4 * (lvl' - lc.1)
            = nodeStride4 * (lc.1 + 1 + (lvl' - lc.1)) := by ring
          _ = nodeStride4 * (lvl' + 1) := by rw [this]
      have hnsPrev : nodeStride4 * lc.1 + nodeStride4 * (lvl' - lc.1) = nodeStride4 * lvl' := by
        rw [← Nat.mul_add, hls]
      refine ⟨?_, fun l hl => ?_⟩
      · have hL := hnd.1
        rw [hdot2] at hL
        have hEq : lay.sb + eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * cc.1 +
            nodeStride4 * lc.1 + nodeStride4 + (nodeStride4 * (lvl' - lc.1) + posStride4 o * (j - cc.1)) =
            lay.sb + eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (lvl' + 1) := by
          omega
        rw [hEq] at hL
        exact hL
      · have hE := hnd.2 l hl
        rw [hdot2, hndBS] at hE
        have hEq1 : lay.sb + eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * cc.1 +
            nodeStride4 * lc.1 + 17 + l + (nodeStride4 * (lvl' - lc.1) + posStride4 o * (j - cc.1)) =
            lay.sb + eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * lvl' + 17 + l := by
          omega
        have hEq2 : lay.sb + eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * cc.1 +
            nodeStride4 * lc.1 + nodeStride4 + 1 +
            4 * posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * (lvl' + 1)) 2 + l +
            (nodeStride4 * (lvl' - lc.1) + posStride4 o * (j - cc.1)) =
            lay.sb + eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (lvl' + 1) + 1 +
            4 * posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * (lvl' + 1)) 2 + l := by
          omega
        rw [hEq1, hEq2] at hE
        exact hE

/-- **Full circuit soundness of `linkProgram4`**: combines `qltLoop` (`qltEntries6`) and
`openingLoops4_sound` over all openings `os` to establish `LaneLink4 P os ws ∧ PadOkB`. -/
theorem linkProgram4_sound {c : Ctx} {M : Mem} {P : List PE6} {os : List Open4Q}
    {lay : Layout6} {ws : List Word}
    (hQ : QOk4 P os lay) (hin : QIn4 P os lay ws M)
    (hws : 2 ^ lay.m ≤ ws.length) (hL8 : hashedLen6 P % 8 = 0)
    (hOB : ∀ o ∈ os, eLane6 P o.i0 + posStride4 o * o.t ≤ 2 ^ lay.m ∧
      eLane6 P o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay.m)
    {N : ℕ} (hinj : GInj N) (hN : c.cells .K ≤ N) (hNs : lay.sb + 2 ^ lay.m ≤ N)
    {pt : Ptr}
    (h : SegsHold c M pt (linkProgram4 P os lay pt).2)
    (hA : SegsAssert M pt (linkProgram4 P os lay pt).2) :
    LaneLink4 P os ws ∧ PadOkB (wordsBytes ws) (hashedLen6 P) := by
  unfold linkProgram4 at h hA
  simp only [hold_bind, assert_bind] at h hA
  have hS : ∀ x < 2 ^ lay.m, M.k (lay.sb + x) = laneK ws x := hin.stream
  have LV : ∀ a v, a < 2 ^ lay.m → v < 2 ^ 64 → M.k (lay.sb + a) = kOf v → lw ws a = v :=
    fun a v ha hv hm => lw_of_kOf hv (by rw [← hS a ha, hm])
  have LE : ∀ a b, a < 2 ^ lay.m → b < 2 ^ lay.m → M.k (lay.sb + a) = M.k (lay.sb + b) → lw ws a = lw ws b :=
    fun a b ha hb hm => lw_of_laneK (by rw [← hS a ha, ← hS b hb, hm])
  have QE : ∀ e ∈ qltEntries6 P lay, M.k e.1 = kOf e.2.2 ∧ ∀ l < 4, M.k (e.1 + 1 + l) = M.k (e.2.1 + l) := by
    intro e he
    have hmem : e ∈ qltPadded6 P lay := List.mem_append_left _ he
    obtain ⟨idx, hidx, hke⟩ := List.mem_iff_getElem.mp hmem
    rw [qltPadded6_length P lay hQ.qlen] at hidx
    have hkd : (qltPadded6 P lay).getD idx (0, 0, 0) = e := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [qltPadded6_length P lay hQ.qlen]; exact hidx)]
      simpa using hke
    have hd := tblOf_getD (qltPadded6 P lay) (k := idx) (by rw [qltPadded6_length P lay hQ.qlen]; exact hidx)
    rw [hkd] at hd
    have hlenD : (qltData6 P lay).length = 3 * 2 ^ lay.aQ := by
      rw [qltData6, tblOf_length, qltPadded6_length P lay hQ.qlen]
    have t0 := hin.table (3 * idx) (by omega)
    have t1 := hin.table (3 * idx + 1) (by omega)
    have t2 := hin.table (3 * idx + 2) (by omega)
    simp only [qltData6] at t0 t1 t2
    rw [hd.1] at t0; rw [hd.2.1] at t1; rw [hd.2.2] at t2
    obtain ⟨b1, b2, b3, b4, -⟩ := hQ.qbound e he
    have hq := qltLoop_spec h.1 hA.1 hin.flag hinj hN (jf := idx) (e₁ := e.1) (e₂ := e.2.1) hidx
      (by omega) (by omega) t0 (by rw [show lay.qt + 1 + 3 * idx = lay.qt + (3 * idx + 1) by ring]; exact t1)
    rw [show lay.qt + 2 + 3 * idx = lay.qt + (3 * idx + 2) by ring, t2] at hq
    exact hq
  have hC0m : (lay.sb, lay.sb + 1, lane0C) ∈ qltEntries6 P lay := by
    simp [qltEntries6]
  have hC1m : (lay.sb + 1, lay.sb + 2, lane1C6) ∈ qltEntries6 P lay := by
    simp [qltEntries6]
  have hPosLt : ∀ o ∈ os, ∀ j < o.t, ∀ l, l < 4 →
      eLane6 P o.ce + 5 + capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l < 2 ^ lay.m := by
    intro o ho j _ l hl
    have hlt64 : posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6 < 2 ^ 6 :=
      posL6_lt _ _ _ _ _
    have hcapLe : capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) ≤ capChunkOffset4 63 := by
      unfold capChunkOffset4 capChunkStride4
      omega
    have := (hOB o ho).2
    omega
  have hOpenEv : ∀ o ∈ os, ∀ j < o.t,
      lw ws (eLane6 P o.i0 + posStride4 o * j) = o.row ∧
      (∀ lvl < o.path4,
        let leafW := eLane6 P o.i0 + posStride4 o * j
        let nodeW := leafW + (5 + o.row / 8) + nodeStride4 * lvl
        let prevW := if lvl = 0 then leafW + 1 + o.row / 8 else leafW + (5 + o.row / 8) + nodeStride4 * (lvl - 1) + 17
        let slot  := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2
        lw ws nodeW = nodePayloadBytes4W ∧
        ∀ l < 4, lw ws (prevW + l) = lw ws (nodeW + 1 + 4 * slot + l)) ∧
      (∀ l < 4,
        let leafW := eLane6 P o.i0 + posStride4 o * j
        let topW  := leafW + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17
        let capIdx := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6
        lw ws (topW + l) = lw ws (eLane6 P o.ce + 5 + capChunkOffset4 capIdx + l)) := by
    intro o ho j hj
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ho
    have hko : os.getD k default = o := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact hkeq
    obtain ⟨q1, h1, hA1⟩ := seqAll_both _ _ h.2.1 hA.2.1 _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    rw [hko] at h1 hA1
    obtain ⟨hp1, hhh, _, hrow64⟩ := hQ.opens o ho
    obtain ⟨hleaf, hcap, hnd⟩ := openingLoops4_sound hin hk hko hp1 hhh h1 hA1 hj
    have hob := (hOB o ho).1
    have hps_le : posStride4 o * (j + 1) ≤ posStride4 o * o.t := Nat.mul_le_mul_left _ hj
    have hps_exp : posStride4 o * (j + 1) = posStride4 o * j + ((5 + o.row / 8) + nodeStride4 * o.path4) := by
      unfold posStride4; ring
    refine ⟨?_, fun lvl hlvl => ?_, fun l hl => ?_⟩
    · refine LV _ o.row (by omega) hrow64 ?_
      rwa [show lay.sb + (eLane6 P o.i0 + posStride4 o * j) = lay.sb + eLane6 P o.i0 + posStride4 o * j by omega]
    · obtain ⟨hnL, hnE⟩ := hnd lvl hlvl
      have hnodeLt : eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * lvl + 17 ≤ 2 ^ lay.m := by
        have hmul : nodeStride4 * (lvl + 1) ≤ nodeStride4 * o.path4 := Nat.mul_le_mul_left _ hlvl
        have : nodeStride4 * (lvl + 1) = nodeStride4 * lvl + 21 := by unfold nodeStride4; ring
        omega
      have hslotLt : posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2 < 4 := posL6_lt _ _ _ _ _
      refine ⟨LV _ nodePayloadBytes4W (by omega) (by unfold nodePayloadBytes4W; decide) ?_, fun l hl => ?_⟩
      · rwa [show lay.sb + (eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * lvl) =
          lay.sb + eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * lvl by omega]
      · have hE := hnE l hl
        cases lvl with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte] at hE hslotLt ⊢
          refine LE _ _ (by omega) (by omega) ?_
          simpa only [Nat.add_assoc] using hE
        | succ lvl' =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hE ⊢
          have hnodePrev : nodeStride4 * lvl' + 21 = nodeStride4 * (lvl' + 1) := by
            unfold nodeStride4; ring
          refine LE _ _ (by omega) (by omega) ?_
          simpa only [Nat.add_assoc] using hE
    · have htopLt : eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17 + l < 2 ^ lay.m := by
        have : nodeStride4 * (o.path4 - 1) + 21 = nodeStride4 * o.path4 := by
          unfold nodeStride4; omega
        omega
      refine LE _ _ htopLt (hPosLt o ho j hj l hl) ?_
      have hc := hcap l hl
      have hL1 : lay.sb + (eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17 + l) =
          lay.sb + eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * j + nodeStride4 * (o.path4 - 1) + 17 + l := by omega
      have hL2 : lay.sb + (eLane6 P o.ce + 5 + capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l) =
          lay.sb + eLane6 P o.ce + 5 + capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l := by omega
      rw [hL1, hL2]
      exact hc
  refine ⟨⟨?_, ?_, ?_, ?_, fun o ho j hj => (hOpenEv o ho j hj).1,
    fun o ho j hj lvl hlvl => (hOpenEv o ho j hj).2.1 lvl hlvl,
    fun o ho j hj l hl => (hOpenEv o ho j hj).2.2 l hl⟩, ?_⟩
  · have := hQ.hT; omega
  · obtain ⟨-, -, b3, -, b5⟩ := hQ.qbound _ hC0m
    exact LV 0 lane0C (by omega) b5 (by simpa using (QE _ hC0m).1)
  · obtain ⟨-, -, b3, -, b5⟩ := hQ.qbound _ hC1m
    exact LV 1 lane1C6 (by omega) b5 (QE _ hC1m).1
  · intro i hi st g hk
    have hmem : (lay.sb + eLane6 P i, lay.sb + ansLane6 P st, (P.getD i default).len) ∈ qltEntries6 P lay := by
      have hgi : P[i] = P.getD i default := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      apply List.mem_append_left; apply List.mem_append_right
      rw [List.mem_filterMap]
      exact ⟨(P[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]),
        by simp only [hgi, hk]⟩
    obtain ⟨-, -, b3, b4, b5⟩ := hQ.qbound _ hmem
    dsimp only at b3 b4 b5
    obtain ⟨hL, hE⟩ := QE _ hmem
    refine ⟨LV _ _ (by omega) b5 hL, fun l hl => ?_⟩
    refine LE _ _ (by omega) (by omega) ?_
    rw [show lay.sb + (eLane6 P i + 1 + l) = lay.sb + eLane6 P i + 1 + l by omega,
        show lay.sb + (ansLane6 P st + l) = lay.sb + ansLane6 P st + l by omega]
    exact hE l hl
  · -- Sponge padding `PadOkB` from the QLT padding entries
    intro q hq1 hq2
    have hdiv : hashedLen6 P / 8 ≤ q / 8 := Nat.div_le_div_right hq1
    have hq_lt : q / 8 - hashedLen6 P / 8 < 17 * Lvm.QLink.nBlk (hashedLen6 P) - hashedLen6 P / 8 := by
      have : q / 8 < 17 * Lvm.QLink.nBlk (hashedLen6 P) := by omega
      omega
    have hm : (lay.sb + q / 8, lay.sb + q / 8 + 1, padLane (hashedLen6 P) (q / 8)) ∈ qltEntries6 P lay := by
      apply List.mem_append_right
      rw [List.mem_map]
      exact ⟨q / 8 - hashedLen6 P / 8, List.mem_range.mpr hq_lt, by
        simp only [show hashedLen6 P / 8 + (q / 8 - hashedLen6 P / 8) = q / 8 by omega]⟩
    obtain ⟨-, -, b3, -, b5⟩ := hQ.qbound _ hm
    have hv := LV (q / 8) _ (by omega) b5 (QE _ hm).1
    have hb := byte_of_lane ws (q / 8) (q % 8) (by omega)
    rw [show 8 * (q / 8) + q % 8 = q by omega, hv, padLane_byte _ _ _ (by omega),
      show 8 * (q / 8) + q % 8 = q by omega] at hb
    exact hb

/-! ## 2. 4-ary `128 B` Node Sibling Extraction & Word-Aligned Reassembly (`sibs4Of`, `reassemble4`) -/

/-- Extract the 3 non-`slot` 32-byte sibling digests (`96 B`) from a `128 B` 4-ary internal node query `q`. -/
def sibs4Of (q : ByteArray) (slot : ℕ) : List UInt8 :=
  let b := bl q
  let c0 := (b.drop 0).take 32
  let c1 := (b.drop 32).take 32
  let c2 := (b.drop 64).take 32
  let c3 := (b.drop 96).take 32
  match slot % 4 with
  | 0 => c1 ++ c2 ++ c3
  | 1 => c0 ++ c2 ++ c3
  | 2 => c0 ++ c1 ++ c3
  | _ => c0 ++ c1 ++ c2

private theorem drop_take_32_len (l : List UInt8) (o : ℕ) (h : o + 32 ≤ l.length) :
    ((l.drop o).take 32).length = 32 := by
  simp only [List.length_take, List.length_drop]; omega

theorem sibs4Of_length (q : ByteArray) (slot : ℕ) (hq : q.size = nodePayloadBytes4W) :
    (sibs4Of q slot).length = 96 := by
  have hbl : (bl q).length = 128 := by rw [bl_size, hq]; rfl
  have h0 : (((bl q).drop 0).take 32).length = 32 := drop_take_32_len (bl q) 0 (by omega)
  have h1 : (((bl q).drop 32).take 32).length = 32 := drop_take_32_len (bl q) 32 (by omega)
  have h2 : (((bl q).drop 64).take 32).length = 32 := drop_take_32_len (bl q) 64 (by omega)
  have h3 : (((bl q).drop 96).take 32).length = 32 := drop_take_32_len (bl q) 96 (by omega)
  unfold sibs4Of
  dsimp only
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  match h : slot % 4 with
  | 0 => simp only [List.length_append, h1, h2, h3]
  | 1 => simp only [List.length_append, h0, h2, h3]
  | 2 => simp only [List.length_append, h0, h1, h3]
  | 3 => simp only [List.length_append, h0, h1, h2]
  | k + 4 => omega

private theorem win_toList_eq (q : ByteArray) (o : ℕ) (h : o + 32 ≤ q.size) :
    (Lvm.FS.win q o).toList = ((bl q).drop o).take 32 := by
  have hbl : (bl q).length = q.size := bl_size q
  have h32 : (((bl q).drop o).take 32).length = 32 := drop_take_32_len (bl q) o (by omega)
  apply List.ext_getElem
  · simp [h32]
  · intro i hi1 hi2
    simp only [Lvm.FS.win, Lvm.FS.dg, Vector.toList_ofFn, List.getElem_ofFn, List.getElem_take,
      List.getElem_drop]
    have hqb : Lvm.FS.qb q = bl q := rfl
    have hi32 : i < 32 := by simpa using hi1
    rw [hqb, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
    rfl

private theorem list_split_128 (l : List UInt8) (hl : l.length = 128) :
    ((l.drop 0).take 32) ++ ((l.drop 32).take 32) ++ ((l.drop 64).take 32) ++ ((l.drop 96).take 32) = l := by
  have h0 : ((l.drop 0).take 32).length = 32 := drop_take_32_len l 0 (by omega)
  have h1 : ((l.drop 32).take 32).length = 32 := drop_take_32_len l 32 (by omega)
  have h2 : ((l.drop 64).take 32).length = 32 := drop_take_32_len l 64 (by omega)
  have h3 : ((l.drop 96).take 32).length = 32 := drop_take_32_len l 96 (by omega)
  apply List.ext_getElem
  · simp [h1, h2, h3, hl]
  · intro i hi1 hi2
    by_cases c0 : i < 32
    · rw [List.getElem_append_left (by simp only [List.length_append, h0, h1, h2]; omega),
          List.getElem_append_left (by simp only [List.length_append, h0, h1]; omega),
          List.getElem_append_left (by simp only [h0]; omega)]
      simp
    · by_cases c1 : i < 64
      · rw [List.getElem_append_left (by simp only [List.length_append, h0, h1, h2]; omega),
            List.getElem_append_left (by simp only [List.length_append, h0, h1]; omega),
            List.getElem_append_right (by simp only [h0]; omega)]
        simp only [h0, List.getElem_take, List.getElem_drop]
        congr 1; omega
      · by_cases c2 : i < 96
        · rw [List.getElem_append_left (by simp only [List.length_append, h0, h1, h2]; omega),
              List.getElem_append_right (by simp only [List.length_append, h0, h1]; omega)]
          simp only [List.length_append, h0, h1, List.getElem_take, List.getElem_drop]
          congr 1; omega
        · rw [List.getElem_append_right (by simp only [List.length_append, h0, h1, h2]; omega)]
          simp only [List.length_append, h0, h1, h2, List.getElem_take, List.getElem_drop]
          congr 1; omega

/-- **Exact `128 B` 4-ary node reconstruction**: reinserting `cur = win q (32 * (slot % 4))` with
the 3 siblings extracted from `sibs4Of q slot` recovers `q` identically! -/
theorem nodeQuery4W_of_sibs4 (q : ByteArray) (slot : ℕ) (hq : q.size = nodePayloadBytes4W)
    (s0 s1 s2 : Digest)
    (hs0 : s0.toList = ((sibs4Of q slot).drop 0).take 32)
    (hs1 : s1.toList = ((sibs4Of q slot).drop 32).take 32)
    (hs2 : s2.toList = ((sibs4Of q slot).drop 64).take 32) :
    nodeQuery4W slot (Lvm.FS.win q (32 * (slot % 4))) s0 s1 s2 = q := by
  have h128 : q.size = 128 := hq
  have hbl : (bl q).length = 128 := by rw [bl_size, h128]
  have hw0 := win_toList_eq q 0 (by omega)
  have hw1 := win_toList_eq q 32 (by omega)
  have hw2 := win_toList_eq q 64 (by omega)
  have hw3 := win_toList_eq q 96 (by omega)
  have hL0 : (((bl q).drop 0).take 32).length = 32 := drop_take_32_len (bl q) 0 (by omega)
  have hL1 : (((bl q).drop 32).take 32).length = 32 := drop_take_32_len (bl q) 32 (by omega)
  have hL2 : (((bl q).drop 64).take 32).length = 32 := drop_take_32_len (bl q) 64 (by omega)
  have hL3 : (((bl q).drop 96).take 32).length = 32 := drop_take_32_len (bl q) 96 (by omega)
  have hspl : ∀ a b c : List UInt8, a.length = 32 → b.length = 32 → c.length = 32 →
      (((a ++ b ++ c).drop 0).take 32 = a) ∧
      (((a ++ b ++ c).drop 32).take 32 = b) ∧
      (((a ++ b ++ c).drop 64).take 32 = c) := by
    intro a b c ha hb hc
    refine ⟨?_, ?_, ?_⟩
    · rw [List.drop_zero, List.append_assoc, List.take_left' ha]
    · rw [List.append_assoc, List.drop_left' ha, List.take_left' hb]
    · rw [show 64 = (a ++ b).length by simp [ha, hb], List.drop_left, List.take_of_length_le (by omega)]
  apply ba_of_bl
  change ((children4 slot (Lvm.FS.win q (32 * (slot % 4))) s0 s1 s2).flatMap Vector.toList) = bl q
  unfold children4
  unfold sibs4Of at hs0 hs1 hs2
  dsimp only at hs0 hs1 hs2
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  match h : slot % 4 with
  | 0 =>
    rw [h] at hs0 hs1 hs2
    obtain ⟨e0, e1, e2⟩ := hspl _ _ _ hL1 hL2 hL3
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.mul_zero, hw0, hs0, hs1, hs2, e0, e1, e2]
    simpa [List.append_assoc] using list_split_128 (bl q) hbl
  | 1 =>
    rw [h] at hs0 hs1 hs2
    obtain ⟨e0, e1, e2⟩ := hspl _ _ _ hL0 hL2 hL3
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.mul_one, hw1, hs0, hs1, hs2, e0, e1, e2]
    simpa [List.append_assoc] using list_split_128 (bl q) hbl
  | 2 =>
    rw [h] at hs0 hs1 hs2
    obtain ⟨e0, e1, e2⟩ := hspl _ _ _ hL0 hL1 hL3
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, show 32 * 2 = 64 by decide, hw2, hs0, hs1, hs2, e0, e1, e2]
    simpa [List.append_assoc] using list_split_128 (bl q) hbl
  | 3 =>
    rw [h] at hs0 hs1 hs2
    obtain ⟨e0, e1, e2⟩ := hspl _ _ _ hL0 hL1 hL2
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, show 32 * 3 = 96 by decide, hw3, hs0, hs1, hs2, e0, e1, e2]
    simpa [List.append_assoc] using list_split_128 (bl q) hbl
  | k + 4 => omega

/-- Single plan entry's wire contribution to a 4-ary `VInner4` proof (`96 B` siblings per 4-ary node). -/
def contrib4 (tr : Trace) (i : ℕ) : PE6 → List UInt8
  | ⟨.q0, _⟩ => []
  | ⟨.fs _ _, _⟩ => (bl (qOf tr i)).drop 32
  | ⟨.seed, _⟩ => (bl (qOf tr i)).drop 32
  | ⟨.leaf, _⟩ => bl (qOf tr i)
  | ⟨.node pd sh h lvl _, _⟩ =>
      let pos := Lvm6.Q.posOf tr pd sh h
      sibs4Of (qOf tr i) (pos / 2 ^ lvl)

/-- Prefix of the reassembled 4-ary proof body up to plan entry `k`. -/
def bodyTo4 (tr : Trace) (P : List PE6) (k : ℕ) : List UInt8 :=
  (List.range k).flatMap fun i => contrib4 tr i (P.getD i default)

/-- **Reassembled 4-ary `VInner4` proof** from a 4-ary plan `P` and trace `tr`. -/
def reassemble4 (P : List PE6) (tr : Trace) : Proof :=
  ⟨(bodyTo4 tr P P.length).toArray⟩

theorem contrib4_length_le (tr : Trace) (i : ℕ) (e : PE6) : (contrib4 tr i e).length ≤ (qOf tr i).size := by
  have hb : (bl (qOf tr i)).length = (qOf tr i).size := bl_size _
  rcases e with ⟨k, len⟩
  cases k with
  | q0 => simp [contrib4]
  | fs _ _ => simp [contrib4, hb]
  | seed => simp [contrib4, hb]
  | leaf => simp [contrib4, hb]
  | node pd sh h lvl cap =>
    unfold contrib4 sibs4Of
    dsimp only
    have hlt : Lvm6.Q.posOf tr pd sh h / 2 ^ lvl % 4 < 4 := Nat.mod_lt _ (by decide)
    match hm : Lvm6.Q.posOf tr pd sh h / 2 ^ lvl % 4 with
    | 0 | 1 | 2 | 3 =>
      simp only [List.length_append, List.length_take, List.length_drop, hb]
      omega
    | m + 4 => omega

theorem bodyTo4_succ (tr : Trace) (P : List PE6) (k : ℕ) :
    bodyTo4 tr P (k + 1) = bodyTo4 tr P k ++ contrib4 tr k (P.getD k default) := by
  simp [bodyTo4, List.range_succ]

theorem bodyTo4_from_two (tr : Trace) (P : List PE6)
    (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    (h1 : ∃ hdrB, P.getD 1 default = ⟨.fs 0 0, 32 + hdrB⟩) :
    ∀ j, ∃ rest, bodyTo4 tr P (j + 2) = hdrOf6 tr ++ rest
  | 0 => by
    obtain ⟨hdrB, h1⟩ := h1
    refine ⟨[], ?_⟩
    rw [show 0 + 2 = 2 from rfl, bodyTo4_succ, bodyTo4_succ, h0, h1]
    simp [bodyTo4, contrib4, hdrOf6]
  | j + 1 => by
    obtain ⟨r, hr⟩ := bodyTo4_from_two tr P h0 h1 j
    exact ⟨r ++ _, by rw [show j + 1 + 2 = (j + 2) + 1 by omega, bodyTo4_succ, hr, List.append_assoc]⟩

/-- The reassembled 4-ary proof starts with `hdrOf6 tr` whenever `P[0] = q0`, `P[1] = fs 0 0 (32 + hdrB)`. -/
theorem bl_reassemble4_hdr (tr : Trace) (P : List PE6)
    (hP2 : 2 ≤ P.length) (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    (h1 : ∃ hdrB, P.getD 1 default = ⟨.fs 0 0, 32 + hdrB⟩) :
    ∃ rest, bl (reassemble4 P tr) = hdrOf6 tr ++ rest := by
  rw [reassemble4, bl_mk]
  have h := bodyTo4_from_two tr P h0 h1 (P.length - 2)
  rwa [show P.length - 2 + 2 = P.length by omega] at h

theorem extract_hdr_reassemble4 {tr : Trace} {P : List PE6} {hdrB : ℕ}
    (hP2 : 2 ≤ P.length) (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    (h1 : P.getD 1 default = ⟨.fs 0 0, 32 + hdrB⟩)
    (hsz1 : (qOf tr 1).size = 32 + hdrB) :
    bl ((reassemble4 P tr).extract 0 hdrB) = hdrOf6 tr := by
  obtain ⟨rest, hr⟩ := bl_reassemble4_hdr tr P hP2 h0 ⟨hdrB, h1⟩
  have hlen : (hdrOf6 tr).length = hdrB := by
    rw [hdrOf6, List.length_drop, bl_size, hsz1]; omega
  rw [show hdrB = 0 + (hdrOf6 tr).length by omega]
  exact Lvm6.Q.bl_extract_body (by rw [List.drop_zero, hr]) rfl

/-- Static entry-0 and entry-1 facts for both deployed 4-ary plans (`planLeaf4_t8` & `planPure4_t7`). -/
theorem plans4_hdr_entries :
    2 ≤ planLeaf4_t8.length ∧ planLeaf4_t8.getD 0 default = ⟨.q0, 7⟩ ∧
    planLeaf4_t8.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 43⟩ ∧
    2 ≤ planPure4_t7.length ∧ planPure4_t7.getD 0 default = ⟨.q0, 7⟩ ∧
    planPure4_t7.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 44⟩ := by
  decide +kernel

/-! ## 3. 4-ary Child Header (`ChildHdr4`) -> `hdrOkWith4 = true` -/

/-- **4-ary `VInner4` child header validity** (both `b = 0` Leaf4 and `b ∈ {1, 2}` Pure4). -/
def ChildHdr4 (isPure : Bool) (vk c : Digest) (tr : Trace) : Prop :=
  let H := hdrOf6 tr
  let b := le8 H 8
  let n := le8 H 16
  H.take 8 = magicInner4 ∧
  dig32 H 88 = vk ∧
  if isPure then
    (b = 1 ∨ b = 2) ∧ n = 0 ∧ c = nodeStmt (dig32 H 56) (dig32 H 24)
  else
    b = 0 ∧ n = 2 ^ 17 ∧ dig32 H 56 = zeroDigest ∧ c = leafStmt (dig32 H 24) n

private theorem u64At_le8_4 (x : ByteArray) (o : ℕ) : Lvm.u64At x o = le8 (bl x) o := by
  show (Lvm.laneAt x o).toNat = _
  rw [Lvm.VEq.toNat_laneAt]
  simp only [le8, Fin.sum_univ_eight, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.map_append, List.sum_append, get!_bl]
  norm_num

private theorem digestAt_dig32_4 (x : ByteArray) (o : ℕ) : Lvm.digestAt x o = dig32 (bl x) o := by
  apply Vector.ext
  intro i hi
  simp only [Lvm.digestAt, dig32, Vector.getElem_ofFn, get!_bl]

private theorem magicInner4_getD {H : List UInt8} (hm : H.take 8 = magicInner4) {i : ℕ} (hi : i < 8) :
    H.getD i 0 = magicInner4.getD i 0 := by
  rw [← hm, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi]

/-- **4-ary header bridge**: on any trace whose seed has size `32 + hdrB` and passes `ChildHdr4`,
the reassembled 4-ary proof passes `hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c`. -/
theorem hdrOkWith4_of_childHdr4 {P : List PE6} {isPure : Bool} {vk c : Digest} {tr : Trace} {hdrB : ℕ}
    (hP2 : 2 ≤ P.length) (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    (h1 : P.getD 1 default = ⟨.fs 0 0, 32 + hdrB⟩)
    (hsz1 : (qOf tr 1).size = 32 + hdrB)
    (hH : ChildHdr4 isPure vk c tr) :
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c ((reassemble4 P tr).extract 0 hdrB) = true := by
  have hbl := extract_hdr_reassemble4 hP2 h0 h1 hsz1
  unfold ChildHdr4 at hH
  obtain ⟨hm, hvk, hrest⟩ := hH
  generalize (reassemble4 P tr).extract 0 hdrB = x at hbl ⊢
  have e1 : ((List.range 8).all fun i => x.get! i == magicInner4.getD i 0) = true := by
    refine List.all_eq_true.mpr fun i hi => ?_
    have hi8 := List.mem_range.mp hi
    rw [get!_bl, hbl, beq_iff_eq, magicInner4_getD hm hi8]
  unfold hdrOkWith4
  simp only [e1, Bool.true_and, u64At_le8_4, digestAt_dig32_4, hbl, hvk]
  cases isPure with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    obtain ⟨hb0, hn, hc0, hc⟩ := hrest
    simp [hb0, hn, hc0, hc]
  | true =>
    simp only [↓reduceIte] at hrest
    obtain ⟨hb12, hn, hc⟩ := hrest
    rcases hb12 with hb1 | hb2
    · simp [hb1, hn, hc]
    · simp [hb2, hn, hc]

/-! ## 4. 4-ary `climbN4W` / `openN4W` Trace Replay (`runLog` & `runSeq`) & `FullBad4`-Free Monotonicity -/

/-- Exact 4-ary `climbN4W` path link condition on a proof `π` and log `L`. -/
def Climb4Linked (L : Log) (π : ByteArray) : ℕ → Digest → ℕ → ℕ → Digest → ℕ → Prop
  | 0, d, _, off, top, off' => top = d ∧ off' = off
  | rem + 1, d, q, off, top, off' =>
      off + 96 ≤ π.size ∧
      ∃ d' : Digest,
        L.find? (fun e => decide (e.1 = nodeQuery4W (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64)))) =
          some (nodeQuery4W (q % 4) d (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64)), d') ∧
        Climb4Linked L π rem d' (q / 4) (off + 96) top off'

/-- **Exact `climbN4W` log replay**: any `Climb4Linked` 4-ary path replays `climbN4W` on `L`. -/
theorem climbN4W_runLog_of_link4 {L : Log} {π : ByteArray} :
    ∀ {rem : ℕ} {d top : Digest} {q off off' : ℕ} {k : Digest → ℕ → OProg Bool},
      Climb4Linked L π rem d q off top off' →
      (climbN4W π rem d q off k).runLog L = (k top off').runLog L
  | 0, _, _, _, _, _, _, ⟨rfl, rfl⟩ => rfl
  | rem + 1, d, top, q, off, off', k, ⟨hsz, d', hfind, hrest⟩ => by
    unfold climbN4W
    rw [ite_eq_right (Nat.not_lt.mpr hsz)]
    simp only [OProg.runLog, hfind, Option.bind_some]
    exact climbN4W_runLog_of_link4 hrest

/-- Exact sequential (`runSeq`) 4-ary `climbN4W` trace slice condition. -/
def Climb4Seq (π : ByteArray) : ℕ → Digest → ℕ → ℕ → Trace → Digest → ℕ → Prop
  | 0, d, _, off, tr, top, off' => tr = [] ∧ top = d ∧ off' = off
  | rem + 1, d, q, off, tr, top, off' =>
      off + 96 ≤ π.size ∧
      ∃ d' tr',
        tr = (nodeQuery4W (q % 4) d (Lvm.digestAt π off) (Lvm.digestAt π (off + 32))
          (Lvm.digestAt π (off + 64)), d') :: tr' ∧
        Climb4Seq π rem d' (q / 4) (off + 96) tr' top off'

/-- **Exact `climbN4W` sequential trace replay (`runSeq`)**. -/
theorem climbN4W_runSeq_of_seq4 {π : ByteArray} :
    ∀ {rem : ℕ} {d top : Digest} {q off off' : ℕ} {tr rest : Trace} {k : Digest → ℕ → OProg Bool},
      Climb4Seq π rem d q off tr top off' →
      (climbN4W π rem d q off k).runSeq (tr ++ rest) = (k top off').runSeq rest
  | 0, _, _, _, _, _, _, _, _, ⟨rfl, rfl, rfl⟩ => rfl
  | rem + 1, d, top, q, off, off', tr, rest, k, ⟨hsz, d', tr', htr, hrest⟩ => by
    subst htr
    unfold climbN4W
    rw [ite_eq_right (Nat.not_lt.mpr hsz)]
    simp only [List.cons_append, OProg.runSeq, ↓reduceIte]
    exact climbN4W_runSeq_of_seq4 hrest

/-- Exact 4-ary `openN4W` batch link condition on a proof `π` and log `L`. -/
def Open4Linked (L : Log) (π : ByteArray) (co ht lv lb : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ → Prop
  | [], off, off', os => off' = off ∧ os = []
  | p :: ps, off, off', os =>
      lb ≤ π.size - off ∧
      ∃ d₀ top mid os',
        L.find? (fun e => decide (e.1 = π.extract off (off + lb))) = some (π.extract off (off + lb), d₀) ∧
        Climb4Linked L π ((ht - lv) / 2) d₀ (p % 2 ^ ht) (off + lb) top mid ∧
        capHit4 π co ht lv p top = true ∧
        Open4Linked L π co ht lv lb ps mid off' os' ∧
        os = off :: os'

/-- **Exact `openN4W` log replay**: any `Open4Linked` 4-ary batch replays `openN4W` on `L`. -/
theorem openN4W_runLog_of_link4 {L : Log} {π : ByteArray} {co ht lv lb : ℕ} :
    ∀ {ps : List ℕ} {off off' : ℕ} {os : List ℕ} {k : ℕ → List ℕ → OProg Bool},
      Open4Linked L π co ht lv lb ps off off' os →
      (openN4W π co ht lv lb ps off k).runLog L = (k off' os).runLog L
  | [], _, _, _, _, ⟨rfl, rfl⟩ => rfl
  | p :: ps, off, off', os, k, ⟨hsz, d₀, top, mid, os', hfind, hclimb, hcap, hrest, hos⟩ => by
    subst hos
    unfold openN4W
    rw [ite_eq_right (Nat.not_lt.mpr hsz)]
    simp only [OProg.runLog, hfind, Option.bind_some]
    rw [climbN4W_runLog_of_link4 hclimb, ite_eq_left hcap]
    exact openN4W_runLog_of_link4 hrest

/-- Exact sequential (`runSeq`) 4-ary `openN4W` batch trace slice condition. -/
def Open4Seq (π : ByteArray) (co ht lv lb : ℕ) :
    List ℕ → ℕ → Trace → ℕ → List ℕ → Prop
  | [], off, tr, off', os => tr = [] ∧ off' = off ∧ os = []
  | p :: ps, off, tr, off', os =>
      lb ≤ π.size - off ∧
      ∃ d₀ top mid os' trClimb trRest,
        tr = (π.extract off (off + lb), d₀) :: (trClimb ++ trRest) ∧
        Climb4Seq π ((ht - lv) / 2) d₀ (p % 2 ^ ht) (off + lb) trClimb top mid ∧
        capHit4 π co ht lv p top = true ∧
        Open4Seq π co ht lv lb ps mid trRest off' os' ∧
        os = off :: os'

/-- **Exact `openN4W` sequential trace replay (`runSeq`)**. -/
theorem openN4W_runSeq_of_seq4 {π : ByteArray} {co ht lv lb : ℕ} :
    ∀ {ps : List ℕ} {off off' : ℕ} {os : List ℕ} {tr rest : Trace} {k : ℕ → List ℕ → OProg Bool},
      Open4Seq π co ht lv lb ps off tr off' os →
      (openN4W π co ht lv lb ps off k).runSeq (tr ++ rest) = (k off' os).runSeq rest
  | [], _, _, _, _, _, _, ⟨rfl, rfl, rfl⟩ => rfl
  | p :: ps, off, off', os, tr, rest, k, ⟨hsz, d₀, top, mid, os', trClimb, trRest, htr, hclimb, hcap, hrest, hos⟩ => by
    subst htr; subst hos
    unfold openN4W
    rw [ite_eq_right (Nat.not_lt.mpr hsz)]
    simp only [List.cons_append, List.append_assoc, OProg.runSeq, ↓reduceIte]
    rw [climbN4W_runSeq_of_seq4 hclimb, ite_eq_left hcap]
    exact openN4W_runSeq_of_seq4 hrest

private theorem find?_of_mem_notFullBad4 {L : Log} (hb : ¬ FullBad4 L) {e : ByteArray × Digest}
    (heMem : e ∈ L) : L.find? (fun x => decide (x.1 = e.1)) = some e := by
  have hnodup : (L.map Prod.fst).Nodup := Classical.byContradiction fun h => hb (Or.inl h)
  cases hL : L.find? (fun x => decide (x.1 = e.1)) with
  | none =>
    have hnone := List.find?_eq_none.mp hL e heMem
    simp at hnone
  | some e' =>
    have he'Mem : e' ∈ L := List.mem_of_find?_eq_some hL
    have he'q : e'.1 = e.1 := by have := List.find?_some hL; simpa using this
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he'Mem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp heMem
    have h1 : (L.map Prod.fst)[i]'(by simp [hi]) = (L.map Prod.fst)[j]'(by simp [hj]) := by
      simp [he'q]
    have hfin : (⟨i, by simp [hi]⟩ : Fin (L.map Prod.fst).length) = ⟨j, by simp [hj]⟩ :=
      List.nodup_iff_injective_getElem.mp hnodup h1
    have hij : i = j := congrArg Fin.val hfin
    subst hij; rfl

/-- **`OProg.runLog` monotonicity into any collision-free 4-ary log (`¬ FullBad4 L`)**:
if every query/answer pair of `tr` lies in `L` and `L` has unique queries (`¬ FullBad4 L`),
then every `OProg` result computed on `tr` reproduces identically on `L`! -/
theorem runLog_mono_of_notFullBad4 {tr L : Log} (hsub : ∀ e ∈ tr, e ∈ L) (hb : ¬ FullBad4 L) :
    ∀ {α : Type} (p : OProg α) {v : α}, p.runLog tr = some v → p.runLog L = some v := by
  intro α p
  induction p with
  | ret a => intro v hv; exact hv
  | query q k ih =>
    intro v hv
    simp only [OProg.runLog] at hv ⊢
    cases hf : tr.find? (fun x => decide (x.1 = q)) with
    | none => rw [hf] at hv; simp at hv
    | some e =>
      rw [hf] at hv; simp only [Option.bind_some] at hv
      have heq : e.1 = q := by have := List.find?_some hf; simpa using this
      have hfind := find?_of_mem_notFullBad4 hb (hsub e (List.mem_of_find?_eq_some hf))
      rw [← heq, hfind, Option.bind_some]
      exact ih e.2 hv

/-- **`OProg.runSeq` -> `OProg.runLog` transfer under `¬ FullBad4 L`**:
any sequential trace `tr` accepted by `p.runSeq` whose entries all lie in a collision-free log `L`
also evaluates identically under `p.runLog L`! -/
theorem runLog_of_runSeq_notFullBad4 {L : Log} (hb : ¬ FullBad4 L) :
    ∀ {α : Type} (p : OProg α) {tr : Trace} {v : α},
      (∀ e ∈ tr, e ∈ L) → p.runSeq tr = some v → p.runLog L = some v
  | _, .ret a, [], _, _, hv => by
    simp only [OProg.runSeq, Option.some.injEq] at hv
    subst hv; rfl
  | _, .ret _, _ :: _, _, _, hv => by simp [OProg.runSeq] at hv
  | _, .query _ _, [], _, _, hv => by simp [OProg.runSeq] at hv
  | _, .query q k, (q', a) :: tr, v, hsub, hv => by
    simp only [OProg.runSeq] at hv
    split at hv
    · rename_i hq
      subst hq
      have hfind := find?_of_mem_notFullBad4 hb (hsub (q', a) (List.mem_cons_self ..))
      simp only [OProg.runLog, hfind, Option.bind_some]
      exact runLog_of_runSeq_notFullBad4 hb (k a) (fun e he => hsub e (List.mem_cons_of_mem _ he)) hv
    · simp at hv

/-! ## 5. Complete 4-ary Child Acceptance (`ChildOk4` -> `Lvm.T.accWith = true`) -/

/-- What `Pure4`'s child verification establishes for a 4-ary child proof (`Leaf4` or `Pure4`). -/
structure ChildOk4 (F : ByteArray → List NV4 → Bool) (P : List PE6)
    (isPure : Bool) (vk c : Digest) (tr : Trace) (σ : Sig) : Prop where
  hdr      : ChildHdr4 isPure vk c tr
  size_lt  : (reassemble4 P tr).size < 2 ^ 64
  tr_len   : tr.length ≤ Lvm.T.qVlvm
  tr_caps  : ∀ e ∈ tr, e.1.size ≤ queryCap
  replay   : (VInner4Fast F vk c (reassemble4 P tr)).runSeq tr = some true
  sig      : SigOk vk (traceDigest tr) σ = true

/-- **Child proof acceptance theorem (`accWith_VInner4Fast_of_childOk4`)**:
any 4-ary child satisfying `ChildOk4` is accepted by `Lvm.T.accWith` for `VInner4Fast F vk`! -/
theorem accWith_VInner4Fast_of_childOk4 {F : ByteArray → List NV4 → Bool} {P : List PE6}
    {isPure : Bool} {vk c : Digest} {tr : Trace} {σ : Sig}
    (h : ChildOk4 F P isPure vk c tr σ) :
    Lvm.T.accWith vk ⟨reassemble4 P tr, tr, σ⟩ (fun _ => VInner4Fast F vk c (reassemble4 P tr)) = true := by
  unfold Lvm.T.accWith
  simp only [Bool.and_eq_true, decide_eq_true_eq, SigOkF_eq, traceDigestF_eq]
  exact ⟨⟨⟨⟨h.size_lt, h.tr_len⟩, h.tr_caps⟩, h.sig⟩, h.replay⟩

/-- Under `¬ FullBad4 L`, a `ChildOk4` child whose trace `tr` embeds in `L` also replays on `L`. -/
theorem childOk4_runLog_L {F : ByteArray → List NV4 → Bool} {P : List PE6}
    {isPure : Bool} {vk c : Digest} {tr L : Trace} {σ : Sig}
    (h : ChildOk4 F P isPure vk c tr σ) (hsub : ∀ e ∈ tr, e ∈ L) (hb : ¬ FullBad4 L) :
    (VInner4Fast F vk c (reassemble4 P tr)).runLog L = some true :=
  runLog_of_runSeq_notFullBad4 hb _ hsub h.replay

end Lvm6.Inner4Ary.Link4
