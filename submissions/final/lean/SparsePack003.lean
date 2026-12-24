import SparsePack001
import Lvm6Inner4Node

section ScopeTerminalLinks
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters
open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm6.Q
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Link4
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def links (P : List PE6) (os : List Open4Q) (lay : Layout6) : BM Unit := do
  let _ ← directTable P lay
  let _ ← seqAll ((List.range os.length).map fun k =>
    openingLoops4 (eLane6 P) lay (bitBase4 os lay k) (os.getD k default))
  seedChk P lay

theorem links_eq : Cost.directLinks = links Emit.plan Emit.openings Cost.layout := rfl

/-- Specialization of Link4.linkProgram4_sound to fixed-address checks.
    The openings still use every original position bit and cap chunk. -/
theorem links_sound {c : Ctx} {M : Mem} {P : List PE6} {os : List Open4Q}
    {lay : Layout6} {ws : List Word}
    (hQ : QOk4 P os lay) (hin : QIn4 P os lay ws M)
    (hws : 2 ^ lay.m ≤ ws.length) (hL8 : hashedLen6 P % 8 = 0)
    (hOB : ∀ o ∈ os, eLane6 P o.i0 + posStride4 o * o.t ≤ 2 ^ lay.m ∧
      eLane6 P o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay.m)
    {pt : Ptr}
    (h : SegsHold c M pt (links P os lay pt).2)
    (hA : SegsAssert M pt (links P os lay pt).2) :
    LaneLink4 P os ws ∧ PadOkB (wordsBytes ws) (hashedLen6 P) := by
  unfold links at h hA
  simp only [hold_bind, assert_bind] at h hA
  have hS : ∀ x < 2 ^ lay.m, M.k (lay.sb + x) = laneK ws x := hin.stream
  have LV : ∀ a v, a < 2 ^ lay.m → v < 2 ^ 64 → M.k (lay.sb + a) = kOf v → lw ws a = v :=
    fun a v ha hv hm => lw_of_kOf hv (by rw [← hS a ha, hm])
  have LE : ∀ a b, a < 2 ^ lay.m → b < 2 ^ lay.m → M.k (lay.sb + a) = M.k (lay.sb + b) → lw ws a = lw ws b :=
    fun a b ha hb hm => lw_of_laneK (by rw [← hS a ha, ← hS b hb, hm])
  have QE : ∀ e ∈ qltEntries6 P lay, M.k e.1 = kOf e.2.2 ∧ ∀ l < 4, M.k (e.1 + 1 + l) = M.k (e.2.1 + l) := by
    exact fun _ he => directTable_spec ⟨h.1,hA.1⟩ hin.flag he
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

end Packed674.Unified.Terminal
end ScopeTerminalLinks

section ScopeTerminalTrace
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters
open Lvm Lvm.Q2 Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm.Typed Lvm.Bits Lvm.BitsTab
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem schedule_checks :
    nonFsCovered4B plan openings = true ∧ openSliceLens4B plan openings = true ∧
    (qltEntries6F plan ⟨0,0,0,0,16,6,11,0⟩).length ≤ 2^11 ∧
    openings.all (fun o => decide (1 ≤ o.i0 ∧ 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧
      o.row % 8 = 0 ∧ o.row < 2 ^ 64 ∧ o.per * o.h ≤ 128 ∧ 0 < o.per ∧
      o.i0 + o.t * (1 + o.path4) ≤ plan.length ∧
      eLane6 plan o.i0 + posStride4 o * o.t ≤ 2^16 ∧
      eLane6 plan o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2^16)) = true ∧
    (List.range openings.length).all (fun k =>
      decide ((openings.getD k default).pd0 + nDraws4 openings k ≤ plan.length)) = true ∧
    plan.all (fun e => match e.k with | .fs _ g => decide (g ≤ 64) | _ => true) = true := by
  decide +kernel

theorem open_bounds {o : Open4Q} (ho : o ∈ openings) :
    1 ≤ o.i0 ∧ 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧
    o.row % 8 = 0 ∧ o.row < 2 ^ 64 ∧ o.per * o.h ≤ 128 ∧ 0 < o.per ∧
    o.i0 + o.t * (1 + o.path4) ≤ plan.length ∧
    eLane6 plan o.i0 + posStride4 o * o.t ≤ 2^16 ∧
    eLane6 plan o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2^16 :=
  of_decide_eq_true (List.all_eq_true.mp schedule_checks.2.2.2.1 o ho)

theorem layout_ok : QOk4 plan openings Cost.layout := by
  refine qOk4_of_plan4OkB Emit.geometry.2.2.1 rfl schedule_checks.2.2.1
    (by rw [Emit.geometry.2.1]; decide) (by rw [Emit.geometry.2.1]; decide) ?_
  intro o ho
  obtain ⟨_,p,h,a,r,_⟩ := open_bounds ho
  exact ⟨p,h,a,r⟩

theorem positions_fit : ∀ k < openings.length, ∀ j < nDraws4 openings k,
    ansLane6 plan ((openings.getD k default).pd0 + j) + 2 ≤ 2 ^ 16 := by
  obtain ⟨hp,h0,ht,hs⟩ := plan4OkB_facts Emit.geometry.2.2.1
  have h0' : (plan.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ i, 1 ≤ i → i < plan.length → (plan.getD i default).len % 8 = 0 :=
    fun i lo hi => (ht i lo hi).1
  intro k hk j hj
  have hi : (openings.getD k default).pd0 + j < plan.length := by
    have h := List.all_eq_true.mp schedule_checks.2.2.2.2.1 k (List.mem_range.mpr hk)
    simp only [decide_eq_true_eq] at h
    omega
  have hsz : hashedLen6 plan ≤ 8 * (List.replicate (2 ^ 16) (0 : Word)).length := by
    rw [List.length_replicate]; exact hs
  have h := ansLane6_bound4 h0' hp hmod hsz hi
  rw [List.length_replicate] at h
  omega

structure TraceFacts (ws : List Word) : Prop where
  chain : LaneLink4 plan openings ws
  pad : PadOkB (wordsBytes ws) 279000
  proofOfWork : PowLanes6 plan ws
  encoded : (wordsBytes ws).take 279000 = tagTrace :: RecursionFast.traceBytes (decode6 plan ws)

def sigOut := (beforeOpening ⟨nK,0⟩).1.2.2

structure Aux (ly : Lay) : Prop where
  pow : ∀ a ∈ powAnsOf plan, ∃ bw, powBlk a.2 bw a.1 ∈ ly.aux
  cst : ly.cst = [(zC, [0]), (qtC, qltData6 plan Cost.layout)]
  bits : ∀ S ∈ specs sigOut, ∀ x < S.n,
    ∃ w, boolBlk6 S w x ∈ ly.aux ∧ outBlk6 S w x ∈ ly.aux

theorem trace_facts {ly : Lay} {z : Nat → FK} {c : Ctx} {p : Ptr}
    (aux : Aux ly) (flag : (memOf ly z).k (pbC+1) = 1)
    (rows : ∀ b ∈ ly.aux, ∀ r ∈ b.rows, ARowHolds ly z 0 r)
    (ok : Ok c (memOf ly z) Cost.directLinks p) :
    TraceFacts (wsOf (memOf ly z)) := by
  have pos := posBits_of_outs4 (P := plan) (os := openings) (lay := Cost.layout)
    (fun _ hs => List.mem_append_right _ hs) (bitsOuts4 aux.bits rows)
  have per : ∀ o ∈ openings, o.per * o.h ≤ 128 ∧ 0 < o.per := by
    intro o ho
    obtain ⟨_,_,_,_,_,a,b,_⟩ := open_bounds ho
    exact ⟨a,b⟩
  have inputs := qIn4_of_bits4 rfl rfl rfl rfl flag aux.cst per positions_fit pos
  rw [links_eq] at ok
  obtain ⟨chain,pad⟩ := links_sound layout_ok inputs (by rw [wsOf_length]; exact le_rfl)
    (by rw [Emit.geometry.2.1]) (fun _ ho => (open_bounds ho).2.2.2.2.2.2.2.2) ok.1 ok.2
  have enc := stream_of_laneLink4 Emit.geometry.2.2.1 schedule_checks.1 schedule_checks.2.1
    (fun _ ho => ⟨(open_bounds ho).1,(open_bounds ho).2.2.2.2.2.2.2.1⟩) chain
  rw [Emit.geometry.2.1] at pad enc
  exact ⟨chain,pad,powLanes4_of_rows Emit.geometry.2.2.1 schedule_checks.2.2.2.2.2 aux.pow rows chain.size,enc⟩

end Packed674.Unified.Terminal
end ScopeTerminalTrace

section ScopeTerminalGuard
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm.Q2
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.BitsS Lvm6.Node.Asm
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def powers := powAnsOf plan

def powerCheck (lay : Lay) : Bool :=
  decide (powers.length ≤ lay.aux.length) &&
    (powers.zip lay.aux).all fun p ↦ isPowBlkB p.1.2 p.1.1 p.2

theorem powerCheck_sound {lay : Lay} (h : powerCheck lay = true) :
    ∀ a ∈ powers, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux := by
  intro a ha
  simp only [powerCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, hb, hp⟩ := zip_all_exists h.1 h.2 a ha
  simp only [isPowBlkB, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨blkBw b, ablk_eq hp.1 hp.2 ▸ hb⟩

def constantsCheck (lay : Lay) : Bool :=
  decide (lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6F plan Cost.layout)])

theorem constantsCheck_sound {lay : Lay} (h : constantsCheck lay = true) :
    lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 plan Cost.layout)] := by
  have h1 := of_decide_eq_true h
  rwa [Lvm6.Q.qltData6F_eq] at h1

def bitsCheck (lay : Lay) : Bool :=
  let aux := lay.aux.toArray
  let rows := bitsRowsOf (specs sigOut)
  decide (powers.length + 2 * rows.length ≤ lay.aux.length) &&
    (rows.zipIdx).all fun ri ↦
      let k := powers.length + 2 * ri.2
      let b1 := aux.getD k default
      let b2 := aux.getD (k + 1) default
      let w := blkBw b1
      decide (b1.l = (boolBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b1.rows.map ARow.ops = (boolBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops) &&
        decide (b2.l = (outBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b2.rows.map ARow.ops = (outBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops)

theorem bitsCheck_sound {lay : Lay} (h : bitsCheck lay = true) :
    ∀ S ∈ specs sigOut, ∀ x < S.n,
      ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux := by
  intro S hS x hx
  simp only [bitsCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hmem : (S, x) ∈ bitsRowsOf (specs sigOut) :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  have hzi : ((S, x), i) ∈ (bitsRowsOf (specs sigOut)).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi, heq])
  have hc := hall ((S, x), i) hzi
  simp only [Lvm.M3.toArray_getD] at hc
  obtain ⟨⟨⟨h1l, h1r⟩, h2l⟩, h2r⟩ := hc
  have hk1 : powers.length + 2 * i < lay.aux.length := by omega
  have hk2 : powers.length + 2 * i + 1 < lay.aux.length := by omega
  refine ⟨blkBw (lay.aux.getD (powers.length + 2 * i) default), ?_, ?_⟩
  · rw [← ablk_eq h1l h1r, List.getD_eq_getElem _ _ hk1]
    exact List.getElem_mem hk1
  · rw [← ablk_eq h2l h2r, List.getD_eq_getElem _ _ hk2]
    exact List.getElem_mem hk2


def typedInstance (ly : Lay) : Lvm6.Ty.TInst6 := { tiOf ly with Q := program }

/-- Check the circuit, its static constants, and every auxiliary bit and
    proof-of-work block. This check is independent of the witness. -/
def guard (ly : Lay) : Bool :=
  Gsp.okBX ly program && Gsp.wfBH program && Gsp.twinsOkBH program &&
    Gsp.noE3BH program ly && readdChk6F (typedInstance ly) &&
    powerCheck ly && constantsCheck ly && bitsCheck ly

structure Satisfied (ly : Lay) (z : Nat → FK) : Prop where
  aux : Aux ly
  main : Ok (ctxOf program) (memOf ly z) circuit ⟨nK,0⟩
  rows : ∀ b ∈ ly.aux, ∀ r ∈ b.rows, ARowHolds ly z 0 r

attribute [local irreducible] program circuit specs sigOut Emit.plan

theorem guard_sound {ly : Lay} {z : Nat → FK} (h : guard ly = true)
    (one : z ly.one = 1) (good : Lvm6.Ty.WiringRelE program ly z) : Satisfied ly z := by
  simp only [guard,Gsp.okBX_eq,Gsp.wfBH_eq,Gsp.twinsOkBH_eq,Gsp.noE3BH_eq,
    readdChk6F_eq,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨lay,_⟩,wf⟩,twins⟩,scalar⟩,rd⟩,pow⟩,fixed⟩,bits⟩ := h
  have he := noE3B_sound scalar
  refine ⟨⟨powerCheck_sound pow, constantsCheck_sound fixed, bitsCheck_sound bits⟩,?_,?_⟩
  · exact segs_of_wiringRelE circuit nK 0 (typedInstance ly) z (by unfold typedInstance program; rfl)
      lay (wfB_sound wf) (twinsOkB_sound twins) he rd one good
  · exact fun _ hb _ hr => blkRows_of_wiringRelE (typedInstance ly) z lay he one good hb _ hr

end Packed674.Unified.Terminal
end ScopeTerminalGuard
