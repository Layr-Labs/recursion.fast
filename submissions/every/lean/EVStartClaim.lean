import EVHead

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000

namespace Lvm6.Node2.EV.CCHar

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.Node2.EV Lvm6.Node2.EV.OpenSlots Lvm6.Node2.EV.Row
open Lvm6.K.RideP.EV Lvm6.AsmFrob6 Lvm6.QC.Frob6 Lvm6.QC.L1PQ2 Lvm6.QC.PQ2
open Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ2Bridge
open Lvm6.PQ2Params17
open Multiproof.SmallCaps


open Lvm6.Node.Split Lvm6.QK.W
theorem claim0At_ev {ws : List Word} {M : Mem}
    (hw : hashedLen6 P6 ≤ 8 * ws.length)
    (view : ∀ j < ws.length, (logicalMem M).k j = QLink.laneK ws j)
    (hpow : PowLanes6 P6 ws) (c0 : StackClaim6)
    (hc : afterV (commit6 P17) (readEV (reassemble6 P6 (decode6 P6 ws)) (decode6 P6 ws) [] P17.commitPart) =
      some (.ret c0)) : Claim0AtEV M c0 := by
  set τW := decode6 P6 ws
  set πW := reassemble6 P6 τW
  have hst0 : atEV πW τW [] = initStateEV ws := rfl
  have hp := initialGrindEV hw view hpow
  -- Unpack commitPart = [.cap 0, .B, .G 16, .D 21, .E 1]
  have eS : readEV πW τW [] P17.commitPart =
      Lvm6.Node.Split.segV πW levsPQ2 τW [.cap 0] (initStateEV ws) ++
      (Lvm6.Node.Split.segV πW levsPQ2 τW [.B] (nxt πW levsPQ2 τW [.cap 0] (initStateEV ws)) ++
        (Lvm6.Node.Split.segV πW levsPQ2 τW [.G (P17.lvl 0).gOod, .D (P17.M - 1)]
            (nxt πW levsPQ2 τW [.B] (nxt πW levsPQ2 τW [.cap 0] (initStateEV ws))) ++
          Lvm6.Node.Split.segV πW levsPQ2 τW [.E 1]
            (nxt πW levsPQ2 τW [.G (P17.lvl 0).gOod, .D (P17.M - 1)]
              (nxt πW levsPQ2 τW [.B] (nxt πW levsPQ2 τW [.cap 0] (initStateEV ws)))))) := by
    rw [readEV, hst0, initialItemsEV,
      show [V.Item.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1] =
        [.cap 0] ++ ([.B] ++ ([.G (P17.lvl 0).gOod, .D (P17.M - 1)] ++ [.E 1])) from rfl,
      Lvm6.Node.Split.segV_append, Lvm6.Node.Split.segV_append, Lvm6.Node.Split.segV_append]
  set s1 := nxt πW levsPQ2 τW [.cap 0] (initStateEV ws)
  set s2 := nxt πW levsPQ2 τW [.B] s1
  set s3 := nxt πW levsPQ2 τW [.G (P17.lvl 0).gOod, .D (P17.M - 1)] s2
  have v3 : Lvm6.Node.Split.segV πW levsPQ2 τW [.G (P17.lvl 0).gOod, .D (P17.M - 1)] s2 =
      [V.NV.val πW (.rd s2.1.off 8), V.NV.val πW (.draw (aOf τW s2.2))] ++
        (List.range (P17.M - 1)).map (fun j ↦ V.NV.val πW (.draw (aOf τW (s2.2 + 1 + j)))) := by
    rw [segV_cons, (item_G πW levsPQ2 τW _ s2).1, (item_D πW levsPQ2 τW _ _).1, (item_G πW levsPQ2 τW _ s2).2.2]
  have v4 : segV πW levsPQ2 τW [.E 1] s3 = [V.NV.val πW (.rd s3.1.off 16)] := by
    rw [(item_E πW levsPQ2 τW 1 s3).1]
    rfl
  obtain ⟨n', hn'⟩ : ∃ e : E, V.NV.val πW (.rd s2.1.off 8) = .e e := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ e : E, V.NV.val πW (.rd s3.1.off 16) = .e e := ⟨_, rfl⟩
  have hret := commit_ret_ev P17 (Lvm.FS.chalOf (aOf τW s1.2)) n'
    (Lvm.FS.chalOf (aOf τW s2.2)) y'
    (fun j ↦ Lvm.FS.chalOf (aOf τW (s2.2 + 1 + j))) hp
  have eL : readEV πW τW [] P17.commitPart =
      [.cap (P17.levs.getD 0 default).ht (P17.levs.getD 0 default).wd] ++
      ([.c (Lvm.FS.chalOf (aOf τW s1.2))] ++
        ([.e n', .c (Lvm.FS.chalOf (aOf τW s2.2))] ++
          (((List.range (P17.M - 1)).map fun j ↦ Lvm.FS.chalOf (aOf τW (s2.2 + 1 + j))).map V.Val.c ++
            [.e y']))) := by
    rw [eS, (Lvm6.Node.Split.item_cap πW levsPQ2 τW 0 _).1, (Lvm6.Node.Split.item_B πW levsPQ2 τW _).1,
      v3, v4, hn', hy', List.map_map]
    simp only [List.cons_append, List.nil_append]
    rfl
  rw [eL, hret] at hc
  obtain rfl : _ = c0 := VerifierProgram.ret.inj (Option.some.inj hc)
  -- Simulate the first 5 items on `logicalMem M` using `inv0`
  have h0 := inv0 hw
  rw [scheduleEV.1, toItEV, List.flatMap_append, initialItemsEV] at h0
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil] at h0
  obtain ⟨i1, -, hi1, hp1⟩ := Lvm6.Node.Split.sim_cap lvPQ2 levsPQ2 0 cap0 h0
  rw [List.flatMap_singleton] at i1 hi1 hp1
  have i1' : Lvm6.Node.Split.Inv P6 ws lvPQ2 (walk lvPQ2 w06 (itOfs lvPQ2 (.cap 0))).2 s1
      (([V.Item.B]).flatMap (itOfs lvPQ2) ++
        (([V.Item.G (P17.lvl 0).gOod, .D (P17.M - 1)]).flatMap (itOfs lvPQ2) ++
          (([V.Item.E 1]).flatMap (itOfs lvPQ2) ++ (rideItemsEV ++ (batchItemsEV ++ openingEV)).flatMap (itOfs lvPQ2)))) := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil] using i1
  obtain ⟨i2, -, -, -, lB, qB, dB⟩ := Lvm6.Node.Split.simPart lvPQ2 levsPQ2 streamOkP17 hw view hpow
    [V.Item.B] (by intro x hx; rw [List.mem_singleton.mp hx]; rfl) i1'
  obtain ⟨i3, eGD, -, -, lGD, qGD, dGD⟩ := Lvm6.Node.Split.simPart lvPQ2 levsPQ2 streamOkP17 hw view hpow
    [V.Item.G (P17.lvl 0).gOod, .D (P17.M - 1)]
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> rfl) i2
  obtain ⟨-, eE, -, -, -, -, -⟩ := Lvm6.Node.Split.simPart lvPQ2 levsPQ2 streamOkP17 hw view hpow
    [V.Item.E 1] (by intro x hx; rw [List.mem_singleton.mp hx]; rfl) i3
  have ha2 : Lvm6.Node.Split.laneW P6 (walk lvPQ2 (walk lvPQ2 w06 (itOfs lvPQ2 (.cap 0))).2
      ([V.Item.B].flatMap (itOfs lvPQ2))).2 = 123 + 4 * 2 ^ 3 + 9 := by
    decide +kernel
  have ha3 : Lvm6.Node.Split.laneW P6 (walk lvPQ2
      (walk lvPQ2 (walk lvPQ2 w06 (itOfs lvPQ2 (.cap 0))).2 ([V.Item.B].flatMap (itOfs lvPQ2))).2
      ([V.Item.G (P17.lvl 0).gOod, .D (P17.M - 1)].flatMap (itOfs lvPQ2))).2 =
      123 + 4 * 2 ^ 3 + 9 + 10 + 9 * (P17.M - 1) := by
    decide +kernel
  rw [ha2, v3, hn'] at eGD
  rw [ha3, v4, hy'] at eE
  simp only [layItems, List.append_nil, List.map_cons, List.map_nil, List.map_map,
    List.cons_append, List.nil_append, List.forall₂_cons, EvMatch, List.range_one, Nat.mul_zero,
    Nat.add_zero] at eGD eE
  obtain ⟨-, hx0, hD⟩ := eGD
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] at hD
  obtain ⟨hy0, -⟩ := eE
  refine ⟨fun X => ?_, ?_⟩
  · show eqPt (Dep.inpD.z0.map (ev2 M)) X = eqPt _ X
    rw [← eval2Map_original M Dep.inpD.z0 inpD_z0_y0_ev.2.2.1]
    refine congrArg (fun z => eqPt z X) ?_
    rw [inpD_z0_y0_ev.1, show List.range P17.M = List.range ((P17.M - 1) + 1) from rfl,
      List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map, List.map_map]
    refine congrArg₂ List.cons ?_ (List.map_congr_left fun j hj => ?_)
    · obtain ⟨l0, l1, -⟩ := hx0
      show ev2 (logicalMem M) (ld2 (123 + 4 * 2 ^ 3 + 9 + 1)) = _
      rw [ev2_ld2, e2OfE, l0, l1]
    · obtain ⟨l0, l1, -⟩ := hD j hj
      simp only [Function.comp_apply, QC.ansAt, Nat.succ_ne_zero, ↓reduceIte]
      rw [ev2_ld2, e2OfE, l0, l1, Nat.succ_sub_one]
  · have hy0' : e2OfE y' = ev2 (logicalMem M) (ld2 (123 + 4 * 2 ^ 3 + 9 + 10 + 9 * (P17.M - 1))) := hy0
    show [e2OfE y'] = Dep.inpD.y0.map (ev2 M)
    rw [← eval2Map_original M Dep.inpD.y0 inpD_z0_y0_ev.2.2.2, inpD_z0_y0_ev.2.1]
    simp only [List.map_cons, List.map_nil]
    exact congrArg (fun e => [e]) hy0'


end Lvm6.Node2.EV.CCHar
