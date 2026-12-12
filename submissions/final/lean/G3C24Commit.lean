import G3C24TailSlots
import Lvm6NodeFinZ

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

namespace Lvm6.Node.Split24

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.T24 Lvm6.Node.Split
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters

set_option hygiene false in
local notation "τW" => decode6 P6T24 ws
set_option hygiene false in
local notation "πW" => reassemble6 P6T24 (decode6 P6T24 ws)

theorem commitLanes24 : Dep.inpD.z0 =
    (List.range P17T24.M).map (fun j => QC.ansAt (partLane24 (P17T24.commitPart.take iOodG)) j) ∧
    Dep.inpD.y0 = [ld2 (partLane24 (P17T24.commitPart.take iY0))] := by
  decide +kernel

theorem commitInputs24 : inpD24.z0 = Dep.inpD.z0 ∧ inpD24.y0 = Dep.inpD.y0 := by
  exact checkedOffsets24.1.2

section Z

variable {ws : List Word} (hw : hashedLen6 P6T24 ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6T24 ws)

include hw hM hpow in
/-- **Claim 0 is `z₀`'s and `y₀`'s cells.** -/
theorem claim0At24 : ∀ c0, afterV (commit6 P17T24) (segC ws) = some (.ret c0) → Fin.Claim0At M c0 := by
  intro c0 hc
  -- the commitment segment by parts
  have t1 : nxt πW P17T24.levs τW [.cap 0] (stAt ws []) = stAt ws [.cap 0] := (stAt_append ws [] [.cap 0]).symm
  have t2 : nxt πW P17T24.levs τW [.B] (stAt ws [.cap 0]) = stAt ws [.cap 0, .B] :=
    (stAt_append ws [.cap 0] [.B]).symm
  have t3 : nxt πW P17T24.levs τW [.G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)] (stAt ws [.cap 0, .B]) =
      stAt ws [.cap 0, .B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)] :=
    (stAt_append ws [.cap 0, .B] [.G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)]).symm
  have eS : segC ws = segV πW P17T24.levs τW [.cap 0] (stAt ws []) ++
      (segV πW P17T24.levs τW [.B] (stAt ws [.cap 0]) ++
        (segV πW P17T24.levs τW [.G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)] (stAt ws [.cap 0, .B]) ++
          segV πW P17T24.levs τW [.E 1] (stAt ws [.cap 0, .B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)]))) := by
    rw [show segC ws = segV πW P17T24.levs τW ([.cap 0] ++ ([.B] ++ ([.G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)] ++
      [.E 1]))) (stAt ws []) by rw [segC, segAt, commitPart_eq]; rfl]
    rw [segV_append, segV_append, segV_append, t1, t2, t3]
  have v3 : segV πW P17T24.levs τW [.G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)] (stAt ws [.cap 0, .B]) =
      [V.NV.val πW (.rd (stAt ws [.cap 0, .B]).1.off 8), V.NV.val πW (.draw (aOf τW (stAt ws [.cap 0, .B]).2))] ++
        (List.range (P17T24.M - 1)).map (fun j ↦ V.NV.val πW (.draw (aOf τW ((stAt ws [.cap 0, .B]).2 + 1 + j)))) := by
    rw [segV_cons, (item_G πW P17T24.levs τW _ (stAt ws [.cap 0, .B])).1, (item_D πW P17T24.levs τW _ _).1, (item_G πW P17T24.levs τW _ (stAt ws [.cap 0, .B])).2.2]
  have v4 : segV πW P17T24.levs τW [.E 1] (stAt ws [.cap 0, .B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)]) = [V.NV.val πW (.rd (stAt ws [.cap 0, .B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)]).1.off 16)] := by
    rw [(item_E πW P17T24.levs τW 1 (stAt ws [.cap 0, .B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)])).1]
    rfl
  obtain ⟨n', hn'⟩ : ∃ e : E, V.NV.val πW (.rd (stAt ws [.cap 0, .B]).1.off 8) = .e e := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ e : E, V.NV.val πW (.rd (stAt ws [.cap 0, .B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)]).1.off 16) = .e e := ⟨_, rfl⟩
  -- the ground draw's grind (as `hc6`)
  have hp : LeanVM.Protocol.Verifier.powOK (P17T24.lvl 0).gOod (Lvm.FS.chalOf (aOf τW (stAt ws [.cap 0, .B]).2)) := by
    have h0 := inv0 hw
    have es : sched6T24 P17T24 = P17T24.commitPart ++ (treePartT24 P17T24 ++ (P17T24.spongePart ++
        ((P17T24.subT.typed ++ P17T24.subT.bus) ++ (P17T24.ringPart ++ P17T24.openPart)))) := by
      simp only [sched6T24, List.append_assoc]
    rw [es, its24, List.flatMap_append, commitPart_eq] at h0
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil] at h0
    obtain ⟨i1, -, -, -⟩ := sim_cap (lvOf P17T24) P17T24.levs 0 cap0 h0
    obtain ⟨⟨h2, -, -, -, hdrop, -, -⟩, -⟩ := sim_B (lvOf P17T24) P17T24.levs streamOk24 hw hM i1
    rw [walk_G_append] at hdrop
    change P6T24.drop _ = _ at hdrop
    obtain ⟨hn, hg⟩ := getD_of_drop hdrop
    have hpo := powOK6_of_lanes streamOk24 hw hpow _ hn _ _ (by rw [hg])
    rw [show stAt ws [.cap 0, .B] = nxt πW P17T24.levs τW [.B] (nxt πW P17T24.levs τW [.cap 0] (st0 ws)) from
      nxt_cons πW P17T24.levs τW (.cap 0) [.B] (st0 ws), h2]
    have := pw_of_powOK (by decide) hpo
    simp only [V.pw, decide_eq_true_eq, Lvm.VEq.answerBits_eq] at this
    exact this
  -- the claim
  have hret := commit_ret P17T24 (Lvm.FS.chalOf (aOf τW (stAt ws [.cap 0]).2)) n' (Lvm.FS.chalOf (aOf τW (stAt ws [.cap 0, .B]).2)) y'
    (fun j ↦ Lvm.FS.chalOf (aOf τW ((stAt ws [.cap 0, .B]).2 + 1 + j))) hp
  have eL : segC ws = [.cap (P17T24.levs.getD 0 default).ht (P17T24.levs.getD 0 default).wd] ++
      ([.c (Lvm.FS.chalOf (aOf τW (stAt ws [.cap 0]).2))] ++ ([.e n', .c (Lvm.FS.chalOf (aOf τW (stAt ws [.cap 0, .B]).2))] ++
        (((List.range (P17T24.M - 1)).map fun j ↦ Lvm.FS.chalOf (aOf τW ((stAt ws [.cap 0, .B]).2 + 1 + j))).map V.Val.c ++ [.e y']))) := by
    rw [eS, (item_cap πW P17T24.levs τW 0 _).1, (item_B πW P17T24.levs τW _).1, v3, v4, hn', hy', List.map_map]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    rfl
  rw [eL, hret] at hc
  obtain rfl : _ = c0 := VerifierProgram.ret.inj (Option.some.inj hc)
  -- the simulation's events
  have h0' : Inv P6T24 ws (lvOf P17T24) w06 (st0 ws) (itOfs (lvOf P17T24) (.cap 0) ++ (its24 [.B] ++
      (its24 [.G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)] ++ (its24 [.E 1] ++ its24 (treePartT24 P17T24 ++ (P17T24.spongePart ++
        ((P17T24.subT.typed ++ P17T24.subT.bus) ++ (P17T24.ringPart ++ P17T24.openPart)))))))) := by
    have h0 := inv0 hw
    have es : sched6T24 P17T24 = [.cap 0] ++ ([.B] ++ ([.G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)] ++ ([.E 1] ++
        (treePartT24 P17T24 ++ (P17T24.spongePart ++ ((P17T24.subT.typed ++ P17T24.subT.bus) ++
          (P17T24.ringPart ++ P17T24.openPart))))))) := by
      rw [show sched6T24 P17T24 = P17T24.commitPart ++ (treePartT24 P17T24 ++ (P17T24.spongePart ++
        ((P17T24.subT.typed ++ P17T24.subT.bus) ++ (P17T24.ringPart ++ P17T24.openPart)))) by
          simp only [sched6T24, List.append_assoc], commitPart_eq]
      rfl
    rw [es] at h0
    simpa only [its24, List.flatMap_append, List.flatMap_singleton] using h0
  obtain ⟨i1, -, hi1, hp1⟩ := sim_cap (lvOf P17T24) P17T24.levs 0 cap0 h0'
  have a1 : AtPre [.cap 0] (walk (lvOf P17T24) w06 ([V.Item.cap 0].flatMap (itOfs (lvOf P17T24)))).2 := by
    refine ⟨?_, ?_⟩
    · rw [hi1, queriesOf_cons P17T24.levs (.cap 0)]
      rfl
    · rw [hp1, lv0]
      show (0 + 32 * 2 ^ (P17T24.levs.getD 0 default).lv) / 8 = 0 + 4 * 2 ^ (P17T24.levs.getD 0 default).lv
      omega
  obtain ⟨w2, i2, a2, -, -, -⟩ := sim_part hw hM hpow (pre := [.cap 0]) (part := [.B])
    (by intro it h; simp only [List.mem_singleton] at h; subst h; rfl) i1 a1
  obtain ⟨w3, i3, a3, eGD, -, -⟩ := sim_part hw hM hpow (pre := [.cap 0] ++ [.B])
    (part := [.G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)])
    (by intro it h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl) i2 a2
  clear i1 a1 i2 a2 h0' hi1 hp1
  have i3' : Inv P6T24 ws (lvOf P17T24) w3 (stAt ws [.cap 0, .B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)])
      (its24 [.E 1] ++ its24 (treePartT24 P17T24 ++ (P17T24.spongePart ++
        ((P17T24.subT.typed ++ P17T24.subT.bus) ++ (P17T24.ringPart ++ P17T24.openPart))))) := i3
  have a3' : AtPre [.cap 0, .B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)] w3 := a3
  clear i3 a3
  have hE := sim_part hw hM hpow (part := [.E 1]) (fun it h ↦ by rw [List.mem_singleton.mp h]; rfl) i3' a3'
  obtain ⟨_, _, _, eE, _, _⟩ := hE
  have hl2 : P17T24.commitPart.take iOodG = [.cap 0, .B] := by rw [commitPart_eq]; rfl
  have hl4 : P17T24.commitPart.take iY0 = [.cap 0, .B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)] := by
    rw [commitPart_eq]; rfl
  have eGD' := eGD
  have eE' := eE
  simp only [segAt, List.singleton_append, List.cons_append, List.nil_append] at eGD' eE'
  rw [v3, hn'] at eGD'
  rw [v4, hy'] at eE'
  simp only [layItems, List.append_nil, List.map_append, List.map_cons, List.map_nil, List.map_map,
    List.cons_append, List.nil_append, List.forall₂_cons, EvMatch, List.range_one, Nat.mul_zero,
    Nat.add_zero] at eGD' eE'
  obtain ⟨-, hx0, hD⟩ := eGD'
  have hD' := forall₂_map_map_of hD
  obtain ⟨hy0, -⟩ := eE'
  refine ⟨fun X ↦ ?_, ?_⟩
  · show eqPt (Dep.inpD.z0.map (ev2 M)) X = eqPt _ X
    refine congrArg (fun z ↦ eqPt z X) ?_
    rw [commitLanes24.1, hl2, show List.range P17T24.M = List.range ((P17T24.M - 1) + 1) from rfl,
      List.range_succ_eq_map, List.map_cons,
      List.map_cons, List.map_map, List.map_map, List.map_map]
    refine congrArg₂ List.cons ?_ (List.map_congr_left fun j hj ↦ ?_)
    · obtain ⟨l0, l1, -⟩ := hx0
      show ev2 M (ld2 (partLane24 [.cap 0, .B] + 1)) = _
      rw [ev2_ld2, e2OfE, l0, l1]
    · obtain ⟨l0, l1, -⟩ := hD' j hj
      simp only [Function.comp_apply, QC.ansAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ev2_ld2, e2OfE, l0, l1, Nat.succ_sub_one]
  · have hy0' : e2OfE y' = ev2 M (ld2 (partLane24 [.cap 0, .B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1)])) := hy0
    show [e2OfE y'] = Dep.inpD.y0.map (ev2 M)
    rw [commitLanes24.2, hl4, List.map_cons, List.map_nil, hy0']

end Z


#print axioms claim0At24
#print axioms commitInputs24

end Lvm6.Node.Split24
