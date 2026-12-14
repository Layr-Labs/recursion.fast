-- H19. Based on #140 G3C24Commit, G3C24HeaderInputs, G3R24RingHar and #229 Lvm6NodeTailO.
import R16Slots
import R16Links
import R16Whole
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

namespace Lvm6.Node.Split24

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.R14 Lvm6.Node.Split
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
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace Lvm6.Node.R14

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split24
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.V.T24 (treeColsOut24 treeCols24 shV24)
open Lvm6.V.T24N

def nodeHdr24 (π : ByteArray) : Hdr := hdrView P17T24 ((Lvm.Replay.bl π).take (V.hdrLen shV24))

def LanesOf24 (I : Dep.Inp) : Prop := I.aRing = inpD24.aRing ∧ ∀ j, I.aL j = inpD24.aL j

theorem lanesOf_real24 (o : NodeOut24) (lay : Lvm.Typed.Lay) (z one : C2) (tv : List C2)
    (mo : List (List (C2 × LeanVM.Protocol.Verifier.Placement × List C2)) × List C2) :
    LanesOf24 (inpReal24 o lay z one tv mo) :=
  ⟨rfl, fun _ => rfl⟩

theorem ringLane24 : inpD24.aRing = Split24.aRing := by
  exact Split24.checkedOffsets24.1.1

end Lvm6.Node.R14
set_option autoImplicit false
set_option maxRecDepth 7000

namespace Lvm6.Node.R14

open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm6.Q Lvm6.Node.Hdr
open Lvm6.V.T24 (shV24)

theorem phiVars24 : P17T24.phiVars = 43 := rfl

theorem tyIn_hdr24 (Ti : Ty.TInst6) {M : Mem} {ws : List Word} {c : Digest}
    (hL : LinkOk6 P6T24 c (decode6 P6T24 ws)) (hm : (Lvm6.Q.hdrOf6 (decode6 P6T24 ws)).take 8 = Lvm6.Q.magic6)
    (hs : ∀ j < 2 ^ Dep.lay6.m, M.k (Dep.lay6.sb + j) = QLink.laneK ws j) (hz : M.k Dep.zC = 0) :
    TyIn M Ti (nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws))) := by
  set H := Lvm6.Q.hdrOf6 (decode6 P6T24 ws) with hH
  have hlen : H.length = 824 := hdrOf6_length24 hL
  have hx : nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws)) = hdrView P17T24 H := by
    obtain ⟨rest, hr⟩ := bl_reassemble24 (decode6 P6T24 ws)
    show hdrView P17T24 ((Lvm.Replay.bl (reassemble6 P6T24 (decode6 P6T24 ws))).take (V.hdrLen shV24)) = _
    rw [hr, show V.hdrLen shV24 = H.length by rw [hlen]; rfl, List.take_left]
  have hcell : ∀ l, l < 103 → M.k (Dep.sbC + Dep.hdrW l) = QSig.w64 (le8 H (8 * l)).toUInt64 := by
    intro l hl
    have hk : 32 + 8 * l + 8 ≤ (P6T24.getD 1 default).len := by
      rw [P6T24_get1]
      simp only [seedLen, hdrLen, phiVars24]
      omega
    have hj : Dep.hdrW l < 2 ^ Dep.lay6.m := by
      simp only [Dep.hdrW, Dep.lay6]
      omega
    rw [show Dep.sbC + Dep.hdrW l = Dep.lay6.sb + Dep.hdrW l from rfl, hs _ hj, laneK_w64, hdrW_eq,
      le8_hdr (P := P6T24) (ws := ws) (by rw [P6T24_get0]) P6T24_two hk]
  have hl8 : H.length = hdrLen P17T24 := by rw [hlen, hdrLen24]
  have hm' : H.take 8 = V.magic6 := hm
  rw [hx]
  refine ⟨?_, ?_⟩
  · have e := pwOf_of_cells P17T24 Ti H hl8 hm' (fun l ↦ if l < 103 then M.k (Dep.sbC + Dep.hdrW l) else M.k Dep.zC)
      (fun l hl ↦ by
        rw [hdrLen24] at hl
        simp only [show l < 103 by omega, ite_true]
        exact hcell l (by omega))
      (fun l hl ↦ by
        rw [hdrLen24] at hl
        simp only [show ¬ l < 103 by omega, ite_false, hz])
    rw [← e]
    funext y
    have hb : QD.pubBase (Dep.tiOf Ti.lay) = QD.pubBase Ti := rfl
    simp only [Dep.pubCOf, hb]
    by_cases h : y - QD.pubBase Ti < 103 <;> simp only [h, ite_true, ite_false] <;> rfl
  · have hv : (hdrView P17T24 H).accIn.1.length = Ty.phiVarsE := by
      simp only [hdrView, List.length_map, List.length_range, phiVars24]
      decide
    rw [accFix_eq _ hv, ← accIn_of_cells P17T24 H M (Dep.sbC + Dep.hdrW 0) (fun l h1 h2 ↦ by
      rw [← hdrW_add]
      exact hcell l (by simp only [hdrAccW, phiVars24] at h2; omega))]
    simp only [Dep.ainC, Dep.yInC, List.map_map, Function.comp_def, phiVars24]
    refine Prod.ext ?_ ?_
    · show List.map _ _ = List.map _ _
      apply List.map_congr_left
      intro i _
      rw [hdrW_add]
      rfl
    · show QK.ev2 M (Q2.ld2 (Dep.sbC + Dep.hdrW (15 + 86))) = _
      rw [hdrW_add]
      rfl

theorem rootLanes_hdr24 {M : Mem} {ws : List Word} {c : Digest} (hL : LinkOk6 P6T24 c (decode6 P6T24 ws))
    (hs : ∀ j < 2 ^ Dep.lay6.m, M.k (Dep.lay6.sb + j) = QLink.laneK ws j) :
    Fin.RootLanes M (nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws))).h := by
  set H := Lvm6.Q.hdrOf6 (decode6 P6T24 ws) with hH
  have hlen : H.length = 824 := hdrOf6_length24 hL
  have hx : nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws)) = hdrView P17T24 H := by
    obtain ⟨rest, hr⟩ := bl_reassemble24 (decode6 P6T24 ws)
    show hdrView P17T24 ((Lvm.Replay.bl (reassemble6 P6T24 (decode6 P6T24 ws))).take (V.hdrLen shV24)) = _
    rw [hr, show V.hdrLen shV24 = H.length by rw [hlen]; rfl, List.take_left]
  have hcell : ∀ l, l < 103 → M.k (Dep.sbC + Dep.hdrW l) = QSig.w64 (le8 H (8 * l)).toUInt64 := by
    intro l hl
    have hk : 32 + 8 * l + 8 ≤ (P6T24.getD 1 default).len := by
      rw [P6T24_get1]
      simp only [seedLen, hdrLen, phiVars24]
      omega
    have hj : Dep.hdrW l < 2 ^ Dep.lay6.m := by
      simp only [Dep.hdrW, Dep.lay6]
      omega
    rw [show Dep.sbC + Dep.hdrW l = Dep.lay6.sb + Dep.hdrW l from rfl, hs _ hj, laneK_w64, hdrW_eq,
      le8_hdr (P := P6T24) (ws := ws) (by rw [P6T24_get0]) P6T24_two hk]
  intro m hm
  rw [hx, Dep.hdrLaneC_eq]
  show K.ofLane (dLane (rdD H 24) m) = FK.toBF64 (M.k (Dep.sbC + Dep.hdrW (3 + m)))
  rw [hcell (3 + m) (by omega)]
  show K.ofLane (dLane (rdD H 24) m) = K.ofLane (K.lane (FK.toBF64 (QSig.w64 (le8 H (8 * (3 + m))).toUInt64)))
  rw [lane_toBF64]
  congr 1
  refine word_ext fun k hk ↦ ?_
  rw [byteOf_dLane _ _ hk, byteOf_le8 _ _ hk]
  have h32 : 8 * m + k < 32 := by omega
  simp only [rdD, Lvm.FS.dg, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h32,
    dite_true, Option.getD_some, getD_drop']
  congr 1
  omega


#print axioms tyIn_hdr24
#print axioms rootLanes_hdr24

end Lvm6.Node.R14
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

namespace Lvm6.Node.R14

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK Lvm6.QC
open Lvm6.Ring (ringTarget)
open Lvm6.V.T24N

/-- The ring gadget and the logical batch agree on its result at the T24 placement. -/
def RingPhRep24 (sl : List SliceClaim) (st : List StackClaim6) (M : Mem) (rp : RingPhC) (out : StackClaim6) : Prop :=
  out = claimOfAt 12 sl st
      (((rp.ft.map (ev2 M), rp.gt.map (ev2 M)), (rp.fs.map (ev2 M), rp.gs.map (ev2 M))), ev2 M rp.lam) ∧
    ev2 M rp.val = out.2

theorem map_placeC24 {α β : Type} (f : α → β) (rt rs : α) (st : List α) :
    (placeC24 rt rs st).map f = placeC24 (f rt) (f rs) (st.map f) := by
  simp [placeC24, List.map_append, List.map_take, List.map_drop]

theorem map_placeRing24 {β : Type} (f : StackClaim6 → β) (rt rs : StackClaim6) (st : List StackClaim6) :
    (placeRingOf 12 rt rs st).map f = placeC24 (f rt) (f rs) (st.map f) :=
  map_placeC24 f rt rs st

theorem runsO_ringPhase24 (M : Mem) (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hok : ringOK sh sl) (svT svS vs : List C2) (a : ℕ) (v : C2)
    (hv : sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
      st.map (·.2) = vs.map (ev2 M) → ev2 M v = (claimOfAt 12 sl st
        ((((ring6Cells (a + 9) v).ft.map (ev2 M), (ring6Cells (a + 9) v).gt.map (ev2 M)),
          ((ring6Cells (a + 9) v).fs.map (ev2 M), (ring6Cells (a + 9) v).gs.map (ev2 M))),
          ev2 M (ring6Cells (a + 9) v).lam)).2) :
    RunsO M (layRing6 sh.gRing a) (ringPhase24 sh sl st)
      (fun out ↦ sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
        st.map (·.2) = vs.map (ev2 M) → RingPhRep24 sl st M (ring6Cells (a + 9) v) out) := by
  intro hpw
  have hg : sh.gRing ≤ 64 := hok.2.1
  have e : layRing6 sh.gRing a = [] ++ ([.b (.d a 0)] ++ ([.b (.k (a + 9))] ++
      (([.b (.d (a + 9 + 1) sh.gRing)] ++
        (bl ((List.range 32).map fun i ↦ LEv.d (a + 9 + 10 + 9 * i) 0) ++ [])) ++ ([] ++ [])))) := by
    simp [layRing6, layItems, bl]
  have hpow : kToNat (lk M (a + 9 + 1 + 2)) < 2 ^ (64 - sh.gRing) :=
    hpw (a + 9 + 1) sh.gRing (by rw [e]; simp)
  rw [e] at hpw ⊢
  have hS : RunsO M ([.b (.d (a + 9 + 1) sh.gRing)] ++
      (bl ((List.range 32).map fun i ↦ LEv.d (a + 9 + 10 + 9 * i) 0) ++ []))
      (VerifierProgram.sampleChallenges 33) (fun cs ↦ cs.map e2OfE =
        ev2 M (ld2 (a + 9 + 1)) :: draws M (a + 9 + 10) 32 ∧ powOK sh.gRing (cs.headD 0)) := by
    show RunsO M _ (VerifierProgram.sampleChallenge >>= fun x ↦
      VerifierProgram.sampleChallenges 32 >>= fun xs ↦ pure (x :: xs)) _
    refine runsO_bind (runsO_sample M (a + 9 + 1) sh.gRing) fun x hx ↦
      runsO_bind (runsO_samples M 32 (a + 9 + 10)) fun xs hxs ↦ runsO_pure ⟨by rw [List.map_cons, hx.1, hxs], ?_⟩
    rw [List.headD_cons, powOK_iff_lane2 hg, hx.2]
    exact hpow
  rw [← ringPhaseAt_tape]
  unfold ringPhaseAt ringBodyAt
  refine runsO_bind (runsO_require hok) (fun _ _ ↦ runsO_bind (runsO_sep M a) fun _ _ ↦
    runsO_bind (p := VerifierProgram.readScalar) (runsO_readScalar M (a + 9)) fun _ _ ↦
    runsO_bind (p := VerifierProgram.sampleChallenges 33) hS fun cs hcs ↦
      runsO_bind (runsO_require hcs.2) fun _ _ ↦ runsO_pure ?_) hpw
  intro h1 h2
  have hO : ringOut6 cs = ((((ring6Cells (a + 9) v).ft.map (ev2 M), (ring6Cells (a + 9) v).gt.map (ev2 M)),
      ((ring6Cells (a + 9) v).fs.map (ev2 M), (ring6Cells (a + 9) v).gs.map (ev2 M))),
      ev2 M (ring6Cells (a + 9) v).lam) := by
    have b0 := ans_slice hcs.1 0 8 (by omega)
    have b1 := ans_slice hcs.1 8 8 (by omega)
    have b2 := ans_slice hcs.1 16 8 (by omega)
    have b3 := ans_slice hcs.1 24 8 (by omega)
    simp only [List.drop_zero, Nat.zero_add] at b0
    simp only [ringOut6, ring6Cells, List.map_map, Function.comp_def, b0, b1, b2, b3,
      List.drop_drop]
    rw [ground_ansE hcs.1 (j := 32) (by omega)]
  rw [hO]
  exact ⟨rfl, hv h1 h2⟩

/-- The actual 52-claim ring gadget runs the T24 ring program under the checked lane relation. -/
theorem ringPhaseHar24 (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hok : ringOK sh sl) (svT svS vs : List C2) (a : ℕ) (c : Ctx) (M : Mem) :
    HsA c M (ringPhaseGen24 svT svS vs a) fun rp ↦
      RunsO M (layRing6 sh.gRing a) (ringPhase24 sh sl st)
        (fun out ↦ sl.map (fun cl ↦ List.ofFn cl.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
          st.map (·.2) = vs.map (ev2 M) → RingPhRep24 sl st M rp out) := by
  dsimp only [ringPhaseGen24]
  have hlz : ∀ v : C2, (ring6Cells (a + 9) v).lam = ansAt (a + 9) 32 := fun _ ↦ rfl
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const (FE2.ofK FK.x) _)
    fun x hx ↦ hs_bind (tgt_ev2 hz hx svT _ _) fun tT hT ↦ hs_bind (tgt_ev2 hz hx svS _ _)
    fun tS hS' ↦ hs_bind (hs_hornerG hz _ (placeC24 tT tS vs)) fun v hvv ↦ hs_pure ?_)
  refine runsO_ringPhase24 M sh sl st hok svT svS vs a v fun h1 h2 ↦ ?_
  obtain ⟨cT, cS, rfl⟩ : ∃ cT cS, sl = [cT, cS] := by
    rcases sl with _ | ⟨cT, _ | ⟨cS, _ | ⟨c3, rest⟩⟩⟩ <;> simp at h1
    exact ⟨cT, cS, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  simp only [claimOfAt, Ring.batch, List.getD_cons_zero, List.getD_cons_succ]
  rw [map_placeRing24, ← List.length_map (f := fun c : StackClaim6 ↦ c.2), map_placeRing24, dotF_powersF, h2]
  simp only [ringOf, Ring.ringClaim, h1.1, h1.2]
  dsimp only [ring6Cells] at hT hS' ⊢
  rw [← hT, ← hS', ← map_placeC24]
  show FE2.toE2 (v.val M) = _
  rw [hvv, toE2_polyEvalF, ← map_ev2]
  rfl

#print axioms ringPhaseHar24

end Lvm6.Node.R14
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

namespace Lvm6.Node.R14

open LeanVM.Parameters
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Har Lvm.Q2 Lvm.E2V Lvm6.QK

theorem ringPhase_runs24 {c : Ctx} {M : Mem} (svT svS vs : List C2) (a : ℕ) :
    HsA c M (ringPhaseGen24 svT svS vs a) fun o ↦ ∀ (sl : List SliceClaim) (st : List StackClaim6),
      ringOK P17T24 sl → st.length + 2 ≤ P17T24.J₀ →
      QC.RunsO M (QC.layRing6 12 a) (V.T24N.ringPhase24 P17T24 sl st) fun out ↦
        sl.map (fun cl ↦ List.ofFn cl.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
          st.map (·.2) = vs.map (ev2 M) → RingPhRep24 sl st M o out := by
  intro p hh ha sl st hok _
  exact ringPhaseHar24 P17T24 sl st hok svT svS vs a c M p hh ha

open V.T24N (ringPhase24)
open Lvm6.H19.Ladder
theorem ccG_tail24 {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (ccGI24 I B gate) fun _ ↦ ∃ (rp : QC.RingPhC) (l0 l1 l2 : List QC.RndC × QC.TailOutC ×
        List (List C2)) (s1 s2 s3 : C2),
      (∀ (sl : List SliceClaim) (st : List StackClaim6), ringOK P17T24 sl → st.length + 2 ≤ P17T24.J₀ →
        QC.RunsO M (QC.layRing6 12 I.aRing) (ringPhase24 P17T24 sl st) fun out ↦
          sl.map (fun c ↦ List.ofFn c.s) = [I.svT.map (ev2 M), I.svS.map (ev2 M)] →
            st.map (·.2) = I.vs.map (ev2 M) → RingPhRep24 sl st M rp out) ∧
      QC.RunsO M (QC.layRounds 10 7 (I.aL 0) ++ QC.layTail 7 16 18 114 (P17T24.lvl 0) (wdOf14 0) Whir.H19.mid0.ht Whir.H19.mid0.wd (P17T24.lvl 1).lv Whir.H19.mid0.gO Whir.H19.mid0.gQ (I.aL 0 + 27 * 7))
        (Whir.levelP Whir.chalE2 Whir.H19.mid0.L Whir.H19.mid0.g Whir.H19.mid0.gO Whir.H19.mid0.gQ Whir.H19.mid0.ht Whir.H19.mid0.wd Whir.H19.mid0.i 7 Whir.H19.mid0.vals)
        (fun out ↦ QC.LevelRep M (l0.1, l0.2.1) out ∧ QC.WsRep M l0.2.1.ps l0.2.2 18) ∧ l0.1.length = 7 ∧
      QC.RunsO M (QC.layRounds 10 4 (I.aL 1) ++ QC.layTail 4 12 9 78 (P17T24.lvl 1) (wdOf14 1) Whir.H19.mid1.ht Whir.H19.mid1.wd (P17T24.lvl 2).lv Whir.H19.mid1.gO Whir.H19.mid1.gQ (I.aL 1 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.H19.mid1.L Whir.H19.mid1.g Whir.H19.mid1.gO Whir.H19.mid1.gQ Whir.H19.mid1.ht Whir.H19.mid1.wd Whir.H19.mid1.i 4 Whir.H19.mid1.vals)
        (fun out ↦ QC.LevelRep M (l1.1, l1.2.1) out ∧ QC.WsRep M l1.2.1.ps l1.2.2 14) ∧ l1.1.length = 4 ∧
      QC.RunsO M (QC.layRounds 10 4 (I.aL 2) ++ QC.layTail 4 8 4 40 (P17T24.lvl 2) (wdOf14 2) Whir.H19.mid2.ht Whir.H19.mid2.wd (P17T24.lvl 3).lv Whir.H19.mid2.gO Whir.H19.mid2.gQ (I.aL 2 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.H19.mid2.L Whir.H19.mid2.g Whir.H19.mid2.gO Whir.H19.mid2.gQ Whir.H19.mid2.ht Whir.H19.mid2.wd Whir.H19.mid2.i 4 Whir.H19.mid2.vals)
        (fun out ↦ QC.LevelRep M (l2.1, l2.2.1) out ∧ QC.WsRep M l2.2.1.ps l2.2.2 10) ∧ l2.1.length = 4 ∧



      GlueStep (ko := 16) (t := 114) (n := 2 ^ 19) M rp.val s1 l0.1 l0.2.1 ∧
      GlueStep (ko := 12) (t := 78) (n := 2 ^ 16) M s1 s2 l1.1 l1.2.1 ∧
      GlueStep (ko := 8) (t := 40) (n := 2 ^ 15) M s2 s3 l2.1 l2.2.1 ∧

      ∀ (cs : List Ring.Claim) (Pre : Mem → Prop) (lam : E2),
        List.Forall₂ (fun G cl ↦ At24 Pre cl G) (claimGs24 I rp) cs → (∀ M, Pre M → ev2 M rp.lam = lam) →
        Whir.MA 24 (fun y ↦ (Ring.batch lam cs).1 (y.drop 7 ++ y.take 7)) →
        ∀ (rs0 rs1 rs2 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 16 114 (2 ^ 19))
          (o1 : Whir.TailOut E2 12 78 (2 ^ 16)) (o2 : Whir.TailOut E2 8 40 (2 ^ 15))
         , rs0.length = 7 → rs1.length = 4 → rs2.length = 4 →
          ∀ σ : E2,
          QC.RunsO M (QC.layFin (2 ^ 5 + 4) 3 31 5 (P17T24.lvl 3) 32 10 13 2 4 (I.aL 3))
            (Whir.ladP Whir.chalE2 (.fin Whir.H19.finD) (Lvm6.H19.Ladder.wFin lam cs rs0 rs1 rs2 o0 o1 o2) σ)
            fun out ↦ (Pre M ∧ Lvm6.H19.Ladder.LevRep M l0.1 l1.1 l2.1 rs0 rs1 rs2 l0.2.1 l1.2.1 l2.2.1 o0 o1 o2
              l0.2.2 l1.2.2 l2.2.2) → ev2 M s3 = σ → out = true := by
  unfold ccGI24
  refine hsA_bind (ringPhase_runs24 I.svT I.svS I.vs I.aRing) fun rp hrp ↦ ?_
  refine hsA_bind (hsA_and (H19.Ladder.lev0_hsA I B gate hg) (levelGenW_len (c := c) _ _ _ _ _ _ _ _ _ _ _ gate)) fun l0 h0 ↦ ?_
  refine hsA_bind (hsA_and (H19.Ladder.lev1_hsA I B gate hg) (levelGenW_len (c := c) _ _ _ _ _ _ _ _ _ _ _ gate)) fun l1 h1 ↦ ?_
  refine hsA_bind (hsA_and (H19.Ladder.lev2_hsA I B gate hg) (levelGenW_len (c := c) _ _ _ _ _ _ _ _ _ _ _ gate)) fun l2 h2 ↦ ?_

  refine hsA_bind (glue_hsA (ko := 16) (t := 114) (n := 2 ^ 19) rp.val l0.1 l0.2.1) fun s1 g1 ↦ ?_
  refine hsA_bind (glue_hsA (ko := 12) (t := 78) (n := 2 ^ 16) s1 l1.1 l1.2.1) fun s2 g2 ↦ ?_
  refine hsA_bind (glue_hsA (ko := 8) (t := 40) (n := 2 ^ 15) s2 l2.1 l2.2.1) fun s3 g3 ↦ ?_

  refine hsA_bind (QC.hsA_pi fun cs ↦ QC.hsA_pi fun Pre ↦ QC.hsA_pi fun lam ↦ QC.hsA_pi fun hGs ↦
    QC.hsA_pi fun hlc ↦ QC.hsA_pi fun hma ↦ H19.Ladder.fin_hsA (bOf14 B 3) cs (claimGs24 I rp) lam rp.lam Pre hGs hlc
      hma l0.1 l1.1 l2.1 l0.2.1 l1.2.1 l2.2.1 l0.2.2 l1.2.2 l2.2.2 (P17T24.lvl 3) 32 (I.aL 3) s3
      gate hg) fun _ hf ↦ hsA_pure ⟨rp, l0, l1, l2, s1, s2, s3, hrp, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, g1, g2, g3, hf⟩

/-- **The opening runs for the claim the ring phase hands on** (`RingPhRep`): `whir_runsO` at `λ₀` of the ring
cells and the placed claims, the claim chain starting at the ring phase's value cell. -/
theorem whir_of_ring24 {M : Mem} {sl : List SliceClaim} {st : List StackClaim6} {rp : QC.RingPhC} {cl : StackClaim6}
    (hrep : RingPhRep24 sl st M rp cl) (Pre : Mem → Prop) (hPre : Pre M)
    (rc0 rc1 rc2 : List QC.RndC) (oc0 oc1 oc2 : QC.TailOutC) (wss0 wss1 wss2 : List (List C2))
    (hr0 : rc0.length = 7) (hr1 : rc1.length = 4) (hr2 : rc2.length = 4)
    (lay0 lay1 lay2 layF : List QC.OEv)
    (h0 : QC.RunsO M lay0 (Whir.levelP Whir.chalE2 Whir.H19.mid0.L Whir.H19.mid0.g Whir.H19.mid0.gO Whir.H19.mid0.gQ Whir.H19.mid0.ht
      Whir.H19.mid0.wd Whir.H19.mid0.i 7 Whir.H19.mid0.vals) fun out ↦ QC.LevelRep M (rc0, oc0) out ∧ QC.WsRep M oc0.ps wss0 18)
    (h1 : QC.RunsO M lay1 (Whir.levelP Whir.chalE2 Whir.H19.mid1.L Whir.H19.mid1.g Whir.H19.mid1.gO Whir.H19.mid1.gQ Whir.H19.mid1.ht
      Whir.H19.mid1.wd Whir.H19.mid1.i 4 Whir.H19.mid1.vals) fun out ↦ QC.LevelRep M (rc1, oc1) out ∧ QC.WsRep M oc1.ps wss1 14)
    (h2 : QC.RunsO M lay2 (Whir.levelP Whir.chalE2 Whir.H19.mid2.L Whir.H19.mid2.g Whir.H19.mid2.gO Whir.H19.mid2.gQ Whir.H19.mid2.ht
      Whir.H19.mid2.wd Whir.H19.mid2.i 4 Whir.H19.mid2.vals) fun out ↦ QC.LevelRep M (rc2, oc2) out ∧ QC.WsRep M oc2.ps wss2 10)


    (s1 s2 s3 : C2)
    (g0 : GlueStep (ko := 16) (t := 114) (n := 2 ^ 19) M rp.val s1 rc0 oc0)
    (g1 : GlueStep (ko := 12) (t := 78) (n := 2 ^ 16) M s1 s2 rc1 oc1)
    (g2 : GlueStep (ko := 8) (t := 40) (n := 2 ^ 15) M s2 s3 rc2 oc2)

    (hF : ∀ (rs0 rs1 rs2 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 16 114 (2 ^ 19))
        (o1 : Whir.TailOut E2 12 78 (2 ^ 16)) (o2 : Whir.TailOut E2 8 40 (2 ^ 15))
       , rs0.length = 7 → rs1.length = 4 → rs2.length = 4 →
        ∀ σ : E2,
        QC.RunsO M layF
          (Whir.ladP Whir.chalE2 (.fin Whir.H19.finD) (Lvm6.H19.Ladder.wFin (ev2 M rp.lam)
            (placeRingOf 12 (ringOf (sl.getD 0 ⟨[], 0⟩) (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)))
              (ringOf (sl.getD 1 ⟨[], 0⟩) (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M))) st)
            rs0 rs1 rs2 o0 o1 o2) σ)
          fun out ↦ (Pre M ∧ Lvm6.H19.Ladder.LevRep M rc0 rc1 rc2 rs0 rs1 rs2 oc0 oc1 oc2 o0 o1 o2 wss0 wss1
            wss2) → ev2 M s3 = σ → out = true) :
    QC.RunsO M (lay0 ++ (lay1 ++ (lay2 ++ layF))) (Whir.H19.whirP cl) fun b ↦ b = true := by
  obtain ⟨rfl, hv⟩ := hrep
  exact H19.Ladder.whir_runsO _ _ Pre hPre rc0 rc1 rc2 oc0 oc1 oc2 wss0 wss1 wss2 hr0 hr1 hr2
    lay0 lay1 lay2 layF h0 h1 h2 rp.val s1 s2 s3 hv g0 g1 g2 hF


#print axioms ccG_tail24
#print axioms whir_of_ring24
end Lvm6.Node.R14
-- Additional replay
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

namespace Lvm6.Node.R14

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Fin
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.V.T24 (treeColsOut24 treeCols24)
open R9T24

variable {M : Mem}

def csOf24 (M : Mem) (rp : QC.RingPhC) (sl : List SliceClaim) (st : List StackClaim6) : List StackClaim6 :=
  placeRingOf 12 (ringOf (sl.getD 0 ⟨[], 0⟩) (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)))
    (ringOf (sl.getD 1 ⟨[], 0⟩) (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M))) st

def ClaimsAt24 (I : Dep.Inp) (M : Mem) (rp : QC.RingPhC) (sl : List SliceClaim) (st : List StackClaim6) : Prop :=
  List.Forall₂ (fun G cl ↦ H19.Ladder.At24 (· = M) cl G) (claimGs24 I rp) (csOf24 M rp sl st) ∧
    Whir.MA 24 (fun x ↦ (Ring.batch (ev2 M rp.lam) (csOf24 M rp sl st)).1 (x.drop 7 ++ x.take 7))

theorem csOf24_eq (M : Mem) (rp : QC.RingPhC) (sa sb : SliceClaim) (c0 : StackClaim6) (t s : TreeOut)
    (ty : List StackClaim6) (ht : t.claims.length = 12) :
    csOf24 M rp [sa, sb] (stackedOf c0 t s ty) = c0 :: ringOf sa (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) ::
      (t.claims ++ ringOf sb (rp.fs.map (ev2 M)) (rp.gs.map (ev2 M)) :: (s.claims ++ ty)) := by
  have e1 : (stackedOf c0 t s ty).take 1 = [c0] := rfl
  have e2 : ((stackedOf c0 t s ty).drop 1).take 12 = t.claims := by
    show (t.claims ++ (s.claims ++ ty)).take 12 = _
    exact List.take_left' ht
  have e3 : (stackedOf c0 t s ty).drop 13 = s.claims ++ ty := by
    show (t.claims ++ (s.claims ++ ty)).drop 12 = _
    exact List.drop_left' ht
  simp only [csOf24, placeRingOf, e1, e2, e3, List.getD_cons_zero, List.getD_cons_succ, List.singleton_append,
    List.cons_append, List.nil_append, List.append_assoc]

theorem treeClaimGs24_ok {I : Dep.Inp} {ot : TreeOut24} (h : Digest)
    (eR : I.tRho.map (ev2 M) = ot.v.2.1) :
    List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (treeClaimGs24 I) (treeColsOut24 18 h ot).claims := by
  have e8 : List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) := List.range_add (n := 4) (m := 4)
  simp only [treeClaimGs24, treeColsOut24, treeCols24, e8, List.map_cons, List.map_append, List.map_map,
    List.cons_append, List.append_assoc]
  refine forall₂_app (forall₂_map_map _ _ _ fun m _ ↦ ?_)
    (forall₂_app (forall₂_map_map _ _ _ fun m _ ↦ ?_) (forall₂_map_map _ _ _ fun m _ ↦ ?_))
  · refine (QC.eqBitsClaim_ok (· = M) I.tRho ot.v.2.1 (2 * m) 7 0 (fun _ hM ↦ by rw [hM]; exact eR)).congr
      fun X ↦ ?_
    show eqPt (ot.v.2.1 ++ E2V.bitsF (2 * m) 7) X = eqPt (ot.v.2.1 ++ 0 :: ([] ++ E2V.bitsF m 6)) X
    rw [show (7 : ℕ) = 6 + 1 from rfl, E2V.bitsF_two_mul, List.nil_append]
  · refine (QC.eqBitsClaim_ok (· = M) I.tRho ot.v.2.1 (2 * (4 + m)) 7 0
      (fun _ hM ↦ by rw [hM]; exact eR)).congr fun X ↦ ?_
    show eqPt (ot.v.2.1 ++ E2V.bitsF (2 * (4 + m)) 7) X = eqPt (ot.v.2.1 ++ 0 :: ([] ++ E2V.bitsF (4 + m) 6)) X
    rw [show (7 : ℕ) = 6 + 1 from rfl, E2V.bitsF_two_mul, List.nil_append]
  · refine (QC.eqBitsClaim_ok (· = M) [] [] ((4 + m) * 2 ^ 18) 24 0 (fun _ _ ↦ rfl)).congr fun X ↦ ?_
    show eqPt ([] ++ E2V.bitsF ((4 + m) * 2 ^ 18) 24) X = eqPt (E2V.bitsF 0 18 ++ E2V.bitsF (4 + m) 6) X
    rw [List.nil_append, show (24 : ℕ) = 18 + 6 from rfl, bitsF_hi]

noncomputable abbrev tyClaims24 (Ti : Ty.TInst6) (L : Lvm.M3.Lay) (M : Mem) (o : NodeOut24) : Ty.OpenClaimsE :=
  Ty.typedClaimsE Ti (o.ty.wire.ry.map (ev2 M)) (o.ty.wire.rv.map (ev2 M)) (o.ty.relay.rr.map (ev2 M))
    (ev2 M o.ty.relay.vR) ((Mb.mbClaimsG L.nuMain Ti.mbT (QD.busOf M o.ty.mb)).map (·.onStack))

end Lvm6.Node.R14
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

namespace Lvm6.Node.R14

open RecursionFast Lvm Lvm.Q2 Lvm.Loop Lvm.Loop.Build Lvm.E2V Lvm6.QK Lvm6.Node.Fin
open LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V.T24 (treeColsOut24 treeCols24)
open R9T24

variable {M : Mem}

theorem vals_real24 {o : NodeOut24} {Ti : Ty.TInst6} {L : Lvm.M3.Lay} {z one : C2} {tv : List C2}
    {mo : List (List (C2 × LeanVM.Protocol.Verifier.Placement × List C2)) × List C2} {h : Digest}
    {c0 : StackClaim6} {ot : TreeOut24} {os : K.SpOut} {lk : SP.LinkOut}
    (hsh : OutShape24 o) (hz : ev2 M z = 0)
    (htv : tv.map (ev2 M) = (List.range 4).map fun m ↦
      E2V.eqAtF (o.tree.hd.ρ.map (ev2 M)) 0 * ev2 M ⟨o.tree.hd.δ.getD m z.re, z.re⟩ + ev2 M (o.tree.hd.dd.getD m z))
    (hmv : mo.2.map (ev2 M) = (List.range 3).map (Mb.mbValueG (Ti.mbT)
      (Mb.busResG (Ti.mbT) (QD.busOf M o.ty.mb))))
    (h0 : [c0.2] = inpD24.y0.map (ev2 M)) (hroot : RootLanes M h)
    (hT : TreeRep24 M o.tree ot) (hS : SpRep M o.sp os) (hK : LinkRep M o.link lk) :
    [List.ofFn (treeColsOut24 18 h ot).slices.s, List.ofFn (SP.spSP placement24 os lk).slices.s] =
        [(inpReal24 o Ti.lay z one tv mo).svT.map (ev2 M), (inpReal24 o Ti.lay z one tv mo).svS.map (ev2 M)] ∧
      (stackedOf c0 (treeColsOut24 18 h ot) (SP.spSP placement24 os lk) (Ty.claimsOnStackAt 14 (tyClaims24 Ti L M o))).map (·.2) =
        (inpReal24 o Ti.lay z one tv mo).vs.map (ev2 M) := by
  obtain ⟨⟨hδ, hρ, hdd, -⟩, -, -, -, hsT⟩ := hT
  obtain ⟨-, hv, -, hcs, -, hsS⟩ := hS
  obtain ⟨-, -, -, hvals⟩ := hK
  have hzk : kv M z.re = 0 := QC.kv_re_zero hz
  have eK : ∀ x : Cell, ev2 M ⟨x, z.re⟩ = kF (kv M x) := fun x ↦ by rw [QC.ev2_mk, hzk]; rfl
  have eSV : (inpReal24 o Ti.lay z one tv mo).svT = o.tree.en.2.2 := by simp only [inpReal24]
  have eSS : (inpReal24 o Ti.lay z one tv mo).svS = o.sp.s := by simp only [inpReal24]
  have eVS : (inpReal24 o Ti.lay z one tv mo).vs = inpD24.y0 ++ tv ++
      ((List.range 4).map fun m ↦ o.tree.hd.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2)) ++ [o.sp.cout] ++ o.sp.v ++
      o.link.vals ++ [o.ty.relay.vR, o.ty.wire.rv.getD 2 z, o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] ++
      mo.2 := by simp only [inpReal24]
  have gE : ∀ (l : List C2) (k : ℕ), (l.map (ev2 M)).getD k 0 = ev2 M (l.getD k z) := fun l k ↦ by
    rw [← hz, List.getD_map]
  refine ⟨?_, ?_⟩
  · rw [eSV, eSS]
    show [List.ofFn fun i : Fin 64 ↦ ot.en.s.getD i 0, List.ofFn fun i : Fin 64 ↦ os.2.2.2.s.getD i 0] = _
    rw [ofFn_getD _ _ (by rw [← hsT, List.length_map, hsh.treeS]), ofFn_getD _ _ (by rw [← hsS, List.length_map,
      hsh.spS]), hsT, hsS]
  -- the tree's values
  have eT : (treeColsOut24 18 h ot).claims.map (·.2) = (tv ++
      ((List.range 4).map fun m ↦ o.tree.hd.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2))).map (ev2 M) := by
    simp only [treeColsOut24, treeCols24, List.map_map, List.map_cons, List.map_append, List.map_nil, htv,
      List.cons_append, List.nil_append, List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
    · refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [eK, ← hdd, ← hρ, ← hδ, ← hzk, List.getD_map, gE]
      ring
    · refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [← hdd, gE]
    · refine List.map_congr_left fun m hm ↦ ?_
      simp only [Function.comp_apply]
      rw [eK, hroot m (List.mem_range.mp hm)]
  -- the sponge's values
  have eS : (SP.spSP placement24 os lk).claims.map (·.2) = ([o.sp.cout] ++ o.sp.v ++ o.link.vals).map (ev2 M) := by
    have hv25 : (List.range 25).map (fun l ↦ os.2.1.getD l 0) = os.2.1 := by
      have hl : os.2.1.length = 25 := by rw [← hv, List.length_map, hsh.spV]
      have := QC.map_range_getD id os.2.1 0
      rw [hl] at this
      simpa using this
    have hv4 : [lk.2.2.getD 0 0, lk.2.2.getD 1 0, lk.2.2.getD 2 0, lk.2.2.getD 3 0] = lk.2.2 :=
      four_getD _ _ (by rw [← hvals, List.length_map, hsh.vals])
    simp only [SP.spSP, SP.cOutP, SP.cTiedP, SP.cYP, SP.cInP, SP.cMP, SP.cXP, Function.comp_def, List.map_cons,
      List.map_append, List.map_map, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
    rw [hv25, hv4, ← hcs, ← hv, ← hvals]
  -- the typed values
  have eY : (Ty.claimsOnStackAt 14 (tyClaims24 Ti L M o)).map (·.2) = ([o.ty.relay.vR, o.ty.wire.rv.getD 2 z,
      o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] ++ mo.2).map (ev2 M) := by
    simp only [tyClaims24, Ty.claimsOnStackAt, Ty.recClaimG, Ty.typedClaimsE, Mb.mbClaimsG, List.map_cons, List.map_nil,
      List.map_append, List.map_map, List.cons_append, List.nil_append, hmv, gE]
    rfl
  rw [eVS]
  simp only [stackedOf, List.map_cons, List.map_append, eT, eS, eY, List.append_assoc, List.singleton_append,
    List.cons_append, List.map_nil, List.nil_append, ← h0]

end Lvm6.Node.R14
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace Lvm6.Node.R14

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split24
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.V.T24 (treeColsOut24 treeCols24 shV24)
open Lvm6.V.T24N
open Lvm6.H19
section Replay

variable {ws : List Word} (hw : hashedLen6 P6T24 ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, M.k j = Lvm.QLink.laneK ws j) (hpow : PowLanes6 P6T24 ws)

set_option hygiene false in
local notation "πW" => reassemble6 P6T24 (decode6 P6T24 ws)

include hw hM hpow in
theorem htail_fin24 {I : Dep.Inp} (hI : LanesOf24 I) {c : Ctx} {pc : Ptr}
    (hcc : Dep.OkAt c M (ccGI24 I Dep.ccbC Dep.gateC) pc) (hg : Dep.gateC.val M = 1)
    {Pt : R9T24.TreeOut24 → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    (hsh : ∀ ot os, Pt ot → Ps os → ot.en.pt.length = 18 + 6 ∧ os.2.2.2.pt.length = 13 + 6)
    (hty : ∀ oy, Py oy → (Lvm6.Ty.claimsOnStackAt 14 oy).length ≤ 7)
    (hval : ∀ c0, afterV (commit6 P17T24) (segC ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os → Pl lk →
      Py oy →
      [List.ofFn (treeColsOut24 18 (nodeHdr24 πW).h ot).slices.s, List.ofFn (SP.spSP placement24 os lk).slices.s] =
          [I.svT.map (ev2 M), I.svS.map (ev2 M)] ∧
        (stackedOf c0 (treeColsOut24 18 (nodeHdr24 πW).h ot) (SP.spSP placement24 os lk) (Lvm6.Ty.claimsOnStackAt 14 oy)).map (·.2) =
          I.vs.map (ev2 M))
    (hcl : ∀ c0, afterV (commit6 P17T24) (segC ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os → Pl lk →
      Py oy → ∀ rp : QC.RingPhC,
      ClaimsAt24 I M rp [(treeColsOut24 18 (nodeHdr24 πW).h ot).slices, (SP.spSP placement24 os lk).slices]
        (stackedOf c0 (treeColsOut24 18 (nodeHdr24 πW).h ot) (mapped (SP.spSP placement24 os lk)) ((Lvm6.Ty.claimsOnStackAt 14 oy).map cut))) :
    ∀ c0, afterV (commit6 P17T24) (segC ws) = some (.ret c0) →
      ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := treeColsOut24 18 (nodeHdr24 πW).h ot; let s := mapped (SP.spSP placement24 os lk); let ty := (Lvm6.Ty.claimsOnStackAt 14 oy).map cut
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17T24.J₀ ∧
      ∃ cl, afterV (ringPhase24 P17T24 [t.slices, s.slices] (stackedOf c0 t s ty)) (segR ws) = some (.ret cl) ∧
        afterV (Whir.H19.whirP cl) (segO ws) = some (.ret true) := by
  intro c0 hc0 ot os lk oy hot hos hlk hoy
  obtain ⟨rp, l0, l1, l2, s1, s2, s3, hR, h0, n0, h1, n1, h2, n2, g1, g2, g3, hF⟩ :=
    ccG_tail24 I Dep.ccbC Dep.gateC hg pc hcc.1 hcc.2
  obtain ⟨pR, nR, eR⟩ := ring_slots hw hM hpow
  obtain ⟨pW, eW⟩ := open_slots hw hM hpow
  have hring : I.aRing = aRing := hI.1.trans ringLane24
  rw [← hring] at pR eR
  rw [layO_eq, ← hI.2 0, ← hI.2 1, ← hI.2 2, ← hI.2 3] at pW eW
  let t := treeColsOut24 18 (nodeHdr24 πW).h ot
  let s := mapped (SP.spSP placement24 os lk)
  let ty := (Ty.claimsOnStackAt 14 oy).map cut
  let st := stackedOf c0 t s ty
  have hJ : [t.slices, s.slices].length + st.length ≤ P17T24.J₀ := by
    have ht : t.claims.length = 12 := by simp [t, treeColsOut24, treeCols24]
    have hs : s.claims.length = 30 := by simp [s, mapped, SP.spSP]
    have hy : ty.length ≤ 7 := by simpa only [ty,List.length_map] using hty oy hoy
    simp only [st, stackedOf, List.length_cons, List.length_append, List.length_nil, ht, hs]
    change 2 + (12 + (30 + ty.length) + 1) ≤ 53
    omega
  have hJ' : st.length + 2 ≤ P17T24.J₀ := by simpa [Nat.add_comm] using hJ
  obtain ⟨hpt, hps⟩ := hsh ot os hot hos
  have hok : ringOK P17T24 [t.slices, s.slices] := by
    refine ⟨by decide, by decide, fun c hc => ?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hpt
    · simp only [s, mapped, SP.spSP, List.length_append, bitsF_length, hps]
      rfl
  obtain ⟨cl, hr, hout⟩ := afterV_of_runsO (hR _ _ hok hJ') pR nR eR
  obtain ⟨hv1, hv2⟩ := hval c0 hc0 ot os lk oy hot hos hlk hoy
  have hv : st.map (·.2) = I.vs.map (ev2 M) := by
    simpa only [st, t, s, ty, mapped, stackedOf, List.map_cons, List.map_append, List.map_map,
      Function.comp_def, cut] using hv2
  have hrep := hout hv1 hv
  have hC := hcl c0 hc0 ot os lk oy hot hos hlk hoy rp
  refine ⟨hJ, cl, hr, ?_⟩
  refine H19.Ladder.whir_afterV ?_ pW eW (rowsF_segO ws)
  exact whir_of_ring24 hrep (· = M) rfl l0.1 l1.1 l2.1 l0.2.1 l1.2.1 l2.2.1 l0.2.2 l1.2.2 l2.2.2
    n0 n1 n2 _ _ _ _ h0 h1 h2 s1 s2 s3 g1 g2 g3
    (hF _ (· = M) (ev2 M rp.lam) hC.1 (fun _ h ↦ h ▸ rfl) hC.2)
end Replay
#print axioms htail_fin24
end Lvm6.Node.R14
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

namespace Lvm6.Node.R14

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split24
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.V.T24 (treeProgS24 treeColsOut24 Inst24 shV24)
open Lvm6.V.T24N
open Lvm6.Ty
open Lvm6.H19

theorem treeProgS24_local (x : Hdr) :
    treeProgS24 P17T24 x = R9T24.treeProg24 18 >>= fun out => pure (treeColsOut24 18 x.h out) := by
  unfold treeProgS24
  rw [ite_eq_left (by decide)]
  rfl

theorem spongePhase24_local : spongePhase24 P17T24 = SP.spongeBodyP placement24 := by
  unfold spongePhase24
  rw [ite_eq_left ⟨by decide, rfl⟩]

variable {M : Mem}

theorem tree_afterV24 {x : Hdr} {P : R9T24.TreeOut24 → Prop}
    (h : Runs M (layItems (R9T24.treeItems24 18) aTree24) (R9T24.treeProg24 18) P)
    (hp : PowLay M (layItems (R9T24.treeItems24 18) aTree24)) {vt : List V.Val} (hn : NoRows vt)
    (he : EvMatch M (layItems (R9T24.treeItems24 18) aTree24) (vt.map toEv)) :
    ∃ t, afterV (treeProgS24 P17T24 x) vt = some (.ret t) ∧ ∃ o, P o ∧ t = treeColsOut24 18 x.h o := by
  have hR : Runs M (layItems (R9T24.treeItems24 18) aTree24 ++ []) (treeProgS24 P17T24 x)
      fun t ↦ ∃ o, P o ∧ t = treeColsOut24 18 x.h o := by
    rw [treeProgS24_local]
    exact runs_bind h fun o ho ↦ runs_pure ⟨o, ho, rfl⟩
  rw [List.append_nil] at hR
  exact afterV_of_runs hR hp hn he

theorem sponge_afterV24 {P : K.SpOut → Prop} {Q : SP.LinkOut → Prop}
    (hs : Runs M (layItems (spItems 13) aSp24) (K.spCaller6 13) P)
    (hl : Runs M (layItems (linkItems 13) aLink24) (ksLinkProgE2 13 10 (rowsBK2 lkB 7567 8032)) Q)
    (hp : PowLay M (layItems (spItems 13 ++ linkItems 13) aSp24)) {vs : List V.Val} (hn : NoRows vs)
    (he : EvMatch M (layItems (spItems 13 ++ linkItems 13) aSp24) (vs.map toEv)) :
    ∃ s, afterV (spongePhase24 P17T24) vs = some (.ret s) ∧ ∃ o lk, P o ∧ Q lk ∧ s = SP.spSP placement24 o lk := by
  have hlay : layItems (spItems 13 ++ linkItems 13) aSp24 =
      layItems (spItems 13) aSp24 ++ (layItems (linkItems 13) aLink24 ++ []) := by
    rw [layItems_append, List.append_nil]
    rfl
  have hR : Runs M (layItems (spItems 13 ++ linkItems 13) aSp24) (spongePhase24 P17T24)
      fun s ↦ ∃ o lk, P o ∧ Q lk ∧ s = SP.spSP placement24 o lk := by
    rw [spongePhase24_local, SP.spongeBodyP, hlay, contRowsP24_eq]
    exact runs_bind hs fun o ho ↦ runs_bind hl fun lk hlk ↦ runs_pure ⟨o, lk, ho, hlk, rfl⟩
  exact afterV_of_runs hR hp hn he

theorem typed_afterV24 {Ti : TInst6} {pw : ℕ → FK} {acc : List E2 × E2} {L : Lvm.M3.Lay} {P : Lvm6.Ty.OpenClaimsE → Prop} {lay : List LEv}
    (hL : L = Lvm6.Ty.L6) (h : Runs M lay (Lvm6.Ty.typedProgE Ti L pw acc) P) (hp : PowLay M lay)
    {vy : List V.Val} (hn : NoRows vy) (he : EvMatch M lay (vy.map toEv)) :
    ∃ ty, afterV (typedPhase24 P17T24 Ti pw acc) vy = some (.ret ty) ∧ ∃ o, P o ∧ ty = Lvm6.Ty.claimsOnStackAt 14 o := by
  subst hL
  have hR : Runs M (lay ++ []) (typedPhase24 P17T24 Ti pw acc) fun ty ↦ ∃ o, P o ∧ ty = Lvm6.Ty.claimsOnStackAt 14 o := by
    rw [typedPhase24, ite_eq_left (by decide)]
    exact runs_bind h fun o ho ↦ runs_pure ⟨o, ho, rfl⟩
  rw [List.append_nil] at hR
  exact afterV_of_runs hR hp hn he


theorem nodeDecision24_of_runs {inst : Hdr → TyInst6} {vk : Digest} {ws : List Word}
    (hw : hashedLen6 P6T24 ≤ 8 * ws.length)
    (hM : ∀ j < ws.length, M.k j = Lvm.QLink.laneK ws j) (hpow : PowLanes6 P6T24 ws)
    {Pt : R9T24.TreeOut24 → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop}
    {Py : OpenClaimsE → Prop}
    (hT : Runs M (layItems (R9T24.treeItems24 18) aTree24) (R9T24.treeProg24 18) Pt)
    (hS : Runs M (layItems (spItems 13) aSp24) (K.spCaller6 13) Ps)
    (hK : Runs M (layItems (linkItems 13) aLink24) (ksLinkProgE2 13 10 (rowsBK2 lkB 7567 8032)) Pl)
    (hY : let x := nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws))
      Runs M (layItems (QD.tyItems ++ QD.mbItems) aTy24) (typedProgE (inst x).Ti L6 (inst x).pw (inst x).acc) Py)
    (htail : let x := nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws))
      ∀ c0, afterV (commit6 P17T24) (segC ws) = some (.ret c0) →
        ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
        let t := treeColsOut24 18 x.h ot
        let s := mapped (SP.spSP placement24 os lk)
        let ty := (claimsOnStackAt 14 oy).map cut
        [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17T24.J₀ ∧
        ∃ cl, afterV (ringPhase24 P17T24 [t.slices, s.slices] (stackedOf c0 t s ty)) (segR ws) = some (.ret cl) ∧
          afterV (Whir.H19.whirP cl) (segO ws) = some (.ret true)) :
    let π := reassemble6 P6T24 (decode6 P6T24 ws)
    V.replay (prog6 (child inst) P17T24 vk ((Lvm.Replay.bl π).take (V.hdrLen shV24)))
      ((accOf24 ws).map (V.NV.val π)).reverse = true := by
  dsimp only
  rw [split_acc]
  obtain ⟨⟨pT, nT, eT⟩, ⟨pS, nS, eS⟩, ⟨pY, nY, eY⟩, _⟩ := split24 hw hM hpow
  obtain ⟨c0, hc⟩ := hc24 hw hM hpow
  obtain ⟨t, ht, ot, hot, rfl⟩ := tree_afterV24 hT pT nT eT
  obtain ⟨s, hs, os, lk, hos, hlk, rfl⟩ := sponge_afterV24 hS hK pS nS eS
  obtain ⟨ty, hy, oy, hoy, rfl⟩ := typed_afterV24 rfl hY pY nY eY
  obtain ⟨hJ, cl, hr, hW⟩ := htail c0 hc ot os lk oy hot hos hlk hoy
  have hS' := afterV_bind_of (fun s => pure (mapped s)) _ _ hs
  have hY' := afterV_bind_of (fun cs => pure (cs.map cut)) _ _ hy
  rw [← Whir.H19.opening24_actual] at hW
  exact replay_prog6 (child inst) P17T24 vk _ hc ht hS' hY' hJ hr hW

#print axioms nodeDecision24_of_runs

end Lvm6.Node.R14
