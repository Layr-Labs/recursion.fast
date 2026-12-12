import G3R24NodeInputs
import Lvm6NodeSplit

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Lvm6.Node.Split24

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.T24 Lvm6.Node.Split
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters

set_option hygiene false in
local notation "τW" => decode6 P6T24 ws
set_option hygiene false in
local notation "πW" => reassemble6 P6T24 (decode6 P6T24 ws)

def st0 (ws : List Word) : AS := (ns0 P17T24 (aOf (decode6 P6T24 ws) 1), 2)

/-- The state after the items `pre`. -/
def stAt (ws : List Word) (pre : List V.Item) : AS := nxt πW P17T24.levs τW pre (st0 ws)

/-- **The values the items `part` add after `pre`.** -/
def segAt (ws : List Word) (pre part : List V.Item) : List V.Val := segV πW P17T24.levs τW part (stAt ws pre)

/-- The items before the tree, sponge, typed, ring and opening parts. -/
def preT : List V.Item := P17T24.commitPart
def preS : List V.Item := preT ++ treePartT24 P17T24
def preY : List V.Item := preS ++ P17T24.spongePart
def preR : List V.Item := preY ++ (P17T24.subT.typed ++ P17T24.subT.bus)
def preO : List V.Item := preR ++ P17T24.ringPart

/-- The six segments. -/
def segC (ws : List Word) : List V.Val := segAt ws [] P17T24.commitPart
def segT (ws : List Word) : List V.Val := segAt ws preT (treePartT24 P17T24)
def segS (ws : List Word) : List V.Val := segAt ws preS P17T24.spongePart
def segY (ws : List Word) : List V.Val := segAt ws preY (P17T24.subT.typed ++ P17T24.subT.bus)
def segR (ws : List Word) : List V.Val := segAt ws preR P17T24.ringPart
def segO (ws : List Word) : List V.Val := segAt ws preO P17T24.openPart

/-- The actual T24 driver reads the T24 schedule from entry 2 after the seed. -/
def accOf24 (ws : List Word) : List V.NV :=
  ((PA πW P17T24.levs τW).walk P17T24.levs (sched6T24 P17T24) (st0 ws)).1.acc

theorem stAt_append (ws : List Word) (pre part : List V.Item) :
    stAt ws (pre ++ part) = nxt πW P17T24.levs τW part (stAt ws pre) :=
  nxt_append _ _ _ pre part _

/-- **`hsplit`**: V1's values are the six segments. -/
theorem split_acc (ws : List Word) :
    ((accOf24 ws).map (V.NV.val πW)).reverse =
      segC ws ++ (segT ws ++ (segS ws ++ (segY ws ++ (segR ws ++ segO ws)))) := by
  have e0 : ((accOf24 ws).map (V.NV.val πW)).reverse = segV πW P17T24.levs τW (sched6T24 P17T24) (stAt ws []) :=
    rfl
  have hT : nxt πW P17T24.levs τW P17T24.commitPart (stAt ws []) = stAt ws preT := by rw [← stAt_append]; rfl
  have hS : nxt πW P17T24.levs τW (treePartT24 P17T24) (stAt ws preT) = stAt ws preS := (stAt_append ws preT _).symm
  have hY : nxt πW P17T24.levs τW P17T24.spongePart (stAt ws preS) = stAt ws preY := (stAt_append ws preS _).symm
  have hR : nxt πW P17T24.levs τW (P17T24.subT.typed ++ P17T24.subT.bus) (stAt ws preY) = stAt ws preR :=
    (stAt_append ws preY _).symm
  have hO : nxt πW P17T24.levs τW P17T24.ringPart (stAt ws preR) = stAt ws preO := (stAt_append ws preR _).symm
  have es : sched6T24 P17T24 = P17T24.commitPart ++ (treePartT24 P17T24 ++ (P17T24.spongePart ++
      ((P17T24.subT.typed ++ P17T24.subT.bus) ++ (P17T24.ringPart ++ P17T24.openPart)))) := by
    simp only [sched6T24, List.append_assoc]
  rw [e0, es, segV_append πW P17T24.levs τW P17T24.commitPart, segV_append πW P17T24.levs τW (treePartT24 P17T24),
    segV_append πW P17T24.levs τW P17T24.spongePart, segV_append πW P17T24.levs τW (P17T24.subT.typed ++ P17T24.subT.bus),
    segV_append πW P17T24.levs τW P17T24.ringPart, hT, hS, hY, hR, hO]
  rfl

theorem treeItems24_eq : R9T24.treeItems24 18 = treePartT24 P17T24 := by
  decide +kernel

theorem plain24 : (treePartT24 P17T24 ++ P17T24.spongePart ++ (P17T24.subT.typed ++ P17T24.subT.bus)).all plainB = true := by
  decide +kernel

/-- CD's typed items are `P17T24`'s (one table, by the kernel). -/
theorem tyItems_P17 : Lvm6.QD.tyItems ++ Lvm6.QD.mbItems = P17T24.subT.typed ++ P17T24.subT.bus := by
  decide +kernel

theorem spItems_P17 : spItems 13 ++ linkItems 13 = P17T24.spongePart := rfl

theorem plain_of {part : List V.Item} (h : ∀ it ∈ part, it ∈ treePartT24 P17T24 ++ P17T24.spongePart ++
    (P17T24.subT.typed ++ P17T24.subT.bus)) : ∀ it ∈ part, plainB it = true :=
  fun it hit ↦ List.all_eq_true.mp plain24 it (h it hit)

theorem commitPart_eq : P17T24.commitPart = [.cap 0, .B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1), .E 1] := rfl

theorem streamOk24 : streamOkL6 P6T24 = true :=
  plan24_eq.symm ▸ R8T24.streamOk_P17T24

theorem walkOK24 : walkOK (lvOf P17T24) (itsT24 P17T24) = true := by
  decide +kernel

section P17T24

variable {ws : List Word} (hw : hashedLen6 P6T24 ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6T24 ws)

/-- The CA items of a part. -/
abbrev its24 (part : List V.Item) : List It := part.flatMap (itOfs (lvOf P17T24))

/-- The CA state `w` sits after the items `pre`: lane `partLane24 pre`. -/
def AtPre (pre : List V.Item) (w : WS6) : Prop :=
  w.i = 2 + V.queriesOf P17T24.levs pre ∧ w.pend / 8 = pendL P17T24.levs pre 0

theorem laneW_of_at {pre : List V.Item} {w : WS6} (h : AtPre pre w) : laneW P6T24 w = partLane24 pre := by
  rw [laneW, partLane24, h.1, h.2]

include hw in
/-- The simulation at the start (entry 2, the cursor after `HDR`). -/
theorem inv0 : Inv P6T24 ws (lvOf P17T24) w06 (st0 ws) (its24 (sched6T24 P17T24)) := by
  have hP : 1 < P6T24.length := by
    show 1 < (planT24 P17T24).length
    rw [planT24, List.length_cons, List.length_cons]
    exact one_lt_add_one_add_one _
  have hb := contrib_len (P := P6T24) (ws := ws) hw (n := 1) hP (st := 0) (g := 0) (len := Lvm6.seedLen P17T24) rfl
  have hb1 : (bodyTo τW P6T24 1).length = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, bodyTo_succ]; rfl
  have hok := walkOK24
  simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hok
  refine ⟨rfl, le_rfl, ?_, rfl, rfl, hok.1.1, hok.1.2⟩
  show Lvm6.hdrLen P17T24 = (bodyTo τW P6T24 (1 + 1)).length + 0
  rw [hb, hb1]
  simp only [Lvm6.seedLen]
  omega

/-- Level 0's cap: V1's cap size and CA's agree (`levOK`). -/
theorem cap0 : V.capOfL P17T24.levs (P17T24.levs.getD 0 default).ht (P17T24.levs.getD 0 default).wd = (lvOf P17T24 0).lv := by
  decide

theorem lv0 : (lvOf P17T24 0).lv = (P17T24.levs.getD 0 default).lv := rfl

include hw hM hpow in
/-- **The commitment part**: the simulation after it, and its ground draw's plan entry. -/
theorem sim_commit {R : List It} (h : Inv P6T24 ws (lvOf P17T24) w06 (st0 ws) (its24 P17T24.commitPart ++ R)) :
    ∃ w, Inv P6T24 ws (lvOf P17T24) w (stAt ws P17T24.commitPart) R ∧ AtPre P17T24.commitPart w := by
  rw [commitPart_eq] at h ⊢
  simp only [its24, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at h
  obtain ⟨i1, -, hi1, hp1⟩ := sim_cap (lvOf P17T24) P17T24.levs 0 cap0 h
  rw [List.flatMap_singleton] at i1 hi1 hp1
  have h1 : Inv P6T24 ws (lvOf P17T24) (walk (lvOf P17T24) w06 (itOfs (lvOf P17T24) (.cap 0))).2
      (nxt πW P17T24.levs τW [.cap 0] (st0 ws))
      (its24 [.B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1), .E 1] ++ R) := by
    simpa only [its24, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using i1
  obtain ⟨i2, -, -, -, -, q2, d2⟩ := simPart (lvOf P17T24) P17T24.levs streamOk24 hw hM hpow _
    (by intro it hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl | rfl <;> rfl) h1
  refine ⟨(walk (lvOf P17T24) (walk (lvOf P17T24) w06 (itOfs (lvOf P17T24) (.cap 0))).2
    ([V.Item.B, .G (P17T24.lvl 0).gOod, .D (P17T24.M - 1), .E 1].flatMap (itOfs (lvOf P17T24)))).2, ?_, ?_, ?_⟩
  · rw [stAt, nxt_cons]; exact i2
  · rw [q2, hi1, queriesOf_cons P17T24.levs (.cap 0)]
    show 2 + _ = 2 + (0 + _); rw [Nat.zero_add]
  · rw [d2, hp1, pendL_cons P17T24.levs (.cap 0), lv0]
    congr 1

include hw hM hpow in
/-- **One plain part** after `pre`. -/
theorem sim_part {pre part : List V.Item} (hp : ∀ it ∈ part, plainB it = true) {w : WS6} {R : List It}
    (h : Inv P6T24 ws (lvOf P17T24) w (stAt ws pre) (its24 part ++ R)) (ha : AtPre pre w) :
    ∃ w', Inv P6T24 ws (lvOf P17T24) w' (stAt ws (pre ++ part)) R ∧ AtPre (pre ++ part) w' ∧
      EvMatch M (layItems part (partLane24 pre)) ((segAt ws pre part).map toEv) ∧ NoRows (segAt ws pre part) ∧
      PowLay M (layItems part (partLane24 pre)) := by
  obtain ⟨i1, e1, n1, p1, -, q1, d1⟩ := simPart (lvOf P17T24) P17T24.levs streamOk24 hw hM hpow part hp h
  rw [laneW_of_at ha] at e1 p1
  refine ⟨(walk (lvOf P17T24) w (part.flatMap (itOfs (lvOf P17T24)))).2, by rw [stAt_append]; exact i1, ⟨?_, ?_⟩,
    e1, n1, p1⟩
  · rw [q1, ha.1, queriesOf_append]; omega
  · rw [d1, ha.2, pendL_append]

include hw hM hpow in
/-- **Items (3) at `P17T24`**: the tree, sponge and typed segments match the circuit's slots, and the simulation
reaches the ring part. -/
theorem split24 :
    (PowLay M (layItems (R9T24.treeItems24 18) aTree24) ∧ NoRows (segT ws) ∧
      EvMatch M (layItems (R9T24.treeItems24 18) aTree24) ((segT ws).map toEv)) ∧
    (PowLay M (layItems (spItems 13 ++ linkItems 13) aSp24) ∧ NoRows (segS ws) ∧
      EvMatch M (layItems (spItems 13 ++ linkItems 13) aSp24) ((segS ws).map toEv)) ∧
    (PowLay M (layItems (Lvm6.QD.tyItems ++ Lvm6.QD.mbItems) aTy24) ∧ NoRows (segY ws) ∧
      EvMatch M (layItems (Lvm6.QD.tyItems ++ Lvm6.QD.mbItems) aTy24) ((segY ws).map toEv)) ∧
    ∃ w, Inv P6T24 ws (lvOf P17T24) w (stAt ws preR) (its24 (P17T24.ringPart ++ P17T24.openPart)) ∧ laneW P6T24 w = partLane24 preR := by
  have h0 := inv0 hw
  have es : its24 (sched6T24 P17T24) = its24 P17T24.commitPart ++ (its24 (treePartT24 P17T24) ++ (its24 P17T24.spongePart ++
      (its24 (P17T24.subT.typed ++ P17T24.subT.bus) ++ its24 (P17T24.ringPart ++ P17T24.openPart)))) := by
    simp only [its24, sched6T24, List.flatMap_append, List.append_assoc]
  rw [es] at h0
  obtain ⟨w1, i1, a1⟩ := sim_commit hw hM hpow h0
  have pl : ∀ it ∈ treePartT24 P17T24 ++ P17T24.spongePart ++ (P17T24.subT.typed ++ P17T24.subT.bus), plainB it = true :=
    plain_of fun _ h ↦ h
  obtain ⟨w2, i2, a2, eT, nT, pT⟩ := sim_part hw hM hpow (pre := preT)
    (fun it h ↦ pl it (by simp [h])) i1 a1
  obtain ⟨w3, i3, a3, eS, nS, pS⟩ := sim_part hw hM hpow (pre := preS)
    (fun it h ↦ pl it (by simp [h])) i2 a2
  obtain ⟨w4, i4, a4, eY, nY, pY⟩ := sim_part hw hM hpow (pre := preY)
    (fun it h ↦ pl it (by simp [h])) i3 a3
  refine ⟨⟨?_, nT, ?_⟩, ⟨?_, nS, ?_⟩, ⟨?_, nY, ?_⟩, w4, i4, laneW_of_at a4⟩
  · rw [treeItems24_eq]; exact pT
  · rw [treeItems24_eq]; exact eT
  · rw [spItems_P17]; exact pS
  · rw [spItems_P17]; exact eS
  · rw [tyItems_P17]; exact pY
  · rw [tyItems_P17]; exact eY

end P17T24

section P17c

variable {ws : List Word} (hw : hashedLen6 P6T24 ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6T24 ws)

include hw hM hpow in
/-- **Item (2), `hc`**: the commitment phase returns on its segment. -/
theorem hc24 : ∃ c0, afterV (commit6 P17T24) (segC ws) = some (.ret c0) := by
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
  have hp : LeanVM.Protocol.Verifier.powOK (P17T24.lvl 0).gOod (Lvm.FS.chalOf (aOf τW
      (nxt πW P17T24.levs τW [.B] (nxt πW P17T24.levs τW [.cap 0] (st0 ws))).2)) := by
    rw [h2]
    have := pw_of_powOK (by decide) hpo
    simp only [V.pw, decide_eq_true_eq, Lvm.VEq.answerBits_eq] at this
    exact this
  have hD : ∀ (t : AS) (k : ℕ), (List.range k).map (fun j ↦ V.NV.val πW (.draw (aOf τW (t.2 + j)))) =
      ((List.range k).map fun j ↦ Lvm.FS.chalOf (aOf τW (t.2 + j))).map V.Val.c := fun t k ↦ by
    rw [List.map_map]; rfl
  refine commit_after P17T24 _ hp ?_
  rw [show segC ws = segV πW P17T24.levs τW P17T24.commitPart (st0 ws) from rfl, commitPart_eq,
    segV_cons πW P17T24.levs τW (.cap 0), segV_cons πW P17T24.levs τW .B,
    segV_cons πW P17T24.levs τW (.G _), segV_cons πW P17T24.levs τW (.D _), (item_cap πW P17T24.levs τW 0 _).1,
    (item_B πW P17T24.levs τW _).1, (item_G πW P17T24.levs τW _ _).1, (item_D πW P17T24.levs τW _ _).1,
    (item_E πW P17T24.levs τW _ _).1, hD]
  exact ⟨_, _, _, _, rfl⟩

end P17c

#print axioms split_acc
#print axioms split24
#print axioms hc24

end Lvm6.Node.Split24
