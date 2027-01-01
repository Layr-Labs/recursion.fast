-- Wave 1A (RideH1 + FROB6 + P17 WHIR): direct stream-lane split on `sched6H P17H`.
import Lvm6NodeSplitOpen
import Lvm6NodeQH
import Lvm6QLinkP17H
import Lvm6HeadH
import Lvm6QCFrob6

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Split

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters

/-! ## Wave 1A schedule shape and parts -/

theorem levsH : P17H.levs = P17.levs := rfl
theorem ns0H : ns0 P17H = ns0 P17 := rfl
theorem lvOfH : lvOf P17H = lvOf P17 := rfl
theorem commitPartH : P17H.commitPart = P17.commitPart := rfl
theorem openPartH : P17H.openPart = P17.openPart := rfl

/-- The combined `frobEnd6 ++ batchOnly6` schedule items. -/
def frobPartH : List V.Item := Lvm6.AsmFrob6.frobEndItems ++ [.B, .G P17.gRing]

/-- The items before `frobEndItems`. -/
def preFrobH : List V.Item := P17.commitPart ++ Lvm6.RideH1.Q.preFrobItems

/-- The items before `[.B, .G P17.gRing]`. -/
def preBatchH : List V.Item := P17.commitPart ++ Lvm6.RideH1.midItemsH1

/-- The items before `openPart`. -/
def preOH : List V.Item := preBatchH ++ [.B, .G P17.gRing]

theorem preBatchH_eq : preBatchH = preFrobH ++ Lvm6.AsmFrob6.frobEndItems := by
  simp only [preBatchH, preFrobH, Lvm6.RideH1.Q.midItemsH1_eq_preFrob, List.append_assoc]

theorem preOH_eq : preOH = preFrobH ++ frobPartH := by
  simp only [preOH, preBatchH_eq, frobPartH, List.append_assoc]

theorem sched6H_split :
    sched6H P17H = P17.commitPart ++ (Lvm6.RideH1.Q.preFrobItems ++
      (Lvm6.AsmFrob6.frobEndItems ++ ([.B, .G P17.gRing] ++ P17.openPart))) := by
  rw [Lvm6.P17H_eq, Lvm6.RideH1.Q.midItemsH1_eq_preFrob]
  simp only [List.append_assoc]

theorem sched6H_frobSplit :
    sched6H P17H = P17.commitPart ++ (Lvm6.RideH1.Q.preFrobItems ++ (frobPartH ++ P17.openPart)) := by
  rw [sched6H_split, frobPartH]
  simp only [List.append_assoc]

theorem plainPreFrobB : Lvm6.RideH1.Q.preFrobItems.all plainB = true := by decide +kernel
theorem plainPreFrobH : ∀ it ∈ Lvm6.RideH1.Q.preFrobItems, plainB it = true :=
  fun it h ↦ List.all_eq_true.mp plainPreFrobB it h

theorem plainFrobEndB : Lvm6.AsmFrob6.frobEndItems.all plainB = true := by decide +kernel
theorem plainFrobEndH : ∀ it ∈ Lvm6.AsmFrob6.frobEndItems, plainB it = true :=
  fun it h ↦ List.all_eq_true.mp plainFrobEndB it h

theorem plainBatchB : ([V.Item.B, .G P17.gRing]).all plainB = true := by decide +kernel
theorem plainBatchH : ∀ it ∈ ([V.Item.B, .G P17.gRing]), plainB it = true :=
  fun it h ↦ List.all_eq_true.mp plainBatchB it h

theorem plainFrobPartB : frobPartH.all plainB = true := by decide +kernel
theorem plainFrobPartH : ∀ it ∈ frobPartH, plainB it = true :=
  fun it h ↦ List.all_eq_true.mp plainFrobPartB it h

theorem plainMidAndBatchH : ∀ it ∈ Lvm6.RideH1.Q.preFrobItems ++ frobPartH, plainB it = true := by
  intro it h
  rcases List.mem_append.mp h with h | h
  · exact plainPreFrobH it h
  · exact plainFrobPartH it h

theorem walkOK_H : walkOK (lvOf P17) (itsOfH P17H) = true := planOfH_P17H.1
theorem streamOk_H : streamOkL6 (planOfH P17H) = true := streamOkP17H

/-! ## Wave 1A segments and opening lanes -/

section SegH

variable (ws : List Word)

set_option hygiene false in
local notation "τH" => decode6 (planOfH P17H) ws
set_option hygiene false in
local notation "πH" => reassemble6 (planOfH P17H) (decode6 (planOfH P17H) ws)

def st0H : AS := (ns0 P17 (aOf τH 1), 2)
def stAtH (pre : List V.Item) : AS := nxt πH P17.levs τH pre (st0H ws)
def segAtH (pre part : List V.Item) : List V.Val := segV πH P17.levs τH part (stAtH ws pre)

theorem stAtH_append (pre part : List V.Item) :
    stAtH ws (pre ++ part) = nxt πH P17.levs τH part (stAtH ws pre) :=
  nxt_append πH P17.levs τH pre part (st0H ws)

def segCH : List V.Val := segAtH ws [] P17.commitPart
def segPreH : List V.Val := segAtH ws P17.commitPart Lvm6.RideH1.Q.preFrobItems
def segFrobEndH : List V.Val := segAtH ws preFrobH Lvm6.AsmFrob6.frobEndItems
def segBatchH : List V.Val := segAtH ws preBatchH [.B, .G P17.gRing]
def segFrobH : List V.Val := segAtH ws preFrobH frobPartH
def segOH : List V.Val := segAtH ws preOH P17.openPart

theorem segFrobH_eq : segFrobH ws = segFrobEndH ws ++ segBatchH ws := by
  unfold segFrobH segFrobEndH segBatchH segAtH frobPartH
  rw [segV_append, ← stAtH_append, ← preBatchH_eq]

/-- `accOfH`'s values are the walk's from `ns0` (without unfolding `sched6H`). -/
theorem accOfH_segV (sh : Shape) (π : ByteArray) (tr : Trace) :
    ((accOfH sh π tr).map (V.NV.val π)).reverse = segV π sh.levs tr (sched6H sh) (ns0 sh (aOf tr 1), 2) := by
  have hclr : clr (ns0 sh (aOf tr 1), 2) = (ns0 sh (aOf tr 1), 2) := rfl
  unfold accOfH segV
  rw [hclr]

/-- **`hsplit` at Wave 1A**: the transcript's values split into commit, preFrob, frobEnd, batchOnly, and open. -/
theorem split_accH :
    ((accOfH P17H πH τH).map (V.NV.val πH)).reverse =
      segCH ws ++ (segPreH ws ++ (segFrobEndH ws ++ (segBatchH ws ++ segOH ws))) := by
  have e0 : ((accOfH P17H πH τH).map (V.NV.val πH)).reverse =
      segV πH P17.levs τH (sched6H P17H) (st0H ws) := accOfH_segV P17H πH τH
  have h1 : nxt πH P17.levs τH P17.commitPart (st0H ws) = stAtH ws P17.commitPart := rfl
  have h2 : nxt πH P17.levs τH Lvm6.RideH1.Q.preFrobItems (stAtH ws P17.commitPart) = stAtH ws preFrobH :=
    (stAtH_append ws _ _).symm
  have h3 : nxt πH P17.levs τH Lvm6.AsmFrob6.frobEndItems (stAtH ws preFrobH) = stAtH ws preBatchH := by
    rw [preBatchH_eq]; exact (stAtH_append ws _ _).symm
  have h4 : nxt πH P17.levs τH [.B, .G P17.gRing] (stAtH ws preBatchH) = stAtH ws preOH :=
    (stAtH_append ws _ _).symm
  rw [e0, sched6H_split, segV_append πH P17.levs τH P17.commitPart,
    segV_append πH P17.levs τH Lvm6.RideH1.Q.preFrobItems,
    segV_append πH P17.levs τH Lvm6.AsmFrob6.frobEndItems,
    segV_append πH P17.levs τH [.B, .G P17.gRing], h1, h2, h3, h4]
  rfl

end SegH

/-- The Wave 1A opening's lanes (memoized base via `planP17H` so kernel checks are instant). -/
noncomputable def aOH : ℕ → ℕ
  | 0 => eLane6 Lvm6.planP17H (2 + V.queriesOf P17H.levs preOH) + 5 + pendL P17H.levs preOH 0
  | j + 1 => (midP j).aEnd (aOH j)

theorem aOH_zero : aOH 0 = aWhirH := by
  unfold aOH aWhirH partLaneH preOH preBatchH
  rw [Lvm6.planOfH_P17H_eq]
  rfl

/-- The Wave 1A opening's slots. -/
noncomputable def layOH : List QC.OEv :=
  (midP 0).lay (aOH 0) ++ ((midP 1).lay (aOH 1) ++ finPD.lay (aOH jF))

/-- The Wave 1A opening's row slots. -/
noncomputable def rowLayOH : List QC.OEv :=
  (midP 0).rowLay (aOH 0) ++ ((midP 1).rowLay (aOH 1) ++ finPD.rowLay (aOH jF))

theorem layEnd_frobEndH (a : ℕ) : layEnd Lvm6.AsmFrob6.frobEndItems a = a + 82 := by
  simp only [Lvm6.AsmFrob6.frobEndItems, rep, List.replicate_succ, List.replicate_zero,
    List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, layEnd]

theorem layEnd_frobPartH (a : ℕ) : layEnd frobPartH a = a + 101 := by
  rw [frobPartH, layEnd_append, layEnd_frobEndH]
  simp only [layEnd]

theorem bl_frobEndH (a : ℕ) : QC.bl (layItems Lvm6.AsmFrob6.frobEndItems a) = QC.Frob6.layFrobEnd6 a := rfl

theorem bl_batchH (b : ℕ) : QC.bl (layItems [.B, .G P17.gRing] b) = QC.Frob6.layBatchOnly6 P17.gRing b := by
  rw [layItems_B_cons]
  simp only [QC.Frob6.layBatchOnly6, QC.bl, List.map_append, List.map_cons, List.map_nil]

/-- `bl (layItems frobPartH a)` equals `QC.Frob6.layFrob6 P17.gRing a`. -/
theorem bl_frobPartH (a : ℕ) : QC.bl (layItems frobPartH a) = QC.Frob6.layFrob6 P17.gRing a := by
  rw [frobPartH, layItems_append, layEnd_frobEndH, QC.bl, List.map_append]
  exact congrArg₂ (· ++ ·) (bl_frobEndH a) (bl_batchH (a + 82))

/-! ## Simulation along `sched6H P17H` -/

section SimH

variable {ws : List Word} (hw : hashedLen6 (planOfH P17H) ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 (planOfH P17H) ws)

set_option hygiene false in
local notation "τH" => decode6 (planOfH P17H) ws
set_option hygiene false in
local notation "πH" => reassemble6 (planOfH P17H) (decode6 (planOfH P17H) ws)

theorem laneW_of_atH {pre : List V.Item} {w : WS6} (h : AtPre pre w) :
    laneW (planOfH P17H) w = partLaneH pre := by
  rw [laneW, partLaneH, h.1, h.2]
  rfl

include hw in
/-- The simulation at the start of `sched6H P17H`. -/
theorem inv0H : Inv (planOfH P17H) ws (lvOf P17) w06 (st0H ws) (its17 (sched6H P17H)) := by
  have hP : 1 < (planOfH P17H).length := by
    rw [planOfH, List.length_cons, List.length_cons]
    exact one_lt_add_one_add_one _
  have hb := contrib_len (P := planOfH P17H) (ws := ws) hw (n := 1) hP (st := 0) (g := 0)
    (len := Lvm6.seedLen P17) rfl
  have hb1 : (bodyTo τH (planOfH P17H) 1).length = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, bodyTo_succ]; rfl
  have hok := walkOK_H
  simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hok
  refine ⟨rfl, le_rfl, ?_, rfl, rfl, hok.1.1, hok.1.2⟩
  show Lvm6.hdrLen P17 = (bodyTo τH (planOfH P17H) (1 + 1)).length + 0
  rw [hb, hb1]
  simp only [Lvm6.seedLen]
  omega

include hw hM hpow in
theorem sim_commitH {R : List It}
    (h : Inv (planOfH P17H) ws (lvOf P17) w06 (st0H ws) (its17 P17.commitPart ++ R)) :
    ∃ w, Inv (planOfH P17H) ws (lvOf P17) w (stAtH ws P17.commitPart) R ∧ AtPre P17.commitPart w := by
  rw [commitPart_eq] at h ⊢
  simp only [its17, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at h
  obtain ⟨i1, -, hi1, hp1⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h
  rw [List.flatMap_singleton] at i1 hi1 hp1
  have h1 : Inv (planOfH P17H) ws (lvOf P17) (walk (lvOf P17) w06 (itOfs (lvOf P17) (.cap 0))).2
      (nxt πH P17.levs τH [.cap 0] (st0H ws))
      (its17 [.B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1] ++ R) := by
    simpa only [its17, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using i1
  obtain ⟨i2, -, -, -, -, hq2, hp2⟩ := simPart (lvOf P17) P17.levs streamOk_H hw hM hpow
    [.B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1]
    (by intro it hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl | rfl <;> rfl) h1
  refine ⟨(walk (lvOf P17) (walk (lvOf P17) w06 (itOfs (lvOf P17) (.cap 0))).2
      (List.flatMap (itOfs (lvOf P17)) [.B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1])).2,
    by rw [stAtH, nxt_cons]; exact i2, ⟨?_, ?_⟩⟩
  · rw [hq2, hi1, queriesOf_cons P17.levs (.cap 0)]
    show 2 + 0 + _ = 2 + (0 + _)
    omega
  · rw [hp2, hp1, lv0, pendL_cons P17.levs (.cap 0)]
    show pendL P17.levs _ ((0 + 32 * 2 ^ (P17.levs.getD 0 default).lv) / 8) =
      pendL P17.levs _ (0 + 4 * 2 ^ (P17.levs.getD 0 default).lv)
    congr 1

include hw hM hpow in
theorem sim_partH {pre part : List V.Item} (hp : ∀ it ∈ part, plainB it = true) {w : WS6} {R : List It}
    (h : Inv (planOfH P17H) ws (lvOf P17) w (stAtH ws pre) (its17 part ++ R)) (ha : AtPre pre w) :
    ∃ w', Inv (planOfH P17H) ws (lvOf P17) w' (stAtH ws (pre ++ part)) R ∧ AtPre (pre ++ part) w' ∧
      EvMatch M (layItems part (partLaneH pre)) ((segAtH ws pre part).map toEv) ∧
      NoRows (segAtH ws pre part) ∧ PowLay M (layItems part (partLaneH pre)) := by
  obtain ⟨i1, e1, n1, p1, -, q1, d1⟩ := simPart (lvOf P17) P17.levs streamOk_H hw hM hpow part hp h
  rw [laneW_of_atH ha] at e1 p1
  refine ⟨(walk (lvOf P17) w (part.flatMap (itOfs (lvOf P17)))).2, by rw [stAtH_append]; exact i1, ⟨?_, ?_⟩,
    e1, n1, p1⟩
  · rw [q1, ha.1, queriesOf_append]; omega
  · rw [d1, ha.2, pendL_append]

include hw hM hpow in
/-- **Items (3) at Wave 1A**: `preFrobItems` matches `layItems preFrobItems aTreeH`, and simulation reaches `frobPartH ++ openPart` at `aFrobH`. -/
theorem split6H :
    (PowLay M (layItems Lvm6.RideH1.Q.preFrobItems aTreeH) ∧ NoRows (segPreH ws) ∧
      EvMatch M (layItems Lvm6.RideH1.Q.preFrobItems aTreeH) ((segPreH ws).map toEv)) ∧
    ∃ w, Inv (planOfH P17H) ws (lvOf P17) w (stAtH ws preFrobH) (its17 (frobPartH ++ P17.openPart)) ∧
      laneW (planOfH P17H) w = aFrobH := by
  have h0 := inv0H hw
  have es : its17 (sched6H P17H) = its17 P17.commitPart ++
      (its17 Lvm6.RideH1.Q.preFrobItems ++ its17 (frobPartH ++ P17.openPart)) := by
    rw [sched6H_frobSplit]
    simp only [its17, List.flatMap_append]
  rw [es] at h0
  obtain ⟨w1, i1, a1⟩ := sim_commitH hw hM hpow h0
  obtain ⟨w2, i2, a2, eP, nP, pP⟩ := sim_partH hw hM hpow (pre := P17.commitPart) plainPreFrobH i1 a1
  exact ⟨⟨pP, nP, eP⟩, w2, i2, laneW_of_atH a2⟩

include hw hM hpow in
/-- **Item (2) at Wave 1A**: the commitment phase returns on its segment. -/
theorem hc6H : ∃ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) := by
  have h0 := inv0H hw
  rw [sched6H_frobSplit, its17, List.flatMap_append, commitPart_eq] at h0
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil] at h0
  obtain ⟨i1, -, -, -⟩ := sim_cap (lvOf P17) P17.levs 0 cap0 h0
  obtain ⟨⟨h2, -, -, -, hdrop, -, -⟩, -⟩ := sim_B (lvOf P17) P17.levs streamOk_H hw hM i1
  rw [walk_G_append] at hdrop
  obtain ⟨hn, hg⟩ := getD_of_drop hdrop
  have hpo := powOK6_of_lanes streamOk_H hw hpow _ hn _ _ (by rw [hg])
  have hp : LeanVM.Protocol.Verifier.powOK (P17.lvl 0).gOod (Lvm.FS.chalOf (aOf τH
      (nxt πH P17.levs τH [.B] (nxt πH P17.levs τH [.cap 0] (st0H ws))).2)) := by
    rw [h2]
    have := pw_of_powOK (by decide) hpo
    simp only [V.pw, decide_eq_true_eq, Lvm.VEq.answerBits_eq] at this
    exact this
  have hD : ∀ (t : AS) (k : ℕ), (List.range k).map (fun j ↦ V.NV.val πH (.draw (aOf τH (t.2 + j)))) =
      ((List.range k).map fun j ↦ Lvm.FS.chalOf (aOf τH (t.2 + j))).map V.Val.c := fun t k ↦ by
    rw [List.map_map]; rfl
  refine commit_after P17H _ hp ?_
  rw [show segCH ws = segV πH P17.levs τH P17.commitPart (st0H ws) from rfl, commitPart_eq,
    segV_cons πH P17.levs τH (.cap 0), segV_cons πH P17.levs τH .B,
    segV_cons πH P17.levs τH (.G _), segV_cons πH P17.levs τH (.D _), (item_cap πH P17.levs τH 0 _).1,
    (item_B πH P17.levs τH _).1, (item_G πH P17.levs τH _ _).1, (item_D πH P17.levs τH _ _).1,
    (item_E πH P17.levs τH _ _).1, hD]
  exact ⟨_, _, _, _, rfl⟩

include hw hM hpow in
/-- **Wave 1A `frobEnd6` and `batchOnly6` slot facts** (separately on `segFrobEndH` and `segBatchH`). -/
theorem frob_parts_slotsH :
    (QC.PowLayO M (QC.Frob6.layFrobEnd6 aFrobH) ∧ NoRows (segFrobEndH ws) ∧
      QC.OEvMatch M (QC.Frob6.layFrobEnd6 aFrobH) ((segFrobEndH ws).map toEv)) ∧
    (QC.PowLayO M (QC.Frob6.layBatchOnly6 P17.gRing aBatchH) ∧ NoRows (segBatchH ws) ∧
      QC.OEvMatch M (QC.Frob6.layBatchOnly6 P17.gRing aBatchH) ((segBatchH ws).map toEv)) := by
  have h0 := inv0H hw
  have es : its17 (sched6H P17H) = its17 P17.commitPart ++ (its17 Lvm6.RideH1.Q.preFrobItems ++
      (its17 Lvm6.AsmFrob6.frobEndItems ++ (its17 [.B, .G P17.gRing] ++ its17 P17.openPart))) := by
    rw [sched6H_split]
    simp only [its17, List.flatMap_append]
  rw [es] at h0
  obtain ⟨w1, i1, a1⟩ := sim_commitH hw hM hpow h0
  obtain ⟨w2, i2, a2, -, -, -⟩ := sim_partH hw hM hpow (pre := P17.commitPart) plainPreFrobH i1 a1
  obtain ⟨w3, i3, a3, eF, nF, pF⟩ := sim_partH hw hM hpow (pre := preFrobH) plainFrobEndH i2 a2
  rw [← preBatchH_eq] at i3 a3
  obtain ⟨-, -, -, eB, nB, pB⟩ := sim_partH hw hM hpow (pre := preBatchH) plainBatchH i3 a3
  refine ⟨⟨?_, nF, ?_⟩, ⟨?_, nB, ?_⟩⟩
  · rw [← bl_frobEndH]; exact QC.powLayO_bl.mpr pF
  · rw [← bl_frobEndH]; exact QC.oevMatch_bl.mpr eF
  · rw [← bl_batchH]; exact QC.powLayO_bl.mpr pB
  · rw [← bl_batchH]; exact QC.oevMatch_bl.mpr eB

include hw hM hpow in
/-- **Wave 1A combined `FROB6` + `batchOnly6` slot facts** (at `layFrob6 P17.gRing aFrobH`). -/
theorem frob_slotsH : QC.PowLayO M (QC.Frob6.layFrob6 P17.gRing aFrobH) ∧ NoRows (segFrobH ws) ∧
    QC.OEvMatch M (QC.Frob6.layFrob6 P17.gRing aFrobH) ((segFrobH ws).map toEv) := by
  obtain ⟨-, w, hI, hL⟩ := split6H hw hM hpow
  rw [its17, List.flatMap_append] at hI
  obtain ⟨-, e1, n1, p1, -, -, -⟩ := simPart (lvOf P17) P17.levs streamOk_H hw hM hpow frobPartH plainFrobPartH hI
  rw [hL] at e1 p1
  rw [← bl_frobPartH aFrobH]
  exact ⟨QC.powLayO_bl.mpr p1, n1, QC.oevMatch_bl.mpr e1⟩

include hw hM hpow in
/-- **The Wave 1A opening's slot facts** (at `rowLayOH`). -/
theorem open_slots_rowH : QC.PowLayO M rowLayOH ∧ QC.OEvMatch M rowLayOH ((segOH ws).map toEv) := by
  obtain ⟨-, w, hI, hL⟩ := split6H hw hM hpow
  rw [its17, List.flatMap_append] at hI
  obtain ⟨⟨I0, -, -⟩, l0⟩ := simO_plain streamOk_H hw hM hpow (L := P17.levs) (M := M) frobPartH plainFrobPartH hI
  rw [hL, layEnd_frobPartH, ← aWhirH_eq, ← aOH_zero] at l0
  have hst : nxt πH P17.levs τH frobPartH (stAtH ws preFrobH) = stAtH ws preOH := by
    rw [preOH_eq]; exact (stAtH_append ws preFrobH frobPartH).symm
  rw [hst] at I0
  have hop : P17.openPart = (midP 0).items ++ ((midP 1).items ++ finPD.items) := by
    rw [openPart_eq, levelPart_mid 0 (by decide), levelPart_mid 1 (by decide),
      show (2 : ℕ) = jF from rfl, levelPart_finD]
  rw [hop] at I0
  simp only [List.flatMap_append] at I0
  have hpreO : preOH = P17.commitPart ++ (Lvm6.RideH1.Q.preFrobItems ++ frobPartH) := by
    simp only [preOH_eq, preFrobH, List.append_assoc]
  have c0 : ((stAtH ws preOH).1.caps.map (·.2)) =
      [((P17.levs.getD 0 default).ht, (P17.levs.getD 0 default).wd)] := by
    rw [stAtH, walk_capsSh, hpreO, List.flatMap_append, capsSh_plain plainMidAndBatchH, commitPart_eq]
    rfl
  obtain ⟨w1, T0, a1, c1⟩ := simO_mid streamOk_H hw hM hpow (midP 0) (midOk 0 (by decide)) I0 (by rw [c0]; rfl)
  obtain ⟨w2, T1, a2, c2⟩ := simO_mid streamOk_H hw hM hpow (midP 1) (midOk 1 (by decide)) T0.1
    (by rw [c1, c0]; rfl)
  obtain ⟨w3, T2⟩ := simO_fin streamOk_H hw hM hpow finPD finOk (R := []) (inv_app_nil T1.1)
    (by rw [c2, c1, c0]; rfl)
  have T0' := simO_R (R' := ((midP 1).items ++ finPD.items).flatMap
    (itOfs (lvOf P17)) ++ []) (by simp only [List.flatMap_append, List.append_nil]) T0
  have T := simO_append T0' (simO_append (simO_app_nil T1) T2)
  rw [← l0] at T a1
  rw [a1, show (midP 0).aEnd (aOH 0) = aOH 1 from rfl] at T a2
  rw [a2, show (midP 1).aEnd (aOH 1) = aOH jF from rfl] at T
  obtain ⟨-, e, p⟩ := T
  refine ⟨p, ?_⟩
  unfold segOH segAtH
  rw [hop]
  exact e

end SimH

/-- **`RowsF` of the Wave 1A openings**: V1's opening values carry `FDep` of the values before them. -/
theorem rowsF_segOH (ws : List Word) : RowsF FDep [] (segOH ws) := by
  have hpreO : preOH = P17.commitPart ++ (Lvm6.RideH1.Q.preFrobItems ++ frobPartH) := by
    simp only [preOH_eq, preFrobH, List.append_assoc]
  have hc0 : (stAtH ws preOH).1.caps.length = 1 := by
    rw [stAtH, walk_caps, hpreO, List.map_append, List.sum_append, capsSum_plain plainMidAndBatchH,
      commitPart_eq]
    rfl
  unfold segOH segAtH
  generalize hπ : reassemble6 (planOfH P17H) (decode6 (planOfH P17H) ws) = π
  generalize htr : decode6 (planOfH P17H) ws = tr at hπ
  generalize stAtH ws preOH = s at hc0 ⊢
  rw [openPart_eq, segV_append π P17.levs tr (P17.levelPart 0), segV_append π P17.levs tr (P17.levelPart 1)]
  obtain ⟨r0, q0, c0⟩ := SplitAt.rowsF_mid π tr (j := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lev0 posAt0 s [] rfl hc0
  have e1 : qcount ([] ++ (segV π P17.levs tr (P17.levelPart 0) s).map toEv) = 1 := by
    rw [List.nil_append, q0]
  obtain ⟨r1, q1, c1⟩ := SplitAt.rowsF_mid π tr (j := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lev1 posAt1 _ _ e1 c0
  have e2 := qcount_append ([] ++ (segV π P17.levs tr (P17.levelPart 0) s).map toEv)
    ((segV π P17.levs tr (P17.levelPart 1) (nxt π P17.levs tr (P17.levelPart 0) s)).map toEv)
  rw [e1, q1] at e2
  have r2 := SplitAt.rowsF_fin π tr _ _ e2 c1
  exact rowsF_append r0 (rowsF_append r1 r2)

end Lvm6.Node.Split
