-- Pure-Leaf_16 (`P17L`, version `0x04`) end-to-end assembly:
-- 4-segment stream split, canonical row-major HARs (`ringPhaseLeafHar`, `levelHarWCanon`, `finHarCanon`),
-- `BITS`/`PoW`/`ReaddOk` extraction, `decAt_leaf`, and `copyAcc_VLeaf` (no `pB`, no `AccOkE`, no `K_2`).
import Lvm6LeafLink
import Lvm6NodeSplitOpen
import Lvm6NodeFinC
import Lvm6NodeFinZ
import Lvm6NodeFinS
import Lvm6NodeWFin
import Lvm6NodeTail
import Lvm6NodeTailO
import Lvm6NodeWire

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Leaf.Asm

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.T Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink Lvm.Bits Lvm.BitsTab Lvm.KG
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Split Lvm6.Node.Fin Lvm6.Node.Asm
open Lvm6.Leaf.Dep Lvm6.Leaf
open Lvm6.Ty (L6 TInst6 TGoodE)
open Multiproof.SmallCaps (oldOpenRows)

/-! ## 1. Four-segment split and static lane geometry for `P17L` -/

/-- Driver state at the start of `sched6L P17L`. -/
def st0L (ws : List Word) : AS := (ns0 P17L (aOf (decode6 PL ws) 1), 2)

/-- Driver state after `pre` on `P17L`. -/
def stAtL (ws : List Word) (pre : List V.Item) : AS :=
  nxt (reassemble6 PL (decode6 PL ws)) P17L.levs (decode6 PL ws) pre (st0L ws)

/-- Transcript values emitted by `part` after `pre` on `P17L`. -/
def segAtL (ws : List Word) (pre part : List V.Item) : List V.Val :=
  segV (reassemble6 PL (decode6 PL ws)) P17L.levs (decode6 PL ws) part (stAtL ws pre)

def preTL : List V.Item := P17L.commitPart
def preRL : List V.Item := preTL ++ P17L.treePart
def preOL : List V.Item := preRL ++ ringPartL P17L

def segCL (ws : List Word) : List V.Val := segAtL ws [] P17L.commitPart
def segTL (ws : List Word) : List V.Val := segAtL ws preTL P17L.treePart
def segRL (ws : List Word) : List V.Val := segAtL ws preRL (ringPartL P17L)
def segOL (ws : List Word) : List V.Val := segAtL ws preOL P17L.openPart

theorem stAtL_append (ws : List Word) (pre part : List V.Item) :
    stAtL ws (pre ++ part) = nxt (reassemble6 PL (decode6 PL ws)) P17L.levs (decode6 PL ws) part (stAtL ws pre) :=
  nxt_append _ _ _ pre part _

theorem accOfL_segV_gen (sh : Lvm6.Shape) (π : ByteArray) (tr : Trace) :
    ((accOfLGen sh π tr).map (V.NV.val π)).reverse = segV π sh.levs tr (sched6L sh) (ns0 sh (aOf tr 1), 2) := rfl

theorem split_accL (ws : List Word) :
    ((accOfL (reassemble6 PL (decode6 PL ws)) (decode6 PL ws)).map (V.NV.val (reassemble6 PL (decode6 PL ws)))).reverse =
      segCL ws ++ (segTL ws ++ (segRL ws ++ segOL ws)) := by
  set πL := reassemble6 PL (decode6 PL ws)
  set τL := decode6 PL ws
  have e0 : ((accOfL πL τL).map (V.NV.val πL)).reverse = segV πL P17L.levs τL (sched6L P17L) (stAtL ws []) :=
    accOfL_segV_gen P17L πL τL
  have hT : nxt πL P17L.levs τL P17L.commitPart (stAtL ws []) = stAtL ws preTL := by rw [← stAtL_append]; rfl
  have hR : nxt πL P17L.levs τL P17L.treePart (stAtL ws preTL) = stAtL ws preRL := (stAtL_append ws preTL _).symm
  have hO : nxt πL P17L.levs τL (ringPartL P17L) (stAtL ws preRL) = stAtL ws preOL := (stAtL_append ws preRL _).symm
  have es : sched6L P17L = P17L.commitPart ++ (P17L.treePart ++ (ringPartL P17L ++ P17L.openPart)) := by
    simp only [sched6L, List.append_assoc]
  rw [e0, es, segV_append πL P17L.levs τL P17L.commitPart, segV_append πL P17L.levs τL P17L.treePart,
    segV_append πL P17L.levs τL (ringPartL P17L), hT, hR, hO]
  rfl

/-- Stream lane of the first item after `pre` in `sched6L P17L`. -/
def partLaneL (pre : List V.Item) : ℕ :=
  eLane6 PL (2 + V.queriesOf P17L.levs pre) + 5 + pendL P17L.levs pre 0

def aRingL : ℕ := partLaneL preRL

def midPL0 : MidP where
  j := 0
  g := (P17L.lvl 0).gFold
  ℓ := (P17L.lvl 0).fold
  ko := P17L.nu 1 - 1
  kq := (lvOf P17L 0).d - 1
  t := (lvOf P17L 0).t
  gO := (P17L.lvl 1).gOod
  gQ := (P17L.lvl 0).gQuery
  ht := (P17L.levs.getD 1 default).ht
  wd := (P17L.levs.getD 1 default).wd
  lvN := (P17L.lvl 1).lv
  wdI := 64
  lev := P17L.lvl 0

def finPL : FinP where
  j := 1
  g := (P17L.lvl 1).gFold
  ℓ := (P17L.lvl 1).fold
  nf := P17L.finalLen
  kq := (lvOf P17L 1).d - 1
  t := (lvOf P17L 1).t
  gq := (P17L.lvl 1).gQuery
  gT := P17L.gr.tail
  κ := P17L.tail
  wdI := 128
  lev := P17L.lvl 1

def aOL0 : ℕ := layEnd (ringPartL P17L) aRingL
def aOL1 : ℕ := midPL0.aEnd aOL0

def rowLayOL : List QC.OEv := midPL0.rowLay aOL0 ++ finPL.rowLay aOL1

/-- Every grind in `PL` is at most 64 bits. -/
def powG64BL : Bool := PL.all fun e ↦ match e.k with
  | .fs _ g => decide (g ≤ 64)
  | _ => true

def staticLeafCheckB : Bool :=
  decide (aTreeL = partLaneL preTL) &&
  decide (inpDL.aRing = aRingL) &&
  decide (inpDL.aLev = [aOL0, aOL1]) &&
  decide (inpDL.z0 = (List.range 21).map (QC.ansAt (partLaneL [.cap 0, .B]))) &&
  decide (inpDL.y0 = [ld2 (partLaneL [.cap 0, .B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1)])]) &&
  decide (P17L.treePart = treeItems 18) &&
  P17L.treePart.all plainB &&
  decide (P17L.openPart = midPL0.items ++ finPL.items) &&
  powG64BL &&
  opensP17L.all (fun o ↦ decide (0 < o.per))

theorem staticLeafCheckB_true : staticLeafCheckB = true := by decide +kernel

theorem aTreeL_eq : aTreeL = partLaneL preTL := by
  have h := staticLeafCheckB_true
  simp only [staticLeafCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1

theorem aRingL_eq : inpDL.aRing = aRingL := by
  have h := staticLeafCheckB_true
  simp only [staticLeafCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.2

theorem aLevL_eq : inpDL.aLev = [aOL0, aOL1] := by
  have h := staticLeafCheckB_true
  simp only [staticLeafCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.2

theorem z0L_eq : inpDL.z0 = (List.range 21).map (QC.ansAt (partLaneL [.cap 0, .B])) := by
  have h := staticLeafCheckB_true
  simp only [staticLeafCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.2

theorem y0L_eq : inpDL.y0 = [ld2 (partLaneL [.cap 0, .B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1)])] := by
  have h := staticLeafCheckB_true
  simp only [staticLeafCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.2

theorem treePartL_eq : P17L.treePart = treeItems 18 := by
  have h := staticLeafCheckB_true
  simp only [staticLeafCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.2

theorem plainL_tree : P17L.treePart.all plainB = true := by
  have h := staticLeafCheckB_true
  simp only [staticLeafCheckB, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem openPartL_eq : P17L.openPart = midPL0.items ++ finPL.items := by
  have h := staticLeafCheckB_true
  simp only [staticLeafCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

theorem powG64BL_true : powG64BL = true := by
  have h := staticLeafCheckB_true
  simp only [staticLeafCheckB, Bool.and_eq_true] at h
  exact h.1.2

theorem opensPerL_true : opensP17L.all (fun o ↦ decide (0 < o.per)) = true := by
  have h := staticLeafCheckB_true
  simp only [staticLeafCheckB, Bool.and_eq_true] at h
  exact h.2

theorem midOkL0 : MidOk P17L.levs (lvOf P17L) midPL0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem finOkL : FinOk P17L.levs (lvOf P17L) finPL :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

theorem commitPartL_eq : P17L.commitPart = [.cap 0, .B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1), .E 1] := rfl
theorem ringPartL_eq : ringPartL P17L = [.B, .G 12, .D 16] := rfl

def layRingLeaf (a : ℕ) : List QC.OEv := QC.bl (layItems (ringPartL P17L) a)

/-! ## 2. Stream simulation, slot facts, claim 0, and `FDepLeaf` for `P17L` -/

abbrev itsL (part : List V.Item) : List It := part.flatMap (itOfs (lvOf P17L))

def AtPreL (pre : List V.Item) (w : WS6) : Prop :=
  w.i = 2 + V.queriesOf P17L.levs pre ∧ w.pend / 8 = pendL P17L.levs pre 0

theorem laneW_of_atL {pre : List V.Item} {w : WS6} (h : AtPreL pre w) : laneW PL w = partLaneL pre := by
  rw [laneW, partLaneL, h.1, h.2]

theorem cap0L : V.capOfL P17L.levs (P17L.levs.getD 0 default).ht (P17L.levs.getD 0 default).wd = (lvOf P17L 0).lv := by
  have h := Lvm6.Q.simOK_P17L
  simp only [Lvm6.Q.simOKL, Bool.and_eq_true] at h
  exact (levOK_get h.1.2 (i := 0) (by decide)).2.1

theorem lv0L : (lvOf P17L 0).lv = (P17L.levs.getD 0 default).lv := rfl

section SimL

variable {ws : List Word} (hw : hashedLen6 PL ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 PL ws)

include hw in
theorem inv0L : Inv PL ws (lvOf P17L) w06 (st0L ws) (itsL (sched6L P17L)) := by
  have hP : 1 < PL.length := by have := PL_len2; omega
  have hb := contrib_len (P := PL) (ws := ws) hw (n := 1) hP (st := 0) (g := 0) (len := Lvm6.seedLen P17L) PL_get1
  have hb1 : (bodyTo (decode6 PL ws) PL 1).length = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Lvm6.Node.bodyTo_succ, PL_get0]; rfl
  have hok := Lvm6.Q.simOK_P17L
  simp only [Lvm6.Q.simOKL, walkOK, Bool.and_eq_true, beq_iff_eq] at hok
  refine ⟨rfl, le_rfl, ?_, rfl, rfl, hok.1.1.1.1.1, hok.1.1.1.1.2⟩
  show Lvm6.hdrLen P17L = (bodyTo (decode6 PL ws) PL (1 + 1)).length + 0
  rw [hb, hb1]
  simp only [Lvm6.seedLen]
  omega

include hw hM hpow in
theorem sim_commitL {R : List It} (h : Inv PL ws (lvOf P17L) w06 (st0L ws) (itsL P17L.commitPart ++ R)) :
    ∃ w, Inv PL ws (lvOf P17L) w (stAtL ws P17L.commitPart) R ∧ AtPreL P17L.commitPart w := by
  rw [commitPartL_eq] at h ⊢
  simp only [itsL, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at h
  obtain ⟨i1, -, hi1, hp1⟩ := sim_cap (lvOf P17L) P17L.levs 0 cap0L h
  rw [List.flatMap_singleton] at i1 hi1 hp1
  have h1 : Inv PL ws (lvOf P17L) (walk (lvOf P17L) w06 (itOfs (lvOf P17L) (.cap 0))).2
      (nxt (reassemble6 PL (decode6 PL ws)) P17L.levs (decode6 PL ws) [.cap 0] (st0L ws))
      (itsL [.B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1), .E 1] ++ R) := by
    simpa only [itsL, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using i1
  obtain ⟨i2, -, -, -, -, q2, d2⟩ := simPart (lvOf P17L) P17L.levs streamOkP17L hw hM hpow _
    (by intro it hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl | rfl <;> rfl) h1
  refine ⟨(walk (lvOf P17L) (walk (lvOf P17L) w06 (itOfs (lvOf P17L) (.cap 0))).2
    ([V.Item.B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1), .E 1].flatMap (itOfs (lvOf P17L)))).2, ?_, ?_, ?_⟩
  · rw [stAtL, nxt_cons]; exact i2
  · rw [q2, hi1, queriesOf_cons P17L.levs (.cap 0)]
    show 2 + _ = 2 + (0 + _); rw [Nat.zero_add]
  · rw [d2, hp1, pendL_cons P17L.levs (.cap 0), lv0L]; congr 1

include hw hM hpow in
theorem sim_partL {pre part : List V.Item} (hp : ∀ it ∈ part, plainB it = true) {w : WS6} {R : List It}
    (h : Inv PL ws (lvOf P17L) w (stAtL ws pre) (itsL part ++ R)) (ha : AtPreL pre w) :
    ∃ w', Inv PL ws (lvOf P17L) w' (stAtL ws (pre ++ part)) R ∧ AtPreL (pre ++ part) w' ∧
      EvMatch M (layItems part (partLaneL pre)) ((segAtL ws pre part).map toEv) ∧ NoRows (segAtL ws pre part) ∧
      PowLay M (layItems part (partLaneL pre)) := by
  obtain ⟨i1, e1, n1, p1, -, q1, d1⟩ := simPart (lvOf P17L) P17L.levs streamOkP17L hw hM hpow part hp h
  rw [laneW_of_atL ha] at e1 p1
  refine ⟨(walk (lvOf P17L) w (part.flatMap (itOfs (lvOf P17L)))).2, by rw [stAtL_append]; exact i1, ⟨?_, ?_⟩,
    e1, n1, p1⟩
  · rw [q1, ha.1, queriesOf_append]; omega
  · rw [d1, ha.2, pendL_append]

include hw hM hpow in
theorem splitL :
    (PowLay M (layItems (treeItems 18) aTreeL) ∧ NoRows (segTL ws) ∧
      EvMatch M (layItems (treeItems 18) aTreeL) ((segTL ws).map toEv)) ∧
    ∃ w, Inv PL ws (lvOf P17L) w (stAtL ws preRL) (itsL (ringPartL P17L ++ P17L.openPart)) ∧ laneW PL w = aRingL := by
  have h0 := inv0L hw
  have es : itsL (sched6L P17L) = itsL P17L.commitPart ++ (itsL P17L.treePart ++ itsL (ringPartL P17L ++ P17L.openPart)) := by
    simp only [itsL, sched6L, List.flatMap_append, List.append_assoc]
  rw [es] at h0
  obtain ⟨w1, i1, a1⟩ := sim_commitL hw hM hpow h0
  obtain ⟨w2, i2, a2, eT, nT, pT⟩ := sim_partL hw hM hpow (pre := preTL)
    (fun it hit ↦ List.all_eq_true.mp plainL_tree it hit) i1 a1
  refine ⟨⟨?_, nT, ?_⟩, w2, i2, laneW_of_atL a2⟩
  · rw [aTreeL_eq, ← treePartL_eq]; exact pT
  · rw [aTreeL_eq, ← treePartL_eq]; exact eT

include hw hM hpow in
theorem ring_slotsL :
    QC.PowLayO M (layRingLeaf aRingL) ∧ NoRows (segRL ws) ∧
      QC.OEvMatch M (layRingLeaf aRingL) ((segRL ws).map toEv) := by
  obtain ⟨-, w, hI, hL⟩ := splitL hw hM hpow
  rw [itsL, List.flatMap_append] at hI
  obtain ⟨-, e1, n1, p1, -, -, -⟩ := simPart (lvOf P17L) P17L.levs streamOkP17L hw hM hpow (ringPartL P17L)
    (by intro it hit; rw [ringPartL_eq] at hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl <;> rfl) hI
  rw [hL] at e1 p1
  exact ⟨powLayO_bl p1, n1, oevMatch_bl e1⟩

include hw hM hpow in
theorem open_slotsL : QC.PowLayO M rowLayOL ∧ QC.OEvMatch M rowLayOL ((segOL ws).map toEv) := by
  have hS := streamOkP17L
  obtain ⟨-, w, hI, hL⟩ := splitL hw hM hpow
  rw [itsL, List.flatMap_append] at hI
  obtain ⟨⟨I0, -, -⟩, l0⟩ := simO_plain hS hw hM hpow (L := P17L.levs) (M := M) (ringPartL P17L)
    (by intro it hit; rw [ringPartL_eq] at hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl <;> rfl) hI
  rw [hL] at l0
  have hst : nxt (reassemble6 PL (decode6 PL ws)) P17L.levs (decode6 PL ws) (ringPartL P17L) (stAtL ws preRL) =
      stAtL ws preOL := (stAtL_append ws preRL _).symm
  rw [hst] at I0
  rw [openPartL_eq] at I0
  simp only [List.flatMap_append] at I0
  have c0 : ((stAtL ws preOL).1.caps.map (·.2)) = [((P17L.levs.getD 0 default).ht, (P17L.levs.getD 0 default).wd)] := by
    rw [stAtL, walk_capsSh]
    have hp : ∀ it ∈ P17L.treePart ++ ringPartL P17L, plainB it = true := by
      intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · exact List.all_eq_true.mp plainL_tree it hit
      · rw [ringPartL_eq] at hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl <;> rfl
    have e : preOL = P17L.commitPart ++ (P17L.treePart ++ ringPartL P17L) := by
      simp only [preOL, preRL, preTL, List.append_assoc]
    rw [e, List.flatMap_append, capsSh_plain hp, commitPartL_eq]; rfl
  obtain ⟨w1, T0, a1, c1⟩ := simO_mid hS hw hM hpow midPL0 midOkL0 I0 (by rw [c0]; rfl)
  obtain ⟨w2, T1⟩ := simO_fin hS hw hM hpow finPL finOkL (R := []) (inv_app_nil T0.1) (by rw [c1, c0]; rfl)
  have T0' := simO_R (R' := finPL.items.flatMap (itOfs (lvOf P17L)) ++ []) (by simp) T0
  have T := simO_append T0' T1
  rw [← l0] at T a1
  rw [show layEnd (ringPartL P17L) aRingL = aOL0 from rfl] at T a1
  rw [a1, show midPL0.aEnd aOL0 = aOL1 from rfl] at T
  obtain ⟨-, e, p⟩ := T
  refine ⟨p, ?_⟩
  unfold segOL segAtL
  rw [openPartL_eq]
  exact e

include hw hM hpow in
theorem commitL_ret_and_claim0 :
    ∃ c0, afterV commitLeaf (segCL ws) = some (.ret c0) ∧
      (∀ X, eqPt (inpDL.z0.map (ev2 M)) X = c0.1 X) ∧ [c0.2] = inpDL.y0.map (ev2 M) := by
  set πL := reassemble6 PL (decode6 PL ws)
  set τL := decode6 PL ws
  have t1 : nxt πL P17L.levs τL [.cap 0] (stAtL ws []) = stAtL ws [.cap 0] := (stAtL_append ws [] [.cap 0]).symm
  have t2 : nxt πL P17L.levs τL [.B] (stAtL ws [.cap 0]) = stAtL ws [.cap 0, .B] :=
    (stAtL_append ws [.cap 0] [.B]).symm
  have t3 : nxt πL P17L.levs τL [.G (P17L.lvl 0).gOod, .D (P17L.M - 1)] (stAtL ws [.cap 0, .B]) =
      stAtL ws [.cap 0, .B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1)] :=
    (stAtL_append ws [.cap 0, .B] [.G (P17L.lvl 0).gOod, .D (P17L.M - 1)]).symm
  have eS : segCL ws = segV πL P17L.levs τL [.cap 0] (stAtL ws []) ++
      (segV πL P17L.levs τL [.B] (stAtL ws [.cap 0]) ++
        (segV πL P17L.levs τL [.G (P17L.lvl 0).gOod, .D (P17L.M - 1)] (stAtL ws [.cap 0, .B]) ++
          segV πL P17L.levs τL [.E 1] (stAtL ws [.cap 0, .B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1)]))) := by
    rw [show segCL ws = segV πL P17L.levs τL ([.cap 0] ++ ([.B] ++ ([.G (P17L.lvl 0).gOod, .D (P17L.M - 1)] ++
      [.E 1]))) (stAtL ws []) by rw [segCL, segAtL, commitPartL_eq]; rfl]
    rw [segV_append, segV_append, segV_append, t1, t2, t3]
  have v3 : segV πL P17L.levs τL [.G (P17L.lvl 0).gOod, .D (P17L.M - 1)] (stAtL ws [.cap 0, .B]) =
      [V.NV.val πL (.rd (stAtL ws [.cap 0, .B]).1.off 8), V.NV.val πL (.draw (aOf τL (stAtL ws [.cap 0, .B]).2))] ++
        (List.range (P17L.M - 1)).map (fun j ↦ V.NV.val πL (.draw (aOf τL ((stAtL ws [.cap 0, .B]).2 + 1 + j)))) := by
    rw [segV_cons, (item_G πL P17L.levs τL _ (stAtL ws [.cap 0, .B])).1, (item_D πL P17L.levs τL _ _).1,
      (item_G πL P17L.levs τL _ (stAtL ws [.cap 0, .B])).2.2]
  have v4 : segV πL P17L.levs τL [.E 1] (stAtL ws [.cap 0, .B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1)]) =
      [V.NV.val πL (.rd (stAtL ws [.cap 0, .B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1)]).1.off 16)] := by
    rw [(item_E πL P17L.levs τL 1 _).1]; rfl
  obtain ⟨n', hn'⟩ : ∃ e : E, V.NV.val πL (.rd (stAtL ws [.cap 0, .B]).1.off 8) = .e e := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ e : E, V.NV.val πL (.rd (stAtL ws [.cap 0, .B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1)]).1.off 16) = .e e := ⟨_, rfl⟩
  have h0' : Inv PL ws (lvOf P17L) w06 (st0L ws) (itOfs (lvOf P17L) (.cap 0) ++ (itsL [.B] ++
      (itsL [.G (P17L.lvl 0).gOod, .D (P17L.M - 1)] ++ (itsL [.E 1] ++
        itsL (P17L.treePart ++ (ringPartL P17L ++ P17L.openPart)))))) := by
    have h0 := inv0L hw
    have es : sched6L P17L = [.cap 0] ++ ([.B] ++ ([.G (P17L.lvl 0).gOod, .D (P17L.M - 1)] ++ ([.E 1] ++
        (P17L.treePart ++ (ringPartL P17L ++ P17L.openPart))))) := by
      rw [show sched6L P17L = P17L.commitPart ++ (P17L.treePart ++ (ringPartL P17L ++ P17L.openPart)) by
          simp only [sched6L, List.append_assoc], commitPartL_eq]; rfl
    rw [es] at h0
    simpa only [itsL, List.flatMap_append, List.flatMap_singleton] using h0
  obtain ⟨i1, -, hi1, hp1⟩ := sim_cap (lvOf P17L) P17L.levs 0 cap0L h0'
  have hp : LeanVM.Protocol.Verifier.powOK (P17L.lvl 0).gOod (Lvm.FS.chalOf (aOf τL (stAtL ws [.cap 0, .B]).2)) := by
    have i1' : Inv PL ws (lvOf P17L) (walk (lvOf P17L) w06 (itOfs (lvOf P17L) (.cap 0))).2
        (nxt πL P17L.levs τL [.cap 0] (st0L ws))
        (itOfs (lvOf P17L) .B ++ (itOfs (lvOf P17L) (.G (P17L.lvl 0).gOod) ++
          (itOfs (lvOf P17L) (.D (P17L.M - 1)) ++ (itsL [.E 1] ++
            itsL (P17L.treePart ++ (ringPartL P17L ++ P17L.openPart)))))) := by
      simpa only [itsL, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using i1
    obtain ⟨⟨h2, -, -, -, hdrop, -, -⟩, -⟩ := sim_B (lvOf P17L) P17L.levs streamOkP17L hw hM i1'
    rw [walk_G_append] at hdrop
    change PL.drop _ = _ at hdrop
    obtain ⟨hn, hg⟩ := getD_of_drop hdrop
    have hpo := powOK6_of_lanes streamOkP17L hw hpow _ hn _ _ (by rw [hg])
    rw [show stAtL ws [.cap 0, .B] = nxt πL P17L.levs τL [.B] (nxt πL P17L.levs τL [.cap 0] (st0L ws)) from
      nxt_cons πL P17L.levs τL (.cap 0) [.B] (st0L ws), h2]
    have := pw_of_powOK (by decide) hpo
    simp only [V.pw, decide_eq_true_eq, Lvm.VEq.answerBits_eq] at this
    exact this
  have hret := commit_ret P17L (Lvm.FS.chalOf (aOf τL (stAtL ws [.cap 0]).2)) n'
    (Lvm.FS.chalOf (aOf τL (stAtL ws [.cap 0, .B]).2)) y'
    (fun j ↦ Lvm.FS.chalOf (aOf τL ((stAtL ws [.cap 0, .B]).2 + 1 + j))) hp
  have eL : segCL ws = [.cap (P17L.levs.getD 0 default).ht (P17L.levs.getD 0 default).wd] ++
      ([.c (Lvm.FS.chalOf (aOf τL (stAtL ws [.cap 0]).2))] ++ ([.e n', .c (Lvm.FS.chalOf (aOf τL (stAtL ws [.cap 0, .B]).2))] ++
        (((List.range (P17L.M - 1)).map fun j ↦ Lvm.FS.chalOf (aOf τL ((stAtL ws [.cap 0, .B]).2 + 1 + j))).map V.Val.c ++ [.e y']))) := by
    rw [eS, (item_cap πL P17L.levs τL 0 _).1, (item_B πL P17L.levs τL _).1, v3, v4, hn', hy', List.map_map]
    simp only [List.cons_append, List.nil_append, List.append_assoc]; rfl
  have a1 : AtPreL [.cap 0] (walk (lvOf P17L) w06 ([V.Item.cap 0].flatMap (itOfs (lvOf P17L)))).2 := by
    refine ⟨?_, ?_⟩
    · rw [hi1, queriesOf_cons P17L.levs (.cap 0)]; rfl
    · rw [hp1, lv0L]
      show (0 + 32 * 2 ^ (P17L.levs.getD 0 default).lv) / 8 = 0 + 4 * 2 ^ (P17L.levs.getD 0 default).lv
      omega
  obtain ⟨w2, i2, a2, -, -, -⟩ := sim_partL hw hM hpow (pre := [.cap 0]) (part := [.B])
    (by intro it h; simp only [List.mem_singleton] at h; subst h; rfl) i1 a1
  obtain ⟨w3, i3, a3, eGD, -, -⟩ := sim_partL hw hM hpow (pre := [.cap 0] ++ [.B])
    (part := [.G (P17L.lvl 0).gOod, .D (P17L.M - 1)])
    (by intro it h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl) i2 a2
  obtain ⟨_, _, _, eE, _, _⟩ := sim_partL hw hM hpow (pre := [.cap 0, .B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1)])
    (part := [.E 1]) (fun it h ↦ by rw [List.mem_singleton.mp h]; rfl) i3 a3
  have eGD' := eGD
  have eE' := eE
  simp only [segAtL, List.singleton_append, List.cons_append, List.nil_append] at eGD' eE'
  rw [v3, hn'] at eGD'
  rw [v4, hy'] at eE'
  simp only [layItems, List.append_nil, List.map_append, List.map_cons, List.map_nil, List.map_map,
    List.cons_append, List.nil_append, List.forall₂_cons, EvMatch, List.range_one, Nat.mul_zero,
    Nat.add_zero] at eGD' eE'
  obtain ⟨-, hx0, hD⟩ := eGD'
  have hD' := forall₂_map_map_of hD
  obtain ⟨hy0, -⟩ := eE'
  refine ⟨_, by rw [commitLeaf, eL]; exact hret, fun X ↦ ?_, ?_⟩
  · show eqPt (inpDL.z0.map (ev2 M)) X = eqPt _ X
    refine congrArg (fun z ↦ eqPt z X) ?_
    rw [z0L_eq, show List.range 21 = List.range ((P17L.M - 1) + 1) from rfl,
      List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map, List.map_map]
    refine congrArg₂ List.cons ?_ (List.map_congr_left fun j hj ↦ ?_)
    · obtain ⟨l0, l1, -⟩ := hx0
      show ev2 M (ld2 (partLaneL [.cap 0, .B] + 1)) = _
      rw [ev2_ld2, e2OfE, l0, l1]
    · obtain ⟨l0, l1, -⟩ := hD' j hj
      simp only [Function.comp_apply, QC.ansAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ev2_ld2, e2OfE, l0, l1, Nat.succ_sub_one]
  · have hy0' : e2OfE y' = ev2 M (ld2 (partLaneL [.cap 0, .B, .G (P17L.lvl 0).gOod, .D (P17L.M - 1)])) := hy0
    show [e2OfE y'] = inpDL.y0.map (ev2 M)
    rw [y0L_eq, List.map_cons, List.map_nil, hy0']

end SimL

/-! ### `FDepLeaf`, `qn_whirPLeaf`, and `rowsF_segOL` (2 levels) -/

def posAtLeaf (j : ℕ) (E : List Ev) : List ℕ :=
  match j with
  | 0 => List.ofFn fun k : Fin 38 ↦
      (Whir.posE2 21 6 7 38 (by norm_num) (by norm_num) (fun k' ↦ (lastS E 8).getD k' 0) k : ℕ)
  | _ => List.ofFn fun k : Fin 24 ↦
      (Whir.posE2 19 6 4 24 (by norm_num) (by norm_num) (fun k' ↦ (lastS E 4).getD k' 0) k : ℕ)

def FDepLeaf (E : List Ev) : ℕ × List ℕ := (qcount E, posAtLeaf (qcount E) E)

theorem qn_finLeaf (F : List Ev → ℕ × List ℕ) (E : List Ev)
    (hF : ∀ l, qcount l = 0 → F (E ++ l) = (1, List.ofFn fun k ↦ (Whir.fPos finLeaf.Fv (lastS (E ++ l) 4) k : ℕ)))
    (w : Whir.WtE.Wt (0 + 6)) (σ : E2) : QN F (Whir.ladP Whir.chalE2 (.fin finLeaf) w σ) E := by
  rw [Whir.ladP]
  unfold Whir.finP
  refine qn_bind_noq (Whir.follows_roundsP 9 6) (no_opn_rounds _) fun l1 _ _ c1 ↦ ?_
  refine qn_bind_noq (Whir.follows_readFs 518) (no_opn_replicate_rd _) fun l2 _ _ c2 ↦ ?_
  refine qn_bind_noq (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (by simp) fun l2b _ _ c2b ↦ ?_
  refine qn_bind (qn_of_follows F (Whir.follows_grp _ _) (no_opn_grp _) _) fun l3 qv h3 ↦ ?_
  obtain ⟨x, cs, rfl, hcs, rfl⟩ := grp6_after (g := 18) (k := 3) h3
  refine qn_bind (qn_query ?_) fun _ _ _ ↦ qn_ite
    (fun _ ↦ qn_of_follows F (Whir.follows_sumP 2 _ _ 9 [] _) (no_opn_sum 9) _) (fun _ ↦ qn_fail _)
  have h := hF (l1 ++ l2 ++ l2b ++ Ev.read x :: cs.map Ev.sample)
    (by simp only [qcount_append, c1, c2, c2b, qcount_grp])
  have hl := lastS_grp (E ++ l1 ++ l2 ++ l2b) x cs
  have hcs4 : cs.length = 4 := hcs
  simp only [List.append_assoc] at h hl ⊢
  rw [h, ← hcs4, hl]
  rfl

theorem qn_whirPLeaf (cl : StackClaim6) : QN FDepLeaf (whirPLeaf cl) [] := by
  unfold whirPLeaf ladLeaf
  rw [Whir.ladP]
  refine qn_bind_noq (Whir.follows_roundsP 9 6) (no_opn_rounds _) fun l0 _ _ c0 ↦ ?_
  refine qn_bind (qn_tailP midLeaf0.L _ _ _ _ _ _ FDepLeaf _ fun l hl ↦ ?_) fun l1 o1 h1 ↦ ?_
  · have hq : qcount ([] ++ l0 ++ l) = 0 := by simp [qcount_append, c0, hl]
    simp only [FDepLeaf, List.append_assoc] at hq ⊢
    rw [hq]; rfl
  · have hq1 : qcount l1 = 1 :=
      (qcount_of_follows _ _ _ (Whir.follows_tailP midLeaf0.L _ _ _ _ _ _) h1).trans (by decide)
    exact qn_finLeaf FDepLeaf _ (fun l hl ↦ by
      have hq : qcount ([] ++ l0 ++ l1 ++ l) = 1 := by simp [qcount_append, c0, hq1, hl]
      simp only [FDepLeaf, List.append_assoc] at hq ⊢
      rw [hq]; rfl) _ _

theorem qAgree_whirPLeaf (cl : StackClaim6) {vs : List V.Val} (h : RowsF FDepLeaf [] vs) :
    QAgree (whirPLeaf cl) vs :=
  qAgree_of_qn FDepLeaf _ vs [] (qn_whirPLeaf cl) h

theorem rowsF_blockL (ws : List Word) {j g : ℕ} {ex : List V.Item} {ne : ℕ}
    (hex : ∀ t : AS, segV (reassemble6 PL (decode6 PL ws)) P17L.levs (decode6 PL ws) ex t =
        (List.range ne).map (fun x ↦ V.NV.val (reassemble6 PL (decode6 PL ws)) (.draw (aOf (decode6 PL ws) (t.2 + x)))) ∧
      (nxt (reassemble6 PL (decode6 PL ws)) P17L.levs (decode6 PL ws) ex t).1.ps = t.1.ps ∧
      (nxt (reassemble6 PL (decode6 PL ws)) P17L.levs (decode6 PL ws) ex t).1.caps = t.1.caps)
    {h c T d : ℕ} (hc : 0 < c) (hT : T ≤ d * c) (hT1 : 1 ≤ T)
    (hlev : (P17L.levs.getD j default).ht = h ∧ (P17L.levs.getD j default).t = T ∧
      V.Lev.per (P17L.levs.getD j default) = c ∧ V.Lev.draws (P17L.levs.getD j default) = d)
    (hpos : ∀ E, posAtLeaf j E = List.ofFn fun k : Fin T ↦
      (Whir.posE2 h c d T hc hT (fun k' ↦ (lastS E (d + ne)).getD k' 0) k : ℕ))
    (s : AS) (E : List Ev) (hq : qcount E = j) (hcap : j < s.1.caps.length) :
    RowsF FDepLeaf E (segV (reassemble6 PL (decode6 PL ws)) P17L.levs (decode6 PL ws) ([.pos j g] ++ ex ++ [.open j]) s) ∧
      qcount ((segV (reassemble6 PL (decode6 PL ws)) P17L.levs (decode6 PL ws) ([.pos j g] ++ ex ++ [.open j]) s).map toEv) = 1 ∧
      (nxt (reassemble6 PL (decode6 PL ws)) P17L.levs (decode6 PL ws) ([.pos j g] ++ ex ++ [.open j]) s).1.caps = s.1.caps := by
  set πL := reassemble6 PL (decode6 PL ws)
  set τL := decode6 PL ws
  obtain ⟨hht, hTT, hper, hdd⟩ := hlev
  obtain ⟨v1, n1, p1, c1⟩ := item_pos πL P17L.levs τL (i := j) (g := g) (by omega) (by omega) s
  obtain ⟨v2, p2, c2⟩ := hex (nxt πL P17L.levs τL [.pos j g] s)
  obtain ⟨r, v3, c3⟩ := item_open πL P17L.levs τL (i := j)
    (nxt πL P17L.levs τL ex (nxt πL P17L.levs τL [.pos j g] s)) (by rw [c2, c1]; exact hcap)
  rw [hdd] at v1 n1
  rw [hht, hTT] at p1
  have hseg : segV πL P17L.levs τL ([.pos j g] ++ ex ++ [.open j]) s =
      (V.Val.e (Lvm.FS.eOfBytes (((Lvm.Replay.bl πL).drop s.1.off).take 8)) ::
        ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τL (s.2 + m))).map V.Val.c) ++
      [.rows j (posAll τL s.2 h T) r] := by
    rw [segV_append, segV_append, nxt_append, v1, v2, v3, p2, p1, n1]
    simp only [List.range_add, List.map_append, List.map_map, List.cons_append, List.append_assoc,
      Function.comp_def, V.NV.val, Nat.add_assoc]
  have hnr : NoRows (V.Val.e (Lvm.FS.eOfBytes (((Lvm.Replay.bl πL).drop s.1.off).take 8)) ::
      ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τL (s.2 + m))).map V.Val.c) := by
    intro v hv i ps r'
    simp only [List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨_, _, rfl⟩ <;> simp
  have hev : (V.Val.e (Lvm.FS.eOfBytes (((Lvm.Replay.bl πL).drop s.1.off).take 8)) ::
      ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τL (s.2 + m))).map V.Val.c).map toEv =
      Ev.read (Lvm.FS.eOfBytes (((Lvm.Replay.bl πL).drop s.1.off).take 8)) ::
        ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τL (s.2 + m))).map Ev.sample := by
    simp only [List.map_cons, List.map_map, Function.comp_def, toEv]
  rw [hseg]
  refine ⟨rowsF_append (rowsF_noRows hnr) (rowsF_single ?_), ?_, ?_⟩
  · have hl := lastS_grp E (Lvm.FS.eOfBytes (((Lvm.Replay.bl πL).drop s.1.off).take 8))
      ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τL (s.2 + m)))
    rw [List.length_map, List.length_range] at hl
    have hq' : qcount (E ++ Ev.read (Lvm.FS.eOfBytes (((Lvm.Replay.bl πL).drop s.1.off).take 8)) ::
        ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf τL (s.2 + m))).map Ev.sample) = j := by
      rw [qcount_append, qcount_grp, hq, Nat.add_zero]
    rw [hev, FDepLeaf, hq', hpos, hl]
    have hcp : 128 / h = c := by rw [← hht, ← hper]; rfl
    rw [posE2_posAll τL hc hT hcp s.2 (d + ne) (by omega)]
  · rw [List.map_append, qcount_append, qcount_noRows hnr]; simp [qcount, toEv, isQ]
  · rw [nxt_append, nxt_append, c3, c2, c1]

theorem rowsF_segOL (ws : List Word) : RowsF FDepLeaf [] (segOL ws) := by
  set πL := reassemble6 PL (decode6 PL ws)
  set τL := decode6 PL ws
  have hc0 : (stAtL ws preOL).1.caps.length = 1 := by
    rw [stAtL, walk_caps]
    have hp : ∀ it ∈ P17L.treePart ++ ringPartL P17L, plainB it = true := by
      intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · exact List.all_eq_true.mp plainL_tree it hit
      · rw [ringPartL_eq] at hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl <;> rfl
    have e : preOL = P17L.commitPart ++ (P17L.treePart ++ ringPartL P17L) := by
      simp only [preOL, preRL, preTL, List.append_assoc]
    rw [e, List.map_append, List.sum_append, capsSum_plain hp, commitPartL_eq]; rfl
  unfold segOL segAtL
  rw [openPartL_eq, segV_append]
  -- Level 0 (`midPL0.items`)
  have hmid0 : midPL0.items = (midPL0.pre ++ ([.cap 1] ++ midPL0.ood)) ++ ([.pos 0 19] ++ [.D 1] ++ [.open 0]) := by
    have hq0 : midPL0.gQ = 19 := by decide
    have hj0 : midPL0.j = 0 := rfl
    simp [MidP.items, hq0, hj0]
  have hpc0 : ∀ it ∈ midPL0.pre ++ ([V.Item.cap 1] ++ midPL0.ood), pcB it = true := by
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · exact allPc_rep _ _ (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> rfl) it hit
      · simp at hit; rcases hit with rfl | rfl <;> rfl
    · simp only [MidP.ood, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hn0 := noRows_pc πL P17L.levs τL _ hpc0 (stAtL ws preOL)
  have hcA0 := walk_caps πL P17L.levs τL (midPL0.pre ++ ([.cap 1] ++ midPL0.ood)) (stAtL ws preOL)
  have hsum0 : ((midPL0.pre ++ ([V.Item.cap 1] ++ midPL0.ood)).map capsN).sum = 1 := by decide
  have hq0' : qcount ([] ++ (segV πL P17L.levs τL (midPL0.pre ++ ([.cap 1] ++ midPL0.ood)) (stAtL ws preOL)).map toEv) = 0 := by
    rw [List.nil_append, qcount_noRows hn0]
  have hlev0 : (P17L.levs.getD 0 default).ht = 21 ∧ (P17L.levs.getD 0 default).t = 38 ∧
      V.Lev.per (P17L.levs.getD 0 default) = 6 ∧ V.Lev.draws (P17L.levs.getD 0 default) = 7 := by decide
  obtain ⟨b0, q0, c0⟩ := rowsF_blockL ws (j := 0) (g := 19) (ex := [.D 1]) (ne := 1)
    (fun t ↦ ⟨(item_D πL P17L.levs τL 1 t).1, rep_ps_keep πL P17L.levs τL 1 t,
      rep_caps πL P17L.levs τL (f := (PA πL P17L.levs τL).draw V.tt V.keepPs) (fun _ ↦ rfl) 1 t⟩)
    (by norm_num) (by norm_num) (by norm_num) hlev0 (fun _ ↦ rfl) _ _ hq0' (by rw [hcA0, hc0, hsum0]; omega)
  have r0 : RowsF FDepLeaf [] (segV πL P17L.levs τL midPL0.items (stAtL ws preOL)) := by
    rw [hmid0, segV_append]; exact rowsF_append (rowsF_noRows hn0) b0
  have q0t : qcount ((segV πL P17L.levs τL midPL0.items (stAtL ws preOL)).map toEv) = 1 := by
    rw [hmid0, segV_append, List.map_append, qcount_append, qcount_noRows hn0, q0]
  have c0t : (nxt πL P17L.levs τL midPL0.items (stAtL ws preOL)).1.caps.length = 2 := by
    rw [hmid0, nxt_append, c0, hcA0, hc0, hsum0]
  -- Level 1 (`finPL.items`)
  have hfin1 : finPL.items = finPL.pre ++ (([.pos 1 18] ++ [] ++ [.open 1]) ++ finPL.tl) := by
    have hq1 : finPL.gq = 18 := by decide
    have hj1 : finPL.j = 1 := rfl
    simp [FinP.items, hq1, hj1]
  have hpc1 : ∀ it ∈ finPL.pre, pcB it = true := by
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · exact allPc_rep _ _ (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> rfl) it hit
    · simp at hit; rcases hit with rfl | rfl <;> rfl
  have hpt1 : ∀ it ∈ finPL.tl, pcB it = true :=
    allPc_rep _ _ (by intro x hx; simp only [rnd, List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl <;> rfl)
  set s1 := nxt πL P17L.levs τL midPL0.items (stAtL ws preOL)
  set E1 := [] ++ (segV πL P17L.levs τL midPL0.items (stAtL ws preOL)).map toEv
  have hqE1 : qcount E1 = 1 := by simpa [E1] using q0t
  have hn1 := noRows_pc πL P17L.levs τL _ hpc1 s1
  have hcA1 := walk_caps πL P17L.levs τL finPL.pre s1
  have hsum1 : (finPL.pre.map capsN).sum = 0 := by decide
  have hq1' : qcount (E1 ++ (segV πL P17L.levs τL finPL.pre s1).map toEv) = 1 := by
    rw [qcount_append, qcount_noRows hn1, hqE1, Nat.add_zero]
  have hlev1 : (P17L.levs.getD 1 default).ht = 19 ∧ (P17L.levs.getD 1 default).t = 24 ∧
      V.Lev.per (P17L.levs.getD 1 default) = 6 ∧ V.Lev.draws (P17L.levs.getD 1 default) = 4 := by decide
  obtain ⟨b1, -, -⟩ := rowsF_blockL ws (j := 1) (g := 18) (ex := []) (ne := 0)
    (fun _ ↦ ⟨rfl, rfl, rfl⟩) (by norm_num) (by norm_num) (by norm_num) hlev1 (fun _ ↦ rfl)
    _ _ hq1' (by rw [hcA1, c0t, hsum1]; omega)
  have r1 : RowsF FDepLeaf E1 (segV πL P17L.levs τL finPL.items s1) := by
    rw [hfin1, segV_append, segV_append]
    exact rowsF_append (rowsF_noRows hn1) (rowsF_append b1 (rowsF_noRows (noRows_pc πL P17L.levs τL _ hpt1 _)))
  exact rowsF_append r0 r1

/-! ## 3. Canonical HARs for Pure-Leaf_16 -/

/-- Ring phase representation for 1 slice set (`RingLeafC`). -/
def RingLeafRep (sl : SliceClaim) (st : List StackClaim6) (M : Mem) (o : RingLeafC) (cl : StackClaim6) : Prop :=
  cl = claimOfLeaf sl st ((o.ft.map (ev2 M), o.gt.map (ev2 M)), ev2 M o.lam) ∧ ev2 M o.val = cl.2

theorem map_placeLeafC {α β : Type} (f : α → β) (rt : α) (st : List α) :
    (placeLeafC rt st).map f = placeLeafC (f rt) (st.map f) := by
  simp [placeLeafC, List.map_append, List.map_take, List.map_drop]

theorem runsO_ringPhLeaf (M : Mem) (sl : SliceClaim) (st : List StackClaim6)
    (hok : sl.pt.length = 21 ∧ 1 + st.length ≤ 16) (svT vs : List C2) (a : ℕ) (v : C2)
    (hv : List.ofFn sl.s = svT.map (ev2 M) → st.map (·.2) = vs.map (ev2 M) →
      ev2 M v = (claimOfLeaf sl st (((ringLeafCells (a + 9) v).ft.map (ev2 M),
        (ringLeafCells (a + 9) v).gt.map (ev2 M)), ev2 M (ringLeafCells (a + 9) v).lam)).2) :
    QC.RunsO M (layRingLeaf a) (ringPhLeaf sl st)
      (fun out ↦ List.ofFn sl.s = svT.map (ev2 M) → st.map (·.2) = vs.map (ev2 M) →
        RingLeafRep sl st M (ringLeafCells (a + 9) v) out) := by
  intro hpw
  have hg : 12 ≤ 64 := by decide
  have e : layRingLeaf a = [] ++ ([.b (.d a 0)] ++ ([.b (.k (a + 9))] ++
      (([.b (.d (a + 9 + 1) 12)] ++
        (QC.bl ((List.range 16).map fun i ↦ LEv.d (a + 9 + 10 + 9 * i) 0) ++ [])) ++ ([] ++ [])))) := by
    simp [layRingLeaf, ringPartL_eq, layItems, QC.bl]
  have hpow : LeanVM.Protocol.Verifier.kToNat (Lvm6.QK.lk M (a + 9 + 1 + 2)) < 2 ^ (64 - 12) := hpw (a + 9 + 1) 12 (by rw [e]; simp)
  rw [e] at hpw ⊢
  have hS : QC.RunsO M ([.b (.d (a + 9 + 1) 12)] ++
      (QC.bl ((List.range 16).map fun i ↦ LEv.d (a + 9 + 10 + 9 * i) 0) ++ []))
      (VerifierProgram.sampleChallenges 17) (fun cs ↦ cs.map e2OfE =
        ev2 M (ld2 (a + 9 + 1)) :: Lvm6.QK.draws M (a + 9 + 10) 16 ∧ LeanVM.Protocol.Verifier.powOK 12 (cs.headD 0)) := by
    show QC.RunsO M _ (VerifierProgram.sampleChallenge >>= fun x ↦
      VerifierProgram.sampleChallenges 16 >>= fun xs ↦ pure (x :: xs)) _
    refine QC.runsO_bind (QC.runsO_sample M (a + 9 + 1) 12) fun x hx ↦
      QC.runsO_bind (QC.runsO_samples M 16 (a + 9 + 10)) fun xs hxs ↦
        QC.runsO_pure ⟨by rw [List.map_cons, hx.1, hxs], ?_⟩
    rw [List.headD_cons, LeanVM.Parameters.powOK_iff_lane2 hg, hx.2]
    exact hpow
  unfold ringPhLeaf ringBodyLeaf
  refine QC.runsO_bind (QC.runsO_require hok) (fun _ _ ↦ QC.runsO_bind (QC.runsO_sep M a) fun _ _ ↦
    QC.runsO_bind (p := VerifierProgram.readScalar) (QC.runsO_readScalar M (a + 9)) fun _ _ ↦
    QC.runsO_bind (p := VerifierProgram.sampleChallenges 17) hS fun cs hcs ↦
      QC.runsO_bind (QC.runsO_require hcs.2) fun _ _ ↦ QC.runsO_pure ?_) hpw
  intro h1 h2
  have hO : ringOutLeaf cs = (((ringLeafCells (a + 9) v).ft.map (ev2 M),
      (ringLeafCells (a + 9) v).gt.map (ev2 M)), ev2 M (ringLeafCells (a + 9) v).lam) := by
    have b0 := QC.ans_slice hcs.1 0 8 (by omega)
    have b1 := QC.ans_slice hcs.1 8 8 (by omega)
    simp only [List.drop_zero, Nat.zero_add] at b0
    simp only [ringOutLeaf, ringLeafCells, List.map_map, Function.comp_def, b0, b1]
    rw [QC.ground_ansE hcs.1 (j := 16) (by omega)]
  rw [hO]
  exact ⟨rfl, hv h1 h2⟩

theorem ringPhaseLeafHar {c : Ctx} {M : Mem} (svT vs : List C2) (a : ℕ) (gate : Cell) :
    HsA c M (ringPhaseLeafGen 12 svT vs a gate) fun o ↦
      ∀ (sl : SliceClaim) (st : List StackClaim6), sl.pt.length = 21 ∧ 1 + st.length ≤ 16 →
        QC.RunsO M (layRingLeaf a) (ringPhLeaf sl st) fun out ↦
          List.ofFn sl.s = svT.map (ev2 M) → st.map (·.2) = vs.map (ev2 M) → RingLeafRep sl st M o out := by
  unfold ringPhaseLeafGen
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const (FE2.ofK FK.x) _) fun x hx ↦
    hs_bind (QC.tgt_ev2 hz hx svT _ _) fun tT hT ↦
    hs_bind (QC.hs_hornerG hz _ (placeLeafC tT vs)) fun v hvv ↦ hs_pure ?_)
  intro sl st hok
  refine runsO_ringPhLeaf M sl st hok svT vs a v fun h1 h2 ↦ ?_
  simp only [claimOfLeaf, Ring.batch]
  rw [map_placeLeafC, ← List.length_map (f := fun c : StackClaim6 ↦ c.2), map_placeLeafC,
    Lvm6.QC.dotF_powersF, h2]
  simp only [ringOf, Ring.ringClaim, h1]
  dsimp only [ringLeafCells] at hT ⊢
  rw [← hT, ← map_placeLeafC]
  show FE2.toE2 (v.val M) = _
  rw [hvv, QC.toE2_polyEvalF, ← QC.map_ev2]
  rfl

/-- `canonOpenRows` is definitionally `oldOpenRows`. -/
theorem canonOpenRows_eq (lev : Level) (wd b t : ℕ) : canonOpenRows lev wd b t = oldOpenRows lev wd b t := rfl

theorem rowTail_eq (nh ko kq t : ℕ) (lev : Level) (wdI ht wd lvN gO gQ a : ℕ) :
    rowTail nh ko kq t lev wdI ht wd lvN gO gQ a =
      QC.bl (layItems [.E nh] a) ++ ([.b (.d (a + 2 * nh) 0)] ++ ([.c ht wd] ++ ([.b (.d (a + 2 * nh + 9 + 4 * 2 ^ lvN) 0)] ++
        (QC.bl (layItems [.G gO, .D ko] (a + 2 * nh + 9 + 4 * 2 ^ lvN + 9)) ++
        (QC.bl (layItems [.E 1] (a + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko)) ++
        (QC.bl (layItems [.G gQ, .D (kq + 1)] (a + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1)) ++
        ([.o (canonOpenRows lev wdI (QC.tailOpenAt nh ko kq lvN a - 4) t)] ++ []))))))) := by
  simp only [rowTail, canonOpenRows_eq, List.append_assoc, List.append_nil, List.cons_append]
  rw [show [Lvm6.V.Item.G gO, Lvm6.V.Item.D ko, Lvm6.V.Item.E 1, Lvm6.V.Item.G gQ, Lvm6.V.Item.D (kq + 1)] =
    [Lvm6.V.Item.G gO, Lvm6.V.Item.D ko] ++ ([Lvm6.V.Item.E 1] ++ [Lvm6.V.Item.G gQ, Lvm6.V.Item.D (kq + 1)]) from rfl,
    layItems_append, layItems_append]
  simp only [QC.bl_append, List.append_assoc, layEnd]

theorem runsO_tailPCanon {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (M : Mem)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    {ht wd i gO gQ : ℕ} (hgO : gO ≤ 64) (hgQ : gQ ≤ 64) (lev : Level) (wdI lvN a : ℕ)
    (ps : List Cell) (cs : List C2)
    (hps : QC.posOf M ps = List.ofFn fun k ↦ (L.pos (fun j ↦ ev2 M
      (QC.ansAt (a + 2 * L.nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * L.ko + 2 * 1) j)) k : ℕ))
    (hcs : ∀ p : Fin L.t → Fin n, QC.posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
      cs.map (ev2 M) = List.ofFn (vals (((List.range L.nh).map fun j ↦ ld2 (a + 2 * j)).map (ev2 M)) p
        (QC.rowsOf M (canonOpenRows lev wdI (QC.tailOpenAt L.nh L.ko L.kq lvN a - 4) L.t)))) :
    QC.RunsO M (rowTail L.nh L.ko L.kq L.t lev wdI ht wd lvN gO gQ a)
      (Whir.tailP L Whir.chalE2 ht wd i gO gQ vals)
      (QC.TailRep M ⟨(List.range L.nh).map fun j ↦ ld2 (a + 2 * j),
        List.ofFn (fun j : Fin (L.ko + 1) ↦ QC.ansAt (a + 2 * L.nh + 9 + 4 * 2 ^ lvN + 9) j),
        ld2 (a + 2 * L.nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * L.ko), ps,
        QC.ansAt (a + 2 * L.nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * L.ko + 2 * 1) (L.kq + 1), cs⟩) := by
  rw [rowTail_eq]
  refine QC.runsO_bind (QC.runsO_readFs M L.nh a) fun hi hhi ↦ QC.runsO_bind (QC.runsO_sep M _)
    fun _ _ ↦ QC.runsO_bind (QC.runsO_commit M ht wd)
    fun _ _ ↦ QC.runsO_bind (QC.runsO_sep M _) fun _ _ ↦ QC.runsO_bind (QC.runsO_ground M hgO L.ko _)
    fun zv hzv ↦ QC.runsO_bind (QC.runsO_readF M _) fun y hy ↦ QC.runsO_bind (QC.runsO_ground M hgQ (L.kq + 1) _)
    fun qv hqv ↦ QC.runsO_bind (QC.runsO_query M i _ _) fun rows hrows ↦ QC.runsO_pure ?_
  have hq : (fun j : Fin (L.kq + 1) ↦ ev2 M
      (QC.ansAt (a + 2 * L.nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * L.ko + 2 * 1) j)) =
      fun k : Fin (L.kq + 1) ↦ qv.getD k 0 := by
    funext j; exact (QC.ground_ans hqv (j := j) (by omega)).symm
  have hhi' : ((List.range L.nh).map fun j ↦ ld2 (a + 2 * j)).map (ev2 M) = hi := by
    rw [hhi, List.map_map]; rfl
  refine ⟨hhi', ?_, hy.symm, ?_, (QC.ground_ans hqv le_rfl).symm, ?_⟩
  · rw [List.map_ofFn]; congr 1; funext j; exact (QC.ground_ans hzv (j := j) (by omega)).symm
  · show QC.posOf M ps = List.ofFn fun k ↦ (Whir.qPos L qv k : ℕ); rw [hps, hq]; rfl
  · show cs.map (ev2 M) = List.ofFn (vals hi (Whir.qPos L qv) rows)
    rw [hcs (Whir.qPos L qv) (by rw [hps, hq]; rfl), hhi', hrows]

theorem levelHarWCanon {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (nw : ℕ)
    (vals : List (Whir.Rnd E2) → List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    (posG : (Fin (L.kq + 1) → C2) → Cell → BM (List Cell))
    (valsGW : List QC.RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2 × List (List C2)))
    (hpos : QC.PosOK L.pos posG)
    (hvals : ∀ c M rc rs, QC.RndsRep M rc rs → QC.ValsWAt c M (vals rs) nw (valsGW rc))
    (g ht wd i gO gQ ℓ : ℕ) (hg : g ≤ 64) (hgO : gO ≤ 64) (hgQ : gQ ≤ 64)
    (lev : Level) (wdI lvN a : ℕ) (gate : Cell) {c : Ctx} {M : Mem} (hgate : gate.val M = 1) :
    HsA c M (levelGenWCanon L.nh L.ko L.t posG valsGW g ℓ lev wdI lvN a gate) fun o ↦
      o.1.length = ℓ ∧
      QC.RunsO M (QC.layRounds g ℓ a ++ rowTail L.nh L.ko L.kq L.t lev wdI ht wd lvN gO gQ (a + 27 * ℓ))
        (Whir.levelP Whir.chalE2 L g gO gQ ht wd i ℓ vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 nw := by
  unfold levelGenWCanon
  rw [QC.roundsGen_eq]
  refine hsA_bind (hsA_pure (P := fun rc ↦ rc = QC.roundsCells ℓ a) rfl) fun rc hrc ↦ ?_
  subst hrc
  refine hsA_bind (hpos c M _ gate hgate) fun ps hps ↦ ?_
  refine hsA_bind (P := fun r ↦ ∀ rs, QC.RndsRep M (QC.roundsCells ℓ a) rs →
      (∀ p : Fin L.t → Fin n, QC.posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
        r.1.map (ev2 M) = List.ofFn (vals rs (((List.range L.nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)).map (ev2 M)) p
          (QC.rowsOf M (canonOpenRows lev wdI (QC.tailOpenAt L.nh L.ko L.kq lvN (a + 27 * ℓ) - 4) L.t)))) ∧
      QC.WsRep M ps r.2 nw)
    (fun p hh ha rs hrs ↦ hvals c M _ rs hrs _ ps _ gate hgate p hh ha) fun r hr ↦ hsA_pure ⟨by simp [QC.roundsCells], ?_⟩
  exact QC.runsO_of_eq (by rw [List.append_nil]) (QC.runsO_bind (QC.runsO_roundsP M hg ℓ a) fun rs hrs ↦
    QC.runsO_bind (runsO_tailPCanon L M (vals rs) hgO hgQ lev wdI lvN (a + 27 * ℓ) ps r.1 hps (hr rs hrs).1)
      fun o' ho' ↦ QC.runsO_pure ⟨⟨hrs, ho'⟩, (hr rs hrs).2⟩)

theorem fpGenHorner10_ok :
    QC.FpAt (Whir.finE2 9 6 19 3 24 6 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) fpGenHorner10 := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPre10 gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_mono (Lvm6.QK.hs2_mapB _ (fun k ↦ QC.fpV 9 6 (sc.map (ev2 M)) (Lvm6.QK.kv M (ps.getD k gate))) _
    fun k _ ↦ hs_fpAtHorner10 hz hone e.2.2 hk sc _) fun fs hfs p hp ↦ ?_
  have ht24 : (Whir.finE2 9 6 19 3 24 6 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).t = 24 := rfl
  have hlen : ps.length = 24 := by
    have h0 := congrArg List.length hp
    simp only [QC.posOf, List.length_map, List.length_ofFn, ht24] at h0
    exact h0
  rw [hfs]
  apply List.ext_getElem
  · simp [hlen, ht24]
  intro k h1 _
  have hk : k < 24 := by simpa [hlen] using h1
  have hk' : k < (Whir.finE2 9 6 19 3 24 6 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).t := by rw [ht24]; exact hk
  have hpk : LeanVM.Protocol.Verifier.kToNat (Lvm6.QK.kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk', ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show QC.fpV 9 6 _ (Lvm6.QK.kv M ps[k]) =
    (Whir.fpolyE 9 6 (sc.map (ev2 M)) Whir.lane0).eval (Whir.domE 19 (by norm_num) (p ⟨k, hk'⟩))
  rw [QC.domE_apply, ← hpk, QC.ofBits_kToNat, QC.eval_fpolyE]

theorem padLeaf_self {y : List E2} (hy : y.length = 21) : padLeaf y = y :=
  List.ext_getElem (by simp [padLeaf, hy]) fun i h1 h2 ↦ by
    simp only [padLeaf, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ h2]

theorem wBatchHarLeaf (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop) (hGs : List.Forall₂ (fun G cl ↦ QC.ClaimAt Pre cl G) Gs cs)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : Whir.MA 21 (fun y ↦ (Ring.batch lam cs).1 (y.drop 6 ++ y.take 6))) :
    QC.WAt Pre (w₀Leaf (Ring.batch lam cs)) (QC.wBatchG Gs lc) := by
  intro c M hP rc rs hr hl τ hτ gate hgate
  unfold QC.wBatchG
  refine hsA_bind (QC.hsA_mapClaims hP _ hgate hGs) fun ws hws ↦
    hsA_bind (hsA_of_hs (hs_g2Zero lc)) fun z hz ↦ hsA_of_hs (hs_mono (QC.hs_hornerG hz lc ws) fun o ho ↦ ?_)
  have hα : (rs.map (·.α)).length = 6 := by rw [List.length_map, hl]
  have hma' : Whir.MA ((rs.map (·.α)).length + 15) (w₀Leaf (Ring.batch lam cs)).2 := by
    rw [hα]
    exact QC.MA_ofFn_getD 21 _ hma
  rw [QC.wFolds_snd 6 rs _ hl, QC.foldsT_MA _ _ 15 hma']
  have hτ' : τ.length = 15 := hτ
  have hpad : padLeaf ((rs.map (·.α)) ++ τ.map (ev2 M)) = (rs.map (·.α)) ++ τ.map (ev2 M) :=
    padLeaf_self (by rw [List.length_append, hα, List.length_map, hτ'])
  show ev2 M o = (Ring.batch lam cs).1 ((padLeaf ((rs.map (·.α)) ++ τ.map (ev2 M))).drop 6 ++
    (padLeaf ((rs.map (·.α)) ++ τ.map (ev2 M))).take 6)
  rw [hpad, List.drop_left' hα, List.take_left' hα]
  have hx : (τ ++ rc.map (·.α)).map (ev2 M) = τ.map (ev2 M) ++ rs.map (·.α) := by
    rw [List.map_append, QC.rndsRep_alpha hr]
  have hd := Lvm6.QC.dotF_powersF lam (cs.map fun cl ↦ cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [List.length_map] at hd
  show ev2 M o = Lvm.E2V.dotF (Lvm.E2V.powersF lam cs.length) (cs.map fun cl ↦ cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [hd, ← hx, ← hws, ← hlc M hP]
  show FE2.toE2 (o.val M) = _
  rw [ho, QC.toE2_polyEvalF, List.map_map]; rfl

theorem rowFin_eq (nf kq t κ : ℕ) (lev : Level) (wdI g gq gT ℓ a : ℕ) :
    rowFin nf kq t κ lev wdI g gq gT ℓ a = QC.layRounds g ℓ a ++ (QC.bl (layItems [.E nf] (a + 27 * ℓ)) ++
      ([.b (.d (a + 27 * ℓ + 2 * nf) 0)] ++ (QC.bl (layItems [.G gq, .D kq] (a + 27 * ℓ + 2 * nf + 9)) ++
        ([.o (canonOpenRows lev wdI (QC.finOpenAt nf kq ℓ a - 4) t)] ++
          QC.bl (layItems (rep κ (rnd 2 gT)) (QC.finOpenAt nf kq ℓ a + t * QC.openStride lev)))))) := by
  simp only [rowFin, canonOpenRows_eq, layItems, QC.bl, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

theorem finHarCanon {n : ℕ} (Fv : Whir.FinIface E2 n)
    (fv : List (Whir.Rnd E2) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → E2)
    (posG : (Fin (Fv.kq + 1) → C2) → Cell → BM (List Cell))
    (fvG : List QC.RndC → List Cell → List (List (Option ℕ)) → Cell → BM (List C2))
    (fpG : List C2 → List Cell → Cell → BM (List C2))
    (ℓ : ℕ) (w : Whir.WtE.Wt (0 + ℓ)) (Pre : Mem → Prop)
    (wG : List QC.RndC → List C2 → Cell → BM C2)
    (hpos : QC.PosOK Fv.pos posG)
    (hfv : ∀ c M rc rs, QC.RndsRep M rc rs → QC.ValsAt c M (fun _ ↦ fv rs) (fun _ ↦ fvG rc))
    (hfp : QC.FpAt Fv fpG) (hw : QC.WAt Pre w wG)
    (g gq gT i κ : ℕ) (hg : g ≤ 64) (hgq : gq ≤ 64) (hgT : gT ≤ 64) (hwκ : w.1 = κ)
    (lev : Level) (wdI a : ℕ) (σ : E2) (σc : C2) (gate : Cell) {c : Ctx} {M : Mem} (hgate : gate.val M = 1) :
    HsA c M (finGenCanon Fv.nf Fv.t posG fvG fpG wG g gT κ ℓ lev wdI a σc gate) fun _ ↦
      QC.RunsO M (rowFin Fv.nf Fv.kq Fv.t κ lev wdI g gq gT ℓ a)
        (Whir.finP Whir.WtE Whir.chalE2 Fv g gq i ℓ fv (Whir.chkE gT κ) w σ)
        fun out ↦ Pre M → ev2 M σc = σ → out = true := by
  unfold finGenCanon
  refine hsA_bind (hpos c M _ gate hgate) fun ps hps ↦ ?_
  refine hsA_bind (QC.hsA_pi fun rs ↦ QC.hsA_pi fun (hr : QC.RndsRep M (QC.roundsCells ℓ a) rs) ↦
    hfv c M _ rs hr [] ps _ gate hgate) fun fs hfs ↦ ?_
  refine hsA_bind (hfp c M _ ps gate hgate) fun es hes ↦ ?_
  refine hsA_bind (QC.hsA_chkEqsG hgate fs es) fun _ hEq ↦ ?_
  refine hsA_bind (hsA_of_hs (QC.hs_foldsCG _ σc)) fun σf hσf ↦ ?_
  refine hsA_bind (hsA_of_hs (QC.sc2_runsSumL (M := M) hgT κ _ σf)) fun sr ⟨hsrl, hsr⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero σc)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (QC.hs_mleG hz κ _ sr.1
    (fun j ↦ (((List.range Fv.nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)).map (ev2 M)).getD j 0)
    fun j _ ↦ QC.ev2_getD (QC.ev2_of_zero hz) _ j)) fun mv hmv ↦ ?_
  refine hsA_bind (QC.hsA_pi fun (hP : Pre M) ↦ QC.hsA_pi fun rs ↦
    QC.hsA_pi fun (hr : QC.RndsRep M (QC.roundsCells ℓ a) rs) ↦ QC.hsA_pi fun (hl : rs.length = ℓ) ↦
      hw c M hP _ rs hr hl sr.1 (hsrl.trans hwκ.symm) gate hgate) fun wv hwv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul wv mv sr.2)) fun e he ↦ ?_
  refine hsA_bind (hsA_g2Assert e gate hgate) fun _ hE ↦ hsA_pure ?_
  unfold Whir.finP
  refine QC.runsO_bind' (rowFin_eq _ _ _ _ _ _ _ _ _ _ _) (QC.runsO_roundsP M hg ℓ a) fun rs hrs ↦ ?_
  refine QC.runsO_bind' rfl (QC.runsO_readFs M Fv.nf (a + 27 * ℓ)) fun s hs ↦ ?_
  refine QC.runsO_bind' rfl (QC.runsO_sep M (a + 27 * ℓ + 2 * Fv.nf)) fun _ _ ↦ ?_
  refine QC.runsO_bind' rfl (QC.runsO_ground M hgq Fv.kq (a + 27 * ℓ + 2 * Fv.nf + 9)) fun qv hqv ↦ ?_
  refine QC.runsO_bind' rfl (QC.runsO_query M i _ _) fun rows hrows ↦ ?_
  have hlen : rs.length = ℓ := by rw [← hrs.length_eq]; simp [QC.roundsCells]
  have hsv : ((List.range Fv.nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)).map (ev2 M) = s := by
    rw [hs, List.map_map]; rfl
  have hgv : Whir.fPos Fv qv = Fv.pos (fun j ↦ ev2 M (QC.ansAt (a + 27 * ℓ + 2 * Fv.nf + 9) j)) := by
    unfold Whir.fPos; congr 1; funext j; exact QC.ground_ans hqv (j := j) (by omega)
  have hpp : QC.posOf M ps = List.ofFn fun k ↦ (Whir.fPos Fv qv k : ℕ) := by rw [hps, hgv]
  have hf1 := hfs rs hrs (Whir.fPos Fv qv) hpp
  have hf2 := hes (Whir.fPos Fv qv) hpp
  have hcond : ∀ k, fv rs (Whir.fPos Fv qv) rows k = (Fv.fpoly s Whir.lane0).eval (Fv.dom (Whir.fPos Fv qv k)) := by
    have hl1 : fs.length = es.length := by
      have a1 := congrArg List.length hf1
      have a2 := congrArg List.length hf2
      simp only [List.length_map, List.length_ofFn] at a1 a2; omega
    have h := hEq hl1
    rw [hf1, hf2, hsv] at h
    intro k; rw [hrows]; exact congrFun (List.ofFn_injective h) k
  rw [if_pos hcond]
  unfold Whir.chkE
  refine QC.runsO_mono (hsr _ _ [] _) fun b hb hP hσ ↦ ?_
  have hσ' : Whir.foldsC ℓ rs σ = ev2 M σf := by rw [hσf rs hrs, hlen, hσ]
  rw [hb hσ', List.nil_append, decide_eq_true_iff, ← hwv hP rs hrs hlen]
  have hm : Whir.mleL (Whir.msgOf κ s) (sr.1.map (ev2 M)) = ev2 M mv := by rw [hmv, ← hsv]; rfl
  rw [hm]
  have h0 : ev2 M wv * ev2 M mv + ev2 M sr.2 = 0 := by rw [← ev2_mul he, QC.ev2_of_zero hE]
  linear_combination h0 - ev2 M sr.2 * QC.two_E2

theorem finLeaf_hsA {c : Ctx} {M : Mem} (I : InpL) (B : ℕ) (rp : RingLeafC) (r0 : List QC.RndC)
    (c0 : QC.TailOutC) (p0 : List (List C2)) (s1 : C2) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (finGenCanon P17L.finalLen (P17L.lvl 1).nOpen (QC.posGen (bOfL B 1) (P17L.lvl 1).ht 6 3 (P17L.lvl 1).nOpen)
      (QC.fvGen (P17L.lvl 1).ht (P17L.lvl 1).fold P17L.tail) fpGenHorner10
      (QC.glueGW (QC.wBatchG (claimGsL I rp) rp.lam) r0 c0 p0)
      (P17L.lvl 1).gFold 2 P17L.tail (P17L.lvl 1).fold (P17L.lvl 1) 128 (I.aLev.getD 1 0) s1 gate)
      fun _ ↦ ∀ (cs : List Ring.Claim) (lam : E2),
        List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (claimGsL I rp) cs →
        ev2 M rp.lam = lam →
        Whir.MA 21 (fun y ↦ (Ring.batch lam cs).1 (y.drop 6 ++ y.take 6)) →
        ∀ (rs0 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 14 38 (2 ^ 21)), rs0.length = 6 → ∀ (σ : E2),
          QC.RunsO M (finPL.rowLay (I.aLev.getD 1 0))
            (Whir.ladP Whir.chalE2 (.fin finLeaf)
              (Whir.wGlueE 9 6 14 38 21 (Whir.wFolds Whir.WtE 6 rs0 (w₀Leaf (Ring.batch lam cs))) o0) σ)
            fun out ↦ (M = M ∧ QC.RndsRep M r0 rs0 ∧ QC.TailRep M c0 o0 ∧ QC.WsRep M c0.ps p0 16) →
              ev2 M s1 = σ → out = true := by
  refine QC.hsA_pi fun cs ↦ QC.hsA_pi fun lam ↦ QC.hsA_pi fun hGs ↦ QC.hsA_pi fun hlam ↦
    QC.hsA_pi fun hma ↦ QC.hsA_pi fun rs0 ↦ QC.hsA_pi fun o0 ↦ QC.hsA_pi fun hl0 ↦ QC.hsA_pi fun σ ↦ ?_
  have hW0 := wBatchHarLeaf cs (claimGsL I rp) lam rp.lam (· = M) hGs (fun _ h ↦ h ▸ hlam) hma
  have hw0 : Whir.wokE 15 6 (w₀Leaf (Ring.batch lam cs)) := ⟨rfl, QC.MA_ofFn_getD 21 _ hma⟩
  have hW1 := QC.glueHarW 9 6 14 38 21 6 16 (by norm_num) (by norm_num) _ (· = M) _ hw0 hW0 r0 rs0 c0 o0 p0 hl0
  exact finHarCanon finLeaf.Fv finLeaf.fv (QC.posGen (bOfL B 1) 19 6 3 24)
    (fun rc ↦ QC.fvGen 19 6 9 rc) fpGenHorner10 6 _ _ _
    (QC.posE2Har (bOfL B 1) 19 6 3 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (QC.fvGen_ok 19 6 9 (by norm_num)) fpGenHorner10_ok hW1
    9 18 2 1 9 (by norm_num) (by norm_num) (by norm_num) rfl
    (P17L.lvl 1) 128 (I.aLev.getD 1 0) σ s1 gate hg

theorem ccGIL_har {c : Ctx} {M : Mem} (I : InpL) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (ccGIL I B gate) fun _ ↦
      ∃ rp : RingLeafC,
        (∀ (sl : SliceClaim) (st : List StackClaim6), sl.pt.length = 21 ∧ 1 + st.length ≤ 16 →
          QC.RunsO M (layRingLeaf I.aRing) (ringPhLeaf sl st) fun out ↦
            List.ofFn sl.s = I.svT.map (ev2 M) → st.map (·.2) = I.vs.map (ev2 M) → RingLeafRep sl st M rp out) ∧
        ∀ (cs : List Ring.Claim) (lam : E2),
          List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (claimGsL I rp) cs →
          ev2 M rp.lam = lam →
          ev2 M rp.val = (Ring.batch lam cs).2 →
          Whir.MA 21 (fun y ↦ (Ring.batch lam cs).1 (y.drop 6 ++ y.take 6)) →
          QC.RunsO M (midPL0.rowLay (I.aLev.getD 0 0) ++ finPL.rowLay (I.aLev.getD 1 0))
            (whirPLeaf (Ring.batch lam cs)) fun b ↦ b = true := by
  unfold ccGIL levCallL
  refine hsA_bind (ringPhaseLeafHar I.svT I.vs I.aRing gate) fun rp hR ↦ ?_
  refine hsA_bind (levelHarWCanon midLeaf0.L 16 midLeaf0.vals
    (QC.posGen (bOfL B 0) 21 6 6 38) (valsGenW64 true 21 6 15)
    (QC.posE2Har (bOfL B 0) 21 6 6 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun c' M' rc rs h ↦ valsGenW64_ok true 21 6 15 (by norm_num) 38 c' M' rc rs h)
    9 midLeaf0.ht midLeaf0.wd 0 midLeaf0.gO midLeaf0.gQ 6 (by decide) (by decide) (by decide)
    (P17L.lvl 0) 64 (P17L.lvl 1).lv (I.aLev.getD 0 0) gate hg) fun ⟨r0, c0, p0⟩ ⟨hr0Len, h0⟩ ↦ ?_
  refine hsA_bind (glue_hsA (ko := 14) (t := 38) (n := 2 ^ 21) rp.val r0 c0) fun s1 gs1 ↦ ?_
  refine hsA_bind (finLeaf_hsA I B rp r0 c0 p0 s1 gate hg) fun _ hF ↦
    hsA_pure ⟨rp, hR, fun cs lam hGs hlam hval hma ↦ ?_⟩
  show QC.RunsO M _ (Whir.ladP Whir.chalE2 (.mid midLeaf0 (.fin finLeaf)) _ _) _
  rw [ladP_mid_eq]
  refine QC.runsO_bind h0 fun ro0 ⟨⟨rr0, rt0⟩, rw0⟩ ↦ ?_
  have hl0 : ro0.1.length = 6 := rr0.length_eq.symm.trans hr0Len
  refine QC.runsO_mono (hF cs lam hGs hlam hma ro0.1 ro0.2 hl0 _) fun b hb ↦ hb ⟨rfl, rr0, rt0, rw0⟩ ?_
  rw [gs1 _ _ rr0 rt0, hval, hl0]; rfl

theorem hs_ccPreL {c : Ctx} {M : Mem} (t : TreeOutC) :
    Hs c M (ccPreL t) fun pr ↦ ev2 M pr.1 = 0 ∧ ev2 M pr.2.1 = 1 ∧
      pr.2.2.map (ev2 M) = (List.range 4).map fun m ↦
        E2V.eqAtF (t.ρ.map (ev2 M)) 0 * ev2 M ⟨t.δ.getD m pr.1.re, pr.1.re⟩ + ev2 M (t.dd.getD m pr.1) := by
  unfold ccPreL
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_bind (QC.hs_eqAtG hz (ev2_one' hone) t.ρ 0) fun e he ↦
    hs_bind (QC.hs_mapB_eq (g := fun m ↦ E2V.eqAtF (t.ρ.map (ev2 M)) 0 *
        ev2 M ⟨t.δ.getD m z.re, z.re⟩ + ev2 M (t.dd.getD m z)) (List.range 4)
      fun m _ ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by rw [ev2_mul hr, he]) fun tv htv ↦
      hs_pure ⟨QC.ev2_of_zero hz, ev2_one' hone, htv⟩

theorem tree_claimsL_ok {M : Mem} {I : InpL} {ot : Lvm6.K.TreeOut} (h : Digest) (eR : I.tRho.map (ev2 M) = ot.ρ) :
    List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (treeClaimGsL I) (toSLeaf h ot).claims := by
  have e8 : List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) := List.range_add (n := 4) (m := 4)
  simp only [treeClaimGsL, toSLeaf, treeColsLeaf, e8, List.map_append, List.map_map, List.append_assoc]
  refine forall₂_app (forall₂_map_map _ _ _ fun m hm ↦ ?_)
    (forall₂_app (forall₂_map_map _ _ _ fun m hm ↦ ?_) (forall₂_map_map _ _ _ fun m hm ↦ ?_))
  · have hm' : m < 4 := List.mem_range.mp hm
    refine (QC.eqBitsClaim_ok (· = M) I.tRho ot.ρ (2 * m) 4 0 (fun _ hM ↦ by rw [hM]; exact eR)).congr fun X ↦ ?_
    show eqPt (ot.ρ ++ E2V.bitsF (2 * m) 4) X = eqPt (ot.ρ ++ ([0] ++ E2V.bitsF m 3)) X
    rw [show (4 : ℕ) = 3 + 1 from rfl, E2V.bitsF_two_mul]; rfl
  · have hm' : m < 4 := List.mem_range.mp hm
    refine (QC.eqBitsClaim_ok (· = M) I.tRho ot.ρ (2 * (4 + m)) 4 0 (fun _ hM ↦ by rw [hM]; exact eR)).congr fun X ↦ ?_
    show eqPt (ot.ρ ++ E2V.bitsF (2 * (4 + m)) 4) X = eqPt (ot.ρ ++ ([0] ++ E2V.bitsF (4 + m) 3)) X
    rw [show (4 : ℕ) = 3 + 1 from rfl, E2V.bitsF_two_mul]; rfl
  · have hm' : m < 4 := List.mem_range.mp hm
    refine (QC.eqBitsClaim_ok (· = M) [] [] ((4 + m) * 2 ^ 18) 21 0 (fun _ _ ↦ rfl)).congr fun X ↦ ?_
    show eqPt ([] ++ E2V.bitsF ((4 + m) * 2 ^ 18) 21) X = eqPt (E2V.bitsF 0 18 ++ E2V.bitsF (4 + m) 3) X
    rw [List.nil_append, show (21 : ℕ) = 18 + 3 from rfl, bitsF_hi]

/-! ## 4. `BITS`, `PoW`, `decAt_leaf`, and `copyAcc_VLeaf` (parameterized by abstract `ly : Lay`) -/

section BitsPowL

open Lvm6.Node.BitsS Lvm.BitsTab Lvm.QTyped Lvm.SigBits

theorem bitsOutsLP {ly : Lay} {z : ℕ → FK}
    (hb : ∀ S ∈ bitsSpecsSL soRL, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ ly.aux ∧ outBlk6 S w x ∈ ly.aux)
    (hrow : ∀ blk ∈ ly.aux, ∀ r ∈ blk.rows, ARowHolds ly z 0 r) :
    ∀ S ∈ bitsSpecsSL soRL, ∀ x < S.n, ∃ wv : FK, (S.rd = true → (memOf ly z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf ly z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  intro S hS x hx
  obtain ⟨w, hbo, hou⟩ := hb S hS x hx
  exact rowBlk6_sound ly z S w x (hrow _ hbo) (hrow _ hou)

theorem sigBitsLP {ly : Lay} {z : ℕ → FK}
    (hb : ∀ S ∈ bitsSpecsSL soRL, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ ly.aux ∧ outBlk6 S w x ∈ ly.aux)
    (hrow : ∀ blk ∈ ly.aux, ∀ r ∈ blk.rows, ARowHolds ly z 0 r) :
    SigBits sigI soRL (memOf ly z).k :=
  sigBits_of_outs _ sigI soRL (fun _ ↦ noPl) (bitsSpecsSL soRL)
    (fun B hB ↦ List.mem_append_left _ (List.mem_append_left _ hB))
    ⟨by decide, by decide⟩ (bitsOutsLP hb hrow)

theorem posOutLP {ly : Lay} {z : ℕ → FK}
    (hb : ∀ S ∈ bitsSpecsSL soRL, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ ly.aux ∧ outBlk6 S w x ∈ ly.aux)
    (hrow : ∀ blk ∈ ly.aux, ∀ r ∈ blk.rows, ARowHolds ly z 0 r)
    {k : ℕ} (hk : k < opensP17L.length) {l : ℕ} (hl : l < 2) {q : ℕ} (hq : q < nDrawsL k) {zz : ℕ} (hzz : zz < 64) :
    (memOf ly z).k (posOutL k q (64 * l + zz)) =
      ⟨(BOut.bit zz).word ((memOf ly z).k (sbC + ansLane6 PL ((opensP17L.getD k default).pd0 + q) + l)).val⟩ := by
  have hS : posSpecL k l ∈ bitsSpecsSL soRL := by
    simp only [bitsSpecsSL]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩))
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp
  obtain ⟨wv, h1, h2⟩ := bitsOutsLP hb hrow _ hS q hq
  have hout : (posSpecL k l).out zz = .bit zz := Lvm.SigBits.getD_bit hzz
  have := h2 zz (by simp [posSpecL, hzz]) (by rw [hout]; exact hzz)
  rw [hout] at this
  have e : (memOf ly z).k (sbC + ansLane6 PL ((opensP17L.getD k default).pd0 + q) + l) = wv := h1 rfl
  rw [e]
  exact this

theorem draw_factsL {k : ℕ} (hk : k < opensP17L.length) {j : ℕ} (hj : j < (opensP17L.getD k default).t) :
    (opensP17L.getD k default).pd0 + j / (opensP17L.getD k default).per < PL.length ∧
      j % (opensP17L.getD k default).per * (opensP17L.getD k default).h + (opensP17L.getD k default).h ≤ 128 := by
  set o := opensP17L.getD k default with ho
  have hmem : o ∈ opensP17L := by
    rw [ho, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  have hOK := opensOKP17L
  simp only [opensOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hOK
  obtain ⟨⟨-, hlen⟩, hplan⟩ := hOK.1 o hmem
  have hq := qOkSP17L
  simp only [qOkS6, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨hpath, -⟩, -⟩, -⟩, -⟩ := hq.2 o hmem
  have hy : 1 < 1 + o.path := by omega
  have hjt : j * (1 + o.path) + 1 < o.t * (1 + o.path) := by
    have : (j + 1) * (1 + o.path) ≤ o.t * (1 + o.path) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hiP : o.i0 + (j * (1 + o.path) + 1) < PL.length := lt_of_lt_of_le (Nat.add_lt_add_left hjt _) hlen
  have hent := Lvm6.Node.Asm.getD_of_drop_take hplan hjt
  rw [Open6Q.plan_getD o hj hy, if_neg (by omega)] at hent
  have he := streamOk6_entry streamOkP17L hiP
  rw [hent] at he
  simp only [entryOk6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hsh⟩, hpd⟩, -⟩, -⟩ := he
  exact ⟨lt_trans hpd hiP, hsh⟩

theorem posBitsLP {ly : Lay} {z : ℕ → FK}
    (hb : ∀ S ∈ bitsSpecsSL soRL, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ ly.aux ∧ outBlk6 S w x ∈ ly.aux)
    (hrow : ∀ blk ∈ ly.aux, ∀ r ∈ blk.rows, ARowHolds ly z 0 r) :
    ∀ k < opensP17L.length, ∀ j < (opensP17L.getD k default).t, ∀ zb < (opensP17L.getD k default).h,
      (memOf ly z).k (bitBase6 opensP17L lay6L k + (opensP17L.getD k default).h * j + zb) =
        if ansBit6 PL (wsOf (memOf ly z)) ((opensP17L.getD k default).pd0 + j / (opensP17L.getD k default).per)
          (j % (opensP17L.getD k default).per * (opensP17L.getD k default).h + zb) then 1 else 0 := by
  intro k hk j hj zb hzb
  obtain ⟨hdraw, hsh⟩ := draw_factsL hk hj
  have hmem : opensP17L.getD k default ∈ opensP17L := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  have hper : 0 < (opensP17L.getD k default).per := by
    simpa using List.all_eq_true.mp opensPerL_true _ hmem
  generalize hO : opensP17L.getD k default = o at hdraw hsh hper hj hzb ⊢
  have hh : 0 < o.h := by omega
  have hn128 : j % o.per * o.h + zb < 128 := by omega
  have hq : j / o.per < nDrawsL k := by
    rw [nDrawsL, hO]
    have hmul : (j / o.per + 1) * o.per ≤ o.t + o.per - 1 := by
      have := Nat.div_mul_le_self j o.per; rw [Nat.add_mul, Nat.one_mul]; omega
    exact (Nat.lt_div_iff_mul_lt hper).mpr (by rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
  have hout := posOutLP hb hrow hk (l := (j % o.per * o.h + zb) / 64) (by omega) hq
    (zz := (j % o.per * o.h + zb) % 64) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod, hO] at hout
  have hnUsed : j % o.per * o.h + zb < usedBitsL k := by
    rw [usedBitsL, hO]
    have : (j % o.per + 1) * o.h ≤ o.per * o.h := Nat.mul_le_mul_right _ (Nat.mod_lt j hper)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hdiv : (j % o.per * o.h + zb) / o.h = j % o.per := by
    rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt hzb, Nat.add_zero]
  have hmod : (j % o.per * o.h + zb) % o.h = zb := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hzb]
  have hjrec : j / o.per * o.per + (j % o.per * o.h + zb) / o.h = j := by
    rw [hdiv, Nat.mul_comm, Nat.div_add_mod]
  have hpo : posOutL k (j / o.per) (j % o.per * o.h + zb) = bitBase6 opensP17L lay6L k + o.h * j + zb := by
    unfold posOutL
    simp only [hO, hnUsed, hjrec, hj, and_self, ite_true, hmod]
  rw [hpo] at hout
  rw [hout]
  have hwlen : hashedLen6 PL ≤ 8 * (wsOf (memOf ly z)).length := by
    rw [wsOf_length, cdConsts_P17L.2.2.2.2.2.1]; decide
  have hbound : ansLane6 PL (o.pd0 + j / o.per) + (j % o.per * o.h + zb) / 64 < 2 ^ 16 := by
    have := Lvm6.Q.ansLane6_bound streamOkP17L hwlen hdraw
    rw [wsOf_length] at this; omega
  unfold ansBit6
  rw [lw, Lvm6.Node.Asm.wsOf_getD _ hbound, ← Nat.add_assoc]
  exact Lvm.QSig.SigH.w64_bit _ (Nat.mod_lt _ (by decide))

theorem projectedLinksCanonLP {ly : Lay} {z : ℕ → FK}
    (hb : ∀ S ∈ bitsSpecsSL soRL, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ ly.aux ∧ outBlk6 S w x ∈ ly.aux)
    (hrow : ∀ blk ∈ ly.aux, ∀ r ∈ blk.rows, ARowHolds ly z 0 r) :
    ProjectedLinksCanon PL lay6L opensP17L (memOf ly z) := by
  apply projectedLinksCanon_of_bits
  intro o ho x hx
  let S := canonProjectionSpec PL lay6L o
  have hS : S ∈ bitsSpecsSL soRL := List.mem_append_right _ (List.mem_map_of_mem ho)
  obtain ⟨wv, read, output⟩ := bitsOutsLP hb hrow S hS x hx
  have first : 0 < S.outs.length := by change 0 < 1; decide
  have valid : (S.out 0).Valid := by change (BOut.fld 28 36 28).Valid; norm_num [BOut.Valid]
  have row := output 0 first valid
  rw [← read rfl] at row
  exact row

theorem powG64L {i : ℕ} (hi : i < PL.length) {st g : ℕ} (hk : (PL.getD i default).k = .fs st g) : g ≤ 64 := by
  have hm : PL.getD i default ∈ PL := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have h := List.all_eq_true.mp powG64BL_true _ hm
  rw [hk] at h
  exact of_decide_eq_true h

theorem powLanesL_of_rows {ly : Lay} {z : ℕ → FK} {ws : List Word}
    (hpow : ∀ a ∈ powAnsL, ∃ bw, powBlk a.2 bw a.1 ∈ ly.aux)
    (hrow : ∀ blk ∈ ly.aux, ∀ r ∈ blk.rows, ARowHolds ly z 0 r)
    (hstream : ∀ j < 2 ^ 16, (memOf ly z).k (sbC + j) = laneK ws j)
    (hw : hashedLen6 PL ≤ 8 * ws.length) (hwl : ws.length ≤ 2 ^ 16) : PowLanes6 PL ws := by
  intro i hi st g hk
  by_cases hg0 : g = 0
  · subst hg0; exact (ws.getD _ 0).isLt
  have hmem : (sbC + ansLane6 PL i, g) ∈ powAnsL := by
    rw [powAnsL, Lvm6.Node.Dep.powAnsOf_eq]
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [hk]; simp only [if_pos (Nat.one_le_iff_ne_zero.mpr hg0)]
  obtain ⟨bw, hb⟩ := hpow _ hmem
  have h1 := powRange_sem ly z 0 g (powG64L hi hk) (fun j ↦ .word (bw + j) 0)
    (.cell ⟨.K, sbC + ansLane6 PL i + 2, []⟩) (fun j ↦ ⟨bw + j, 0, rfl⟩) rfl (hrow _ hb)
  have h2 : kToNat ((memOf ly z).k (sbC + (ansLane6 PL i + 2))) < 2 ^ (64 - g) := h1
  have hb4 : ansLane6 PL i + 4 ≤ ws.length := Lvm6.Q.ansLane6_bound streamOkP17L hw hi
  rw [hstream _ (by omega)] at h2
  exact h2

end BitsPowL

/-! ## 5. `famLeaf16` split, `replay_progLeaf`, and `copyAcc_VLeaf` -/

/-- Pure-Leaf_16 header derived from a Step-16 node header `x` (`c' := leafStmtF x.h x.n`, zero `pB`). -/
def hdrLeafOf (x : Hdr) : Hdr := { x with c' := leafStmtF x.h x.n.toNat, accIn := ([], 0) }

/-- Child witness of Pure-Leaf_16 read off a `P17`-shaped stack view (`STREAM_B`, `σ` at `35 * 2^10`). -/
def childLeaf (q : Stack) : Signed := ⟨reassemble6 PL (trOfSL q), trOfSL q, σOfSL q⟩

theorem reassemble6_size_gen {P : List PE6} {c : Digest} {tr : Trace} (hL : LinkOk6 P c tr)
    (hcap : ∀ e ∈ P, e.len ≤ queryCap) (hn : P.length ≤ qVlvm) : (reassemble6 P tr).size < 2 ^ 64 := by
  have hqOf : ∀ i, (qOf tr i).size ≤ queryCap := fun i ↦ by
    by_cases hi : i < tr.length
    · have hq : qOf tr i = tr[i].1 := by
        simp only [qOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [hq]; exact size_of_link hL hcap _ (List.getElem_mem hi)
    · rw [qOf, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show tr.length ≤ i by omega)]
      exact Nat.zero_le _
  have hs : (reassemble6 P tr).size = (bodyTo tr P P.length).length := Lvm6.Node.size_mk _
  have hle : (bodyTo tr P P.length).length ≤ P.length * queryCap := by
    rw [bodyTo, List.length_flatMap]
    calc ((List.range P.length).map fun i => (contrib6 tr i (P.getD i default)).length).sum
        ≤ ((List.range P.length).map fun _ => queryCap).sum :=
          List.sum_le_sum fun i _ => (Lvm6.Node.contrib6_length tr i _).trans (hqOf i)
      _ = P.length * queryCap := Lvm6.Node.sum_const_range _ _
  rw [hs]
  calc _ ≤ P.length * queryCap := hle
    _ ≤ qVlvm * queryCap := Nat.mul_le_mul_right _ hn
    _ < 2 ^ 64 := by simp [qVlvm, queryCap]

theorem famLeaf16_parts {c : Ctx} {M : Mem} (h : OkAt c M famLeaf16 ⟨nK, 0⟩) :
    ∃ p1 p3,
      OkAt c M (treeG6 18 aTreeL gateC) ⟨nK, 0⟩ ∧
      OkAt c M (linkProgramCanon PL opensP17L lay6L) p1 ∧
      OkAt c M (qsigLeaf sigI sbC) pSL ∧
      OkAt c M (ccGoLeaf (treeG6 18 aTreeL gateC ⟨nK, 0⟩).1 ccbC gateC) p3 := by
  obtain ⟨h1, h2⟩ := Lvm6.Node.Dep.ok_bind' (m := treeG6 18 aTreeL gateC) h
  obtain ⟨h3, h4⟩ := Lvm6.Node.Dep.ok_bind' (m := linkProgramCanon PL opensP17L lay6L) h2
  obtain ⟨h5, h6⟩ := Lvm6.Node.Dep.ok_bind' (m := qsigLeaf sigI sbC >>= fun _ ↦ pure ()) h4
  obtain ⟨h7, -⟩ := Lvm6.Node.Dep.ok_bind' (m := qsigLeaf sigI sbC) (f := fun _ ↦ (pure () : BM Unit)) h5
  exact ⟨_, _, h1, h3, h7, h6⟩

theorem replay_progLeaf (x : List UInt8) {vc vt vr vo : List V.Val} {c0 : StackClaim6} {t : TreeOut}
    {cl : StackClaim6}
    (hb0 : (hdrView P17L x).b = 0)
    (hc : afterV commitLeaf vc = some (.ret c0))
    (ht : afterV (treePhLeaf (hdrView P17L x)) vt = some (.ret t))
    (hr : afterV (ringPhLeaf t.slices (c0 :: t.claims)) vr = some (.ret cl))
    (hw : afterV (whirPLeaf cl) vo = some (.ret true)) :
    V.replay (progLeaf x) (vc ++ (vt ++ (vr ++ vo))) = true := by
  apply replay_of_afterV
  rw [progLeaf, ← List.nil_append (vc ++ _), afterV_bind_append _ (afterV_require hb0),
    afterV_bind_append _ hc, restLeaf, afterV_bind_append _ ht, afterV_bind_append _ hr]
  exact hw

private theorem rdU64_toNat_eq_le8 (bs : List UInt8) (off : ℕ) :
    (Lvm6.rdU64 bs off).toNat = le8 bs off := by
  have h1 := u64At_le8 ⟨bs.toArray⟩ off
  have h2 : Lvm.u64At ⟨bs.toArray⟩ off = (Lvm6.rdU64 bs off).toNat := by
    show (Lvm.laneAt ⟨bs.toArray⟩ off).toNat = (K.lane (Lvm.FS.kOfBytes (bs.drop off))).toNat
    rw [Lvm.VEq.toNat_laneAt]; unfold K.lane Lvm.FS.kOfBytes; rw [BF64.toBitVec_ofBitVec]
    simp only [UInt64.toNat_ofBitVec, BitVec.toNat_ofFin, Fin.val_cast, finFunctionFinEquiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Lvm.Replay.get!_bl]
    simp only [Lvm.Replay.bl, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rfl
  rw [← h2, h1]; rfl

private theorem inpRealL_fields (tC : TreeOutC) (pr1 : C2) (pr22 : List C2) :
    (inpRealL tC pr1 pr22).aRing = inpDL.aRing ∧
    (inpRealL tC pr1 pr22).aLev = inpDL.aLev ∧
    (inpRealL tC pr1 pr22).z0 = inpDL.z0 ∧
    (inpRealL tC pr1 pr22).svT = tC.s ∧
    (inpRealL tC pr1 pr22).treeX = tC.pt.take 21 ∧
    (inpRealL tC pr1 pr22).tRho = tC.ρ ∧
    (inpRealL tC pr1 pr22).vs = inpDL.y0 ++ pr22 ++ ((List.range 4).map fun m ↦ tC.dd.getD (4 + m) pr1) ++
      ((List.range 4).map fun m ↦ ⟨hdrLaneC (3 + m), pr1.re⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem leaf_cc_replay_aux (M : Mem) (tC : TreeOutC) (pr1 : C2) (pr22 : List C2) (I : InpL)
    (layR layO : List QC.OEv) (z0 y0 : List C2) (vsR vsO : List V.Val)
    (hIz0 : I.z0 = z0) (hIsvT : I.svT = tC.s) (hItreeX : I.treeX = tC.pt.take 21) (hItRho : I.tRho = tC.ρ)
    (hIvs : I.vs = y0 ++ pr22 ++ ((List.range 4).map fun m ↦ tC.dd.getD (4 + m) pr1) ++
      ((List.range 4).map fun m ↦ ⟨hdrLaneC (3 + m), pr1.re⟩))
    (hz0 : ev2 M pr1 = 0)
    (htvEq : pr22.map (ev2 M) =
      (List.range 4).map fun m ↦ E2V.eqAtF (tC.ρ.map (ev2 M)) 0 *
        ev2 M ⟨tC.δ.getD m pr1.re, pr1.re⟩ + ev2 M (tC.dd.getD m pr1))
    (htPtLen : tC.pt.length = 22) (htSLen : tC.s.length = 64)
    (ot : Lvm6.K.TreeOut) (hotRep : TreeRep M tC ot)
    (hRoot : Digest) (hRootLanes : ∀ m < 4, K.ofLane (dLane hRoot m) = kv M (hdrLaneC (3 + m)))
    (c0 : Ring.Claim) (hc0W : ∀ X, eqPt (z0.map (ev2 M)) X = c0.1 X)
    (hc0V : [c0.2] = y0.map (ev2 M))
    (hpR : QC.PowLayO M layR) (hnR : NoRows vsR) (heR : QC.OEvMatch M layR (vsR.map toEv))
    (hpO : QC.PowLayO M layO) (heO : QC.OEvMatch M layO (vsO.map toEv))
    (hRowsF : RowsF FDepLeaf [] vsO)
    (rp : RingLeafC)
    (hRingRuns : ∀ sl st, sl.pt.length = 21 ∧ 1 + st.length ≤ 16 →
      QC.RunsO M layR (ringPhLeaf sl st)
        (fun out ↦ List.ofFn sl.s = I.svT.map (ev2 M) →
          st.map (·.2) = I.vs.map (ev2 M) →
          RingLeafRep sl st M rp out))
    (hWhirRuns : ∀ cs lam,
      List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (claimGsL I rp) cs →
      ev2 M rp.lam = lam →
      ev2 M rp.val = (Ring.batch lam cs).2 →
      Whir.MA 21 (fun y ↦ (Ring.batch lam cs).1 (y.drop 6 ++ y.take 6)) →
      QC.RunsO M layO (whirPLeaf (Ring.batch lam cs)) (fun ok ↦ ok = true)) :
    ∃ cl, afterV (ringPhLeaf (toSLeaf hRoot ot).slices (c0 :: (toSLeaf hRoot ot).claims)) vsR = some (.ret cl) ∧
      afterV (whirPLeaf cl) vsO = some (.ret true) := by
  obtain ⟨hδ, hρ, hdd, -, hptT, hsT⟩ := hotRep
  have hotPt21 : (toSLeaf hRoot ot).slices.pt.length = 21 := by
    show (ot.en.pt.take 21).length = 21
    have h22 : ot.en.pt.length = 22 := by rw [← hptT, List.length_map, htPtLen]
    simp [h22]
  have hStLen : 1 + (c0 :: (toSLeaf hRoot ot).claims).length ≤ 16 := by
    simp [toSLeaf, treeColsLeaf]
  have hSvT : List.ofFn (toSLeaf hRoot ot).slices.s = I.svT.map (ev2 M) := by
    rw [hIsvT]
    show List.ofFn (fun z : Fin 64 ↦ ot.en.s.getD z 0) = tC.s.map (ev2 M)
    rw [← hsT, ofFn_getD _ _ (by rw [List.length_map, htSLen])]
  have hVs : (c0 :: (toSLeaf hRoot ot).claims).map (·.2) = I.vs.map (ev2 M) := by
    rw [hIvs]
    show c0.2 :: ((treeColsLeaf hRoot ot).map (·.2)) = _
    simp only [treeColsLeaf, List.map_append, List.map_map, Function.comp_def]
    have e1 : c0.2 :: (((List.range 4).map fun m ↦ ot.dd.getD m 0 + E2V.eqAtF ot.ρ 0 * E2V.kF (ot.δ.getD m 0)) ++
        ((List.range 4).map fun m ↦ ot.dd.getD (4 + m) 0) ++
        ((List.range 4).map fun m ↦ E2V.kF (K.ofLane (dLane hRoot m)))) =
        [c0.2] ++ ((List.range 4).map fun m ↦ ot.dd.getD m 0 + E2V.eqAtF ot.ρ 0 * E2V.kF (ot.δ.getD m 0)) ++
        ((List.range 4).map fun m ↦ ot.dd.getD (4 + m) 0) ++
        ((List.range 4).map fun m ↦ E2V.kF (K.ofLane (dLane hRoot m))) := by simp [List.append_assoc]
    rw [e1, hc0V, htvEq]
    have hzk := QC.kv_re_zero hz0
    congr 1; congr 1; congr 1
    · refine List.map_congr_left fun m _ ↦ ?_
      have hddm : ev2 M (tC.dd.getD m pr1) = ot.dd.getD m 0 := by rw [QC.ev2_getD hz0, hdd]
      have hδm : ev2 M ⟨tC.δ.getD m pr1.re, pr1.re⟩ = E2V.kF (ot.δ.getD m 0) := by
        rw [QC.ev2_mk, ← hδ, ← hzk, ← List.getD_map (f := kv M) (l := tC.δ) (n := m) (d := pr1.re), hzk]; rfl
      rw [hρ, hddm, hδm]; ring
    · refine List.map_congr_left fun m _ ↦ by rw [QC.ev2_getD hz0, hdd]
    · refine List.map_congr_left fun m hm ↦ ?_
      have hm4 := List.mem_range.mp hm
      rw [QC.ev2_mk, hzk, ← hRootLanes m hm4]; rfl
  obtain ⟨cl, hRingRet, hRingRep⟩ := afterV_of_runsO (hRingRuns _ _ ⟨hotPt21, hStLen⟩) hpR hnR heR
  obtain ⟨hclEq, hclVal⟩ := hRingRep hSvT hVs
  set cs := placeLeafC (ringOf (toSLeaf hRoot ot).slices (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)))
      (c0 :: (toSLeaf hRoot ot).claims)
  have hcsEq : cs = c0 :: ringOf (toSLeaf hRoot ot).slices (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) ::
      (toSLeaf hRoot ot).claims := rfl
  have hClaimGs : List.Forall₂ (fun G cl' ↦ QC.ClaimAt (· = M) cl' G) (claimGsL I rp) cs := by
    rw [hcsEq]
    simp only [claimGsL, List.cons_append, List.nil_append]
    refine .cons ?_ (.cons ?_ (tree_claimsL_ok _ (by rw [hItRho, hρ])))
    · intro c' M' hP X gate' _; rw [hP, hIz0]
      exact hsA_of_hs (hs_mono (QC.hs_eqClaimG z0 X gate') fun r hr ↦ by rw [hr, hc0W])
    · have hTX : I.treeX.map (ev2 M) = (toSLeaf hRoot ot).slices.pt := by
        rw [hItreeX]
        show (tC.pt.take 21).map (ev2 M) = ot.en.pt.take 21
        rw [List.map_take, hptT]
      have hR' := QC.ringClaim_ok (· = M) 21 I.treeX rp.ft rp.gt
        (toSLeaf hRoot ot).slices.pt (List.ofFn (toSLeaf hRoot ot).slices.s)
        (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) (fun _ hM'' ↦ by rw [hM'']; exact ⟨hTX, rfl, rfl⟩)
      exact hR'.congr fun X ↦ by show _ = (Ring.ringClaim _ _ _ [] _ _).1 X; rw [hotPt21]
  have hMA : Whir.MA 21 (fun y ↦ (Ring.batch (ev2 M rp.lam) cs).1 (y.drop 6 ++ y.take 6)) := by
    rw [hcsEq]
    refine MA_rot (isMA_batch _ _ fun cl' hcl' ↦ ?_) 21 6
    simp only [List.mem_cons] at hcl'
    rcases hcl' with rfl | rfl | hcl'
    · exact fun ν ↦ (isMA_eqPt _ ν).congr fun p' _ ↦ hc0W p'
    · exact isMA_ringOf _ _ _
    · simp only [toSLeaf, List.mem_map] at hcl'
      obtain ⟨c', -, rfl⟩ := hcl'
      exact fun ν ↦ isMA_eqPt _ ν
  have hclCs : cl = Ring.batch (ev2 M rp.lam) cs := hclEq
  have hWhirO := hWhirRuns cs (ev2 M rp.lam) hClaimGs rfl (hclCs ▸ hclVal) hMA
  rw [← hclCs] at hWhirO
  obtain ⟨b, hWhirRet, rfl⟩ := afterV_of_runsO_q hWhirO hpO heO (qAgree_whirPLeaf cl hRowsF)
  exact ⟨cl, hRingRet, hWhirRet⟩

/-- **Copy 1 (`Pure-Leaf_16`) acceptance theorem** parameterized by abstract `ly : Lay`. -/
theorem copyAcc_VLeaf_at (ly : Lay) (hG : guardLeafAt ly = true) (x : Hdr) (q : Stack) (hb : x.b = 1)
    (hS : SGoodLeaf q)
    (hW : Lvm6.Ty.WiringRelE (tiLeafOf ly).Q (tiLeafOf ly).lay
      ((tiLeafOf ly).zOf L6 (pwOf (tiLeafOf ly) (hdrBytes (hdrLeafOf x))) (Lvm6.Ty.toPair q).1 (Lvm6.Ty.toPair q).2)) :
    Lvm.T.accV VLeaf x.vk (leafStmt x.h x.n.toNat) (childLeaf q) = true := by
  have hSt := guardLeafAt_ok ly hG
  have hok : (tiLeafOf ly).Ok := tiLeafOf_ok hSt
  set Ti := tiLeafOf ly
  set xL := hdrLeafOf x
  set pw := pwOf Ti (hdrBytes xL)
  set p := Lvm6.Ty.toPair q
  set M := memTi Ti L6 pw p
  set ws := wsOf M
  have hrow : ∀ blk ∈ ly.aux, ∀ r ∈ blk.rows, ARowHolds ly (Ti.zOf L6 pw p.1 p.2) 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE Ti L6 pw p hok hSt.grd.noE3 hW hblk
  have hrd : ReaddOk Ti.Q M :=
    readdOk_of_chk6 Ti L6 pw p.1 p.2 hSt.asm.readd
      (nonReadd_of_tgoodE Ti L6 pw p hSt.grd.wf hSt.grd.twinsOk hSt.grd.noE3 hok hW)
  have hfl : M.k (pbC + 1) = 1 := flag_cell hSt.pub L6 xL p hb
  have hgate : gateC.val M = 1 := by
    show FE.ofK (M.k (pbC + 1)) = 1
    rw [hfl]; rfl
  have hvk : digAt M.k sigI.vk = x.vk := key_cells hSt.pub L6 xL p
  have hcL : digAt M.k sigI.cL = leafStmt x.h x.n.toNat :=
    (cp_cells hSt.pub L6 xL p).trans (congrFun (congrFun leafStmtF_eq x.h) x.n.toNat)
  have hOK := segs_of_tgoodE famLeaf16 nK 0 Ti L6 pw p rfl hSt.grd.wf hSt.grd.twinsOk hSt.grd.noE3 hok hrd hW
  obtain ⟨p1, p3, hTreeOk, hLinkOk, hSigOk, hCcOk⟩ := famLeaf16_parts hOK
  -- 1. `Q_link` (`linkProgramCanon` -> `LinkOk6 PL`, `PadOkB`, stream prefix)
  have hwsLen : ws.length = 2 ^ 16 := wsOf_length M
  have hwh : hashedLen6 PL ≤ 8 * ws.length := by rw [hwsLen, cdConsts_P17L.2.2.2.2.2.1]; decide
  have hstream : ∀ j < 2 ^ 16, M.k (sbC + j) = laneK ws j := fun j hj ↦ (laneK_wsOf M hj).symm
  have hQIn : QIn6 PL opensP17L lay6L ws M :=
    ⟨hfl, fun j hj ↦ hstream j hj,
      fun i hi ↦ qlt_of_cst_aux hSt.cst _ hi,
      posBitsLP hSt.bits hrow⟩
  have hN : (ctxOf Ti.Q).cells .K ≤ max ((ctxOf Ti.Q).cells .K) (sbC + 2 ^ 16) := le_max_left _ _
  have hNs : lay6L.sb + 2 ^ lay6L.m ≤ max ((ctxOf Ti.Q).cells .K) (sbC + 2 ^ 16) := le_max_right _ _
  have hinj : GInj (max ((ctxOf Ti.Q).cells .K) (sbC + 2 ^ 16)) := ginj6 hSt.asm
  have hLinkRaw := linkProgramCanon_lanes streamOkL6_PL PL_len2 openingSitesCanon_PL
    (qOk6_sound qOk6_PL) hQIn
    (projectedLinksCanonLP hSt.bits hrow) (by rw [hwsLen]; rfl) hinj hN hNs hLinkOk.1 hLinkOk.2
  have hLink : LinkOk6 PL (digAt M.k sigI.cL) (decode6 PL ws) :=
    linkOk6_of_mapped (Lvm6.Q.linkOkMapped_of_laneLinkMapped streamOkL6_PL hLinkRaw.1
      fun i _ _ _ _ _ _ hnode ↦ by
        cases i with
        | zero => rw [PL_get0] at hnode; cases hnode
        | succ _ => omega)
  have hStreamPre : (wordsBytes ws).take (hashedLen6 PL) = tagTrace :: traceBytes (decode6 PL ws) :=
    Lvm6.Q.stream_of_laneLinkMapped streamOkL6_PL (by have := PL_len2; omega) hLinkRaw.1
  have hPad : PadOkB (wordsBytes ws) (hashedLen6 PL) := hLinkRaw.2
  -- 2. `Q_sig` (`qsigLeaf_sound` -> `SigOk`, `ChildOkS`, `hdrCopyLeaf`)
  have hKSA := ksAliasL_of_static hSt pw q
  have hSigKS : SigKSin sigI M.k := sigKSinLeaf hS hKSA
  obtain ⟨hsig, hch, hcp, hmg, hb0k, hnk⟩ := qsigLeaf_sound ⟨by decide, by decide⟩
    ⟨hSigOk.1, hSigOk.2⟩ hfl hSigKS (sigBitsLP hSt.bits hrow) pow_inj1024
  have hmd : digAt M.k sigI.md = traceDigest (decode6 PL ws) :=
    traceDigest_leaf hS hKSA hStreamPre hPad (by rw [wordsBytes_length]; exact hwh) (hML hSt pw q)
  rw [hmd, hvk] at hsig
  -- 3. Header check (`isS`, `hdrOkWithM`, `RootLanes`)
  obtain ⟨hIsS, hHdrOk, hRootLanes⟩ := hdrOkLeaf_of_cells hLink
    (fun j hj ↦ hstream j (by omega)) hcp hmg hb0k hnk hch hvk rfl
  rw [hcL] at hHdrOk hLink
  -- 4. PoW lanes (`PowLanes6 PL ws` -> `PowOK6 PL`)
  have hPowLanes : PowLanes6 PL ws := powLanesL_of_rows hSt.pow hrow hstream hwh (by omega)
  have hPow6 : PowOK6 PL (decode6 PL ws) := powOK6_of_lanes streamOkP17L hwh hPowLanes
  -- 5. Tree + CC HARs -> `FLeaf πL (accOfL πL τL) = true`
  set tC := (treeG6 18 aTreeL gateC ⟨nK, 0⟩).1
  have hTreeRuns : Runs M (layItems (treeItems 18) aTreeL) (Lvm6.K.treeProg 18) (TreeRep M tC) :=
    treeHar 18 (by norm_num) aTreeL gateC (ctxOf Ti.Q) M hgate ⟨nK, 0⟩ hTreeOk.1 hTreeOk.2
  obtain ⟨htPtLen, htSLen⟩ := hsA_treeG6_shape 18 aTreeL (by norm_num) gateC hgate ⟨nK, 0⟩ hTreeOk.1 hTreeOk.2
  have hM' : ∀ j < ws.length, M.k j = laneK ws j := fun j hj ↦ by
    simpa only [sbC, Nat.zero_add] using hstream j (by omega)
  obtain ⟨⟨hpT, hnT, heT⟩, -⟩ := splitL hwh hM' hPowLanes
  obtain ⟨hpR, hnR, heR⟩ := ring_slotsL hwh hM' hPowLanes
  obtain ⟨hpO, heO⟩ := open_slotsL hwh hM' hPowLanes
  obtain ⟨c0, hc0Ret, hc0W, hc0V⟩ := commitL_ret_and_claim0 hwh hM' hPowLanes
  set πL := reassemble6 PL (decode6 PL ws)
  set xHdr := (Lvm.Replay.bl πL).take (V.hdrLen (toVL P17L))
  have hHdrEq : xHdr = Lvm6.Q.hdrOf6 (decode6 PL ws) := by
    obtain ⟨rest, hr⟩ := bl_reassemble_gen PL_get0 PL_get1 PL_len2 (decode6 PL ws)
    have hsz1 : (qOf (decode6 PL ws) 1).size = 856 := by
      have := (hLink.2 1 (by rw [hLink.1]; exact PL_len2)).1
      rw [this, PL_get1]; decide
    have hlenH : (Lvm6.Q.hdrOf6 (decode6 PL ws)).length = 824 := by
      rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, hsz1]
    show ((Lvm.Replay.bl πL).take 824) = _
    rw [hr, show (824 : ℕ) = (Lvm6.Q.hdrOf6 (decode6 PL ws)).length from hlenH.symm, List.take_left]
  have hxb0 : (hdrView P17L xHdr).b = 0 := by
    have h0len : (PL.getD 0 default).len = 7 := by rw [PL_get0]
    have h1len : (PL.getD 1 default).len = 856 := by rw [PL_get1]; decide
    have hb8 : le8 (Lvm6.Q.hdrOf6 (decode6 PL ws)) 8 = 0 := by
      rw [show (8 : ℕ) = 8 * 1 from rfl, le8_hdr h0len PL_len2 (by omega),
        ← laneK_val, ← hstream (Lvm6.Q.hdrW 1) (by simp [Lvm6.Q.hdrW, seedW]), hb0k]; decide
    rw [hHdrEq]
    show Lvm6.rdU64 (Lvm6.Q.hdrOf6 (decode6 PL ws)) 8 = 0
    apply UInt64.toNat_inj.mp
    rw [rdU64_toNat_eq_le8, hb8]; rfl
  obtain ⟨ot, hotRet, hotRep⟩ := afterV_of_runs hTreeRuns hpT hnT heT
  have hTreePh : afterV (treePhLeaf (hdrView P17L xHdr)) (segTL ws) = some (.ret (toSLeaf (hdrView P17L xHdr).h ot)) := by
    rw [treePhLeaf, ← List.append_nil (segTL ws), afterV_bind_append _ hotRet]; rfl
  obtain ⟨hPreOk, hCcGIOk⟩ := Lvm6.Node.Dep.ok_bind' (m := ccPreL tC) hCcOk
  obtain ⟨hz0, -, htvEq⟩ := hs_ccPreL tC p3 hPreOk.1
  set pr := (ccPreL tC p3).1
  obtain ⟨rp, hRingRuns, hWhirRuns⟩ := ccGIL_har (inpRealL tC pr.1 pr.2.2) ccbC gateC hgate (p3.adv (ccPreL tC p3).2) hCcGIOk.1 hCcGIOk.2
  have hRL : ∀ m < 4, K.ofLane (dLane (hdrView P17L xHdr).h m) = kv M (hdrLaneC (3 + m)) := by
    intro m hm; rw [hHdrEq]; exact hRootLanes m hm
  obtain ⟨hIf1, hIf2, hIf3, hIf4, hIf5, hIf6, hIf7⟩ := inpRealL_fields tC pr.1 pr.2.2
  have hIR : (inpRealL tC pr.1 pr.2.2).aRing = aRingL := hIf1.trans aRingL_eq
  have hI0 : (inpRealL tC pr.1 pr.2.2).aLev.getD 0 0 = aOL0 := by rw [hIf2, aLevL_eq]; rfl
  have hI1 : (inpRealL tC pr.1 pr.2.2).aLev.getD 1 0 = aOL1 := by rw [hIf2, aLevL_eq]; rfl
  have hRLO : rowLayOL = midPL0.rowLay aOL0 ++ finPL.rowLay aOL1 := by unfold rowLayOL; rfl
  rw [hRLO] at hpO heO
  rw [hIR] at hRingRuns
  rw [hI0, hI1] at hWhirRuns
  obtain ⟨cl, hRingRet, hWhirRet⟩ := leaf_cc_replay_aux M tC pr.1 pr.2.2 (inpRealL tC pr.1 pr.2.2)
    (layRingLeaf aRingL) (midPL0.rowLay aOL0 ++ finPL.rowLay aOL1) inpDL.z0 inpDL.y0 (segRL ws) (segOL ws)
    hIf3 hIf4 hIf5 hIf6 hIf7
    hz0 htvEq htPtLen htSLen ot hotRep (hdrView P17L xHdr).h hRL c0 hc0W hc0V
    hpR hnR heR hpO heO (rowsF_segOL ws) rp hRingRuns hWhirRuns
  have hReplay : V.replay (progLeaf xHdr) ((accOfL πL (decode6 PL ws)).map (V.NV.val πL)).reverse = true := by
    rw [split_accL ws]
    exact replay_progLeaf xHdr hxb0 hc0Ret hTreePh hRingRet hWhirRet
  have hFLeaf : FLeaf πL (accOfL πL (decode6 PL ws)) = true := by
    rw [FLeaf_eq]; exact hReplay
  have hπLt : πL.size < 2 ^ 64 := reassemble6_size_gen hLink cap_PL len_PL_le
  have hAcc := accV_VLeaf_of_link hIsS hLink hHdrOk hPow6 hFLeaf hπLt hsig
  obtain ⟨htrEq, hσEq⟩ := readersL hSt pw q
  have hChEq : childLeaf q = ⟨πL, decode6 PL ws, sigAt' M.k sigI.sg⟩ := by
    unfold childLeaf; rw [htrEq, hσEq]
  rw [hChEq]
  exact hAcc

/-- **Deployed Copy 1 (`Pure-Leaf_16`) acceptance theorem** at `layLeaf16`. -/
theorem copyAcc_VLeaf (hG : guardLeaf = true) (x : Hdr) (q : Stack) (hb : x.b = 1)
    (hS : SGoodLeaf q)
    (hW : Lvm6.Ty.WiringRelE tiLeaf.Q tiLeaf.lay
      (tiLeaf.zOf L6 (pwOf tiLeaf (hdrBytes (hdrLeafOf x))) (Lvm6.Ty.toPair q).1 (Lvm6.Ty.toPair q).2)) :
    Lvm.T.accV VLeaf x.vk (leafStmt x.h x.n.toNat) (childLeaf q) = true :=
  copyAcc_VLeaf_at layLeaf16 hG x q hb hS hW

end Lvm6.Leaf.Asm
