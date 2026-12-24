import Lvm6Inner4Q
import Lvm6DataLayInner4
import Lvm6VPhiInner4
import PackedBundle0138
import PackedBundle0250
import PackedBundle0248
import PackedBundle0245Part1
import Lvm6NodeKS
import Lvm6VPhiChkG
import PackedBundle0237Part1
import PackedBundle0245
import Lvm6Chk
import PackedBundle0240Part1
import PackedBundle0105
import Lvm6GspKS
import PackedBundle0200

section ScopeLvm6Inner4Asm
-- Milestone B3-1: Deployed `Leaf4_2222` (`b = 0`, `M = 21`, `ht = [22, 22]`, `q = [26, 15]`) and
-- `Pure4_2222` (`b = 2`, `M = 21`, `κs = 12`, `ht = [22, 22]`, `q = [26, 15]`) layouts, typed instances,
-- and fast runtime static guards (`guardLeaf4`, `guardPure4`) with proved soundness (`StaticOkLeaf4`, `StaticOkPure4`).














set_option autoImplicit false

namespace Lvm6.Inner4Ary.Asm

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.T Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink Lvm.Bits Lvm.BitsTab Lvm.KG
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep Lvm6.LayData
open Lvm6.Inner4Ary
open Lvm6.Ty (L6)

/-! ## 1. Deployed `Leaf4_2222` (`b = 0`) layout, typed instance, and runtime static guard (`guardLeaf4`) -/

/-- Decoded layout parameters of `progLeaf4` (`Lvm6DataLayInner4`). -/
def layPLeaf4 : Option LayP := LayP.ofHex Lvm6.Inner4Ary.Data.layHexLeaf4

/-- Base layout of `progLeaf4` without auxiliary blocks. -/
def layRLeaf4 : Lay := match layPLeaf4 with
  | some p => layOfP p [] cstOfLeaf4
  | none => default

/-- Deployed `Leaf4_2222` layout (`layLeaf4`), with `aux` and `cst` reconstructed from `powAnsLeaf4`/`bitsSpecsLeaf4`. -/
def layLeaf4 : Lay := match layPLeaf4 with
  | some p => { layRLeaf4 with aux := auxOfInner4 powAnsLeaf4 (bitsSpecsLeaf4 soRLeaf4) (auxBaseArr p.auxBase.toArray) }
  | none => default

/-- Typed instance of `Leaf4` placed at Copy `copy ∈ {0, 1}` on `Pure4`'s `M = 21` stack
(parameterized by an abstract `lay` to prevent kernel unfolding of hex). -/
def tiLeaf4At (copy : ℕ) (lay : Lay) : Lvm6.Ty.TInst6 :=
  ⟨progLeaf4, lay, regW6 (regTgt4 copy false lay) lay .com, ksWOf4 copy false lay,
    regW6 (regTgt4 copy false lay) lay .sflat, regW6 (regTgt4 copy false lay) lay .sigma, fun _ ↦ 0⟩

/-- Copy-0 typed instance of `Leaf4` parameterized by an abstract `lay`. -/
abbrev tiLeaf4Of (lay : Lay) : Lvm6.Ty.TInst6 := tiLeaf4At 0 lay

/-- Copy-1 typed instance of `Leaf4` parameterized by an abstract `lay`. -/
abbrev tiLeaf4Copy1Of (lay : Lay) : Lvm6.Ty.TInst6 := tiLeaf4At 1 lay

/-- Deployed Copy-0 `Leaf4` typed instance (`tiLeaf4`). -/
def tiLeaf4 : Lvm6.Ty.TInst6 := tiLeaf4Of layLeaf4

/-- Deployed Copy-1 `Leaf4` typed instance (`tiLeaf4Copy1`). -/
def tiLeaf4Copy1 : Lvm6.Ty.TInst6 := tiLeaf4Copy1Of layLeaf4

def powAuxInLeaf4B (lay : Lay) : Bool :=
  decide (powAnsLeaf4.length ≤ lay.aux.length) &&
    (powAnsLeaf4.zip lay.aux).all fun p ↦ isPowBlkB p.1.2 p.1.1 p.2

theorem powAuxInLeaf4B_sound {lay : Lay} (h : powAuxInLeaf4B lay = true) :
    ∀ a ∈ powAnsLeaf4, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux := by
  intro a ha
  simp only [powAuxInLeaf4B, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, hb, hp⟩ := zip_all_exists h.1 h.2 a ha
  simp only [isPowBlkB, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨blkBw b, ablk_eq hp.1 hp.2 ▸ hb⟩

def qltCstLeaf4B (lay : Lay) : Bool :=
  decide (lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6F planLeaf4_t8 lay6Leaf4)])

theorem qltCstLeaf4B_sound {lay : Lay} (h : qltCstLeaf4B lay = true) :
    lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 planLeaf4_t8 lay6Leaf4)] := by
  have h1 := of_decide_eq_true h
  rwa [Lvm6.Q.qltData6F_eq] at h1

def bitsAuxInLeaf4B (lay : Lay) : Bool :=
  let rows := bitsRowsOf (bitsSpecsLeaf4 soRLeaf4)
  decide (powAnsLeaf4.length + 2 * rows.length ≤ lay.aux.length) &&
    (rows.zipIdx).all fun ri ↦
      let k := powAnsLeaf4.length + 2 * ri.2
      let b1 := lay.aux.getD k default
      let b2 := lay.aux.getD (k + 1) default
      let w := blkBw b1
      decide (b1.l = (boolBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b1.rows.map ARow.ops = (boolBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops) &&
        decide (b2.l = (outBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b2.rows.map ARow.ops = (outBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops)

theorem bitsAuxInLeaf4B_sound {lay : Lay} (h : bitsAuxInLeaf4B lay = true) :
    ∀ S ∈ bitsSpecsLeaf4 soRLeaf4, ∀ x < S.n,
      ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux := by
  intro S hS x hx
  simp only [bitsAuxInLeaf4B, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hmem : (S, x) ∈ bitsRowsOf (bitsSpecsLeaf4 soRLeaf4) :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  have hzi : ((S, x), i) ∈ (bitsRowsOf (bitsSpecsLeaf4 soRLeaf4)).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi, heq])
  have hc := hall ((S, x), i) hzi
  obtain ⟨⟨⟨h1l, h1r⟩, h2l⟩, h2r⟩ := hc
  have hk1 : powAnsLeaf4.length + 2 * i < lay.aux.length := by omega
  have hk2 : powAnsLeaf4.length + 2 * i + 1 < lay.aux.length := by omega
  refine ⟨blkBw (lay.aux.getD (powAnsLeaf4.length + 2 * i) default), ?_, ?_⟩
  · rw [← ablk_eq h1l h1r, List.getD_eq_getElem _ _ hk1]
    exact List.getElem_mem hk1
  · rw [← ablk_eq h2l h2r, List.getD_eq_getElem _ _ hk2]
    exact List.getElem_mem hk2

/-- Local `regBase6` (PT-28 Scalpel #2: avoids importing `Lvm6NodeTi` / `Lvm6DataLay0`). -/
def regBase6 (lay : Lvm.Typed.Lay) (s : Lvm.Typed.YSrc) : ℕ :=
  ((lay.yregs.find? fun r => r.src == s).map (·.base)).getD 0

/-- Local `one` wire check (PT-28 Scalpel #2: avoids importing `Lvm6VGuard` / `Lvm6DataLay0`). -/
def oneB (Ti : Lvm6.Ty.TInst6) : Bool := decide (Ti.src? Ti.lay.one = some .one)

theorem oneB_sound {Ti : Lvm6.Ty.TInst6} (h : oneB Ti = true) : Ti.src? Ti.lay.one = some .one :=
  of_decide_eq_true h

/-- Local 4-ary `yregs` layout check (`comLog = 19`, PT-28 Scalpel #2: avoids importing `Lvm6LeafLink` / `PairLeaf*`). -/
def regsLeafB (Ti : Lvm6.Ty.TInst6) (bs bg : ℕ) : Bool :=
  yDisjB Ti.lay.yregs &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, Lvm6.Ty.relayRounds, .sflat⟩]) &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨bg, Lvm6.QD.sigLog, .sigma⟩]) &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨Lvm6.QD.pubBase Ti, 10, .pub⟩]) &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 19, .com⟩]) &&
    Ti.lay.yregs.all (fun r ↦ decide (r.src ≠ .qlt))

/-- Runtime static guard for `Leaf4` at any layout `lay` (checks BOTH Copy-0 and Copy-1 KS aliases!). -/
def guardLeaf4At (lay : Lay) : Bool :=
  let ti := tiLeaf4At 0 lay
  let bs := regBase6 lay .sflat
  let bg := regBase6 lay .sigma
  Lvm6.Gsp.okBX ti.lay ti.Q &&
  oneB ti &&
  Lvm6.V.phiChkG ti.Q ti.lay Lvm6.V.phiPLeaf4 &&
  regsLeafB ti bs bg &&
  powAuxInLeaf4B ti.lay &&
  qltCstLeaf4B ti.lay &&
  pubCellsB ti &&
  bitsAuxInLeaf4B ti.lay &&
  Lvm6.Gsp.grdBX ti (cellPar6 bs bg) &&
  ksAliasPB (ksPInner4 0 false) ti &&
  ksAliasPB (ksPInner4 1 false) (tiLeaf4At 1 lay) &&
  Lvm6.Gsp.asmB6H ti

/-- **Deployed runtime static guard for `Leaf4`** (evaluated once at process startup). -/
def guardLeaf4 : Bool := guardLeaf4At layLeaf4

/-- Named static soundness facts discharged by `guardLeaf4At ly = true`. -/
structure StaticOkLeaf4At (ly : Lay) : Prop where
  lay      : (tiLeaf4Of ly).lay.okB (tiLeaf4Of ly).Q = true
  one      : (tiLeaf4Of ly).src? (tiLeaf4Of ly).lay.one = some .one
  phi      : Lvm6.V.phiChk (tiLeaf4Of ly).Q (tiLeaf4Of ly).lay Lvm6.V.phiPLeaf4 = true
  disj     : yDisjB (tiLeaf4Of ly).lay.yregs = true
  sflat    : (⟨regBase6 ly .sflat, Ty.relayRounds, .sflat⟩ : YReg) ∈ (tiLeaf4Of ly).lay.yregs
  sigma    : (⟨regBase6 ly .sigma, QD.sigLog, .sigma⟩ : YReg) ∈ (tiLeaf4Of ly).lay.yregs
  sflatReg : (tiLeaf4Of ly).lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨regBase6 ly .sflat, Ty.relayRounds, .sflat⟩]
  sigmaReg : (tiLeaf4Of ly).lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨regBase6 ly .sigma, QD.sigLog, .sigma⟩]
  pubReg   : (tiLeaf4Of ly).lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨QD.pubBase (tiLeaf4Of ly), 10, .pub⟩]
  comReg   : (tiLeaf4Of ly).lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 19, .com⟩]
  noQlt    : ∀ r ∈ (tiLeaf4Of ly).lay.yregs, r.src ≠ .qlt
  pow      : ∀ a ∈ powAnsLeaf4, ∃ bw, powBlk a.2 bw a.1 ∈ (tiLeaf4Of ly).lay.aux
  cst      : (tiLeaf4Of ly).lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 planLeaf4_t8 lay6Leaf4)]
  pub      : PubCells (tiLeaf4Of ly)
  bits     : ∀ S ∈ bitsSpecsLeaf4 soRLeaf4, ∀ x < S.n,
               ∃ w, boolBlk6 S w x ∈ (tiLeaf4Of ly).lay.aux ∧ outBlk6 S w x ∈ (tiLeaf4Of ly).lay.aux
  grd      : GrdFacts (tiLeaf4Of ly) (cellPar6 (regBase6 ly .sflat) (regBase6 ly .sigma))
  ks0      : ksAliasPB (ksPInner4 0 false) (tiLeaf4At 0 ly) = true
  ks1      : ksAliasPB (ksPInner4 1 false) (tiLeaf4At 1 ly) = true
  asm      : Lvm6.Node.Asm.AsmOk6 (tiLeaf4Of ly)

abbrev StaticOkLeaf4 : Prop := StaticOkLeaf4At layLeaf4

theorem guardLeaf4At_ok (lay : Lay) (h : guardLeaf4At lay = true) : StaticOkLeaf4At lay := by
  simp only [guardLeaf4At, Lvm6.Gsp.okBX_eq, Lvm6.V.phiChkG_eq, Lvm6.Gsp.asmB6H_eq,
    regsLeafB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hax⟩, hone⟩, hphi⟩, ⟨⟨⟨⟨⟨hd, hs⟩, hg⟩, hp⟩, hc⟩, hnq⟩⟩, hpow⟩, hqlt⟩, hpub⟩, hbits⟩, hgrd⟩, hks0⟩, hks1⟩, hasm⟩ := h
  exact ⟨hok, oneB_sound hone, hphi, hd,
    (List.mem_filter.mp (hs ▸ List.mem_singleton_self _)).1,
    (List.mem_filter.mp (hg ▸ List.mem_singleton_self _)).1,
    hs, hg, hp, hc, hnq, powAuxInLeaf4B_sound hpow, qltCstLeaf4B_sound hqlt,
    pubCellsB_sound hok hpub, bitsAuxInLeaf4B_sound hbits,
    grdB_sound hok (Lvm6.Gsp.grdB_of_grdBX hax hgrd), hks0, hks1,
    (Lvm6.Node.Asm.asmChk6 (tiLeaf4Of lay)).sound hasm⟩

theorem guardLeaf4_ok (h : guardLeaf4 = true) : StaticOkLeaf4 := guardLeaf4At_ok layLeaf4 h

theorem tiLeaf4Of_ok {lay : Lay} (h : StaticOkLeaf4At lay) : (tiLeaf4Of lay).Ok := ⟨h.lay, h.one⟩

/-! ## 2. Deployed honest 2-child `Pure4` (`b ∈ {1, 2}`) layout, typed instance, and runtime guard (`guardPure4`) -/

/-- Decoded layout parameters of 2-child `progPure4` (`Lvm6DataLayInner4`). -/
def layPPure4 : Option LayP := LayP.ofHex Lvm6.Inner4Ary.Data.layHexPure4

/-- Base layout of `progPure4` without auxiliary blocks (carries exact fixpoint `yregs`!). -/
def layRPure4 : Lay := match layPPure4 with
  | some p => layOfP p [] cstOfPure4
  | none => default

/-- Deployed 2-child `Pure4` layout (`layPure4`), with `aux` and `cst` reconstructed at `(layRLeaf4, layRPure4)`. -/
def layPure4 : Lay := match layPPure4 with
  | some p =>
    { layRPure4 with
      aux := auxOfInner4 powAnsPure4 (bitsSpecsPure4 (soRPure4 layRLeaf4 layRPure4)) (auxBaseArr p.auxBase.toArray) }
  | none => default

/-- Typed instance of 2-child `Pure4` (placed at Copy 0 with `isB2 = true`) parameterized by `(layL, layP)`. -/
def tiPure4Of (layL layP : Lay) : Lvm6.Ty.TInst6 :=
  ⟨progPure4 layL layP, layP, regW6 (regTgt4 0 true layP) layP .com, ksWOf4 0 true layP,
    regW6 (regTgt4 0 true layP) layP .sflat, regW6 (regTgt4 0 true layP) layP .sigma, fun _ ↦ 0⟩

/-- Deployed 2-child `Pure4` typed instance (`tiPure4`). -/
def tiPure4 : Lvm6.Ty.TInst6 := tiPure4Of layLeaf4 layPure4

def powAuxInPure4B (lay : Lay) : Bool :=
  decide (powAnsPure4.length ≤ lay.aux.length) &&
    (powAnsPure4.zip lay.aux).all fun p ↦ isPowBlkB p.1.2 p.1.1 p.2

theorem powAuxInPure4B_sound {lay : Lay} (h : powAuxInPure4B lay = true) :
    ∀ a ∈ powAnsPure4, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux := by
  intro a ha
  simp only [powAuxInPure4B, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, hb, hp⟩ := zip_all_exists h.1 h.2 a ha
  simp only [isPowBlkB, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨blkBw b, ablk_eq hp.1 hp.2 ▸ hb⟩

def qltCstPure4B (lay : Lay) : Bool :=
  decide (lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6F planPure4_t7 lay6Pure4)])

theorem qltCstPure4B_sound {lay : Lay} (h : qltCstPure4B lay = true) :
    lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 planPure4_t7 lay6Pure4)] := by
  have h1 := of_decide_eq_true h
  rwa [Lvm6.Q.qltData6F_eq] at h1

def bitsAuxInPure4B (layL layP : Lay) : Bool :=
  let rows := bitsRowsOf (bitsSpecsPure4 (soRPure4 layL layP))
  decide (powAnsPure4.length + 2 * rows.length ≤ layP.aux.length) &&
    (rows.zipIdx).all fun ri ↦
      let k := powAnsPure4.length + 2 * ri.2
      let b1 := layP.aux.getD k default
      let b2 := layP.aux.getD (k + 1) default
      let w := blkBw b1
      decide (b1.l = (boolBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b1.rows.map ARow.ops = (boolBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops) &&
        decide (b2.l = (outBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b2.rows.map ARow.ops = (outBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops)

theorem bitsAuxInPure4B_sound {layL layP : Lay} (h : bitsAuxInPure4B layL layP = true) :
    ∀ S ∈ bitsSpecsPure4 (soRPure4 layL layP), ∀ x < S.n,
      ∃ w, boolBlk6 S w x ∈ layP.aux ∧ outBlk6 S w x ∈ layP.aux := by
  intro S hS x hx
  simp only [bitsAuxInPure4B, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hmem : (S, x) ∈ bitsRowsOf (bitsSpecsPure4 (soRPure4 layL layP)) :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  have hzi : ((S, x), i) ∈ (bitsRowsOf (bitsSpecsPure4 (soRPure4 layL layP))).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi, heq])
  have hc := hall ((S, x), i) hzi
  obtain ⟨⟨⟨h1l, h1r⟩, h2l⟩, h2r⟩ := hc
  have hk1 : powAnsPure4.length + 2 * i < layP.aux.length := by omega
  have hk2 : powAnsPure4.length + 2 * i + 1 < layP.aux.length := by omega
  refine ⟨blkBw (layP.aux.getD (powAnsPure4.length + 2 * i) default), ?_, ?_⟩
  · rw [← ablk_eq h1l h1r, List.getD_eq_getElem _ _ hk1]
    exact List.getElem_mem hk1
  · rw [← ablk_eq h2l h2r, List.getD_eq_getElem _ _ hk2]
    exact List.getElem_mem hk2

/-- Runtime static guard for 2-child `Pure4` at any layouts `(layL, layP)`. -/
def guardPure4At (layL layP : Lay) : Bool :=
  let ti := tiPure4Of layL layP
  let bs := regBase6 layP .sflat
  let bg := regBase6 layP .sigma
  Lvm6.Gsp.okBX ti.lay ti.Q &&
  oneB ti &&
  Lvm6.V.phiChkG ti.Q ti.lay Lvm6.V.phiPPure4 &&
  regsLeafB ti bs bg &&
  powAuxInPure4B ti.lay &&
  qltCstPure4B ti.lay &&
  pubCellsB ti &&
  bitsAuxInPure4B layL ti.lay &&
  Lvm6.Gsp.grdBX ti (cellPar6 bs bg) &&
  ksAliasPB (ksPInner4 0 true) ti &&
  Lvm6.Gsp.asmB6H ti

/-- **Deployed runtime static guard for 2-child `Pure4`** (evaluated once at process startup). -/
def guardPure4 : Bool := guardPure4At layLeaf4 layPure4

/-- Named static soundness facts discharged by `guardPure4At lyL lyP = true`. -/
structure StaticOkPure4At (lyL lyP : Lay) : Prop where
  lay      : (tiPure4Of lyL lyP).lay.okB (tiPure4Of lyL lyP).Q = true
  one      : (tiPure4Of lyL lyP).src? (tiPure4Of lyL lyP).lay.one = some .one
  phi      : Lvm6.V.phiChk (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay Lvm6.V.phiPPure4 = true
  disj     : yDisjB (tiPure4Of lyL lyP).lay.yregs = true
  sflat    : (⟨regBase6 lyP .sflat, Ty.relayRounds, .sflat⟩ : YReg) ∈ (tiPure4Of lyL lyP).lay.yregs
  sigma    : (⟨regBase6 lyP .sigma, QD.sigLog, .sigma⟩ : YReg) ∈ (tiPure4Of lyL lyP).lay.yregs
  sflatReg : (tiPure4Of lyL lyP).lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨regBase6 lyP .sflat, Ty.relayRounds, .sflat⟩]
  sigmaReg : (tiPure4Of lyL lyP).lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨regBase6 lyP .sigma, QD.sigLog, .sigma⟩]
  pubReg   : (tiPure4Of lyL lyP).lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨QD.pubBase (tiPure4Of lyL lyP), 10, .pub⟩]
  comReg   : (tiPure4Of lyL lyP).lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 19, .com⟩]
  noQlt    : ∀ r ∈ (tiPure4Of lyL lyP).lay.yregs, r.src ≠ .qlt
  pow      : ∀ a ∈ powAnsPure4, ∃ bw, powBlk a.2 bw a.1 ∈ (tiPure4Of lyL lyP).lay.aux
  cst      : (tiPure4Of lyL lyP).lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 planPure4_t7 lay6Pure4)]
  pub      : PubCells (tiPure4Of lyL lyP)
  bits     : ∀ S ∈ bitsSpecsPure4 (soRPure4 lyL lyP), ∀ x < S.n,
               ∃ w, boolBlk6 S w x ∈ (tiPure4Of lyL lyP).lay.aux ∧ outBlk6 S w x ∈ (tiPure4Of lyL lyP).lay.aux
  grd      : GrdFacts (tiPure4Of lyL lyP) (cellPar6 (regBase6 lyP .sflat) (regBase6 lyP .sigma))
  ks       : ksAliasPB (ksPInner4 0 true) (tiPure4Of lyL lyP) = true
  asm      : Lvm6.Node.Asm.AsmOk6 (tiPure4Of lyL lyP)

abbrev StaticOkPure4 : Prop := StaticOkPure4At layLeaf4 layPure4

theorem guardPure4At_ok (layL layP : Lay) (h : guardPure4At layL layP = true) : StaticOkPure4At layL layP := by
  simp only [guardPure4At, Lvm6.Gsp.okBX_eq, Lvm6.V.phiChkG_eq, Lvm6.Gsp.asmB6H_eq,
    regsLeafB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hax⟩, hone⟩, hphi⟩, ⟨⟨⟨⟨⟨hd, hs⟩, hg⟩, hp⟩, hc⟩, hnq⟩⟩, hpow⟩, hqlt⟩, hpub⟩, hbits⟩, hgrd⟩, hks⟩, hasm⟩ := h
  exact ⟨hok, oneB_sound hone, hphi, hd,
    (List.mem_filter.mp (hs ▸ List.mem_singleton_self _)).1,
    (List.mem_filter.mp (hg ▸ List.mem_singleton_self _)).1,
    hs, hg, hp, hc, hnq, powAuxInPure4B_sound hpow, qltCstPure4B_sound hqlt,
    pubCellsB_sound hok hpub, bitsAuxInPure4B_sound hbits,
    grdB_sound hok (Lvm6.Gsp.grdB_of_grdBX hax hgrd), hks,
    (Lvm6.Node.Asm.asmChk6 (tiPure4Of layL layP)).sound hasm⟩

theorem guardPure4_ok (h : guardPure4 = true) : StaticOkPure4 := guardPure4At_ok layLeaf4 layPure4 h

theorem tiPure4Of_ok {layL layP : Lay} (h : StaticOkPure4At layL layP) : (tiPure4Of layL layP).Ok := ⟨h.lay, h.one⟩

/-- Combined runtime startup guard for BOTH `Leaf4_2222` (`b = 0`) and `Pure4_2222` (`b = 2`) plus
their fast 2-level `(7+4) x (6+5)` `Phi_Q` plans (`fast2LOkLeaf4`, `fast2LOkPure4`). -/
def guardInner4All : Bool :=
  guardLeaf4 && guardPure4 && Lvm6.V.fast2LOkLeaf4 && Lvm6.V.fast2LOkPure4

theorem guardInner4All_ok (h : guardInner4All = true) :
    StaticOkLeaf4 ∧ StaticOkPure4 ∧ Lvm6.V.fast2LOkLeaf4 = true ∧ Lvm6.V.fast2LOkPure4 = true := by
  simp only [guardInner4All, Bool.and_eq_true] at h
  exact ⟨guardLeaf4_ok h.1.1.1, guardPure4_ok h.1.1.2, h.1.2, h.2⟩

end Lvm6.Inner4Ary.Asm

end ScopeLvm6Inner4Asm

section ScopeLvm6VGuard
-- The shape-B instance has its own static guard. Retain the shared dependencies.

















end ScopeLvm6VGuard

section ScopeLvm6CertMA
-- The packed instance uses the shape-B multiaffinity proof.




end ScopeLvm6CertMA
