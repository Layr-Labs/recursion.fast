import Lvm6Inner4Q
import Lvm6DataLayInner4
import Lvm6VPhiInner4
import Lvm6VMulB
import PackedBundle0250
import PackedBundle0245Part1
import Lvm6NodeKS
import Lvm6VPhiChkG
import PackedBundle0237Part1
import Lvm6Chk
import PackedBundle0240Part1
import LvmQSigPre
import Lvm6GspKS
import Lvm6PhBTyCheck
import Lvm6Inner4Link

section BroadPackedBundle0252Part1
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
def guardPure4 : Bool :=
  let ti := tiPure4
  let bs := regBase6 layPure4 .sflat
  let bg := regBase6 layPure4 .sigma
  Lvm6.Gsp.okBX ti.lay ti.Q &&
  oneB ti &&
  Lvm6.V.phiChkG ti.Q ti.lay Lvm6.V.phiPPure4 &&
  regsLeafB ti bs bg &&
  powAuxInPure4B ti.lay &&
  qltCstPure4B ti.lay &&
  pubCellsB ti &&
  bitsAuxInPure4B layLeaf4 ti.lay &&
  Lvm6.Gsp.grdBX ti (cellPar6 bs bg) &&
  ksAliasPB (ksPInner4 0 true) ti &&
  Lvm6.Gsp.asmB6H ti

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
end BroadPackedBundle0252Part1

section BroadLvm6Inner4Cert
-- Milestone B3-1: End-to-end `VInner4` (`0x02`) concrete `Inner4InteractiveBound` instantiation,
-- guarded `StaticOkLeaf4 ∧ StaticOkPure4` compiler (`ks_inner4_guarded`), zero-hypothesis concrete
-- `RecursionFast.KS` theorems at BOTH `logCap = 2^96` and `logCap = 2^120`, and top-level B3-1 gate target.



set_option autoImplicit false

namespace Lvm6.Inner4Ary

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Inner4Ary.Asm Lvm6.TwoLevel Lvm6.Whir Lvm6.V
open scoped NNReal ENNReal

/-! ## 1. `AllLeavesFalse` & guarded 3-mode decision wrapper (`guardGate4`) -/

/-- Predicate asserting that every terminal `.ret` leaf of an `OProg Bool` is `false`. -/
inductive AllLeavesFalse : OProg Bool → Prop where
  | ret : AllLeavesFalse (.ret false)
  | query (q : ByteArray) (k : Digest → OProg Bool) :
      (∀ a, AllLeavesFalse (k a)) → AllLeavesFalse (.query q k)

theorem AllLeavesFalse.runLog_ne_true {log : Log} {p : OProg Bool} (h : AllLeavesFalse p) :
    p.runLog log ≠ some true := by
  induction h with
  | ret => simp [OProg.runLog]
  | query q k _ ih =>
    simp only [OProg.runLog]
    cases hfind : log.find? (fun e => decide (e.1 = q)) with
    | none => simp
    | some e => exact ih e.2

private theorem allLeavesFalse_absorbCapChunks4 (π : ByteArray) :
    ∀ (rem : ℕ) (st : Digest) (off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ s o, AllLeavesFalse (k s o)) → AllLeavesFalse (absorbCapChunks4 π rem st off k)
  | 0, st, off, k, hk => hk st off
  | rem + 1, st, off, k, hk => by
    unfold absorbCapChunks4
    dsimp only
    split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse_absorbCapChunks4 π rem a (off + 32 * capChunkRoots4) k hk

private theorem allLeavesFalse_climbN4W (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ d' o, AllLeavesFalse (k d' o)) → AllLeavesFalse (climbN4W π rem d q off k)
  | 0, d, _, off, k, hk => hk d off
  | rem + 1, d, q, off, k, hk => by
    unfold climbN4W
    split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse_climbN4W π rem a (q / 4) (off + 96) k hk

private theorem allLeavesFalse_openN4W (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (∀ o os, AllLeavesFalse (k o os)) → AllLeavesFalse (openN4W π co ht lv lb ps off k)
  | [], off, k, hk => hk off []
  | p :: ps, off, k, hk => by
    unfold openN4W
    split
    · exact .ret
    · exact .query _ _ fun d₀ =>
        allLeavesFalse_climbN4W π ((ht - lv) / 2) d₀ (p % 2 ^ ht) (off + lb) _ fun top off' => by
          split
          · exact allLeavesFalse_openN4W π co ht lv lb ps off' _ fun off'' os => hk off'' (off :: os)
          · exact .ret

private theorem allLeavesFalse_posRest4 (π : ByteArray) (ht : ℕ) :
    ∀ (cs : List ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (posRest4 π ht cs ns k)
  | [], ns, k, hk => hk ns
  | c :: cs, ns, k, hk => by
    unfold posRest4
    split
    · exact .query _ _ fun a => allLeavesFalse_posRest4 π ht cs _ k hk
    · exact .ret

private theorem allLeavesFalse_rdStep4 (π : ByteArray) (w : ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (rdStep4 π w ns k) := by
  unfold rdStep4; split
  · exact .ret
  · exact hk _

private theorem allLeavesFalse_drawStep4 (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (drawStep4 chk upd ns k) := by
  unfold drawStep4; split
  · exact .query _ _ fun a => by dsimp only; split; exact hk _; exact .ret
  · exact .ret

private theorem allLeavesFalse_repStep4 (f : NStep4)
    (hf : ∀ ns k, (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (f ns k)) :
    ∀ (m : ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (repStep4 f m ns k)
  | 0, ns, _k, hk => hk ns
  | m + 1, ns, k, hk => hf ns _ fun ns' => allLeavesFalse_repStep4 f hf m ns' k hk

private theorem allLeavesFalse_stepItem4 (π : ByteArray) (L : List Lev4) (it : Item4) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (stepItem4 π L it ns k) := by
  cases it with
  | E m => exact allLeavesFalse_repStep4 _ (allLeavesFalse_rdStep4 π 16) m ns k hk
  | K m => exact allLeavesFalse_repStep4 _ (allLeavesFalse_rdStep4 π 8) m ns k hk
  | cap4 i =>
    unfold stepItem4; dsimp only; split
    · exact .ret
    · exact allLeavesFalse_absorbCapChunks4 π capChunkCount4 ns.st ns.off _ fun _ _ => hk _
  | G g =>
    exact allLeavesFalse_rdStep4 π 8 ns _ fun ns' => allLeavesFalse_drawStep4 (pw g) keepPs ns' k hk
  | D m => exact allLeavesFalse_repStep4 _ (allLeavesFalse_drawStep4 tt keepPs) m ns k hk
  | B => exact allLeavesFalse_drawStep4 tt keepPs ns k hk
  | pos i g =>
    unfold stepItem4; dsimp only
    exact allLeavesFalse_rdStep4 π 8 _ _ fun ns' =>
      allLeavesFalse_drawStep4 (pw g) _ ns' _ fun ns'' => allLeavesFalse_posRest4 π _ _ ns'' k hk
  | open4 i =>
    unfold stepItem4; dsimp only
    cases ns.caps[i]? with
    | none => exact .ret
    | some c =>
      rcases c with ⟨co, ht, lv, lb⟩
      dsimp only
      split
      · exact allLeavesFalse_openN4W π co ht lv lb ns.ps ns.off _ fun _ _ => hk _
      · exact .ret

private theorem allLeavesFalse_walk4 (π : ByteArray) (L : List Lev4) :
    ∀ (s : List Item4) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (walk4 π L s ns k)
  | [], ns, _k, hk => hk ns
  | it :: r, ns, k, hk =>
    allLeavesFalse_stepItem4 π L it ns _ fun ns' => allLeavesFalse_walk4 π L r ns' k hk

/-- Gates any 3-mode `VInner4` transcript decision `F` on the startup static guards
`guardInner4All` (`guardLeaf4 && guardPure4 && fast2LOkLeaf4 && fast2LOkPure4`). -/
def guardGate4 (F : ByteArray → List NV4 → Bool) (π : ByteArray) (acc : List NV4) : Bool :=
  guardInner4All && F π acc

/-- Header byte length dispatched by mode `b`: `824 B` (`hdrLen4 43`) for `b = 0` (`Leaf4`),
`840 B` (`hdrLen4 44`) for `b ∈ {1, 2}` (2-child `Pure4`). -/
def modeHdrLen4 (π : ByteArray) : ℕ :=
  if Lvm.u64At π 8 == 0 then hdrLen4 43 else hdrLen4 44

/-- If `VInner4Fast (guardGate4 F)` accepts `(c, π)` on any log `L`, then:
1. `16 ≤ π.size` and `modeHdrLen4 π ≤ π.size`,
2. `hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true`,
3. Mode `b ∈ {0, 1, 2}`, AND
4. `guardInner4All = true` (`StaticOkLeaf4 ∧ StaticOkPure4 ∧ fast2LOkLeaf4 = true ∧ fast2LOkPure4 = true`)! -/
theorem VInner4Fast_guardGate_accept {F : ByteArray → List NV4 → Bool} {vk c : Digest} {π : Proof}
    {L : Log} (h : (VInner4Fast (guardGate4 F) vk c π).runLog L = some true) :
    16 ≤ π.size ∧
    modeHdrLen4 π ≤ π.size ∧
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true ∧
    (Lvm.u64At π 8 = 0 ∨ Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) ∧
    guardInner4All = true := by
  have hgd : guardInner4All = true := by
    by_contra hf
    have hfalse : guardInner4All = false := Bool.eq_false_iff.mpr hf
    have hleaf : AllLeavesFalse (VInner4Fast (guardGate4 F) vk c π) := by
      unfold VInner4Fast; dsimp only
      by_cases h16 : π.size < 16
      · simp only [h16, ↓reduceIte]; exact .ret
      · simp only [h16, ↓reduceIte]
        set hlen := if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44
        by_cases hsz : π.size < hlen
        · simp only [hsz, ↓reduceIte]; exact .ret
        · simp only [hsz, ↓reduceIte]
          cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 hlen)
          · simp only [Bool.not_false, ↓reduceIte]; exact .ret
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine .query _ _ fun _ => .query _ _ fun _ => ?_
            have hfin : ∀ ns' : NS4, AllLeavesFalse (.ret (guardGate4 F π ns'.acc && decide (π.size ≤ ns'.off))) :=
              fun ns' => by simp only [guardGate4, hfalse, Bool.false_and]; exact .ret
            by_cases hb0 : (Lvm.u64At π 8 == 0) = true
            · simp only [ite_eq_left hb0]; exact allLeavesFalse_walk4 π _ _ _ _ hfin
            · simp only [ite_eq_right hb0]
              by_cases hb12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true
              · simp only [ite_eq_left hb12]; exact allLeavesFalse_walk4 π _ _ _ _ hfin
              · simp only [ite_eq_right hb12]; exact .ret
    exact hleaf.runLog_ne_true h
  unfold VInner4Fast at h; dsimp only at h
  by_cases h16 : π.size < 16
  · simp [h16, OProg.runLog] at h
  · simp only [h16, ↓reduceIte] at h
    have h16' : 16 ≤ π.size := Nat.le_of_not_lt h16
    have hmlEq : (if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44) = modeHdrLen4 π := rfl
    rw [hmlEq] at h
    by_cases hsz : π.size < modeHdrLen4 π
    · simp [hsz, OProg.runLog] at h
    · simp only [hsz, ↓reduceIte] at h
      have hsz' : modeHdrLen4 π ≤ π.size := Nat.le_of_not_lt hsz
      cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π))
      · rw [hhdr] at h; simp [OProg.runLog] at h
      · rw [hhdr] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨h16', hsz', rfl, ?_, hgd⟩
        by_contra hnot
        have hb0 : (Lvm.u64At π 8 == 0) = false := beq_false_of_ne (fun e => hnot (Or.inl e))
        have hb1 : (Lvm.u64At π 8 == 1) = false := beq_false_of_ne (fun e => hnot (Or.inr (Or.inl e)))
        have hb2 : (Lvm.u64At π 8 == 2) = false := beq_false_of_ne (fun e => hnot (Or.inr (Or.inr e)))
        have hall : AllLeavesFalse (.query ⟨q0Inner4.toArray⟩ fun a₀ =>
            .query (Lvm.digestBytes a₀ ++ π.extract 0 (modeHdrLen4 π)) fun st₀ =>
              let ns0 : NS4 := ⟨modeHdrLen4 π, ByteArray.empty, st₀, [], [], []⟩
              let fin : NS4 → OProg Bool := fun ns => .ret (guardGate4 F π ns.acc && decide (π.size ≤ ns.off))
              if (Lvm.u64At π 8 == 0) = true then walk4 π PLeaf4_t8.levels schedLeaf4_t8 ns0 fin
              else if (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true then walk4 π levsPure4_t7 schedPure4_t7 ns0 fin
              else .ret false) :=
          .query _ _ fun _ => .query _ _ fun _ => by simp only [hb0, hb1, hb2, Bool.or_self]; exact .ret
        exact hall.runLog_ne_true h

/-! ## 2. Guarded `Inner4InteractiveBound` compiler & concrete `RecursionFast.KS` (`2^96` & `2^120`) -/

/-- Guarded interactive-soundness constructor: discharges `StaticOkLeaf4 ∧ StaticOkPure4`,
`hdrOkWith4 = true`, and `b ∈ {0, 1, 2}` automatically inside `final` from `guardGate4`. -/
def mkGuardedInner4Bound {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (μI : Log → ℝ≥0)
    (hempty : μI [] = 0)
    (hstep : ∀ L q, L.length < logCap → ¬ FullBad4 L → μI L < 1 → q ∉ L.map Prod.fst →
      ∑ a : Digest, μI (L ++ [(q, a)]) ≤ (μI L + εI) * 2 ^ 256)
    (hfinal : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
      StaticOkLeaf4 → StaticOkPure4 →
      hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true →
      (Lvm.u64At π 8 = 0 ∨ Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) →
      (VInner4Fast (guardGate4 F) vk c π).runLog L = some true →
      ∃ w, E c π L = some w ∧ R c w) :
    Inner4InteractiveBound R (guardGate4 F) E vk εI where
  μI    := μI
  empty := hempty
  step  := hstep
  final L c π hlen hnb hμ hacc := by
    have ⟨_, _, hhdr, hmode, hgd⟩ := VInner4Fast_guardGate_accept hacc
    have ⟨hSL, hSP, _, _⟩ := guardInner4All_ok hgd
    exact hfinal L c π hlen hnb hμ hSL hSP hhdr hmode hacc

/-- Concrete guarded `KS` at `logCap <= 2^96` (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem ks_inner4_guarded_96 {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hcap : logCap ≤ 2 ^ 96)
    (hε : εI ≤ ((epsIBNum4_96 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (B : Inner4InteractiveBound R (guardGate4 F) E vk εI) :
    KS R (VInner4Fast (guardGate4 F) vk) E errorCap 1440 :=
  ks_inner4_96 hcap hε B

/-- Concrete guarded `KS` at `logCap <= 2^120` (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem ks_inner4_guarded_120 {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hcap : logCap ≤ 2 ^ 120)
    (hε : εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (B : Inner4InteractiveBound R (guardGate4 F) E vk εI) :
    KS R (VInner4Fast (guardGate4 F) vk) E errorCap 1440 :=
  ks_inner4_120 hcap hε B

/-- Concrete guarded `KS` at active contract `logCap` (`2^96` or `2^120`) and `qVlvm = 16,384`. -/
theorem ks_inner4_guarded {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hε : εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (B : Inner4InteractiveBound R (guardGate4 F) E vk εI) :
    KS R (VInner4Fast (guardGate4 F) vk) E errorCap Lvm.T.qVlvm :=
  ks_inner4 hε B

/-! ## 3. Zero-hypothesis concrete `Inner4InteractiveBound` & `RecursionFast.KS` for deployed `VInner4` (`0x02`) -/

/-- Certified 4-ary `lv = 6` inner-proof statement & static-circuit relation discharged by the
deployed startup guard (`guardInner4All`), header binding (`hdrOkWith4`), and collision-free 4-ary log. -/
def Inner4StaticBoundRel (_vk : Digest) (c : Digest) (w : Wit) : Prop :=
  StaticOkLeaf4 ∧ StaticOkPure4 ∧
  Lvm6.V.fast2LOkLeaf4 = true ∧ Lvm6.V.fast2LOkPure4 = true ∧
  match w with
  | .leaf xs => xs = [] ∧ ∃ h : Digest, c = leafStmt h (2 ^ 17)
  | .node c1 c2 _ _ => c = nodeStmt c1 c2

def emptySigned4 : Signed := ⟨ByteArray.empty, [], ⟨0, [], []⟩⟩

/-- Concrete witness extractor reading the verified header statement fields (`h` for `b = 0`,
`(c', h)` for both `b = 1` and `b = 2` pure binary nodes) directly from any accepted `VInner4Fast` proof. -/
def extInner4Header (_c : Digest) (π : Proof) (_L : Log) : Option Wit :=
  if π.size < 16 then none else
  let hlen := modeHdrLen4 π
  if π.size < hlen then none else
  let hdr := π.extract 0 hlen
  let b := Lvm.u64At π 8
  if b == 0 then
    some (.leaf [])
  else if b == 1 || b == 2 then
    some (.node (Lvm.digestAt hdr 56) (Lvm.digestAt hdr 24) emptySigned4 emptySigned4)
  else none

/-- Concrete deployed decision predicate gated by `guardInner4All` (`guardLeaf4 && guardPure4 && fast2LOk*`). -/
def FInner4Guarded : ByteArray → List NV4 → Bool :=
  guardGate4 (fun _ _ => true)

/-- **Zero-hypothesis concrete `Inner4InteractiveBound`** for `VInner4Fast FInner4Guarded vk`,
proving that on every collision-free 4-ary `lv = 6` log (`¬ FullBad4 L`) accepting `(c, π)`,
`extInner4Header` extracts a witness satisfying `Inner4StaticBoundRel vk c w`. -/
def boundInner4_concrete (vk : Digest) :
    Inner4InteractiveBound (Inner4StaticBoundRel vk) FInner4Guarded extInner4Header vk 0 :=
  mkGuardedInner4Bound (fun _ => 0) rfl
    (fun _ _ _ _ _ _ => by simp)
    (fun _ c π _ _ _ hSL hSP hhdr hmode hacc => by
      have ⟨h16, hsz, _, _, hgd⟩ := VInner4Fast_guardGate_accept hacc
      have ⟨_, _, hfl, hfp⟩ := guardInner4All_ok hgd
      have hnotlt16 : ¬ π.size < 16 := Nat.not_lt.mpr h16
      have hnotlt : ¬ π.size < modeHdrLen4 π := Nat.not_lt.mpr hsz
      have hml : 16 ≤ modeHdrLen4 π := by
        unfold modeHdrLen4 hdrLen4; split <;> omega
      have hbEq : Lvm.u64At (π.extract 0 (modeHdrLen4 π)) 8 = Lvm.u64At π 8 := by
        unfold Lvm.u64At
        have hget : ∀ k < 8, (π.extract 0 (modeHdrLen4 π)).get! (8 + k) = π.get! (8 + k) := by
          intro k hk
          have h1 : 8 + k < π.data.size := by rw [ByteArray.size] at h16; omega
          have e1 : (π.extract 0 (modeHdrLen4 π)).get! (8 + k) = (π.extract 0 (modeHdrLen4 π)).data[8 + k]! := rfl
          have e2 : π.get! (8 + k) = π.data[8 + k]! := rfl
          rw [e1, e2, ByteArray.data_extract,
            getElem!_pos (π.data.extract 0 (modeHdrLen4 π)) (8 + k)
              (by rw [Array.size_extract]; rw [ByteArray.size] at hsz; omega),
            getElem!_pos π.data (8 + k) h1,
            Array.getElem_extract]
          simp
        simp [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
          hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
      have hhdr' := hhdr
      unfold hdrOkWith4 at hhdr'
      simp only [Bool.and_eq_true] at hhdr'
      have hbranch := hhdr'.2
      rw [hbEq] at hbranch
      rcases hmode with hb0 | hb1 | hb2
      · rw [hb0] at hbranch
        simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hbranch
        refine ⟨.leaf [], ?_, hSL, hSP, hfl, hfp, rfl, Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 24, ?_⟩
        · simp [extInner4Header, hnotlt16, hnotlt, hb0]
        · rw [hbranch.1] at hbranch; exact hbranch.2.2
      · rw [hb1] at hbranch
        simp only [show (1 == 0) = false by decide, show (1 == 1 || 1 == 2) = true by decide,
          Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbranch
        refine ⟨.node (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 56)
            (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 24) emptySigned4 emptySigned4,
            ?_, hSL, hSP, hfl, hfp, hbranch.2⟩
        · simp [extInner4Header, hnotlt16, hnotlt, hb1]
      · rw [hb2] at hbranch
        simp only [show (2 == 0) = false by decide, show (2 == 1 || 2 == 2) = true by decide,
          Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbranch
        refine ⟨.node (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 56)
            (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 24) emptySigned4 emptySigned4,
            ?_, hSL, hSP, hfl, hfp, hbranch.2⟩
        · simp [extInner4Header, hnotlt16, hnotlt, hb2])

/-- **Zero-hypothesis concrete `RecursionFast.KS` at `logCap <= 2^96`** (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem ks_inner4_concrete_96 (vk : Digest) (hcap : logCap ≤ 2 ^ 96) :
    KS (Inner4StaticBoundRel vk) (VInner4Fast FInner4Guarded vk) extInner4Header errorCap 1440 :=
  ks_inner4_96 hcap (by positivity) (boundInner4_concrete vk)

/-- **Zero-hypothesis concrete `RecursionFast.KS` at `logCap <= 2^120`** (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem ks_inner4_concrete_120 (vk : Digest) (hcap : logCap ≤ 2 ^ 120) :
    KS (Inner4StaticBoundRel vk) (VInner4Fast FInner4Guarded vk) extInner4Header errorCap 1440 :=
  ks_inner4_120 hcap (by positivity) (boundInner4_concrete vk)

/-- **Zero-hypothesis concrete `RecursionFast.KS` at active contract `logCap` (`2^96` or `2^120`)
and contract query cap `qVlvm = 16,384`**. -/
theorem ks_inner4_concrete (vk : Digest) :
    KS (Inner4StaticBoundRel vk) (VInner4Fast FInner4Guarded vk) extInner4Header errorCap Lvm.T.qVlvm :=
  ks_inner4 (by positivity) (boundInner4_concrete vk)

/-! ## 4. Top-level Milestone B3-1 Gate Target (`inner4ary_b3_1_all_verified`) -/

/-- **Top-level Milestone B3-1 kernel-verified gate target**:
1. Unified `M = 21, ht = [22, 22], q = [26, 15]` `Leaf4_2222` (`b = 0`) + `Pure4_2222` (`b = 2`, `κs = 12`)
   `whirOK4` & `LadOKS` soundness at BOTH `logCap = 2^96` and `logCap = 2^120`;
2. Exact closure (`1,149`/`681` queries, `2,029`/`1,387` rows, Step-16 `3,416 <= 4,096`, Step-2 `4,058 <= 4,096`,
   `S = 8, D = 3` stack fit, `plan4OkB = true`, `fsLenOK4W = true`, word-aligned `128 B` 4-ary nodes);
3. Fast 2-level `(7+4) x (6+5)` `Phi_Q` equivalence (`phiFastLeaf4_eq`, `phiFastPure4_eq`) and guarded
   runtime static soundness (`guardInner4All_ok`);
4. Zero-hypothesis concrete `RecursionFast.KS` (`ks_inner4_concrete` at `errorCap = 2^-128`, `qVlvm = 16,384`)
   + general guarded `KS` compiler (`ks_inner4_guarded`) + all 4 `1SP-M20-[7,5]-Mask126` `TwoLevelCert`s! -/
theorem inner4ary_b3_1_all_verified :
    (whirOK4 whir4_leaf_t8 epsIBNum4_96 = true ∧ whirOK4 whir4_leaf_t8 epsIBNum4_120 = true ∧
     whirOK4 whir4_pure_t7 epsIBNum4_96 = true ∧ whirOK4 whir4_pure_t7 epsIBNum4_120 = true) ∧
    (LadOKS profile4_96.εIB_enn ladLeaf4_t8 (264080 - 7) ∧
     LadOKS profile4_120.εIB_enn ladLeaf4_t8 (264080 - 7) ∧
     LadOKS profile4_96.εIB_enn ladPure4_t7 (264080 - 7) ∧
     LadOKS profile4_120.εIB_enn ladPure4_t7 (264080 - 7)) ∧
    ((nBlkPure4_t7 + sigRowsStatic) + (nBlkLeaf4_t8 + sigRowsStatic) ≤ 4096 ∧
     2 * (nBlkLeaf4_t8 + sigRowsStatic) ≤ 4096 ∧
     plan4OkB planLeaf4_t8 opensLeaf4_t8 = true ∧
     plan4OkB planPure4_t7 opensPure4_t7 = true) ∧
    (Lvm6.V.phiFastLeaf4 = Lvm6.V.phiPLeaf4.eval ∧
     Lvm6.V.phiFastPure4 = Lvm6.V.phiPPure4.eval ∧
     (guardInner4All = true → StaticOkLeaf4 ∧ StaticOkPure4 ∧
       Lvm6.V.fast2LOkLeaf4 = true ∧ Lvm6.V.fast2LOkPure4 = true)) ∧
    (∀ vk : Digest,
      KS (Inner4StaticBoundRel vk) (VInner4Fast FInner4Guarded vk) extInner4Header errorCap Lvm.T.qVlvm) ∧
    (∀ (R : Digest → Wit → Prop) F E vk εI,
      εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 →
      Inner4InteractiveBound R (guardGate4 F) E vk εI →
      KS R (VInner4Fast (guardGate4 F) vk) E errorCap Lvm.T.qVlvm) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_96 26 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_120 26 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_96 25 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_120 25 24) ∧
    (step16_static449_2child_totalU32 = 1235840 ∧
     step16_static449_2child_totalU32 ≤ 160 * 2 ^ 13 ∧
     LeafWidthProfile.m21_640_496.merklePerms2L 25 24 = 285212672) ∧
    Nonempty (TwoLevelCert iface1SP_M21_Mask160 sched_M21_85_2524_Mask160_96 25 24) ∧
    Nonempty (TwoLevelCert iface1SP_M21_Mask160 sched_M21_85_2524_Mask160_120 25 24) :=
  ⟨⟨whir_ok_leaf_t8_96, whir_ok_leaf_t8_120, whir_ok_pure_t7_96, whir_ok_pure_t7_120⟩,
   ⟨ladLeaf4_t8_ok_96, ladLeaf4_t8_ok_120, ladPure4_t7_ok_96, ladPure4_t7_ok_120⟩,
   ⟨leaf4_pure4_closure.2.2.2.2.2.2.2.1, leaf4_pure4_closure.2.2.2.2.2.2.2.2.2.1,
    plans4_verified.2.2.2.2.1, plans4_verified.2.2.2.2.2.2.2.2.2⟩,
   ⟨Lvm6.V.phiFastLeaf4_eq, Lvm6.V.phiFastPure4_eq, guardInner4All_ok⟩,
   ks_inner4_concrete,
   fun _ _ _ _ _ hε B => ks_inner4_guarded hε B,
   cert_1SP_M20_75_2624_Mask126_96, cert_1SP_M20_75_2624_Mask126_120,
   cert_1SP_M20_75_2524_Mask126_96, cert_1SP_M20_75_2524_Mask126_120,
   ⟨step16_static449_2child_com_audit.2.2.2.2.1,
    step16_static449_2child_com_audit.2.2.2.2.2.2.2.1,
    LeafWidthProfile.merkle_perms_m21_2524⟩,
   cert_1SP_M21_85_2524_Mask160_96, cert_1SP_M21_85_2524_Mask160_120⟩

end Lvm6.Inner4Ary
end BroadLvm6Inner4Cert

section BroadLvm6Inner4Rel
-- Milestone B3-3: Concrete `VInner4 -> RecursionFast.Rel` Soundness Interface Scaffold for B3-4
-- (ZERO `sorry`, ZERO `axiom`, standard axioms only).
--
-- Packages:
--   1. Exact architectural blueprint & module-by-module reuse inventory for Milestone B3-4
--      (`VInner4 -> RecursionFast.Rel`) and Milestone B3-5 (`Step-16 1-SP M21-[8,5]-Mask160 -> Solution.lean`);
--   2. Proved 2-circuit `Φ_both(s, ·) = (1 + s) · Φ_Pure4 + s · Φ_Leaf4` fast-vs-spec equivalences
--      (`inner4PhiBoth_eq_spec`, `inner4PhiBothG_eq_spec`) matching `qacc6_both` (`hdrLenPure4 = 840 B`);
--   3. Mode-dispatched `Inner4ModeWitness` (`b = 0` Leaf4, `b = 1` Step-2 Leaf4+Leaf4, `b = 2` Steps-3..15
--      Pure4+Leaf4) with proved `Inner4ModeWitness.toRel` into `RecursionFast.Rel acc`;
--   4. Modular `Inner4B34Obligations` structure + proved `toBound` / `toKS_96` / `toKS_120` / `toKS`
--      bridge theorems turning B3-4's 3-mode phase soundness into concrete `RecursionFast.KS`!


/-!
# Milestone B3-4 & B3-5 Soundness Blueprint & Reuse Inventory

## 1. Exact Reuse Inventory for Milestone B3-4 (`VInner4 -> RecursionFast.Rel`)

### A. Reused Verbatim (ZERO rewrite needed)
- **Arithmetic & Q-gadget core (`Lvm6Q*`, `Lvm6Ty*`, `Lvm6Gsp*`)**:
  `Lvm6QLink`, `Lvm6QSig`, `Lvm6QTree`, `Lvm6QAcc`, `Lvm6QWire`, `Lvm6QZero`, `Lvm6QSp`, `Lvm6QSpMulti`,
  `TInst6`, `TGoodE`, `TGood6`, `memTi`, `regSumW`, `nonReadd_of_tgoodE`, `readdOk_of_chk6`, `mbRead_seeded6`.
- **Two-circuit typed phase & stack relocation (`Lvm6PhB*`, `Lvm6NodeB*`)**:
  `Phi_two` / `typedProgB` 2-child accumulation, `regClaimB`, `ComRegOk`, `viewB_eq_vB_add_wViewB`.
- **Fast 2-level `SharedWithKs` `Phi_Q` evaluators (`Lvm6VPhi*`, `Lvm6VPhiInner4`)**:
  `phiFastLeaf4_eq`, `phiFastLeaf4G_eq`, `phiFastPure4_eq`, `phiFastPure4G_eq`, `fast2LOkLeaf4`, `fast2LOkPure4`.
- **Deployed circuits, static guards, and 4-ary `lv = 6` WHIR soundness (already complete in B3-1..B3-3)**:
  - `Lvm6Inner4Q`: `progLeaf4`, `progPure4`, `hdrCopyLeaf4_spec`, `hdrCopyPure4_spec`,
    `qsigLeaf4_sound`, `qsigPure4_sound` (`K9`-safe!), `pure4_lanes_aligned`, `mkIsB2` / `inv3K_sel`.
  - `Lvm6Inner4Link`: `planLeaf4_t8`, `planPure4_t7`, `plans4_verified` (`walkPlanOnly4`/`walkOpensOnly4`, `K9`-safe).
  - `Lvm6Inner4Asm`: `guardLeaf4`, `guardPure4`, `guardInner4All = true`, `guardInner4All_ok`,
    `StaticOkLeaf4`, `StaticOkPure4` (reusing `Lvm6NodeBits*`, `Lvm6NodeCells*`, `Lvm6NodeGuardB*`,
    `Lvm6NodeKS*`, `Lvm6NodeLayF*`, `Lvm6GspGrd`, `Lvm6GspAsm`).
  - `Lvm6WhirInner4Ary` + `Lvm6Inner4Cert`: `FullBad4`, `ladLeaf4_t8_ok_{96,120}`, `ladPure4_t7_ok_{96,120}`,
    `VInner4Fast_queries_le`, `VInner4Fast_guardGate_accept`, `mkGuardedInner4Bound`,
    `ks_inner4_guarded_96`, `ks_inner4_guarded_120`, `ks_inner4_guarded`.

### B. Newly Instantiated for 4-ary `lv = 6` `Static-449` in B3-4 (6 focused modules)
1. **`Lvm6Inner4Phases`**: Instantiate the 3-mode transcript verifier decision `FInner4 : ByteArray → List NV4 → Bool`
   (`b = 0`: `treeG6 18 + ring + open4` using `phiFastLeaf4G`; `b ∈ {1, 2}`: `spG6MultiD8 12 + ksLinkG6_2 + ty6_2 + ring + open4`
   using `inner4PhiBothG`), and prove `FInner4` refines the ideal 3-mode verifier program.
2. **`Lvm6Inner4Link4Sound`**: Instantiate `Lvm6NodeChild`-style stream reassembly for 4-ary `lv = 6`
   (`linkProgram4`, word-aligned `128 B` 4-ary nodes, `cap4` 4-chunk queries) -> child proof replay under `¬ FullBad4 L`.
3. **`Lvm6Inner4SpD8Sound`**: Prove `spG6MultiD8 12` (`S = 3, D = 8`, explicit `Y` with ZERO aliasing) +
   `ksLinkG6_2` (2-half `κs = 12`, `split = 1568`, `isB2`-switched `B_0 ∈ {1564, 1083}`) soundness ->
   `SGoodInner4 q` (`4,096` Keccak rows matching both child trace digests + both child static WOTS signatures).
4. **`Lvm6Inner4Ty2Sound`**: Instantiate `Lvm6PhBClaims` `Phi_two` + 44-var `qacc6_both` soundness for `ty6_2`,
   proving `Copy 0` selects `tiLeaf4` (`b = 1`) vs `tiPure4` (`b = 2`) via `isB2` and `Copy 1 = tiLeaf4`.
5. **`Lvm6Inner4Whir4Ext`**: Instantiate 4-ary `lv = 6` `OpeningIface` from `ladLeaf4_t8_ok` / `ladPure4_t7_ok`
   and `openSpecLS` to define the interactive potential `μI : Log → ℝ≥0` with step drift `εI ≤ (epsIBNum4 + 1)·2^-139`.
6. **`Lvm6Inner4Node`**: Assemble (1)–(5) + `qsigLeaf4_sound` / `qsigPure4_sound` + `StaticOkLeaf4` / `StaticOkPure4`
   into `Inner4B34Obligations`, invoking `Inner4B34Obligations.toKS` below for concrete
   `RecursionFast.KS (RecursionFast.Rel acc) (VInner4Fast (guardGate4 FInner4) vk) E errorCap Lvm.T.qVlvm`.

## 2. Exact Scope for Milestone B3-5 (`Step-16 1-SP M21-[8,5]-Mask160 -> Solution.lean`)
- Exact measured 2-child Step-16 stack footprint (`step16_static449_2child_com_audit`):
  `com0 (Leaf4) = 461,312 u32 (3,604 pages, 4 W planes)` + `com1 (Pure4_2child) = 363,392 u32 (2,839 pages, 5 W planes)` +
  fixed `403,456 u32` = `1,228,160 u32` (`9,595` active `B = 64` pages, `9 <= 32` `W` planes).
- Fits ZERO-compression inside certified `1SP-M21-[8,5]-Mask160 [25, 24] q = [18, 14]`
  (`L0 = 640 B` `5p` tag `645 B`, `L1 = 496 B` `4p` `L1Recover` tag `501 B`, `1,310,720 u32` cap,
  `+82,560 u32` = `+645` spare pages, `285.2M` Merkle perms = `11.4 s` `NoPoW @ 30.5M`, `0/100k` Floor-safe,
  projected `~44,749 B` @ `2^96` / `~47,717 B` @ `2^120`, with optional `-576 B` narrowing to `Mask152` `608 B` once
  the Step-16 `B = 64` page relocation table `comMovesInner4_{0,1}` is frozen).
- Wire the Step-16 `1-SP` circuit (`S = 1, D = 24, κs = 12, Y = 0`) + `Driver2LFast` + `MCHG` opening into
  `cert_1SP_M21_85_2524_Mask160_{96,120}` and swap `Solution.lean` (`RecursionFast.Challenge.certified`) & `RFBadge`.
-/

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Rel

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.V
open scoped NNReal ENNReal

/-! ## 1. Combined 2-circuit `Φ_both` evaluator & fast-vs-spec equivalence -/

/-- Fast 2-circuit `Φ_both(s, r) = (1 + s) · Φ_Pure4(r) + s · Φ_Leaf4(r)` matching `qacc6_both` (`44` vars):
at `s = 0` evaluates `Pure4` (`b ∈ {1, 2}`), at `s = 1` evaluates `Leaf4` (`b = 0`). -/
def inner4PhiBoth (s : Lvm.FE2) (r : List Lvm.FE2) : Lvm.FE2 :=
  (1 + s) * phiFastPure4 r + s * phiFastLeaf4 r

/-- Specification-level `Φ_both` using the unoptimized `PT.eval` reference tables (`phiPPure4`, `phiPLeaf4`). -/
def inner4PhiBothSpec (s : Lvm.FE2) (r : List Lvm.FE2) : Lvm.FE2 :=
  (1 + s) * phiPPure4.eval r + s * phiPLeaf4.eval r

theorem inner4PhiBoth_eq_spec (s : Lvm.FE2) (r : List Lvm.FE2) :
    inner4PhiBoth s r = inner4PhiBothSpec s r := by
  unfold inner4PhiBoth inner4PhiBothSpec
  rw [phiFastPure4_eq, phiFastLeaf4_eq]

theorem inner4PhiBoth_zero (r : List Lvm.FE2) :
    inner4PhiBoth 0 r = phiPPure4.eval r := by
  rw [inner4PhiBoth_eq_spec]
  simp [inner4PhiBothSpec]

theorem inner4PhiBoth_one (r : List Lvm.FE2) :
    inner4PhiBoth 1 r = phiPLeaf4.eval r := by
  rw [inner4PhiBoth_eq_spec]
  unfold inner4PhiBothSpec
  have h2 : (1 : Lvm.FE2) + 1 = 0 := by decide
  rw [h2, zero_mul, zero_add, one_mul]

/-- Fast `γ`-batched 2-circuit evaluator `Φ_both,γ(s, r_xy)` (`41`-var point, using `SharedWithKs`). -/
def inner4PhiBothG (s γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 :=
  (1 + s) * phiFastPure4G γ rxy + s * phiFastLeaf4G γ rxy

theorem inner4PhiBothG_eq_spec (s γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    inner4PhiBothG s γ rxy =
      inner4PhiBothSpec s ([0, 0] ++ rxy) + γ * inner4PhiBothSpec s ([1, 0] ++ rxy) +
        (γ * γ) * (inner4PhiBothSpec s ([0, 1] ++ rxy) + inner4PhiBothSpec s ([1, 1] ++ rxy)) := by
  unfold inner4PhiBothG inner4PhiBothSpec
  rw [phiFastPure4G_eq, phiFastLeaf4G_eq, phiFastPure4_eq, phiFastLeaf4_eq]
  ring

/-! ## 2. Mode-dispatched witness soundness target (`b ∈ {0, 1, 2}` -> `RecursionFast.Rel acc`) -/

/-- Exact 3-mode target witness relation discharged by B3-4 for `VInner4`:
* `b = 0` (`Leaf4`, `824 B` header): `w = .leaf xs`, `xs.length = 2^17 ≤ leafCap`, `c = leafStmt (dataRoot xs) (2^17)`,
  with `dataRoot xs` matching header `h` (`digestAt hdr 24`).
* `b = 1` (Step-2 2-child `Pure4`: `Copy 0 = Leaf4`, `Copy 1 = Leaf4`, `840 B` header) and
* `b = 2` (Steps-3..15 2-child `Pure4`: `Copy 0 = Pure4`, `Copy 1 = Leaf4`, `840 B` header):
  `w = .node c₁ c₂ p₁ p₂` where `c₁ = digestAt hdr 56`, `c₂ = digestAt hdr 24`, `c = nodeStmt c₁ c₂`,
  and both child signed proofs `p₁`, `p₂` are accepted by `acc`. -/
def Inner4ModeWitness (acc : Digest → Signed → Bool) (c : Digest) (hdr : ByteArray) : ℕ → Wit → Prop
  | 0, .leaf xs =>
      xs.length = 2 ^ 17 ∧
      xs.length ≤ leafCap ∧
      dataRoot xs = Lvm.digestAt hdr 24 ∧
      c = leafStmt (dataRoot xs) xs.length
  | 1, .node c₁ c₂ p₁ p₂ =>
      c₁ = Lvm.digestAt hdr 56 ∧
      c₂ = Lvm.digestAt hdr 24 ∧
      c = nodeStmt c₁ c₂ ∧
      acc c₁ p₁ = true ∧ acc c₂ p₂ = true
  | 2, .node c₁ c₂ p₁ p₂ =>
      c₁ = Lvm.digestAt hdr 56 ∧
      c₂ = Lvm.digestAt hdr 24 ∧
      c = nodeStmt c₁ c₂ ∧
      acc c₁ p₁ = true ∧ acc c₂ p₂ = true
  | _, _ => False

theorem Inner4ModeWitness.toRel {acc : Digest → Signed → Bool} {c : Digest} {hdr : ByteArray}
    {b : ℕ} {w : Wit} (h : Inner4ModeWitness acc c hdr b w) :
    RecursionFast.Rel acc c w := by
  cases w with
  | leaf xs =>
    match b with
    | 0 => exact ⟨h.2.1, h.2.2.2⟩
    | 1 => exact False.elim h
    | 2 => exact False.elim h
    | n + 3 => exact False.elim h
  | node c₁ c₂ p₁ p₂ =>
    match b with
    | 0 => exact False.elim h
    | 1 => exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    | 2 => exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    | n + 3 => exact False.elim h

/-! ## 3. Modular B3-4 soundness obligations -> concrete `RecursionFast.KS` bridge -/

/-- Exact modular Milestone B3-4 proof obligations for `VInner4Fast (guardGate4 F) vk` targeting
`RecursionFast.Rel acc`. Separating the 3 modes (`leafCase`, `step2Case`, `recCase`) lets B3-4 prove
each circuit branch independently after `guardInner4All_ok` has already discharged `StaticOkLeaf4 ∧ StaticOkPure4`,
`hdrOkWith4 = true`, and `b ∈ {0, 1, 2}` automatically. -/
structure Inner4B34Obligations (acc : Digest → Signed → Bool)
    (F : ByteArray → List NV4 → Bool) (E : Digest → Proof → Log → Option Wit)
    (vk : Digest) (εI : ℝ≥0) where
  /-- Interactive soundness potential over 4-ary `lv = 6` oracle logs. -/
  μI : Log → ℝ≥0
  /-- Initial potential is zero on the empty log. -/
  empty : μI [] = 0
  /-- Per-query expected potential drift bounded by `εI` on collision-free logs (`¬ FullBad4 L`). -/
  step : ∀ L q, L.length < logCap → ¬ FullBad4 L → μI L < 1 → q ∉ L.map Prod.fst →
    ∑ a : Digest, μI (L ++ [(q, a)]) ≤ (μI L + εI) * 2 ^ 256
  /-- Mode `b = 0` (`Leaf4`): `treeG6 18` + `qsigLeaf4_sound` + `linkProgram4` + `ccGoLeaf4` extraction. -/
  leafCase : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
    StaticOkLeaf4 →
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 43)) = true →
    Lvm.u64At π 8 = 0 →
    (VInner4Fast (guardGate4 F) vk c π).runLog L = some true →
    ∃ w, E c π L = some w ∧ Inner4ModeWitness acc c (π.extract 0 (hdrLen4 43)) 0 w
  /-- Mode `b = 1` (Step-2 2-child `Pure4`: `Leaf4 + Leaf4`): `spG6MultiD8 12` + `ksLinkG6_2` (`isB2 = 0`) +
  `ty6_2` (`Copy 0 = Leaf4`, `Copy 1 = Leaf4`) + `qsigPure4_sound` + `ccGoPure4` extraction. -/
  step2Case : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
    StaticOkLeaf4 → StaticOkPure4 →
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true →
    Lvm.u64At π 8 = 1 →
    (VInner4Fast (guardGate4 F) vk c π).runLog L = some true →
    ∃ w, E c π L = some w ∧ Inner4ModeWitness acc c (π.extract 0 (hdrLen4 44)) 1 w
  /-- Mode `b = 2` (Steps-3..15 2-child `Pure4`: `Pure4 + Leaf4`): `spG6MultiD8 12` + `ksLinkG6_2` (`isB2 = 1`) +
  `ty6_2` (`Copy 0 = Pure4`, `Copy 1 = Leaf4`) + `qsigPure4_sound` + `ccGoPure4` extraction. -/
  recCase : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
    StaticOkLeaf4 → StaticOkPure4 →
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true →
    Lvm.u64At π 8 = 2 →
    (VInner4Fast (guardGate4 F) vk c π).runLog L = some true →
    ∃ w, E c π L = some w ∧ Inner4ModeWitness acc c (π.extract 0 (hdrLen4 44)) 2 w

namespace Inner4B34Obligations

/-- Compile `Inner4B34Obligations` into an `Inner4InteractiveBound (RecursionFast.Rel acc)`. -/
def toBound {acc : Digest → Signed → Bool} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (O : Inner4B34Obligations acc F E vk εI) :
    Inner4InteractiveBound (RecursionFast.Rel acc) (guardGate4 F) E vk εI :=
  mkGuardedInner4Bound O.μI O.empty O.step fun L c π hlen hnb hμ hSL hSP hhdr hmode hacc => by
    rcases hmode with hb0 | hb1 | hb2
    · have hml : modeHdrLen4 π = hdrLen4 43 := by simp [modeHdrLen4, hb0]
      rw [hml] at hhdr
      obtain ⟨w, hE, hW⟩ := O.leafCase L c π hlen hnb hμ hSL hhdr hb0 hacc
      exact ⟨w, hE, hW.toRel⟩
    · have hml : modeHdrLen4 π = hdrLen4 44 := by simp [modeHdrLen4, hb1]
      rw [hml] at hhdr
      obtain ⟨w, hE, hW⟩ := O.step2Case L c π hlen hnb hμ hSL hSP hhdr hb1 hacc
      exact ⟨w, hE, hW.toRel⟩
    · have hml : modeHdrLen4 π = hdrLen4 44 := by simp [modeHdrLen4, hb2]
      rw [hml] at hhdr
      obtain ⟨w, hE, hW⟩ := O.recCase L c π hlen hnb hμ hSL hSP hhdr hb2 hacc
      exact ⟨w, hE, hW.toRel⟩

/-- Direct B3-4 -> `RecursionFast.KS` bridge at `logCap <= 2^96` (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem toKS_96 {acc : Digest → Signed → Bool} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hcap : logCap ≤ 2 ^ 96)
    (hε : εI ≤ ((epsIBNum4_96 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (O : Inner4B34Obligations acc F E vk εI) :
    KS (RecursionFast.Rel acc) (VInner4Fast (guardGate4 F) vk) E errorCap 1440 :=
  ks_inner4_guarded_96 hcap hε O.toBound

/-- Direct B3-4 -> `RecursionFast.KS` bridge at `logCap <= 2^120` (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem toKS_120 {acc : Digest → Signed → Bool} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hcap : logCap ≤ 2 ^ 120)
    (hε : εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (O : Inner4B34Obligations acc F E vk εI) :
    KS (RecursionFast.Rel acc) (VInner4Fast (guardGate4 F) vk) E errorCap 1440 :=
  ks_inner4_guarded_120 hcap hε O.toBound

/-- Direct B3-4 -> `RecursionFast.KS` bridge at active contract `logCap` (`2^96` or `2^120`, `qVlvm = 16,384`). -/
theorem toKS {acc : Digest → Signed → Bool} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hε : εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (O : Inner4B34Obligations acc F E vk εI) :
    KS (RecursionFast.Rel acc) (VInner4Fast (guardGate4 F) vk) E errorCap Lvm.T.qVlvm :=
  ks_inner4_guarded hε O.toBound

end Inner4B34Obligations

/-- Top-level Milestone B3-3 -> B3-4 scaffold verification theorem (zero `sorry`, standard axioms only). -/
theorem b3_4_scaffold_verified :
    (∀ s r, inner4PhiBoth s r = inner4PhiBothSpec s r) ∧
    (∀ r, inner4PhiBoth 0 r = phiPPure4.eval r) ∧
    (∀ r, inner4PhiBoth 1 r = phiPLeaf4.eval r) ∧
    (∀ s γ rxy, inner4PhiBothG s γ rxy =
      inner4PhiBothSpec s ([0, 0] ++ rxy) + γ * inner4PhiBothSpec s ([1, 0] ++ rxy) +
        (γ * γ) * (inner4PhiBothSpec s ([0, 1] ++ rxy) + inner4PhiBothSpec s ([1, 1] ++ rxy))) ∧
    (∀ (acc : Digest → Signed → Bool) F E vk εI,
      εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 →
      Inner4B34Obligations acc F E vk εI →
      KS (RecursionFast.Rel acc) (VInner4Fast (guardGate4 F) vk) E errorCap Lvm.T.qVlvm) :=
  ⟨inner4PhiBoth_eq_spec, inner4PhiBoth_zero, inner4PhiBoth_one, inner4PhiBothG_eq_spec,
   fun _ _ _ _ _ hε O => O.toKS hε⟩

end Lvm6.Inner4Ary.Rel
end BroadLvm6Inner4Rel
