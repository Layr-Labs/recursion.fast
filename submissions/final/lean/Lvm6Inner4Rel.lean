import Lvm6Inner4Q
import Lvm6DataLayInner4
import Lvm6VPhiInner4
import Lvm6VMulB
import PackedBundle0250
import PackedBundle0245Part1
import Lvm6VPhiChkG
import PackedBundle0237Part1
import Lvm6Chk
import PackedBundle0240Part1
import LvmQSigPre
import Lvm6PhBTyCheck
import Lvm6Inner4Link
section BroadPackedBundle0252Part1
section ScopeLvm6Inner4Asm
set_option autoImplicit false
namespace Lvm6.Inner4Ary.Asm
open RecursionFast LeanVM.Parameters
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.T Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink Lvm.Bits Lvm.BitsTab Lvm.KG
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep Lvm6.LayData
open Lvm6.Inner4Ary
open Lvm6.Ty (L6)
def layPLeaf4 : Option LayP := LayP.ofHex Lvm6.Inner4Ary.Data.layHexLeaf4
def layRLeaf4 : Lay := match layPLeaf4 with
  | some p => layOfP p [] cstOfLeaf4
  | none => default
def layLeaf4 : Lay := match layPLeaf4 with
  | some p => { layRLeaf4 with aux := auxOfInner4 powAnsLeaf4 (bitsSpecsLeaf4 soRLeaf4) (auxBaseArr p.auxBase.toArray) }
  | none => default
def tiLeaf4At (copy : ℕ) (lay : Lay) : Lvm6.Ty.TInst6 :=
  ⟨progLeaf4, lay, regW6 (regTgt4 copy false lay) lay .com, ksWOf4 copy false lay,
    regW6 (regTgt4 copy false lay) lay .sflat, regW6 (regTgt4 copy false lay) lay .sigma, fun _ ↦ 0⟩
abbrev tiLeaf4Of (lay : Lay) : Lvm6.Ty.TInst6 := tiLeaf4At 0 lay
abbrev tiLeaf4Copy1Of (lay : Lay) : Lvm6.Ty.TInst6 := tiLeaf4At 1 lay
def tiLeaf4 : Lvm6.Ty.TInst6 := tiLeaf4Of layLeaf4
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
def regBase6 (lay : Lvm.Typed.Lay) (s : Lvm.Typed.YSrc) : ℕ :=
  ((lay.yregs.find? fun r => r.src == s).map (·.base)).getD 0
def oneB (Ti : Lvm6.Ty.TInst6) : Bool := decide (Ti.src? Ti.lay.one = some .one)
theorem oneB_sound {Ti : Lvm6.Ty.TInst6} (h : oneB Ti = true) : Ti.src? Ti.lay.one = some .one :=
  of_decide_eq_true h
def regsLeafB (Ti : Lvm6.Ty.TInst6) (bs bg : ℕ) : Bool :=
  yDisjB Ti.lay.yregs &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, Lvm6.Ty.relayRounds, .sflat⟩]) &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨bg, Lvm6.QD.sigLog, .sigma⟩]) &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨Lvm6.QD.pubBase Ti, 10, .pub⟩]) &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 19, .com⟩]) &&
    Ti.lay.yregs.all (fun r ↦ decide (r.src ≠ .qlt))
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
def guardLeaf4 : Bool := guardLeaf4At layLeaf4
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
def layPPure4 : Option LayP := LayP.ofHex Lvm6.Inner4Ary.Data.layHexPure4
def layRPure4 : Lay := match layPPure4 with
  | some p => layOfP p [] cstOfPure4
  | none => default
def layPure4 : Lay := match layPPure4 with
  | some p =>
    { layRPure4 with
      aux := auxOfInner4 powAnsPure4 (bitsSpecsPure4 (soRPure4 layRLeaf4 layRPure4)) (auxBaseArr p.auxBase.toArray) }
  | none => default
def tiPure4Of (layL layP : Lay) : Lvm6.Ty.TInst6 :=
  ⟨progPure4 layL layP, layP, regW6 (regTgt4 0 true layP) layP .com, ksWOf4 0 true layP,
    regW6 (regTgt4 0 true layP) layP .sflat, regW6 (regTgt4 0 true layP) layP .sigma, fun _ ↦ 0⟩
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
def guardInner4All : Bool :=
  guardLeaf4 && guardPure4 && Lvm6.V.fast2LOkLeaf4 && Lvm6.V.fast2LOkPure4
theorem guardInner4All_ok (h : guardInner4All = true) :
    StaticOkLeaf4 ∧ StaticOkPure4 ∧ Lvm6.V.fast2LOkLeaf4 = true ∧ Lvm6.V.fast2LOkPure4 = true := by
  simp only [guardInner4All, Bool.and_eq_true] at h
  exact ⟨guardLeaf4_ok h.1.1.1, guardPure4_ok h.1.1.2, h.1.2, h.2⟩
end Lvm6.Inner4Ary.Asm
end ScopeLvm6Inner4Asm
end BroadPackedBundle0252Part1
section BroadLvm6Inner4Cert
set_option autoImplicit false
namespace Lvm6.Inner4Ary
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Inner4Ary.Asm Lvm6.TwoLevel Lvm6.Whir Lvm6.V
open scoped NNReal ENNReal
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
def guardGate4 (F : ByteArray → List NV4 → Bool) (π : ByteArray) (acc : List NV4) : Bool :=
  guardInner4All && F π acc
def modeHdrLen4 (π : ByteArray) : ℕ :=
  if Lvm.u64At π 8 == 0 then hdrLen4 43 else hdrLen4 44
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
end Lvm6.Inner4Ary
end BroadLvm6Inner4Cert
section BroadLvm6Inner4Rel
set_option autoImplicit false
namespace Lvm6.Inner4Ary.Rel
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.V
open scoped NNReal ENNReal
def inner4PhiBoth (s : Lvm.FE2) (r : List Lvm.FE2) : Lvm.FE2 :=
  (1 + s) * phiFastPure4 r + s * phiFastLeaf4 r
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
structure Inner4B34Obligations (acc : Digest → Signed → Bool)
    (F : ByteArray → List NV4 → Bool) (E : Digest → Proof → Log → Option Wit)
    (vk : Digest) (εI : ℝ≥0) where
  μI : Log → ℝ≥0
  empty : μI [] = 0
  step : ∀ L q, L.length < logCap → ¬ FullBad4 L → μI L < 1 → q ∉ L.map Prod.fst →
    ∑ a : Digest, μI (L ++ [(q, a)]) ≤ (μI L + εI) * 2 ^ 256
  leafCase : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
    StaticOkLeaf4 →
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 43)) = true →
    Lvm.u64At π 8 = 0 →
    (VInner4Fast (guardGate4 F) vk c π).runLog L = some true →
    ∃ w, E c π L = some w ∧ Inner4ModeWitness acc c (π.extract 0 (hdrLen4 43)) 0 w
  step2Case : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
    StaticOkLeaf4 → StaticOkPure4 →
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true →
    Lvm.u64At π 8 = 1 →
    (VInner4Fast (guardGate4 F) vk c π).runLog L = some true →
    ∃ w, E c π L = some w ∧ Inner4ModeWitness acc c (π.extract 0 (hdrLen4 44)) 1 w
  recCase : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
    StaticOkLeaf4 → StaticOkPure4 →
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true →
    Lvm.u64At π 8 = 2 →
    (VInner4Fast (guardGate4 F) vk c π).runLog L = some true →
    ∃ w, E c π L = some w ∧ Inner4ModeWitness acc c (π.extract 0 (hdrLen4 44)) 2 w
namespace Inner4B34Obligations
end Inner4B34Obligations
end Lvm6.Inner4Ary.Rel
end BroadLvm6Inner4Rel
