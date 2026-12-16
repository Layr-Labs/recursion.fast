-- Pure-Leaf_16 (`P17L`, version `0x04`) deployed layout, fast runtime guard (`guardLeaf`),
-- canonical row-major `linkProgramCanon` soundness -> `LinkOk6 PL c (decode6 PL ws)`,
-- `vs6M_of_drive6L`, `accV_VLeaf_of_link`, `childHdrLeaf_of_cells`, and `sigKSinLeaf`.
import Lvm6LeafWhir
import Lvm6DataLayLeaf
import Lvm6VPhiLeaf
import Lvm6LayP
import Lvm6NodeLayF
import Lvm6NodeBits
import Lvm6NodeBitsSound
import Lvm6NodeCells
import Lvm6NodeGuardB
import Lvm6NodeKS
import Lvm6GspGrd
import Lvm6GspAsm
import Lvm6VGuard
import MultiproofCircuitLink
import Lvm6QAccept
import Lvm6QSigHdr
import Lvm6NodeChild
import Lvm6NodeTi
import Lvm6NodeAsmG
import Lvm6QKWire
import Lvm6NodeFinH

set_option autoImplicit false

namespace Lvm6.Leaf.Asm

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.T Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink Lvm.Bits Lvm.BitsTab Lvm.KG
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Ti Lvm6.Leaf.Dep Lvm6.Leaf Lvm6.LayData
open Lvm6.Ty (L6)
open Multiproof.Plan Multiproof.TruncatedMerkle

/-! ## 1. Deployed Pure-Leaf_16 layout, instance, and runtime guard (`guardLeaf`) -/

/-- Decoded layout parameters of `Q_leaf` (`Lvm6DataLayLeaf`). -/
def layPLeaf : Option LayP := LayP.ofHex Lvm6.Leaf.Data.layHexLeaf

/-- Layout without auxiliary blocks. -/
def layRLeaf : Lay := match layPLeaf with
  | some p => layOfP p [] cstOfLeaf
  | none => default

/-- Deployed Pure-Leaf_16 layout (`layLeaf16`), with `aux` and `cst` by construction. -/
def layLeaf16 : Lay := match layPLeaf with
  | some p => { layRLeaf with aux := auxOfLeaf soRL (auxBaseArr p.auxBase.toArray) }
  | none => default

/-- Deployed Pure-Leaf_16 typed instance parameterized by an abstract `lay` (prevents kernel unfolding of `layHexLeaf`). -/
def tiLeafOf (lay : Lay) : Lvm6.Ty.TInst6 :=
  ⟨progLeaf16, lay, regW6 (regTgtL lay) lay .com, ksWOfL lay,
    regW6 (regTgtL lay) lay .sflat, regW6 (regTgtL lay) lay .sigma, fun _ ↦ 0⟩

/-- Deployed Pure-Leaf_16 typed instance (`tiLeaf`). -/
def tiLeaf : Lvm6.Ty.TInst6 := tiLeafOf layLeaf16

/-- `S_flat` and `σ` region bases of `layLeaf16`. -/
def bsLeaf : ℕ := regBase6 layLeaf16 .sflat
def bgLeaf : ℕ := regBase6 layLeaf16 .sigma

/-- PoW auxiliary blocks check for `Q_leaf` (`powAnsL`). -/
def powAuxInLeafB (lay : Lay) : Bool :=
  decide (powAnsL.length ≤ lay.aux.length) && (powAnsL.zip lay.aux).all fun p ↦ isPowBlkB p.1.2 p.1.1 p.2

theorem powAuxInLeafB_sound {lay : Lay} (h : powAuxInLeafB lay = true) :
    ∀ a ∈ powAnsL, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux := by
  intro a ha
  simp only [powAuxInLeafB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, hb, hp⟩ := zip_all_exists h.1 h.2 a ha
  simp only [isPowBlkB, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨blkBw b, ablk_eq hp.1 hp.2 ▸ hb⟩

/-- QLT constants check for `Q_leaf`. -/
def qltCstLeafB (lay : Lay) : Bool :=
  decide (lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6F PL lay6L)])

theorem qltCstLeafB_sound {lay : Lay} (h : qltCstLeafB lay = true) :
    lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 PL lay6L)] := by
  have h1 := of_decide_eq_true h
  rwa [Lvm6.Q.qltData6F_eq] at h1

/-- `BITS` auxiliary blocks check for `Q_leaf` (`bitsRowsSL soRL`). -/
def bitsAuxInLeafB (lay : Lay) : Bool :=
  let rows := bitsRowsSL soRL
  decide (powAnsL.length + 2 * rows.length ≤ lay.aux.length) &&
    (rows.zipIdx).all fun ri ↦
      let k := powAnsL.length + 2 * ri.2
      let b1 := lay.aux.getD k default
      let b2 := lay.aux.getD (k + 1) default
      let w := blkBw b1
      decide (b1.l = (boolBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b1.rows.map ARow.ops = (boolBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops) &&
        decide (b2.l = (outBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b2.rows.map ARow.ops = (outBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops)

theorem bitsAuxInLeafB_sound {lay : Lay} (h : bitsAuxInLeafB lay = true) :
    ∀ S ∈ bitsSpecsSL soRL, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux := by
  intro S hS x hx
  simp only [bitsAuxInLeafB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hmem : (S, x) ∈ bitsRowsSL soRL :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  have hzi : ((S, x), i) ∈ (bitsRowsSL soRL).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi, heq])
  have hc := hall ((S, x), i) hzi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h1l, h1r⟩, h2l⟩, h2r⟩ := hc
  have hk1 : powAnsL.length + 2 * i < lay.aux.length := by omega
  have hk2 : powAnsL.length + 2 * i + 1 < lay.aux.length := by omega
  refine ⟨blkBw (lay.aux.getD (powAnsL.length + 2 * i) default), ?_, ?_⟩
  · rw [← ablk_eq h1l h1r, List.getD_eq_getElem _ _ hk1]
    exact List.getElem_mem hk1
  · rw [← ablk_eq h2l h2r, List.getD_eq_getElem _ _ hk2]
    exact List.getElem_mem hk2

/-- Stream and signature region check for `layLeaf16` (including `noQlt` for `TyLayOk`). -/
def regsLeafB (Ti : Lvm6.Ty.TInst6) (bs bg : ℕ) : Bool :=
  yDisjB Ti.lay.yregs &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, Ty.relayRounds, .sflat⟩]) &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨bg, QD.sigLog, .sigma⟩]) &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨QD.pubBase Ti, 10, .pub⟩]) &&
    decide (Ti.lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 20, .com⟩]) &&
    Ti.lay.yregs.all (fun r ↦ decide (r.src ≠ .qlt))

/-- Runtime static guard for `Q_leaf` at any layout `lay` (evaluated once per process at `layLeaf16`). -/
def guardLeafAt (lay : Lay) : Bool :=
  let ti := tiLeafOf lay
  let bs := regBase6 lay .sflat
  let bg := regBase6 lay .sigma
  Lvm6.Gsp.okBX ti.lay ti.Q &&
  Lvm6.V.oneB ti &&
  Lvm6.V.phiChkG ti.Q ti.lay Lvm6.V.phiPLeaf &&
  regsLeafB ti bs bg &&
  powAuxInLeafB ti.lay &&
  qltCstLeafB ti.lay &&
  pubCellsB ti &&
  bitsAuxInLeafB ti.lay &&
  Lvm6.Gsp.grdBX ti (cellPar6 bs bg) &&
  ksAliasPB ksPL ti &&
  Lvm6.Gsp.asmB6H ti

/-- **Runtime static guard for `Q_leaf`** (evaluated once per process alongside `guard6`). -/
def guardLeaf : Bool := guardLeafAt layLeaf16

/-- Named facts discharged by `guardLeafAt ly = true`. -/
structure StaticOkLeafAt (ly : Lay) : Prop where
  lay : (tiLeafOf ly).lay.okB (tiLeafOf ly).Q = true
  one : (tiLeafOf ly).src? (tiLeafOf ly).lay.one = some .one
  phi : Lvm6.V.phiChk (tiLeafOf ly).Q (tiLeafOf ly).lay Lvm6.V.phiPLeaf = true
  disj : yDisjB (tiLeafOf ly).lay.yregs = true
  sflat : (⟨regBase6 ly .sflat, Ty.relayRounds, .sflat⟩ : YReg) ∈ (tiLeafOf ly).lay.yregs
  sigma : (⟨regBase6 ly .sigma, QD.sigLog, .sigma⟩ : YReg) ∈ (tiLeafOf ly).lay.yregs
  sflatReg : (tiLeafOf ly).lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨regBase6 ly .sflat, Ty.relayRounds, .sflat⟩]
  sigmaReg : (tiLeafOf ly).lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨regBase6 ly .sigma, QD.sigLog, .sigma⟩]
  pubReg : (tiLeafOf ly).lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨QD.pubBase (tiLeafOf ly), 10, .pub⟩]
  comReg : (tiLeafOf ly).lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 20, .com⟩]
  noQlt : ∀ r ∈ (tiLeafOf ly).lay.yregs, r.src ≠ .qlt
  pow : ∀ a ∈ powAnsL, ∃ bw, powBlk a.2 bw a.1 ∈ (tiLeafOf ly).lay.aux
  cst : (tiLeafOf ly).lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 PL lay6L)]
  pub : PubCells (tiLeafOf ly)
  bits : ∀ S ∈ bitsSpecsSL soRL, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ (tiLeafOf ly).lay.aux ∧ outBlk6 S w x ∈ (tiLeafOf ly).lay.aux
  grd : GrdFacts (tiLeafOf ly) (cellPar6 (regBase6 ly .sflat) (regBase6 ly .sigma))
  ks : ksAliasPB ksPL (tiLeafOf ly) = true
  asm : Lvm6.Node.Asm.AsmOk6 (tiLeafOf ly)

abbrev StaticOkLeaf : Prop := StaticOkLeafAt layLeaf16

theorem guardLeafAt_ok (lay : Lay) (h : guardLeafAt lay = true) : StaticOkLeafAt lay := by
  simp only [guardLeafAt, Lvm6.Gsp.okBX_eq, Lvm6.V.phiChkG_eq, Lvm6.Gsp.asmB6H_eq,
    regsLeafB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hax⟩, hone⟩, hphi⟩, ⟨⟨⟨⟨⟨hd, hs⟩, hg⟩, hp⟩, hc⟩, hnq⟩⟩, hpow⟩, hqlt⟩, hpub⟩, hbits⟩, hgrd⟩, hks⟩, hasm⟩ := h
  exact ⟨hok, Lvm6.V.oneB_sound hone, hphi, hd,
    (List.mem_filter.mp (hs ▸ List.mem_singleton_self _)).1,
    (List.mem_filter.mp (hg ▸ List.mem_singleton_self _)).1,
    hs, hg, hp, hc, hnq, powAuxInLeafB_sound hpow, qltCstLeafB_sound hqlt,
    pubCellsB_sound hok hpub, bitsAuxInLeafB_sound hbits,
    grdB_sound hok (Lvm6.Gsp.grdB_of_grdBX hax hgrd), hks,
    (Lvm6.Node.Asm.asmChk6 (tiLeafOf lay)).sound hasm⟩

theorem guardLeaf_ok (h : guardLeaf = true) : StaticOkLeaf := guardLeafAt_ok layLeaf16 h

theorem tiLeafOf_ok {lay : Lay} (h : StaticOkLeafAt lay) : (tiLeafOf lay).Ok := ⟨h.lay, h.one⟩

/-- `S_flat` region identity on `tiLeafOf lay` (needed for Shape-B `sflat_pieces`). -/
theorem sflatReg_tiLeafOf {lay : Lay} (h : StaticOkLeafAt lay) :
    ∃ bs, (tiLeafOf lay).lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, Ty.relayRounds, .sflat⟩] ∧
      ∀ p < 2 ^ Ty.relayRounds, (tiLeafOf lay).sflatW (bs + p) = p :=
  ⟨regBase6 lay .sflat, h.sflatReg, fun p hp ↦ (regW6_affine (regTgtL lay) h.disj h.sflat rfl hp).trans (Nat.zero_add p)⟩

/-! ## 2. Stream, signature, `KS`, and `BITS` cell facts on `tiLeafOf lay` -/

/-- Signature cells of `Q_leaf` (`σ_leaf16` at `35 * 2^10` inside `STREAM_B`). -/
def sigVL (q : Stack) (n : ℕ) : FK := Lvm6.Node.Asm.stW q (35 * 2 ^ 10 + (n - sgC))

/-- Trace of `P17L` read off a P17-shaped stack view. -/
def trOfSL (q : Stack) : Trace := decode6 PL (Lvm6.Node.Asm.wsS q)

/-- Signature `σ` of `P17L` read off `STREAM_B` at `35 * 2^10`. -/
def σOfSL (q : Stack) : Sig := sigAt' (sigVL q) sgC

theorem stream_cellL {lay : Lay} (h : StaticOkLeafAt lay) (pw : ℕ → FK) (q : Stack) {j : ℕ} (hj : j < 2 ^ 16) :
    (memTi (tiLeafOf lay) L6 pw (Lvm6.Ty.toPair q)).k (sbC + j) = Lvm6.Node.Asm.stW q j := by
  have hc := (cells6 h.grd).1 j hj
  rw [memTi_cell hc.1 hc.2]
  have hsrc : (tiLeafOf lay).src? (regBase6 lay .sflat + j) = some .sflat :=
    src?_of_mem h.disj h.sflat ⟨Nat.le_add_right _ _, by simpa [Ty.relayRounds] using hj⟩
  have hw : (tiLeafOf lay).sflatW (regBase6 lay .sflat + j) = j :=
    (regW6_affine (regTgtL lay) h.disj h.sflat rfl hj).trans (Nat.zero_add j)
  rw [Lvm6.Ty.TInst6.zOf, hsrc, hw, Lvm6.Node.Asm.comCell_rec6 q hj]; rfl

theorem sig_cellL {lay : Lay} (h : StaticOkLeafAt lay) (pw : ℕ → FK) (q : Stack) {i : ℕ} (hi : i < 597) :
    (memTi (tiLeafOf lay) L6 pw (Lvm6.Ty.toPair q)).k (sgC + i) = Lvm6.Node.Asm.stW q (35 * 2 ^ 10 + i) := by
  have hc := (cells6 h.grd).2 i (by omega)
  rw [memTi_cell hc.1 hc.2]
  have hi' : i < 2 ^ QD.sigLog := by simp only [QD.sigLog]; omega
  have hsrc : (tiLeafOf lay).src? (regBase6 lay .sigma + i) = some .sigma :=
    src?_of_mem h.disj h.sigma (y := regBase6 lay .sigma + i) ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi' _⟩
  have hw : (tiLeafOf lay).sigmaW (regBase6 lay .sigma + i) = 35 * 2 ^ 10 + i :=
    regW6_affine (regTgtL lay) h.disj h.sigma rfl hi'
  have hn : 35 * 2 ^ 10 + i < 2 ^ 16 := by omega
  rw [Lvm6.Ty.TInst6.zOf, hsrc, hw, Lvm6.Node.Asm.comCell_rec6 q hn]; rfl

theorem wsOf_eqL {lay : Lay} (h : StaticOkLeafAt lay) (pw : ℕ → FK) (q : Stack) :
    wsOf (memTi (tiLeafOf lay) L6 pw (Lvm6.Ty.toPair q)) = Lvm6.Node.Asm.wsS q :=
  List.map_congr_left fun j hj ↦ by rw [stream_cellL h pw q (List.mem_range.mp hj)]

theorem readersL {lay : Lay} (h : StaticOkLeafAt lay) (pw : ℕ → FK) (q : Stack) :
    trOfSL q = decode6 PL (wsOf (memTi (tiLeafOf lay) L6 pw (Lvm6.Ty.toPair q))) ∧
      σOfSL q = sigAt' (memTi (tiLeafOf lay) L6 pw (Lvm6.Ty.toPair q)).k sigI.sg := by
  refine ⟨by rw [wsOf_eqL h pw q]; rfl, ?_⟩
  show sigAt' (sigVL q) sgC = sigAt' _ sgC
  refine sigAt'_congr fun i hi ↦ ?_
  rw [sig_cellL h pw q hi, sigVL, Nat.add_sub_cancel_left]

theorem hML {lay : Lay} (h : StaticOkLeafAt lay) (pw : ℕ → FK) (q : Stack) :
    ∀ i < 2560, ∀ l < 17,
      (SP.mOf q i l).toBitVec.toNat = lw (wsOf (memTi (tiLeafOf lay) L6 pw (Lvm6.Ty.toPair q))) (17 * i + l) := by
  intro i hi l hl
  rw [wsOf_eqL h pw q, lw]
  simp only [Lvm6.Node.Asm.wsS, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show 17 * i + l < 2 ^ 16 by omega), Option.map_some, Option.getD_some]
  rfl

/-- `KS` alias relation for `Q_leaf` (`xs` 449 rows, `ys` 449 rows at `2560 + r`, `md` at `2065`). -/
structure KSAliasLeaf (v : ℕ → FK) (X Yl : ℕ → ℕ → K) : Prop where
  xs : ∀ r < 449, ∀ l < 17, v (xsC + 17 * r + l) = FK.ofBF64 (X r l)
  ys : ∀ r < 449, ∀ l < 4, v (ysC + 4 * r + l) = FK.ofBF64 (Yl l (2560 + r))
  md : ∀ l < 4, v (mdC + l) = FK.ofBF64 (Yl l 2065)

theorem ksTgtL_lt {f : Lvm6.KSP.KSFam} (hf : f ∈ ksPL.fams) {r l : ℕ} (hr : r < f.rows) (hl : l < f.w) :
    f.tgt r l < 2 ^ 22 := by
  have hfit : ∀ g ∈ ksPL.fams, g.tb + (g.w - 1) * g.ts + g.rows ≤ 2 ^ 22 := by decide
  have := hfit f hf
  have hm : l * f.ts ≤ (f.w - 1) * f.ts := Nat.mul_le_mul_right _ (by omega)
  unfold Lvm6.KSP.KSFam.tgt
  omega

theorem ksAliasL_of_static {lay : Lay} (h : StaticOkLeafAt lay) (pw : ℕ → FK) (q : Stack) :
    KSAliasLeaf (memTi (tiLeafOf lay) L6 pw (Lvm6.Ty.toPair q)).k (SP.xOf q) (SP.yOf q) := by
  have hs := ksAliasPB_sound L6 pw (Lvm6.Ty.toPair q) h.ks
  have hmx : ksTL.xFam ksCDL ∈ ksPL.fams := by simp [ksPL, Lvm6.KSP.KSTgt.params]
  have hmy : ksTL.yFam ksCDL ∈ ksPL.fams := by simp [ksPL, Lvm6.KSP.KSTgt.params]
  have hmm : ksTL.mdFam ksCDL ∈ ksPL.fams := by simp [ksPL, Lvm6.KSP.KSTgt.params]
  refine ⟨fun r hr l hl ↦ ?_, fun r hr l hl ↦ ?_, fun l hl ↦ ?_⟩
  · have e := hs _ hmx r hr l hl
    rw [Lvm6.Node.Asm.comCell_main6 q (ksTgtL_lt hmx hr hl), Lvm6.KSP.KSTgt.xFam_tgt] at e
    exact e.trans (congrArg FK.ofBF64 (congrArg q (by simp only [ksTL]; ring)))
  · have e := hs _ hmy r hr l hl
    rw [Lvm6.Node.Asm.comCell_main6 q (ksTgtL_lt hmy hr hl), Lvm6.KSP.KSTgt.yFam_tgt] at e
    exact e.trans (congrArg FK.ofBF64 (congrArg q (by simp only [ksTL]; ring)))
  · have e := hs _ hmm 0 (by simp [ksTL, ksCDL, Lvm6.KSP.KSTgt.mdFam]) l hl
    rw [Lvm6.Node.Asm.comCell_main6 q (ksTgtL_lt hmm (by simp [ksTL, ksCDL, Lvm6.KSP.KSTgt.mdFam]) hl),
      Lvm6.KSP.KSTgt.mdFam_tgt] at e
    exact e.trans (congrArg FK.ofBF64 (congrArg q (by simp only [ksTL]; ring)))

/-! ## 3. Continuation rows and `SigKSin` for `Pure-Leaf_16` (`B = 2066`, `split = 2560`) -/

/-- Continuation rows of Copy 1 (`B = 2066` stream chain `1..2065`, plus `K_1` pk-hash `2960..2990`). -/
def contRowsLeaf : List ℕ := List.range' 1 2065 ++ List.range' 2960 31

theorem mem_contRowsLeaf (i : ℕ) : i ∈ contRowsLeaf ↔ (1 ≤ i ∧ i < 2066) ∨ (2960 ≤ i ∧ i ≤ 2990) := by
  simp only [contRowsLeaf, List.mem_append, List.mem_range'_1]
  omega

/-- Pure-Leaf_16 sponge relation on `viewB 1 q` (`2560` stream split, `B = 2066`, `3072` active rows). -/
def SGoodLeaf (q : Stack) : Prop :=
  (∀ l < 25, ∀ x < 3072, SP.yOf q l x =
    LeanVM.Protocol.KeccakGkr.laneWord
      (LeanVM.Semantics.keccakF1600 (LeanVM.Protocol.KeccakGkr.inState 12 (SP.spOf q) 0 x)) l) ∧
  (∀ i < 3072, ∀ l < 25, SP.spOf q (i + 2 ^ 12 * l) =
    (if i ∈ contRowsLeaf then SP.yOf q l (i - 1) else 0) +
    (if l < 17 then Lvm.KG.ksMsg 2560 (SP.mOf q) (SP.xOf q) i l else 0))

/-- Extend a `3072`-row `SGoodLeaf` view to a full `2^12`-row `Lvm.KG.SpongeRel 12`. -/
private def ksExtL (q : Stack) (idx : ℕ) : K :=
  let i := idx % 2 ^ 12
  let l := idx / 2 ^ 12
  if i < 3072 then SP.spOf q idx
  else if l < 17 then Lvm.KG.ksMsg 2560 (SP.mOf q) (SP.xOf q) i l else 0

private def yExtL (q : Stack) (i l : ℕ) : K :=
  if i < 3072 then SP.yOf q l i
  else LeanVM.Protocol.KeccakGkr.laneWord
    (LeanVM.Semantics.keccakF1600 (LeanVM.Protocol.KeccakGkr.inState 12 (ksExtL q) 0 i)) l

private theorem inState_ksExtL (q : Stack) {i : ℕ} (hi : i < 3072) :
    LeanVM.Protocol.KeccakGkr.inState 12 (ksExtL q) 0 i =
      LeanVM.Protocol.KeccakGkr.inState 12 (SP.spOf q) 0 i := by
  apply Vector.ext; intro l hl
  simp only [LeanVM.Protocol.KeccakGkr.inState, Nat.mul_zero, Nat.zero_add, Vector.getElem_ofFn, ksExtL]
  have hmod : (i + 2 ^ 12 * l) % 2 ^ 12 = i := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod, ite_eq_left hi]

private theorem spongeRelLeaf {q : Stack} (hS : SGoodLeaf q) :
    Lvm.KG.SpongeRel 12 (ksExtL q) (yExtL q) (Lvm.KG.ksMsg 2560 (SP.mOf q) (SP.xOf q))
      (fun i ↦ decide (i ∈ contRowsLeaf)) where
  out i hi l hl := by
    unfold yExtL
    split_ifs with hlt
    · rw [inState_ksExtL q hlt]; exact hS.1 l hl i hlt
    · rfl
  link i hi l hl := by
    have hmod : (i + 2 ^ 12 * l) % 2 ^ 12 = i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    have hdiv : (i + 2 ^ 12 * l) / 2 ^ 12 = l := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hi, Nat.zero_add]
    unfold ksExtL
    rw [hmod, hdiv]
    by_cases hlt : i < 3072
    · rw [ite_eq_left hlt, hS.2 i hlt l hl]
      congr 1
      by_cases hc : i ∈ contRowsLeaf
      · simp only [hc, decide_true, ite_true, yExtL, show i - 1 < 3072 by omega]
      · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    · have hnc : i ∉ contRowsLeaf := by rw [mem_contRowsLeaf]; omega
      simp only [hlt, ite_false, hnc, decide_false, Bool.false_eq_true, zero_add]
  cont0 := by simp [mem_contRowsLeaf]

private theorem yState_yExtL (q : Stack) {i : ℕ} (hi : i < 3072) :
    yState (yExtL q) i = yState (fun j l ↦ SP.yOf q l j) i := by
  apply Vector.ext; intro l hl
  simp only [yState, yExtL, Vector.getElem_ofFn, ite_eq_left hi]

private theorem xorMsg_cellsL {M X : ℕ → ℕ → K} {v : ℕ → FK} {f : ℕ → ℕ} {i : ℕ} (hi : 2560 ≤ i)
    (h : ∀ l < 17, v (f l) = FK.ofBF64 (X (i - 2560) l)) (a : RecursionFast.Keccak.State) :
    Lvm.KSponge.xorMsg a (Lvm.Wots.laneByte (lanesW v f)) =
      Lvm.KSponge.xorMsg a (msgBytes (ksMsg 2560 M X) i) := by
  have e : Lvm.KSponge.rateArr (Lvm.Wots.laneByte (lanesW v f)) =
      Lvm.KSponge.rateArr (msgBytes (ksMsg 2560 M X) i) := by
    unfold Lvm.KSponge.rateArr
    congr 1; funext j
    have hjr : j.1 < 136 := j.2
    simp only [Lvm.Wots.laneByte, lanesW, msgBytes, ksMsg,
      show ¬ i < 2560 by omega, ite_false]
    rw [h (j.1 / 8) (by omega)]
    rfl
  simp only [Lvm.KSponge.xorMsg, e]

/-- **`Q_sig`'s `KS` hypothesis `SigKSin sigI`** for `Pure-Leaf_16` from `SGoodLeaf` and `KSAliasLeaf`. -/
theorem sigKSinLeaf {q : Stack} {v : ℕ → FK} (hS : SGoodLeaf q) (hA : KSAliasLeaf v (SP.xOf q) (SP.yOf q)) :
    SigKSin sigI v := by
  have H := spongeRelLeaf hS
  have hcF : ∀ r, r < 449 → ¬ (400 ≤ r ∧ r ≤ 430) → decide (2560 + r ∈ contRowsLeaf) = false :=
    fun r h1 h2 ↦ by simp only [decide_eq_false_iff_not, mem_contRowsLeaf]; omega
  have hcT : ∀ r, 400 ≤ r → r ≤ 430 → decide (2560 + r ∈ contRowsLeaf) = true :=
    fun r h1 h2 ↦ by simp only [decide_eq_true_eq, mem_contRowsLeaf]; omega
  have hxr : ∀ r < 449, ∀ l < 17, v (sigI.xs + 17 * r + l) = FK.ofBF64 (SP.xOf q (2560 + r - 2560) l) :=
    fun r hr l hl ↦ by rw [Nat.add_sub_cancel_left]; exact hA.xs r hr l hl
  have one : ∀ r < 449, ¬ (400 ≤ r ∧ r ≤ 430) → ∀ y, (∀ l < 4, v (y + l) = FK.ofBF64 (SP.yOf q l (2560 + r))) →
      OneHash v (fun l ↦ sigI.xs + 17 * r + l) y := fun r hr hn y hy ↦
    ⟨yState (yExtL q) (2560 + r), by
      rw [xorMsg_cellsL (M := SP.mOf q) (by omega) (hxr r hr)]
      exact oneRow_perm 12 (ksExtL q) (yExtL q) _ _ H (by omega) (hcF r hr hn),
      by rw [yState_yExtL q (by omega)]; exact Lvm6.QK.W.digAt_of_cells6 hy⟩
  refine ⟨fun r hr ↦ one r (by omega) (by omega) _ (fun l hl ↦ hA.ys r (by omega) l hl), ?_,
    fun t ht ↦ ?_, one 447 (by norm_num) (by norm_num) _ (hA.ys 447 (by norm_num)),
    one 448 (by norm_num) (by norm_num) _ (hA.ys 448 (by norm_num))⟩
  · refine ⟨fun u ↦ prevState (yExtL q) (fun i ↦ decide (i ∈ contRowsLeaf)) (2560 + (399 + u)),
      fun u ↦ yState (yExtL q) (2560 + (399 + u)), ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
    · simp only [prevState, Nat.add_zero, hcF 399 (by norm_num) (by norm_num)]; rfl
    · rw [xorMsg_cellsL (M := SP.mOf q) (by omega) (hxr (399 + u) (by omega))]
      exact row_perm 12 (ksExtL q) (yExtL q) _ _ H (by omega)
    · simp only [prevState, hcT (399 + (u + 1)) (by omega) (by omega), ite_true]
      congr 1
    · dsimp only
      rw [yState_yExtL q (by omega)]
      refine Lvm6.QK.W.digAt_of_cells6 fun l hl ↦ ?_
      have := hA.ys 430 (by norm_num) l hl
      simpa only [sigI, Nat.mul_zero, Nat.add_zero] using this
  · refine one (431 + t) (by omega) (by omega) _ fun l hl ↦ ?_
    have := hA.ys (430 + (t + 1)) (by omega) l hl
    rw [show ysC + 4 * (430 + (t + 1)) + l = sigI.yc + 4 * (t + 1) + l by simp only [sigI]; omega,
      show 2560 + (430 + (t + 1)) = 2560 + (431 + t) by omega] at this
    exact this

private theorem msgBytes_streamL {M X : ℕ → ℕ → K} {ws : List Word}
    (hM : ∀ i < 2560, ∀ l < 17, (M i l).toBitVec.toNat = lw ws (17 * i + l)) {p : ℕ} (hp : p / 136 < 2560) :
    msgBytes (ksMsg 2560 M X) (p / 136) (p % 136) = (wordsBytes ws).getD p 0 := by
  have hl : p % 136 / 8 < 17 := by omega
  have hb : p % 136 % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have e1 : p = 8 * (17 * (p / 136) + p % 136 / 8) + p % 136 % 8 := by omega
  conv_rhs => rw [e1]
  rw [byte_of_lane _ _ _ hb, toUInt8_mod, ← hM _ hp _ hl]
  simp only [msgBytes, ksMsg, ite_eq_left hp]
  exact Lvm6.QK.W.byteW_lane6 _ hb

/-- Trace digest cell `sigI.md` equals `traceDigest (decode6 PL ws)` for `Pure-Leaf_16`. -/
theorem traceDigest_leaf {q : Stack} {ws : List Word} {v : ℕ → FK}
    (hS : SGoodLeaf q) (hA : KSAliasLeaf v (SP.xOf q) (SP.yOf q))
    (hStream : (wordsBytes ws).take (hashedLen6 PL) = RecursionFast.tagTrace :: RecursionFast.traceBytes (decode6 PL ws))
    (hPad : Lvm.QLink.PadOkB (wordsBytes ws) (hashedLen6 PL))
    (hW : hashedLen6 PL ≤ (wordsBytes ws).length)
    (hM : ∀ i < 2560, ∀ l < 17, (SP.mOf q i l).toBitVec.toNat = lw ws (17 * i + l)) :
    digAt v sigI.md = traceDigest (decode6 PL ws) := by
  have hB : 2066 = Lvm.KSponge.nBlk (hashedLen6 PL) := cdConsts_P17L.2.2.2.2.2.2.1.symm
  have hlen : hashedLen6 PL = 280888 := cdConsts_P17L.2.2.2.2.2.1
  generalize hashedLen6 PL = L at hStream hPad hW hB hlen
  have H := spongeRelLeaf hS
  have hin : ∀ i, 0 < i → i < Lvm.KSponge.nBlk L → decide (i ∈ contRowsLeaf) = true :=
    fun i h1 h2 ↦ by simp only [decide_eq_true_eq, mem_contRowsLeaf]; omega
  have hmd : digAt v sigI.md = Lvm.KSponge.stDigest (yState (fun j l ↦ SP.yOf q l j) 2065) :=
    Lvm6.QK.W.digAt_of_cells6 (Yt := fun j l ↦ SP.yOf q l j) (i := 2065) hA.md
  rw [hmd, ← yState_yExtL q (by omega), show (2065 : ℕ) = Lvm.KSponge.nBlk L - 1 by omega]
  refine traceDigest_of_KS 12 (ksExtL q) (yExtL q) _ _ H L (by omega) hin ?_ _ ?_
  · intro p h1 h2
    have h2' : p < 136 * Lvm.KSponge.nBlk L := h2
    rw [show p / RecursionFast.Keccak.rate = p / 136 from rfl,
      show p % RecursionFast.Keccak.rate = p % 136 from rfl,
      msgBytes_streamL hM (by omega)]
    exact hPad p h1 h2'
  · rw [← hStream]
    refine List.ext_getElem (by rw [Lvm.KSponge.streamOf_length, List.length_take]; omega) fun p h1 h2 ↦ ?_
    have hp : p < L := by rw [Lvm.KSponge.streamOf_length] at h1; exact h1
    simp only [Lvm.KSponge.streamOf, List.getElem_ofFn, List.getElem_take]
    rw [show p / RecursionFast.Keccak.rate = p / 136 from rfl,
      show p % RecursionFast.Keccak.rate = p % 136 from rfl,
      msgBytes_streamL hM (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-! ## 4. Canonical row-major `openingLoopsCanon` + `linkProgramCanon` soundness -/

/-- Canonical opening sites for `P17L`: every opening entry matches `openingKind` at `canonEntryStart`
and has predecessor `i - 1` at `canonEntryAnswer`. -/
def OpeningSitesCanon (P : List PE6) (os : List Open6Q) : Prop :=
  ∀ i < P.length, (P.getD i default).k.isOpen = true →
    ∃ k o row slot, k < os.length ∧ os.getD k default = o ∧ row < o.t ∧ slot ≤ o.path ∧ 1 ≤ i ∧
      P.getD i default = openingKind o row slot ∧
      eLane6 P i = canonEntryStart (eLane6 P o.i0) o row slot ∧
      (slot ≠ 0 → ansLane6 P (i - 1) = canonEntryAnswer (eLane6 P o.i0) o row (slot - 1))

/-- Canonical opening sites follow directly from `streamOkL6` and `opensOK` (no `decide`). -/
theorem openingSitesCanon_of_opensOK {P : List PE6} {os : List Open6Q}
    (hS : streamOkL6 P = true) (hO : opensOK P os = true) :
    OpeningSitesCanon P os := by
  intro i hi he
  obtain ⟨k, hk, o, hko, row, slot, hr, hs, hiEq, hkind⟩ := open_pos6 hO hi he
  have ho : o ∈ os := by
    rw [← hko, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  obtain ⟨hi0, -, -⟩ := opensOK_mem hO ho
  have hsl : slot ≤ o.path := by omega
  have heLane : eLane6 P i = canonEntryStart (eLane6 P o.i0) o row slot := by
    rw [hiEq, eLane_open6 hS hO ho hr hsl]
    unfold canonEntryStart canonPosStride slotOff6 posStride6
    split_ifs <;> ring
  refine ⟨k, o, row, slot, hk, hko, hr, hsl, by omega, hkind, heLane, ?_⟩
  intro hnz
  have hiPrev : i - 1 = o.i0 + row * (1 + o.path) + (slot - 1) := by omega
  have hPrevNZ : i - 1 ≠ 0 := by omega
  have hePrev : eLane6 P (i - 1) = canonEntryStart (eLane6 P o.i0) o row (slot - 1) := by
    rw [hiPrev, eLane_open6 hS hO ho hr (by omega)]
    unfold canonEntryStart canonPosStride slotOff6 posStride6
    split_ifs <;> ring
  have hmul : (row + 1) * (1 + o.path) ≤ o.t * (1 + o.path) := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hlenPrev : (P.getD (i - 1) default).len = if slot - 1 = 0 then o.row else 64 := by
    rw [hiPrev, Nat.add_assoc, opensOK_at hO ho (by omega), o.plan_getD hr (by omega)]
    split_ifs <;> rfl
  simp only [ansLane6, hPrevNZ, ite_false, hePrev, hlenPrev, canonEntryAnswer]
  split_ifs <;> omega

theorem streamOkL6_PL : streamOkL6 PL = true := streamOkP17L
theorem qOk6_PL : qOk6 PL opensP17L lay6L = true :=
  qOkP17L lay6L (by decide) (by decide) (by decide)
theorem openingSitesCanon_PL : OpeningSitesCanon PL opensP17L :=
  openingSitesCanon_of_opensOK streamOkP17L opensOKP17L

private theorem canonEntryStart_addBase (base offset : ℕ) (o : Open6Q) (row slot : ℕ) :
    canonEntryStart (base + offset) o row slot = base + canonEntryStart offset o row slot := by
  unfold canonEntryStart; dsimp only
  split_ifs <;> omega

private theorem canonEntryAnswer_addBase (base offset : ℕ) (o : Open6Q) (row slot : ℕ) :
    canonEntryAnswer (base + offset) o row slot = base + canonEntryAnswer offset o row slot := by
  unfold canonEntryAnswer
  rw [canonEntryStart_addBase]
  split_ifs <;> omega

private def canonParentLane (plan : List PE6) (lay : Layout6) (o : Open6Q) (row slot l : ℕ) : ℕ :=
  if l = 3 then projectionCell lay o row slot
  else canonEntryAnswer (lay.sb + eLane6 plan o.i0) o row slot + l

private theorem openingFirstFactsCanon {plan : List PE6} {lay : Layout6} {gate bits : ℕ} {o : Open6Q}
    {cx : Ctx} {M : Mem} {p : Ptr}
    (h : SegsHold cx M p (openingLoopsCanon plan lay gate bits o p).2)
    (hA : SegsAssert M p (openingLoopsCanon plan lay gate bits o p).2)
    (hpath : 1 ≤ o.path) (hheight : o.path < o.h)
    (hk : ∀ c ∈ pchunks o.t, c.2 ≤ lay.K)
    (hg : ∀ i < 2 ^ lay.K, M.k (gate + i) = 1)
    (hb : ∀ j < o.t, ∀ z < o.h, M.k (bits + o.h * j + z) = 0 ∨ M.k (bits + o.h * j + z) = 1)
    {N : ℕ} (hinj : GInj N) (hn : cx.cells .K ≤ N)
    (hcap : lay.sb + eLane6 plan o.ce + 1 + o.co / 8 + 4 * 2 ^ (o.h - o.path) ≤ N)
    {j : ℕ} (hj : j < o.t) :
    let base := lay.sb + eLane6 plan o.i0
    let leaf := canonEntryStart base o j 0
    let first := canonEntryStart base o j 1
    let top := canonEntryAnswer base o j o.path
    let cap := lay.sb + eLane6 plan o.ce + 1 + o.co / 8
    M.k leaf = kOf o.row ∧
    (∀ l < 4, M.k (top + l) =
      M.k (cap + 4 * bitSum M (bits + o.h * j + o.path) [] [] (o.h - o.path) + l)) ∧
    M.k first = kOf 64 ∧
    (∀ l < 4, M.k (canonParentLane plan lay o j 0 l) =
      if M.k (bits + o.h * j) = 1 then M.k (first + 5 + l) else M.k (first + 1 + l)) := by
  obtain ⟨c, hc, hc1, hc2, hc3⟩ := pchunks_cover hj
  simp only [openingLoopsCanon] at h hA
  rw [hold_bind] at h; rw [assert_bind] at hA
  obtain ⟨q, hq, hqA⟩ := seqAll_both _ _ h.1 hA.1 _ (List.mem_map_of_mem hc)
  rw [hold_bind] at hq; rw [assert_bind] at hqA
  have d : j - c.1 < 2 ^ [c.2].sum := by simpa using hc3
  have unify := unflat_one' d
  have hGate : M.k (gate + 2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1)) = 1 := by
    have hsize := realCount_le o.t c.1 c.2
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (hk c hc)
    rw [show gate + 2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1) =
      gate + (2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1)) by omega]
    exact hg _ (by omega)
  have rows (stride : ℕ) : stride * c.1 + stride * (j - c.1) = stride * j := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hc1]
  have hTop := capLoop_specStrided hq.1 hqA.1 d (by omega)
    (by simpa [unify, Lvm.Loop.dot] using hGate)
    (fun y hy ↦ by
      rw [unify]; simp only [Lvm.Loop.dot, Nat.add_zero]
      convert hb j hj (o.path + y) (by omega) using 3 <;> have := rows o.h <;> omega)
    hinj hn hcap
  have hNodes := hq.2; have hNodesA := hqA.2
  rw [hold_bind] at hNodes; rw [assert_bind] at hNodesA
  have hFirst := nodeLoop_specStrided hNodes.1 hNodesA.1 d
    (by simpa [unify, Lvm.Loop.dot] using hGate)
    (by
      rw [unify]; simp only [Lvm.Loop.dot, Nat.add_zero]
      have e := rows o.h
      simpa [show bits + o.h * c.1 + o.h * (j - c.1) = bits + o.h * j by omega] using hb j hj 0 (by omega))
  simp only [unify, Lvm.Loop.dot, Nat.add_zero] at hTop hFirst
  have hP := rows (canonPosStride o)
  have hB := rows o.h
  have hpn : o.path ≠ 0 := by omega
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold canonEntryStart; simp only [ite_true]
    convert hTop.1 using 2; nlinarith only [hP]
  · intro l hl
    have htop := hTop.2 l hl
    have hbits := bitSum_congr M (bits + o.h * c.1 + o.path) (bits + o.h * j + o.path)
      [o.h] [] [j - c.1] [] (o.h - o.path) (fun y _ ↦ by simp only [Lvm.Loop.dot]; omega)
    rw [hbits] at htop
    unfold canonEntryAnswer canonEntryStart; simp only [hpn, ite_false]
    convert htop using 2 <;> nlinarith only [hP]
  · unfold canonEntryStart; simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    convert hFirst.1 using 2; nlinarith only [hP]
  · intro l hl
    have hr := hFirst.2 l hl
    have eb : bits + o.h * c.1 + o.h * (j - c.1) = bits + o.h * j := by omega
    rw [eb] at hr
    unfold canonParentLane canonEntryAnswer canonEntryStart
    simp only [ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false, Nat.sub_self, Nat.mul_zero, Nat.add_zero,
      Lvm.Loop.dot, Nat.add_zero, Nat.one_mul] at hr ⊢
    by_cases h3 : l = 3
    · subst h3
      simp only [priorBase, priorStride, ite_true, projectionCell, Nat.zero_mul, Nat.add_zero,
        Lvm.Loop.dot, Nat.one_mul] at hr ⊢
      have e1 : projectionBase lay o + c.1 + (j - c.1) = projectionBase lay o + j := by omega
      have e2 : lay.sb + eLane6 plan o.i0 + (5 + o.row / 8) + canonPosStride o * c.1 + 5 + 3 +
          canonPosStride o * (j - c.1) =
          lay.sb + eLane6 plan o.i0 + j * canonPosStride o + (5 + o.row / 8) + 5 + 3 := by
        nlinarith only [hP]
      have e3 : lay.sb + eLane6 plan o.i0 + (5 + o.row / 8) + canonPosStride o * c.1 + 1 + 3 +
          canonPosStride o * (j - c.1) =
          lay.sb + eLane6 plan o.i0 + j * canonPosStride o + (5 + o.row / 8) + 1 + 3 := by
        nlinarith only [hP]
      rw [e1, e2, e3] at hr
      exact hr
    · simp only [priorBase, priorStride, h3, ite_false, Lvm.Loop.dot, Nat.add_zero] at hr ⊢
      have e1 : lay.sb + eLane6 plan o.i0 + canonPosStride o * c.1 + 1 + o.row / 8 + l +
          canonPosStride o * (j - c.1) =
          lay.sb + eLane6 plan o.i0 + j * canonPosStride o + (1 + o.row / 8) + l := by
        nlinarith only [hP]
      have e2 : lay.sb + eLane6 plan o.i0 + (5 + o.row / 8) + canonPosStride o * c.1 + 5 + l +
          canonPosStride o * (j - c.1) =
          lay.sb + eLane6 plan o.i0 + j * canonPosStride o + (5 + o.row / 8) + 5 + l := by
        nlinarith only [hP]
      have e3 : lay.sb + eLane6 plan o.i0 + (5 + o.row / 8) + canonPosStride o * c.1 + 1 + l +
          canonPosStride o * (j - c.1) =
          lay.sb + eLane6 plan o.i0 + j * canonPosStride o + (5 + o.row / 8) + 1 + l := by
        nlinarith only [hP]
      rw [e1, e2, e3] at hr
      exact hr

private theorem openingLaterFactsCanon {plan : List PE6} {lay : Layout6} {gate bits : ℕ} {o : Open6Q}
    {cx : Ctx} {M : Mem} {p : Ptr}
    (h : SegsHold cx M p (openingLoopsCanon plan lay gate bits o p).2)
    (hA : SegsAssert M p (openingLoopsCanon plan lay gate bits o p).2)
    (hheight : o.path < o.h)
    (hk : ∀ c ∈ pchunks o.t, c.2 ≤ lay.K)
    (hg : ∀ i < 2 ^ lay.K, M.k (gate + i) = 1)
    (hb : ∀ j < o.t, ∀ z < o.h, M.k (bits + o.h * j + z) = 0 ∨ M.k (bits + o.h * j + z) = 1)
    {j layer : ℕ} (hj : j < o.t) (hlayer : layer + 1 < o.path) :
    let base := lay.sb + eLane6 plan o.i0
    let curr := canonEntryStart base o j (layer + 2)
    M.k curr = kOf 64 ∧
      ∀ l < 4, M.k (canonParentLane plan lay o j (layer + 1) l) =
        if M.k (bits + o.h * j + (layer + 1)) = 1 then M.k (curr + 5 + l) else M.k (curr + 1 + l) := by
  obtain ⟨c, hc, hc1, hc2, hc3⟩ := pchunks_cover hj
  obtain ⟨d, hd, hd1, hd2⟩ := chunks_cover (n := o.path - 1) (k := layer) (by omega)
  simp only [openingLoopsCanon] at h hA
  rw [hold_bind] at h; rw [assert_bind] at hA
  obtain ⟨q, hq, hqA⟩ := seqAll_both _ _ h.1 hA.1 _ (List.mem_map_of_mem hc)
  rw [hold_bind] at hq; rw [assert_bind] at hqA
  have hq2 := hq.2; have hq2A := hqA.2
  rw [hold_bind] at hq2; rw [assert_bind] at hq2A
  have hq3 := hq2.2; have hq3A := hq2A.2
  rw [hold_bind] at hq3; rw [assert_bind] at hq3A
  obtain ⟨r, hr, hrA⟩ := seqAll_both _ _ hq3.1 hq3A.1 _ (List.mem_map_of_mem hd)
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (hk c hc)
  have dlt : layer - d.1 < 2 ^ d.2 := by omega
  have jf : layer - d.1 + 2 ^ d.2 * (j - c.1) < 2 ^ [d.2, c.2].sum := by
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_add]
    have e := Nat.mul_le_mul_left (2 ^ d.2) (show j - c.1 + 1 ≤ 2 ^ c.2 by omega)
    rw [Nat.mul_add, Nat.mul_one] at e; omega
  have flatten := unflat_two' (dc := d.2) (dx := c.2) (c := layer - d.1) (y := j - c.1) dlt hc3
  have hGate : M.k (gate + 2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1)) = 1 := by
    have hsize := realCount_le o.t c.1 c.2
    rw [show gate + 2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1) =
      gate + (2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1)) by omega]
    exact hg _ (by omega)
  have rows (stride : ℕ) : stride * c.1 + stride * (j - c.1) = stride * j := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hc1]
  have layers (stride : ℕ) : stride * d.1 + stride * (layer - d.1) = stride * layer := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hd1]
  have bitAddr : bits + o.h * c.1 + d.1 + 1 + (layer - d.1 + o.h * (j - c.1)) =
      bits + o.h * j + (layer + 1) := by have := rows o.h; omega
  have hNode := nodeLoop_specStrided hr hrA jf
    (by simpa [flatten, Lvm.Loop.dot] using hGate)
    (by
      rw [flatten]; simp only [Lvm.Loop.dot, Nat.add_zero, Nat.one_mul]
      rw [bitAddr]; exact hb j hj (layer + 1) (by omega))
  simp only [flatten, Lvm.Loop.dot, Nat.add_zero] at hNode
  have hP := rows (canonPosStride o)
  have hL13 := layers 13
  have hLt := layers o.t
  dsimp only
  unfold canonEntryStart
  simp only [show layer + 2 ≠ 0 by omega, ite_false, show layer + 2 - 1 = layer + 1 by omega]
  refine ⟨?_, ?_⟩
  · convert hNode.1 using 2; nlinarith only [hP, hL13]
  · intro l hl
    have res := hNode.2 l hl
    simp only [Nat.one_mul] at res
    rw [bitAddr] at res
    unfold canonParentLane canonEntryAnswer canonEntryStart
    simp only [show layer + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
    by_cases h3 : l = 3
    · subst h3
      simp only [priorBase, priorStride, ite_true, projectionCell, Nat.one_mul, Lvm.Loop.dot, Nat.add_zero] at res ⊢
      have e1 : projectionBase lay o + (d.1 + 1) * o.t + c.1 + (o.t * (layer - d.1) + (j - c.1)) =
          projectionBase lay o + (layer + 1) * o.t + j := by
        have h1 : (d.1 + 1) * o.t + o.t * (layer - d.1) = (layer + 1) * o.t := by
          rw [Nat.add_mul, Nat.one_mul]; nlinarith only [hLt]
        omega
      have e2 : lay.sb + eLane6 plan o.i0 + (5 + o.row / 8) + canonPosStride o * c.1 + 13 * d.1 + 13 + 5 + 3 +
          (13 * (layer - d.1) + canonPosStride o * (j - c.1)) =
          lay.sb + eLane6 plan o.i0 + j * canonPosStride o + (5 + o.row / 8) + 13 * (layer + 1) + 5 + 3 := by
        nlinarith only [hP, hL13]
      have e3 : lay.sb + eLane6 plan o.i0 + (5 + o.row / 8) + canonPosStride o * c.1 + 13 * d.1 + 13 + 1 + 3 +
          (13 * (layer - d.1) + canonPosStride o * (j - c.1)) =
          lay.sb + eLane6 plan o.i0 + j * canonPosStride o + (5 + o.row / 8) + 13 * (layer + 1) + 1 + 3 := by
        nlinarith only [hP, hL13]
      rw [e1, e2, e3] at res
      exact res
    · simp only [priorBase, priorStride, h3, ite_false, Lvm.Loop.dot, Nat.add_zero] at res ⊢
      have e1 : lay.sb + eLane6 plan o.i0 + (5 + o.row / 8) + canonPosStride o * c.1 + 13 * d.1 + 9 + l +
          (13 * (layer - d.1) + canonPosStride o * (j - c.1)) =
          lay.sb + eLane6 plan o.i0 + j * canonPosStride o + (5 + o.row / 8) + 13 * layer + 9 + l := by
        nlinarith only [hP, hL13]
      have e2 : lay.sb + eLane6 plan o.i0 + (5 + o.row / 8) + canonPosStride o * c.1 + 13 * d.1 + 13 + 5 + l +
          (13 * (layer - d.1) + canonPosStride o * (j - c.1)) =
          lay.sb + eLane6 plan o.i0 + j * canonPosStride o + (5 + o.row / 8) + 13 * (layer + 1) + 5 + l := by
        nlinarith only [hP, hL13]
      have e3 : lay.sb + eLane6 plan o.i0 + (5 + o.row / 8) + canonPosStride o * c.1 + 13 * d.1 + 13 + 1 + l +
          (13 * (layer - d.1) + canonPosStride o * (j - c.1)) =
          lay.sb + eLane6 plan o.i0 + j * canonPosStride o + (5 + o.row / 8) + 13 * (layer + 1) + 1 + l := by
        nlinarith only [hP, hL13]
      rw [e1, e2, e3] at res
      exact res

/-- **Soundness of canonical row-major `linkProgramCanon`**: yields `LaneLinkMapped (· - 1)` and `PadOkB`. -/
theorem linkProgramCanon_lanes {P : List PE6} {os : List Open6Q} {lay : Layout6} {ws : List Word}
    {c : Ctx} {M : Mem} (hS : streamOkL6 P = true) (hP2 : 2 ≤ P.length) (sites : OpeningSitesCanon P os)
    (hQ : QOk6 P os lay) (hin : QIn6 P os lay ws M) (hProj : ProjectedLinksCanon P lay os M)
    (hws : 2 ^ lay.m ≤ ws.length) {N : ℕ} (hinj : GInj N) (hN : c.cells .K ≤ N)
    (hNs : lay.sb + 2 ^ lay.m ≤ N) {pt : Ptr}
    (h : SegsHold c M pt (linkProgramCanon P os lay pt).2)
    (hA : SegsAssert M pt (linkProgramCanon P os lay pt).2) :
    LaneLinkMapped (· - 1) P (digAt M.k lay.cp) ws ∧ PadOkB (wordsBytes ws) (hashedLen6 P) := by
  simp only [linkProgramCanon] at h hA
  rw [hold_bind] at h; rw [assert_bind] at hA
  obtain ⟨hz1, -⟩ := stepArr_spec h.1
  have hz : ∀ x < 2 ^ lay.K, M.k (pt.k + x) = 1 := fun x hx ↦ by rw [hz1 x hx, hin.flag]
  have h2 := h.2; have hA2 := hA.2
  rw [stepArr_apply] at h2 hA2
  rw [hold_bind] at h2; rw [assert_bind] at hA2
  have QE : ∀ a b v, (a, b, v) ∈ qltEntries6 P lay → M.k a = kOf v ∧ ∀ l < 4, M.k (a + 1 + l) = M.k (b + l) :=
    fun a b v he ↦ qlt_entry6 hQ hin hinj hN hNs h2.1 hA2.1 he
  have QB : ∀ a b v, (a, b, v) ∈ qltEntries6 P lay → lay.sb ≤ a ∧ lay.sb ≤ b ∧ a + 5 ≤ lay.sb + 2 ^ lay.m ∧
      b + 4 ≤ lay.sb + 2 ^ lay.m ∧ v < 2 ^ 64 := fun a b v he ↦ hQ.qbound _ he
  have h3 := h2.2; have hA3 := hA2.2
  rw [hold_bind] at h3; rw [assert_bind] at hA3
  have h4 := h3.2; have hA4 := hA3.2
  have hopk : ∀ k, k < os.length → ∀ o, os.getD k default = o →
      ∃ q, SegsHold c M q (openingLoopsCanon P lay pt.k (bitBase6 os lay k) o q).2 ∧
        SegsAssert M q (openingLoopsCanon P lay pt.k (bitBase6 os lay k) o q).2 := by
    intro k hk o hko
    obtain ⟨q, hq1, hq2⟩ := seqAll_both _ _ h3.1 hA3.1 _ (List.mem_map_of_mem (List.mem_range.mpr hk))
    subst hko; exact ⟨q, hq1, hq2⟩
  have hT := hQ.hT
  have hL8 : hashedLen6 P % 8 = 0 := hashedLen6_mod hS (by omega)
  have LE : ∀ a b, a < 2 ^ lay.m → b < 2 ^ lay.m → M.k (lay.sb + a) = M.k (lay.sb + b) → lw ws a = lw ws b :=
    fun a b ha hb e ↦ lw_of_laneK (by rw [← hin.stream a ha, ← hin.stream b hb, e])
  have LV : ∀ a v, a < 2 ^ lay.m → v < 2 ^ 64 → M.k (lay.sb + a) = kOf v → lw ws a = v :=
    fun a v ha hv e ↦ lw_of_kOf hv (by rw [← hin.stream a ha, e])
  have OE : ∀ i < P.length, (P.getD i default).k.isOpen = true →
      ∃ o row slot, P.getD i default = openingKind o row slot ∧
        lw ws (eLane6 P i) = (P.getD i default).len ∧
        (slot ≠ 0 → ∀ l < 4, lw ws ((if ansBit6 P ws (o.pd0 + row / o.per)
          (row % o.per * o.h + (slot - 1)) then eLane6 P i + 5 else eLane6 P i + 1) + l) =
          projectNat l (lw ws (ansLane6 P (i - 1) + l))) ∧
        (slot = o.path → ∀ l < 4, lw ws (eLane6 P i + 9 + l) =
          lw ws (eLane6 P o.ce + 1 + o.co / 8 + 4 *
            posL6 P ws (o.pd0 + row / o.per) (row % o.per * o.h + o.path) (o.h - o.path) + l)) := by
    intro i hi he
    obtain ⟨k, o, row, slot, hk, hko, hr, hs, hi1, hkind, heLane, hprev⟩ := sites i hi he
    have ho : o ∈ os := by
      rw [← hko, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
    obtain ⟨hp1, hph, hK, hcap, hrow⟩ := hQ.opens o ho
    obtain ⟨q, hq, hqA⟩ := hopk k hk o hko
    have hbits : ∀ r < o.t, ∀ z < o.h, M.k (bitBase6 os lay k + o.h * r + z) =
        if ansBit6 P ws (o.pd0 + r / o.per) (r % o.per * o.h + z) then 1 else 0 := by
      intro r hrr z hz'
      have hb' := hin.bits k hk r (by rwa [hko]) z (by rwa [hko])
      rwa [hko] at hb'
    have hb : ∀ r < o.t, ∀ z < o.h, M.k (bitBase6 os lay k + o.h * r + z) = 0 ∨
        M.k (bitBase6 os lay k + o.h * r + z) = 1 := fun r hrr z hz' ↦ by
      rw [hbits r hrr z hz']; split <;> simp
    have facts := openingFirstFactsCanon hq hqA hp1 hph hK hz hb hinj hN (by omega) hr
    have hlane := lanes_in6 hS hi1 hi
    have addr : canonEntryStart (lay.sb + eLane6 P o.i0) o row slot = lay.sb + eLane6 P i := by
      rw [canonEntryStart_addBase, ← heLane]
    have nodes : slot ≠ 0 → M.k (lay.sb + eLane6 P i) = kOf 64 ∧
        ∀ l < 4, projectField l (M.k (lay.sb + ansLane6 P (i - 1) + l)) =
          if M.k (bitBase6 os lay k + o.h * row + (slot - 1)) = 1
          then M.k (lay.sb + eLane6 P i + 5 + l) else M.k (lay.sb + eLane6 P i + 1 + l) := by
      intro hn
      have prev : canonEntryAnswer (lay.sb + eLane6 P o.i0) o row (slot - 1) =
          lay.sb + ansLane6 P (i - 1) := by
        rw [canonEntryAnswer_addBase, hprev hn]
      have appP (l : ℕ) : M.k (canonParentLane P lay o row (slot - 1) l) =
          projectField l (M.k (lay.sb + ansLane6 P (i - 1) + l)) := by
        by_cases pos : l = 3
        · subst l
          simp only [canonParentLane, projectField, ite_true]
          rw [hProj o ho row hr (slot - 1) (by omega), prev]
        · simp only [canonParentLane, projectField, pos, ite_false, prev]
      rcases slot with _ | _ | u
      · contradiction
      · dsimp only at facts; rw [addr] at facts
        exact ⟨facts.2.2.1, fun l hl ↦ (appP l).symm.trans (facts.2.2.2 l hl)⟩
      · have later := openingLaterFactsCanon hq hqA hph hK hz hb hr (layer := u) (by omega)
        dsimp only at later; rw [addr] at later
        refine ⟨later.1, fun l hl ↦ ?_⟩
        have eq := appP l; rw [show u + 1 + 1 - 1 = u + 1 by omega] at eq
        exact eq.symm.trans (later.2 l hl)
    refine ⟨o, row, slot, hkind, ?_, ?_, ?_⟩
    · by_cases hs0 : slot = 0
      · subst slot; rw [hkind, openingKind, if_pos rfl]
        have lf := facts.1; rw [addr] at lf; exact LV _ _ (by omega) hrow lf
      · rw [hkind, openingKind, if_neg hs0]
        exact LV _ _ (by omega) (by decide : 64 < 2 ^ 64) (nodes hs0).1
    · intro hn l hl
      have previousBound : ansLane6 P (i - 1) + 4 < 2 ^ lay.m := by
        by_cases hz0 : i - 1 = 0
        · simp only [ansLane6, hz0, ite_true]; omega
        · have hp := lanes_in6 hS (i := i - 1) (by omega) (by omega)
          simp only [ansLane6, hz0, ite_false]; omega
      have res := (nodes hn).2 l hl
      rw [hbits row hr (slot - 1) (by omega)] at res
      have len64 : (P.getD i default).len = 64 := by rw [hkind, openingKind, if_neg hn]
      rw [len64] at hlane
      have lift (src : ℕ) (lim : src + l < 2 ^ lay.m)
          (eq : projectField l (M.k (lay.sb + (ansLane6 P (i - 1) + l))) = M.k (lay.sb + (src + l))) :
          lw ws (src + l) = projectNat l (lw ws (ansLane6 P (i - 1) + l)) := by
        rw [hin.stream _ (by omega), hin.stream _ lim] at eq
        exact projectField_lane ws l _ _ eq.symm
      by_cases hbit : ansBit6 P ws (o.pd0 + row / o.per) (row % o.per * o.h + (slot - 1)) = true
      · simp only [hbit, ite_true, Nat.add_assoc] at res ⊢
        simpa only [Nat.add_assoc] using lift (eLane6 P i + 5) (by omega) (by simpa only [Nat.add_assoc] using res)
      · simp only [if_neg hbit] at res ⊢
        simp only [if_neg fk01, Nat.add_assoc] at res ⊢
        simpa only [Nat.add_assoc] using lift (eLane6 P i + 1) (by omega) (by simpa only [Nat.add_assoc] using res)
    · intro eq l hl
      have hpn : o.path ≠ 0 := by omega
      subst slot
      have top := facts.2.1 l hl
      have eAns : canonEntryAnswer (lay.sb + eLane6 P o.i0) o row o.path = lay.sb + eLane6 P i + 9 := by
        unfold canonEntryAnswer; rw [if_neg hpn, addr]
      rw [eAns] at top
      have hbs : bitSum M (bitBase6 os lay k + o.h * row + o.path) [] [] (o.h - o.path) =
          posL6 P ws (o.pd0 + row / o.per) (row % o.per * o.h + o.path) (o.h - o.path) :=
        bitSum_posL6 fun z hz' ↦ by simpa only [Nat.add_assoc] using hbits row hr (o.path + z) (by omega)
      rw [hbs] at top
      have hpl := posL6_lt P ws (o.pd0 + row / o.per) (row % o.per * o.h + o.path) (o.h - o.path)
      have len64 : (P.getD i default).len = 64 := by rw [hkind, openingKind, if_neg hpn]
      rw [len64] at hlane
      exact LE _ _ (by omega) (by omega) (by simpa only [Nat.add_assoc] using top)
  have FSM : ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g →
      (lay.sb + eLane6 P i, lay.sb + ansLane6 P st, (P.getD i default).len) ∈ qltEntries6 P lay := by
    intro i hi st g hk
    have hgi : P.getD i default = P[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hgi] at hk ⊢
    apply List.mem_append_left; apply List.mem_append_right; rw [List.mem_filterMap]
    exact ⟨(P[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]), by simp only [hk]⟩
  have SDM : ∀ i < P.length, (P.getD i default).k = .seed →
      (lay.sb + eLane6 P i, lay.sb + ansLane6 P 0, (P.getD i default).len) ∈ qltEntries6 P lay := by
    intro i hi hk
    have hgi : P.getD i default = P[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hgi] at hk ⊢
    apply List.mem_append_left; apply List.mem_append_right; rw [List.mem_filterMap]
    exact ⟨(P[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]), by simp only [hk]⟩
  have m0 : (lay.sb, lay.sb + 1, lane0C) ∈ qltEntries6 P lay :=
    List.mem_append_left _ (List.mem_append_left _ (by simp))
  have m1 : (lay.sb + 1, lay.sb + 2, lane1C6) ∈ qltEntries6 P lay :=
    List.mem_append_left _ (List.mem_append_left _ (by simp))
  have SC : (P.getD 1 default).k = .seed → ∀ l < 4, M.k (lay.sb + eLane6 P 1 + 5 + l) = M.k (lay.cp + l) := by
    intro hk1 l hl
    have hs := h4; have hsA := hA4
    simp only [seedChk, if_pos hk1] at hs hsA
    rw [hold_bind] at hs; rw [assert_bind] at hsA
    obtain ⟨q, hq1, hq2⟩ := seqAll_both _ _ hs.1 hsA.1 _ (List.mem_map_of_mem (List.mem_range.mpr hl))
    exact assertEqKK_spec hq1 hq2 hin.flag
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ m0; exact LV 0 _ (by omega) b5 (by simpa using (QE _ _ _ m0).1)
  · obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ m1; exact LV 1 _ (by omega) b5 (QE _ _ _ m1).1
  · intro i h1 hi
    cases hk : (P.getD i default).k with
    | q0 => have := streamOk6_entry hS hi; simp only [entryOk6, hk] at this; simp at this; omega
    | seed => have hm := SDM i hi hk; obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ hm; exact LV _ _ (by omega) b5 (QE _ _ _ hm).1
    | fs st g => have hm := FSM i hi st g hk; obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ hm; exact LV _ _ (by omega) b5 (QE _ _ _ hm).1
    | leaf => obtain ⟨-, -, -, -, he, -⟩ := OE i hi (by rw [hk]; rfl); exact he
    | node _ _ _ _ _ => obtain ⟨-, -, -, -, he, -⟩ := OE i hi (by rw [hk]; rfl); exact he
  · intro i hi st g hk l hl
    have hm := FSM i hi st g hk; obtain ⟨-, -, b3, b4, -⟩ := QB _ _ _ hm
    refine LE _ _ (by omega) (by omega) ?_
    rw [show lay.sb + (eLane6 P i + 1 + l) = lay.sb + eLane6 P i + 1 + l by omega,
      show lay.sb + (ansLane6 P st + l) = lay.sb + ansLane6 P st + l by omega]
    exact (QE _ _ _ hm).2 l hl
  · intro i hi hk
    have hm := SDM i hi hk; obtain ⟨-, -, b3, b4, -⟩ := QB _ _ _ hm
    have hE := streamOk6_entry hS hi
    simp only [entryOk6, hk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
    obtain ⟨rfl, h64⟩ := hE
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · refine LE _ _ (by omega) (by omega) ?_
      rw [show lay.sb + (eLane6 P 1 + 1 + l) = lay.sb + eLane6 P 1 + 1 + l by omega,
        show lay.sb + (ansLane6 P 0 + l) = lay.sb + ansLane6 P 0 + l by omega]
      exact (QE _ _ _ hm).2 l hl
    · have hin1 := lanes_in6 hS le_rfl hi
      refine wordsBytes_digAt (by omega) fun l hl ↦ ?_
      rw [← SC hk l hl, show lay.sb + eLane6 P 1 + 5 + l = lay.sb + (eLane6 P 1 + 5 + l) by omega]
      exact hin.stream _ (by omega)
  · intro i hi pe sh h lvl cap hk l hl
    obtain ⟨o, jj, y, hpe, -, hnode, -⟩ := OE i hi (by rw [hk]; rfl)
    rw [hpe, openingKind] at hk
    by_cases hy0 : y = 0
    · rw [if_pos hy0] at hk; cases hk
    · rw [if_neg hy0] at hk; simp only [EK6.node.injEq] at hk
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hk; exact hnode hy0 l hl
  · intro i hi pe sh h lvl ce co path hk l hl
    obtain ⟨o, jj, y, hpe, -, -, hcap⟩ := OE i hi (by rw [hk]; rfl)
    rw [hpe, openingKind] at hk
    by_cases hy0 : y = 0
    · rw [if_pos hy0] at hk; cases hk
    · rw [if_neg hy0] at hk; simp only [EK6.node.injEq] at hk
      obtain ⟨rfl, rfl, rfl, rfl, hc⟩ := hk
      by_cases hyp : y = o.path
      · rw [if_pos hyp] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc; exact hcap hyp l hl
      · rw [if_neg hyp] at hc; cases hc
  · intro q hq1 hq2
    have hnbEq : Lvm.QLink.nBlk (hashedLen6 P) = Lvm.KSponge.nBlk (hashedLen6 P) := rfl
    have hk : q / 8 - hashedLen6 P / 8 < 17 * Lvm.QLink.nBlk (hashedLen6 P) - hashedLen6 P / 8 := by omega
    have hm : (lay.sb + q / 8, lay.sb + q / 8 + 1, padLane (hashedLen6 P) (q / 8)) ∈ qltEntries6 P lay := by
      apply List.mem_append_right; rw [List.mem_map]
      exact ⟨q / 8 - hashedLen6 P / 8, List.mem_range.mpr hk, by
        simp only [show hashedLen6 P / 8 + (q / 8 - hashedLen6 P / 8) = q / 8 by omega]⟩
    obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ hm
    have hv := LV _ _ (by omega) b5 (QE _ _ _ hm).1
    have hb := byte_of_lane ws (q / 8) (q % 8) (Nat.mod_lt _ (by norm_num))
    rw [show 8 * (q / 8) + q % 8 = q by omega, hv, padLane_byte _ _ _ (Nat.mod_lt _ (by norm_num)),
      show 8 * (q / 8) + q % 8 = q by omega] at hb
    exact hb

/-- `LinkOkMapped (· - 1)` is `LinkOk6`. -/
theorem linkOk6_of_mapped {P : List PE6} {c : Digest} {tr : Trace} (h : LinkOkMapped (· - 1) P c tr) :
    LinkOk6 P c tr := h

/-! ## 5. `vs6M_of_drive6L` and `accV_VLeaf_of_link` -/

/-- Driver transcript `accOf` on `sched6L P17L`. -/
def accOfL (π : ByteArray) (tr : Trace) : List V.NV :=
  ((PA π P17L.levs tr).walk P17L.levs (sched6L P17L) (ns0 P17L (aOf tr 1), 2)).1.acc

/-- `refsOK` follows directly from `streamOkL6` (no `decide`). -/
theorem refsOK_of_streamOkL6 {P : List PE6} (h : streamOkL6 P = true) : refsOK P = true := by
  have hstep : ∀ (i : ℕ) (es : List PE6),
      (∀ k < es.length, entryOk6 P (es.getD k default) (i + k) = true) → refsFrom i es = true := by
    intro i es
    induction es generalizing i with
    | nil => intro _; rfl
    | cons e es ih =>
      intro hall
      simp only [refsFrom, Bool.and_eq_true]
      refine ⟨?_, ih (i + 1) fun k hk ↦ by
        have := hall (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this⟩
      have he := hall 0 (by simp)
      simp only [List.getD_cons_zero, Nat.add_zero] at he
      rcases e with ⟨k, len⟩
      rcases k with _ | _ | ⟨st, g⟩ | _ | ⟨pd, sh, hh, lvl, cap⟩
      · simpa [refsOK1, entryOk6] using he
      · simpa [refsOK1, entryOk6] using he
      · simp only [entryOk6, Bool.and_eq_true, decide_eq_true_eq] at he
        simp only [refsOK1, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨he.1.2, he.1.1⟩
      · simpa [refsOK1, entryOk6] using he
      · simp only [entryOk6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
        rcases cap with _ | ⟨ce, co, path⟩
        · obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩ := he
          simp only [refsOK1, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨⟨⟨⟨h5, by omega⟩, h1⟩, by omega⟩, trivial⟩
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
          obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ⟨⟨⟨⟨⟨_, hc1⟩, _⟩, _⟩, _⟩, hc2⟩⟩ := he
          simp only [refsOK1, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨⟨⟨⟨h5, by omega⟩, h1⟩, by omega⟩, ⟨hc2, hc1⟩⟩
  exact hstep 0 P fun k hk ↦ by simpa using streamOk6_entry h hk

theorem refsOK_PL : refsOK PL = true := refsOK_of_streamOkL6 streamOkP17L

private theorem forty_mul_len_le_slenS : ∀ (l : List ℕ), 40 * l.length ≤ slenS l
  | [] => by simp [slenS]
  | a :: l => by
    have := forty_mul_len_le_slenS l
    simp only [slenS, List.length_cons, List.map_cons, List.sum_cons] at this ⊢
    omega

private theorem forty_mul_len_le_sum : ∀ l : List PE6, 40 * l.length ≤ (l.map fun e ↦ 40 + e.len).sum
  | [] => by simp
  | e :: es => by
    have := forty_mul_len_le_sum es
    simp only [List.length_cons, List.map_cons, List.sum_cons] at this ⊢
    omega

private theorem forty_mul_len_le_hashed (P : List PE6) : 40 * P.length ≤ hashedLen6 P := by
  have h0 := forty_mul_len_le_sum P
  have heq : hashedLen6 P = 1 + (P.map fun e ↦ 40 + e.len).sum := by
    simp [hashedLen6, slenS, lens6, List.map_map]
  omega

theorem len_PL_le : PL.length ≤ qVlvm := by
  have h1 := forty_mul_len_le_hashed PL
  have h2 : hashedLen6 PL = 280888 := cdConsts_P17L.2.2.2.2.2.1
  have hq : qVlvm = 16384 := rfl
  omega

theorem cap_PL : ∀ e ∈ PL, e.len ≤ queryCap := by
  have h := Lvm6.Q.simOK_P17L
  simp only [Lvm6.Q.simOKL, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Driver transcript `accOf` on `sched6L sh` (generic in `sh`). -/
def accOfLGen (sh : Lvm6.Shape) (π : ByteArray) (tr : Trace) : List V.NV :=
  ((PA π sh.levs tr).walk sh.levs (sched6L sh) (ns0 sh (aOf tr 1), 2)).1.acc

/-- **CA2 link for `VS6M m (toVL sh) F`** (generic in `sh` so `P17L` is never unfolded). -/
theorem vs6M_of_drive6L_gen (m : List UInt8) (sh : Lvm6.Shape) (hS : Lvm6.Q.simOKL sh = true)
    {F' : Trace → Bool} {F : ByteArray → List V.NV → Bool} {vk c : Digest} {π : ByteArray} {tr : Trace}
    (hD : OProg.runSeq tr (drive6 (planOfL sh) c π F') = some true)
    (hF : F' tr = true →
      V.hdrOkWithM m leafStmtF nodeStmtF (2 ^ sh.logN) vk c (π.extract 0 (hdrLen sh)) = true ∧
      PowOK6 (planOfL sh) tr ∧ F π (accOfLGen sh π tr) = true) :
    OProg.runSeq tr (V.VS6M m (toVL sh) F vk c π) = some true := by
  simp only [Lvm6.Q.simOKL, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨hW, hsok⟩, hl⟩, hcap⟩ := hS
  have hA : DAcc c π F' tr (planOfL sh) 0 0 := by simpa [DAcc, drive6] using hD
  obtain ⟨hH, hP, hFa⟩ := hF (dacc_F hA)
  have hFut : DFut c π F' tr (planOfL sh) 0 0 := ⟨hA, fun j hj st g he ↦ by simpa using hP j hj st g he, hcap⟩
  unfold planOfL at hFut
  obtain ⟨h0, hq0, -, -, -, -, hF1⟩ := fut_cons hFut
  obtain ⟨h1, hq1, -, -, hc1, hb1, hF2⟩ := fut_cons hF1
  simp only [advE, Lvm6.seedLen, Nat.add_sub_cancel_left, Nat.zero_add] at hc1 hb1 hF2 hq1
  simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hW
  obtain ⟨⟨hok, hpend⟩, -⟩ := hW
  have hpt : QPt sh c π F' tr w06 none (hdrLen sh) (ns0 sh (aOf tr 1)) (sched6L sh) :=
    ⟨⟨rfl, by decide, fun h ↦ absurd h (by decide), rfl, rfl, rfl, fun _ _ _ _ h ↦ by simp [w06] at h,
      fun _ _ _ h ↦ by simp [w06] at h, fun _ _ h ↦ by simp at h⟩, hF2, hok, hpend, hsok⟩
  obtain ⟨w', gh', off', heq, -, hpt'⟩ := sim_walk hl _ _ _ _ _ hpt
  have hfut' := hpt'.fut
  simp only [List.flatMap_nil, walk] at hfut'
  obtain ⟨hlen, hoff, -⟩ := dacc_nil hfut'.acc
  have hp' := hpt'.pend
  simp only [List.flatMap_nil, walk] at hp'
  have hoffV := hpt'.rel.offE
  unfold V.VS6M
  rw [ite_eq_left (show V.hdrLen (toVL sh) ≤ π.size by simpa [V.hdrLen, hdrLen, toVL] using hb1)]
  rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hH, hc1⟩)]
  have htr : tr = tr.drop 0 := rfl
  rw [htr, drop_eq_cons tr h0]
  simp only [OProg.runSeq]
  rw [ite_eq_left (by rw [hq0]; rfl), drop_eq_cons tr h1]
  simp only [OProg.runSeq]
  rw [ite_eq_left (by rw [hq1]; simp [mkQ, aOf_take tr (show 0 < 1 by omega), V.hdrLen, hdrLen, toVL])]
  rw [V.walkH_eq]
  refine (heq (fun ns ↦ OProg.ret (F π ns.acc && decide (π.size ≤ ns.off)))).trans ?_
  rw [List.drop_eq_nil_of_le hlen]
  simp only [OProg.runSeq, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hFa, by rw [hoffV, hp', hoff]; omega⟩

/-- **A linked Pure-Leaf_16 trace is accepted by `accV VLeaf`**. -/
theorem accV_VLeaf_of_link {vk c : Digest} {tr : Trace} {σ : Sig}
    (hS : Lvm.T.isS (reassemble6 PL tr) = true) (hL : LinkOk6 PL c tr)
    (hH : V.hdrOkWithM magicLeaf leafStmtF nodeStmtF (2 ^ 17) vk c
      ((reassemble6 PL tr).extract 0 (hdrLen P17L)) = true)
    (hPow : PowOK6 PL tr) (hF : FLeaf (reassemble6 PL tr) (accOfL (reassemble6 PL tr) tr) = true)
    (hπ : (reassemble6 PL tr).size < 2 ^ 64) (hsig : SigOk vk (traceDigest tr) σ = true) :
    Lvm.T.accV VLeaf vk c ⟨reassemble6 PL tr, tr, σ⟩ = true := by
  simp only [accV, accWith, Bool.and_eq_true, decide_eq_true_eq, SigOkF_eq, traceDigestF_eq]
  refine ⟨⟨⟨⟨hπ, hL.1 ▸ len_PL_le⟩, size_of_link hL cap_PL⟩, hsig⟩, ?_⟩
  rw [Vwith, ite_eq_left hS]
  exact vs6M_of_drive6L_gen magicLeaf P17L Lvm6.Q.simOK_P17L (F' := fun _ ↦ true) (F := FLeaf)
    (replay6 refsOK_PL hL _) fun _ ↦ ⟨hH, hPow, hF⟩

/-! ## 6. Header check for Pure-Leaf_16 (`magicLeafK`, `b = 0`, `n = 2^17`) -/

theorem PL_get0 : PL.getD 0 default = ⟨.q0, 7⟩ := rfl
theorem PL_get1 : PL.getD 1 default = ⟨.fs 0 0, seedLen P17L⟩ := rfl
theorem PL_len2 : 2 ≤ PL.length := by simp [PL, planOfL]

private theorem bodyTo_gen_two {P : List PE6} (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    (h1 : P.getD 1 default = ⟨.fs 0 0, 856⟩) (tr : Trace) : bodyTo tr P 2 = Lvm6.Q.hdrOf6 tr := by
  rw [Lvm6.Node.bodyTo_succ, Lvm6.Node.bodyTo_succ, h0, h1]
  simp [bodyTo, contrib6, Lvm6.Q.hdrOf6]

private theorem bodyTo_gen_from {P : List PE6} (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    (h1 : P.getD 1 default = ⟨.fs 0 0, 856⟩) (tr : Trace) :
    ∀ j, ∃ rest, bodyTo tr P (j + 2) = Lvm6.Q.hdrOf6 tr ++ rest
  | 0 => ⟨[], by rw [bodyTo_gen_two h0 h1, List.append_nil]⟩
  | j + 1 => by
    obtain ⟨r, hr⟩ := bodyTo_gen_from h0 h1 tr j
    exact ⟨r ++ _, by rw [show j + 1 + 2 = (j + 2) + 1 by omega, Lvm6.Node.bodyTo_succ, hr, List.append_assoc]⟩

theorem bl_reassemble_gen {P : List PE6} (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    (h1 : P.getD 1 default = ⟨.fs 0 0, 856⟩) (h2 : 2 ≤ P.length) (tr : Trace) :
    ∃ rest, Lvm.Replay.bl (reassemble6 P tr) = Lvm6.Q.hdrOf6 tr ++ rest := by
  rw [reassemble6, Lvm.Replay.bl_mk]
  have h := bodyTo_gen_from h0 h1 tr (P.length - 2)
  rwa [show P.length - 2 + 2 = P.length by omega] at h

theorem extract_hdr_gen {P : List PE6} (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    (h1 : P.getD 1 default = ⟨.fs 0 0, 856⟩) (h2 : 2 ≤ P.length) {c : Digest} {tr : Trace}
    (hL : LinkOk6 P c tr) :
    Lvm.Replay.bl ((reassemble6 P tr).extract 0 824) = Lvm6.Q.hdrOf6 tr := by
  obtain ⟨rest, h⟩ := bl_reassemble_gen h0 h1 h2 tr
  have hsz1 : (qOf tr 1).size = 856 := by
    have := (hL.2 1 (by rw [hL.1]; omega)).1
    rw [this, h1]
  have hhdr : (Lvm6.Q.hdrOf6 tr).length = 824 := by
    rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, hsz1]
  rw [show (824 : ℕ) = 0 + (Lvm6.Q.hdrOf6 tr).length by omega]
  exact Lvm6.Q.bl_extract_body (by rw [List.drop_zero, h]) rfl

/-- Generic header soundness for Pure-Leaf_16 (avoids unfolding `PL` in kernel). -/
theorem hdrOkLeaf_of_cells_gen {P : List PE6} (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    (h1 : P.getD 1 default = ⟨.fs 0 0, 856⟩) (h2 : 2 ≤ P.length)
    {ws : List Word} {M : Mem} {vk c : Digest}
    (hL : LinkOk6 P c (decode6 P ws))
    (hs : ∀ j < 27, M.k (sbC + j) = laneK ws j)
    (hcp : ∀ pr ∈ hdrPairs6 sigI.hd sbC, M.k pr.1 = M.k pr.2)
    (hmg : M.k (sbC + Lvm6.Q.hdrW 0) = magicLeafK) (hb0 : M.k (sbC + Lvm6.Q.hdrW 1) = 0)
    (hnk : M.k (sigI.hd + 13) = nStarK) (hch : ChildOkS sigI M.k)
    (hvk : digAt M.k sigI.vk = vk) (hcL : digAt M.k sigI.cL = c) :
    Lvm.T.isS (reassemble6 P (decode6 P ws)) = true ∧
      V.hdrOkWithM magicLeaf leafStmtF nodeStmtF (2 ^ 17) vk c
        ((reassemble6 P (decode6 P ws)).extract 0 824) = true ∧
      (∀ m < 4, K.ofLane (dLane (Lvm6.rdD (Lvm6.Q.hdrOf6 (decode6 P ws)) 24) m) = kv M (hdrLaneC (3 + m))) := by
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have h1len : (P.getD 1 default).len = 856 := by rw [h1]
  have htake := extract_hdr_gen h0 h1 h2 hL
  have hlenH : (Lvm6.Q.hdrOf6 (decode6 P ws)).length = 824 := by
    have hsz1 : (qOf (decode6 P ws) 1).size = 856 := by
      have := (hL.2 1 (by rw [hL.1]; omega)).1
      rw [this, h1len]
    rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, hsz1]
  have cp : ∀ a b, (a, b) ∈ hdrPairs6 sigI.hd sbC → M.k a = M.k b := fun a b h ↦ hcp (a, b) h
  have m0 : (sigI.hd, sbC + Lvm6.Q.hdrW 1) ∈ hdrPairs6 sigI.hd sbC :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_singleton_self _))))
  have m13 : (sigI.hd + 13, sbC + Lvm6.Q.hdrW 2) ∈ hdrPairs6 sigI.hd sbC :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have mc : ∀ l < 4, (sigI.hd + 5 + l, sbC + Lvm6.Q.hdrW 7 + l) ∈ hdrPairs6 sigI.hd sbC := fun l hl ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)))
  have mv : ∀ l < 4, (sigI.hd + 1 + l, sbC + Lvm6.Q.hdrW 11 + l) ∈ hdrPairs6 sigI.hd sbC := fun l hl ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩))))
  have mh : ∀ l < 4, (sigI.hd + 14 + l, sbC + Lvm6.Q.hdrW 3 + l) ∈ hdrPairs6 sigI.hd sbC := fun l hl ↦
    List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
  have hmgBytes : (Lvm6.Q.hdrOf6 (decode6 P ws)).take 8 = magicLeaf := by
    have e1 : (Lvm6.Q.hdrOf6 (decode6 P ws)).take 8 =
        (List.range 8).map fun t ↦ (Lvm6.Q.hdrOf6 (decode6 P ws)).getD t 0 := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < (Lvm6.Q.hdrOf6 (decode6 P ws)).length by simp at hi1; omega),
        Option.getD_some]
    have e2 : lw ws (Lvm6.Q.hdrW 0) = 0x040000366D766C53 := by
      rw [← laneK_val, ← hs _ (by simp [Lvm6.Q.hdrW, seedW]), hmg]; decide
    rw [e1]
    have e3 : ((List.range 8).map fun t ↦ (Lvm6.Q.hdrOf6 (decode6 P ws)).getD t 0) =
        (List.range 8).map fun t ↦ ((0x040000366D766C53 : ℕ) / 256 ^ t % 256).toUInt8 := by
      apply List.map_congr_left
      intro t ht
      have ht8 := List.mem_range.mp ht
      rw [hdr_getD h0len h2 (by omega), show 88 + t = 8 * Lvm6.Q.hdrW 0 + t by simp [Lvm6.Q.hdrW, seedW],
        byte_of_lane ws _ _ ht8, e2]
    rw [e3]; decide
  have hb : le8 (Lvm6.Q.hdrOf6 (decode6 P ws)) 8 = 0 := by
    rw [show (8 : ℕ) = 8 * 1 from rfl, le8_hdr h0len h2 (by omega)]
    rw [← laneK_val, ← hs (Lvm6.Q.hdrW 1) (by simp [Lvm6.Q.hdrW, seedW]), hb0]; decide
  have hn : le8 (Lvm6.Q.hdrOf6 (decode6 P ws)) 16 = 2 ^ 17 := by
    rw [show (16 : ℕ) = 8 * 2 from rfl, le8_hdr h0len h2 (by omega)]
    rw [← laneK_val, ← hs (Lvm6.Q.hdrW 2) (by simp [Lvm6.Q.hdrW, seedW]), ← cp _ _ m13, hnk]; decide
  have hd0 : (M.k sigI.hd).val.toNat = 0 := by
    rw [cp _ _ m0, hb0]; decide
  have hcp0 : dig32 (Lvm6.Q.hdrOf6 (decode6 P ws)) 56 = Lvm.zeroDigest := by
    rw [show (56 : ℕ) = 8 * 7 from rfl, dig32_hdr (v := M.k) (a := sigI.hd + 5) h0len h2 (by omega)
      (fun l hl ↦ by rw [cp _ _ (mc l hl), Nat.add_assoc, hs _ (by simp [Lvm6.Q.hdrW, seedW]; omega)])]
    exact hch.2.2.2.2.1 hd0
  have hvkD : dig32 (Lvm6.Q.hdrOf6 (decode6 P ws)) 88 = vk := by
    rw [show (88 : ℕ) = 8 * 11 from rfl, dig32_hdr (v := M.k) (a := sigI.hd + 1) h0len h2 (by omega)
      (fun l hl ↦ by rw [cp _ _ (mv l hl), Nat.add_assoc, hs _ (by simp [Lvm6.Q.hdrW, seedW]; omega)])]
    exact hch.2.1.trans hvk
  have hhD : dig32 (Lvm6.Q.hdrOf6 (decode6 P ws)) 24 = digAt M.k (sigI.hd + 14) := by
    rw [show (24 : ℕ) = 8 * 3 from rfl]
    exact dig32_hdr (v := M.k) (a := sigI.hd + 14) h0len h2 (by omega)
      (fun l hl ↦ by rw [cp _ _ (mh l hl), Nat.add_assoc, hs _ (by simp [Lvm6.Q.hdrW, seedW]; omega)])
  have hcEq : c = leafStmt (dig32 (Lvm6.Q.hdrOf6 (decode6 P ws)) 24) (2 ^ 17) := by
    rw [← hcL, hhD]
    have hstmt := hch.2.2.2.2.2
    have hnVal : (M.k (sigI.hd + 13)).val.toNat = 2 ^ 17 := by rw [hnk]; decide
    rw [hd0, ite_eq_left rfl, hnVal] at hstmt
    exact hstmt
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨rest, hbl⟩ := bl_reassemble_gen h0 h1 h2 (decode6 P ws)
    have h0' : (reassemble6 P (decode6 P ws)).data.getD 0 0 = (Lvm6.Q.hdrOf6 (decode6 P ws)).getD 0 0 := by
      rw [Lvm6.Node.data_getD, hbl, List.getD_append _ _ _ _ (by omega)]
    have hget0 : (Lvm6.Q.hdrOf6 (decode6 P ws)).getD 0 0 = magicLeaf.getD 0 0 := by
      rw [← hmgBytes, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
        ite_eq_left (by decide : 0 < 8)]
    unfold Lvm.T.isS
    rw [h0', hget0]; rfl
  · generalize (reassemble6 P (decode6 P ws)).extract 0 824 = x at htake ⊢
    have e1 : ((List.range 8).all fun i ↦ x.get! i == magicLeaf.getD i 0) = true := by
      refine List.all_eq_true.mpr fun i hi ↦ ?_
      have hi8 := List.mem_range.mp hi
      rw [Lvm.Replay.get!_bl, htake, beq_iff_eq, ← hmgBytes, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi8]
    have e2 : decide (Lvm.digestAt x 88 = vk) = true := by
      rw [Lvm6.Node.digestAt_dig32, htake]; exact decide_eq_true hvkD
    have e3 : (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) = true := by
      rw [Lvm6.Node.u64At_le8, htake, hb]; simp
    have e4 : (Lvm.u64At x 16 == 2 ^ 17) = true := by
      rw [Lvm6.Node.u64At_le8, htake, hn]; exact beq_self_eq_true _
    have e5 : (Lvm.u64At x 8 != 0 || decide (Lvm.digestAt x 56 = Lvm.zeroDigest)) = true := by
      rw [Lvm6.Node.u64At_le8, Lvm6.Node.digestAt_dig32, htake, hb, hcp0]; simp
    have e6 : decide (c = V.stmtWith leafStmtF nodeStmtF x) = true := by
      rw [V.stmtWith, Lvm6.Node.u64At_le8, Lvm6.Node.u64At_le8, Lvm6.Node.digestAt_dig32,
        Lvm6.Node.digestAt_dig32, htake, hb, ite_eq_left rfl, hn, RecursionFast.leafStmtF_eq]
      exact decide_eq_true hcEq
    simp only [V.hdrOkWithM, e1, e2, e3, e4, e5, e6, Bool.and_self]
  · intro m hm
    rw [Lvm6.Node.Dep.hdrLaneC_eq]
    show K.ofLane (dLane (Lvm6.rdD (Lvm6.Q.hdrOf6 (decode6 P ws)) 24) m) =
      FK.toBF64 (M.k (sbC + Lvm6.Node.Dep.hdrW (3 + m)))
    have hcell : M.k (sbC + Lvm6.Node.Dep.hdrW (3 + m)) =
        w64 (le8 (Lvm6.Q.hdrOf6 (decode6 P ws)) (8 * (3 + m))).toUInt64 := by
      have h1 : Lvm6.Node.Dep.hdrW (3 + m) = Lvm6.Q.hdrW (3 + m) := rfl
      rw [h1, hs _ (by simp [Lvm6.Q.hdrW, seedW]; omega), Lvm6.Node.Hdr.laneK_w64,
        le8_hdr h0len h2 (by omega)]
    rw [hcell]
    show K.ofLane (dLane (Lvm6.rdD (Lvm6.Q.hdrOf6 (decode6 P ws)) 24) m) =
      K.ofLane (K.lane (FK.toBF64 (w64 (le8 (Lvm6.Q.hdrOf6 (decode6 P ws)) (8 * (3 + m))).toUInt64)))
    rw [Lvm6.Node.Hdr.lane_toBF64]
    congr 1
    refine Lvm6.word_ext fun k hk ↦ ?_
    rw [Lvm6.byteOf_dLane _ _ hk, Lvm6.Node.Hdr.byteOf_le8 _ _ hk]
    have h32 : 8 * m + k < 32 := by omega
    simp only [Lvm6.rdD, Lvm.FS.dg, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h32,
      dite_true, Option.getD_some, Lvm6.Node.Hdr.getD_drop']
    congr 1
    omega

/-- From `qsigLeaf_sound` + `LinkOk6 PL`, the reassembled proof starts with a valid `magicLeaf` header (`isS` and `hdrOkWithM`). -/
theorem hdrOkLeaf_of_cells {ws : List Word} {M : Mem} {vk c : Digest}
    (hL : LinkOk6 PL c (decode6 PL ws))
    (hs : ∀ j < 27, M.k (sbC + j) = laneK ws j)
    (hcp : ∀ pr ∈ hdrPairs6 sigI.hd sbC, M.k pr.1 = M.k pr.2)
    (hmg : M.k (sbC + Lvm6.Q.hdrW 0) = magicLeafK) (hb0 : M.k (sbC + Lvm6.Q.hdrW 1) = 0)
    (hnk : M.k (sigI.hd + 13) = nStarK) (hch : ChildOkS sigI M.k)
    (hvk : digAt M.k sigI.vk = vk) (hcL : digAt M.k sigI.cL = c) :
    Lvm.T.isS (reassemble6 PL (decode6 PL ws)) = true ∧
      V.hdrOkWithM magicLeaf leafStmtF nodeStmtF (2 ^ 17) vk c
        ((reassemble6 PL (decode6 PL ws)).extract 0 (hdrLen P17L)) = true ∧
      (∀ m < 4, K.ofLane (dLane (Lvm6.rdD (Lvm6.Q.hdrOf6 (decode6 PL ws)) 24) m) = kv M (hdrLaneC (3 + m))) :=
  hdrOkLeaf_of_cells_gen PL_get0 PL_get1 PL_len2 hL hs hcp hmg hb0 hnk hch hvk hcL

end Lvm6.Leaf.Asm
