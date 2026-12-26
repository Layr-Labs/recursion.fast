-- New for every H(0) (Δ5 C4). The start-up guard over an H(0) node layout (`Lvm6VGuard`'s `staticOk6` with the
-- H(0) node conjuncts `nodeLayB3CH` and `ksAliasHBF`), generic in the layout's pointer cache, and its facts.
-- Additive: no existing definition changes. The deployed H(0) guard instantiates the cache with the H(0) layout.
import Lvm6VGuard
import Lvm6NodeLayFH
import Lvm6NodeKSH

/-!
# The start-up guard over an H(0) node (DESIGN-D5 §1.5)

The leader's `staticOk6` hardwires the leader's node conjuncts (`nodeLayB3C layR6 pS0`, `ksAliasBH`). Its other
conjuncts (`okBX`, `regsOkBH`, `phiChkG`, `tyLayOkRB`, `oneB`, `mapsFitRB`, `grdBX`, `asmB6H`) read only the
instance, the layout and the class table, so they are reused unchanged.
* **`Deployed6H Ti bs bg`**: `Deployed6` with the H(0) PoW answers (`powAnsH`), the H(0) QLT table, the H(0) `BITS`
  classes (`bitsSpecs6H`), CC's regions over the H(0) targets (`regsOfH`) and the H(0) `KS` alias fact
  (`KSAliasOkH`, `md` at `Bh − 1`).
* **`StaticOk6H B`**: `StaticOk6` with `node : Deployed6H`.
* **`staticOk6HC cl cp B`**: the guard with the pointer cache `(cl, cp)`; **`staticOk6HC_ok`**: given
  `cp = pSH cl ⟨nK, 0⟩`, the Bool gives `StaticOk6H B`.
-/

set_option autoImplicit false

namespace Lvm6.V

open Lvm Lvm.Typed Lvm.Loop.Build Lvm6.Node.Dep

/-- **The H(0) node's deployed run-time facts** (`Deployed6` over an H(0) child). -/
structure Deployed6H (Ti : Ty.TInst6) (bs bg : ℕ) : Prop where
  pow : ∀ a ∈ powAnsH, ∃ bw, Lvm.Q2.powBlk a.2 bw a.1 ∈ Ti.lay.aux
  cst : Ti.lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 (Lvm6.Q.planOfH Lvm6.P17H) lay6)]
  pub : ∀ l < 2 ^ 10, Ti.lay.cst? (pbC + l) = none ∧
    Ti.lay.wordK (pbC + l) = QD.pubBase Ti + l ∧ Ti.src? (QD.pubBase Ti + l) = some .pub
  noPub : (∀ j < 2 ^ 16, Ti.src? (Ti.lay.wordK (sbC + j)) ≠ some .pub) ∧
    (∀ i < 597, Ti.src? (Ti.lay.wordK (sgC + i)) ≠ some .pub) ∧
    (∀ i < 597, Ti.src? (Ti.lay.wordK (dstC + i)) ≠ some .pub)
  bits : ∀ S ∈ bitsSpecs6H Ti.lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ Ti.lay.aux ∧ outBlk6 S w x ∈ Ti.lay.aux
  regCom : QC.RegAff Ti .com Ti.comW (regsOfH Ti.lay .com)
  regKs : QC.RegAff Ti .ks Ti.ksW (regsOfH Ti.lay .ks)
  grd : GrdFacts Ti (cellPar6 bs bg)
  ks : KSAliasOkH Ti

/-- **The H(0) static guard's facts** (`StaticOk6` with the H(0) node facts). -/
structure StaticOk6H (B : TyBase6) : Prop where
  lay : B.Ti.lay.okB B.Ti.Q = true
  regs : regsOkB B.Ti = true
  /-- The class table against `Q`'s rows. -/
  phi : phiChk B.Ti.Q B.Ti.lay B.P = true
  tyLay : QD.TyLayOk B.Ti
  one : B.Ti.src? B.Ti.lay.one = some .one
  maps : B.Ti.MapsFit Ty.L6
  node : Deployed6H B.Ti B.bs B.bg
  /-- The stream and signature regions (from `tyLayOkRB`). -/
  streamRegs : StreamRegsAt6 B.Ti B.bs B.bg
  /-- NODE5b's assembly facts (`asmChk6`). -/
  asm : Lvm6.Node.Asm.AsmOk6 B.Ti

/-- **The start-up guard over an H(0) node**, with the pointer cache `(cl, cp)` (`staticOk6` with `nodeLayB3CH` and
`ksAliasHBF`; the same conjuncts in the same order). -/
def staticOk6HC (cl : Lay) (cp : Ptr) (B : TyBase6) : Bool :=
  Lvm6.Gsp.okBX B.Ti.lay B.Ti.Q && Lvm6.Gsp.regsOkBH B.Ti && phiChkG B.Ti.Q B.Ti.lay B.P &&
    tyLayOkRB B.Ti B.bs B.bg && oneB B.Ti && mapsFitRB B.Ti Ty.L6 && nodeLayB3CH cl cp B.Ti &&
    Lvm6.Gsp.grdBX B.Ti (cellPar6 B.bs B.bg) && ksAliasHBF B.Ti && Lvm6.Gsp.asmB6H B.Ti

/-- **The H(0) guard's Bool gives its facts**, for a cache whose pointer is `pSH` of its layout. -/
theorem staticOk6HC_ok {cl : Lay} {cp : Ptr} (hc : cp = pSH cl ⟨nK, 0⟩) {B : TyBase6}
    (h : staticOk6HC cl cp B = true) : StaticOk6H B := by
  simp only [staticOk6HC, Lvm6.Gsp.okBX_eq, phiChkG_eq, nodeLayB3CH_eq hc, nodeLayB3H, nodeLayBH,
    ksAliasHBF_eq, Lvm6.Gsp.asmB6H_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hax⟩, hreg⟩, hpt⟩, hty⟩, hone⟩, hmaps⟩,
    ⟨⟨⟨⟨⟨hpow, hqlt⟩, hpub⟩, hnp⟩, hbits⟩, hcc⟩⟩, hgrd⟩, hksa⟩, hasm⟩ := h
  have hcr := ccRegsRBH_sound B.mapsReg hcc
  exact ⟨hok, Lvm6.Gsp.regsOkB_of_regsOkBH B.mapsReg hreg, hpt, tyLayOkRB_sound B.mapsReg hty, oneB_sound hone,
    mapsFitRB_sound B.mapsReg hmaps,
    ⟨powAuxInBH_sound hpow, qltCstBH_sound hqlt, pubCellsB_sound hok hpub, noPubB_sound hok hnp,
      bitsAuxInBH_sound hbits, hcr.1, hcr.2, grdB_sound hok (Lvm6.Gsp.grdB_of_grdBX hax hgrd),
      (ksAliasChkH B.Ti).sound hksa⟩, tyLayOkRB_regs hty, (Lvm6.Node.Asm.asmChk6 B.Ti).sound hasm⟩

end Lvm6.V
