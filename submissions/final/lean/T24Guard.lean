/-
R10: the deployed guard `staticOk6` (PR #46 `Lvm6VGuard.lean`) for the T24 node program.

The guard's 11 conjuncts were traced to the definitions they reach (R10 `tools/defcone.py`, guard targets). Eight
reach no T24-affected definition and are used unchanged: `okBX`, `regsOkBH`, `phiChkG`, `mbLinB6`, `tyLayOkRB`,
`oneB`, `grdBX`, `asmB6H`. Four change (`ksAliasBH` found by a literal scan after the name-resolved cone missed `ksP`):

  * the instance (`tiOfLM`): the T24 program and tables `progMbT24`, the region words at the 18-lane placement
    (`regW6 (mbPar24 lay)`, `ksW` by `ksP24` as in `tiOf24`);
  * `mapsFitRB`: `regTgt` → `regTgt24`;
  * `ksAliasBH`: the alias targets `ksP` → `ksP24` (`ksT24`: `Y` slot 15, `X` slot 17, digest row 4,158);
  * `nodeLayB3C` (the node's deployed facts): `powAns` → `powAns24` (the T24 plan's 1,160 PoW answers), `cstOf6` →
    `cstOf6T24` (the T24 plan's `QLT` table), the `BITS` rows at the T24 `Q_sig` pointer (`soOf24`, computed from the
    candidate layout; no cache, i.e. the parent's `nodeLayB3F` semantics) with the T24 position classes
    (`bitsRowsS24`), `ccRegsRB` on `regsOf24`;
  * the instance's mini-bus tables are `progMbT24`'s (`mbTLF24`: the T24 plan's seeds; `mbLinB6` checks them).

No conjunct is dropped or weakened. Model-assisted (claude-opus-5-5) development code, not a certificate.
-/
import T24Node
import Lvm6VGuard6
import Lvm6NodeLay

set_option autoImplicit false

namespace Lvm6.Node.T24

open Lvm Lvm.Typed Lvm6.Node.Dep

/-- The T24 instance of a layout and its program and tables (the parent's `tiOfLM`). -/
def tiOfLM24 (lay : Lay) (pm : Lvm.Loop.Program × List Lvm.M3.Tab) : Lvm6.Ty.TInst6 :=
  ⟨pm.1, lay, pm.2, Lvm6.Node.Mb.regW6 (mbPar24 lay) lay .com,
    fun y ↦ ksP24.cellTgt (Lvm6.Gsp.cellOfWordT (Lvm6.Gsp.cowTbl lay) y),
    Lvm6.Node.Mb.regW6 (mbPar24 lay) lay .sflat, Lvm6.Node.Mb.regW6 (mbPar24 lay) lay .sigma, fun _ ↦ 0⟩

def mapsFitRB24 (Ti : Lvm6.Ty.TInst6) (L : Lvm.M3.Lay) : Bool :=
  yDisjB Ti.lay.yregs && Ti.lay.yregs.all fun r ↦
    match r.src with
    | .com => decide (regTgt24 Ti.lay r + 2 ^ r.log ≤ 2 ^ L.nuMain)
    | .sflat => decide (regTgt24 Ti.lay r + 2 ^ r.log ≤ 2 ^ L.nuRec)
    | .sigma => decide (regTgt24 Ti.lay r + 2 ^ r.log ≤ 2 ^ L.nuRec)
    | .ks => (List.range (2 ^ r.log)).all fun j ↦ decide (Ti.ksW (r.base + j) < 2 ^ L.nuMain)
    | _ => true

def powAuxInB24 (lay : Lay) : Bool :=
  decide (powAns24.length ≤ lay.aux.length) && (powAns24.zip lay.aux).all fun p ↦ isPowBlkB p.1.2 p.1.1 p.2

def qltCstBF24 (lay : Lay) : Bool := decide (lay.cst = cstOf6T24)

def bitsAuxInB24 (lay : Lay) : Bool := pairsBF (lay.aux.drop powAns24.length) (bitsRowsS24 (soOf24 lay))

def ccRegsRB24 (Ti : Lvm6.Ty.TInst6) : Bool :=
  yDisjB Ti.lay.yregs &&
    (regsOf24 Ti.lay .com).all (fun p ↦ decide (p.1.base % 2 ^ p.1.log = 0) && decide (p.2 % 2 ^ p.1.log = 0)) &&
    regAffB Ti .ks Ti.ksW (regsOf24 Ti.lay .ks)

/-- `ksAliasBH` with the T24 alias targets `ksP24` (the parent's `ksP`). -/
def ksAliasBH24 (Ti : Lvm6.Ty.TInst6) : Bool :=
  Lvm6.Gsp.ksAliasPP ksP24 Ti (Lvm6.Node.Asm.cstOfA (Ti.lay.cst.map fun r ↦ (r.1, r.2.toArray)))
    (Lvm6.Node.Asm.wordKO (Lvm.Typed.K.fl_ownL Ti.lay .K) Ti.lay)

/-- `nodeLayB3F` for the T24 program (no pointer cache: the pointer is computed from the layout). -/
def nodeLayB3T24 (Ti : Lvm6.Ty.TInst6) : Bool :=
  powAuxInB24 Ti.lay && qltCstBF24 Ti.lay && pubCellsB Ti && noPubB Ti && bitsAuxInB24 Ti.lay && ccRegsRB24 Ti

/-- A layout from layout data with the T24 constants and auxiliary blocks (the parent's `layOfP p [] cstOf6` with
`auxOf6F`). -/
def layOfP24 (p : Lvm6.LayData.LayP) : Lay :=
  let r := Lvm6.LayData.layOfP p [] cstOf6T24
  { r with aux := auxOf6FT24 (soOf24 r) (Lvm6.LayData.auxBaseArr p.auxBase.toArray) }

end Lvm6.Node.T24
