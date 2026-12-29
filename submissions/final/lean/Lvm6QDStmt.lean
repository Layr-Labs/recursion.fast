import Lvm6QKRun
import Lvm6QFormat
import Lvm6TyProg
import Lvm6QStmt
import Lvm6Stmt
import Lvm6FormatP17
set_option autoImplicit false
namespace Lvm6.QD
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed
open Lvm6 (Item rep rnd)
open Lvm6.QK (LEv layItems EvMatch PowLay ev2 kv lk)
open Lvm6.Ty (TInst6 zeroProgE wireProgE accProgE lineE hEvalE AccOkE PhiQE TGoodE
  phiVarsE relayRounds gTau gZero gGamma gWire gKappa gT entsE)
def recSlot:ℕ:=45
def tB:ℕ:=0
def sB:ℕ:=31 * 2 ^ 11
def sLB:ℕ:=sB + 597
def sigLog:ℕ:=11
def streamIdx (w:ℕ):ℕ:=w + 2 ^ 16 * recSlot
def recWin:LeanVM.Protocol.Verifier.Placement:=⟨16,2 ^ 16 * recSlot⟩
def mainWin:LeanVM.Protocol.Verifier.Placement:=⟨22,0⟩
def layD:Lvm.M3.Lay:=⟨22,16⟩
def mainOf (q:Stack):LeanVM.Protocol.Column 22:=⟨Vector.ofFn fun x ↦ q x.val⟩
def recOf (q:Stack):LeanVM.Protocol.Column 16:=⟨Vector.ofFn fun x ↦ q (streamIdx x.val)⟩
def streamMap6 (sb:ℕ):Lvm6.Q.StreamMap6:=⟨sb,sB⟩
theorem traceFits_P17:(Lvm6.Q.hashedLen6 (Lvm6.Q.planOf P17) + 7) / 8≤sB:=by decide +kernel
def StreamRegs6 (Ti:TInst6):Prop :=
  ∃ bs bg,Ti.lay.yregs.filter (fun r ↦ r.src == .sflat)=[⟨bs,relayRounds,.sflat⟩] ∧
    Ti.lay.yregs.filter (fun r ↦ r.src == .sigma)=[⟨bg,sigLog,.sigma⟩] ∧
    (∀ p < 2 ^ relayRounds,Ti.sflatW (bs + p)=p)∧(∀ j < 2 ^ sigLog,Ti.sigmaW (bg + j)=sB + j)
def pubBase (Ti:TInst6):ℕ:=((Ti.lay.yregs.find? fun r ↦ r.src == .pub).map (·.base)).getD 0
def TyLayOk (Ti:TInst6):Prop :=
  StreamRegs6 Ti∧Ti.lay.yregs.filter (fun r ↦ r.src == .pub)=[⟨pubBase Ti,10,.pub⟩] ∧
    ∀ r∈Ti.lay.yregs,r.src ≠ .qlt
def pwOf (Ti:TInst6) (H:List UInt8) (y:ℕ):Lvm.FK :=
  Lvm.QSig.w64 (Lvm6.Q.le8 H (8 * (y - pubBase Ti))).toUInt64
def zeroItems:List Item:=rep xVars [.G gTau] ++ rep xVars (rnd 2 gZero) ++ [.E 3]
def wireItems:List Item:=[.G gGamma] ++ rep yVars (rnd 2 gWire) ++ [.E 4,.E 4]
def accItems:List Item:=rep 2 [.G gKappa] ++ [.E (phiVarsE + 1),.G gT]
def tyItems:List Item:=zeroItems ++ wireItems ++ accItems
def drawsOf (its:List Item):ℕ :=
  (its.map fun | .G _ => 1 | .D k => k | _ => 0).sum
def bytesOf (its:List Item):ℕ :=
  (its.map fun | .E k => 16 * k | .K k => 8 * k | .G _ => 8 | _ => 0).sum
theorem ty_counts:drawsOf tyItems=65∧bytesOf tyItems=2712:=by decide +kernel
def HarIn {α β:Type} (gate:Cell) (g:BM α) (prog:Mem→VerifierProgram β) (lay:List LEv)
    (Rep:Mem→α→β→Prop):Prop :=
  ∀ (c:Ctx) (M:Mem),gate.val M=1→HsA c M g fun o ↦
    PowLay M lay → ∀ evs,EvMatch M lay evs → ∃ out,(prog M).after evs=some (.ret out)∧Rep M o out
structure ZeroOutC where
  rx:List C2
  abc:List C2
structure WireOutC where
  ry:List C2
  vs:List C2
  rv:List C2
def ZeroRep (M:Mem) (o:ZeroOutC) (out:List E2 × List E2):Prop :=
  out.1=o.rx.map (ev2 M)∧out.2=o.abc.map (ev2 M)
def WireRep (M:Mem) (o:WireOutC) (out:List E2 × List E2 × List E2):Prop :=
  out.1=o.ry.map (ev2 M)∧out.2.1=o.vs.map (ev2 M)∧out.2.2=o.rv.map (ev2 M)
def accOut6 (ain:List E2 × E2) (κ rxy hs:List E2) (t:E2):List E2 × E2 :=
  (lineE ain.1 (κ ++ rxy) t,hEvalE hs t)
noncomputable def accIn0 (Ti:TInst6):List E2 × E2 :=
  (List.replicate phiVarsE 0,PhiQE Ti.Q Ti.lay (List.replicate phiVarsE 0))
theorem accIn0_ok (Ti:TInst6):AccOkE Ti (accIn0 Ti):=rfl
theorem acc_child_of_tie (Ti:TInst6) {accIn accOut:List E2 × E2} (hok:AccOkE Ti accIn)
    (htie:accOut=accIn):PhiQE Ti.Q Ti.lay accOut.1=accOut.2:=htie ▸ hok
def ZeroHarStmt (G:ℕ→Cell→BM ZeroOutC):Prop :=
  ∀ (a:ℕ) (gate:Cell),Lvm6.QK.Har gate (G a gate) zeroProgE (layItems zeroItems a) ZeroRep
def WireHarStmt (G:TInst6→(ℕ→Cell)→List C2→ℕ→Cell→BM WireOutC):Prop :=
  ∀ (Ti:TInst6),Ti.Ok→TyLayOk Ti → ∀ (pubC:ℕ→Cell) (v:List C2),v.length=3 →
    ∀ (a:ℕ) (gate:Cell),
      HarIn gate (G Ti pubC v a gate) (fun M ↦ wireProgE Ti (fun y ↦ ((pubC y).val M).c₀) (v.map (ev2 M)))
        (layItems wireItems a) WireRep
def AccHarStmt (G:Program→Lay→List C2→C2→List C2→List C2→List C2→C2→ℕ→Cell →
    BM Unit):Prop :=
  ∀ (Q:Program) (lay:Lay) (ain:List C2) (yIn:C2) (rxy vs own:List C2) (ownY:C2),
    ain.length=phiVarsE→ rxy.length=xVars + yVars→vs.length=4→ own.length=phiVarsE →
    ∀ (a:ℕ) (gate:Cell) (c:Ctx) (M:Mem),gate.val M=1 →
      HsA c M (G Q lay ain yIn rxy vs own ownY a gate) fun _ ↦
        accOut6 (ain.map (ev2 M),ev2 M yIn) (Lvm6.QK.gdraws M a 2) (rxy.map (ev2 M))
            (Lvm6.QK.scal M (a + 20) (phiVarsE + 1)) (ev2 M (ld2 (a + 20 + 2 * (phiVarsE + 1) + 1))) =
          (own.map (ev2 M),ev2 M ownY) ∧
        (PhiQE Q lay (own.map (ev2 M))=ev2 M ownY →
          PowLay M (layItems accItems a) → ∀ evs,EvMatch M (layItems accItems a) evs →
            (accProgE Q lay (ev2 M yIn) (ain.map (ev2 M)) (rxy.map (ev2 M)) (vs.map (ev2 M))).after evs =
              some (.ret ()))
def TyRest6 (Ti:TInst6) (H:List UInt8) (accIn:List E2 × E2) (q:Stack):Prop :=
  TGoodE Ti layD (pwOf Ti H) (mainOf q,recOf q)∧AccOkE Ti accIn
end Lvm6.QD
