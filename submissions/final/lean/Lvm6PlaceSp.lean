import Lvm6Place
import Lvm6SpProg
set_option autoImplicit false
namespace Lvm6.SP
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Finset
variable (pl:Place)
def contRowsP:List ℕ :=
  ((List.range (pl.B - 1)).map (· + 1) ++ (List.range 31).map (pl.K₁ + 1 + ·)) ++
    (List.range 31).map (pl.K₂ + 1 + ·)
def cOutP (o:K.SpOut):StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ o.2.2.1.ϱm ++ bitsF pl.spSel pl.spSelBits) pt,o.2.2.1.cout)
def cTiedP (o:K.SpOut) (l:ℕ):StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ bitsF (pl.yIdx + l) (pl.M - pl.yLog)) pt,o.2.1.getD l 0)
def cYP (lk:LinkOut):StackClaim6 :=
  (fun pt ↦ ∑ l∈range 25,eqAtF (lk.1.drop pl.yLog) l * eqPt (lk.2.1.1 ++ bitsF (pl.yIdx + l) (pl.M - pl.yLog)) pt,
    lk.2.2.getD 0 0)
def cInP (lk:LinkOut):StackClaim6 :=
  (fun pt ↦ ∑ l∈range 25,eqAtF (lk.1.drop pl.yLog) l * eqPt (lk.2.1.1 ++ bitsF (pl.spIdx + l) (pl.M - pl.yLog)) pt,
    lk.2.2.getD 1 0)
def cMP (lk:LinkOut):StackClaim6 :=
  (fun pt ↦ ∑ i∈range 17 ×ˢ range pl.split,eqAtF (lk.1.drop pl.yLog) i.1 * eqAtF lk.2.1.1 i.2 *
      eqPt (bitsF (17 * i.2 + i.1 + pl.recOff) pl.M) pt,
    lk.2.2.getD 2 0)
def cXP (lk:LinkOut):StackClaim6 :=
  (fun pt ↦ ∑ l∈range 17,eqAtF (lk.1.drop pl.yLog) l *
      eqPt (lk.2.1.1.take pl.xLog ++ bitsF (pl.xIdx + l) (pl.M - pl.xLog)) pt,
    lk.2.2.getD 3 0)
def spSP (o:K.SpOut) (lk:LinkOut):TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF pl.spSel pl.spSelBits,fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOutP pl o :: ((List.range 25).map (cTiedP pl o) ++ [cYP pl lk,cInP pl lk,cMP pl lk,cXP pl lk])⟩
def spongeBodyP:VerifierProgram TreeOut :=
  KB.spCaller6Multi pl.yLog >>= fun o ↦ ksLinkProgE2 pl.yLog pl.xLog (contRowsP pl) >>= fun lk ↦ pure (spSP pl o lk)
theorem contRows6_eq:contRows6=contRowsP place17:=rfl
theorem cOut_eq:cOut=cOutP place17:=rfl
theorem cTied_eq:cTied=cTiedP place17:=rfl
theorem cY_eq:cY=cYP place17:=rfl
theorem cIn_eq:cIn=cInP place17:=rfl
theorem cM_eq:cM=cMP place17:=rfl
theorem cX_eq:cX=cXP place17:=rfl
theorem spS_eq:spS=spSP place17:=rfl
theorem spongeBody_eq:spongeBody=spongeBodyP place17:=rfl
theorem place17_sp:place17.spSel=2∧place17.spSelBits=2∧place17.yIdx=736 ∧
    place17.spIdx=512∧place17.M - place17.yLog=10∧place17.recOff=2 ^ 16 * 45∧place17.M=22 ∧
    place17.xLog=10∧place17.xIdx=2848∧place17.M - place17.xLog=12∧place17.yLog=12 ∧
    contRowsP place17=((List.range (3021 - 1)).map (· + 1) ++ (List.range 31).map (3471 + 1 + ·)) ++
      (List.range 31).map (3936 + 1 + ·):=by
  refine ⟨by decide,rfl,by decide,by decide,rfl,by decide,rfl,rfl,by decide,rfl,rfl,rfl⟩
theorem spShapeOK_P17:SpShapeOK P17:=by decide +kernel
end Lvm6.SP
