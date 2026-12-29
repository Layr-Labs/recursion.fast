import Lvm6KProgS6
import Lvm6KMultiHead
import Lvm6FormatP17
import LvmE2VProgKS
set_option autoImplicit false
namespace Lvm6.SP
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Finset
def contRows6:List ℕ :=
  ((List.range (3021 - 1)).map (· + 1) ++ (List.range 31).map (3471 + 1 + ·)) ++
    (List.range 31).map (3936 + 1 + ·)
abbrev LinkOut:Type:=List E2 × (List E2 × E2) × List E2
def cOut (o:K.SpOut):StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ o.2.2.1.ϱm ++ bitsF 2 2) pt,o.2.2.1.cout)
def cTied (o:K.SpOut) (l:ℕ):StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ bitsF (736 + l) 10) pt,o.2.1.getD l 0)
def cY (lk:LinkOut):StackClaim6 :=
  (fun pt ↦ ∑ l∈range 25,eqAtF (lk.1.drop 12) l * eqPt (lk.2.1.1 ++ bitsF (736 + l) 10) pt,
    lk.2.2.getD 0 0)
def cIn (lk:LinkOut):StackClaim6 :=
  (fun pt ↦ ∑ l∈range 25,eqAtF (lk.1.drop 12) l * eqPt (lk.2.1.1 ++ bitsF (512 + l) 10) pt,
    lk.2.2.getD 1 0)
def cM (lk:LinkOut):StackClaim6 :=
  (fun pt ↦ ∑ i∈range 17 ×ˢ range 3072,eqAtF (lk.1.drop 12) i.1 * eqAtF lk.2.1.1 i.2 *
      eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 16 * 45) 22) pt,
    lk.2.2.getD 2 0)
def cX (lk:LinkOut):StackClaim6 :=
  (fun pt ↦ ∑ l∈range 17,eqAtF (lk.1.drop 12) l *
      eqPt (lk.2.1.1.take 10 ++ bitsF (2848 + l) 12) pt,
    lk.2.2.getD 3 0)
def spS (o:K.SpOut) (lk:LinkOut):TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF 2 2,fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOut o :: ((List.range 25).map (cTied o) ++ [cY lk,cIn lk,cM lk,cX lk])⟩
def SpShapeOK (sh:Shape):Prop:=sh.M=22∧sh.spongePart=P17.spongePart
instance (sh:Shape):Decidable (SpShapeOK sh):=by
  unfold SpShapeOK; infer_instance
def spongeBody:VerifierProgram TreeOut :=
  KB.spCaller6Multi 12 >>= fun o ↦ ksLinkProgE2 12 10 contRows6 >>= fun lk ↦ pure (spS o lk)
def spongePhase6 (sh:Shape) (_x:Hdr):VerifierProgram TreeOut :=
  if SpShapeOK sh then spongeBody else VerifierProgram.fail
end Lvm6.SP
