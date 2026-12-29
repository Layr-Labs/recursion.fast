import Lvm6NodeCells
import Lvm6NodeGuardB
import Lvm6SpPhase
import Lvm6Chk
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Lvm Lvm.Loop Lvm.Typed LeanVM.Protocol LeanVM.Parameters
open Lvm6.Ty (TInst6)
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.SP (xOf yOf)
open Lvm6.KSP (KSFam KSParams)
def ksCellB (Ti:TInst6) (n t:ℕ):Bool :=
  (Ti.lay.cst? n).isNone && decide (Ti.src? (Ti.lay.wordK n)=some .ks) && decide (Ti.ksW (Ti.lay.wordK n)=t)
def ksAliasPB (P:KSParams) (Ti:TInst6):Bool :=
  P.fams.all fun f ↦ (List.range f.rows).all fun r ↦ (List.range f.w).all fun l ↦
    ksCellB Ti (f.c0 + f.w * r + l) (f.tgt r l)
section
variable {Ti:TInst6} (L:Lvm.M3.Lay) (pw:ℕ→FK) (p:Column L.nuMain × Column L.nuRec)
theorem ksCellB_sound {n t:ℕ} (h:ksCellB Ti n t=true) :
    (memTi Ti L pw p).k n=FK.ofBF64 (comCell L p.1 p.2 false t):=by
  simp only [ksCellB,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at h
  obtain ⟨⟨hc,hs⟩,hw⟩:=h
  show (Ti.lay.cst? n).getD (Ti.zX L pw p.1 p.2 (Ti.lay.wordK n))=_
  rw [hc,Option.getD_none,Ti.zX_eq_zOf L pw p.1 p.2 (by rw [hs]; simp)]
  unfold TInst6.zOf
  rw [hs,hw]
theorem ksAliasPB_sound {P:KSParams} (h:ksAliasPB P Ti=true) :
    ∀ f∈P.fams,∀ r < f.rows,∀ l < f.w,
      (memTi Ti L pw p).k (f.c0 + f.w * r + l)=FK.ofBF64 (comCell L p.1 p.2 false (f.tgt r l)):=by
  intro f hf r hr l hl
  simp only [ksAliasPB,List.all_eq_true,List.mem_range] at h
  exact ksCellB_sound L pw p (h f hf r hr l hl)
end
def ksAliasB (Ti:TInst6):Bool:=ksAliasPB ksP Ti
structure StackOk (T:Lvm6.KSP.KSTgt):Prop where
  x : ∀ (q:Stack) (i l:ℕ),xOf q i l=q (T.xBase + l * T.xLane + i)
  y : ∀ (q:Stack) (l x:ℕ),yOf q l x=q (T.yBase + l * T.yLane + x)
theorem ksT_stack:StackOk ksT :=
  ⟨fun q i l ↦ congrArg q (by simp only [ksT]; ring),fun q l x ↦ congrArg q (by simp only [ksT]; ring)⟩
section
variable {Ti:TInst6} (L:Lvm.M3.Lay) (pw:ℕ→FK) (p:Column L.nuMain × Column L.nuRec)
theorem ksAliasB_sound (h:ksAliasB Ti=true) (q:Stack)
    (hq : ∀ f∈ksP.fams,∀ r < f.rows,∀ l < f.w,q (f.tgt r l)=comCell L p.1 p.2 false (f.tgt r l)) :
    KSAlias (memTi Ti L pw p).k (xOf q) (yOf q):=by
  have hs:=ksAliasPB_sound L pw p h
  have hS:=ksT_stack
  have mx:ksXs∈ksP.fams:=by simp [ksP,Lvm6.KSP.KSTgt.params,ksXs]
  have my:ksYs∈ksP.fams:=by simp [ksP,Lvm6.KSP.KSTgt.params,ksYs]
  have myl:ksYsl∈ksP.fams:=by simp [ksP,Lvm6.KSP.KSTgt.params,ksYsl]
  have mm:ksMd∈ksP.fams:=by simp [ksP,Lvm6.KSP.KSTgt.params,ksMd]
  refine ⟨fun r hr l hl ↦ ?_,fun r hr l hl ↦ ?_,fun r hr l hl ↦ ?_,fun l hl ↦ ?_⟩
  · have e:=hs ksXs mx r hr l hl
    rw [← hq ksXs mx r hr l hl,ksXs,Lvm6.KSP.KSTgt.xFam_tgt,← hS.x q] at e
    exact e
  · have e:=hs ksYs my r hr l hl
    rw [← hq ksYs my r hr l hl,ksYs,Lvm6.KSP.KSTgt.yFam_tgt,← hS.y q] at e
    exact e
  · have e:=hs ksYsl myl r hr l hl
    rw [← hq ksYsl myl r hr l hl,ksYsl,Lvm6.KSP.KSTgt.ylFam_tgt,← hS.y q] at e
    exact e
  · have e:=hs ksMd mm 0 (by decide) l hl
    rw [← hq ksMd mm 0 (by decide) l hl,ksMd,Lvm6.KSP.KSTgt.mdFam_tgt,← hS.y q] at e
    exact e
end
def KSAliasOk (Ti:TInst6):Prop :=
  ∀ (L:Lvm.M3.Lay) (pw:ℕ→FK) (p:Column L.nuMain × Column L.nuRec) (q:Stack),
    (∀ f∈ksP.fams,∀ r < f.rows,∀ l < f.w,q (f.tgt r l)=comCell L p.1 p.2 false (f.tgt r l)) →
    KSAlias (memTi Ti L pw p).k (xOf q) (yOf q)
def ksAliasChk (Ti:TInst6):Chk (KSAliasOk Ti) :=
  Chk.ofBool (ksAliasB Ti) fun h L pw p q hq ↦ ksAliasB_sound L pw p h q hq
end Lvm6.Node.Dep
