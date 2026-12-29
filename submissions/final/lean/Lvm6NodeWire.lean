import Lvm6NodeQ
import Lvm6TySpecP
import LvmVFastQ
set_option autoImplicit false
namespace Lvm6.Node
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm.Har Lvm.E2V Lvm.Q2 LeanVM.Protocol
open Lvm6.Ty (TInst6 TGoodE WiringRelE NoE3 wiringRelE0_iff)
open Lvm6.QK
open Lvm6.QD
noncomputable def memTi (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK) (p:Column L.nuMain × Column L.nuRec):Mem :=
  memOf Ti.lay (Ti.zX L pw p.1 p.2)
theorem segs_of_tgoodE {α:Type} (m:BM α) (nK nE:ℕ) (Ti:TInst6) (L:Lvm.M3.Lay)
    (pw:ℕ→FK) (p:Column L.nuMain × Column L.nuRec)
    (hQ:Ti.Q=Lvm.VF.toProgramF nK nE m) (hwf:Ti.Q.wf=true) (htw:Ti.Q.twinsOk=true)
    (hE3:NoE3 Ti.Q Ti.lay) (hok:Ti.Ok) (hrd:ReaddOk Ti.Q (memTi Ti L pw p))
    (hg:TGoodE Ti L pw p) :
    SegsHold (ctxOf Ti.Q) (memTi Ti L pw p) ⟨nK,nE⟩ (m ⟨nK,nE⟩).2 ∧
      SegsAssert (memTi Ti L pw p) ⟨nK,nE⟩ (m ⟨nK,nE⟩).2:=by
  have hone:=Ti.zX_one L pw p.1 p.2 hok
  have hT:=(wiringRelE0_iff hok.1 hE3).mp (Ti.wiringRelE0_zX L pw p hg)
  obtain ⟨hH,hA⟩:=holds_of_wiringT Ti.Q Ti.lay _ hwf htw hok.1 hone hT hrd
  have hQ':Ti.Q=toProgram nK nE m:=by rw [hQ,Lvm.VF.toProgramF_eq]
  rw [hQ'] at hH hA ⊢
  exact ⟨(toProgram_holds nK nE m _).mp hH,(toProgram_asserts nK nE m _).mp hA⟩
theorem hsA_of_tgoodE {α:Type} (m:BM α) (nK nE:ℕ) (Ti:TInst6) (L:Lvm.M3.Lay)
    (pw:ℕ→FK) (p:Column L.nuMain × Column L.nuRec)
    (hQ:Ti.Q=Lvm.VF.toProgramF nK nE m) (hwf:Ti.Q.wf=true) (htw:Ti.Q.twinsOk=true)
    (hE3:NoE3 Ti.Q Ti.lay) (hok:Ti.Ok) (hrd:ReaddOk Ti.Q (memTi Ti L pw p))
    (hg:TGoodE Ti L pw p) {P:α→Prop} (h:HsA (ctxOf Ti.Q) (memTi Ti L pw p) m P) :
    P (m ⟨nK,nE⟩).1:=by
  obtain ⟨hH,hA⟩:=segs_of_tgoodE m nK nE Ti L pw p hQ hwf htw hE3 hok hrd hg
  exact h _ hH hA
theorem hsA_bind_fst {c:Ctx} {M:Mem} {α β:Type} {m:BM α} {f:α→BM β} {P:α→Prop}
    (h:HsA c M m P):HsA c M (m >>= f) fun _ ↦ ∃ a,P a:=by
  refine hsA_bind h fun a ha ↦ ?_
  intro _ _ _
  exact ⟨a,ha⟩
theorem hsA_first_of_tgoodE {α β:Type} (m:BM α) (f:α→BM β) (nK nE:ℕ) (Ti:TInst6) (L:Lvm.M3.Lay)
    (pw:ℕ→FK) (p:Column L.nuMain × Column L.nuRec)
    (hQ:Ti.Q=Lvm.VF.toProgramF nK nE (m >>= f)) (hwf:Ti.Q.wf=true) (htw:Ti.Q.twinsOk=true)
    (hE3:NoE3 Ti.Q Ti.lay) (hok:Ti.Ok) (hrd:ReaddOk Ti.Q (memTi Ti L pw p))
    (hg:TGoodE Ti L pw p) {P:α→Prop} (h:HsA (ctxOf Ti.Q) (memTi Ti L pw p) m P) : ∃ a,P a :=
  hsA_of_tgoodE (m >>= f) nK nE Ti L pw p hQ hwf htw hE3 hok hrd hg (P:=fun _ ↦ ∃ a,P a) (hsA_bind_fst h)
end Lvm6.Node
