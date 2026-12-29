import Lvm6NodeSlots
import Lvm6NodeBits
import Lvm6QltF

-- Lvm6NodeRun.lean
section
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (qlink6 opensP17 qsig6)
structure FamOut where
  o:NodeOutE
  ps:Ptr
  so:SigOut × WalkC
def famQ6o (lay:Lay):BM FamOut :=
  node6E (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun o ↦
    layerLink >>= fun _ ↦ getPtr >>= fun ps ↦ qsig6 sigI sigIl sbC >>= fun so ↦
      sigLeafCopy6 dstC (sgC + 597) (pbC + 1) >>= fun _ ↦ ccGo o lay ccbC gateC >>= fun _ ↦ pure ⟨o,ps,so⟩
theorem bm_bind_assoc {α β γ:Type} (m:BM α) (f:α→BM β) (g:β→BM γ) :
    (m >>= f) >>= g=m >>= fun x ↦ f x >>= g:=by
  funext p
  simp only [bind_apply,List.append_assoc,Ptr.adv_append]
theorem bm_pure_bind {α β:Type} (a:α) (f:α→BM β):((pure a:BM α) >>= f)=f a:=by
  funext p
  simp only [bind_apply,pure_apply,Ptr.adv_nil,List.nil_append]
theorem bm_getPtr_bind {β:Type} (m:BM β):(getPtr >>= fun _ ↦ m)=m:=by
  funext p
  simp only [bind_apply,getPtr,Ptr.adv_nil,List.nil_append]
theorem bm_bind_pure_unit (m:BM Unit):(m >>= fun _ ↦ (pure ():BM Unit))=m:=by
  funext p
  simp only [bind_apply,pure_apply,List.append_nil]
theorem famQ6o_unit (lay:Lay):(famQ6o lay >>= fun _ ↦ (pure ():BM Unit))=famQ6 lay:=by
  simp only [famQ6o,famQ6,famR,bm_bind_assoc,bm_pure_bind,bm_getPtr_bind,bm_bind_pure_unit]
theorem famQ6o_segs (lay:Lay) (p:Ptr):(famQ6o lay p).2=(famQ6 lay p).2:=by
  rw [← famQ6o_unit lay,bind_apply]
  simp only [pure_apply,List.append_nil]
theorem progQ6_eq_o (lay:Lay):progQ6 lay=Lvm.VF.toProgramF nK 0 (famQ6o lay):=by
  unfold progQ6 Lvm.VF.toProgramF
  rw [famQ6o_segs]
theorem fst_bind {α β:Type} (m:BM α) (f:α→BM β) (p:Ptr) :
    ((m >>= f) p).1=(f (m p).1 (p.adv (m p).2)).1:=rfl
theorem famQ6o_out (lay:Lay) (p:Ptr) :
    (famQ6o lay p).1=⟨(n6 lay p).1,pS lay p,(qsig6 sigI sigIl sbC (pS lay p)).1⟩:=by
  unfold famQ6o
  rw [fst_bind]
  try dsimp only
  rw [fst_bind]
  try dsimp only
  rw [fst_bind]
  try dsimp only [getPtr]
  rw [fst_bind]
  try dsimp only
  rw [fst_bind]
  try dsimp only
  rw [fst_bind]
  try dsimp only [pure_apply]
  simp only [pS,pL,n6,Ptr.adv_nil]
theorem famQ6o_ps (lay:Lay) (p:Ptr):(famQ6o lay p).1.ps=pS lay p:=by
  rw [famQ6o_out]
theorem famQ6o_so (lay:Lay) (p:Ptr):(famQ6o lay p).1.so=(qsig6 sigI sigIl sbC (pS lay p)).1:=by
  rw [famQ6o_out]
theorem famQ6o_o (lay:Lay) (p:Ptr):(famQ6o lay p).1.o=(n6 lay p).1:=by
  rw [famQ6o_out]
end Lvm6.Node.Dep
end

-- Lvm6NodeAux.lean
section
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QSig Lvm.Q2
open Lvm6.Q (qsig6)
def bitsSpecsS (so:SigOut × WalkC):List BSpec :=
  ((SigBits.sigSpecs sigI so.1 (fun _ ↦ noPl) ++ sigSpecsC sigIl sigIl.ys so.2.pa (fun _ ↦ noPl)) ++
    posSpecs6) ++ projectionSpecs6
theorem bitsSpecs6_eq (lay:Lay):bitsSpecs6 lay=bitsSpecsS (qsig6 sigI sigIl sbC (pS lay ⟨nK,0⟩)).1:=rfl
def bitsRowsS (so:SigOut × WalkC):List (BSpec × ℕ) :=
  (bitsSpecsS so).flatMap fun S ↦ (List.range S.n).map fun x ↦ (S,x)
def auxOf6 (so:SigOut × WalkC) (base:ℕ→ℕ):List ABlk :=
  ((List.range powAns.length).map fun k ↦ powBlk (powAns.getD k (0,0)).2 (base k) (powAns.getD k (0,0)).1) ++
    ((bitsRowsS so).zipIdx).flatMap fun (r,i) ↦
      [boolBlk6 r.1 (base (powAns.length + 2 * i)) r.2,outBlk6 r.1 (base (powAns.length + 2 * i)) r.2]
def cstOf6:List (ℕ × List FK):=[(zC,[0]),(qtC,Lvm6.Q.qltData6F P6 lay6)]
theorem cstOf6_eq:cstOf6=[(zC,[0]),(qtC,Lvm6.Q.qltData6 P6 lay6)]:=by
  rw [cstOf6,Lvm6.Q.qltData6F_eq]
theorem qltCst_of {lay:Lay} (h:lay.cst=cstOf6) :
    lay.cst=[(zC,[0]),(qtC,Lvm6.Q.qltData6 P6 lay6)]:=h.trans cstOf6_eq
theorem powAuxIn_of {lay:Lay} {so:SigOut × WalkC} {base:ℕ→ℕ} (h:lay.aux=auxOf6 so base) :
    ∀ a∈powAns,∃ bw,powBlk a.2 bw a.1∈lay.aux:=by
  intro a ha
  obtain ⟨k,hk,rfl⟩:=List.getElem_of_mem ha
  refine ⟨base k,?_⟩
  rw [h]
  refine List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,?_⟩)
  rw [List.getD_eq_getElem _ _ hk]
theorem bitsAuxIn_of {lay:Lay} {so:SigOut × WalkC} {base:ℕ→ℕ} (h:lay.aux=auxOf6 so base) :
    ∀ S∈bitsSpecsS so,∀ x < S.n,∃ w,boolBlk6 S w x∈lay.aux∧outBlk6 S w x∈lay.aux:=by
  intro S hS x hx
  have hm:(S,x)∈bitsRowsS so :=
    List.mem_flatMap.mpr ⟨S,hS,List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩⟩
  obtain ⟨i,hi,hix⟩:=List.getElem_of_mem hm
  have hz:((S,x),i)∈(bitsRowsS so).zipIdx:=by
    rw [List.mem_iff_getElem]
    exact ⟨i,by simpa using hi,by simp [hix]⟩
  refine ⟨base (powAns.length + 2 * i),?_,?_⟩ <;> rw [h] <;>
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨((S,x),i),hz,?_⟩) <;> simp
theorem auxFacts_of_constr {lay:Lay} {base:ℕ→ℕ}
    (ha:lay.aux=auxOf6 (qsig6 sigI sigIl sbC (pS lay ⟨nK,0⟩)).1 base) (hc:lay.cst=cstOf6) :
    (∀ a∈powAns,∃ bw,powBlk a.2 bw a.1∈lay.aux) ∧
      lay.cst=[(zC,[0]),(qtC,Lvm6.Q.qltData6 P6 lay6)] ∧
      (∀ S∈bitsSpecs6 lay,∀ x < S.n,∃ w,boolBlk6 S w x∈lay.aux∧outBlk6 S w x∈lay.aux) :=
  ⟨powAuxIn_of ha,qltCst_of hc,fun S hS ↦ bitsAuxIn_of ha S (bitsSpecs6_eq lay ▸ hS)⟩
end Lvm6.Node.Dep
end
