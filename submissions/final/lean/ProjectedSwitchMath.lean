import ProjectedRecodeFlags
import ProjectedSwitchClaim
import LogMap

-- ProjectedSwitchStream.lean
section
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
def cast:E2 ≃+* F:=FE2.ringEquivE2.symm.trans SuffixCheckBridge.iso
open ProjectedOuterRecovery.Lanes (whole)
theorem cast_eq (z:E2) :
    cast z=Physical.join (whole (ProjectedSwitch.coords z 0)) (whole (ProjectedSwitch.coords z 1)):=by
  obtain ⟨x,rfl⟩:=FE2.ringEquivE2.surjective z
  rw [cast,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,SuffixCheckBridge.iso_eq]
  change inclusion (SuffixCheckBridge.base x.re) + nativeRoot * inclusion (SuffixCheckBridge.base x.im) =
    Physical.join (whole (Lvm.FK.toBF64 x.re)) (whole (LeanVM.Parameters.g * Lvm.FK.toBF64 x.im))
  rw [map_mul,Channels.whole_g,nativeRoot,Physical.join,map_mul]
  change inclusion (SuffixCheckBridge.base x.re) +
    _ * inclusion (SuffixCheckBridge.base x.im) =
      inclusion (SuffixCheckBridge.base x.re) + _ * (_ * inclusion (SuffixCheckBridge.base x.im))
  ring
variable {b p m:ℕ}
def back (P:Fin b→Fin b→E2) (w:Fin b→E2) (i:Fin (b*2)) :=
  let j:=finProdFinEquiv.symm i
  if j.2=0 then w j.1 else adj P w j.1
theorem back_eq (P:Fin b→Fin b→E2) (w:Fin b→E2) (y:Fin (b*2)→E2) :
    rowSum (back P w) y=rowSum w (ProjectedSwitch.projectPoint P y):=by
  have h:=adj_eq w (fun i => y (finProdFinEquiv (i,1))) P
  rw [rowSum,← Equiv.sum_comp (finProdFinEquiv (m:=b) (n:=2)),Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,back,Equiv.symm_apply_apply,ite_true,one_ne_zero,if_false,
    Finset.sum_add_distrib]
  rw [← rowSum,← rowSum,← h]
  simp only [rowSum,ProjectedSwitch.projectPoint,mul_add,Finset.sum_add_distrib]
def A (f:Terms p m):=Puncture.diag 8 (FE2.toE2 f.x₀)
def B (f:Terms p m):=Puncture.diag 4 (FE2.toE2 f.x₁)
def C (f:Terms p m):=Puncture.diag 2 (FE2.toE2 f.x₂)
def last (f:Terms p m):Fin 2→E2 := ![1,FE2.toE2 f.x]
def coeff (f:Terms p m):Fin 16→E2:=back (A f) (back (B f) (back (C f) (last f)))
theorem dot (f:Terms p m) (v:Fin 16→E2) :
    rowSum (coeff f) v=ProjectedSwitch.atPoint (A f) (B f) (C f) (FE2.toE2 f.x) v:=by
  rw [coeff,back_eq,back_eq,back_eq,rowSum,Fin.sum_univ_two]
  simp [last,ProjectedSwitch.atPoint]
def value (f:Terms p m) (v:Fin 16→E2) := ∑ i,cast (coeff f i) * cast (v i)
theorem cast_eq_dot (f:Terms p m) (v:Fin 16→E2) :
    cast (ProjectedSwitch.atPoint (A f) (B f) (C f) (FE2.toE2 f.x) v)=value f v:=by
  rw [← dot,rowSum,map_sum]
  simp only [map_mul,value]
theorem outer_value (z:First) (j:ProjectedSwitch.Site) :
    cast (ProjectedSwitch.folded z.two (FE2.toE2 z.terms.x) j) =
      value z.terms (fun i => ProjectedPack.received z.Y i j):=by
  rw [← cast_eq_dot,ProjectedSwitch.atPoint_eq]
  rfl
theorem middle_value (z:Second) (hy:z.init.Y=ProjectedSwitch.received z.V)
    (j:ProjectedSwitch.Last.Index) :
    cast (ProjectedSwitch.Last.folded z.two (FE2.toE2 z.terms.x) j) =
      value z.terms (fun i => ProjectedSwitch.received z.V i j):=by
  rw [← cast_eq_dot,ProjectedSwitch.atPoint_eq,← hy]
  rfl
end
end ProjectedRow.Fold
end

-- ProjectedSwitchMath.lean
section
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
open Physical.Machine
variable {M N:Mem} {d a b n:ℕ}
def pairAdd (d a b:ℕ):List Prim :=
  [.op .xor d a b,.op .xor (d+1) (a+1) (b+1)]
def clear:List Prim:=[.const 24 0,.const 25 0]
theorem pairAdd_wf (hd:16≤d):WF (.blk (pairAdd d a b)):=by
  simp [pairAdd,WF,Prim.dst]; omega
theorem pairAdd_keep {i:ℕ} (h:i < d∨d+1 < i) :
    rd (runPrims (pairAdd d a b) M) i=rd M i:=by
  apply rd_runPrims_of_not_writes
  simp [pairAdd,Prim.dst]; omega
theorem pairAdd_spec (hd:d+1 < M.size) (ha:d≠a+1) (hb:d≠b+1) :
    readPair (runPrims (pairAdd d a b) M) d=readPair M a + readPair M b:=by
  simp (disch:=((try simp only [size_set]);omega)) only [pairAdd,readPair,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
    rd_set_self,rd_set_ne,scalar_xor,join_add]
structure Product where
  left:ℕ
  right:ℕ
  base:ℕ
def Product.legal (v:Product):=32≤v.left∧32≤v.right∧32≤v.base
def Product.eval (v:Product) (M:Mem) :=
  (readPair M v.left + readPair M v.right) * readPair M v.base
def Product.code (v:Product) :=
  pairAdd 20 v.left v.right ++ mulPair 22 20 v.base ++ pairAdd 24 24 22
def Held (M N:Mem) := ∀ i,32≤ i→ rd N i=rd M i
theorem Held.trans {T:Mem} (h:Held M N) (k:Held N T):Held M T :=
  fun i hi => (k i hi).trans (h i hi)
theorem Held.pair (h:Held M N) (i:ℕ) (hi:32≤ i) :
    readPair N i=readPair M i:=by rw [readPair,readPair,h i hi,h (i+1) (by omega)]
theorem Held.product {v:Product} (h:Held M N) (hv:v.legal) :
    v.eval N=v.eval M:=by
  rw [Product.eval,Product.eval,h.pair _ hv.1,h.pair _ hv.2.1,h.pair _ hv.2.2]
theorem Product.step (v:Product) (hv:v.legal) (h:Inv M) :
    let N:=runPrims v.code M
    Inv N∧Held M N∧readPair N 24=readPair M 24 + v.eval M:=by
  have hs:256≤M.size:=h.1
  obtain ⟨hl,hr,hb⟩:=hv
  let A:=runPrims (pairAdd 20 v.left v.right) M
  let B:=runPrims (mulPair 22 20 v.base) A
  have ha:Inv A:=inv_runPrims (pairAdd_wf (by decide)) h
  have hb':Inv B:=inv_runPrims (mulPair_wf (by decide)) ha
  have he:Held M A:=fun i hi => pairAdd_keep (by omega)
  have hf:Held A B:=fun i hi => mulPair_keep (by omega) (by omega) (by omega)
  have hx:readPair B 22=v.eval M:=by
    unfold B
    rw [mulPair_spec ha (by have:256≤A.size:=ha.1;omega) (by decide) (by decide) (by omega),
      he.pair _ hb,Product.eval]
    exact congrArg (· * readPair M v.base) (pairAdd_spec (by omega) (by omega) (by omega))
  have hacc:readPair B 24=readPair M 24:=by
    simp (disch:=omega) only [B,A,readPair,mulPair_keep,pairAdd_keep]
  simp only [code,runPrims_append]
  refine ⟨inv_runPrims (pairAdd_wf (by decide)) hb',he.trans (hf.trans ?_),?_⟩
  · intro i hi; exact pairAdd_keep (by omega)
  · change readPair (runPrims (pairAdd 24 24 22) B) 24=_
    rw [pairAdd_spec (by have:256≤B.size:=hb'.1;omega) (by decide) (by decide),hx,hacc]
def roll:(n:ℕ)→(Fin n→Product)→List Prim
  | 0,_ => clear
  | k+1,v => roll k (fun i => v i.castSucc) ++ (v (Fin.last k)).code
theorem roll_spec (v:Fin n→Product) (hv : ∀ i,(v i).legal) (h:Inv M) :
    let N:=runPrims (roll n v) M
    Inv N∧Held M N∧readPair N 24 = ∑ i,(v i).eval M:=by
  induction n with
  | zero =>
    simp only [roll,Finset.univ_eq_empty,Finset.sum_empty]
    refine ⟨inv_runPrims (by decide +kernel) h,?_,?_⟩
    · intro i hi
      apply rd_runPrims_of_not_writes
      simp [clear,Prim.dst]; omega
    · have hs:256≤M.size:=h.1
      simp (disch:=((try simp only [size_set]);omega)) only [readPair,clear,runPrims_cons,runPrims_nil,Prim.run,
        rd_set_self,rd_set_ne,scalar_zero,Physical.join,map_zero,mul_zero,add_zero]
  | succ n ih =>
    let N:=runPrims (roll n (fun i:Fin n => v i.castSucc)) M
    obtain ⟨hi,hk,hq⟩:=ih (fun i => v i.castSucc) (fun i => hv _)
    obtain ⟨hc,hd,he⟩:=Product.step _ (hv (Fin.last n)) hi
    simp only [roll,runPrims_append]
    refine ⟨hc,hk.trans hd,?_⟩
    rw [he,hq,hk.product (hv (Fin.last n)),Fin.sum_univ_castSucc]
end
end ProjectedRow.Fold
end
