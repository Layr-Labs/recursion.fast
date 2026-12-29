import LvmE2VProg
import LvmKeccakSymAdj
import Lvm6VTw
import Lvm6KProg
import LvmE2VGkrLayer

-- LvmE2VFastK.lean
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Lvm.E2V
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
section
variable {F:Type} [Field F] [Algebra K F]
def eqKernelAF (point:List F):Array F :=
  point.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) #[1]
def outerUGF (A laneW:Array F):List F :=
  (List.range keccakBits).map fun j => A.getD (j % 64) 0 * laneW.getD (j / 64) 0
def weightedRefF (eqZ eqL:Array F) (w:List F):F :=
  let w:=w.toArray
  sumF ((List.range 25).map fun l => eqL.getD l 0 *
    sumF ((List.range 64).map fun z => eqZ.getD z 0 * w.getD (64 * l + z) 0))
def rcRefF (w:List F) (rc:UInt64):F :=
  sumF ((List.range 64).filterMap fun z => if rc.toNat.testBit z then some (w.getD z 0) else none)
def corrGF (A B:Array F) (r:Nat):F :=
  sumF ((List.range 64).map fun z => B.getD z 0 * A.getD ((z + r) % 64) 0)
def weightedCF (corr:Nat→F) (eqL laneW:Array F):F:=Id.run do
  let S:Array F:=(Array.range 5).map fun c =>
    eqL.getD c 0 + eqL.getD (c + 5) 0 + eqL.getD (c + 10) 0 + eqL.getD (c + 15) 0 + eqL.getD (c + 20) 0
  let mut acc:F:=0
  for l in [:25] do
    let x:=l % 5
    let rl:=rhoA.getD l 0
    acc:=acc + laneW.getD (keccakPi l) 0 *
      ((eqL.getD l 0 + S.getD ((x + 4) % 5) 0) * corr rl + S.getD ((x + 1) % 5) 0 * corr ((rl + 1) % 64))
  return acc
def rcOuterF (A laneW:Array F) (rc:UInt64):F:=Id.run do
  let zs:=(List.range 64).filter fun z => rc.toNat.testBit z
  let sh (l off:Nat):F:=sumF (zs.map fun z => A.getD ((z + off + rhoA.getD l 0) % 64) 0)
  let mut acc:F:=laneW.getD (keccakPi 0) 0 * sh 0 0
  for y in [:5] do
    acc:=acc + laneW.getD (keccakPi (1 + 5 * y)) 0 * sh (1 + 5 * y) 0 +
      laneW.getD (keccakPi (4 + 5 * y)) 0 * sh (4 + 5 * y) 1
  return acc
/-! ## Proof helpers: the loops and the transpose in closed form
Adapted from leanVM `LvmKeccakLinear` (`outer_loop`, `inner_loop`, `flatMap_getD`, `columns_getD`),
restated on `Lvm.FE`. -/
section Helpers
open Finset
private theorem sumE_eq_sum (l:List F):sumF l=l.sum:=by
  unfold sumF
  suffices h : ∀ a:F,l.foldl (· + ·) a=a + l.sum by simpa using h 0
  induction l with
  | nil => simp only [List.foldl_nil,List.sum_nil,add_zero,implies_true]
  | cons x l ih => intro a; rw [List.foldl_cons,ih,List.sum_cons,add_assoc]
private theorem list_sum_range (f:ℕ→F) (n:ℕ) :
    ((List.range n).map f).sum = ∑ y∈Finset.range n,f y:=by
  induction n with
  | zero => simp only [List.range_zero,List.map_nil,List.sum_nil,range_zero,sum_empty]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
private theorem sumE_range (f:ℕ→F) (n:ℕ) :
    sumF ((List.range n).map f) = ∑ y∈Finset.range n,f y:=by
  rw [sumE_eq_sum,list_sum_range]
private theorem foldl_add_sum (g:ℕ→F) : ∀ (l:List ℕ) (a:F),
    l.foldl (fun acc k => acc + g k) a=a + (l.map g).sum
  | [],a => by simp only [List.foldl_nil,List.map_nil,List.sum_nil,add_zero]
  | k :: l,a => by rw [List.foldl_cons,foldl_add_sum g l]; simp only [add_assoc,List.map_cons,
      List.sum_cons]
private theorem foldl_add2_sum (g h:ℕ→F) (l:List ℕ) (a:F) :
    l.foldl (fun acc k => acc + g k + h k) a=a + (l.map fun k => g k + h k).sum:=by
  rw [← foldl_add_sum]; simp only [add_assoc]
private theorem sum_filter_range (p:ℕ→Bool) (f:ℕ→F) (n:ℕ) :
    (((List.range n).filter p).map f).sum =
      ∑ z∈(Finset.range n).filter (fun z => p z=true),f z:=by
  rw [Finset.sum_filter]
  induction n with
  | zero => simp only [List.range_zero,List.filter_nil,List.map_nil,List.sum_nil,range_zero,
      sum_empty]
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.map_append,List.sum_append,ih,
      Finset.sum_range_succ]
    by_cases h:p n=true <;> simp only [h,List.filter_cons_of_pos,List.filter_nil,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,↓reduceIte,
        Bool.false_eq_true,not_false_eq_true,List.filter_cons_of_neg]
private theorem filterMap_ite (p:ℕ→Bool) (f:ℕ→F) (l:List ℕ) :
    l.filterMap (fun z => if p z then some (f z) else none)=(l.filter p).map f:=by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h:p a=true <;> simp only [h,↓reduceIte,Option.some.injEq,
      List.filterMap_cons_some,ih,List.filter_cons_of_pos,List.map_cons,Bool.false_eq_true,
      List.filterMap_cons_none,not_false_eq_true,List.filter_cons_of_neg]
private theorem array_getD_toArray (l:List F) (i:ℕ):l.toArray.getD i 0=l.getD i 0:=by
  simp only [Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getD_eq_getElem?_getD]
private theorem rhoA_getD (l:ℕ):rhoA.getD l 0=keccakRho.getD l 0:=by
  simp only [rhoA,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getD_eq_getElem?_getD]
private theorem setIfInBounds_getD (a:Array F) (i p:ℕ) (x:F) :
    (a.setIfInBounds i x).getD p 0=if i=p∧i < a.size then x else a.getD p 0:=by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
  split_ifs <;> simp_all only [Option.getD_some,and_self,not_true_eq_false,not_lt,
      Option.getD_none,true_and,getElem?_neg,false_and,not_false_eq_true]
  omega
private theorem flatMap_getD (F:ℕ→ℕ→F) (m:ℕ) :
    ∀ (n x z:ℕ),x < n→z < m →
      ((List.range n).flatMap fun x ↦ (List.range m).map (F x)).getD (m * x + z) 0=F x z
  | 0,_,_,hx,_ => absurd hx (Nat.not_lt_zero _)
  | n + 1,x,z,hx,hz => by
    have hlen:((List.range n).flatMap fun x ↦ (List.range m).map (F x)).length=n * m:=by
      simp only [List.length_flatMap,List.length_map,List.length_range,List.map_const',
          List.sum_replicate,smul_eq_mul]
    rw [List.range_succ,List.flatMap_append]
    by_cases hxn:x < n
    · rw [List.getD_append _ _ _ _ (by
        rw [hlen]
        refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left hz _) ?_
        rw [← Nat.mul_succ,Nat.mul_comm]
        exact Nat.mul_le_mul_right m hxn)]
      exact flatMap_getD F m n x z hxn hz
    · have:x=n:=Nat.le_antisymm (Nat.lt_succ_iff.mp hx) (Nat.not_lt.mp hxn)
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [hlen,Nat.mul_comm]; exact Nat.le_add_right _ _),
        hlen]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.mul_comm,
          add_tsub_cancel_left,List.getD_eq_getElem?_getD,List.length_map,List.length_range,hz,
          getElem?_pos,List.getElem_map,List.getElem_range,Option.getD_some]
private def gW (w:List F) (p:ℕ):F :=
  w.getD (64 * keccakPi (p / 64) + (p % 64 + keccakRho.getD (p / 64) 0) % 64) 0
private def colW (w:List F) (x z:ℕ):F := ∑ y∈Finset.range 5,gW w (64 * (x + 5 * y) + z)
private theorem inner_loop (W:ℕ→F) (lane:ℕ) (g:Array F) :
    ∀ Z,((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).size =
        g.size ∧
      ∀ p,((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).getD p 0 =
        if 64 * lane≤p∧p < 64 * lane + Z∧p < g.size then W (p - 64 * lane)
        else g.getD p 0
  | 0 => ⟨rfl,fun p ↦ by simp only [List.range_zero,List.foldl_nil,Array.getD_eq_getD_getElem?,add_zero,right_eq_ite_iff,and_imp]; omega⟩
  | Z + 1 => by
    obtain ⟨hs,hg⟩:=inner_loop W lane g Z
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨by simp only [Array.size_setIfInBounds,hs],fun p ↦ ?_⟩
    rw [setIfInBounds_getD,hg p,hs]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; (clear hg hs; omega))
private theorem outer_loop (w:List F) :
    ∀ L,L≤25 →
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)).size=1600 ∧
      ∀ p,((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)).getD p 0=if p < 64 * L then gW w p else 0
  | 0,_ => ⟨by simp only [List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,keccakBits,List.range_zero,List.foldl_nil,Array.size_replicate],fun p ↦ by
      simp only [List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
          keccakBits,List.range_zero,List.foldl_nil,Array.getElem?_replicate,mul_zero,
          not_lt_zero,↓reduceIte]
      split_ifs <;> rfl⟩
  | L + 1,hL => by
    obtain ⟨hs,hg⟩:=outer_loop w L (by omega)
    rw [List.range_succ (n:=L),List.foldl_append,List.foldl_cons,List.foldl_nil]
    obtain ⟨hs',hg'⟩:=inner_loop
      (fun z ↦ w.toArray.getD (64 * keccakPi L + (z + keccakRho.getD L 0) % 64) 0) L
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)) 64
    refine ⟨hs'.trans hs,fun p ↦ ?_⟩
    rw [hg' p,hg p,hs]
    by_cases h1:64 * L≤p∧p < 64 * L + 64∧p < 1600
    · rw [ite_eq_left h1,ite_eq_left (by (clear * - h1; omega)),array_getD_toArray,gW]
      have e1:p / 64=L:=by (clear * - h1; omega)
      have e2:p % 64=p - 64 * L:=by (clear * - h1 e1; omega)
      rw [e1,e2]
    · rw [ite_eq_right h1]
      by_cases h2:p < 64 * L
      · rw [ite_eq_left h2,ite_eq_left (by (clear * - h2; omega))]
      · rw [ite_eq_right h2,ite_eq_right (by (clear * - hL h1 h2; omega))]
private theorem columns_getD (A:Array F) (w:List F) (hA : ∀ p < 1600,A.getD p 0=gW w p)
    {x z:ℕ} (hx:x < 5) (hz:z < 64) :
    ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
        sumF ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
      (64 * x + z) 0=colW w x z:=by
  rw [array_getD_toArray,flatMap_getD (fun x z ↦
    sumF ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)) 64 5 x z hx hz]
  rw [sumE_range]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  simp only [Finset.mem_range] at hy
  exact hA _ (by (clear * - hx hz hy; omega))
private theorem klt_getD (w:List F) {p:ℕ} (hp:p < 1600) :
    (linearTransposeF w).getD p 0 =
      gW w p + colW w ((p / 64 % 5 + 1) % 5) (p % 64) + colW w ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64):=by
  obtain ⟨-,hg⟩:=outer_loop w 25 le_rfl
  have hA : ∀ q < 1600,_:=fun q hq ↦ (hg q).trans (ite_eq_left (by omega:q < 64 * 25))
  unfold linearTransposeF
  simp only []
  have hp':p=64 * (p / 64) + p % 64:=by (clear * -; omega)
  conv_lhs => rw [hp']
  rw [flatMap_getD _ 64 25 (p / 64) (p % 64) (by (clear * - hp; omega)) (Nat.mod_lt _ (by (clear * -; omega)))]
  rw [columns_getD _ w hA (by (clear * -; omega)) (Nat.mod_lt _ (by (clear * -; omega))),
    columns_getD _ w hA (by (clear * -; omega)) (Nat.mod_lt _ (by (clear * -; omega))),← hp',hA p hp]
private theorem keccakPi_lt {l:ℕ} (hl:l < 25):keccakPi l < 25:=by
  unfold keccakPi; omega
private theorem outerUG_getD (A laneW:Array F) {j:ℕ} (hj:j < 1600) :
    (outerUGF A laneW).getD j 0=A.getD (j % 64) 0 * laneW.getD (j / 64) 0:=by
  simp only [outerUGF,Array.getD_eq_getD_getElem?,keccakBits,List.getD_eq_getElem?_getD,
      List.length_map,List.length_range,hj,getElem?_pos,List.getElem_map,List.getElem_range,
      Option.getD_some]
private theorem gW_outer (A laneW:Array F) {l z:ℕ} (hl:l < 25) (hz:z < 64) :
    gW (outerUGF A laneW) (64 * l + z) =
      A.getD ((z + keccakRho.getD l 0) % 64) 0 * laneW.getD (keccakPi l) 0:=by
  have e1:(64 * l + z) / 64=l:=by (clear * - hz; omega)
  have e2:(64 * l + z) % 64=z:=by (clear * - e1; omega)
  have hπ:=keccakPi_lt hl
  rw [gW,e1,e2,outerUG_getD _ _ (by (clear * - hπ; omega))]
  congr 2 <;> (clear * -; omega)
private def colS (eqL:Array F) (c:ℕ):F := ∑ y∈Finset.range 5,eqL.getD (c + 5 * y) 0
private theorem weightedC_sum (corr:ℕ→F) (eqL laneW:Array F) :
    weightedCF corr eqL laneW = ∑ l∈Finset.range 25,laneW.getD (keccakPi l) 0 *
      ((eqL.getD l 0 + colS eqL ((l % 5 + 4) % 5)) * corr (keccakRho.getD l 0) +
        colS eqL ((l % 5 + 1) % 5) * corr ((keccakRho.getD l 0 + 1) % 64)):=by
  simp only [weightedCF,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,foldl_add_sum,pure_bind,zero_add]
  have hS : ∀ c < 5,((Array.range 5).map fun c => eqL.getD c 0 + eqL.getD (c + 5) 0 + eqL.getD (c + 10) 0 +
      eqL.getD (c + 15) 0 + eqL.getD (c + 20) 0).getD c 0=colS eqL c:=by
    intro c hc
    simp only [Array.getD_eq_getD_getElem?,Array.size_map,Array.size_range,hc,getElem?_pos,
        Array.getElem_map,Array.getElem_range,Option.getD_some,colS,sum_range_succ,range_one,
        sum_singleton,mul_zero,add_zero,mul_one,Nat.reduceMul]
  show ((List.range' 0 25).map _).sum=_
  rw [← List.range_eq_range',list_sum_range]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hS _ (by (clear * -; omega)),hS _ (by (clear * -; omega)),rhoA_getD]
private theorem regroup (e f:ℕ→F) (k k':ℕ) (hk:(k=1∧k'=4)∨(k=4∧k'=1)) :
    ∑ l∈Finset.range 25,(∑ y∈Finset.range 5,e ((l % 5 + k') % 5 + 5 * y)) * f l =
      ∑ l∈Finset.range 25,e l * ∑ y∈Finset.range 5,f ((l % 5 + k) % 5 + 5 * y):=by
  rcases hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,Nat.reduceMul,
      Nat.reduceMod,zero_add]
    ring
private def gO (A laneW:Array F) (l z:ℕ):F :=
  A.getD ((z + keccakRho.getD l 0) % 64) 0 * laneW.getD (keccakPi l) 0
private theorem colW_outer (A laneW:Array F) {x z:ℕ} (hx:x < 5) (hz:z < 64) :
    colW (outerUGF A laneW) x z = ∑ y∈Finset.range 5,gO A laneW (x + 5 * y) z:=by
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [Finset.mem_range] at hy
  exact gW_outer A laneW (by (clear * - hx hy; omega)) hz
private theorem klt_outer (A laneW:Array F) {l z:ℕ} (hl:l < 25) (hz:z < 64) :
    (linearTransposeF (outerUGF A laneW)).getD (64 * l + z) 0 =
      gO A laneW l z + ∑ y∈Finset.range 5,gO A laneW ((l % 5 + 1) % 5 + 5 * y) z +
        ∑ y∈Finset.range 5,gO A laneW ((l % 5 + 4) % 5 + 5 * y) ((z + 1) % 64):=by
  have e1:(64 * l + z) / 64=l:=by (clear * - hz; omega)
  have e2:(64 * l + z) % 64=z:=by (clear * - e1; omega)
  rw [klt_getD _ (by (clear * - hl e1; omega)),gW_outer A laneW hl hz,e1,e2,
    colW_outer A laneW (by (clear * - e1; omega)) hz,colW_outer A laneW (by (clear * - e1; omega)) (by (clear * -; omega))]
  rfl
private theorem weightedRef_closed (A B eqL laneW:Array F) :
    weightedRefF B eqL (linearTransposeF (outerUGF A laneW)) =
      ∑ l∈Finset.range 25,eqL.getD l 0 * ∑ z∈Finset.range 64,B.getD z 0 *
        (gO A laneW l z + ∑ y∈Finset.range 5,gO A laneW ((l % 5 + 1) % 5 + 5 * y) z +
          ∑ y∈Finset.range 5,gO A laneW ((l % 5 + 4) % 5 + 5 * y) ((z + 1) % 64)):=by
  simp only [weightedRefF,sumE_range]
  refine Finset.sum_congr rfl fun l hl => congrArg (eqL.getD l 0 * ·) ?_
  refine Finset.sum_congr rfl fun z hz => congrArg (B.getD z 0 * ·) ?_
  simp only [Finset.mem_range] at hl hz
  rw [array_getD_toArray,klt_outer A laneW hl hz]
private def pO (A B laneW:Array F) (l:ℕ):F :=
  laneW.getD (keccakPi l) 0 * corrGF A B (keccakRho.getD l 0)
private def qO (A B laneW:Array F) (l:ℕ):F :=
  laneW.getD (keccakPi l) 0 * corrGF A B ((keccakRho.getD l 0 + 1) % 64)
private theorem sumB_gO (A B laneW:Array F) (l:ℕ) :
    ∑ z∈Finset.range 64,B.getD z 0 * gO A laneW l z=pO A B laneW l:=by
  rw [pO,corrGF,sumE_range,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [gO]; ring
private theorem sumB_gO1 (A B laneW:Array F) (l:ℕ) :
    ∑ z∈Finset.range 64,B.getD z 0 * gO A laneW l ((z + 1) % 64)=qO A B laneW l:=by
  rw [qO,corrGF,sumE_range,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have:((z + 1) % 64 + keccakRho.getD l 0) % 64=(z + (keccakRho.getD l 0 + 1) % 64) % 64:=by omega
  simp only [gO,this]; ring
private theorem inner_closed (A B laneW:Array F) (l:ℕ) :
    ∑ z∈Finset.range 64,B.getD z 0 *
        (gO A laneW l z + ∑ y∈Finset.range 5,gO A laneW ((l % 5 + 1) % 5 + 5 * y) z +
          ∑ y∈Finset.range 5,gO A laneW ((l % 5 + 4) % 5 + 5 * y) ((z + 1) % 64)) =
      pO A B laneW l + ∑ y∈Finset.range 5,pO A B laneW ((l % 5 + 1) % 5 + 5 * y) +
        ∑ y∈Finset.range 5,qO A B laneW ((l % 5 + 4) % 5 + 5 * y):=by
  have h2 : ∑ z∈Finset.range 64,∑ y∈Finset.range 5,
      B.getD z 0 * gO A laneW ((l % 5 + 1) % 5 + 5 * y) z =
      ∑ y∈Finset.range 5,pO A B laneW ((l % 5 + 1) % 5 + 5 * y):=by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => sumB_gO A B laneW _
  have h3 : ∑ z∈Finset.range 64,∑ y∈Finset.range 5,
      B.getD z 0 * gO A laneW ((l % 5 + 4) % 5 + 5 * y) ((z + 1) % 64) =
      ∑ y∈Finset.range 5,qO A B laneW ((l % 5 + 4) % 5 + 5 * y):=by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => sumB_gO1 A B laneW _
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [h2,h3,sumB_gO]
end Helpers
theorem weightedCF_eq (A B eqL laneW:Array F) :
    weightedCF (corrGF A B) eqL laneW=weightedRefF B eqL (linearTransposeF (outerUGF A laneW)):=by
  rw [weightedC_sum,weightedRef_closed]
  simp only [inner_closed]
  have hL : ∀ l,laneW.getD (keccakPi l) 0 *
      ((eqL.getD l 0 + colS eqL ((l % 5 + 4) % 5)) * corrGF A B (keccakRho.getD l 0) +
        colS eqL ((l % 5 + 1) % 5) * corrGF A B ((keccakRho.getD l 0 + 1) % 64)) =
      eqL.getD l 0 * pO A B laneW l + colS eqL ((l % 5 + 4) % 5) * pO A B laneW l +
        colS eqL ((l % 5 + 1) % 5) * qO A B laneW l:=by
    intro l; simp only [pO,qO]; ring
  have r1 : ∑ l∈Finset.range 25,colS eqL ((l % 5 + 4) % 5) * pO A B laneW l =
      ∑ l∈Finset.range 25,eqL.getD l 0 *
        ∑ y∈Finset.range 5,pO A B laneW ((l % 5 + 1) % 5 + 5 * y) :=
    regroup (fun i => eqL.getD i 0) (pO A B laneW) 1 4 (Or.inl ⟨rfl,rfl⟩)
  have r2 : ∑ l∈Finset.range 25,colS eqL ((l % 5 + 1) % 5) * qO A B laneW l =
      ∑ l∈Finset.range 25,eqL.getD l 0 *
        ∑ y∈Finset.range 5,qO A B laneW ((l % 5 + 4) % 5 + 5 * y) :=
    regroup (fun i => eqL.getD i 0) (qO A B laneW) 4 1 (Or.inr ⟨rfl,rfl⟩)
  rw [Finset.sum_congr rfl fun l _ => hL l]
  simp only [mul_add,Finset.sum_add_distrib]
  rw [r1,r2]
theorem rcOuterF_eq (A laneW:Array F) (rc:UInt64) :
    rcOuterF A laneW rc=rcRefF (linearTransposeF (outerUGF A laneW)) rc:=by
  have hR:rcRefF (linearTransposeF (outerUGF A laneW)) rc =
      ∑ z∈(Finset.range 64).filter (fun z => rc.toNat.testBit z=true),
        (gO A laneW 0 z + ∑ y∈Finset.range 5,gO A laneW (1 + 5 * y) z +
          ∑ y∈Finset.range 5,gO A laneW (4 + 5 * y) ((z + 1) % 64)):=by
    simp only [rcRefF,filterMap_ite,sumE_eq_sum,sum_filter_range]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz':z < 64:=by simp only [Finset.mem_filter,Finset.mem_range] at hz; exact hz.1
    have:=klt_outer A laneW (l:=0) (by (clear * -; omega)) hz'
    simp only [mul_zero,zero_add,Nat.zero_mod] at this
    exact this
  simp only [rcOuterF,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,foldl_add2_sum,pure_bind,sumE_eq_sum,sum_filter_range,rhoA_getD]
  show (_:F) + ((List.range' 0 5).map _).sum=_
  rw [← List.range_eq_range',list_sum_range,hR]
  set F:=(Finset.range 64).filter (fun z => rc.toNat.testBit z=true)
  have t1 : ∑ z∈F,gO A laneW 0 z =
      laneW.getD (keccakPi 0) 0 * ∑ z∈F,A.getD ((z + 0 + keccakRho.getD 0 0) % 64) 0:=by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [gO,add_zero]; ring
  have t2 : ∑ z∈F,∑ y∈Finset.range 5,gO A laneW (1 + 5 * y) z =
      ∑ y∈Finset.range 5,laneW.getD (keccakPi (1 + 5 * y)) 0 *
        ∑ z∈F,A.getD ((z + 0 + keccakRho.getD (1 + 5 * y) 0) % 64) 0:=by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [gO,add_zero]; ring
  have t3 : ∑ z∈F,∑ y∈Finset.range 5,gO A laneW (4 + 5 * y) ((z + 1) % 64) =
      ∑ y∈Finset.range 5,laneW.getD (keccakPi (4 + 5 * y)) 0 *
        ∑ z∈F,A.getD ((z + 1 + keccakRho.getD (4 + 5 * y) 0) % 64) 0:=by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have:((z + 1) % 64 + keccakRho.getD (4 + 5 * y) 0) % 64 =
        (z + 1 + keccakRho.getD (4 + 5 * y) 0) % 64:=by (clear * -; omega)
    simp only [gO,this]; ring
  simp only [Finset.sum_add_distrib]
  rw [t1,t2,t3,add_assoc]
def corrTabF (q p:List F):Array (F × F × F) :=
  ((List.range 6).map fun k =>
    let qk:=q.getD k 0
    let pk:=p.getD k 0
    ((1 + qk) * pk,qk * (1 + pk),(1 + qk) * (1 + pk) + qk * pk)).toArray
def corrAF (t:Array (F × F × F)) (r:Nat):F:=Id.run do
  let mut v0:F:=1
  let mut v1:F:=0
  for k in [:6] do
    let (m01,m10,d):=t.getD k (0,0,0)
    if (r >>> k) % 2 == 0 then
      (v0,v1):=(v0 * d + v1 * m01,v1 * m10)
    else
      (v0,v1):=(v0 * m01,v0 * m10 + v1 * d)
  return v0 + v1
open Finset
private theorem eqKernelA_snoc (l:List F) (x:F) :
    eqKernelAF (l ++ [x])=(eqKernelAF l).map (· * (1 + x)) ++ (eqKernelAF l).map (· * x):=by
  simp only [eqKernelAF,List.foldl_append,List.foldl_cons,List.foldl_nil]
private theorem size_eqKernelA' (l:List F):(eqKernelAF l).size=2 ^ l.length:=by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [eqKernelA_snoc,Array.size_append,Array.size_map,Array.size_map,ih]
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add,pow_succ,mul_two,
        Nat.add_left_cancel_iff]
private def eqB (x:F) (b:Nat):F:=if b=0 then 1 + x else x
private theorem getD_snoc (l:List F) (x:F) {n e o:Nat} (hn:l.length=n) (he:e < 2 ^ n)
    (ho:o < 2):(eqKernelAF (l ++ [x])).getD (e + 2 ^ n * o) 0=(eqKernelAF l).getD e 0 * eqB x o:=by
  have hs:=size_eqKernelA' l
  rw [hn] at hs
  rw [eqKernelA_snoc]
  rcases (by (clear * - ho; omega):o=0∨o=1) with rfl | rfl
  · simp only [mul_zero,add_zero,Array.getD_eq_getD_getElem?,Array.size_map,hs,he,
      Array.getElem?_append_left,getElem?_pos,Array.getElem_map,Option.getD_some,eqB,
      ↓reduceIte]
  · simp only [mul_one,Array.getD_eq_getD_getElem?,Array.size_append,Array.size_map,hs,
      add_lt_add_iff_right,he,getElem?_pos,le_add_iff_nonneg_left,zero_le,
      Array.getElem_append_right,add_tsub_cancel_right,Array.getElem_map,Option.getD_some,eqB,
      one_ne_zero,↓reduceIte]
private def S (qs ps:List F) (ρ c:Nat):F :=
  ∑ z∈range (2 ^ qs.length),if (z + ρ) / 2 ^ qs.length=c then
    (eqKernelAF qs).getD z 0 * (eqKernelAF ps).getD ((z + ρ) % 2 ^ qs.length) 0 else 0
private def T (x y:F) (rk c c':Nat):F :=
  ∑ b∈range 2,if (c + b + rk) / 2=c' then eqB x b * eqB y ((c + b + rk) % 2) else 0
private theorem idx {N w m:Nat} (hN:0 < N) :
    (w + N * m) / (2 * N)=(w / N + m) / 2∧(w + N * m) % (2 * N)=w % N + N * ((w / N + m) % 2):=by
  rw [Nat.div_mod_unique (by omega)]
  have h1:=Nat.div_add_mod w N
  have h2:=Nat.div_add_mod (w / N + m) 2
  have h3:=Nat.mod_lt w hN
  have h4:=Nat.mod_lt (w / N + m) (by (clear * -; omega):0 < 2)
  constructor
  · calc w % N + N * ((w / N + m) % 2) + 2 * N * ((w / N + m) / 2)
        = w % N + N * (2 * ((w / N + m) / 2) + (w / N + m) % 2):=by ring
      _=w + N * m:=by rw [h2,mul_add]; (clear * - h1; omega)
  · have:N * ((w / N + m) % 2)≤N * 1:=Nat.mul_le_mul_left _ (by (clear * -; omega))
    (clear * - h3 this; omega)
private theorem S_step (qs ps:List F) (x y:F) {n:Nat} (hq:qs.length=n) (hp:ps.length=n)
    {ρ rk:Nat} (hρ:ρ < 2 ^ n) (hrk:rk < 2) (c':Nat) :
    S (qs ++ [x]) (ps ++ [y]) (ρ + 2 ^ n * rk) c' =
      S qs ps ρ 0 * T x y rk 0 c' + S qs ps ρ 1 * T x y rk 1 c':=by
  have hl:(qs ++ [x]).length=n + 1:=by simp only [List.length_append,hq,List.length_cons,
      List.length_nil,zero_add,Nat.add_left_cancel_iff]
  unfold S
  rw [hl,hq,pow_succ,mul_two,Finset.sum_range_add,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz:=mem_range.mp hz
  have hN:0 < 2 ^ n:=Nat.two_pow_pos n
  have key : ∀ b,b < 2→(if (z + 2 ^ n * b + (ρ + 2 ^ n * rk)) / (2 ^ n + 2 ^ n)=c' then
      (eqKernelAF (qs ++ [x])).getD (z + 2 ^ n * b) 0 *
        (eqKernelAF (ps ++ [y])).getD ((z + 2 ^ n * b + (ρ + 2 ^ n * rk)) % (2 ^ n + 2 ^ n)) 0 else 0) =
      if ((z + ρ) / 2 ^ n + (b + rk)) / 2=c' then
        (eqKernelAF qs).getD z 0 * eqB x b *
          ((eqKernelAF ps).getD ((z + ρ) % 2 ^ n) 0 * eqB y (((z + ρ) / 2 ^ n + (b + rk)) % 2)) else 0:=by
    intro b hb
    have he:z + 2 ^ n * b + (ρ + 2 ^ n * rk)=(z + ρ) + 2 ^ n * (b + rk):=by ring
    obtain ⟨i1,i2⟩:=idx (w:=z + ρ) (m:=b + rk) hN
    rw [he,← two_mul,i1,i2,getD_snoc qs x hq hz hb,
      getD_snoc ps y hp (Nat.mod_lt _ hN) (Nat.mod_lt _ (by (clear * -; omega)))]
  have k0:=key 0 (by (clear * -; omega))
  have k1:=key 1 (by (clear * -; omega))
  simp only [mul_zero,add_zero] at k0
  rw [show 2 ^ n + z=z + 2 ^ n * 1 by ring,k0,k1]
  have hc:(z + ρ) / 2 ^ n < 2:=by
    rw [Nat.div_lt_iff_lt_mul hN]; (clear * - hρ hz; omega)
  generalize (z + ρ) / 2 ^ n=c at *
  generalize (eqKernelAF qs).getD z 0=B
  generalize (eqKernelAF ps).getD ((z + ρ) % 2 ^ n) 0=A
  unfold T
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  clear key k0 k1
  rcases (by (clear * - hc; omega):c=0∨c=1) with rfl | rfl <;> rcases (by (clear * - hrk; omega):rk=0∨rk=1) with rfl | rfl <;>
    rcases c' with _ | _ | c' <;> simp only [add_zero,Nat.zero_div,↓reduceIte,eqB,Nat.zero_mod,zero_add,Nat.reduceDiv,one_ne_zero,Nat.mod_succ,zero_ne_one,Nat.reduceAdd,Order.lt_two_iff,zero_le,Nat.div_self,zero_mul,mul_zero,Nat.mod_self,Nat.right_eq_add,Nat.add_eq_zero_iff,OfNat.ofNat_ne_zero,and_false,Nat.reduceMod] <;> ring
private def stepA (t:Array (F × F × F)) (r:Nat) (v:F × F) (k:Nat):F × F :=
  let (m01,m10,d):=t.getD k (0,0,0)
  if (r >>> k) % 2 == 0 then (v.1 * d + v.2 * m01,v.2 * m10) else (v.1 * m01,v.1 * m10 + v.2 * d)
private theorem ite_pure_yield {β:Type} (c:Prop) [Decidable c] (a b:β) :
    (if c then (pure (ForInStep.yield a):Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)):=by
  split <;> rfl
private theorem corrA_foldl (t:Array (F × F × F)) (r:Nat) :
    corrAF t r=((List.range 6).foldl (stepA t r) (1,0)).1 + ((List.range 6).foldl (stepA t r) (1,0)).2:=by
  simp only [corrAF,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',ite_pure_yield,List.forIn_pure_yield_eq_foldl]
  rfl
private theorem corrTab_getD (q p:List F) {k:Nat} (hk:k < 6) :
    (corrTabF q p).getD k (0,0,0)=((1 + q.getD k 0) * p.getD k 0,q.getD k 0 * (1 + p.getD k 0),
      (1 + q.getD k 0) * (1 + p.getD k 0) + q.getD k 0 * p.getD k 0):=by
  simp only [corrTabF,List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?,List.size_toArray,
      List.length_map,List.length_range,hk,getElem?_pos,List.getElem_toArray,List.getElem_map,
      List.getElem_range,Option.getD_some]
private theorem take_succ' (l:List F) {k:Nat} (hk:k < l.length) :
    l.take (k + 1)=l.take k ++ [l.getD k 0]:=by
  rw [List.take_add_one,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
  rfl
private theorem inv (q p:List F) (hq:q.length=6) (hp:p.length=6) (r:Nat) :
    ∀ k,k≤6→(List.range k).foldl (stepA (corrTabF q p) r) (1,0) =
      (S (q.take k) (p.take k) (r % 2 ^ k) 0,S (q.take k) (p.take k) (r % 2 ^ k) 1)
  | 0,_ => by simp only [List.range_zero,List.foldl_nil,S,List.take_zero,List.length_nil,
      pow_zero,range_one,Nat.mod_one,add_zero,Nat.div_one,eqKernelAF,
      Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.size_toArray,List.length_cons,
      zero_add,Order.lt_one_iff,getElem?_pos,List.getElem_toArray,List.getElem_cons_zero,
      Option.getD_some,mul_one,sum_ite_eq',mem_singleton,↓reduceIte,one_ne_zero]
  | k + 1,hk => by
    rw [List.range_succ,List.foldl_append,inv q p hq hp r k (by (clear * - hk; omega))]
    simp only [List.foldl_cons,List.foldl_nil]
    have hlq:(q.take k).length=k:=by simp only [List.length_take,hq,inf_eq_left]; (clear * - hk; omega)
    have hlp:(p.take k).length=k:=by simp only [List.length_take,hp,inf_eq_left]; (clear * - hk hlq; omega)
    have hρ:r % 2 ^ k < 2 ^ k:=Nat.mod_lt _ (Nat.two_pow_pos k)
    have hrk:r / 2 ^ k % 2 < 2:=Nat.mod_lt _ (by (clear * -; omega))
    rw [take_succ' q (by (clear * - hq hk hlq hlp; omega)),take_succ' p (by (clear * - hp hk hlq hlp; omega)),Nat.mod_pow_succ,
      S_step _ _ _ _ hlq hlp hρ hrk,S_step _ _ _ _ hlq hlp hρ hrk]
    unfold stepA
    rw [corrTab_getD q p (by (clear * - hk hlq hlp; omega)),Nat.shiftRight_eq_div_pow]
    generalize r / 2 ^ k % 2=rk at *
    generalize S (q.take k) (p.take k) (r % 2 ^ k) 0=v0
    generalize S (q.take k) (p.take k) (r % 2 ^ k) 1=v1
    generalize q.getD k 0=x
    generalize p.getD k 0=y
    unfold T
    rcases (by (clear * - hrk; omega):rk=0∨rk=1) with rfl | rfl <;>
      simp only [BEq.rfl,↓reduceIte,zero_add,add_zero,Nat.div_eq_zero_iff,OfNat.ofNat_ne_zero,
          Order.lt_two_iff,false_or,eqB,mul_ite,ite_mul,sum_range_succ,range_one,
          sum_singleton,zero_le,Nat.zero_mod,Std.le_refl,Nat.mod_succ,one_ne_zero,
          add_le_iff_nonpos_right,nonpos_iff_eq_zero,sum_ite_eq',mem_range,Nat.zero_div,
          zero_ne_one,Nat.reduceDiv,mul_zero,Nat.reduceAdd,Nat.div_self,Nat.mod_self,
          Nat.reduceBEq,Bool.false_eq_true,add_le_iff_nonpos_left,Nat.add_eq_zero_iff,false_and,
          or_self,sum_const_zero,Nat.reduceMod]
private theorem sumE_sum (l:List F):sumF l=l.sum:=by
  suffices h : ∀ a:F,l.foldl (· + ·) a=a + l.sum by rw [sumF,h,zero_add]
  induction l with
  | nil => intro a; simp only [List.foldl_nil,List.sum_nil,add_zero]
  | cons x xs ih => intro a; rw [List.foldl_cons,ih,List.sum_cons,add_assoc]
theorem corrAF_eq (q p:List F) (hq:q.length=6) (hp:p.length=6) (r:Nat) :
    corrAF (corrTabF q p) r=corrGF (eqKernelAF p) (eqKernelAF q) r:=by
  rw [corrA_foldl,inv q p hq hp r 6 le_rfl,List.take_of_length_le (by (clear * - hq; omega)),
    List.take_of_length_le (by (clear * - hp; omega))]
  simp only
  unfold S corrGF
  rw [hq,show (2:Nat) ^ 6=64 from rfl,← Finset.sum_add_distrib,sumE_sum,list_sum_range]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz:=mem_range.mp hz
  have hm:(z + r % 64) % 64=(z + r) % 64:=by (clear * -; omega)
  have hc:(z + r % 64) / 64 < 2:=by (clear * - hz hm; omega)
  rw [hm]
  rcases (by (clear * - hz hm hc; omega):(z + r % 64) / 64=0∨(z + r % 64) / 64=1) with h | h <;> simp only [h,
      ↓reduceIte,Array.getD_eq_getD_getElem?,zero_ne_one,add_zero,one_ne_zero,zero_add]
end
end Lvm.E2V
end

-- Lvm6VTwK.lean
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm6.K
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset
section Gen
variable {F:Type} [Field F]
def shG (w:ℕ→F) (o z:ℕ):F:=if z < 56 then w (64 * o + z + 8) else w (64 * (o + 1) + z - 56)
def treeFast (A B:F) (e w s:ℕ→F):F :=
  ∑ o∈range 8,e o * ((A + if o < 4 then B else 0) * ∑ z∈range 64,shG w o z * s z)
variable {F':Type} [Field F'] (φ:F →+* F')
theorem map_treeFast (A B:F) (e w s:ℕ→F) :
    φ (treeFast A B e w s)=treeFast (φ A) (φ B) (φ ∘ e) (φ ∘ w) (φ ∘ s):=by
  simp only [treeFast,shG,map_sum,map_mul,map_add,apply_ite (⇑φ),map_zero,Function.comp]
end Gen
theorem sum_range_trunc {F:Type} [AddCommMonoid F] (f:ℕ→F) {m n:ℕ} (hmn:m≤n)
    (h : ∀ i,m≤ i→i < n→f i=0) : ∑ i∈range n,f i = ∑ i∈range m,f i :=
  (sum_subset (range_mono hmn) fun i hi hni =>
    h i (by simpa using hni) (by simpa using hi)).symm
theorem treeSum_eq (rtop ϱtop:E2) (w ϱs s:List E2) :
    ∑ z∈range 64,treeWt rtop ϱtop w ϱs z * s.getD z 0 =
      treeFast ((1 + rtop) * (1 + ϱtop)) (rtop * ϱtop)
        (eqAtF ϱs) (fun i => w.getD i 0) (fun i => s.getD i 0):=by
  unfold treeWt treeFast
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun o ho => ?_
  have ho:o < 8:=mem_range.1 ho
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [pwP,pwL,shW,shG,if_pos ho]
  split_ifs <;> ring
structure KClaimF where
  value:FE2
  mu:List FE2
  point:List FE2
  weights:Array FE2
def KClaimF.dec (c:KClaimF):KClaim E2 :=
  ⟨FE2.toE2 c.value,c.mu.map FE2.toE2,c.point.map FE2.toE2,c.weights.toList.map FE2.toE2⟩
structure EndOutF where
  ϱ:List FE2
  pt:List FE2
  s:List FE2
def EndOutF.dec (o:EndOutF):EndOut:=⟨o.ϱ.map FE2.toE2,o.pt.map FE2.toE2,o.s.map FE2.toE2⟩
theorem arr_getD (w:Array FE2) (j:ℕ):w.getD j 0=w.toList.getD j 0:=by
  simp [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]
theorem toE2_arr_getD (w:Array FE2) (j:ℕ):FE2.toE2 (w.getD j 0)=(w.toList.map FE2.toE2).getD j 0:=by
  rw [arr_getD,toE2_getD]
theorem toE2_optGetD (o:Option FE2):FE2.toE2 (o.getD 0)=(o.map FE2.toE2).getD 0:=by
  cases o
  · exact toE2_zero'
  · rfl
def cWF (w:Array FE2) (bits:List ℕ):FE2:=(bits.map fun j => w.getD j 0).sum
theorem toE2_cWF (w:Array FE2) (bits:List ℕ):FE2.toE2 (cWF w bits)=cW (w.toList.map FE2.toE2) bits:=by
  unfold cWF cW
  rw [← coe_tE,map_list_sum,List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  exact toE2_arr_getD w j
def treeV'F (κ:ℕ) (c:KClaimF):FE2 :=
  c.value + sumF c.mu *
    ((1 + c.point.getD (κ - 5) 0) * cWF c.weights cPbits +
      c.point.getD (κ - 5) 0 * cWF c.weights cLbits)
theorem toE2_treeV'F (κ:ℕ) (c:KClaimF):FE2.toE2 (treeV'F κ c)=treeV' κ c.dec:=by
  simp only [treeV'F,treeV',KClaimF.dec,toE2_add',toE2_mul',toE2_one',toE2_getD,toE2_cWF,toE2_sumF]
def treeSumF (κ:ℕ) (c:KClaimF) (ϱ s:List FE2):FE2 :=
  let rtop:=c.point.getD (κ - 5) 0
  let ϱtop:=ϱ.getD 4 0
  let sA:=s.toArray
  treeFast ((1 + rtop) * (1 + ϱtop)) (rtop * ϱtop)
    (eqAtF (ϱ.drop 5)) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)
theorem toE2_treeSumF (κ:ℕ) (c:KClaimF) (ϱ s:List FE2) :
    FE2.toE2 (treeSumF κ c ϱ s) = ∑ z∈range 64,treeWt (c.dec.point.getD (κ - 5) 0)
      ((ϱ.map FE2.toE2).getD 4 0) c.dec.weights ((ϱ.map FE2.toE2).drop 5) z * (s.map FE2.toE2).getD z 0:=by
  rw [treeSum_eq]
  simp only [treeSumF]
  rw [← coe_tE,map_treeFast]
  simp only [coe_tE]
  congr 1
  all_goals first
    | (funext i; simp [Function.comp,toE2_eqAtF,List.map_drop,toE2_arr_getD,toE2_getD,toE2_optGetD,KClaimF.dec])
    | simp [toE2_add',toE2_mul',toE2_one',toE2_getD,toE2_optGetD,KClaimF.dec]
def fTreeEnd6 (κ:ℕ) (c:KClaimF):VF EndOutF :=
  VF.bind (fSumcheck gC2 (treeV'F κ c) 3 (List.replicate 8 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (multilinearEvalF c.mu (lv.1.take 4) * treeSumF κ c lv.1 s=lv.2))
    (VF.pure ⟨lv.1,lv.1.take 4 ++ c.point.take (κ - 5) ++ lv.1.drop 4 ++ [0],s⟩)
theorem tw_treeEnd6 (κ:ℕ) (c:KClaimF):TwinF EndOutF.dec (treeEnd6 κ c.dec) (fTreeEnd6 κ c):=by
  rw [treeEnd6,← toE2_treeV'F]
  refine tw_bind (tw_sumcheckPlain gC2 3 8 _) fun lv => ?_
  refine tw_bind (tw_e2Reads 64) fun s => ?_
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · have h:multilinearEvalF c.dec.mu ((scD lv).1.take 4) * ∑ z∈range 64,treeWt (c.dec.point.getD (κ - 5) 0)
        ((scD lv).1.getD 4 0) c.dec.weights ((scD lv).1.drop 5) z * (s.map FE2.toE2).getD z 0 =
        FE2.toE2 (multilinearEvalF c.mu (lv.1.take 4) * treeSumF κ c lv.1 s):=by
      rw [toE2_mul',toE2_treeSumF,toE2_multilinearEvalF,List.map_take]
      all_goals rfl
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec,scD,KClaimF.dec,List.map_append,List.map_take,List.map_drop,List.map_cons,
      List.map_nil,toE2_zero']
end Lvm6.V
end

-- Lvm6VTwA.lean
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset
abbrev TwinP {α β:Type} (P:β→Prop) (d:β→α) (p:VerifierProgram α) (fp:VF β):Prop :=
  Twin (fun _ b a => d b=a∧P b) p fp
theorem tw_bindG {α β α' β':Type} {d:β→α} {R':ByteArray→β'→α'→Prop} {p:VerifierProgram α}
    {fp:VF β} {f:α→VerifierProgram α'} {fg:β→VF β'} (hp:TwinF d p fp)
    (hf : ∀ b,Twin R' (f (d b)) (fg b)):Twin R' (p >>= f) (VF.bind fp fg) :=
  twin_bind hp fun π b a h tr => by subst h; exact hf b π tr
theorem twP_bind {α β α' β':Type} {P:β→Prop} {d:β→α} {R':ByteArray→β'→α'→Prop}
    {p:VerifierProgram α} {fp:VF β} {f:α→VerifierProgram α'} {fg:β→VF β'} (hp:TwinP P d p fp)
    (hf : ∀ b,P b→Twin R' (f (d b)) (fg b)):Twin R' (p >>= f) (VF.bind fp fg) :=
  twin_bind hp fun π b a h tr => by obtain ⟨rfl,hb⟩:=h; exact hf b hb π tr
theorem twP_pure {α β:Type} {P:β→Prop} {d:β→α} {a:α} {b:β} (h:d b=a) (hb:P b) :
    TwinP P d (pure a) (VF.pure b) :=
  twin_ret _ (b:=fun _ => b) fun _ => ⟨h,hb⟩
theorem twin_monoF {α β:Type} {R R':ByteArray→β→α→Prop} {p:VerifierProgram α} {fp:VF β}
    (hp:Twin R p fp) (h : ∀ π b a,R π b a→R' π b a):Twin R' p fp:=by
  intro π tr
  have hr:=hp π tr
  revert hr
  generalize fp π tr=x
  generalize replayP p (tr.map (NV.val π))=y
  intro hr
  cases hr with
  | none => exact Option.Rel.none
  | some hb => exact Option.Rel.some ⟨h π _ _ hb.1,hb.2⟩
theorem tw_sumcheckL (g count:ℕ) : ∀ (modes:List (Option FE2)) (claim:FE2),
    TwinP (fun r => r.1.length=modes.length) scD
      (sumcheckE2 g (FE2.toE2 claim) count (modes.map (Option.map FE2.toE2))) (fSumcheck g claim count modes)
  | [],_ => twP_pure rfl rfl
  | mode :: modes,claim =>
    tw_bindG (f:=fun msg => e2Sample g >>= fun c => sumcheckE2 g (polyEvalF msg c) count
        (modes.map (Option.map FE2.toE2)) >>= fun res => pure (c :: res.1,res.2))
      (tw_roundPoly count claim mode) fun msg =>
      tw_bindG (f:=fun c => sumcheckE2 g (polyEvalF (msg.map FE2.toE2) c) count
          (modes.map (Option.map FE2.toE2)) >>= fun res => pure (c :: res.1,res.2))
        (tw_e2Sample g) fun c => by
        try dsimp only
        rw [← toE2_polyEvalF]
        exact twP_bind (tw_sumcheckL g count modes _) fun res hres => twP_pure rfl (by simp [hres])
theorem tw_sumcheckPlainL (g count n:ℕ) (claim:FE2) :
    TwinP (fun r => r.1.length=n) scD (sumcheckE2 g (FE2.toE2 claim) count (List.replicate n none))
      (fSumcheck g claim count (List.replicate n none)):=by
  have h:=tw_sumcheckL g count (List.replicate n none) claim
  rw [List.map_replicate,List.length_replicate] at h
  exact h
section Map
variable {F F':Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ:F →+* F')
theorem arr_getD_map (a:Array F) (i:ℕ):(a.map φ).getD i 0=φ (a.getD i 0):=by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases a[i]? <;> simp
theorem map_getD_arrMap {α:Type} (a:Array α) (f:α→F) (i:ℕ) :
    φ ((a.map f).getD i 0)=(a.map fun x => φ (f x)).getD i 0:=by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases a[i]? <;> simp
theorem arr_getD_toList (a:Array F) (i:ℕ):a.getD i 0=a.toList.getD i 0:=by
  simp [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]
theorem map_optGetD (o:Option F):φ (o.getD 0)=(o.map φ).getD 0:=by
  cases o <;> simp
theorem map_foldl {α:Type} (L:List α) (f:F→α→F) (g:F'→α→F') (h : ∀ acc x,φ (f acc x)=g (φ acc) x) :
    ∀ (a:F) (b:F'),φ a=b→φ (L.foldl f a)=L.foldl g b:=by
  induction L with
  | nil => intro a b hab; exact hab
  | cons x L ih => intro a b hab; exact ih _ _ (by rw [h,hab])
theorem map_eqKernelF (p:List F):(eqKernelF p).map φ=eqKernelF (p.map φ):=by
  unfold eqKernelF
  suffices h : ∀ init:List F,(p.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) init).map φ =
      (p.map φ).foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) (init.map φ) by
    rw [h]; simp
  induction p with
  | nil => intro init; rfl
  | cons r p ih =>
    intro init
    simp only [List.foldl_cons,List.map_cons]
    rw [ih]
    simp [List.map_append,List.map_map,Function.comp_def,map_mul,map_add,map_one]
theorem map_eqKernelAF (p:List F):(eqKernelAF p).map φ=eqKernelAF (p.map φ):=by
  unfold eqKernelAF
  suffices h : ∀ init:Array F,
      (p.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) init).map φ =
      (p.map φ).foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) (init.map φ) by
    rw [h]; simp
  induction p with
  | nil => intro init; rfl
  | cons r p ih =>
    intro init
    simp only [List.foldl_cons,List.map_cons]
    rw [ih]
    simp [Array.map_append,Array.map_map,Function.comp_def,map_mul,map_add,map_one]
theorem map_outerUGF (A ℓ:Array F):(outerUGF A ℓ).map φ=outerUGF (A.map φ) (ℓ.map φ):=by
  simp only [outerUGF,List.map_map,Function.comp_def,map_mul,arr_getD_map]
theorem map_corrGF (A B:Array F) (r:ℕ):φ (corrGF A B r)=corrGF (A.map φ) (B.map φ) r:=by
  simp only [corrGF,map_sumF,List.map_map,Function.comp_def,map_mul,arr_getD_map]
theorem map_weightedRefF (eqZ eqL:Array F) (w:List F) :
    φ (weightedRefF eqZ eqL w)=weightedRefF (eqZ.map φ) (eqL.map φ) (w.map φ):=by
  simp only [weightedRefF,map_sumF,List.map_map,Function.comp_def,map_mul,arr_getD_map,
    array_getD_toArrayF,map_getD]
theorem map_rcRefF (w:List F) (rc:UInt64):φ (rcRefF w rc)=rcRefF (w.map φ) rc:=by
  simp only [rcRefF,map_sumF,List.map_filterMap]
  congr 1
  refine List.filterMap_congr fun z _ => ?_
  split_ifs <;> simp [map_getD,map_optGetD]
theorem map_weightedCF (corr:ℕ→F) (eqL ℓ:Array F) :
    φ (weightedCF corr eqL ℓ)=weightedCF (fun r => φ (corr r)) (eqL.map φ) (ℓ.map φ):=by
  simp only [weightedCF,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind]
  refine map_foldl φ _ _ _ (fun acc l => ?_) _ _ (map_zero φ)
  simp only [map_add,map_mul,arr_getD_map,map_getD_arrMap]
theorem map_rcOuterF (A ℓ:Array F) (rc:UInt64) :
    φ (rcOuterF A ℓ rc)=rcOuterF (A.map φ) (ℓ.map φ) rc:=by
  simp only [rcOuterF,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind]
  refine map_foldl φ _ _ _ (fun acc y => ?_) _ _ ?_
  · simp only [map_add,map_mul,arr_getD_map,map_sumF,List.map_map,Function.comp_def]
  · simp only [map_mul,arr_getD_map,map_sumF,List.map_map,Function.comp_def]
theorem map_linearTransposeF (w:List F):(linearTransposeF w).map φ=linearTransposeF (w.map φ):=by
  refine List.ext_getElem (by simp [linearTransposeF_length]) fun p h1 h2 => ?_
  have hp:p < 1600:=by simpa [linearTransposeF_length] using h2
  rw [← List.getD_eq_getElem _ 0 h1,← List.getD_eq_getElem _ 0 h2,← map_getD,linearTransposeF_getD w hp,
    linearTransposeF_getD _ hp]
  simp only [thetaTF,colLF,gOfF,map_add,map_sum,map_getD]
theorem map_powersFromF (acc base:F) : ∀ n,(powersFromF acc base n).map φ=powersFromF (φ acc) (φ base) n
  | 0 => rfl
  | n + 1 => by simp only [powersFromF,List.map_cons,map_powersFromF _ _ n,map_mul]
theorem map_powersF (base:F) (n:ℕ):(powersF base n).map φ=powersF (φ base) n:=by
  unfold powersF; rw [map_powersFromF,map_one]
theorem map_instWeightsF (s:F):(instWeightsF s).map φ=instWeightsF (φ s):=by
  simp only [instWeightsF,List.map_map,Function.comp_def,map_sumF,List.map_filterMap]
  refine List.map_congr_left fun e _ => ?_
  congr 1
  refine List.filterMap_congr fun b _ => ?_
  split_ifs <;> simp [map_getD,map_optGetD,← map_powersF]
theorem map_dotF (a b:List F):φ (dotF a b)=dotF (a.map φ) (b.map φ):=by
  unfold dotF
  rw [map_foldl_add,map_zero,List.map_zipWith,List.zipWith_map]
  simp only [map_mul]
end Map
section Gen
variable {F:Type} [Field F] [Algebra K F]
theorem eqKernelAF_toList (p:List F):(eqKernelAF p).toList=eqKernelF p:=by
  unfold eqKernelAF eqKernelF
  suffices h : ∀ init:Array F,
      (p.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) init).toList =
      p.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) init.toList by
    exact h _
  induction p with
  | nil => intro init; rfl
  | cons r p ih => intro init; simp only [List.foldl_cons]; rw [ih]; simp
theorem eqKernelAF_getD (p:List F) (i:ℕ) :
    (eqKernelAF p).getD i 0=if i < 2 ^ p.length then eqAtF p i else 0:=by
  rw [arr_getD_toList,eqKernelAF_toList,eqKernelF_getD]
theorem dotF_getD : ∀ (a b:List F),dotF a b = ∑ j∈range a.length,a.getD j 0 * b.getD j 0
  | [],_ => by simp [dotF]
  | x :: a,[] => by simp [dotF]
  | x :: a,y :: b => by
    have h:=dotF_getD a b
    unfold dotF at h ⊢
    rw [← sumF,sumF_eq_sum] at h ⊢
    simp only [List.zipWith_cons_cons,List.sum_cons,List.length_cons,Finset.sum_range_succ',h]
    simp [add_comm]
theorem eqAtF_split (lv:List F) (hl:lv.length=11) {l z:ℕ} (hz:z < 64) :
    eqAtF lv (64 * l + z)=eqAtF (lv.take 6) z * eqAtF (lv.drop 6) l:=by
  conv_lhs => rw [← List.take_append_drop 6 lv]
  have h6:(lv.take 6).length=6:=by simp [hl]
  rw [eqAtF_append,h6,eqAtF_mod (lv.take 6),h6,show (2:ℕ) ^ 6=64 from rfl]
  congr 2 <;> omega
theorem getD_take (l:List F) (n i:ℕ):(l.take n).getD i 0=if i < n then l.getD i 0 else 0:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_take]
  split_ifs <;> simp [List.getD_eq_getElem?_getD]
theorem dot_weightedRef (lv w:List F) (hl:lv.length=11) :
    dotF ((eqKernelF lv).take 1600) w=weightedRefF (eqKernelAF (lv.take 6)) (eqKernelAF (lv.drop 6)) w:=by
  rw [dotF_getD,List.length_take,eqKernelF_length,hl,show min 1600 (2 ^ 11)=25 * 64 from rfl,
    sum_range_mulB]
  simp only [weightedRefF,sumF_map_range,array_getD_toArrayF,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl' => Finset.sum_congr rfl fun z hz => ?_
  have hl':=Finset.mem_range.1 hl'
  have hz:=Finset.mem_range.1 hz
  have h6:(lv.take 6).length=6:=by simp [hl]
  have h5:(lv.drop 6).length=5:=by simp [hl]
  rw [getD_take,eqKernelF_getD,eqKernelAF_getD,eqKernelAF_getD,hl,h6,h5]
  simp only [show (2:ℕ) ^ 11=2048 from rfl,show (2:ℕ) ^ 6=64 from rfl,show (2:ℕ) ^ 5=32 from rfl]
  split_ifs <;> first | omega | (rw [eqAtF_split lv hl hz]; ring)
def laneWA (eqL:Array F) (beta:F):Array F :=
  (Array.range 25).map fun l => eqL.getD l 0 + beta * (eqL.getD ((l % 5 + 4) % 5 + 5 * (l / 5)) 0 +
    beta * eqL.getD ((l % 5 + 3) % 5 + 5 * (l / 5)) 0)
theorem laneWA_getD (eqL:Array F) (beta:F) {l:ℕ} (hl:l < 25) :
    (laneWA eqL beta).getD l 0=eqL.getD l 0 + beta * (eqL.getD ((l % 5 + 4) % 5 + 5 * (l / 5)) 0 +
      beta * eqL.getD ((l % 5 + 3) % 5 + 5 * (l / 5)) 0):=by
  simp [laneWA,Array.getD_eq_getD_getElem?,hl]
theorem outerUGF_getD (A ℓ:Array F) {j:ℕ} (hj:j < 1600) :
    (outerUGF A ℓ).getD j 0=A.getD (j % 64) 0 * ℓ.getD (j / 64) 0:=by
  simp [outerUGF,List.getD_eq_getElem?_getD,keccakBits,hj]
theorem batchWF_outer (lv:List F) (hl:lv.length=11) (beta:F) :
    batchWF lv beta=outerUGF (eqKernelAF (lv.take 6)) (laneWA (eqKernelAF (lv.drop 6)) beta):=by
  unfold batchWF outerUGF
  refine List.map_congr_left fun j hj => ?_
  have hj:j < 1600:=by simpa [keccakBits] using hj
  try dsimp only
  rw [laneWA_getD _ _ (by omega)]
  have h6:(lv.take 6).length=6:=by simp [hl]
  have h5:(lv.drop 6).length=5:=by simp [hl]
  have hz:j % 64 < 64:=Nat.mod_lt _ (by norm_num)
  have hA : ∀ k,Lvm.keccakAlong j k=64 * ((j / 64 % 5 + k) % 5 + 5 * (j / 64 / 5)) + j % 64 :=
    fun k => rfl
  have hj':eqAtF lv j=eqAtF (lv.take 6) (j % 64) * eqAtF (lv.drop 6) (j / 64):=by
    have:=eqAtF_split lv hl (l:=j / 64) hz
    rwa [Nat.div_add_mod] at this
  rw [hA 4,hA 3]
  simp only [eqKernelF_getD,eqKernelAF_getD,hl,h6,h5,show (2:ℕ) ^ 11=2048 from rfl,
    show (2:ℕ) ^ 6=64 from rfl,show (2:ℕ) ^ 5=32 from rfl]
  rw [eqAtF_split lv hl hz,eqAtF_split lv hl hz,hj']
  split_ifs <;> first | omega | ring
end Gen
instance instAlgKFE2:Algebra K FE2:=(FE2.ofKRingHom.comp FK.ringEquivBF64.symm.toRingHom).toAlgebra
inductive WRep where
  | mat (w:Array FE2)
  | tro (pA:List FE2) (A ℓ:Array FE2) (hp:pA.length=6) (hA:A=eqKernelAF pA)
def WRep.dec:WRep→List E2
  | .mat w => w.toList.map FE2.toE2
  | .tro _ A ℓ _ _ => linearTransposeF (outerUGF (A.map FE2.toE2) (ℓ.map FE2.toE2))
def WRep.rc:WRep→UInt64→FE2
  | .mat w,rc => rcRefF w.toList rc
  | .tro _ A ℓ _ _,rc => rcOuterF A ℓ rc
def WRep.dot:WRep→List FE2→Array FE2→Array FE2→FE2
  | .mat w,_,eqZ,eqL => weightedRefF eqZ eqL w.toList
  | .tro pA _ ℓ _ _,q,_,eqL => weightedCF (corrAF (corrTabF q pA)) eqL ℓ
theorem toE2_rc (W:WRep) (rc:UInt64):FE2.toE2 (W.rc rc)=rcRefF W.dec rc:=by
  cases W with
  | mat w => exact map_rcRefF tE w.toList rc
  | tro pA A ℓ hp hA =>
    show tE (rcOuterF A ℓ rc)=_
    rw [map_rcOuterF,rcOuterF_eq]
    rfl
theorem toE2_dot (W:WRep) (q:List FE2) (hq:q.length=6) (eqL:Array FE2) :
    FE2.toE2 (W.dot q (eqKernelAF q) eqL) =
      weightedRefF ((eqKernelAF q).map FE2.toE2) (eqL.map FE2.toE2) W.dec:=by
  cases W with
  | mat w => exact map_weightedRefF tE _ eqL w.toList
  | tro pA A ℓ hp hA =>
    have e:weightedCF (corrAF (corrTabF q pA)) eqL ℓ=weightedCF (corrGF A (eqKernelAF q)) eqL ℓ:=by
      rw [hA]
      congr 1
      funext r
      exact corrAF_eq q pA hq hp r
    show tE (weightedCF (corrAF (corrTabF q pA)) eqL ℓ)=_
    rw [e,map_weightedCF]
    simp only [map_corrGF]
    exact weightedCF_eq _ _ _ _
def z6 (l:List FE2):List FE2:=(l ++ List.replicate 6 0).take 6
theorem z6_length (l:List FE2):(z6 l).length=6:=by simp [z6]
theorem z6_eq {l:List FE2} (h:6≤l.length):z6 l=l.take 6:=List.take_append_of_le_length h
end Lvm6.V
end
