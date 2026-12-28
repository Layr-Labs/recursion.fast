import ColumnReader
import ColumnPoint
import PackedBundle0353
import CompactProjection
import SparseProjection

/-! ## Projection -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset BEEP Machine
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def shuffled (ws : List FE2) (j : Nat) :=
  let ls := ws.take 4
  let hi := cubePtF 7 j
  [dualCoordinates.1,dualCoordinates.2.1] ++ (ws.drop 4 ++ (ls.take 1 ++
    (hi.take 5 ++ ((ls.drop 1).take 2 ++ (hi.drop 5 ++ (ls.drop 1).drop 2)))))

noncomputable section

theorem kernel_eq (xs : List FE2) (n : Nat) :
    kernel xs n = eqAtF (xs.map FE2.toE2) n := by
  induction xs generalizing n with
  | nil => simp [kernel_empty]
  | cons a xs ih =>
    rw [kernel_cons, List.map_cons,eqAtF,ih,sub_eq_add_neg,CharTwo.neg_eq]

def splitPoint (ws : List FE2) (len : ws.length = 12) (j : Nat) : Point E2 where
  limb := [dualCoordinates.1,dualCoordinates.2.1].map FE2.toE2
  l0 := ((ws.take 4).take 1).map FE2.toE2
  l12 := (((ws.take 4).drop 1).take 2).map FE2.toE2
  l3 := (((ws.take 4).drop 1).drop 2).map FE2.toE2
  r07 := (ws.drop 4).map FE2.toE2
  r812 := ((cubePtF 7 j).take 5).map FE2.toE2
  r1314 := ((cubePtF 7 j).drop 5).map FE2.toE2
  sizes := by simp [len,cubePtF]

theorem shuffled_length (ws : List FE2) (len : ws.length = 12) (j : Nat) :
    (shuffled ws j).length = 21 := by simp [shuffled,len,cubePtF]

theorem shuffled_kernel (ws : List FE2) (len : ws.length = 12) (j : Nat) (hj : j < 128)
    (i : Idx) (u : Fin 4) :
    dualCoordinates.2.2.toE2 * kernel (shuffled ws j) (layout (i,u)).val =
      dual u * kernel ws i.val * (if i.val/4096 = j then 1 else 0) := by
  let p := splitPoint ws len j
  have st : (shuffled ws j).map FE2.toE2 = p.stack := by
    simp only [shuffled,List.map_append,p,Point.stack,splitPoint]
  have lanes : p.lanes = (ws.take 4).map FE2.toE2 := by
    simp only [p,Point.lanes,splitPoint,← List.map_append,List.take_append_drop]
  have rows : p.rows = (ws.drop 4 ++ cubePtF 7 j).map FE2.toE2 := by
    simp only [p,Point.rows,splitPoint,← List.map_append,List.take_append_drop]
  have low : (ws.take 4).length = 4 := by simp [len]
  have high : (ws.drop 4).length = 8 := by simp [len]
  have alpha := kernel_append (ws.take 4) (ws.drop 4) i.val
  rw [List.take_append_drop,low] at alpha
  have rem := kernel_mod (ws.take 4) i.val
  rw [low] at rem
  have bound : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
  rw [kernel_eq,st,p.factors,lanes,rows,← kernel_eq,← kernel_eq,
    kernel_append,high,Nat.div_div_eq_div_mul,show 16*2^8 = 4096 by decide,
    cube_kernel _ _ bound hj,show 16 = 2^4 from rfl,rem,alpha,← mul_assoc,← mul_assoc]
  have pair : dualCoordinates.2.2.toE2 * eqAtF p.limb u.val = dual u := by
    simpa only [kernel_eq,p,splitPoint] using dual_spec u
  rw [← mul_assoc, pair]; ring

theorem project_point14 (cl : FClaim) (h : Ring.Claim.Mle 21 cl.dec)
    (ws : List FE2) (len : ws.length = 12) (j : Nat) (hj : j < 128) (k : Fin 4) :
    dualCoordinates.2.2.toE2 * (twists k).symm
      ((physical cl).f ((shuffled ws j).map (twist k.val))).toE2 =
    ∑ i : Idx, column (dualWord cl) i k * kernel ws i.val * (if i.val/4096 = j then 1 else 0) := by
  rw [front_mle _ (physical_mle cl h) _ (by rw [List.length_map,shuffled_length ws len]),
    map_sum,mul_sum,← layout.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [column,sum_mul,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul,kernel_twist,RingEquiv.symm_apply_apply,mul_left_comm,
    shuffled_kernel ws len j hj i u,← mul_assoc,← mul_assoc,
    dualWord,Equiv.symm_apply_apply,frontWord,Whir.boolPt_eq]
  simp [bitV,lane_bit_test]

end
end Packed674.Columns14

namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset BEEP Machine
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- Only 97 bands are populated. The four overflow words never enter this sum. -/
def component14 (cl : FClaim) (ws : List FE2) (p : Array FE2) (k : Nat) : FE2 :=
  twist ((4-k)%4) (sumR (fun j =>
    (physical cl).f ((shuffled ws j).map (twist k)) * twist k p[j]!) 97)

def project14 (cl : FClaim) (eq : Equation) : FE2 :=
  sumFour (component14 cl eq.alphas.toList eq.poly) eq.lambda dualCoordinates.2.2

noncomputable section

theorem column_padding (cl : FClaim) (i : Idx) (k : Fin 4)
    (h : 14 ≤ i.val%16 ∨ 24832 ≤ i.val/16) :
    column (dualWord cl) i k = 0 := by
  apply sum_eq_zero
  intro u _
  have bound : i.val < 524288 := i.isLt
  rw [dualWord,Equiv.symm_apply_apply,physical_cube _ _ (layout (i,u)).isLt,
    show (layout (i,u)).val = addr (i.val%16) (i.val/16) u.val from rfl,
    padding _ (by omega) (by omega) u.isLt (by omega),map_zero,zero_mul]

theorem component14_spec (cl : FClaim) (h : Ring.Claim.Mle 21 cl.dec)
    (ws : List FE2) (len : ws.length = 12) (p : Array FE2) (_size : 97 ≤ p.size) (k : Fin 4) :
    dualCoordinates.2.2.toE2 * (component14 cl ws p k.val).toE2 =
      ∑ i : Idx, column (dualWord cl) i k * kernel ws i.val * highE p (i.val/4096) := by
  rw [component14,twist_inverse,toE2_sumR,map_sum,mul_sum]
  have term (j : Nat) (hj : j ∈ range 97) :
      dualCoordinates.2.2.toE2 * (twists k).symm
        ((physical cl).f ((shuffled ws j).map (twist k.val)) * twist k.val p[j]!).toE2 =
      ∑ i : Idx, column (dualWord cl) i k * kernel ws i.val *
        (if i.val/4096 = j then 1 else 0) * highE p j := by
    have lt := mem_range.mp hj
    rw [FE2.fe2_mul_eq,map_mul,twist_spec,RingEquiv.symm_apply_apply,
      ← mul_assoc,project_point14 _ h _ len j (by omega),sum_mul]
    rfl
  rw [sum_congr rfl term,sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases lt : i.val/4096 < 97
  · rw [sum_eq_single_of_mem (i.val/4096) (mem_range.mpr lt)]
    · simp
    · intro j _ ne; simp [Ne.symm ne]
  · simp [column_padding cl i k (by omega)]

theorem project14_spec (cl : FClaim) (h : Ring.Claim.Mle 21 cl.dec) (eq : Equation)
    (len : eq.alphas.toList.length = 12) (size : 97 ≤ eq.poly.size) :
    (project14 cl eq).toE2 =
      ∑ i : Idx, (∑ k : Fin 4, eq.lambda.toE2 ^ k.val * column (dualWord cl) i k) *
        (kernel eq.alphas.toList i.val * highE eq.poly (i.val/4096)) := by
  rw [project14,sumFour_eq]
  simp_rw [component14_spec cl h _ len _ size,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  simp only [mul_assoc]

end
end Packed674.Columns14

namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm6 Lvm6.V Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis BEEP Adaptive Machine.Future
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem initial_eq (cl : FClaim) (r : E2) :
    initialWeight cl r = frontWeight (dualWord cl) r := by
  unfold initialWeight front frontWeight
  congr 1
  funext i
  split
  · rfl
  · exact (sum_eq_zero fun k _ => by rw [column_padding cl i k (by omega),mul_zero]).symm

/-- The executable verifier evaluates the weight used by the first recovery
bound, after the three four-fold blocks. -/
theorem project14_weight (cl : FClaim) (h : Ring.Claim.Mle 21 cl.dec)
    (a b c : BEEP.Block) (eq : Equation) (size : 97 ≤ eq.poly.size)
    (ha : eq.alphas.toList = a.alphas ++ b.alphas ++ c.alphas) :
    (project14 cl eq).toE2 =
      projected a (initialWeight cl eq.lambda.toE2) (baseView b c eq.poly) := by
  have len : eq.alphas.toList.length = 12 := by
    rw [ha,List.length_append,List.length_append]; rfl
  rw [project14_spec cl h eq len size,initial_eq,projected_expand,frontWeight_apply,ha]
  refine sum_congr rfl fun i _ => ?_
  rw [lane_view]

end
end Packed674.Columns14

end

/-! ## Fast -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- Each logical tile consists of four pages. The low eight limb bits
remain independent of the tile permutation. -/
def routedPages (ws : List FE2) (poly : Array FE2) (k : Nat) : Array FE2 :=
  let ls := (Packed674.Unified.Terminal.Grid.Tables.eqTable ((ws.take 4).map (twist k))).read
  let top := (Packed674.Unified.Terminal.Grid.Tables.eqTable ((ws.drop 10).map (twist k))).read
  let vals := poly.map (twist k)
  Array.ofFn fun j : Fin 8192 =>
    match forward (j.val / 4) with
    | none => 0
    | some t => top (j.val % 4) * ls (lane t) * vals.getD (band t) 0

def pageRow (p : Array FE2) (q : Nat) :=
  Array.ofFn fun i : Fin 128 => p.getD (i.val + 128*q) 0

theorem page_split (p : Array FE2) (j : Nat) :
    p.getD (j%8192) 0 =
      ∑ q ∈ range 64, pageDot (bitsF q 6) (pageRow p q) j := by
  let k := j/128%64
  have hk : k < 64 := Nat.mod_lt _ (by decide)
  have he (q : Nat) (hq : q < 64) :
      eqAtFB (bitsF q 6) (j/128) = if k=q then 1 else 0 := by
    rw [eqAtFB_eq,eqAtF_mod (bitsF q 6) (j/128),bitsF_length]
    exact eqAtF_bitsF_lt hq hk (m:=6)
  simp only [pageDot]
  rw [sum_eq_single k]
  · rw [he _ hk,ite_eq_left rfl,one_mul]
    have h : j%128 < (pageRow p k).size := by simp [pageRow,Nat.mod_lt _ (by decide : 0 < 128)]
    conv => rhs; rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h]
    simp only [pageRow,Option.getD_some,Array.getElem_ofFn]
    rw [show j%128+128*k=j%8192 by unfold k; omega]
  · intro q hq hn
    rw [he q (mem_range.mp hq),ite_eq_right (Ne.symm hn),zero_mul]
  · exact fun hn => absurd (mem_range.mpr hk) hn

def applyPages (r : Packed674.Compact.Result) (lo : List FE2) (p : Array FE2) :=
  Packed674.Compact.weighted r.sp r.wire r.μ r.state
    ⟨cacheEq lo.tail,fun j => p.getD (j%8192) 0⟩ lo

theorem applyPages_eq (x : Hdr) (r : Packed674.Compact.Result) (lo : List FE2) (p : Array FE2)
    (hb : r.sp.1.point.length = 15) (ht : r.sp.2.point.length = 15) (hl : lo.length = 8) :
    applyPages r lo p = ∑ q ∈ range 64,
      dot7 (Grid.Compact.combineF r.sp r.wire r.μ x r.state).f lo (bitsF q 6) (pageRow p q).toList := by
  let rows := fun q => pageDot (bitsF q 6) (pageRow p q)
  unfold applyPages
  rw [cacheEq_eq]
  rw [show (fun j => p.getD (j%8192) 0) = fun j => ∑ q ∈ range 64, rows q j from funext (page_split p)]
  exact (Packed674.Compact.weighted_fuses _ _ _ _ lo (eqAtFB lo.tail) rows).trans
    (sum_congr rfl fun q _ => Packed674.Compact.weighted_eq x _ _ _ _ lo _ _ hb ht hl (bitsF_length q 6))

def fastProject (r : Packed674.Compact.Result) (eq : Equation) : FE2 :=
  let ws := eq.alphas.toList
  let low := [dualCoordinates.1,dualCoordinates.2.1] ++ (ws.drop 4).take 6
  BEEP.sumFour (fun k => twist ((4-k)%4)
    (applyPages r (low.map (twist k)) (routedPages ws eq.poly k))) eq.lambda dualCoordinates.2.2

end Packed674.Columns14

end

/-! ## PageSum -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem page_sum (f : List FE2 → FE2) (lo : List FE2) (p : Array FE2) :
    ∑ q ∈ range 64, dot7 f lo (bitsF q 6) (pageRow p q).toList =
    ∑ j ∈ range 8192, f (lo ++ bitsF j 13) * p.getD j 0 := by
  rw [show 8192 = 128*64 by decide,sum_range_mulW]
  refine sum_congr rfl fun q _ => ?_
  rw [dot7,sumR_eq_sum']
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [sparse_cube_bits,sparse_bits (j+128*q) 7 6,
    show (j+128*q)/2^7=q by omega,show (bitsF (j+128*q) 7 : List FE2) = bitsF j 7 from sparse_shift 7 j q,List.append_assoc]
  simp only [pageRow,List.getD_eq_getElem?_getD,Array.getElem?_toList,
    Array.getElem?_ofFn,dite_eq_left h,Option.getD_some]

theorem applyPages_sum (x : Hdr) (r : Packed674.Compact.Result) (lo : List FE2) (p : Array FE2)
    (hb : r.sp.1.point.length = 15) (ht : r.sp.2.point.length = 15) (hl : lo.length = 8) :
    applyPages r lo p =
      ∑ j ∈ range 8192, (r.claim x).f (lo ++ bitsF j 13) * p.getD j 0 :=
  (applyPages_eq x r lo p hb ht hl).trans (page_sum _ _ _)


open Lvm6.Ring Lvm6.Balanced LeanVM.Parameters LeanVM.Protocol.Whir BEEP Machine
noncomputable section

def cubeWeight (cl : FClaim) (i : Nat) := cl.dec.1 (boolPt 21 i)

theorem front_range (cl : FClaim) (h : Ring.Claim.Mle 21 cl.dec) (ws : List FE2)
    (len : ws.length = 21) :
    (cl.f ws).toE2 = ∑ i ∈ range (2^21), cubeWeight cl i * kernel ws i := by
  rw [front_mle cl h _ len,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [cubeWeight,frontWord,Whir.boolPt_eq,bitV,lane_bit_test]

theorem expanded_pages (x : Hdr) (r : Packed674.Compact.Result)
    (h : Ring.Claim.Mle 21 (r.claim x).dec) (lo : List FE2) (p : Array FE2)
    (hb : r.sp.1.point.length = 15) (ht : r.sp.2.point.length = 15) (hl : lo.length = 8) :
    (applyPages r lo p).toE2 =
      ∑ i ∈ range (2^21), cubeWeight (r.claim x) i * kernel lo i * (p.getD (i/256) 0).toE2 := by
  rw [applyPages_sum x r lo p hb ht hl,← coe_tE,map_sum]
  simp only [coe_tE,FE2.fe2_mul_eq,fun j => front_range _ h (lo ++ bitsF j 13) (by simp [hl,bitsF_length]),
    kernel_append,hl,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have b : i/256 < 8192 := by omega
  have eq (j : Nat) (hj : j < 8192) :
      kernel (bitsF j 13) (i/2^8) = if i/256 = j then 1 else 0 := by
    rw [kernel_eq,← toE2_eqAtF,eqAtF_bitsF_lt (m:=13) (w:=i/2^8) hj b]
    rw [show 2^8 = (256 : Nat) by decide]
    split <;> simp
  rw [sum_eq_single (i/256)]
  · rw [eq _ b,ite_eq_left rfl,mul_one]
  · intro j hj ne
    rw [eq _ (mem_range.mp hj),ite_eq_right (Ne.symm ne),mul_zero,mul_zero,zero_mul]
  · exact fun hn => absurd (mem_range.mpr b) hn

end

noncomputable section

def tailWeight (ws : List FE2) (p : Array FE2) (i : Nat) :=
  kernel (ws.drop 10) (i/256%4) * kernel (ws.take 4) (lane (i/1024)) *
    (p.getD (band (i/1024)) 0).toE2

theorem page_at (ws : List FE2) (p : Array FE2) (k : Fin 4)
    (i : Nat) (hi : i < 2^21) :
    ((routedPages ws p k.val).getD (i/256) 0).toE2 =
      restore (fun j => twists k (tailWeight ws p j)) i := by
  have b : i/256 < 8192 := by omega
  rw [Array.getD_eq_getD_getElem?,routedPages,Array.getElem?_ofFn,dite_eq_left b,
    Option.getD_some,show i/256/4=i/1024 by omega]
  have v := (valid_all ⟨i/1024,by omega⟩).2.1
  change (if SparsePages.rank (i/1024/8) < 169 then _ else _) at v

  unfold restore
  by_cases h : live i
  · rw [ite_eq_left h]
    have hl : SparsePages.rank (i/1024/8) < 169 := by rw [show i/1024/8=i/8192 by omega]; exact h
    simp only [ite_eq_left hl,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    obtain ⟨t,ht,_,_⟩ := v
    simp only [ht,Tables.eqTable_eq,cacheEq_eq,eqAtFB_eq,FE2.fe2_mul_eq,toE2_eqAtF,← kernel_eq,kernel_twist,
      tailWeight,target,Option.getD_some,show (i%1024+1024*t)/256%4=i/256%4 by omega,
      show (i%1024+1024*t)/1024=t by omega,map_mul]
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_map,Array.getD_eq_getD_getElem?]
    cases p[band t]? <;> simp [twist_spec]
  · rw [ite_eq_right h]
    have hl : ¬ SparsePages.rank (i/1024/8) < 169 := by rw [show i/1024/8=i/8192 by omega]; exact h
    rw [ite_eq_right hl] at v
    simp [v]

end

noncomputable section

def lowPoint (ws : List FE2) := [dualCoordinates.1,dualCoordinates.2.1] ++ (ws.drop 4).take 6

theorem routed_sum (x : Hdr) (r : Packed674.Compact.Result)
    (h : Ring.Claim.Mle 21 (r.claim x).dec) (ws : List FE2) (len : ws.length = 12)
    (p : Array FE2) (k : Fin 4)
    (hb : r.sp.1.point.length = 15) (ht : r.sp.2.point.length = 15) :
    (applyPages r ((lowPoint ws).map (twist k.val)) (routedPages ws p k.val)).toE2 =
      ∑ i ∈ range (2^21), cubeWeight (physical (r.claim x)) i *
        twists k (kernel (lowPoint ws) i * tailWeight ws p i) := by
  let f := fun i => cubeWeight (r.claim x) i
  let g := fun i => twists k (kernel (lowPoint ws) i * tailWeight ws p i)
  have hl : (lowPoint ws).length = 8 := by simp [lowPoint,len]
  rw [expanded_pages x r h _ _ hb ht (by rw [List.length_map,hl])]
  have hg : Supported (restore g) := fun i _ hn => by simp [restore,hn]
  refine Eq.trans ?_ ((dot (restore g) f hg).symm.trans ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [page_at ws p k i (mem_range.mp hi),kernel_twist]
    by_cases h : live i
    · have lo : target i % 2^(lowPoint ws).length = i % 2^(lowPoint ws).length := by
        rw [hl,target]; omega
      have ke : kernel (lowPoint ws) (target i) = kernel (lowPoint ws) i := by
        rw [← kernel_mod _ (target i),lo,kernel_mod]
      simp only [restore,ite_eq_left h,g,ke,map_mul,f]
      ring
    · simp [restore,h]
  · refine sum_congr rfl fun i hi => ?_
    rw [cubeWeight,physical_cube _ _ (mem_range.mp hi)]
    by_cases hu : used (i/1024)
    · obtain ⟨_,hs,he⟩ := source_spec (mem_range.mp hi) hu
      simp only [place,ite_eq_left hu,restore,ite_eq_left hs,he,f,g,cubeWeight,mul_comm]
    · simp [place,hu]

end

noncomputable section

theorem routed_kernel (ws : List FE2) (len : ws.length = 12) (p : Array FE2)
    (i : Idx) (u : Fin 4) :
    dualCoordinates.2.2.toE2 * (kernel (lowPoint ws) (layout (i,u)).val *
      tailWeight ws p (layout (i,u)).val) =
    dual u * kernel ws i.val * (p.getD (i.val/4096) 0).toE2 := by
  let a := (layout (i,u)).val
  have b : i.val < 524288 := i.isLt
  have e : a = addr (i.val%16) (i.val/16) u.val := rfl
  obtain ⟨_,ha,hl,hr⟩ := coords (i.val%16) (i.val/16) u.val (by omega) (by omega) u.isLt
  rw [← e] at ha hl hr
  have band_eq : band (a/1024) = i.val/4096 := by omega
  have split := kernel_append (ws.take 4) (ws.drop 4) i.val
  have ls : (ws.take 4).length = 4 := by simp [len]
  have lr : ((ws.drop 4).take 6).length = 6 := by simp [len]
  have lt : (ws.drop 10).length = 2 := by simp [len]
  rw [List.take_append_drop,ls] at split
  have row := kernel_append ((ws.drop 4).take 6) ((ws.drop 4).drop 6) (i.val/16)
  rw [List.take_append_drop,lr,List.drop_drop] at row
  have mod_eq (xs : List FE2) (x y : Nat) (he : x%2^xs.length = y%2^xs.length) :
      kernel xs x = kernel xs y := by rw [← kernel_mod xs x,he,kernel_mod]
  have hu := mod_eq [dualCoordinates.1,dualCoordinates.2.1] a u.val (by simp; omega)
  have hc := mod_eq ((ws.drop 4).take 6) (a/4) (i.val/16) (by rw [lr]; omega)
  have ht := mod_eq (ws.drop 10) (a/256%4) (i.val/16/2^6) (by rw [lt]; omega)
  have hw := mod_eq (ws.take 4) (i.val%16) i.val (by rw [ls]; omega)
  change dualCoordinates.2.2.toE2 * (kernel (lowPoint ws) a * tailWeight ws p a) = _
  rw [tailWeight,band_eq,hl,hw,lowPoint,kernel_append,hu,show
    2 ^ ([dualCoordinates.1,dualCoordinates.2.1].length) = (4:Nat) by rfl,hc,ht,split,
    show (2:Nat)^4=16 by decide,row,← dual_spec u]
  norm_num
  ring

end

theorem fastProject_eq (x : Hdr) (r : Packed674.Compact.Result)
    (h : Ring.Claim.Mle 21 (r.claim x).dec) (eq : Equation)
    (len : eq.alphas.toList.length = 12) (size : 97 ≤ eq.poly.size)
    (hb : r.sp.1.point.length = 15) (ht : r.sp.2.point.length = 15) :
    fastProject r eq = project14 (r.claim x) eq := by
  apply FE2.toE2_injective
  let ws := eq.alphas.toList
  let cl := r.claim x
  rw [fastProject,project14,sumFour_eq,sumFour_eq]
  refine sum_congr rfl fun k _ => congrArg (_ * ·) ?_
  rw [component14_spec _ h _ len _ size,twist_inverse]
  change dualCoordinates.2.2.toE2 * (twists k).symm
    (applyPages r ((lowPoint ws).map (twist k.val)) (routedPages ws eq.poly k.val)).toE2 = _
  rw [routed_sum x r h ws len eq.poly k hb ht,show (2:Nat)^21 = 2097152 by decide,← Fin.sum_univ_eq_sum_range,
    map_sum,mul_sum,← layout.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [column,sum_mul,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul,RingEquiv.symm_apply_apply,mul_left_comm,routed_kernel ws len eq.poly i u,
    dualWord,Equiv.symm_apply_apply,← cubeWeight]
  by_cases lt : i.val/4096 < 97
  · have hi := lt.trans_le size
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,Option.getD_some,
        highE,getElem!_pos eq.poly (i.val/4096) hi]
    ring
  · have bound : i.val < 524288 := i.isLt
    have zero : cubeWeight (physical cl) (layout (i,u)).val = 0 := by
      rw [cubeWeight,physical_cube _ _ (layout (i,u)).isLt]
      exact padding (l:=i.val%16) (r:=i.val/16) (a:=u.val) _ (by omega : i.val%16 < 16) (by omega : i.val/16 < 32768) u.isLt (by omega)
    simp [cl] at zero
    simp [zero]

end Packed674.Columns14

end

/-! ## Cache -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
open private Packed674.Unified.Terminal.Grid.Tables.lanes_eq from SparsePack023
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- The state gather uses the same twenty weights at all 150 offsets.
Return a record so Lean constructs them once before entering the lane loop. -/
def gather14 (r lo : List FE2) (ctx : DotContext) (rows : Array GatherFactor) :
    Tables.Built Pages :=
  let low := lowPair id 7 r lo
  let tail := m2B (repeated r) (ctx.low 127)
  let weights := prepareGather 20 (eqTable (r.drop 7)).read
  ⟨fun l => if l < 150 then
    m2B low (dotGFArr weights rows 0 (20*l) 20) + m2B tail (ctx.page (20*l+19))
  else stateRuns r lo ctx l⟩

theorem gather14_eq (r lo : List FE2) (ctx : DotContext) (rows : Array GatherFactor) :
    (gather14 r lo ctx rows).read = stateGather r lo ctx rows := by
  simp only [gather14,eqTable_eq,stateGather]

/-- Four consecutive pages share the tile weight, even across a gap in
the shortened layout. Factor their limb weights out of the 20-term dot. -/
def factoredGather (top : Pages) (tiles : Array GatherFactor)
    (r lo : List FE2) (ctx : DotContext) : Tables.Built Pages :=
  let p := r.drop 7
  if 2 ≤ p.length then
    let u := (eqTable (p.take 2)).read
    let v := (eqTable (p.drop 2)).read
    let common := m2B (lowPair id 7 r lo) (sumRangeFE2 4 fun j => m2B (u j) (top j))
    let weights := prepareGather 5 (fun j => m2B common (v j))
    let tail := m2B (repeated r) (ctx.low 127)
    ⟨fun l => if l < 150 then
      dotGFArr weights tiles 0 (5*l) 5 + m2B tail (ctx.page (20*l+19))
      else stateRuns r lo ctx l⟩
  else gather14 r lo ctx (prepareGather 3000 ctx.page)

theorem factored_eq (top tile : Pages) (r lo : List FE2) (ctx : DotContext)
    (support : ∀ j < 3000, ctx.page j = top (j%4) * tile (j/4)) :
    factoredGather top (prepareGather 750 tile) r lo ctx =
      gather14 r lo ctx (prepareGather 3000 ctx.page) := by
  unfold factoredGather
  dsimp only
  split
  · rename_i hp
    simp only [eqTable_eq,cacheEq_eq,gather14]
    congr 1
    funext l
    split
    · rename_i hl
      congr 1
      rw [gather_sum _ _ _ _ _ _ _ (by decide) (by omega),m2B_mul,
        gather_sum _ _ _ _ _ _ _ (by decide) (by omega),
        show 20 = 4*5 by decide, sum_range_mulW,m2B_mul (lowPair id 7 r lo),mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      simp only [m2B_mul,sumRangeFE2_eq,Nat.zero_add,mul_sum,sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      let p := r.drop 7
      have ht : (p.take 2).length = 2 := by simp [Nat.min_eq_left (show 2 ≤ p.length from hp)]
      have hs (k : Nat) : eqAtFB p k = eqAtFB (p.take 2) (k%4) * eqAtFB (p.drop 2) (k/4) := by
        simp only [eqAtFB_eq]
        conv_lhs => rw [← List.take_append_drop 2 p,eqAtF_append,eqAtF_mod (p.take 2),ht]
        rfl
      rw [support _ (by omega),hs,show (j+4*i)%4 = j by omega,
        show (j+4*i)/4 = i by omega,show (4*5*l+(j+4*i))%4 = j by omega,
        show (4*5*l+(j+4*i))/4 = 5*l+i by omega]
      ac_rfl
    · rfl
  · rfl

/-- A shortened tile permutation need not have the 128-page periodicity of
the original layout. Use the general state gather with the cached carry rows. -/
def endpointPrepared (g : Prepared) (col : LaneRow) (top : Bool) (r lo : List FE2) (ctx : DotContext)
    (state : Pages) (pads : Nat → Nat → FE2) (d : Carry.Shared) :=
  Tables.lanes col lo state (if top then none else
    some ((Carry.build d r lo.tail ctx g.digits).get g pads))

def endpoint14 (col : LaneRow) (top : Bool) (r lo : List FE2) (ctx : DotContext)
    (rows : Array GatherFactor) :=
  endpointPrepared (Tables.compact ctx) col top r lo ctx (gather14 r lo.tail ctx rows).read

theorem endpoint14_eq (col : LaneRow) (top : Bool) (c : KClaimF) (k : Fin 32)
    (ctx : DotContext) (lo : List FE2) (hl : ctx.low = eqAtFB lo.tail) :
    endpoint14 col top (coeffRow c k) lo ctx (prepPages ctx).rows
      (padRows ctx).read (Carry.shared ctx) = physicalPages col.read top c k (prepPages ctx) lo := by
  have he (r : List FE2) : inputPages r (Tables.compact ctx) = inputPages r (prepPages ctx) := rfl
  cases top <;> simp only [endpoint14,endpointPrepared,gather14_eq,Tables.input_eq _ _ _ hl,he,Packed674.Unified.Terminal.Grid.Tables.lanes_eq,physicalPages,scaleRuns] <;> rfl

def cachedPages (r : Packed674.Compact.Result) (cols : LaneColumns)
    (lo : List FE2) (p : Array FE2) : FE2 :=
  let ctx : DotContext := ⟨(eqTable lo.tail).read,fun j => p.getD (j%8192) 0⟩
  let rows := prepareGather 3000 ctx.page
  let pads := (padRows ctx).read
  let d := Carry.shared ctx
  (∑ k : Fin 32,
    let run := fun col top c =>
      endpoint14 col top (coeffRow c k) lo ctx rows pads d
    r.state.weights k * (run (cols k).1 false r.sp.1 +
      invFrobFE2 k.val r.μ * run (cols k).2 true r.sp.2 +
      invFrobFE2 k.val (r.μ*r.μ) * planePages r.wire.ry k ctx.page lo)) +
    Tables.scalar r.wire ctx lo

theorem cachedPages_eq (r : Packed674.Compact.Result) (cols : LaneColumns)
    (hc : laneView cols = bank r.sp) (lo : List FE2) (p : Array FE2) :
    cachedPages r cols lo p = applyPages r lo p := by
  let ctx : DotContext := ⟨(eqTable lo.tail).read,fun j => p.getD (j%8192) 0⟩
  have hl : ctx.low = eqAtFB lo.tail := by simp [ctx,eqTable_eq,cacheEq_eq]
  have hr : prepareGather 3000 ctx.page = (prepPages ctx).rows := rfl
  unfold cachedPages
  dsimp only
  rw [hr,Tables.scalar_eq _ ctx lo hl]
  have he (col : LaneRow) (top : Bool) (c : KClaimF) (k : Fin 32) := endpoint14_eq col top c k ctx lo hl
  simp only [ applyPages,Packed674.Compact.weighted,Array.getElem_ofFn,← hc,partPages,laneView]
  simp only [ctx,eqTable_eq] at he ⊢
  simp only [he]
  rfl

open private Packed674.Unified.Terminal.Grid.Tables.Carry.planeDot_eq
  Packed674.Unified.Terminal.Grid.Tables.orbitPair from SparsePack023

/-- Cache the 32 conjugates once across all four tower components.
Build both endpoint closures before calling lanes. Returning the pair
keeps the weight tables outside the loop over 150 page offsets. -/
def runTables (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ctx : DotContext) (make : List FE2 → List FE2 → Pages × Pages) : FE2 :=
  let pads := (padRows ctx).read
  let d := Carry.shared ctx
  let g := Tables.compact ctx
  (∑ k : Fin 32,
    let term := t.rows[k.val]'(by rw [t.size]; exact k.isLt)
    let x := term.2
    let plane := m2B (m2B (digitPair 8 x.planePoint lo) x.fixed)
      (dotGFArr x.weights d.plane 0 0 64)
    let states := make x.bottom.point x.top.point
    term.1 * (endpointPrepared g x.cols.1 false x.bottom.point lo ctx states.1 pads d +
      x.a * endpointPrepared g x.cols.2 true x.top.point lo ctx states.2 pads d + x.c * plane)) +
    Tables.scalar r.wire ctx lo

def tablePages (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (p : Array FE2) : FE2 :=
  let ctx : DotContext := ⟨(eqTable lo.tail).read,fun j => p.getD (j%8192) 0⟩
  let rows := prepareGather 3000 ctx.page
  runTables r t lo ctx fun u v =>
    ((gather14 u lo.tail ctx rows).read, (gather14 v lo.tail ctx rows).read)

theorem tablePages_eq (r : Packed674.Compact.Result) (cols : LaneColumns)
    (lo : List FE2) (p : Array FE2) :
    tablePages r (Tables.cachedBuild r.sp r.wire r.μ r.state.weights cols) lo p =
      cachedPages r cols lo p := by
  simp only [tablePages,runTables,endpoint14,Tables.cachedBuild_eq,Tables.build,Array.getElem_ofFn,
    Tables.makePart,Tables.endpoint,Packed674.Unified.Terminal.Grid.Tables.Carry.planeDot_eq,digitPair_eq,Packed674.Unified.Terminal.Grid.Tables.orbitPair,
    cachedPages,planePages]

/-- The tile permutation depends only on the witness layout. -/
def routes : Array (Option Nat) := Array.ofFn fun i : Fin 2048 => forward i.val

set_option maxRecDepth 512
def tileWeightAt (routing : Array (Option Nat)) (ls : Pages) (vals : Array FE2) (j : Nat) :=
  match routing.getD j none with
  | none => 0
  | some t => ls (lane t) * vals.getD (band t) 0

def routeArrayAt (routing : Array (Option Nat)) (ls top : Pages) (vals : Array FE2) : Array FE2 :=
  Array.ofFn fun j : Fin 8192 =>
    match routing.getD (j.val / 4) none with
    | none => 0
    | some t => top (j.val % 4) * ls (lane t) * vals.getD (band t) 0

def routeArray := routeArrayAt routes
def tileWeight := tileWeightAt routes

def fastRoutes (ws : List FE2) (poly : Array FE2) (k : Nat) :=
  routeArray (eqTable ((ws.take 4).map (twist k))).read
    (eqTable ((ws.drop 10).map (twist k))).read (poly.map (twist k))

theorem fastRoutes_def (ws : List FE2) (poly : Array FE2) (k : Nat) : fastRoutes ws poly k =
  routeArray (eqTable ((ws.take 4).map (twist k))).read
    (eqTable ((ws.drop 10).map (twist k))).read (poly.map (twist k)) := rfl

theorem fastRoutes_eq (ws : List FE2) (poly : Array FE2) (k : Nat) :
    fastRoutes ws poly k = routedPages ws poly k := by
  unfold fastRoutes routeArray routeArrayAt routedPages
  refine congrArg (fun f : Fin 8192 → FE2 => Array.ofFn f) ?_
  funext j
  have h : j.val / 4 < 2048 := by omega
  rw [routes,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left h,Option.getD_some]

private theorem readPage {n : Nat} (f : Fin n → FE2) (j : Nat) (h : j < n) :
    (Array.ofFn f).getD (j%n) 0 = f ⟨j,h⟩ := by
  rw [Nat.mod_eq_of_lt h,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left h,
    Option.getD_some]

def factorWith (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2) : FE2 :=
  let ctx : DotContext := ⟨(eqTable lo.tail).read,fun j => p.getD (j%8192) 0⟩
  let tiles := prepareGather 750 (tileWeight ls vals)
  runTables r t lo ctx fun u v =>
    ((factoredGather top tiles u lo.tail ctx).read, (factoredGather top tiles v lo.tail ctx).read)

/-- Cache the 64 lane/limb products once for the 8,192 routed pages.
The fallback makes the identity independent of the routing table. -/
def routedProducts (routing : Array (Option Nat)) (ls top : Pages) (vals : Array FE2) : Array FE2 :=
  let bank := Array.ofFn fun i : Fin 64 => m2B (top (i.val % 4)) (ls (i.val / 4))
  Array.ofFn fun j : Fin 8192 =>
    match routing.getD (j.val / 4) none with
    | none => 0
    | some t =>
      let k := 4 * lane t + j.val % 4
      let w := if k < 64 then bank.getD k 0 else m2B (top (j.val % 4)) (ls (lane t))
      m2B w (vals.getD (band t) 0)

theorem routedProducts_eq (routing : Array (Option Nat)) (ls top : Pages) (vals : Array FE2) :
    routedProducts routing ls top vals = routeArrayAt routing ls top vals := by
  unfold routedProducts routeArrayAt
  refine congrArg (fun f : Fin 8192 → FE2 => Array.ofFn f) ?_
  funext j
  split
  · rfl
  · rename_i t _
    dsimp only
    rw [m2B_mul]
    split
    · rename_i h
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h,
          Option.getD_some, m2B_mul]
      simp only [show (4 * lane t + j.val % 4) % 4 = j.val % 4 by omega,
        show (4 * lane t + j.val % 4) / 4 = lane t by omega]
    · rw [m2B_mul]

def factorTables (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals : Array FE2) : FE2 :=
  factorWith r t lo ls top vals (routedProducts routes ls top vals)

set_option maxHeartbeats 85000
private theorem factorWith_eq (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2)
    (sup : ∀ j < 3000, p.getD (j%8192) 0 = top (j%4) * tileWeight ls vals (j/4)) :
    factorWith r t lo ls top vals p = tablePages r t lo p := by
  let ctx : DotContext := ⟨(eqTable lo.tail).read, fun j => p.getD (j%8192) 0⟩
  unfold factorWith tablePages
  refine congrArg (runTables r t lo ctx) ?_
  funext u v
  exact congrArg₂ (fun a b : Built Pages => (a.read,b.read))
    (factored_eq top (tileWeight ls vals) u lo.tail ctx sup)
    (factored_eq top (tileWeight ls vals) v lo.tail ctx sup)

private theorem supportAt (routing : Array (Option Nat)) (ls top : Pages) (vals : Array FE2)
    (j : Nat) (hj : j < 3000) :
    (routeArrayAt routing ls top vals).getD (j%8192) 0 =
      top (j%4) * tileWeightAt routing ls vals (j/4) := by
  unfold routeArrayAt tileWeightAt
  rw [readPage _ _ (by omega)]
  dsimp only
  split <;> simp only [mul_zero,mul_assoc]

theorem factorTables_eq (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals : Array FE2) :
    factorTables r t lo ls top vals = tablePages r t lo (routeArray ls top vals) := by
  unfold factorTables
  rw [routedProducts_eq]
  refine factorWith_eq r t lo ls top vals (routeArray ls top vals) ?_
  exact supportAt routes ls top vals

def cachedProject (r : Packed674.Compact.Result) (eq : Equation) : FE2 :=
  let ws := eq.alphas.toList
  let cols := lookupBank (materializeBank r.sp)
  let ready := Tables.cachedBuild r.sp r.wire r.μ r.state.weights cols
  BEEP.sumFour (fun k => twist ((4-k)%4)
    (factorTables r ready ((lowPoint ws).map (twist k))
      (eqTable ((ws.take 4).map (twist k))).read
      (eqTable ((ws.drop 10).map (twist k))).read (eq.poly.map (twist k))))
    eq.lambda dualCoordinates.2.2

theorem cachedProject_eq (r : Packed674.Compact.Result) (eq : Equation) :
    cachedProject r eq = fastProject r eq := by
  simp only [cachedProject,factorTables_eq,← fastRoutes_def,fastRoutes_eq,tablePages_eq,cachedPages_eq _ _ (lookupBank_eq r.sp),fastProject,lowPoint]

end Packed674.Columns14

end
