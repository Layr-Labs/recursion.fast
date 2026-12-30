import SparsePack021

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

theorem sparse_cube_bits : ∀ (k j : Nat), cubePtF k j = (bitsF j k : List FE2)
  | 0, _ => rfl
  | k+1, j => by
    rw [cubePtF,List.ofFn_succ,bitsF]
    congr 1
    · simp only [Fin.val_zero,Nat.testBit_zero]
      by_cases h : j%2 = 1 <;> simp [h]
    · rw [← sparse_cube_bits k (j/2),cubePtF]
      refine congrArg List.ofFn (funext fun i => ?_)
      simp only [Fin.val_succ,Nat.testBit_succ]

namespace Remap
variable (dst : Nat → Nat)

def weight (f : List FE2 → FE2) (p : List FE2) :=
  ∑ d ∈ range 256, eqAtFB (p.drop 13) (dst d) * f (p.take 13 ++ bitsF d 8)

def sparsePage (hi : List FE2) (vs : Array FE2) (j : Nat) :=
  pageDot hi vs (SparsePages.move dst 32 (j%8192))

def sparseRow (hi : List FE2) (vs : Array FE2) (q : Nat) :=
  Array.ofFn fun j : Fin 128 => sparsePage dst hi vs (j.val+128*q)

theorem sparseRow_get (hi : List FE2) (vs : Array FE2) (q j : Nat) (hj : j < 128) :
    (sparseRow dst hi vs q).toList.getD j 0 = sparsePage dst hi vs (j+128*q) := by
  simp only [sparseRow,List.getD_eq_getElem?_getD,Array.getElem?_toList,
    Array.getElem?_ofFn,dite_eq_left hj,Option.getD_some]

private theorem atPage (hi : List FE2) (vs : Array FE2) (d u : Nat) (hd : d < 256) (hu : u < 32) :
    sparsePage dst hi vs (u+32*d) =
    eqAtFB hi (dst d/4) * vs.getD (u+32*(dst d%4)) 0 := by
  rw [sparsePage,Nat.mod_eq_of_lt (by omega),SparsePages.move,
    show (u+32*d)/32=d by omega,show (u+32*d)%32=u by omega,pageDot,
    show (dst d*32+u)/128=dst d/4 by omega,
    show (dst d*32+u)%128=u+32*(dst d%4) by omega]

private theorem digit (i j : Nat) (hi : i < 32) :
    (bitsF (i+32*j) 7 : List FE2) = bitsF i 5 ++ bitsF j 2 := by
  rw [sparse_bits _ 5 2,show (i+32*j)/2^5=j by omega]
  exact congrArg (· ++ _) (sparse_shift 5 i j)

private theorem fiber (f : List FE2 → FE2) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (u d : Nat) (hu : u < 32) (hd : d < 256) :
    (∑ t ∈ range 4,
      let p := lo ++ bitsF (u+32*t) 7 ++ hi
      eqAtFB (p.drop 13) (dst d) * f (p.take 13 ++ bitsF d 8) *
        vs.toList.getD (u+32*t) 0) =
      f (lo ++ bitsF u 5 ++ bitsF d 8) * sparsePage dst hi vs (u+32*d) := by
  let a := dst d
  have ha : a%4 < 4 := Nat.mod_lt _ (by decide)
  have he (t : Nat) (ht : t < 4) :
      eqAtFB ((lo ++ bitsF (u+32*t) 7 ++ hi).drop 13) a =
        (if a%4=t then 1 else 0)*eqAtFB hi (a/4) := by
    have hl : (lo ++ bitsF u 5).length = 13 := by simp [bitsF_length,hlo]
    rw [digit _ _ hu,← List.append_assoc,List.append_assoc _ (bitsF t 2),
      List.drop_left' hl,eqAtFB_eq,eqAtF_append,eqAtF_mod (bitsF t 2) a,bitsF_length,
      eqAtFB_eq]
    exact congrArg (· * _) (eqAtF_bitsF_lt (m:=2) ht ha)
  have htake (t : Nat) : (lo ++ bitsF (u+32*t) 7 ++ hi).take 13 = lo ++ bitsF u 5 := by
    rw [digit _ _ hu,← List.append_assoc,List.append_assoc _ (bitsF t 2),
      List.take_left' (show (lo ++ bitsF u 5).length = 13 by simp [bitsF_length,hlo])]
  dsimp only
  rw [sum_eq_single (a%4)]
  · rw [he _ ha,ite_eq_left rfl,one_mul,htake,atPage dst _ _ _ _ hd hu]
    simp only [List.getD_eq_getElem?_getD,Array.getElem?_toList,Array.getD_eq_getD_getElem?,a]
    ac_rfl
  · intro j hj hn
    rw [he _ (mem_range.mp hj),ite_eq_right (Ne.symm hn),zero_mul,zero_mul,zero_mul]
  · exact fun hn => absurd (mem_range.mpr ha) hn

theorem sparse_projection (f : List FE2 → FE2) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) :
    dot7 (weight dst f) lo hi vs.toList =
      ∑ q ∈ range 64, dot7 f lo (bitsF q 6) (sparseRow dst hi vs q).toList := by
  simp only [dot7,sumR_eq_sum',weight,sparse_cube_bits,sum_mul]
  rw [show 128 = 32*4 by decide,sum_range_mulW,sum_comm]
  have h (u : Nat) (hu : u < 32) :
      ∑ t ∈ range 4, ∑ d ∈ range 256,
        eqAtFB ((lo ++ bitsF (u+32*t) 7 ++ hi).drop 13) (dst d) *
          f ((lo ++ bitsF (u+32*t) 7 ++ hi).take 13 ++ bitsF d 8) * vs.toList.getD (u+32*t) 0 =
      ∑ d ∈ range 256, f (lo ++ bitsF u 5 ++ bitsF d 8) * sparsePage dst hi vs (u+32*d) := by
    rw [sum_comm]
    exact sum_congr rfl fun d hd => fiber dst f lo hi vs hlo u d hu (mem_range.mp hd)
  rw [sum_congr rfl (fun u hu => h u (mem_range.mp hu)),sum_comm,show 256 = 4*64 by decide,sum_range_mulW]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_range_mulW]
  refine sum_congr rfl fun t ht => sum_congr rfl fun u hu => ?_
  have h1 := mem_range.mp ht
  have h2 := mem_range.mp hu
  rw [digit u t h2,sparse_bits (t+4*q) 2 6,show (t+4*q)/2^2=q by omega,
    show (bitsF (t+4*q) 2 : List FE2) = bitsF t 2 from sparse_shift 2 t q,
    sparseRow_get dst _ _ _ _ (by omega),show u+32*t+128*q=u+32*(t+4*q) by omega]
  simp only [List.append_assoc]

theorem sparsePage_eq (hi : List FE2) (vs : Array FE2) (j : Nat) :
    sparsePage dst hi vs j =
      ∑ q ∈ range 64, pageDot (bitsF q 6) (sparseRow dst hi vs q) j := by
  let k := j/128%64
  have hk : k < 64 := Nat.mod_lt _ (by decide)
  have he (q : Nat) (hq : q < 64) :
      eqAtFB (bitsF q 6) (j/128) = if k=q then 1 else 0 := by
    rw [eqAtFB_eq,eqAtF_mod (bitsF q 6) (j/128),bitsF_length]
    exact eqAtF_bitsF_lt hq hk (m:=6)
  simp only [pageDot]
  rw [sum_eq_single k]
  · rw [he _ hk,ite_eq_left rfl,one_mul]
    have h := sparseRow_get dst hi vs k (j%128) (Nat.mod_lt _ (by decide))
    simp only [List.getD_eq_getElem?_getD,Array.getElem?_toList] at h
    rw [Array.getD_eq_getD_getElem?,h,show j%128+128*k=j%8192 by unfold k; omega]
    simp only [sparsePage,Nat.mod_mod]
  · intro q hq hn
    rw [he _ (mem_range.mp hq),ite_eq_right (Ne.symm hn),zero_mul]
  · exact fun hn => absurd (mem_range.mpr hk) hn

end Remap

def sparsePage (hi : List FE2) (vs : Array FE2) (j : Nat) :=
  pageDot hi vs (SparsePages.move SparsePages.dst 32 (j%8192))
end Packed674.Unified.Terminal.Grid
