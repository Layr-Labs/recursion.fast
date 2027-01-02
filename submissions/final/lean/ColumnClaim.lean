import ColumnMLE
import PackedBundle0307
section
namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Finset
open Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
def physical (c : FClaim) : FClaim := ⟨eval c.f, c.v⟩
theorem physical_dec (c : FClaim) : (physical c).dec.1 = eval c.dec.1 := by
  funext p
  simp only [physical,FClaim.dec,eval,← coe_tE,map_list_sum,List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply,term,coe_tE,toE2_mul',toE2_eqAtF,
    ← List.map_drop,← List.map_take,List.map_append,map_toE2_ofE2,← Grid.cube_map,Ty.boolPt_eq_bitsF]
theorem physical_mle (c : FClaim) (h : Ring.Claim.Mle 21 c.dec) :
    Ring.Claim.Mle 21 (physical c).dec := by
  apply (multiaffine_iff_mle 21 _).mp
  apply IsMA.multiaffine
  rw [physical_dec]
  exact eval_ma (Grid.from_mle h)
theorem physical_cube (c : FClaim) (i : Nat) (hi : i < 2^21) :
    (physical c).dec.1 (boolPt 21 i) = place (fun j => c.dec.1 (boolPt 21 j)) i := by
  rw [physical_dec,eval_cube _ i hi]
theorem logical_holds (c : FClaim) (q : Stack) :
    (physical c).dec.Holds 21 q ↔ c.dec.Holds 21 (restore q) := by
  let w := fun i => c.dec.1 (boolPt 21 i)
  let f := fun i => algebraMap K E2 (restore q i)
  have hf : Supported f := by
    intro i _ h
    simp [f,restore,h]
  have termEq (i : Nat) (hi : i < 2^21) :
      (physical c).dec.1 (boolPt 21 i) * algebraMap K E2 (q i) = place f i * place w i := by
    rw [physical_cube c i hi]
    by_cases h : used (i/1024)
    · obtain ⟨_,hl,ht⟩ := source_spec hi h
      simp [place,w,f,h,restore,hl,ht,mul_comm]
    · simp [place,h]
  unfold StackClaim6.Holds
  rw [Fin.sum_univ_eq_sum_range (fun i => (physical c).dec.1 (boolPt 21 i) *
        algebraMap K E2 (q i)) (2^21),
      Fin.sum_univ_eq_sum_range (fun i => c.dec.1 (boolPt 21 i) *
        algebraMap K E2 (restore q i)) (2^21),
      sum_congr rfl (fun i h => termEq i (mem_range.mp h)),dot f w hf]
  simp only [w,f,mul_comm]
  rfl
theorem honest_holds (c : FClaim) (q : Stack) (h : Supported q) :
    (physical c).dec.Holds 21 (place q) ↔ c.dec.Holds 21 q := by
  rw [logical_holds]
  unfold StackClaim6.Holds
  simp only [restore_place q h (Fin.isLt _)]
end Packed674.Columns14
end
section
namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32 Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
def layout : Idx × Fin 4 ≃ Addr where
  toFun p := ⟨addr (p.1.val%16) (p.1.val/16) p.2.val,
    (coords _ _ _ (by omega) (by have := p.1.isLt; unfold Idx at *; omega) p.2.isLt).1⟩
  invFun i :=
    let j := i.val/1024
    have h := coords_tile j (by unfold j; have := i.isLt; unfold Addr at *; omega)
    (⟨16*(256*band j+i.val%1024/4)+lane j,by have := h.1; have := h.2.1; omega⟩,
      ⟨i.val%4,by omega⟩)
  left_inv := by
    rintro ⟨⟨i,hi⟩,⟨a,ha⟩⟩
    obtain ⟨_,h1,h2,h3⟩ := coords (i%16) (i/16) a (by omega) (by omega) ha
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [h2,h3]; omega
    · exact h1
  right_inv := by
    rintro ⟨i,hi⟩
    have h := (coords_tile (i/1024) (by omega)).1
    apply Fin.ext
    dsimp only
    rw [show (16*(256*band (i/1024)+i%1024/4)+lane (i/1024))%16=lane (i/1024) by omega,
        show (16*(256*band (i/1024)+i%1024/4)+lane (i/1024))/16=256*band (i/1024)+i%1024/4 by omega]
    exact address_inverse hi
def route (q : Stack) (i : Addr) := place q (layout (address.symm i)).val
def encode (q : Stack) : Idx → E2 := pack (route q)
def expand (z : Idx → E2) : Stack := fun i =>
  if h : i < 2097152 then decode z (address (layout.symm ⟨i,h⟩)) else 0
def recover (z : Idx → E2) : Stack := restore (expand z)
theorem low_route (q : Stack) (low : ∀ i < 2^21, q i ∈ Lvm6.Subfield32.low) (i : Addr) :
    route q i ∈ Lvm6.Subfield32.low := by
  unfold route place
  split
  · rename_i h
    exact low _ (source_spec (layout (address.symm i)).isLt h).1
  · exact zero_mem _
theorem decode_pack_low (q : Addr → K) (low : ∀ i, q i ∈ Lvm6.Subfield32.low) :
    decode (pack q) = q := by
  funext i
  obtain ⟨⟨j,a⟩,rfl⟩ := address.surjective i
  apply (algebraMap K E2).injective
  change ofK2 _ = ofK2 _
  rw [unpack (decode (pack q)) (decode_low _) j a,pack_decode,← unpack q low j a]
theorem expand_encode (q : Stack) (low : ∀ i < 2^21, q i ∈ Lvm6.Subfield32.low)
    (i : Nat) (hi : i < 2^21) : expand (encode q) i = place q i := by
  rw [expand,dite_eq_left (show i < 2097152 from hi),encode,decode_pack_low _ (low_route q low)]
  simp [route]
theorem recover_encode (q : Stack) (hs : Supported q)
    (low : ∀ i < 2^21, q i ∈ Lvm6.Subfield32.low) (i : Nat) (hi : i < 2^21) :
    recover (encode q) i = q i := by
  by_cases h : live i
  · rw [recover,restore,ite_eq_left h,expand_encode q low _ (target_spec hi h).1,
        place,ite_eq_left (target_spec hi h).2.1,(target_spec hi h).2.2]
  · simp [recover,restore,h,hs i hi h]
theorem coefficient_zero (q : Stack) (j : Idx)
    (pad : 14 ≤ j.val%16 ∨ 24832 ≤ j.val/16 ∨ (8 ≤ j.val%16 ∧ 24576 ≤ j.val/16)) :
    encode q j = 0 := by
  have hj : j.val < 524288 := j.isLt
  have hz (a : Fin 4) : route q (address (j,a)) = 0 := by
    rw [route,Equiv.symm_apply_apply]
    exact padding q (l:=j.val%16) (r:=j.val/16) (by omega) (by omega) a.isLt pad
  simp [encode,pack,hz]
abbrev Rectangle := Fin 14 → Fin 24832 → E2
def compact (q : Stack) : Rectangle :=
  fun l r => encode q ⟨16*r.val+l.val,by omega⟩
def extend (z : Rectangle) (j : Idx) :=
  if h : j.val%16 < 14 ∧ j.val/16 < 24832 then z ⟨_,h.1⟩ ⟨_,h.2⟩ else 0
theorem extend_compact (q : Stack) : extend (compact q) = encode q := by
  funext j
  unfold extend
  split
  · unfold compact
    apply congrArg (encode q)
    exact Fin.ext (by dsimp; omega)
  · exact (coefficient_zero q j (by omega)).symm
theorem compact_roundtrip (q : Stack) (hs : Supported q)
    (low : ∀ i < 2^21, q i ∈ Lvm6.Subfield32.low) (i : Nat) (hi : i < 2^21) :
    recover (extend (compact q)) i = q i := by
  rw [extend_compact,recover_encode q hs low i hi]
theorem recovered_holds (c : FClaim) (z : Rectangle) :
    (physical c).dec.Holds 21 (expand (extend z)) ↔ c.dec.Holds 21 (recover (extend z)) :=
  logical_holds c _
theorem compact_holds (c : FClaim) (q : Stack) (hs : Supported q)
    (low : ∀ i < 2^21, q i ∈ Lvm6.Subfield32.low) :
    (physical c).dec.Holds 21 (expand (extend (compact q))) ↔ c.dec.Holds 21 q := by
  rw [recovered_holds]
  unfold StackClaim6.Holds
  simp only [compact_roundtrip q hs low _ (Fin.isLt _)]
end
end Packed674.Columns14
end
