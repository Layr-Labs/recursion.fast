import ColumnTiles
import SparsePack021

namespace Packed674.Columns14
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem tile_coords (l t : Nat) (hl : l < 16) (ht : t < 128) :
    tile l t < 2048 ∧ lane (tile l t) = l ∧ band (tile l t) = t := by
  have table : ∀ a : Fin 16, ∀ b : Fin 128, tile a.val b.val < 2048 ∧
      lane (tile a.val b.val) = a.val ∧ band (tile a.val b.val) = b.val := by decide +kernel
  exact table ⟨l,hl⟩ ⟨t,ht⟩

theorem coords_tile (j : Nat) (hj : j < 2048) :
    lane j < 16 ∧ band j < 128 ∧ tile (lane j) (band j) = j := by
  have table : (List.range 2048).all (fun i =>
      decide (lane i < 16 ∧ band i < 128 ∧ tile (lane i) (band i) = i)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table j (List.mem_range.mpr hj))

/-- Address of limb a in the coefficient at row r of column l. -/
def addr (l r a : Nat) := a + 4*(r%256) + 1024*tile l (r/256)

theorem coords (l r a : Nat) (hl : l < 16) (hr : r < 32768) (ha : a < 4) :
    addr l r a < 2^21 ∧ addr l r a % 4 = a ∧ lane (addr l r a / 1024) = l ∧
    256 * band (addr l r a / 1024) + addr l r a % 1024 / 4 = r := by
  obtain ⟨hb,he,hf⟩ := tile_coords l (r/256) hl (by omega)
  unfold addr
  rw [show (a+4*(r%256)+1024*tile l (r/256))/1024 = tile l (r/256) by omega, he, hf]
  omega

theorem address_inverse {i : Nat} (hi : i < 2^21) :
    addr (lane (i/1024)) (256*band (i/1024)+i%1024/4) (i%4) = i := by
  have h := (coords_tile (i/1024) (by omega)).2.2
  unfold addr
  rw [show (256*band (i/1024)+i%1024/4)/256 = band (i/1024) by omega, h]
  omega

def live (i : Nat) := SparsePages.rank (i/8192) < 169
instance (i : Nat) : Decidable (live i) := by unfold live; infer_instance

theorem live_packed {i : Nat} (hi : i < 2^21) :
    live i ↔ SparsePages.packed (i/8192) < 157 ∨
      180 ≤ SparsePages.packed (i/8192) ∧ SparsePages.packed (i/8192) < 192 :=
  (SparsePages.pages ⟨i/8192, by omega⟩).2.2.2.2.2

def target (i : Nat) := i%1024 + 1024*((forward (i/1024)).getD 0)
def source (i : Nat) := i%1024 + 1024*((back (i/1024)).getD 0)

theorem target_spec {i : Nat} (hi : i < 2^21) (h : live i) :
    target i < 2^21 ∧ used (target i/1024) ∧ source (target i) = i := by
  have v := (valid_all ⟨i/1024,by omega⟩).2.1
  simp only [Nat.div_div_eq_div_mul, show 1024*8=8192 by decide, ite_eq_left (show SparsePages.rank (i/8192) < 169 from h),
    Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at v
  obtain ⟨j,hj,hb,he⟩ := v
  have hu : used j := by
    by_contra hn
    have hh := (valid_all ⟨j,hb⟩).2.2
    simp [hn,he] at hh
  unfold source target
  rw [hj,Option.getD_some,show (i%1024+1024*j)/1024=j by omega,he,Option.getD_some]
  exact ⟨by omega,hu,by omega⟩

theorem source_spec {i : Nat} (hi : i < 2^21) (h : used (i/1024)) :
    source i < 2^21 ∧ live (source i) ∧ target (source i) = i := by
  have v := (valid_all ⟨i/1024,by omega⟩).2.2
  simp only [ite_eq_left h,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
  obtain ⟨j,hj,hb,he⟩ := v
  have hu : SparsePages.rank (j/8) < 169 := by
    by_contra hn
    have hh := (valid_all ⟨j,hb⟩).2.1
    simp [hn,he] at hh
  unfold live target source
  rw [hj,Option.getD_some,show (i%1024+1024*j)/1024=j by omega,he,Option.getD_some,
    show (i%1024+1024*j)/8192=j/8 by omega]
  exact ⟨by omega,hu,by omega⟩

variable {F : Type} [Zero F]
def place (f : Nat → F) (i : Nat) := if used (i/1024) then f (source i) else 0
def restore (f : Nat → F) (i : Nat) := if live i then f (target i) else 0
def Supported (f : Nat → F) := ∀ i < 2^21, ¬live i → f i = 0

theorem restore_place (f : Nat → F) (hf : Supported f) {i : Nat} (hi : i < 2^21) :
    restore (place f) i = f i := by
  by_cases h : live i
  · obtain ⟨_,hu,he⟩ := target_spec hi h
    simp [restore, place, h, hu, he]
  · simp [restore,h,hf i hi h]

theorem padding (f : Nat → F) {l r a : Nat} (hl : l < 16) (hr : r < 32768) (ha : a < 4)
    (pad : 14 ≤ l ∨ 24832 ≤ r ∨ (8 ≤ l ∧ 24576 ≤ r)) :
    place f (addr l r a) = 0 := by
  obtain ⟨_,_,he,hb⟩ := coords l r a hl hr ha
  apply ite_eq_right
  unfold used
  rw [he]
  omega

theorem dot {K : Type} [CommSemiring K] (f w : Nat → K) (hf : Supported f) :
    ∑ i ∈ range (2^21), place f i * place w i = ∑ i ∈ range (2^21), f i * w i := by
  rw [← sum_subset (filter_subset (fun i => used (i/1024)) (range (2^21))) (by
        intro i hi hn; simp only [mem_filter,hi,true_and] at hn; simp [place,hn]),
      ← sum_subset (filter_subset live (range (2^21))) (f := fun i => f i*w i) (by
        intro i hi hn; simp only [mem_filter,hi,true_and] at hn; rw [hf i (mem_range.mp hi) hn,zero_mul])]
  apply sum_bij' (fun i _ => source i) (fun i _ => target i)
  all_goals intro i hi; simp only [mem_filter,mem_range] at hi ⊢
  · exact ⟨(source_spec hi.1 hi.2).1,(source_spec hi.1 hi.2).2.1⟩
  · exact ⟨(target_spec hi.1 hi.2).1,(target_spec hi.1 hi.2).2.1⟩
  · exact (source_spec hi.1 hi.2).2.2
  · exact (target_spec hi.1 hi.2).2.2
  · simp [place, hi.2]

end Packed674.Columns14
