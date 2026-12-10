import LvmLog
import TruncatedDigest

set_option autoImplicit false
set_option maxRecDepth 1500

namespace Multiproof.TruncatedMerkle

open RecursionFast
open Lvm.FS (win)
open scoped NNReal

/-- Use one decision procedure for the abstract and concrete counting lemmas. -/
noncomputable def satisfying {A : Type} [Fintype A] (p : A → Prop) : Finset A :=
  @Finset.filter A p (fun a => Classical.propDecidable (p a)) Finset.univ

@[simp] theorem mem_satisfying {A : Type} [Fintype A] (p : A → Prop) (a : A) :
    a ∈ satisfying p ↔ p a := by
  simp [satisfying]

open Classical in
theorem card_fiber_le {A B C : Type} [Fintype A] [Fintype C]
    (project : A → B) (tail : A → C) (target : B)
    (full : ∀ a b, project a = project b → tail a = tail b → a = b) :
    (satisfying fun a => project a = target).card ≤ Fintype.card C := by
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn tail (fun _ _ => Finset.mem_univ _)
  intro a ha b hb h
  exact full a b ((mem_satisfying _ _ |>.mp ha).trans (mem_satisfying _ _ |>.mp hb).symm) h

theorem card_trailing_bits : Fintype.card ((Fin 3 → Fin 256) × Fin 8) = 2 ^ 27 := by
  simp

attribute [local irreducible] Finset.univ

open Classical in
theorem card_trim_fiber (target : Digest) :
    (satisfying fun a : Digest => trimDigest a = target).card ≤ 2 ^ 27 := by
  exact (card_fiber_le (A := Digest) (B := Digest) (C := (Fin 3 → Fin 256) × Fin 8)
    trimDigest trailingBits target (fun _ _ => restore_injective)).trans card_trailing_bits.le

open Classical in
theorem card_project_fiber (q : ByteArray) (target : Digest) :
    (satisfying fun a : Digest => projectAnswer q a = target).card ≤ 2 ^ 27 :=
  card_trim_fiber target

open Classical in
/-- A projected preimage is referenced only as one of the children of a
64-byte query. Clear the cap tag along with the other three high bytes. -/
noncomputable def referenced (q : ByteArray) : Finset Digest :=
  if q.size = 64 then {trimDigest (win q 0),trimDigest (win q 32)} else ∅

theorem card_referenced (q : ByteArray) : (referenced q).card ≤ 2 := by
  classical
  unfold referenced
  split
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

open Classical in
noncomputable def exposed (L : Log) (q : ByteArray) : Finset Digest :=
  ((L.map fun e => projectAnswer e.1 e.2).toFinset ∪
    L.toFinset.biUnion fun e => referenced e.1) ∪ referenced q

theorem card_exposed (L : Log) (q : ByteArray) :
    (exposed L q).card ≤ L.length + (L.length + 1) * 2 := by
  classical
  have ans : ((L.map fun e => projectAnswer e.1 e.2).toFinset).card ≤ L.length :=
    (List.toFinset_card_le _).trans (by simp)
  have refs : (L.toFinset.biUnion fun e => referenced e.1).card ≤ L.length*2 :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_referenced e.1).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le L))
  have union := Finset.card_union_le ((L.map fun e => projectAnswer e.1 e.2).toFinset)
    (L.toFinset.biUnion fun e => referenced e.1)
  have final := Finset.card_union_le
    ((L.map fun e => projectAnswer e.1 e.2).toFinset ∪ L.toFinset.biUnion fun e => referenced e.1)
    (referenced q)
  unfold exposed
  have own := card_referenced q
  omega

open Classical in
theorem card_filter_mem_le {A B : Type} [Fintype A] (project : A → B)
    (values : Finset B) (k : Nat)
    (arity : ∀ b, (satisfying fun a => project a = b).card ≤ k) :
    (satisfying fun a => project a ∈ values).card ≤ values.card*k := by
  let hits := values.biUnion (fun v => satisfying fun a => project a = v)
  have incl : (satisfying fun a => project a ∈ values) ⊆ hits := by
    intro a ha
    apply Finset.mem_biUnion.mpr
    have h : project a ∈ values := (mem_satisfying (fun x : A => project x ∈ values) a).mp ha
    exact ⟨project a,h,by simp⟩
  exact (Finset.card_le_card incl).trans (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => arity v)

open Classical in
theorem card_projected_exposures (L : Log) (q : ByteArray) (hlen : L.length < logCap) :
    (satisfying fun a : Digest => projectAnswer q a ∈ exposed L q).card ≤ 3 * 2^123 := by
  have cap : (exposed L q).card ≤ 3 * 2^96 := by
    have := card_exposed L q
    unfold logCap at hlen
    omega
  calc
    _ ≤ (exposed L q).card * 2^27 :=
      card_filter_mem_le (A := Digest) (B := Digest) (projectAnswer q) (exposed L q)
        (2^27) (card_project_fiber q)
    _ ≤ 3 * 2^123 := by
      calc
        _ ≤ 3 * 2^96 * 2^27 := Nat.mul_le_mul_right _ cap
        _ = _ := by norm_num

theorem projection_debt : ((3 * 2^123 : Nat) : ℝ≥0) / 2^256 = 3 * (2 : ℝ≥0)⁻¹ ^ 133 := by
  norm_num

end Multiproof.TruncatedMerkle
