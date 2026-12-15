-- Machine realization of H19 descent. Derived from #140 and #229 Lvm6XInd18.
import R15Offsets
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option autoImplicit false
namespace Lvm6.X.Wide
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
open Lvm Lvm.FS
open LeanVM.Protocol.Compile (commits VerifierProgram)
theorem holdsW_rows {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {i h : ℕ}
    (hi : i < cs.length) (hc1 : (cs.getD i default).1 = h) (hz : zpH i = 0) (ho : occH i = 32)
    (hrow : ∀ p < 2 ^ h, ∀ t < occH i, rdK M (wB6 i + occH i * p + t) =
      ((cs.getD i default).2.2 p).getD (zpH i + t) 0) :
    HoldsW M (wB6 i) h (0 + 4) (H19.wordE false i (0 + 4) h (cs.take (i + 1))) := by
  intro p u
  have hu : bitsToNat u < 16 := bitsToNat_lt u
  have e : (cs.take (i + 1))[i]? = some (cs.getD i default) := by
    rw [List.getElem?_take, if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hp := p.isLt
  have a0 := hrow p hp (2 * bitsToNat u) (by rw [ho]; omega)
  have a1 := hrow p hp (2 * bitsToNat u + 1) (by rw [ho]; omega)
  rw [ho, hz] at a0 a1
  rw [Nat.zero_add (2 * bitsToNat u)] at a0
  rw [Nat.zero_add (2 * bitsToNat u + 1)] at a1
  have e16 : (2 : ℕ) ^ (0 + 4) = 16 := by norm_num
  simp only [H19.wordE, e, H19.laneRow, Bool.false_eq_true, ↓reduceIte, hc1, Nat.mod_eq_of_lt hp]
  rw [show wB6 i + 2 * (↑p * 2 ^ (0 + 4) + bitsToNat u) = wB6 i + 32 * ↑p + 2 * bitsToNat u by rw [e16]; ring,
    ← a0, ← a1, show wB6 i + 32 * ↑p + (2 * bitsToNat u + 1) = wB6 i + 32 * ↑p + 2 * bitsToNat u + 1 by omega]
  rfl

theorem frontHeap {M : Mem} {h : List Ev} {π : Proof} {L : Log}
    (hc : commits h = (List.range 4).map (capRows π L)) (hR : RowHeap M π L) (hF : FillHistory M h) :
    ∀ rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs4 sc,
      RunMid H19.mid0 (h.drop firstOpenEvent24) rs0 o0 l1 → RunMid H19.mid1 l1 rs1 o1 l2 → RunMid H19.mid2 l2 rs2 o2 l3 →
      RunFin H19.finD l3 rs4 sc →
      FrontHeap F17 M (LeanVM.Protocol.Compile.commits h) rs0 o0 rs1 o1 rs2 o2 rs4 sc := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs4 sc r0 r1 r2 r4

  obtain ⟨c0, c1, c2, c4, i0, i1, i2, s0⟩ :=
    frontSeg_of hF.1 hF.2 rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs4 sc r0 r1 r2 r4
  rw [hc]
  refine ⟨⟨rows24 0 L (cap24 π 0), capRows π L 0, rfl, ?_, fun _ _ ↦ rfl, ?_, hR 0 (by decide)⟩,
    holdsW_rows (M := M) (cs := (List.range 4).map (capRows π L)) (i := 1) (h := 16) (by simp) rfl rfl rfl (by intro p hp t ht; change _ = (rows24 1 L (cap24 π 1) p).getD (0 + t) 0; rw [Nat.zero_add]; exact hR 1 (by decide) p hp t ht),
    holdsW_rows (M := M) (cs := (List.range 4).map (capRows π L)) (i := 2) (h := 15) (by simp) rfl rfl rfl (by intro p hp t ht; change _ = (rows24 2 L (cap24 π 2) p).getD (0 + t) 0; rw [Nat.zero_add]; exact hR 2 (by decide) p hp t ht),
    holdsW_rows (M := M) (cs := (List.range 4).map (capRows π L)) (i := 3) (h := 13) (by simp) rfl rfl rfl (by intro p hp t ht; change _ = (rows24 3 L (cap24 π 3) p).getD (0 + t) 0; rw [Nat.zero_add]; exact hR 3 (by decide) p hp t ht),
    c0, c1, c2, c4, i0, i1, i2, s0⟩
  · intro p _
    simp [rows24,readPad24,readOcc24]
  · funext u p
    rfl

#print axioms holdsW_rows
#print axioms frontHeap
end Lvm6.X.Wide
