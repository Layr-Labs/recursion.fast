import BlockLayout

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
noncomputable section

theorem physical_layout :
    blocks.toList.map Block.width = widths ∧
    blocks.toList.map Block.offset = [0,8,16,23,30,37] ∧
    (∀ b ∈ blocks.toList, correct b = true) ∧
    blocks.toList.flatMap allocated = (List.range 974).map (fun i => accStart+90+2*i) := by
  simpa only [layout,funext sequential_eq,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,and_assoc]
    using layout_checked

def readCell (w : Nat → E2) (b : Block) (m : Nat) :=
  if m = 0 then 1 else w (b.addr.getD m 0)

theorem read_group (w : Nat → E2) (b : Block) (hb : b ∈ blocks.toList)
    (xs : List Coord) (hx : xs.length = b.width)
    (inputs : ∀ i, i < xs.length → w (accStart+2*(b.offset+i)) = ((xs[i]?).getD (0,0,0)).2.2)
    (rows : ∀ i, 0 < i → i < b.addr.size → rest i ≠ 0 →
      w (b.addr.getD i 0) = w (b.addr.getD (i-rest i) 0) * w (b.addr.getD (rest i) 0)) :
    ((coefficients xs).zipWith (· * ·) ((List.range b.addr.size).map (readCell w b))).sum =
      groupEval xs := by
  have hw : b.width ∈ widths := physical_layout.1 ▸ List.mem_map_of_mem hb
  have bound : xs.length ≤ 8 := by
    simp [widths] at hw
    omega
  have ok := physical_layout.2.2.1 b hb
  simp only [correct,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  have n := ok.1.1.trans (congrArg (2^·) hx.symm)
  rw [n]
  refine committed_group xs bound _ rfl ?_ ?_
  · intro i hi
    rw [readCell,ite_eq_right (by positivity : ¬ (2:Nat)^i = 0),ok.2 i (by omega),inputs i hi]
  · intro i hi lim hr
    have cap : 2^xs.length ≤ 256 := Nat.pow_le_pow_right (by decide) bound
    have lt := rest_lt i hi (by omega)
    simp only [readCell,ite_eq_right (by omega : i ≠ 0),ite_eq_right hr,
      ite_eq_right (by omega : i-rest i ≠ 0)]
    exact rows i hi (by omega) hr

end
end Packed674.Columns14.Internal.Algebra
