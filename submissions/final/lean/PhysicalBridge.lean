import PhysicalRows

namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

theorem physical_group (base : List EntT) (low : ∀ e ∈ base, e.x < 524288)
    (z : Nat → K) (ok : ZeroOnF (rawDelta (table (augment base physical) z)) [] xVars)
    (b : Block) (hb : b ∈ blocks.toList) (xs : List Algebra.Coord) (hx : xs.length = b.width)
    (inputs : ∀ i, i < xs.length → pairAt z (accStart+2*(b.offset+i)) = ((xs[i]?).getD (0,0,0)).2.2) :
    ((Algebra.coefficients xs).zipWith (· * ·)
      ((List.range b.addr.size).map (Algebra.readCell (pairAt z) b))).sum = Algebra.groupEval xs := by
  refine Algebra.read_group (pairAt z) b hb xs hx inputs ?_
  intro i _ hi ne
  exact product_rows base low physical (by rw [physical_check.1]; decide) z ok
    (rowOf b i) (physical_contains b hb i hi ne)

theorem restore_wiring (cols : Columns) (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
    (Q : Program) (ly : Lay) (valid : ly.Ok Q)
    (low : ∀ e ∈ substitute cols (entsE Q ly), e.x < 524288) (z : Nat → K)
    (ok : ZeroOnF (rawDelta (table (augment (substitute cols (entsE Q ly)) physical) z)) [] xVars) :
    WiringRelE Q ly (Packed674.Compact.Matrix.restore cols (z ∘ redirect)) := by
  have original := original_rows _ low physical z ok
  apply wiringRelE_of_zeroOn Q ly valid
  rw [zeroOnF_nil] at original ⊢
  intro i hi
  have e := original i hi
  rw [rawDelta,base_table cols bound Q ly valid _ 0 i (by decide) hi,
    base_table cols bound Q ly valid _ 1 i (by decide) hi,
    base_table cols bound Q ly valid _ 2 i (by decide) hi] at e
  rw [← zeroGE_bits Q ly _ hi]
  simpa only [zeroGE,zfinE,vals3,List.getD_cons_zero,List.getD_cons_succ,mleXE_bits hi] using e

end
end Packed674.Columns14.Internal
