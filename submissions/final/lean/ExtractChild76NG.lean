import Child76Arithmetic
import SparsePack006
namespace Packed674.ExtractChild76
open Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Phases
open Trial.Entry.Child76.Refine (weight reductionsHigh programHigh)
open Trial.Ladder (initial lastStd)
open Packed674.Unified (claims slices)
open private Packed674.Unified.IsNG.bind Packed674.Unified.IsNG.toNoGrind Packed674.Unified.isNG_tree4Leaf
  Packed674.Unified.isNG_sponge4Pure Packed674.Unified.isNG_typed4Pure
  Packed674.Unified.isNG_batch Packed674.Unified.isNG_lad4PStd Packed674.Unified.isNG_sumP
  Packed674.Unified.isNG_commit4 from SparsePack006
set_option autoImplicit false
set_option maxHeartbeats 1500000
theorem reductions_noGrind (x y : Hdr4) (c0 : List StackClaim6) :
    (reductionsHigh x y c0).NoGrind := by
  refine Packed674.Unified.IsNG.toNoGrind ?_
  exact Packed674.Unified.IsNG.bind (Packed674.Unified.isNG_tree4Leaf y) fun t =>
    Packed674.Unified.IsNG.bind (Packed674.Unified.isNG_sponge4Pure true x) fun s =>
    Packed674.Unified.IsNG.bind (Packed674.Unified.isNG_typed4Pure true x) fun ty =>
    Packed674.Unified.IsNG.bind (Packed674.Unified.isNG_batch 17 (slices t s) (claims c0 t s ty)) fun cl =>
      Packed674.Unified.isNG_lad4PStd initial lastStd (fun _ _ _ => Packed674.Unified.isNG_sumP 2 _ _ 9 [] _) (weight cl) cl.2
theorem program_noGrind (x y : Hdr4) : (programHigh x y).NoGrind :=
  Lvm6.Whir.noGrind_bind (Packed674.Unified.IsNG.toNoGrind (Packed674.Unified.isNG_commit4 97)) (reductions_noGrind x y)
end Packed674.ExtractChild76
