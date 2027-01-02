import FrontSpec76
import TypedView76
namespace Trial.Entry.Capture.Product
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Packed674.Shared
open Packed674 Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
open Packed674.Unified.Terminal.Placement (committed moved bits isBit page)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
noncomputable section
theorem read (q : Idx → E2) (f : ByteArray) (i : Nat) (hi : i < 17*16384) :
    view q f i = LinkFold.inputWords q i := by
  have hn : ¬isBit i := by unfold isBit page; omega
  have hm : moved i = some (393216+i) := by
    unfold moved
    rw [ite_eq_left (show i < 17*page from hi)]
    rfl
  rw [view_committed q f i (by omega),Unified.Terminal.Placement.committed,bits,ite_eq_right hn,add_zero,hm]
  rfl
theorem transfer (q : Idx → E2) (f : ByteArray)
    (sat : ∀ r ∈ physical, satisfied (view q f) (DynamicMatrix.translate r)) :
    ∀ r ∈ physical, satisfied (LinkFold.inputWords q) (DynamicMatrix.translate r) := by
  intro r hr
  have ok := List.all_eq_true.mp physical_check.2 r hr
  simp [inside,accStart] at ok
  have pair (i : Nat) (h : i+1 < 17*16384) :
      pairAt (view q f) i = pairAt (LinkFold.inputWords q) i := by
    simp only [pairAt,Compact.Matrix.embed,read q f i (by omega),read q f _ h]
  specialize sat r hr
  simp only [satisfied,DynamicMatrix.translate,accStart] at sat ⊢
  rw [pair _ (by omega),pair _ (by omega),pair _ (by omega)] at sat
  exact sat
variable (q : Idx → E2)
    (sat : ∀ r ∈ physical, satisfied (LinkFold.inputWords q) (DynamicMatrix.translate r))
include sat
local notation "z" => (stack q ∘ moved76)
theorem block (d : Block) (hd : d ∈ blocks.toList) (p : List E2) (hp : p.length = d.width) :
    tensor (readCell (pairAt z) d) [] p = factor (pointOf z d) [] p := by
  have h := LinkFold.block_group _ sat d hd [] p hp.symm.le
  rw [LinkFold.input_eq,PrivateGrid.blockValue,List.take_of_length_le hp.le,
      tensor_dot _ _ _ ((point_size z d).trans hp.symm)] at h
  exact h.trans (coords_prod _ _ _)
theorem valid_phase (ds : List Block) (members : ∀ d ∈ ds, d ∈ blocks.toList)
    (p : List E2) (h : p.length = (ds.flatMap (pointOf z)).length) :
    tensor (masks z ds) [] p = factor (ds.flatMap (pointOf z)) [] p := by
  induction ds generalizing p with
  | nil =>
    have : p = [] := List.eq_nil_of_length_eq_zero h
    simp [this,Algebra.tensor,Algebra.factor,masks]
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,point_size] at h
    have e : (p.take d.width).length = d.width := by simp [h]
    have t := tensor_join (p.take d.width) (p.drop d.width) []
      (readCell (pairAt z) d) (masks z ds)
    rw [e,List.take_append_drop,List.drop_nil] at t
    have f := factor_append (pointOf z d) (ds.flatMap (pointOf z)) (p.take d.width)
      (p.drop d.width) (e.trans (point_size z d).symm)
    rw [List.take_append_drop] at f
    rw [masks,t,List.flatMap_cons,f,block q sat d (members d List.mem_cons_self) _ e,
      ih (fun s hs => members s (List.mem_cons_of_mem _ hs)) _ (by rw [List.length_drop]; omega)]
theorem genuine (F : List E2 → E2) (hF : Linear F) :
    functional 23 (masks z leftBlocks)
      (fun r => functional 21 (masks z rightBlocks) (fun u => F (r++u))) =
      F (blocks.toList.flatMap (pointOf z)) := by
  have l := valid_phase q sat leftBlocks (fun _ h => List.mem_of_mem_take h)
  have r := valid_phase q sat rightBlocks (fun _ h => List.mem_of_mem_drop h)
  have e := functional_exact _ _ l _ (conditional_linear F hF (masks z rightBlocks) 21)
  rw [flat_size,phase_sizes.1] at e
  rw [e]
  have h : Linear (fun u => F (leftBlocks.flatMap (pointOf z) ++ u)) := by
    intro pre post
    simpa only [List.append_assoc] using hF (leftBlocks.flatMap (pointOf z) ++ pre) post
  have f := functional_exact _ _ r _ h
  rw [flat_size,phase_sizes.2,← List.flatMap_append,leftBlocks,rightBlocks,List.take_append_drop] at f
  exact f
end
end Trial.Entry.Capture.Product
