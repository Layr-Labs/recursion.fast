import Scalar76
namespace Trial.Entry.Capture.Sponge
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.Tower32 Finset Packed674 Packed674.Columns14.Internal
open Packed674.Unified.Terminal.Placement (trY sigY xsY ysY mdY)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section
def apart (a b : Span) := a.src+a.count ≤ b.src ∨ b.src+b.count ≤ a.src
instance (a b : Span) : Decidable (apart a b) := by unfold apart; infer_instance
theorem separate : spans.Pairwise apart := by decide +kernel
variable (z : Idx → E2)
theorem scalar_miss (ss : List Span) (y : Nat)
    (miss : ∀ s ∈ ss, ¬ (s.src ≤ y ∧ y < s.src+s.count)) :
    scalarView z ss y = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [scalarView,List.map_cons,List.sum_cons,window_read,
      ite_eq_right (miss _ (List.mem_cons_self ..)),zero_add]
    exact ih fun t ht => miss t (List.mem_cons_of_mem _ ht)
theorem scalar_read (ss : List Span) (ok : ss.Pairwise apart) (s : Span) (hs : s ∈ ss)
    (i : Nat) (hi : i < s.count) : scalarView z ss (s.src+i) = stack z (s.dst+i) := by
  induction ss with
  | nil => simp at hs
  | cons t ts ih =>
    obtain ⟨ht,rest⟩ := List.pairwise_cons.mp ok
    rw [scalarView,List.map_cons,List.sum_cons,window_read]
    rcases List.mem_cons.mp hs with eq|mem
    · subst t
      rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]
      have h : scalarView z ts (s.src+i) = 0 := by
        apply scalar_miss
        intro u hu
        have := ht u hu
        unfold apart at this
        omega
      exact (congrArg (stack z (s.dst+i) + ·) h).trans (add_zero _)
    · have h := ht s mem
      unfold apart at h
      rw [ite_eq_right (by omega),zero_add]
      exact ih rest mem
theorem trace_read (i : Nat) (hi : i < 34643) :
    scalarView z spans (trY+i) = stack z (950272+i) := by
  exact scalar_read z spans separate ⟨1048576,950272,34643⟩
    (List.mem_append_left _ (List.mem_append_left _ (by simp))) i hi
theorem sigma_read (i : Nat) (hi : i < 597) :
    scalarView z spans (sigY+i) = stack z (950272+34643+i) := by
  exact scalar_read z spans separate ⟨1114112,950272+34643,597⟩
    (List.mem_append_left _ (List.mem_append_left _ (by simp))) i hi
theorem x_read (r l : Nat) (hr : r < 449) (hl : l < 17) :
    scalarView z spans (xsY+512*l+(60+r)) = stack z (1015868+512*l+r) := by
  have h : (⟨xsBase+512*l+60,1015808+512*l+60,449⟩ : Span) ∈ spans :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨l,List.mem_range.mpr hl,rfl⟩))
  rw [← Nat.add_assoc,show 1015868+512*l=1015808+512*l+60 by omega]
  exact scalar_read z spans separate _ h r hr
theorem y_read (r l : Nat) (hr : r < 449) (hl : l < 4) :
    scalarView z spans (ysY+512*l+(60+r)) = stack z (cell l (2038+r)) := by
  have h : (⟨ysBase+512*l+60,cell l 2038,449⟩ : Span) ∈ spans :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,List.mem_range.mpr hl,List.mem_cons_self ..⟩)
  rw [← Nat.add_assoc,show cell l (2038+r)=cell l 2038+r by unfold cell; omega]
  exact scalar_read z spans separate _ h r hr
theorem md_read (l : Nat) (hl : l < 4) :
    scalarView z spans (mdY+l) = stack z (cell l 2037) := by
  have h : (⟨mdBase+l,cell l 2037,1⟩ : Span) ∈ spans :=
    List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨l,List.mem_range.mpr hl,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)
  exact scalar_read z spans separate _ h 0 (by decide : 0 < 1)
end
end Trial.Entry.Capture.Sponge
