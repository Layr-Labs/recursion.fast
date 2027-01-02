import Sponge76
import LinkTarget76
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring
open Lvm6.Balanced Packed674 Packed674.BEEP Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 30000
noncomputable section
open Packed674.Columns14.Internal
namespace LinkFold
variable (z : Idx → E2) (l : Link) (rho : FE2)
def delta (l : Link) : Nat → FE2
  | 0 => 1
  | n+1 => (columns l (linkBlock n) (delta l n)).1
def row (i : Nat) :=
  let b := linkBlock i
  ((masks b).map (payload z b (columns l b (delta l i)).2)).sum
def prefixAt (n : Nat) := frame l rho ((List.range n).map linkBlock)
theorem frame_value (n : Nat) :
    let s := prefixAt l rho n
    emitted z s.1 = ((List.range n).map fun i => (rho^(i+2)).toE2 * row z l i).sum ∧
    s.2.1 = delta l n ∧ s.2.2 = rho^(n+1) := by
  induction n with
  | zero => simp [prefixAt,frame,delta,emitted]
  | succ n ih =>
    obtain ⟨eq,d,p⟩ := ih
    have e : prefixAt l rho (n+1) = step l rho (prefixAt l rho n) (linkBlock n) := by
      rw [prefixAt,frame,List.range_succ,List.map_append,List.foldl_append]
      rfl
    rw [e]
    simp only [step,d,p,append_pairs,eq,delta,← pow_succ,List.range_succ,
      List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,row,and_self]
def laneValue (i : Nat) := ofK2 (stack z (cell i 2487))
theorem lane_value (ts : Terms) (n : Nat) :
    let t := (List.range n).foldl (finish rho) (ts,rho^7)
    emitted z t.1 = emitted z ts +
      ((List.range n).map fun i => (rho^(i+8)).toE2 * laneValue z i).sum ∧ t.2 = rho^(n+7) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨eq,p⟩ := ih
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [finish,p,emit_word,eq,← pow_succ,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton,laneValue,add_assoc,and_self]
def endpoint := (delta l 6).toE2 * pairAt (stack z ∘ moved76) (accStart+88)
theorem terms_eq :
    emitted z (linkTerms l rho) =
      ((List.range 6).map fun i => (rho^(i+2)).toE2 * row z l i).sum +
      rho.toE2 * endpoint z l +
      ((List.range 4).map fun i => (rho^(i+8)).toE2 * laneValue z i).sum := by
  obtain ⟨eq,d,p⟩ := frame_value z l rho 6
  rw [normalize,link_blocks,show List.range' 0 [:4].size = List.range 4 by decide]
  dsimp only
  unfold prefixAt at eq d p
  rw [p,(lane_value z rho _ 4).1,moved_pair _ _ _ _ (by omega),eq,d,FE2.fe2_mul_eq,mul_assoc]
  rfl
end LinkFold
end
end Trial.Entry.Capture
