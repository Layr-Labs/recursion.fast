import SmallCapsTraceOrder
import Lvm6NodeChild

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node

def contributionSize (entry : PE6) : Nat :=
  match entry.k with
  | .q0 => 0
  | .seed => entry.len-64
  | .fs _ _ => entry.len-32
  | .leaf => entry.len
  | .node .. => 32

theorem nodeWidth_check : planP17.all (fun e => match e.k with
    | .node .. => e.len == 64
    | _ => true) = true := by decide +kernel

theorem contributionTotal : (planP17.map contributionSize).sum = 196096 := by decide +kernel

theorem contribution_bytes (tr : Trace) (i : Nat) (e : PE6)
    (size : (qOf tr i).size = e.len)
    (node : ∀ pd sh hh lvl cap, e.k = .node pd sh hh lvl cap → e.len = 64) :
    (contrib6 tr i e).length = contributionSize e := by
  have length : (bl (qOf tr i)).length = e.len := by simpa only [size_bl] using size
  rcases e with ⟨kind,len⟩
  cases kind with
  | q0 => rfl
  | seed => simpa only [contrib6, contributionSize, List.length_drop, length]
  | fs _ _ => simpa only [contrib6, contributionSize, List.length_drop, length]
  | leaf => exact length
  | node pd sh hh lvl cap =>
    have he : len = 64 := node pd sh hh lvl cap rfl
    simp only [contrib6, contributionSize]
    split <;> simp [List.length_drop, List.length_take, length, he]

theorem canonicalProofSize {tr : Trace} {c : Digest} (h : LinkOk6 P6 c tr) :
    (reassemble6 P6 tr).size = 196096 := by
  change LinkOk6 (planOf P17) c tr at h
  change (reassemble6 (planOf P17) tr).size = 196096
  rw [planOf_P17_eq] at h ⊢
  rw [reassemble6, size_mk, bodyTo, List.length_flatMap, ← contributionTotal]
  apply congrArg List.sum
  have entries : (List.range planP17.length).map (fun i => planP17.getD i default) = planP17 := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₂]
  conv_rhs => rw [← entries, List.map_map]
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  have good := h.2 i (by rwa [h.1])
  have mem : planP17.getD i default ∈ planP17 := by
    rw [List.getD_eq_getElem _ _ bound]
    exact List.getElem_mem bound
  have checked := List.all_eq_true.mp nodeWidth_check _ mem
  apply contribution_bytes tr i _ good.1
  intro pd sh ht lvl cap node
  simpa only [node, beq_iff_eq] using checked

end Multiproof.SmallCaps
