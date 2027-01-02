import FrontSpec76
namespace Trial.Entry.Capture.LinkFold
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32
open Packed674 Packed674.Shared Packed674.Shared.PrivateGrid
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
noncomputable section
private theorem parts : part 0 3 = leftBlocks ∧ part 3 3 = rightBlocks := by
  rw [leftBlocks,rightBlocks,link_blocks]
  exact ⟨rfl,rfl⟩
private theorem joined (o : Output) (h : Shape (decodeEnd o)) :
    (decodeEnd o).groups = claims o.link 0 3 ++ claims o.link 3 3 := by
  have n : o.link.groups.length = 6 := by simpa [decodeEnd] using h.2.2.1
  have e : claims o.link 0 3 ++ claims o.link 3 3 =
      (List.range 6).map (fun i => (o.link.groups.getD i 0).toE2) := by rfl
  rw [e]
  change o.link.groups.map FE2.toE2 = _
  apply List.ext_getElem (by simp [n])
  intro i hi _
  have lt : i < o.link.groups.length := by simpa using hi
  simp [List.getElem?_eq_getElem lt]
theorem expanded (q : Idx → E2) (o : Output) (shape : Shape (decodeEnd o))
    (hg : groupsOk q o.link) :
    (decodeEnd o).groups = groupValues (decodeEnd o) (stack q ∘ moved76) ∧
    (delta o.link 6).toE2 = correction (decodeEnd o) := by
  let p := decodeEnd o
  have n : (p.point.take 23).length = sizeOfBlocks leftBlocks := by
    rw [List.length_take,phase_sizes.1,show p.point.length = 44 from shape.2.2.2.1]
    rfl
  have m : p.ry.length = sizeOfBlocks rightBlocks := shape.2.1.trans phase_sizes.2.symm
  have a := segment_eq q o.link hg 0 3 (by decide) 0 (parts.1.symm ▸ both_sequential.1)
    _ _ (n.trans (congrArg sizeOfBlocks parts.1.symm)) (left_aligned o shape)
  have b := segment_eq q o.link hg 3 3 (by decide) 23 (parts.2.symm ▸ both_sequential.2)
    _ _ (m.trans (congrArg sizeOfBlocks parts.2.symm)) (right_aligned o shape)
  rw [parts.1,phase_sizes.1,show delta o.link 0 = 1 by rfl,FE2.toE2_one,one_mul] at a
  rw [parts.2,phase_sizes.2,a.2] at b
  exact ⟨(joined o shape).trans (congrArg₂ (· ++ ·) a.1 b.1),b.2⟩
theorem open_link (x : Hdr) (flag : Lvm6.V.flagB = true)
    (q : Idx → E2) (o : Output) (shape : Shape (decodeEnd o))
    (hg : groupsOk q o.link) (he : (linkEndpoint o.link).toE2 = endpoint q o.link) :
    opened (decodeEnd o) (stack q ∘ moved76) (phi x) (acc (stack q ∘ moved76)).2 := by
  obtain ⟨eq,d⟩ := expanded q o shape hg
  refine ⟨eq,?_⟩
  have paired := paired_phi x flag o.link.point
  dsimp only at paired
  rw [linkEndpoint,FE2.toE2_add,fold_product,paired,endpoint,d] at he
  let p := decodeEnd o
  change p.last + p.groups.prod * phi x p.point =
    correction p * (acc (stack q ∘ moved76)).2 at he
  change p.last = p.groups.prod * phi x p.point + correction p * (acc (stack q ∘ moved76)).2
  rw [← he,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
end
end Trial.Entry.Capture.LinkFold
