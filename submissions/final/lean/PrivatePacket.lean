import ParentSignature
import PrivateWords

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.QLink
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4 Lvm6.V
open Packed674.Unified Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

attribute [local irreducible] Emit.packet Emit.plan beforeOpening sigSpecsW gPre qsigW
  liveCache liveLay Terminal.program liveOk decision circuit

-- Recover the eight equality checks on the two child outputs. HeaderFacts
-- alone records their semantics but omits their positions in the sponge.
theorem child_cells {c : Ctx} {M : Mem} {I : SigIn} {p : Ptr}
    (h : Ok c M (signedHeader I) p) (flag : M.k I.flag = 1) :
    ∀ i < 8, M.k (12+i) = M.k (I.ys+4*447+i) := by
  unfold signedHeader at h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,hy,_⟩ := ok_bind h
  intro i hi
  obtain ⟨_,e⟩ := ok_forN hy i hi
  simp only [hdrLaneC,← Nat.add_assoc] at e
  exact assertEqKK_spec e.1 e.2 flag

variable {q : Stack} {M : Mem} {pub : Nat → K}

theorem child_outputs (c : Cells M q pub)
    (e : ∀ i < 8, M.k (12+i) = M.k (sigI4.ys+4*447+i)) :
    digAt M.k 12 = stDigest (st q 2499) ∧ digAt M.k 16 = stDigest (st q 2500) := by
  constructor
  · apply Lvm6.QK.W.digAt_of_cells6 (Yt := Placement.Y q) (i := 2499)
    intro l hl
    rw [e _ (by omega)]
    exact c.y 447 (by decide) l hl
  · apply Lvm6.QK.W.digAt_of_cells6 (Yt := Placement.Y q) (i := 2500)
    intro l hl
    rw [show 16+l = 12+(4+l) by omega,e _ (by omega),
      show sigI4.ys+4*447+(4+l) = sigI4.ys+4*448+l by omega]
    exact c.y 448 (by decide) l hl

theorem authenticate {ly : Lay} {z : Nat → FK} (sat : Satisfied ly z)
    (s : parentSponge q) (c : Cells (memOf ly z) q pub) (flag : (memOf ly z).k (pbC+1) = 1) :
    TraceFacts (wsOf (memOf ly z)) ∧ HeaderFacts (memOf ly z) sigI4 ∧
    stDigest (st q 2501) = nodeStmt (digAt (memOf ly z).k 12) (digAt (memOf ly z).k 16) ∧
    SigOk (digAt (memOf ly z).k sigI4.vk) (traceDigest (Emit.packet q).tr) (Emit.packet q).σ = true := by
  obtain ⟨_,⟨_,hl⟩,⟨_,hs,eq⟩,_⟩ := circuit_parts sat.main
  have tr := trace_facts sat.aux flag sat.rows hl
  obtain ⟨ks,md⟩ := parent_signature_inputs s c tr
  have bits := bitsOuts4 sat.aux.bits sat.rows
  have facts : HeaderFacts (memOf ly z) sigI4 := by
    refine signedHeader_sound hs flag ks rfl rfl (bits _ ?_) ?_
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    · intro S h
      rw [← eq] at h
      exact bits S (List.mem_append_left _ (List.mem_append_left _ h))
  obtain ⟨a,b⟩ := child_outputs c (child_cells hs flag)
  refine ⟨tr,facts,by rw [a,b,parent_node s],?_⟩
  rw [c.sig_eq,← c.trace_eq,← md]
  exact facts.signed

theorem packet_of_wiring {y : Lvm6.Hdr} {vk stmt : Digest} {ly : Lay}
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (base : Terminal.guard ly = true) (aliasesOK : aliases ly = true)
    (key : y.vk = vk) (result : stmt = stDigest (st q 2501))
    (n : y.accIn.1.length = 44) (mat : Grid.matrix y) (s : parentSponge q)
    (wire : Ty.WiringRelE Terminal.program ly (restoredWords q (publicWords y))) :
    ∃ header, Emit.Checked vk stmt q header := by
  have cells := aliases_sound aliasesOK q (publicWords y)
  have sat := guard_sound base (cells_one aliasesOK q _) wire
  obtain ⟨tr,f,node,sig⟩ := authenticate sat s cells cells.flag
  have arith := arithmetic cells n gs ks mat sat
  have run := packet_replay cells f tr gs ks arith
  have k := (packet_links cells f).key.trans key
  have eq : digAt (memory ly q y).k sigI4.vk = vk := f.key.symm.trans k
  exact ⟨_,Emit.checked_of_replay k (result.trans node) (packet_parse cells f).1
    (by rw [← eq]; exact sig) run⟩

theorem restored_claim (x : Lvm6.Hdr) (q : Stack) (h : good x q) :
    Grid.matrix (original x q) ∧ parentSponge q ∧
    Ty.WiringRelE Terminal.program liveLay (restoredWords q (publicWords (original x q))) :=
  restore_good x (original x q) q (header_eq x (Placement.view q (publicWords x))) rfl h

theorem restored_key (x : Lvm6.Hdr) (q : Stack) : (original x q).vk = x.vk := by
  simp only [original,restoreHeader]

set_option maxHeartbeats 450000 in
theorem checked_packet {x : Lvm6.Hdr} {vk stmt : Digest}
    (valid : liveOk = true) (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (key : x.vk = vk) (result : stmt = stDigest (st q 2501)) (h : good x q) :
    ∃ header, Emit.Checked vk stmt q header := by
  have guards := live_sound valid
  have claims := restored_claim x q h
  exact packet_of_wiring (ly := liveLay) (q := q) (y := original x q) gs ks
    guards.2.1 guards.2.2.1 ((restored_key x q).trans key) result (private_length x q)
    claims.1 claims.2.1 claims.2.2

end Packed674.Shared.PrivateGrid
