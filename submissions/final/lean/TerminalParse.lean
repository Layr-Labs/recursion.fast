import Lvm6XFront
import SparsePack009

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.Replay
open Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.X Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
open Lvm.X (wsAt wsAt_drop wsAt_take digW digW_toList)
open Emit (plan spec)
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 30000

variable {q : Stack} {M : Mem} {pub : Nat → K}
attribute [local irreducible] Emit.packet Emit.lane Emit.plan Emit.spec reassemble4

theorem proof_wire (q : Stack) : (Emit.packet q).π =
    reassemble4 plan (readTrace6 (blkLens spec.trBlks) (Emit.lane q)) := by
  unfold Emit.packet
  rfl
private theorem generic_size {π : ByteArray} {ws : List Word}
    (eq : π.data.toList = wordsBytes ws) (n : ws.length = 20801) : π.size = 166408 := by
  have e : π.size = π.data.toList.length := by simp
  rw [e,eq,wordsBytes_length,n]
theorem packet_size (q : Stack) : (Emit.packet q).π.size = 166408 := by
  rw [proof_wire]
  have hw := JointParts.words Emit.geometry.2.2.2 (Emit.lane q)
  exact generic_size hw.1 (hw.2.1.trans (by unfold Emit.spec; rfl))

theorem packet_header (q : Stack) :
    ∃ r, bl (Emit.packet q).π = wordsBytes (wsAt (Emit.lane q) 11 119) ++ r := by
  have hp := plan4OutFacts_of_ok Emit.geometry.2.2.2
  have h1 : plan.getD 1 default = ⟨.fs 0 0,32+952⟩ := by decide +kernel
  obtain ⟨r,hr⟩ := bl_reassemble4_hdr (readTrace6 (blkLens spec.trBlks) (Emit.lane q))
    plan hp.hP2 hp.hP0 ⟨952,h1⟩
  rw [proof_wire]
  refine ⟨r, hr.trans ?_⟩
  have eq : blkLens spec.trBlks = 984 :: (blkLens spec.trBlks).tail := by decide +kernel
  rw [eq]
  change (wordsBytes (wsAt (Emit.lane q) 7 123)).drop (8*4) ++ r = _
  rw [Lvm.X.wordsBytes_drop,wsAt_drop]

private theorem slice (q : Stack) (k n : Nat) (hk : k+n ≤ 119) :
    ((bl (Emit.packet q).π).drop (8*k)).take (8*n) = wordsBytes (wsAt (Emit.lane q) (11+k) n) := by
  obtain ⟨r,bytes⟩ := packet_header q
  rw [bytes, List.drop_append_of_le_length (by
    simp [wordsBytes_length,wsAt]; omega), Lvm.X.wordsBytes_drop,wsAt_drop,
    List.take_append_of_le_length (by simp [wordsBytes_length,wsAt]; omega),
    Lvm.X.wordsBytes_take,wsAt_take _ _ _ _ (by omega)]

private theorem read_slice (π : Proof) (k : Nat) (d : Digest)
    (eq : ((bl π).drop (8*k)).take (8*4) = d.toList) : readDigestAt π (8*k) = d := by
  apply Vector.ext
  intro i hi
  have e := congrArg (fun l : List UInt8 => l.getD i 0) eq
  rw [getD_take' _ (by omega),Lvm6.X.getD_drop'] at e
  simpa [readDigestAt,Lvm.Replay.bl,Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,hi] using e

attribute [local irreducible] digAt readDigestAt digW

private theorem digest (c : Cells M q pub) (k : Nat) (hk : k+4 ≤ 119) :
    readDigestAt (Emit.packet q).π (8*k) = digAt M.k (11+k) := by
  have h : digAt M.k (11+k) = digW (wsAt (Emit.lane q) (11+k) 4) :=
    digAt_eq_digW4 fun i hi => by
      simpa only [sbC,zero_add] using c.lane_eq (11+k+i) (by omega)
  refine (read_slice _ _ _ ?_).trans h.symm
  exact (slice q k 4 hk).trans (digW_toList (Lvm.X.length_wsAt _ _ _)).symm

private theorem fixed (c : Cells M q pub) (f : HeaderFacts M sigI4) :
    (Emit.packet q).π.extract 0 8 = "SUniWH02".toUTF8 ∧
    (Emit.packet q).π.extract 920 952 = parameterBytes := by
  constructor
  · apply ba_ext
    rw [bl_extract]
    have h : Emit.lane q 11 = tagWord.toBitVec := by
      rw [← c.lane_eq 11 (by decide),show sbC+11 = 11 by rfl,f.tag]
    change ((bl (Emit.packet q).π).drop (8*0)).take (8*1) = _
    rw [slice _ _ _ (by decide)]
    change wordBytes (Emit.lane q 11) ++ [] = _
    rw [h,List.append_nil]
    exact public_bytes.1
  · apply ba_ext
    rw [bl_extract]
    have h : wsAt (Emit.lane q) (11+115) 4 = parameters.map UInt64.toBitVec := by
      have h' : wsAt (Emit.lane q) (11+115) 4 =
          (List.range 4).map (fun i => (parameters.getD i 0).toBitVec) := by
        apply List.map_congr_left
        intro i hi
        have hi := List.mem_range.mp hi
        rw [← c.lane_eq _ (by omega),sbC,zero_add,show 11+115 = 126 by rfl,f.parameters i hi]
      exact h'.trans (by rfl)
    change ((bl (Emit.packet q).π).drop (8*115)).take (8*4) = _
    rw [slice _ _ _ (by decide),h,wordsBytes,List.flatMap_map]
    exact public_bytes.2

def localHeader (M : Mem) (π : Proof) : Header :=
  ⟨digAt M.k 12, digAt M.k 16, digAt M.k 20, π⟩

theorem packet_parse (c : Cells M q pub) (f : HeaderFacts M sigI4) :
    parse (Emit.packet q).π = some (localHeader M (Emit.packet q).π) ∧
    validHeader (localHeader M (Emit.packet q).π) = true := by
  obtain ⟨tag,params⟩ := fixed c f
  constructor
  · unfold parse
    rw [tag,packet_size]
    change some (⟨readDigestAt (Emit.packet q).π (8*1),readDigestAt (Emit.packet q).π (8*5),readDigestAt (Emit.packet q).π (8*9),(Emit.packet q).π⟩ : Header) = _
    rw [digest c 1 (by decide),digest c 5 (by decide),digest c 9 (by decide)]
    rfl
  · simp only [validHeader,localHeader,nodeHeader,treeHeader,Bool.and_eq_true,beq_iff_eq]
    refine ⟨⟨⟨decide_eq_true (packet_size q),params⟩,?_⟩,?_⟩
    · apply decide_eq_true
      exact f.node.trans (congrArg₂ nodeStmt (digest c 13 (by decide)).symm (digest c 17 (by decide)).symm)
    · apply decide_eq_true
      exact f.leaf.trans (congrArg (fun d => leafStmt d (2^17)) (digest c 21 (by decide)).symm)

open Lvm6.Inner4Ary.Ty2 Lvm6.PhB

variable {x : Lvm6.Hdr}

theorem Cells.flag (c : Cells M q (publicWords x)) : M.k (pbC+1) = 1 := by
  rw [c.input 1 (by decide)]
  rfl

theorem Cells.public_links (c : Cells M q (publicWords x)) :
    digAt M.k (pbC+3) = x.h ∧ digAt M.k sigI4.cL = x.c' ∧ digAt M.k sigI4.vk = x.vk := by
  change _ ∧ digAt M.k (pbC+7) = x.c' ∧ digAt M.k (pbC+11) = x.vk
  refine ⟨digAt_of_digWordK ?_,digAt_of_digWordK ?_,digAt_of_digWordK ?_⟩ <;>
    intro l hl <;> rw [Nat.add_assoc,c.input _ (by omega)] <;>
    simp only [publicWords] <;> split_ifs <;> first | omega | simp

theorem packet_links (c : Cells M q (publicWords x)) (f : HeaderFacts M sigI4) :
    Links (localHeader M (Emit.packet q).π) x := by
  obtain ⟨rt,a,vk⟩ := c.public_links
  exact ⟨f.key.trans vk, f.previous.trans a,
    f.leaf.trans (congrArg (fun d => leafStmt d (2^17)) (f.root.trans rt))⟩

end Packed674.Unified.Terminal
