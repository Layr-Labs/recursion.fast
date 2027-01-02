import Child76Packet
namespace Trial.Entry.Child76
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.Replay
open Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.X Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
open Lvm.X (wsAt wsAt_drop wsAt_take digW digW_toList)
open Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
attribute [local irreducible] packet Trial.Replay.plan reassemble4
def valid76 (h : Header) : Bool :=
  h.wire.size = 161872 && h.wire.extract 920 952 == bytes76 &&
    h.A == nodeStmt (nodeHeader h).c' (nodeHeader h).h &&
    h.B == leafStmt (treeHeader h).h (2^17)
private theorem lane_eq (M : Mem) (i : Nat) :
    (M.k (sbC+i)).val.toBitVec = lane M i := rfl
theorem packet_header (M : Mem) :
    ∃ r, bl (packet M).π = wordsBytes (wsAt (lane M) 11 119) ++ r := by
  have hp := plan4OutFacts_of_ok out_ok
  have h1 : plan.getD 1 default = ⟨.fs 0 0,32+952⟩ := by decide +kernel
  obtain ⟨r,hr⟩ := bl_reassemble4_hdr (readTrace6 (blkLens spec76.trBlks) (lane M))
    plan hp.hP2 hp.hP0 ⟨952,h1⟩
  rw [proof_wire]
  refine ⟨r, hr.trans ?_⟩
  have eq : blkLens spec76.trBlks = 984 :: (blkLens spec76.trBlks).tail := by decide +kernel
  rw [eq]
  change (wordsBytes (wsAt (lane M) 7 123)).drop (8*4) ++ r = _
  rw [Lvm.X.wordsBytes_drop,wsAt_drop]
private theorem slice (M : Mem) (k n : Nat) (hk : k+n ≤ 119) :
    ((bl (packet M).π).drop (8*k)).take (8*n) = wordsBytes (wsAt (lane M) (11+k) n) := by
  obtain ⟨r,bytes⟩ := packet_header M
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
private theorem digest (M : Mem) (k : Nat) (hk : k+4 ≤ 119) :
    readDigestAt (packet M).π (8*k) = digAt M.k (11+k) := by
  have h : digAt M.k (11+k) = digW (wsAt (lane M) (11+k) 4) :=
    digAt_eq_digW4 fun i hi => by
      simpa only [sbC,zero_add] using lane_eq M (11+k+i)
  refine (read_slice _ _ _ ?_).trans h.symm
  exact (slice M k 4 hk).trans (digW_toList (Lvm.X.length_wsAt _ _ _)).symm
private theorem fixed (M : Mem) (f : HeaderFacts76 M sigI4) :
    (packet M).π.extract 0 8 = "SUniWH02".toUTF8 ∧
    (packet M).π.extract 920 952 = bytes76 := by
  constructor
  · apply ba_ext
    rw [bl_extract]
    have h : lane M 11 = tagWord.toBitVec := by
      rw [← lane_eq M 11,show sbC+11 = 11 by rfl,f.tag]
    change ((bl (packet M).π).drop (8*0)).take (8*1) = _
    rw [slice _ _ _ (by decide)]
    change wordBytes (lane M 11) ++ [] = _
    rw [h,List.append_nil]
    exact public_bytes.1
  · apply ba_ext
    rw [bl_extract]
    have h : wsAt (lane M) (11+115) 4 = parameters76.map UInt64.toBitVec := by
      have h' : wsAt (lane M) (11+115) 4 =
          (List.range 4).map (fun i => (parameters76.getD i 0).toBitVec) := by
        apply List.map_congr_left
        intro i hi
        have hi := List.mem_range.mp hi
        rw [← lane_eq M _,sbC,zero_add,show 11+115 = 126 by rfl,f.parameters i hi]
      exact h'.trans (by rfl)
    change ((bl (packet M).π).drop (8*115)).take (8*4) = _
    rw [slice _ _ _ (by decide),h,wordsBytes,List.flatMap_map]
    exact parameters76_enc
theorem packet_parse (M : Mem) (f : HeaderFacts76 M sigI4) :
    parse (packet M).π = some (head76 M) ∧
    valid76 (head76 M) = true := by
  obtain ⟨tag,params⟩ := fixed M f
  constructor
  · unfold parse
    rw [tag,packet_size]
    change some (⟨readDigestAt (packet M).π (8*1),readDigestAt (packet M).π (8*5),readDigestAt (packet M).π (8*9),(packet M).π⟩ : Header) = _
    rw [digest M 1 (by decide),digest M 5 (by decide),digest M 9 (by decide)]
    rfl
  · simp only [valid76,head76,nodeHeader,treeHeader,Bool.and_eq_true,beq_iff_eq]
    refine ⟨⟨⟨decide_eq_true (packet_size M),params⟩,?_⟩,?_⟩
    · exact f.node.trans (congrArg₂ nodeStmt (digest M 13 (by decide)).symm (digest M 17 (by decide)).symm)
    · exact f.leaf.trans (congrArg (fun d => leafStmt d (2^17)) (digest M 21 (by decide)).symm)
end Trial.Entry.Child76
