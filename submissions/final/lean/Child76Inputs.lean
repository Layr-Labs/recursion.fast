import Child76Phases
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.Replay
open Lvm.Q2 Lvm.E2V Lvm.Har Lvm.Typed
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.X Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext
open Lvm.X (wsAt digW digW_toList)
open private Trial.Entry.Child76.lane_eq Trial.Entry.Child76.slice Trial.Entry.Child76.digest from Child76Parse
open private Packed674.Unified.Terminal.k_word Packed674.Unified.Terminal.bytes_data from TerminalInputs
variable {M : Mem}
attribute [local irreducible] packet Trial.Entry.Child76.lane digAt readDigestAt
theorem digest_words (M : Mem) (k : Nat) (_hk : k+4 ≤ 119)
    (i : Nat) (hi : i < 4) :
    M.k (sbC + Q.hdrW (k+i)) = digWordK (digAt M.k (11+k)) i := by
  have h : digAt M.k (11+k) = digW (wsAt (Trial.Entry.Child76.lane M) (11+k) 4) :=
    digAt_eq_digW4 fun j hj => by
      simpa only [sbC,zero_add] using Trial.Entry.Child76.lane_eq M (11+k+j)
  rw [h,digWordK,digW_toList (Lvm.X.length_wsAt _ _ _),Packed674.Unified.Terminal.k_word _ hi,
    ← Trial.Entry.Child76.lane_eq M _]
  simp only [Q.hdrW,Q.seedW,← Nat.add_assoc]
theorem acc_pair (M : Mem) {i : Nat} (hi : i < 45) :
    let p := ((packet M).π.extract 200 920).data.toList
    ev2 M (ld2 (sbC + Q.hdrW (25 + 2*i))) = rdE p (16*i) := by
  apply Packed674.Unified.Terminal.bytes_data hi (packet M).π (Trial.Entry.Child76.lane M)
  · rw [bl_extract]
    simpa only [Nat.reduceMul,Nat.reduceSub] using Trial.Entry.Child76.slice M 25 90 (by decide)
  · intro j hj
    simpa only [Q.hdrW,Q.seedW,← Nat.add_assoc] using (Trial.Entry.Child76.lane_eq M (11+25+j)).symm
theorem inputs (M : Mem) : Inputs M (nodeHeader (head76 M)) := by
  refine ⟨?_,?_,digest_words M 9 (by decide),?_,?_⟩
  · have d : readDigestAt (packet M).π 136 = digAt M.k (11+17) :=
      Trial.Entry.Child76.digest M 17 (by decide)
    simp only [nodeHeader,head76,d]
    exact digest_words M 17 (by decide)
  · have d : readDigestAt (packet M).π 104 = digAt M.k (11+13) :=
      Trial.Entry.Child76.digest M 13 (by decide)
    simp only [nodeHeader,head76,d]
    exact digest_words M 13 (by decide)
  · simp only [nodeHeader,head76,accIn,List.map_map]
    exact List.map_congr_left fun i hi => acc_pair M (i := i) (by have := List.mem_range.mp hi; omega)
  · exact acc_pair M (i := 44) (by decide)
theorem high_word (M : Mem) {i : Nat} (hi : i < 4) :
    K.ofLane (dLane (treeHeader (head76 M)).h i) = kv M (hdrLaneC (21+i)) := by
  have hd : (treeHeader (head76 M)).h = digAt M.k (11+21) :=
    Trial.Entry.Child76.digest M 21 (by decide)
  have h : digAt M.k (11+21) = digW (wsAt (Trial.Entry.Child76.lane M) (11+21) 4) :=
    digAt_eq_digW4 fun j hj => by
      simpa only [sbC,zero_add] using Trial.Entry.Child76.lane_eq M (11+21+j)
  rw [hd,h,Lvm6.X.dLane_digW (Lvm.X.length_wsAt _ _ _) hi]
  simp only [wsAt,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.getD_some,Lvm6.X.u64]
  rw [← Trial.Entry.Child76.lane_eq M _,← Nat.add_assoc]
  simp only [sbC,zero_add,kv,hdrLaneC,← Nat.add_assoc]
  rfl
end Trial.Entry.Child76.Refine
