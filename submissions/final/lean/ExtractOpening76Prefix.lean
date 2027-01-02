import ExtractOpening76Assemble
section
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
open _root_.Trial.Entry
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
attribute [local irreducible] code replayPrefix
theorem realize (p : Proof) (t : St) (r : Proof) (size : r.size = 16384)
    (read : ∀ i < 2048, rd t.M (denseBase+i) = (packBytes r.data.toList).getD i 0) :
    ∃ b : ByteArray, Dense.virtualOf p t = r ++ b := by
  have he : (Dense.prefixWords t).take 2048 = packBytes r.data.toList := by
    apply List.ext_getElem
    · rw [List.length_take,Dense.prefixWords_length,packBytes_length,Array.length_toList,
        ByteArray.size_data,size]; rfl
    intro j hj hk
    rw [List.length_take,Dense.prefixWords_length] at hj
    have hj' : j < 2048 := by omega
    rw [List.getElem_take,← List.getD_eq_getElem _ 0 hk]
    simp only [Dense.prefixWords,List.getElem_map,List.getElem_range]
    exact read j hj'
  have pad : VTw.pad8 r.data.toList.length - r.data.toList.length = 0 := by
    rw [Array.length_toList,ByteArray.size_data,size]; decide
  refine ⟨bArr (wordsBytes ((Dense.prefixWords t).drop 2048) ++ p.data.toList.drop Dense.logicalFrontB),?_⟩
  apply ByteArray.ext
  apply Array.toList_inj.mp
  conv_lhs => rw [Dense.virtualOf,← List.take_append_drop 2048 (Dense.prefixWords t),he,
    VTw.wordsBytes_append,VTw.wordsBytes_packBytes,VTw.eB,pad]
  simp only [List.replicate_zero,List.append_nil,bArr,List.toList_toArray,
    ByteArray.data_append,Array.toList_append,List.append_assoc]
def pre : PublicChain.Prefix where
  code := code
  replayPrefix := replayPrefix
  static := code_static
  replay_size := replay_size
  virtual_prefix c p L s len hp hq ht hs hz pl clean prior := by
    obtain ⟨read,frame⟩ := code_read c p L s len hp hq ht hs hz pl clean prior
    exact ⟨realize p _ _ (replay_size c p L) read,
      (frame _ (by decide : regs ≤ pLSlot) (by decide)).trans pl, fun z hr _ hd _ => frame z hr hd⟩
theorem replayPrefix_eq {c : Digest} {pi : Proof} {L : Log} {p : PrefixData} (len : 19638 ≤ pi.size)
    (hp : recoverPrefix true c pi L = some p) : PublicChain.Tape c pi p (pre.replayPrefix c pi L) := by
  refine ⟨padBytes,assembly_pad_size,?_⟩
  change replayPrefix c pi L = _
  rw [replayPrefix,ite_eq_left len,hp]
  rfl
theorem replayPrefix_same {c : Digest} {pi : Proof} {L R : Log} {p : PrefixData}
    (len : 19638 ≤ pi.size) (hp : recoverPrefix true c pi L = some p)
    (hr : recoverPrefix true c pi R = some p) : pre.replayPrefix c pi L = pre.replayPrefix c pi R := by
  change replayPrefix c pi L = replayPrefix c pi R
  rw [replayPrefix,replayPrefix,ite_eq_left len,ite_eq_left len,hp,hr]
end Packed674.Columns14.PublicPrefix
end
section
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
theorem pre_size : sizeIR pre.code = 48719 := by
  change sizeIR code = 48719
  have tail : sizeIR suffix = 2918 := by decide +kernel
  have zero : sizeIR clearPad = 24 := by decide +kernel
  have count (b : Bool) : sizeIR (plan b).code =
      ((fields b).map recoveryCount).sum + 1 + sizeIR (patchShared 461) + 1 := by
    change sizeIR (.seq (recoverList (fields b).zipIdx) (patchShared 461)) = _
    rw [sizeIR,size_recoverList]
    change (List.map (recoveryCount ∘ Prod.fst) _).sum + _ + _ + _ = _
    rw [← List.map_map,List.zipIdx_map_fst]
  have main : sizeIR body = 45775 := by
    rw [body,sizeIR,sizeIR,count true,count false]
    decide +kernel
  rw [code,sizeIR,main,sizeIR,zero,tail]
end Packed674.Columns14.PublicPrefix
end
