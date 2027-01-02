import HeaderWords76
import OpeningTrace76Past
namespace Trial.Entry.Transcript
open RecursionFast Lvm Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Packed674 Packed674.Columns14.Internal Lvm6.Inner4Ary.Ty2
open private Trial.Entry.Transcript.lead Trial.Entry.Transcript.lead_size
  Trial.Entry.Transcript.front_prefix from HeaderWords76
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
def head76 (vk c : Digest) :=
  Trial.Entry.Transcript.lead ++ (digestBytes c ++ digestBytes Lvm.zeroDigest ++ digestBytes vk)
theorem head_size (vk c : Digest) : (head76 vk c).size = 120 := by
  simp only [head76,ByteArray.size_append,digest_size,Trial.Entry.Transcript.lead_size]
variable {vk c : Digest} {w f : Proof}
theorem head_of_front (ok : front vk c w = some f) : ∃ tail, f = head76 vk c ++ tail := by
  obtain ⟨len,b,rfl⟩ := Trial.Entry.Transcript.front_prefix ok
  have n : (w.extract 0 8).size = 8 := by rw [ByteArray.size_extract]; omega
  let h := digestBytes c ++ digestBytes zeroDigest ++ digestBytes vk
  have m : h.size = 96 := by simp only [h,ByteArray.size_append,digest_size]
  have size : (w.extract 0 8 ++ h).size = 104 := by rw [ByteArray.size_append,n,m]
  have e : (unpackHeader vk c w).extract 8 104 = h := by
    unfold unpackHeader
    rw [ByteArray.append_assoc (a := (w.extract 0 8)) (b := digestBytes c),
      ByteArray.append_assoc (a := (w.extract 0 8)) (b := digestBytes c ++ _)]
    change (w.extract 0 8 ++ h ++ _).extract 8 104 = h
    rw [← size,ByteArray.extract_append_size_left,ByteArray.size_append,
      ByteArray.extract_append_eq_right n.symm rfl]
  exact ⟨b,by rw [e]; rfl⟩
theorem head_words (ok : front vk c w = some f) :
    (Layer.little (head76 vk c) 8 8).toUInt64 = 1 ∧
    ∀ i < 4, (⟨(Layer.little (head76 vk c) (8*(11+i)) 8).toUInt64⟩ : FK) = digWordK vk i := by
  obtain ⟨first,key⟩ := header_words ok
  obtain ⟨tail,rfl⟩ := head_of_front ok
  have n := head_size vk c
  rw [BEEP.little_append _ _ _ (by omega)] at first
  refine ⟨first,fun i hi => ?_⟩
  specialize key i hi
  rwa [BEEP.little_append _ _ _ (by omega)] at key
open Lvm6.Ring Lvm6.Ring32 Lvm6.Balanced Lvm6.Tower32 Finset
theorem known_head (ok : front vk c w = some f) (p : List FE2) :
    Capture.known (head76 vk c) p = Capture.known f p := by
  obtain ⟨tail,rfl⟩ := head_of_front ok
  have n := head_size vk c
  simp only [Capture.known,sumRangeFE2_eq]
  refine congrArg (· + _) (congrArg (· + _) (congrArg (_ + ·) ?_))
  apply Finset.sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [BEEP.little_append _ _ _ (by omega)]
end Trial.Entry.Transcript
