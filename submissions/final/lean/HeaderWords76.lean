import Transcript76
import PrivateAccepted
import PrivateLoad
namespace Trial.Entry.Transcript
open RecursionFast Lvm Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Packed674 Packed674.Columns14.Internal Lvm6.Inner4Ary.Ty2
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
private def lead := ByteArray.mk Lvm6.Cert.magicB.toArray ++ bytes 8 1 ++ bytes 8 131072
private theorem lead_eq :
    lead = pushU64LE (pushU64LE (ByteArray.mk Lvm6.Cert.magicB.toArray) 1) 131072 := by
  decide +kernel
private theorem lead_size : lead.size = 24 := by decide +kernel
private theorem lead_flag : (Packed674.Layer.little lead 8 8).toUInt64 = 1 := by decide +kernel
private theorem list_prefix {xs : List (Nat × Nat)} {init last : Packed674.Front.UnpackState}
    {f : Nat × Nat → Packed674.Front.UnpackState → Option (ForInStep Packed674.Front.UnpackState)}
    (loop : forIn xs init f = some last)
    (step : ∀ a s z, f a s = some z → ∃ t b, z = .yield t ∧ t.1 = s.1 ++ b) :
    ∃ b, last.1 = init.1 ++ b := by
  rw [← show xs.toArray.toList = xs from List.toList_toArray, Array.forIn_toList] at loop
  exact Packed674.Front.loop_prefix loop step
private theorem front_prefix {vk c : Digest} {w f : Proof} (ok : front vk c w = some f) :
    8 ≤ w.size ∧ ∃ b, f = lead ++ (unpackHeader vk c w).extract 8 104 ++ b := by
  simp only [front,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,h,ok⟩ := ok
  refine ⟨?_,?_⟩
  · unfold guard at h
    split at h
    next room => unfold Initial.frontEnd at room; omega
    next => cases h
  split at ok
  · rw [lead_eq]
    exact expand_prefix ok
  · simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,v,loop,_,_,he⟩ := ok
    change some v.1 = some f at he
    cases he
    refine list_prefix (last := v) (init := (lead ++ (unpackHeader vk c w).extract 8 104,104,0)) loop ?_
    rintro ⟨n,w⟩ ⟨out,off,bit⟩ z hz
    dsimp only at hz
    split at hz <;> split at hz <;> cases hz
    · refine ⟨_,?_,rfl,?_⟩; swap; dsimp only; rw [pushU64LE_eq,ByteArray.append_assoc]
    · exact ⟨_,_,rfl,rfl⟩
    · exact ⟨_,_,rfl,pushU64LE_eq _ _⟩
    · exact ⟨_,.empty,rfl,by simp⟩
private theorem read_byte (a : ByteArray) (i : Nat) : a[i]! = a.get! i := by
  change a[i]! = a.data[i]!
  by_cases h : i < a.size
  · rw [getElem!_pos a i h,getElem!_pos a.data i h]; rfl
  · rw [getElem!_neg a i h,getElem!_neg a.data i h]
private theorem digest_little (d : Digest) (i : Nat) :
    (⟨(Layer.little (digestBytes d) (8*i) 8).toUInt64⟩ : FK) = digWordK d i := by
  have eq : Layer.little (digestBytes d) (8*i) 8 = (digWordK d i).val.toNat := by
    change _ = (Lvm.FS.kOfBytes (d.toList.drop (8*i))).toBitVec.toNat
    rw [Lvm.VEq.toNat_kOfBytes,Fin.sum_univ_eq_sum_range
      (fun j => ((d.toList.drop (8*i)).getD j 0).toNat * 256 ^ j),
      ← List.toFinset_range,List.sum_toFinset _ List.nodup_range,List.sum_eq_foldl,
      List.foldl_map,BEEP.little_fold]
    simp only [Lvm.VEq.getD_drop_bytes,← Lvm.VEq.get!_digestBytes,read_byte]
  rw [eq]
  exact congrArg FK.mk UInt64.ofNat_toNat
open private Packed674.Columns14.Internal.little_after from PrivateLoad
private theorem key_at (x tail : Proof) (vk : Digest) (hx : x.size = 72)
    (i : Nat) (hi : i < 4) :
    Layer.little (lead ++ ((x ++ digestBytes vk ++ tail).extract 8 104)) (8*(11+i)) 8 =
      Layer.little (digestBytes vk) (8*i) 8 := by
  have n : (digestBytes vk).size = 32 := vk.size_toArray
  have size : 104 ≤ (x ++ digestBytes vk ++ tail).size := by
    rw [ByteArray.size_append,ByteArray.size_append,hx,n]; omega
  have part : ((x ++ digestBytes vk ++ tail).extract 8 104).size = 96 := by
    rw [ByteArray.size_extract]; omega
  rw [show 8*(11+i) = lead.size+(64+8*i) by rw [lead_size]; omega,
    Packed674.Columns14.Internal.little_after _ _ _ (by omega),
    Packed674.Machine.little_slice _ _ _ _ size (by omega),
    BEEP.little_append _ _ _ (by rw [ByteArray.size_append,hx,n]; omega),
    show 8+(64+8*i) = x.size+8*i by omega,
    Packed674.Columns14.Internal.little_after _ _ _ (by omega)]
theorem header_words {vk c : Digest} {w f : Proof} (ok : front vk c w = some f) :
    (Layer.little f 8 8).toUInt64 = 1 ∧
    ∀ i < 4, (⟨(Layer.little f (8*(11+i)) 8).toUInt64⟩ : FK) = digWordK vk i := by
  obtain ⟨len,b,rfl⟩ := front_prefix ok
  have size : 104 ≤ (unpackHeader vk c w).size := by
    simp only [unpackHeader,ByteArray.size_append,ByteArray.size_extract,digest_size]
    omega
  have n : (lead ++ (unpackHeader vk c w).extract 8 104).size = 120 := by
    rw [ByteArray.size_append,lead_size,ByteArray.size_extract]; omega
  constructor
  · rw [BEEP.little_append _ _ _ (by omega),
      BEEP.little_append _ _ _ (by rw [lead_size]; omega),lead_flag]
  · intro i hi
    rw [BEEP.little_append _ _ _ (by omega),unpackHeader,
      key_at _ _ _ (by simp only [ByteArray.size_append,ByteArray.size_extract,digest_size]; omega) i hi]
    exact digest_little vk i
end Trial.Entry.Transcript
