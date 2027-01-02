import PublicLoad76
import ExtractOpening76Layout
import Record76
import OpeningTrace76Public
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.CompactB Packed674 Packed674.Wire
open Packed674.Machine (readE_slice highE)
open Packed674.Machine.PublicPolyLog (Source tokenAt)
set_option autoImplicit false
set_option maxHeartbeats 155000
set_option maxRecDepth 18000
private theorem high_read (st : Digest) (high : Proof) (sz : high.size = 1616)
    (i : Nat) (hi : i < 101) :
    readE (digestBytes st ++ high) (32+16*i) = readE high (16*i) := by
  have n : (digestBytes st).size = 32 := st.size_toArray
  have tail : (digestBytes st ++ high).extract 32 (digestBytes st ++ high).size = high := by
    rw [ByteArray.extract_append_right_exact _ _ _ _ n.le, ByteArray.size_append,
      n, Nat.sub_self, Nat.add_sub_cancel_left, ByteArray.extract_zero_size]
  rw [← readE_slice (digestBytes st ++ high) 32 _ (16*i) le_rfl (by rw [ByteArray.size_append,n]; omega),tail]
theorem Record76.Valid.ends {L : Log} {d : Record76 L} {t : Checked} {vk c : Digest} {pi : Proof}
    (ok : d.Valid t vk c pi)
    (lay : Packed674.Columns14.PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true)
    (clean : ¬FullBad L) (g : d.Guarded) :
    Packed674.Columns14.PublicInput.RootBytes 0 pi d.s.cap ∧
    Source 2 pi L (Array.ofFn fun i : Fin 101 => readE d.v.high (16*i.val)) := by
  unfold Packed674.Columns14.PublicPrefix.layout at lay
  rw [ok.transport,ok.hdr] at lay
  split at lay
  · cases lay
  rename_i h
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,not_lt,ByteArray.size_extract] at h
  have len : 19638 ≤ pi.size-59 := by omega
  constructor
  · obtain ⟨_,_,_,_,eq,_⟩ := Opening.Trace.recovered_seed ok.prefixOk
    refine ⟨⟨{pi := pi,k := 3768,st := c},rfl,rfl,?_,?_⟩⟩
    · change 3768+32 ≤ pi.size; omega
    · rw [eq]
      have e : Initial.root (pi.extract 0 (pi.size-59)) = pi.extract 3768 (3768+32) := by
        unfold Initial.root
        rw [Initial.layout.1,ByteArray.extract_extract,Nat.zero_add,Nat.zero_add,min_eq_left (by omega)]
      simp only [seedRoot,Initial.build,e]
  · simp only [Bool.and_eq_true,beq_iff_eq] at lay
    have link : d.o.tag = pi.extract 14312 14344 := by
      have e := lay.1.2
      rw [ByteArray.extract_extract,Nat.zero_add,Nat.zero_add,min_eq_left (by omega)] at e
      exact e
    obtain ⟨sz,st,tag,mem,eq⟩ := g.tagged
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp mem
    rw [Source,ite_eq_left rfl]
    refine ⟨?_,?_,⟨j,hj⟩,?_⟩
    · change 14344 ≤ pi.size; omega
    · by_contra hn
      exact clean (Or.inr (Or.inl hn))
    dsimp only
    rw [he]
    refine ⟨?_,(eq.trans link).symm,fun i hi => ?_⟩
    · rw [ByteArray.size_append,show (digestBytes st).size = 32 from st.size_toArray,sz]
    · unfold highE
      rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn,high_read st d.v.high sz i hi]
end Trial.Entry.Public
