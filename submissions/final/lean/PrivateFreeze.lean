import PrivateTrail
namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
def trial_NodeRequest (l : Layer) (i : Nat) (q : ByteArray) :=
  (∃ x y, q = (Columns14.Trial.pair l) i x y) ∨ ∃ row : ByteArray, row.size = l.payloadSize ∧ q = row ++ (Columns14.Trial.header l) i

def trial_LateEdge (l : Layer) (root : Digest) (L : Log) (cutoff child : Nat) :=
  ∃ i a b d q, l.trial_NodeRequest child q ∧ ((Columns14.Trial.pair l) i a b,d) ∈ L.take cutoff ∧ JointBinding.Linked l root (L.take cutoff) i d ∧
    ((child = 2*i ∧ (q,a) ∈ L ∧ (q,a) ∉ L.take cutoff) ∨
     (child = 2*i+1 ∧ (q,b) ∈ L ∧ (q,b) ∉ L.take cutoff))

variable {l : Layer} {root : Digest} {L : Log} {cutoff p i : Nat} {d : Digest}

theorem freeze_link (link : JointBinding.Linked l root L i d)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, (Columns14.Trial.leaf l) p / 2^s = j → 0 < j → ¬l.trial_LateEdge root L cutoff j)
    (shift : Nat) (hid : (Columns14.Trial.leaf l) p / 2^shift = i) :
    JointBinding.Linked l root (L.take cutoff) i d ∧ ∀ q, l.trial_NodeRequest i q → (q,d) ∈ L → (q,d) ∈ L.take cutoff := by
  induction link generalizing shift with
  | top => exact ⟨.top,fun q _ => early q⟩
  | @left i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 0) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.left mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inl ⟨rfl,hq,late⟩⟩
  | @right i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 1) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.right mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inr ⟨rfl,hq,late⟩⟩

theorem trial_Opened.freeze {row : ByteArray} (op : l.trial_Opened root L p row)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, (Columns14.Trial.leaf l) p / 2^s = j → 0 < j → ¬l.trial_LateEdge root L cutoff j) :
    l.trial_Opened root (L.take cutoff) p row := by
  obtain ⟨hp,hr,d,hm,hl⟩ := op
  obtain ⟨h,e⟩ := freeze_link hl early clean 0 (by simp)
  exact ⟨hp,hr,d,e _ (.inr ⟨_,l.payload_size hr.1,rfl⟩) hm,h⟩

end Packed674.Layer
section ScopePackedBinding

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option maxRecDepth 5000
set_option maxHeartbeats 450000
variable {l : Layer} {pre : Log} {root : Digest} {p i : Nat}

def trial_Unambiguous (l : Layer) (pre : Log) (root : Digest) (p : Nat) : Prop :=
  ∀ shift i, (Columns14.Trial.leaf l) p / 2^shift = i → 0 < i →
    ∀ q a, JointBinding.Linked l root pre i a → (q ++ (Columns14.Trial.header l) i,a) ∈ pre →
      q.size = (if i < (Columns14.Trial.sites l) then 64 else l.payloadSize) →
      ¬ l.trial_Competing i pre (q ++ (Columns14.Trial.header l) i) a

theorem trial_Unambiguous.clear {c : Digest} {π : Proof} {L : Log} {r : Reader c π L}
    (h : l.trial_Unambiguous (L.take r.cutoff) root p) : l.trial_Clear r root p := by
  intro shift i hi hp q a link k hk eq len clash
  have he : (q ++ (Columns14.Trial.header l) i,a) ∈ L.take r.cutoff :=
    List.mem_iff_getElem.mpr ⟨k,by rw [List.length_take]; have := r.hc; omega,by rw [List.getElem_take,eq]⟩
  apply h shift i hi hp q a link he len
  obtain ⟨q',b,mem,rest⟩ := clash
  exact ⟨q',b,List.mem_of_mem_take (by
    rw [List.take_take,min_eq_left hk.le]; exact mem : (q',b) ∈ (L.take r.cutoff).take k),rest⟩

theorem trial_Unambiguous.key (h : l.trial_Unambiguous pre root p)
    (shift : Nat) (hid : (Columns14.Trial.leaf l) p / 2^shift = i) (pos : 0 < i) (hi : i < 2*(Columns14.Trial.sites l))
    (q : ByteArray) (a : Digest) (link : JointBinding.Linked l root pre i a)
    (mem : (q ++ (Columns14.Trial.header l) i,a) ∈ pre)
    (len : q.size = (if i < (Columns14.Trial.sites l) then 64 else l.payloadSize)) :
    ∃ b, l.trial_firstKey pre i (trimMchg ((Columns14.Trial.width l) i) a) = some (q ++ (Columns14.Trial.header l) i,b) := by
  have hdr := (trial_index_keys l i hi q).1
  have size : (q ++ (Columns14.Trial.header l) i).size = (if i < (Columns14.Trial.sites l) then 69 else l.payloadSize + 5) := by
    rw [ByteArray.size_append,len,show ((Columns14.Trial.header l) i).size = 5 by simp [Columns14.Trial.header,ByteArray.size]]
    split <;> cases l <;> decide
  unfold trial_firstKey
  cases he : pre.find? _ with
  | none =>
    have bad := List.find?_eq_none.mp he _ mem
    simp [trial_keyMatch,size,hdr,lanes] at bad
  | some e =>
    obtain ⟨z,b⟩ := e
    have test := List.find?_some he
    simp only [trial_keyMatch,decide_eq_true_eq] at test
    have eq : z = q ++ (Columns14.Trial.header l) i := by
      by_contra ne
      exact h shift i hid pos q a link mem len
        ⟨z,b,List.mem_of_find?_eq_some he,ne,test.1.trans size.symm,
          test.2.1.trans hdr.symm,packBytes_digest_inj test.2.2⟩
    exact ⟨b,by rw [eq]⟩
end Packed674.Layer

end ScopePackedBinding

section ScopePackedBindingRow

namespace Packed674.Layer
open Lvm6.CompactB RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option maxRecDepth 5000
set_option maxHeartbeats 450000
variable {l : Layer} {pre : Log} {root : Digest} {p i : Nat}

theorem trial_Unambiguous.walk (h : l.trial_Unambiguous pre root p)
    {a : Digest} (link : JointBinding.Linked l root pre i a)
    (shift : Nat) (hid : (Columns14.Trial.leaf l) p / 2^shift = i) (hi : i < 2*(Columns14.Trial.sites l)) :
    l.trial_prefixWalk pre p root shift i.log2 = some (trimMchg ((Columns14.Trial.width l) i) a) := by
  induction link generalizing shift with
  | top => rw [show (1:Nat).log2 = 0 by decide,trial_prefixWalk,show (Columns14.Trial.width l) 1 = 32 from rfl,trimMchg_32]
  | @left i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i).log2 = i.log2+1 := child_log i 0 pos (by decide)
    have eq := parent_index (p := (Columns14.Trial.leaf l) p) (shift := shift) (i := i) (bit := 0) (by decide) hid
    have prev := ih (shift+1) eq (by omega)
    let x := trimMchg ((Columns14.Trial.width l) (2*i)) a
    let y := trimMchg ((Columns14.Trial.width l) (2*i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < (Columns14.Trial.sites l) then 64 else l.payloadSize) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray,y.size_toArray]
    obtain ⟨z,key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := halves x y ((Columns14.Trial.header l) i) ((Columns14.Trial.leaf l) p / 2^shift % 2)
    have branch : (Columns14.Trial.leaf l) p / 2^shift % 2 = 0 := by omega
    simp only [ite_eq_left branch] at half
    rw [dep,trial_prefixWalk,prev]
    simp only [bind,Option.bind_some,eq,key,pure,ite_eq_left branch]
    exact congrArg some (packBytes_digest_inj half)
  | @right i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i+1).log2 = i.log2+1 := child_log i 1 pos (by decide)
    have eq := parent_index (p := (Columns14.Trial.leaf l) p) (shift := shift) (i := i) (bit := 1) (by decide) hid
    have prev := ih (shift+1) eq (by omega)
    let x := trimMchg ((Columns14.Trial.width l) (2*i)) a
    let y := trimMchg ((Columns14.Trial.width l) (2*i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < (Columns14.Trial.sites l) then 64 else l.payloadSize) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray,y.size_toArray]
    obtain ⟨z,key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := halves x y ((Columns14.Trial.header l) i) ((Columns14.Trial.leaf l) p / 2^shift % 2)
    have branch : ¬ (Columns14.Trial.leaf l) p / 2^shift % 2 = 0 := by omega
    simp only [ite_eq_right branch] at half
    rw [dep,trial_prefixWalk,prev,trial_sibling_width l pos]
    simp only [bind,Option.bind_some,eq,key,pure,ite_eq_right branch]
    exact congrArg some (packBytes_digest_inj half)

theorem trial_Unambiguous.row (h : l.trial_Unambiguous pre root p) {row : ByteArray}
    (op : l.trial_Opened root pre p row) : l.trial_prefixRow pre root p = some row := by
  obtain ⟨hp,sz,d,mem,link⟩ := op
  obtain ⟨lo,hi⟩ := l.trial_leaf_range p hp
  obtain ⟨z,key⟩ := h.key 0 (by simp) link.positive hi (l.payload row) d link mem (by rw [ite_eq_right (not_lt.mpr lo),l.payload_size sz.1])
  rw [trial_prefixRow,h.walk link 0 (by simp) hi]
  simp only [bind,Option.bind_some,key,pure]
  rw [ByteArray.extract_append_eq_left (l.payload_size sz.1).symm,sz.2]

end Packed674.Layer

end ScopePackedBindingRow
