import PrivateFreeze
open private Lvm.Bip.dg_toList_append_mchg from BipartiteMerkle
open private Lvm.Bip.dg_drop_32_append_mchg from BipartiteMerkle
namespace Packed674.JointBinding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
variable {l : Layer} {i p s cutoff : Nat} {q : ByteArray} {L R : Log} {a root : Digest}
theorem node_width (l : Layer) (i : Nat) : bytes l.idx i.log2 = Columns14.Trial.width l i :=
  (Columns14.Trial.label_eq l i).symm
theorem ofU32_bound (a b c d : UInt8) : ofU32LE a b c d < 2^32 := by
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  unfold ofU32LE
  omega

theorem parts_bound {tag : UInt8} {n : Nat} (h : mchgHdr5Parts q = some (tag,n)) : n < 2^32 := by
  unfold mchgHdr5Parts at h
  split at h
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    apply ofU32_bound
  · cases h

theorem classify_key (pos : 0 < i) (hi : i < 2*(Columns14.Trial.sites l))
    (len : IsMerkleSize q.size)
    (key : mchgHdr5OfQuery q = hdr5Word (l.trialTag i) (l.idx * 2^29+i)) :
    classify q = some (decide (q.size = 69), l.idx, i.log2, offset i, bytes l.idx i.log2) := by
  have sz : 5 ≤ q.size := by have := len.gt_request; omega
  obtain ⟨tag,n,h⟩ : ∃ t n, mchgHdr5Parts q = some (t,n) := by
    rw [mchgHdr5Parts,dite_eq_left sz]
    exact ⟨_,_,rfl⟩
  rw [mchgHdr5OfQuery,h] at key
  have hn := parts_bound h
  have bn := trial_node_range l i hi
  have eq := congrArg BitVec.toNat key
  simp only [hdr5Word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt bn] at eq
  have htag := tag.toNat_lt
  have htag2 := (l.trialTag i).toNat_lt
  have same : n = l.idx * 2^29 + i := by omega
  have bi : i < 2^29 := by cases l <;> simp [Columns14.Trial.sites] at hi <;> omega
  have dt : n / 2^29 = l.idx := by omega
  have di : n % 2^29 = i := by omega
  have ht : l.idx < 3 := by cases l <;> decide
  obtain ⟨lev,off⟩ := node_level l i pos hi
  unfold offset at *
  simp only [classify,guard,ite_eq_left len,h,bind,Option.bind_some,pure,dt,di,ite_eq_left (show l.idx < 3 ∧ 1 ≤ i ∧ i.log2 ≤ height l.idx ∧ i - 2^i.log2 < 2^i.log2 from ⟨ht,pos,lev,off⟩)]
theorem hit_of_earlier {q' : ByteArray} {b : Digest} {t s : Nat}
    (pos : 0 < i) (hi : i < 2*(Columns14.Trial.sites l)) (earlier : s < t)
    (first : L[s]? = some (q',b)) (last : L[t]? = some (q,a))
    (len : IsMerkleSize q.size)
    (key : mchgHdr5OfQuery q = hdr5Word (l.trialTag i) (l.idx * 2^29+i))
    (size : q'.size = q.size) (hdr : mchgHdr5OfQuery q' = mchgHdr5OfQuery q)
    (ans : trimMchg ((Columns14.Trial.width l) i) b = trimMchg ((Columns14.Trial.width l) i) a) : Hit l L i := by
  have ht := List.getElem?_eq_some_iff.mp last
  refine mem_filter.mpr ⟨mem_range.mpr (node_level l i pos hi).2,t,ht.choose,?_⟩
  rw [last]
  refine ⟨_,classify_key pos hi len key,mem_union_left _ ?_⟩
  have mem : (q',b) ∈ L.take t := List.mem_iff_getElem?.mpr
    ⟨s,by rwa [List.getElem?_take_of_lt earlier]⟩
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨(q',b),List.mem_filter.mpr ⟨mem,?_⟩,?_⟩
  · have c := classify_key pos hi (q := q') (size ▸ len) (hdr.trans key)
    simp [c]
  · rw [node_width]; exact ans

theorem hit_of_competing (pos : 0 < i) (hi : i < 2*(Columns14.Trial.sites l))
    (len : q.size = (if i < (Columns14.Trial.sites l) then 64 else l.payloadSize))
    (mem : (q ++ (Columns14.Trial.header l) i,a) ∈ L) (clash : l.trial_Competing i L (q ++ (Columns14.Trial.header l) i) a) :
    Hit l L i := by
  obtain ⟨z,b,other,ne,size,hdr,ans⟩ := clash
  have sz : IsMerkleSize (q ++ (Columns14.Trial.header l) i).size := by
    rw [ByteArray.size_append,len,show ((Columns14.Trial.header l) i).size = 5 by simp [Columns14.Trial.header,ByteArray.size]]
    exact l.trial_merkleSize i
  have key := (trial_index_keys l i hi q).1
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp other
  rcases lt_trichotomy k j with lt|eq|gt
  · exact hit_of_earlier pos hi lt hk hj sz key size hdr ans
  · subst k
    exact (ne (Prod.mk.inj (Option.some.inj (hk.symm.trans hj))).1).elim
  · exact hit_of_earlier pos hi gt hj hk (by rw [size]; exact sz)
      (hdr.trans key) size.symm hdr.symm ans.symm
theorem unique_path (clean : ¬Lvm.FS.FullBad L) (hp : p < (Columns14.Trial.sites l))
    (miss : p ∉ exceptions l L) (root : Digest) : l.trial_Unambiguous L root p := by
  intro shift i eq pos q a _ mem len clash
  by_cases one : i = 1
  · rw [one] at clash mem
    obtain ⟨z,b,other,ne,_,_,same⟩ := clash
    rw [show (Columns14.Trial.width l) 1 = 32 from rfl,trimMchg_32,trimMchg_32] at same
    have nd : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inr (.inl h))
    exact ne (congrArg Prod.fst (List.inj_on_of_nodup_map nd other mem same))
  have hi : i < 2*(Columns14.Trial.sites l) := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.trial_leaf_range p hp).2
  exact miss (except_hit hp eq (by omega) (hit_of_competing pos hi len mem clash))

attribute [local irreducible] canonical trial_prefixWalk trimMchg
theorem canonical_eq {shift : Nat} (hp : p < (Columns14.Trial.sites l))
    (eq : (Columns14.Trial.leaf l) p / 2^shift = i) (clear : l.trial_Unambiguous L root p)
    (link : JointBinding.Linked l root L i a) :
    canonical l L root i = some (trimMchg ((Columns14.Trial.width l) i) a) := by
  have hi : i < 2*(Columns14.Trial.sites l) := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.trial_leaf_range p hp).2
  have ex : ∃ d, JointBinding.Linked l root L i d := ⟨a,link⟩
  unfold canonical
  split
  next found =>
    exact (trial_Unambiguous.walk clear found.choose_spec shift eq hi).symm.trans
      (trial_Unambiguous.walk clear link shift eq hi)
  next absent => exact (absent ex).elim
theorem pair_length (l : Layer) (i : Nat) (a b : Digest) :
    ((Columns14.Trial.pair l) i a b).size = 69 := by
  simp [Columns14.Trial.pair,Columns14.Trial.header,ByteArray.size]

theorem classify_request (pos : 0 < i) (hi : i < 2*(Columns14.Trial.sites l)) (req : l.trial_NodeRequest i q) :
    classify q = some (decide (q.size = 69), l.idx, i.log2, offset i, bytes l.idx i.log2) := by
  rcases req with ⟨x,y,rfl⟩|⟨row,len,rfl⟩
  · exact classify_key pos hi (.inl (pair_length l i x y)) (trial_index_keys l i hi _).1
  · apply classify_key pos hi _ (trial_index_keys l i hi _).1
    right
    rw [ByteArray.size_append,len,show ((Columns14.Trial.header l) i).size = 5 by simp [Columns14.Trial.header,ByteArray.size]]
    cases l <;> decide

theorem pair_child (l : Layer) (p : Nat) (a b : Digest) (bit : Nat) :
    childMchg ((Columns14.Trial.width l) (2*p)) ((Columns14.Trial.pair l) p a b) bit =
      trimMchg ((Columns14.Trial.width l) (2*p)) (if bit = 0 then a else b) := by
  let x := trimMchg ((Columns14.Trial.width l) (2*p)) a
  let y := trimMchg ((Columns14.Trial.width l) (2*p)) b
  have eq : Lvm.FS.qb ((Columns14.Trial.pair l) p a b) = x.toList ++ y.toList ++ ((Columns14.Trial.header l) p).data.toList := by
    simp [Lvm.FS.qb,Columns14.Trial.pair,x,y,ByteArray.data_append]; rfl
  unfold childMchg Lvm.FS.win
  rw [eq]
  by_cases hb : bit = 0
  · rw [ite_eq_left hb,ite_eq_left hb,List.drop_zero,List.append_assoc,Lvm.Bip.dg_toList_append_mchg]
    exact trimMchg_idempotent _ _
  · rw [ite_eq_right hb,ite_eq_right hb,Lvm.Bip.dg_drop_32_append_mchg]
    exact trimMchg_idempotent _ _
theorem unique_cut (le : cutoff ≤ R.length) (sub : List.IsPrefix R L) (clean : ¬Lvm.FS.FullBad L)
    (hp : p < (Columns14.Trial.sites l)) (miss : p ∉ exceptions l R) (root : Digest) :
    l.trial_Unambiguous (L.take cutoff) root p := by
  obtain ⟨suffix,rfl⟩ := sub
  rw [List.take_append_of_le_length le]
  have ok := Lvm.FS.not_fullBad_of_append (Lvm.FS.not_fullBad_of_append
    (show ¬Lvm.FS.FullBad ((R.take cutoff ++ R.drop cutoff) ++ suffix) by
      rwa [List.take_append_drop]))
  apply unique_path ok hp _ root
  intro bad
  obtain ⟨h,hh⟩ := mem_filter.mp bad
  refine miss (mem_filter.mpr ⟨h,?_⟩)
  obtain ⟨n,hn,hn'⟩ := mem_biUnion.mp hh
  obtain ⟨j,hj,hpos⟩ := mem_biUnion.mp hn'
  refine mem_biUnion.mpr ⟨n,hn,mem_biUnion.mpr ⟨j,?_,hpos⟩⟩
  have more := ragMchgHitNodes_subset_append l.idx (n+1) (suffix := R.drop cutoff) hj
  rwa [List.take_append_drop] at more

theorem narrow_hit (top : ¬ragBadTop28 L) (hi : 1 < i) (hit : Hit l L i) : (Columns14.Trial.width l) i < 31 := by
  have dep : 1 ≤ i.log2 := by
    have hu := ((Nat.log2_eq_iff (by omega : i ≠ 0)).mp rfl).2
    by_contra! h
    rw [show i.log2 = 0 by omega] at hu
    omega
  by_contra! wide
  have bound : bytes l.idx i.log2 ≤ 31 := by
    rw [bytes,ite_eq_right (by omega)]
    have := BitGrade.range l.idx (height l.idx - i.log2)
    omega
  have eq : bytes l.idx i.log2 = mchgTopBytes :=
    Nat.le_antisymm bound (by rw [node_width]; exact wide)
  obtain ⟨_,t,ht,hm⟩ := mem_filter.mp hit
  rw [List.getElem?_eq_getElem ht] at hm
  obtain ⟨isInt,key,seen⟩ := hm
  exact top ⟨t,ht,l.idx,i.log2,dep,eq,isInt,offset i,key,seen⟩

end
end Packed674.JointBinding


namespace Packed674.JointBinding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

variable {l : Layer} {i p bit cutoff : Nat} {q : ByteArray} {L : Log} {a b d root : Digest}

attribute [local irreducible] Columns14.Trial.pair classify trimMchg childMchg

private theorem earlier_in {α : Type} {xs : List α} {x : α} {t : Nat} (le : cutoff ≤ t)
    (h : x ∈ xs.take cutoff) : x ∈ xs.take t := by
  obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp h
  have lt : j < cutoff := by rw [List.length_take] at hj; omega
  exact List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take] at hj ⊢; omega,by
    rw [List.getElem_take] at hget ⊢
    exact hget⟩

private theorem late_generic {q' : ByteArray} {c : Digest}
    (pos : 0 < i) (hi : i < 2*(Columns14.Trial.sites l)) (req : l.trial_NodeRequest i q)
    (mem : (q',d) ∈ L.take cutoff) (seen : (q,c) ∈ L) (late : (q,c) ∉ L.take cutoff)
    (key : classify q' = some (true,l.idx,i.log2-1,offset i/2,bytes l.idx (i.log2-1)))
    (child : childMchg (bytes l.idx i.log2) q' (offset i % 2) = trimMchg (bytes l.idx i.log2) c) :
    Hit l L i := by
  obtain ⟨t,ht⟩ := List.mem_iff_getElem?.mp seen
  have early : cutoff ≤ t := Nat.le_of_not_gt fun h =>
    late (List.mem_iff_getElem?.mpr ⟨t,by rwa [List.getElem?_take_of_lt h]⟩)
  have ht' := List.getElem?_eq_some_iff.mp ht
  refine mem_filter.mpr ⟨mem_range.mpr (node_level l i pos hi).2,t,ht'.choose,?_⟩
  rw [ht]
  refine ⟨_,classify_request pos hi req,mem_union_right _ ?_⟩
  have mem' := earlier_in early mem
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨(q',d),List.mem_filter.mpr ⟨mem',?_⟩,child⟩
  simp [key]

theorem late_child (pos : 0 < i) (hi : i < 2*(Columns14.Trial.sites l)) (hp : 0 < p) (bit1 : bit ≤ 1)
    (eq : i = 2*p+bit) (req : l.trial_NodeRequest i q)
    (mem : ((Columns14.Trial.pair l) p a b,d) ∈ L.take cutoff)
    (seen : (q,if bit = 0 then a else b) ∈ L)
    (late : (q,if bit = 0 then a else b) ∉ L.take cutoff) : Hit l L i := by
  have lvl : i.log2 = p.log2+1 := eq.symm ▸ child_log p bit hp bit1
  have le := ((Nat.log2_eq_iff hp.ne').mp rfl).1
  have idx : offset i = 2 * offset p + bit := by
    unfold offset
    rw [lvl,pow_succ]
    omega
  have side : offset i % 2 = bit := by omega
  have parent : offset i / 2 = offset p := by omega
  apply late_generic pos hi req mem seen late
  · have key := classify_request hp (by omega : p < 2*(Columns14.Trial.sites l))
      (q := (Columns14.Trial.pair l) p a b) (.inl ⟨a,b,rfl⟩)
    rw [key,pair_length,lvl,parent,Nat.add_sub_cancel]
    rfl
  · have w : (Columns14.Trial.width l) i = (Columns14.Trial.width l) (2*p) := by
      rcases (by omega : bit = 0 ∨ bit = 1) with rfl|rfl
      · rw [eq,Nat.add_zero]
      · rw [eq,trial_sibling_width l hp]
    rw [side,node_width,w]
    exact pair_child l p a b bit

theorem hit_of_late (pos : 0 < i) (hi : i < 2*(Columns14.Trial.sites l))
    (late : l.trial_LateEdge root L cutoff i) : Hit l L i := by
  obtain ⟨p,a,b,d,q,req,mem,link,branch⟩ := late
  rcases branch with ⟨eq,seen,miss⟩|⟨eq,seen,miss⟩
  · exact late_child (l := l) (i := i) (p := p) (a := a) (b := b) (d := d) (bit := 0) pos hi link.positive (by decide) eq req mem seen miss
  · exact late_child (l := l) (i := i) (p := p) (a := a) (b := b) (d := d) (bit := 1) pos hi link.positive (by decide) eq req mem seen miss

end
end Packed674.JointBinding

namespace Packed674.JointBinding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p s cutoff : Nat} {L R : Log} {root : Digest}

attribute [local irreducible] Columns14.Trial.pair classify trimMchg childMchg Layer.trial_LateEdge canonical

theorem late_request (le : cutoff ≤ R.length) (sub : List.IsPrefix R L) (clean : ¬Lvm.FS.FullBad L)
    (top : ¬ragBadTop28 L) (hp : p < (Columns14.Trial.sites l)) (miss : p ∉ exceptions l R)
    (eq : (Columns14.Trial.leaf l) p / 2^s = i) (pos : 0 < i) (late : l.trial_LateEdge root L cutoff i) :
    ∃ q a, l.trial_NodeRequest i q ∧ (q,a) ∈ L ∧ (q,a) ∉ R ∧ (Columns14.Trial.width l) i < 31 ∧
      canonical l (L.take cutoff) root i = some (trimMchg ((Columns14.Trial.width l) i) a) := by
  have clear := unique_cut le sub clean hp miss root
  have hi : i < 2*(Columns14.Trial.sites l) := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.trial_leaf_range p hp).2
  have hit := hit_of_late pos hi late
  have same : R.take cutoff = L.take cutoff := by
    obtain ⟨suffix,rfl⟩ := sub
    rw [List.take_append_of_le_length le]
  unfold Layer.trial_LateEdge at late
  obtain ⟨j,a,b,d,q,req,mem,link,branch⟩ := late
  have h : 1 < i := by
    have := link.positive
    rcases branch with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have narrow := narrow_hit top h hit
  have no : ¬l.trial_LateEdge root R cutoff i := fun bad =>
    miss (except_hit hp eq h (hit_of_late pos hi bad))
  unfold Layer.trial_LateEdge at no
  rw [same] at no
  rcases branch with ⟨hi',seen,ne⟩|⟨hi',seen,ne⟩
  · have use : JointBinding.Linked l root (L.take cutoff) i a := hi'.symm ▸ link.left mem
    exact ⟨q,a,req,seen,fun old => no ⟨j,a,b,d,q,req,mem,link,.inl ⟨hi',old,ne⟩⟩,narrow,
      canonical_eq hp eq clear use⟩
  · have use : JointBinding.Linked l root (L.take cutoff) i b := hi'.symm ▸ link.right mem
    exact ⟨q,b,req,seen,fun old => no ⟨j,a,b,d,q,req,mem,link,.inr ⟨hi',old,ne⟩⟩,narrow,
      canonical_eq hp eq clear use⟩

end
end Packed674.JointBinding
