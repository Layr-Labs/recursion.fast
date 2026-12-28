import PackedBundle0346

namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 7000

variable {l : Layer} {i p bit cutoff : Nat} {q : ByteArray} {L : Log} {a b d root : Digest}

attribute [local irreducible] Layer.pair classify trimMchg childMchg

private theorem earlier_in {α : Type} {xs : List α} {x : α} {t : Nat} (le : cutoff ≤ t)
    (h : x ∈ xs.take cutoff) : x ∈ xs.take t := by
  obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp h
  have lt : j < cutoff := by rw [List.length_take] at hj; omega
  exact List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take] at hj ⊢; omega,by
    rw [List.getElem_take] at hget ⊢
    exact hget⟩

private theorem late_generic {q' : ByteArray} {c : Digest}
    (pos : 0 < i) (hi : i < 2*l.count) (req : l.NodeRequest i q)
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

theorem late_child (pos : 0 < i) (hi : i < 2*l.count) (hp : 0 < p) (bit1 : bit ≤ 1)
    (eq : i = 2*p+bit) (req : l.NodeRequest i q)
    (mem : (l.pair p a b,d) ∈ L.take cutoff)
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
  · have key := classify_request hp (by omega : p < 2*l.count)
      (q := l.pair p a b) (.inl ⟨a,b,rfl⟩)
    rw [key,pair_length,lvl,parent,Nat.add_sub_cancel]
    rfl
  · have w : l.width i = l.width (2*p) := by
      rcases (by omega : bit = 0 ∨ bit = 1) with rfl|rfl
      · rw [eq,Nat.add_zero]
      · rw [eq,sibling_width l hp]
    rw [side,node_width,w]
    exact pair_child l p a b bit

theorem hit_of_late (pos : 0 < i) (hi : i < 2*l.count)
    (late : l.LateEdge root L cutoff i) : Hit l L i := by
  obtain ⟨p,a,b,d,q,req,mem,link,branch⟩ := late
  rcases branch with ⟨eq,seen,miss⟩|⟨eq,seen,miss⟩
  · exact late_child (l := l) (i := i) (p := p) (a := a) (b := b) (d := d) (bit := 0) pos hi link.positive (by decide) eq req mem seen miss
  · exact late_child (l := l) (i := i) (p := p) (a := a) (b := b) (d := d) (bit := 1) pos hi link.positive (by decide) eq req mem seen miss

end
end Packed674.Binding
