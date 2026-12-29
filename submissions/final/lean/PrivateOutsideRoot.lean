import PrivateOutsideSupport
namespace Packed674.Columns14.Outside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L : Log} {pi : Proof} {c : Digest} {k : Fin 3} {r : Digest}

def Later (pi : Proof) (L : Log) : Prop :=
  ∀ (k : Fin 3) (r : Digest) (j : Fin L.length), JointInput.RootBytes k pi r →
    TrialRoot (tree k) L r j → ∃ i : Fin L.length, j.val < i.val ∧ L[i.val].1.size ≤ 2^20

theorem tail_kept (c : Digest) (pi : Proof) (j : Nat) (i : Fin L.length)
    (lt : j ≤ i.val) (cap : L[i.val].1.size ≤ 2^20) :
    0 < ((L.drop j).filter (keep (support L c pi))).length := by
  let f := fun e : ByteArray × Digest => decide (e.1.size ≤ 2^20)
  have mem : L[i.val] ∈ (L.drop j).reverse := by
    rw [List.mem_reverse]
    exact List.mem_iff_getElem.mpr ⟨i.val-j,by simp; omega,by simp only [List.getElem_drop,Nat.add_sub_of_le lt]⟩
  cases h : (L.drop j).reverse.find? f with
  | none => exact False.elim (List.find?_eq_none.mp h _ mem (decide_eq_true cap))
  | some e =>
    have eq : L.reverse.find? f = some e := by
      conv => lhs; rw [← List.take_append_drop j L,List.reverse_append,List.find?_append,h]
      rfl
    apply List.length_pos_of_mem (a := e)
    refine List.mem_filter.mpr ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some h),?_⟩
    refine decide_eq_true ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ?_)),
      by have key := List.find?_some h; simpa [f] using key⟩
    unfold tailAnswer
    rw [eq]
    simp

theorem root_eq (bytes : JointInput.RootBytes k pi r) : atBytes pi (JointInput.rootOffset k) = r := by
  obtain ⟨⟨u,uf,uk,_,rfl⟩⟩ := bytes
  simp only [atBytes,Wire.seedRoot,uf,uk]

theorem layer_sub (L : Log) (c : Digest) (pi : Proof) (k : Fin 3) : layer L pi k ⊆ support L c pi := by
  intro x hx
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,List.mem_finRange _,hx⟩))

theorem root_filter (c : Digest) (later : Later pi L) (nd : (L.map Prod.snd).Nodup)
    {j : Fin L.length} (bytes : JointInput.RootBytes k pi r) (entry : TrialRoot (tree k) L r j) :
    ∃ u : Fin (short L c pi).length, TrialRoot (tree k) (short L c pi) r u ∧
      (short L c pi).take (u.val+1) = (L.take (j.val+1)).filter (keep (support L c pi)) := by
  let g := keep (support L c pi)
  let a := (L.take j.val).filter g
  let b := (L.drop (j.val+1)).filter g
  obtain ⟨x,y,hxy⟩ := entry.query
  obtain ⟨i,hi,cap⟩ := later k r j bytes entry
  have pos : 0 < b.length := tail_kept c pi _ i hi cap
  have hk : g L[j.val] = true := by
    rw [hxy]
    refine decide_eq_true ⟨layer_sub L c pi k (by simp [layer,root_eq bytes]),?_⟩
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    have hsz : (Trial.header (tree k) 1).size = 5 := by simp [Trial.header,ByteArray.size]
    change (Trial.pair (tree k) 1 x y).size ≤ 2^20
    simp only [Trial.pair,ByteArray.size_append,size,hsz]
    decide
  have eq : short L c pi = a ++ L[j.val] :: b := by
    change L.filter g = _
    conv => lhs; arg 2; rw [← List.take_append_drop j.val L,List.drop_eq_getElem_cons j.isLt]
    rw [List.filter_append,List.filter_cons_of_pos hk]
  have len : a.length+1 < (short L c pi).length := by rw [eq,List.length_append,List.length_cons]; omega
  let u : Fin (short L c pi).length := ⟨a.length,by omega⟩
  have hit : (short L c pi)[u.val] = (Trial.pair (tree k) 1 x y,r) := by
    change (short L c pi)[a.length] = _
    simp [eq,hxy]
  refine ⟨u,⟨⟨x,y,hit⟩,len,?_⟩,?_⟩
  · intro z hz
    have sub : (short L c pi).Sublist L := List.filter_sublist
    apply Fin.ext
    apply ((nd.sublist (sub.map Prod.snd)).getElem_inj_iff (hi := by simp) (hj := by simp)).mp
    simp only [List.getElem_map,hit,hz]
  · change (short L c pi).take (a.length+1) = _
    rw [eq,List.take_add_one (l := L),List.getElem?_eq_getElem j.isLt,List.filter_append]
    simp [List.take_append,show keep (support L c pi) L[j.val] = true from hk,a,g]

end Packed674.Columns14.Outside
