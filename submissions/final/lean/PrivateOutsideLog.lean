import PrivateOutsideSupport
namespace Packed674.Columns14.Outside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L : Log} {pi : Proof} {c : Digest}

theorem clean_short (clean : ¬ FullBad L) : ¬ FullBad (short L c pi) := by
  have sub : (short L c pi).Sublist L := List.filter_sublist
  have fst : (L.map Prod.fst).Nodup := by by_contra h; exact clean (.inl h)
  have snd : (L.map Prod.snd).Nodup := by by_contra h; exact clean (.inr (.inl h))
  rintro (a|a|⟨i,j,ij,hj,w⟩)
  · exact a (fst.sublist (sub.map _))
  · exact a (snd.sublist (sub.map _))
  obtain ⟨f,h⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp sub
  let a : Fin (short L c pi).length := ⟨i,by omega⟩
  let b : Fin (short L c pi).length := ⟨j,hj⟩
  apply clean
  refine .inr (.inr ⟨(f a).val,(f b).val,f.monotone (show a ≤ b from ij),(f b).isLt,?_⟩)
  change InWins ((short L c pi).get b).2 ((short L c pi).get a).1 at w
  rw [h a,h b] at w
  exact w

theorem short_domain (c : Digest) (clean : ¬ FullBad L) (hp : pi.size ≤ 8*outCap) :
    InDomFinal c pi (short L c pi) := by
  have cap (e) (he : e ∈ short L c pi) : e.1.size ≤ 2^20 :=
    (of_decide_eq_true (show decide (e.2 ∈ support L c pi ∧ e.1.size ≤ 2^20) = true from
      (List.mem_filter.mp he).2)).2
  refine ⟨hp,fun e he => lt_of_le_of_lt (cap e he) (by decide),?_⟩
  have nd : ((short L c pi).map Prod.snd).Nodup := by
    by_contra h
    exact clean_short clean (.inr (.inl h))
  have sub : ((short L c pi).map Prod.snd).toFinset ⊆ (support L c pi).toFinset := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (of_decide_eq_true
      (show decide (e.2 ∈ support L c pi ∧ e.1.size ≤ 2^20) = true from
        (List.mem_filter.mp he).2)).1
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup nd,List.length_map] at h
  have bound := h.trans (support_bound L c pi)
  have loglen (R : Log) (hr : R ⊆ short L c pi) :
      (logWords R).length ≤ 1 + R.length * 2^18 := by
    induction R with
    | nil => simp [logWords]
    | cons e R ih =>
      have he := cap e (hr (by simp))
      specialize ih (fun _ hx => hr (List.mem_cons_of_mem _ hx))
      simp only [logWords,List.length_cons,List.flatMap_cons,List.length_append,bytesWords,
        packBytes,List.length_map,List.length_range,Array.length_toList,Vector.length_toList,
        Nat.succ_mul] at ih ⊢
      change e.1.data.size ≤ 2^20 at he
      omega
  have le := loglen _ (List.Subset.refl _)
  simp only [extractorInput,List.length_append,bytesWords,List.length_cons,packBytes,List.length_map,
    List.length_range,Array.length_toList,Vector.length_toList]
  change pi.data.size ≤ 8*outCap at hp
  unfold outCap at hp
  omega

end Packed674.Columns14.Outside
