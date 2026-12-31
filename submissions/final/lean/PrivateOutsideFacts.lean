import PrivateOutsideRoot
namespace Packed674.Columns14.Outside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Input LeanVM.Parameters Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L : Log} {pi : Proof} {c : Digest} {k : Fin 3} {r : Digest}

theorem one_sub (L : Log) (c : Digest) (bytes : JointInput.RootBytes k pi r)
    (j : JointDomain.Position k) : one L (tree k) r j.val ⊆ support L c pi := by
  intro x hx
  apply layer_sub L c pi k
  unfold layer
  rw [root_eq bytes]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,hx⟩)

theorem points (L : Log) (c : Digest) (bytes : JointInput.RootBytes k pi r)
    (j : JointDomain.Position k) :
    ((tree k).point j.val).runLog (short L c pi) = ((tree k).point j.val).runLog L := by
  unfold Layer.point
  rw [OProg.runLog,OProg.runLog]
  have eq : ((short L c pi).find? fun e => e.1 = (tree k).domainQuery j.val) =
      (L.find? fun e => e.1 = (tree k).domainQuery j.val) := by
    apply filtered_find
    intro e he
    have q := List.find?_some he
    simp only [decide_eq_true_eq] at q
    refine decide_eq_true ⟨one_sub L c bytes j (List.mem_append_right _ ?_),?_⟩
    · rw [he]; simp
    · rw [q,domainQuery,ByteArray.size_append]
      have h : (ByteArray.mk (enc64 (j.val / 4)).toArray).size = 8 := by simp [ByteArray.size,enc64]
      rw [h]
      cases tree k <;> decide
  simp only [eq,OProg.runLog]

theorem rows (L : Log) (c : Digest) (bytes : JointInput.RootBytes k pi r)
    (j : JointDomain.Position k) (n : Nat) :
    (tree k).trial_prefixRow ((L.take n).filter (keep (support L c pi))) r j.val =
      (tree k).trial_prefixRow (L.take n) r j.val := by
  apply row_filter (R := L.drop n)
  · rw [List.take_append_drop]
    exact fun _ hx => one_sub L c bytes j (List.mem_append_left _ hx)
  · have cap : j.val < 2^24 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
    have sz : Trial.leaf (tree k) j.val < 2^32 := by
      generalize j.val = p at cap ⊢
      unfold Trial.leaf
      by_cases small : p < Trial.deep (tree k)
      · rw [ite_eq_left small]
        cases tree k <;> simp only [Trial.depth] <;> omega
      · rw [ite_eq_right small]
        have n : Trial.sites (tree k) ≤ 2^24 := by cases tree k <;> decide
        omega
    by_cases hz : Trial.leaf (tree k) j.val = 0
    · rw [hz]; decide
    exact (Nat.log2_lt hz).mpr sz

theorem source (c : Digest) {p : Array FE2} (h : PolyLog.Source k pi L p) :
    PolyLog.Source k pi (short L c pi) p := by
  unfold PolyLog.Source at h ⊢
  split at h
  next hk =>
    subst k
    rw [ite_eq_left rfl]
    obtain ⟨fits,nd,j,sz,tag,val⟩ := h
    have he : atBytes pi PolyLog.tokenAt = L[j.val].2 := by
      unfold atBytes
      rw [tag]
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_ofFn,getElem!_pos _ i (by simp [ByteArray.size,hi])]
      rfl
    have mem : L[j.val] ∈ short L c pi :=
      List.mem_filter.mpr ⟨List.getElem_mem _,decide_eq_true ⟨by simp [support,he],by omega⟩⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    have sub : (short L c pi).Sublist L := List.filter_sublist
    refine ⟨fits,nd.sublist (sub.map _),⟨i,hi⟩,?_⟩
    dsimp only
    rw [eq]
    exact ⟨sz,tag,val⟩
  next hk => rw [ite_eq_right hk]; exact h

theorem layer_facts (c : Digest) (later : Later pi L) (nd : (L.map Prod.snd).Nodup)
    {b : BEEP.Block} {p : Array FE2} {P : E2[X]} {T : Tup E2 4}
    (h : TrialLayerFacts pi L k b p P T) : TrialLayerFacts pi (short L c pi) k b p P T := by
  obtain ⟨j,r,x,bytes,high,entry,m⟩ := h
  obtain ⟨u,new,eq⟩ := root_filter c later nd bytes entry
  refine ⟨u,r,x,bytes,source c high,new,?_⟩
  rw [eq]
  have site : trial_sites k ((L.take (j.val+1)).filter (keep (support L c pi))) r x b.challenges P =
      trial_sites k (L.take (j.val+1)) r x b.challenges P := by
    ext z
    simp only [trial_sites,Finset.mem_filter,rows L c bytes z]
  refine ⟨m.degree,?_,m.distinct,by rw [site]; exact m.enough,?_,?_⟩
  · intro z t ht
    exact m.points z t ((points L c bytes z).symm.trans ht)
  · rw [site]
    simpa only [points L c bytes] using m.hidden
  · intro pos dom hp hd
    rw [site] at hp
    simpa only [rows L c bytes] using m.errors pos dom hp hd

end Packed674.Columns14.Outside
