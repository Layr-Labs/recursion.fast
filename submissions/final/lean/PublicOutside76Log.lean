import PublicFinish76
import ExtractOpening76Tape
section
section
namespace Packed674.Columns14.PublicOutside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
variable (v : Proof)
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L : Log} {pi : Proof} {c : Digest}
theorem clean_short (clean : ¬ FullBad L) : ¬ FullBad (short v L c pi) := by
  have sub : (short v L c pi).Sublist L := List.filter_sublist
  have fst : (L.map Prod.fst).Nodup := by by_contra h; exact clean (.inl h)
  have snd : (L.map Prod.snd).Nodup := by by_contra h; exact clean (.inr (.inl h))
  rintro (a|a|⟨i,j,ij,hj,w⟩)
  · exact a (fst.sublist (sub.map _))
  · exact a (snd.sublist (sub.map _))
  obtain ⟨f,h⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp sub
  let a : Fin (short v L c pi).length := ⟨i,by omega⟩
  let b : Fin (short v L c pi).length := ⟨j,hj⟩
  apply clean
  refine .inr (.inr ⟨(f a).val,(f b).val,f.monotone (show a ≤ b from ij),(f b).isLt,?_⟩)
  change InWins ((short v L c pi).get b).2 ((short v L c pi).get a).1 at w
  rw [h a,h b] at w
  exact w
theorem short_domain (c : Digest) (clean : ¬ FullBad L) (hp : pi.size ≤ 8*outCap) :
    InDomFinal c pi (short v L c pi) := by
  have cap (e) (he : e ∈ short v L c pi) : e.1.size ≤ 2^20 :=
    (of_decide_eq_true (show decide (e.2 ∈ support v L c pi ∧ e.1.size ≤ 2^20) = true from
      (List.mem_filter.mp he).2)).2
  refine ⟨hp,fun e he => lt_of_le_of_lt (cap e he) (by decide),?_⟩
  have nd : ((short v L c pi).map Prod.snd).Nodup := by
    by_contra h
    exact clean_short v clean (.inr (.inl h))
  have sub : ((short v L c pi).map Prod.snd).toFinset ⊆ (support v L c pi).toFinset := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (of_decide_eq_true
      (show decide (e.2 ∈ support v L c pi ∧ e.1.size ≤ 2^20) = true from
        (List.mem_filter.mp he).2)).1
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup nd,List.length_map] at h
  have bound := h.trans (support_bound v L c pi)
  have loglen (R : Log) (hr : R ⊆ short v L c pi) :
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
end Packed674.Columns14.PublicOutside
end
section
namespace Packed674.Columns14.PublicOutside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
variable (v : Proof)
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open PublicChain
variable {L : Log} {pi : Proof} {c : Digest}
theorem replay_eq (n : Nat) (hn : n < 277) :
    fmAns (PublicChain.target (v)) zeroDL (short v L c pi) n =
      fmAns (PublicChain.target (v)) zeroDL L n := by
  let T := PublicChain.target (v)
  have size (i : Nat) (s : Digest) : (T i s).size ≤ 2^20 := by
    unfold T PublicChain.target
    split
    · decide
    · obtain ⟨_,_,cap⟩ := span_valid i
      rw [ByteArray.size_append,show (digestBytes s).size = 32 from s.size_toArray,
        Machine.Chain.piece, ByteArray.size_extract]
      omega
  have retain (i : Nat) (hi : i < 277) (e : ByteArray × Digest) (sz : e.1.size ≤ 2^20)
      (ans : fmAns T zeroDL L i = some e.2) : keep (support v L c pi) e = true := by
    refine decide_eq_true ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_)),sz⟩
    apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,ans⟩
  induction n with
  | zero =>
    rw [fmAns,fmAns]
    apply congrArg (Option.map Prod.snd)
    apply filtered_find
    intro e he
    have eq := List.find?_some he
    simp only [decide_eq_true_eq] at eq
    exact retain 0 hn e (by rw [eq]; exact size ..) (by rw [fmAns,he]; rfl)
  | succ n ih =>
    rw [fmAns,fmAns,ih (by omega)]
    cases a : fmAns (PublicChain.target (v)) zeroDL L n with
    | none => rfl
    | some s =>
      simp only [Option.bind]
      apply congrArg (Option.map Prod.snd)
      apply filtered_find
      intro e he
      have eq := List.find?_some he
      simp only [decide_eq_true_eq] at eq
      refine retain _ hn e (by rw [eq]; exact size ..) ?_
      unfold T
      rw [fmAns,a]
      simp only [Option.bind,he,Option.map_some]
theorem captured (k : Fin 3) (cs : Array (FE2 × FE2))
    (h : Captured L v k cs) : Captured (short v L c pi) v k cs := by
  refine ⟨h.1,fun j => ?_⟩
  obtain ⟨a,b,ha,hb,ea,eb⟩ := h.2 j
  have d : shiftAt k j.val ≤ 15 := by unfold shiftAt; split; decide; unfold Machine.Chain.delta; split <;> decide
  have top : startAt k ≤ 260 := by fin_cases k <;> decide
  have bound : atPair k j.val + 1 < 277 := by unfold atPair; omega
  exact ⟨a,b,(replay_eq v (atPair k j.val) (by omega)).trans ha,(replay_eq v (atPair k j.val+1) bound).trans hb,ea,eb⟩
end Packed674.Columns14.PublicOutside
end
section
namespace Packed674.Columns14.PublicOutside
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.Inner4Ary
open _root_.Trial.Entry
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
variable {L : Log} {D : List Digest}
theorem first_kept {q : ByteArray} {d : Digest} (h : firstAnswer L q = some d)
    (len : q.size ≤ 2^20) (mem : d ∈ D) :
    firstAnswer (L.filter (keep D)) q = some d := by
  unfold firstAnswer at h ⊢
  refine Eq.trans (congrArg (Option.map Prod.snd) (filtered_find ?_)) h
  intro e he
  have eq := List.find?_some he
  simp only [decide_eq_true_eq] at eq
  rw [he,Option.map_some,Option.some.injEq] at h
  exact decide_eq_true ⟨h.symm ▸ mem,by rw [eq]; exact len⟩
theorem follow_kept (n x : Nat) (sub : traceD L n x ⊆ D) :
    follow (L.filter (keep D)) n x = follow L n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [follow,follow]
    have len : (_root_.Trial.bytes 32 x).size ≤ 2^20 := by
      rw [PublicPrefix.bytes_size]; decide
    cases h : firstAnswer L (_root_.Trial.bytes 32 x) with
    | none =>
      have same : firstAnswer (L.filter (keep D)) (_root_.Trial.bytes 32 x) = none := by
        unfold firstAnswer at h ⊢
        rw [filtered_find]
        · exact h
        · intro e he; rw [he] at h; contradiction
      rw [same]
      rfl
    | some d =>
      rw [traceD,h] at sub
      rw [first_kept h len (sub (List.mem_cons_self ..))]
      simp only [bind,Option.bind_some,ih _ (fun _ hx => sub (List.mem_cons_of_mem _ hx))]
theorem prior (v : Proof) {c : Digest} {pi : Proof} {p : PrefixData}
    (h : recoverPrefix true c pi L = some p) :
    recoverPrefix true c pi (short v L c pi) = some p := by
  let w := pi.extract (pi.size-59) pi.size
  let u := _root_.Trial.unpack 20 20 (_root_.Trial.number w)
  have sub : traceInit L c pi ⊆ support v L c pi := fun _ hx =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hx)))
  unfold traceInit at sub
  dsimp only at sub
  rw [h] at sub
  have a := follow_kept (L := L) 6 u.1
    (fun _ hx => sub (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
  have b := follow_kept (L := L) 3 u.2
    (fun _ hx => sub (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
  unfold recoverPrefix at h ⊢
  simp only [bind,Option.bind_eq_some_iff,guard,Option.pure_def] at h
  obtain ⟨_,hg,x,hx,y,hy,d,hd,st,hs,hp⟩ := h
  have hw : w.size = 59 := by split at hg <;> first | contradiction | exact ‹_ ∧ _›.1
  cases hp
  have hd' := first_kept hd (by decide)
    (sub (List.mem_append_left _ (List.mem_append_right _ (by rw [hd]; simp))))
  have hs' := first_kept hs (by rw [boundSeed_size _ _ _ _ hw]; decide)
    (sub (List.mem_append_right _ (by simp)))
  simp only [bind,Option.bind_eq_some_iff,guard,Option.pure_def]
  exact ⟨_,hg,x,a.trans hx,y,b.trans hy,d,hd',st,hs',rfl⟩
end Packed674.Columns14.PublicOutside
end
end
section
namespace Packed674.Columns14.PublicOutside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
variable (v : Proof)
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Input LeanVM.Parameters Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L : Log} {pi : Proof} {c : Digest} {k : Fin 3} {r : Digest}
theorem one_sub (L : Log) (c : Digest) (bytes : PublicInput.RootBytes k pi r)
    (j : Opening76Domain.Position k) : one L (tree k) r j.val ⊆ support v L c pi := by
  intro x hx
  apply layer_sub v L c pi k
  unfold layer
  rw [root_eq bytes]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,hx⟩)
theorem points (L : Log) (c : Digest) (bytes : PublicInput.RootBytes k pi r)
    (j : Opening76Domain.Position k) :
    ((tree k).point j.val).runLog (short v L c pi) = ((tree k).point j.val).runLog L := by
  unfold Layer.point
  rw [OProg.runLog,OProg.runLog]
  have eq : ((short v L c pi).find? fun e => e.1 = (tree k).domainQuery j.val) =
      (L.find? fun e => e.1 = (tree k).domainQuery j.val) := by
    apply filtered_find
    intro e he
    have q := List.find?_some he
    simp only [decide_eq_true_eq] at q
    refine decide_eq_true ⟨one_sub v L c bytes j (List.mem_append_right _ ?_),?_⟩
    · rw [he]; simp
    · rw [q,domainQuery,ByteArray.size_append]
      have h : (ByteArray.mk (enc64 (j.val / 4)).toArray).size = 8 := by simp [ByteArray.size,enc64]
      rw [h]
      cases tree k <;> decide
  simp only [eq,OProg.runLog]
theorem rows (L : Log) (c : Digest) (bytes : PublicInput.RootBytes k pi r)
    (j : Opening76Domain.Position k) (n : Nat) :
    (tree k).public_prefixRow ((L.take n).filter (keep (support v L c pi))) r j.val =
      (tree k).public_prefixRow (L.take n) r j.val := by
  apply row_filter (R := L.drop n)
  · rw [List.take_append_drop]
    exact fun _ hx => one_sub v L c bytes j (List.mem_append_left _ hx)
  · have cap : j.val < 23592960 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
    have sz : _root_.Trial.Entry.Opening.leaf (tree k) j.val < 2^32 := by
      generalize j.val = p at cap ⊢
      unfold _root_.Trial.Entry.Opening.leaf
      by_cases small : p < _root_.Trial.Entry.Opening.deep (tree k)
      · rw [ite_eq_left small]
        cases tree k <;> simp only [_root_.Trial.Entry.Opening.depth] <;> omega
      · rw [ite_eq_right small]
        have n : _root_.Trial.Entry.Opening.sites (tree k) ≤ 23592960 := by cases tree k <;> decide
        omega
    by_cases hz : _root_.Trial.Entry.Opening.leaf (tree k) j.val = 0
    · rw [hz]; decide
    exact (Nat.log2_lt hz).mpr sz
theorem source (c : Digest) {p : Array FE2} (h : PublicPolyLog.Source k pi L p) :
    PublicPolyLog.Source k pi (short v L c pi) p := by
  unfold PublicPolyLog.Source at h ⊢
  split at h
  next hk =>
    subst k
    rw [ite_eq_left rfl]
    obtain ⟨fits,nd,j,sz,tag,val⟩ := h
    have he : atBytes pi PublicPolyLog.tokenAt = L[j.val].2 := by
      unfold atBytes
      rw [tag]
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_ofFn,getElem!_pos _ i (by simp [ByteArray.size,hi])]
      rfl
    have mem : L[j.val] ∈ short v L c pi :=
      List.mem_filter.mpr ⟨List.getElem_mem _,decide_eq_true ⟨by simp [support,he],by omega⟩⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    have sub : (short v L c pi).Sublist L := List.filter_sublist
    refine ⟨fits,nd.sublist (sub.map _),⟨i,hi⟩,?_⟩
    dsimp only
    rw [eq]
    exact ⟨sz,tag,val⟩
  next hk => rw [ite_eq_right hk]; exact h
theorem layer_facts (c : Digest) (later : Later pi L) (nd : (L.map Prod.snd).Nodup)
    {cs : Array (FE2 × FE2)} {p : Array FE2} {P : E2[X]} {T : Tup E2 4}
    (h : PublicLayerFacts pi L k cs p P T) : PublicLayerFacts pi (short v L c pi) k cs p P T := by
  obtain ⟨j,r,x,bytes,high,entry,m⟩ := h
  obtain ⟨u,new,eq⟩ := root_filter v c later nd bytes entry
  refine ⟨u,r,x,bytes,source v c high,new,?_⟩
  rw [eq]
  have site : public_sites k ((L.take (j.val+1)).filter (keep (support v L c pi))) r x cs P =
      public_sites k (L.take (j.val+1)) r x cs P := by
    ext z
    simp only [public_sites,Finset.mem_filter,rows v L c bytes z]
  refine ⟨m.degree,?_,m.distinct,by rw [site]; exact m.enough,?_,?_⟩
  · intro z t ht
    exact m.points z t ((points v L c bytes z).symm.trans ht)
  · rw [site]
    simpa only [points v L c bytes] using m.hidden
  · intro pos dom hp hd
    rw [site] at hp
    simpa only [rows v L c bytes] using m.errors pos dom hp hd
end Packed674.Columns14.PublicOutside
end
