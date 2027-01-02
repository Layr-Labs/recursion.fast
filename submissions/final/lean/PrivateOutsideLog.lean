import PrivateGood
section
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
end
section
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
end
section
namespace Packed674.Columns14.Outside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open SharedChain
variable {L : Log} {pi : Proof} {c : Digest}
theorem replay_eq (n : Nat) (hn : n < 274) :
    fmAns (SharedChain.target (PrivateEntry.replayPrefix c pi)) zeroDL (short L c pi) n =
      fmAns (SharedChain.target (PrivateEntry.replayPrefix c pi)) zeroDL L n := by
  let T := SharedChain.target (PrivateEntry.replayPrefix c pi)
  have size (i : Nat) (s : Digest) : (T i s).size ≤ 2^20 := by
    unfold T SharedChain.target
    split
    · decide
    · obtain ⟨_,_,cap⟩ := span_valid i
      rw [ByteArray.size_append,show (digestBytes s).size = 32 from s.size_toArray,
        Machine.Chain.piece, ByteArray.size_extract]
      omega
  have retain (i : Nat) (hi : i < 274) (e : ByteArray × Digest) (sz : e.1.size ≤ 2^20)
      (ans : fmAns T zeroDL L i = some e.2) : keep (support L c pi) e = true := by
    refine decide_eq_true ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_)),sz⟩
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
    cases a : fmAns (SharedChain.target (PrivateEntry.replayPrefix c pi)) zeroDL L n with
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
theorem history {e : BEEP.Execution} (h : Input.TrialCaptured c pi L e) :
    Input.TrialCaptured c pi (short L c pi) e := by
  intro k
  refine ⟨(h k).1,fun j => ?_⟩
  obtain ⟨a,b,ha,hb,ea,eb⟩ := (h k).2 j
  have d : Machine.Chain.delta j.val ≤ 15 := by unfold Machine.Chain.delta; split <;> decide
  have top : startAt k ≤ 257 := by fin_cases k <;> decide
  exact ⟨a,b,(replay_eq (startAt k + Machine.Chain.delta j.val) (by omega)).trans ha,(replay_eq (startAt k + Machine.Chain.delta j.val+1) (by omega)).trans hb,ea,eb⟩
end Packed674.Columns14.Outside
end
section
namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters Lvm6.UnifiedPot
open Machine Unified.Terminal Unified.Emit Lvm.Bip Lvm.FS Lvm6.Inner4Ary.Whir4Ext
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.Shared.PrivateGrid (good checked_packet)
open Internal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
def projected (c : Digest) (pi : Proof) (L : Log) : Option Wit :=
  let inp := extractorInput c pi (Outside.short L c pi)
  decodeWit (semXIR inp.toArray Tagged.trial_terminal (initStFinal inp)).o.toList
attribute [local irreducible] packet semXIR decodeWit Tagged.trial_terminal Install.finish
  liveOk checkedData Internal.expand Internal.unpack Internal.verify V.flagB
  good recover extend extract Outside.short
theorem projected_rel (outside : Digest → Proof → Log → Option Wit)
    {vk c : Digest} {pi : Proof} {L : Log} (clean : ¬ FullBad L) (hb : Cert.isB pi = true)
    (accepted : (dispatch vk c pi).runLog L = some true) (later : Outside.Later pi L)
    (recovered : ∀ logical front, Internal.unpack vk c pi = some logical → Internal.expand logical = some front →
      Recovered L c pi front) :
    ∃ w, Rel (accV dispatch vk) c w ∧ projected c pi L = some w := by
  obtain ⟨flag,_,valid,ok⟩ := terminal_accepted hb accepted
  obtain ⟨_,logical,front,a,st,u,initial,last,r,eq,t,dec,exp,hdr,_,_,_,_,_,guard,_⟩ :=
    accepted_opening ok
  obtain ⟨len,_⟩ := layout_spec valid dec exp
  obtain ⟨e,T₀,T₁,T₂,facts,grid,result⟩ := (recovered logical front dec exp).rows
  have live := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).1
  simp only [V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨gs,ks⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := flag
  obtain ⟨h,checked⟩ := checked_packet live gs ks (header_key (expand_size exp) hdr) result grid
  have nd : (L.map Prod.snd).Nodup := by by_contra hn; exact clean (.inr (.inl hn))
  have small : Input.TrialFacts c pi (Outside.short L c pi) e T₀ T₁ T₂ :=
    ⟨Outside.history facts.history,Outside.layer_facts c later nd facts.last,
      Outside.layer_facts c later nd facts.middle,Outside.layer_facts c later nd facts.first⟩
  have pos : 0 < (Outside.short L c pi).length := by
    obtain ⟨j,_⟩ := small.first
    exact Nat.zero_lt_of_lt j.isLt
  refine ⟨_,checked_rel outside checked,?_⟩
  exact finish_prefix Input.TrialBeforeEmit Tagged.trial_terminal prefix_quiet terminal_eq
    (extractorInput c pi (Outside.short L c pi)) T₀ facts.first.degree checked
    (small.run len pos (Outside.clean_short clean) (Outside.short_domain c clean (layout_upper valid)))
end Packed674.Columns14.PrivateEntry
end
