import ProjectedTerminalSpec
namespace Lvm6.ProjectedRetro
open RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip Lvm6.Params17BS
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
def owner (L:Log) (a:Digest):ByteArray :=
  ((L.find? fun e => e.2=a).map Prod.fst).getD ByteArray.empty
def follow (L:Log):ℕ→Digest→Digest
  | 0,a => ProjectedTranscript.rootSlot (owner L a)
  | n+1,a => follow L n (ProjectedTranscript.previous (owner L a))
def drawRoot (L:Log) (gj:ℕ):Digest :=
  match L[gj]? with
  | some (q,_) => follow L (if q.size=40 then 113 else 114) (ProjectedTranscript.previous q)
  | none => default
def targets (L:Log) (tree d j:ℕ):Finset Digest :=
  ((Finset.range L.length).filter (isPassingDraw tree d j L)).biUnion fun gj =>
    reachDigestsAt (L.take gj) tree (drawRoot L gj) d j
def later (Lprev:Log) (q:ByteArray) (a:Digest):Prop :=
  match mchgMeta q with
  | some (_,tree,d,j,bw) =>
      1≤d∧bw < 248∧trimMchg bw a∈targets Lprev tree d j
  | none => False
def Retro (L:Log):Prop :=
  ∃ t < L.length,match L[t]? with
    | some (q,a) => later (L.take t) q a
    | none => False
theorem not_retro_nil : ¬ Retro []:=by
  rintro ⟨t,ht,_⟩; simp at ht
theorem not_retro_of_append {L suf:Log}
    (h : ¬ Retro (L ++ suf)) : ¬ Retro L:=by
  rintro ⟨t,ht,hhit⟩
  apply h
  refine ⟨t,by simp; omega,?_⟩
  rw [List.getElem?_append_left ht,List.take_append_of_le_length (by omega)]
  exact hhit
theorem retro_snoc_iff (L:Log) (q:ByteArray) (a:Digest) :
    Retro (L ++ [(q,a)])↔Retro L∨later L q a:=by
  constructor
  · rintro ⟨t,ht,hhit⟩
    simp only [List.length_append,List.length_singleton] at ht
    by_cases hlt:t < L.length
    · left
      rw [List.getElem?_append_left hlt,List.take_append_of_le_length (by omega)] at hhit
      exact ⟨t,hlt,hhit⟩
    · right
      have heq:t=L.length:=by omega
      subst heq
      rw [List.getElem?_concat_length,List.take_append_of_le_length le_rfl,List.take_length] at hhit
      exact hhit
  · rintro (⟨t,ht,hhit⟩ | hhit)
    · refine ⟨t,by simp; omega,?_⟩
      rw [List.getElem?_append_left ht,List.take_append_of_le_length (by omega)]
      exact hhit
    · refine ⟨L.length,by simp,?_⟩
      rw [List.getElem?_concat_length,List.take_append_of_le_length le_rfl,List.take_length]
      exact hhit
open Classical in
private theorem activeCount_eq_card_filter (active:Log→ByteArray→Prop) (L:Log) :
    activeCount active L =
      ((Finset.range L.length).filter fun t =>
        match L[t]? with | some (q,_) => active (L.take t) q | none => False).card:=by
  induction L using List.reverseRecOn with
  | nil => simp [activeCount_nil]
  | append_singleton L e ih =>
    rcases e with ⟨q,a⟩
    rw [activeCount_snoc,ih,List.length_append,List.length_singleton,Finset.range_add_one,
      Finset.filter_insert]
    have hnot:L.length∉(Finset.range L.length).filter (fun t =>
        match (L ++ [(q,a)])[t]? with | some (q',_) => active ((L ++ [(q,a)]).take t) q' | none => False):=by
      simp
    have hfilt:(Finset.range L.length).filter (fun t =>
          match (L ++ [(q,a)])[t]? with | some (q',_) => active ((L ++ [(q,a)]).take t) q' | none => False) =
        (Finset.range L.length).filter (fun t =>
          match L[t]? with | some (q',_) => active (L.take t) q' | none => False):=by
      refine Finset.filter_congr fun t ht => ?_
      have htl:t < L.length:=Finset.mem_range.mp ht
      rw [List.getElem?_append_left htl,List.take_append_of_le_length (by omega)]
    rw [List.getElem?_concat_length,List.take_append_of_le_length le_rfl,List.take_length]
    split_ifs with ha
    · rw [Finset.card_insert_of_notMem hnot,hfilt]
    · rw [hfilt,add_zero]
open Classical in
private theorem boundedCount_eq_card_filter (active:Log→ByteArray→Prop)
    (hit:Log→ByteArray→Digest→Prop) (M:ℕ) (L:Log)
    (hact:activeCount active L≤M) :
    boundedCount active hit M L =
      ((Finset.range L.length).filter fun t =>
        match L[t]? with | some (q,a) => active (L.take t) q∧hit (L.take t) q a | none => False).card:=by
  induction L using List.reverseRecOn with
  | nil => simp [boundedCount_nil]
  | append_singleton L e ih =>
    rcases e with ⟨q,a⟩
    have hact_snoc:activeCount active (L ++ [(q,a)])=activeCount active L + if active L q then 1 else 0 :=
      activeCount_snoc active L q a
    have hactL:activeCount active L≤M:=by omega
    rw [boundedCount_snoc,ih hactL,List.length_append,List.length_singleton,Finset.range_add_one,
      Finset.filter_insert]
    have hnot:L.length∉(Finset.range L.length).filter (fun t =>
        match (L ++ [(q,a)])[t]? with
        | some (q',a') => active ((L ++ [(q,a)]).take t) q'∧hit ((L ++ [(q,a)]).take t) q' a'
        | none => False):=by simp
    have hfilt:(Finset.range L.length).filter (fun t =>
          match (L ++ [(q,a)])[t]? with
          | some (q',a') => active ((L ++ [(q,a)]).take t) q'∧hit ((L ++ [(q,a)]).take t) q' a'
          | none => False) =
        (Finset.range L.length).filter (fun t =>
          match L[t]? with
          | some (q',a') => active (L.take t) q'∧hit (L.take t) q' a'
          | none => False):=by
      refine Finset.filter_congr fun t ht => ?_
      have htl:t < L.length:=Finset.mem_range.mp ht
      rw [List.getElem?_append_left htl,List.take_append_of_le_length (by omega)]
    rw [List.getElem?_concat_length,List.take_append_of_le_length le_rfl,List.take_length]
    by_cases h1:active L q∧hit L q a
    · have hltM:activeCount active L < M:=by rw [hact_snoc,ite_eq_left h1.1] at hact; omega
      rw [ite_eq_left ⟨h1.1,hltM,h1.2⟩,ite_eq_left h1,Finset.card_insert_of_notMem hnot,hfilt]
    · rw [ite_eq_right (fun h => h1 ⟨h.1,h.2.2⟩),ite_eq_right h1,hfilt,add_zero]
theorem card_retro_snoc {L:Log} {q:ByteArray}
    (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hoff : ¬ BadOff L) (hret : ¬ Retro L)
    (hlen:L.length < logCap) :
    (satisfying fun a:Digest => Retro (L ++ [(q,a)])).card ≤
      match mchgMeta q with
      | some (_,tree,d,_,bw) =>
          if 1≤d∧bw < 248 then mchgLMax tree d * mchgRMaxMC tree d * 2 ^ (256 - bw) else 0
      | none => 0:=by
  have hPow : ¬ BadPow L:=fun h => hoff (Or.inl h)
  have hL0 : ¬ BadLoad0 L:=fun h => hoff (Or.inr (Or.inl h))
  have hL1 : ¬ BadLoad1 L:=fun h => hoff (Or.inr (Or.inr (Or.inl h)))
  cases hm:mchgMeta q with
  | none =>
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
    rcases (retro_snoc_iff L q a).mp hbad with h1 | hhit
    · exact hret h1
    · unfold later at hhit; rw [hm] at hhit; exact hhit
  | some v =>
    rcases v with ⟨isInt,tree,d,j,bw⟩
    dsimp only
    by_cases hcond:1≤d∧bw < 248
    · rw [ite_eq_left hcond]
      obtain ⟨hd1,hbw28⟩:=hcond
      have hb:=mchgMeta_bounds hm
      have ht:tree < 3:=hb.1
      have hd2:d≤mchgTreeHt tree:=hb.2.1
      have hj:j < 2 ^ d:=hb.2.2.1
      have hbw_eq:bw=mchgBits tree d:=hb.2.2.2.1
      have hbw_ge:192≤bw:=hbw_eq ▸ (mchgBits_range ht hd2).1
      have hbw_le:bw≤256:=hbw_eq ▸ (mchgBits_range ht hd2).2
      have hp_mem:(tree,d)∈mchgTruncDepths:=mem_mchgTruncDepths ht hd1 hd2 (hbw_eq ▸ hbw28)
      set P0:=(Finset.range L.length).filter fun gj =>
        match L[gj]? with
        | some (_,a_g) => powOK6T (mchgQT.getD tree 0) a_g=true∧drawHitsNode tree d j a_g
        | none => False
      set P1:=(Finset.range L.length).filter fun gj =>
        match L[gj]? with
        | some (q_g,a_g) => isPowCont tree (L.take gj) q_g∧drawHitsNode tree d j a_g
        | none => False
      have hsub_pass:(Finset.range L.length).filter (isPassingDraw tree d j L) ⊆ P0∪P1:=by
        intro gj hgj
        obtain ⟨hgjR,hpd⟩:=Finset.mem_filter.mp hgj
        unfold isPassingDraw at hpd
        cases hget:L[gj]? with
        | none => rw [hget] at hpd; exact hpd.elim
        | some qa =>
          rw [hget] at hpd
          rcases hpd with ⟨hdraw,hpow | hcont⟩
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hgjR,?_⟩)
            rw [hget]; exact ⟨hpow,hdraw⟩
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hgjR,?_⟩)
            rw [hget]; exact ⟨hcont,hdraw⟩
      have hactTrue:activeCount (fun _ _ => True) L≤logCap:=by
        rw [activeCount_eq_card_filter]
        exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)
      have hP0_le:P0.card≤mchgL0Max tree d:=by
        have hbc:=boundedCount_eq_card_filter (fun _ _ => True)
          (fun _ _ a => powOK6T (mchgQT.getD tree 0) a=true∧drawHitsNode tree d j a) logCap L hactTrue
        have hle:boundedCount (fun _ _ => True)
            (fun _ _ a => powOK6T (mchgQT.getD tree 0) a=true∧drawHitsNode tree d j a) logCap L ≤
            mchgL0Max tree d:=by
          by_contra hgt; exact hL0 ⟨(tree,d),hp_mem,j,hj,Nat.lt_of_not_le hgt⟩
        rw [hbc] at hle
        convert hle using 2
        ext gj; simp only [P0,Finset.mem_filter,Finset.mem_range]
        cases L[gj]? <;> simp
      have hact1:activeCount (isPowCont tree) L≤mchgDrawKq tree * mchgPMax tree :=
        activeCount_isPowCont_le hfb hPow (by omega) ht
      have hP1_le:P1.card≤mchgL1Max tree d:=by
        have hbc:=boundedCount_eq_card_filter (isPowCont tree)
          (fun _ _ a => drawHitsNode tree d j a) (mchgDrawKq tree * mchgPMax tree) L hact1
        have hle:boundedCount (isPowCont tree)
            (fun _ _ a => drawHitsNode tree d j a) (mchgDrawKq tree * mchgPMax tree) L ≤
            mchgL1Max tree d:=by
          by_contra hgt; exact hL1 ⟨(tree,d),hp_mem,j,hj,Nat.lt_of_not_le hgt⟩
        rw [hbc] at hle
        exact hle
      have hpass_le:((Finset.range L.length).filter (isPassingDraw tree d j L)).card≤mchgLMax tree d:=by
        calc _≤(P0∪P1).card:=Finset.card_le_card hsub_pass
          _≤P0.card + P1.card:=Finset.card_union_le P0 P1
          _≤mchgL0Max tree d + mchgL1Max tree d:=Nat.add_le_add hP0_le hP1_le
          _=mchgLMax tree d:=rfl
      have htarg_le:(targets L tree d j).card≤mchgLMax tree d * mchgRMaxMC tree d:=by
        unfold targets
        refine (Finset.card_biUnion_le_card_mul _ _ (mchgRMaxMC tree d) fun gj _ => ?_).trans
          (Nat.mul_le_mul_right _ hpass_le)
        have hpre:L.take gj <+: L:=List.take_prefix _ _
        obtain ⟨suf,hsuf⟩:=hpre
        have hfb' : ¬ FullBad (L.take gj):=not_fullBad_of_append (hsuf ▸ hfb)
        have h28' : ¬ BadTop (L.take gj):=not_badTop_of_append (hsuf ▸ h28)
        have hoff' : ¬ BadOff (L.take gj):=fun h' => hoff (hsuf ▸ badOff_mono h')
        have hlen':(L.take gj).length≤logCap:=by rw [List.length_take]; omega
        exact (card_reachDigestsAt_le_hits hfb' ht hd1 hd2 (drawRoot L gj)).trans
          (one_add_hits_le_rMaxMC hlen' hoff' h28' ht hd2)
      have hsub:(satisfying fun a:Digest => Retro (L ++ [(q,a)])) ⊆
          satisfying fun a:Digest => trimMchg bw a∈targets L tree d j:=by
        intro a ha
        rw [mem_satisfying]
        rcases (retro_snoc_iff L q a).mp ((mem_satisfying _ a).mp ha) with h1 | hhit
        · exact (hret h1).elim
        · unfold later at hhit; rw [hm] at hhit; exact hhit.2.2
      calc (satisfying fun a:Digest => Retro (L ++ [(q,a)])).card
          ≤ (satisfying fun a:Digest => trimMchg bw a∈targets L tree d j).card :=
            Finset.card_le_card hsub
        _≤(targets L tree d j).card * 2 ^ (256 - bw) :=
            Multiproof.TruncatedMerkle.card_filter_mem_le (trimMchg bw) (targets L tree d j)
              (2 ^ (256 - bw)) (card_trimMchg_fiber hbw_ge)
        _≤mchgLMax tree d * mchgRMaxMC tree d * 2 ^ (256 - bw) :=
            Nat.mul_le_mul_right _ htarg_le
    · rw [ite_eq_right hcond]
      refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
      rcases (retro_snoc_iff L q a).mp hbad with h1 | hhit
      · exact hret h1
      · unfold later at hhit; rw [hm] at hhit; exact hcond ⟨hhit.1,hhit.2.1⟩
end
end Lvm6.ProjectedRetro
