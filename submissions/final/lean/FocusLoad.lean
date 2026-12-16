-- Adapted from ArthurOstapenko bdf611d, BipartitePotential.
import FocusTail
namespace Lvm.Bip.FocusTail
open RecursionFast Lvm6 Lvm6.Whir Lvm6.FocusWire.Frozen Lvm.FS Lvm.FS.Scheme
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
theorem nodup_fst_of_not_fullBad {L : Log} (hb : ¬ FullBad L) : (L.map Prod.fst).Nodup := by
  by_contra h; exact hb (Or.inl h)

theorem nodup_snd_of_not_fullBad {L : Log} (hb : ¬ FullBad L) : (L.map Prod.snd).Nodup := by
  by_contra h; exact hb (Or.inr (Or.inl h))

theorem not_inWins_of_not_fullBad {L : Log} (hb : ¬ FullBad L) {i j : ℕ} (hij : i ≤ j)
    {e e' : ByteArray × Digest} (hi : L[i]? = some e) (hj : L[j]? = some e') :
    ¬ InWins e'.2 e.1 := by
  intro hw
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact hb (Or.inr (Or.inr ⟨i, j, hij, hj', hw⟩))

def isPassingDraw (tree d j : ℕ) (Lprev : Log) (gj : ℕ) : Prop :=
  match Lprev[gj]? with
  | some (q_g, a_g) =>
      drawHitsNode tree d j a_g ∧
      (powOK6T (Focus.queryT.getD tree 0) a_g = true ∨ follows tree (Lprev.take gj) q_g)
  | none => False
private theorem inWins_toQ_digest (d : Digest) : InWins d (toQ d.toList) := by
  refine ⟨by rw [size_toQ, Vector.length_toList]; decide, 0,
    by rw [size_toQ, Vector.length_toList], ?_⟩
  unfold win
  rw [qb_toQ, List.drop_zero]
  unfold dg; ext i hi
  simp [List.getD_eq_getElem?_getD]

private theorem continuation_mono {tree m : ℕ} {L₁ L₂ : Log} {q : ByteArray}
    (hsub : ∀ e ∈ L₁, e ∈ L₂) (h : continuation tree L₁ m q) :
    continuation tree L₂ m q := by
  induction m generalizing q with
  | zero => exact h
  | succ m ih =>
    cases m with
    | zero =>
      obtain ⟨e, he, hp, hq⟩ := h
      exact ⟨e, hsub e he, hp, hq⟩
    | succ m' =>
      obtain ⟨e, he, hprev, hq⟩ := h
      exact ⟨e, hsub e he, ih hprev, hq⟩

private theorem continuation_take_of_not_fullBad {L : Log} (hfb : ¬ FullBad L) {tree : ℕ} :
    ∀ {m s t : ℕ} (hs : s < t) (ht : t ≤ L.length),
      continuation tree (L.take t) m (L[s]'(by omega)).1 →
      continuation tree (L.take s) m (L[s]'(by omega)).1 := by
  intro m
  induction m with
  | zero => intro _ _ _ _ h; exact h
  | succ m ih =>
    cases m with
    | zero =>
      intro s t hs ht ⟨e, he, hp, hq⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
      have hidx_lt : idx < t := by rw [List.length_take] at hidx; omega
      have hLidx : L[idx]'(by omega) = e := by rw [← hget, List.getElem_take]
      have hlt_s : idx < s := by
        by_contra hge
        have hw : InWins e.2 (L[s]'(by omega)).1 := by rw [hq]; exact inWins_toQ_digest e.2
        exact not_inWins_of_not_fullBad hfb (i := s) (j := idx) (by omega)
          (List.getElem?_eq_getElem (by omega))
          (by rw [List.getElem?_eq_getElem (by omega), hLidx]) hw
      have he_take : e ∈ L.take s := by
        rw [← hLidx]
        have ht1 : idx < (L.take s).length := by rw [List.length_take]; omega
        rw [← List.getElem_take (i := idx) (h := ht1)]
        exact List.getElem_mem ht1
      exact ⟨e, he_take, hp, hq⟩
    | succ m' =>
      intro s t hs ht ⟨e, he, hprev, hq⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
      have hidx_lt : idx < t := by rw [List.length_take] at hidx; omega
      have hLidx : L[idx]'(by omega) = e := by rw [← hget, List.getElem_take]
      have hlt_s : idx < s := by
        by_contra hge
        have hw : InWins e.2 (L[s]'(by omega)).1 := by rw [hq]; exact inWins_toQ_digest e.2
        exact not_inWins_of_not_fullBad hfb (i := s) (j := idx) (by omega)
          (List.getElem?_eq_getElem (by omega))
          (by rw [List.getElem?_eq_getElem (by omega), hLidx]) hw
      have he_take : e ∈ L.take s := by
        rw [← hLidx]
        have ht1 : idx < (L.take s).length := by rw [List.length_take]; omega
        rw [← List.getElem_take (i := idx) (h := ht1)]
        exact List.getElem_mem ht1
      have hprev_idx : continuation tree (L.take idx) (m' + 1) (L[idx]'(by omega)).1 :=
        ih hidx_lt ht (hLidx ▸ hprev)
      have hprev_s : continuation tree (L.take s) (m' + 1) e.1 := by
        rw [← hLidx]
        exact continuation_mono (fun x hx => by
          have htake : L.take idx = (L.take s).take idx := by rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [htake] at hx; exact List.mem_of_mem_take hx) hprev_idx
      exact ⟨e, he_take, hprev_s, hq⟩

open Classical in
private theorem activeCount_eq_card_filter (active : Log → ByteArray → Prop) (L : Log) :
    activeCount active L =
      ((Finset.range L.length).filter fun t =>
        match L[t]? with | some (q, _) => active (L.take t) q | none => False).card := by
  induction L using List.reverseRecOn with
  | nil => simp [activeCount_nil]
  | append_singleton L e ih =>
    rcases e with ⟨q, a⟩
    rw [activeCount_snoc, ih, List.length_append, List.length_singleton, Finset.range_add_one,
      Finset.filter_insert]
    have hnot : L.length ∉ (Finset.range L.length).filter (fun t =>
        match (L ++ [(q, a)])[t]? with | some (q', _) => active ((L ++ [(q, a)]).take t) q' | none => False) := by
      simp
    have hfilt : (Finset.range L.length).filter (fun t =>
          match (L ++ [(q, a)])[t]? with | some (q', _) => active ((L ++ [(q, a)]).take t) q' | none => False) =
        (Finset.range L.length).filter (fun t =>
          match L[t]? with | some (q', _) => active (L.take t) q' | none => False) := by
      refine Finset.filter_congr fun t ht => ?_
      have htl : t < L.length := Finset.mem_range.mp ht
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
    rw [List.getElem?_concat_length, List.take_append_of_le_length le_rfl, List.take_length]
    split_ifs with ha
    · rw [Finset.card_insert_of_notMem hnot, hfilt]
    · rw [hfilt, add_zero]

open Classical in
private theorem boundedCount_eq_card_filter (active : Log → ByteArray → Prop)
    (hit : Log → ByteArray → Digest → Prop) (M : ℕ) (L : Log)
    (hact : activeCount active L ≤ M) :
    boundedCount active hit M L =
      ((Finset.range L.length).filter fun t =>
        match L[t]? with | some (q, a) => active (L.take t) q ∧ hit (L.take t) q a | none => False).card := by
  induction L using List.reverseRecOn with
  | nil => simp [boundedCount_nil]
  | append_singleton L e ih =>
    rcases e with ⟨q, a⟩
    have hact_snoc : activeCount active (L ++ [(q, a)]) = activeCount active L + if active L q then 1 else 0 :=
      activeCount_snoc active L q a
    have hactL : activeCount active L ≤ M := by omega
    rw [boundedCount_snoc, ih hactL, List.length_append, List.length_singleton, Finset.range_add_one,
      Finset.filter_insert]
    have hnot : L.length ∉ (Finset.range L.length).filter (fun t =>
        match (L ++ [(q, a)])[t]? with
        | some (q', a') => active ((L ++ [(q, a)]).take t) q' ∧ hit ((L ++ [(q, a)]).take t) q' a'
        | none => False) := by simp
    have hfilt : (Finset.range L.length).filter (fun t =>
          match (L ++ [(q, a)])[t]? with
          | some (q', a') => active ((L ++ [(q, a)]).take t) q' ∧ hit ((L ++ [(q, a)]).take t) q' a'
          | none => False) =
        (Finset.range L.length).filter (fun t =>
          match L[t]? with
          | some (q', a') => active (L.take t) q' ∧ hit (L.take t) q' a'
          | none => False) := by
      refine Finset.filter_congr fun t ht => ?_
      have htl : t < L.length := Finset.mem_range.mp ht
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
    rw [List.getElem?_concat_length, List.take_append_of_le_length le_rfl, List.take_length]
    by_cases h1 : active L q ∧ hit L q a
    · have hltM : activeCount active L < M := by rw [hact_snoc, ite_eq_left h1.1] at hact; omega
      rw [ite_eq_left ⟨h1.1, hltM, h1.2⟩, ite_eq_left h1, Finset.card_insert_of_notMem hnot, hfilt]
    · rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.2⟩), ite_eq_right h1, hfilt, add_zero]

open Classical in
/-- Under `¬ FullBad L ∧ ¬ BadPow L` and `L.length ≤ logCap`, the number of continuation draws
for `tree` satisfies `activeCount (follows tree) L ≤ CostBasis.mchgDrawKq tree * Focus.mchgPMax tree`. -/
theorem activeCount_follows_le {L : Log} (hfb : ¬ FullBad L) (hpow : ¬ BadPow L)
    (hlen : L.length ≤ logCap) {tree : ℕ} (ht : tree < 3) :
    activeCount (follows tree) L ≤ CostBasis.mchgDrawKq tree * Focus.mchgPMax tree := by
  have hndF : (L.map Prod.fst).Nodup := nodup_fst_of_not_fullBad hfb
  have hactTrue : activeCount (fun _ _ => True) L = L.length := by
    clear hfb hpow hlen ht hndF
    induction L using List.reverseRecOn with
    | nil => exact activeCount_nil _
    | append_singleton L e ih =>
      rcases e with ⟨q, a⟩
      simp [activeCount_snoc, ih]
  have hP0 : ((Finset.range L.length).filter fun t =>
      match L[t]? with | some (_, a) => powOK6T (Focus.queryT.getD tree 0) a = true | none => False).card ≤
      Focus.mchgPMax tree := by
    have hbc := boundedCount_eq_card_filter (fun _ _ => True)
      (fun _ _ a => powOK6T (Focus.queryT.getD tree 0) a = true) logCap L (by omega)
    have hnot : ¬ Focus.mchgPMax tree < boundedCount (fun _ _ => True)
        (fun _ _ a => powOK6T (Focus.queryT.getD tree 0) a = true) logCap L := fun hgt => hpow ⟨tree, ht, hgt⟩
    have hle : boundedCount (fun _ _ => True)
        (fun _ _ a => powOK6T (Focus.queryT.getD tree 0) a = true) logCap L ≤ Focus.mchgPMax tree := by omega
    rw [hbc] at hle
    convert hle using 2
    ext t; simp only [Finset.mem_filter, Finset.mem_range]
    cases L[t]? <;> simp
  have hstep_le : ∀ m ≥ 1, ((Finset.range L.length).filter fun t =>
      match L[t]? with | some (q, _) => continuation tree (L.take t) m q | none => False).card ≤
      Focus.mchgPMax tree := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        set S1 := (Finset.range L.length).filter fun t =>
          match L[t]? with | some (q, _) => continuation tree (L.take t) 1 q | none => False
        set S0 := (Finset.range L.length).filter fun s =>
          match L[s]? with | some (_, a) => powOK6T (Focus.queryT.getD tree 0) a = true | none => False
        have hwit : ∀ t ∈ S1, ∃ s ∈ S0, ∃ et es, L[t]? = some et ∧ L[s]? = some es ∧ et.1 = toQ es.2.toList := by
          intro t htS1
          have htl : t < L.length := Finset.mem_range.mp (Finset.mem_filter.mp htS1).1
          have hch := (Finset.mem_filter.mp htS1).2
          rw [List.getElem?_eq_getElem htl] at hch
          obtain ⟨e, he, hp, hq⟩ := hch
          obtain ⟨s, hs, hget⟩ := List.mem_iff_getElem.mp he
          have hsl : s < t := by rw [List.length_take] at hs; omega
          have hLs : L[s]'(by omega) = e := by rw [← hget, List.getElem_take]
          refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, L[t]'htl, e,
            List.getElem?_eq_getElem htl, by rw [List.getElem?_eq_getElem (by omega), hLs], hq⟩
          rw [List.getElem?_eq_getElem (by omega), hLs]; exact hp
        let f : ℕ → ℕ := fun t => if h : t ∈ S1 then (hwit t h).choose else 0
        have hinj : Set.InjOn f S1 := by
          intro t1 h1 t2 h2 heq
          have h1' : t1 ∈ S1 := h1
          have h2' : t2 ∈ S1 := h2
          simp only [f, dite_eq_left h1', dite_eq_left h2'] at heq
          obtain ⟨_, et1, es1, hLt1, hLs1, hq1⟩ := (hwit t1 h1').choose_spec
          obtain ⟨_, et2, es2, hLt2, hLs2, hq2⟩ := (hwit t2 h2').choose_spec
          rw [heq, hLs2, Option.some.injEq] at hLs1
          subst hLs1
          exact idx_eq_of_fst hndF hLt1 hLt2 (hq1.trans hq2.symm)
        exact (Finset.card_le_card_of_injOn f (fun t ht => by
          have ht' : t ∈ S1 := ht
          simp only [Finset.mem_coe, f, dite_eq_left ht']; exact (hwit t ht').choose_spec.1) hinj).trans hP0
      | succ m' =>
        set S2 := (Finset.range L.length).filter fun t =>
          match L[t]? with | some (q, _) => continuation tree (L.take t) (m' + 2) q | none => False
        set S1 := (Finset.range L.length).filter fun s =>
          match L[s]? with | some (q, _) => continuation tree (L.take s) (m' + 1) q | none => False
        have hwit : ∀ t ∈ S2, ∃ s ∈ S1, ∃ et es, L[t]? = some et ∧ L[s]? = some es ∧ et.1 = toQ es.2.toList := by
          intro t htS2
          have htl : t < L.length := Finset.mem_range.mp (Finset.mem_filter.mp htS2).1
          have hch := (Finset.mem_filter.mp htS2).2
          rw [List.getElem?_eq_getElem htl] at hch
          obtain ⟨e, he, hprev, hq⟩ := hch
          obtain ⟨s, hs, hget⟩ := List.mem_iff_getElem.mp he
          have hsl : s < t := by rw [List.length_take] at hs; omega
          have hLs : L[s]'(by omega) = e := by rw [← hget, List.getElem_take]
          have hprev_s : continuation tree (L.take s) (m' + 1) (L[s]'(by omega)).1 :=
            continuation_take_of_not_fullBad hfb hsl (by omega) (hLs ▸ hprev)
          refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, L[t]'htl, e,
            List.getElem?_eq_getElem htl, by rw [List.getElem?_eq_getElem (by omega), hLs], hq⟩
          rw [List.getElem?_eq_getElem (by omega)]; exact hprev_s
        let f : ℕ → ℕ := fun t => if h : t ∈ S2 then (hwit t h).choose else 0
        have hinj : Set.InjOn f S2 := by
          intro t1 h1 t2 h2 heq
          have h1' : t1 ∈ S2 := h1
          have h2' : t2 ∈ S2 := h2
          simp only [f, dite_eq_left h1', dite_eq_left h2'] at heq
          obtain ⟨_, et1, es1, hLt1, hLs1, hq1⟩ := (hwit t1 h1').choose_spec
          obtain ⟨_, et2, es2, hLt2, hLs2, hq2⟩ := (hwit t2 h2').choose_spec
          rw [heq, hLs2, Option.some.injEq] at hLs1
          subst hLs1
          exact idx_eq_of_fst hndF hLt1 hLt2 (hq1.trans hq2.symm)
        exact (Finset.card_le_card_of_injOn f (fun t ht => by
          have ht' : t ∈ S2 := ht
          simp only [Finset.mem_coe, f, dite_eq_left ht']; exact (hwit t ht').choose_spec.1) hinj).trans (ih (by omega))
  rw [activeCount_eq_card_filter]
  have hsub : ((Finset.range L.length).filter fun t =>
      match L[t]? with | some (q, _) => follows tree (L.take t) q | none => False) ⊆
      (Finset.range (CostBasis.mchgDrawKq tree)).biUnion fun k =>
        (Finset.range L.length).filter fun t =>
          match L[t]? with | some (q, _) => continuation tree (L.take t) (k + 1) q | none => False := by
    intro t ht
    obtain ⟨htR, hpc⟩ := Finset.mem_filter.mp ht
    have htl : t < L.length := Finset.mem_range.mp htR
    rw [List.getElem?_eq_getElem htl] at hpc
    obtain ⟨m, hm1, hmkq, hch⟩ := hpc
    refine Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨htR, ?_⟩⟩
    rw [List.getElem?_eq_getElem htl, show m - 1 + 1 = m by omega]; exact hch
  calc ((Finset.range L.length).filter fun t =>
        match L[t]? with | some (q, _) => follows tree (L.take t) q | none => False).card
      ≤ ((Finset.range (CostBasis.mchgDrawKq tree)).biUnion fun k =>
          (Finset.range L.length).filter fun t =>
            match L[t]? with | some (q, _) => continuation tree (L.take t) (k + 1) q | none => False).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (CostBasis.mchgDrawKq tree),
          ((Finset.range L.length).filter fun t =>
            match L[t]? with | some (q, _) => continuation tree (L.take t) (k + 1) q | none => False).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (CostBasis.mchgDrawKq tree), Focus.mchgPMax tree :=
        Finset.sum_le_sum fun k _ => hstep_le (k + 1) (by omega)
    _ = CostBasis.mchgDrawKq tree * Focus.mchgPMax tree := by simp


theorem load_bound {L : Log} (hfb : ¬ FullBad L) (hoff : ¬ BadOff L)
    (hlen : L.length < logCap) {tree d j : ℕ} (ht : tree < 3)
    (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree) (hj : j < 2 ^ d) :
    (draws ⟨tree,d,j⟩ L).card ≤ Focus.mchgLMax tree d := by
  classical
  have hPow : ¬ BadPow L := fun h => hoff (Or.inl h)
  have hL0 : ¬ BadLoad0 L := fun h => hoff (Or.inr (Or.inl h))
  have hL1 : ¬ BadLoad1 L := fun h => hoff (Or.inr (Or.inr h))
  have hp_mem : (tree,d) ∈ levelsAll := by
    refine List.mem_flatMap.mpr ⟨tree,List.mem_range.mpr ht,?_⟩
    exact List.mem_map.mpr ⟨d-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel hd1]⟩
  set P0 := (Finset.range L.length).filter fun gj =>
    match L[gj]? with
    | some (_, a_g) => powOK6T (Focus.queryT.getD tree 0) a_g = true ∧ drawHitsNode tree d j a_g
    | none => False
  set P1 := (Finset.range L.length).filter fun gj =>
    match L[gj]? with
    | some (q_g, a_g) => follows tree (L.take gj) q_g ∧ drawHitsNode tree d j a_g
    | none => False
  have hsub_pass : (Finset.range L.length).filter (isPassingDraw tree d j L) ⊆ P0 ∪ P1 := by
    intro gj hgj
    obtain ⟨hgjR, hpd⟩ := Finset.mem_filter.mp hgj
    unfold isPassingDraw at hpd
    cases hget : L[gj]? with
    | none => rw [hget] at hpd; exact hpd.elim
    | some qa =>
      rw [hget] at hpd
      rcases hpd with ⟨hdraw, hpow | hcont⟩
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hgjR, ?_⟩)
        rw [hget]; exact ⟨hpow, hdraw⟩
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hgjR, ?_⟩)
        rw [hget]; exact ⟨hcont, hdraw⟩
  have hactTrue : activeCount (fun _ _ => True) L ≤ logCap := by
    rw [activeCount_eq_card_filter]
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)
  have hP0_le : P0.card ≤ Focus.mchgL0Max tree d := by
    have hbc := boundedCount_eq_card_filter (fun _ _ => True)
      (fun _ _ a => powOK6T (Focus.queryT.getD tree 0) a = true ∧ drawHitsNode tree d j a) logCap L hactTrue
    have hle : boundedCount (fun _ _ => True)
        (fun _ _ a => powOK6T (Focus.queryT.getD tree 0) a = true ∧ drawHitsNode tree d j a) logCap L ≤
        Focus.mchgL0Max tree d := by
      by_contra hgt; exact hL0 ⟨(tree, d), hp_mem, j, hj, Nat.lt_of_not_le hgt⟩
    rw [hbc] at hle
    convert hle using 2
    ext gj; simp only [P0, Finset.mem_filter, Finset.mem_range]
    cases L[gj]? <;> simp
  have hact1 : activeCount (follows tree) L ≤ CostBasis.mchgDrawKq tree * Focus.mchgPMax tree :=
    activeCount_follows_le hfb hPow (by omega) ht
  have hP1_le : P1.card ≤ Focus.mchgL1Max tree d := by
    have hbc := boundedCount_eq_card_filter (follows tree)
      (fun _ _ a => drawHitsNode tree d j a) (CostBasis.mchgDrawKq tree * Focus.mchgPMax tree) L hact1
    have hle : boundedCount (follows tree)
        (fun _ _ a => drawHitsNode tree d j a) (CostBasis.mchgDrawKq tree * Focus.mchgPMax tree) L ≤
        Focus.mchgL1Max tree d := by
      by_contra hgt; exact hL1 ⟨(tree, d), hp_mem, j, hj, Nat.lt_of_not_le hgt⟩
    rw [hbc] at hle
    exact hle
  have hpass_le : ((Finset.range L.length).filter (isPassingDraw tree d j L)).card ≤ Focus.mchgLMax tree d := by
    calc _ ≤ (P0 ∪ P1).card := Finset.card_le_card hsub_pass
      _ ≤ P0.card + P1.card := Finset.card_union_le P0 P1
      _ ≤ Focus.mchgL0Max tree d + Focus.mchgL1Max tree d := Nat.add_le_add hP0_le hP1_le
      _ = Focus.mchgLMax tree d := rfl

  refine le_trans (Finset.card_le_card ?_) hpass_le
  intro k hk
  simp only [draws, Finset.mem_filter, isPassingDraw] at hk ⊢
  cases he : L[k]? <;> simp [he] at hk ⊢ <;> exact hk
#print axioms load_bound
end Lvm.Bip.FocusTail
