import S2Run

/-! ## S2Outside: Oversized-log projection (`short2L`, `support2L_bound ≤ 2^32`, `clean_short2L`,
`short2L_domain`, `history2L`, `layer_facts2L`, `projected2L`, `projected2L_of_facts`) for 2-layer
`S2` proofs when `¬ InDomFinal c pi L`. -/

namespace Packed674.S2.Outside2L
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Packed674.Machine Packed674.S2 Packed674.S2.Replay2L Packed674.S2.RowFold2L
open Packed674.S2.JointScan2L Packed674.S2.JointInput2L Packed674.S2.Path2L
open Packed674.S2.Pipeline2L Packed674.S2.Root2L Packed674.S2.Prefix2L Packed674.S2.SharedChain2L
open Packed674.S2.Terminal2L Packed674.S2.TerminalXIR2L Packed674.S2.Run2L
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000

variable {L R : Log} {l : Layer2L} {root : Digest} {p s d : Nat} {f : ByteArray × Digest → Bool}

/-! ### 1. Support filtering & dyadic Merkle path invariance -/

def keep2L (D : List Digest) (e : ByteArray × Digest) : Bool :=
  decide (e.2 ∈ D ∧ e.1.size ≤ 2^20)

theorem filtered_find2L {g : ByteArray × Digest → Bool}
    (h : ∀ e, L.find? f = some e → g e = true) :
    (L.filter g).find? f = L.find? f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : f x = true
    · have gx := h x (by simp [hx])
      simp [gx, hx]
    · have eq := ih (fun e he => h e (by simpa [hx] using he))
      by_cases gx : g x = true <;> simp [hx, gx, eq]

def step2L (l : Layer2L) (L : Log) (p : Nat) (root : Digest) (s d : Nat) : Option (ByteArray × Digest) :=
  (prefixWalk2L l L p root s d).bind fun t => firstKey2L l L (l.leaf p / 2^s) t

def pathSup2L (l : Layer2L) (L : Log) (p : Nat) (root : Digest) : List Digest :=
  (List.range 32).filterMap fun s => (step2L l L p root s ((l.leaf p).log2 - s)).map Prod.snd

theorem walk_append2L {t : Digest} (h : prefixWalk2L l L p root s d = some t) :
    prefixWalk2L l (L ++ R) p root s d = some t := by
  induction d generalizing s t with
  | zero => exact h
  | succ d ih =>
    rw [prefixWalk2L] at h ⊢
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ih ha]
    simp only [bind, pure, Option.bind, firstKey2L, List.find?_append] at he ⊢
    rw [he]
    exact h

theorem step_filter2L {D : List Digest} {t : Digest}
    (sub : pathSup2L l (L ++ R) p root ⊆ D)
    (bound : s < 32) (dep : s + d = (l.leaf p).log2)
    (h : prefixWalk2L l L p root s d = some t) :
    firstKey2L l (L.filter (keep2L D)) (l.leaf p / 2^s) t =
    firstKey2L l L (l.leaf p / 2^s) t := by
  apply filtered_find2L
  intro e he
  refine decide_eq_true ⟨sub (List.mem_filterMap.mpr ⟨s, List.mem_range.mpr bound, ?_⟩), ?_⟩
  · have eq : (l.leaf p).log2 - s = d := by omega
    simp [step2L, eq, walk_append2L (R := R) h, firstKey2L, List.find?_append, he]
  · have key := List.find?_some he
    simp only [keyMatch2L, decide_eq_true_eq] at key
    rw [key.1]
    split <;> cases l <;> decide

theorem walk_filter2L {D : List Digest} (sub : pathSup2L l (L ++ R) p root ⊆ D)
    (bound : (l.leaf p).log2 < 32) (dep : s + d = (l.leaf p).log2) :
    prefixWalk2L l (L.filter (keep2L D)) p root s d = prefixWalk2L l L p root s d := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [prefixWalk2L, prefixWalk2L, ih (s := s + 1) (by omega)]
    cases h : prefixWalk2L l L p root (s + 1) d with
    | none => rfl
    | some t =>
      simp only [bind, Option.bind]
      rw [step_filter2L sub (by omega) (by omega) h]

theorem row_filter2L {D : List Digest} (sub : pathSup2L l (L ++ R) p root ⊆ D)
    (bound : (l.leaf p).log2 < 32) :
    prefixRow2L l (L.filter (keep2L D)) root p = prefixRow2L l L root p := by
  unfold prefixRow2L
  rw [walk_filter2L sub bound (Nat.zero_add _)]
  cases h : prefixWalk2L l L p root 0 (l.leaf p).log2 with
  | none => rfl
  | some t =>
    have eq := step_filter2L sub (by decide) (Nat.zero_add _) h
    simp only [pow_zero, Nat.div_one] at eq
    simp [eq]

/-! ### 2. Bounded support (`≤ 2^32`) and `short2L` -/

def atBytes2L (pi : Proof) (p : Nat) : Digest :=
  Vector.ofFn fun i => (pi.extract p (p + 32))[i.val]!

def one2L (L : Log) (l : Layer2L) (root : Digest) (p : Nat) : List Digest :=
  pathSup2L l L p root ++
    ((L.find? fun e => decide (e.1 = DomainLog.request l.idx (p / 4))).map Prod.snd).toList

def layer2L (L : Log) (pi : Proof) (k : Fin 2) : List Digest :=
  let r := atBytes2L pi (rootOffset2L k)
  r :: (List.range (JointPrice2L.points k)).flatMap (one2L L (Replay2L.tree2L k) r)

def replay2L (L : Log) (c : Digest) (pi : Proof) : List Digest :=
  (List.range 248).filterMap (fmAns (target2L (replayPrefix2L c pi)) zeroDL L)

def tailAnswer2L (L : Log) : List Digest :=
  ((L.reverse.find? fun e => decide (e.1.size ≤ 2^20)).map Prod.snd).toList

def support2L (L : Log) (c : Digest) (pi : Proof) : List Digest :=
  atBytes2L pi PolyLog2L.tokenAt ::
    (tailAnswer2L L ++ replay2L L c pi ++ (List.finRange 2).flatMap (layer2L L pi))

def short2L (L : Log) (c : Digest) (pi : Proof) : Log := L.filter (keep2L (support2L L c pi))

private theorem flat_bound2L {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (bound : ∀ a, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := bound a
    omega

theorem support2L_bound (L : Log) (c : Digest) (pi : Proof) :
    (support2L L c pi).length ≤ 2^32 := by
  have one_bound (l : Layer2L) (r : Digest) (p : Nat) : (one2L L l r p).length ≤ 33 := by
    unfold one2L pathSup2L
    rw [List.length_append]
    change _ ≤ 32 + 1
    apply Nat.add_le_add
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · cases Option.map _ _ <;> simp
  have layer_bound (k : Fin 2) : (layer2L L pi k).length ≤ 1200000000 := by
    have cap : JointPrice2L.points k ≤ 2^25 := by fin_cases k <;> decide
    unfold layer2L
    dsimp only [List.length_cons]
    have h := flat_bound2L (List.range (JointPrice2L.points k)) _ 33
      (one_bound (Replay2L.tree2L k) (atBytes2L pi (rootOffset2L k)))
    rw [List.length_range] at h
    omega
  have h := flat_bound2L (List.finRange 2) _ _ layer_bound
  rw [List.length_finRange] at h
  have a : (tailAnswer2L L).length ≤ 1 := by unfold tailAnswer2L; cases Option.map _ _ <;> simp
  have b : (replay2L L c pi).length ≤ 248 := by
    unfold replay2L
    exact (List.length_filterMap_le _ _).trans (by simp)
  simp only [support2L, List.length_cons, List.length_append]
  omega

/-! ### 3. Replay history, cleanliness, and domain membership for `short2L` -/

theorem replay2L_eq (c : Digest) (pi : Proof) (L : Log) (n : Nat) (hn : n < 248) :
    fmAns (target2L (replayPrefix2L c pi)) zeroDL (short2L L c pi) n =
      fmAns (target2L (replayPrefix2L c pi)) zeroDL L n := by
  let T := target2L (replayPrefix2L c pi)
  have size (i : Nat) (s : Digest) : (T i s).size ≤ 2^20 := by
    unfold T target2L
    split
    · decide
    · obtain ⟨_, _, cap⟩ := span2L_valid i
      rw [ByteArray.size_append, show (digestBytes s).size = 32 from s.size_toArray,
        Machine.Chain.piece, ByteArray.size_extract]
      omega
  have retain (i : Nat) (hi : i < 248) (e : ByteArray × Digest) (sz : e.1.size ≤ 2^20)
      (ans : fmAns T zeroDL L i = some e.2) : keep2L (support2L L c pi) e = true := by
    refine decide_eq_true ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_)), sz⟩
    exact List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ans⟩
  induction n with
  | zero =>
    rw [fmAns, fmAns]
    apply congrArg (Option.map Prod.snd)
    apply filtered_find2L
    intro e he
    have eq := List.find?_some he
    simp only [decide_eq_true_eq] at eq
    exact retain 0 hn e (by rw [eq]; exact size ..) (by rw [fmAns, he]; rfl)
  | succ n ih =>
    rw [fmAns, fmAns, ih (by omega)]
    cases a : fmAns (target2L (replayPrefix2L c pi)) zeroDL L n with
    | none => rfl
    | some s =>
      simp only [Option.bind]
      apply congrArg (Option.map Prod.snd)
      apply filtered_find2L
      intro e he
      have eq := List.find?_some he
      simp only [decide_eq_true_eq] at eq
      refine retain _ hn e (by rw [eq]; exact size ..) ?_
      unfold T
      rw [fmAns, a]
      simp only [Option.bind, he, Option.map_some]

theorem history2L {c : Digest} {pi : Proof} {L : Log} {cs : Fin 2 → Array (FE2 × FE2)}
    (h : TrialCaptured2L c pi L cs) : TrialCaptured2L c pi (short2L L c pi) cs := by
  intro k
  refine ⟨(h k).1, fun j => ?_⟩
  obtain ⟨a, b, ha, hb, ea, eb⟩ := (h k).2 j
  have d : delta2L j.val ≤ 22 := by unfold delta2L; split <;> decide
  have top : startAt2L k ≤ 224 := by fin_cases k <;> decide
  exact ⟨a, b, (replay2L_eq c pi L (startAt2L k + delta2L j.val) (by omega)).trans ha,
    (replay2L_eq c pi L (startAt2L k + delta2L j.val + 1) (by omega)).trans hb, ea, eb⟩

theorem clean_short2L {c : Digest} {pi : Proof} {L : Log} (clean : ¬ FullBad L) :
    ¬ FullBad (short2L L c pi) := by
  have sub : (short2L L c pi).Sublist L := List.filter_sublist
  have fst : (L.map Prod.fst).Nodup := by by_contra h; exact clean (.inl h)
  have snd : (L.map Prod.snd).Nodup := by by_contra h; exact clean (.inr (.inl h))
  rintro (a | a | ⟨i, j, ij, hj, w⟩)
  · exact a (fst.sublist (sub.map _))
  · exact a (snd.sublist (sub.map _))
  obtain ⟨f, h⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp sub
  let a : Fin (short2L L c pi).length := ⟨i, by omega⟩
  let b : Fin (short2L L c pi).length := ⟨j, hj⟩
  apply clean
  refine .inr (.inr ⟨(f a).val, (f b).val, f.monotone (show a ≤ b from ij), (f b).isLt, ?_⟩)
  change InWins ((short2L L c pi).get b).2 ((short2L L c pi).get a).1 at w
  rw [h a, h b] at w
  exact w

theorem short2L_domain (c : Digest) {pi : Proof} {L : Log} (clean : ¬ FullBad L)
    (hp : pi.size ≤ 8 * outCap) : InDomFinal c pi (short2L L c pi) := by
  have cap (e) (he : e ∈ short2L L c pi) : e.1.size ≤ 2^20 :=
    (of_decide_eq_true (show decide (e.2 ∈ support2L L c pi ∧ e.1.size ≤ 2^20) = true from
      (List.mem_filter.mp he).2)).2
  refine ⟨hp, fun e he => lt_of_le_of_lt (cap e he) (by decide), ?_⟩
  have nd : ((short2L L c pi).map Prod.snd).Nodup := by
    by_contra h
    exact clean_short2L clean (.inr (.inl h))
  have sub : ((short2L L c pi).map Prod.snd).toFinset ⊆ (support2L L c pi).toFinset := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (of_decide_eq_true
      (show decide (e.2 ∈ support2L L c pi ∧ e.1.size ≤ 2^20) = true from
        (List.mem_filter.mp he).2)).1
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup nd, List.length_map] at h
  have bound := h.trans (support2L_bound L c pi)
  have loglen (R : Log) (hr : R ⊆ short2L L c pi) :
      (logWords R).length ≤ 1 + R.length * 2^18 := by
    induction R with
    | nil => simp [logWords]
    | cons e R ih =>
      have he := cap e (hr (by simp))
      specialize ih (fun _ hx => hr (List.mem_cons_of_mem _ hx))
      simp only [logWords, List.length_cons, List.flatMap_cons, List.length_append, bytesWords,
        packBytes, List.length_map, List.length_range, Array.length_toList, Vector.length_toList,
        Nat.succ_mul] at ih ⊢
      change e.1.data.size ≤ 2^20 at he
      omega
  have le := loglen _ (List.Subset.refl _)
  simp only [extractorInput, List.length_append, bytesWords, List.length_cons, packBytes, List.length_map,
    List.length_range, Array.length_toList, Vector.length_toList]
  change pi.data.size ≤ 8 * outCap at hp
  unfold outCap at hp
  omega

/-! ### 4. Root, domain-point, row, and polynomial preservation on `short2L` -/

def Later2L (pi : Proof) (L : Log) : Prop :=
  ∀ (k : Fin 2) (r : Digest) (j : Fin L.length), RootBytes2L k pi r →
    TrialRoot2L (Replay2L.tree2L k) L r j → ∃ i : Fin L.length, j.val < i.val ∧ L[i.val].1.size ≤ 2^20

theorem tail_kept2L (c : Digest) (pi : Proof) (j : Nat) (i : Fin L.length)
    (lt : j ≤ i.val) (cap : L[i.val].1.size ≤ 2^20) :
    0 < ((L.drop j).filter (keep2L (support2L L c pi))).length := by
  let f := fun e : ByteArray × Digest => decide (e.1.size ≤ 2^20)
  have mem : L[i.val] ∈ (L.drop j).reverse := by
    rw [List.mem_reverse]
    exact List.mem_iff_getElem.mpr ⟨i.val - j, by simp; omega,
      by simp only [List.getElem_drop, Nat.add_sub_of_le lt]⟩
  cases h : (L.drop j).reverse.find? f with
  | none => exact False.elim (List.find?_eq_none.mp h _ mem (decide_eq_true cap))
  | some e =>
    have eq : L.reverse.find? f = some e := by
      conv => lhs; rw [← List.take_append_drop j L, List.reverse_append, List.find?_append, h]
      rfl
    apply List.length_pos_of_mem (a := e)
    refine List.mem_filter.mpr ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some h), ?_⟩
    refine decide_eq_true ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ?_)),
      by have key := List.find?_some h; simpa [f] using key⟩
    unfold tailAnswer2L
    rw [eq]
    simp

theorem root_eq2L {pi : Proof} {k : Fin 2} {r : Digest} (bytes : RootBytes2L k pi r) :
    atBytes2L pi (rootOffset2L k) = r := by
  obtain ⟨⟨u, uf, uk, _, rfl⟩⟩ := bytes
  simp only [atBytes2L, Packed674.Wire.seedRoot, uf, uk]

theorem layer_sub2L (L : Log) (c : Digest) (pi : Proof) (k : Fin 2) :
    layer2L L pi k ⊆ support2L L c pi := by
  intro x hx
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange _, hx⟩))

theorem root_filter2L (c : Digest) {pi : Proof} {L : Log} {k : Fin 2} {r : Digest}
    (later : Later2L pi L) (nd : (L.map Prod.snd).Nodup)
    {j : Fin L.length} (bytes : RootBytes2L k pi r) (entry : TrialRoot2L (Replay2L.tree2L k) L r j) :
    ∃ u : Fin (short2L L c pi).length, TrialRoot2L (Replay2L.tree2L k) (short2L L c pi) r u ∧
      (short2L L c pi).take (u.val + 1) = (L.take (j.val + 1)).filter (keep2L (support2L L c pi)) := by
  let g := keep2L (support2L L c pi)
  let a := (L.take j.val).filter g
  let b := (L.drop (j.val + 1)).filter g
  obtain ⟨x, y, hxy⟩ := entry.query
  obtain ⟨i, hi, cap⟩ := later k r j bytes entry
  have pos : 0 < b.length := tail_kept2L c pi _ i hi cap
  have hk : g L[j.val] = true := by
    rw [hxy]
    refine decide_eq_true ⟨layer_sub2L L c pi k (by simp [layer2L, root_eq2L bytes]), ?_⟩
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    have hsz : ((Replay2L.tree2L k).header 1).size = 5 := by simp [Layer2L.header, ByteArray.size]
    change ((Replay2L.tree2L k).pair 1 x y).size ≤ 2^20
    simp only [Layer2L.pair, ByteArray.size_append, size, hsz]
    decide
  have eq : short2L L c pi = a ++ L[j.val] :: b := by
    change L.filter g = _
    conv => lhs; arg 2; rw [← List.take_append_drop j.val L, List.drop_eq_getElem_cons j.isLt]
    rw [List.filter_append, List.filter_cons_of_pos hk]
  have len : a.length + 1 < (short2L L c pi).length := by
    rw [eq, List.length_append, List.length_cons]; omega
  let u : Fin (short2L L c pi).length := ⟨a.length, by omega⟩
  have hit : (short2L L c pi)[u.val] = ((Replay2L.tree2L k).pair 1 x y, r) := by
    change (short2L L c pi)[a.length] = _
    simp [eq, hxy]
  refine ⟨u, ⟨⟨x, y, hit⟩, len, ?_⟩, ?_⟩
  · intro z hz
    have sub : (short2L L c pi).Sublist L := List.filter_sublist
    apply Fin.ext
    apply ((nd.sublist (sub.map Prod.snd)).getElem_inj_iff (hi := by simp) (hj := by simp)).mp
    simp only [List.getElem_map, hit, hz]
  · change (short2L L c pi).take (a.length + 1) = _
    rw [eq, List.take_add_one (l := L), List.getElem?_eq_getElem j.isLt, List.filter_append]
    simp [List.take_append, show keep2L (support2L L c pi) L[j.val] = true from hk, a, g]

theorem one_sub2L (L : Log) (c : Digest) {pi : Proof} {k : Fin 2} {r : Digest}
    (bytes : RootBytes2L k pi r) (j : Fin (JointPrice2L.points k)) :
    one2L L (Replay2L.tree2L k) r j.val ⊆ support2L L c pi := by
  intro x hx
  apply layer_sub2L L c pi k
  unfold layer2L
  rw [root_eq2L bytes]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j.val, List.mem_range.mpr j.isLt, hx⟩)

theorem points2L_short (L : Log) (c : Digest) {pi : Proof} {k : Fin 2} {r : Digest}
    (bytes : RootBytes2L k pi r) (j : Fin (JointPrice2L.points k)) :
    ((Replay2L.tree2L k).point2L j.val).runLog (short2L L c pi) =
      ((Replay2L.tree2L k).point2L j.val).runLog L := by
  unfold Layer2L.point2L
  rw [OProg.runLog, OProg.runLog]
  have eq : ((short2L L c pi).find? fun e => decide (e.1 = DomainLog.request (Replay2L.tree2L k).idx (j.val / 4))) =
      (L.find? fun e => decide (e.1 = DomainLog.request (Replay2L.tree2L k).idx (j.val / 4))) := by
    apply filtered_find2L
    intro e he
    have q := List.find?_some he
    simp only [decide_eq_true_eq] at q
    refine decide_eq_true ⟨one_sub2L L c bytes j (List.mem_append_right _ ?_), ?_⟩
    · rw [he]; simp
    · rw [q, DomainLog.length_request]; decide
  simp only [eq, OProg.runLog]

theorem rows2L_short (L : Log) (c : Digest) {pi : Proof} {k : Fin 2} {r : Digest}
    (bytes : RootBytes2L k pi r) (j : Fin (JointPrice2L.points k)) (n : Nat) :
    prefixRow2L (Replay2L.tree2L k) ((L.take n).filter (keep2L (support2L L c pi))) r j.val =
      prefixRow2L (Replay2L.tree2L k) (L.take n) r j.val := by
  apply row_filter2L (R := L.drop n)
  · rw [List.take_append_drop]
    exact fun _ hx => one_sub2L L c bytes j (List.mem_append_left _ hx)
  · have hp : j.val < (Replay2L.tree2L k).sites := by
      have := j.isLt; fin_cases k <;> exact this
    rw [Packed674.S2.Path2L.leaf_depth2L (Replay2L.tree2L k) j.val hp]
    split_ifs <;> fin_cases k <;> decide

theorem source2L_short (c : Digest) {pi : Proof} {L : Log} {k : Fin 2} {p : Array FE2}
    (h : PolyLog2L.Source k pi L p) : PolyLog2L.Source k pi (short2L L c pi) p := by
  unfold PolyLog2L.Source at h ⊢
  split at h
  next hk =>
    subst k
    rw [ite_eq_left rfl]
    obtain ⟨fits, nd, j, sz, tag, val⟩ := h
    have he : atBytes2L pi PolyLog2L.tokenAt = L[j.val].2 := by
      unfold atBytes2L
      rw [tag]
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_ofFn, getElem!_pos _ i (by simp [ByteArray.size, hi])]
      rfl
    have mem : L[j.val] ∈ short2L L c pi :=
      List.mem_filter.mpr ⟨List.getElem_mem _, decide_eq_true ⟨by simp [support2L, he], by omega⟩⟩
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have sub : (short2L L c pi).Sublist L := List.filter_sublist
    refine ⟨fits, nd.sublist (sub.map _), ⟨i, hi⟩, ?_⟩
    dsimp only
    rw [eq]
    exact ⟨sz, tag, val⟩
  next hk => rw [ite_eq_right hk]; exact h

theorem layer_facts2L (c : Digest) {pi : Proof} {L : Log} {k : Fin 2}
    (later : Later2L pi L) (nd : (L.map Prod.snd).Nodup)
    {cs : Array (FE2 × FE2)} {p : Array FE2} {P : E2[X]} {T : Tup E2 5}
    (h : TrialLayerFacts2L pi L k cs p P T) : TrialLayerFacts2L pi (short2L L c pi) k cs p P T := by
  obtain ⟨j, r, x, bytes, high, entry, m⟩ := h
  obtain ⟨u, new, eq⟩ := root_filter2L c later nd bytes entry
  refine ⟨u, r, x, bytes, source2L_short c high, new, ?_⟩
  rw [eq]
  have site : sites2L k ((L.take (j.val + 1)).filter (keep2L (support2L L c pi))) r x cs P =
      sites2L k (L.take (j.val + 1)) r x cs P := by
    ext z
    simp only [sites2L, Finset.mem_filter, rows2L_short L c bytes z]
  refine ⟨m.degree, ?_, m.distinct, ?_, ?_⟩
  · intro z t ht
    exact m.points z t ((points2L_short L c bytes z).symm.trans ht)
  · obtain ⟨loss, he, hh⟩ := m.visible
    refine ⟨loss, by rw [site]; exact he, ?_⟩
    rw [site]
    simpa only [points2L_short L c bytes] using hh
  · intro pos dom hp hd
    rw [site] at hp
    simpa only [rows2L_short L c bytes] using m.errors pos dom hp hd

/-! ### 5. `projected2L`: outside-domain extractor output -/

def projected2L (c : Digest) (pi : Proof) (L : Log) : Option Wit :=
  let inp := extractorInput c pi (short2L L c pi)
  decodeWit (semXIR inp.toArray trial_terminal2L (initStFinal inp)).o.toList

theorem projected2L_of_facts (outside : Digest → Proof → Log → Option Wit)
    {vk c : Digest} {pi : Proof} {L : Log} (clean : ¬ FullBad L)
    (hp : pi.size ≤ 8 * outCap) (len : Verifier2L.minPhysicalSize ≤ pi.size) (later : Later2L pi L)
    {cs : Fin 2 → Array (FE2 × FE2)} {tail0 poly1 : Array FE2} {T₀ T₁ : Tup E2 5}
    (facts : TrialFacts2L c pi L cs tail0 poly1 T₀ T₁)
    {h : Unified.Header} (checked : Unified.Emit.Checked vk c (recover2L T₀) h) :
    ∃ w, Rel (accV Verifier2L.dispatch2L vk) c w ∧ projected2L c pi L = some w := by
  have nd : (L.map Prod.snd).Nodup := by by_contra hn; exact clean (.inr (.inl hn))
  have small : TrialFacts2L c pi (short2L L c pi) cs tail0 poly1 T₀ T₁ :=
    ⟨history2L facts.history, layer_facts2L c later nd facts.last,
      layer_facts2L c later nd facts.first⟩
  have pos : 0 < (short2L L c pi).length := by
    obtain ⟨j, _⟩ := small.first
    exact Nat.zero_lt_of_lt j.isLt
  refine ⟨_, checked_rel2L outside checked, ?_⟩
  exact finish_prefix2L (extractorInput c pi (short2L L c pi)) T₀ facts.first.degree checked
    (small.run len pos (clean_short2L clean) (short2L_domain c clean hp))

end Packed674.S2.Outside2L
