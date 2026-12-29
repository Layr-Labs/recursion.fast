import ColumnHistory
import ColumnQuota

/-! ## Trail -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L : Log} {v : Proof} {p : Nat} {s : Digest}

theorem At.prev (a : At L v (p+1) s) :
    ∃ d, fmPrev (target v) zeroDL L p = some d ∧ (target v p d,s) ∈ L := by
  have h := a.answer
  rw [fmPrev,fmAns_eq,Option.bind_eq_some_iff] at h
  obtain ⟨d,hd,found⟩ := h
  obtain ⟨⟨q,x⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp found
  have same := List.find?_some eq
  simp only [decide_eq_true_eq] at same
  change q = target v p d at same
  subst q
  exact ⟨d,hd,List.mem_of_find?_eq_some eq⟩

theorem size_target (v : Proof) (p : Nat) (s : Digest) :
    (digestBytes s ++ piece v (span p)).size ≤ queryCap := by
  have limit := (span_valid p).2.2
  have h : (digestBytes s).size = 32 := s.size_toArray
  rw [ByteArray.size_append,h,piece,ByteArray.size_extract]
  unfold queryCap
  omega

variable {L t : Log} {v : Proof} {p : Nat} {s : Digest}

-- The prior requests determine every already absorbed proof slice.
structure Trail (L : Log) (v : Proof) (t : Log) (p : Nat) (s : Digest) : Prop where
  len : t.length = p
  last : ∃ q, t.head? = some (q,s)
  data : ∀ i < p, ∃ d a, t.reverse[i]? = some (target v i d,a) ∧ fmAns (target v) zeroDL L i = some a

attribute [local irreducible] span
theorem At.trail (a : At L v p s)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, History L (target v p s) t ∧ Trail L v t p s := by
  induction p generalizing s with
  | zero => exact False.elim (Nat.lt_irrefl _ a.pos)
  | succ p ih =>
    obtain ⟨d,prev,mem⟩ := a.prev
    rw [target,ite_eq_right (Nat.succ_ne_zero _)]
    cases p with
    | zero =>
      rw [target,ite_eq_left rfl] at mem
      refine ⟨_,.start mem ver (size_target v 1 s),rfl,⟨_,rfl⟩,?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨d,s,rfl,a.answer⟩
    | succ p =>
      obtain ⟨t,h,tr⟩ := ih (s := d) ⟨a.unique,Nat.succ_pos _,prev⟩
      refine ⟨_,.next h mem (size_target v _ s),congrArg Nat.succ tr.len,⟨_,rfl⟩,?_⟩
      intro i hi
      rw [List.reverse_cons]
      by_cases lt : i < p+1
      · rw [List.getElem?_append_left (by rw [List.length_reverse,tr.len]; exact lt)]
        exact tr.data i lt
      · have : i = p+1 := by omega
        subst i
        refine ⟨d,s,?_,a.answer⟩
        rw [List.getElem?_append_right (by rw [List.length_reverse,tr.len]),List.length_reverse,
          tr.len,Nat.sub_self]; rfl

theorem Trail.pieces {R : Log} {w : Proof} {q : Nat} {d : Digest} (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (lo : 0 < i) (hi : i < p) :
    piece v (span i) = piece w (span i) := by
  obtain ⟨x,y,h,_⟩ := a.data i hi
  obtain ⟨z,u,g,_⟩ := b.data i (by rw [← b.len,a.len]; exact hi)
  rw [h,Option.some.injEq,Prod.mk.injEq] at g
  have eq := g.1
  rw [target,target,ite_eq_right lo.ne',ite_eq_right lo.ne'] at eq
  exact (previous_eq eq).2
variable {L t : Log} {p : Nat} {s : Digest} {v : Proof}
    {k : Fin 3} {b : BEEP.Block} {c u : Packed674.Wire.Cursor} {ss : Array Packed674.Sample}

theorem At.trail_for (a : At L v p s) (hp : 2 ≤ p)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (buf : ByteArray) (cap : (digestBytes s ++ buf).size ≤ queryCap) :
    ∃ t, History L (digestBytes s ++ buf) t ∧ Trail L v t p s := by
  obtain ⟨t,h,tr⟩ := a.trail ver
  have two : 2 ≤ t.length := tr.len.symm ▸ hp
  refine ⟨t,?_,tr⟩
  rw [target,ite_eq_right a.pos.ne'] at h
  generalize eq : digestBytes s ++ piece v (span p) = q at h
  cases h with
  | start => simp at two
  | next past mem _ =>
    rw [(previous_eq eq).1] at cap ⊢
    exact .next past mem cap

theorem At.fold_history (a : At L v (Policy.blockAt k) c.st)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (empty : c.pending = .empty) (layout : b.Layout L c u ss) :
    ∃ t, History L b.first.segment.query t ∧ Trail L v t (Policy.blockAt k) c.st := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := layout
  obtain ⟨x,n,hx,hn,e,_⟩ := h.payload
  rw [e,empty,ByteArray.empty_append]
  apply a.trail_for (by fin_cases k <;> decide) ver
  rw [ByteArray.size_append,ByteArray.size_append,hx,hn,
    show (digestBytes c.st).size = 32 from c.st.size_toArray]
  decide

variable {L t : Log} {q : ByteArray} {n p m : Nat} {s d : Digest} {v : Proof}

theorem prior_at (clean : ¬FullBad L) (a : At L v (p+1+1) d) (h : (digestBytes s,d) ∈ L) :
    At L v (p+1) s := by
  obtain ⟨z,e,mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem h rfl)
  change target v (p+1) z = digestBytes s at eq
  rw [target,ite_eq_right (Nat.succ_ne_zero _)] at eq
  have same := (previous_eq (eq.trans (ByteArray.append_empty (b := digestBytes s)).symm)).1
  subst s
  exact ⟨a.unique,by omega,e⟩

theorem at_draw (clean : ¬FullBad L) {x : Draw n} (fin : BEEP.Finish L q d x)
    (a : At L v (p+n) d) (i : Fin n) : At L v (p+i.val+1) (x i) := by
  induction n generalizing p q with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [BEEP.Finish] at fin
    cases i using Fin.cases with
    | zero =>
      cases n with
      | zero =>
        have e := fin.2
        rw [BEEP.Finish] at e
        have h : digestBytes (x 0) ++ ByteArray.empty = digestBytes d ++ ByteArray.empty := by rw [e]
        rw [(previous_eq h).1]
        exact a
      | succ n =>
        have h := ih (p := p+1) fin.2 (by rwa [show p+1+(n+1) = p+(n+1+1) by omega]) 0
        have g := fin.2
        rw [BEEP.Finish] at g
        exact prior_at clean h g.1
    | succ i =>
      have h := ih (p := p+1) fin.2 (by rwa [show p+1+n = p+(n+1) by omega]) i
      rw [Fin.val_succ,show p+(i.val+1)+1 = p+1+i.val+1 by omega]
      exact h

theorem Trail.drawsAt (h : Trail L v t m s) (clean : ¬FullBad L) {x : Draw n}
    (fin : BEEP.Finish L q d x) (a : At L v (p+n) d) (hi : p+n ≤ m) :
    Machine.Chain.drawsAt t p n = x := by
  funext i
  obtain ⟨z,u,hz,hu⟩ := h.data (p+i.val) (by omega)
  have e : u = x i := Option.some.inj (hu.symm.trans (at_draw clean fin a i).answer)
  rw [Machine.Chain.drawsAt,hz,e]
  rfl

theorem Trail.seedBuffer (h : Trail L v t m s) (hi : p+30 < m) :
    Machine.Chain.seedBuffer t p = (piece v (span (p+30))).extract 0 96 := by
  obtain ⟨z,u,hz,_⟩ := h.data (p+30) hi
  rw [Machine.Chain.seedBuffer,hz,Option.getD_some,target,ite_eq_right (by omega)]
  have hs : (digestBytes z).size = 32 := z.size_toArray
  rw [ByteArray.extract_append_right_exact _ _ _ _ hs.le,hs]
variable {L t : Log} {q : ByteArray} {p m : Nat} {s : Digest} {v : Proof}
variable {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
theorem Trail.samplesAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 < m)
    (seed : Seeded L k initial c u) (a : At L v (p+30) u.st)
    (buf : (piece v (span (p+30))).extract 0 96 = u.pending) :
    Machine.Chain.samplesAt t p = initial.2 := by
  obtain ⟨run,anchor⟩ := seed.source
  obtain ⟨seg,_,_,_,fin,samples,_⟩ := seed_capture run anchor
  rw [Machine.Chain.samplesAt,h.drawsAt clean fin a hi.le,h.seedBuffer hi,buf,samples]
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
def rootAt (t : Log) (k : Fin 3) : Digest :=
  let q := queryAt t (Policy.seedAt k)
  win q (q.size-40)

def dataAt (pre t : Log) (k : Fin 3) := seedData k pre (rootAt t k)

theorem Trail.seed_query (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (p+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    queryAt t p = Packed674.Wire.seedQuery c := by
  obtain ⟨run,anchor⟩ := seed.source
  obtain ⟨seg,_,query,_,fin,_⟩ := seed_capture run anchor
  obtain ⟨z,d,hz,hd⟩ := h.data p (by omega)
  have he : d = seg.draw 0 := Option.some.inj (hd.symm.trans (at_draw clean fin a 0).answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨p,hz⟩))
  have sub : (target v p z,d) ∈ L := by rw [eq]; exact List.mem_append_left _ mem
  rw [BEEP.Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt,hz,Option.getD_some]
  exact (congrArg Prod.fst (List.inj_on_of_nodup_map nd sub fin.1 he)).trans query

theorem Trail.rootAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : Policy.seedAt k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (Policy.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    Transcript.rootAt t k = initial.1 := by
  have size := (Packed674.Wire.seed_logged seed.source.1).1
  simp only [Transcript.rootAt,h.seed_query clean hi seed a eq hist,Packed674.Wire.seed_suffix c size,
    Packed674.Wire.seed_root seed.source.1]

def sampleOffset : Fin 3 → Nat := ![5840,6912,12040]
def virtualSamples : Fin 3 → Nat := ![880,7960,13088]

theorem sample_span (k : Fin 3) :
    (span (Policy.seedAt k+30)).1 = virtualSamples k ∧ 96 ≤ (span (Policy.seedAt k+30)).2 := by
  fin_cases k <;> decide +kernel

variable {π v front : Proof} {L t : Log} {m : Nat} {s : Digest} {k : Fin 3}
    {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}

theorem sample_piece (h : View π front v) (k : Fin 3) :
    (piece v (span (Policy.seedAt k+30))).extract 0 96 =
      π.extract (sampleOffset k) (sampleOffset k + 96) := by
  have fit : virtualSamples k + 96 ≤ v.size := by
    rw [h.size]
    apply le_trans _ h.hp
    fin_cases k <;> decide
  obtain ⟨eq,size⟩ := sample_span k
  rw [piece,eq,ByteArray.extract_extract,Nat.add_zero,Nat.min_eq_left (by omega)]
  fin_cases k
  · exact h.seed 5840 5936 (by decide) (by decide) (by decide)
  · exact h.disk 6912 7008 (by decide) (by decide) (by decide)
  · exact h.disk 12040 12136 (by decide) (by decide) (by decide)

theorem Trail.seed_samples (h : Trail L v t m s) (clean : ¬FullBad L) (view : View π front v)
    (hi : Policy.seedAt k+30 < m) (seed : Seeded L k initial c u) (a : At L v (Policy.seedAt k+30) u.st)
    (buf : u.pending = π.extract (sampleOffset k) (sampleOffset k+96)) :
    Machine.Chain.samplesAt t (Policy.seedAt k) = initial.2 :=
  h.samplesAt clean hi seed a ((sample_piece view k).trans buf.symm)

end
end Packed674.Columns14.Transcript

end

/-! ## Post -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Machine.Chain (frozen_sub capped_entry Base)
open PackedTable Table
theorem target_separate {v : Proof} (hv : 17888 ≤ v.size) {p : Nat} (hp : 0 < p) (s : Digest) :
    ¬ IsMerkleSize (target v p s).size := by
  apply not_merkle_of_aligned
  obtain ⟨_,div,cap⟩ := span_valid p
  rw [target,ite_eq_right hp.ne',ByteArray.size_append,
    show (digestBytes s).size = 32 from s.size_toArray,piece,ByteArray.size_extract]
  omega
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
    {j : Fin L.length} {root : Digest} {l : Layer}

theorem Trail.frozen (h : Trail L v t m s) (clean : ¬FullBad L) (hi : Policy.seedAt k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (Policy.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j) :
    frozenPrefix pre (Transcript.rootAt t k) = L.take (j.val+1) := by
  rw [h.rootAt clean hi seed a eq hist]
  refine frozen_sub entry eq ?_
  obtain ⟨d,mem⟩ := queryAt_mem (t := t) (p := Policy.seedAt k) (by rw [h.len]; omega)
  rw [h.seed_query clean hi seed a eq hist] at mem
  obtain ⟨i,lt,get⟩ := List.mem_iff_getElem.mp (hist.sub _ mem)
  have size := (Packed674.Wire.seed_logged seed.source.1).1
  obtain ⟨x,y,hxy⟩ := entry.query
  have large : i < L.length := by rw [eq,List.length_append]; omega
  have get' : L[i].1 = Packed674.Wire.seedQuery c := by simp only [eq,List.getElem_append_left lt,get]
  have present : ((tree k).pair 1 x y,Packed674.Wire.seedRoot c) ∈ L := by
    rw [← Packed674.Wire.seed_root seed.source.1]
    exact List.mem_iff_getElem.mpr ⟨j.val,j.isLt,hxy⟩
  have early := Packed674.Wire.seed_before c size (capped_entry hist mem) clean ⟨i,large⟩ get' present
  rw [← Packed674.Wire.seed_root seed.source.1] at early
  obtain ⟨z,hz,hget⟩ := List.mem_iff_getElem.mp early
  rw [List.length_take] at hz
  change z < min i L.length at hz
  rw [List.getElem_take] at hget
  have same := congrArg Fin.val (entry.unique ⟨z,by omega⟩ (congrArg Prod.snd hget))
  change z = j.val at same
  omega

theorem Trail.dataAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : Policy.seedAt k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (Policy.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j)
    {r : Nat} (cut : r = j.val+1) :
    Transcript.dataAt pre t k = rowsBefore L k r initial.1 := by
  funext i
  unfold Transcript.dataAt seedData rowsBefore
  rw [h.frozen clean hi seed a eq hist entry,h.rootAt clean hi seed a eq hist,cut]
def layerBase {u : Assignment keys} (i : Fin (maskLimit u)) (k : Fin 3)
    (input : Log → Weight × E2) : Base (coordinates u k) := fun pre _ t =>
  let x := coordinates u k
  let R := if hr : ¬ Repeats 16 x then chartAt u k i hr else ∅
  Seed.initialLayer k x (dataAt pre t k) (input t).1 (input t).2 (samplesAt t (Policy.seedAt k)).toList R

theorem post_layer {seedCur endSeed cur last : Packed674.Wire.Cursor} {b : BEEP.Block}
    {st : Packed674.Wire.State} {u : Assignment keys} {r : Policy.Route}
    (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (hv : 17888 ≤ v.size) (seed : Seeded L k (st.1.1,st.1.2) seedCur endSeed)
    (pin : b.seed.query = Packed674.Wire.seedQuery seedCur)
    (seedAt : At L v (Policy.seedAt k+30) endSeed.st)
    (foldAt : At L v (Policy.blockAt k) cur.st) (empty : cur.pending = .empty)
    {ss : Array Packed674.Sample} {y : FE2} (fold : Folded L k st cur last b ss y)
    (entry : RootEntry (tree k) L st.1.1 j)
    (f : Log → Weight × E2) (W : Weight)
    (feed : ∀ i, r.feed u i k = seedFeed (coordinates u k) (Policy.seedAt k) (layerBase i k f))
    (readSamples : ∀ t, Trail L v t (Policy.blockAt k) cur.st →
      samplesAt t (Policy.seedAt k) = st.1.2)
    (value : ∀ t, Trail L v t (Policy.blockAt k) cur.st → History L b.first.segment.query t →
      f t = (W,st.2.1.toE2)) : Policy.Posted r u L j k st b W := by
  have layout := fold.layout
  obtain ⟨seg,_,query,_,fin,_⟩ := seed_capture seed.source.1 seed.source.2
  have a : At L v (Policy.seedAt k+1) (seg.draw 0) := at_draw clean fin seedAt 0
  obtain ⟨z,prev,mem⟩ := a.prev
  rw [BEEP.Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have same := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem fin.1 rfl)
  change target v (Policy.seedAt k) z = seg.query at same
  obtain ⟨t,hist,tr⟩ := At.trail (p := Policy.seedAt k) (s := z) (L := L) (v := v)
    ⟨a.unique,by fin_cases k <;> decide,prev⟩ ver
  rw [same,query,← pin] at hist
  have high : Policy.seedAt k+30 < Policy.blockAt k := by fin_cases k <;> decide
  refine ⟨entry,⟨seedCur,t,(Packed674.Wire.seed_logged seed.source.1).1,?_,pin,
    (Packed674.Wire.seed_root seed.source.1).symm,hist,tr.len⟩,?_⟩
  · rw [pin,← query,← same]
    exact target_separate hv (by fin_cases k <;> decide) _
  obtain ⟨w,walk,trail⟩ := foldAt.fold_history ver empty layout
  refine ⟨cur,last,st.1.2,w,empty,layout,walk,trail.len,?_⟩
  intro i hr pre tail eq prior
  rw [feed]
  simp only [seedFeed,layerBase,dite_eq_left hr,trail.dataAt clean high.le seed seedAt eq prior entry rfl,
    value w trail walk,readSamples w trail,fold.input]
end
end Packed674.Columns14.Transcript

end

/-! ## Message -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Machine.Chain (digestAt pairAt challengesAt delta)
open Recovery
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {m p : Nat} {s : Digest} {v : Proof}
theorem Trail.digestAt (h : Trail L v t m s) (hi : p < m) {d : Digest}
    (a : fmAns (target v) zeroDL L p = some d) : Machine.Chain.digestAt t p = d := by
  obtain ⟨z,u,hz,hu⟩ := h.data p hi
  rw [Machine.Chain.digestAt,hz,Option.getD_some]
  exact Option.some.inj (hu.symm.trans a)

theorem Trail.pairAt (h : Trail L v t m s) (hi : p+1 < m) {ab : FE2 × FE2}
    (a : Queried L v p ab) : Machine.Chain.pairAt t p = ab := by
  obtain ⟨d,e,hd,he,ha,hb⟩ := a
  rw [Machine.Chain.pairAt,h.digestAt (by omega) hd,h.digestAt hi he]
  exact Prod.ext (FE2.toE2_injective ha) (FE2.toE2_injective hb)

theorem Trail.challengesAt (h : Trail L v t m s) (hi : p+17 ≤ m)
    {cs : Array (FE2 × FE2)} (a : Captured L v p cs) : Machine.Chain.challengesAt t p = cs := by
  apply Array.ext
  · rw [Machine.Chain.challengesAt,Array.size_ofFn,a.1]
  intro i _ hi'
  let j : Fin 4 := ⟨i,by rw [← a.1]; exact hi'⟩
  have small : delta j.val ≤ 15 := by generalize j = j'; fin_cases j' <;> decide
  have e := h.pairAt (p := p+delta j.val) (by omega) (a.2 j)
  simp only [Machine.Chain.challengesAt,Array.getElem_ofFn]
  exact e.trans (getElem!_pos cs i hi')
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k l : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
    {j : Fin L.length} {root : Digest} {b : BEEP.Block} {st z : Packed674.Wire.State} {e : Early}

def highAt (t : Log) (l : Fin 3) := (queryAt t (Policy.seedAt l)).extract 32 96

theorem Trail.highAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : Policy.seedAt l+30 ≤ m)
    (seed : ∃ i w, Folded L k st c i e.block e.ss e.y ∧
      Packed674.Wire.Success L (Packed674.Wire.takeBytes 64) i e.high w ∧ Seeded L l z.1 w e.request.cursor)
    (a : At L v (Policy.seedAt l+30) e.request.cursor.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    Transcript.highAt t l = e.high := by
  obtain ⟨i,w,fold,read,run⟩ := seed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := fold.layout
  obtain ⟨_,_,sz,hw⟩ := Packed674.Wire.take_ok read
  have pen : w.pending = e.high := by rw [hw]; exact (congrArg (· ++ e.high) empty).trans ByteArray.empty_append
  have size : (digestBytes w.st).size = 32 := w.st.size_toArray
  rw [Transcript.highAt,h.seed_query clean hi run a eq hist,Packed674.Wire.seedQuery,
    ByteArray.extract_append_right_exact _ _ _ _ size.le,size,pen]
  change ((e.high ++ _) ++ _).extract 0 64 = _
  rw [ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]

def messageAt (k : Fin 3) (x : Position k → Word) (pre t : Log) : Tup E2 4 :=
  Seed.select x (dataAt pre t k) (samplesAt t (Policy.seedAt k)).toList

attribute [local irreducible] Seed.select rowsBefore samplesAt dataAt
theorem Trail.messageAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : Policy.seedAt k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (Policy.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j)
    {r : Nat} (cut : r = j.val+1)
    (x : Position k → Word) (samples : Machine.Chain.samplesAt t (Policy.seedAt k) = initial.2) :
    Transcript.messageAt k x pre t = Seed.select x (rowsBefore L k r initial.1) initial.2.toList := by
  rw [Transcript.messageAt,h.dataAt clean hi seed a eq hist entry cut,samples]
end
end Packed674.Columns14.Transcript

end
