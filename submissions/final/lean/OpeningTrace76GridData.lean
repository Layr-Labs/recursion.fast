import OpeningTrace76FrontPlan
import OpeningTrace76Live
import OpeningTrace76Public
import Backward76
import OpeningTrace76Average
section
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674 Packed674.Wire BEEP
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (frozenPrefix)
open Machine.Chain (drawsAt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
def firstSamples (xs : Array Digest) (buf : ByteArray) : Array Sample :=
  let val := fun i => Packed674.readE (digestBytes xs[i]!) 0
  (Array.range 7).map fun i =>
    (⟨val (5*i), (List.range 4).map (fun j => val (5*i+1+j)),
      Packed674.readE buf (16*i)⟩ : Packed674.Sample)
def gridMessage (X : Coordinates) (pre : Log) (q : ByteArray) (t : Log) : Tup E2 4 :=
  let head := ((t.reverse.drop 37).headD (q,default)).1
  let root := rootAt .first t
  message X .first (frozenPrefix pre root) root
    (firstSamples (List.ofFn (drawsAt t 2 35)).toArray (head.extract 32 144))
variable {L t pre tail : Log} {stmt : Digest} {pi : Proof} {p : PrefixData}
    {s : Initial.Data} {q : ByteArray} {j : Fin L.length}
theorem frozen_before {root : Digest} (clean : ¬FullBad L) (atRoot : L[j.val].2 = root)
    (log : L = pre ++ tail) (before : j.val < pre.length) :
    frozenPrefix pre root = L.take (j.val+1) := by
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  have sub : pre = L.take pre.length := by rw [log,List.take_left]
  have same (i : Nat) (hi : i < pre.length) : pre[i] = L[i]'(by rw [log]; simp; omega) := by
    have e : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← e,List.getElem_take]
  have mem : root ∈ pre.map Prod.snd :=
    List.mem_map.mpr ⟨pre[j.val],List.getElem_mem before,by rw [same,atRoot]⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have hv : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  rw [same] at hv
  have e : (L.map Prod.snd)[i]'(by rw [log]; simp; omega) = (L.map Prod.snd)[j.val]'(by simp) := by
    simpa only [List.getElem_map,atRoot] using hv
  have he := nd.getElem_inj_iff.mp e
  change pre.take (i+1) = _
  rw [he,sub,List.take_take,min_eq_left before]
theorem SeedSlot.frozen {l : Layer} {root : Digest} (slot : SeedSlot l t root)
    (hist : History pre q t) (clean : ¬FullBad L) (log : L = pre ++ tail)
    (atRoot : L[j.val].2 = root) : frozenPrefix pre root = L.take (j.val+1) := by
  apply frozen_before clean atRoot log
  obtain ⟨r,a,here,_,win⟩ := slot.placed
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp (hist.sub _ here.mem)
  have ki : k < L.length := by rw [log]; simp; omega
  have kr : L[k] = (r,a) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem ki,log,List.getElem?_append_left hk,List.getElem?_eq_getElem hk,he]
  by_contra! late
  apply clean
  right; right
  refine ⟨k,j.val,by omega,j.isLt,?_⟩
  rwa [atRoot,kr]
theorem gridMessage_eq (X : Coordinates)
    (clean : ¬FullBad L) (hp : Initial.recover stmt pi L = some (p,s))
    (prior : Grid.Prior76 L s.state t) (atRoot : L[j.val].2 = s.cap)
    (more : Log) (log : L = pre ++ tail) (hist : History pre q (more.reverse ++ t))
    (head : ∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes s.state ++ (s.pending ++ b)) :
    gridMessage X pre q (more.reverse ++ t) = message X .first (L.take (j.val+1)) s.cap s.samples := by
  obtain ⟨u,len,start,size⟩ := recovered_anchor hp
  obtain ⟨seg,eq,_,fin,out,_⟩ := recovered_seed hp
  obtain ⟨i,key,_,window⟩ := Auth.initial_entry hp
  rw [key,← eq] at window
  have h : History L seg.query u := by
    have cap := window.1
    rw [eq,Initial.question,ByteArray.append_assoc] at cap ⊢
    exact start.atQuery cap
  have bound : (digestBytes s.state ++ ByteArray.empty).size ≤ queryCap := by
    rw [ByteArray.append_empty,show (digestBytes s.state).size = 32 from s.state.size_toArray]; decide
  have ht := (prior .empty bound).unique clean ((h.finish fin).atQuery bound) rfl
  subst t
  let seed := trail seg.query u seg.draw
  have n : seed.length = 37 := by unfold seed; rw [trail_length,len]
  have add : Adds seed (more.reverse ++ seed) more.length := by
    constructor
    · rw [List.length_append,List.length_reverse,Nat.add_comm]
    · rw [List.reverse_append]; exact List.prefix_append _ _
  have seen : SeedSlot .first seed s.cap := by
    refine ⟨seg.query,seg.draw 0,?_,?_,window⟩
    · rw [show seedIndex .first = u.length from len.symm]
      exact trail_slot
    · rw [eq,congrArg Initial.Data.cap out]
      exact first_suffix _ _ _ size
  have frozen := (seen.next add).frozen hist clean log atRoot
  have draws := trail_draws (x := seg.draw) (q := seg.query) (t := u) add
  rw [len] at draws
  have drop : (more.reverse ++ seed).reverse.drop 37 = more := by
    rw [List.reverse_append,List.reverse_reverse]
    exact (show seed.reverse.length = 37 from List.length_reverse.trans n) ▸ List.drop_left
  obtain ⟨b,head⟩ := head
  have sz := (prior_grid hp).1
  have hd : (digestBytes s.state).size = 32 := s.state.size_toArray
  have read : (more.headD (q,default)).1.extract 32 144 = s.pending := by
    have endAt : (digestBytes s.state ++ s.pending).size = 144 := by rw [ByteArray.size_append,hd,sz]
    rw [head,← ByteArray.append_assoc,← endAt,ByteArray.extract_append_size_left,
      ByteArray.size_append,ByteArray.extract_append_eq_right hd.symm rfl]
  dsimp only [gridMessage]
  rw [drop,read,(seen.next add).rootAt_eq,frozen,draws,congrArg Initial.Data.pending out,
    congrArg Initial.Data.samples out]
  rfl
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open Machine (Future)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit
variable (u : Assignment keys) (l : Layer)
theorem slots (hr : ¬ Repeats 16 (points u l)) :
    Nonempty (↥(Machine.Charts.choices (points u l)) ↪ Fin (maskLimit u)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_coe,Fintype.card_fin]
  exact points_choices u l hr
def slot (R : Finset (Fin (sites l))) : Fin (maskLimit u) :=
  if h : ¬ Repeats 16 (points u l) ∧ R ∈ Machine.Charts.choices (points u l) then
    (slots u l h.1).some ⟨R,h.2⟩
  else primary u
def chart (i : Fin (maskLimit u)) : Finset (Fin (sites l)) :=
  if hr : ¬ Repeats 16 (points u l) then
    if h : ∃ R, (slots u l hr).some R = i then h.choose.val else ∅
  else ∅
theorem chart_slot (hr : ¬ Repeats 16 (points u l)) {R : Finset (Fin (sites l))}
    (mem : R ∈ Machine.Charts.choices (points u l)) : chart u l (slot u l R) = R := by
  let f := (slots u l hr).some
  have ex : ∃ S, f S = f ⟨R,mem⟩ := ⟨_,rfl⟩
  rw [chart,dite_eq_left hr,slot,dite_eq_left (And.intro hr mem),dite_eq_left ex]
  exact congrArg Subtype.val (f.injective ex.choose_spec)
def chartPlan (e : Events) (R : Finset (Fin (sites l))) : Future.Plan := plans e u (slot u l R)
theorem chart_live {e : Events} {L : Log} (h : Live e L u) (R : Finset (Fin (sites l))) :
    (Future.book (chartPlan u l e R) L).failed = false := h.active _
end
end Packed674.Opening76Domain
end
end
section
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (Future frozenPrefix)
open Machine.Charts (domain)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit
def firstLoss (x : Fin 20971520 → Word) (data : Fin 20971520 → ByteArray)
    (R : Finset (Fin 20971520)) :=
  First.joint (domain x) (119000+2) (Domain.initial x data 119000 0 0 [] R)
    (Domain.candidates x 24837 119000 data)
def firstSeed (x : Fin 20971520 → Word) (data : Fin 20971520 → ByteArray)
    (R : Finset (Fin 20971520)) : Ordinary :=
  if h : ¬Domain.Marked x 24837 119000 80 ∧ ¬Repeats 16 x then
    fields (n := 34) _ (firstLoss x data R)
      (Domain.first_card x data _ (119000+2) (by decide) h.1 h.2)
  else skip
def laterLoss (l : Later.Stage) (x : Fin (Domain.sites l) → Word)
    (data : Fin (Domain.sites l) → ByteArray) (R : Finset (Fin (Domain.sites l))) :=
  Later.joint (domain x) (Domain.marks l+2)
    (Domain.initial x data (Domain.marks l) 0 0 [] R)
    (Domain.candidates x (Later.degree l) (Domain.marks l) data) l
def laterSeed (l : Later.Stage) (x : Fin (Domain.sites l) → Word)
    (data : Fin (Domain.sites l) → ByteArray) (R : Finset (Fin (Domain.sites l))) : Ordinary :=
  if h : ¬Domain.Marked x (Later.degree l) (Domain.marks l) (Later.bits l) ∧ ¬Repeats 16 x then
    fields (n := 29) _ (laterLoss l x data R)
      (Domain.later_card l x data _ (Domain.marks l+2) (by omega) h.1 h.2)
  else skip
def seedData (l : Layer) (pre : Log) (q : ByteArray) :=
  let root := win q (q.size-40)
  Auth.data l (frozenPrefix pre root) root
def seedAt (u : Assignment keys) (i : Fin (maskLimit u)) (pre : Log) (q : ByteArray) :
    Layer → Ordinary
  | .first => firstSeed (points u .first) (seedData .first pre q) (chart u .first i)
  | .middle => laterSeed .middle (points u .middle) (seedData .middle pre q) (chart u .middle i)
  | .last => laterSeed .last (points u .last) (seedData .last pre q) (chart u .last i)
def seedEvents (rest : Events) : Events := fun u i pre q t =>
  if t.length = seedIndex .first then seedAt u i pre q .first
  else if t.length = seedIndex .middle then seedAt u i pre q .middle
  else if t.length = seedIndex .last then seedAt u i pre q .last
  else rest u i pre q t
end
end Packed674.Opening76Domain
end
section
section
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (Future frozenPrefix)
open Machine.Charts (domain)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit gridSpan seedAt
def SeedFixed (e : Events) : Prop :=
  ∀ (u : Assignment keys) (i : Fin (maskLimit u)) (pre : Log) (q : ByteArray)
    (t : Log) (l : Layer), t.length = seedIndex l → q.size % 8 = 0 →
    issue e u i pre q t = (seedAt u i pre q l).val
theorem seed_fixed (vk : Digest) (temp : DynamicMatrix.Template) (grid : GridSource) (rest : Events) :
    SeedFixed (frontEvents vk temp grid (seedEvents rest)) := by
  intro u i pre q t l n size
  have early : t.length < 37 ∨ 37+gridSpan < t.length := by
    rw [n]
    cases l <;> simp only [seedIndex] <;> omega
  have nd (k : Layer) : t.length ≠ drawIndex k := by
    rw [n]
    cases l <;> cases k <;> simp only [drawIndex,seedIndex,blockIndex] <;> omega
  have value : issue (frontEvents vk temp grid (seedEvents rest)) u i pre q t =
      base (frontEvents vk temp grid (seedEvents rest)) u i pre q t := by
    unfold issue
    split
    · simp only [Route.overlay,nd,↓reduceIte,ite_self]
    · rfl
  rw [value,base,ite_eq_left (aligned size),frontEvents,ite_eq_right (by omega),
    ite_eq_right (by omega),seedEvents,n]
  cases l <;> simp only [seedIndex] <;> split_ifs <;> first | rfl | omega
structure SeedPlace (L : Log) (l : Layer) (root : Digest) (q : ByteArray) : Prop where
  prior : ∃ t, History L q t ∧ t.length = seedIndex l
  aligned : q.size % 8 = 0
  winEq : win q (q.size-40) = root
  bound : InWins root q
variable {L pre tail : Log} {q : ByteArray} {j : Fin L.length} {a root : Digest} {l : Layer}
theorem SeedPlace.data (place : SeedPlace L l root q) (clean : ¬FullBad L)
    (log : L = (pre ++ [(q,a)]) ++ tail) (atRoot : L[j.val].2 = root) :
    seedData l pre q = Auth.data l (L.take (j.val+1)) root := by
  have early : j.val < pre.length := by
    by_contra! h
    have le : pre.length < L.length := by rw [log]; simp
    have here : L[pre.length] = (q,a) := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem le,log]
      simp
    apply clean
    right; right
    refine ⟨pre.length,j.val,h,j.isLt,?_⟩
    rw [atRoot,here]
    exact place.bound
  rw [List.append_assoc] at log
  dsimp only [seedData]
  rw [place.winEq,frozen_before clean atRoot log early]
end
end Packed674.Opening76Domain
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674 Packed674.Wire BEEP Columns14.Reader
open Opening76Domain (SeedPlace)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
variable {L t : Log} {stmt : Digest} {pi : Proof} {p : PrefixData}
    {s : Initial.Data} {q : ByteArray} {c w : Cursor} {l : Layer}
theorem first_place (hp : Initial.recover stmt pi L = some (p,s)) :
    SeedPlace L .first s.cap (Initial.question (pi.extract 0 (pi.size-59)) p.state) := by
  obtain ⟨u,len,start,size⟩ := recovered_anchor hp
  obtain ⟨seg,eq,_,fin,out,_⟩ := recovered_seed hp
  obtain ⟨i,key,_,window⟩ := Auth.initial_entry hp
  rw [key] at window
  refine ⟨⟨u,?_,len⟩,?_,?_,window⟩
  · have cap := window.1
    rw [Initial.question,ByteArray.append_assoc] at cap ⊢
    exact start.atQuery cap
  · simp only [Initial.question,Initial.root,ByteArray.size_append,ByteArray.size_extract,
      show (digestBytes p.state).size = 32 from p.state.size_toArray,
      show ∀ x, (Trial.bytes 8 x).size = 8 by intro x; simp [Trial.bytes,ByteArray.size]]
    unfold Initial.table Initial.frontEnd at *
    rw [ByteArray.size_extract] at size
    omega
  · rw [congrArg Initial.Data.cap out]
    exact first_suffix _ _ _ size
theorem next_place {a z : PartialOpening} {cs : Pairs} (ne : l ≠ .last)
    (h : Early L l a c z w cs) (ready : Ready L l a c) :
    ∃ seg : Segment 30, seg.Observed L (Opening.seedPrice (nextLayer l)) ∧
      SeedPlace L (nextLayer l) z.next.1 seg.query ∧
      ∀ i, fullRead z.next.2.toList (fullProbes seg.fields i) := by
  obtain ⟨ss,y,b,high,v,initial,f,d,e,size,out,r,scalar,fold,read,_,seed,adv,rows,grouped,eq⟩ := h
  obtain ⟨t,len,start,empty,slot⟩ := ready.tracked
  obtain ⟨u,g,endFold,emp,pairs⟩ := block_track fold start len empty
  have n : u.length = seedIndex (nextLayer l) := by
    rw [g.len,len]
    cases l <;> first | contradiction | rfl
  obtain ⟨_,_,sz,rfl⟩ := take_ok read
  obtain ⟨fit,root,_⟩ := later_size seed
  obtain ⟨seg,obs,key,fin,samples,probes⟩ := later seed
  have pending : (b.pending ++ high).size = 64 := by rw [emp,ByteArray.empty_append,sz]
  let v : Cursor := {b with k := b.k+64,pending := b.pending ++ high}
  have length : (Wire.seedQuery v).size = 136 := by
    change v.k+40 ≤ v.pi.size at fit
    simp only [Wire.seedQuery,ByteArray.size_append,ByteArray.size_extract,
      show (digestBytes v.st).size = 32 from v.st.size_toArray,
      show v.pending.size = 64 from pending]
    omega
  have cap : (Wire.seedQuery v).size ≤ queryCap := by rw [length]; decide
  rw [eq]
  refine ⟨seg,obs,⟨⟨u,?_,n⟩,?_,?_,?_⟩,probes⟩
  · rw [key]; exact endFold.atQuery cap
  · rw [key,length]
  · change _ = initial.1
    rw [key,root,seed_suffix v fit]
  · change InWins initial.1 _
    rw [key,root]
    exact seed_window v fit cap
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP Route
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
def extendRound {n : Nat} (t : Log) (e : Round n) :=
  trail e.segment.query t e.segment.draw
structure RoundPlace {n : Nat} (L : Log) (l : Layer) (t : Log) (j : Nat) (e : Round n) : Prop where
  prior : History L e.segment.query t
  large : 40 < e.segment.query.size
  aligned : e.segment.query.size % 8 = 0
  restore : BEEP.restore (count l j-6) e.data.cs e.segment = e
structure Placed {m : Nat} (L : Log) (l : Layer) (t : Log) (root : Digest)
    (a : Round 4) (b : Round 3) (c : Round m) (d : Round 0) : Prop where
  len : t.length = blockIndex l
  slot : SeedSlot l t root
  p₀ : RoundPlace L l t 0 a
  p₁ : RoundPlace L l (extendRound t a) 1 b
  p₂ : RoundPlace L l (extendRound (extendRound t a) b) 2 c
  p₃ : RoundPlace L l (extendRound (extendRound (extendRound t a) b) c) 3 d
  link₀ : b.data.cs = a.out ++ [a.fresh (BEEP.pending (count l 1-6) b.segment.query)]
  link₁ : c.data.cs = b.out ++ [b.fresh (BEEP.pending (count l 2-6) c.segment.query)]
def First.placed (b : First) (L : Log) (root st : Digest) :=
  ∃ t, Track L t st ∧ Placed L .first t root b.first b.second b.third b.last
def laterPlaced (b : Block) (L : Log) (l : Layer) (root st : Digest) :=
  ∃ t, Track L t st ∧ Placed L l t root b.first b.second b.third b.last ∧
    b.last.data.cs = b.third.out ++ [b.third.fresh (BEEP.pending (count l 3-6) b.last.segment.query)]
variable {L t : Log} {c w : Cursor} {l : Layer} {j n price : Nat} {s z : RState} {e : Round n}
theorem RoundAt.location (h : RoundAt e L l price j c w s z) (hj : j ≤ 3)
    (start : Track L t c.st) (sz : c.pending.size = 0 ∨ c.pending.size = 16) :
    RoundPlace L l t j e ∧ Track L (extendRound t e) w.st ∧
    BEEP.pending (count l j - 6) e.segment.query = c.pending := by
  have hist := (round_track h hj start (by omega)).1
  obtain ⟨len,finish,v,r,hv,hr,he,hd⟩ := h.layout
  have a : val (e.segment.draw 0) = e.a := FE2.toE2_injective (congrArg Prod.fst e.pair).symm
  have b : val (e.segment.draw 1) = e.b := FE2.toE2_injective (congrArg Prod.snd e.pair).symm
  have cap : 6 ≤ count l j := by unfold count; split <;> omega
  obtain ⟨buf,pay⟩ := BEEP.slices (j := count l j-6) c.pending v r c.st (by omega) hr
  rw [← he] at buf pay
  have size : e.segment.query.size = 32 + (c.pending.size + (4+s.2.1.size)*16 + 8) := by
    rw [he,ByteArray.size_append,ByteArray.size_append,ByteArray.size_append,
      show (digestBytes c.st).size = 32 from c.st.size_toArray,hv,hr]
  refine ⟨⟨hist,by omega,by omega,?_⟩,hist.finish finish,buf⟩
  unfold BEEP.restore
  simp only [h.checks,a,b,pay,Array.toArray_toList,← hd]
end
end Trial.Entry.Opening.Trace
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Packed674 Packed674.BEEP Machine.Future Wire
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open Route
def ReadyAt (L : Log) (l : Layer) (c : Cursor) (root : Digest) :=
  ∃ t, t.length = blockIndex l ∧ Track L t c.st ∧ c.pending = .empty ∧ SeedSlot l t root
variable {L : Log} {c t : Cursor} {cs : Pairs} {ss samples : Array Packed674.Sample}
    {y target : FE2}
theorem Four.placeFirst
    (h : Four L .first c t samples target cs ss y) {root : Digest} (ready : ReadyAt L .first c root) (seg : Segment 35)
    (read : ∀ i, fullRead samples.toList (seven seg.fields i)) :
    ∃ b : First, b.seed = seg ∧ b.first.data.cs = samples.toList ∧ b.challenges = cs ∧
      b.last.out = ss.toList ∧ b.claim target.toE2 = y.toE2 ∧
      b.first.segment.Observed L (priceAt .first 0) ∧
      b.second.segment.Observed L (priceAt .first 1) ∧
      b.third.segment.Observed L (priceAt .first 2) ∧
      b.last.segment.Observed L (priceAt .first 3) ∧ b.placed L root c.st := by
  obtain ⟨x₁,x₂,x₃,x₄,u,v,w,h₀,h₁,h₂,h₃,cfg,_⟩ := h
  obtain ⟨z₀,e₀,he₀,a₀,f₀,sz₀,out₀⟩ :=
    live h₀ (j:=0) (m:=2) rfl (by decide) rfl (by decide)
  have eq₀ := ForInStep.yield.inj he₀
  subst z₀
  obtain ⟨z₁,e₁,he₁,a₁,f₁,sz₁,out₁⟩ :=
    live h₁ (j:=1) (m:=1) a₀.next (by decide) rfl (by decide)
  have eq₁ := ForInStep.yield.inj he₁
  subst z₁
  obtain ⟨z₂,e₂,he₂,a₂,f₂,sz₂⟩ :=
    fixed h₂ (j:=2) a₁.next (by decide) (by decide)
  have eq₂ := ForInStep.yield.inj he₂
  subst z₂
  obtain ⟨z₃,e₃,he₃,a₃,end₃,empty⟩ :=
    fixed h₃ (j:=3) a₂.next (by decide) (by decide)
  have eq₃ := ForInStep.yield.inj he₃
  subst z₃
  have eq : cs = x₄.1 := congrArg Prod.fst cfg
  have st : ss = x₄.2.1 := congrArg (fun z => z.2.1) cfg
  have et : y = x₄.2.2.1 := congrArg (fun z => z.2.2) cfg
  have probe : ∀ i, readAt e₀.data (packProbes 3 7 seg.fields i) := by
    intro i
    rw [readAt_iff,a₀.checks]
    exact seven_read (read i)
  have link₀ : Joined (m := 2) e₀ e₁ := by rw [Joined,a₁.checks]; exact f₀
  have link₁ : Joined (m := 1) e₁ e₂ := by rw [Joined,a₂.checks]; exact f₁
  have link₂ : e₃.data.cs = e₂.out := a₃.checks.trans f₂
  let b : First := ⟨seg,e₀,e₁,e₂,e₃,probe,link₀,link₁,link₂⟩
  refine ⟨b,rfl,a₀.checks,?_,?_,?_,a₀.seen,a₁.seen,a₂.seen,a₃.seen,?_⟩
  · rw [eq,a₃.pair,a₂.pair,a₁.pair,a₀.pair]; rfl
  · rw [st]; exact end₃.symm
  · rw [et,a₃.claim,a₂.claim,a₁.claim,a₀.claim]; rfl
  · obtain ⟨t,len,start,emp,slot⟩ := ready
    obtain ⟨p₀,t₀,_⟩ := a₀.location (by decide) start (.inl (by rw [emp]; rfl))
    obtain ⟨p₁,t₁,b₁⟩ := a₁.location (by decide) t₀ (.inr sz₀)
    obtain ⟨p₂,t₂,b₂⟩ := a₂.location (by decide) t₁ (.inr sz₁)
    obtain ⟨p₃,_,b₃⟩ := a₃.location (by decide) t₂ (.inl (by rw [sz₂]; rfl))
    exact ⟨t,start,len,slot,p₀,p₁,p₂,p₃,a₁.checks.trans (by rw [b₁,out₀]),a₂.checks.trans (by rw [b₂,out₁])⟩
theorem Four.placeLater {l : Layer} (ne : l ≠ .first)
    (h : Four L l c t samples target cs ss y) {root : Digest} (ready : ReadyAt L l c root) (seg : Segment 30)
    (read : ∀ i, fullRead samples.toList (fullProbes seg.fields i)) :
    ∃ b : Block, b.seed = seg ∧ b.first.data.cs = samples.toList ∧ b.challenges = cs ∧
      b.last.out = ss.toList ∧ b.claim target.toE2 = y.toE2 ∧
      b.first.segment.Observed L (priceAt l 0) ∧
      b.second.segment.Observed L (priceAt l 1) ∧
      b.third.segment.Observed L (priceAt l 2) ∧
      b.last.segment.Observed L (priceAt l 3) ∧ laterPlaced b L l root c.st := by
  obtain ⟨x₁,x₂,x₃,x₄,u,v,w,h₀,h₁,h₂,h₃,cfg,_⟩ := h
  obtain ⟨z₀,e₀,he₀,a₀,f₀,sz₀,out₀⟩ :=
    live h₀ (j:=0) (m:=2) rfl (by decide) rfl (by cases l <;> decide)
  have eq₀ := ForInStep.yield.inj he₀
  subst z₀
  obtain ⟨z₁,e₁,he₁,a₁,f₁,sz₁,out₁⟩ :=
    live h₁ (j:=1) (m:=1) a₀.next (by decide) rfl (by cases l <;> decide)
  have eq₁ := ForInStep.yield.inj he₁
  subst z₁
  obtain ⟨z₂,e₂,he₂,a₂,f₂,sz₂,out₂⟩ :=
    live h₂ (j:=2) (m:=0) a₁.next (by decide) rfl (by cases l <;> first | contradiction | decide)
  have eq₂ := ForInStep.yield.inj he₂
  subst z₂
  obtain ⟨z₃,e₃,he₃,a₃,end₃,empty⟩ :=
    fixed h₃ (j:=3) a₂.next (by decide) (by cases l <;> decide)
  have eq₃ := ForInStep.yield.inj he₃
  subst z₃
  have eq : cs = x₄.1 := congrArg Prod.fst cfg
  have st : ss = x₄.2.1 := congrArg (fun z => z.2.1) cfg
  have et : y = x₄.2.2.1 := congrArg (fun z => z.2.2) cfg
  have probe : ∀ i, readAt e₀.data (packProbes 3 6 seg.fields i) := by
    intro i
    rw [readAt_iff,a₀.checks]
    exact full_to_read (read i)
  have link₀ : Joined (m := 2) e₀ e₁ := by rw [Joined,a₁.checks]; exact f₀
  have link₁ : Joined (m := 1) e₁ e₂ := by rw [Joined,a₂.checks]; exact f₁
  have link₂ : Joined (m := 0) e₂ e₃ := by rw [Joined,a₃.checks]; exact f₂
  let b : Block := ⟨seg,e₀,e₁,e₂,e₃,probe,link₀,link₁,link₂⟩
  refine ⟨b,rfl,a₀.checks,?_,?_,?_,a₀.seen,a₁.seen,a₂.seen,a₃.seen,?_⟩
  · rw [eq,a₃.pair,a₂.pair,a₁.pair,a₀.pair]; rfl
  · rw [st]; exact end₃.symm
  · rw [et,a₃.claim,a₂.claim,a₁.claim,a₀.claim]; rfl
  · obtain ⟨t,len,start,emp,slot⟩ := ready
    obtain ⟨p₀,t₀,_⟩ := a₀.location (by decide) start (.inl (by rw [emp]; rfl))
    obtain ⟨p₁,t₁,b₁⟩ := a₁.location (by decide) t₀ (.inr sz₀)
    obtain ⟨p₂,t₂,b₂⟩ := a₂.location (by decide) t₁ (.inr sz₁)
    obtain ⟨p₃,_,b₃⟩ := a₃.location (by decide) t₂ (.inr sz₂)
    exact ⟨t,start,⟨len,slot,p₀,p₁,p₂,p₃,a₁.checks.trans (by rw [b₁,out₀]),a₂.checks.trans (by rw [b₂,out₁])⟩,
      a₃.checks.trans (by rw [b₃,out₂])⟩
end
end Trial.Entry.Opening.Trace
end
end
section
section
namespace Trial.Entry.Opening.Trace
open RecursionFast LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Basis BEEP Adaptive Machine.Future
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
theorem front_tail (ts : List Bridge.Term) (r : E2) :
    Columns14.IgnoresTail 24832 (frontWeight (Bridge.placed ts) r) := by
  intro lo hi w
  rw [frontWeight_apply,frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.val/16 < 24832
  · rw [Columns14.low_read (b:=15) (n:=24832) (by decide) (by decide) _ _ _ _ _ h]
  · have far : Bridge.capacity ≤ i.val := by unfold Bridge.capacity Bridge.height; omega
    simp [Bridge.placed_column,Bridge.outside ts i.val far]
theorem First.truncate {W : Weight} (hw : Columns14.IgnoresTail 24832 W)
    (a : First) (lo hi : Nat → E2) :
    a.projected W (message (24832+4) (Columns14.splitInput 24832 lo hi)) =
      a.projected W (message 24832 lo) := by
  rw [First.projected_expand,First.projected_expand,hw]
theorem First.unbatch (a : First) (W : Weight) (hw : Columns14.IgnoresTail 24832 W)
    (T : Tup E2 4) (r t : FE2) (tail : Array FE2) (terms : Array Term)
    (ss rows : Array Packed674.Sample)
    (safe : (fun _ => r.toE2) ∉ switchEvent
      (a.projected W (Columns14.full 8 (interleaved 1 T) tail) - t.toE2)
      (Columns14.full 8 (interleaved 1 T) tail) (ss++rows).toList)
    (eq : a.send W r (ss++rows).toList T =
      (Columns14.mix 8 r tail t terms (ss++rows).toList).1.toE2) :
    a.projected W (Columns14.full 8 (interleaved 1 T) tail) = t.toE2 ∧
    passes ss.toList (m := 0) (fun _ => Columns14.full 8 (interleaved 1 T) tail) ∧
    ∀ u ∈ rows.toList, u.target.toE2 = (Columns14.full 8 (interleaved 1 T) tail).eval u.z.toE2 := by
  rw [First.send,transfer_eval,recode_eq,show 97*2^8 = (24832:Nat) from rfl,
    ← First.truncate hw a _ (highE tail)] at eq
  exact Columns14.unbatch 8 (by decide) (by decide) r t tail terms ss rows _ _ safe eq
end
end Trial.Entry.Opening.Trace
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP Route
open _root_.Trial.Entry.Opening.Trace.Auth
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
structure Sequence where
  answers : ByteArray
  j : PartialOpening
  k : PartialOpening
  d : Handoff
  e : Handoff
  first : First
  mid : Block
  last : Block
def Sequence.beginAt (u : Sequence) (s : Initial.Data) (target : FE2) (v : Pending) :=
  start (s.cap,s.samples) target u.answers v.eq.lambda
structure Sequence.Observed (u : Sequence) (L : Log) (s : Initial.Data) (target : FE2)
    (v : Pending) (a b : Pairs) : Prop where
  first : u.first.logged L (u.beginAt s target v) a
  mid : logged u.mid L .middle u.j b
  last : logged u.last L .last u.k v.cs
  seen₀ : u.d.Seen L .first (u.beginAt s target v) u.j a
  seen₁ : u.e.Seen L .middle u.j u.k b
  seed₁ : Opening76Domain.SeedPlace L .middle u.j.next.1 u.mid.seed.query
  seed₂ : Opening76Domain.SeedPlace L .last u.k.next.1 u.last.seed.query
  out₀ : u.first.last.out = u.d.samples.toList
  out₁ : u.mid.last.out = u.e.samples.toList
  out₂ : u.last.last.out = v.samples.toList
  claim₀ : u.first.claim (u.beginAt s target v).target.toE2 = u.d.claim.toE2
  claim₁ : u.mid.claim u.j.target.toE2 = u.e.claim.toE2
  claim₂ : ∃ y : FE2, u.last.claim u.k.target.toE2 = y.toE2 ∧
    v.eq = equation u.k v.eq.lambda v.cs y (tailPoly v.high)
def Sequence.Chain (u : Sequence) (L : Log) (o : Transport.Opening) (s : Initial.Data)
    (target : FE2) (v : Pending) (a b : Pairs) (st : Digest) : Prop :=
  ∃ g w x y, Success L (takeBytes 48) (initialCursor o st) u.answers g ∧
    Success L (group 4) g v.eq.lambda w ∧
    u.d.Played L .first (u.beginAt s target v) u.j a w x ∧
    u.e.Played L .middle u.j u.k b x y ∧
    u.first.placed L s.cap w.st ∧ laterPlaced u.mid L .middle u.j.next.1 x.st ∧
    laterPlaced u.last L .last u.k.next.1 y.st ∧
    ∃ b lastClaim, Four L .last y b u.k.next.2 u.k.target v.cs v.samples lastClaim
theorem Run.sequence {L : Log} {target : FE2} {o : Transport.Opening} {f : ByteArray} {z : Lvm6.V.NS}
    {v : Pending} {c : Cursor} {a b : Pairs} {tag : Digest} {check : Equation → Bool}
    {p : PrefixData} {s : Initial.Data} {stmt : Digest} {pi : Proof}
    (hp : Initial.recover stmt pi L = some (p,s))
    (tr : Grid.Trace L f (Transcript.start s) z (Columns14.Internal.schedule.flatMap Grid.atoms))
    (run : Run L target (s.cap,s.samples) (initialCursor o z.st) v c a b)
    (lenHigh : v.high.size = 1616) (mem : (digestBytes c.st ++ v.high,tag) ∈ L)
    (last : (Opening.rows v c tag check).runLog L = some true) :
    ∃ u : Sequence, ∃ g w result stop t,
      Success L (takeBytes 48) (initialCursor o z.st) u.answers g ∧ Success L (group 4) g v.eq.lambda w ∧
      u.Observed L s target v a b ∧ highBlock u.d.high 0 = true ∧ highBlock u.e.high 0 = true ∧
      u.first.seed.query = Initial.question (pi.extract 0 (pi.size-59)) p.state ∧
      Auth.Openings L .last u.k.next.1 v.cs (tailPoly v.high) {c with st := tag,pending := .empty}
        result stop ∧ DrawAt L .last u.k.next.1 v.cs {c with st := tag,pending := .empty} t ∧
      Route.terminalAt t = tailPoly v.high ∧
      u.Chain L o s target v a b z.st := by
  obtain ⟨answers,g,w,j,x,k,y,result,stop,ha,hg,hf,hm,hr,_,_,auth,_⟩ := run.authenticated last
  obtain ⟨⟨d,seen₀,gd,p₀,_,ff⟩,r⟩ := hf.observe (by decide) ⟨lambda_track hp tr ha hg⟩
  obtain ⟨⟨e,seen₁,ge,p₁,_,fm⟩,r'⟩ := hm.observe (by decide) r
  obtain ⟨t,draw,poly⟩ := final_stage hr r' lenHigh mem
  obtain ⟨sm,om,place₁,rm⟩ := next_place (by decide) hf ⟨lambda_track hp tr ha hg⟩
  obtain ⟨sr,ort,place₂,rr⟩ := next_place (by decide) hm r
  obtain ⟨sf,q,ofst,_,_,rf⟩ := recovered_seed hp
  obtain ⟨lastClaim,lb,_,_,fr,_,_,_,_,_,_,eq⟩ := hr
  obtain ⟨first,ef,ifst,af,outf,cf,f₀,f₁,f₂,f₃,firstLoc⟩ := ff.placeFirst (root := s.cap) (lambda_track hp tr ha hg) sf rf
  obtain ⟨m,em,im,am,outm,cm,m₀,m₁,m₂,m₃,midLoc⟩ := fm.placeLater (root := j.next.1) (by decide) r.tracked sm rm
  obtain ⟨l,er,ir,ar,out,cl,r₀,r₁,r₂,r₃,lastLoc⟩ := fr.placeLater (root := k.next.1) (by decide) r'.tracked sr rr
  subst sf sm sr
  exact ⟨⟨answers,j,k,d,e,first,m,l⟩,g,w,result,stop,t,ha,hg,
    ⟨⟨ofst,ifst,af,f₀,f₁,f₂,f₃,by rw [ifst]; exact rf⟩,
      ⟨om,im,am,m₀,m₁,m₂,m₃,by rw [im]; exact rm⟩,
      ⟨ort,ir,ar,r₀,r₁,r₂,r₃,by rw [ir]; exact rr⟩,
      seen₀,seen₁,place₁,place₂,outf,outm,out,cf,cm,_,cl,eq⟩,gd,ge,q,auth,draw,poly,⟨g,w,x,y,ha,hg,p₀,p₁,firstLoc,midLoc,lastLoc,lb,lastClaim,fr⟩⟩
end
end Trial.Entry.Opening.Trace
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset Polynomial
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open Domain Trial.Entry.Opening.Trace.Auth Trial.Entry.Opening.Trace.Route
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def ChartsLive (L : Log) (X : Coordinates) (l : Layer)
    (test : Plan → Finset (Fin (sites l)) → Prop) : Prop :=
  ∃ p : Finset (Fin (sites l)) → Plan,
    (∀ R ∈ Charts.choices (X l), (book (p R) L).failed = false) ∧
    ∀ R ∈ Charts.choices (X l), test (p R) R
def Returned (L : Log) (X : Coordinates) (l : Layer) (cut : Nat)
    (st : PartialOpening) (W : Weight) (a : Pairs) (P : E2[X]) :=
  let raw := Auth.data l (L.take cut) st.next.1
  let T := Route.message X l (L.take cut) st.next.1 st.next.2
  DegLE (Route.degree l) T ∧ Candidate (X l) raw (Draw.agreement l) W st.target.toE2
    st.next.2.toList T ∧ Matches (X l) raw (matchedSites l (L.take cut) st.next.1 (X l) a P) T ∧
    Draw.agreement l + 21 ≤ (matchedSites l (L.take cut) st.next.1 (X l) a P).card
variable {L : Log} {X : Coordinates} {s : Initial.Data} {target : FE2} {v : Pending}
  {a b : Pairs} {u : Sequence} {baseDispatch : Dispatch} {c : Cursor} {cut : Nat}
theorem Sequence.Observed.endpoint (h : u.Observed L s target v a b)
    {W : Weight} (eq : W (view a b v) = v.eq.required.toE2) :
    BEEP.projected u.last (lastWeight W u.first u.mid u.d u.e)
      (terminalPoly (tailPoly v.high)) = u.last.claim u.k.target.toE2 := by
  obtain ⟨y,hy,he⟩ := h.claim₂
  rw [hy]
  refine endpoint76 W u.first u.mid u.last u.d u.e (v := v) (j := u.j) (k := u.k)
    (initial := (s.cap,s.samples)) (answers := u.answers) (target := target) ?_ ?_ ?_ h.last.2.2.1 ?_
  · rw [h.first.2.2.1]; exact h.seen₀.1
  · rw [h.mid.2.2.1]; exact h.seen₁.1
  · rw [h.last.2.2.1]; exact he
  · rw [h.first.2.2.1,h.mid.2.2.1]; exact eq
theorem Sequence.Observed.terminal (h : u.Observed L s target v a b)
    {W : Weight} (eq : W (view a b v) = v.eq.required.toE2)
    (checks : ∀ x ∈ v.samples, terminalCheck x (tailPoly v.high) = true)
    {out : Nat × Array Packed674.Sample} {stop : Cursor}
    (auth : Openings L .last u.k.next.1 v.cs (tailPoly v.high) c out stop)
    (binding : Bound .last L u.k.next.1 v.cs (X .last) (terminalPoly (tailPoly v.high)) cut c)
    (hr : ¬ Repeats 16 (X .last))
    (events : ChartsLive L X .last (fun p R => Later.issued (X .last)
      (Auth.data .last (L.take cut) u.k.next.1)
      (lastWeight W u.first u.mid u.d u.e) u.k.target.toE2 .last L p u.last R)) :
    Returned L X .last cut u.k (lastWeight W u.first u.mid u.d u.e) v.cs
      (terminalPoly (tailPoly v.high)) := by
  obtain ⟨p,live,run⟩ := events
  have hd : (terminalPoly (tailPoly v.high)).natDegree ≤ Later.degree .last := by
    rw [tailPoly,Columns14.terminal_eq]
    exact Nat.le_sub_one_of_lt (Basis.message_lt (by decide) (by decide) _)
  have holds : passes u.last.last.out (m := 0) (fun _ => terminalPoly (tailPoly v.high)) := by
    rw [h.out₂]
    exact terminal_passes (by simp [tailPoly,Columns14.terminalPad])
      (Array.all_eq_true.mpr (fun _ hi => checks _ (Array.getElem_mem hi)))
  have res := Later.from_openings .last (X .last) _ _ u.last h.last auth binding
    (fun ne => (ne rfl).elim) (fun _ z => eval132_spec z _ (by simp [tailPoly,Columns14.terminalPad]))
    hr hd holds (h.endpoint eq) p live run
  rw [h.last.2.1] at res
  exact res
end
end Trial.Entry.Opening.Trace
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset Polynomial
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open Domain Trial.Entry.Opening.Trace.Auth Trial.Entry.Opening.Trace.Route
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
attribute [local irreducible] BEEP.projected First.projected Domain.select Auth.data Columns14.full Columns14.mix Route.message
def Handoff.clear (d : Handoff) (W : PolyWeight) (P : E2[X]) :=
  (fun _ => d.scalar.toE2) ∉ switchEvent (W P - d.claim.toE2) P d.all
variable {L : Log} {X : Coordinates} {s : Initial.Data} {target : FE2} {v : Pending}
  {a b : Pairs} {u : Sequence} {baseDispatch : Dispatch} {i j k : Fin L.length}
theorem Sequence.Observed.middle (h : u.Observed L s target v a b)
    (ok : Safe X (polynomials X) baseDispatch L)
    (r₁ : RootEntry .middle L u.j.next.1 j) (r₂ : RootEntry .last L u.k.next.1 k)
    {W : Weight}
    (prev : Returned L X .last (k.val+1) u.k (lastWeight W u.first u.mid u.d u.e) v.cs
      (terminalPoly (tailPoly v.high)))
    (safe : u.e.clear (BEEP.projected u.mid (midWeight W u.first u.d))
      (earlyPoly X .middle (L.take (k.val+1)) u.k.next u.e.high))
    (hr : ¬ Repeats 16 (X .middle))
    (events : ChartsLive L X .middle (fun p R => Later.issued (X .middle)
      (Auth.data .middle (L.take (j.val+1)) u.j.next.1)
      (midWeight W u.first u.d) u.j.target.toE2 .middle L p u.mid R)) :
    Returned L X .middle (j.val+1) u.j (midWeight W u.first u.d) b
      (earlyPoly X .middle (L.take (k.val+1)) u.k.next u.e.high) := by
  obtain ⟨step,_,_,_,_,_,auth,draw,seed,_⟩ := h.seen₁
  have bound := draw.early ok (by decide) r₁.atRoot seed r₂.atRoot
  have ht := congrArg PartialOpening.target step
  simp only [advanceClaim,ite_eq_right (by decide : ¬ (Layer.middle == Layer.first) = true)] at ht
  have eq := prev.2.1.1
  rw [ht] at eq
  have ignore : Columns14.IgnoresTail (97*2^4) (midWeight W u.first u.d) :=
    Columns14.switch_ignores (b := 11) (n := 1552) (by decide) (by decide) (u.first.projected W) u.d.scalar.toE2 u.d.all
  let T := Route.message X .last (L.take (k.val+1)) u.k.next.1 u.k.next.2
  obtain ⟨value,passes',rows⟩ := Columns14.lower_unbatch 4 (by decide) (by decide) 2
    u.mid (midWeight W u.first u.d) ignore T u.e.scalar u.e.claim (highFour u.e.high) u.j.terms u.e.samples u.e.rows safe eq
  obtain ⟨p,live,run⟩ := events
  have hd : (Columns14.full 4 (interleaved 2 T) (highFour u.e.high)).natDegree ≤ 1555 :=
    by unfold Columns14.full; exact Nat.le_sub_one_of_lt (Basis.message_lt (n := 1556) (by decide) (by decide) _)
  rw [← h.out₁] at passes'
  have res := Later.from_openings .middle (X .middle) _ _ u.mid h.mid auth bound
    (fun _ => rows) (by intro bad; cases bad) hr hd passes' (value.trans h.claim₁.symm) p live run
  rw [h.mid.2.1] at res
  unfold Returned Route.message
  exact res
theorem Sequence.Observed.initial (h : u.Observed L s target v a b)
    (ok : Safe X (polynomials X) baseDispatch L)
    (r₀ : RootEntry .first L s.cap i) (r₁ : RootEntry .middle L u.j.next.1 j)
    {W : Weight} (ignore : Columns14.IgnoresTail 24832 W)
    (prev : Returned L X .middle (j.val+1) u.j (midWeight W u.first u.d) b
      (earlyPoly X .middle (L.take (k.val+1)) u.k.next u.e.high))
    (safe : u.d.clear (u.first.projected W)
      (earlyPoly X .first (L.take (j.val+1)) u.j.next u.d.high))
    (hr : ¬ Repeats 16 (X .first))
    (events : ChartsLive L X .first (fun p R => First.issued (X .first)
      (Auth.data .first (L.take (i.val+1)) s.cap)
      W (u.beginAt s target v).target.toE2 L p u.first R)) :
    Returned L X .first (i.val+1) (u.beginAt s target v) W a
      (earlyPoly X .first (L.take (j.val+1)) u.j.next u.d.high) := by
  obtain ⟨step,_,_,_,_,_,auth,draw,seed,_⟩ := h.seen₀
  have bound := draw.early ok (by decide) (j := i) r₀.atRoot seed r₁.atRoot
  have ht := congrArg PartialOpening.target step
  simp only [advanceClaim,beq_self_eq_true,ite_true] at ht
  have eq := prev.2.1.1
  rw [ht] at eq
  let T := Route.message X .middle (L.take (j.val+1)) u.j.next.1 u.j.next.2
  obtain ⟨value,passes',rows⟩ := First.unbatch u.first W ignore T
    u.d.scalar u.d.claim (highFour u.d.high) (u.beginAt s target v).terms
    u.d.samples u.d.rows safe eq
  obtain ⟨p,live,run⟩ := events
  have hd : (Columns14.full 8 (interleaved 1 T) (highFour u.d.high)).natDegree ≤ 24837 :=
    by unfold Columns14.full; exact (Nat.le_sub_one_of_lt (Basis.message_lt (n := 24836) (by decide) (by decide) _)).trans (by decide)
  rw [← h.out₀] at passes'
  have res := First.from_openings (X .first) W _ u.first h.first auth bound
    rows hr hd passes' (value.trans h.claim₀.symm) p live run
  rw [h.first.2.1] at res
  unfold Returned Route.message
  exact res
end
end Trial.Entry.Opening.Trace
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset Polynomial
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open Domain Trial.Entry.Opening.Trace.Auth Trial.Entry.Opening.Trace.Route
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
structure Sequence.Issued (u : Sequence) (L : Log) (X : Coordinates)
    (s : Initial.Data) (target : FE2) (v : Pending) (i j k : Fin L.length) (W : Weight) : Prop where
  first : ChartsLive L X .first (fun p R => First.issued (X .first)
    (Auth.data .first (L.take (i.val+1)) s.cap) W (u.beginAt s target v).target.toE2 L p u.first R)
  mid : ChartsLive L X .middle (fun p R => Later.issued (X .middle)
    (Auth.data .middle (L.take (j.val+1)) u.j.next.1)
    (midWeight W u.first u.d) u.j.target.toE2 .middle L p u.mid R)
  last : ChartsLive L X .last (fun p R => Later.issued (X .last)
    (Auth.data .last (L.take (k.val+1)) u.k.next.1)
    (lastWeight W u.first u.mid u.d u.e) u.k.target.toE2 .last L p u.last R)
  firstMix : u.d.clear (u.first.projected W)
    (earlyPoly X .first (L.take (j.val+1)) u.j.next u.d.high)
  midMix : u.e.clear (BEEP.projected u.mid (midWeight W u.first u.d))
    (earlyPoly X .middle (L.take (k.val+1)) u.k.next u.e.high)
variable {L : Log} {s : Initial.Data} {target : FE2} {v : Pending}
  {a b : Pairs} {u : Sequence} {i j k : Fin L.length} {c : Cursor}
  {e : Opening76Domain.Events} {z : Table.Assignment Opening76Domain.keys}
open Opening76Domain (points Live)
theorem Sequence.Observed.recover (h : u.Observed L s target v a b)
    (live : Live e L z)
    (r₀ : RootEntry .first L s.cap i) (r₁ : RootEntry .middle L u.j.next.1 j)
    (r₂ : RootEntry .last L u.k.next.1 k)
    {out : Nat × Array Packed674.Sample} {stop : Cursor} {t : Log}
    (auth : Openings L .last u.k.next.1 v.cs (tailPoly v.high) c out stop)
    (draw : DrawAt L .last u.k.next.1 v.cs c t) (poly : terminalAt t = tailPoly v.high)
    (checks : ∀ x ∈ v.samples, terminalCheck x (tailPoly v.high) = true)
    (r : Capture.Result)
    (eq : frontWeight (Bridge.placed (Public.allTerms r)) v.eq.lambda.toE2
      (view a b v) = v.eq.required.toE2)
    (events : u.Issued L (points z) s target v i j k
      (frontWeight (Bridge.placed (Public.allTerms r)) v.eq.lambda.toE2)) :
    let T := Route.message (points z) .first (L.take (i.val+1)) s.cap s.samples
    firstBatch target.toE2 u.answers v.eq.lambda.toE2 =
      frontWeight (Bridge.placed (Public.allTerms r)) v.eq.lambda.toE2 T ∧
    Returned L (points z) .first (i.val+1) (u.beginAt s target v)
      (frontWeight (Bridge.placed (Public.allTerms r)) v.eq.lambda.toE2) a
      (earlyPoly (points z) .first (L.take (j.val+1)) u.j.next u.d.high) := by
  have few := (Opening76Domain.clean_points live.good).2.2.2
  have bound := draw.terminal live.safe r₂.atRoot poly
  have tail := h.terminal eq checks auth bound (few .last) events.last
  have mid := h.middle live.safe r₁ r₂ tail events.midMix (few .middle) events.mid
  have fst := h.initial live.safe r₀ r₁ (front_tail _ _) mid events.firstMix (few .first) events.first
  exact ⟨FirstBatch.batch_eq (initial := (s.cap,s.samples)) (v := u.answers)
    (target := target) (lambda := v.eq.lambda) (r := r) fst.2.1,fst⟩
end
end Trial.Entry.Opening.Trace
end
end
