import OpeningTrace76Chain
import EndpointBatch
import ExtractOpening76Layout
import DynamicMatrix76Symbolic
import DynamicMatrix76Rows
import Sponge76Route
import LinkOpen76
import Product76
import DynamicMatrix76Specialize
section
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.V Lvm6.UnifiedPot
open Packed674.Machine (prior_index parent_unique schedule Demand Dispatch Test selectTest chooseTest)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 650000
inductive History (R : Log) : ByteArray → Log → Prop
  | start {d : Digest} {hdr : ByteArray} (mem : (q0Q,d) ∈ R)
      (ver : hdr.data.getD 7 0 = 54) (cap : (digestBytes d ++ hdr).size ≤ queryCap) :
      History R (digestBytes d ++ hdr) [(q0Q,d)]
  | next {q : ByteArray} {d : Digest} {t : Log} {buf : ByteArray}
      (past : History R q t) (mem : (q,d) ∈ R) (cap : (digestBytes d ++ buf).size ≤ queryCap) :
      History R (digestBytes d ++ buf) ((q,d)::t)
variable {L R : Log} {q : ByteArray} {t : Log}
theorem History.chain (h : History R q t) : Chain R q := by
  induction h with
  | start mem ver =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact .start hi ver
  | next _ mem _ ih =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact .next ih hi _
theorem History.ne (h : History R q t) : R ≠ [] := by
  rintro rfl
  cases h <;> simp_all
theorem History.unique (clean : ¬FullBad R) {p : ByteArray} {u : Log}
    (h : History R q t) (g : History R p u) (e : q = p) : t = u := by
  induction h generalizing p u with
  | start mem ver =>
    cases g with
    | start hm => rw [parent_unique clean mem hm e]
    | next prev hm =>
      have bad := congrArg (fun x : ByteArray × Digest => x.1.size) (parent_unique clean mem hm e)
      exact False.elim ((by decide : ¬32 ≤ q0Q.size) (bad.symm ▸ prev.chain.size))
  | next past mem _ ih =>
    cases g with
    | start hm =>
      have bad := congrArg (fun x : ByteArray × Digest => x.1.size) (parent_unique clean mem hm e)
      exact False.elim ((by decide : ¬32 ≤ q0Q.size) (bad ▸ past.chain.size))
    | next prev hm =>
      have same := parent_unique clean mem hm e
      exact congrArg₂ List.cons same (ih prev (congrArg Prod.fst same))
def history (R : Log) (q : ByteArray) : Log :=
  if h : ∃ t, History R q t then h.choose else []
theorem History.canonical (clean : ¬FullBad R) (h : History R q t) : history R q = t := by
  have ex : ∃ t, History R q t := ⟨t,h⟩
  rw [history,dite_eq_left ex]
  exact History.unique clean ex.choose_spec h rfl
theorem History.earlier (clean : ¬FullBad L) (h : History L q t)
    (i : Nat) (hi : i < L.length) (eq : L[i].1 = q) (m : Nat) (hm : i ≤ m) :
    History (L.take m) q t := by
  induction h generalizing i with
  | start mem ver cap =>
    obtain ⟨j,hj,e⟩ := prior_index clean i hi cap eq mem
    exact .start (List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take]; omega,
      by rw [List.getElem_take,e]⟩) ver cap
  | next past mem cap ih =>
    obtain ⟨j,hj,e⟩ := prior_index clean i hi cap eq mem
    exact .next (ih j (by omega) (congrArg Prod.fst e) (by omega))
      (List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take]; omega,
        by rw [List.getElem_take,e]⟩) cap
variable {L t : Log} {q : ByteArray} {a : Digest}
theorem History.prefix (h : History L q t) (clean : ¬FullBad L)
    {pre tail : Log} (eq : L = (pre ++ [(q,a)]) ++ tail) : History pre q t := by
  subst L
  have hp := h.earlier clean pre.length (by simp)
    (by simp) pre.length le_rfl
  simpa only [List.append_assoc,List.take_left] using hp
def dispatch (f : Dispatch) : Demand := fun pre q test =>
  test = if Chain pre q then f pre q (history pre q) else Test.skip
theorem History.issued (h : History L q t) (clean : ¬FullBad L) (f : Dispatch)
    {pre tail : Log} (eq : L = (pre ++ [(q,a)]) ++ tail) :
    pre ≠ [] ∧ selectTest (dispatch f) pre q = f pre q t := by
  have hp := h.prefix clean eq
  subst L
  have ok := not_fullBad_of_append (not_fullBad_of_append clean)
  have ex : ∃ test, dispatch f pre q test := ⟨_,rfl⟩
  refine ⟨hp.ne,?_⟩
  rw [selectTest,ite_eq_left (And.intro (quiet_chain ok hp.chain) hp.chain.size),
    chooseTest,dite_eq_left ex]
  have e := ex.choose_spec
  rwa [dispatch,ite_eq_left hp.chain,hp.canonical ok] at e
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Packed674 Packed674.BEEP
open Packed674.Machine (Test Dispatch schedule)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
structure Track (L t : Log) (s : Digest) : Prop where
  atQuery : ∀ {buf : ByteArray}, (digestBytes s ++ buf).size ≤ queryCap →
    History L (digestBytes s ++ buf) t
structure Adds (t u : Log) (n : Nat) : Prop where
  len : u.length = t.length + n
  sub : t.reverse <+: u.reverse
def Slot (t : Log) (i : Nat) (q : ByteArray) (d : Digest) := t.reverse[i]? = some (q,d)
variable {L t u v : Log} {n m i : Nat} {s d : Digest} {q : ByteArray}
theorem Adds.refl (t : Log) : Adds t t 0 := ⟨rfl,List.prefix_refl _⟩
theorem Adds.step (t : Log) (e : ByteArray × Digest) : Adds t (e::t) 1 :=
  ⟨rfl,by rw [List.reverse_cons]; exact List.prefix_append _ _⟩
theorem Adds.trans (h : Adds t u n) (k : Adds u v m) : Adds t v (n+m) :=
  ⟨by rw [k.len,h.len,Nat.add_assoc],h.sub.trans k.sub⟩
theorem Slot.next (a : Slot t i q d) (h : Adds t u n) : Slot u i q d := by
  obtain ⟨r,eq⟩ := h.sub
  have lt := (List.getElem?_eq_some_iff.mp a).choose
  rwa [Slot,← eq,List.getElem?_append_left lt]
theorem Slot.head (q : ByteArray) (d : Digest) (t : Log) : Slot ((q,d)::t) t.length q d := by
  rw [Slot,List.reverse_cons,List.getElem?_append_right (by simp)]
  simp
theorem Slot.mem (a : Slot t i q d) : (q,d) ∈ t :=
  List.mem_reverse.mp (List.mem_of_getElem? a)
theorem History.sub (h : History L q t) : ∀ e ∈ t, e ∈ L := by
  induction h with
  | start mem _ _ => simpa only [List.mem_singleton,forall_eq] using mem
  | next past mem _ ih => simpa only [List.forall_mem_cons] using And.intro mem ih
theorem History.step (h : History L q t) (mem : (q,d) ∈ L) :
    Track L ((q,d)::t) d := ⟨fun cap => .next h mem cap⟩
theorem Track.step {buf : ByteArray} (h : Track L t s)
    (cap : (digestBytes s ++ buf).size ≤ queryCap)
    (mem : (digestBytes s ++ buf,d) ∈ L) : Track L ((digestBytes s ++ buf,d)::t) d :=
  (h.atQuery cap).step mem
theorem trail_adds {x : Machine.Future.Draw n} : Adds t (trail q t x) n := by
  induction n generalizing q t with
  | zero => exact Adds.refl _
  | succ n ih =>
    rw [trail]
    conv => rhs; rw [Nat.add_comm]
    exact (Adds.step _ _).trans ih
theorem trail_slot {x : Machine.Future.Draw (n+1)} : Slot (trail q t x) t.length q (x 0) := by
  rw [trail]
  exact (Slot.head _ _ _).next trail_adds
theorem History.finish {x : Machine.Future.Draw (n+1)} (h : History L q t)
    (run : Finish L q d x) : Track L (trail q t x) d := by
  induction n generalizing q t with
  | zero =>
    rw [Finish,Finish] at run
    have eq := run.2
    have same := (Packed674.Machine.previous_eq (x := ByteArray.empty) (y := ByteArray.empty)
      (by rw [ByteArray.append_empty,ByteArray.append_empty]; exact eq :
        digestBytes (x 0) ++ ByteArray.empty = digestBytes d ++ ByteArray.empty)).1
    rw [trail,trail,← same]
    exact h.step run.1
  | succ n ih =>
    rw [Finish] at run
    rw [trail]
    refine ih ?_ run.2
    have cap : (digestBytes (x 0) ++ ByteArray.empty).size ≤ queryCap := by
      rw [ByteArray.append_empty,show (digestBytes (x 0)).size = 32 from (x 0).size_toArray]
      decide
    simpa only [ByteArray.append_empty] using ((h.step run.1).atQuery cap)
theorem History.fields {s : BEEP.Segment (n+1)} (h : History L s.query t)
    (clean : ¬FullBad L) (f : Dispatch) (price : Nat) (bad : Finset (Fin (n+1) → LeanVM.Parameters.E2))
    (bound : bad.card * 2^128 ≤ price * (2^128)^(n+1))
    (fixed : ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
      (f pre s.query t).run = (Test.fields price bad bound).run) :
    s.Assigned L (schedule (dispatch f)) price bad := by
  intro pre tail eq
  obtain ⟨ne,issue⟩ := h.issued clean f eq
  exact ⟨ne,(congrArg Test.run issue).trans (fixed pre tail eq)⟩
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {L t : Log} {stmt : Digest} {pi : Proof} {p : PrefixData}
theorem first_mem {q : ByteArray} {d : Digest} (h : firstAnswer L q = some d) : (q,d) ∈ L := by
  unfold firstAnswer at h
  cases eq : L.find? (fun e => decide (e.1 = q)) with
  | none => simp [eq] at h
  | some e =>
    obtain ⟨r,a⟩ := e
    have mem := List.mem_of_find?_eq_some eq
    have key := List.find?_some eq
    simp [eq] at h
    simp at key
    rwa [← key,← h]
theorem version (wire : ByteArray) : (Entry.seed true stmt wire).data.getD 7 0 = 54 := by
  let h := "WHIR-P76-R14".toUTF8
  have eq (b : ByteArray) : (h ++ b).data.getD 7 0 = 54 := by
    rw [Array.getD_eq_getD_getElem?,ByteArray.data_append,
      Array.getElem?_append_left (show 7 < h.data.size by decide)]
    decide
  simp only [Entry.seed,ite_true,ByteArray.append_assoc]
  exact eq _
theorem boundVersion (wire : ByteArray) (a b : Array Nat) :
    (Entry.boundSeed true stmt wire a b).data.getD 7 0 = 54 := by
  let h := "WHIR-P76-R14".toUTF8
  have eq (b : ByteArray) : (h ++ b).data.getD 7 0 = 54 := by
    rw [Array.getD_eq_getD_getElem?,ByteArray.data_append,
      Array.getElem?_append_left (show 7 < h.data.size by decide)]
    decide
  simp only [Entry.boundSeed,bindEnds,Entry.seed,ite_true,ByteArray.append_assoc]
  exact eq _
theorem anchor_slot (hp : recoverPrefix true stmt pi L = some p) :
    ∃ (t : Log) (d : Digest), t.length = 2 ∧ Track L t p.state ∧
      Slot t 1 (digestBytes d ++ Entry.boundSeed true stmt (pi.extract (pi.size-59) pi.size)
        p.left p.right) p.state := by
  unfold recoverPrefix at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨_,guarded,x,_,y,_,d,hd,s,hs,eq⟩ := hp
  cases eq
  let wire := pi.extract (pi.size-59) pi.size
  have len : wire.size = 59 := by
    unfold guard at guarded
    split at guarded
    next valid => exact valid.1
    next => cases guarded
  let hdr := Entry.boundSeed true stmt wire x.toArray y.toArray
  have size : (digestBytes d ++ hdr).size ≤ queryCap := by
    unfold hdr
    rw [boundSeed_size _ _ _ _ len]
    decide
  have h : History L (digestBytes d ++ hdr) [(q0Q,d)] :=
    .start (first_mem hd) (boundVersion wire _ _) size
  exact ⟨_,d,rfl,h.step (first_mem hs),Slot.head _ _ [(q0Q,d)]⟩
theorem anchor (hp : recoverPrefix true stmt pi L = some p) :
    ∃ t, t.length = 2 ∧ Track L t p.state := by
  obtain ⟨t,_,len,tr,_⟩ := anchor_slot hp
  exact ⟨t,len,tr⟩
theorem recovered_anchor {s : Initial.Data}
    (hp : Initial.recover stmt pi L = some (p,s)) :
    ∃ t, t.length = 2 ∧ Track L t p.state ∧ ¬(pi.extract 0 (pi.size-59)).size < Initial.table+3 := by
  unfold Initial.recover at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨p',hr,s',hb,rest⟩ := hp
  cases s' with
  | none => cases rest
  | some s' =>
    change some (p',s') = some (p,s) at rest
    cases rest
    obtain ⟨t,len,h⟩ := anchor hr
    refine ⟨t,len,h,?_⟩
    unfold Initial.block at hb
    split at hb
    · cases hb
    · assumption
end Trial.Entry.Opening.Trace.Route
end
end
section
section ScopePackedBEEPGridFixed
namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section
def Fixed76 (f : Dispatch) (test : List Ev → Nat → Test) (L t : Log)
    (gs : List Group) (h : List Ev) (s : NS) :=
  ∀ (more : Log) (q : ByteArray) (pre tail : Log),
    L = pre ++ tail → Trial.Entry.Opening.Trace.Route.History pre q (more.reverse ++ t) →
    (∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes s.st ++ (s.buf ++ b)) →
    more.length < (gs.map width).sum → q.size % 8 = 0 →
    f pre q (more.reverse ++ t) = parse test gs h (32+s.buf.size) more q
variable {f : Dispatch} {test : List Ev → Nat → Test} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs : List Nat} {n : Nat} {q bs : ByteArray}
theorem Fixed76.now (fixed : Fixed76 f test L t ((rs,n)::gs) h s)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs))
    {pre tail : Log} (split : L = pre ++ tail) (hist : Trial.Entry.Opening.Trace.Route.History pre q t)
    (aligned : q.size % 8 = 0) :
    f pre q t = test (h ++ reads rs (bl bs)) n := by
  have get := fixed [] q pre tail split hist ⟨bs,eq⟩ (by simp [width]) aligned
  simpa only [List.reverse_nil,List.nil_append,parse,List.headD_nil,List.isEmpty_nil,
    ite_true,drop_prefix eq] using get
theorem Fixed76.later (fixed : Fixed76 f test L t ((rs,n)::gs) h s)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs)) {x : Draw (n+1)} {xs : Log}
    (len : ((q,x 0)::xs).length = n+1)
    (val : ((q,x 0)::xs).map Prod.snd = List.ofFn x)
    (empty : z.buf = .empty) :
    Fixed76 f test L (((q,x 0)::xs).reverse ++ t) gs
      ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) z := by
  intro more y pre tail split hist _ lt aligned
  let ys := (q,x 0)::xs
  have rev : (ys ++ more).reverse ++ t = more.reverse ++ (ys.reverse ++ t) := by
    rw [List.reverse_append,List.append_assoc]
  have bd : (ys ++ more).length < (List.map width ((rs,n)::gs)).sum := by
    rw [List.length_append,show ys.length = _ from len,List.map_cons,List.sum_cons,width]
    exact Nat.add_lt_add_left lt _
  have get := fixed (ys ++ more) y pre tail split (by rwa [rev]) ⟨bs,eq⟩ bd aligned
  rw [rev,parse,ite_eq_right (by simp [ys])] at get
  have take : (ys ++ more).take (n+1) = ys := by rw [← len]; exact List.take_left
  have drop : (ys ++ more).drop (n+1) = more := by rw [← len]; exact List.drop_left
  have ev : ys.map (fun p => Ev.sample (chalOf p.2)) = phaseSamples (chalOf ∘ x) := by
    rw [phaseSamples,Function.comp_def,List.ofFn_comp' x chalOf,← val,List.map_map,List.map_map]; rfl
  rw [take,drop,ev,show ((ys ++ more).headD (y,default)).1 = q from rfl,drop_prefix eq] at get
  rw [empty]; exact get
end
end Packed674.BEEP.Grid
end ScopePackedBEEPGridFixed
section ScopePackedBEEPGridSpell
namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
variable {L t : Log} {raw : ByteArray} {s z : NS} {n : Nat}
def Prior76 (L : Log) (d : Digest) (t : Log) :=
  ∀ buf : ByteArray, (digestBytes d ++ buf).size ≤ queryCap → Trial.Entry.Opening.Trace.Route.History L (digestBytes d ++ buf) t
theorem Trace.spell76 (h : Trace L raw s z (List.replicate (n+1) 0)) (pre : Prior76 L s.st t) :
    ∃ (x : Draw (n+1)) (tail : Log),
      let xs := (query s,x 0)::tail
      Trial.Entry.Opening.Trace.Route.History L (query s) t ∧ Recorded L (query s) x ∧ xs.length = n+1 ∧
      xs.map Prod.snd = List.ofFn x ∧
      evs raw z = evs raw s ++ phaseSamples (chalOf ∘ x) ∧
      z.buf = .empty ∧ Prior76 L z.st (xs.reverse ++ t) := by
  induction n generalizing s t with
  | zero =>
    rw [List.replicate_succ] at h
    cases h with
    | rd nz => exact (nz rfl).elim
    | @draw a b d ws cap mem next =>
      cases next
      have hist := pre _ cap
      refine ⟨fun _ => d,[],hist,⟨mem,trivial⟩,rfl,?_,?_,rfl,fun _ e => .next hist mem e⟩
      · simp [List.ofFn_succ]
      · simp [evs,pushDraw,phaseEvent,phaseSamples,List.ofFn_succ]
  | succ n ih =>
    rw [List.replicate_succ] at h
    cases h with
    | rd nz => exact (nz rfl).elim
    | @draw a b d ws cap mem next =>
      have hist := pre _ cap
      have before : Prior76 L d ((query s,d)::t) := fun _ e => .next hist mem e
      obtain ⟨y,tail,_,seen,len,vals,eq,empty,prior⟩ := ih next before
      let x : Draw (n+2) := Fin.cons d y
      let ys : Log := (query (pushDraw s d),y 0)::tail
      have h0 : x 0 = d := rfl
      have hy : Fin.tail x = y := by funext i; simp [x,Fin.tail]
      have hq : query (pushDraw s d) = digestBytes d := ByteArray.append_empty
      refine ⟨x,ys,hist,?_,?_,?_,?_,empty,?_⟩
      · rw [Recorded,h0,hy,← hq]; exact ⟨mem,seen⟩
      · exact congrArg Nat.succ len
      · rw [List.map_cons,show ys.map Prod.snd = _ from vals,List.ofFn_succ]
        simp [x]
      · rw [eq]
        simp [evs,pushDraw,phaseEvent,phaseSamples,List.ofFn_succ,x,List.append_assoc]
      · rw [List.reverse_cons,List.append_assoc,h0]
        exact prior
end Packed674.BEEP.Grid
end ScopePackedBEEPGridSpell
section ScopePackedBEEPGridSafe
namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V Finset
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section
variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Params17BS.εIB_enn 0 0)
    {f : Dispatch} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs ws : List Nat} {n : Nat} {q bs raw : ByteArray}
theorem protected_draw76 (clean : ¬FullBad L) (live : (book (Machine.schedule (Trial.Entry.Opening.Trace.Route.dispatch f)) L).failed = false)
    (fixed : Fixed76 f (sampleTest S) L t ((rs,n)::gs) h s)
    (aligned : q.size % 8 = 0)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs)) (hist : Trial.Entry.Opening.Trace.Route.History L q t)
    {x : Draw (n+1)} (seen : Recorded L q x)
    (hr : P.Reach initial (h ++ reads rs (bl bs)))
    (low : S.V initial (h ++ reads rs (bl bs)) ≤ Params17BS.εIB_enn)
    (valid : P.after ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) ≠ none) :
    S.V initial ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) ≠ 1 := by
  have a := seen
  rw [Recorded] at a
  obtain ⟨beg,tail,split⟩ := List.append_of_mem a.1
  rw [show (q,x 0)::tail = [(q,x 0)] ++ tail from rfl,← List.append_assoc] at split
  obtain ⟨ne,issue⟩ := hist.issued clean f split
  rw [fixed.now eq (split.trans (List.append_assoc ..)) (hist.prefix clean split) aligned] at issue
  rw [split] at live clean seen
  have miss := vector_escape (window S (h ++ reads rs (bl bs)) n) ne clean live (congrArg Test.run issue) seen
  intro one
  rw [window,ite_eq_left (And.intro hr low)] at miss
  exact miss (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,valid,one⟩⟩)
end
end Packed674.BEEP.Grid
end ScopePackedBEEPGridSafe
section ScopePackedBEEPGridFlow
namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V Finset
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section
variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Params17BS.εIB_enn 0 0)
    {f : Dispatch} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs ws : List Nat} {n : Nat} {q bs raw : ByteArray}
theorem flow76 (clean : ¬FullBad L) (live : (book (Machine.schedule (Trial.Entry.Opening.Trace.Route.dispatch f)) L).failed = false)
    (tr : Trace L raw s z (gs.flatMap code)) (well : gs.all (fun g => !g.1.isEmpty && g.1.all (· != 0)))
    (aligned : gs.all (fun g => decide (g.1.sum % 8 = 0))) (pending : s.buf.size % 8 = 0)
    (fixed : Fixed76 f (sampleTest S) L t gs (evs raw s) s)
    (prior : Prior76 L s.st t) (reach : P.Reach initial (evs raw s))
    (safe : S.V initial (evs raw s) ≠ 1) (valid : P.after (evs raw z) ≠ none) :
    S.V initial (evs raw z) ≠ 1 := by
  induction gs generalizing s t with
  | nil =>
    rw [List.flatMap_nil] at tr
    cases tr
    exact safe
  | cons g gs ih =>
    obtain ⟨rs,n⟩ := g
    simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at well
    rw [List.flatMap_cons,code,List.append_assoc] at tr
    obtain ⟨a,readsTr,cont⟩ := tr.split
    obtain ⟨b,drawsTr,rest⟩ := cont.split
    obtain ⟨bs,st,buf,eq⟩ := readsTr.chunks well.1.2
    have qa : query a = digestBytes s.st ++ (s.buf ++ bs) := by rw [query,st,buf]
    obtain ⟨x,tail,hist,seen,len,val,ev,empty,past⟩ := drawsTr.spell76 (st.symm ▸ prior)
    obtain ⟨suffix,finish⟩ := rest.evs_prefix
    rw [finish] at valid
    have defB := phase_defined valid
    rw [ev,eq] at defB
    obtain ⟨hr,small⟩ := read_bound S reach safe well.1.1 (phase_defined defB)
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at aligned
    have size : (query a).size % 8 = 0 := by
      rw [query,ByteArray.size_append,show (digestBytes a.st).size = 32 from a.st.size_toArray,
        readsTr.sum_read well.1.2]
      have ha : rs.sum % 8 = 0 := aligned.1
      have zero : (32+(s.buf.size + rs.sum)) % 8 = 0 := by
        rw [Nat.add_mod, Nat.add_mod s.buf.size, pending, ha]
      exact zero
    have safeB := protected_draw76 S clean live fixed size qa hist seen hr small defB
    refine ih rest well.2 aligned.2 (by rw [empty]; decide) ?_ past ?_ ?_
    · rw [ev,eq]
      exact fixed.later qa len val empty
    · rw [ev,eq]
      exact samples_reachable _ (List.ofFn (chalOf ∘ x)) hr defB
    · rwa [ev,eq]
end
end Packed674.BEEP.Grid
end ScopePackedBEEPGridFlow
end
section
section
namespace Trial.Entry.Public
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Packed674
open DynamicMatrix Lvm6 Lvm6.Inner4Ary Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev Checked := { t : Template // checked t = true }
def validate (data : ByteArray) : Option Checked := do
  let t ← loadTemplate data
  if h : checked t = true then some ⟨t,h⟩ else none
def select (plan : Option Checked) : Reader :=
  match plan with
  | none => fun _ _ _ _ _ _ => .ret false
  | some t => fun vk c w a b st =>
    if Columns14.PublicPrefix.layout vk c w then reader t.val vk c w a b st
    else .ret false
def program (plan : Option Checked) := dispatch true (select plan)
theorem bound (plan : Option Checked) (vk c : Digest) (pi : Proof) (H : ByteArray → Digest) :
    ((Vwith (program plan) vk c pi).queries H).length ≤ 16384 :=
  queries true (select plan) vk H c pi
theorem fallback_ok (plan : Option Checked) (S : Submission)
    (hv : S.V = Vwith (program plan)) (hq : S.qV = 16384)
    (hp : S.P = fun _ _ w => .ret (encodeF w)) (vk : Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0 :=
  fallback true (select plan) S hv hq hp vk
attribute [local irreducible] Columns14.PublicPrefix.layout reader
theorem selected_layout {plan : Option Checked} {vk c : Digest} {pi : Proof} {L : Log}
    (special : isS pi = true) (final : Cert.isB pi = true)
    (ok : (Vwith (program plan) vk c pi).runLog L = some true) :
    ∃ t : Checked, plan = some t ∧ Columns14.PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true ∧
      (verify t.val vk c pi).runLog L = some true := by
  cases plan with
  | some t =>
    rw [V_S _ _ _ _ special,program,dispatch,ite_eq_left final] at ok
    obtain ⟨p,_,_,_,reach⟩ := recoverPrefix_complete ok
    cases gate : Columns14.PublicPrefix.layout vk c (pi.extract 0 (pi.size-59))
    · simp [select,gate,OProg.runLog] at reach
    refine ⟨t,rfl,rfl,?_⟩
    rw [verify,V_S _ _ _ _ special,branches,dispatch,ite_eq_left final]
    simp only [terminal,select,gate,ite_true] at ok
    exact ok
  | none =>
    rw [V_S _ _ _ _ special,program,dispatch,ite_eq_left final] at ok
    obtain ⟨_,_,_,_,bad⟩ := recoverPrefix_complete ok
    simp [select,OProg.runLog] at bad
theorem selected {plan : Option Checked} {vk c : Digest} {pi : Proof} {L : Log}
    (special : isS pi = true) (final : Cert.isB pi = true)
    (ok : (Vwith (program plan) vk c pi).runLog L = some true) :
    ∃ t : Checked, plan = some t ∧ (verify t.val vk c pi).runLog L = some true := by
  obtain ⟨t,h,_,run⟩ := selected_layout special final ok
  exact ⟨t,h,run⟩
theorem fits (t : Checked) (a b : Array Nat) :
    Shared.Fits (entries76 t.val a b) :=
  DynamicMatrix.fits t.val (checked_ok _ t.property).1 a b
open Lvm.E2V Lvm.E2T Lvm.Loop Lvm.Typed LeanVM.Parameters Lvm6.PhB Lvm6.Ty Packed674.Columns14.Internal Packed674.Compact.Matrix in
theorem recover (t : Checked) (a b : Array Nat) (z : Sparse.Memory)
    (release first second : Sparse.Inverse) (raw : Sparse.Rows)
    (matchesPlan : Sparse.Matches (formRows (sourceRows t.val a b))
      (Sparse.pass second (Sparse.pass first (Sparse.pass release raw))))
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t.val a b) z)) [] xVars) :
    (∀ i, Sparse.row raw i
      (Sparse.lift release (Sparse.lift first (Sparse.lift second (z ∘ relocate)))) = 0) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  obtain ⟨valid,rev⟩ := checked_ok _ t.property
  exact lift_rows t.val valid rev a b z release first second raw matchesPlan sat
end Trial.Entry.Public
end
section
namespace Trial.Entry.Capture
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm.E2T Lvm6 Lvm6.V Lvm6.Tower32 Lvm.Typed
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty Lvm6.PhB Packed674 Packed674.Shared Packed674.Compact.Matrix
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
open Packed674.Unified.Terminal Lvm.KSponge
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
noncomputable section
variable (q : Idx → E2) (f : ByteArray) (c : Digest) (x : Hdr)
local notation "z" => (stack q ∘ moved76)
def solves (es : List EntT) :=
  ZeroOnF (rawDelta (table es (view q f))) [] xVars
def recovered (es : List EntT) :=
  Sponge.valid q ∧ solves q f es ∧
  PrivateGrid.phi x (PrivateGrid.acc z).1 = (PrivateGrid.acc z).2 ∧
  c = stDigest (Sponge.rowState q 2487)
def startSpec76 (flag : Lvm6.V.flagB = true)
    (es : List EntT) (fit : Fits es)
    (products : solves q f es → ∀ r ∈ physical, satisfied (view q f) (DynamicMatrix.translate r)) :
    Spec (hiddenJoined es) (fun _ => ¬ recovered q f c x es)
      (fun p _ => p.ry.length = 21 ∧ ¬ pre q f c p) Params17BS.εIB_enn 0 0 := by
  let F := PrivateGrid.phi x
  let y := (PrivateGrid.acc z).2
  have linear : Algebra.Linear F := both_linear _ _ _ _
  refine (tableSpec (C := fun _ => (Set.univ : Set Unit)) es fit (fun _ => view q f)
    (fun _ => masks z leftBlocks) (fun _ => masks z rightBlocks)
    (fun _ => F) (fun _ => y) (fun _ => linear) (fun _ _ _ => rfl) (fun _ => by simp)
    (fun _ => c = stDigest (Sponge.rowState q 2487)) (fun _ => Sponge.spongeColumn q)
    (fun _ => Sponge.outWord q)).mono ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ hd _ _ h
    have e := Product.genuine q (Product.transfer q f (products h.2.2.1)) F linear
    rw [PrivateGrid.point_eq] at e
    exact hd ⟨⟨h.1,h.2.1⟩,h.2.2.1,e.symm.trans h.2.2.2.1,h.2.2.2.2⟩
  · intro p _ h
    obtain ⟨sp,hr,hg,hp,hw,hy,hd⟩ := h
    refine ⟨hr,?_⟩
    rintro ⟨o,rfl,_,a⟩
    have hs : PrivateGrid.Shape (decodeEnd o) := ⟨sp,hr,hg,hp,hw,hy⟩
    have op := LinkFold.open_link x flag q o hs a.2.2.1 a.2.1
    refine hd () (Set.mem_univ _) ⟨a.2.2.2.2,?_,?_,a.2.2.2.1⟩
    · unfold Ty.mleYE
      rw [hr]
      exact a.1.symm
    · exact opened_end (fun _ : Unit => z) (fun _ => F) (fun _ => y) _ () hr op
def front76 (flag : Lvm6.V.flagB = true)
    (t : Public.Checked) (a b : Array Nat)
    (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
    (ly : DynamicMatrix.Child.Ready s t.val small a b) :
    let es := DynamicMatrix.entries76 t.val a b
    Spec (front es) (fun _ => ¬ recovered q f c x es) (fun e _ => ¬ post q f c e)
      Params17BS.εIB_enn 0 0 :=
  frontSpec q f c (startSpec76 q f c x flag _
    (DynamicMatrix.fits t.val (DynamicMatrix.checked_ok _ t.property).1 a b)
    (fun h => (DynamicMatrix.Child.ready_wiring s t.val small a b ly (view q f) h).2))
end
end Trial.Entry.Capture
end
section
namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open Packed674.Shared.PrivateGrid Packed674.Columns14.Internal
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
open Trial.Entry Trial.Entry.Capture LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
variable {t : Public.Checked} {a b : Array Nat} {raw : ByteArray} {c : Digest}
    {r : Capture.Result} {q : Idx → E2} {x : Hdr}
theorem sharedReplay76 {ns : List NV}
    (cap : Capture.shared (DynamicMatrix.evaluate t.val a b) raw ns = some (r,[])) :
    ∃ e, Capture.captured raw r e ∧
      replayP (Capture.front (DynamicMatrix.entries76 t.val a b)) (ns.map (NV.val raw)) = some (e,[]) := by
  have rel := Capture.dynamic_twin t.val a b raw ns
  rw [cap] at rel
  generalize replayP (Capture.front (DynamicMatrix.entries76 t.val a b))
    (ns.map (NV.val raw)) = out at rel ⊢
  cases out with
  | none => cases rel
  | some z =>
    cases rel with
    | some h => exact ⟨z.1,h.1,congrArg some (Prod.ext rfl h.2)⟩
theorem sharedFinish76 {L hist : Log} {f : Dispatch} {head : ByteArray} (clean : ¬FullBad L)
    (live : (book (Machine.schedule (Trial.Entry.Opening.Trace.Route.dispatch f)) L).failed = false)
    (S : Spec (Capture.front (DynamicMatrix.entries76 t.val a b))
      (fun _ => ¬ Capture.recovered q head c x (DynamicMatrix.entries76 t.val a b))
      (fun e _ => ¬ Capture.post q head c e) Params17BS.εIB_enn 0 0)
    {s : Initial.Data} {z : NS}
    (tr : Trace L raw (Transcript.start s) z (Columns14.Internal.schedule.flatMap atoms))
    (pending : s.pending.size % 8 = 0) (prior : Prior76 L s.state hist)
    (fixed : Fixed76 f (sampleTest S) L hist privateGroups [] (Transcript.start s))
    (cap : Capture.shared (DynamicMatrix.evaluate t.val a b) raw z.acc.reverse = some (r,[]))
    (shape : Capture.shape r)
    (ok : LinkFold.holds q head c r (LinkFold.result r)) :
    Capture.recovered q head c x (DynamicMatrix.entries76 t.val a b) := by
  obtain ⟨e,eq,rep⟩ := sharedReplay76 (t := t) cap
  by_contra bad
  rw [privateGrouped] at tr
  have simple : ∀ a ∈ z.acc.reverse, simpleNV a :=
    fun a ha => tr.simple (by simp [Transcript.start]) a (List.mem_reverse.mp ha)
  obtain ⟨hr,he⟩ := reach_simple (Capture.front (DynamicMatrix.entries76 t.val a b)) raw e _ simple [] _ .nil
    (by rw [VerifierProgram.after]) rep
  rw [List.nil_append] at hr he
  have endV : S.V initial (evs raw z) = 1 :=
    le_antisymm (S.le_one _ _) (S.retEnd hr he (fun hd =>
      S.post hr he hd (Capture.post_of_captured q head c eq shape ok)))
  have startV : S.V initial [] = 0 := le_bot_iff.mp (S.start_V initial bad)
  have miss := flow76 S clean live tr privateOk privateAligned pending fixed prior .nil
    (show S.V initial [] ≠ 1 by rw [startV]; exact zero_ne_one)
    (show (Capture.front (DynamicMatrix.entries76 t.val a b)).after (evs raw z) ≠ none from he ▸ by simp)
  exact miss endV
end
end Packed674.BEEP.Grid
end
end
