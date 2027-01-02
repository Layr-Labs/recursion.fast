import OpeningTrace76GridData
import FrontBatch76Available
import OpeningTrace76Head
import Record76
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674 Packed674.Wire BEEP
open FirstBatch
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
abbrev GridHeader := Digest × Array Nat × Array Nat
def HeaderAt (pre hist : Log) (v : GridHeader) : Prop :=
  ∃ (wire : ByteArray) (d e : Digest),
    Slot hist 1 (digestBytes d ++ Entry.boundSeed true v.1 wire v.2.1 v.2.2) e ∧
    WireReady pre wire v.2.1 v.2.2
variable {L t pre tail : Log} {stmt : Digest} {pi : Proof} {p : PrefixData}
    {s : Initial.Data} {q : ByteArray} {j : Fin L.length}
theorem HeaderAt.unique {x y : GridHeader} (a : HeaderAt pre t x) (b : HeaderAt pre t y) : x = y := by
  obtain ⟨_,_,_,aa,ra⟩ := a
  obtain ⟨_,_,_,bb,rb⟩ := b
  obtain ⟨ec,rfl⟩ := same_wire aa bb
  obtain ⟨ea,eb⟩ := same_arrays ra rb
  exact Prod.ext ec (Prod.ext ea eb)
theorem gridHeader_at (clean : ¬FullBad L) (hp : Initial.recover stmt pi L = some (p,s))
    (prior : Grid.Prior76 L s.state t) (more : Log) (log : L = pre ++ tail)
    (hist : History pre q (more.reverse ++ t)) :
    HeaderAt pre (more.reverse ++ t) (stmt,p.left,p.right) := by
  obtain ⟨u,d,len,start,slot⟩ := recover_anchor hp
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
  have pos := slot.next (trail_adds.trans add)
  exact ⟨wireOf pi,d,p.state,pos,ready clean log (recovered_prefix hp) (hist.sub _ pos.mem)⟩
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Table BEEP
open _root_.Trial.Entry _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open DynamicMatrix.Child
open Machine (Test stackPacked)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
attribute [local irreducible] keys maskLimit
variable (vk : Digest) (x : Lvm6.Hdr) (flag : Lvm6.V.flagB = true)
    (t : Public.Checked) (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
def specOpt (v : GridHeader) (T : Tup E2 4) (es : List Ev) (n : Nat)
    (choice : Option (DynamicMatrix.Child.Ready s t.val small v.2.1 v.2.2)) : Ordinary :=
  match choice with
  | none => skip
  | some ly =>
    ⟨Grid.sampleTest (Capture.front76 (stackPacked T) (Transcript.head76 vk v.1)
      v.1 x flag t v.2.1 v.2.2 s small ly) es n, rfl, fun a => follow_away _ a⟩
def specAt (v : GridHeader) (T : Tup E2 4) (es : List Ev) (n : Nat) : Ordinary :=
  specOpt vk x flag t s small v T es n (DynamicMatrix.Child.ready s t.val small v.2.1 v.2.2)
def gridSource : GridSource := fun X pre q hist =>
  if h : ∃ v, HeaderAt pre hist v then
    specAt vk x flag t s small h.choose (gridMessage X pre q hist)
  else fun _ _ => skip
def events (rest : Events) : Events :=
  frontEvents vk t.val (gridSource vk x flag t s small) rest
variable {L hist : Log} {u : Assignment keys} {i : Fin (maskLimit u)}
    {stmt : Digest} {pi : Proof} {p : PrefixData} {initial : Initial.Data}
    {rest : Events} {j : Fin L.length}
theorem first_fixed :
    FirstBatch.Fixed vk t.val (points u) (base (events vk x flag t s small rest) u i) :=
  fun _ _ _ n hq => firstBatch_fixed (grid := gridSource vk x flag t s small) (rest := rest) n hq
attribute [local irreducible] Capture.front76 Grid.sampleTest DynamicMatrix.Child.ready
  Route.gridMessage Route.message FirstBatch.test gridSpan stackPacked Grid.privateGroups
theorem fixed (clean : ¬FullBad L) (hp : Initial.recover stmt pi L = some (p,initial))
    (atRoot : L[j.val].2 = initial.cap)
    (ly : DynamicMatrix.Child.Ready s t.val small p.left p.right)
    (ok : DynamicMatrix.Child.ready s t.val small p.left p.right = some ly)
    (len : hist.length = 37) (prior : Grid.Prior76 L initial.state hist) :
    Grid.Fixed76 (base (events vk x flag t s small rest) u i)
      (Grid.sampleTest (Capture.front76
        (stackPacked (message (points u) .first (L.take (j.val+1)) initial.cap initial.samples))
        (Transcript.head76 vk stmt) stmt x flag t p.left p.right s small ly))
      L hist Grid.privateGroups [] (Transcript.start initial) := by
  refine grid_fixed (grid := gridSource vk x flag t s small) (rest := rest) len (prior_grid hp).1 ?_
  intro more y pre tail eq past head _
  have here := gridHeader_at clean hp prior more eq past
  have found : ∃ v, HeaderAt pre (more.reverse ++ hist) v := ⟨_,here⟩
  have unique := found.choose_spec.unique here
  have read := gridMessage_eq (points u) clean hp prior atRoot more eq past head
  funext es n
  simp only [gridSource,dite_eq_left found,unique,read]
  exact congrArg (fun choice => (specOpt vk x flag t s small (stmt,p.left,p.right)
    (message (points u) .first (L.take (j.val+1)) initial.cap initial.samples) es n choice).val) ok
end
end Packed674.Opening76Domain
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
attribute [local irreducible] keys maskLimit gridSpan First.joint Later.joint Auth.data Domain.initial
variable {L : Log} {j : Fin L.length} {root : Digest} {u : Assignment keys} {e : Events}
theorem firstAssigned (live : Live e L u) (fixed : SeedFixed e) (b : First)
    (place : SeedPlace L .first root b.seed.query) (atRoot : L[j.val].2 = root)
    {R : Finset (Fin (sites .first))} (mem : R ∈ Machine.Charts.choices (points u .first)) :
    b.seed.Assigned L (chartPlan u .first e R) (seedPrice .first)
      (firstLoss (points u .first) (Auth.data .first (L.take (j.val+1)) root) R) := by
  obtain ⟨t,h,n⟩ := place.prior
  obtain ⟨hm,_,_,hr⟩ := clean_points live.good
  refine Route.History.fields (n := 34) (s := b.seed) h live.safe.clean
    (issue e u (slot u .first R)) _ _ (Domain.first_card _ _ _ _ (by decide) hm (hr .first)) ?_
  intro pre tail eq
  simp only [fixed _ _ _ _ _ .first n place.aligned,seedAt,chart_slot _ _ (hr .first) mem,
    place.data live.safe.clean eq atRoot,firstSeed]
  split
  case isFalse h => exact (h (And.intro hm (hr .first))).elim
  rfl
theorem middleAssigned (live : Live e L u) (fixed : SeedFixed e) (b : BEEP.Block)
    (place : SeedPlace L .middle root b.seed.query) (atRoot : L[j.val].2 = root)
    {R : Finset (Fin (sites .middle))} (mem : R ∈ Machine.Charts.choices (points u .middle)) :
    b.seed.Assigned L (chartPlan u .middle e R) (seedPrice .middle)
      (laterLoss .middle (points u .middle) (Auth.data .middle (L.take (j.val+1)) root) R) := by
  obtain ⟨t,h,n⟩ := place.prior
  obtain ⟨_,hm,_,hr⟩ := clean_points live.good
  refine Route.History.fields (n := 29) (s := b.seed) h live.safe.clean
    (issue e u (slot u .middle R)) _ _ (Domain.later_card .middle _ _ _ _ (by decide) hm (hr .middle)) ?_
  intro pre tail eq
  simp only [fixed _ _ _ _ _ .middle n place.aligned,seedAt,chart_slot _ _ (hr .middle) mem,
    place.data live.safe.clean eq atRoot,laterSeed]
  split
  case isFalse h => exact (h (And.intro hm (hr .middle))).elim
  rfl
theorem lastAssigned (live : Live e L u) (fixed : SeedFixed e) (b : BEEP.Block)
    (place : SeedPlace L .last root b.seed.query) (atRoot : L[j.val].2 = root)
    {R : Finset (Fin (sites .last))} (mem : R ∈ Machine.Charts.choices (points u .last)) :
    b.seed.Assigned L (chartPlan u .last e R) (seedPrice .last)
      (laterLoss .last (points u .last) (Auth.data .last (L.take (j.val+1)) root) R) := by
  obtain ⟨t,h,n⟩ := place.prior
  obtain ⟨_,_,hm,hr⟩ := clean_points live.good
  refine Route.History.fields (n := 29) (s := b.seed) h live.safe.clean
    (issue e u (slot u .last R)) _ _ (Domain.later_card .last _ _ _ _ (by decide) hm (hr .last)) ?_
  intro pre tail eq
  simp only [fixed _ _ _ _ _ .last n place.aligned,seedAt,chart_slot _ _ (hr .last) mem,
    place.data live.safe.clean eq atRoot,laterSeed]
  split
  case isFalse h => exact (h (And.intro hm (hr .last))).elim
  rfl
end
end Packed674.Opening76Domain
end
section
section
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
def cut (t : Log) (n : Nat) := t.drop (t.length - n)
def pack : E2 → FE2 := Function.invFun FE2.toE2
def advanceRound {n : Nat} (e : Round n) (target : E2) :=
  e.data.next target (e.a.toE2,e.b.toE2)
def nextSamples (l : Layer) (u : Round (third l)) (q : ByteArray) : List Sample :=
  if h : l = .first then u.out
  else
    let v : Round (0+2) := (show third l = 0+2 by simp [third,h]) ▸ u
    u.out ++ [v.fresh q]
def replay (l : Layer) (t : Log) (ss : Array Sample) (target : FE2) : List Sample × E2 :=
  let d := behind 2 t
  let c := behind (third l+2) d.2
  let b := behind 5 c.2
  let a := behind 6 b.2
  let r := BEEP.restore (count l 0 - 6) ss.toList a.1
  let s := BEEP.restore (count l 1 - 6)
    (r.out ++ [r.fresh (BEEP.pending (count l 1 - 6) b.1.query)]) b.1
  let u := BEEP.restore (count l 2 - 6)
    (s.out ++ [s.fresh (BEEP.pending (count l 2 - 6) c.1.query)]) c.1
  let xs := nextSamples l u (BEEP.pending (count l 3 - 6) d.1.query)
  let v := BEEP.restore (count l 3 - 6) xs d.1
  (v.out,advanceRound v (advanceRound u (advanceRound s (advanceRound r target.toE2))))
def drawPos (l : Layer) (t : Log) : List Nat :=
  let i := drawIndex l
  let a := digestBytes (digestAt t i)
  (positions l (a.extract 0 16 ++ a.extract 24 32) 4 ++
    positions l (digestBytes (digestAt t (i+1))) 6 ++
    positions l (digestBytes (digestAt t (i+2))) 6).take (queries l)
def rowInputs (l : Layer) (x : Coordinates) (cs : Pairs) :
    List Nat → ByteArray → Array Sample → Array Sample
  | [],_,rs => rs
  | p::rest,v,rs =>
      let point := if hp : p < sites l then (x l ⟨p,hp⟩).toNat else 0
      rowInputs l x cs rest (v.extract 256 (256+rest.length*256))
        (collect l cs point (v.extract 0 256) rs)
def project (W : Weight) (a : Pairs) : PolyWeight :=
  (foldFn (foldFn (foldFn (foldFn W a[0]!.1.toE2) a[1]!.1.toE2) a[2]!.1.toE2)
    a[3]!.1.toE2).comp constantTuple
structure Prior where
  W : Weight
  target : FE2
  samples : Array Sample
structure Input where
  proj : PolyWeight
  y : E2
  samples : List Sample
def input (l : Layer) (X : Coordinates) (p : Prior) (q : ByteArray) (t : Log) : Input :=
  let a := challenges l (t.drop 3)
  let r := replay l (t.drop 34) p.samples p.target
  let rows := rowInputs l X a (drawPos l t) (absorbed q) #[]
  ⟨project p.W a,r.2,r.1 ++ rows.toList⟩
def firstPrior (cl : FirstBatch.Claim) (t : Log) : Prior :=
  let i := 37+gridSpan
  let lambda := BEEP.val (digestAt t i)
  let answers := (queryAt t i).extract 32 80
  let state := Columns14.Reader.start (cl.root,cl.samples) cl.target answers lambda
  ⟨frontWeight (Bridge.placed (Public.allTerms cl.result)) lambda.toE2,state.target,cl.samples⟩
def nextPrior (m : Input) (high : ByteArray) (r : FE2) (samples : Array Sample) : Prior :=
  let W := transfer (lowRecode 4 (Basis.bits 1) (97*2^8)) m.proj r.toE2 m.samples
  ⟨W,(Columns14.mix 8 r (highFour high) (pack m.y) #[] m.samples).1,samples⟩
def prior (l : Layer) (X : Coordinates) (cl : FirstBatch.Claim) (t : Log) : Prior :=
  let p := firstPrior cl t
  if l == .first then p else
    let i := drawIndex .first+3
    let h := cut t i
    nextPrior (input .first X p (queryAt t i) h) (highAt .middle (h.drop 3))
      (BEEP.val (digestAt t i)) (samplesAt (h.drop 3) (seedIndex .middle))
def loss (m : Input) (P : E2[X]) :=
  switchEvent (m.proj P - m.y) P m.samples
def priced (l : Layer) (m : Input) (P : E2[X]) : Opening76Domain.Ordinary :=
  if h : (loss m P).card * 2^128 ≤ (9+queries l) * (2^128)^1 then
    Opening76Domain.fields (n := 0) (9+queries l) _ h
  else Opening76Domain.skip
def test (vk : Digest) (template : DynamicMatrix.Template) (X : Coordinates) (l : Layer)
    (pre : Log) (q : ByteArray) (hist : Log) : Opening76Domain.Ordinary :=
  if h : ∃ cl, FirstBatch.Fits vk template pre (cut hist (37+gridSpan)) cl then
    priced l (input l X (prior l X h.choose hist) q hist) (polynomials X l pre (hist.drop 3))
  else Opening76Domain.skip
def Fixed (vk : Digest) (t : DynamicMatrix.Template) (X : Coordinates) (base : Dispatch) : Prop :=
  ∀ (l : Layer) (pre : Log) (q : ByteArray) (hist : Log), l ≠ .last →
    hist.length = drawIndex l+3 → q.size = 40 + queries l * 256 →
    base pre q hist = (test vk t X l pre q hist).val
end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
end
section
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit gridSpan seedAt SwitchBatch.test
def switchEvents (vk : Digest) (temp : DynamicMatrix.Template) (rest : Events) :
    Events := fun u i pre q t =>
  if t.length = drawIndex .first+3 then SwitchBatch.test vk temp (points u) .first pre q t
  else if t.length = drawIndex .middle+3 then SwitchBatch.test vk temp (points u) .middle pre q t
  else rest u i pre q t
theorem switch_fixed (vk : Digest) (temp : DynamicMatrix.Template) (grid : GridSource) (rest : Events)
    (u : Assignment keys) (i : Fin (maskLimit u)) :
    SwitchBatch.Fixed vk temp (points u)
      (base (frontEvents vk temp grid (seedEvents (switchEvents vk temp rest))) u i) := by
  intro l pre q t ne n size
  have large : 37+gridSpan < t.length := by
    rw [n]
    cases l <;> simp only [drawIndex,seedIndex,blockIndex] <;> omega
  have nd (k : Layer) : t.length ≠ seedIndex k := by
    rw [n]
    cases l <;> cases k <;> simp only [drawIndex,seedIndex,blockIndex] <;> omega
  have even : q.size % 8 = 0 := by omega
  rw [base,ite_eq_left (aligned even),frontEvents,ite_eq_right (by omega),
    ite_eq_right (by omega),seedEvents,ite_eq_right (nd .first),ite_eq_right (nd .middle),
    ite_eq_right (nd .last),switchEvents,n]
  cases l
  · rw [ite_eq_left rfl]
  · have h := order.1
    rw [ite_eq_right (by omega),ite_eq_left rfl]
  · contradiction
end
end Packed674.Opening76Domain
end
section
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit gridSpan seedAt SwitchBatch.test
variable (vk : Digest) (x : Lvm6.Hdr) (flag : Lvm6.V.flagB = true)
    (t : Public.Checked) (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
    (rounds : Events)
def allEvents : Events :=
  events vk x flag t s small (seedEvents (switchEvents vk t.val rounds))
theorem all_seeds : SeedFixed (allEvents vk x flag t s small rounds) :=
  seed_fixed vk t.val (gridSource vk x flag t s small) (switchEvents vk t.val rounds)
theorem all_switches (u : Assignment keys) (i : Fin (maskLimit u)) :
    SwitchBatch.Fixed vk t.val (points u)
      (base (allEvents vk x flag t s small rounds) u i) :=
  switch_fixed vk t.val (gridSource vk x flag t s small) rounds u i
end
end Packed674.Opening76Domain
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
abbrev Feed (n m : Nat) := State n m × List Sample
variable {n m k : Nat} (D : Fin n ↪ E2) (l : Layer) (d A : Nat)
def priorRound (k j : Nat) (a : Feed n m) (t : Log) : Round k :=
  BEEP.restore (count l j-6) a.2 (behind (k+2) t).1
def nextFeed (k j : Nat) (a : Feed n (m+1)) (q : ByteArray) (t : Log) : Feed n m :=
  let r := priorRound l (k+2) j a t
  (First.after D d (A+j+1) a.1 r,r.out ++ [r.fresh (BEEP.pending (count l (j+1)-6) q)])
def feed1 (a : Feed n 4) (q : ByteArray) (t : Log) : Feed n 3 := nextFeed D l d A 2 0 a q t
def feed2 (a : Feed n 4) (q : ByteArray) (t : Log) : Feed n 2 :=
  let z := behind 5 t
  nextFeed D l d A 1 1 (feed1 D l d A a z.1.query z.2) q t
def feed3 (a : Feed n 4) (q : ByteArray) (t : Log) : Feed n 1 :=
  if l = .first then
    let z := behind 2 t
    let b := feed2 D l d A a z.1.query z.2
    let r := priorRound l 0 2 b t
    (First.after D d (A+3) b.1 r,r.out)
  else
    let z := behind 4 t
    nextFeed D l d A 0 2 (feed2 D l d A a z.1.query z.2) q t
def roundData (j : Nat) (cs : List Sample) (q : ByteArray) :=
  BEEP.data cs.toArray (BEEP.payload (count l j-6) q)
variable {L t : Log} {j : Nat} {e : Round k}
theorem roundData_eq (h : RoundPlace L l t j e) :
    roundData l j e.data.cs e.segment.query = e.data :=
  congrArg Round.data h.restore
theorem priorRound_eq (h : RoundPlace L l t j e) (s : State n m) :
    priorRound l k j (s,e.data.cs) (extendRound t e) = e := by
  unfold priorRound extendRound
  rw [behind_trail]
  exact h.restore
theorem next_feed {r : Round (k+2)} (h : RoundPlace L l t j r)
    (s : State n (m+1)) (q : ByteArray) :
    nextFeed D l d A k j (s,r.data.cs) q (extendRound t r) =
      (First.after D d (A+j+1) s r,r.out ++ [r.fresh (BEEP.pending (count l (j+1)-6) q)]) := by
  simp only [nextFeed,priorRound_eq l h]
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
variable {n m k : Nat} (D : Fin n ↪ E2) {l : Layer} (d A : Nat)
    {a : Round 4} {b : Round 3} {c : Round k} {r : Round 0}
    {L t : Log} {root : Digest} (s : State n 4)
theorem read1 (h : Placed L l t root a b c r) :
    feed1 D l d A (s,a.data.cs) b.segment.query (extendRound t a) =
      (First.after D d (A+1) s a,b.data.cs) := by
  rw [feed1,next_feed D l d A h.p₀,h.link₀]
theorem read2 (h : Placed L l t root a b c r) :
    feed2 D l d A (s,a.data.cs) c.segment.query (extendRound (extendRound t a) b) =
      (First.after D d (A+2) (First.after D d (A+1) s a) b,c.data.cs) := by
  unfold feed2
  rw [show behind 5 (extendRound (extendRound t a) b) = (b.segment,extendRound t a) from behind_trail b.segment _]
  simp only [read1 D d A s h,next_feed D l d A h.p₁,← h.link₁]
theorem readFirst3 {c : Round 0} (h : Placed L .first t root a b c r)
    (link : r.data.cs = c.out) :
    feed3 D .first d A (s,a.data.cs) r.segment.query
        (extendRound (extendRound (extendRound t a) b) c) =
      (First.after D d (A+3) (First.after D d (A+2) (First.after D d (A+1) s a) b) c,r.data.cs) := by
  unfold feed3
  rw [ite_eq_left rfl,
    show behind 2 (extendRound (extendRound (extendRound t a) b) c) =
      (c.segment,extendRound (extendRound t a) b) from behind_trail c.segment _]
  simp only [read2 D d A s h,priorRound_eq .first h.p₂,link]
theorem readLater3 {c : Round 2} (h : Placed L l t root a b c r) (ne : l ≠ .first)
    (link : r.data.cs = c.out ++ [c.fresh (BEEP.pending (count l 3-6) r.segment.query)]) :
    feed3 D l d A (s,a.data.cs) r.segment.query
        (extendRound (extendRound (extendRound t a) b) c) =
      (First.after D d (A+3) (First.after D d (A+2) (First.after D d (A+1) s a) b) c,r.data.cs) := by
  unfold feed3
  rw [ite_eq_right ne,
    show behind 4 (extendRound (extendRound (extendRound t a) b) c) =
      (c.segment,extendRound (extendRound t a) b) from behind_trail c.segment _]
  simp only [read2 D d A s h,next_feed D l d A h.p₂,link]
end
end Trial.Entry.Opening.Trace.Route
end
end
section
section
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
variable {L t : Log} {c w : Cursor} {l : Layer} {cs : Pairs} {target y : FE2}
    {ss samples : Array Sample} {j n price : Nat} {s z : RState} {e : Round n}
theorem decode (h : RoundAt e L l price j c w s z) :
    BEEP.pending (count l j - 6) e.segment.query = c.pending ∧
    BEEP.restore (count l j - 6) s.2.1.toList e.segment = e := by
  obtain ⟨len,_,v,r,hv,hr,he,hd⟩ := h.layout
  have a : val (e.segment.draw 0) = e.a := FE2.toE2_injective (congrArg Prod.fst e.pair).symm
  have b : val (e.segment.draw 1) = e.b := FE2.toE2_injective (congrArg Prod.snd e.pair).symm
  have cap : 6 ≤ count l j := by unfold count; split <;> omega
  obtain ⟨buf,pay⟩ := BEEP.slices (j := count l j-6) c.pending v r c.st (by omega) hr
  rw [← he] at buf pay
  refine ⟨buf,?_⟩
  unfold BEEP.restore
  simp only [a,b,pay,Array.toArray_toList,← hd]
theorem third_run
    (h : Success L (step l (priceAt l 2) s) c (.yield z) w)
    (range : s.2.2.2 = [2:4]) :
    ∃ e : Round (third l), RoundAt e L l (priceAt l 2) 2 c w s z ∧ w.pending.size ≤ 16 ∧
      z.2.1.toList = nextSamples l e w.pending := by
  by_cases ne : l = .first
  · subst l
    obtain ⟨_,e,eq,a,out,empty⟩ := fixed h (j:=2) range (by decide) (by decide)
    cases eq
    exact ⟨e,a,by rw [empty]; decide,out⟩
  · obtain ⟨_,e,eq,a,_,size,out⟩ :=
      live h (j:=2) (m:=0) range (by decide) rfl (by cases l <;> first | contradiction | decide)
    cases eq
    cases l
    · contradiction
    · exact ⟨e,a,size.le,out⟩
    · exact ⟨e,a,size.le,out⟩
theorem take_round (h : RoundAt e L l price j c w s z) (hj : j ≤ 3)
    (start : Track L t c.st) (small : c.pending.size ≤ 16) :
    Track L (trail e.segment.query t e.segment.draw) w.st :=
  (round_track h hj start small).1.finish h.layout.2.1
theorem replay_block (h : Four L l c w samples target cs ss y) (start : Track L t c.st)
    (len : t.length = blockIndex l) (empty : c.pending = .empty) :
    ∃ u, Adds t u (rounds l) ∧ Track L u w.st ∧ w.pending = .empty ∧ PairsAt l u cs ∧
      replay l u samples target = (ss.toList,y.toE2) ∧ ss.size = 9 := by
  obtain ⟨x₁,x₂,x₃,x₄,c₁,c₂,c₃,h₀,h₁,h₂,h₃,cfg,_⟩ := h
  obtain ⟨_,e₀,he₀,a₀,_,size₀,out₀⟩ :=
    live h₀ (j:=0) (m:=2) rfl (by decide) rfl (by cases l <;> decide)
  cases he₀
  obtain ⟨_,e₁,he₁,a₁,_,size₁,out₁⟩ :=
    live h₁ (j:=1) (m:=1) a₀.next (by decide) rfl (by cases l <;> decide)
  cases he₁
  obtain ⟨e₂,a₂,size₂,out₂⟩ := third_run h₂ a₁.next
  obtain ⟨_,e₃,he₃,a₃,out₃,empty₃⟩ := fixed h₃ (j:=3) a₂.next (by decide) (by cases l <;> decide)
  cases he₃
  have t₀ := take_round a₀ (by decide) start (by rw [empty]; decide)
  have t₁ := take_round a₁ (by decide) t₀ size₀.le
  have t₂ := take_round a₂ (by decide) t₁ size₁.le
  have t₃ := take_round a₃ (by decide) t₂ size₂
  have eq : cs = x₄.1 := congrArg Prod.fst cfg
  have es : ss = x₄.2.1 := congrArg (fun a => a.2.1) cfg
  have ey : y = x₄.2.2.1 := congrArg (fun a => a.2.2) cfg
  refine ⟨_,?_,t₃,empty₃,?_,?_,?_⟩
  · rw [show rounds l = 6+5+(third l+2)+2 by cases l <;> decide]
    exact ((trail_adds.trans trail_adds).trans trail_adds).trans trail_adds
  · intro u n g
    have b₀ := pair_slot e₀ (t := t) (trail_adds.trans (trail_adds.trans (trail_adds.trans g)))
    have b₁ := pair_slot e₁ (trail_adds.trans (trail_adds.trans g))
    have b₂ := pair_slot e₂ (trail_adds.trans g)
    have b₃ := pair_slot e₃ g
    have tr {m : Nat} {q : ByteArray} {d : Draw m} {u : Log} : (trail q u d).length = u.length + m := trail_adds.len
    simp only [tr,len] at b₀ b₁ b₂ b₃
    have eq₃ : blockIndex l + 6 + 5 + (third l + 2) =
        blockIndex l + (if l == .first then 13 else 15) := by cases l <;> rfl
    rw [eq₃] at b₃
    rw [challenges,b₀,b₁,b₂,b₃,eq,a₃.pair,a₂.pair,a₁.pair,a₀.pair]
    rfl
  · simp only [replay,behind_trail,(decode a₀).2,(decode a₁).1,(decode a₂).1,(decode a₃).1,
      ← out₀,← out₁,← out₂,(decode a₁).2,(decode a₂).2,(decode a₃).2,es,ey,out₃,
      a₃.claim,a₂.claim,a₁.claim,a₀.claim,advanceRound]
  · have sz := congrArg List.length out₃
    simp only [Array.length_toList,Round.out,a₃.checks,Adaptive.advance,List.length_map,List.length_zipIdx,
      a₃.layout.1] at sz
    rw [es,sz]
    cases l <;> rfl
end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
end
section
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
open Machine.Chain (row_slices early_row absorbed_group)
variable {L t : Log} {c w u : Cursor} {l : Layer} {cs : Pairs} {ps : List Nat}
    {ss out : Array Sample} {root d s : Digest} {size : Nat} {r : FE2} {X : Coordinates}
def Matching (X : Coordinates) (L : Log) (l : Layer) :=
  ∀ (j : Fin (sites l)) (z : Nat), (l.point j.val).runLog L = some z → z = (X l j).toNat
theorem rowInputs_eq (early : (l == .last) = false) (log : Matching X L l)
    (ev : Auth.Evidence l root L cs #[] ps c ss out) :
    rowInputs l X cs ps (c.pi.extract c.k (c.k+ps.length*256)) ss = out ∧
    out.size ≤ ss.size + ps.length := by
  induction ev with
  | done => exact ⟨rfl,le_refl _⟩
  | @step p ps c rows out y row u read raw op rest ih =>
    have hp := op.1
    have hy := log ⟨p,hp⟩ _ read
    have hr := early_row early raw
    have pos := (readRow_offsets raw).1
    rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at pos
    obtain ⟨a,b⟩ := row_slices c.pi c.k ps.length
    rw [rowInputs,List.length_cons,a,b,dite_eq_left hp,← hy,← hr]
    rw [(readRow_state raw).2,pos] at ih
    refine ⟨ih.1,?_⟩
    have h := ih.2
    unfold collect at h
    split at h
    · rw [Array.size_push] at h; omega
    · omega
theorem draw_eq {nonce : ByteArray} (ne : l ≠ .last)
    (start : Track L t s) (len : t.length = drawIndex l)
    (run : (trialDraw l s nonce).runLog L = some (some (ps,d))) :
    ∃ h, Adds t h 3 ∧ Track L h d ∧ drawPos l h = ps := by
  unfold trialDraw at run
  split at run
  · next hn =>
    obtain ⟨a,ma,rest⟩ := Layer.query_inv run
    dsimp only at rest
    split at rest
    · obtain ⟨_,more,eq⟩ := bind_inv rest
      change some (some _) = some (some (ps,d)) at eq
      cases eq
      rw [ite_eq_right (show ¬(l == .last) = true by simp [ne]),morePositions] at more
      obtain ⟨b,mb,more⟩ := Layer.query_inv more
      rw [morePositions] at more
      obtain ⟨x,mx,more⟩ := Layer.query_inv more
      rw [morePositions,OProg.runLog] at more
      cases more
      have step := start.step (buf := nonce) (by
        rw [ByteArray.size_append,hn,show (digestBytes s).size = 32 from s.size_toArray]; decide) ma
      change (digestBytes a,b) ∈ L at mb
      change (digestBytes b,d) ∈ L at mx
      rw [show digestBytes a = digestBytes a ++ ByteArray.empty from ByteArray.append_empty.symm] at mb
      rw [show digestBytes b = digestBytes b ++ ByteArray.empty from ByteArray.append_empty.symm] at mx
      have cap (z : Digest) : (digestBytes z ++ ByteArray.empty).size ≤ queryCap := by
        rw [ByteArray.append_empty,show (digestBytes z).size = 32 from z.size_toArray]; decide
      have step' := step.step (cap a) mb
      have last := step'.step (cap b) mx
      refine ⟨_,((Adds.step _ _).trans (Adds.step _ _)).trans (Adds.step _ _),last,?_⟩
      rw [drawPos,← len]
      have da := ((Slot.head (digestBytes s ++ nonce) a t).next
        ((Adds.step _ (digestBytes a ++ ByteArray.empty,b)).trans
            (Adds.step _ (digestBytes b ++ ByteArray.empty,d)))).digest
      have db := ((Slot.head (digestBytes a ++ ByteArray.empty) b ((digestBytes s ++ nonce,a)::t)).next
        (Adds.step _ (digestBytes b ++ ByteArray.empty,d))).digest
      have dd := (Slot.head (digestBytes b ++ ByteArray.empty) d
        ((digestBytes a ++ ByteArray.empty,b)::(digestBytes s ++ nonce,a)::t)).digest
      simp only [List.length_cons] at db dd
      rw [da,db,dd]
      rfl
    · cases rest
  · cases run
theorem rows_replay (ne : l ≠ .last) (log : Matching X L l)
    (run : Success L (trialRows l root cs #[]) c (size,out) u)
    (grouped : Success L (group (9+queries l)) u r w)
    (empty : c.pending = .empty) (start : Track L t c.st) (len : t.length = drawIndex l) :
    let q := (groupSeg u w).query
    ∃ h, Adds t h 3 ∧ Track L h u.st ∧ rowInputs l X cs (drawPos l h) (absorbed q) #[] = out ∧
      out.size ≤ queries l ∧ q.size = 40 + queries l * 256 := by
  intro q
  obtain ⟨_,_,ps,d,read,draw,sz,opened⟩ := rows_trace run
  obtain ⟨_,rfl,_,rfl⟩ := take_raw read
  obtain ⟨h,g,stop,positions⟩ := draw_eq ne start len draw
  have early : (l == .last) = false := by simp [ne]
  have ev := (trialOpenRows_valid opened).2
  obtain ⟨rows,count⟩ := rowInputs_eq early log ev
  obtain ⟨_,k,buf⟩ := rows_buffer opened le_rfl (by simp [empty])
  obtain ⟨st,pi,_⟩ := rows_state opened
  dsimp only at rows count k buf st pi
  rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at k
  rw [early,ite_eq_right (by decide : ¬ false = true),k] at buf
  rw [st]
  refine ⟨h,g,stop,?_,by simpa only [sz,Array.size_empty,Nat.zero_add] using count,?_⟩
  · rw [positions,absorbed_group grouped,buf]; exact rows
  · have fit := (group_ok grouped).1
    rw [k,pi] at fit
    simp only [q,groupSeg,ByteArray.size_append,buf,ByteArray.size_extract,k,pi,
      show (digestBytes u.st).size = 32 from u.st.size_toArray]
    rw [← sz]
    omega
end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
end
section
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
variable {L t u : Log} {c w a : Cursor} {l : Layer} {cs : Pairs} {s z : PartialOpening}
    {X : Coordinates} {d : Handoff} {n i price : Nat} {r : FE2}
theorem drop_eq (g : Adds t u n) : u.drop n = t := by
  obtain ⟨len,b,eq⟩ := g
  have e : u = b.reverse ++ t := by
    simpa only [List.reverse_append,List.reverse_reverse] using (congrArg List.reverse eq).symm
  rw [e,List.length_append] at len
  rw [e,show n = b.reverse.length by omega,List.drop_left]
theorem cut_eq (g : Adds t u n) (len : t.length = i) : cut u i = t := by
  rw [cut,g.len,← len,Nat.add_sub_cancel_left,drop_eq g]
def post (t : Log) (a w : Cursor) := ((groupSeg a w).query,w.st)::t
theorem post_add (t : Log) (a w : Cursor) : Adds t (post t a w) 1 :=
  Adds.step _ _
theorem post_read (run : Success L (group price) a r w) (g : Adds (post t a w) u n)
    (len : t.length = i) :
    queryAt u i = (groupSeg a w).query ∧ BEEP.val (digestAt u i) = r := by
  have sl := (Slot.head (groupSeg a w).query w.st t).next g
  rw [len] at sl
  rw [sl.query,sl.digest]
  exact ⟨rfl,FE2.toE2_injective (group_ok run).2.2.2.1⟩
def exactInput (P : PolyWeight) (a : Handoff) : Input :=
  ⟨P,a.claim.toE2,a.all⟩
structure Posted (L t : Log) (l : Layer) (X : Coordinates) (s z : PartialOpening) (cs : Pairs)
    (d : Handoff) (a w : Cursor) : Prop where
  len : t.length = drawIndex l+3
  size : (groupSeg a w).query.size = 40 + queries l * 256
  hist : History L (groupSeg a w).query t
  run : Success L (group (9+queries l)) a d.scalar w
  seed : SeedView (nextLayer l) (t.drop 3) d.high z.next
  count : d.all.length ≤ 9+queries l
  exact : ∀ W, input l X ⟨W,s.target,s.next.2⟩ (groupSeg a w).query t =
    exactInput (project W cs) d
theorem Posted.next (e : Posted L t l X s z cs d a w) (ne : l ≠ .last) :
    Track L (post t a w) w.st ∧ (post t a w).length = blockIndex (nextLayer l) ∧
    w.pending = .empty := by
  obtain ⟨_,mem,_,_,_,_,empty⟩ := group_ok e.run
  refine ⟨e.hist.step mem,?_,empty⟩
  rw [(post_add _ _ _).len,e.len]
  cases l <;> first | contradiction | rfl
theorem played (ne : l ≠ .last) (log : Matching X L l)
    (run : d.Played L l s z cs c w) (start : Track L t c.st)
    (len : t.length = blockIndex l) (empty : c.pending = .empty) :
    ∃ a k n, Adds t k n ∧ Posted L k l X s z cs d a w := by
  obtain ⟨b,v,f,y,e,size,a,fold,read,seed,adv,rows,grouped⟩ := run
  obtain ⟨u,g,endFold,emp,pairs,rep,count⟩ := replay_block fold start len empty
  have index : u.length = seedIndex (nextLayer l) := by
    rw [g.len,len]
    cases l <;> first | contradiction | rfl
  obtain ⟨_,_,sz,rfl⟩ := take_ok read
  obtain ⟨j,h,draw,zero,view⟩ := seed_view seed adv endFold index (by
    simp only [emp,ByteArray.empty_append,sz])
  have pen : b.pending ++ d.high = d.high := by rw [emp,ByteArray.empty_append]
  rw [show ({b with k := b.k+64,pending := b.pending ++ d.high} : Cursor).pending = d.high from pen] at view
  have length : j.length = drawIndex l := by
    rw [h.len,index]
    cases l <;> first | contradiction | rfl
  obtain ⟨k,x,afterDraw,recRows,bound,bytes⟩ := rows_replay ne log rows grouped zero draw length
  refine ⟨a,k,_,g.trans (h.trans x),by rw [x.len,length],bytes,?_,grouped,?_,?_,?_⟩
  · apply afterDraw.atQuery
    change (groupSeg a w).query.size ≤ queryCap
    rw [bytes]
    cases l <;> decide
  · rw [drop_eq x]
    exact view
  · rw [Handoff.all,Array.length_toList,Array.size_append,count]
    omega
  · intro W
    rw [input,drop_eq x,show k.drop 34 = u from drop_eq (h.trans x),pairs h]
    dsimp only
    rw [recRows,rep,exactInput,Handoff.all,Array.toList_append]
end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
end
section
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
attribute [local irreducible] message BEEP.projected First.projected Machine.frozenPrefix
  Public.allTerms FirstBatch.Fits input prior earlyPoly BEEP.switchEvent project
variable {L t : Log} {a w : Cursor} {l : Layer} {cs : Pairs} {s z : PartialOpening}
    {X : Coordinates} {d : Handoff} {vk : Digest} {template : DynamicMatrix.Template}
    {base : Dispatch} {W : Weight}
theorem posted_seed (e : Posted L t l X s z cs d a w) :
    Adds (t.drop 3) t 3 := by
  constructor
  · rw [List.length_drop,e.len,Nat.add_sub_cancel]
  · have eq := congrArg List.reverse (List.take_append_drop 3 t)
    rw [List.reverse_append] at eq
    exact ⟨_,eq⟩
theorem posted_poly (e : Posted L t l X s z cs d a w) (ne : l ≠ .last)
    (clean : ¬FullBad L) {i : Fin L.length} (root : L[i.val].2 = z.next.1)
    {pre tail : Log} (eq : L = (pre ++ [((groupSeg a w).query,w.st)]) ++ tail) :
    polynomials X l pre (t.drop 3) = earlyPoly X l (L.take (i.val+1)) z.next d.high := by
  have before := ((e.seed.slot.next (posted_seed e)).before e.hist clean eq root).1
  have frozen := FirstBatch.freeze clean root eq before
  simp only [polynomials,ite_eq_right (show ¬(l == .last) = true by simp [ne]),
    e.seed.slot.rootAt_eq,frozen,e.seed.samples,e.seed.highEq,Prod.mk.eta]
theorem test_eq {pre : Log} {cl : FirstBatch.Claim} {P : E2[X]}
    (e : Posted L t l X s z cs d a w)
    (fit : FirstBatch.Fits vk template pre (cut t (37+gridSpan)) cl)
    (pred : prior l X cl t = ⟨W,s.target,s.next.2⟩)
    (poly : polynomials X l pre (t.drop 3) = P) :
    (test vk template X l pre (groupSeg a w).query t).val =
      Machine.Test.fields (n := 0) (9+queries l) _
        (switch_count (project W cs P - d.claim.toE2) P d.all _ e.count) := by
  have ex : ∃ cl, FirstBatch.Fits vk template pre (cut t (37+gridSpan)) cl := ⟨cl,fit⟩
  have same := FirstBatch.Fits.unique ex.choose_spec fit
  subst cl
  rw [test,dite_eq_left ex,pred,poly,e.exact W]
  unfold priced loss exactInput
  rw [dite_eq_left (switch_count (project W cs P - d.claim.toE2) P d.all _ e.count)]
  rfl
theorem Posted.clear (e : Posted L t l X s z cs d a w) (ne : l ≠ .last)
    (ok : Safe X (polynomials X) base L) (fixed : Fixed vk template X base)
    {i : Fin L.length} (root : L[i.val].2 = z.next.1)
    (cl : FirstBatch.Claim)
    (ready : ∀ pre tail, L = (pre ++ [((groupSeg a w).query,w.st)]) ++ tail →
      FirstBatch.Fits vk template pre (cut t (37+gridSpan)) cl)
    (pred : prior l X cl t = ⟨W,s.target,s.next.2⟩) :
    d.clear (project W cs) (earlyPoly X l (L.take (i.val+1)) z.next d.high) := by
  let P := earlyPoly X l (L.take (i.val+1)) z.next d.high
  obtain ⟨observed,field⟩ := group_observed e.run
  rw [Handoff.clear,← field]
  refine Segment.clear observed ok.clean ok.live ?_
  refine History.fields (n := 0) (s := groupSeg a w) e.hist ok.clean
    (overlay X (polynomials X) base) _ _
    (switch_count (project W cs P - d.claim.toE2) P d.all _ e.count) ?_
  intro pre tail eq
  have he := test_eq e (ready _ _ eq) pred (posted_poly e ne ok.clean root eq)
  have size : ¬ (groupSeg a w).query.size ≤ 40 := by rw [e.size]; cases l <;> decide
  rw [overlay,ite_eq_right size,fixed _ _ _ _ ne e.len e.size,he]
theorem first_project (f : First) (W : Weight) : project W f.challenges = f.projected W := by unfold project First.projected; rfl
theorem mid_project (m : Block) (W : Weight) : project W m.challenges = BEEP.projected m W := by unfold project BEEP.projected; rfl
end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
end
section
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
open Public
attribute [local irreducible] message BEEP.projected First.projected Machine.frozenPrefix
  Public.allTerms FirstBatch.Fits input earlyPoly project Columns14.mix Capture.target
  Capture.shared DynamicMatrix.evaluate
variable {L t h : Log} {a w : Cursor} {X : Coordinates} {vk stmt : Digest} {pi : Proof}
    {template : Checked} {base : Dispatch} {d : Record76 L} {n : Nat}
def clOf (stmt : Digest) (d : Record76 L) : FirstBatch.Claim :=
  ⟨d.r,Capture.target stmt d.f d.r,d.s.cap,d.s.samples⟩
def init (stmt : Digest) (d : Record76 L) :=
  d.u.beginAt d.s (Capture.target stmt d.f d.r) d.v
def initial (stmt : Digest) (d : Record76 L) : Prior :=
  ⟨d.weight,(init stmt d).target,(init stmt d).next.2⟩
def middle (d : Record76 L) : Prior :=
  ⟨midWeight d.weight d.u.first d.u.d,d.u.j.target,d.u.j.next.2⟩
structure Source (vk stmt : Digest) (template : Checked) (d : Record76 L) (t : Log) : Prop where
  fits : ∀ {q : ByteArray} {h : Log} {n : Nat} {pre tail : Log} {y : Digest},
    Adds t h n → History L q h → L = (pre ++ [(q,y)]) ++ tail →
      FirstBatch.Fits vk template.val pre (cut h (37+gridSpan)) (clOf stmt d)
  first : ∀ {h : Log} {n : Nat}, Adds t h n → firstPrior (clOf stmt d) h = initial stmt d
theorem source (ok : d.Valid template vk stmt pi) (clean : ¬FullBad L)
    (read : Success L (takeBytes 48) (initialCursor d.o d.z.st) d.u.answers a)
    (run : Success L (group 4) a d.v.eq.lambda w) :
    ∃ t, Source vk stmt template d t ∧ Track L t w.st ∧ t.length = blockIndex .first ∧
      w.pending = .empty := by
  obtain ⟨size,st,payload⟩ := FirstBatch.query_read read run
  obtain ⟨u,len,track,_,⟨b,anchor⟩,ready⟩ := FirstBatch.prior ok.prefixOk ok.hdr ok.grid ok.cap
  rw [← st] at track
  have hist : History L (groupSeg a w).query u := track.atQuery (by
    change (groupSeg a w).query.size ≤ queryCap
    rw [size]; decide)
  obtain ⟨_,mem,_,_,_,_,empty⟩ := group_ok run
  refine ⟨post u a w,⟨?_,?_⟩,hist.step mem,?_,empty⟩
  · intro q h n pre tail y add past eq
    have g := (post_add u a w).trans add
    rw [cut_eq g len]
    exact ready _ (FirstBatch.ready_at clean eq ok.prefixOk past (anchor.next g))
  · intro h n add
    obtain ⟨key,value⟩ := post_read run add len
    simp only [firstPrior,key,value,payload]
    rfl
  · rw [(post_add u a w).len,len]
    rfl
theorem nextPrior_eq (ok : d.Valid template vk stmt pi) :
    nextPrior (exactInput (d.u.first.projected d.weight) d.u.d) d.u.d.high d.u.d.scalar
      d.u.j.next.2 = middle d := by
  have eq := congrArg PartialOpening.target ok.blocks.seen₀.1
  have y : pack d.u.d.claim.toE2 = d.u.d.claim :=
    Function.leftInverse_invFun FE2.toE2_injective _
  simp only [nextPrior,exactInput,y,middle,eq]
  rfl
theorem middle_eq (ok : d.Valid template vk stmt pi)
    (e : Posted L t .first X (init stmt d) d.u.j d.a d.u.d a w)
    (first : firstPrior (clOf stmt d) h = initial stmt d) (g : Adds (post t a w) h n) :
    prior .middle X (clOf stmt d) h = middle d := by
  obtain ⟨key,value⟩ := post_read e.run g e.len
  have cut := cut_eq ((post_add _ _ _).trans g) e.len
  have act : input .first X (initial stmt d) (groupSeg a w).query t =
      exactInput (d.u.first.projected d.weight) d.u.d := by
    rw [initial,e.exact,← ok.blocks.first.2.2.1,first_project]
  have high : highAt .middle (t.drop 3) = d.u.d.high := e.seed.highEq
  have samples : samplesAt (t.drop 3) (seedIndex .middle) = d.u.j.next.2 := e.seed.samples
  simp only [prior,first,ite_eq_right (by decide : ¬ (Layer.middle == Layer.first) = true),
    cut,key,value,act,high,samples,nextPrior_eq ok]
end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
end
section
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
open Public
attribute [local irreducible] message BEEP.projected First.projected Machine.frozenPrefix
  Public.allTerms FirstBatch.Fits input earlyPoly project Columns14.mix Capture.target
  Capture.shared DynamicMatrix.evaluate
variable {L t h : Log} {a w : Cursor} {X : Coordinates} {vk stmt : Digest} {pi : Proof}
    {template : Checked} {base : Dispatch} {d : Record76 L} {n : Nat}
def transferLate (m : Input) (high : ByteArray) (r : FE2) (samples : Array Sample) : Prior :=
  let W := transfer (lowRecode 4 (Basis.bits 2) (97*2^4)) m.proj r.toE2 m.samples
  ⟨W,(Columns14.mix 4 r (highFour high) (pack m.y) #[] m.samples).1,samples⟩
def latePrior (X : Coordinates) (cl : FirstBatch.Claim) (t : Log) : Prior :=
  let i := drawIndex .middle+3
  let h := cut t i
  transferLate (input .middle X (prior .middle X cl t) (queryAt t i) h)
    (highAt .last (h.drop 3)) (BEEP.val (digestAt t i)) (samplesAt (h.drop 3) (seedIndex .last))
def decoded (l : Layer) (X : Coordinates) (cl : FirstBatch.Claim) (h : Log) :=
  if l == .last then latePrior X cl h else prior l X cl h
def last (d : Record76 L) : Prior :=
  ⟨lastWeight d.weight d.u.first d.u.mid d.u.d d.u.e,d.u.k.target,d.u.k.next.2⟩
def expected (stmt : Digest) (d : Record76 L) : Layer → Prior
  | .first => initial stmt d
  | .middle => middle d
  | .last => last d
structure Decoded (vk stmt : Digest) (template : Checked) (d : Record76 L) (X : Coordinates)
    (l : Layer) (t : Log) (st : Digest) : Prop where
  fits : ∀ {q : ByteArray} {h : Log} {n : Nat} {pre tail : Log} {y : Digest},
    Adds t h n → History L q h → L = (pre ++ [(q,y)]) ++ tail →
      FirstBatch.Fits vk template.val pre (cut h (37+gridSpan)) (clOf stmt d)
  prior : ∀ {h : Log} {n : Nat}, Adds t h n → decoded l X (clOf stmt d) h = expected stmt d l
  len : t.length = blockIndex l
  track : Track L t st
theorem ignoreTerms (r y : FE2) (high : Array FE2) (ss : List Sample)
    (terms : Array Term) :
    (Columns14.mix 4 r high y #[] ss).1 = (Columns14.mix 4 r high y terms ss).1 := by
  apply FE2.toE2_injective
  unfold Columns14.mix
  exact (Columns14.mix_read 4 r high ss (y,#[],r) (fun _ _ => 0)).1.trans
    (Columns14.mix_read 4 r high ss (y,terms,r) (fun _ _ => 0)).1.symm
theorem transferLate_eq (ok : d.Valid template vk stmt pi) :
    transferLate (exactInput (BEEP.projected d.u.mid (midWeight d.weight d.u.first d.u.d)) d.u.e)
      d.u.e.high d.u.e.scalar d.u.k.next.2 = last d := by
  have eq := congrArg PartialOpening.target ok.blocks.seen₁.1
  have y : pack d.u.e.claim.toE2 = d.u.e.claim :=
    Function.leftInverse_invFun FE2.toE2_injective _
  simp only [transferLate,exactInput,y,last,eq]
  rw [ignoreTerms _ _ _ _ d.u.j.terms]
  rfl
theorem latePrior_eq (ok : d.Valid template vk stmt pi)
    (e : Posted L t .middle X d.u.j d.u.k d.b d.u.e a w)
    (mid : prior .middle X (clOf stmt d) h = middle d) (g : Adds (post t a w) h n) :
    latePrior X (clOf stmt d) h = last d := by
  obtain ⟨key,value⟩ := post_read e.run g e.len
  have cut := cut_eq ((post_add _ _ _).trans g) e.len
  have act : input .middle X (middle d) (groupSeg a w).query t =
      exactInput (BEEP.projected d.u.mid (midWeight d.weight d.u.first d.u.d)) d.u.e := by
    rw [middle,e.exact,← ok.blocks.mid.2.2.1,mid_project]
  have high : highAt .last (t.drop 3) = d.u.e.high := e.seed.highEq
  have samples : samplesAt (t.drop 3) (seedIndex .last) = d.u.k.next.2 := e.seed.samples
  simp only [latePrior,mid,cut,key,value,act,high,samples,transferLate_eq ok]
theorem decode_chain {x y : Cursor} (ok : d.Valid template vk stmt pi)
    (safe : Safe X (polynomials X) base L)
    (read : Success L (takeBytes 48) (initialCursor d.o d.z.st) d.u.answers a)
    (run : Success L (group 4) a d.v.eq.lambda w)
    (p₀ : d.u.d.Played L .first (init stmt d) d.u.j d.a w x)
    (p₁ : d.u.e.Played L .middle d.u.j d.u.k d.b x y) :
    (∃ h, Decoded vk stmt template d X .first h w.st) ∧
    (∃ h, Decoded vk stmt template d X .middle h x.st) ∧
    (∃ h, Decoded vk stmt template d X .last h y.st) := by
  obtain ⟨u,root,start,len,empty⟩ := source ok safe.clean read run
  obtain ⟨a,t,n,fromStart,e⟩ := played (by decide) (safe.consistent .first) p₀ start len empty
  obtain ⟨next,nlen,nempty⟩ := e.next (by decide)
  obtain ⟨b,h,m,fromMiddle,f⟩ := played (by decide) (safe.consistent .middle) p₁ next nlen nempty
  obtain ⟨finish,flen,_⟩ := f.next (by decide)
  have g := fromStart.trans (post_add t a x)
  have z := fromMiddle.trans (post_add h b y)
  refine ⟨⟨u,root.fits,?_,len,start⟩,⟨post t a x,?_,?_,nlen,next⟩,⟨post h b y,?_,?_,flen,finish⟩⟩
  · intro j k add
    simp only [decoded,expected,prior,beq_self_eq_true,ite_true,ite_eq_right (by decide : ¬ (Layer.first == Layer.last) = true),root.first add]
  · intro q j k pre tail d add
    exact root.fits (g.trans add)
  · intro j k add
    rw [decoded,expected,ite_eq_right (by decide : ¬ (Layer.middle == Layer.last) = true)]
    exact middle_eq ok e (root.first (g.trans add)) add
  · intro q j k pre tail d add
    exact root.fits (g.trans (z.trans add))
  · intro j k add
    rw [decoded,expected,beq_self_eq_true,ite_eq_left rfl]
    exact latePrior_eq ok f (middle_eq ok e (root.first (g.trans (z.trans add))) (z.trans add)) add
end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
end
end
