import OpeningTrace76RowsTrack
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Packed674 Packed674.Wire Columns14.Reader BEEP
open LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (Dispatch frozenPrefix interleaved)
open Machine.Chain (samplesAt)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
def degree : Layer → Nat | .first => 24837 | .middle => 1555 | .last => 100
def index : Layer → Fin 3 | .first => 0 | .middle => 1 | .last => 2
def message (x : Coordinates) (l : Layer) (pre : Log) (root : Digest)
    (samples : Array Sample) : Tup E2 4 :=
  Domain.select (x l) (Auth.data l pre root) (degree l) (Draw.agreement l) samples.toList
def earlyPoly (x : Coordinates) (l : Layer) (pre : Log) (initial : Digest × Array Sample)
    (high : ByteArray) : E2[X] :=
  let k := nextLayer l
  let T := message x k pre initial.1 initial.2
  Columns14.full (if l == .first then 8 else 4) (interleaved (index k) T) (highFour high)
def polynomials (x : Coordinates) : DrawPoly := fun l pre t =>
  if l == .last then terminalPoly (terminalAt t)
  else
    let k := nextLayer l
    let root := rootAt k t
    earlyPoly x l (frozenPrefix pre root) (root,samplesAt t (seedIndex k)) (highAt k t)
variable {L t : Log} {l : Layer} {cs : Pairs} {c : Cursor} {root : Digest}
    {x : Coordinates} {base : Dispatch} {j i : Fin L.length} {high : ByteArray}
    {initial : Digest × Array Sample}
theorem DrawAt.root_entry {poly : Array FE2} {out : Nat × Array Sample} {w : Cursor}
    (h : DrawAt L l root cs c t) (auth : Openings L l root cs poly c out w)
    (clean : ¬FullBad L) : ∃ j, RootEntry l L root j := by
  obtain ⟨q,d,slot,_,win⟩ := h.slot.placed
  obtain ⟨a,ha,eq⟩ := List.mem_iff_getElem.mp (h.hist.sub _ slot.mem)
  obtain ⟨j,e,_⟩ := auth.root_entry (i := ⟨a,ha⟩) (by dsimp only; rw [eq]; exact win) clean
  exact ⟨j,e⟩
theorem DrawAt.early (h : DrawAt L l root cs c t) (ok : Safe x (polynomials x) base L)
    (ne : l ≠ .last) (atRoot : L[j.val].2 = root)
    (view : SeedView (nextLayer l) t high initial) (next : L[i.val].2 = initial.1) :
    Bound l L root cs (x l) (earlyPoly x l (L.take (i.val+1)) initial high) (j.val+1) c := by
  refine h.bound ok atRoot ?_
  intro pre a tail log
  have before := (view.slot.before h.hist ok.clean log next).1
  have frozen := (root_prefix ok.clean next log before).1
  simp only [polynomials,ite_eq_right (show ¬(l == .last) = true by simp [ne]),
    view.slot.rootAt_eq,frozen,view.samples,view.highEq,Prod.mk.eta]
theorem DrawAt.terminal {poly : Array FE2} (h : DrawAt L .last root cs c t)
    (ok : Safe x (polynomials x) base L) (atRoot : L[j.val].2 = root)
    (fixed : terminalAt t = poly) :
    Bound .last L root cs (x .last) (terminalPoly poly) (j.val+1) c := by
  refine h.bound ok atRoot ?_
  intro pre a tail log
  simp only [polynomials,beq_self_eq_true,ite_true,fixed]
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP Route
open _root_.Trial.Entry.Opening.Trace.Auth
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
def Covered (X : Coordinates) (L : Log) (l : Layer) (s z : PartialOpening) (cs : Pairs)
    (j i : Fin L.length) :=
  ∃ ss y high out size e a r, z = advanceClaim l s cs ss y high z.next out r ∧
    Openings L l s.next.1 cs #[] e (size,out) a ∧
    Bound l L s.next.1 cs (X l) (earlyPoly X l (L.take (i.val+1)) z.next high) (j.val+1) e
theorem Route.Switch.root_entry {L : Log} {l : Layer} {s z : PartialOpening} {cs : Pairs}
    (h : Switch L l s z cs) (clean : ¬Lvm.FS.FullBad L) : ∃ j, RootEntry l L s.next.1 j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,auth,draw,_⟩ := h
  exact draw.root_entry auth clean
theorem Route.Switch.covered {X : Coordinates} {base : Machine.Dispatch}
    {L : Log} {l : Layer} {s z : PartialOpening} {cs : Pairs} {j i : Fin L.length}
    (h : Switch L l s z cs) (ok : Safe X (polynomials X) base L) (ne : l ≠ .last)
    (before : L[j.val].2 = s.next.1) (next : L[i.val].2 = z.next.1) :
    Covered X L l s z cs j i := by
  obtain ⟨ss,y,high,out,size,e,a,r,_,eq,auth,draw,view⟩ := h
  exact ⟨ss,y,high,out,size,e,a,r,eq,auth,draw.early ok ne before view next⟩
theorem Run.covered {L : Log} {target : FE2} {o : Transport.Opening} {f : ByteArray} {z : Lvm6.V.NS}
    {v : Pending} {c : Cursor} {a b : Pairs} {tag : Digest} {check : Equation → Bool}
    {p : PrefixData} {s : Initial.Data} {stmt : Digest} {pi : Proof}
    {X : Coordinates} {base : Machine.Dispatch}
    (hp : Initial.recover stmt pi L = some (p,s))
    (tr : Grid.Trace L f (Transcript.start s) z (Columns14.Internal.schedule.flatMap Grid.atoms))
    (run : Run L target (s.cap,s.samples) (initialCursor o z.st) v c a b)
    (lenHigh : v.high.size = 1616) (logged : (digestBytes c.st ++ v.high,tag) ∈ L)
    (last : (Opening.rows v c tag check).runLog L = some true)
    (ok : Safe X (polynomials X) base L) :
    ∃ answers u w j x k y result stop i₀ i₁ i₂,
      Success L (takeBytes 48) (initialCursor o z.st) answers u ∧ Success L (group 4) u v.eq.lambda w ∧
      Early L .first (start (s.cap,s.samples) target answers v.eq.lambda) w j x a ∧
      Early L .middle j x k y b ∧ Last L v.eq.lambda k y v c ∧
      RootEntry .first L s.cap i₀ ∧ RootEntry .middle L j.next.1 i₁ ∧ RootEntry .last L k.next.1 i₂ ∧
      Covered X L .first (start (s.cap,s.samples) target answers v.eq.lambda) j a i₀ i₁ ∧
      Covered X L .middle j k b i₁ i₂ ∧
      Openings L .last k.next.1 v.cs (tailPoly v.high) {c with st := tag,pending := .empty}
        result stop ∧
      Bound .last L k.next.1 v.cs (X .last) (terminalPoly (tailPoly v.high))
        (i₂.val+1) {c with st := tag,pending := .empty} ∧
      1043 ≤ (matchedSites .last (L.take (i₂.val+1)) k.next.1 (X .last) v.cs
        (terminalPoly (tailPoly v.high))).card := by
  obtain ⟨answers,u,w,j,x,k,y,result,stop,t,ha,hg,hf,hm,hr,first,middle,auth,draw,poly⟩ :=
    run.staged hp tr lenHigh logged last
  obtain ⟨i₀,r₀⟩ := first.root_entry ok.clean
  obtain ⟨i₁,r₁⟩ := middle.root_entry ok.clean
  obtain ⟨i₂,r₂⟩ := draw.root_entry auth ok.clean
  have bound := draw.terminal ok r₂.atRoot poly
  refine ⟨answers,u,w,j,x,k,y,result,stop,i₀,i₁,i₂,ha,hg,hf,hm,hr,r₀,r₁,r₂,
    first.covered ok (by decide) r₀.atRoot r₁.atRoot,
    middle.covered ok (by decide) r₁.atRoot r₂.atRoot,auth,bound,?_⟩
  exact bound.enough auth (fun ne => (ne rfl).elim) (fun _ z =>
    eval132_spec z _ (by simp [tailPoly,Columns14.terminalPad]))
end
end Trial.Entry.Opening.Trace
end
