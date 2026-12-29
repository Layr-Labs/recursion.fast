import ColumnTerminal
import ColumnWire
import PackedBundle0339

/-! ## Reader -/

section
namespace Packed674.Columns14.Reader
open RecursionFast Lvm Packed674.Wire
set_option autoImplicit false

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def draws (l : Layer) := if l == .first then 16 else l.draws

/-- Four positions from the winning ticket and six from each further digest. -/
def draw (l : Layer) (st : Digest) (nonce : ByteArray) : OProg (Option (List Nat × Digest)) :=
  if l != .first then l.draw st nonce
  else if nonce.size = 8 then
    .query (ByteArray.mk st.toArray ++ nonce) fun d =>
      let a := ByteArray.mk d.toArray
      if Layer.little a 16 8 < 267764471396 then
        let first := a.extract 0 16 ++ a.extract 24 32
        (Layer.first.expand 2 d (Layer.first.positions first 4)).bind fun r => .ret (some r)
      else .ret none
  else .ret none

def row14 (c : Cursor) : Option (ByteArray × Cursor) := do
  guard (c.k + 256 ≤ c.pi.size)
  let row := c.pi.extract c.k (c.k+256)
  guard (row.extract 224 256 == ByteArray.mk (Array.replicate 32 0))
  return (row,{ c with k := c.k+256, pending := c.pending ++ row })

def firstRows (root : Digest) (cs : Array (FE2 × FE2)) (start : Nat) :
    List Nat → Layer.Live → Array Sample → Cursor →
      OProg (Option (Nat × Array Sample) × Cursor)
  | [], live, rows, c =>
    (Layer.first.ascend root c.pi (16*23+1) live c.path).bind fun result =>
      match result with
      | none => .ret (none,c)
      | some stop => .ret (some (c.k-start,rows),{ c with path := stop })
  | p::ps, live, rows, c =>
    if p < Layer.first.count then
      (Layer.first.point p).bind fun x =>
        match row14 c with
        | none => .ret (none,c)
        | some (row,c') =>
          .query (row.extract 0 224 ++ Layer.first.header (Layer.first.leaf p)) fun d =>
            match Layer.insert (Layer.first.leaf p) d live with
            | none => .ret (none,c')
            | some xs => firstRows root cs start ps xs (collect .first cs x row rows) c'
    else .ret (none,c)

def authenticate14 (l : Layer) (root : Digest) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : Read (Nat × Array Sample) := do
  if l != .first then return ← authenticate l root cs poly
  let _ ← advance
  let nonce ← takeBytes 8 false
  let some (ps,h) ← oracle (draw l (← get).st nonce) | failure
  guard (ps.length = 16)
  modify fun c => { c with st := h }
  let start := (← get).k
  (show Read (Nat × Array Sample) from firstRows root cs start ps [] #[])

structure PartialOpening where
  next : Digest × Array Sample
  target : FE2
  alphas : Array FE2
  terms : Array Term

def start (initial : Digest × Array Sample) (target : FE2) (answers : ByteArray)
    (lambda : FE2) : PartialOpening :=
  ⟨initial,initialTarget target (Array.ofFn fun i : Fin 3 => readE answers (16*i.val)) lambda,#[],#[]⟩

def advanceClaim (l : Layer) (s : PartialOpening) (cs : Array (FE2 × FE2))
    (ss : Array Sample) (y : FE2) (high : ByteArray) (next : Digest × Array Sample)
    (rows : Array Sample) (r : FE2) : PartialOpening :=
  let tail := Array.ofFn fun i : Fin 4 => readE high (16*i.val)
  let out := mix (if l == .first then 8 else 4) r tail y s.terms (ss++rows).toList
  ⟨next,out.1,s.alphas ++ cs.map Prod.fst,out.2.1⟩

def early (l : Layer) (s : PartialOpening) : Read PartialOpening := do
  let (cs,ss,y) ← folds l s.next.2 s.target
  let high ← takeBytes 64
  guard (highBlock high 0)
  let next ← seed (if l == .first then .middle else .last)
  let (_,rows) ← authenticate14 l s.next.1 cs #[]
  let r ← group (9+draws l)
  return advanceClaim l s cs ss y high next rows r

def tailPoly (high : ByteArray) :=
  terminalPad (Array.ofFn fun i : Fin 101 => readE high (16*i.val)) 101

def equation (s : PartialOpening) (lambda : FE2) (cs : Array (FE2 × FE2))
    (y : FE2) (poly : Array FE2) : Equation :=
  let alphas := s.alphas ++ cs.map Prod.fst
  let low := terminalPad poly 97
  let required := s.terms.foldl (fun t term => t + term.final alphas low) y
  ⟨lambda,alphas,low.extract 0 128,required⟩

/-- All 101 coefficients enter the final tests. Only the first 97 enter the projection. -/
def last (base : Nat) (lambda : FE2) (s : PartialOpening) : Read Equation := do
  let (cs,ss,y) ← folds .last s.next.2 s.target
  let high ← takeBytes 1616
  guard (highBlock high 1552)
  let poly := tailPoly high
  guard (ss.all (fun sample => terminalCheck sample poly))
  let _ ← authenticate14 .last s.next.1 cs poly
  let c ← get
  guard (c.k = base+13768 ∧ c.path = c.pi.size)
  return equation s lambda cs y poly

def opening14 (base : Nat) (target : FE2) (initial : Digest × Array Sample) :
    Read Equation := do
  let answers ← takeBytes 48
  let lambda ← group 4
  let a ← early .first (start initial target answers lambda)
  let b ← early .middle a
  last base lambda b

end Packed674.Columns14.Reader

end

/-! ## Paths -/

section
namespace Packed674.Columns14.Reader
open RecursionFast Lvm Packed674.Wire
set_option autoImplicit false

def expand14 (payload : ByteArray) :=
  payload ++ ByteArray.mk (Array.replicate 32 0)

def Valid14 (row : ByteArray) :=
  row.size = 256 ∧ expand14 (row.extract 0 224) = row

theorem row14_valid {c next : Cursor} {row : ByteArray}
    (h : row14 c = some (row,next)) : Valid14 row := by
  simp [row14,guard] at h
  split at h <;> simp_all
  split at h <;> simp_all
  obtain ⟨rfl,rfl⟩ := h
  rename_i size zeros
  have n : (c.pi.extract c.k (c.k+256)).size = 256 := by
    rw [ByteArray.size_extract]; omega
  refine ⟨n,?_⟩
  rw [expand14,← zeros,ByteArray.extract_append_extract, Nat.min_eq_left (by decide), Nat.max_eq_right (by decide)]
  exact (congrArg (fun m => (c.pi.extract c.k (c.k+256)).extract 0 m) n.symm).trans ByteArray.extract_zero_size

theorem recover14 {row : ByteArray} (h : Valid14 row) (p : Nat) :
    expand14 ((row.extract 0 224 ++ Layer.first.header (Layer.first.leaf p)).extract 0 224) =
      row := by
  have n : (row.extract 0 224).size = 224 := by
    rw [ByteArray.size_extract,h.1]; decide
  rw [ByteArray.extract_append_eq_left n.symm,h.2]

def Opened14 (root : Digest) (L : Log) (p : Nat) (row : ByteArray) :=
  p < Layer.first.count ∧ Valid14 row ∧
  ∃ d, (row.extract 0 224 ++ Layer.first.header (Layer.first.leaf p),d) ∈ L ∧
    Layer.first.Linked root L (Layer.first.leaf p) d

inductive Evidence14 (root : Digest) (L : Log) (cs : Array (FE2 × FE2)) :
    List Nat → Cursor → Array Sample → Array Sample → Prop
  | done {c rows} : Evidence14 root L cs [] c rows rows
  | step {p ps c rows out x row c'} :
      (Layer.first.point p).runLog L = some x →
      row14 c = some (row,c') →
      Opened14 root L p row →
      Evidence14 root L cs ps c' (collect .first cs x row rows) out →
      Evidence14 root L cs (p::ps) c rows out

theorem firstRows_valid {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {start size : Nat} {ps : List Nat} {live : Layer.Live}
    {rows out : Array Sample} {c c' : Cursor}
    (e : (firstRows root cs start ps live rows c).runLog L = some (some (size,out),c')) :
    Layer.first.Valid root L live ∧ Evidence14 root L cs ps c rows out := by
  induction ps generalizing live rows c with
  | nil =>
    rw [firstRows] at e
    obtain ⟨res,he,hr⟩ := bind_inv e
    cases res with
    | none => simp [OProg.runLog] at hr
    | some k =>
      simp [OProg.runLog] at hr
      exact ⟨Layer.ascend_valid he, by rw [← hr.1.2]; exact .done⟩
  | cons p ps ih =>
    rw [firstRows] at e
    split at e
    · next hp =>
      obtain ⟨x,hx,hr⟩ := bind_inv e
      split at hr
      · simp [OProg.runLog] at hr
      next row cur hrow =>
        obtain ⟨d,hd,hs⟩ := Layer.query_inv hr
        split at hs
        · simp [OProg.runLog] at hs
        next ys hy =>
          obtain ⟨v,ev⟩ := ih hs
          obtain ⟨hl,vl⟩ := Layer.insert_valid hy v
          exact ⟨vl,.step hx hrow ⟨hp,row14_valid hrow,d,hd,hl⟩ ev⟩
    · simp [OProg.runLog] at e

end Packed674.Columns14.Reader

end

/-! ## Receipt -/

section
namespace Packed674.Columns14.Reader
open RecursionFast Lvm Packed674.Wire
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

variable {L : Log} {c t : Cursor}

theorem guard_ok {p : Prop} [Decidable p] {x : Unit}
    (h : Success L (guard p) c x t) : p ∧ t = c := by
  unfold guard at h
  split at h
  next hp => exact ⟨hp,(pure_ok h).2⟩
  next => cases h

theorem cursor_ok {x : Cursor} (h : Success L get c x t) : x = c ∧ t = c := by
  change some (some c,c) = some (some x,t) at h
  cases h
  exact ⟨rfl,rfl⟩

def EarlyTrace (L : Log) (l : Layer) (s : PartialOpening) (c : Cursor)
    (z : PartialOpening) (t : Cursor) : Prop :=
  ∃ cs ss y u high v next w bytes rows a r,
    Success L (folds l s.next.2 s.target) c (cs,ss,y) u ∧
    Success L (takeBytes 64) u high v ∧ highBlock high 0 = true ∧
    Success L (seed (if l == .first then .middle else .last)) v next w ∧
    Success L (authenticate14 l s.next.1 cs #[]) w (bytes,rows) a ∧
    Success L (group (9+draws l)) a r t ∧ z = advanceClaim l s cs ss y high next rows r

theorem early_trace {l : Layer} {s z : PartialOpening}
    (h : Success L (early l s) c z t) : EarlyTrace L l s c z t := by
  unfold early at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨high,v,read,h⟩ := success_bind h
  obtain ⟨_,vg,test,h⟩ := success_bind h
  obtain ⟨nonzero,hvg⟩ := guard_ok test
  subst vg
  obtain ⟨next,w,seeded,h⟩ := success_bind h
  obtain ⟨⟨bytes,rows⟩,a,auth,h⟩ := success_bind h
  obtain ⟨r,wr,grouped,h⟩ := success_bind h
  obtain ⟨out,ht⟩ := pure_ok h
  subst t
  exact ⟨cs,ss,y,u,high,v,next,w,bytes,rows,a,r,fold,read,nonzero,seeded,auth,grouped,out⟩

def LastTrace (L : Log) (base : Nat) (lambda : FE2) (s : PartialOpening) (c : Cursor)
    (eq : Equation) (t : Cursor) : Prop :=
  ∃ cs ss y u high v out,
    Success L (folds .last s.next.2 s.target) c (cs,ss,y) u ∧
    Success L (takeBytes 1616) u high v ∧ highBlock high 1552 = true ∧
    (∀ a ∈ ss, terminalCheck a (tailPoly high) = true) ∧
    Success L (authenticate14 .last s.next.1 cs (tailPoly high)) v out t ∧
    t.k = base+13768 ∧ t.path = t.pi.size ∧ eq = equation s lambda cs y (tailPoly high)

theorem last_trace {base : Nat} {lambda : FE2} {s : PartialOpening} {eq : Equation}
    (h : Success L (last base lambda s) c eq t) : LastTrace L base lambda s c eq t := by
  unfold last at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨high,v,read,h⟩ := success_bind h
  obtain ⟨_,vg,test,h⟩ := success_bind h
  obtain ⟨nonzero,hvg⟩ := guard_ok test
  subst vg
  obtain ⟨_,vc,check,h⟩ := success_bind h
  obtain ⟨checks,hvc⟩ := guard_ok check
  subst vc
  obtain ⟨out,w,auth,h⟩ := success_bind h
  obtain ⟨cur,wg,got,h⟩ := success_bind h
  obtain ⟨hc,hw⟩ := cursor_ok got
  subst cur wg
  obtain ⟨_,we,endCheck,h⟩ := success_bind h
  obtain ⟨⟨k,path⟩,he⟩ := guard_ok endCheck
  subst we
  obtain ⟨result,ht⟩ := pure_ok h
  subst t
  refine ⟨cs,ss,y,u,high,v,out,fold,read,nonzero,?_,auth,k,path,result⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
  exact Array.all_eq_true.mp checks i hi

def OpeningTrace (L : Log) (base : Nat) (target : FE2) (initial : Digest × Array Sample)
    (c : Cursor) (eq : Equation) (t : Cursor) : Prop :=
    ∃ answers u lambda v a w b z,
      Success L (takeBytes 48) c answers u ∧ Success L (group 4) u lambda v ∧
      EarlyTrace L .first (start initial target answers lambda) v a w ∧
      EarlyTrace L .middle a w b z ∧ LastTrace L base lambda b z eq t

theorem opening_trace {base : Nat} {target : FE2} {initial : Digest × Array Sample}
    {eq : Equation} (h : Success L (opening14 base target initial) c eq t) :
    OpeningTrace L base target initial c eq t := by
  unfold opening14 at h
  obtain ⟨answers,u,read,h⟩ := success_bind h
  obtain ⟨lambda,v,grouped,h⟩ := success_bind h
  obtain ⟨a,w,first,h⟩ := success_bind h
  obtain ⟨b,z,middle,last⟩ := success_bind h
  exact ⟨answers,u,lambda,v,a,w,b,z,read,grouped,early_trace first,early_trace middle,last_trace last⟩

end Packed674.Columns14.Reader

end
