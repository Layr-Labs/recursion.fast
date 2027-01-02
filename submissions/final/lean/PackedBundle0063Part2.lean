import PackedBundle0037
section ScopeLvmLoopIR
namespace Lvm.Loop
inductive Ty where
  | K
  | E
  deriving DecidableEq, Repr, Inhabited
def Ty.limbs : Ty → Nat
  | .K => 1
  | .E => 3
def dot : List Nat → List Nat → Nat
  | s :: ss, j :: js => s * j + dot ss js
  | _, _ => 0
structure Addr where
  ty : Ty
  base : Nat
  strides : List Nat
  deriving DecidableEq, Repr, Inhabited
def Addr.at (a : Addr) (j : List Nat) : Nat := a.base + dot a.strides j
inductive E2Fn where
  | mul
  | lin (k k₀ k₁ : FK)
  deriving DecidableEq, Repr
def E2Fn.arity : E2Fn → Nat
  | .mul => 6
  | .lin .. => 4
def E2Fn.opd (a : Nat → FK) (o : Nat) : FE2 := ⟨a (2 * o), a (2 * o + 1)⟩
def E2Fn.val (f : E2Fn) (a : Nat → FK) : FE2 :=
  match f with
  | .mul => E2Fn.opd a 0 * E2Fn.opd a 1 + E2Fn.opd a 2
  | .lin k k₀ k₁ => E2Fn.opd a 0 + FE2.ofK k * E2Fn.opd a 1 + ⟨k₀, k₁⟩
inductive Op where
  | muladd
  | lin (k k' : FK)
  | assert0
  | loadE
  | fixmul
  | readd (lo m : Nat)
  | e2 (f : E2Fn) (h : Bool)
  deriving DecidableEq, Repr
structure Row where
  op : Op
  ty : Ty
  args : List Addr
  deriving DecidableEq, Repr
instance : Inhabited Row := ⟨⟨.assert0, .K, []⟩⟩
def Row.writes (r : Row) : Option Ty :=
  match r.op with
  | .assert0 => none
  | _ => some r.ty
def Row.w (τ : Ty) (r : Row) : Nat := if r.writes = some τ then 1 else 0
structure Block where
  dims : List Nat
  tpl : List Row
  deriving DecidableEq, Repr
instance : Inhabited Block := ⟨⟨[], []⟩⟩
structure Program where
  nInK : Nat
  nInE : Nat
  blocks : List Block
  glue : List Nat
  deriving Repr
namespace Block
variable (B : Block)
def lsize : Nat := B.dims.sum
def size : Nat := 2 ^ B.lsize
def tw (τ : Ty) : Nat := (B.tpl.map (Row.w τ)).sum
def rank (τ : Ty) (t : Nat) : Nat := ((B.tpl.take t).map (Row.w τ)).sum
end Block
def unflat : List Nat → Nat → List Nat
  | [], _ => []
  | d :: ds, n => n % 2 ^ d :: unflat ds (n / 2 ^ d)
def flat : List Nat → List Nat → Nat
  | d :: ds, j :: js => j + 2 ^ d * flat ds js
  | _, _ => 0
namespace Program
variable (Q : Program)
def nIn : Ty → Nat
  | .K => Q.nInK
  | .E => Q.nInE
def blk (b : Nat) : Block := Q.blocks.getD b default
def start (τ : Ty) (b : Nat) : Nat :=
  Q.nIn τ + ((Q.blocks.take b).map fun B => B.tw τ * B.size).sum
def cells (τ : Ty) : Nat := Q.start τ Q.blocks.length
end Program
structure Inst where
  blk : Nat
  jf : Nat
  j : List Nat
  t : Nat
  row : Row
  ck : Nat
  ce : Nat
  deriving Repr
def Inst.clock (i : Inst) : Ty → Nat
  | .K => i.ck
  | .E => i.ce
def tplInsts (b jf : Nat) (j : List Nat) : Nat → Nat → Nat → List Row → List Inst
  | _, _, _, [] => []
  | t, k, e, r :: rs => ⟨b, jf, j, t, r, k, e⟩ :: tplInsts b jf j (t + 1) (k + r.w .K) (e + r.w .E) rs
namespace Program
variable (Q : Program)
def blockInsts (b : Nat) (B : Block) : List Inst :=
  (List.range B.size).flatMap fun jf =>
    tplInsts b jf (unflat B.dims jf) 0 (Q.start .K b + B.tw .K * jf) (Q.start .E b + B.tw .E * jf)
      B.tpl
def insts : List Inst := (List.range Q.blocks.length).flatMap fun b => Q.blockInsts b (Q.blk b)
def inst (b jf t : Nat) : Inst :=
  let B := Q.blk b
  ⟨b, jf, unflat B.dims jf, t, B.tpl.getD t default,
    Q.start .K b + B.tw .K * jf + B.rank .K t, Q.start .E b + B.tw .E * jf + B.rank .E t⟩
end Program
inductive Kind where
  | muladd
  | lin
  | assert0
  | loadE
  | fixmul
  | readd
  | e2mul (h : Bool)
  | e2lin (h : Bool)
  deriving DecidableEq, Repr, Inhabited
def Op.kind : Op → Kind
  | .muladd => .muladd
  | .lin .. => .lin
  | .assert0 => .assert0
  | .loadE => .loadE
  | .fixmul => .fixmul
  | .readd .. => .readd
  | .e2 .mul h => .e2mul h
  | .e2 (.lin ..) h => .e2lin h
structure Shape where
  kind : Kind
  ty : Ty
  args : List Ty
  deriving DecidableEq, Repr, Inhabited
def Row.shape (r : Row) : Shape :=
  ⟨r.op.kind, if r.op.kind = .assert0 then .K else r.ty, r.args.map (·.ty)⟩
def Shape.writes (σ : Shape) : Bool := σ.kind != .assert0
inductive FCol where
  | res
  | arg (o : Nat)
  | k
  | k'
  | F
  deriving DecidableEq, Repr, Inhabited
def Shape.fcols (σ : Shape) : List FCol :=
  (if σ.writes then [.res] else []) ++ (List.range σ.args.length).map .arg ++
    (if σ.kind = .lin ∨ σ.kind = .e2lin false ∨ σ.kind = .e2lin true then [.k, .k'] else []) ++
    (if σ.kind = .fixmul then [.F] else [])
structure Piece where
  blk : Nat
  shape : Shape
  a : Nat
  ts : List Nat
  deriving DecidableEq, Repr, Inhabited
def bitsUp : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, k, n => (if n % 2 = 1 then [k] else []) ++ bitsUp f (k + 1) (n / 2)
def binParts (n : Nat) : List Nat := (bitsUp (n + 1) 0 n).reverse
def nub {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (nub xs).filter (fun y => decide (y ≠ x))
def chunks : List Nat → List Nat → List (Nat × List Nat)
  | [], _ => []
  | a :: as, l => (a, l.take (2 ^ a)) :: chunks as (l.drop (2 ^ a))
namespace Block
variable (B : Block)
def rowsOf (σ : Shape) : List Nat :=
  (List.range B.tpl.length).filter fun t => (B.tpl.getD t default).shape = σ
def shapes : List Shape := nub (B.tpl.map Row.shape)
def pieces (b : Nat) : List Piece :=
  B.shapes.flatMap fun σ =>
    (chunks (binParts (B.rowsOf σ).length) (B.rowsOf σ)).map fun (a, ts) => ⟨b, σ, a, ts⟩
end Block
namespace Program
variable (Q : Program)
def pieces : List Piece := (List.range Q.blocks.length).flatMap fun b => (Q.blk b).pieces b
def height (p : Piece) : Nat := p.a + (Q.blk p.blk).lsize
def pinst (p : Piece) (x : Nat) : Inst :=
  let B := Q.blk p.blk
  Q.inst p.blk (x % B.size) (p.ts.getD (x / B.size) 0)
def fvalBasic (p : Piece) (c : FCol) (x : Nat) : FK :=
  let i := Q.pinst p x
  match c with
  | .res => FK.x ^ i.clock i.row.ty
  | .arg o => FK.x ^ ((i.row.args.getD o default).at i.j)
  | .k => match i.row.op with
    | .lin k _ => k
    | .e2 (.lin k _ _) _ => k
    | _ => 0
  | .k' => match i.row.op with
    | .lin _ k' => k'
    | .e2 (.lin _ k₀ k₁) h => if h then k₁ else k₀
    | _ => 0
  | .F => 0
def glueCols : List (Piece × FCol) :=
  (Q.pieces.filter fun p => Q.glue.contains p.blk).flatMap fun p =>
    (p.shape.fcols.filter (· != .F)).map fun c => (p, c)
def fixMat (j : List Nat) : FK :=
  match Q.glueCols[j.getD 0 0]? with
  | some (p, c) => if j.getD 1 0 < 2 ^ Q.height p then Q.fvalBasic p c (j.getD 1 0) else 0
  | none => 0
def fval (p : Piece) (c : FCol) (x : Nat) : FK :=
  match c with
  | .F => Q.fixMat (Q.pinst p x).j
  | c => Q.fvalBasic p c x
end Program
def maxExcess : List Nat → List Nat → Nat → Nat
  | s :: ss, d :: ds, w => (s - w) * (2 ^ d - 1) + maxExcess ss ds (w * 2 ^ d)
  | _, _, _ => 0
def Row.typeOk (r : Row) : Bool :=
  let ts := r.args.map (·.ty)
  match r.op with
  | .muladd => ts.length == 3 && (r.ty == .E || ts.all (· == .K))
  | .lin .. => ts.length == 2 && (r.ty == .E || ts.all (· == .K))
  | .assert0 => ts.length == 2
  | .loadE => ts == [.K, .K, .K] && r.ty == .E
  | .fixmul => ts.length == 2 && (r.ty == .E || ts.all (· == .K))
  | .readd .. => ts == [.K]
  | .e2 f _ => ts.length == f.arity && ts.all (· == .K) && r.ty == .K
namespace Program
variable (Q : Program)
def rowOk (b : Nat) (B : Block) (t : Nat) (r : Row) : Bool :=
  r.typeOk &&
  r.args.all (fun a => decide (a.base + maxExcess a.strides B.dims (B.tw a.ty) <
    Q.start a.ty b + B.rank a.ty t)) &&
  match r.op with
  | .readd lo m => decide (lo + 2 ^ m ≤ Q.start r.ty b + B.rank r.ty t)
  | _ => true
def wf : Bool :=
  (List.range Q.blocks.length).all fun b =>
    (List.range (Q.blk b).tpl.length).all fun t => Q.rowOk b (Q.blk b) t ((Q.blk b).tpl.getD t default)
end Program
def Op.twin? : Op → Option Op
  | .e2 f false => some (.e2 f true)
  | _ => none
def Op.isHi : Op → Bool
  | .e2 _ true => true
  | _ => false
def twinsTpl : List Row → Bool
  | [] => true
  | [r] => r.op.twin?.isNone && !r.op.isHi
  | r :: r' :: rs =>
    match r.op.twin? with
    | some o => r'.op == o && r'.args == r.args && r'.ty == r.ty && twinsTpl rs
    | none => !r.op.isHi && twinsTpl (r' :: rs)
def Program.twinsOk (Q : Program) : Bool := Q.blocks.all fun B => twinsTpl B.tpl
namespace St
end St
namespace Program
variable (Q : Program)
end Program
end Lvm.Loop
end ScopeLvmLoopIR
section ScopeLvmLoopTable
namespace Lvm.Loop
inductive Var where
  | res (l : Nat)
  | fin
  | arg (o l : Nat)
  | cnt (o : Nat)
  | dcnt
  | fix (c : FCol)
  deriving DecidableEq, Repr, Inhabited
structure Mono where
  coef : FK
  vars : List Var
  deriving DecidableEq, Repr
abbrev Poly2 := List Mono
def Poly2.var (u : Var) : Poly2 := [⟨1, [u]⟩]
def Poly2.const (c : FK) : Poly2 := [⟨c, []⟩]
def red : Nat → List Nat
  | 0 => [0]
  | 1 => [1]
  | 2 => [2]
  | 3 => [0, 1]
  | 4 => [1, 2]
  | _ => []
def prodTerms (la lb l : Nat) : List (Nat × Nat) :=
  (List.range la).flatMap fun i =>
    (List.range lb).filterMap fun j => if l ∈ red (i + j) then some (i, j) else none
def prodPoly (u w : Nat → Var) (la lb l : Nat) : Poly2 :=
  (prodTerms la lb l).map fun (i, j) => ⟨1, [u i, w j]⟩
def limbPoly (u : Nat → Var) (n l : Nat) : Poly2 := if l < n then Poly2.var (u l) else []
def limbFix (c : FCol) (u : Nat → Var) (n l : Nat) : Poly2 :=
  if l < n then [⟨1, [.fix c, u l]⟩] else []
namespace Shape
variable (σ : Shape)
def argLimbs (o : Nat) : Nat := (σ.args.getD o .K).limbs
def constraints : List Poly2 :=
  let res (l : Nat) := Poly2.var (.res l)
  let A (o : Nat) : Nat → Var := Var.arg o
  match σ.kind with
  | .muladd => (List.range σ.ty.limbs).map fun l =>
      res l ++ prodPoly (A 0) (A 1) (σ.argLimbs 0) (σ.argLimbs 1) l ++ limbPoly (A 2) (σ.argLimbs 2) l
  | .lin => (List.range σ.ty.limbs).map fun l =>
      res l ++ limbPoly (A 0) (σ.argLimbs 0) l ++ limbFix .k (A 1) (σ.argLimbs 1) l ++
        (if l = 0 then Poly2.var (.fix .k') else [])
  | .assert0 =>
      (List.range (if σ.argLimbs 0 = 1 ∧ σ.argLimbs 1 = 1 then 1 else 3)).map fun l =>
        prodPoly (A 0) (A 1) (σ.argLimbs 0) (σ.argLimbs 1) l
  | .loadE => (List.range 3).map fun l => res l ++ Poly2.var (.arg l 0)
  | .fixmul => (List.range σ.ty.limbs).map fun l =>
      res l ++ limbFix .F (A 0) (σ.argLimbs 0) l ++ limbPoly (A 1) (σ.argLimbs 1) l
  | .readd => []
  | .e2mul false => [res 0 ++ [⟨1, [A 0 0, A 2 0]⟩, ⟨1, [A 1 0, A 3 0]⟩] ++ Poly2.var (A 4 0)]
  | .e2mul true =>
      [res 0 ++ [⟨1, [A 0 0, A 3 0]⟩, ⟨1, [A 1 0, A 2 0]⟩, ⟨FK.x, [A 1 0, A 3 0]⟩] ++ Poly2.var (A 5 0)]
  | .e2lin h =>
      [res 0 ++ Poly2.var (A (if h then 1 else 0) 0) ++ [⟨1, [.fix .k, A (if h then 3 else 2) 0]⟩] ++
        Poly2.var (.fix .k')]
def committed : List Var :=
  (if σ.writes then (List.range σ.ty.limbs).map .res ++ [.fin] else []) ++
    ((List.range σ.args.length).flatMap fun o =>
      (List.range (σ.argLimbs o)).map (.arg o) ++ [.cnt o]) ++
    (if σ.kind = .readd then [.dcnt] else [])
end Shape
def sep : Ty → FK
  | .K => FK.x ^ 3
  | .E => FK.x ^ 4
structure Flush where
  push : Bool
  sep : FK
  addr : Poly2
  cnt : Poly2
  val : List Poly2
namespace Shape
variable (σ : Shape)
def argVals (o : Nat) : List Poly2 := (List.range (σ.argLimbs o)).map fun l => Poly2.var (.arg o l)
def resVals : List Poly2 := (List.range σ.ty.limbs).map fun l => Poly2.var (.res l)
def readFlushes : List Flush :=
  ((List.range σ.args.length).map fun o =>
    ⟨false, sep (σ.args.getD o .K), Poly2.var (.fix (.arg o)), Poly2.var (.cnt o), σ.argVals o⟩) ++
  (if σ.kind = .readd then [⟨false, sep σ.ty, Poly2.var (.arg 0 0), Poly2.var .dcnt, σ.resVals⟩]
    else [])
def seedFlush : Flush := ⟨true, sep σ.ty, Poly2.var (.fix .res), Poly2.const 1, σ.resVals⟩
end Shape
namespace Program
variable (Q : Program)
end Program
def mle : List FE → (Nat → FE) → FE
  | [], f => f 0
  | r :: rs, f => (1 - r) * mle rs (fun x => f (2 * x)) + r * mle rs (fun x => f (2 * x + 1))
def eqW : List FE → Nat → FE
  | [], _ => 1
  | r :: rs, x => (if x % 2 = 1 then r else 1 - r) * eqW rs (x / 2)
def powEval : List FE → FK → FE
  | [], _ => 1
  | r :: rs, c => (1 - r + r * FE.ofK c) * powEval rs (c * c)
def boxEval : List Nat → List Nat → List FE → FE
  | d :: ds, s :: ss, r => powEval (r.take d) (FK.x ^ s) * boxEval ds ss (r.drop d)
  | _, _, _ => 1
def tplSum (r : List FE) (f : Nat → FE) : FE := mle r f
def scaledStrides : List Nat → Nat → List Nat
  | [], _ => []
  | d :: ds, w => w :: scaledStrides ds (w * 2 ^ d)
namespace Program
variable (Q : Program)
def colAffine (p : Piece) (c : FCol) (t : Nat) : Nat × List Nat :=
  let B := Q.blk p.blk
  let r := B.tpl.getD t default
  match c with
  | .res => (Q.start r.ty p.blk + B.rank r.ty t, scaledStrides B.dims (B.tw r.ty))
  | .arg o => ((r.args.getD o default).base, (r.args.getD o default).strides)
  | _ => (0, [])
def pieceEval (p : Piece) (c : FCol) (r : List FE) : FE :=
  let B := Q.blk p.blk
  let rJ := r.take B.lsize
  let rI := r.drop B.lsize
  match c with
  | .res | .arg _ => tplSum rI fun i =>
      let t := p.ts.getD i 0
      let (base, s) := Q.colAffine p c t
      FE.ofK (FK.x ^ base) * boxEval B.dims s rJ
  | .k | .k' => tplSum rI fun i => FE.ofK (Q.fvalBasic p c (B.size * i))
  | .F => 0
end Program
end Lvm.Loop
end ScopeLvmLoopTable
section ScopeLvmQBuild
set_option autoImplicit false
namespace Lvm.Loop.Build
open Lvm.Loop
structure Cell where
  ty : Ty
  n : Nat
  deriving DecidableEq, Repr, Inhabited
def Cell.addr (c : Cell) : Addr := ⟨c.ty, c.n, []⟩
abbrev kc (n : Nat) : Cell := ⟨.K, n⟩
structure Ptr where
  k : Nat
  e : Nat
  deriving DecidableEq, Repr, Inhabited
def Ptr.at (p : Ptr) : Ty → Nat
  | .K => p.k
  | .E => p.e
inductive Seg where
  | row (r : Row)
  | blk (B : Block)
  deriving Repr
def Seg.w (τ : Ty) : Seg → Nat
  | .row r => r.w τ
  | .blk B => B.tw τ * B.size
def writeCount (τ : Ty) : List Seg → Nat → Nat
  | [], n => n
  | .row r :: rest, n =>
    match r.op with
    | .assert0 => writeCount τ rest n
    | _ => writeCount τ rest (if τ = r.ty then n+1 else n)
  | .blk b :: rest, n => writeCount τ rest (n + b.tw τ * b.size)
def segsW (τ : Ty) (δ : List Seg) : Nat := writeCount τ δ 0
theorem segsW_eq_sum (τ : Ty) (δ : List Seg) : segsW τ δ = (δ.map (Seg.w τ)).sum := by
  suffices ∀ n, writeCount τ δ n = n + (δ.map (Seg.w τ)).sum by
    simpa only [segsW,Nat.zero_add] using this 0
  induction δ with
  | nil => intro n; rfl
  | cons s rest ih =>
    intro n
    rw [List.map_cons,List.sum_cons,← Nat.add_assoc]
    cases s with
    | blk b => exact ih _
    | row r =>
      rcases r with ⟨op,t,args⟩
      cases op <;> cases t <;> cases τ <;> rw [writeCount] <;> exact ih _
def Ptr.adv (p : Ptr) (δ : List Seg) : Ptr := ⟨p.k + segsW .K δ, p.e + segsW .E δ⟩
def BM (α : Type) : Type := Ptr → α × List Seg
@[inline] def BM.bind {α β : Type} (m : BM α) (f : α → BM β) : BM β := fun p =>
  let r := m p
  let r' := f r.1 (p.adv r.2)
  (r'.1, r.2 ++ r'.2)
instance : Monad BM where
  pure x := fun _ => (x, [])
  bind := BM.bind
def getPtr : BM Ptr := fun p => (p, [])
def emit (r : Row) : BM Unit := fun _ => ((), [.row r])
def rowRes (τ : Ty) (r : Row) : BM Cell := fun p => (⟨τ, p.at τ⟩, [.row r])
def seqAll {α : Type} : List (BM α) → BM (List α)
  | [] => pure []
  | m :: ms => do
    let x ← m
    let xs ← seqAll ms
    pure (x :: xs)
def forN {α : Type} (n : Nat) (f : Nat → BM α) : BM (List α) := seqAll ((List.range n).map f)
def jn : Ty → Ty → Ty
  | .K, .K => .K
  | _, _ => .E
def mulAdd (τ : Ty) (a b d : Cell) : BM Cell := rowRes τ ⟨.muladd, τ, [a.addr, b.addr, d.addr]⟩
def lin (τ : Ty) (k k' : FK) (a b : Cell) : BM Cell := rowRes τ ⟨.lin k k', τ, [a.addr, b.addr]⟩
def assert0 (a gate : Cell) : BM Unit := emit ⟨.assert0, .K, [a.addr, gate.addr]⟩
def mad (a b d : Cell) : BM Cell := mulAdd (jn (jn a.ty b.ty) d.ty) a b d
def add (a b : Cell) : BM Cell := lin (jn a.ty b.ty) 1 0 a b
def addK (a : Cell) (k' : FK) : BM Cell := lin a.ty 0 k' a a
def const (τ : Ty) (k' : FK) (x : Cell) : BM Cell := lin τ 1 k' x x
def assertEq (a b gate : Cell) : BM Unit := do
  let d ← add a b
  assert0 d gate
def assertEqK (a : Cell) (k' : FK) (gate : Cell) : BM Unit := do
  let d ← addK a k'
  assert0 d gate
def gpow (e : Nat) : FK := FK.x ^ e
inductive Opd where
  | abs (a : Addr)
  | cur (t : Nat)
  | prev (t : Nat)
  deriving Repr, Inhabited
def Cell.opd (c : Cell) : Opd := .abs c.addr
structure LRow where
  op : Op
  ty : Ty
  args : List Opd
  deriving Repr
instance : Inhabited LRow := ⟨⟨.assert0, .K, []⟩⟩
def LRow.w (τ : Ty) (r : LRow) : Nat := Row.w τ ⟨r.op, r.ty, []⟩
def ltw (τ : Ty) (tpl : List LRow) : Nat := (tpl.map (LRow.w τ)).sum
def lrank (τ : Ty) (tpl : List LRow) (t : Nat) : Nat := ((tpl.take t).map (LRow.w τ)).sum
def scaledStrides : List Nat → Nat → List Nat
  | [], _ => []
  | d :: ds, w => w :: scaledStrides ds (w * 2 ^ d)
def curAddr (p : Ptr) (dims : List Nat) (tpl : List LRow) (t : Nat) : Addr :=
  let τ := (tpl.getD t default).ty
  ⟨τ, p.at τ + lrank τ tpl t, scaledStrides dims (ltw τ tpl)⟩
def Opd.resolve (p : Ptr) (dims : List Nat) (tpl : List LRow) : Opd → Addr
  | .abs a => a
  | .cur t => curAddr p dims tpl t
  | .prev t =>
    let a := curAddr p dims tpl t
    { a with base := a.base - ltw a.ty tpl }
def mkLoop (p : Ptr) (dims : List Nat) (tpl : List LRow) : Block :=
  ⟨dims, tpl.map fun r => ⟨r.op, r.ty, r.args.map (Opd.resolve p dims tpl)⟩⟩
structure LoopOut where
  p : Ptr
  dims : List Nat
  tpl : List LRow
def LoopOut.cell (o : LoopOut) (t jf : Nat) : Cell :=
  let τ := (o.tpl.getD t default).ty
  ⟨τ, o.p.at τ + lrank τ o.tpl t + ltw τ o.tpl * jf⟩
def loop (dims : List Nat) (tpl : List LRow) : BM LoopOut := fun p =>
  (⟨p, dims, tpl⟩, [.blk (mkLoop p dims tpl)])
def glueCap : Nat := 2 ^ 16
def groupAux : List Seg → List Row × List Block
  | [] => ([], [])
  | .row r :: δ =>
    let g := groupAux δ
    if decide (glueCap ≤ g.1.length) then
      ([r], if g.1.isEmpty then g.2 else ⟨[], g.1⟩ :: g.2)
    else (r :: g.1, g.2)
  | .blk B :: δ => let g := groupAux δ; ([], B :: (if g.1.isEmpty then g.2 else ⟨[], g.1⟩ :: g.2))
def group (δ : List Seg) : List Block :=
  let g := groupAux δ
  if g.1.isEmpty then g.2 else ⟨[], g.1⟩ :: g.2
def toProgram {α : Type} (nInK nInE : Nat) (m : BM α) : Program :=
  let bs := group (m ⟨nInK, nInE⟩).2
  ⟨nInK, nInE, bs, (List.range bs.length).filter fun b => (bs.getD b default).dims.isEmpty⟩
def rowOkC (cl : Ty → Nat) (dims : List Nat) (tw : Ty → Nat) (r : Row) : Bool :=
  r.typeOk &&
  r.args.all (fun a => decide (a.base + maxExcess a.strides dims (tw a.ty) < cl a.ty)) &&
  match r.op with
  | .readd lo m => decide (lo + 2 ^ m ≤ cl r.ty)
  | _ => true
def blockOkAt (p : Ptr) (B : Block) : Bool :=
  (List.range B.tpl.length).all fun t =>
    rowOkC (fun τ => p.at τ + B.rank τ t) B.dims B.tw (B.tpl.getD t default)
end Lvm.Loop.Build
end ScopeLvmQBuild
