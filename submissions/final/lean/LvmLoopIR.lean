import LvmFieldE
import LvmE2QField
/-!
# LoopIR: the verifier arithmetic as loop tables (the language, its layout, its interpreter)
BLUEPRINT §4.5. A *program* is a list of *blocks*; a block is a list of loop dimensions (log sizes)
and a *template*, a list of rows executed once per loop index. A row is an operation with its
operand addresses. Every cell lives in one of two memories, `K` cells and `E` cells; a cell is
named by its exponent `e`, its bus address being `g^e` (`g = FK.x`, leanVM's generator).
* **Operands.** An operand is `⟨τ, base, strides⟩`: at loop index `j` it names the cell
  `base + Σ_d strides[d] * j_d` of memory `τ` (address `g^base · Π_d (g^{s_d})^{j_d}`: affine in
  the exponent).
* **Results are allocated densely.** The cells `[0, nIn τ)` of memory `τ` are the inputs (stream
  lanes, digests, bit fields: cells other tables define). Every other cell is the result of exactly
  one row instance: block `b`'s instance `(jf, t)` (flattened loop index `jf`, template row `t`)
  that writes memory `τ` writes cell `start τ b + tw τ * jf + rank τ t`, where `tw τ` counts the
  template rows writing `τ` and `rank τ t` those before `t`. So the program has one writer per cell
  by construction (the single-writer property), the result address is affine in the loop index,
  and the cells of memory `τ` defined before an instance are exactly `[0, clock τ)`.
* **Definition before use** is then `exponent < clock` for every read, which for an affine operand
  over a box is the closed check `base + Σ_d (s_d - w_d)·(2^{D_d} - 1) < start + rank`
  (`maxExcess`, `w_d = tw · 2^{D_0 + … + D_{d-1}}`): the program check `wf` costs
  `O(|tpl| · |dims|)` per block and is kernel-friendly (`Nat` arithmetic only).
* **Operations** (`c` the result; every operand is a read):
  - `muladd`: `c = a·b + d`;            - `lin k k'`: `c = a + k·b + k'` (`k, k' ∈ K` constants);
  - `assert0`: `gate·a = 0` (no result; `gate` is an operand, normally the node flag cell);
  - `loadE`: `c = a₀ + y·a₁ + y²·a₂` (`E` from three `K` cells);
  - `fixmul`: `c = F·a + d`, `F` the program's *glue matrix* at the loop index (`fixMat`):
    BLUEPRINT's self-evaluation rows (`LvmSelfEval`);
  - `readd lo m`: `c = mem[α]`, the cell whose address is the value `α` of the `K` operand: a read
    at a computed address (WP-0 flag 2: a cap node chosen by position bits). `lo, m` name the region
    `[lo, lo + 2^m)` the interpreter searches; the table does not use them.
  - `e2 f h` (lvm2 E2F, E2AC-DES §1.2's "`Ty.E2`", realised without a third memory): coordinate `h` of the
    `E2 = K[X]/(X² + xX + 1)` value `f(a)` (`FE2`), a `K` cell; every operand is a `K` cell, an `E2` operand
    being two of them `(re, im)` (`E2Fn`: `mul [a₀,a₁,b₀,b₁,d₀,d₁]`: `a·b + d`; `lin k k₀ k₁ [a₀,a₁,b₀,b₁]`:
    `a + k·b + (k₀ + k₁X)`). An `E2` value is two `K` cells written by a *twin pair* of adjacent rows
    `e2 f false`, `e2 f true` with the same operands (`Program.twinsOk`); the typed backend constrains the pair
    in the first row's slot, read in `E2 ⊗_K E3` (`LvmWiringX`).
  `K`-typed rows have `K` operands; `E`-typed rows may mix (`K` embeds into `E`).
* **The interpreter** `interp` runs the instances in order (blocks, then loop indices with dimension
  0 fastest, then template rows), pushing each result onto its memory: total and computable. It
  returns the cells, `ok` (every `assert0` holds) and `inb` (every `readd` found its cell in its
  region).
* **Tables** are not here: `LvmLoopTable` compiles a program to *pieces*, power-of-two tables of
  one row shape each (`pieces`, defined here because `fixmul` reads their fixed columns).
Nothing here imports Mathlib: the prover's witness generation and the executable verifier's
fixed-column closed forms run this code.
-/
namespace Lvm.Loop
inductive Ty where
  | K
  | E
  deriving DecidableEq,Repr,Inhabited
def Ty.limbs:Ty→Nat
  | .K => 1
  | .E => 3
def dot:List Nat→List Nat→Nat
  | s :: ss,j :: js => s * j + dot ss js
  | _,_ => 0
structure Addr where
  ty:Ty
  base:Nat
  strides:List Nat
  deriving DecidableEq,Repr,Inhabited
def Addr.at (a:Addr) (j:List Nat):Nat:=a.base + dot a.strides j
def Addr.fixed (ty:Ty) (base:Nat):Addr:=⟨ty,base,[]⟩
inductive E2Fn where
  | mul
  | lin (k k₀ k₁:FK)
  deriving DecidableEq,Repr
def E2Fn.arity:E2Fn→Nat
  | .mul => 6
  | .lin .. => 4
def E2Fn.opd (a:Nat→FK) (o:Nat):FE2:=⟨a (2 * o),a (2 * o + 1)⟩
def E2Fn.val (f:E2Fn) (a:Nat→FK):FE2 :=
  match f with
  | .mul => E2Fn.opd a 0 * E2Fn.opd a 1 + E2Fn.opd a 2
  | .lin k k₀ k₁ => E2Fn.opd a 0 + FE2.ofK k * E2Fn.opd a 1 + ⟨k₀,k₁⟩
theorem E2Fn.val_congr (f:E2Fn) {a b:Nat→FK} (h : ∀ o < f.arity,a o=b o):f.val a=f.val b:=by
  cases f <;> simp only [E2Fn.val,E2Fn.opd,E2Fn.arity] at h ⊢ <;>
    simp only [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  rw [h 4 (by decide),h 5 (by decide)]
inductive Op where
  | muladd
  | lin (k k':FK)
  | assert0
  | loadE
  | fixmul
  | readd (lo m:Nat)
  | e2 (f:E2Fn) (h:Bool)
  deriving DecidableEq,Repr
structure Row where
  op:Op
  ty:Ty
  args:List Addr
  deriving DecidableEq,Repr
instance:Inhabited Row:=⟨⟨.assert0,.K,[]⟩⟩
def Row.writes (r:Row):Option Ty :=
  match r.op with
  | .assert0 => none
  | _ => some r.ty
def Row.w (τ:Ty) (r:Row):Nat:=if r.writes=some τ then 1 else 0
structure Block where
  dims:List Nat
  tpl:List Row
  deriving DecidableEq,Repr
instance:Inhabited Block:=⟨⟨[],[]⟩⟩
structure Program where
  nInK:Nat
  nInE:Nat
  blocks:List Block
  glue:List Nat
  deriving Repr
namespace Block
variable (B:Block)
def lsize:Nat:=B.dims.sum
def size:Nat:=2 ^ B.lsize
def tw (τ:Ty):Nat:=(B.tpl.map (Row.w τ)).sum
def rank (τ:Ty) (t:Nat):Nat:=((B.tpl.take t).map (Row.w τ)).sum
end Block
def unflat:List Nat→Nat→List Nat
  | [],_ => []
  | d :: ds,n => n % 2 ^ d :: unflat ds (n / 2 ^ d)
def flat:List Nat→List Nat→Nat
  | d :: ds,j :: js => j + 2 ^ d * flat ds js
  | _,_ => 0
namespace Program
variable (Q:Program)
def nIn:Ty→Nat
  | .K => Q.nInK
  | .E => Q.nInE
def blk (b:Nat):Block:=Q.blocks.getD b default
def start (τ:Ty) (b:Nat):Nat :=
  Q.nIn τ + ((Q.blocks.take b).map fun B => B.tw τ * B.size).sum
def cells (τ:Ty):Nat:=Q.start τ Q.blocks.length
end Program
structure Inst where
  blk:Nat
  jf:Nat
  j:List Nat
  t:Nat
  row:Row
  ck:Nat
  ce:Nat
  deriving Repr
def Inst.clock (i:Inst):Ty→Nat
  | .K => i.ck
  | .E => i.ce
def tplInsts (b jf:Nat) (j:List Nat):Nat→Nat→Nat→List Row→List Inst
  | _,_,_,[] => []
  | t,k,e,r :: rs => ⟨b,jf,j,t,r,k,e⟩ :: tplInsts b jf j (t + 1) (k + r.w .K) (e + r.w .E) rs
namespace Program
variable (Q:Program)
def blockInsts (b:Nat) (B:Block):List Inst :=
  (List.range B.size).flatMap fun jf =>
    tplInsts b jf (unflat B.dims jf) 0 (Q.start .K b + B.tw .K * jf) (Q.start .E b + B.tw .E * jf)
      B.tpl
def insts:List Inst:=(List.range Q.blocks.length).flatMap fun b => Q.blockInsts b (Q.blk b)
def inst (b jf t:Nat):Inst :=
  let B:=Q.blk b
  ⟨b,jf,unflat B.dims jf,t,B.tpl.getD t default,
    Q.start .K b + B.tw .K * jf + B.rank .K t,Q.start .E b + B.tw .E * jf + B.rank .E t⟩
end Program
inductive Kind where
  | muladd
  | lin
  | assert0
  | loadE
  | fixmul
  | readd
  | e2mul (h:Bool)
  | e2lin (h:Bool)
  deriving DecidableEq,Repr,Inhabited
def Op.kind:Op→Kind
  | .muladd => .muladd
  | .lin .. => .lin
  | .assert0 => .assert0
  | .loadE => .loadE
  | .fixmul => .fixmul
  | .readd .. => .readd
  | .e2 .mul h => .e2mul h
  | .e2 (.lin ..) h => .e2lin h
structure Shape where
  kind:Kind
  ty:Ty
  args:List Ty
  deriving DecidableEq,Repr,Inhabited
def Row.shape (r:Row):Shape :=
  ⟨r.op.kind,if r.op.kind = .assert0 then .K else r.ty,r.args.map (·.ty)⟩
def Shape.writes (σ:Shape):Bool:=σ.kind != .assert0
inductive FCol where
  | res
  | arg (o:Nat)
  | k
  | k'
  | F
  deriving DecidableEq,Repr,Inhabited
def Shape.fcols (σ:Shape):List FCol :=
  (if σ.writes then [.res] else []) ++ (List.range σ.args.length).map .arg ++
    (if σ.kind = .lin∨σ.kind = .e2lin false∨σ.kind = .e2lin true then [.k,.k'] else []) ++
    (if σ.kind = .fixmul then [.F] else [])
structure Piece where
  blk:Nat
  shape:Shape
  a:Nat
  ts:List Nat
  deriving DecidableEq,Repr,Inhabited
def bitsUp:Nat→Nat→Nat→List Nat
  | 0,_,_ => []
  | f + 1,k,n => (if n % 2=1 then [k] else []) ++ bitsUp f (k + 1) (n / 2)
def binParts (n:Nat):List Nat:=(bitsUp (n + 1) 0 n).reverse
def nub {α:Type} [DecidableEq α]:List α→List α
  | [] => []
  | x :: xs => x :: (nub xs).filter (fun y => decide (y≠x))
def chunks:List Nat→List Nat→List (Nat × List Nat)
  | [],_ => []
  | a :: as,l => (a,l.take (2 ^ a)) :: chunks as (l.drop (2 ^ a))
namespace Block
variable (B:Block)
def rowsOf (σ:Shape):List Nat :=
  (List.range B.tpl.length).filter fun t => (B.tpl.getD t default).shape=σ
def shapes:List Shape:=nub (B.tpl.map Row.shape)
def pieces (b:Nat):List Piece :=
  B.shapes.flatMap fun σ =>
    (chunks (binParts (B.rowsOf σ).length) (B.rowsOf σ)).map fun (a,ts) => ⟨b,σ,a,ts⟩
end Block
namespace Program
variable (Q:Program)
def pieces:List Piece:=(List.range Q.blocks.length).flatMap fun b => (Q.blk b).pieces b
def height (p:Piece):Nat:=p.a + (Q.blk p.blk).lsize
def pinst (p:Piece) (x:Nat):Inst :=
  let B:=Q.blk p.blk
  Q.inst p.blk (x % B.size) (p.ts.getD (x / B.size) 0)
def fvalBasic (p:Piece) (c:FCol) (x:Nat):FK :=
  let i:=Q.pinst p x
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
def glueCols:List (Piece × FCol) :=
  (Q.pieces.filter fun p => Q.glue.contains p.blk).flatMap fun p =>
    (p.shape.fcols.filter (· != .F)).map fun c => (p,c)
def fixMat (j:List Nat):FK :=
  match Q.glueCols[j.getD 0 0]? with
  | some (p,c) => if j.getD 1 0 < 2 ^ Q.height p then Q.fvalBasic p c (j.getD 1 0) else 0
  | none => 0
def fval (p:Piece) (c:FCol) (x:Nat):FK :=
  match c with
  | .F => Q.fixMat (Q.pinst p x).j
  | c => Q.fvalBasic p c x
end Program
def maxExcess:List Nat→List Nat→Nat→Nat
  | s :: ss,d :: ds,w => (s - w) * (2 ^ d - 1) + maxExcess ss ds (w * 2 ^ d)
  | _,_,_ => 0
def Row.typeOk (r:Row):Bool :=
  let ts:=r.args.map (·.ty)
  match r.op with
  | .muladd => ts.length == 3 && (r.ty == .E || ts.all (· == .K))
  | .lin .. => ts.length == 2 && (r.ty == .E || ts.all (· == .K))
  | .assert0 => ts.length == 2
  | .loadE => ts == [.K,.K,.K] && r.ty == .E
  | .fixmul => ts.length == 2 && (r.ty == .E || ts.all (· == .K))
  | .readd .. => ts == [.K]
  | .e2 f _ => ts.length == f.arity && ts.all (· == .K) && r.ty == .K
namespace Program
variable (Q:Program)
def rowOk (b:Nat) (B:Block) (t:Nat) (r:Row):Bool :=
  r.typeOk &&
  r.args.all (fun a => decide (a.base + maxExcess a.strides B.dims (B.tw a.ty) <
    Q.start a.ty b + B.rank a.ty t)) &&
  match r.op with
  | .readd lo m => decide (lo + 2 ^ m≤Q.start r.ty b + B.rank r.ty t)
  | _ => true
def wf:Bool :=
  (List.range Q.blocks.length).all fun b =>
    (List.range (Q.blk b).tpl.length).all fun t => Q.rowOk b (Q.blk b) t ((Q.blk b).tpl.getD t default)
end Program
def Op.twin? : Op→Option Op
  | .e2 f false => some (.e2 f true)
  | _ => none
def Op.isHi:Op→Bool
  | .e2 _ true => true
  | _ => false
def twinsTpl:List Row→Bool
  | [] => true
  | [r] => r.op.twin?.isNone && !r.op.isHi
  | r :: r' :: rs =>
    match r.op.twin? with
    | some o => r'.op == o && r'.args == r.args && r'.ty == r.ty && twinsTpl rs
    | none => !r.op.isHi && twinsTpl (r' :: rs)
def Program.twinsOk (Q:Program):Bool:=Q.blocks.all fun B => twinsTpl B.tpl
def Program.noE2B (Q:Program):Bool :=
  Q.blocks.all fun B => B.tpl.all fun r => match r.op with
    | .e2 .. => false
    | _ => true
structure St where
  kc:Array FK
  ec:Array FE
  ok:Bool
  inb:Bool
namespace St
def rd (s:St):Ty→Nat→FE
  | .K,n => FE.ofK (s.kc.getD n 0)
  | .E,n => s.ec.getD n 0
def put (s:St):Ty→FE→St
  | .K,v => { s with kc:=s.kc.push v.c₀ }
  | .E,v => { s with ec:=s.ec.push v }
end St
def findExp (α:FK) (lo m:Nat):Option Nat :=
  ((List.range (2 ^ m)).find? fun i => FK.x ^ (lo + i) == α).map (lo + ·)
namespace Program
variable (Q:Program)
def step (s:St) (i:Inst):St :=
  let r:=i.row
  let rd (o:Nat):FE:=s.rd (r.args.getD o default).ty ((r.args.getD o default).at i.j)
  match r.op with
  | .muladd => s.put r.ty (rd 0 * rd 1 + rd 2)
  | .lin k k' => s.put r.ty (rd 0 + FE.ofK k * rd 1 + FE.ofK k')
  | .assert0 => { s with ok:=s.ok && decide (rd 1 * rd 0=0) }
  | .loadE => s.put r.ty (rd 0 + FE.y * rd 1 + FE.y * FE.y * rd 2)
  | .fixmul => s.put r.ty (FE.ofK (Q.fixMat i.j) * rd 0 + rd 1)
  | .readd lo m =>
    match findExp (rd 0).c₀ lo m with
    | some e => s.put r.ty (s.rd r.ty e)
    | none => { s.put r.ty 0 with inb:=false }
  | .e2 f h => s.put r.ty (FE.ofK ((f.val fun o => (rd o).c₀).coord h))
def interp (inK:Array FK) (inE:Array FE):St :=
  Q.insts.foldl Q.step ⟨inK,inE,true,true⟩
end Program
end Lvm.Loop
