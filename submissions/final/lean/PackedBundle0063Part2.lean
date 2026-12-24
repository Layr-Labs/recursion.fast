import PackedBundle0037

section ScopeLvmLoopIR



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

/-! ## Types, operands, rows -/

/-- The two memories: `K` cells and `E` cells. -/
inductive Ty where
  | K
  | E
  deriving DecidableEq, Repr, Inhabited

/-- How many `K` words a value of the type takes (columns per operand, coordinates per bus value). -/
def Ty.limbs : Ty → Nat
  | .K => 1
  | .E => 3

/-- Dot product of a stride list with a loop index; the shorter list decides (missing = 0). -/
def dot : List Nat → List Nat → Nat
  | s :: ss, j :: js => s * j + dot ss js
  | _, _ => 0

/-- An operand: cell `base + dot strides j` of memory `ty` at loop index `j`. -/
structure Addr where
  /-- The memory read. -/
  ty : Ty
  /-- The exponent at loop index `0`. -/
  base : Nat
  /-- The exponent's step along each loop dimension. -/
  strides : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The cell an operand names at loop index `j`. -/
def Addr.at (a : Addr) (j : List Nat) : Nat := a.base + dot a.strides j

/-- An operand that does not move with the loop. -/
def Addr.fixed (ty : Ty) (base : Nat) : Addr := ⟨ty, base, []⟩

/-- An `E2` function of `K` operands (an `E2` operand is two consecutive operands `re, im`). -/
inductive E2Fn where
  /-- `a·b + d`, operands `[a₀, a₁, b₀, b₁, d₀, d₁]`. -/
  | mul
  /-- `a + k·b + (k₀ + k₁X)`, operands `[a₀, a₁, b₀, b₁]`. -/
  | lin (k k₀ k₁ : FK)
  deriving DecidableEq, Repr

/-- The operand count of an `E2` function. -/
def E2Fn.arity : E2Fn → Nat
  | .mul => 6
  | .lin .. => 4

/-- `E2` operand `o` (operands `2o`, `2o + 1`) from the `K` operand values `a`. -/
def E2Fn.opd (a : Nat → FK) (o : Nat) : FE2 := ⟨a (2 * o), a (2 * o + 1)⟩

/-- **The value of an `E2` function** at the `K` operand values `a`. -/
def E2Fn.val (f : E2Fn) (a : Nat → FK) : FE2 :=
  match f with
  | .mul => E2Fn.opd a 0 * E2Fn.opd a 1 + E2Fn.opd a 2
  | .lin k k₀ k₁ => E2Fn.opd a 0 + FE2.ofK k * E2Fn.opd a 1 + ⟨k₀, k₁⟩

/-- An `E2` function reads only its first `arity` operands. -/
theorem E2Fn.val_congr (f : E2Fn) {a b : Nat → FK} (h : ∀ o < f.arity, a o = b o) : f.val a = f.val b := by
  cases f <;> simp only [E2Fn.val, E2Fn.opd, E2Fn.arity] at h ⊢ <;>
    simp only [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  rw [h 4 (by decide), h 5 (by decide)]

/-- The operations. Operand lists: `muladd [a, b, d]`, `lin [a, b]`, `assert0 [a, gate]`,
`loadE [a₀, a₁, a₂]`, `fixmul [a, d]`, `readd [α]`, `e2 f h` (`f`'s `K` operands). -/
inductive Op where
  | muladd
  | lin (k k' : FK)
  | assert0
  | loadE
  | fixmul
  | readd (lo m : Nat)
  | e2 (f : E2Fn) (h : Bool)
  deriving DecidableEq, Repr

/-- A template row: an operation, the memory of its result, its operands. -/
structure Row where
  /-- The operation. -/
  op : Op
  /-- The memory the result is written to (ignored by `assert0`). -/
  ty : Ty
  /-- The operands. -/
  args : List Addr
  deriving DecidableEq, Repr

instance : Inhabited Row := ⟨⟨.assert0, .K, []⟩⟩

/-- The memory a row writes, if it writes. -/
def Row.writes (r : Row) : Option Ty :=
  match r.op with
  | .assert0 => none
  | _ => some r.ty

/-- Whether a row writes memory `τ` (as a number, for counting). -/
def Row.w (τ : Ty) (r : Row) : Nat := if r.writes = some τ then 1 else 0

/-- A block: loop dimensions (log sizes, dimension 0 the fastest) and a template. -/
structure Block where
  /-- The loop dimensions, each a log size. -/
  dims : List Nat
  /-- The template, executed once per loop index. -/
  tpl : List Row
  deriving DecidableEq, Repr

instance : Inhabited Block := ⟨⟨[], []⟩⟩

/-- A program: the input cell counts, the blocks, and the *glue* blocks (indices) whose fixed
columns `fixmul` rows read. -/
structure Program where
  /-- Input `K` cells `[0, nInK)`. -/
  nInK : Nat
  /-- Input `E` cells `[0, nInE)`. -/
  nInE : Nat
  /-- The blocks, in execution order. -/
  blocks : List Block
  /-- The blocks whose fixed columns form the glue matrix (`fixMat`). -/
  glue : List Nat
  deriving Repr

/-! ## Layout -/

namespace Block

variable (B : Block)

/-- `log₂` of the number of loop indices. -/
def lsize : Nat := B.dims.sum

/-- The number of loop indices. -/
def size : Nat := 2 ^ B.lsize

/-- Template rows writing memory `τ`: cells of `τ` written per loop index. -/
def tw (τ : Ty) : Nat := (B.tpl.map (Row.w τ)).sum

/-- Template rows before row `t` that write memory `τ`. -/
def rank (τ : Ty) (t : Nat) : Nat := ((B.tpl.take t).map (Row.w τ)).sum

end Block

/-- The loop index of flattened index `n` (dimension 0 the lowest digits). -/
def unflat : List Nat → Nat → List Nat
  | [], _ => []
  | d :: ds, n => n % 2 ^ d :: unflat ds (n / 2 ^ d)

/-- The flattened index of loop index `j`. -/
def flat : List Nat → List Nat → Nat
  | d :: ds, j :: js => j + 2 ^ d * flat ds js
  | _, _ => 0

namespace Program

variable (Q : Program)

/-- The input cell count of memory `τ`. -/
def nIn : Ty → Nat
  | .K => Q.nInK
  | .E => Q.nInE

/-- Block `b` (a default block past the end). -/
def blk (b : Nat) : Block := Q.blocks.getD b default

/-- The first cell of memory `τ` that block `b` writes. -/
def start (τ : Ty) (b : Nat) : Nat :=
  Q.nIn τ + ((Q.blocks.take b).map fun B => B.tw τ * B.size).sum

/-- The number of cells of memory `τ`: inputs and every result. -/
def cells (τ : Ty) : Nat := Q.start τ Q.blocks.length

end Program

/-! ## Instances -/

/-- A row instance: block, flattened and unflattened loop index, template row, the row, and the
clocks (cells of each memory defined before it). -/
structure Inst where
  /-- The block. -/
  blk : Nat
  /-- The flattened loop index. -/
  jf : Nat
  /-- The loop index. -/
  j : List Nat
  /-- The template row. -/
  t : Nat
  /-- The row. -/
  row : Row
  /-- `K` cells defined before this instance. -/
  ck : Nat
  /-- `E` cells defined before this instance. -/
  ce : Nat
  deriving Repr

/-- The clock of memory `τ`: the cells defined before the instance, and the cell it writes. -/
def Inst.clock (i : Inst) : Ty → Nat
  | .K => i.ck
  | .E => i.ce

/-- The instances of the template rows `rs` (the first being row `t`) at one loop index, from the
clocks `k`, `e`. -/
def tplInsts (b jf : Nat) (j : List Nat) : Nat → Nat → Nat → List Row → List Inst
  | _, _, _, [] => []
  | t, k, e, r :: rs => ⟨b, jf, j, t, r, k, e⟩ :: tplInsts b jf j (t + 1) (k + r.w .K) (e + r.w .E) rs

namespace Program

variable (Q : Program)

/-- The instances of block `b`, loop index by loop index. -/
def blockInsts (b : Nat) (B : Block) : List Inst :=
  (List.range B.size).flatMap fun jf =>
    tplInsts b jf (unflat B.dims jf) 0 (Q.start .K b + B.tw .K * jf) (Q.start .E b + B.tw .E * jf)
      B.tpl

/-- Every instance of the program, in execution order. -/
def insts : List Inst := (List.range Q.blocks.length).flatMap fun b => Q.blockInsts b (Q.blk b)

/-- The instance of block `b`, loop index `jf`, template row `t` (closed form). -/
def inst (b jf t : Nat) : Inst :=
  let B := Q.blk b
  ⟨b, jf, unflat B.dims jf, t, B.tpl.getD t default,
    Q.start .K b + B.tw .K * jf + B.rank .K t, Q.start .E b + B.tw .E * jf + B.rank .E t⟩

end Program

/-! ## Pieces: the power-of-two tables of one row shape -/

/-- The operation without its constants. -/
inductive Kind where
  | muladd
  | lin
  | assert0
  | loadE
  | fixmul
  | readd
  /-- An `E2` product row, coordinate `h`. -/
  | e2mul (h : Bool)
  /-- An `E2` linear row, coordinate `h`. -/
  | e2lin (h : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- The kind of an operation. -/
def Op.kind : Op → Kind
  | .muladd => .muladd
  | .lin .. => .lin
  | .assert0 => .assert0
  | .loadE => .loadE
  | .fixmul => .fixmul
  | .readd .. => .readd
  | .e2 .mul h => .e2mul h
  | .e2 (.lin ..) h => .e2lin h

/-- A row shape: what a table's columns and constraints depend on. -/
structure Shape where
  /-- The operation kind. -/
  kind : Kind
  /-- The result memory (`K` for `assert0`). -/
  ty : Ty
  /-- The operand memories. -/
  args : List Ty
  deriving DecidableEq, Repr, Inhabited

/-- The shape of a row. -/
def Row.shape (r : Row) : Shape :=
  ⟨r.op.kind, if r.op.kind = .assert0 then .K else r.ty, r.args.map (·.ty)⟩

/-- Whether rows of the shape write a result. -/
def Shape.writes (σ : Shape) : Bool := σ.kind != .assert0

/-- A fixed (verifier-known) column of a piece. -/
inductive FCol where
  /-- The address `g^c` of the result cell. -/
  | res
  /-- The address of operand `o` (every operand: its address is fixed; `readd`'s computed address
  is a committed column). -/
  | arg (o : Nat)
  /-- `lin`'s `k` (`e2 (lin k k₀ k₁) h`: `k`). -/
  | k
  /-- `lin`'s `k'` (`e2 (lin k k₀ k₁) h`: `k_h`). -/
  | k'
  /-- `fixmul`'s multiplier `F`. -/
  | F
  deriving DecidableEq, Repr, Inhabited

/-- The fixed columns of a shape, in order. -/
def Shape.fcols (σ : Shape) : List FCol :=
  (if σ.writes then [.res] else []) ++ (List.range σ.args.length).map .arg ++
    (if σ.kind = .lin ∨ σ.kind = .e2lin false ∨ σ.kind = .e2lin true then [.k, .k'] else []) ++
    (if σ.kind = .fixmul then [.F] else [])

/-- A piece: `2^a` template rows `ts` of block `blk`, all of shape `shape`, times the block's loop
indices. Row `x` of the piece (height `2^(a + lsize)`) is loop index `x % size`, template row
`ts[x / size]`. -/
structure Piece where
  /-- The block. -/
  blk : Nat
  /-- The shape of its rows. -/
  shape : Shape
  /-- `log₂` of the number of template rows. -/
  a : Nat
  /-- The template rows, `2^a` of them. -/
  ts : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The set bits of `n`, from bit `k` on, lowest first (`fuel` at least the bit length). -/
def bitsUp : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, k, n => (if n % 2 = 1 then [k] else []) ++ bitsUp f (k + 1) (n / 2)

/-- The set bits of `n`, highest first: the sizes `2^a` of a cut of `n` rows into pieces. -/
def binParts (n : Nat) : List Nat := (bitsUp (n + 1) 0 n).reverse

/-- The distinct elements of a list, in order of first occurrence. -/
def nub {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (nub xs).filter (fun y => decide (y ≠ x))

/-- Cut `l` into consecutive chunks of sizes `2^a`, `a ∈ as`. -/
def chunks : List Nat → List Nat → List (Nat × List Nat)
  | [], _ => []
  | a :: as, l => (a, l.take (2 ^ a)) :: chunks as (l.drop (2 ^ a))

namespace Block

variable (B : Block)

/-- The template rows of shape `σ`. -/
def rowsOf (σ : Shape) : List Nat :=
  (List.range B.tpl.length).filter fun t => (B.tpl.getD t default).shape = σ

/-- The shapes of the template, each once, in order of first use. -/
def shapes : List Shape := nub (B.tpl.map Row.shape)

/-- The pieces of block `b`: per shape, the binary decomposition of its rows (no padding). -/
def pieces (b : Nat) : List Piece :=
  B.shapes.flatMap fun σ =>
    (chunks (binParts (B.rowsOf σ).length) (B.rowsOf σ)).map fun (a, ts) => ⟨b, σ, a, ts⟩

end Block

namespace Program

variable (Q : Program)

/-- Every piece of the program. -/
def pieces : List Piece := (List.range Q.blocks.length).flatMap fun b => (Q.blk b).pieces b

/-- `log₂` of the height of a piece. -/
def height (p : Piece) : Nat := p.a + (Q.blk p.blk).lsize

/-- The instance at row `x` of piece `p`. -/
def pinst (p : Piece) (x : Nat) : Inst :=
  let B := Q.blk p.blk
  Q.inst p.blk (x % B.size) (p.ts.getD (x / B.size) 0)

/-- A fixed column at row `x` of piece `p`, `fixmul`'s multiplier excepted (`0` there). -/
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

/-- The columns of the glue matrix: every basic fixed column of every piece of a glue block. -/
def glueCols : List (Piece × FCol) :=
  (Q.pieces.filter fun p => Q.glue.contains p.blk).flatMap fun p =>
    (p.shape.fcols.filter (· != .F)).map fun c => (p, c)

/-- The glue matrix at loop index `j`: column `j₀`, row `j₁` (`0` outside). -/
def fixMat (j : List Nat) : FK :=
  match Q.glueCols[j.getD 0 0]? with
  | some (p, c) => if j.getD 1 0 < 2 ^ Q.height p then Q.fvalBasic p c (j.getD 1 0) else 0
  | none => 0

/-- A fixed column at row `x` of piece `p`. -/
def fval (p : Piece) (c : FCol) (x : Nat) : FK :=
  match c with
  | .F => Q.fixMat (Q.pinst p x).j
  | c => Q.fvalBasic p c x

end Program

/-! ## The program check -/

/-- The largest excess of `dot s j` over `w · flat D j` on the box `j_d < 2^{D_d}`. -/
def maxExcess : List Nat → List Nat → Nat → Nat
  | s :: ss, d :: ds, w => (s - w) * (2 ^ d - 1) + maxExcess ss ds (w * 2 ^ d)
  | _, _, _ => 0

/-- Operand count and memories of a row. -/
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

/-- Row `t` of block `b` reads only cells defined before it, at every loop index; a `readd`'s region
is defined before it. -/
def rowOk (b : Nat) (B : Block) (t : Nat) (r : Row) : Bool :=
  r.typeOk &&
  r.args.all (fun a => decide (a.base + maxExcess a.strides B.dims (B.tw a.ty) <
    Q.start a.ty b + B.rank a.ty t)) &&
  match r.op with
  | .readd lo m => decide (lo + 2 ^ m ≤ Q.start r.ty b + B.rank r.ty t)
  | _ => true

/-- The program check: every row of every block. -/
def wf : Bool :=
  (List.range Q.blocks.length).all fun b =>
    (List.range (Q.blk b).tpl.length).all fun t => Q.rowOk b (Q.blk b) t ((Q.blk b).tpl.getD t default)

end Program

/-! ## Twin rows (lvm2 E2F) -/

/-- The twin an `E2` row's first coordinate needs next (`e2 f false` ↦ `e2 f true`). -/
def Op.twin? : Op → Option Op
  | .e2 f false => some (.e2 f true)
  | _ => none

/-- An `E2` row's second coordinate. -/
def Op.isHi : Op → Bool
  | .e2 _ true => true
  | _ => false

/-- **The twin check of a template**: every `e2 f false` row is followed by `e2 f true` with the same operands
and result memory, and every `e2 f true` row is the second of such a pair. -/
def twinsTpl : List Row → Bool
  | [] => true
  | [r] => r.op.twin?.isNone && !r.op.isHi
  | r :: r' :: rs =>
    match r.op.twin? with
    | some o => r'.op == o && r'.args == r.args && r'.ty == r.ty && twinsTpl rs
    | none => !r.op.isHi && twinsTpl (r' :: rs)

/-- **The twin check of a program** (every block's template). -/
def Program.twinsOk (Q : Program) : Bool := Q.blocks.all fun B => twinsTpl B.tpl

/-- No `E2` row anywhere (roll 11's programs; the old typed path `LvmTyped.holds_of_wiring` needs it). -/
def Program.noE2B (Q : Program) : Bool :=
  Q.blocks.all fun B => B.tpl.all fun r => match r.op with
    | .e2 .. => false
    | _ => true

/-! ## The interpreter -/

/-- The interpreter's state: the cells so far, and the two flags. -/
structure St where
  /-- The `K` cells defined so far. -/
  kc : Array FK
  /-- The `E` cells defined so far. -/
  ec : Array FE
  /-- Every `assert0` so far holds. -/
  ok : Bool
  /-- Every `readd` so far found its cell. -/
  inb : Bool

namespace St

/-- Cell `n` of memory `τ`, as an `E` value (`0` if undefined). -/
def rd (s : St) : Ty → Nat → FE
  | .K, n => FE.ofK (s.kc.getD n 0)
  | .E, n => s.ec.getD n 0

/-- Define the next cell of memory `τ` (a `K` cell keeps the constant coefficient). -/
def put (s : St) : Ty → FE → St
  | .K, v => { s with kc := s.kc.push v.c₀ }
  | .E, v => { s with ec := s.ec.push v }

end St

/-- The exponent `e ∈ [lo, lo + 2^m)` with `g^e = α`, if any. -/
def findExp (α : FK) (lo m : Nat) : Option Nat :=
  ((List.range (2 ^ m)).find? fun i => FK.x ^ (lo + i) == α).map (lo + ·)

namespace Program

variable (Q : Program)

/-- Run one instance. -/
def step (s : St) (i : Inst) : St :=
  let r := i.row
  let rd (o : Nat) : FE := s.rd (r.args.getD o default).ty ((r.args.getD o default).at i.j)
  match r.op with
  | .muladd => s.put r.ty (rd 0 * rd 1 + rd 2)
  | .lin k k' => s.put r.ty (rd 0 + FE.ofK k * rd 1 + FE.ofK k')
  | .assert0 => { s with ok := s.ok && decide (rd 1 * rd 0 = 0) }
  | .loadE => s.put r.ty (rd 0 + FE.y * rd 1 + FE.y * FE.y * rd 2)
  | .fixmul => s.put r.ty (FE.ofK (Q.fixMat i.j) * rd 0 + rd 1)
  | .readd lo m =>
    match findExp (rd 0).c₀ lo m with
    | some e => s.put r.ty (s.rd r.ty e)
    | none => { s.put r.ty 0 with inb := false }
  | .e2 f h => s.put r.ty (FE.ofK ((f.val fun o => (rd o).c₀).coord h))

/-- **The interpreter**: run every instance in order from the inputs. -/
def interp (inK : Array FK) (inE : Array FE) : St :=
  Q.insts.foldl Q.step ⟨inK, inE, true, true⟩

end Program

end Lvm.Loop

end ScopeLvmLoopIR

section ScopeLvmLoopTable


/-!
# LoopIR tables: columns, degree-2 constraints, bus messages, fixed-column closed forms

BLUEPRINT §4.4–4.5, compiled per *piece* (`LvmLoopIR.Piece`): `2^a` template rows of one shape
times a block's `2^lsize` loop indices, a table of height `2^(a + lsize)` with no padding row
(WP-0 flag 1: a block's rows of one shape are cut by the binary decomposition of their count).

* **Columns.** A row of a piece has *committed* columns (`Var`): the result value (`res l`, one or
  three limbs) and its finalize count (`fin`), each operand's value (`arg o l`) and read count
  (`cnt o`), and for `readd` the computed read's count (`dcnt`); and *fixed* columns (`Var.fix c`,
  `FCol`): the result address `g^{clock}`, each operand address `g^{exponent}`, `lin`'s `k`, `k'`,
  `fixmul`'s `F`.
* **Constraints** (`Shape.constraints`): one degree-2 polynomial per result limb, as a `Poly2` (a
  list of monomials of at most two variables, fixed columns counting as variables); `readd` has
  none. Characteristic 2: every sign is `+`.
* **Bus.** Each operand is a read: pull `⟨sep τ, addr, cnt, v⟩`, push `⟨sep τ, addr, g·cnt, v⟩`.
  A result *is* its cell: the writing row pushes the cell's seed `⟨sep τ, g^{clock}, 1, c⟩` and
  pulls its finalize `⟨sep τ, g^{clock}, fin, c⟩` (leanVM's seed/finalize, §6.2, with the memory
  value the row's own result column). `readd` pulls `⟨sep τ, α, dcnt, c⟩` and pushes it with
  `g·dcnt`, where `α` is its operand's committed value: the computed address. The inputs' seeds and
  finalizes come from the tables that hold them (stream, digests, bit fields).
* **What the soundness theorem asks of the bus** (`LvmLoopSound.loopir_sound`): every read's key
  `(sep, addr, value)` is the key of a seed (`readMsgs`, `seedMsgs`). That is the conclusion of
  leanVM's lookup argument (`Arithmetization/Soundness/Lookup.lean`, `lookup_sound`) from a
  balanced bus, nonzero read counts and fewer than `2^64 - 1` reads: WP-9 discharges it.
* **Fixed columns** are verifier-known; `Program.fval` defines them row by row, and
  `pieceEval` evaluates their multilinear extensions in `O(2^a · lsize)` products
  (the closed forms proved equal to `mle` in `LvmLoopSound`).
-/

namespace Lvm.Loop

/-! ## Columns and polynomials -/

/-- A column of a piece's row: committed, or fixed (`fix`). -/
inductive Var where
  | res (l : Nat)
  | fin
  | arg (o l : Nat)
  | cnt (o : Nat)
  | dcnt
  | fix (c : FCol)
  deriving DecidableEq, Repr, Inhabited

/-- A monomial: a coefficient times at most two columns. -/
structure Mono where
  /-- The coefficient. -/
  coef : FK
  /-- The columns multiplied, at most two. -/
  vars : List Var
  deriving DecidableEq, Repr

/-- A polynomial of degree at most two in a row's columns. -/
abbrev Poly2 := List Mono

/-- A product of field elements. -/
def prodK : List FK → FK
  | [] => 1
  | a :: as => a * prodK as

/-- The value of a polynomial at a row. -/
def Poly2.ev (P : Poly2) (v : Var → FK) : FK :=
  P.foldr (fun m acc => m.coef * prodK (m.vars.map v) + acc) 0

/-- The one-term polynomial `c·u`. -/
def Poly2.var (u : Var) : Poly2 := [⟨1, [u]⟩]

/-- The constant polynomial. -/
def Poly2.const (c : FK) : Poly2 := [⟨c, []⟩]

/-- The limbs of `y^e` reduced by `y^3 = y + 1` (`e ≤ 4`, the products of two degree-2 elements). -/
def red : Nat → List Nat
  | 0 => [0]
  | 1 => [1]
  | 2 => [2]
  | 3 => [0, 1]
  | 4 => [1, 2]
  | _ => []

/-- The limb pairs `(i, j)` whose product `u_i·w_j` enters limb `l` of `u·w` (`la`, `lb` limbs). -/
def prodTerms (la lb l : Nat) : List (Nat × Nat) :=
  (List.range la).flatMap fun i =>
    (List.range lb).filterMap fun j => if l ∈ red (i + j) then some (i, j) else none

/-- Limb `l` of `u·w` for operand columns `u`, `w`, scaled by `coef`. -/
def prodPoly (u w : Nat → Var) (la lb l : Nat) : Poly2 :=
  (prodTerms la lb l).map fun (i, j) => ⟨1, [u i, w j]⟩

/-- Limb `l` of an operand of `n` limbs (`0` above). -/
def limbPoly (u : Nat → Var) (n l : Nat) : Poly2 := if l < n then Poly2.var (u l) else []

/-- Limb `l` of an operand times a fixed column. -/
def limbFix (c : FCol) (u : Nat → Var) (n l : Nat) : Poly2 :=
  if l < n then [⟨1, [.fix c, u l]⟩] else []

namespace Shape

variable (σ : Shape)

/-- Limbs of operand `o`. -/
def argLimbs (o : Nat) : Nat := (σ.args.getD o .K).limbs

/-- The constraint polynomials of a shape: each must vanish on every row. -/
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

/-- The committed columns of a shape, in order (its layout in the commitment). -/
def committed : List Var :=
  (if σ.writes then (List.range σ.ty.limbs).map .res ++ [.fin] else []) ++
    ((List.range σ.args.length).flatMap fun o =>
      (List.range (σ.argLimbs o)).map (.arg o) ++ [.cnt o]) ++
    (if σ.kind = .readd then [.dcnt] else [])

end Shape

/-! ## Bus messages -/

/-- The domain separator of memory `τ`'s lookup array (`g^3`, `g^4`; leanVM uses `g^0 … g^2`). -/
def sep : Ty → FK
  | .K => FK.x ^ 3
  | .E => FK.x ^ 4

/-- A bus message `⟨sep, addr, cnt, value limbs⟩`. -/
structure Msg where
  /-- The domain separator. -/
  sep : FK
  /-- The address. -/
  addr : FK
  /-- The count. -/
  cnt : FK
  /-- The value, one coordinate per limb. -/
  val : List FK
  deriving DecidableEq, Repr

/-- What the lookup argument matches: everything but the count. -/
def Msg.key (m : Msg) : FK × FK × List FK := (m.sep, m.addr, m.val)

/-- The limbs of an `E` value of memory `τ`. -/
def limbsOf : Ty → FE → List FK
  | .K, v => [v.c₀]
  | .E, v => [v.c₀, v.c₁, v.c₂]

/-- The value of `n` limbs read from columns `u` (`K`: the constant coefficient). -/
def valOf (τ : Ty) (u : Nat → FK) : FE :=
  match τ with
  | .K => FE.ofK (u 0)
  | .E => ⟨u 0, u 1, u 2⟩

/-- A flush, symbolically: side (`true` = push), separator, then address, count and value
coordinates as polynomials in the row's columns. -/
structure Flush where
  /-- `true` for a push, `false` for a pull. -/
  push : Bool
  /-- The domain separator. -/
  sep : FK
  /-- The address coordinate. -/
  addr : Poly2
  /-- The count coordinate. -/
  cnt : Poly2
  /-- The value coordinates. -/
  val : List Poly2

/-- The message a flush sends at a row. -/
def Flush.msg (f : Flush) (v : Var → FK) : Msg :=
  ⟨f.sep, f.addr.ev v, f.cnt.ev v, f.val.map (·.ev v)⟩

namespace Shape

variable (σ : Shape)

/-- The value coordinates of operand `o`. -/
def argVals (o : Nat) : List Poly2 := (List.range (σ.argLimbs o)).map fun l => Poly2.var (.arg o l)

/-- The value coordinates of the result. -/
def resVals : List Poly2 := (List.range σ.ty.limbs).map fun l => Poly2.var (.res l)

/-- The pull of each read: every operand, and `readd`'s computed read. -/
def readFlushes : List Flush :=
  ((List.range σ.args.length).map fun o =>
    ⟨false, sep (σ.args.getD o .K), Poly2.var (.fix (.arg o)), Poly2.var (.cnt o), σ.argVals o⟩) ++
  (if σ.kind = .readd then [⟨false, sep σ.ty, Poly2.var (.arg 0 0), Poly2.var .dcnt, σ.resVals⟩]
    else [])

/-- A read pushed back: its count multiplied by `g`. -/
def bumpFlush (f : Flush) : Flush := { f with push := true, cnt := f.cnt.map fun m => { m with coef := FK.x * m.coef } }

/-- The result's seed (push, count `1`). -/
def seedFlush : Flush := ⟨true, sep σ.ty, Poly2.var (.fix .res), Poly2.const 1, σ.resVals⟩

/-- The result's finalize (pull, count `fin`). -/
def finFlush : Flush := ⟨false, sep σ.ty, Poly2.var (.fix .res), Poly2.var .fin, σ.resVals⟩

/-- Every flush of a row of the shape: the reads, their bumped pushes, and for a writer the seed and
the finalize. -/
def flushes : List Flush :=
  σ.readFlushes ++ σ.readFlushes.map bumpFlush ++ (if σ.writes then [σ.seedFlush, σ.finFlush] else [])

end Shape

/-! ## A witness and its messages -/

/-- The committed part of every piece: piece index (in `Program.pieces`), row, column. -/
abbrev Witness := Nat → Nat → Var → FK

namespace Program

variable (Q : Program)

/-- Every column of row `x` of piece number `n`. -/
def rowVal (W : Witness) (n : Nat) (p : Piece) (x : Nat) : Var → FK
  | .fix c => Q.fval p c x
  | u => W n x u

/-- The pieces with their indices. -/
def ipieces : List (Nat × Piece) := Q.pieces.zipIdx.map fun (p, n) => (n, p)

/-- The rows of every piece, with the piece index. -/
def prows : List (Nat × Piece × Nat) :=
  Q.ipieces.flatMap fun (n, p) => (List.range (2 ^ Q.height p)).map fun x => (n, p, x)

/-- Every read the pieces make (their pull messages). -/
def readMsgs (W : Witness) : List Msg :=
  Q.prows.flatMap fun (n, p, x) => p.shape.readFlushes.map fun f => f.msg (Q.rowVal W n p x)

/-- The seeds of the inputs. -/
def inputSeeds (inK : Array FK) (inE : Array FE) : List Msg :=
  (List.range Q.nInK).map (fun e => ⟨sep .K, FK.x ^ e, 1, [inK.getD e 0]⟩) ++
    (List.range Q.nInE).map fun e => ⟨sep .E, FK.x ^ e, 1, limbsOf .E (inE.getD e 0)⟩

/-- Every seed: the inputs', then every result's. -/
def seedMsgs (W : Witness) (inK : Array FK) (inE : Array FE) : List Msg :=
  Q.inputSeeds inK inE ++
    Q.prows.flatMap fun (n, p, x) =>
      if p.shape.writes then [p.shape.seedFlush.msg (Q.rowVal W n p x)] else []

/-- Every constraint of every piece vanishes on every row. -/
def ConstraintsHold (W : Witness) : Prop :=
  ∀ npx ∈ Q.prows, ∀ C ∈ npx.2.1.shape.constraints, C.ev (Q.rowVal W npx.1 npx.2.1 npx.2.2) = 0

end Program

/-! ## Multilinear extensions and the fixed-column closed forms -/

/-- The multilinear extension of the table `f` (rows `[0, 2^|r|)`) at the point `r`, variable `i`
being bit `i` of the row index (lowest first). -/
def mle : List FE → (Nat → FE) → FE
  | [], f => f 0
  | r :: rs, f => (1 - r) * mle rs (fun x => f (2 * x)) + r * mle rs (fun x => f (2 * x + 1))

/-- `eq(r, x) = Π_i (x_i ? r_i : 1 - r_i)`. -/
def eqW : List FE → Nat → FE
  | [], _ => 1
  | r :: rs, x => (if x % 2 = 1 then r else 1 - r) * eqW rs (x / 2)

/-- The extension of the power column `x ↦ c^x` (`c^{2^b}` by squaring): `Π_b (1 - r_b + r_b c^{2^b})`. -/
def powEval : List FE → FK → FE
  | [], _ => 1
  | r :: rs, c => (1 - r + r * FE.ofK c) * powEval rs (c * c)

/-- The extension of `j ↦ Π_d (g^{s_d})^{j_d}` on a box `dims`, the point split per dimension. -/
def boxEval : List Nat → List Nat → List FE → FE
  | d :: ds, s :: ss, r => powEval (r.take d) (FK.x ^ s) * boxEval ds ss (r.drop d)
  | _, _, _ => 1

/-- The coefficients of a template-row-indexed sum: `Σ_i eq(r, i)·f i` over `2^|r|` rows. -/
def tplSum (r : List FE) (f : Nat → FE) : FE := mle r f

/-- The strides of a dense result: `w, w·2^{D₀}, w·2^{D₀+D₁}, …` (so `dot` is `w · flat`). -/
def scaledStrides : List Nat → Nat → List Nat
  | [], _ => []
  | d :: ds, w => w :: scaledStrides ds (w * 2 ^ d)

namespace Program

variable (Q : Program)

/-- The exponent base and strides of an address column at template row `t` of a piece's block. -/
def colAffine (p : Piece) (c : FCol) (t : Nat) : Nat × List Nat :=
  let B := Q.blk p.blk
  let r := B.tpl.getD t default
  match c with
  | .res => (Q.start r.ty p.blk + B.rank r.ty t, scaledStrides B.dims (B.tw r.ty))
  | .arg o => ((r.args.getD o default).base, (r.args.getD o default).strides)
  | _ => (0, [])

/-- **The closed form of a structured fixed column** at the piece point `r` (loop variables first,
then the `a` template variables): for an address column `Σ_i eq(r_I, i)·g^{base_i}·boxEval`, for a
constant column `Σ_i eq(r_I, i)·k_i`. Cost `O(2^a · lsize)` products (`O(2^a + lsize)` when the
template rows share their strides). `fixmul`'s `F` is the glue matrix's, evaluated by
`fixMatEval`. -/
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
-- New for lvm (WP-11b-QL). Searched for a reusable builder: FR's `FRVIRCompile` (an R1CS compiler of
-- a register IR with linear-form slots) and FR's node layout modules target a different circuit
-- language; leanerVM has no LoopIR. Nothing fits WP-10's dense-allocation LoopIR, so this is new.


/-!
# A builder for LoopIR programs (`Lvm.Loop.Build`)

WP-10's LoopIR (`LvmLoopIR`) allocates results densely: the cells a row writes are fixed by the
rows before it. Writing a program by hand means tracking two allocation pointers (`K` and `E`
cells) across blocks. This module does the bookkeeping.

* **`BM α`**: a gadget. Given the allocation pointer `p : Ptr` (the next free `K` and `E` cells)
  it returns its outputs and the *segments* it emits, in order. The pointer after a gadget is
  *computed* from its segments (`Ptr.adv`), so it cannot drift: `bind` runs the continuation at
  `p.adv δ` where `δ` are the first gadget's segments.
* **Segments.** `Seg.row r`: one straight-line row (it goes into the current *glue* block, a block
  with no loop dimension); `Seg.blk B`: a loop block. `group` merges consecutive rows into one glue
  block; `toProgram` makes the `Program`.
* **Cells.** `Cell` = memory and exponent. Straight-line primitives return the cell they write:
  `mulAdd`, `lin`, `loadE`, `readd`, `fixmul`; `assert0 a gate` asserts `gate · a = 0`. Derived:
  `add`, `addK` (a constant), `scale`, `const`, `copy`, `assertEq`, `assertEqK`.
* **Loops** (`loop dims tpl`). A template row's operands are `Opd.abs a` (an affine address,
  WP-10's `Addr`), `Opd.cur t` (row `t`'s result in this iteration) or `Opd.prev t` (row `t`'s
  result in the previous iteration, flat order; at iteration 0 the *prologue*). `loopP dims tpl
  init` first emits the prologue: one copy row per writing template row, from `init t`, in the
  template's write order, so the loop's `prev` reads at iteration 0 land on it. `LoopOut.cell t jf`
  names row `t`'s result at flat iteration `jf`; `LoopOut.addr t` is its affine address for a
  later loop over the same dimensions.
* **Computed addresses** (`gpowBits lo s bits`): the `K` cell `g^(lo + s · Σ_k β_k 2^k)` from bit
  cells `β_k`, for `readd` (WP-10 design point 5): `2·|bits| − 1` rows.

The semantics (what a gadget's segments mean in a memory, composition and the bridge to
`Program.Holds`/`Asserts`/`interp`) is in `LvmQBuildSem`. Nothing here imports Mathlib.
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm.Loop

/-! ## Cells, pointers, segments -/

/-- A cell: its memory and its exponent (the bus address is `g^n`). -/
structure Cell where
  /-- The memory. -/
  ty : Ty
  /-- The exponent. -/
  n : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The fixed operand naming a cell. -/
def Cell.addr (c : Cell) : Addr := ⟨c.ty, c.n, []⟩

/-- A `K` cell. -/
abbrev kc (n : Nat) : Cell := ⟨.K, n⟩
/-- An `E` cell. -/
abbrev ec (n : Nat) : Cell := ⟨.E, n⟩

/-- The allocation pointer: the next free cell of each memory. -/
structure Ptr where
  /-- The next free `K` cell. -/
  k : Nat
  /-- The next free `E` cell. -/
  e : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The pointer of memory `τ`. -/
def Ptr.at (p : Ptr) : Ty → Nat
  | .K => p.k
  | .E => p.e

/-- What a gadget emits. -/
inductive Seg where
  /-- One straight-line row, appended to the current glue block. -/
  | row (r : Row)
  /-- A loop block. -/
  | blk (B : Block)
  deriving Repr

/-- The cells of memory `τ` a segment writes. -/
def Seg.w (τ : Ty) : Seg → Nat
  | .row r => r.w τ
  | .blk B => B.tw τ * B.size

/-- Count writes directly, without allocating a list of widths or a
    temporary optional type for every row of every circuit fragment. -/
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

/-- The pointer after the segments `δ`. -/
def Ptr.adv (p : Ptr) (δ : List Seg) : Ptr := ⟨p.k + segsW .K δ, p.e + segsW .E δ⟩

/-! ## The builder monad -/

/-- **A gadget**: from the allocation pointer, its outputs and the segments it emits. -/
def BM (α : Type) : Type := Ptr → α × List Seg

/-- Run `m`, then `f` on its output at the advanced pointer; the segments are concatenated. -/
@[inline] def BM.bind {α β : Type} (m : BM α) (f : α → BM β) : BM β := fun p =>
  let r := m p
  let r' := f r.1 (p.adv r.2)
  (r'.1, r.2 ++ r'.2)

instance : Monad BM where
  pure x := fun _ => (x, [])
  bind := BM.bind

/-- The current pointer. -/
def getPtr : BM Ptr := fun p => (p, [])

/-- Emit a row with no result. -/
def emit (r : Row) : BM Unit := fun _ => ((), [.row r])

/-- Emit a row writing memory `τ`; its result is the cell at the pointer. -/
def rowRes (τ : Ty) (r : Row) : BM Cell := fun p => (⟨τ, p.at τ⟩, [.row r])

/-- Emit a loop block as it is. -/
def emitBlk (B : Block) : BM Unit := fun _ => ((), [.blk B])

/-- Run a list of gadgets in order, collecting their outputs. -/
def seqAll {α : Type} : List (BM α) → BM (List α)
  | [] => pure []
  | m :: ms => do
    let x ← m
    let xs ← seqAll ms
    pure (x :: xs)

/-- `f 0, …, f (n − 1)` in order. -/
def forN {α : Type} (n : Nat) (f : Nat → BM α) : BM (List α) := seqAll ((List.range n).map f)

/-! ## Straight-line primitives (WP-10's operations) -/

/-- The memory of a result computed from operands of memories `a`, `b`: `E` if either is. -/
def jn : Ty → Ty → Ty
  | .K, .K => .K
  | _, _ => .E

/-- `c = a·b + d` in memory `τ` (`K` rows need `K` operands). -/
def mulAdd (τ : Ty) (a b d : Cell) : BM Cell := rowRes τ ⟨.muladd, τ, [a.addr, b.addr, d.addr]⟩

/-- `c = a + k·b + k'` in memory `τ`. -/
def lin (τ : Ty) (k k' : FK) (a b : Cell) : BM Cell := rowRes τ ⟨.lin k k', τ, [a.addr, b.addr]⟩

/-- Assert `gate · a = 0` (`gate` a `K` cell, normally the node flag). -/
def assert0 (a gate : Cell) : BM Unit := emit ⟨.assert0, .K, [a.addr, gate.addr]⟩

/-- `c = a₀ + y·a₁ + y²·a₂` (an `E` cell from three `K` cells). -/
def loadE (a₀ a₁ a₂ : Cell) : BM Cell := rowRes .E ⟨.loadE, .E, [a₀.addr, a₁.addr, a₂.addr]⟩

/-- `c = mem_τ[α]`: the cell of memory `τ` whose address `g^e` is the value of the `K` cell `α`,
searched in `[lo, lo + 2^m)` by the interpreter. -/
def readd (τ : Ty) (lo m : Nat) (α : Cell) : BM Cell := rowRes τ ⟨.readd lo m, τ, [α.addr]⟩

/-- `c = F·a + d`, `F` the glue matrix at the (empty) loop index. -/
def fixmul (τ : Ty) (a d : Cell) : BM Cell := rowRes τ ⟨.fixmul, τ, [a.addr, d.addr]⟩

/-- `a·b + d`, the result's memory the join of the operands'. -/
def mad (a b d : Cell) : BM Cell := mulAdd (jn (jn a.ty b.ty) d.ty) a b d

/-- `a + b`. -/
def add (a b : Cell) : BM Cell := lin (jn a.ty b.ty) 1 0 a b

/-- `a + k'` for a constant `k'`. -/
def addK (a : Cell) (k' : FK) : BM Cell := lin a.ty 0 k' a a

/-- `k · a` for a constant `k` (`a + (k + 1)·a`, characteristic 2). -/
def scale (k : FK) (a : Cell) : BM Cell := lin a.ty (k + 1) 0 a a

/-- The constant `k'` in memory `τ`, from any cell `x` of a memory `τ` may read (`x + x + k'`). -/
def const (τ : Ty) (k' : FK) (x : Cell) : BM Cell := lin τ 1 k' x x

/-- A copy of `a` (`a + 0·a + 0`). -/
def copy (a : Cell) : BM Cell := lin a.ty 0 0 a a

/-- Assert `gate · (a + b) = 0`: `a = b` when the gate is on. -/
def assertEq (a b gate : Cell) : BM Unit := do
  let d ← add a b
  assert0 d gate

/-- Assert `gate · (a + k') = 0`: `a = k'` when the gate is on. -/
def assertEqK (a : Cell) (k' : FK) (gate : Cell) : BM Unit := do
  let d ← addK a k'
  assert0 d gate

/-! ## Computed addresses from bits (for `readd`) -/

/-- `g^e` as a `K` constant. -/
def gpow (e : Nat) : FK := FK.x ^ e

/-- The address `g^(lo + s · Σ_k β_k 2^k)` from bit cells `β_0, β_1, …` (low first; each `0` or
`1`). One `lin` for the first bit (`g^lo + β₀·g^lo(g^s + 1)`), then per bit `u = (g^(s 2^k) + 1)·acc`
and `acc' = β_k·u + acc`. With no bits: the constant `g^lo` from `x`. -/
def gpowBits (lo s : Nat) (x : Cell) : List Cell → BM Cell
  | [] => const .K (gpow lo) x
  | β₀ :: bs => do
    -- lin c = a + k·b + k' with a = b = β₀: (1 + k)·β₀ + k'
    let a₀ ← lin .K (gpow lo * (gpow s + 1) + 1) (gpow lo) β₀ β₀
    gpowBitsGo s 1 a₀ bs
where
  /-- The remaining bits, bit `k` weighing `2^k`. -/
  gpowBitsGo (s k : Nat) (acc : Cell) : List Cell → BM Cell
    | [] => pure acc
    | β :: bs => do
      let u ← lin .K (gpow (s * 2 ^ k)) 0 acc acc
      let acc' ← mulAdd .K β u acc
      gpowBitsGo s (k + 1) acc' bs

/-! ## Loops -/

/-- A template operand. -/
inductive Opd where
  /-- An affine address (WP-10's `Addr`: base and per-dimension strides). -/
  | abs (a : Addr)
  /-- Template row `t`'s result in this iteration (`t` before the reading row). -/
  | cur (t : Nat)
  /-- Template row `t`'s result in the previous iteration (flat order; the prologue at 0). -/
  | prev (t : Nat)
  deriving Repr, Inhabited

/-- A cell as a loop-invariant operand. -/
def Cell.opd (c : Cell) : Opd := .abs c.addr

/-- A template row with symbolic operands. -/
structure LRow where
  /-- The operation. -/
  op : Op
  /-- The result memory. -/
  ty : Ty
  /-- The operands. -/
  args : List Opd
  deriving Repr

instance : Inhabited LRow := ⟨⟨.assert0, .K, []⟩⟩

/-- The row's write of memory `τ` (as `Row.w`). -/
def LRow.w (τ : Ty) (r : LRow) : Nat := Row.w τ ⟨r.op, r.ty, []⟩

/-- Template rows writing memory `τ`. -/
def ltw (τ : Ty) (tpl : List LRow) : Nat := (tpl.map (LRow.w τ)).sum

/-- Template rows before row `t` writing memory `τ`. -/
def lrank (τ : Ty) (tpl : List LRow) (t : Nat) : Nat := ((tpl.take t).map (LRow.w τ)).sum

/-- The strides of a flat index scaled by `w`: `w`, `w·2^D₀`, `w·2^(D₀+D₁)`, … -/
def scaledStrides : List Nat → Nat → List Nat
  | [], _ => []
  | d :: ds, w => w :: scaledStrides ds (w * 2 ^ d)

/-- The address of template row `t`'s results in a loop at `p` (`cur t`). -/
def curAddr (p : Ptr) (dims : List Nat) (tpl : List LRow) (t : Nat) : Addr :=
  let τ := (tpl.getD t default).ty
  ⟨τ, p.at τ + lrank τ tpl t, scaledStrides dims (ltw τ tpl)⟩

/-- An operand resolved for a loop at `p`. -/
def Opd.resolve (p : Ptr) (dims : List Nat) (tpl : List LRow) : Opd → Addr
  | .abs a => a
  | .cur t => curAddr p dims tpl t
  | .prev t =>
    let a := curAddr p dims tpl t
    { a with base := a.base - ltw a.ty tpl }

/-- The loop block at `p`. -/
def mkLoop (p : Ptr) (dims : List Nat) (tpl : List LRow) : Block :=
  ⟨dims, tpl.map fun r => ⟨r.op, r.ty, r.args.map (Opd.resolve p dims tpl)⟩⟩

/-- A loop's results: row `t`'s at flat iteration `jf` is `cell t jf`. -/
structure LoopOut where
  /-- The pointer at the loop's first cell. -/
  p : Ptr
  /-- The loop dimensions. -/
  dims : List Nat
  /-- The template. -/
  tpl : List LRow

/-- Row `t`'s result at flat iteration `jf`. -/
def LoopOut.cell (o : LoopOut) (t jf : Nat) : Cell :=
  let τ := (o.tpl.getD t default).ty
  ⟨τ, o.p.at τ + lrank τ o.tpl t + ltw τ o.tpl * jf⟩

/-- Row `t`'s results as an affine operand (for a later loop over the same dimensions). -/
def LoopOut.addr (o : LoopOut) (t : Nat) : Addr := curAddr o.p o.dims o.tpl t

/-- **A loop block** of dimensions `dims` (log sizes, dimension 0 fastest). -/
def loop (dims : List Nat) (tpl : List LRow) : BM LoopOut := fun p =>
  (⟨p, dims, tpl⟩, [.blk (mkLoop p dims tpl)])

/-- The prologue's row for template row `t`: a copy of `init t` in its memory (none for `assert0`). -/
def prologueRow (init : Nat → Cell) (t : Nat) (r : LRow) : List Seg :=
  match r.op with
  | .assert0 => []
  | _ => [.row ⟨.lin 0 0, r.ty, [(init t).addr, (init t).addr]⟩]

/-- The prologue's rows from template row `t` on. -/
def prologueSegs (init : Nat → Cell) : Nat → List LRow → List Seg
  | _, [] => []
  | t, r :: rs => prologueRow init t r ++ prologueSegs init (t + 1) rs

/-- The prologue of a loop: per writing template row `t` (in order), a copy of `init t` in row
`t`'s memory: the cells the loop's `prev` operands read at iteration `0`. -/
def prologue (tpl : List LRow) (init : Nat → Cell) : BM Unit := fun _ => ((), prologueSegs init 0 tpl)

/-- **A loop with carried values**: the prologue (`init t` for row `t`'s iteration `−1`), then the
loop. -/
def loopP (dims : List Nat) (tpl : List LRow) (init : Nat → Cell) : BM LoopOut := do
  prologue tpl init
  loop dims tpl

/-! ## Programs -/

/-- The longest glue run kept in one block (A23: no self-evaluation, so glue runs are no longer split
by row shape as A20 required; a run is split only past `2^16` rows). -/
def glueCap : Nat := 2 ^ 16

/-- Merge consecutive rows into glue blocks: the rows before the first loop block, and the blocks
(a run longer than `glueCap` rows starts a new glue block). -/
def groupAux : List Seg → List Row × List Block
  | [] => ([], [])
  | .row r :: δ =>
    let g := groupAux δ
    if decide (glueCap ≤ g.1.length) then
      ([r], if g.1.isEmpty then g.2 else ⟨[], g.1⟩ :: g.2)
    else (r :: g.1, g.2)
  | .blk B :: δ => let g := groupAux δ; ([], B :: (if g.1.isEmpty then g.2 else ⟨[], g.1⟩ :: g.2))

/-- **The blocks of the segments**: runs of rows become glue blocks (`dims = []`), split past
`glueCap` rows. -/
def group (δ : List Seg) : List Block :=
  let g := groupAux δ
  if g.1.isEmpty then g.2 else ⟨[], g.1⟩ :: g.2

/-- **The program of a gadget** run from the input counts: its blocks, and as glue (the blocks the
`fixmul` rows self-evaluate) every block without loop dimension. -/
def toProgram {α : Type} (nInK nInE : Nat) (m : BM α) : Program :=
  let bs := group (m ⟨nInK, nInE⟩).2
  ⟨nInK, nInE, bs, (List.range bs.length).filter fun b => (bs.getD b default).dims.isEmpty⟩

/-! ## A fast program check -/

/-- WP-10's `Program.rowOk` for a row whose cells defined before it are `cl τ`, in a block of
dimensions `dims` writing `tw τ` cells per iteration. -/
def rowOkC (cl : Ty → Nat) (dims : List Nat) (tw : Ty → Nat) (r : Row) : Bool :=
  r.typeOk &&
  r.args.all (fun a => decide (a.base + maxExcess a.strides dims (tw a.ty) < cl a.ty)) &&
  match r.op with
  | .readd lo m => decide (lo + 2 ^ m ≤ cl r.ty)
  | _ => true

/-- Every row of a block at `p`. -/
def blockOkAt (p : Ptr) (B : Block) : Bool :=
  (List.range B.tpl.length).all fun t =>
    rowOkC (fun τ => p.at τ + B.rank τ t) B.dims B.tw (B.tpl.getD t default)

/-- **The program check, in one pass** over the segments with the running pointer
(`segsOk_wf`: it implies `Program.wf`). -/
def segsOk : Ptr → List Seg → Bool
  | _, [] => true
  | p, .row r :: δ => rowOkC p.at [] (fun _ => 0) r && segsOk (p.adv [.row r]) δ
  | p, .blk B :: δ => blockOkAt p B && segsOk (p.adv [.blk B]) δ

end Lvm.Loop.Build

end ScopeLvmQBuild
