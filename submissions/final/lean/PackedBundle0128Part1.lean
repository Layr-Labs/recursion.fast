import LvmWiringKC
import LvmFieldCorrect
import LvmKeccakRmfeLit
import LvmSelfEval

section BroadLvmWiring
-- New for lvm2 (roll 8 = B1, B1-S0 skeleton; B-DES §1.1, §1.3, §2; B1-P1P2 §1–§3): the four sparse matrices
-- `W, A, B, D` of a program and its typed layout, the wiring relation, `Φ_Q` (their multilinear extension in
-- 43 variables), the operand class data and the fast evaluator's interface. B1-K owns the evaluator `PhiQC`,
-- its cache and the class check; L-A proves `PhiQC_eq`.

-- ===== merged from `LvmWiringKD` (GOLF module merge: `LvmWiringKD.lean` is now a stub importing `LvmWiring`) =====
section
-- New for lvm2 (roll 8 = B1, B1-K): the matrices' entries read through array caches of the layout (`FL`), and the
-- operand classes fitted to them (`deriveTerms`): `LvmWiring`'s `cacheW` and the class check `PhiCache.okB` run on
-- these, natively, once per program.

/-!
# Fast entries and class fitting

`LvmWiring.instEnts` reads the layout through `List` searches (`Lay.owner?`, `Lay.xchunk?`, `Program.start`): exact,
but quadratic in the block count per entry. `FL` caches the same data in arrays (block starts as prefix sums,
the owners as a sorted interval array, each block's constraint chunks), and `FL.rowEnts`/`FL.auxEnts` compute a
row's entries with the same formulas (**`rowEnts_eq`**, statement in `LvmWiring`, L-A).

**Fitting.** A term's words `ys[jf]` over its row's iterations are fitted, in order, to: an affine map of the
iteration bits (`fitAff`, K1 or K3); a shift on one loop dimension or on the flat index (`fitShift`, K2); a
split into aligned sub-cubes on which the map is affine (`fitSplit`); else points. Every fit is verified on
every iteration, and the class check re-verifies the result, so the fit is a heuristic and not trusted.
-/

set_option autoImplicit false

namespace Lvm.Typed.K

open Lvm.Loop

/-! ## The layout's caches -/

/-- The layout in arrays. -/
structure FL where
  /-- The program. -/
  Q : Program
  /-- The layout. -/
  lay : Lay
  /-- The program's blocks. -/
  qb : Array Block
  /-- Their templates. -/
  tpls : Array (Array Row)
  /-- The layout's block copies. -/
  bl : Array BLay
  /-- `Q.start .K b`, `Q.start .E b`. -/
  stK : Array ℕ
  /-- `Q.start .E b`. -/
  stE : Array ℕ
  /-- Per block and template row, `rank .K t`. -/
  rkK : Array (Array ℕ)
  /-- `rank .E t`. -/
  rkE : Array (Array ℕ)
  /-- The owners of `K` result cells: `(lo, hi, b)` sorted. -/
  ownK : Array (ℕ × ℕ × ℕ)
  /-- The owners of `E` result cells. -/
  ownE : Array (ℕ × ℕ × ℕ)
  /-- The dense and input regions (`lay.dense ++ lay.inp`, in order). -/
  dregs : Array DReg
  /-- Per block (and auxiliary block `nB + k`), its constraint chunks in `lay.xs` order. -/
  xch : Array (Array XChunk)
  /-- Per block, `srcK` as an array. -/
  srcKA : Array (Array CSrc)
  /-- Per block, `srcE` as an array. -/
  srcEA : Array (Array CSrc)
  /-- Per block, `cr` as an array. -/
  crA : Array (Array (Option ℕ))
  /-- The constant regions `(lo, values)` as arrays. -/
  cstA : Array (ℕ × Array FK)

/-- Prefix sums. -/
def psumA (xs : Array ℕ) (a : ℕ) : Array ℕ := Id.run do
  let mut out : Array ℕ := Array.mkEmpty (xs.size + 1)
  let mut s := a
  for x in xs do
    out := out.push s
    s := s + x
  out := out.push s
  return out

/-- **The caches of `(Q, lay)`.** -/
def FL.ofLay (Q : Program) (lay : Lay) : FL :=
  let qb := Q.blocks.toArray
  let tpls := qb.map (·.tpl.toArray)
  let bl := lay.blocks.toArray
  let stK := psumA (qb.map fun B ↦ B.tw .K * B.size) Q.nInK
  let stE := psumA (qb.map fun B ↦ B.tw .E * B.size) Q.nInE
  let rk (τ : Ty) : Array (Array ℕ) := tpls.map fun tp ↦ psumA (tp.map (Row.w τ)) 0
  let own (τ : Ty) : Array (ℕ × ℕ × ℕ) := Id.run do
    let mut out : Array (ℕ × ℕ × ℕ) := #[]
    for b in [0:bl.size] do
      let B := bl.getD b default
      if B.tw τ > 0 then out := out.push (B.st τ, B.st τ + B.tw τ * 2 ^ B.l, b)
    return out
  let nB := bl.size
  let nX := nB + lay.aux.length
  let xch : Array (Array XChunk) := Id.run do
    let mut out : Array (Array XChunk) := Array.replicate nX #[]
    for c in lay.xs do
      if c.blk < nX then out := out.modify c.blk (·.push c)
    return out
  ⟨Q, lay, qb, tpls, bl, stK, stE, rk .K, rk .E, own .K, own .E, (lay.dense ++ lay.inp).toArray, xch,
    bl.map (·.srcK.toArray), bl.map (·.srcE.toArray), bl.map (·.cr.toArray),
    (lay.cst.map fun r ↦ (r.1, r.2.toArray)).toArray⟩

namespace FL

variable (F : FL)

/-- The first owner interval holding `n` (binary search on sorted, disjoint intervals; else linear). -/
def owner (τ : Ty) (n : ℕ) : Option ℕ := Id.run do
  let a := if τ == .K then F.ownK else F.ownE
  let mut lo := 0
  let mut hi := a.size
  let mut guard := a.size + 1
  while lo < hi && guard > 0 do
    let mid := (lo + hi) / 2
    let (l, h, b) := a.getD mid (0, 0, 0)
    if n < l then hi := mid
    else if n ≥ h then lo := mid + 1
    else return some b
    guard := guard - 1
  return none

/-- `lay.cst?`. -/
def cst (n : ℕ) : Option FK :=
  (F.cstA.find? fun r ↦ decide (r.1 ≤ n ∧ n < r.1 + r.2.size)).map fun r ↦ r.2.getD (n - r.1) 0

/-- `lay.dreg?`. -/
def dreg (τ : Ty) (n : ℕ) : Option DReg := F.dregs.find? fun d ↦ d.ty == τ && decide (d.lo ≤ n ∧ n < d.lo + d.n)

/-- `lay.wordD`. -/
def wordD (τ : Ty) (n m : ℕ) : ℕ :=
  match F.dreg τ n with
  | some d => d.word n m
  | none => 0

/-- `lay.wordC`. -/
def wordC (B : BLay) (τ : Ty) (n s jf m : ℕ) : ℕ :=
  match F.dreg τ n with
  | some d => d.word n m
  | none => B.slotWord τ s jf m

/-- `lay.wordK`. -/
def wordK (n : ℕ) : ℕ :=
  match F.owner .K n with
  | some b =>
    let B := F.bl.getD b default
    let off := n - B.stK
    match (F.srcKA.getD b #[]).getD (off % B.twK) default with
    | .slot s => F.wordC B .K n s (off / B.twK) 0
    | .alias tgt => F.wordD .K (tgt.getD (off / B.twK) 0) 0
    | .load _ => 0
  | none => F.wordD .K n 0

/-- `lay.wordE`. -/
def wordE (n m : ℕ) : ℕ :=
  match F.owner .E n with
  | some b =>
    let B := F.bl.getD b default
    let off := n - B.stE
    match (F.srcEA.getD b #[]).getD (off % B.twE) default with
    | .slot s => F.wordC B .E n s (off / B.twE) m
    | .load args => F.wordK ((args.getD m default).at (unflat B.dims (off / B.twE)))
    | .alias _ => 0
  | none => F.wordD .E n m

/-- `lay.cellEnts`. -/
def cellEnts (τ : Ty) (n : ℕ) (w : FE) : List (ℕ × FE) :=
  match τ with
  | .K => match F.cst n with
    | some v => [(F.lay.one, w * FE.ofK v)]
    | none => [(F.wordK n, w)]
  | .E => [(F.wordE n 0, w), (F.wordE n 1, w * FE.y), (F.wordE n 2, w * FE.y * FE.y)]

/-- `lay.slotR` on block `b`'s chunks. -/
def slotR (b r jf : ℕ) : ℕ :=
  match (F.xch.getD b #[]).find? fun c ↦ decide (c.r0 ≤ r ∧ r < c.r0 + c.n) with
  | some c => c.base + (r - c.r0) * 2 ^ c.l + jf
  | none => 0

/-- **The entries of template row `t` of block `b` at iteration `jf`** (`LvmWiring.rowEnts`). -/
def rowEnts (b t jf : ℕ) : List Ent :=
  let Bq := F.qb.getD b default
  let B := F.bl.getD b default
  let row := (F.tpls.getD b #[]).getD t default
  let j := unflat Bq.dims jf
  let x := match (F.crA.getD b #[]).getD t none with
    | some r => F.slotR b r jf
    | none => 0
  let arg (k : ℕ) (w : FE) : List (ℕ × FE) :=
    let a := row.args.getD k default
    F.cellEnts a.ty (a.at j) w
  let ck := F.stK.getD b 0 + Bq.tw .K * jf + (F.rkK.getD b #[]).getD t 0
  let ce := F.stE.getD b 0 + Bq.tw .E * jf + (F.rkE.getD b #[]).getD t 0
  let res : List (ℕ × FE) := F.cellEnts row.ty (match row.ty with | .K => ck | .E => ce) 1
  match row.op with
  | .muladd => tagE 0 x (arg 0 1) ++ tagE 1 x (arg 1 1) ++ tagE 2 x (arg 2 1) ++ tagE 3 x res
  | .lin k k' => tagE 2 x (arg 0 1 ++ arg 1 (FE.ofK k) ++ [(F.lay.one, FE.ofK k')]) ++ tagE 3 x res
  | .assert0 => tagE 0 x (arg 1 1) ++ tagE 1 x (arg 0 1)
  | .fixmul => tagE 2 x (arg 0 (FE.ofK (F.Q.fixMat j)) ++ arg 1 1) ++ tagE 3 x res
  | _ => []

/-- The entries of row `r` of auxiliary block `k` at iteration `j` (`LvmWiring.auxRowEnts`). -/
def auxEnts (k r j : ℕ) : List Ent :=
  let x := F.slotR (F.bl.size + k) r j
  ((F.lay.aux.getD k default).rows.getD r default).ops.flatMap fun e ↦
    tagE e.1 x (match e.2.1 with
      | .word base stride => [(base + stride * j, e.2.2)]
      | .cell a => F.cellEnts a.ty (a.at [j]) e.2.2
      | .one => [(F.lay.one, e.2.2)])

/-- A source's entries. -/
def srcEnts : TSrc → ℕ → List Ent
  | .row b t, jf => F.rowEnts b t jf
  | .aux k r, j => F.auxEnts k r j

/-! ### Cell words with one owner search (B1-IX-S; `LvmQTypedSWire.cellEntsF_eq`) -/

/-- `owner`'s binary search, structural on the guard (`LvmWiring.fl_bsLoop`'s recursion, without loop state). -/
def bsRec (a : Array (ℕ × ℕ × ℕ)) (n : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | _, _, 0 => none
  | lo, hi, g + 1 =>
    if lo < hi then
      let p := a.getD ((lo + hi) / 2) (0, 0, 0)
      if n < p.1 then bsRec a n lo ((lo + hi) / 2) g
      else if p.2.1 ≤ n then bsRec a n ((lo + hi) / 2 + 1) hi g
      else some p.2.2
    else none

/-- `owner` by `bsRec`. -/
def ownerF (τ : Ty) (n : ℕ) : Option ℕ :=
  let a := if τ == .K then F.ownK else F.ownE
  bsRec a n 0 a.size (a.size + 1)

/-- `wordK` on `ownerF`. -/
def wordKF (n : ℕ) : ℕ :=
  match F.ownerF .K n with
  | some b =>
    let B := F.bl.getD b default
    let off := n - B.stK
    match (F.srcKA.getD b #[]).getD (off % B.twK) default with
    | .slot s => F.wordC B .K n s (off / B.twK) 0
    | .alias tgt => F.wordD .K (tgt.getD (off / B.twK) 0) 0
    | .load _ => 0
  | none => F.wordD .K n 0

/-- The words of an `E` cell's three limbs (`wordE n 0`, `1`, `2`) with one owner search. -/
def wordE3 (n : ℕ) : ℕ × ℕ × ℕ :=
  match F.ownerF .E n with
  | some b =>
    let B := F.bl.getD b default
    let off := n - B.stE
    match (F.srcEA.getD b #[]).getD (off % B.twE) default with
    | .slot s => (F.wordC B .E n s (off / B.twE) 0, F.wordC B .E n s (off / B.twE) 1,
        F.wordC B .E n s (off / B.twE) 2)
    | .load args =>
      let j := unflat B.dims (off / B.twE)
      (F.wordKF ((args.getD 0 default).at j), F.wordKF ((args.getD 1 default).at j),
        F.wordKF ((args.getD 2 default).at j))
    | .alias _ => (0, 0, 0)
  | none => (F.wordD .E n 0, F.wordD .E n 1, F.wordD .E n 2)

/-- `cellEnts` on `wordKF` and `wordE3`. -/
def cellEntsF (τ : Ty) (n : ℕ) (w : FE) : List (ℕ × FE) :=
  match τ with
  | .K => match F.cst n with
    | some v => [(F.lay.one, w * FE.ofK v)]
    | none => [(F.wordKF n, w)]
  | .E =>
    let ws := F.wordE3 n
    let wy := w * FE.y
    [(ws.1, w), (ws.2.1, wy), (ws.2.2, wy * FE.y)]

end FL

/-! ## The entries with the writer counts cached (B1-IX-S)

`FL.rowEnts` recomputes `Block.tw` (a sum over the template) at every entry: quadratic in the template (at P20
blocks of 2,384 and 7,069 template rows took 45 of the enumeration's 51 s). `FLF` adds the blocks' writer
counts as arrays; `FLF.rowEnts` is `FL.rowEnts` with them and the cell words of `FL.cellEntsF` (one owner
search per cell; `LvmQTypedSWire.flf_srcEnts`: the same entries). -/

/-- `FL` with every block's writers per iteration (`Block.tw`) as arrays. -/
structure FLF where
  /-- The caches. -/
  F : FL
  /-- `(qb[b]).tw .K`. -/
  twK : Array ℕ
  /-- `(qb[b]).tw .E`. -/
  twE : Array ℕ

/-- **The caches of `(Q, lay)`, with the writer counts.** -/
def FLF.ofLay (Q : Program) (lay : Lay) : FLF :=
  let F := FL.ofLay Q lay
  ⟨F, F.qb.map (·.tw .K), F.qb.map (·.tw .E)⟩

namespace FLF

variable (G : FLF)

/-- `FL.rowEnts`, the writer counts read from the arrays. -/
def rowEnts (b t jf : ℕ) : List Ent :=
  let F := G.F
  let Bq := F.qb.getD b default
  let row := (F.tpls.getD b #[]).getD t default
  let j := unflat Bq.dims jf
  let x := match (F.crA.getD b #[]).getD t none with
    | some r => F.slotR b r jf
    | none => 0
  let arg (k : ℕ) (w : FE) : List (ℕ × FE) :=
    let a := row.args.getD k default
    F.cellEntsF a.ty (a.at j) w
  let ck := F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce := F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res : List (ℕ × FE) := F.cellEntsF row.ty (match row.ty with | .K => ck | .E => ce) 1
  match row.op with
  | .muladd => tagE 0 x (arg 0 1) ++ tagE 1 x (arg 1 1) ++ tagE 2 x (arg 2 1) ++ tagE 3 x res
  | .lin k k' => tagE 2 x (arg 0 1 ++ arg 1 (FE.ofK k) ++ [(F.lay.one, FE.ofK k')]) ++ tagE 3 x res
  | .assert0 => tagE 0 x (arg 1 1) ++ tagE 1 x (arg 0 1)
  | .fixmul => tagE 2 x (arg 0 (FE.ofK (F.Q.fixMat j)) ++ arg 1 1) ++ tagE 3 x res
  | _ => []

/-- `FL.auxEnts` on `cellEntsF`. -/
def auxEnts (k r j : ℕ) : List Ent :=
  let F := G.F
  let x := F.slotR (F.bl.size + k) r j
  ((F.lay.aux.getD k default).rows.getD r default).ops.flatMap fun e ↦
    tagE e.1 x (match e.2.1 with
      | .word base stride => [(base + stride * j, e.2.2)]
      | .cell a => F.cellEntsF a.ty (a.at [j]) e.2.2
      | .one => [(F.lay.one, e.2.2)])

/-- A source's entries (`FL.srcEnts`). -/
def srcEnts : TSrc → ℕ → List Ent
  | .row b t, jf => G.rowEnts b t jf
  | .aux k r, j => G.auxEnts k r j

end FLF

end Lvm.Typed.K
end
-- ===== end of `LvmWiringKD` =====

/-!
# The wiring of a typed program

B-DES §1.1: every constraint row of `Q` (`muladd`, `lin`, `assert0`, `fixmul`) is one slot `x`, and the
relation is, for every slot, `(A z)(x)·(B z)(x) + (D z)(x) + (W z)(x) = 0` in `E` (characteristic 2: signs do
not matter). The matrices are static functions of `(Q, lay)`:

| row | `A` | `B` | `D` | `W` |
|---|---|---|---|---|
| `muladd [a, b, d]` | `a` | `b` | `d` | result |
| `lin k k' [a, b]` | | | `a + k·b + k'·1` | result |
| `assert0 [a, gate]` | `gate` | `a` | | |
| `fixmul [a, d]` | | | `F(j)·a + d` | result |

An operand naming cell `n` of memory `τ` is its words through the layout (`cellEnts`: one for `K`; three limbs
with weights `1, y, y²` for `E`, a virtual `loadE` cell through its operands' words). `loadE` and `readd` rows
have no slot. Auxiliary blocks (`BITS` rows, B1-Q) add their own rows.

* `Ent`, `instEnts`, `auxEnts`, **`ents Q lay`**: the matrices' entries `(o, x, y, c)`;
* `matZ`, **`WiringRel Q lay z`**: the relation; `matMleF`: one matrix's extension at `(r_x, r_y)`;
* **`PhiQF Q lay`** (executable) / **`PhiQ Q lay`** (over `E`): `Φ_Q(o, x, y)`, the sparse multilinear extension of
  the four matrices in `phiVars = 2 + 20 + 21 = 43` variables, `o` lowest (the selector), then `x`, then `y`;
* **the operand class data** (B1-P1P2 §2: K1, K2 with the last-dimension shift, K3 record reads, sub-cube splits,
  points) as `OpClass`, one `CTerm` per term of a row, and **the class check** `PhiCache.okB` against
  `Addr.at` (by enumeration here; B1-K's affine-identity check replaces it);
* **`PhiQC`** (the fast evaluator; stub: the brute-force sum over the cache) and **`PhiQC_eq`** (L-A).
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop LeanVM.Parameters

/-! ## Entries -/

namespace Lay

variable (lay : Lay)

/-- **The words of cell `n` of memory `τ`**, weight `w`: one word for `K` (a constant cell: the word `1`, weight
`w·value`); the three limbs, weights `w, w·y, w·y²`, for `E`. -/
def cellEnts (τ : Ty) (n : ℕ) (w : FE) : List (ℕ × FE) :=
  match τ with
  | .K => match lay.cst? n with
    | some v => [(lay.one, w * FE.ofK v)]
    | none => [(lay.wordK n, w)]
  | .E => [(lay.wordE n 0, w), (lay.wordE n 1, w * FE.y), (lay.wordE n 2, w * FE.y * FE.y)]

/-- Operand `k` of instance `i`, weight `w`. -/
def argEnts (i : Inst) (k : ℕ) (w : FE) : List (ℕ × FE) :=
  lay.cellEnts (i.row.args.getD k default).ty ((i.row.args.getD k default).at i.j) w

/-- The result cell of instance `i`. -/
def resEnts (i : Inst) : List (ℕ × FE) := lay.cellEnts i.row.ty (i.clock i.row.ty) 1

/-- An auxiliary operand at iteration `j`, weight `w`. -/
def aopEnts (j : ℕ) (w : FE) : AOp → List (ℕ × FE)
  | .word base stride => [(base + stride * j, w)]
  | .cell a => lay.cellEnts a.ty (a.at [j]) w
  | .one => [(lay.one, w)]

end Lay

/-- **The entries of one instance** (the table above; `loadE` and `readd` have none). -/
def instEnts (Q : Program) (lay : Lay) (i : Inst) : List Ent :=
  let x := lay.slot i.blk i.t i.jf
  match i.row.op with
  | .muladd => tagE 0 x (lay.argEnts i 0 1) ++ tagE 1 x (lay.argEnts i 1 1) ++ tagE 2 x (lay.argEnts i 2 1) ++
      tagE 3 x (lay.resEnts i)
  | .lin k k' => tagE 2 x (lay.argEnts i 0 1 ++ lay.argEnts i 1 (FE.ofK k) ++ [(lay.one, FE.ofK k')]) ++
      tagE 3 x (lay.resEnts i)
  | .assert0 => tagE 0 x (lay.argEnts i 1 1) ++ tagE 1 x (lay.argEnts i 0 1)
  | .fixmul => tagE 2 x (lay.argEnts i 0 (FE.ofK (Q.fixMat i.j)) ++ lay.argEnts i 1 1) ++ tagE 3 x (lay.resEnts i)
  | _ => []

/-- The entries of template row `t` of block `b` at iteration `jf`. -/
def rowEnts (Q : Program) (lay : Lay) (b t jf : ℕ) : List Ent := instEnts Q lay (Q.inst b jf t)

/-- The entries of row `r` of auxiliary block `k` at iteration `j`. -/
def auxRowEnts (lay : Lay) (k r j : ℕ) : List Ent :=
  ((lay.aux.getD k default).rows.getD r default).ops.flatMap fun e ↦
    tagE e.1 (lay.auxSlot k r j) (lay.aopEnts j e.2.2 e.2.1)

/-- The auxiliary blocks' entries. -/
def auxEnts (lay : Lay) : List Ent :=
  (List.range lay.aux.length).flatMap fun k ↦
    (List.range (2 ^ (lay.aux.getD k default).l)).flatMap fun j ↦
      (List.range (lay.aux.getD k default).rows.length).flatMap fun r ↦ auxRowEnts lay k r j

/-- **The matrices' entries** of `(Q, lay)`: every instance's, then the auxiliary rows'. -/
def ents (Q : Program) (lay : Lay) : List Ent := Q.insts.flatMap (instEnts Q lay) ++ auxEnts lay

/-! ## The evaluator (classes in `LvmWiringKT`, fitting in `LvmWiringKD`, kernels in `LvmWiringK`, compiler in
`LvmWiringKC`) -/

/-- A row's entries at an iteration. -/
def srcEnts (Q : Program) (lay : Lay) : TSrc → ℕ → List Ent
  | .row b t, jf => rowEnts Q lay b t jf
  | .aux k r, j => auxRowEnts lay k r j

/-- `log₂` of a row's iterations. -/
def srcL (Q : Program) (lay : Lay) : TSrc → ℕ
  | .row b _ => (Q.blk b).lsize
  | .aux k _ => (lay.aux.getD k default).l

/-- The rows of `(Q, lay)`: template rows block by block, then the auxiliary rows. -/
def rowsOf (Q : Program) (lay : Lay) : List TSrc :=
  (List.range Q.blocks.length).flatMap (fun b ↦ (List.range (Q.blk b).tpl.length).map (TSrc.row b)) ++
    (List.range lay.aux.length).flatMap fun k ↦ (List.range (lay.aux.getD k default).rows.length).map (TSrc.aux k)

namespace K

/-! ## Loops of `FL.ofLay` -/

theorem fl_getD_ge {α : Type} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem fl_psum_loop (L : List ℕ) (out : Array ℕ) (s : ℕ) :
    (forIn (m := Id) L (out, s) fun x (st : Array ℕ × ℕ) => pure (ForInStep.yield (st.1.push st.2, st.2 + x))) =
      ((out.toList ++ (List.range L.length).map fun i ↦ s + (L.take i).sum).toArray, s + L.sum) := by
  induction L generalizing out s with
  | nil => simp only [List.forIn_pure_yield_eq_foldl, List.foldl_nil, List.take_nil, List.sum_nil, add_zero, List.length_nil, List.range_zero, List.map_nil, List.append_nil, Array.toArray_toList]; rfl
  | cons x L ih =>
    rw [List.forIn_cons]
    refine (ih (out.push s) (s + x)).trans ?_
    refine Prod.ext ?_ (by simp only [Nat.add_assoc, List.sum_cons, Nat.add_left_cancel_iff])
    simp only [Array.toList_push, List.length_cons]
    rw [List.range_succ_eq_map]
    simp only [Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append, List.map_cons, List.take_zero, List.sum_nil, add_zero, List.map_map, Array.mk.injEq, List.append_cancel_left_eq, List.cons.injEq, List.map_inj_left, List.mem_range, Function.comp_apply, Nat.succ_eq_add_one, List.take_succ_cons, List.sum_cons, Nat.add_left_cancel_iff, implies_true, and_self]

theorem fl_psumA_toList (xs : Array ℕ) (a : ℕ) :
    (psumA xs a).toList = (List.range (xs.size + 1)).map fun i ↦ a + (xs.toList.take i).sum := by
  rcases xs with ⟨L⟩
  unfold psumA
  simp only [Id.run, List.forIn_toArray]
  rw [fl_psum_loop]
  change (Array.push _ _).toList = _
  simp only [List.size_toArray, Array.mkEmpty_eq, Array.toList_empty, List.nil_append, List.push_toArray, List.range_succ, List.map_append, List.map_cons, List.take_length, List.map_nil]

theorem fl_psumA_getD (xs : Array ℕ) (a i : ℕ) (hi : i ≤ xs.size) :
    (psumA xs a).getD i 0 = a + (xs.toList.take i).sum := by
  have h1 : i < (psumA xs a).size := by
    rw [← Array.length_toList, fl_psumA_toList]; simp only [List.length_map, List.length_range, Order.lt_add_one_iff]; (clear * - hi; omega)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some, ← Array.getElem_toList]
  simp only [fl_psumA_toList, List.getElem_map, List.getElem_range]

theorem fl_forIn_push {α β : Type} (L : List α) (out : Array β) (P : α → Prop) [DecidablePred P] (g : α → β) :
    (forIn (m := Id) L out fun b s ↦ if P b then pure (ForInStep.yield (s.push (g b))) else pure (ForInStep.yield s)) =
      (out.toList ++ L.filterMap fun b ↦ if P b then some (g b) else none).toArray := by
  induction L generalizing out with
  | nil => simp only [List.forIn_nil, List.filterMap_nil, List.append_nil, Array.toArray_toList]; rfl
  | cons x L ih =>
    rw [List.forIn_cons]
    by_cases h : P x
    · simp only [h, ↓reduceIte]; refine (ih (out.push (g x))).trans ?_; simp only [Array.toList_push, List.append_assoc, List.cons_append, List.nil_append, h, ↓reduceIte, Option.some.injEq, List.filterMap_cons_some]
    · simp only [h, ↓reduceIte]; refine (ih out).trans ?_; simp only [h, ↓reduceIte, List.filterMap_cons_none]

/-- The owner intervals of the layout's blocks (nonempty ones). -/
def fl_ownL (lay : Lay) (τ : Ty) : List (ℕ × ℕ × ℕ) :=
  (List.range lay.blocks.length).filterMap fun b ↦
    if (lay.blocks.getD b default).tw τ > 0 then
      some ((lay.blocks.getD b default).st τ,
        (lay.blocks.getD b default).st τ + (lay.blocks.getD b default).tw τ * 2 ^ (lay.blocks.getD b default).l, b)
    else none

theorem fl_ownK (Q : Program) (lay : Lay) : (FL.ofLay Q lay).ownK = (fl_ownL lay .K).toArray := by
  conv => lhs; simp only [FL.ofLay, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  rw [fl_forIn_push]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, gt_iff_lt, Std.Legacy.Range.size, List.size_toArray, tsub_zero, add_tsub_cancel_right, Nat.div_one, List.nil_append, fl_ownL, List.getD_eq_getElem?_getD, List.range_eq_range']

theorem fl_ownE (Q : Program) (lay : Lay) : (FL.ofLay Q lay).ownE = (fl_ownL lay .E).toArray := by
  conv => lhs; simp only [FL.ofLay, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  rw [fl_forIn_push]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, gt_iff_lt, Std.Legacy.Range.size, List.size_toArray, tsub_zero, add_tsub_cancel_right, Nat.div_one, List.nil_append, fl_ownL, List.getD_eq_getElem?_getD, List.range_eq_range']

theorem fl_owner?_ownL (lay : Lay) (τ : Ty) (n : ℕ) :
    lay.owner? τ n = ((fl_ownL lay τ).find? fun x ↦ decide (x.1 ≤ n ∧ n < x.2.1)).map (·.2.2) := by
  unfold Lay.owner? fl_ownL
  generalize List.range lay.blocks.length = L
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.filterMap_cons, List.find?_cons]
    by_cases h : (lay.blocks.getD b default).tw τ > 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), List.find?_cons]
      by_cases hq : (lay.blocks.getD b default).st τ ≤ n ∧
          n < (lay.blocks.getD b default).st τ + (lay.blocks.getD b default).tw τ * 2 ^ (lay.blocks.getD b default).l
      · rw [decide_eq_true hq]; rfl
      · rw [decide_eq_false hq]; exact ih
    · have h0 : (lay.blocks.getD b default).tw τ = 0 := by (clear * - h; omega)
      have hq : ¬ ((lay.blocks.getD b default).st τ ≤ n ∧
          n < (lay.blocks.getD b default).st τ + (lay.blocks.getD b default).tw τ * 2 ^ (lay.blocks.getD b default).l) := by
        rw [h0]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - lay b τ n; omega))
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), decide_eq_false hq]; exact ih

theorem fl_forIn_modify (N : ℕ) (L : List XChunk) (out : Array (Array XChunk)) (hN : out.size = N) :
    (forIn (m := Id) L out fun c s ↦
      if c.blk < N then pure (ForInStep.yield (s.modify c.blk fun x ↦ x.push c)) else pure (ForInStep.yield s)).size = N ∧
    ∀ b < N, ((forIn (m := Id) L out fun c s ↦
      if c.blk < N then pure (ForInStep.yield (s.modify c.blk fun x ↦ x.push c)) else pure (ForInStep.yield s)).getD b #[]).toList =
      (out.getD b #[]).toList ++ L.filter (·.blk == b) := by
  induction L generalizing out with
  | nil => exact ⟨hN, fun b _ ↦ by simp only [List.forIn_nil, Array.getD_eq_getD_getElem?, List.filter_nil, List.append_nil, Array.toList_inj]; rfl⟩
  | cons c L ih =>
    rw [List.forIn_cons]
    by_cases h : c.blk < N
    · simp only [h, ↓reduceIte]
      obtain ⟨ih1, ih2⟩ := ih (out.modify c.blk fun x ↦ x.push c) (by simp only [Array.size_modify, hN])
      refine ⟨ih1, fun b hb ↦ (ih2 b hb).trans ?_⟩
      by_cases hcb : c.blk = b
      · subst hcb; simp only [Array.getD_eq_getD_getElem?, Array.size_modify, hN, h, getElem?_pos, Array.getElem_modify_self, Option.getD_some, Array.toList_push, List.append_assoc, List.cons_append, List.nil_append, BEq.rfl, List.filter_cons_of_pos]
      · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, hcb, ↓reduceIte, beq_iff_eq, not_false_eq_true, List.filter_cons_of_neg]
    · simp only [h, ↓reduceIte]
      obtain ⟨ih1, ih2⟩ := ih out hN
      refine ⟨ih1, fun b hb ↦ (ih2 b hb).trans ?_⟩
      have : (c.blk == b) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; (clear * - h ih1 hb; omega)
      simp only [Array.getD_eq_getD_getElem?, this, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]

theorem fl_xch (Q : Program) (lay : Lay) (b : ℕ) (hb : b < lay.blocks.length + lay.aux.length) :
    ((FL.ofLay Q lay).xch.getD b #[]).toList = lay.xs.filter (·.blk == b) := by
  conv => lhs; simp only [FL.ofLay, Id.run, bind_pure]
  rw [(fl_forIn_modify _ lay.xs _ (by simp only [List.size_toArray, Array.size_replicate, Nat.add_left_cancel_iff])).2 b (by simpa only [List.size_toArray] using hb)]
  simp only [List.size_toArray, Array.getD_eq_getD_getElem?, Array.size_replicate, hb, getElem?_pos, Array.getElem_replicate, Option.getD_some, Array.toList_empty, List.nil_append]

/-! ## The owner search -/

def fl_bsLoop (a : Array (ℕ × ℕ × ℕ)) (n lo0 hi0 g0 : ℕ) : Option ℕ := Id.run do
  let mut lo := lo0
  let mut hi := hi0
  let mut guard := g0
  while lo < hi && guard > 0 do
    let mid := (lo + hi) / 2
    let (l, h, b) := a.getD mid (0, 0, 0)
    if n < l then hi := mid
    else if n ≥ h then lo := mid + 1
    else return some b
    guard := guard - 1
  return none

theorem fl_owner_bs (F : FL) (τ : Ty) (n : ℕ) :
    F.owner τ n = fl_bsLoop (if τ == .K then F.ownK else F.ownE) n 0 (if τ == .K then F.ownK else F.ownE).size
      ((if τ == .K then F.ownK else F.ownE).size + 1) := rfl

theorem fl_loop_unfold {β : Type} (b : β) (f : Unit → β → Id (ForInStep β)) :
    forIn (m := Id) Lean.Loop.mk b f =
      (match f () b with | .done v => pure v | .yield v => forIn (m := Id) Lean.Loop.mk v f) := by
  show Lean.Loop.forIn _ _ _ = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  rfl

theorem fl_bsLoop_eq (a : Array (ℕ × ℕ × ℕ)) (n lo hi g : ℕ) : fl_bsLoop a n lo hi g =
    if lo < hi ∧ 0 < g then
      (if n < (a.getD ((lo + hi) / 2) (0, 0, 0)).1 then fl_bsLoop a n lo ((lo + hi) / 2) (g - 1)
       else if (a.getD ((lo + hi) / 2) (0, 0, 0)).2.1 ≤ n then fl_bsLoop a n ((lo + hi) / 2 + 1) hi (g - 1)
       else some (a.getD ((lo + hi) / 2) (0, 0, 0)).2.2)
    else none := by
  have hg : a.getD ((lo + hi) / 2) (0, 0, 0) =
      (if h : (lo + hi) / 2 < a.size then a.getInternal ((lo + hi) / 2) h else (0, 0, 0)) := rfl
  rw [hg]
  conv_lhs => unfold fl_bsLoop
  dsimp only [Id.run]
  rw [fl_loop_unfold]
  dsimp only
  generalize (if h : (lo + hi) / 2 < a.size then a.getInternal ((lo + hi) / 2) h else (0, 0, 0)) = p
  obtain ⟨l, h, b⟩ := p
  by_cases h1 : lo < hi ∧ 0 < g
  · have h1' : (decide (lo < hi) && decide (g > 0)) = true := by simp only [h1.1, decide_true, gt_iff_lt, h1.2, Bool.and_self]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1')]
    by_cases h2 : n < l
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]
      by_cases h3 : h ≤ n
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true (show n ≥ h from h3))]; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false (show ¬ n ≥ h from h3))]; rfl
  · have h1' : (decide (lo < hi) && decide (g > 0)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; (clear * - h1; omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (by simp only [gt_iff_lt, h1', Bool.false_eq_true])]
    rfl

/-- The binary search finds the first interval holding `n` on sorted, disjoint intervals. -/
theorem fl_bsLoop_spec (a : Array (ℕ × ℕ × ℕ)) (n : ℕ) (hs : a.toList.Pairwise fun x y ↦ x.2.1 ≤ y.1)
    (hw : ∀ x ∈ a.toList, x.1 ≤ x.2.1) :
    fl_bsLoop a n 0 a.size (a.size + 1) = (a.toList.find? fun x ↦ decide (x.1 ≤ n ∧ n < x.2.1)).map (·.2.2) := by
  have hs' : ∀ i j (hij : i < j) (hj : j < a.size), a[i].2.1 ≤ a[j].1 := by
    intro i j hij hj
    have := List.pairwise_iff_getElem.mp hs i j (by simp only [Array.length_toList]; (clear * - hij hj; omega)) (by simpa only [Array.length_toList] using hj) hij
    simpa only [ge_iff_le, Array.getElem_toList] using this
  have hw' : ∀ i (hi : i < a.size), a[i].1 ≤ a[i].2.1 := fun i hi ↦ hw _ (by simp only [Array.mem_toList_iff, Array.getElem_mem])
  -- the holder of `n` is unique
  have huniq : ∀ i j (hi : i < a.size) (hj : j < a.size), a[i].1 ≤ n → n < a[i].2.1 → a[j].1 ≤ n →
      n < a[j].2.1 → i = j := by
    intro i j hi hj h1 h2 h3 h4
    rcases Nat.lt_trichotomy i j with h | h | h
    · have := hs' i j h hj; (clear * - hi hj h2 h3 h this; omega)
    · exact h
    · have := hs' j i h hi; (clear * - hi hj h1 h4 h this; omega)
  suffices H : ∀ g lo hi, hi ≤ a.size → hi - lo < g →
      (∀ i (h : i < a.size), a[i].1 ≤ n → n < a[i].2.1 → lo ≤ i ∧ i < hi) →
      fl_bsLoop a n lo hi g = (a.toList.find? fun x ↦ decide (x.1 ≤ n ∧ n < x.2.1)).map (·.2.2) from
    H _ _ _ le_rfl (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - a; omega))) (fun i h _ _ ↦ ⟨Nat.zero_le _, h⟩)
  intro g
  induction g with
  | zero => intro lo hi _ h; (clear * - h; omega)
  | succ g ih =>
    intro lo hi hhi hg hinv
    rw [fl_bsLoop_eq]
    by_cases h1 : lo < hi
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, Nat.succ_pos g⟩)]
      have hm : (lo + hi) / 2 < a.size := by (clear * - hhi h1; omega)
      have hlm : lo ≤ (lo + hi) / 2 := by (clear * - h1; omega)
      have hmh : (lo + hi) / 2 < hi := by (clear * - h1 hlm; omega)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm, Option.getD_some, Nat.add_sub_cancel]
      by_cases h2 : n < a[(lo + hi) / 2].1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        refine ih _ _ (by (clear * - hm; omega)) (by (clear * - hg h1 hm hlm hmh; omega)) fun i hi' h3 h4 ↦ ⟨(hinv i hi' h3 h4).1, ?_⟩
        by_contra hc
        rcases Nat.lt_or_ge ((lo + hi) / 2) i with h5 | h5
        · have := hs' _ _ h5 hi'; have := hw' _ hm; (clear h1 h4 hc hg hhi hinv hlm hmh hs hs' huniq hw hw' ih; omega)
        · have : i = (lo + hi) / 2 := by (clear * - hm hi' hc h5; omega)
          subst this; (clear * - hm h2 hi' h3; omega)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        by_cases h3 : a[(lo + hi) / 2].2.1 ≤ n
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
          refine ih _ _ hhi (by (clear * - hg h1 hm hmh; omega)) fun i hi' h4 h5 ↦ ⟨?_, (hinv i hi' h4 h5).2⟩
          by_contra hc
          rcases Nat.lt_or_ge i ((lo + hi) / 2) with h6 | h6
          · have := hs' _ _ h6 hm; have := hw' _ hm; (clear h1 h2 h4 hc hg hhi hinv hlm hmh hs hs' huniq hw hw' ih; omega)
          · have : i = (lo + hi) / 2 := by (clear * - hm hi' hc h6; omega)
            subst this; (clear * - hm h3 hi' h5; omega)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
          have hP : a[(lo + hi) / 2].1 ≤ n ∧ n < a[(lo + hi) / 2].2.1 := ⟨by (clear * - hm h2; omega), by (clear * - hm h3; omega)⟩
          have : a.toList.find? (fun x ↦ decide (x.1 ≤ n ∧ n < x.2.1)) = some a[(lo + hi) / 2] := by
            rw [List.find?_eq_some_iff_getElem]
            refine ⟨by simpa only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] using hP, (lo + hi) / 2, by simpa only [Array.length_toList] using hm, by simp only [Array.getElem_toList], fun j hj ↦ ?_⟩
            have hj' : j < a.size := by (clear * - hm hj; omega)
            simp only [Array.getElem_toList, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
            intro hc
            have := huniq _ _ hj' hm hc.1 hc.2 hP.1 hP.2
            (clear * - hm hj this; omega)
          rw [this]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h1 h.1)]
      symm
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hi' : i < a.size := by simpa only [Array.length_toList] using hi
      simp only [Array.getElem_toList, decide_eq_true_eq]
      intro hc
      have := hinv i hi' hc.1 hc.2
      (clear * - h1 hi this; omega)

/-- `blocksOk` makes the blocks' cell ranges consecutive: each block's range ends before the next ones start. -/
theorem fl_blocksOk_chain (nInK : ℕ) (xs : List XChunk) (τ : Ty) :
    ∀ (Bs : List BLay) (Bqs : List Block) (b sK sE : ℕ), blocksOk nInK xs b sK sE Bs Bqs = true →
      (∀ B ∈ Bs, (match τ with | .K => sK | .E => sE) ≤ B.st τ) ∧
        Bs.Pairwise fun B B' ↦ B.st τ + B.tw τ * 2 ^ B.l ≤ B'.st τ := by
  intro Bs
  induction Bs with
  | nil => intro _ _ _ _ _; exact ⟨by simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true], List.Pairwise.nil⟩
  | cons B Bs ih =>
    intro Bqs b sK sE h
    cases Bqs with
    | nil => simp only [blocksOk, Bool.false_eq_true] at h
    | cons Bq Bqs =>
      simp only [blocksOk, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hK⟩, hE⟩, htK⟩, htE⟩, -⟩, -⟩, -⟩, -⟩, hrest⟩ := h
      obtain ⟨ih1, ih2⟩ := ih Bqs _ _ _ hrest
      have hl : 2 ^ B.l = Bq.size := by simp only [BLay.l, hd, Block.size, Block.lsize]
      refine ⟨?_, List.Pairwise.cons ?_ ih2⟩
      · intro B' hB'
        rcases List.mem_cons.mp hB' with rfl | hB'
        · cases τ <;> simp only [BLay.st, hK, Std.le_refl, hE]
        · have := ih1 B' hB'
          cases τ <;> simp only [BLay.st] at this ⊢ <;> (clear * - this; omega)
      · intro B' hB'
        have := ih1 B' hB'
        cases τ <;> simp only [BLay.st, BLay.tw, hl] at this ⊢ <;> (clear * - hK this hE; omega)

theorem fl_ownL_sorted (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (τ : Ty) :
    (fl_ownL lay τ).Pairwise fun x y ↦ x.2.1 ≤ y.1 := by
  have hb : blocksOk lay.nInK lay.xs 0 Q.nInK Q.nInE lay.blocks Q.blocks = true := by
    have h := hlay
    simp only [Lay.Ok, Lay.okB, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2
  have hp := (fl_blocksOk_chain _ _ τ _ _ _ _ _ hb).2
  rw [List.pairwise_iff_getElem] at hp
  unfold fl_ownL
  refine List.Pairwise.filterMap (R := fun i j ↦ i < j ∧ j < lay.blocks.length) _ ?_ ?_
  · intro i j ⟨hij, hj⟩ x hx y hy
    split at hx <;> split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hx hy
    subst hx hy
    have := hp i j (by (clear * - hij hj; omega)) hj hij
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < lay.blocks.length by (clear * - hij hj; omega)), Option.getD_some, List.getElem?_eq_getElem hj, ge_iff_le] using this
  · exact (List.pairwise_lt_range).imp_of_mem fun _ hb h ↦ ⟨h, List.mem_range.mp hb⟩

theorem fl_ownL_wf (lay : Lay) (τ : Ty) : ∀ x ∈ fl_ownL lay τ, x.1 ≤ x.2.1 := by
  intro x hx
  simp only [fl_ownL, List.mem_filterMap] at hx
  obtain ⟨b, -, hb⟩ := hx
  split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
  subst hb; simp only [List.getD_eq_getElem?_getD, le_add_iff_nonneg_right, zero_le]

section
variable (Q : Program) (lay : Lay)

/-! ## The caches -/

theorem fl_bl_getD (b : ℕ) : (FL.ofLay Q lay).bl.getD b default = lay.blocks.getD b default := by
  simp only [FL.ofLay, List.map_toArray, List.map_map, List.size_toArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray, gt_iff_lt, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one, bind_pure, List.getD_eq_getElem?_getD]

theorem fl_qb_getD (b : ℕ) : (FL.ofLay Q lay).qb.getD b default = Q.blk b := by
  simp only [FL.ofLay, List.map_toArray, List.map_map, List.size_toArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray, gt_iff_lt, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one, bind_pure, Program.blk, List.getD_eq_getElem?_getD]

theorem fl_srcKA_getD (b i : ℕ) (d : CSrc) :
    ((FL.ofLay Q lay).srcKA.getD b #[]).getD i d = (lay.blocks.getD b default).srcK.getD i d := by
  simp only [FL.ofLay, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_map,
    List.getElem?_toArray]
  cases lay.blocks[b]? with
  | none => rfl
  | some B => simp only [Option.map_some, Option.getD_some, List.getElem?_toArray]

theorem fl_srcEA_getD (b i : ℕ) (d : CSrc) :
    ((FL.ofLay Q lay).srcEA.getD b #[]).getD i d = (lay.blocks.getD b default).srcE.getD i d := by
  simp only [FL.ofLay, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_map,
    List.getElem?_toArray]
  cases lay.blocks[b]? with
  | none => rfl
  | some B => simp only [Option.map_some, Option.getD_some, List.getElem?_toArray]

theorem fl_crA_getD (b t : ℕ) :
    ((FL.ofLay Q lay).crA.getD b #[]).getD t none = (lay.blocks.getD b default).cr.getD t none := by
  simp only [FL.ofLay, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_map,
    List.getElem?_toArray]
  cases lay.blocks[b]? with
  | none => rfl
  | some B => simp only [Option.map_some, Option.getD_some, List.getElem?_toArray]

theorem fl_tpls_getD (b t : ℕ) :
    ((FL.ofLay Q lay).tpls.getD b #[]).getD t default = (Q.blk b).tpl.getD t default := by
  simp only [FL.ofLay, Program.blk, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_map,
    List.getElem?_toArray]
  cases Q.blocks[b]? with
  | none => rfl
  | some B => simp only [Option.map_some, Option.getD_some, List.getElem?_toArray]

theorem fl_cst (n : ℕ) : (FL.ofLay Q lay).cst n = lay.cst? n := by
  simp only [FL.cst, Lay.cst?, FL.ofLay, List.find?_toArray, List.find?_map, Option.map_map]
  congr 1
  funext r; simp only [Array.getD_eq_getD_getElem?, Function.comp_apply, List.getElem?_toArray, List.getD_eq_getElem?_getD]

theorem fl_dreg (τ : Ty) (n : ℕ) : (FL.ofLay Q lay).dreg τ n = lay.dreg? τ n := by
  simp only [FL.dreg, Lay.dreg?, FL.ofLay, List.find?_toArray]

theorem fl_wordD (τ : Ty) (n m : ℕ) : (FL.ofLay Q lay).wordD τ n m = lay.wordD τ n m := by
  unfold FL.wordD Lay.wordD; rw [fl_dreg]; rfl

theorem fl_wordC (B : BLay) (τ : Ty) (n s jf m : ℕ) :
    (FL.ofLay Q lay).wordC B τ n s jf m = lay.wordC B τ n s jf m := by
  unfold FL.wordC Lay.wordC; rw [fl_dreg]; rfl

theorem fl_owner_eq (hlay : lay.Ok Q) (τ : Ty) (n : ℕ) : (FL.ofLay Q lay).owner τ n = lay.owner? τ n := by
  rw [fl_owner_bs, fl_owner?_ownL]
  cases τ
  · rw [show (Ty.K == Ty.K) = true from rfl, ite_eq_left_of_eq_true _ _ (eq_self _), fl_ownK,
      fl_bsLoop_spec _ _ (by simpa only using fl_ownL_sorted Q lay hlay .K) (by simpa only [Prod.forall] using fl_ownL_wf lay .K)]
  · rw [show (Ty.E == Ty.K) = false from rfl, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), fl_ownE,
      fl_bsLoop_spec _ _ (by simpa only using fl_ownL_sorted Q lay hlay .E) (by simpa only [Prod.forall] using fl_ownL_wf lay .E)]

theorem fl_wordK (hlay : lay.Ok Q) (n : ℕ) : (FL.ofLay Q lay).wordK n = lay.wordK n := by
  unfold FL.wordK Lay.wordK
  rw [fl_owner_eq Q lay hlay]
  cases lay.owner? .K n with
  | none => exact fl_wordD Q lay _ _ _
  | some b =>
    simp only [fl_bl_getD, fl_srcKA_getD, fl_wordC, fl_wordD]
    rfl

theorem fl_wordE (hlay : lay.Ok Q) (n m : ℕ) : (FL.ofLay Q lay).wordE n m = lay.wordE n m := by
  unfold FL.wordE Lay.wordE
  rw [fl_owner_eq Q lay hlay]
  cases lay.owner? .E n with
  | none => exact fl_wordD Q lay _ _ _
  | some b =>
    simp only [fl_bl_getD, fl_srcEA_getD, fl_wordC, fl_wordK Q lay hlay]
    rfl

theorem fl_cellEnts (hlay : lay.Ok Q) : (FL.ofLay Q lay).cellEnts = lay.cellEnts := by
  funext τ n w
  cases τ
  · simp only [FL.cellEnts, Lay.cellEnts, fl_cst, fl_wordK Q lay hlay]; rfl
  · simp only [FL.cellEnts, Lay.cellEnts, fl_wordE Q lay hlay]

theorem fl_slotR (b r jf : ℕ) (hb : b < lay.blocks.length + lay.aux.length) :
    (FL.ofLay Q lay).slotR b r jf = lay.slotR b r jf := by
  unfold FL.slotR Lay.slotR Lay.xchunk?
  rw [← Array.find?_toList, fl_xch Q lay b hb, List.find?_filter]
  have : (fun c : XChunk ↦ decide ((c.blk == b) = true ∧ decide (c.r0 ≤ r ∧ r < c.r0 + c.n) = true)) =
      fun c ↦ c.blk == b && decide (c.r0 ≤ r ∧ r < c.r0 + c.n) := by
    funext c; by_cases h : c.blk = b <;> simp only [h, BEq.rfl, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, true_and, Bool.true_and, beq_iff_eq, false_and, decide_false, Bool.false_eq, Bool.and_eq_false_imp, decide_eq_false_iff_not, not_lt, IsEmpty.forall_iff]
  rw [this]
  rfl

theorem fl_stK (b : ℕ) (hb : b ≤ Q.blocks.length) : (FL.ofLay Q lay).stK.getD b 0 = Q.start .K b := by
  simp only [FL.ofLay]
  rw [fl_psumA_getD _ _ _ (by simpa only [List.map_toArray, List.size_toArray, List.length_map] using hb)]
  simp only [List.map_toArray, Program.start, Program.nIn, List.map_take, Nat.add_left_cancel_iff]

theorem fl_stE (b : ℕ) (hb : b ≤ Q.blocks.length) : (FL.ofLay Q lay).stE.getD b 0 = Q.start .E b := by
  simp only [FL.ofLay]
  rw [fl_psumA_getD _ _ _ (by simpa only [List.map_toArray, List.size_toArray, List.length_map] using hb)]
  simp only [List.map_toArray, Program.start, Program.nIn, List.map_take, Nat.add_left_cancel_iff]

theorem fl_rkK (b t : ℕ) (hb : b < Q.blocks.length) (ht : t ≤ (Q.blk b).tpl.length) :
    ((FL.ofLay Q lay).rkK.getD b #[]).getD t 0 = (Q.blk b).rank .K t := by
  have hq : Q.blk b = Q.blocks[b] := by simp only [Program.blk, List.getD_eq_getElem?_getD, hb, getElem?_pos, Option.getD_some]
  rw [hq] at ht ⊢
  simp only [FL.ofLay, Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_eq_getElem hb, Option.map_some, Option.getD_some]
  rw [← Array.getD_eq_getD_getElem?, fl_psumA_getD _ _ _ (by simpa only [List.map_toArray, List.size_toArray, List.length_map] using ht)]
  simp only [List.map_toArray, zero_add, Block.rank, List.map_take]

theorem fl_rkE (b t : ℕ) (hb : b < Q.blocks.length) (ht : t ≤ (Q.blk b).tpl.length) :
    ((FL.ofLay Q lay).rkE.getD b #[]).getD t 0 = (Q.blk b).rank .E t := by
  have hq : Q.blk b = Q.blocks[b] := by simp only [Program.blk, List.getD_eq_getElem?_getD, hb, getElem?_pos, Option.getD_some]
  rw [hq] at ht ⊢
  simp only [FL.ofLay, Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_eq_getElem hb, Option.map_some, Option.getD_some]
  rw [← Array.getD_eq_getD_getElem?, fl_psumA_getD _ _ _ (by simpa only [List.map_toArray, List.size_toArray, List.length_map] using ht)]
  simp only [List.map_toArray, zero_add, Block.rank, List.map_take]

theorem fl_cellEnts_app (hlay : lay.Ok Q) (τ : Ty) (n : ℕ) (w : FE) :
    (FL.ofLay Q lay).cellEnts τ n w = lay.cellEnts τ n w := by
  rw [fl_cellEnts Q lay hlay]

theorem fl_lay : (FL.ofLay Q lay).lay = lay := rfl

theorem fl_Q : (FL.ofLay Q lay).Q = Q := rfl

theorem fl_bl_size : (FL.ofLay Q lay).bl.size = lay.blocks.length := by simp only [FL.ofLay, List.map_toArray, List.map_map, List.size_toArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray, gt_iff_lt, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one, bind_pure]

end

end K

/-- **The cached entries are the entries** (statement): on a checked layout. Owner L-A. -/
theorem rowEnts_eq (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (s : TSrc) (jf : ℕ) :
    (K.FL.ofLay Q lay).srcEnts s jf = srcEnts Q lay s jf := by
  cases s with
  | row b t =>
    unfold K.FL.srcEnts srcEnts rowEnts K.FL.rowEnts instEnts Lay.slot
    simp only [K.fl_qb_getD, K.fl_tpls_getD, K.fl_crA_getD, K.fl_cellEnts_app Q lay hlay, K.fl_lay, K.fl_Q,
      Program.inst, Lay.argEnts, Lay.resEnts]
    have hsl : ∀ r, (lay.blocks.getD b default).cr.getD t none = some r →
        (K.FL.ofLay Q lay).slotR b r jf = lay.slotR b r jf := by
      intro r hr
      refine K.fl_slotR Q lay b r jf ?_
      by_contra hb
      rw [K.fl_getD_ge lay.blocks b default (by (clear * - hb; omega))] at hr
      cases hr
    have hbd : ((Q.blk b).tpl.getD t default).op ≠ .assert0 → b < Q.blocks.length ∧ t < (Q.blk b).tpl.length := by
      intro h
      by_contra hc
      apply h
      by_cases ht : t < (Q.blk b).tpl.length
      · have hb : ¬ b < Q.blocks.length := fun hb ↦ hc ⟨hb, ht⟩
        have : Q.blk b = default := K.fl_getD_ge Q.blocks b default (by (clear * - hb; omega))
        rw [this] at ht; cases ht
      · rw [K.fl_getD_ge _ t default (by (clear * - ht; omega))]; rfl
    have hck : ((Q.blk b).tpl.getD t default).op ≠ .assert0 →
        (K.FL.ofLay Q lay).stK.getD b 0 + (Q.blk b).tw Ty.K * jf + ((K.FL.ofLay Q lay).rkK.getD b #[]).getD t 0 =
          Q.start .K b + (Q.blk b).tw .K * jf + (Q.blk b).rank .K t := by
      intro h
      obtain ⟨hb, ht⟩ := hbd h
      rw [K.fl_stK Q lay b hb.le, K.fl_rkK Q lay b t hb ht.le]
    have hce : ((Q.blk b).tpl.getD t default).op ≠ .assert0 →
        (K.FL.ofLay Q lay).stE.getD b 0 + (Q.blk b).tw Ty.E * jf + ((K.FL.ofLay Q lay).rkE.getD b #[]).getD t 0 =
          Q.start .E b + (Q.blk b).tw .E * jf + (Q.blk b).rank .E t := by
      intro h
      obtain ⟨hb, ht⟩ := hbd h
      rw [K.fl_stE Q lay b hb.le, K.fl_rkE Q lay b t hb ht.le]
    clear hbd
    generalize hc : (lay.blocks.getD b default).cr.getD t none = c at hsl
    generalize (Q.blk b).tpl.getD t default = row at hck hce
    obtain ⟨op, ty, args⟩ := row
    rcases c with _ | r
    · cases op <;> cases ty <;> simp only [Inst.clock, ne_eq, reduceCtorEq, not_false_eq_true, hck, hce]
    · cases op <;> cases ty <;> simp only [Inst.clock, ne_eq, reduceCtorEq, not_false_eq_true, hck, hce, hsl r rfl]
  | aux k r =>
    unfold K.FL.srcEnts srcEnts auxRowEnts K.FL.auxEnts Lay.auxSlot
    simp only [K.fl_cellEnts_app Q lay hlay, K.fl_lay, K.fl_bl_size]
    by_cases hk : k < lay.aux.length
    · rw [K.fl_slotR Q lay _ r jf (by (clear * - hk; omega))]
      congr 1
    · rw [K.fl_getD_ge lay.aux k default (by (clear * - hk; omega))]
      rfl

/-! ## Helpers for `PhiQC_eq` (prefix `phi_`) -/

theorem phi_foldr_eq_sum {α : Type} (f : α → FE) (l : List α) :
    l.foldr (fun x acc => f x + acc) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, ih, List.map_cons, List.sum_cons]

theorem phi_tplInsts (b jf : ℕ) (j : List ℕ) : ∀ (rs : List Row) (t k e : ℕ),
    tplInsts b jf j t k e rs = (List.range rs.length).map fun m =>
      (⟨b, jf, j, t + m, rs.getD m default, k + ((rs.take m).map (Row.w .K)).sum,
        e + ((rs.take m).map (Row.w .E)).sum⟩ : Inst)
  | [], _, _, _ => rfl
  | r :: rs, t, k, e => by
    rw [tplInsts, phi_tplInsts b jf j rs, List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    simp only [Function.comp, List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
      Inst.mk.injEq, true_and]
    refine ⟨by (clear * - t m; omega), by (clear * - k r m rs; omega), by (clear * - e r m rs; omega)⟩

theorem phi_insts (Q : Program) : Q.insts = (List.range Q.blocks.length).flatMap fun b =>
    (List.range (2 ^ (Q.blk b).lsize)).flatMap fun jf => (List.range (Q.blk b).tpl.length).map (Q.inst b jf) := by
  unfold Program.insts Program.blockInsts
  congr 1; funext b; congr 1; funext jf
  rw [phi_tplInsts]
  apply List.map_congr_left
  intro m _
  simp only [Program.inst, Block.rank, Nat.zero_add]

end Lvm.Typed
end BroadLvmWiring

section BroadPackedBundle0128Part1
section ScopeLvmTypedLHolds
-- New for lvm2 (roll 8 = B1, wave L, L-B): facts of a checked typed layout (`Lay.Ok`) that the typed
-- certificate reads: every matrix entry lies on `Φ_Q`'s cube (`ents_fit`; `phiQ_fold`, `typedSpecR`), and the
-- per-slot facts behind `LvmTyped.holds_of_wiring`.

/-!
# Facts of a checked typed layout

* **`ents_fit`**: on a checked layout every entry of the four matrices has `o < 4`, its slot below `2^20` and its
  word below `2^21`: the entries are indices of `Φ_Q`'s cube of `phiVars = 43` variables.
* **`lh_holds`** (`LvmTyped.holds_of_wiring`): constraint slots are injective (`lh_slot_inj`; auxiliary slots
  differ, `lh_aux_ne_slot`), so a constraint slot's matrices are its instance's entries (`lh_ents_at`), whose words
  are the memory read off `z` (`lh_cellSum`); a `loadE` result's words are its operands' (`lh_wordE_load`), which
  are no constant cells (`lh_loadE_cst`; `wf` gives the three operands).
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop

/-! ## The check, unfolded (helpers `lh_`) -/

theorem lh_ok {Q : Program} {lay : Lay} (hlay : lay.Ok Q) :
    lay.nInK = Q.nInK ∧ lay.nInE = Q.nInE ∧ lay.blocks.length = Q.blocks.length ∧
      blocksOk lay.nInK lay.xs 0 Q.nInK Q.nInE lay.blocks Q.blocks = true ∧
      auxOk lay.xs lay.blocks.length lay.aux = true ∧ xsSorted lay.xs = true ∧
      lay.inp.all dregFits = true ∧ lay.dense.all dregFits = true ∧ lay.one < 2 ^ yVars ∧
      cstOk lay.cst lay.nInK lay.blocks Q.blocks = true := by
  have h : lay.okB Q = true := hlay
  unfold Lay.okB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩

/-- What `blocksOk` checks of one block (block index `b`, first cells `sK`, `sE`). -/
def lh_BOk (nInK : ℕ) (xs : List XChunk) (b sK sE : ℕ) (B : BLay) (Bq : Block) : Prop :=
  B.dims = Bq.dims ∧ B.stK = sK ∧ B.stE = sE ∧ B.twK = Bq.tw .K ∧ B.twE = Bq.tw .E ∧
    tplOk Bq.size nInK Bq.tpl B.cr B.srcK B.srcE 0 = true ∧ B.chK.all (chFits B.l .K) = true ∧
    B.chE.all (chFits B.l .E) = true ∧ chunksCover B.l (xs.filter (·.blk == b)) 0 (nCon Bq) = true

theorem lh_blocksOk_at (nInK : ℕ) (xs : List XChunk) : ∀ (Bs : List BLay) (Bqs : List Block) (b0 sK sE : ℕ),
    blocksOk nInK xs b0 sK sE Bs Bqs = true → Bs.length = Bqs.length ∧ ∀ i < Bs.length,
      lh_BOk nInK xs (b0 + i) (sK + ((Bqs.take i).map fun B ↦ B.tw .K * B.size).sum)
        (sE + ((Bqs.take i).map fun B ↦ B.tw .E * B.size).sum) (Bs.getD i default) (Bqs.getD i default) := by
  intro Bs
  induction Bs with
  | nil =>
    intro Bqs b0 sK sE h
    cases Bqs with
    | nil => exact ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | cons _ _ => simp [blocksOk] at h
  | cons B Bs ih =>
    intro Bqs b0 sK sE h
    cases Bqs with
    | nil => simp [blocksOk] at h
    | cons Bq Bqs =>
      unfold blocksOk at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hK⟩, hE⟩, htK⟩, htE⟩, htpl⟩, hcK⟩, hcE⟩, hcov⟩, hrest⟩ := h
      obtain ⟨ihl, ih2⟩ := ih Bqs _ _ _ hrest
      refine ⟨by simp [ihl], fun i hi ↦ ?_⟩
      cases i with
      | zero => exact ⟨hd, hK, hE, htK, htE, htpl, hcK, hcE, hcov⟩
      | succ i =>
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih2 i (by simpa using hi)
        simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
        refine ⟨a1, ?_, ?_, a4, a5, a6, a7, a8, ?_⟩
        · rw [a2, htK, Nat.add_assoc]
        · rw [a3, htE, Nat.add_assoc]
        · rwa [show b0 + (i + 1) = b0 + 1 + i by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]

/-- **Block `b` of a checked layout** is what `blocksOk` checks. -/
theorem lh_blk {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {b : ℕ} (hb : b < lay.blocks.length) :
    lh_BOk lay.nInK lay.xs b (Q.start .K b) (Q.start .E b) (lay.blocks.getD b default) (Q.blk b) := by
  obtain ⟨-, -, -, h4, -⟩ := lh_ok hlay
  have := (lh_blocksOk_at _ _ _ _ _ _ _ h4).2 b hb
  rwa [Nat.zero_add] at this

theorem lh_auxOk_at (xs : List XChunk) : ∀ (As : List ABlk) (k0 : ℕ), auxOk xs k0 As = true → ∀ k < As.length,
    (∀ r ∈ (As.getD k default).rows, ∀ e ∈ r.ops, e.1 < 4 ∧ aopFits (As.getD k default).l e.2.1 = true) ∧
      chunksCover (As.getD k default).l (xs.filter (·.blk == k0 + k)) 0 (As.getD k default).rows.length = true := by
  intro As
  induction As with
  | nil => intro _ _ k hk; exact absurd hk (Nat.not_lt_zero _)
  | cons A As ih =>
    intro k0 h k hk
    unfold auxOk at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases k with
    | zero => exact ⟨h1, h2⟩
    | succ k =>
      obtain ⟨a1, a2⟩ := ih (k0 + 1) h3 k (by simpa using hk)
      refine ⟨a1, ?_⟩
      rw [List.getD_cons_succ, show k0 + (k + 1) = k0 + 1 + k by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
      exact a2

/-- **Auxiliary block `k` of a checked layout**. -/
theorem lh_aux {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {k : ℕ} (hk : k < lay.aux.length) :
    (∀ r ∈ (lay.aux.getD k default).rows, ∀ e ∈ r.ops, e.1 < 4 ∧ aopFits (lay.aux.getD k default).l e.2.1 = true) ∧
      chunksCover (lay.aux.getD k default).l (lay.xs.filter (·.blk == lay.blocks.length + k)) 0
        (lay.aux.getD k default).rows.length = true :=
  lh_auxOk_at _ _ _ (lh_ok hlay).2.2.2.2.1 k hk

theorem lh_cover_l (l : ℕ) : ∀ (cs : List XChunk) (r n : ℕ), chunksCover l cs r n = true → ∀ c ∈ cs, c.l = l ∧ 0 < c.n
  | [], _, _, _, c, hc => absurd hc List.not_mem_nil
  | c :: cs, r, n, h, d, hd => by
    unfold chunksCover at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨h.1.1.1, h.1.2⟩
    · exact lh_cover_l l cs _ n h.2 d hd

theorem lh_xs_top : ∀ (xs : List XChunk), xsSorted xs = true → ∀ c ∈ xs, c.top ≤ 2 ^ xVars
  | [], _, c, hc => absurd hc List.not_mem_nil
  | [c], h, c', hc => by
    rw [List.mem_singleton] at hc; subst hc
    unfold xsSorted at h; exact of_decide_eq_true h
  | c :: c' :: cs, h, d, hd => by
    unfold xsSorted at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := lh_xs_top (c' :: cs) h.2
    rcases List.mem_cons.mp hd with rfl | hd
    · have h1 := ih c' List.mem_cons_self
      have h2 : c'.base ≤ c'.top := Nat.le_add_right _ _
      (clear * - h h1 h2; omega)
    · exact ih d hd

/-- A chunked slot lies below its chunk's top, hence below `2^xVars`. -/
theorem lh_slotR_lt {Q : Program} {lay : Lay} (hlay : lay.Ok Q) (b r jf : ℕ)
    (hl : ∀ c ∈ lay.xs, c.blk = b → jf < 2 ^ c.l) : lay.slotR b r jf < 2 ^ xVars := by
  unfold Lay.slotR
  split
  · rename_i c hc
    have hm := List.mem_of_find?_eq_some hc
    have hp := List.find?_some hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    have htop := lh_xs_top _ (lh_ok hlay).2.2.2.2.2.1 c hm
    have hj := hl c hm hp.1
    unfold XChunk.top at htop
    have h1 : (r - c.r0) * 2 ^ c.l + jf < c.n * 2 ^ c.l := by
      have : r - c.r0 + 1 ≤ c.n := by (clear * - hp; omega)
      calc (r - c.r0) * 2 ^ c.l + jf < (r - c.r0) * 2 ^ c.l + 2 ^ c.l := by (clear * - hj; omega)
        _ = (r - c.r0 + 1) * 2 ^ c.l := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ c.n * 2 ^ c.l := Nat.mul_le_mul_right _ this
    (clear * - htop h1; omega)
  · exact Nat.two_pow_pos _

/-! ## Words below `2^yVars` -/

theorem lh_getD_bound (L : List ℕ) (K N : ℕ) (hne : 0 < L.length) (h : ∀ b ∈ L, b + K ≤ N) (m : ℕ) :
    L.getD m 0 + K ≤ N := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hm : m < L.length
  · rw [List.getElem?_eq_getElem hm, Option.getD_some]; exact h _ (List.getElem_mem hm)
  · rw [List.getElem?_eq_none (by (clear * - hm; omega)), Option.getD_none, Nat.zero_add]
    have := h _ (List.getElem_mem hne); (clear * - hne this; omega)

theorem lh_limbs_pos (τ : Ty) : 0 < τ.limbs := by cases τ <;> decide

/-- A cell of a fitting region: its word is below `2^yVars`. -/
theorem lh_dword_lt (d : DReg) (hd : dregFits d = true) (n m : ℕ) (h1 : d.lo ≤ n) (h2 : n < d.lo + d.n) :
    d.word n m < 2 ^ yVars := by
  unfold dregFits at hd
  unfold DReg.word
  split
  · rename_i hl
    simp only [hl, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hd
    have := lh_getD_bound d.bases d.n (2 ^ yVars) (by rw [hd.1]; exact lh_limbs_pos _)
      (fun b hb ↦ of_decide_eq_true (hd.2 b hb)) m
    (clear * - h1 h2 this; omega)
  · rename_i hl
    simp only [hl, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨⟨-, hmod⟩, hlen⟩, hall⟩ := hd
    have hpos : 0 < d.lanes := by (clear * - hl hlen; omega)
    have hi : (n - d.lo) % d.lanes < d.laneBases.length := by rw [hlen]; exact Nat.mod_lt _ hpos
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hb := hall _ (List.getElem_mem hi)
    have hq : (n - d.lo) / d.lanes < d.n / d.lanes := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      rw [hq, Nat.mul_div_cancel_left _ hpos, Nat.div_lt_iff_lt_mul hpos]
      rw [hq] at h2; rw [Nat.mul_comm]; (clear * - h1 hi h2 hq; omega)
    (clear * - hi hb hq; omega)

theorem lh_dreg?_some {lay : Lay} {τ : Ty} {n : ℕ} {d : DReg} (h : lay.dreg? τ n = some d) :
    d ∈ lay.dense ++ lay.inp ∧ d.ty = τ ∧ d.lo ≤ n ∧ n < d.lo + d.n := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  exact ⟨hm, hp.1, hp.2.1, hp.2.2⟩

theorem lh_dreg_word_lt {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {τ : Ty} {n : ℕ} {d : DReg}
    (hd : lay.dreg? τ n = some d) (m : ℕ) : d.word n m < 2 ^ yVars := by
  obtain ⟨hm, -, h1, h2⟩ := lh_dreg?_some hd
  obtain ⟨-, -, -, -, -, -, hi, hde, -⟩ := lh_ok hlay
  rw [List.all_eq_true] at hi hde
  rcases List.mem_append.mp hm with hm | hm
  · exact lh_dword_lt d (hde d hm) n m h1 h2
  · exact lh_dword_lt d (hi d hm) n m h1 h2

theorem lh_wordD_lt {Q : Program} {lay : Lay} (hlay : lay.Ok Q) (τ : Ty) (n m : ℕ) : lay.wordD τ n m < 2 ^ yVars := by
  unfold Lay.wordD
  split
  · exact lh_dreg_word_lt hlay ‹_› m
  · exact Nat.two_pow_pos _

theorem lh_slotWord_lt (B : BLay) (τ : Ty) (hch : (B.ch τ).all (chFits B.l τ) = true) (s jf m : ℕ)
    (hjf : jf < 2 ^ B.l) : B.slotWord τ s jf m < 2 ^ yVars := by
  unfold BLay.slotWord
  split
  · rename_i c hc
    have hm := List.mem_of_find?_eq_some hc
    have hp := List.find?_some hc
    simp only [decide_eq_true_eq] at hp
    have hf := List.all_eq_true.mp hch c hm
    unfold chFits at hf
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hf
    have := lh_getD_bound c.bases (c.n * 2 ^ B.l) (2 ^ yVars) (by rw [hf.1]; exact lh_limbs_pos _)
      (fun b hb ↦ of_decide_eq_true (hf.2 b hb)) m
    have h1 : (s - c.s0) * 2 ^ B.l + jf < c.n * 2 ^ B.l := by
      have : s - c.s0 + 1 ≤ c.n := by (clear * - hp; omega)
      calc (s - c.s0) * 2 ^ B.l + jf < (s - c.s0) * 2 ^ B.l + 2 ^ B.l := by (clear * - hjf; omega)
        _ = (s - c.s0 + 1) * 2 ^ B.l := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ c.n * 2 ^ B.l := Nat.mul_le_mul_right _ this
    (clear * - this h1; omega)
  · exact Nat.two_pow_pos _

/-- The owner of a cell: a block whose range holds it. -/
theorem lh_owner?_some {lay : Lay} {τ : Ty} {n b : ℕ} (h : lay.owner? τ n = some b) :
    b < lay.blocks.length ∧ (lay.blocks.getD b default).st τ ≤ n ∧
      n < (lay.blocks.getD b default).st τ + (lay.blocks.getD b default).tw τ * 2 ^ (lay.blocks.getD b default).l := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [decide_eq_true_eq] at hp
  exact ⟨List.mem_range.mp hm, hp⟩

/-- An owned cell's iteration `(n − st) / tw` is below `2^l`. -/
theorem lh_iter_lt {st tw l n : ℕ} (h1 : st ≤ n) (h2 : n < st + tw * 2 ^ l) : (n - st) / tw < 2 ^ l := by
  have hpos : 0 < tw := by
    rcases Nat.eq_zero_or_pos tw with h | h
    · rw [h, Nat.zero_mul] at h2; (clear * - h1 h2; omega)
    · exact h
  rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm]; (clear * - h1 h2; omega)

theorem lh_wordK_lt {Q : Program} {lay : Lay} (hlay : lay.Ok Q) (n : ℕ) : lay.wordK n < 2 ^ yVars := by
  unfold Lay.wordK
  split
  · rename_i b hb
    obtain ⟨hbl, h1, h2⟩ := lh_owner?_some hb
    obtain ⟨-, -, -, -, -, -, hcK, -, -⟩ := lh_blk hlay hbl
    dsimp only
    split
    · unfold Lay.wordC
      split
      · exact lh_dreg_word_lt hlay ‹_› 0
      · exact lh_slotWord_lt _ .K hcK _ _ _ (lh_iter_lt h1 h2)
    · exact lh_wordD_lt hlay _ _ _
    · exact Nat.two_pow_pos _
  · exact lh_wordD_lt hlay _ _ _

theorem lh_wordE_lt {Q : Program} {lay : Lay} (hlay : lay.Ok Q) (n m : ℕ) : lay.wordE n m < 2 ^ yVars := by
  unfold Lay.wordE
  split
  · rename_i b hb
    obtain ⟨hbl, h1, h2⟩ := lh_owner?_some hb
    obtain ⟨-, -, -, -, -, -, -, hcE, -⟩ := lh_blk hlay hbl
    dsimp only
    split
    · unfold Lay.wordC
      split
      · exact lh_dreg_word_lt hlay ‹_› m
      · exact lh_slotWord_lt _ .E hcE _ _ _ (lh_iter_lt h1 h2)
    · exact lh_wordK_lt hlay _
    · exact Nat.two_pow_pos _
  · exact lh_wordD_lt hlay _ _ _

/-- **A cell's words are below `2^yVars`.** -/
theorem lh_cellEnts_lt {Q : Program} {lay : Lay} (hlay : lay.Ok Q) (τ : Ty) (n : ℕ) (w : FE) :
    ∀ p ∈ lay.cellEnts τ n w, p.1 < 2 ^ yVars := by
  intro p hp
  cases τ with
  | K =>
    simp only [Lay.cellEnts] at hp
    cases hc : lay.cst? n with
    | some v =>
      simp only [hc, List.mem_singleton] at hp; subst hp; exact (lh_ok hlay).2.2.2.2.2.2.2.2.1
    | none => simp only [hc, List.mem_singleton] at hp; subst hp; exact lh_wordK_lt hlay n
  | E =>
    simp only [Lay.cellEnts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact lh_wordE_lt hlay _ _

/-! ## The entries -/

theorem lh_mem_tagE {o x : ℕ} {l : List (ℕ × FE)} {e : Ent} (h : e ∈ tagE o x l) : e.o = o ∧ e.x = x ∧ (e.y, e.c) ∈ l := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, rfl, hp⟩

/-- An instance's entries: matrix `o < 4`, its slot, and a word of an operand, the result or the constant `1`. -/
theorem lh_instEnts_mem (Q : Program) (lay : Lay) (i : Inst) {e : Ent} (he : e ∈ instEnts Q lay i) :
    e.o < 4 ∧ e.x = lay.slot i.blk i.t i.jf ∧ (e.y = lay.one ∨ ∃ τ n w, (e.y, e.c) ∈ lay.cellEnts τ n w) := by
  unfold instEnts at he
  split at he
  · simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he <;> obtain ⟨h1, h2, h3⟩ := lh_mem_tagE he <;>
      exact ⟨by (clear * - h1; omega), h2, Or.inr ⟨_, _, _, h3⟩⟩
  · simp only [List.mem_append] at he
    rcases he with he | he <;> obtain ⟨h1, h2, h3⟩ := lh_mem_tagE he
    · refine ⟨by (clear * - h1; omega), h2, ?_⟩
      simp only [List.mem_append, List.mem_singleton] at h3
      rcases h3 with (h3 | h3) | h3
      · exact Or.inr ⟨_, _, _, h3⟩
      · exact Or.inr ⟨_, _, _, h3⟩
      · exact Or.inl (Prod.mk.inj h3).1
    · exact ⟨by (clear * - h1; omega), h2, Or.inr ⟨_, _, _, h3⟩⟩
  · simp only [List.mem_append] at he
    rcases he with he | he <;> obtain ⟨h1, h2, h3⟩ := lh_mem_tagE he <;>
      exact ⟨by (clear * - h1; omega), h2, Or.inr ⟨_, _, _, h3⟩⟩
  · simp only [List.mem_append] at he
    rcases he with he | he <;> obtain ⟨h1, h2, h3⟩ := lh_mem_tagE he
    · refine ⟨by (clear * - h1; omega), h2, ?_⟩
      simp only [List.mem_append] at h3
      rcases h3 with h3 | h3 <;> exact Or.inr ⟨_, _, _, h3⟩
    · exact ⟨by (clear * - h1; omega), h2, Or.inr ⟨_, _, _, h3⟩⟩
  · exact absurd he List.not_mem_nil

theorem lh_getD_mem {α : Type} [Inhabited α] (l : List α) {i : ℕ} (hi : i < l.length) : l.getD i default ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi

/-- Only constraint rows have entries. -/
theorem lh_instEnts_con (Q : Program) (lay : Lay) (i : Inst) {e : Ent} (he : e ∈ instEnts Q lay i) :
    Row.isCon i.row = true := by
  unfold instEnts at he
  unfold Row.isCon
  split at he <;> (rename_i hop; first | rw [hop] | exact absurd he List.not_mem_nil)

/-- The instances of a program: block `b`, iteration `jf`, template row `t`, all in range. -/
theorem lh_mem_insts {Q : Program} {i : Inst} (hi : i ∈ Q.insts) :
    ∃ b < Q.blocks.length, ∃ jf < 2 ^ (Q.blk b).lsize, ∃ t < (Q.blk b).tpl.length, i = Q.inst b jf t := by
  rw [phi_insts] at hi
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hi
  obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := hi
  exact ⟨b, hb, jf, hjf, t, ht, rfl⟩

/-- The chunks of block `b < nB` have the block's iteration count. -/
theorem lh_blk_chunk_l {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {b : ℕ} (hb : b < Q.blocks.length) :
    ∀ c ∈ lay.xs, c.blk = b → c.l = (Q.blk b).lsize ∧ 0 < c.n := by
  intro c hc hcb
  have hb' : b < lay.blocks.length := by rw [(lh_ok hlay).2.2.1]; exact hb
  obtain ⟨hd, -, -, -, -, -, -, -, hcov⟩ := lh_blk hlay hb'
  have := lh_cover_l _ _ _ _ hcov c (List.mem_filter.mpr ⟨hc, by simp [hcb]⟩)
  refine ⟨?_, this.2⟩
  rw [this.1, BLay.l, hd, Block.lsize]

/-- The chunks of auxiliary block `k` have its iteration count. -/
theorem lh_aux_chunk_l {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {k : ℕ} (hk : k < lay.aux.length) :
    ∀ c ∈ lay.xs, c.blk = lay.blocks.length + k → c.l = (lay.aux.getD k default).l ∧ 0 < c.n := by
  intro c hc hcb
  exact lh_cover_l _ _ _ _ (lh_aux hlay hk).2 c (List.mem_filter.mpr ⟨hc, by simp [hcb]⟩)

theorem lh_slot_lt {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {b jf : ℕ} (hb : b < Q.blocks.length)
    (hjf : jf < 2 ^ (Q.blk b).lsize) (t : ℕ) : lay.slot b t jf < 2 ^ xVars := by
  unfold Lay.slot
  split
  · exact lh_slotR_lt hlay _ _ _ fun c hc hcb ↦ by rw [(lh_blk_chunk_l hlay hb c hc hcb).1]; exact hjf
  · exact Nat.two_pow_pos _

/-- **Every entry lies on `Φ_Q`'s cube** (a checked layout): matrix `o < 4`, slot `x < 2^20`, word `y < 2^21`. -/
theorem ents_fit (Q : Program) (lay : Lay) (hlay : lay.Ok Q) :
    ∀ e ∈ ents Q lay, e.o < 4 ∧ e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars := by
  have hone := (lh_ok hlay).2.2.2.2.2.2.2.2.1
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    obtain ⟨b, hb, jf, hjf, t, -, rfl⟩ := lh_mem_insts hi
    obtain ⟨h1, h2, h3⟩ := lh_instEnts_mem Q lay _ he
    refine ⟨h1, h2 ▸ lh_slot_lt hlay hb hjf t, ?_⟩
    rcases h3 with h3 | ⟨τ, n, w, h3⟩
    · rw [h3]; exact hone
    · exact lh_cellEnts_lt hlay τ n w _ h3
  · unfold auxEnts at he
    simp only [List.mem_flatMap, List.mem_range] at he
    obtain ⟨k, hk, j, hj, r, hr, he⟩ := he
    unfold auxRowEnts at he
    obtain ⟨op, hop, he⟩ := List.mem_flatMap.mp he
    obtain ⟨h1, h2, h3⟩ := lh_mem_tagE he
    obtain ⟨ho, hfit⟩ := (lh_aux hlay hk).1 _ (lh_getD_mem _ hr) op hop
    refine ⟨h1 ▸ ho, ?_, ?_⟩
    · rw [h2]
      exact lh_slotR_lt hlay _ _ _ fun c hc hcb ↦ by rw [(lh_aux_chunk_l hlay hk c hc hcb).1]; exact hj
    · obtain ⟨o, a, w⟩ := op
      cases a with
      | word base stride =>
        simp only [Lay.aopEnts, List.mem_singleton, Prod.mk.injEq] at h3
        rw [h3.1]
        unfold aopFits at hfit
        have hfit := of_decide_eq_true hfit
        have : stride * j ≤ stride * (2 ^ (lay.aux.getD k default).l - 1) := Nat.mul_le_mul_left _ (by (clear * - hj; omega))
        (clear * - hfit this; omega)
      | cell a => exact lh_cellEnts_lt hlay _ _ _ _ h3
      | one =>
        simp only [Lay.aopEnts, List.mem_singleton, Prod.mk.injEq] at h3
        rw [h3.1]; exact hone

/-! ## The template walk -/

/-- The constraint rows before row `t`. -/
def lh_cnt (rows : List Row) (t : ℕ) : ℕ := ((rows.take t).filter Row.isCon).length

theorem lh_tplOk_step (size nInK : ℕ) (r : Row) (rs : List Row) (c : Option ℕ) (cr : List (Option ℕ))
    (sK sE : List CSrc) (rC : ℕ) (h : tplOk size nInK (r :: rs) (c :: cr) sK sE rC = true) :
    c = (if Row.isCon r then some rC else none) ∧
      (r.writes = some .K → srcOk r size nInK (sK.getD 0 default) = true) ∧
      (r.writes = some .E → srcOk r size nInK (sE.getD 0 default) = true) ∧
      tplOk size nInK rs cr (sK.drop (r.w .K)) (sE.drop (r.w .E)) (if Row.isCon r then rC + 1 else rC) = true := by
  have hwK : r.writes = some .K → r.w .K = 1 ∧ r.w .E = 0 := fun hw ↦ by simp [Row.w, hw]
  have hwE : r.writes = some .E → r.w .K = 0 ∧ r.w .E = 1 := fun hw ↦ by simp [Row.w, hw]
  have hwN : r.writes = none → r.w .K = 0 ∧ r.w .E = 0 := fun hw ↦ by simp [Row.w, hw]
  unfold tplOk at h
  rcases hw : r.writes with _ | τ
  · rw [hw] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := hwN hw
    refine ⟨h.1, (fun h' ↦ by cases h'), (fun h' ↦ by cases h'), ?_⟩
    rw [h1, h2, List.drop_zero, List.drop_zero]; exact h.2
  · cases τ with
    | K =>
      rw [hw] at h
      obtain ⟨h1, h2⟩ := hwK hw
      cases sK with
      | nil => cases h
      | cons s sK' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨h.1.1, (fun _ ↦ h.1.2), (fun h' ↦ by cases h'), ?_⟩
        rw [h1, h2, List.drop_zero, List.drop_one, List.tail_cons]; exact h.2
    | E =>
      rw [hw] at h
      obtain ⟨h1, h2⟩ := hwE hw
      cases sE with
      | nil => cases h
      | cons s sE' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨h.1.1, (fun h' ↦ by cases h'), (fun _ ↦ h.1.2), ?_⟩
        rw [h1, h2, List.drop_zero, List.drop_one, List.tail_cons]; exact h.2

theorem lh_getD_drop {α : Type} (l : List α) (i j : ℕ) (d : α) : (l.drop i).getD j d = l.getD (i + j) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **The template walk**: row `t`'s constraint rank is the count of constraint rows before it; its source is
the next one of its memory. -/
theorem lh_tplOk (size nInK : ℕ) : ∀ (rows : List Row) (cr : List (Option ℕ)) (sK sE : List CSrc) (rC : ℕ),
    tplOk size nInK rows cr sK sE rC = true → ∀ t < rows.length,
      cr.getD t none = (if Row.isCon (rows.getD t default) then some (rC + lh_cnt rows t) else none) ∧
      ((rows.getD t default).writes = some .K →
        srcOk (rows.getD t default) size nInK (sK.getD ((rows.take t).map (Row.w .K)).sum default) = true) ∧
      ((rows.getD t default).writes = some .E →
        srcOk (rows.getD t default) size nInK (sE.getD ((rows.take t).map (Row.w .E)).sum default) = true) := by
  intro rows
  induction rows with
  | nil => intro _ _ _ _ _ t ht; exact absurd ht (Nat.not_lt_zero _)
  | cons r rs ih =>
    intro cr sK sE rC h t ht
    cases cr with
    | nil => cases rs <;> simp [tplOk] at h
    | cons c cr =>
      obtain ⟨h1, h2, h3, h4⟩ := lh_tplOk_step size nInK r rs c cr sK sE rC h
      cases t with
      | zero =>
        simp only [List.getD_cons_zero, lh_cnt, List.take_zero, List.filter_nil, List.length_nil, Nat.add_zero,
          List.map_nil, List.sum_nil]
        exact ⟨h1, h2, h3⟩
      | succ t =>
        obtain ⟨a1, a2, a3⟩ := ih _ _ _ _ h4 t (by simpa using ht)
        simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
        refine ⟨?_, fun hw ↦ ?_, fun hw ↦ ?_⟩
        · rw [a1]
          unfold lh_cnt
          rw [List.take_succ_cons, List.filter_cons]
          by_cases hc : Row.isCon r = true
          · simp only [hc, ↓reduceIte, List.length_cons]; congr 2; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
          · simp only [hc, ↓reduceIte, Bool.false_eq_true]
        · rw [← lh_getD_drop]; exact a2 hw
        · rw [← lh_getD_drop]; exact a3 hw

theorem lh_cnt_lt (rows : List Row) {t t' : ℕ} (ht : t < rows.length) (htt : t < t')
    (hc : Row.isCon (rows.getD t default) = true) : lh_cnt rows t < ((rows.take t').filter Row.isCon).length := by
  have h1 : ((rows.take (t + 1)).filter Row.isCon).length = lh_cnt rows t + 1 := by
    unfold lh_cnt
    rw [List.take_add_one, List.filter_append, List.length_append, List.getElem?_eq_getElem ht]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some] at hc
    simp [hc]
  have h2 := ((List.take_sublist_take_left (l := rows) (show t + 1 ≤ t' by (clear * - htt; omega))).filter Row.isCon).length_le
  (clear * - h1 h2; omega)

/-- Distinct constraint rows have distinct ranks. -/
theorem lh_cnt_inj (rows : List Row) {t t' : ℕ} (ht : t < rows.length) (ht' : t' < rows.length)
    (hc : Row.isCon (rows.getD t default) = true) (hc' : Row.isCon (rows.getD t' default) = true)
    (h : lh_cnt rows t = lh_cnt rows t') : t = t' := by
  rcases Nat.lt_trichotomy t t' with h1 | h1 | h1
  · have := lh_cnt_lt rows ht h1 hc; unfold lh_cnt at this h; (clear * - h this; omega)
  · exact h1
  · have := lh_cnt_lt rows ht' h1 hc'; unfold lh_cnt at this h; (clear * - h this; omega)

theorem lh_rank_lt (B : Block) (τ : Ty) {t : ℕ} (ht : t < B.tpl.length) (hw : (B.tpl.getD t default).writes = some τ) :
    B.rank τ t < B.tw τ := by
  unfold Block.rank Block.tw
  conv => rhs; rw [← List.take_append_drop t B.tpl, List.drop_eq_getElem_cons ht]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some] at hw
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Row.w, hw, ↓reduceIte]
  (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - τ t B; omega))

/-! ## Chunks and slots -/

theorem lh_cover_mem (l : ℕ) : ∀ (cs : List XChunk) (r n : ℕ), chunksCover l cs r n = true → ∀ ρ, r ≤ ρ → ρ < n →
    ∃ c ∈ cs, c.r0 ≤ ρ ∧ ρ < c.r0 + c.n
  | [], r, n, h, ρ, h1, h2 => by unfold chunksCover at h; rw [beq_iff_eq] at h; omega
  | c :: cs, r, n, h, ρ, h1, h2 => by
    unfold chunksCover at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    by_cases hρ : ρ < r + c.n
    · exact ⟨c, List.mem_cons_self, by (clear * - h1 h; omega), by (clear * - h hρ; omega)⟩
    · obtain ⟨c', hc', h3⟩ := lh_cover_mem l cs _ n h.2 ρ (by (clear * - h hρ; omega)) h2
      exact ⟨c', List.mem_cons_of_mem _ hc', h3⟩

/-- A chunk holding rank `ρ` of block `b` makes `xchunk?` find one. -/
theorem lh_xchunk?_some {lay : Lay} {b ρ : ℕ} (h : ∃ c ∈ lay.xs, c.blk = b ∧ c.r0 ≤ ρ ∧ ρ < c.r0 + c.n) :
    ∃ c, lay.xchunk? b ρ = some c := by
  obtain ⟨c, hc, h1, h2, h3⟩ := h
  have : (lay.xchunk? b ρ).isSome = true := by
    unfold Lay.xchunk?
    rw [List.find?_isSome]
    exact ⟨c, hc, by simp [h1, h2, h3]⟩
  exact Option.isSome_iff_exists.mp this

theorem lh_xchunk?_spec {lay : Lay} {b ρ : ℕ} {c : XChunk} (h : lay.xchunk? b ρ = some c) :
    c ∈ lay.xs ∧ c.blk = b ∧ c.r0 ≤ ρ ∧ ρ < c.r0 + c.n := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  exact ⟨hm, hp.1, hp.2.1, hp.2.2⟩

theorem lh_pairwise_cases {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l →
    a = b ∨ R a b ∨ R b a
  | [], _, _, _, ha, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, ha, hb => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · subst h1; exact Or.inr (Or.inl (h.1 _ h2))
    · subst h2; exact Or.inr (Or.inr (h.1 _ h1))
    · exact lh_pairwise_cases h.2 h1 h2

theorem lh_xs_pairwise : ∀ (xs : List XChunk), xsSorted xs = true → xs.Pairwise fun c c' ↦ c.top ≤ c'.base
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | c :: c' :: cs, h => by
    unfold xsSorted at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := lh_xs_pairwise (c' :: cs) h.2
    refine List.Pairwise.cons (fun d hd ↦ ?_) ih
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h.1
    · have := (List.pairwise_cons.mp ih).1 d hd
      have : c'.base ≤ c'.top := Nat.le_add_right _ _
      (clear hd ih; omega)

theorem lh_mul_add_inj {a a' j j' L : ℕ} (hj : j < L) (hj' : j' < L) (h : a * L + j = a' * L + j') :
    a = a' ∧ j = j' := by
  have hL : 0 < L := by (clear * - hj h; omega)
  have h1 : ∀ a j, j < L → (a * L + j) / L = a ∧ (a * L + j) % L = j := fun a j hj ↦ by
    rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero]
    exact ⟨rfl, rfl⟩
  obtain ⟨h2, h3⟩ := h1 a j hj
  obtain ⟨h4, h5⟩ := h1 a' j' hj'
  rw [h] at h2 h3
  exact ⟨h2 ▸ h4, h3 ▸ h5⟩

/-- **Slots are injective**: two found chunks' slots agree only at the same block, rank and iteration. -/
theorem lh_slotR_inj {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {b b' ρ ρ' jf jf' : ℕ} {c c' : XChunk}
    (hc : lay.xchunk? b ρ = some c) (hc' : lay.xchunk? b' ρ' = some c') (hj : jf < 2 ^ c.l) (hj' : jf' < 2 ^ c'.l)
    (h : lay.slotR b ρ jf = lay.slotR b' ρ' jf') : b = b' ∧ ρ = ρ' ∧ jf = jf' := by
  unfold Lay.slotR at h
  rw [hc, hc'] at h
  dsimp only at h
  obtain ⟨hm, hb, h1, h2⟩ := lh_xchunk?_spec hc
  obtain ⟨hm', hb', h1', h2'⟩ := lh_xchunk?_spec hc'
  have hlt : ∀ (d : XChunk) (r j : ℕ), d.r0 ≤ r → r < d.r0 + d.n → j < 2 ^ d.l →
      d.base + (r - d.r0) * 2 ^ d.l + j < d.top := by
    intro d r j h1 h2 hj
    unfold XChunk.top
    have : r - d.r0 + 1 ≤ d.n := by (clear * - h1 h2; omega)
    have : (r - d.r0 + 1) * 2 ^ d.l ≤ d.n * 2 ^ d.l := Nat.mul_le_mul_right _ this
    rw [Nat.add_mul, Nat.one_mul] at this
    (clear * - hj this; omega)
  have e1 := hlt c ρ jf h1 h2 hj
  have e2 := hlt c' ρ' jf' h1' h2' hj'
  rcases lh_pairwise_cases (lh_xs_pairwise _ (lh_ok hlay).2.2.2.2.2.1) hm hm' with rfl | hr | hr
  · obtain ⟨h3, h4⟩ := lh_mul_add_inj (a := ρ - c.r0) (a' := ρ' - c.r0) hj hj' (by (clear * - h; omega))
    exact ⟨hb.symm.trans hb', by (clear * - h1 h1' h3; omega), h4⟩
  · (clear * - h e1 hr; omega)
  · (clear * - h e2 hr; omega)

/-- **A constraint row's chunk**: its rank is found, in a chunk of its block's iteration count. -/
theorem lh_con_chunk {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {b t : ℕ} (hb : b < Q.blocks.length)
    (ht : t < (Q.blk b).tpl.length) (hc : Row.isCon ((Q.blk b).tpl.getD t default) = true) :
    ∃ c, (lay.blocks.getD b default).cr.getD t none = some (lh_cnt (Q.blk b).tpl t) ∧
      lay.xchunk? b (lh_cnt (Q.blk b).tpl t) = some c ∧ c.l = (Q.blk b).lsize := by
  have hb' : b < lay.blocks.length := by rw [(lh_ok hlay).2.2.1]; exact hb
  obtain ⟨-, -, -, -, -, htpl, -, -, hcov⟩ := lh_blk hlay hb'
  have hcr := (lh_tplOk _ _ _ _ _ _ _ htpl t ht).1
  simp only [hc, ↓reduceIte, Nat.zero_add] at hcr
  have hlt : lh_cnt (Q.blk b).tpl t < nCon (Q.blk b) := by
    have := lh_cnt_lt (Q.blk b).tpl ht (Nat.lt_succ_self t |>.trans_le (Nat.succ_le_of_lt ht)) hc
    rwa [List.take_length] at this
  obtain ⟨c, hcm, h1, h2⟩ := lh_cover_mem _ _ _ _ hcov _ (Nat.zero_le _) hlt
  have hcm' := List.mem_filter.mp hcm
  obtain ⟨c', hc'⟩ := lh_xchunk?_some (lay := lay) ⟨c, hcm'.1, by simpa using hcm'.2, h1, h2⟩
  obtain ⟨hm, hbk, -, -⟩ := lh_xchunk?_spec hc'
  exact ⟨c', hcr, hc', (lh_blk_chunk_l hlay hb c' hm hbk).1⟩

/-- **An auxiliary row's chunk.** -/
theorem lh_aux_chunk {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {k r : ℕ} (hk : k < lay.aux.length)
    (hr : r < (lay.aux.getD k default).rows.length) :
    ∃ c, lay.xchunk? (lay.blocks.length + k) r = some c ∧ c.l = (lay.aux.getD k default).l := by
  obtain ⟨c, hcm, h1, h2⟩ := lh_cover_mem _ _ _ _ (lh_aux hlay hk).2 r (Nat.zero_le _) hr
  have hcm' := List.mem_filter.mp hcm
  obtain ⟨c', hc'⟩ := lh_xchunk?_some (lay := lay) ⟨c, hcm'.1, by simpa using hcm'.2, h1, h2⟩
  obtain ⟨hm, hbk, -, -⟩ := lh_xchunk?_spec hc'
  exact ⟨c', hc', (lh_aux_chunk_l hlay hk c' hm hbk).1⟩

/-- **Constraint slots are injective** over the instances. -/
theorem lh_slot_inj {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {b b' t t' jf jf' : ℕ}
    (hb : b < Q.blocks.length) (ht : t < (Q.blk b).tpl.length) (hjf : jf < 2 ^ (Q.blk b).lsize)
    (hc : Row.isCon ((Q.blk b).tpl.getD t default) = true)
    (hb' : b' < Q.blocks.length) (ht' : t' < (Q.blk b').tpl.length) (hjf' : jf' < 2 ^ (Q.blk b').lsize)
    (hc' : Row.isCon ((Q.blk b').tpl.getD t' default) = true)
    (h : lay.slot b t jf = lay.slot b' t' jf') : b = b' ∧ t = t' ∧ jf = jf' := by
  obtain ⟨c, hcr, hx, hl⟩ := lh_con_chunk hlay hb ht hc
  obtain ⟨c', hcr', hx', hl'⟩ := lh_con_chunk hlay hb' ht' hc'
  unfold Lay.slot at h
  rw [hcr, hcr'] at h
  obtain ⟨rfl, h2, h3⟩ := lh_slotR_inj hlay hx hx' (hl ▸ hjf) (hl' ▸ hjf') h
  exact ⟨rfl, lh_cnt_inj _ ht ht' hc hc' h2, h3⟩

/-- **An auxiliary slot is no constraint slot.** -/
theorem lh_aux_ne_slot {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {b t jf : ℕ}
    (hb : b < Q.blocks.length) (ht : t < (Q.blk b).tpl.length) (hjf : jf < 2 ^ (Q.blk b).lsize)
    (hc : Row.isCon ((Q.blk b).tpl.getD t default) = true) :
    ∀ e ∈ auxEnts lay, e.x ≠ lay.slot b t jf := by
  intro e he hx
  unfold auxEnts at he
  simp only [List.mem_flatMap, List.mem_range] at he
  obtain ⟨k, hk, j, hj, r, hr, he⟩ := he
  unfold auxRowEnts at he
  obtain ⟨op, -, he⟩ := List.mem_flatMap.mp he
  obtain ⟨-, h2, -⟩ := lh_mem_tagE he
  obtain ⟨c, hcr, hx1, hl⟩ := lh_con_chunk hlay hb ht hc
  obtain ⟨c', hx2, hl'⟩ := lh_aux_chunk hlay hk hr
  unfold Lay.slot at hx
  rw [h2, hcr, Lay.auxSlot] at hx
  have := (lh_slotR_inj hlay hx2 hx1 (hl' ▸ hj) (hl ▸ hjf) hx).1
  have : b < lay.blocks.length := by rw [(lh_ok hlay).2.2.1]; exact hb
  (clear h2 hb hc hcr he hj hjf hk hl hl' hlay hr ht hx hx1 hx2; omega)

/-! ## The matrices at a constraint slot -/

/-- An entry list's value against `z`. -/
def lh_val (z : ℕ → FK) (es : List Ent) : FE := (es.map fun e ↦ e.c * FE.ofK (z e.y)).sum

/-- A word list's value against `z`. -/
def lh_psum (z : ℕ → FK) (l : List (ℕ × FE)) : FE := (l.map fun p ↦ p.2 * FE.ofK (z p.1)).sum

theorem lh_flatMap_single {β : Type} (n a0 : ℕ) (f : ℕ → List β) (h0 : a0 < n) (h : ∀ a < n, a ≠ a0 → f a = []) :
    (List.range n).flatMap f = f a0 := by
  induction n with
  | zero => (clear * - h0; omega)
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hn : a0 = n
    · subst hn
      rw [List.flatMap_eq_nil_iff.mpr fun a ha ↦ h a (by rw [List.mem_range] at ha; (clear * - ha; omega))
        (by rw [List.mem_range] at ha; (clear * - ha; omega)), List.nil_append]
    · rw [ih (by (clear * - h0 hn; omega)) (fun a ha hne ↦ h a (by (clear * - ha; omega)) hne), h n (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - n; omega))) (Ne.symm hn), List.append_nil]

theorem lh_val_tagE (z : ℕ → FK) (o x : ℕ) (l : List (ℕ × FE)) (o' : ℕ) :
    lh_val z ((tagE o x l).filter (·.o == o')) = if o = o' then lh_psum z l else 0 := by
  induction l with
  | nil => simp [tagE, lh_val, lh_psum]
  | cons p l ih =>
    by_cases h : o = o'
    · subst h
      simp only [tagE, lh_val, lh_psum, ↓reduceIte] at ih ⊢
      simp [ih]
    · simp only [tagE, lh_val, h, ↓reduceIte] at ih ⊢
      simp [h, ih]

theorem lh_val_append (z : ℕ → FK) (l1 l2 : List Ent) (p : Ent → Bool) :
    lh_val z ((l1 ++ l2).filter p) = lh_val z (l1.filter p) + lh_val z (l2.filter p) := by
  simp only [lh_val, List.filter_append, List.map_append, List.sum_append]

theorem lh_psum_append (z : ℕ → FK) (l1 l2 : List (ℕ × FE)) : lh_psum z (l1 ++ l2) = lh_psum z l1 + lh_psum z l2 := by
  simp only [lh_psum, List.map_append, List.sum_append]

theorem lh_ofK_one : FE.ofK 1 = 1 := FE.ofKRingHom.map_one

/-- **A cell's words against `z`** are its value in the memory read off `z`. -/
theorem lh_cellSum {lay : Lay} {z : ℕ → FK} (hone : z lay.one = 1) (τ : Ty) (n : ℕ) (w : FE) :
    lh_psum z (lay.cellEnts τ n w) = w * (memOf lay z).rd τ n := by
  cases τ with
  | K =>
    simp only [Lay.cellEnts, Mem.rd, memOf]
    cases hc : lay.cst? n with
    | some v => simp [lh_psum, hone, lh_ofK_one]
    | none => simp [lh_psum]
  | E =>
    simp only [Lay.cellEnts, lh_psum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Mem.rd, memOf]
    ring

theorem lh_argSum {lay : Lay} {z : ℕ → FK} (hone : z lay.one = 1) (i : Inst) (k : ℕ) (w : FE) :
    lh_psum z (lay.argEnts i k w) = w * (memOf lay z).arg i k :=
  lh_cellSum hone _ _ _

theorem lh_resSum {lay : Lay} {z : ℕ → FK} (hone : z lay.one = 1) (i : Inst) :
    lh_psum z (lay.resEnts i) = (memOf lay z).res i := by
  rw [Lay.resEnts, lh_cellSum hone, one_mul]; rfl

theorem lh_c2 {a w : FE} (h : a + w = 0) : w = a := by
  rw [← neg_eq_of_add_eq_zero_right h, CharTwo.neg_eq]

theorem lh_psum_one {lay : Lay} {z : ℕ → FK} (hone : z lay.one = 1) (c : FE) : lh_psum z [(lay.one, c)] = c := by
  simp [lh_psum, hone, lh_ofK_one]

/-! ## `loadE` results -/

/-- **The owner of a cell in a block's range** is the block (the ranges are disjoint). -/
theorem lh_owner?_eq {Q : Program} {lay : Lay} (hlay : lay.Ok Q) (τ : Ty) {b n : ℕ} (hb : b < lay.blocks.length)
    (h1 : (lay.blocks.getD b default).st τ ≤ n)
    (h2 : n < (lay.blocks.getD b default).st τ + (lay.blocks.getD b default).tw τ * 2 ^ (lay.blocks.getD b default).l) :
    lay.owner? τ n = some b := by
  have hp := (K.fl_blocksOk_chain _ _ τ _ _ _ _ _ (lh_ok hlay).2.2.2.1).2
  rw [List.pairwise_iff_getElem] at hp
  have hg : ∀ i (hi : i < lay.blocks.length), lay.blocks.getD i default = lay.blocks[i] := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  cases hf : lay.owner? τ n with
  | none =>
    exfalso
    unfold Lay.owner? at hf
    rw [List.find?_eq_none] at hf
    exact hf b (List.mem_range.mpr hb) (by simp only [decide_eq_true_eq]; exact ⟨h1, h2⟩)
  | some b' =>
    obtain ⟨hb', h1', h2'⟩ := lh_owner?_some hf
    congr 1
    rw [hg b hb] at h1 h2
    rw [hg b' hb'] at h1' h2'
    rcases Nat.lt_trichotomy b' b with h | h | h
    · have := hp b' b hb' hb h; (clear * - hb h1 hb' h2' this; omega)
    · exact h
    · have := hp b b' hb hb' h; (clear * - hb h2 hb' h1' this; omega)

/-- **A `loadE` result's words** are its operands' words at the iteration. -/
theorem lh_wordE_load {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {b jf t : ℕ} (hb : b < Q.blocks.length)
    (ht : t < (Q.blk b).tpl.length) (hjf : jf < 2 ^ (Q.blk b).lsize) (args : List Addr)
    (hw : ((Q.blk b).tpl.getD t default).writes = some .E)
    (hsrc : (lay.blocks.getD b default).srcE.getD ((Q.blk b).rank .E t) default = .load args) (m : ℕ) :
    lay.wordE (Q.start .E b + (Q.blk b).tw .E * jf + (Q.blk b).rank .E t) m =
      lay.wordK ((args.getD m default).at (unflat (Q.blk b).dims jf)) := by
  have hb' : b < lay.blocks.length := by rw [(lh_ok hlay).2.2.1]; exact hb
  obtain ⟨hd, -, hE, -, htE, -⟩ := lh_blk hlay hb'
  have hr := lh_rank_lt (Q.blk b) .E ht hw
  have hl : (lay.blocks.getD b default).l = (Q.blk b).lsize := by rw [BLay.l, hd, Block.lsize]
  have hown : lay.owner? .E (Q.start .E b + (Q.blk b).tw .E * jf + (Q.blk b).rank .E t) = some b := by
    refine lh_owner?_eq hlay .E hb' ?_ ?_
    · simp only [BLay.st, hE]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - Q b jf t; omega))
    · simp only [BLay.st, BLay.tw, hE, htE, hl]
      have : (Q.blk b).tw .E * (jf + 1) ≤ (Q.blk b).tw .E * 2 ^ (Q.blk b).lsize := Nat.mul_le_mul_left _ hjf
      rw [Nat.mul_add, Nat.mul_one] at this
      (clear * - hr this; omega)
  have hoff : Q.start .E b + (Q.blk b).tw .E * jf + (Q.blk b).rank .E t - (lay.blocks.getD b default).stE =
      (Q.blk b).tw .E * jf + (Q.blk b).rank .E t := by rw [hE]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - Q b jf t; omega))
  have htw : 0 < (Q.blk b).tw .E := by (clear * - htE hr hoff; omega)
  unfold Lay.wordE
  rw [hown]
  dsimp only
  rw [hoff, htE, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, hsrc]
  dsimp only
  rw [Nat.mul_add_div htw, Nat.div_eq_of_lt hr, Nat.add_zero, hd]

theorem lh_cst?_none {lay : Lay} {lo hi n : ℕ} (h : cstMiss lay.cst lo hi = true) (h1 : lo ≤ n) (h2 : n ≤ hi) :
    lay.cst? n = none := by
  unfold Lay.cst?
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro r hr hp
  have := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this hp
  (clear * - h1 h2 this hp; omega)

theorem lh_dot_le : ∀ (s dims : List ℕ) (jf : ℕ), dot s (unflat dims jf) ≤ dot s (dims.map fun d ↦ 2 ^ d - 1)
  | [], _, _ => by simp [dot]
  | _ :: _, [], _ => by simp [dot, unflat]
  | s :: ss, d :: ds, jf => by
    simp only [unflat, List.map_cons, dot]
    have h1 : jf % 2 ^ d ≤ 2 ^ d - 1 := by have := Nat.mod_lt jf (Nat.two_pow_pos d); (clear * - jf d this; omega)
    have := Nat.mul_le_mul_left s h1
    have := lh_dot_le ss ds (jf / 2 ^ d)
    (clear h1; omega)

/-- **A `loadE` operand is never a constant cell** (`cstOk`). -/
theorem lh_loadE_cst {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {b t : ℕ} (hb : b < Q.blocks.length)
    (ht : t < (Q.blk b).tpl.length) (hop : ((Q.blk b).tpl.getD t default).op = .loadE) {a : Addr}
    (ha : a ∈ ((Q.blk b).tpl.getD t default).args) (jf : ℕ) : lay.cst? (a.at (unflat (Q.blk b).dims jf)) = none := by
  have h := (lh_ok hlay).2.2.2.2.2.2.2.2.2
  unfold cstOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h.1.2 _ (lh_getD_mem Q.blocks hb)) _ (lh_getD_mem _ ht)
  have hop2 : ((Q.blocks.getD b default).tpl.getD t default).op = .loadE := hop
  rw [hop2] at h1
  simp only [Op.kind, bne_self_eq_false, Bool.false_or, List.all_eq_true] at h1
  exact lh_cst?_none (h1 a ha) (Nat.le_add_right _ _) (Nat.add_le_add_left (lh_dot_le _ _ _) _)

theorem lh_wf_typeOk {Q : Program} (hwf : Q.wf = true) {b t : ℕ} (hb : b < Q.blocks.length)
    (ht : t < (Q.blk b).tpl.length) : ((Q.blk b).tpl.getD t default).typeOk = true := by
  unfold Program.wf at hwf
  have := List.all_eq_true.mp (List.all_eq_true.mp hwf b (List.mem_range.mpr hb)) t (List.mem_range.mpr ht)
  unfold Program.rowOk at this
  rw [Bool.and_eq_true, Bool.and_eq_true] at this
  exact this.1.1

/-- **`wf`'s operand count of `loadE`**: three `K` operands, an `E` result. -/
theorem lh_loadE_args {r : Row} (hop : r.op = .loadE) (h : r.typeOk = true) :
    r.ty = .E ∧ ∃ a0 a1 a2, r.args = [a0, a1, a2] ∧ a0.ty = .K ∧ a1.ty = .K ∧ a2.ty = .K := by
  simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h2, ?_⟩
  obtain ⟨a0, l1, e1, t0, h1a⟩ := List.map_eq_cons_iff.mp h1
  obtain ⟨a1, l2, e2, t1, h1b⟩ := List.map_eq_cons_iff.mp h1a
  obtain ⟨a2, l3, e3, t2, h1c⟩ := List.map_eq_cons_iff.mp h1b
  rw [List.map_eq_nil_iff] at h1c
  rw [e1, e2, e3, h1c]
  exact ⟨a0, a1, a2, rfl, t0, t1, t2⟩

theorem lh_srcOk_load {r : Row} {size nInK : ℕ} {s : CSrc} (hop : r.op = .loadE) (h : srcOk r size nInK s = true) :
    s = .load r.args := by
  cases s
  · simp [srcOk, hop, Op.kind] at h
  · simp only [srcOk, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.2]
  · simp [srcOk, hop, Op.kind] at h

/-! ## The relations -/

/-- **One instance's relation and assertion from its slot's relation** (`hV`: roll 8's slot relation on the
instance's own entries; lvm2 E2F: `LvmTypedX` derives `hV` from the coordinate-split relation): with the program
check, on a checked layout, with `z(one) = 1`; a `readd` instance's relation is assumed (the mini-bus's or the static
one), `e2` instances are excluded (`LvmTypedX.twin_of_wiringX` treats them). -/
theorem lh_row_at (Q : Program) (lay : Lay) (z : ℕ → FK) (hwf : Q.wf = true) (hlay : lay.Ok Q)
    (hone : z lay.one = 1) {b jf t : ℕ} (hb : b < Q.blocks.length) (hjf : jf < 2 ^ (Q.blk b).lsize)
    (ht : t < (Q.blk b).tpl.length) (hi : Q.inst b jf t ∈ Q.insts)
    (hV : Row.isCon (Q.inst b jf t).row = true →
      lh_val z ((instEnts Q lay (Q.inst b jf t)).filter (·.o == 0)) *
          lh_val z ((instEnts Q lay (Q.inst b jf t)).filter (·.o == 1)) +
        lh_val z ((instEnts Q lay (Q.inst b jf t)).filter (·.o == 2)) +
        lh_val z ((instEnts Q lay (Q.inst b jf t)).filter (·.o == 3)) = 0)
    (hrd : ∀ lo m, (Q.inst b jf t).row.op = .readd lo m → Q.RowDef (memOf lay z) (Q.inst b jf t))
    (he2 : ∀ f h, (Q.inst b jf t).row.op ≠ .e2 f h) :
    Q.RowDef (memOf lay z) (Q.inst b jf t) ∧ Program.RowAssert (memOf lay z) (Q.inst b jf t) := by
  rcases hop : (Q.inst b jf t).row.op with _ | ⟨k, k'⟩ | _ | _ | _ | ⟨lo, m⟩ | ⟨f, hh⟩
  rotate_right
  · exact absurd hop (he2 _ _)
  · -- muladd
    have := hV (by simp only [Row.isCon, hop])
    simp only [instEnts, hop, lh_val_append, lh_val_tagE, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add,
      lh_argSum hone, lh_resSum hone, one_mul] at this
    simp only [Program.RowDef, Program.RowAssert, hop, and_true]
    exact lh_c2 this
  · -- lin
    have := hV (by simp only [Row.isCon, hop])
    simp only [instEnts, hop, lh_val_append, lh_val_tagE, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add,
      mul_zero, lh_psum_append, lh_argSum hone, lh_resSum hone, lh_psum_one hone, one_mul] at this
    simp only [Program.RowDef, Program.RowAssert, hop, and_true]
    exact lh_c2 this
  · -- assert0
    have := hV (by simp only [Row.isCon, hop])
    simp only [instEnts, hop, lh_val_append, lh_val_tagE, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add,
      lh_argSum hone, one_mul] at this
    simp only [Program.RowDef, Program.RowAssert, hop, true_and]
    simpa [lh_val] using this
  · -- loadE
    simp only [Program.RowDef, Program.RowAssert, hop, and_true]
    have hop' : ((Q.blk b).tpl.getD t default).op = .loadE := hop
    obtain ⟨hty, a0, a1, a2, hargs, t0, t1, t2⟩ := lh_loadE_args hop' (lh_wf_typeOk hwf hb ht)
    have hw : ((Q.blk b).tpl.getD t default).writes = some .E := by simp only [Row.writes, hop', hty]
    have hb' : b < lay.blocks.length := by rw [(lh_ok hlay).2.2.1]; exact hb
    obtain ⟨-, -, -, -, -, htpl, -⟩ := lh_blk hlay hb'
    have hsrc := lh_srcOk_load hop' ((lh_tplOk _ _ _ _ _ _ _ htpl t ht).2.2 hw)
    have hres : (memOf lay z).res (Q.inst b jf t) =
        (memOf lay z).e (Q.start .E b + (Q.blk b).tw .E * jf + (Q.blk b).rank .E t) := by
      unfold Mem.res
      rw [show (Q.inst b jf t).row.ty = .E from hty]
      rfl
    have harg : ∀ m < 3, (memOf lay z).arg (Q.inst b jf t) m =
        FE.ofK (z (lay.wordK ((((Q.blk b).tpl.getD t default).args.getD m default).at (unflat (Q.blk b).dims jf)))) := by
      intro m hm
      have hmem := lh_getD_mem ((Q.blk b).tpl.getD t default).args (i := m) (by rw [hargs]; simpa using hm)
      have hK : (((Q.blk b).tpl.getD t default).args.getD m default).ty = .K := by
        rw [hargs]; interval_cases m <;> simp [t0, t1, t2]
      have hcst := lh_loadE_cst hlay hb ht hop' hmem jf
      show (memOf lay z).rd (((Q.blk b).tpl.getD t default).args.getD m default).ty
        ((((Q.blk b).tpl.getD t default).args.getD m default).at (unflat (Q.blk b).dims jf)) = _
      rw [hK]
      simp only [Mem.rd, memOf, hcst, Option.getD_none]
    rw [hres, harg 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)), harg 1 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)), harg 2 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))]
    simp only [memOf]
    rw [lh_wordE_load hlay hb ht hjf _ hw hsrc 0, lh_wordE_load hlay hb ht hjf _ hw hsrc 1,
      lh_wordE_load hlay hb ht hjf _ hw hsrc 2]
  · -- fixmul
    have := hV (by simp only [Row.isCon, hop])
    simp only [instEnts, hop, lh_val_append, lh_val_tagE, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add,
      mul_zero, lh_psum_append, lh_argSum hone, lh_resSum hone, one_mul] at this
    simp only [Program.RowDef, Program.RowAssert, hop, and_true]
    exact lh_c2 this
  · -- readd
    refine ⟨hrd lo m hop, ?_⟩
    simp only [Program.RowAssert, hop]

/-! ## The auxiliary rows (`BITS`) -/

/-- An auxiliary operand's value at iteration `j`: a free word, a cell of the memory read off `z`, the constant
`1`. -/
def aopVal (lay : Lay) (z : ℕ → FK) (j : ℕ) : AOp → FE
  | .word b s => FE.ofK (z (b + s * j))
  | .cell a => (memOf lay z).rd a.ty (a.at [j])
  | .one => 1

/-- Matrix `o`'s part of an auxiliary row at iteration `j`: `Σ_{(o', op, w) ∈ ops, o' = o} w · val(op)`. -/
def aRowMat (lay : Lay) (z : ℕ → FK) (j : ℕ) (row : ARow) (o : ℕ) : FE :=
  ((row.ops.filter fun e ↦ e.1 == o).map fun e ↦ e.2.2 * aopVal lay z j e.2.1).sum

/-- **An auxiliary row holds at an iteration**: `A·B + D + W = 0`. -/
def ARowHolds (lay : Lay) (z : ℕ → FK) (j : ℕ) (row : ARow) : Prop :=
  aRowMat lay z j row 0 * aRowMat lay z j row 1 + aRowMat lay z j row 2 + aRowMat lay z j row 3 = 0

theorem lh_aopSum {lay : Lay} {z : ℕ → FK} (hone : z lay.one = 1) (j : ℕ) (w : FE) (op : AOp) :
    lh_psum z (lay.aopEnts j w op) = w * aopVal lay z j op := by
  cases op with
  | word b s => simp [Lay.aopEnts, lh_psum, aopVal]
  | cell a => exact lh_cellSum hone _ _ _
  | one => rw [Lay.aopEnts, lh_psum_one hone, aopVal, mul_one]

theorem lh_auxVal {lay : Lay} {z : ℕ → FK} (hone : z lay.one = 1) (k r j o : ℕ) :
    lh_val z ((auxRowEnts lay k r j).filter (·.o == o)) =
      aRowMat lay z j ((lay.aux.getD k default).rows.getD r default) o := by
  unfold auxRowEnts aRowMat
  induction ((lay.aux.getD k default).rows.getD r default).ops with
  | nil => simp [lh_val]
  | cons e es ih =>
    rw [List.flatMap_cons, lh_val_append, lh_val_tagE, ih, lh_aopSum hone]
    by_cases h : e.1 = o
    · simp [h]
    · simp [h]

end Lvm.Typed

end ScopeLvmTypedLHolds

section ScopeLvmTypedLay
-- New for lvm2 (roll 8 = B1, B1-K; B-DES §1.1 with B1-G0a's corrections 1–2): the layout solver `mkLay` of a
-- LoopIR program: binary-chunked slot regions with iteration bits low, dense regions in cell order to a fixpoint,
-- the `E` space with its three limb copies, the input regions, the `BITS` rows as auxiliary blocks, and the
-- constraint chunks. Adapted from B1-W's probe (§4, §7b) onto `LvmTypedLayout.Lay`.

/-!
# The layout solver

* `LSpec`: what the program alone does not say: the input cells' regions and sources (`S_flat`, `σ′`, the `KS`
  aliases, `PUB`, `QLT` virtual; the `BITS` outputs committed), the static `readd`s' targets (QLT), the auxiliary
  word regions and blocks (the `BITS` rows, B1-Q's `bitsAux`, given the regions' bases).
* **`mkLayD Q S dense`**: the layout with the given dense cell intervals. Per block and type, the committed
  writers' slots are split into power-of-two chunks (`chunksOf`, B1-P1P2 §5.1); chunk `(s0, 2^a)` of a block with
  `2^l` iterations holds `2^(a+l)` words, slot `s` at iteration `jf` at `base + (s − s0)·2^l + jf`. `E` chunks
  are packed into an `E` space of `2^e` words, repeated per limb (`m·2^e`); the `E` block's last quarter takes
  small `K` regions. The committed items (the `E` block, the `K` chunks, the dense regions, the `BITS` words and
  outputs) fill one aligned committed region `[0, 2^comLog)` (one claim on `C_main`); the virtual items lie above
  it. Constraint rows: the same chunking on the constraint ranks. Every item is a power of two,
  placed largest first, so every base is aligned.
* **`mkLay Q S`**: the dense intervals to a fixpoint: a read that is not affine through the chunked layout (its
  term fits only points or many sub-cubes) and spans several slots or blocks makes the blocks it reads dense
  (B1-P1P2 §2, choice 1).
* `layStats`: words (committed, dense, padded), slots, the `y` and `x` extents.

The result is checked by `Lay.okB Q` (and the cache by `PhiCache.okB`); the solver is not trusted.
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop

/-! ## The specification -/

/-- **The layout's specification** beyond the program. -/
structure LSpec where
  /-- The input `K` cells `[lo, hi)` and their source. -/
  inK : List (ℕ × ℕ × YSrc)
  /-- The targets of block `b`'s template row `t` if it is a static `readd` (QLT), per iteration. -/
  aliasOf : ℕ → ℕ → Option (List ℕ)
  /-- The words of each auxiliary word region (the `BITS` bit words). -/
  auxWords : List ℕ
  /-- The auxiliary blocks (the `BITS` rows), given the regions' bases. -/
  auxOf : (ℕ → ℕ) → List ABlk
  /-- The constant input cells (QLT in `Φ_Q`): `(lo, values)`; no words. -/
  cst : List (ℕ × List FK)
  /-- B1-IX: per input region (`inK`'s order), its row-major lanes (`1`: the cells in order; `R > 1`: cell
  `lo + R·x + l` is lane `l`'s row `x`, each lane its own aligned word region, `DReg.laneBases`). -/
  inLanes : List ℕ := []

/-! ## Helpers -/

/-- `⌈log₂ n⌉`. -/
def clog2 (n : ℕ) : ℕ := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- The binary decomposition of `n` slots into chunks `(s0, 2^a)`, largest first. -/
def chunksOf (n : ℕ) : List (ℕ × ℕ) := Id.run do
  let mut out : Array (ℕ × ℕ) := #[]
  let mut s0 := 0
  for i in [0:64] do
    let a := 63 - i
    if (n >>> a) &&& 1 == 1 then
      out := out.push (s0, 2 ^ a)
      s0 := s0 + 2 ^ a
  return out.toList

/-- Sequential placement of power-of-two items, largest first (aligned, no gaps). An item with `hole` set
reserves its last quarter for later smaller items. Returns the bases (by item id) and the extent. -/
def packSeq (items : Array (ℕ × ℕ × Bool)) : Array ℕ × ℕ := Id.run do
  let sorted := items.qsort fun a b ↦ a.2.1 > b.2.1 || (a.2.1 == b.2.1 && a.1 < b.1)
  let mut base := Array.replicate (items.foldl (fun m it ↦ max m (it.1 + 1)) 0) 0
  let mut ptr := 0
  let mut hp := 0
  let mut he := 0
  for it in sorted do
    let sz := 2 ^ it.2.1
    if it.2.2 then
      base := base.set! it.1 ptr
      hp := ptr + 3 * (sz / 4)
      he := ptr + sz
      ptr := ptr + sz
    else if hp + sz ≤ he then
      base := base.set! it.1 hp
      hp := hp + sz
    else
      base := base.set! it.1 ptr
      ptr := ptr + sz
  return (base, ptr)

end Lvm.Typed

namespace Lvm.Typed

open Lvm.Loop

end Lvm.Typed

end ScopeLvmTypedLay

section ScopeLvmTyped
-- New for lvm2 (roll 8 = B1, B1-S0 skeleton; B-DES §0.4, §2): the circuit theorem of the typed backend. The
-- wiring relation is `Program.Holds` and `Program.Asserts` on the memory read off the words (`holds_of_wiring`,
-- L-B); then WP-10's `Program.interp_unique` (`LvmLoopInterp`, unchanged) gives the interpreter (`typed_sound`).

-- (GOLF2: 5 declarations that `certified` does not use moved verbatim to `LvmE2VWidthsFOff`, outside its import closure.)

/-!
# The typed backend's circuit theorem

`loopir_sound` was `holds_seedMem` (bus ⇒ `Holds`) followed by `interp_unique`. B replaces the first half:

* **`ReaddOk Q M`**: every `readd` instance reads its cell (`RowDef`'s `readd` case). The mini-bus (B-DES §1.5,
  `capTpl`'s 1,920 reads at `2^13` leaves) discharges it for the committed reads; for QLT's static reads (the
  layout's aliases) it is a static fact of the gadget's address rows (B1-Q).
* **`holds_of_wiring`** (L-B): with the program check (`loadE`'s operand count), on a checked layout, with the
  constant word `1`, the wiring relation and `ReaddOk`, every row relation and every assertion holds on `memOf lay z`.
* **`typed_sound`** (proved here): with the program check, the inputs on the virtual regions (`Inputs`, the new
  obligation: `S_flat`, `PUB`, … where `seedMem` gave them before), `g`-injectivity and `inb`, the memory is the
  interpreter's on every cell and every assertion of the interpreter holds.
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop

/-- **The mini-bus obligation** (B-DES §1.5): every `readd` instance reads its cell. -/
def ReaddOk (Q : Program) (M : Mem) : Prop :=
  ∀ i ∈ Q.insts, ∀ lo m, i.row.op = .readd lo m → Q.RowDef M i

-- B1-S0's statement lacked `hwf`: a `loadE` row with a missing operand reads a constant cell through `Mem.arg`
-- but a free word through `memOf` (L-B H1 counterexample).
end Lvm.Typed

end ScopeLvmTyped
end BroadPackedBundle0128Part1
