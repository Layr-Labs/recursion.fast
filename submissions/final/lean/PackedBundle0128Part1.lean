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

/-- A source's `log₂` iterations. -/
def srcL : TSrc → ℕ
  | .row b _ => (F.qb.getD b default).lsize
  | .aux k _ => (F.lay.aux.getD k default).l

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

/-! ## The terms' words in one pass (B1-IX-S) -/

/-- `Σ_k [bit (i + k) of jf]·cs[k]` in one pass (`Aff.at` sums over `List.range` with `getD`: quadratic in the
iteration bits). -/
def affAtGo (jf : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, i => (if jf.testBit i then c else 0) + affAtGo jf cs (i + 1)

/-- `Aff.at` in one pass (`LvmQTypedSWire.aff_atF`). -/
def _root_.Lvm.Typed.Aff.atF (a : Aff) (jf : ℕ) : ℕ := a.y0 + affAtGo jf a.coef 0

/-- `OpClass.at` with `Aff.atF` (`LvmQTypedSWire.opClass_atF`). -/
def _root_.Lvm.Typed.OpClass.atF : OpClass → ℕ → ℕ
  | .aff a, jf => a.atF jf
  | .shift p n sh ini, jf => if (jf / 2 ^ p) % 2 ^ n = 0 then ini.atF jf else sh.atF (jf - 2 ^ p)
  | c, jf => c.at jf

/-- `CTerm.at` with `OpClass.atF` (`LvmQTypedSWire.cterm_atF`). -/
def _root_.Lvm.Typed.CTerm.atF (c : CTerm) (jf : ℕ) : Ent := ⟨c.o, c.x0 + jf, c.cls.atF jf, c.wAt jf⟩

/-! ## Entry counts (they do not depend on the iteration) -/

/-- The entries of a template row. -/
def rowEntCount (r : Row) : ℕ :=
  let a (k : ℕ) : ℕ := (r.args.getD k default).ty.limbs
  match r.op with
  | .muladd => a 0 + a 1 + a 2 + r.ty.limbs
  | .lin .. => a 0 + a 1 + 1 + r.ty.limbs
  | .assert0 => a 1 + a 0
  | .fixmul => a 0 + a 1 + r.ty.limbs
  | _ => 0

/-- The entries of an auxiliary row. -/
def auxEntCount (r : ARow) : ℕ :=
  (r.ops.map fun e ↦ match e.2.1 with
    | .cell a => a.ty.limbs
    | _ => 1).sum

/-! ## Fitting a word sequence to a class -/

/-- The lowest set bit's index. -/
def lowBit (jf : ℕ) : ℕ := Id.run do
  let mut i := 0
  while i < 64 && !jf.testBit i do
    i := i + 1
  return i

/-- An affine fit of `f` on the sub-cube `k0 + [0, 2^a)` (free bits `[0, a)`): `y0 = f k0`,
`coef_i = f(k0 + 2^i) − y0`, verified at every point. -/
def fitAffOn (f : ℕ → ℕ) (k0 a : ℕ) : Option (ℕ × Array ℕ) := Id.run do
  let y0 := f k0
  let mut co : Array ℕ := Array.mkEmpty a
  for i in [0:a] do
    let v := f (k0 + 2 ^ i)
    if v < y0 then return none
    co := co.push (v - y0)
  -- f(k0 + j) = f(k0 + j − lowbit) + coef_lowbit
  let mut vals : Array ℕ := Array.mkEmpty (2 ^ a)
  vals := vals.push y0
  for j in [1:2 ^ a] do
    let lb := lowBit j
    let v := vals.getD (j - 2 ^ lb) 0 + co.getD lb 0
    if f (k0 + j) != v then return none
    vals := vals.push v
  return some (y0, co)

/-- **An affine fit** over the whole cube. -/
def fitAff (ys : Array ℕ) (l : ℕ) : Option Aff :=
  (fitAffOn (fun j ↦ ys.getD j 0) 0 l).map fun (y0, co) ↦ ⟨y0, co.toList⟩

/-- An affine fit on the iterations whose field `[p, p + n)` is `0` (field coefficients `0`). -/
def fitIni (ys : Array ℕ) (l p n : ℕ) : Option Aff := Id.run do
  let y0 := ys.getD 0 0
  let mut co : Array ℕ := #[]
  for i in [0:l] do
    if i ≥ p && i < p + n then co := co.push 0
    else
      let v := ys.getD (2 ^ i) 0
      if v < y0 then return none
      co := co.push (v - y0)
  let a : Aff := ⟨y0, co.toList⟩
  for jf in [0:2 ^ l] do
    if (jf / 2 ^ p) % 2 ^ n == 0 && ys.getD jf 0 != a.atF jf then return none
  return some a

/-- An affine fit of `jf' ↦ ys[jf' + 2^p]` on the iterations whose field is at most `2^n − 2`. -/
def fitSh (ys : Array ℕ) (l p n : ℕ) : Option Aff := Id.run do
  let g (jf' : ℕ) : ℕ := ys.getD (jf' + 2 ^ p) 0
  let y0 := g 0
  let mut co : Array ℕ := #[]
  for i in [0:l] do
    -- bit `i` alone: in the domain unless it is the field's top bit with `n = 1`
    if i ≥ p && i < p + n && 2 ^ (i - p) > 2 ^ n - 2 then co := co.push 0
    else
      let v := g (2 ^ i)
      if v < y0 then return none
      co := co.push (v - y0)
  let a : Aff := ⟨y0, co.toList⟩
  for jf in [0:2 ^ l] do
    if (jf / 2 ^ p) % 2 ^ n != 0 && ys.getD jf 0 != a.atF (jf - 2 ^ p) then return none
  return some a

/-- **A shift fit** on field `[p, p + n)`. -/
def fitShift (ys : Array ℕ) (l p n : ℕ) : Option OpClass :=
  match fitSh ys l p n, fitIni ys l p n with
  | some sh, some ini => some (.shift p n sh ini)
  | _, _ => none

/-- Aligned sub-cubes on which `f` is affine: `(k0, a, y0, coef)` (recursive halving on the high bits; the
recursion is on `a`). -/
def splitParts (f : ℕ → ℕ) (k0 : ℕ) : ℕ → ℕ → Option (List (ℕ × ℕ × ℕ × Array ℕ))
  | a, budget =>
    if budget == 0 then none else
    match fitAffOn f k0 a with
    | some (y0, co) => some [(k0, a, y0, co)]
    | none =>
      match a with
      | 0 => none
      | a' + 1 =>
        match splitParts f k0 a' (budget - 1) with
        | none => none
        | some l1 =>
          match splitParts f (k0 + 2 ^ a') a' (budget - 1 - l1.length) with
          | none => none
          | some l2 => some (l1 ++ l2)

/-- **A split fit** with at most `maxParts` parts. -/
def fitSplit (ys : Array ℕ) (l maxParts : ℕ) : Option OpClass :=
  match splitParts (fun j ↦ ys.getD j 0) 0 l maxParts with
  | none => none
  | some ps =>
    if ps.length > maxParts then none else
    some (.split (ps.map fun (k0, a, y0, co) ↦
      (((List.range l).filter (· ≥ a)).map fun i ↦ (i, k0.testBit i),
        (⟨y0, (List.range l).map fun i ↦ if i < a then co.getD i 0 else 0⟩ : Aff))))

/-- The candidate shift fields of a block: each loop dimension's bits, and the flat index. -/
def fields (dims : List ℕ) : List (ℕ × ℕ) :=
  let l := dims.sum
  let ds := (List.range dims.length).map fun d ↦ ((dims.take d).sum, dims.getD d 0)
  (ds ++ [(0, l)]).filter (fun (pn : ℕ × ℕ) ↦ pn.2 ≥ 1) |>.reverse

/-- **The class of a word sequence**: affine, else a shift on a candidate field, else a split, else points. -/
def fitClass (ys : Array ℕ) (l : ℕ) (flds : List (ℕ × ℕ)) : OpClass :=
  match fitAff ys l with
  | some a => .aff a
  | none =>
    match flds.findSome? fun (p, n) ↦ fitShift ys l p n with
    | some c => c
    | none =>
      match (if l ≥ 4 then fitSplit ys l (2 ^ l / 8) else none) with
      | some c => c
      | none => .point ys.toList

/-! ## The terms -/

/-- The terms of row `s` (`2^l` iterations, `cnt` entries) from an entry function `ents` (as arrays): its entries at
every iteration, fitted entry by entry. -/
def rowTermsG (ents : TSrc → ℕ → Array Ent) (s : TSrc) (l cnt : ℕ) (flds : List (ℕ × ℕ)) : Array CTerm := Id.run do
  if cnt == 0 then return #[]
  let es : Array (Array Ent) := (Array.range (2 ^ l)).map fun jf ↦ ents s jf
  let e0 := es.getD 0 #[]
  let mut out : Array CTerm := Array.mkEmpty cnt
  for k in [0:cnt] do
    let ek := e0.getD k default
    let ys : Array ℕ := es.map fun e ↦ (e.getD k default).y
    let ws : Array FE := es.map fun e ↦ (e.getD k default).c
    let wv : List FE := if ws.all (· == ek.c) then [] else ws.toList
    out := out.push ⟨s, k, l, ek.o, ek.c, ek.x, fitClass ys l flds, wv⟩
  return out

/-- The terms of one row (its entries at every iteration, fitted entry by entry). -/
def FL.rowTerms (F : FL) (s : TSrc) (cnt : ℕ) (flds : List (ℕ × ℕ)) : Array CTerm :=
  rowTermsG (fun s jf ↦ (F.srcEnts s jf).toArray) s (F.srcL s) cnt flds

/-- **The terms** of the program and layout cached in `F`, the entries read from `ents` (as arrays), in the canonical
order (rows, then entry positions). -/
def deriveTermsG (ents : TSrc → ℕ → Array Ent) (F : FL) : Array CTerm := Id.run do
  let mut out : Array CTerm := #[]
  for b in [0:F.qb.size] do
    let Bq := F.qb.getD b default
    let flds := fields Bq.dims
    let tp := F.tpls.getD b #[]
    for t in [0:tp.size] do
      out := out ++ rowTermsG ents (.row b t) (F.srcL (.row b t)) (rowEntCount (tp.getD t default)) flds
  for k in [0:F.lay.aux.length] do
    let A := F.lay.aux.getD k default
    for r in [0:A.rows.length] do
      out := out ++ rowTermsG ents (.aux k r) (F.srcL (.aux k r)) (auxEntCount (A.rows.getD r default)) [(0, A.l)]
  return out

/-- **The terms of `(Q, lay)`**, in the canonical order (rows, then entry positions): `deriveTermsG` on the
entries of `FLF` (B1-IX-S; `LvmQTypedSWire.deriveTerms_eq`: the same terms as on `FL`'s). -/
def deriveTerms (Q : Program) (lay : Lay) : Array CTerm :=
  let G := FLF.ofLay Q lay
  deriveTermsG (fun s jf ↦ (G.srcEnts s jf).toArray) G.F

/-- **The check of the terms against the entries**, by enumeration on the caches: every term is its row's
entry at every iteration. -/
def checkTerms (Q : Program) (lay : Lay) (ts : Array CTerm) : Bool := Id.run do
  let F := FL.ofLay Q lay
  let mut i := 0
  while i < ts.size do
    -- the terms of one row are consecutive: enumerate the row's entries once
    let t0 := ts.getD i default
    let mut j := i
    while j < ts.size && (ts.getD j default).src == t0.src do
      j := j + 1
    for jf in [0:2 ^ t0.l] do
      let es := (F.srcEnts t0.src jf).toArray
      for k in [i:j] do
        let t := ts.getD k default
        if !(es.getD t.idx default == t.at jf) then return false
    i := j
  return true

/-- `checkTerms` on an entry function `ents` (B1-IX-S: `checkTerms Q lay = checkTermsG (FL.ofLay Q lay).srcEnts`,
`LvmQTypedSWire.checkTerms_eqG`). -/
def checkTermsG (ents : TSrc → ℕ → List Ent) (ts : Array CTerm) : Bool := Id.run do
  let mut i := 0
  while i < ts.size do
    let t0 := ts.getD i default
    let mut j := i
    while j < ts.size && (ts.getD j default).src == t0.src do
      j := j + 1
    for jf in [0:2 ^ t0.l] do
      let es := (ents t0.src jf).toArray
      for k in [i:j] do
        let t := ts.getD k default
        if !(es.getD t.idx default == t.at jf) then return false
    i := j
  return true

/-- `checkTermsG` on an entry-array function `ents` and a term evaluation `atF` (`checkTermsG ents =
checkTermsGA (fun s jf ↦ (ents s jf).toArray) CTerm.at`, `LvmQTypedSWire.checkTermsG_eqA`). -/
def checkTermsGA (ents : TSrc → ℕ → Array Ent) (atF : CTerm → ℕ → Ent) (ts : Array CTerm) : Bool := Id.run do
  let mut i := 0
  while i < ts.size do
    let t0 := ts.getD i default
    let mut j := i
    while j < ts.size && (ts.getD j default).src == t0.src do
      j := j + 1
    for jf in [0:2 ^ t0.l] do
      let es := ents t0.src jf
      for k in [i:j] do
        let t := ts.getD k default
        if !(es.getD t.idx default == atF t jf) then return false
    i := j
  return true

/-- **`checkTerms` on `FLF`'s entries** and the one-pass words (B1-IX-S; `LvmQTypedSWire.checkTermsF_eq`: it is
`checkTerms`). -/
def checkTermsF (Q : Program) (lay : Lay) (ts : Array CTerm) : Bool :=
  let G := FLF.ofLay Q lay
  checkTermsGA (fun s jf ↦ (G.srcEnts s jf).toArray) CTerm.atF ts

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

/-! ## The relation -/

/-- **`(M_o z)(x)`**: matrix `o`'s row `x` against the words `z`. -/
def matZ (Q : Program) (lay : Lay) (o : ℕ) (z : ℕ → FK) (x : ℕ) : FE :=
  ((ents Q lay).filter fun e ↦ e.o == o && e.x == x).foldr (fun e acc ↦ e.c * FE.ofK (z e.y) + acc) 0

/-- `(A z)(x)`. -/
abbrev matA (Q : Program) (lay : Lay) (z : ℕ → FK) (x : ℕ) : FE := matZ Q lay 0 z x
/-- `(B z)(x)`. -/
abbrev matB (Q : Program) (lay : Lay) (z : ℕ → FK) (x : ℕ) : FE := matZ Q lay 1 z x
/-- `(D z)(x)`. -/
abbrev matD (Q : Program) (lay : Lay) (z : ℕ → FK) (x : ℕ) : FE := matZ Q lay 2 z x
/-- `(W z)(x)`. -/
abbrev matW (Q : Program) (lay : Lay) (z : ℕ → FK) (x : ℕ) : FE := matZ Q lay 3 z x

/-- **The wiring relation** (B-DES §1.1): `A z·B z + D z + W z = 0` at every slot. -/
def WiringRel (Q : Program) (lay : Lay) (z : ℕ → FK) : Prop :=
  ∀ x, matA Q lay z x * matB Q lay z x + matD Q lay z x + matW Q lay z x = 0

/-! ## `Φ_Q` -/

/-- `Φ_Q`'s variables: the selector `o` (2), `x` (20), `y` (21). -/
abbrev phiVars : ℕ := 2 + xVars + yVars

/-- The sparse multilinear sum `Σ_e c_e · eq(pt, idx e)`. -/
def phiSum (es : List Ent) (pt : List FE) : FE := es.foldr (fun e acc ↦ e.c * eqW pt e.idx + acc) 0

/-- **`Φ_Q` natively** (the brute-force sparse evaluator, B1-P1P2 §3's reference): at a point of `phiVars`
coordinates (`o ++ x ++ y`). -/
def PhiQF (Q : Program) (lay : Lay) (pt : List FE) : FE := phiSum (ents Q lay) pt

/-- **`Φ_Q` over `E`**: the `E`-valued multilinear map in `43` variables (the accumulator's `Φ`). -/
def PhiQ (Q : Program) (lay : Lay) (pt : List E) : E := FE.toExt3 (PhiQF Q lay (pt.map FE.ofExt3))

/-- **Matrix `o`'s extension at `(r_x, r_y)`** (natively; `rxy = r_x ++ r_y`, 41 coordinates): the value the
prover sends as `v_o` (B-DES §1.2 step 2). -/
def matMleF (Q : Program) (lay : Lay) (o : ℕ) (rxy : List FE) : FE :=
  ((ents Q lay).filter fun e ↦ e.o == o).foldr (fun e acc ↦ e.c * eqW rxy (e.x + 2 ^ xVars * e.y) + acc) 0

/-- Matrix `o`'s extension over `E`. -/
def matMle (Q : Program) (lay : Lay) (o : ℕ) (rxy : List E) : E :=
  FE.toExt3 (matMleF Q lay o (rxy.map FE.ofExt3))

/-! ## The evaluator (classes in `LvmWiringKT`, fitting in `LvmWiringKD`, kernels in `LvmWiringK`, compiler in
`LvmWiringKC`) -/

/-- **The evaluator's cache** of `(Q, lay)`: the class data (the terms) and the compiled evaluator. -/
structure PhiCache where
  /-- The terms. -/
  terms : List CTerm
  /-- The compiled evaluator (`LvmWiringK.Comp`) of the terms. -/
  comp : K.Comp
  deriving Inhabited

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

/-- A row's entry count (it does not depend on the iteration; `entCount_eq`). -/
def entCount (Q : Program) (lay : Lay) : TSrc → ℕ
  | .row b t => K.rowEntCount ((Q.blk b).tpl.getD t default)
  | .aux k r => K.auxEntCount (((lay.aux.getD k default).rows).getD r default)

/-- The canonical term keys: every row's entry positions. -/
def termKeys (Q : Program) (lay : Lay) : List (TSrc × ℕ) :=
  (rowsOf Q lay).flatMap fun s ↦ (List.range (entCount Q lay s)).map (s, ·)

/-- **The class check** (decidable, against `Addr.at` through the layout): the terms are the canonical keys in
order; every term has its row's iteration count, a matrix `o < 4` and aligned slots below `2^xVars`
(`K.TermWF`); every term is its row's entry at every iteration (the cover check: the keys; the class check:
the enumeration, on the layout's array caches `K.FL`, `K.checkTerms`; `rowEnts_eq` relates them to `srcEnts`).
Natively about `3·10^6` entry comparisons at P20; it belongs with A24's static facts. -/
def PhiCache.okB (Q : Program) (lay : Lay) (c : PhiCache) : Bool :=
  let ls := Q.blocks.toArray.map (·.lsize)
  let srcLF : TSrc → ℕ := fun
    | .row b _ => ls.getD b 0
    | .aux k _ => (lay.aux.getD k default).l
  c.terms.map (fun t ↦ (t.src, t.idx)) == termKeys Q lay &&
    c.terms.all (fun t ↦ t.l == srcLF t.src && K.termWFB t) &&
    K.checkTerms Q lay c.terms.toArray

/-- **The cache of `(Q, lay)`**: the terms fitted to the entries (`K.deriveTerms`), compiled
(`K.compileT`). -/
def cacheW (Q : Program) (lay : Lay) : PhiCache :=
  let ts := K.deriveTerms Q lay
  ⟨ts.toList, K.compileT ts⟩

/-- **The fast evaluator**: the compiled tables, atoms and carry-automaton passes (`K.evalC`). -/
def PhiQC (c : PhiCache) (pt : List FE) : FE := K.evalC c.comp pt

/-! # WP L-A: `rowEnts_eq`, `entCount_eq` (helpers `fl_`) -/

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

theorem fl_cellEnts_length (lay : Lay) (τ : Ty) (n : ℕ) (w : FE) : (lay.cellEnts τ n w).length = τ.limbs := by
  cases τ
  · simp only [Lay.cellEnts]; split <;> rfl
  · rfl

/-- **A row's entry count does not depend on the iteration** (statement). Owner L-A. -/
theorem entCount_eq (Q : Program) (lay : Lay) (s : TSrc) (jf : ℕ) :
    (srcEnts Q lay s jf).length = entCount Q lay s := by
  cases s with
  | row b t =>
    unfold srcEnts rowEnts entCount instEnts K.rowEntCount
    simp only [Program.inst, Lay.argEnts, Lay.resEnts]
    generalize (Q.blk b).tpl.getD t default = row
    obtain ⟨op, ty, args⟩ := row
    cases op <;> simp only [tagE, List.getD_eq_getElem?_getD, List.append_assoc, List.length_append, List.length_map, fl_cellEnts_length, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.length_cons, Nat.add_left_cancel_iff, List.length_nil] <;> (clear * - args ty; omega)
  | aux k r =>
    unfold srcEnts auxRowEnts entCount K.auxEntCount
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro e _
    obtain ⟨o, op, w⟩ := e
    cases op <;> simp only [tagE, Lay.aopEnts, List.map_cons, List.map_nil, List.length_cons, List.length_nil, zero_add, List.length_map, fl_cellEnts_length]

/-! ## Helpers for `PhiQC_eq` (prefix `phi_`) -/

theorem phi_id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

theorem phi_loop_inv {β : Type} (f : Unit → β → Id (ForInStep β)) (P R : β → Prop) (μ : β → ℕ)
    (hstep : ∀ b, P b → (∀ v, f () b = .done v → R v) ∧ (∀ v, f () b = .yield v → P v ∧ μ v < μ b)) :
    ∀ b, P b → R (forIn (m := Id) Lean.Loop.mk b f) := by
  intro b
  induction h : μ b using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    intro hb
    change R (Lean.Loop.forIn Lean.Loop.mk b f)
    rw [Lean.Loop.forIn_eq_of_monadTail]
    obtain ⟨h1, h2⟩ := hstep b hb
    cases hf : f () b with
    | done v => exact h1 v hf
    | yield v =>
      obtain ⟨hv, hμ⟩ := h2 v hf
      exact ih (μ v) (h ▸ hμ) v rfl hv

theorem phi_forIn_early {α : Type} (l : List α)
    (f : α → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)))
    (hf : ∀ a ∈ l, f a (none, ()) = .yield (none, ()) ∨ f a (none, ()) = .done (some false, ())) :
    ((forIn (m := Id) l (none, ()) f).1 = none → ∀ a ∈ l, f a (none, ()) = .yield (none, ())) ∧
      (forIn (m := Id) l (none, ()) f).1 ≠ some true := by
  induction l with
  | nil => simp only [List.forIn_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
  | cons a l ih =>
    have ih' := ih fun a' ha' => hf a' (List.mem_cons_of_mem a ha')
    rw [List.forIn_cons]
    rcases hf a List.mem_cons_self with h | h
    · rw [h]
      refine ⟨fun hn a' ha' => ?_, ih'.2⟩
      rcases List.mem_cons.1 ha' with rfl | ha'
      · exact h
      · exact ih'.1 hn a' ha'
    · rw [h]
      refine ⟨fun hn => ?_, fun hn => ?_⟩ <;> cases hn

theorem phi_forIn_early' {α : Type} (l : List α)
    (f : α → Option Bool × Unit → Id (ForInStep (Option Bool × Unit))) (G : α → Prop) (C : Prop)
    (hC : (∀ a ∈ l, G a) → C)
    (hf : ∀ a ∈ l, (f a (none, ()) = .yield (none, ()) ∧ G a) ∨ f a (none, ()) = .done (some false, ())) :
    ((forIn (m := Id) l (none, ()) f).1 = none → C) ∧ (forIn (m := Id) l (none, ()) f).1 ≠ some true := by
  have h := phi_forIn_early l f fun a ha => (hf a ha).imp And.left id
  refine ⟨fun hn => hC fun a ha => ?_, h.2⟩
  rcases hf a ha with h' | h'
  · exact h'.2
  · have := h.1 hn a ha
    rw [h'] at this
    cases this

theorem phi_checkTerms (Q : Program) (lay : Lay) (ts : Array CTerm)
    (hl : ∀ k k', k < ts.size → k' < ts.size → (ts.getD k default).src = (ts.getD k' default).src →
      (ts.getD k default).l = (ts.getD k' default).l)
    (h : K.checkTerms Q lay ts = true) :
    ∀ k < ts.size, ∀ jf < 2 ^ (ts.getD k default).l,
      ((K.FL.ofLay Q lay).srcEnts (ts.getD k default).src jf).toArray.getD (ts.getD k default).idx default =
        (ts.getD k default).at jf := by
  unfold K.checkTerms at h
  dsimp only [Id.run] at h
  generalize hR : (forIn (m := Id) Lean.Loop.mk ((none : Option Bool), (0 : ℕ)) _) = R at h
  have hpost : (R.1 = none → ∀ k < ts.size, ∀ jf < 2 ^ (ts.getD k default).l,
      ((K.FL.ofLay Q lay).srcEnts (ts.getD k default).src jf).toArray.getD (ts.getD k default).idx default =
        (ts.getD k default).at jf) ∧ R.1 ≠ some true := by
    rw [← hR]
    refine phi_loop_inv _ (fun s : Option Bool × ℕ => s.1 = none ∧ s.2 ≤ ts.size ∧ ∀ k < s.2, ∀ jf < 2 ^ (ts.getD k default).l,
      ((K.FL.ofLay Q lay).srcEnts (ts.getD k default).src jf).toArray.getD (ts.getD k default).idx default =
        (ts.getD k default).at jf)
      (fun s : Option Bool × ℕ => (s.1 = none → ∀ k < ts.size, ∀ jf < 2 ^ (ts.getD k default).l,
      ((K.FL.ofLay Q lay).srcEnts (ts.getD k default).src jf).toArray.getD (ts.getD k default).idx default =
        (ts.getD k default).at jf) ∧ s.1 ≠ some true) (fun s : Option Bool × ℕ => ts.size - s.2) ?_ _ ⟨rfl, Nat.zero_le _, by simp only [not_lt_zero, Array.getD_eq_getD_getElem?, List.getElem?_toArray, IsEmpty.forall_iff, implies_true]⟩
    rintro ⟨o, i⟩ ⟨ho, hi, hgood⟩
    dsimp only at ho hi hgood ⊢
    subst ho
    by_cases hlt : i < ts.size
    · rw [ite_eq_left hlt]
      simp only [phi_id_bind]
      generalize hJd : (forIn (m := Id) Lean.Loop.mk i _) = J
      obtain ⟨J, rfl⟩ : ∃ J' : ℕ, J' = J := ⟨J, rfl⟩
      have hJ : i < J ∧ J ≤ ts.size ∧
          ∀ k, i ≤ k → k < J → (ts.getD k default).src = (ts.getD i default).src := by
        rw [← hJd]
        refine phi_loop_inv _ (fun j : ℕ => i ≤ j ∧ j ≤ ts.size ∧
            ∀ k, i ≤ k → k < j → (ts.getD k default).src = (ts.getD i default).src)
          (fun j : ℕ => i < j ∧ j ≤ ts.size ∧
            ∀ k, i ≤ k → k < j → (ts.getD k default).src = (ts.getD i default).src)
          (fun j => ts.size - j) ?_ i ⟨le_rfl, hi, fun k h1 h2 => absurd h2 (by (clear * - h1 h2; omega))⟩
        rintro j ⟨h1, h2, h3⟩
        by_cases hc : (decide (j < ts.size) && (ts.getD j default).src == (ts.getD i default).src) = true
        · rw [ite_eq_left hc]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          refine ⟨fun v hv => (by cases hv), fun v hv => ?_⟩
          cases hv
          refine ⟨⟨by (clear * - h1; omega), by (clear * - hc; omega), fun k hk1 hk2 => ?_⟩, by (clear * - hc; omega)⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk2 with hk | rfl
          · exact h3 k hk1 hk
          · exact hc.2
        · rw [ite_eq_right hc]
          refine ⟨fun v hv => ?_, fun v hv => by cases hv⟩
          cases hv
          refine ⟨?_, h2, h3⟩
          rcases Nat.lt_or_eq_of_le h1 with h | rfl
          · exact h
          · exact absurd (by simp only [hlt, decide_true, Array.getD_eq_getD_getElem?, getElem?_pos, Option.getD_some, BEq.rfl, Bool.and_self]) hc
      generalize hSd : (forIn (m := Id) [:2 ^ (ts.getD i default).l] ((none : Option Bool), ()) _) = S
      obtain ⟨S, rfl⟩ : ∃ S' : Option Bool × Unit, S' = S := ⟨S, rfl⟩
      have hS : (S.1 = none → ∀ jf < 2 ^ (ts.getD i default).l, ∀ k, i ≤ k → k < J →
          ((K.FL.ofLay Q lay).srcEnts (ts.getD i default).src jf).toArray.getD (ts.getD k default).idx default =
            (ts.getD k default).at jf) ∧ S.1 ≠ some true := by
        rw [← hSd, Std.Legacy.Range.forIn_eq_forIn_range']
        refine phi_forIn_early' _ _ (fun jf => ∀ k, i ≤ k → k < J →
          ((K.FL.ofLay Q lay).srcEnts (ts.getD i default).src jf).toArray.getD (ts.getD k default).idx default =
            (ts.getD k default).at jf) _ (fun H jf hjf => H jf (List.mem_range'_1.2 ⟨Nat.zero_le _, by simp only [Std.Legacy.Range.size]; (clear * - hjf; omega)⟩)) ?_
        intro jf _
        generalize hKd : (forIn (m := Id) [i:J] ((none : Option Bool), ()) _) = KR
        obtain ⟨KR, rfl⟩ : ∃ K' : Option Bool × Unit, K' = KR := ⟨KR, rfl⟩
        have hK : (KR.1 = none → ∀ k, i ≤ k → k < J →
            ((K.FL.ofLay Q lay).srcEnts (ts.getD i default).src jf).toArray.getD (ts.getD k default).idx default =
              (ts.getD k default).at jf) ∧ KR.1 ≠ some true := by
          rw [← hKd, Std.Legacy.Range.forIn_eq_forIn_range']
          refine phi_forIn_early' _ _ (fun k =>
            ((K.FL.ofLay Q lay).srcEnts (ts.getD i default).src jf).toArray.getD (ts.getD k default).idx default =
              (ts.getD k default).at jf) _
            (fun H k hk1 hk2 => H k (List.mem_range'_1.2 ⟨hk1, by simp only [Std.Legacy.Range.size]; (clear * - hJ hk2; omega)⟩)) ?_
          intro k _
          by_cases hc : (!((K.FL.ofLay Q lay).srcEnts (ts.getD i default).src jf).toArray.getD
              (ts.getD k default).idx default == (ts.getD k default).at jf) = true
          · rw [ite_eq_left hc]; right; rfl
          · rw [ite_eq_right hc]
            left
            exact ⟨rfl, by simpa only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq, Decidable.not_not] using hc⟩
        obtain ⟨o', u⟩ := KR
        cases o' with
        | none => exact Or.inl ⟨rfl, hK.1 rfl⟩
        | some r =>
          cases r
          · exact Or.inr rfl
          · exact absurd rfl hK.2
      obtain ⟨o'', u⟩ := S
      cases o'' with
      | none =>
        refine ⟨fun v hv => (by cases hv), fun v hv => ?_⟩
        cases hv
        refine ⟨⟨rfl, hJ.2.1, fun k hk jf hjf => ?_⟩, by dsimp only; (clear * - hlt hJ; omega)⟩
        by_cases hki : k < i
        · exact hgood k hki jf hjf
        · have hsrc := hJ.2.2 k (by (clear * - hki; omega)) hk
          have hlk := hl k i (by (clear * - hJ hk; omega)) hlt hsrc
          rw [hsrc]
          exact hS.1 rfl jf (hlk ▸ hjf) k (by (clear * - hki; omega)) hk
      | some r =>
        refine ⟨fun v hv => ?_, fun v hv => by cases hv⟩
        cases hv
        exact ⟨fun hn => (by cases hn), hS.2⟩
    · rw [ite_eq_right hlt]
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · cases hv
        exact ⟨fun _ k hk => hgood k (by (clear * - hi hlt hk; omega)), by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩
      · cases hv
  obtain ⟨o, n⟩ := R
  cases o with
  | none => exact hpost.1 rfl
  | some r =>
    cases r
    · change false = true at h
      cases h
    · exact absurd rfl hpost.2

theorem phi_foldr_eq_sum {α : Type} (f : α → FE) (l : List α) :
    l.foldr (fun x acc => f x + acc) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, ih, List.map_cons, List.sum_cons]

theorem phi_sum_flatMap {α β : Type} (l : List α) (f : α → List β) (h : β → FE) :
    ((l.flatMap f).map h).sum = (l.map fun a => ((f a).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem phi_sum_comm (m n : ℕ) (f : ℕ → ℕ → FE) :
    ((List.range m).map fun a => ((List.range n).map fun b => f a b).sum).sum =
      ((List.range n).map fun b => ((List.range m).map fun a => f a b).sum).sum := by
  induction m with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, List.map_const', List.length_range, List.sum_replicate, nsmul_zero]
  | succ m ih => simp only [List.sum_range_succ, ih, List.sum_map_add]

theorem phi_sum_getD {α : Type} [Inhabited α] (l : List α) (h : α → FE) :
    ((List.range l.length).map fun i => h (l.getD i default)).sum = (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, List.map_cons,
      List.sum_cons, ← ih]
    rfl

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

theorem phi_phiSum (es : List Ent) (pt : List FE) :
    phiSum es pt = (es.map fun e => e.c * eqW pt e.idx).sum := by
  unfold phiSum
  exact phi_foldr_eq_sum (α := Ent) (fun e : Ent => e.c * eqW pt e.idx) es

theorem phi_termSum (t : CTerm) (pt : List FE) :
    K.termSum t pt = ((List.range (2 ^ t.l)).map (K.termAt t pt)).sum := by
  unfold K.termSum
  exact phi_foldr_eq_sum (K.termAt t pt) _

theorem phi_termSum_eq (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (t : CTerm) (pt : List FE)
    (hl : t.l = srcL Q lay t.src)
    (hg : ∀ jf < 2 ^ t.l, ((K.FL.ofLay Q lay).srcEnts t.src jf).toArray.getD t.idx default = t.at jf) :
    K.termSum t pt = ((List.range (2 ^ srcL Q lay t.src)).map fun jf =>
      ((srcEnts Q lay t.src jf).getD t.idx default).c *
        eqW pt ((srcEnts Q lay t.src jf).getD t.idx default).idx).sum := by
  rw [phi_termSum, ← hl]
  congr 1
  apply List.map_congr_left
  intro jf hjf
  have hw : t.wAt jf = (t.at jf).c := rfl
  rw [K.termAt, hw, ← hg jf (List.mem_range.1 hjf), rowEnts_eq Q lay hlay, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]

theorem phi_sum_keys (Q : Program) (lay : Lay) (ts : List CTerm) (F : TSrc → ℕ → FE)
    (hkeys : ts.map (fun t => (t.src, t.idx)) = termKeys Q lay) :
    (ts.map fun t => F t.src t.idx).sum =
      ((rowsOf Q lay).map fun s => ((List.range (entCount Q lay s)).map (F s)).sum).sum := by
  have : (ts.map fun t => F t.src t.idx) = (ts.map fun t => (t.src, t.idx)).map fun p => F p.1 p.2 := by
    rw [List.map_map]; rfl
  rw [this, hkeys, termKeys, phi_sum_flatMap]
  simp only [List.map_map, Function.comp_def]

theorem phi_row_swap (Q : Program) (lay : Lay) (pt : List FE) (s : TSrc) :
    ((List.range (entCount Q lay s)).map fun i => ((List.range (2 ^ srcL Q lay s)).map fun jf =>
      ((srcEnts Q lay s jf).getD i default).c * eqW pt ((srcEnts Q lay s jf).getD i default).idx).sum).sum =
    ((List.range (2 ^ srcL Q lay s)).map fun jf =>
      ((srcEnts Q lay s jf).map fun e => e.c * eqW pt e.idx).sum).sum := by
  rw [phi_sum_comm (entCount Q lay s) (2 ^ srcL Q lay s) fun i jf =>
      ((srcEnts Q lay s jf).getD i default).c * eqW pt ((srcEnts Q lay s jf).getD i default).idx]
  apply congrArg
  apply List.map_congr_left
  intro jf _
  rw [← entCount_eq Q lay s jf]
  exact phi_sum_getD (srcEnts Q lay s jf) fun e => e.c * eqW pt e.idx

theorem phi_rows_sum (Q : Program) (lay : Lay) (pt : List FE) :
    ((rowsOf Q lay).map fun s => ((List.range (2 ^ srcL Q lay s)).map fun jf =>
      ((srcEnts Q lay s jf).map fun e => e.c * eqW pt e.idx).sum).sum).sum = PhiQF Q lay pt := by
  unfold PhiQF ents rowsOf auxEnts
  simp only [phi_phiSum, List.map_append, List.sum_append, phi_sum_flatMap, phi_insts, List.map_map,
    Function.comp_def, srcL, srcEnts, rowEnts]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply congrArg
    apply List.map_congr_left
    intro b _
    exact phi_sum_comm _ _ _
  · apply congrArg
    apply List.map_congr_left
    intro k _
    exact phi_sum_comm _ _ _

theorem phi_getD_mem (ts : Array CTerm) (k : ℕ) (hk : k < ts.size) : ts.getD k default ∈ ts.toList := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk]
  simp only [Option.getD_some, Array.mem_toList_iff, Array.getElem_mem]

theorem phi_mem_getD (ts : Array CTerm) (t : CTerm) (ht : t ∈ ts.toList) :
    ∃ k < ts.size, ts.getD k default = t := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ht
  refine ⟨k, by simpa only [Array.length_toList] using hk, ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa only [Array.length_toList] using hk)]
  simp only [Option.getD_some, Array.getElem_toList]

theorem phi_termWF (t : CTerm) (h : K.termWFB t = true) : K.TermWF t := by
  simp only [K.termWFB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem phi_lsize_getD (Q : Program) (b : ℕ) :
    (Array.map (fun x => x.lsize) Q.blocks.toArray).getD b 0 = (Q.blk b).lsize := by
  rw [Array.getD_eq_getD_getElem?, Program.blk, List.getD_eq_getElem?_getD]
  simp only [Array.getElem?_map, List.getElem?_toArray]
  cases Q.blocks[b]? <;> rfl

/-- **The fast evaluator is `Φ_Q`** (B-DES §2, as `lvmTabsC_eq` today): on a checked layout and a checked
cache, at every point of `phiVars` coordinates. Owner **L-A** (with B1-K's evaluator and check). -/
theorem PhiQC_eq (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (hc : (cacheW Q lay).okB Q lay = true)
    (pt : List FE) (hpt : pt.length = phiVars) :
    PhiQC (cacheW Q lay) pt = PhiQF Q lay pt := by
  have hc' := hc
  unfold PhiCache.okB cacheW at hc'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Array.toArray_toList] at hc'
  obtain ⟨⟨hkeys, hall⟩, hchk⟩ := hc'
  have hl : ∀ t ∈ (K.deriveTerms Q lay).toList, t.l = srcL Q lay t.src := by
    intro t ht
    have h := (hall t ht).1
    revert h
    cases t.src with
    | row b r => intro h; rw [h]; exact phi_lsize_getD Q b
    | aux k r => intro h; exact h
  have hwf : ∀ t ∈ K.deriveTerms Q lay, K.TermWF t := fun t ht =>
    phi_termWF t (hall t (Array.mem_toList_iff.2 ht)).2
  have hg := phi_checkTerms Q lay (K.deriveTerms Q lay)
    (fun k k' hk hk' hs => by
      rw [hl _ (phi_getD_mem _ k hk), hl _ (phi_getD_mem _ k' hk'), hs]) hchk
  show K.evalC (K.compileT (K.deriveTerms Q lay)) pt = _
  rw [K.compileT_eq (K.deriveTerms Q lay) hwf pt hpt]
  rw [List.map_congr_left fun t ht => phi_termSum_eq Q lay hlay t pt (hl t ht) (by
    obtain ⟨k, hk, rfl⟩ := phi_mem_getD _ t ht
    exact hg k hk)]
  rw [phi_sum_keys Q lay _ (fun s i => ((List.range (2 ^ srcL Q lay s)).map fun jf =>
      ((srcEnts Q lay s jf).getD i default).c * eqW pt ((srcEnts Q lay s jf).getD i default).idx).sum) hkeys]
  simp only [phi_row_swap]
  exact phi_rows_sum Q lay pt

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

theorem lh_matZ_eq (Q : Program) (lay : Lay) (o : ℕ) (z : ℕ → FK) (x : ℕ) :
    matZ Q lay o z x = lh_val z ((ents Q lay).filter fun e ↦ e.o == o && e.x == x) :=
  phi_foldr_eq_sum (fun e : Ent ↦ e.c * FE.ofK (z e.y)) _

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

/-- **At a constraint slot only its instance has entries.** -/
theorem lh_ents_at {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {b t jf : ℕ}
    (hb : b < Q.blocks.length) (ht : t < (Q.blk b).tpl.length) (hjf : jf < 2 ^ (Q.blk b).lsize)
    (hc : Row.isCon ((Q.blk b).tpl.getD t default) = true) (o : ℕ) :
    (ents Q lay).filter (fun e ↦ e.o == o && e.x == lay.slot b t jf) =
      (instEnts Q lay (Q.inst b jf t)).filter (·.o == o) := by
  have hother : ∀ b' < Q.blocks.length, ∀ jf' < 2 ^ (Q.blk b').lsize, ∀ t' < (Q.blk b').tpl.length,
      ¬ (b' = b ∧ jf' = jf ∧ t' = t) →
        (instEnts Q lay (Q.inst b' jf' t')).filter (fun e ↦ e.o == o && e.x == lay.slot b t jf) = [] := by
    intro b' hb' jf' hjf' t' ht' hne
    rw [List.filter_eq_nil_iff]
    intro e he hp
    have h2 := (lh_instEnts_mem Q lay _ he).2.1
    have hcon := lh_instEnts_con Q lay _ he
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have := lh_slot_inj hlay hb' ht' hjf' hcon hb ht hjf hc (h2.symm.trans hp.2)
    exact hne ⟨this.1, this.2.2, this.2.1⟩
  have haux : (auxEnts lay).filter (fun e ↦ e.o == o && e.x == lay.slot b t jf) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact lh_aux_ne_slot hlay hb ht hjf hc e he hp.2
  rw [ents, List.filter_append, haux, List.append_nil, List.filter_flatMap, phi_insts, List.flatMap_assoc]
  rw [lh_flatMap_single _ b _ hb ?_]
  · rw [List.flatMap_assoc, lh_flatMap_single _ jf _ hjf ?_]
    · rw [List.flatMap_map, lh_flatMap_single _ t _ ht ?_]
      · refine List.filter_congr fun e he ↦ ?_
        have h2 : e.x = lay.slot b t jf := (lh_instEnts_mem Q lay _ he).2.1
        simp only [h2, beq_self_eq_true, Bool.and_true]
      · intro t' ht' hne; exact hother b hb jf hjf t' ht' fun h ↦ hne h.2.2
    · intro jf' hjf' hne
      rw [List.flatMap_map, List.flatMap_eq_nil_iff]
      intro t' ht'
      exact hother b hb jf' hjf' t' (List.mem_range.mp ht') fun h ↦ hne h.2.1
  · intro b' hb' hne
    rw [List.flatMap_assoc, List.flatMap_eq_nil_iff]
    intro jf' hjf'
    rw [List.flatMap_map, List.flatMap_eq_nil_iff]
    intro t' ht'
    exact hother b' hb' jf' (List.mem_range.mp hjf') t' (List.mem_range.mp ht') fun h ↦ hne h.1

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

/-- **One instance's relation and assertion** (L-B, for `LvmTyped.rowDef_of_wiring`): with the program check,
on a checked layout, with `z(one) = 1` and the relation at every slot; a `readd` instance's relation is assumed
(the mini-bus's or the static one), no other instance needs it; no `e2` instance (roll 11's programs). -/
theorem lh_row (Q : Program) (lay : Lay) (z : ℕ → FK) (hwf : Q.wf = true) (hlay : lay.Ok Q)
    (hone : z lay.one = 1) (h : WiringRel Q lay z) {i : Inst} (hi : i ∈ Q.insts)
    (hrd : ∀ lo m, i.row.op = .readd lo m → Q.RowDef (memOf lay z) i) (he2 : ∀ f h, i.row.op ≠ .e2 f h) :
    Q.RowDef (memOf lay z) i ∧ Program.RowAssert (memOf lay z) i := by
  obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := lh_mem_insts hi
  refine lh_row_at Q lay z hwf hlay hone hb hjf ht hi (fun hc ↦ ?_) hrd he2
  have := h (lay.slot b t jf)
  simp only [matA, matB, matD, matW, lh_matZ_eq, lh_ents_at hlay hb ht hjf hc] at this
  exact this
/-- **The wiring relation is the program's relations** (`LvmTyped.holds_of_wiring`): with the program check (for
`loadE`'s operand count), on a checked layout, with `z(one) = 1`, the relation at every slot and every `readd`'s
relation. -/
theorem lh_holds (Q : Program) (lay : Lay) (z : ℕ → FK) (hwf : Q.wf = true) (hlay : lay.Ok Q)
    (hone : z lay.one = 1) (h : WiringRel Q lay z)
    (hrd : ∀ i ∈ Q.insts, ∀ lo m, i.row.op = .readd lo m → Q.RowDef (memOf lay z) i)
    (hno : ∀ i ∈ Q.insts, ∀ f h, i.row.op ≠ .e2 f h) :
    Q.Holds (memOf lay z) ∧ Q.Asserts (memOf lay z) :=
  ⟨fun i hi ↦ (lh_row Q lay z hwf hlay hone h hi (hrd i hi) (hno i hi)).1,
    fun i hi ↦ (lh_row Q lay z hwf hlay hone h hi (hrd i hi) (hno i hi)).2⟩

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

/-- **At an auxiliary slot only its row has entries.** -/
theorem lh_ents_at_aux {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {k r j : ℕ} (hk : k < lay.aux.length)
    (hr : r < (lay.aux.getD k default).rows.length) (hj : j < 2 ^ (lay.aux.getD k default).l) (o : ℕ) :
    (ents Q lay).filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) =
      (auxRowEnts lay k r j).filter (·.o == o) := by
  obtain ⟨c, hc, hcl⟩ := lh_aux_chunk hlay hk hr
  have hinst : (Q.insts.flatMap (instEnts Q lay)).filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := lh_mem_insts hi
    have hcon := lh_instEnts_con Q lay _ he
    have hx : e.x = lay.slot b t jf := (lh_instEnts_mem Q lay _ he).2.1
    obtain ⟨c', hcr, hx1, hl⟩ := lh_con_chunk hlay hb ht hcon
    unfold Lay.slot at hx
    rw [hcr] at hx
    have := (lh_slotR_inj hlay hx1 hc (hl ▸ hjf) (hcl ▸ hj) (hx.symm.trans hp.2)).1
    have : b < lay.blocks.length := by rw [(lh_ok hlay).2.2.1]; exact hb
    (clear hb hc hcl hcon hcr he hi hj hjf hk hl hlay hp hr ht hx hx1; omega)
  have haux : ∀ k' < lay.aux.length, ∀ j' < 2 ^ (lay.aux.getD k' default).l,
      ∀ r' < (lay.aux.getD k' default).rows.length, ¬ (k' = k ∧ j' = j ∧ r' = r) →
        (auxRowEnts lay k' r' j').filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) = [] := by
    intro k' hk' j' hj' r' hr' hne
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    unfold auxRowEnts at he
    obtain ⟨op, -, he⟩ := List.mem_flatMap.mp he
    obtain ⟨-, h2, -⟩ := lh_mem_tagE he
    obtain ⟨c', hc', hcl'⟩ := lh_aux_chunk hlay hk' hr'
    have := lh_slotR_inj hlay hc' hc (hcl' ▸ hj') (hcl ▸ hj) (h2.symm.trans hp.2)
    exact hne ⟨by (clear * - this; omega), this.2.2, this.2.1⟩
  rw [ents, List.filter_append, hinst, List.nil_append, auxEnts]
  simp only [List.filter_flatMap]
  rw [lh_flatMap_single _ k _ hk fun k' hk' hne ↦ ?_]
  · rw [lh_flatMap_single _ j _ hj fun j' hj' hne ↦ ?_]
    · rw [lh_flatMap_single _ r _ hr fun r' hr' hne ↦ haux k hk j hj r' hr' fun h ↦ hne h.2.2]
      refine List.filter_congr fun e he ↦ ?_
      unfold auxRowEnts at he
      obtain ⟨op, -, he⟩ := List.mem_flatMap.mp he
      have h2 : e.x = lay.auxSlot k r j := (lh_mem_tagE he).2.1
      simp only [h2, beq_self_eq_true, Bool.and_true]
    · rw [List.flatMap_eq_nil_iff]
      intro r' hr'
      exact haux k hk j' hj' r' (List.mem_range.mp hr') fun h ↦ hne h.2.1
  · rw [List.flatMap_eq_nil_iff]
    intro j' hj'
    rw [List.flatMap_eq_nil_iff]
    intro r' hr'
    exact haux k' hk' j' (List.mem_range.mp hj') r' (List.mem_range.mp hr') fun h ↦ hne h.1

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

/-- **An auxiliary row holds** at every iteration (a checked layout, `z(one) = 1`, the wiring relation). -/
theorem lh_auxRow (Q : Program) (lay : Lay) (z : ℕ → FK) (hlay : lay.Ok Q) (hone : z lay.one = 1)
    (h : WiringRel Q lay z) {k r j : ℕ} (hk : k < lay.aux.length) (hj : j < 2 ^ (lay.aux.getD k default).l)
    (hr : r < (lay.aux.getD k default).rows.length) :
    ARowHolds lay z j ((lay.aux.getD k default).rows.getD r default) := by
  have := h (lay.auxSlot k r j)
  simp only [matA, matB, matD, matW, lh_matZ_eq, lh_ents_at_aux hlay hk hr hj, lh_auxVal hone] at this
  exact this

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

instance : Inhabited LSpec := ⟨⟨[], fun _ _ ↦ none, [], fun _ ↦ [], [], []⟩⟩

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

/-- First-fit placement of power-of-two items `(id, log size)`, largest first, into the free intervals `free`
(aligned inside them), else at the top (from `top`, aligned). Returns the bases (by id) and the extent. -/
def packFF (items : Array (ℕ × ℕ)) (free : List (ℕ × ℕ)) (top : ℕ) : Array ℕ × ℕ := Id.run do
  let sorted := items.qsort fun a b ↦ a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)
  let mut base := Array.replicate (items.foldl (fun m it ↦ max m (it.1 + 1)) 0) 0
  let mut fr : Array (ℕ × ℕ) := free.toArray
  let mut ptr := top
  for (id, lg) in sorted do
    let sz := 2 ^ lg
    let mut placed := false
    for k in [0:fr.size] do
      if !placed then
        let (a, b) := fr.getD k (0, 0)
        let a' := (a + sz - 1) / sz * sz
        if a' + sz ≤ b then
          base := base.set! id a'
          -- the interval's left gap stays free, the rest shrinks
          fr := (fr.set! k (a' + sz, b)).push (a, a')
          placed := true
    if !placed then
      let a' := (ptr + sz - 1) / sz * sz
      base := base.set! id a'
      if a' > ptr then fr := fr.push (ptr, a')
      ptr := a' + sz
  return (base, ptr)

/-! ## The layout with given dense intervals -/

/-- A `y` item of the solver. -/
inductive YItem where
  /-- Committed chunk `c` of block `b`, type `τ`. -/
  | ch (b : ℕ) (τ : Ty) (c : ℕ)
  /-- Dense interval `k`. -/
  | dn (k : ℕ)
  /-- Input region `k`. -/
  | inp (k : ℕ)
  /-- Lane `l` of input region `k` (`LSpec.inLanes`). -/
  | inpL (k l : ℕ)
  /-- `BITS` table `k`'s bit columns. -/
  | bits (k : ℕ)
  /-- The constant `1`. -/
  | one
  deriving BEq, Inhabited

/-- Solver statistics. -/
structure LayStats where
  /-- Committed words, dense (cells × limbs). -/
  wDense : ℕ
  /-- Committed words, padded (the committed regions' sizes). -/
  wPad : ℕ
  /-- Constraint rows. -/
  rows : ℕ
  /-- Constraint slots (padded). -/
  slots : ℕ
  /-- The `y` extent. -/
  yExt : ℕ
  /-- `log₂` of the committed region. -/
  comLog : ℕ
  /-- The `x` extent. -/
  xExt : ℕ
  /-- `log₂` of the `E` space. -/
  e : ℕ
  deriving Repr, Inhabited

/-- **The layout of `Q` with the dense cell intervals `dints`** (sorted, disjoint `(τ, lo, hi)`). -/
def mkLayD (Q : Program) (S : LSpec) (dints : Array (Ty × ℕ × ℕ)) : Lay × LayStats := Id.run do
  let qb := Q.blocks.toArray
  let nB := qb.size
  let stK := K.psumA (qb.map fun B ↦ B.tw .K * B.size) Q.nInK
  let stE := K.psumA (qb.map fun B ↦ B.tw .E * B.size) Q.nInE
  -- the dense interval of a block's τ results, if any
  let dOf (τ : Ty) (b : ℕ) : Option ℕ :=
    let lo := if τ == .K then stK.getD b 0 else stE.getD b 0
    (List.range dints.size).find? fun k ↦
      let (τ', l, h) := dints.getD k (.K, 0, 0)
      τ' == τ && decide (l ≤ lo ∧ lo < h)
  -- per block: the writers' sources, committed slot counts, constraint ranks
  let mut srcK : Array (List CSrc) := #[]
  let mut srcE : Array (List CSrc) := #[]
  let mut nComK : Array ℕ := #[]
  let mut nComE : Array ℕ := #[]
  let mut crs : Array (List (Option ℕ)) := #[]
  let mut nCon : Array ℕ := #[]
  for b in [0:nB] do
    let B := qb.getD b default
    let mut sK : Array CSrc := #[]
    let mut sE : Array CSrc := #[]
    let mut cr : Array (Option ℕ) := #[]
    let mut nk := 0
    let mut ne := 0
    let mut nc := 0
    let tp := B.tpl.toArray
    for t in [0:tp.size] do
      let r := tp.getD t default
      cr := cr.push (if Row.isCon r then some nc else none)
      if Row.isCon r then nc := nc + 1
      match r.writes with
      | some .K =>
        match r.op, S.aliasOf b t with
        | .readd .., some tg => sK := sK.push (.alias tg)
        | _, _ =>
          sK := sK.push (.slot nk)
          nk := nk + 1
      | some .E =>
        if r.op.kind == .loadE then sE := sE.push (.load r.args)
        else
          sE := sE.push (.slot ne)
          ne := ne + 1
      | none => pure ()
    srcK := srcK.push sK.toList
    srcE := srcE.push sE.toList
    nComK := nComK.push nk
    nComE := nComE.push ne
    crs := crs.push cr.toList
    nCon := nCon.push nc
  -- y items: (id, log size, isE)
  let mut items : Array (YItem × ℕ × Bool) := #[]
  for b in [0:nB] do
    let B := qb.getD b default
    let l := B.lsize
    if (dOf .K b).isNone then
      for (c, (_, n)) in (chunksOf (nComK.getD b 0)).zipIdx.map (fun (x, i) ↦ (i, x)) do
        items := items.push (.ch b .K c, l + clog2 n, false)
    if (dOf .E b).isNone then
      for (c, (_, n)) in (chunksOf (nComE.getD b 0)).zipIdx.map (fun (x, i) ↦ (i, x)) do
        items := items.push (.ch b .E c, l + clog2 n, true)
  for k in [0:dints.size] do
    let (τ, lo, hi) := dints.getD k (.K, 0, 0)
    items := items.push (.dn k, clog2 (hi - lo), τ == .E)
  let inK := S.inK.toArray
  let laneOf (k : ℕ) : ℕ := S.inLanes.getD k 1
  for k in [0:inK.size] do
    let (lo, hi, _) := inK.getD k (0, 0, .com)
    if laneOf k ≤ 1 then items := items.push (.inp k, clog2 (hi - lo), false)
    else
      for l in [0:laneOf k] do
        items := items.push (.inpL k l, clog2 ((hi - lo) / laneOf k), false)
  let auxW := S.auxWords.toArray
  for k in [0:auxW.size] do
    items := items.push (.bits k, clog2 (auxW.getD k 0), false)
  items := items.push (.one, 0, false)
  let virt (it : YItem) : Bool :=
    match it with
    | .inp k => (inK.getD k (0, 0, .com)).2.2 != .com
    | .inpL k _ => (inK.getD k (0, 0, .com)).2.2 != .com
    | .one => true
    | _ => false
  -- the E space
  let eIdx := (List.range items.size).filter fun i ↦ (items.getD i default).2.2
  let (ebase, eext) := packSeq (eIdx.toArray.map fun i ↦ (i, (items.getD i default).2.1, false))
  let e := clog2 eext
  -- the committed region `[0, 2^comLog)`: the E block (id = items.size) and the committed K items; then the
  -- virtual items above it
  let kIdx := (List.range items.size).filter fun i ↦ !(items.getD i default).2.2 && !virt (items.getD i default).1
  let vIdx := (List.range items.size).filter fun i ↦ virt (items.getD i default).1
  -- the E block at 0 (`4·2^e`); the K items first-fit into its free parts: each limb copy's tail past the E
  -- space's extent, and the fourth quarter
  let eTop := if eIdx.isEmpty then 0 else 4 * 2 ^ e
  let eFree : List (ℕ × ℕ) := if eIdx.isEmpty then [] else
    [(eext, 2 ^ e), (2 ^ e + eext, 2 * 2 ^ e), (2 * 2 ^ e + eext, 3 * 2 ^ e), (3 * 2 ^ e, 4 * 2 ^ e)]
  let (cbaseK, cext) := packFF (kIdx.toArray.map fun i ↦ (i, (items.getD i default).2.1)) eFree eTop
  let comLog := clog2 cext
  let (vbase, vext) := packSeq (vIdx.toArray.map fun i ↦ (i, (items.getD i default).2.1, false))
  let yext := 2 ^ comLog + vext
  let eb := 0
  -- limb-m base of item i
  let baseOf (i m : ℕ) : ℕ :=
    if (items.getD i default).2.2 then eb + m * 2 ^ e + ebase.getD i 0
    else if virt (items.getD i default).1 then 2 ^ comLog + vbase.getD i 0 else cbaseK.getD i 0
  let idOf (it : YItem) : ℕ := (List.range items.size).find? (fun i ↦ (items.getD i default).1 == it) |>.getD 0
  -- block layouts
  let mut blocks : Array BLay := #[]
  let mut wPad := 0
  let mut wDense := 0
  for b in [0:nB] do
    let B := qb.getD b default
    let l := B.lsize
    let mkCh (τ : Ty) (n : ℕ) : List RChunk :=
      if (dOf τ b).isSome then [] else
      (chunksOf n).zipIdx.map fun ((s0, m), c) ↦
        let i := idOf (.ch b τ c)
        ⟨s0, m, (List.range τ.limbs).map (baseOf i)⟩
    let chK := mkCh .K (nComK.getD b 0)
    let chE := mkCh .E (nComE.getD b 0)
    wPad := wPad + (chK.map fun c ↦ c.n * 2 ^ l).sum + 3 * (chE.map fun c ↦ c.n * 2 ^ l).sum
    wDense := wDense + (nComK.getD b 0 + 3 * nComE.getD b 0) * 2 ^ l
    blocks := blocks.push ⟨B.dims, stK.getD b 0, stE.getD b 0, B.tw .K, B.tw .E, srcK.getD b [], srcE.getD b [],
      chK, chE, crs.getD b []⟩
  -- dense and input regions
  let dense : List DReg := (List.range dints.size).map fun k ↦
    let (τ, lo, hi) := dints.getD k (.K, 0, 0)
    let i := idOf (.dn k)
    ⟨τ, lo, hi - lo, (List.range τ.limbs).map (baseOf i), 1, []⟩
  for k in [0:dints.size] do
    let (τ, lo, hi) := dints.getD k (.K, 0, 0)
    wPad := wPad + τ.limbs * 2 ^ clog2 (hi - lo)
  let inp : List DReg := (List.range inK.size).map fun k ↦
    let (lo, hi, _) := inK.getD k (0, 0, .com)
    if laneOf k ≤ 1 then ⟨.K, lo, hi - lo, [baseOf (idOf (.inp k)) 0], 1, []⟩
    else
      let lb := (List.range (laneOf k)).map fun l ↦ baseOf (idOf (.inpL k l)) 0
      ⟨.K, lo, hi - lo, [lb.headD 0], laneOf k, lb⟩
  -- the auxiliary blocks (`BITS` rows) on their word regions
  let aux := (S.auxOf fun k ↦ baseOf (idOf (.bits k)) 0).toArray
  for k in [0:auxW.size] do
    wPad := wPad + 2 ^ clog2 (auxW.getD k 0)
    wDense := wDense + auxW.getD k 0
  -- constraint chunks: blocks then auxiliary blocks; x items (id, log size)
  let mut xcs : Array XChunk := #[]
  for b in [0:nB] do
    let l := (qb.getD b default).lsize
    for (r0, n) in chunksOf (nCon.getD b 0) do
      xcs := xcs.push ⟨b, l, r0, n, 0⟩
  for k in [0:aux.size] do
    let A := aux.getD k default
    for (r0, n) in chunksOf A.rows.length do
      xcs := xcs.push ⟨nB + k, A.l, r0, n, 0⟩
  let (xbase, xext) := packSeq ((Array.range xcs.size).map fun i ↦
    let c := xcs.getD i default
    (i, c.l + clog2 c.n, false))
  let xsS := ((Array.range xcs.size).map fun i ↦ { xcs.getD i default with base := xbase.getD i 0 }).qsort
    fun a b ↦ a.base < b.base
  -- y regions: the committed region, then the virtual items
  let ysS := #[(⟨0, comLog, .com⟩ : YReg)] ++ (vIdx.toArray.map (fun i ↦
    let (it, lg, _) := items.getD i default
    (⟨2 ^ comLog + vbase.getD i 0, lg, match it with
      | .inp k => (inK.getD k (0, 0, .com)).2.2
      | .inpL k _ => (inK.getD k (0, 0, .com)).2.2
      | _ => .one⟩ : YReg))).qsort fun a b ↦ a.base < b.base
  let one := baseOf (idOf .one) 0
  let rows := nCon.foldl (· + ·) 0 + (aux.toList.map fun A ↦ A.rows.length * 2 ^ A.l).sum
  let slots := xsS.foldl (fun s c ↦ s + c.n * 2 ^ c.l) 0
  (⟨Q.nInK, Q.nInE, inp, dense, blocks.toList, aux.toList, xsS.toList, one, ysS.toList, S.cst⟩,
    ⟨wDense, wPad, rows, slots, yext, comLog, xext, e⟩)

/-! ## Dense intervals to a fixpoint -/

/-- The argument of entry `idx` of a template row (its operand list position), if the entry is an operand's. -/
def entArg (r : Row) (idx : ℕ) : Option ℕ :=
  let lm (k : ℕ) : ℕ := (r.args.getD k default).ty.limbs
  let walk (ks : List ℕ) : Option ℕ := Id.run do
    let mut acc := 0
    for k in ks do
      if idx < acc + lm k then return some k
      acc := acc + lm k
    return none
  match r.op with
  | .muladd => walk [0, 1, 2]
  | .lin .. => walk [0, 1]
  | .assert0 => walk [1, 0]
  | .fixmul => walk [0, 1]
  | _ => none

/-- Whether a term's class is a poor fit (points or many sub-cubes over at least 16 iterations). -/
def poorFit (t : CTerm) : Bool :=
  t.l ≥ 4 && match t.cls with
    | .point _ => true
    | .split ps => ps.length * 8 > 2 ^ t.l
    | _ => false

/-- The cell intervals of the poorly fitted reads, extended to the whole blocks they touch. -/
def denseInts (Q : Program) (lay : Lay) : Array (Ty × ℕ × ℕ) := Id.run do
  let ts := K.deriveTerms Q lay
  let qb := Q.blocks.toArray
  let F := K.FL.ofLay Q lay
  let mut out : Array (Ty × ℕ × ℕ) := #[]
  for t in ts do
    if !poorFit t then continue
    match t.src with
    | .row b r =>
      let B := qb.getD b default
      let row := B.tpl.getD r default
      match entArg row t.idx with
      | none => pure ()
      | some k =>
        let a := row.args.getD k default
        let lo := a.base
        let hi := a.base + dot a.strides (B.dims.map fun d ↦ 2 ^ d - 1)
        -- whole blocks of the read's type, committed writers only (no `loadE`, no alias)
        match F.owner a.ty lo, F.owner a.ty hi with
        | some b1, some b2 =>
          if b1 == b2 && lo == hi then pure () else
          let B1 := F.bl.getD b1 default
          let B2 := F.bl.getD b2 default
          let allCom := (List.range (b2 + 1 - b1)).all fun i ↦
            ((F.bl.getD (b1 + i) default).src a.ty).all fun s ↦ match s with | .slot _ => true | _ => false
          if allCom then out := out.push (a.ty, B1.st a.ty, B2.st a.ty + B2.tw a.ty * 2 ^ B2.l)
        | _, _ => pure ()
    | .aux .. => pure ()
  return out

/-- Merge intervals (per type, sorted, overlapping or touching merged). -/
def mergeInts (iv : Array (Ty × ℕ × ℕ)) : Array (Ty × ℕ × ℕ) := Id.run do
  let mut out : Array (Ty × ℕ × ℕ) := #[]
  for τ in [Ty.K, Ty.E] do
    let xs := (iv.filter (·.1 == τ)).qsort fun a b ↦ a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)
    for (_, lo, hi) in xs do
      let (τ', _, h') := out.back?.getD (.K, 0, 0)
      if out.size > 0 && τ' == τ && lo < h' then
        out := out.modify (out.size - 1) fun e ↦ (e.1, e.2.1, max e.2.2 hi)
      else out := out.push (τ, lo, hi)
  return out

/-- **The layout of `Q`**: the dense intervals to a fixpoint (at most `rounds`). -/
def mkLayR (Q : Program) (S : LSpec) (rounds : ℕ) : Lay × LayStats × Array (Ty × ℕ × ℕ) := Id.run do
  let mut dints : Array (Ty × ℕ × ℕ) := #[]
  let mut L := mkLayD Q S dints
  for _ in [0:rounds] do
    let m := mergeInts (dints ++ denseInts Q L.1)
    if m == dints then break
    dints := m
    L := mkLayD Q S dints
  return (L.1, L.2, dints)

/-- **The layout of `Q`** (dense intervals to a fixpoint, at most 8 rounds). -/
def mkLay (Q : Program) (S : LSpec) : Lay := (mkLayR Q S 8).1

end Lvm.Typed

namespace Lvm.Typed

/-! ## The dump for the prover (B1-P) -/

open Lvm.Loop

/-- A cell source in the dump: `s <slot>`, `l` (a `loadE`: limb `m` is operand `m`'s `K` word), `a <first target>
<stride>` (an alias; targets listed in full when not affine). -/
def csrcDump : CSrc → String
  | .slot s => s!"s {s}"
  | .load _ => "l"
  | .alias tg => "a " ++ " ".intercalate (tg.map toString)

/-- **The layout as text** (one line per item; `LvmTypedLayout`'s formulas read it): `N nInK nInE one`, `Y base log
src`, `I lo n bases…` (input regions), `D ty lo n bases…` (dense regions), `C lo n` (constant cells), per block
`B b dims… | stK stE twK twE`, `SK`/`SE` its writers' sources, `HK`/`HE s0 n bases…` its chunks, `R` its constraint
ranks, then `X blk l r0 n base` (constraint chunks) and `A k l` + `O o kind args… w` (auxiliary rows). A word of
limb `m` of slot `s` at iteration `jf` is `bases[m] + (s − s0)·2^l + jf`; a constraint at rank `r`, iteration `jf`
is `base + (r − r0)·2^l + jf`. -/
def layDump (lay : Lay) : String := Id.run do
  let ns (l : List ℕ) : String := " ".intercalate (l.map toString)
  let ty (t : Ty) : String := if t == .K then "K" else "E"
  let mut out : Array String := #[s!"N {lay.nInK} {lay.nInE} {lay.one}"]
  for r in lay.yregs do
    out := out.push s!"Y {r.base} {r.log} {repr r.src}"
  for d in lay.inp do
    -- B1-IX: a lane-split region (`lanes > 1`): `I lo n base0 | L lanes laneBase_0 … laneBase_{lanes−1}`
    out := out.push (s!"I {d.lo} {d.n} {ns d.bases}" ++ if d.lanes ≤ 1 then "" else s!" | L {d.lanes} {ns d.laneBases}")
  for d in lay.dense do
    out := out.push s!"D {ty d.ty} {d.lo} {d.n} {ns d.bases}"
  for c in lay.cst do
    out := out.push s!"C {c.1} {c.2.length}"
  for (B, b) in lay.blocks.zipIdx do
    out := out.push s!"B {b} {ns B.dims} | {B.stK} {B.stE} {B.twK} {B.twE}"
    out := out.push ("SK " ++ " ; ".intercalate (B.srcK.map csrcDump))
    out := out.push ("SE " ++ " ; ".intercalate (B.srcE.map csrcDump))
    for c in B.chK do
      out := out.push s!"HK {c.s0} {c.n} {ns c.bases}"
    for c in B.chE do
      out := out.push s!"HE {c.s0} {c.n} {ns c.bases}"
    out := out.push ("R " ++ ns (B.cr.map fun o ↦ o.getD 999999999))
  for c in lay.xs do
    out := out.push s!"X {c.blk} {c.l} {c.r0} {c.n} {c.base}"
  for (A, k) in lay.aux.zipIdx do
    out := out.push s!"A {k} {A.l} {A.rows.length}"
    for r in A.rows do
      for (o, a, w) in r.ops do
        let ad := match a with
          | .word b s => s!"w {b} {s}"
          | .cell a => s!"c {ty a.ty} {a.base} {ns a.strides}"
          | .one => "1"
        out := out.push s!"O {o} {ad} {w.c₀.val} {w.c₁.val} {w.c₂.val}"
      out := out.push "."
  return "\n".intercalate out.toList ++ "\n"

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

/-- **No `E2` row** (lvm2 E2F: roll 11's programs; `LvmTypedX.holds_of_wiringX` is the theorem with `E2` rows). -/
def NoE2 (Q : Program) : Prop := ∀ i ∈ Q.insts, ∀ f h, i.row.op ≠ .e2 f h

/-- **The auxiliary (`BITS`) rows hold** (L-D's `nodeT20`): on a checked layout, with `z(one) = 1` and the wiring
relation, row `r` of auxiliary block `k` at iteration `j` meets `A·B + D + W = 0` on its operands' values
(`aopVal`: a free word `z(b + s·j)`, a cell of `memOf lay z`, the constant `1`). -/
theorem auxRow_of_wiring (Q : Program) (lay : Lay) (z : ℕ → FK) (hlay : lay.Ok Q) (hone : z lay.one = 1)
    (h : WiringRel Q lay z) {k r j : ℕ} (hk : k < lay.aux.length) (hj : j < 2 ^ (lay.aux.getD k default).l)
    (hr : r < (lay.aux.getD k default).rows.length) :
    ARowHolds lay z j ((lay.aux.getD k default).rows.getD r default) :=
  lh_auxRow Q lay z hlay hone h hk hj hr

-- B1-S0's statement lacked `hwf`: a `loadE` row with a missing operand reads a constant cell through `Mem.arg`
-- but a free word through `memOf` (L-B H1 counterexample).
end Lvm.Typed

end ScopeLvmTyped
end BroadPackedBundle0128Part1
