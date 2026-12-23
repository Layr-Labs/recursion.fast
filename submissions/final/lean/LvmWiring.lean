-- New for lvm2 (roll 8 = B1, B1-S0 skeleton; B-DES §1.1, §1.3, §2; B1-P1P2 §1–§3): the four sparse matrices
-- `W, A, B, D` of a program and its typed layout, the wiring relation, `Φ_Q` (their multilinear extension in
-- 43 variables), the operand class data and the fast evaluator's interface. B1-K owns the evaluator `PhiQC`,
-- its cache and the class check; L-A proves `PhiQC_eq`.
import LvmWiringKC
import LvmFieldCorrect
import PackedBundle0039
import PackedBundle0091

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
