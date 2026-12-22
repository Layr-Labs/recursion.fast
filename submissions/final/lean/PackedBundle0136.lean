import LvmQKeccakLayer
import PackedBundle0105Part1
import PackedBundle0102

section ScopeLvmQKeccakGkr


-- (GOLF2: 3 declarations that `certified` does not use moved verbatim to `LvmQEqKeccakTapeOff`, outside its import closure.)

/-!
# QA1: the whole Keccak GKR verifier as a LoopIR gadget (`gkrGadget`)

`F`'s `verifyKeccak logSteps inst output` (`LvmDecideKeccak`) on a table of `2^(P+4)` instances,
as QL builder blocks (`BM`). The stream lane of the first FS answer (the segment challenge) is
`qs`; every later read is at a fixed lane offset from it (`gkrEnd` is the lane after the GKR).

1. **Constants** (`cstIns`, 256 `K` rows from the node flag `b`): per layer iteration `jf < 16`
   and `j < 16`, `K` cell `p.k + 16·jf + j` holds the RC bit at `2^j − 1` of
   `keccakRC[12 − jf − 1]` (`j < 7`), of `keccakRC[24 − jf − 1]` (`7 ≤ j < 14`), `first = [jf = 0]`
   (`j = 14`) and the gate `b·[jf < 12]` (`j = 15`); zero for the dummy iterations `jf ≥ 12`.
2. **First claim** (`preTB`): `lanes = eq` table of the five lane challenges,
   `last = eq(seg, 1)·Σ_{l<25} lanes_l·output_l`, value `committed + last`, `μ = eq` table of
   `inst[0..4)`, `κ = 1` (`Σ μ`), point `inst[4..) ++ [seg]`, `B = lanes[0..25)`, `a = 0`,
   `flip_i = lanes_0·x^(2^i − 1)`; then the `C = 57 + P` carried values as copy rows (`cpIns`), the
   cells the layer loop's `prev` reads at iteration `0`.
3. **The layers**: `loop [4]` of the layer template (`layerTB`, 12 layers + 4 dummies gated off).
   The template is built once at the origin (`lay0 P`: lanes from `0`, constants from `0`) and
   relocated (`relocI`): `K` operands of stride `16` move by the constants' cell, the others (the
   stream lanes) by the layers' first lane `qs + 57`. The carried claim of iteration `jf + 1` is
   the copy rows of `jf`.
4. **Openings**: the committed open (`scGadget` 6 rounds from `committed`), the instance sumcheck
   (4 rounds from the last claim's value), the input open (6 rounds); then (`fin1TB`) the 64
   slices (loaded twice, for the rotation block), the `eq` tables of the two slot points and of the
   last claim's `a`, the committed word and its gated check; (`rotIns`, `loop [6]`) the 64 rotated
   sums `R(s) = Σ_z slice_z·eq(a, (z + s) mod 64)` (iteration `i` gives `s = −i mod 64`); (`fin2TB`)
   `Σ_l (eq(slot, l)(1 + x) + eq(slot, 25 + l)x)·laneForm B R l`, `multilinearEval μ low` and the
   gated input check.

The correctness theorem is `gkr_spec` (`LvmQEqKeccakGkr`). New code; the reading of `F` it
replays is `LvmQEqKeccakRead`.
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm Lvm.Loop Lvm.Loop.Build

/-! ## Operands across blocks -/

/-- A cell as a fixed operand. -/
def gkS (c : Cell) : Src := .ext c.addr

/-- A result of a straight block `o` (`loop []`) as an operand of a later block. -/
def Src.gkOut (o : LoopOut) : Src → Src
  | .loc n => .ext (o.cell n 0).addr
  | s => s

/-- A result of a straight block `o` as a cell. -/
def Src.gkCell (o : LoopOut) : Src → Cell
  | .loc n => o.cell n 0
  | .ext a => ⟨a.ty, a.base⟩
  | .prev _ => default

/-! ## The relocated layer template -/

/-- Relocate an operand: stride-`16` `K` operands (the constants) by `cst`, other strided ones
(the stream lanes) by `q`. -/
def relocS (q cst : Nat) : Src → Src
  | .ext ⟨τ, b, [s]⟩ => if s = 16 then .ext ⟨τ, cst + b, [s]⟩ else .ext ⟨τ, q + b, [s]⟩
  | x => x

/-- Relocate an instruction's operands. -/
def relocI (q cst : Nat) (i : Ins) : Ins := ⟨i.op, i.ty, i.args.map (relocS q cst)⟩

/-- The first carried copy row of the layer template. -/
def cbOf (P : Nat) : Nat := (layerTB ⟨P, 0, 0, 0⟩ 0).2.length - (57 + P)

/-- The layer at the origin. -/
def lay0 (P : Nat) : LCfg := ⟨P, 0, 0, cbOf P⟩

/-- The layer template at the origin. -/
def layIns (P : Nat) : List Ins := (layerTB (lay0 P) 0).2

/-- The layer template, its lanes from `q`, its constants from `cst`. -/
def layTpl (P q cst : Nat) : List LRow := tplOf ((layIns P).map (relocI q cst))

/-- The structural facts of the layer template the proof reads (decided for each `P`): its length
is `cb + C`, every assertion is gated by constant `15`, and the last `C` rows write consecutive
`E` cells. -/
def layOk (P : Nat) : Bool :=
  (layIns P).length == cbOf P + (57 + P) &&
  (layIns P).all (fun i => i.op != .assert0 || i.args.getD 1 default == (lay0 P).k 15) &&
  ((layIns P).drop (cbOf P)).all fun i => i.ty == .E && i.op != .assert0

/-! ## The constants -/

/-- Bit `2^i − 1` of a round constant, in `K`. -/
def rcK (rc : UInt64) (i : Nat) : FK := if rc.toNat.testBit (iotaPos i) then 1 else 0

/-- Constant `j < 15` of layer iteration `jf`. -/
def cstK (jf j : Nat) : FK :=
  if 12 ≤ jf then 0
  else if j < 7 then rcK (keccakRC.getD (gkrDepth * 1 - jf - 1) 0) j
  else if j < 14 then rcK (keccakRC.getD (gkrDepth * 2 - jf - 1) 0) (j - 7)
  else if jf = 0 then 1 else 0

/-- Row `t = 16·jf + j` of the constants: `b + b + k'` (a constant), or the gate `b·[jf < 12]`. -/
def cstI (b : Src) (t : Nat) : Ins :=
  if t % 16 = 15 then ⟨.lin (if t / 16 < 12 then 0 else 1) 0, .K, [b, b]⟩
  else ⟨.lin 1 (cstK (t / 16) (t % 16)), .K, [b, b]⟩

/-- The constants block. -/
def cstIns (b : Src) : List Ins := (List.range 256).map (cstI b)

/-! ## The first claim -/

/-- What the first-claim block exports. -/
structure PreOut where
  /-- The committed scalar. -/
  com : Src
  /-- The segment challenge. -/
  seg : Src
  /-- The `eq` table of the lane challenges. -/
  lanes : List Src
  /-- The carried claim (`C` values). -/
  carried : List Src

/-- **The first claim** (`keccakFirstClaim`). -/
def preTB (P qs : Nat) (inst out : Nat → Src) (b : Src) : TB PreOut :=
  gZero b >>= fun z => gOne z >>= fun one =>
  gLoad qs [] >>= fun seg =>
  mapTB (fun k => gLoad (qs + 9 * (k + 1)) []) (List.range 5) >>= fun lp =>
  gLoad (qs + 54) [] >>= fun com =>
  gEqTab z [one] lp >>= fun lanes =>
  gDot z ((List.range 25).map fun l => (lanes.getD l default, out l)) >>= fun dt =>
  gMul seg dt com >>= fun v0 =>
  gEqTab z [one] ((List.range 4).map inst) >>= fun mu =>
  mapTB (fun i => gScale (FK.x ^ iotaPos i) (lanes.getD 0 default)) (List.range 7) >>= fun fl =>
  pure ⟨com, seg, lanes, [v0] ++ mu ++ [one] ++ (List.range P).map (fun i => inst (4 + i)) ++ [seg] ++
    lanes.take 25 ++ List.replicate 6 z ++ fl⟩

/-- Copy rows of the carried values. -/
def cpIns (l : List Src) : List Ins := l.map fun a => linI 0 0 a a

/-! ## The openings -/

/-- What the first opening block exports. -/
structure Fin1Out where
  /-- A zero. -/
  z : Src
  /-- A one. -/
  one : Src
  /-- The committed word. -/
  word : Src
  /-- The slices, twice. -/
  sl : List Src
  /-- The `eq` table of the input open's slot point. -/
  e3 : List Src
  /-- The `eq` table of the last claim's slice challenges `a`. -/
  ea : List Src

/-- The slices (twice), the `eq` tables, the committed word and its check
`b·(Σ_l eq(slot, 25 + l)·(1 + seg)·lanes_l·word + value) = 0`. -/
def fin1TB (qO : Nat) (b : Src) (slot1 slot3 aF : List Src) (seg val1 : Src) (lanes : List Src) : TB Fin1Out :=
  mapTB (fun k => gLoad (qO + 243 + 3 * (k % 64)) []) (List.range 128) >>= fun sl =>
  gZero b >>= fun z => gOne z >>= fun one =>
  gLoad (qO + 90) [] >>= fun word =>
  gEqTab z [one] slot1 >>= fun e1 =>
  gDot z ((List.range 25).map fun l => (e1.getD (25 + l) default, lanes.getD l default)) >>= fun wc =>
  gOne seg >>= fun f =>
  gMul wc f z >>= fun w =>
  gMul w word val1 >>= fun t =>
  gAssert t b >>= fun _ =>
  gEqTab z [one] slot3 >>= fun e3 =>
  gEqTab z [one] aF >>= fun ea =>
  pure ⟨z, one, word, sl, e3, ea⟩

/-- The rotated sums: iteration `i`, row `w`: `Σ_{w' ≤ w} eq(a, w')·slice2[w' + i]` (`sb` the
first slice cell). -/
def rotIns (ea : List Src) (sb : Nat) (z : Src) : List Ins :=
  (List.range 64).map fun w =>
    mulI (ea.getD w default) (.ext ⟨.E, sb + w, [1]⟩) (if w = 0 then z else .loc (w - 1))

/-- `foldPairs` (one coordinate of `multilinearEval`), `r1 = 1 + r`. -/
def gFoldPairs (z r1 r : Src) : List Src → TB (List Src)
  | a :: b :: rest => gMul b r z >>= fun t => gMul a r1 t >>= fun x =>
      gFoldPairs z r1 r rest >>= fun xs => pure (x :: xs)
  | _ => pure []

/-- `multilinearEval mle point`. -/
def gMle (z : Src) : List Src → List Src → TB Src
  | cur, [] => pure (cur.headD z)
  | cur, r :: rs => gOne r >>= fun r1 => gFoldPairs z r1 r cur >>= fun nxt => gMle z nxt rs

/-- The input check `b·(multilinearEval μ low · Σ_l W_l·laneForm B R l + value) = 0`. -/
def fin2TB (b z : Src) (B : List Src) (R : Nat → Src) (e3 : List Src) (x : Src) (mu low : List Src)
    (val3 : Src) : TB Unit :=
  gOne x >>= fun x1 =>
  gSumMap z 25 (fun l => gLaneForm z B R l >>= fun lf => gMul (e3.getD l default) x1 z >>= fun u =>
    gMul (e3.getD (25 + l) default) x u >>= fun u' => gMul u' lf z) >>= fun tot =>
  gMle z mu low >>= fun mle =>
  gMul mle tot val3 >>= fun t => gAssert t b

/-! ## The gadget -/

/-- The gadget's outputs (`F`'s `KeccakOut` as cells). -/
structure GkrOut where
  /-- The committed-output word claim's point. -/
  wordPoint : List Cell
  /-- Its value. -/
  word : Cell
  /-- The slice point. -/
  slicePoint : List Cell
  /-- The slices. -/
  slices : List Cell

/-- The values of the outputs. -/
def GkrOut.vals (o : GkrOut) (M : Mem) : KeccakOut :=
  ⟨o.wordPoint.map (Cell.val M), o.word.val M, o.slicePoint.map (Cell.val M), o.slices.map (Cell.val M)⟩

/-- The lane of the committed open's first message. -/
def gkrQO (P qs : Nat) : Nat := qs + 57 + 12 * (lay0 P).str

/-- The lane after the GKR. -/
def gkrEnd (P qs : Nat) : Nat := gkrQO P qs + 435

/-- **`F`'s `verifyKeccak (P + 4) inst output`**, its first FS answer at lane `qs`, the caller's
instance point and output lanes in cells `inst i` (`i < P + 4`), `out l` (`l < 25`), the node flag
`b` gating every check. -/
def gkrGadget (P qs : Nat) (inst out : Nat → Cell) (b : Cell) : BM GkrOut :=
  getPtr >>= fun p =>
  loop [] (tplOf (cstIns (gkS b))) >>= fun _ =>
  loop [] (tplOf (preTB P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).2) >>= fun pre =>
  let F := (preTB P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).1
  loop [] (tplOf (cpIns (F.carried.map (Src.gkOut pre)))) >>= fun _ =>
  loop [4] (layTpl P (qs + 57) p.k) >>= fun lay =>
  let cb := cbOf P
  let qO := gkrQO P qs
  scGadget 3 2 qO .plain (F.com.gkCell pre) >>= fun sc1 =>
  scGadget 2 2 (qO + 93) .plain (lay.cell cb 11) >>= fun sc2 =>
  scGadget 3 2 (qO + 153) .plain (sc2.cell 5 3) >>= fun sc3 =>
  let G := fin1TB qO (gkS b) ((List.range 6).map fun i => gkS (sc1.cell 2 i))
    ((List.range 6).map fun i => gkS (sc3.cell 2 i)) ((List.range 6).map fun i => gkS (lay.cell (cb + 44 + P + i) 11))
    (F.seg.gkOut pre) (gkS (sc1.cell 5 5)) (F.lanes.map (Src.gkOut pre))
  loop [] (tplOf (G 0).2) >>= fun f1 =>
  loop [6] (tplOf (rotIns ((G 0).1.ea.map (Src.gkOut f1)) f1.p.e ((G 0).1.z.gkOut f1))) >>= fun rot =>
  loop [] (tplOf (fin2TB (gkS b) ((G 0).1.z.gkOut f1)
    ((List.range 25).map fun l => gkS (lay.cell (cb + 19 + P + l) 11))
    (fun s => gkS (rot.cell 63 ((64 - s) % 64))) ((G 0).1.e3.map (Src.gkOut f1))
    (gkS (lay.cell (cb + 18 + P) 11)) ((List.range 16).map fun i => gkS (lay.cell (cb + 1 + i) 11))
    ((List.range 4).map fun i => gkS (sc2.cell 2 i)) (gkS (sc3.cell 5 5)) 0).2) >>= fun _ =>
  pure ⟨(List.range (P + 4)).map inst ++ (List.range 6).map (fun i => sc1.cell 2 i),
    (G 0).1.word.gkCell f1,
    (List.range 4).map (fun i => sc2.cell 2 i) ++ (List.range P).map (fun i => lay.cell (cb + 18 + i) 11) ++
      (List.range 6).map (fun i => sc3.cell 2 i),
    (List.range 64).map fun k => ((G 0).1.sl.getD k default).gkCell f1⟩

/-! ## The tape (lvm2 S2, BLUEPRINT2 T2): one segment of depth 24

T-G's `tapeGkr` (`gkrProgS Shape.tape`): five lane challenges, the `24` layers of
`verifyKeccakLayerS Shape.tape` from `tapeFirstClaim`, no segment challenge, no `committed`, no
openings; the result is the input claim. The layer template is v1's (`layerTB`, `P + 1` pack
rounds): the tape's claim has `P + 1` point coordinates (`ClaimShape P`, the top one the pack's top
bit) and its `ι` uses one round constant, `RC[23 − step]` (`layerRCS Shape.tape`). The template's
two-segment mix `(1 + σ)·ι₀ + σ·ι₁` is the identity when both constant slots hold the same bits, so
the tape's constants put `RC[23 − step]` in slots `0–6` and `7–13`: no new template, no new layer
proof (`layer_core` is generic in the two constants). The `24` iterations are two loops, `2^4` then
`2^3` (no dummy iteration: `2^5` would cost 8 layers' words for nothing), the second relocated by
`16` layers; its carried claim at iteration `0` is the first loop's last copy rows (`E` cells are
contiguous across the two blocks). -/

/-- Constant `j < 15` of tape layer `jf`: `RC[23 − jf]`'s bits at `2^i − 1` in slots `0–6` and
again in `7–13`, `first = [jf = 0]`. -/
def cstKT (jf j : Nat) : FK :=
  if tapeDepth ≤ jf then 0
  else if j < 7 then rcK (keccakRC.getD (tapeDepth - jf - 1) 0) j
  else if j < 14 then rcK (keccakRC.getD (tapeDepth - jf - 1) 0) (j - 7)
  else if jf = 0 then 1 else 0

/-- Row `t = 16·jf + j` of the tape's constants: `b + b + k'`, or the gate `b` (every layer real). -/
def cstIT (b : Src) (t : Nat) : Ins :=
  if t % 16 = 15 then ⟨.lin 0 0, .K, [b, b]⟩
  else ⟨.lin 1 (cstKT (t / 16) (t % 16)), .K, [b, b]⟩

/-- The tape's constants block (`16` per layer). -/
def cstInsT (b : Src) : List Ins := (List.range (16 * tapeDepth)).map (cstIT b)

/-- **The tape's first claim** (`tapeFirstClaim inst lanesPt output`): the lane challenges at lanes
`qs + 9 k`, `value = Σ_{l<25} lanes_l·output_l`, `μ = eq(inst[0..4))`, `κ = 1`, point
`inst[4..P+5)`, `B = lanes[0..25)`, `a = 0`, `flip_i = lanes_0·x^(2^i − 1)`. -/
def preTBT (P qs : Nat) (inst out : Nat → Src) (b : Src) : TB PreOut :=
  gZero b >>= fun z => gOne z >>= fun one =>
  mapTB (fun k => gLoad (qs + 9 * k) []) (List.range 5) >>= fun lp =>
  gEqTab z [one] lp >>= fun lanes =>
  gDot z ((List.range 25).map fun l => (lanes.getD l default, out l)) >>= fun v0 =>
  gEqTab z [one] ((List.range 4).map inst) >>= fun mu =>
  mapTB (fun i => gScale (FK.x ^ iotaPos i) (lanes.getD 0 default)) (List.range 7) >>= fun fl =>
  pure ⟨z, z, lanes, [v0] ++ mu ++ [one] ++ (List.range (P + 1)).map (fun i => inst (4 + i)) ++
    lanes.take 25 ++ List.replicate 6 z ++ fl⟩

/-- The lane of the first layer's first product scalar. -/
def tapeQ (qs : Nat) : Nat := qs + 45

/-- The tape's result: the input claim's carried cells (`value, μ[16], κ, point[P+1], B[25], a[6],
flip[7]`), cell `j` of the claim. -/
structure TapeOut where
  /-- The carried values of the last layer. -/
  cv : Nat → Cell

/-- **`F`'s tape GKR** (`tapeGkr (P + 5) inst output`), its first lane challenge at lane `qs`, the
instance point in `inst i` (`i < P + 5`), the `25` output scalars in `out l`, every check gated by
`b`. -/
def tapeGadget (P qs : Nat) (inst out : Nat → Cell) (b : Cell) : BM TapeOut :=
  getPtr >>= fun p =>
  loop [] (tplOf (cstInsT (gkS b))) >>= fun _ =>
  loop [] (tplOf (preTBT P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).2) >>= fun pre =>
  let F := (preTBT P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).1
  loop [] (tplOf (cpIns (F.carried.map (Src.gkOut pre)))) >>= fun _ =>
  loop [4] (layTpl P (tapeQ qs) p.k) >>= fun _ =>
  loop [3] (layTpl P (tapeQ qs + 16 * (lay0 P).str) (p.k + 16 * 16)) >>= fun lay =>
  pure ⟨fun j => lay.cell (cbOf P + j) 7⟩

/-! ## The layer template's structure, per shape

The kernel decides `layOk P` on the RMFE literals (`projLit`, `embedLit`): `layOk_eq_lit` rewrites
it, for every `P`, into `layOkT (layerTBT projLit embedLit) P`, where `layerTBT` is `layerTB` with
the two tables as parameters (`layerTB_eq_tbl`, by `rfl`) and `layOkT T` is `layOk` with `T` in
place of `layerTB` (`layOk_eq_T`, by `rfl`). The decided statement is then the evaluated form
itself, and the main theorem's cast is a rewrite of `layOk P` alone. The proofs then rewrite
`layerTBT` into `layerTBF` (`layerTBT_eq_F`) and `layOkT` into `layOkTR` (`layOkT_eq_R`), the same
values in forms the kernel evaluates faster (below). -/

/-- `layerTB` with the RMFE tables `pr` (`rmfeProject`), `em` (`rmfeEmbed`) as parameters. -/
def layerTBT (pr em : List Nat) (c : LCfg) : TB Unit :=
  let str := [c.str]
  let value := c.pv 0
  let mu := (List.range 16).map fun i => c.pv (1 + i)
  let kappa := c.pv 17
  let point := (List.range (c.P + 1)).map fun i => c.pv (18 + i)
  let B := (List.range 25).map fun l => c.pv (19 + c.P + l)
  let a := (List.range 6).map fun i => c.pv (44 + c.P + i)
  let flips := (List.range 7).map fun i => c.pv (50 + c.P + i)
  let q := c.q
  gZero (.ext ⟨.K, q, str⟩) >>= fun z => gOne z >>= fun one =>
  mapTB (fun k => gLoad (q + 3 * k) str) (List.range productBits) >>= fun prod =>
  gLoad (q + 141) str >>= fun s =>
  gProj z pr mu prod >>= fun proj =>
  gOne (point.getD c.P default) >>= fun seg0 =>
  gDot z ((List.range 7).map fun i => (c.k i, flips.getD i default)) >>= fun in0 =>
  gDot z ((List.range 7).map fun i => (c.k (7 + i), flips.getD i default)) >>= fun in1 =>
  gDot z [(seg0, in0), (point.getD c.P default, in1)] >>= fun iota =>
  gMul iota kappa proj >>= fun e1 => gAdd e1 value >>= fun e1' => gAssert e1' (c.k 15) >>= fun _ =>
  gInst z one s em >>= fun mk =>
  gHorner s (prod.getD 46 default) ((List.range 46).reverse.map fun k => prod.getD k default) >>= fun v0 =>
  gPackRounds z str (q + 150) point v0 one >>= fun pk =>
  gLocalRounds str 11 (q + 150 + 15 * (c.P + 1)) pk.1 >>= fun lc =>
  let q3 := q + 348 + 15 * (c.P + 1)
  mapTB (fun k => gLoad (q3 + 3 * k) str) (List.range 3) >>= fun t =>
  gLoad (q3 + 9) str >>= fun beta =>
  gEqTab z [one] (lc.2.take 3) >>= fun tbLo => gEqTab z [one] ((lc.2.drop 3).take 3) >>= fun tbHi =>
  gEqTab z [one] (a.take 3) >>= fun taLo => gEqTab z [one] (a.drop 3) >>= fun taHi =>
  gEqTab z [one] (lc.2.drop 6) >>= fun eL =>
  mapTB (gLowTab z taLo tbLo 0) (List.range 8) >>= fun L0 =>
  mapTB (gLowTab z taLo tbLo 1) (List.range 8) >>= fun L1 =>
  mapTB (gHighTab z taHi tbHi) (List.range 8) >>= fun H =>
  mapTB (gShift z L0 L1 H) (List.range 64) >>= fun sh =>
  gSumMap z 25 (fun l => gLaneForm z B (fun r => sh.getD r default) l >>= fun lf =>
    gMul (eL.getD l default) lf z) >>= fun Wk =>
  gSumMap z 25 (fun l => gMul (eL.getD l default) (B.getD l default) z) >>= fun dfB =>
  gIndex z 0 one (lc.2.take 6) >>= fun idx => gMul dfB idx z >>= fun Wf =>
  gAdd Wf Wk >>= fun d => gMul (c.k 14) d Wk >>= fun W =>
  gMul mk.2 (t.getD 0 default) z >>= fun kt0 => gAdd mk.2 (t.getD 1 default) >>= fun k1 =>
  gMul k1 (t.getD 2 default) kt0 >>= fun m => gMul pk.2.1 W z >>= fun sw => gMul sw m lc.1 >>= fun e2 =>
  gAssert e2 (c.k 15) >>= fun _ =>
  gMul beta (t.getD 2 default) (t.getD 1 default) >>= fun tt => gMul beta tt (t.getD 0 default) >>= fun v' =>
  gLaneW eL beta >>= fun B' =>
  gEqTab z [one] (lc.2.take 6) >>= fun A' =>
  mapTB (gFlip z B' A') (List.range 7) >>= fun fl =>
  mapTB gCopy ([v'] ++ mk.1 ++ [mk.2] ++ pk.2.2 ++ B' ++ lc.2.take 6 ++ fl) >>= fun _ => pure ()

theorem layerTB_eq_tbl : layerTB = layerTBT rmfeProject rmfeEmbed := rfl

/-- `cbOf` for the template builder `T`. -/
def cbOfT (T : LCfg → TB Unit) (P : Nat) : Nat := (T ⟨P, 0, 0, 0⟩ 0).2.length - (57 + P)

/-- `lay0` for the template builder `T`. -/
def lay0T (T : LCfg → TB Unit) (P : Nat) : LCfg := ⟨P, 0, 0, cbOfT T P⟩

/-- `layIns` for the template builder `T`. -/
def layInsT (T : LCfg → TB Unit) (P : Nat) : List Ins := (T (lay0T T P) 0).2

/-- `layOk` for the template builder `T`. -/
def layOkT (T : LCfg → TB Unit) (P : Nat) : Bool :=
  (layInsT T P).length == cbOfT T P + (57 + P) &&
  (layInsT T P).all (fun i => i.op != .assert0 || i.args.getD 1 default == (lay0T T P).k 15) &&
  ((layInsT T P).drop (cbOfT T P)).all fun i => i.ty == .E && i.op != .assert0

theorem layOk_eq_T (P : Nat) : layOk P = layOkT layerTB P := rfl

theorem layOk_eq_lit (P : Nat) : layOk P = layOkT (layerTBT projLit embedLit) P := by
  rw [layOk_eq_T, layerTB_eq_tbl, rmfeProject_eq, rmfeEmbed_eq]

/-! ## Fast evaluation of the layer template (proof help)

`mapTB` ends each step in `pure`, so its instructions are `l₀ ++ ((l₁ ++ (… ++ [])) ++ [])`: a kernel
walk of the list takes element `j` through `j` appends (quadratic; `gSumMap`, `gEqTab`, `gInst`, the
lane and table gadgets all call it). The `F` copies below build the same pair with every tail on the
right (`mapTB_eq_F` …, by induction, no evaluation); `layerTBT_eq_F` puts them into the template
before the kernel decides `layOkT`. -/

/-- `mapTB` with the tail on the right. -/
def mapTBF {α : Type} (f : α → TB Src) : List α → TB (List Src)
  | [] => fun _ => ([], [])
  | a :: as => fun n =>
    let r := f a n
    let r' := mapTBF f as (n + r.2.length)
    (r.1 :: r'.1, r.2 ++ r'.2)

theorem mapTB_eq_F {α : Type} : @mapTB α = @mapTBF α := by
  funext f l n
  induction l generalizing n with
  | nil => rfl
  | cons a as ih => simp only [mapTB, mapTBF, tb_bind, tb_pure, ih, List.append_nil]

/-- `gPowers` with the tail on the right. -/
def gPowersF (z s : Src) : Src → Nat → TB (List Src)
  | _, 0 => fun _ => ([], [])
  | acc, k + 1 => fun n =>
    let r := gMul acc s z n
    let r' := gPowersF z s r.1 k (n + r.2.length)
    (acc :: r'.1, r.2 ++ r'.2)

theorem gPowers_eq_F (z s : Src) : ∀ (acc : Src) (k : Nat), gPowers z s acc k = gPowersF z s acc k
  | _, 0 => rfl
  | acc, k + 1 => by
    funext n
    simp only [gPowers, gPowersF, tb_bind, tb_pure, gPowers_eq_F z s _ k, List.append_nil]

/-- `gSumMap` through `mapTBF`. -/
def gSumMapF (z : Src) (k : Nat) (f : Nat → TB Src) : TB Src :=
  mapTBF f (List.range k) >>= fun ts => gSum z ts

theorem gSumMap_eq_F : gSumMap = gSumMapF := by
  funext z k f; simp only [gSumMap, gSumMapF, mapTB_eq_F]

/-- `gProj` through `gSumMapF`. -/
def gProjF (z : Src) (masks : List Nat) (mu prod : List Src) : TB Src :=
  gSumMapF z prod.length fun c => gSum z (projSrcs masks mu c) >>= fun P => gMul P (prod.getD c default) z

theorem gProj_eq_F : gProj = gProjF := by
  funext z masks mu prod; simp only [gProj, gProjF, gSumMap_eq_F]

/-- `gInst` through `gPowersF`, `mapTBF`. -/
def gInstF (z one s : Src) (embs : List Nat) : TB (List Src × Src) :=
  gPowersF z s one embedBits >>= fun pw => mapTBF (fun e => gSum z (embSrcs pw e)) embs >>= fun mu =>
    gSum z mu >>= fun kappa => pure (mu, kappa)

theorem gInst_eq_F : gInst = gInstF := by
  funext z one s embs; simp only [gInst, gInstF, gPowers_eq_F, mapTB_eq_F]

/-- `gEqStep` through `mapTBF`. -/
def gEqStepF (z : Src) (tab : List Src) (r : Src) : TB (List Src) :=
  gOne r >>= fun r1 => mapTBF (fun e => gMul e r1 z) tab >>= fun lo =>
    mapTBF (fun e => gMul e r z) tab >>= fun hi => pure (lo ++ hi)

/-- `gEqTab` through `gEqStepF`. -/
def gEqTabF (z : Src) : List Src → List Src → TB (List Src)
  | tab, [] => pure tab
  | tab, r :: rs => gEqStepF z tab r >>= fun t => gEqTabF z t rs

theorem gEqTab_eq_F (z : Src) : ∀ (tab pt : List Src), gEqTab z tab pt = gEqTabF z tab pt
  | _, [] => rfl
  | tab, r :: rs => by
    have e : gEqStep z tab r = gEqStepF z tab r := by simp only [gEqStep, gEqStepF, mapTB_eq_F]
    simp only [gEqTab, gEqTabF, e, gEqTab_eq_F z _ rs]

/-- `gLowTab` through `gSumMapF`. -/
def gLowTabF (z : Src) (ta tb : List Src) (c rl : Nat) : TB Src :=
  gSumMapF z 8 fun zz => if (zz + rl) / 8 = c then gMul (tb.getD zz default) (ta.getD ((zz + rl) % 8) default) z
    else pure z

theorem gLowTab_eq_F : gLowTab = gLowTabF := by
  funext z ta tb c rl; simp only [gLowTab, gLowTabF, gSumMap_eq_F]

/-- `gHighTab` through `gSumMapF`. -/
def gHighTabF (z : Src) (ta tb : List Src) (k : Nat) : TB Src :=
  gSumMapF z 8 fun zz => gMul (tb.getD zz default) (ta.getD ((zz + k) % 8) default) z

theorem gHighTab_eq_F : gHighTab = gHighTabF := by
  funext z ta tb k; simp only [gHighTab, gHighTabF, gSumMap_eq_F]

/-- `gLaneW` through `mapTBF`. -/
def gLaneWF (eL : List Src) (beta : Src) : TB (List Src) :=
  mapTBF (fun l => gMul beta (eL.getD (keccakAlong (64 * l) 3 / 64) default)
    (eL.getD (keccakAlong (64 * l) 4 / 64) default) >>= fun u => gMul beta u (eL.getD l default)) (List.range 25)

theorem gLaneW_eq_F : gLaneW = gLaneWF := by
  funext eL beta; simp only [gLaneW, gLaneWF, mapTB_eq_F]

/-- `layerTBT` through the `F` gadgets. -/
def layerTBF (pr em : List Nat) (c : LCfg) : TB Unit :=
  let str := [c.str]
  let value := c.pv 0
  let mu := (List.range 16).map fun i => c.pv (1 + i)
  let kappa := c.pv 17
  let point := (List.range (c.P + 1)).map fun i => c.pv (18 + i)
  let B := (List.range 25).map fun l => c.pv (19 + c.P + l)
  let a := (List.range 6).map fun i => c.pv (44 + c.P + i)
  let flips := (List.range 7).map fun i => c.pv (50 + c.P + i)
  let q := c.q
  gZero (.ext ⟨.K, q, str⟩) >>= fun z => gOne z >>= fun one =>
  mapTBF (fun k => gLoad (q + 3 * k) str) (List.range productBits) >>= fun prod =>
  gLoad (q + 141) str >>= fun s =>
  gProjF z pr mu prod >>= fun proj =>
  gOne (point.getD c.P default) >>= fun seg0 =>
  gDot z ((List.range 7).map fun i => (c.k i, flips.getD i default)) >>= fun in0 =>
  gDot z ((List.range 7).map fun i => (c.k (7 + i), flips.getD i default)) >>= fun in1 =>
  gDot z [(seg0, in0), (point.getD c.P default, in1)] >>= fun iota =>
  gMul iota kappa proj >>= fun e1 => gAdd e1 value >>= fun e1' => gAssert e1' (c.k 15) >>= fun _ =>
  gInstF z one s em >>= fun mk =>
  gHorner s (prod.getD 46 default) ((List.range 46).reverse.map fun k => prod.getD k default) >>= fun v0 =>
  gPackRounds z str (q + 150) point v0 one >>= fun pk =>
  gLocalRounds str 11 (q + 150 + 15 * (c.P + 1)) pk.1 >>= fun lc =>
  let q3 := q + 348 + 15 * (c.P + 1)
  mapTBF (fun k => gLoad (q3 + 3 * k) str) (List.range 3) >>= fun t =>
  gLoad (q3 + 9) str >>= fun beta =>
  gEqTabF z [one] (lc.2.take 3) >>= fun tbLo => gEqTabF z [one] ((lc.2.drop 3).take 3) >>= fun tbHi =>
  gEqTabF z [one] (a.take 3) >>= fun taLo => gEqTabF z [one] (a.drop 3) >>= fun taHi =>
  gEqTabF z [one] (lc.2.drop 6) >>= fun eL =>
  mapTBF (gLowTabF z taLo tbLo 0) (List.range 8) >>= fun L0 =>
  mapTBF (gLowTabF z taLo tbLo 1) (List.range 8) >>= fun L1 =>
  mapTBF (gHighTabF z taHi tbHi) (List.range 8) >>= fun H =>
  mapTBF (gShift z L0 L1 H) (List.range 64) >>= fun sh =>
  gSumMapF z 25 (fun l => gLaneForm z B (fun r => sh.getD r default) l >>= fun lf =>
    gMul (eL.getD l default) lf z) >>= fun Wk =>
  gSumMapF z 25 (fun l => gMul (eL.getD l default) (B.getD l default) z) >>= fun dfB =>
  gIndex z 0 one (lc.2.take 6) >>= fun idx => gMul dfB idx z >>= fun Wf =>
  gAdd Wf Wk >>= fun d => gMul (c.k 14) d Wk >>= fun W =>
  gMul mk.2 (t.getD 0 default) z >>= fun kt0 => gAdd mk.2 (t.getD 1 default) >>= fun k1 =>
  gMul k1 (t.getD 2 default) kt0 >>= fun m => gMul pk.2.1 W z >>= fun sw => gMul sw m lc.1 >>= fun e2 =>
  gAssert e2 (c.k 15) >>= fun _ =>
  gMul beta (t.getD 2 default) (t.getD 1 default) >>= fun tt => gMul beta tt (t.getD 0 default) >>= fun v' =>
  gLaneWF eL beta >>= fun B' =>
  gEqTabF z [one] (lc.2.take 6) >>= fun A' =>
  mapTBF (gFlip z B' A') (List.range 7) >>= fun fl =>
  mapTBF gCopy ([v'] ++ mk.1 ++ [mk.2] ++ pk.2.2 ++ B' ++ lc.2.take 6 ++ fl) >>= fun _ => pure ()

theorem layerTBT_eq_F : layerTBT = layerTBF := by
  funext pr em c
  simp only [layerTBT, layerTBF, mapTB_eq_F, gProj_eq_F, gInst_eq_F, gEqTab_eq_F, gLowTab_eq_F, gHighTab_eq_F,
    gSumMap_eq_F, gLaneW_eq_F]

/-- `List.length` by the recursor (proof help: the kernel reduces it without the structural-recursion
wrappers). -/
def lenR {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ n => n + 1) l

/-- `List.all` by the recursor. -/
def allR {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec true (fun a _ r => p a && r) l

/-- `List.drop` through the recursor. -/
def dropR {α : Type} : Nat → List α → List α
  | 0, l => l
  | n + 1, l => List.rec [] (fun _ t _ => dropR n t) l

theorem lenR_eq {α : Type} (l : List α) : lenR l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (· + 1) ih

theorem allR_eq {α : Type} (p : α → Bool) (l : List α) : allR p l = l.all p := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (congrArg (p a && ·) ih).trans (List.all_cons).symm

theorem dropR_eq {α : Type} : ∀ (n : Nat) (l : List α), dropR n l = l.drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: t => dropR_eq n t

/-- `cbOfT` through `lenR`. -/
def cbOfTR (T : LCfg → TB Unit) (P : Nat) : Nat := lenR (T ⟨P, 0, 0, 0⟩ 0).2 - (57 + P)

/-- `layOkT` through `lenR`, `allR`, `dropR` (`layOkT_eq_R`), the form the kernel decides. -/
def layOkTR (T : LCfg → TB Unit) (P : Nat) : Bool :=
  lenR (T ⟨P, 0, 0, cbOfTR T P⟩ 0).2 == cbOfTR T P + (57 + P) &&
  allR (fun i => i.op != .assert0 || i.args.getD 1 default == (LCfg.mk P 0 0 (cbOfTR T P)).k 15)
    (T ⟨P, 0, 0, cbOfTR T P⟩ 0).2 &&
  allR (fun i => i.ty == .E && i.op != .assert0) (dropR (cbOfTR T P) (T ⟨P, 0, 0, cbOfTR T P⟩ 0).2)

theorem layOkT_eq_R (T : LCfg → TB Unit) (P : Nat) : layOkT T P = layOkTR T P := by
  simp only [layOkT, layOkTR, layInsT, lay0T, cbOfT, cbOfTR, lenR_eq, allR_eq, dropR_eq]

/-- `KS` at P20 (`ksLog = 15`: `P = 11`). -/
theorem layOk_11 : layOk 11 = true := by rw [layOk_eq_lit, layerTBT_eq_F, layOkT_eq_R]; decide +kernel

/-- `KS` at P8 (`ksLog = 14`: `P = 10`). -/
theorem layOk_10 : layOk 10 = true := by rw [layOk_eq_lit, layerTBT_eq_F, layOkT_eq_R]; decide +kernel

end Lvm.Q1

end ScopeLvmQKeccakGkr

section ScopeLvmQWire
-- New for lvm2 (T-Q): the S2 wiring gadget (BLUEPRINT2 T3–T4, T-W's `wireChProg`). Reuses v1's
-- template gadgets (`gLaneForm`, `gEqTab`, `gDot`, `scGadget`, `ringG`); the closed forms are T-K's
-- circuit twins (`msEvalA`, `thrEvalA`, `LvmWireKernel`).




/-!
# The wiring gadget (`wireGadget`, S2)

`F`'s chain wiring phase (T-W's `wireChProg 20 2 0 s n claim`, FRZ-0's CHwire items in order) on the
tape's input claim (`TapeOut.cv`: `value, μ[16], κ, point[P+1], B[25], a[6], flip[7]`):

1. **`preW`** (straight): the `eq` table of `a`; `ω_j` at the positions the phase reads
   (`wPos`: `0, 1, 6` and `8 … 264` and `1087`) as `laneForm B (eq(a, · + z))`, the weights being
   `Lᵀ(eq(a) ⊗ B)` (`keccakLinearTranspose`); `ι(0) = Π(1 + ρ_k)·μ_0`; `thrEvalA ρ μ bits(m)`;
   `padDot ω s = Σ_{p<256} ω_{8+p}·s_p + c43Dot ω`; the target
   `value + ι(0)·padDot + c43Dot·(thr + ι(0))` (`wireTarget`).
2. **The wiring sumcheck** (`scGadget 5 2`, 20 rounds of 2 scalars).
3. **`postW`**: `g_D` and the gated check `b·(final + msEvalA ρ μ σ bits(m) 1 · g_D) = 0`.
4. **`D`'s slot reduction** (`scGadget 1 2`, 2 rounds) and **`slotW`**: the 64 slices, the slot
   weights `W_z(τ) = Σ_{o<4} eq(τ, o)·ω_{8+64o+z}` and the gated check
   `b·(final' + Σ_z W_z·slice_z) = 0`.
5. **The ring switch** of the slices (`ringG`).

Lanes from the first message lane `qw` (FRZ-0): round `k` at `qw + 15k`, `g_D` at `qw + 300`, the
slot rounds at `qw + 303`, the slices at `qw + 333 + 3z`, the ring challenges at `qw + 525 + 9i`.
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Har Lvm.Loop.QRing

/-! ## The positions of `ω` the phase reads -/

/-- `0, 1, 6` (`0x43`), `8 … 264` (`D`'s 256 bits and the `0x01` at 264), `1087` (`0x80`). -/
def wPos : List Nat := [0, 1, 6] ++ (List.range 257).map (· + 8) ++ [1087]

/-- The index of `ω_{8+p}` in `wPos` (`p ≤ 256`). -/
def wIx (p : Nat) : Nat := 3 + p

/-- `ω_j = laneForm B (s ↦ eq(a, (j mod 64 + s) mod 64)) (j / 64)` (`eZ` the `eq` table of `a`). -/
def gOmega (z : Src) (B eZ : List Src) (j : Nat) : TB Src :=
  gLaneForm z B (fun s => eZ.getD ((j % 64 + s) % 64) default) (j / 64)

/-! ## `thrTailA` and `msTailA` as rows -/

/-- One bit of `thrTailA` (`q₁, q₂` the higher bits', `r` = `ρ_k`, `b` = `t`'s bit):
`q₁ + (1 + b)·r·d`, `q₂ + b·(1 + r)·d` with `d = q₁ + q₂`. -/
def gThrStep (z r b : Src) (q : Src × Src) : TB (Src × Src) :=
  gAdd q.1 q.2 >>= fun d => gMul b r z >>= fun t => gAdd r t >>= fun u => gMul u d q.1 >>= fun n1 =>
  gAdd b t >>= fun w => gMul w d q.2 >>= fun n2 => pure (n1, n2)

/-- `thrTailA ρ tb` from the top bit down (`one` a `1`, `z` a `0`). -/
def gThrTail (z one : Src) : List Src → List Src → TB (Src × Src)
  | r :: ρ, b :: tb => gThrTail z one ρ tb >>= fun q => gThrStep z r b q
  | _, _ => pure (one, z)

/-- `ltE tb4 e` for `e ≤ 16`, all at once: the prefix sums of the `eq` table of `tb4`
(`lt e = Σ_{j<e} eq(tb4, j)`, `lt 0 = 0`). -/
def gLtTab (z one : Src) (tb4 : List Src) : TB (List Src) :=
  gEqTab z [one] tb4 >>= fun e =>
  mapTB (fun k => gSum z (e.take k)) (List.range 17)

/-- **`thrEvalA ρ μ tb`** (`lt` from `gLtTab` on `tb[0..4)`). -/
def gThr (z one : Src) (ρ μ tb lt : List Src) : TB Src :=
  gThrTail z one ρ (tb.drop 4) >>= fun q =>
  gSum z μ >>= fun sm =>
  gDot z ((List.range 16).map fun d => (μ.getD d default, lt.getD d default)) >>= fun L =>
  gAdd q.1 q.2 >>= fun d => gMul sm q.1 z >>= fun x => gMul d L x

/-- The four entries `(c, s) = 00, 01, 10, 11`. -/
abbrev Q4 := Src × Src × Src × Src

/-- `msStep a r t q` for a known bit `t` (`α = (1+a)(1+r)`, `β = a r`, `γ = (1+a) r`, `δ = a(1+r)`). -/
def gMsStep (z : Src) (al be ga de : Src) (t : Bool) (q : Q4) : TB Q4 :=
  let (q00, q01, q10, q11) := q
  if t then
    gDot z [(al, q00), (be, q00)] >>= fun f00 => gDot z [(al, q00), (be, q01)] >>= fun f01 =>
    gDot z [(ga, q00), (de, q10)] >>= fun f10 => gDot z [(ga, q01), (de, q10)] >>= fun f11 =>
    pure (f00, f01, f10, f11)
  else
    gDot z [(al, q00), (be, q01)] >>= fun f00 => gDot z [(al, q01), (be, q01)] >>= fun f01 =>
    gDot z [(ga, q01), (de, q10)] >>= fun f10 => gDot z [(ga, q01), (de, q11)] >>= fun f11 =>
    pure (f00, f01, f10, f11)

/-- `f₀ + b·(f₁ + f₀)`. -/
def gMix (b f1 f0 : Src) : TB Src := gAdd f1 f0 >>= fun d => gMul b d f0

/-- **`msStepA a r b q`**. -/
def gMsStepA (z a r b : Src) (q : Q4) : TB Q4 :=
  gMul a r z >>= fun ar => gAdd a r >>= fun s => gAdd s ar >>= fun al0 => gOne al0 >>= fun al =>
  gAdd r ar >>= fun ga => gAdd a ar >>= fun de =>
  gMsStep z al ar ga de true q >>= fun f1 => gMsStep z al ar ga de false q >>= fun f0 =>
  gMix b f1.1 f0.1 >>= fun n00 => gMix b f1.2.1 f0.2.1 >>= fun n01 =>
  gMix b f1.2.2.1 f0.2.2.1 >>= fun n10 => gMix b f1.2.2.2 f0.2.2.2 >>= fun n11 =>
  pure (n00, n01, n10, n11)

/-- `msTailA σ ρ tb` from the top bit down. -/
def gMsTail (z one : Src) : List Src → List Src → List Src → TB Q4
  | a :: σ, r :: ρ, b :: tb => gMsTail z one σ ρ tb >>= fun q => gMsStepA z a r b q
  | _, _, _ => pure (one, z, z, z)

/-- **`msEvalA ρ μ σ tb 1`** (`|σ| = |tb| = |ρ| + 4`; `lt` from `gLtTab` on `tb[0..4)`). -/
def gMs (z one : Src) (ρ μ σ tb lt : List Src) : TB Src :=
  gMsTail z one (σ.drop 4) (ρ.take (σ.length - 4)) (tb.drop 4) >>= fun q =>
  gEqTab z [one] (σ.take 4) >>= fun e4 =>
  mapTB (fun d => gMul (e4.getD d default) (μ.getD ((d + 1) % 16) default) z) (List.range 16) >>= fun A =>
  gSum z (A.take 15) >>= fun sA =>
  gDot z ((List.range 15).map fun d => (A.getD d default, lt.getD (d + 1) default)) >>= fun L =>
  gMul sA q.1 z >>= fun x1 => gMul (A.getD 15 default) q.2.2.1 x1 >>= fun x2 =>
  gAdd q.2.1 q.1 >>= fun d => gMul d L x2

/-- `eq(ρ, 0) = Π_k (1 + ρ_k)`, from `acc`. -/
def gEq0 (z : Src) : Src → List Src → TB Src
  | acc, [] => pure acc
  | acc, r :: rs => gOne r >>= fun r1 => gMul acc r1 z >>= fun acc' => gEq0 z acc' rs

/-! ## The blocks -/

/-- What `preW` exports. -/
structure PreW where
  /-- Zero and one. -/
  z : Src
  one : Src
  /-- `ω` at `wPos`. -/
  om : List Src
  /-- The `lt` table of `m`'s low four bits. -/
  lt : List Src
  /-- The wiring sumcheck's claim. -/
  target : Src

/-- **The target block** (`cv` the input claim's cells, `mb` `m`'s 20 bits (`E`), `sb` `s`'s 256 bits
(`K`), `P + 1 = |ρ|`). -/
def preW (P : Nat) (cv : Nat → Src) (mb sb : List Src) (b : Src) : TB PreW :=
  let value := cv 0
  let mu := (List.range 16).map fun i => cv (1 + i)
  let rho := (List.range (P + 1)).map fun i => cv (18 + i)
  let B := (List.range 25).map fun l => cv (19 + P + l)
  let a := (List.range 6).map fun i => cv (44 + P + i)
  gZero b >>= fun z => gOne z >>= fun one =>
  gEqTab z [one] a >>= fun eZ =>
  mapTB (gOmega z B eZ) wPos >>= fun om =>
  gEq0 z one rho >>= fun e0 =>
  gMul e0 (mu.getD 0 default) z >>= fun io0 =>
  gLtTab z one (mb.take 4) >>= fun lt =>
  gThr z one rho mu mb lt >>= fun thr =>
  gSum z [om.getD 0 default, om.getD 1 default, om.getD 2 default, om.getD 259 default,
    om.getD 260 default] >>= fun c43 =>
  gDot c43 ((List.range 256).map fun p => (om.getD (wIx p) default, sb.getD p default)) >>= fun pd =>
  gAdd thr io0 >>= fun ti => gMul c43 ti value >>= fun t1 => gMul io0 pd t1 >>= fun tgt =>
  pure ⟨z, one, om, lt, tgt⟩

/-- **The final check** `b·(final + msEvalA ρ μ σ bits(m) 1 · g_D) = 0`, `g_D` at lane `qg`. -/
def postW (P qg : Nat) (cv : Nat → Src) (mb σ lt : List Src) (z one final b : Src) : TB Src :=
  let mu := (List.range 16).map fun i => cv (1 + i)
  let rho := (List.range (P + 1)).map fun i => cv (18 + i)
  gLoad qg [] >>= fun g =>
  gMs z one rho mu σ mb lt >>= fun ms =>
  gMul ms g final >>= fun e => gAssert e b >>= fun _ => pure g

/-- **The slot check** `b·(final' + Σ_z W_z(τ)·slice_z) = 0`, the slices at lanes `qs + 3z`. -/
def slotW (qs : Nat) (om τ : List Src) (z one final b : Src) : TB Unit :=
  mapTB (fun k => gLoad (qs + 3 * k) []) (List.range 64) >>= fun sl =>
  gEqTab z [one] τ >>= fun et =>
  mapTB (fun zz => gDot z ((List.range 4).map fun o => (et.getD o default, om.getD (wIx (64 * o + zz)) default)))
    (List.range 64) >>= fun W =>
  gDot final ((List.range 64).map fun zz => (W.getD zz default, sl.getD zz default)) >>= fun e =>
  gAssert e b

/-- The gadget's outputs. -/
structure WireOut where
  /-- The wiring point `σ` (20 cells). -/
  sigma : List Cell
  /-- `g_D`. -/
  gD : Cell
  /-- The slot point `τ` (2 cells). -/
  tau : List Cell
  /-- The ring switch of `D`'s slices. -/
  ring : RingOut

/-- The wiring phase's lanes (FRZ-0's CHwire). -/
def wireEnd (P qw : Nat) : Nat := qw + 15 * (P + 5) + 225 + 54

/-- **`F`'s `wireChProg 20 2 0 s n claim`** (`w = P + 5` rounds), its first message lane `qw`, the input
claim's cells `cv`, `m`'s bits `mb` (`E`, `P + 5` of them), `s`'s bits `sb` (`K`, 256), the gate `b`,
`zE` an `E` zero cell. -/
def wireGadget (P qw : Nat) (cv : Nat → Cell) (mb sb : List Cell) (b : Cell) (zE : Nat) : BM WireOut :=
  let w := P + 5
  let D := Nat.log2 (2 * w - 1)
  let G := preW P (fun j => gkS (cv j)) (mb.map gkS) (sb.map gkS) (gkS b) 0
  loop [] (tplOf G.2) >>= fun pre =>
  scGadget D 2 qw .plain (G.1.target.gkCell pre) >>= fun sc =>
  let σ := (List.range w).map fun i => sc.cell 2 i
  let H := postW P (qw + 15 * w) (fun j => gkS (cv j)) (mb.map gkS) (σ.map gkS)
    (G.1.lt.map (Src.gkOut pre)) (G.1.z.gkOut pre) (G.1.one.gkOut pre) (gkS (sc.cell 5 (w - 1))) (gkS b) 0
  loop [] (tplOf H.2) >>= fun post =>
  scGadget 1 2 (qw + 15 * w + 3) .plain (H.1.gkCell post) >>= fun sl =>
  let τ := (List.range 2).map fun i => sl.cell 2 i
  loop [] (tplOf (slotW (qw + 15 * w + 33) (G.1.om.map (Src.gkOut pre)) (τ.map gkS) (G.1.z.gkOut pre)
    (G.1.one.gkOut pre) (gkS (sl.cell 5 1)) (gkS b) 0).2) >>= fun _ =>
  ringG (qw + 15 * w + 225) (qw + 15 * w + 33) zE >>= fun rg =>
  pure ⟨σ, H.1.gkCell post, τ, rg⟩

end Lvm.Q1

end ScopeLvmQWire
