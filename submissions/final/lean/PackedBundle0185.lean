import PackedBundle0128Part1
import PackedBundle0181
import PackedBundle0172Part2
import LvmQAsmArith2Tab
import PackedBundle0128
import PackedBundle0129Part1
import PackedBundle0156Part1
import PackedBundle0095
import PackedBundle0113
import PackedBundle0063
import Lvm6KPack
import LvmBusILookup
import PackedBundle0138
import PackedBundle0091
import PackedBundle0121Part1

section ScopeLvmTypedLayQ
-- New for lvm2 (roll 8 = B1, B1-K): the layout specification of the node program (`LSpec`): its input regions
-- (`LvmQAsmLay`), QLT's static `readd` targets (`qltPadded`, B1-P1P2 §1 "Row kinds"), the `BITS` tables
-- (`bspecs`); and the typed layouts `layQ C D`. Adapted from B1-W's `mkWorld` (its probe tool).








-- (GOLF2: 11 declarations that `certified` does not use moved verbatim to `LvmE2QNodeChkGOff`, outside its import closure.)

-- ===== merged from `LvmQTyped` (GOLF module merge: `LvmQTyped.lean` is now a stub importing `LvmTypedLayQ`) =====
section
-- New for lvm2 (roll 8 = B1, B1-Q; B-DES §1.2, §1.4, §1.5): the in-circuit verifier of the typed backend's phases
-- (the child's zerocheck, wiring sumcheck, `S_flat` relayout, A23 at `Φ_Q`, the mini-bus) as one gadget `typedG`,
-- replacing Q_arith's bus, table, `qacc` and table-claim sections. Reuses QA2's round runners (`scRunQ3`,
-- `scRunP3`), HAR-BT's `busG`/`tabG` pattern, AC-Q's `qacc` pieces (`qyown`, `qpub`, `eqDot`, `linePts`).

/-!
# The typed backend's verifier in the circuit (`typedG`)

The child's `V_S` runs `typedProg` (`LvmTypedSpec`: `zeroProg`, `wireProg`, `relayProg`, `accProgQ`,
`miniBusProg`) right after the two cap skips, where the bus phase starts today (`typedPos = busPos`). The circuit
replays it on the child's stream, from position `P` (`pos = ent + msg`; a read takes 24 bytes and its value is at
byte `pos + 40`, a sample 72 bytes with its answer at `pos + 40`):

| phase | transcript | rows (P20) [e] |
|---|---|---|
| zerocheck | `τ` (20 samples); 20 equality-mode rounds of 2 scalars; `a*, b*, c*` | 20 loads + 1 + 7·20 + 2 |
| wiring | `γ`; 21 plain rounds of 2 scalars; `v_A, v_B, v_D, v_W`; the region values `v_C, v_S, v_σ, v_K` | 1 + 2 + 1 + 6·21 + 8 + ≈ 0.7 k (`PUB`, `1`) |
| relayout | 19 plain rounds; `v_R`; the stride-17 kernel (`relayKernG`, B-DES §1.4's carry automaton) | 1 + 6·19 + ≈ 0.8 k |
| A23 at `Φ_Q` | `κ` (2); `h` (44); `t`; the zero scalar | `qaccT`: ≈ 0.4 k |
| mini-bus | today's bus at depth 13 and the table phase on the mini-bus's shapes | `busGD`, `tabG` |

* **Checks** (gated by the node flag `g`): the zerocheck's final claim is `a*·b* + c*` (equality mode: no
  `eq(τ, r_x)` factor); the wiring's final claim is `(v_A + γ v_B + γ² (v_D + v_W))·(Σ rv + virt(r_y))`; the
  relayout's is `kern(r_y, r)·v_R`; A23's three equations (`qaccT`).
* **Not in the circuit**: `Φ_Q` (the accumulator carries it, as A23 carries the tables' fixed columns today).
* **Outputs** (`TypedC`): `r_x`, `r_y`, `abc`, `vs`, `rv`, the relayout point and value, the mini-bus's outputs; the
  claims (`typedClaimsC`): on `C_rec` the relayout's point claim, `σ′`'s region claim and the mini-bus's; on
  `C_main` the committed regions' claim, the `KS` aliases' and the mini-bus's.

**Static inputs** (`TData`, filled by the layout solver at the refreeze, as `QData` today): the word space's regions
(`TReg`: base, log, target word) per source, the `S_flat` and `PUB` bases, the word `1`, the mini-bus's shapes.

**Assumptions on the executable side, to be matched by B1-V/B1-K/INT** (B1-Q's report):
1. the `S_flat` region is `2^19` words at a `2^19`-aligned base and `sflatW (b + p)` is
   `(p mod 17)·2^14 + p div 17` for `p < 17·2^14` and `p` above (a permutation of `C_rec`'s words);
2. a region of `com`, `ks`, `σ′` is aligned (`base` a multiple of `2^log`) and maps to `off + (y − base)`;
3. `PUB`'s region holds the child's header lanes in order (`qpub`'s `pubLane`), `2^10` words;
4. `QLT` is not a virtual region of `z̃` (B-DES §1.3: its cells are constants of `Φ_Q`). With `qltVirt` the circuit
   evaluates it (≈ 57 k `E` rows [e]); that is the fallback, not the plan.
5. `accVars = tVars = 43` (INT's refreeze): `qaccT` reads the child's `acc_in'` at `accLane` and `qpub` covers
   `pubLanes`, both keyed on `accVars`.
6. `TData` is the layout's: every region's `off` is a multiple of `2^log` (`Placement.eqAbove`); one `PUB` region
   (log 10, lanes past `pubLanes` zero), one `1` word, one `S_flat` region, `com`/`ks`/`sig` the layout's regions of
   those sources (disjoint); `mbFix` lists every fixed column of `mbT`.
7. The schedule (B1-V/INT): phases 4–7 (`phases47`, `arithPos`) start at `typedEnd (typedPos p)`; the `sflatW` tail
   above `17·2^14` is the identity, not `0`.
-/

set_option autoImplicit false

namespace Lvm.QTyped

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Har

/-! ## Sizes (B-DES §1.1; `LvmTypedLayout.xVars`, `yVars`, `LvmTypedSpec.relayRounds`, `LvmWiring.phiVars`) -/

/-- The constraint index's variables (`xVars`). -/
abbrev tX : Nat := 20
/-- The word index's variables (`yVars`). -/
abbrev tY : Nat := 21
/-- The relayout's rounds (`relayRounds`: `C_rec`'s variables). -/
abbrev tR : Nat := 19
/-- `Φ_Q`'s variables (`phiVars = 2 + 20 + 21`). -/
abbrev tVars : Nat := 2 + tX + tY
/-- The mini-bus's depth (`miniDepth`; M′ `S2GM`: 12, B1: 13). -/
abbrev tMB : Nat := 12

/-! ## The transcript's positions (bytes, `pos = ent + msg`) from the typed phases' start `P` -/

/-- The zerocheck's rounds. -/
def zRP (P : Nat) : Nat := P + 72 * tX
/-- `a*, b*, c*` (pending). -/
def zAbcP (P : Nat) : Nat := zRP P + 120 * tX
/-- `γ`'s sample. -/
def wGP (P : Nat) : Nat := zAbcP P + 72
/-- The wiring's rounds. -/
def wRP (P : Nat) : Nat := wGP P + 72
/-- `v_o` (4), then the region values (4) (pending). -/
def wVP (P : Nat) : Nat := wRP P + 120 * tY
/-- The relayout's rounds (the 8 values are pending in its first round's entry). -/
def rRP (P : Nat) : Nat := wVP P + 192
/-- `v_R` (pending). -/
def rVP (P : Nat) : Nat := rRP P + 120 * tR
/-- A23's start (`κ`). -/
def aP (P : Nat) : Nat := rVP P + 24
/-- The mini-bus's start: after `κ` (2), `h` (`tVars + 1`), `t`, the zero scalar. -/
def mbP (P : Nat) : Nat := aP P + 144 + 24 * (tVars + 1) + 72 + 24

/-! ## Small gadgets -/

/-- The cell `x + 1` (`1 − x` in characteristic 2). -/
def neg1 (x : Cell) : BM Cell := addK x 1

/-- `eq(r, b) = Π_i (b_i ? r_i : 1 + r_i)` over the cells `r` (first on the lowest bit); `o` for no
coordinate. -/
def eqConstG (z o : Cell) : List Cell → Nat → BM Cell
  | [], _ => pure o
  | r :: rs, b => do
    let t ← eqConstG z o rs (b / 2)
    if b % 2 = 1 then mulAdd .E t r z else do
      let u ← neg1 r
      mulAdd .E t u z

/-- `Σ_k eq(r, k)·c_k` for constants `c_k` (`k < |cs|`, `r` the cells `al i`, `i < n`): an `eq` table (QAcc's
`eqTab`), then one `lin` per constant. -/
def dotConstG (al : Nat → Cell) (z o : Cell) (n : Nat) (cs : List FK) : BM Cell := do
  let eb ← Lvm.Loop.Build.eqTab al z o false n
  let rec go : List (Nat × FK) → Cell → BM Cell
    | [], acc => pure acc
    | (k, c) :: l, acc => do
      let acc' ← if c = 0 then pure acc else lin .E c 0 acc (ec (eb + k))
      go l acc'
  go (cs.zipIdx.map fun x => (x.2, x.1)) z

/-! ## Static inputs -/

/-- A region of the word space: `2^log` words from `base` (aligned), mapped to the commitment's words from `off`. -/
structure TReg where
  base : Nat
  log : Nat
  off : Nat
  deriving Repr, Inhabited, DecidableEq

/-- **The typed phases' static data** (the layout solver's, at the refreeze). -/
structure TData where
  /-- The committed regions (`C_main`). -/
  com : List TReg
  /-- The `KS` aliases (`C_main`'s `KS` block). -/
  ks : List TReg
  /-- `σ′`'s regions (M′: the stream block's column 17, `C_main` words). -/
  sig : List TReg
  /-- `S_flat`'s base (`2^19` words, aligned). -/
  sflat : Nat
  /-- `PUB`'s base (`2^10` words, aligned). -/
  pub : Nat
  /-- The word `1`. -/
  one : Nat
  /-- `QLT`'s base, `log` and values, when it is a virtual region (`qltVirt`; the fallback). -/
  qlt : Option (Nat × Nat × List FK)
  /-- The mini-bus's table shapes. -/
  mbS : List TShape
  /-- The mini-bus's table rounds. -/
  mbR : Nat
  /-- The mini-bus's fixed columns with a power closed form: (table, column, `b`, `s`) for the column
  `x ↦ g^{b + s x}` (`InArr.tab`'s address column). -/
  mbFix : List (Nat × Nat × Nat × Nat)
  /-- The mini-bus's grand-product depth (B1-IX: the record's `busDepth`, `⌈log₂⌉` of the push leaves; `P20`'s 13
  is `tMB`). -/
  mbD : Nat := tMB

instance : Inhabited TData := ⟨⟨[], [], [], 0, 0, 0, none, [], 0, [], tMB⟩⟩

/-! ## The zerocheck -/

/-- **The zerocheck** from `P`: `τ`, 20 equality-mode rounds from `0`, `a*, b*, c*`, the check
`final = a*·b* + c*`. Returns `r_x` and `[a*, b*, c*]`. -/
def zeroG (z g : Cell) (P : Nat) : BM (List Cell × List Cell) := do
  let tb ← ldEsP ((P + 40) / 8) 9 tX
  let q ← getPtr
  let fin ← QB.scRunQ3 (binParts tX) (zRP P / 8) (fun i => tb.1 + i) (fun _ => 1) z
  let abc ← ldEs ((zAbcP P + 40) / 8) 3 3
  let t ← mulAdd .E (abc.getD 0 z) (abc.getD 1 z) (abc.getD 2 z)
  assertEq fin t g
  pure ((List.range tX).map fun i => ec (q.e + 3 + 7 * i), abc)

/-! ## The wiring sumcheck and the virtual regions -/

/-- `eq(r_y^{≥ l}, base >> l)`: a region's selector at `r_y` (its high coordinates). -/
def regSelG (z o : Cell) (ry : List Cell) (R : TReg) : BM Cell := eqConstG z o (ry.drop R.log) (R.base >>> R.log)

/-- **The natively computed part of `z̃(r_y)`** (`virtE`): `PUB` (the child's header lanes, `qpub`), the word `1`,
and with `qltVirt` the `QLT` region. -/
def virtG (z o : Cell) (T : TData) (pb : Nat) (ry : List Cell) : BM Cell := do
  let sP ← regSelG z o ry ⟨T.pub, 10, 0⟩
  let vP ← Lvm.QAcc.qpub (fun i => ry.getD i z) z o 10 11 (pb + 1) pubLanes
  let w ← mulAdd .E sP vP z
  let e1 ← eqConstG z o ry T.one
  let w ← add w e1
  match T.qlt with
  | none => pure w
  | some (b, l, cs) => do
    let sQ ← regSelG z o ry ⟨b, l, 0⟩
    let vQ ← dotConstG (fun i => ry.getD i z) z o l cs
    mulAdd .E sQ vQ w

/-- **The wiring sumcheck** after the zerocheck: `γ`, 21 plain rounds from `a* + γ b* + γ² c*`, `v_o` and the
region values, the check `final = (v_A + γ v_B + γ² (v_D + v_W))·(Σ rv + virt(r_y))`. Returns `r_y`, `v`, `rv`. -/
def wireG (z o g : Cell) (T : TData) (pb P : Nat) (abc : List Cell) :
    BM (List Cell × List Cell × List Cell) := do
  let γ ← Lvm.QAcc.ldE ((wGP P + 40) / 8)
  let u ← mulAdd .E γ (abc.getD 2 z) (abc.getD 1 z)
  let c0 ← mulAdd .E γ u (abc.getD 0 z)
  let q ← getPtr
  let fin ← QB.scRunP3 (binParts tY) (wRP P / 8) c0
  let ry := (List.range tY).map fun i => ec (q.e + 3 + 6 * i)
  let vs ← ldEs ((wVP P + 40) / 8) 3 4
  let rv ← ldEs ((wVP P + 40) / 8 + 12) 3 4
  let dw ← add (vs.getD 2 z) (vs.getD 3 z)
  let m1 ← mulAdd .E γ dw (vs.getD 1 z)
  let m2 ← mulAdd .E γ m1 (vs.getD 0 z)
  let ve ← virtG z o T pb ry
  let s ← sumG z (rv ++ [ve])
  let pr ← mulAdd .E m2 s z
  assertEq fin pr g
  pure (ry, vs, rv)

/-! ## The relayout and its kernel (B-DES §1.4: the stride-17 map as a carry automaton) -/

/-- One step of the division by 17 at `p`-bit `i` (most significant first): from the remainders' weights `W`
(`none`: statically zero), for each `(rem, b)` the quotient bit `qb = [2 rem + b ≥ 17]`, the new remainder
`2 rem + b − 17 qb`, weight `W[rem]·eq(ρ_i, b)·eq(r_i, qb)`; at `i ≥ 14` (no quotient coordinate) only `qb = 0`
(the indicator of `p < 17·2^14`). -/
def divStep (z : Cell) (ρi : Cell) (ri : Option Cell) (W : List (Option Cell)) : BM (List (Option Cell)) := do
  let nρ ← neg1 ρi
  let c ← match ri with
    | none => pure [(0, 0, nρ), (1, 0, ρi)]
    | some r => do
      let nr ← neg1 r
      let c00 ← mulAdd .E nρ nr z
      let c10 ← mulAdd .E ρi nr z
      let c01 ← mulAdd .E nρ r z
      let c11 ← mulAdd .E ρi r z
      pure [(0, 0, c00), (1, 0, c10), (0, 1, c01), (1, 1, c11)]
  -- the incoming transitions of each new remainder
  let ins (r' : Nat) : List (Cell × Cell) :=
    (List.range 17).flatMap fun rem => match W.getD rem none with
      | none => []
      | some w => c.filterMap fun x =>
        let v := 2 * rem + x.1
        let qb := if 17 ≤ v then 1 else 0
        if qb = x.2.1 ∧ v - 17 * qb = r' then some (w, x.2.2) else none
  seqAll ((List.range 17).map fun r' => match ins r' with
    | [] => pure none
    | l => do
      let s ← Lvm.QAcc.macChain l z
      pure (some s))

/-- The automaton's run over `p`-bits `18 … 0`, from `W[0] = 1`. -/
def divRun (z o : Cell) (ρ r : List Cell) : Nat → List (Option Cell) → BM (List (Option Cell))
  | 0, W => pure W
  | n + 1, W => do
    let W' ← divStep z (ρ.getD n z) (if n < 14 then some (r.getD n z) else none) W
    divRun z o ρ r n W'

/-- `Σ_{p ≥ 17·2^14} eq(ρ, p)·eq(r, p)` (the identity part of the map): `Π_{i<14} t_i · ρ₁₈ r₁₈ ·
(Π_{14≤i<18} t_i − Π_{14≤i<18} (1+ρ_i)(1+r_i))`, `t_i = ρ_i r_i + (1+ρ_i)(1+r_i)`. -/
def tailG (z o : Cell) (ρ r : List Cell) : BM Cell := do
  let ts ← forN 19 fun i => do
    let a := ρ.getD i z
    let b := r.getD i z
    let na ← neg1 a
    let nb ← neg1 b
    let d0 ← mulAdd .E na nb z
    let d1 ← mulAdd .E a b z
    let t ← add d0 d1
    pure (d0, d1, t)
  let lo ← Lvm.QAcc.macChain [] o
  let prodG (l : List Cell) : BM Cell := l.foldlM (fun acc x => mulAdd .E acc x z) lo
  let pT ← prodG ((ts.take 14).map (·.2.2))
  let pM ← prodG (((ts.drop 14).take 4).map (·.2.2))
  let pZ ← prodG (((ts.drop 14).take 4).map (·.1))
  let df ← add pM pZ
  let h ← mulAdd .E pT (ts.getD 18 (z, z, z)).2.1 z
  mulAdd .E h df z

/-- **The relayout's kernel** `Σ_{y ∈ S_flat} eq(r_y, y)·eq(r, sflatW y)`: the region's selector (`r_y`'s two high
coordinates), times the division automaton's sum over `p < 17·2^14` with the lane coordinates `r_{14..18}` against
the remainder, plus the identity part above. -/
def relayKernG (z o : Cell) (T : TData) (ry r : List Cell) : BM Cell := do
  let sel ← regSelG z o ry ⟨T.sflat, 19, 0⟩
  let ρ := ry.take 19
  let W ← divRun z o ρ r 19 ((List.range 17).map fun i => if i = 0 then some o else none)
  let a ← Lvm.QAcc.eqDot (fun i => r.getD (14 + i) z) 2 5 z o (W.map fun w => w.getD z)
  let b ← tailG z o ρ r
  let s ← add a b
  mulAdd .E sel s z

/-- **The relayout** after the wiring: 19 plain rounds from `v_S`, `v_R`, the check `final = kern(r_y, r)·v_R`.
Returns `r` and `v_R`. -/
def relayG (z o g : Cell) (T : TData) (P : Nat) (ry : List Cell) (vS : Cell) : BM (List Cell × Cell) := do
  let q ← getPtr
  let fin ← QB.scRunP3 (binParts tR) (rRP P / 8) vS
  let rr := (List.range tR).map fun i => ec (q.e + 3 + 6 * i)
  let vR ← Lvm.QAcc.ldE ((rVP P + 40) / 8)
  let k ← relayKernG z o T ry rr
  let pr ← mulAdd .E k vR z
  assertEq fin pr g
  pure (rr, vR)

/-! ## A23 at `Φ_Q` (AC-Q's `qacc` with the typed instance: `dk = 2`, `D = 43`, no `PUB` table) -/

/-- **Q_acc, typed** from lane `L` (`8 L = aP P`): `κ'` (2 samples), `h'` (`tVars + 1`), `t'`, the zero scalar;
`y' = Σ_{o<4} eq(κ', o)·v_o`; `h'₀ = acc_in'.y`, `Σ h' = y'`; the line from `acc_in'.pt` to
`b = κ' ++ r_x ++ r_y` at `t'` and `h'(t')` equal to the current proof's `acc_in` (`PUB` lanes `615 + 3j`). -/
def qaccT (L pb : Nat) (rx ry vs : List Cell) : BM Unit := do
  let g := kc pb
  let zo ← Lvm.QAcc.consts pb
  let kb ← Lvm.QAcc.ldEsB ((List.range 2).map fun i => L + 5 + 9 * i)
  let y ← Lvm.QAcc.qyown kb 1 2 zo.1 zo.2 vs
  let h0 := L + 18
  let hb ← Lvm.QAcc.ldEsB ((List.range (tVars + 1)).map fun j => h0 + 5 + 3 * j)
  let ab ← Lvm.QAcc.ldEsB ((List.range (tVars + 1)).map Lvm.QAcc.accLane)
  Lvm.QAcc.assertEqE (ec hb) (ec (ab + tVars)) g
  let sh ← Lvm.QAcc.macChain ((List.range (tVars + 1)).map fun j => (zo.2, ec (hb + j))) zo.1
  Lvm.QAcc.assertEqE sh y g
  let t ← Lvm.QAcc.ldE (h0 + 3 * (tVars + 1) + 5)
  let hv ← Lvm.QAcc.horner ((List.range (tVars + 1)).map fun j => ec (hb + j)) t zo.1
  let bc := (List.range 2).map (fun j => ec (kb + j)) ++ rx ++ ry
  let pts ← Lvm.QAcc.linePts ((List.range tVars).map fun i => (ec (ab + i), bc.getD i (ec 0))) t
  let pc ← Lvm.QAcc.ldEsB ((List.range (tVars + 1)).map fun j => pb + 615 + 3 * j)
  let _ ← Lvm.QAcc.assertEqs ((List.range tVars).map fun i => (pts.getD i default, ec (pc + i))) g
  Lvm.QAcc.assertEqE hv (ec (pc + tVars)) g
  let zz ← Lvm.QAcc.ldE (h0 + 3 * (tVars + 1) + 9 + 5)
  assert0 zz g

/-! ## The mini-bus (B-DES §1.5: today's bus with one table, `2^13` leaves) -/

/-- `g^b·Π_i (1 + r_i + r_i·g^{s·2^i})`: the extension of the column `x ↦ g^{b + s x}` at `r` (`InArr.tab`'s
closed form `g^b·powEval r (g^s)`). The mini-bus's fixed columns are checked in the circuit, as `V_S` checks them
natively (`lbusTableCheckProg`): they are not in `Φ_Q`. -/
def powColGo (z : Cell) : List Cell → FK → Cell → BM Cell
  | [], _, acc => pure acc
  | x :: xs, c, acc => do
    let u ← lin .E (c + 1) 1 z x
    let acc' ← mulAdd .E acc u z
    powColGo z xs (c * c) acc'

/-- `g^b·powEval r (g^s)` in the circuit. -/
def powColG (z : Cell) (b s : Nat) (r : List Cell) : BM Cell := do
  let c ← const .E (Lvm.Loop.Build.gpow b) z
  powColGo z r (Lvm.Loop.Build.gpow s) c

section
variable {c : Ctx} {M : Mem}

/-- **`powColGo`'s value**: `acc · powEval r c` (one factor `1 + r_i (c^{2^i} + 1) = 1 − r_i + r_i c^{2^i}` per
coordinate, characteristic 2). -/
theorem powColGo_spec {z : Cell} (hz : z.val M = 0) : ∀ (xs : List Cell) (k : FK) (acc : Cell) (p : Ptr),
    SegsHold c M p (powColGo z xs k acc p).2 →
      (powColGo z xs k acc p).1.val M = acc.val M * powEval (xs.map (Cell.val M)) k
  | [], _, _, _, _ => by simp [powColGo, pure, powEval]
  | x :: xs, k, acc, p, h => by
    simp only [powColGo, bind_apply] at h ⊢
    rw [segsHold_append, segsHold_append] at h
    rw [powColGo_spec hz xs _ _ _ h.2.2, mulAdd_spec h.2.1, lin_spec h.1, hz, List.map_cons, powEval,
      Lvm.Loop.Build.ofK_add, Lvm.Loop.Build.ofK_one]
    rw [CharTwo.sub_eq_add]
    ring

/-- **`powColG`'s value** is `InArr.tab`'s address column's closed form `g^b·powEval r (g^s)`. -/
theorem powColG_spec {z : Cell} (hz : z.val M = 0) (b s : Nat) (r : List Cell) (p : Ptr)
    (h : SegsHold c M p (powColG z b s r p).2) :
    (powColG z b s r p).1.val M = FE.ofK (FK.x ^ b) * powEval (r.map (Cell.val M)) (FK.x ^ s) := by
  simp only [powColG, bind_apply] at h ⊢
  rw [segsHold_append] at h
  rw [powColGo_spec hz _ _ _ _ h.2, const, lin_spec h.1, hz, ofK_one]
  simp [Lvm.Loop.Build.gpow]

end

/-- The position after a bus phase of depth `d` from `P` (`busEnd` at depth `d`). -/
def busEndD (d P : Nat) : Nat := layersEnd (gkrSteps d) 0 (busP1 P + 48) + 24

/-- **The bus phase at depth `d`** (`busG` with the depth a parameter). -/
def busGD (d : Nat) (z o g : Cell) (P : Nat) : BM BusC := do
  let al ← ldEs ((P + 40) / 8) 9 busBits
  let be ← Lvm.Har.ldE ((P + 40) / 8 + 9 * busBits)
  let sh ← Lvm.Har.ldE ((busP1 P + 40) / 8)
  let cnt ← Lvm.Har.ldE ((busP1 P + 40) / 8 + 3)
  QB.countNZ z o g cnt
  let r ← layersG z o g (gkrSteps d) (busP1 P + 48) [sh, sh, cnt] ⟨0, 0, 0, 0, 0⟩
  let ld ← Lvm.Har.ldE ((busEndD d P + 16) / 8)
  assert0 ld g
  pure ⟨al, be, cnt, r.2.cells, r.1⟩

/-- **The mini-bus**: the bus at depth `T.mbD` (`tMB` at `P20`) from `P`, then the table phase on the mini-bus's
shapes. -/
def miniG (z o g : Cell) (T : TData) (P : Nat) : BM (BusC × List (List Cell × List Cell)) := do
  let bus ← busGD T.mbD z o g P
  let tab ← tabG T.mbS T.mbR (busEndD T.mbD P) z o g bus
  let _ ← seqAll (T.mbFix.map fun f => do
    let e := tab.getD f.1 default
    let v ← powColG z f.2.2.1 f.2.2.2 e.1
    assertEq (e.2.getD f.2.1 z) v g)
  pure (bus, tab)

/-! ## The whole gadget and its claims -/

/-- What the typed phases hand on. -/
structure TypedC where
  rx : List Cell
  ry : List Cell
  abc : List Cell
  vs : List Cell
  rv : List Cell
  rr : List Cell
  vR : Cell
  bus : BusC
  tab : List (List Cell × List Cell)

/-- A region family's claim: `Σ_reg eq(r_y^{≥ log}, base >> log)·blk_reg~(r_y^{< log}) = v` (`sumClaim`). -/
def regClaimG (z o : Cell) (com : Com) (nu : Nat) (rs : List TReg) (ry : List Cell) (v : Cell) : BM CClaim := do
  let parts ← seqAll (rs.map fun R => do
    let s ← regSelG z o ry R
    pure (s, (⟨R.log, R.off⟩ : Placement), ry.take R.log))
  pure ⟨com, .sum nu parts, v⟩

/-- **The typed phases' claims** (`typedClaims`; M′, lvm2 roll 11 `S2GM`: all on `C_main`, `TypedV.typedClaimsN`'s
order): the relayout's point claim on the stream block (`⟨19, sOff⟩`), `σ′`'s regions and the mini-bus's `C_rec`
claims (none: its seed columns are `C_main` words) first, then the committed regions, the `KS` aliases and the
mini-bus's `C_main` claims. -/
def typedClaimsC (z o : Cell) (T : TData) (nuMain sOff : Nat) (t : TypedC) : BM (List CClaim × List CClaim) := do
  let cS ← regClaimG z o .main nuMain T.sig t.ry (t.rv.getD 2 z)
  let cC ← regClaimG z o .main nuMain T.com t.ry (t.rv.getD 0 z)
  let cK ← regClaimG z o .main nuMain T.ks t.ry (t.rv.getD 3 z)
  let mb := tabClaims T.mbS t.tab z
  pure (⟨.main, .point ⟨tR, sOff⟩ t.rr, t.vR⟩ :: cS :: mb.filter (·.com == .crec),
    cC :: cK :: mb.filter (·.com == .main))

/-- **The typed backend's verifier** from position `P` (`typedPos`), the current proof's `PUB` at cell `pb` (its
lane 0 the node flag `g`), `z`/`o` the `E` constants. -/
def typedG (T : TData) (pb P : Nat) (z o : Cell) : BM TypedC := do
  let g := kc pb
  let zr ← zeroG z g P
  let w ← wireG z o g T pb P zr.2
  let r ← relayG z o g T P w.1 (w.2.2.getD 1 z)
  qaccT (aP P / 8) pb zr.1 w.1 w.2.1
  let mb ← miniG z o g T (mbP P)
  pure ⟨zr.1, w.1, zr.2, w.2.1, w.2.2, r.1, r.2, mb.1, mb.2⟩

/-- The typed phases' start: where the bus phase starts today (after `q₀`, the seed and the two cap skips). -/
def typedPos (p : Params) : Nat := busPos p

end Lvm.QTyped
end
-- ===== end of `LvmQTyped` =====

-- ===== merged from `LvmQTypedMB` (GOLF module merge: `LvmQTypedMB.lean` is now a stub importing `LvmTypedLayQ`) =====
section
-- New for lvm2 (roll 8 = B1, B1-Q; B-DES §1.5): the mini-bus `mbT`. `capTpl`'s `readd`s (the only reads left on a
-- bus) against seeds of the cap regions only, `2^13` leaves. Reuses `InArr.tab` (the seed side, `LvmM3LoopTab`),
-- the `Tab`/`Key` data of `LvmM3Tab`, `openLoops`' cap parameters (`LvmQLink`, untouched).

/-!
# The mini-bus's tables

Memory checking as WP-9's (`LvmM3Inst`): a read with count column `c` pulls `⟨k, c⟩` and pushes `⟨k, g·c⟩`; a seed
with finalize column `f` pushes `⟨k, 1⟩` and pulls `⟨k, f⟩`. Only `capTpl`'s reads are on this bus.

* **Seeds** (`mbArrs`): per lane class `l < 17` and aligned block of `2^4` rows meeting some cap region
  (`capRegions`: `capTpl`'s `[capL, capL + 4·2^c)`, `c = height − path`), once (`eraseDups`), an `InArr` over the
  stream cells `sb + 17 q + l` whose value column is the stream block's lane `l` there (M′: a `C_main` word,
  `sCol p l + q`; B1: `C_rec`'s; `S_flat`'s words, as today's lane arrays). Every cap cell is seeded (**`mbSeed_cover`**) and no cell twice (blocks are distinct and aligned).
* **Reads** (`capReads`): per loop block of the program with four `readd` rows (`capTpl`'s; QLT's loop has nine)
  and each of them, a table of `2^ℓ` rows: the address column (the words of the `readd`'s address cells), the value
  column (the words of its result cells), the read count; one read `⟨g^3, addr, [val]⟩`. Every iteration is a real
  read (the padded positions read cap cell `0`), so no padding row. The placements are the layout's (`wordK`, the
  word of a `K` cell; `MbFit`: the address and result cells of a block's row are consecutive words).
* **Targets**: a cap read's address is `g^{lo + 4·idx + r}` with `idx < 2^c`, `r < 4` (`capTpl`), inside the region
  (**`capTarget_mem`**), hence seeded (**`capRead_seeded`**). With honest counts (`g^0, g^1, …` per cell in read
  order, finalize `g^{reads}`) the bus balances.
-/

set_option autoImplicit false

namespace Lvm.QTyped

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm Lvm.Har Lvm.M3 Lvm.QLink

/-! ## The seed side -/

/-- The cap regions `(first stream lane, cap bits)` of the openings (`openLoops`' `capL`, `height − path`). -/
def capRegions (p : Params) : List (Nat × Nat) :=
  ((opens p).map fun o => (eLane p o.ce + 1 + o.co / 8, o.L.height - o.L.path)).eraseDups

/-- The rows `[q0, q1)` of lane class `l < 17` whose lanes `17 q + l` lie in `[a, a + n)`. -/
def laneRows (a n l : Nat) : Nat × Nat := ((a + 16 - l) / 17, (a + n + 16 - l) / 17)

/-- The aligned blocks of `2^t` rows covering `[q0, q1)` (their first rows): from `q0`'s block, as many as cover
`⌈n/17⌉` rows at the worst alignment (B1-IX: a fixed count, so that the mini-bus's record does not depend on where
the caps fall in the stream, and the refreeze reaches a fixpoint). -/
def laneBlocks (a n l t : Nat) : List Nat :=
  let b0 := (laneRows a n l).1 / 2 ^ t
  (List.range (((n + 16) / 17 + 2 ^ t - 2) / 2 ^ t + 1)).map fun i => (b0 + i) * 2 ^ t

/-- The mini-bus's seed block: `2^4` rows. -/
abbrev mbBlk : Nat := 4

/-- The seeded `(lane class, first row)` blocks, each once. -/
def mbBlocks (p : Params) : List (Nat × Nat) :=
  ((capRegions p).flatMap fun c => (List.range 17).flatMap fun l =>
    (laneBlocks c.1 (4 * 2 ^ c.2) l mbBlk).map fun q => (l, q)).eraseDups

/-- **The mini-bus's seed arrays** (finalize count of array `k` at `fin k`; M′: value columns on `C_main`). -/
def mbArrs (C : QCfg) (fin : Nat → Bool × Nat) : List InArr :=
  (mbBlocks C.p).zipIdx.map fun x =>
    ⟨.K, mbBlk, (lay C).sb + 17 * x.1.2 + x.1.1, 17, [(false, Lvm.sCol C.p x.1.1 + x.1.2)], fin x.2, none⟩

/-- The seed arrays' fixed address columns, for the circuit's check (`TData.mbFix`): table `k`, column `2`. -/
def mbFixOf (C : QCfg) : List (Nat × Nat × Nat × Nat) :=
  (mbArrs C fun _ => (false, 0)).zipIdx.map fun a => (a.2, a.1.val.length + 1, a.1.base, a.1.stride)

/-! ## The read side -/

/-- Q_link alone (its cells are the B program's first cells: Q_link runs first). -/
def qlinkProg (C : QCfg) : Program := toProgram (nK C) 0 (qlink C.p (lay C))

/-- The `readd` rows of a block's template. -/
def readdRows (B : Block) : List Nat :=
  (List.range B.tpl.length).filter fun t => match (B.tpl.getD t default).op with
    | .readd _ _ => true
    | _ => false

/-- **`capTpl`'s reads**: `(block, template row)` of every `readd` row of a block with four (`capTpl`'s; QLT's
loop has nine). -/
def capReadRows (Q : Program) : List (Nat × Nat) :=
  (List.range Q.blocks.length).flatMap fun b =>
    if (readdRows (Q.blk b)).length = 4 then (readdRows (Q.blk b)).map (b, ·) else []

/-- Row `t`'s result cell at iteration `jf` (`K`). -/
def resCell (Q : Program) (b t jf : Nat) : Nat :=
  Q.start .K b + (Q.blk b).tw .K * jf + (Q.blk b).rank .K t

/-- The address cell of `readd` row `t` at iteration `jf`. -/
def adrCell (Q : Program) (b t jf : Nat) : Nat :=
  (((Q.blk b).tpl.getD t default).args.getD 0 default).at (unflat (Q.blk b).dims jf)

/-- The read key: `⟨g^3, column 0, [column 1]⟩`. -/
def readKey : Key := ⟨sep .K, CPoly.var 0, [CPoly.var 1]⟩

/-- **A read table**: `2^ℓ` reads of block `b`'s row `t`, address column at word `wa`, value column at `wv`, count
column at `wc` (all `C_main`). -/
def readTab (τ wa wv wc : Nat) : Tab where
  τ := τ
  cols := [.com false wa, .com false wv, .com false wc]
  cons := []
  reads := [(readKey, 2)]
  seeds := []
  deg := by
    refine ⟨fun C hC ↦ by simp at hC, fun r hr ↦ ?_, fun s hs ↦ by simp at hs⟩
    simp only [List.mem_singleton] at hr; subst hr
    have hv : ∀ i, CPoly.Deg2 (CPoly.var i) := fun i m hm ↦ by
      simp [CPoly.var] at hm; subst hm; simp
    exact ⟨hv _, fun P hP ↦ by simp [readKey] at hP; subst hP; exact hv _⟩

/-- **The read tables** of `capTpl`'s reads; `wordK` the layout's word of a `K` cell, `cnt k` table `k`'s count
column. -/
def capReads (C : QCfg) (wordK : Nat → Nat) (cnt : Nat → Nat) : List Tab :=
  let Q := qlinkProg C
  (capReadRows Q).zipIdx.map fun x =>
    readTab (Q.blk x.1.1).lsize (wordK (adrCell Q x.1.1 x.1.2 0)) (wordK (resCell Q x.1.1 x.1.2 0)) (cnt x.2)

/-- **The layout fits the read tables**: a read table's address and result cells are consecutive words. -/
def MbFit (C : QCfg) (wordK : Nat → Nat) : Prop :=
  ∀ x ∈ capReadRows (qlinkProg C), ∀ jf < 2 ^ ((qlinkProg C).blk x.1).lsize,
    wordK (adrCell (qlinkProg C) x.1 x.2 jf) = wordK (adrCell (qlinkProg C) x.1 x.2 0) + jf ∧
    wordK (resCell (qlinkProg C) x.1 x.2 jf) = wordK (resCell (qlinkProg C) x.1 x.2 0) + jf

/-- **The mini-bus's tables**: the seed arrays, then the read tables. -/
def mbT (C : QCfg) (wordK : Nat → Nat) (fin : Nat → Bool × Nat) (cnt : Nat → Nat) : List Tab :=
  (mbArrs C fin).map InArr.tab ++ capReads C wordK cnt

/-- **Each read block is a cap region's** (a executable check, `true` at `P20` and `P8` [B1-Q]): a block with four
`readd` rows has `capTpl`'s length `2c + 16` and its address row's constant `g^{sb + a}` for a region `(a, c)` of
`capRegions`, and its reads search the stream. Then its targets are that region's (`capTpl`: `g^{lo + 4 idx + r}`,
`idx < 2^c`), so seeded (`capRead_seeded`), each once (`mbBlocks_disjoint`): with honest counts (`g^0 … g^{m−1}` on
a cell's `m` reads in order, finalize `g^m`) every cell's pushes `1, g, …, g^m` are its pulls, and the bus
balances. -/
def capBlocksOk (C : QCfg) : Bool :=
  let Q := qlinkProg C
  (capReadRows Q).all fun x =>
    let B := Q.blk x.1
    (capRegions C.p).any fun r =>
      B.tpl.length == 2 * r.2 + 16 &&
      (match (B.tpl.getD 2 default).op with
        | .lin _ k' => k' == Lvm.Loop.Build.gpow ((lay C).sb + r.1)
        | _ => false) &&
      (match (B.tpl.getD x.2 default).op with
        | .readd lo m => lo == (lay C).sb && m == (lay C).m
        | _ => false)

/-! ## Value lemmas -/

end Lvm.QTyped
end
-- ===== end of `LvmQTypedMB` =====

-- ===== merged from `LvmQTypedProg` (GOLF module merge: `LvmQTypedProg.lean` is now a stub importing `LvmTypedLayQ`) =====
section
-- New for lvm2 (roll 8 = B1, B1-Q): the B program. Q_arith without the bus, the table sumcheck, `qacc` and the
-- table claims (and without `withPad`: no record-dependent table groups remain), calling the typed verifier
-- `typedG`. The shipped bus program `QT` (`LvmQAsmProg`) is unchanged and stays the oracle until INT switches.

/-!
# The B program (`QB`)

* **`qarithB C T o`**: after phases 4–7 (`phases47`, unchanged), the typed phases' verifier (`typedG` at
  `typedPos`), the `KS` ring switch and link (unchanged), the claims in `assembleT₂`'s order (the typed phases'
  first, then the tape's, `KS`'s, `KS`'s outputs, the `KS` link's), the opening (`openG`: M′, `C_main`'s alone).
* **`QB C T = toProgram (nK C) 0 (qlink; qsig; phases47 >>= qarithB)`**: `Q_link`, `Q_sig` as today.
* **`tdataP C`**: a placeholder record of the typed phases' static data (the region list's shape the layout
  solver will fill: one committed region, one `KS` alias region, `σ′`, `S_flat`, `PUB`, the word `1`; the
  mini-bus's arrays `mbArrs`). INT's refreeze replaces it by the solver's record (the same fixed-point pattern as
  `QData`).
-/

set_option autoImplicit false

namespace Lvm.QTyped

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm Lvm.Har Lvm.M3 Lvm.QLink Lvm.QSig

/-- **Q_arith of the B program** on the static data `T`. -/
def qarithB (C : QCfg) (T : TData) (o : P47Out) : BM Unit := do
  let g := kc (pbB C)
  let p := C.p
  let z ← const .E 0 (kc 0)
  let one ← const .E 1 (kc 0)
  let ksB : Placement := ⟨p.ksLog + slotLog, (layout0 p).ks⟩
  let t ← typedG T (pbB C) (typedPos p) z one
  let tc ← typedClaimsC z one T p.nuMain (layout0 p).s t
  let rgK ← ringGkr (p.ksLog - 4) (Lvm.Har.aLane p 6) z.n
  let clK ← ksLinkG p (Lvm.Har.aLane p 7) z.n one.n
  let cs := tc.1 ++ tc.2 ++ (tapeClaimsC p z.n one.n o ++ kClaimsC ksB o.kko rgK) ++
    ksOutC p o.rk o.vk z.n one.n ++ clK
  openG (cfgMain p (posBase C) (pwBase C))
    (p.logN == 20 && p.nuMain == CMain.nu20) cs o.mb z one g

/-- The B program's segments. -/
def qprogB (C : QCfg) (T : TData) : BM Unit := do
  qlink C.p (lay C)
  let _ ← qsig (sigIn C)
  phases47 C >>= qarithB C T

/-- **The B program** on the static data `T`. -/
def QB (C : QCfg) (T : TData) : Program := toProgram (nK C) 0 (qprogB C T)

/-- **A placeholder of the typed phases' static data** (shape only; INT's refreeze gives the solver's). -/
def tdataP (C : QCfg) : TData where
  com := [⟨0, 20, 0⟩]
  ks := [⟨3 * 2 ^ 19 + 2 ^ 14, 14, 0⟩]
  sig := [⟨3 * 2 ^ 19, 10, 17 * 2 ^ 14⟩]
  sflat := 2 ^ 20
  pub := 3 * 2 ^ 19 + 2 ^ 10
  one := 3 * 2 ^ 19 + 2 ^ 11
  qlt := none
  mbS := (mbT C (fun _ => 0) (fun _ => (false, 0)) (fun _ => 0)).map Tab.shape
  mbR := ((mbT C (fun _ => 0) (fun _ => (false, 0)) (fun _ => 0)).map (·.τ)).foldl max 0
  mbFix := mbFixOf C

end Lvm.QTyped
end
-- ===== end of `LvmQTypedProg` =====

-- ===== merged from `LvmQTypedSBits` (GOLF module merge: `LvmQTypedSBits.lean` is now a stub importing `LvmTypedLayQ`) =====
section
-- New for lvm2 (roll 8 = B1, B1-IX-S): the typed V_S's start-up. The `BITS` classes (`bspecs`) and QLT's data
-- with their parameters computed once: `bspecsF = bspecs`, `qltPaddedF = qltPadded`, `qltCstF = qltCst`.
-- Adapts V-PERF's `posCellF`/`posOcF` (`LvmVFast`, not imported: it imports a submission) and `qltEntriesF`.

/-!
# The `BITS` classes and QLT's data, fast

`opens p`, `plan p`, `spB C`, `bsB C`, `pwB C`, `ansLane p i`, `bitBase p lay k` each cost about a millisecond
[measured, P20], and the lane classes' cell functions (`posSpec`'s `wc`, `oc`), the `s'` class's and the PoW
class's call them at every row: B1-Q's chunking (`BSpec.ablks`) took 36–65 s at P20. Here the same classes with
those values computed once per class:

* **`bspecsF C D = bspecs C D`** (`bspecsF_eq`): `posSpecF` (lane classes; the openings' bases tabulated, the
  rows as an array with their `laneOuts`, `ansLaneF`), `sSpecF`, `powSpecF`;
* **`qltPaddedF = qltPadded`**, **`qltCstF = qltCst`** (V-PERF's `qltEntriesF`, `qltDataF`).
-/

set_option autoImplicit false

namespace Lvm.QTyped

open Lvm Lvm.Loop Lvm.QAsm Lvm.QLink Lvm.BitsTab Lvm.Bits Lvm.VF Lvm.Replay Lvm.SigBits

/-! ## `posCell`, `posOc` with their bases passed in (V-PERF's `posCellF`, `posOcF`) -/

/-- `posCell C k o x` with `bb = bitBase`, `sb = spB C + spBefore`, `fl = flB C`, `pa2 = 2^pa`,
`px = posIdx … k 0` (`H`, `t`, `pT`, `nR` the opening's height, `t`, `padT t`, `nRows`). -/
def posCellS (H t pT nR bb sb fl pa2 px x : Nat) : BOut × Nat × Nat → Nat
  | (_, 0, n) =>
    let j := 8 * x + n / H
    if j < pT then bb + H * j + n % H else sb + 2 * (8 * nR - t) + H * (j - pT) + n % H
  | (_, kind, i) =>
    let j := 8 * x + i
    if j < t then fl + (if kind = 1 then 0 else pa2) + (px + j) else sb + 2 * (j - t) + (kind - 1)

theorem posCellS_eq (C : QCfg) (k : Nat) (o : OpenInfo) (x : Nat) (u : BOut × Nat × Nat) :
    posCellS o.L.height o.L.t (padT o.L.t) (nRows o) (bitBase C.p (lay C) k)
      (spB C + spBefore C.p k) (flB C) (2 ^ C.pa) (posIdx C.p k 0) x u = posCell C k o x u := by
  obtain ⟨b, kind, n⟩ := u
  cases kind with
  | zero => rfl
  | succ kind =>
    have hp : posIdx C.p k (8 * x + n) = posIdx C.p k 0 + (8 * x + n) := by unfold posIdx; omega
    simp only [posCellS, posCell]
    rw [hp]

/-- `posOc C l U r j` with `u = U[j]`, the opening's bases `b`, the row's outputs `LO = laneOuts H l`, `fl`,
`pa2` passed in. -/
def posOcS (l : Nat) (u : BOut) (LO : List (BOut × Nat × Nat)) (fl pa2 : Nat) (b : Nat × Nat × Nat)
    (r : Nat × OpenInfo × Nat × Nat) (j : Nat) : Nat :=
  match LO.find? (fun e => e.1 == u) with
  | some e => posCellS r.2.1.L.height r.2.1.L.t (padT r.2.1.L.t) (nRows r.2.1) b.1 b.2.1 fl pa2 b.2.2 r.2.2.1 e
  | none => r.2.2.2 + (j - QAsm.laneBits r.2.1.L.height l)

theorem posOcS_eq (C : QCfg) (l : Nat) (U : List BOut) (r : Nat × OpenInfo × Nat × Nat) (j : Nat) :
    posOcS l (U.getD j (.bit 0)) (laneOuts r.2.1.L.height l) (flB C) (2 ^ C.pa)
      (bitBase C.p (lay C) r.1, spB C + spBefore C.p r.1, posIdx C.p r.1 0) r j = posOc C l U r j := by
  unfold posOcS posOc
  generalize (laneOuts r.2.1.L.height l).find? (fun e => e.1 == U.getD j (.bit 0)) = d
  cases d with
  | none => rfl
  | some e => exact posCellS_eq C r.1 r.2.1 r.2.2.1 e

/-! ## The openings' bases, once -/

/-- An opening's bases `(bitBase, spB + spBefore, posIdx … 0)`. -/
def opBase (C : QCfg) (k : Nat) : Nat × Nat × Nat := (bitBase C.p (lay C) k, spB C + spBefore C.p k, posIdx C.p k 0)

/-- **The openings' bases, tabulated** on the openings computed once (`opBaseT_eq`). -/
def opBaseT (C : QCfg) : Array (Nat × Nat × Nat) :=
  let OP := opens C.p
  let bb := (lay C).bb
  let sp := spB C
  (Array.range OP.length).map fun k =>
    (bb + ((OP.take k).map fun o => padT o.L.t * o.L.height).sum, sp + ((OP.take k).map spOf).sum,
      ((OP.take k).map fun o => o.L.t).sum + 0)

/-- A tabulated function with its fallback. -/
def tabOr {α : Type} (A : Array α) (f : Nat → α) (k : Nat) : α := if h : k < A.size then A[k] else f k

theorem tabOr_eq {α : Type} (n : Nat) (f : Nat → α) (A : Array α) (hA : A = (Array.range n).map f) :
    tabOr A f = f := by
  funext k
  unfold tabOr
  split
  · subst hA; simp
  · rfl

theorem opBaseT_eq (C : QCfg) : tabOr (opBaseT C) (opBase C) = opBase C :=
  tabOr_eq (opens C.p).length (opBase C) (opBaseT C) rfl

/-! ## The lane classes -/

/-- Row `y`'s data in lane class `l` (class rows `R`, bases `BT`): the class row, its `laneOuts`, its opening's
bases. -/
def rdOf (C : QCfg) (l : Nat) (R : List (Nat × OpenInfo × Nat × Nat)) (BT : Array (Nat × Nat × Nat)) (y : Nat) :
    (Nat × OpenInfo × Nat × Nat) × List (BOut × Nat × Nat) × (Nat × Nat × Nat) :=
  let r := R.getD y default
  (r, laneOuts r.2.1.L.height l, tabOr BT (opBase C) r.1)

/-- Lane class `l`'s output cell `j` at row `y`, from the row data (`RD`, `rd` its fallback). -/
def ocT (l fl pa2 : Nat) (UA : Array BOut)
    (RD : Array ((Nat × OpenInfo × Nat × Nat) × List (BOut × Nat × Nat) × (Nat × Nat × Nat)))
    (rd : Nat → (Nat × OpenInfo × Nat × Nat) × List (BOut × Nat × Nat) × (Nat × Nat × Nat)) (j y : Nat) : Nat :=
  let d := tabOr RD rd y
  posOcS l (UA.getD j (.bit 0)) d.2.1 fl pa2 d.2.2 d.1 j

theorem ocT_spec (C : QCfg) (l j y : Nat) :
    ocT l (flB C) (2 ^ C.pa) (lnOuts C.p l).toArray
      ((Array.range (posRows C l).length).map (rdOf C l (posRows C l) (opBaseT C)))
      (rdOf C l (posRows C l) (opBaseT C)) j y = posOc C l (lnOuts C.p l) ((posRows C l).getD y default) j := by
  unfold ocT
  rw [tabOr_eq _ _ _ rfl]
  simp only [rdOf, opBaseT_eq, opBase, toArray_getD]
  exact posOcS_eq C l _ _ j

/-- Lane class `l`'s word cell at row `y` (`RA` the class rows). -/
def wcT (C : QCfg) (l : Nat) (O0 : Array Nat) (PA : Array Replay.PE) (RA : Array (Nat × OpenInfo × Nat × Nat))
    (y : Nat) : Nat :=
  let r := RA.getD y default
  ansLaneF O0 PA C.p (r.2.1.pe + r.2.2.1) + l

theorem wcT_spec (C : QCfg) (l y : Nat) :
    wcT C l (offs C.p) (plan C.p).toArray (posRows C l).toArray y =
      ansLane C.p (((posRows C l).getD y default).2.1.pe + ((posRows C l).getD y default).2.2.1) + l := by
  simp only [wcT, toArray_getD, ansLaneF_eq']

/-- **Lane class `l`** (`posSpec`) with its row data tabulated (`posSpecF_eq`). -/
def posSpecF (C : QCfg) (bpl : Nat → Nat → Bool × Nat) (l : Nat) : BSpec :=
  let U := lnOuts C.p l
  let R := posRows C l
  let rd := rdOf C l R (opBaseT C)
  let RD := (Array.range R.length).map rd
  let fl := flB C
  let pa2 := 2 ^ C.pa
  let UA := U.toArray
  let O0 := offs C.p
  let PA := (plan C.p).toArray
  let RA := R.toArray
  { τ := clog2 R.length, n := R.length, outs := U, rd := true,
    wc := wcT C l O0 PA RA,
    oc := ocT l fl pa2 UA RD rd,
    pl := bpl l, sh := lnSh C.p l,
    hsh := fun j hj x hx => (ocT_spec C l j x).trans
      ((posOc_sh C l j hj x hx).trans (congrArg (· + j) (ocT_spec C l 0 x).symm)) }

theorem posSpecF_eq (C : QCfg) (bpl : Nat → Nat → Bool × Nat) (l : Nat) : posSpecF C bpl l = posSpec C bpl l := by
  unfold posSpecF posSpec
  simp only [BSpec.mk.injEq, true_and, and_true]
  exact ⟨funext fun y => wcT_spec C l y, funext fun j => funext fun y => ocT_spec C l j y⟩

/-- **The lane classes** (`posSpecs`). -/
def posSpecsF (C : QCfg) (bpl : Nat → Nat → Bool × Nat) : List BSpec := (List.range (nPosCls C)).map (posSpecF C bpl)

theorem posSpecsF_eq (C : QCfg) (bpl : Nat → Nat → Bool × Nat) : posSpecsF C bpl = posSpecs C bpl := by
  unfold posSpecsF posSpecs
  rw [show posSpecF C bpl = posSpec C bpl from funext (posSpecF_eq C bpl)]

/-! ## The `s'` and PoW classes -/

/-- **The `s'` bit class** (`sSpec`) with `sigIn`'s `hd` and `bsB` computed once. -/
def sSpecF (C : QCfg) (pl : Nat → Bool × Nat) : BSpec :=
  let hd := (sigIn C).hd
  let bs := bsB C
  ⟨2, 4, (List.range 64).map BOut.bit, true, fun x => hd + 9 + x, fun j x => bs + 64 * x + j, pl,
    64, by intros; omega⟩

theorem sSpecF_eq (C : QCfg) (pl : Nat → Bool × Nat) : sSpecF C pl = sSpec C pl := rfl

/-- **The PoW class** (`powSpec`) with the openings, `pwB` and the plan's offsets computed once. -/
def powSpecF (C : QCfg) (pl : Nat → Bool × Nat) : BSpec :=
  let OP := opens C.p
  let OA := OP.toArray
  let O0 := offs C.p
  let PA := (plan C.p).toArray
  let pw := pwB C
  ⟨clog2 OP.length, OP.length, [BOut.fld 0 (64 - C.p.grind) 0], true,
    fun x => ansLaneF O0 PA C.p ((OA.getD x default).pe - 1) + 2, fun _ x => pw + x, pl, 0,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem powSpecF_eq (C : QCfg) (pl : Nat → Bool × Nat) : powSpecF C pl = powSpec C pl := by
  unfold powSpecF powSpec
  simp only [BSpec.mk.injEq, true_and, and_true]
  funext x
  rw [toArray_getD, ansLaneF_eq']

/-! ## The classes -/

/-- **The node program's `BITS` classes** (`bspecs`), fast. -/
def bspecsF (C : QCfg) (D : QData) : List BSpec :=
  sigSpecs (sigIn C) (sigOut C) (bplOf D) ++ posSpecsF C (fun c => bplOf D (6 + c)) ++
    ([sSpecF C (bplOf D (6 + nPosCls C)), powSpecF C (bplOf D (7 + nPosCls C))] ++
      (if C.p.leafOut then Lvm.QSig.sigSpecsC (sigInLC C) (sigInLC C).ys (sigOutSC C).2.pa
        (fun k => bplOf D (8 + nPosCls C + k)) else []))

theorem bspecsF_eq (C : QCfg) (D : QData) : bspecsF C D = bspecs C D := by
  unfold bspecsF bspecs
  rw [posSpecsF_eq, sSpecF_eq, powSpecF_eq]

/-! ## QLT's entries -/

/-- `qltPadded` on V-PERF's `qltEntriesF`. -/
def qltPaddedF (p : Params) (lay : Layout) : List (Nat × Nat × Nat) :=
  let E := qltEntriesF p lay
  E ++ List.replicate (2 ^ lay.aQ - E.length) (lay.sb, lay.sb + 1, lane0C)

theorem qltPaddedF_eq (p : Params) (lay : Layout) : qltPaddedF p lay = qltPadded p lay := by
  unfold qltPaddedF qltPadded
  rw [qltEntriesF_eq]

end Lvm.QTyped
end
-- ===== end of `LvmQTypedSBits` =====

/-!
# The node program's layout

* `inRegs C`: `S_flat` (`[0, 17·2^rl)`), `σ′`, the `KS` aliases (`xs`, `ys`, `md`), `PUB`, `QLT` (virtual) and the
  `BITS` outputs (committed, B1-P1P2 §5.3).
* `qltAlias C Q`: a `readd` whose address operand is QLT's `α` or `β` column, or a `lin (g^l + 1) 0` of one in the
  same block, reads stream cell `e₁ + l` (resp. `e₂ + l`) of the iteration's padded QLT entry: a static alias.
  Every other `readd` (`capTpl`'s) is committed (the mini-bus).
* `bitsOf C D`: the `BITS` tables of `bspecs` as `BitsSpec`.
* **`specQ C D`**, **`layQ C D`** (`mkLay` of `QT C D`).
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm

/-- The input regions of the node program (QLT has none: its cells are constants of `Φ_Q`, `qltCst`). The `KS`
aliases (B1-IX): `xs` and `ys` are row-major (the program's arrays read lane `l`'s row `x` at `xsB + 17x + l`,
`ysB + 4x + l`), so they are lane-split (`inLanes`: 17 and 4 lanes of `2^9` rows, each lane its own word region,
mapped affinely onto its `C_main` run: `X_l` from row 0, `KS` lane `l` from the split); `md`'s 4 words (lane `l`'s
last trace row) one region each. -/
def inRegs (C : QCfg) : List (ℕ × ℕ × YSrc) :=
  [(0, nStream C, .sflat), (sgB C, sgB C + 2 ^ sgLog C, .sigma), (xsB C, ysB C, .ks), (ysB C, mdB C, .ks)] ++
    (List.range 4).map (fun l ↦ (mdB C + l, mdB C + l + 1, YSrc.ks)) ++
    [(pbB C, pbB C + 2 ^ 10, .pub), (obB C, nK C, .com)]

/-- The lanes of `inRegs`' regions: `xs` 17, `ys` 4, the others 1. -/
def inLanesQ : List ℕ := [1, 1, 17, 4, 1, 1, 1, 1, 1, 1]

/-- **QLT's cells as constants** (B1-Q's decision, B-DES §1.3): `qltData` (per padded entry `g^e₁, g^e₂, v`), zero
to the region's end. -/
def qltCst (C : QCfg) : List (ℕ × List FK) :=
  let vs := Lvm.QLink.qltData C.p (lay C)
  [(qtB C, vs ++ List.replicate (2 ^ C.aQT - vs.length) 0)]

/-- `qltCst` on V-PERF's `qltDataF` (B1-IX-S: `qltData` costs 3.6 s at P20, `qltDataF` 8 ms [measured]). -/
def qltCstF (C : QCfg) : List (ℕ × List FK) :=
  let vs := Lvm.VF.qltDataF C.p (lay C)
  [(qtB C, vs ++ List.replicate (2 ^ C.aQT - vs.length) 0)]

theorem qltCstF_eq (C : QCfg) : qltCstF C = qltCst C := by
  unfold qltCstF qltCst
  rw [Lvm.VF.qltDataF_eq]

/-- `l` with `g^l + 1 = k`, for `l ≤ 4`. -/
def gpowL (k : FK) : Option ℕ := [1, 2, 3, 4].find? fun l ↦ Build.gpow l + (1 : FK) == k

/-- QLT's static `readd` targets in `Q` from QLT's padded entries `pad` (`qltAlias`, `qltAliasF`). -/
def qltAliasE (C : QCfg) (Q : Program) (pad : List (ℕ × ℕ × ℕ)) : Array (Array (Option (List ℕ))) :=
  let qt := qtB C
  let ents := pad.toArray
  let qb := Q.blocks.toArray
  let stK := K.psumA (qb.map fun B ↦ B.tw .K * B.size) Q.nInK
  (Array.range qb.size).map fun b ↦
    let B := qb.getD b default
    let tp := B.tpl.toArray
    let rk := K.psumA (tp.map (Row.w .K)) 0
    tp.map fun r ↦
      match r.op with
      | .readd .. =>
        let a := r.args.getD 0 default
        let srcL : Option (ℕ × ℕ) :=
          if a.base == qt then some (0, 0) else if a.base == qt + 1 then some (1, 0) else
          -- a cell of this block's iteration: its writer
          let st := stK.getD b 0
          if a.base ≥ st && a.base < st + B.tw .K then
            match (List.range tp.size).find? fun t' ↦ rk.getD t' 0 == a.base - st && (tp.getD t' default).w .K == 1 with
            | some t' =>
              let r' := tp.getD t' default
              match r'.op with
              | .lin k _ =>
                let a' := r'.args.getD 0 default
                match gpowL k with
                | some l => if a'.base == qt then some (0, l) else if a'.base == qt + 1 then some (1, l) else none
                | none => none
              | _ => none
            | none => none
          else none
        srcL.map fun (src, l) ↦ (List.range B.size).map fun jf ↦
          let e := ents.getD jf (0, 0, 0)
          (if src == 0 then e.1 else e.2.1) + l
      | _ => none

/-- **QLT's static `readd` targets** in `Q` (blocks whose `readd` reads QLT's `α`/`β` columns), per block and
template row (a table: built once). -/
def qltAlias (C : QCfg) (Q : Program) : Array (Array (Option (List ℕ))) := qltAliasE C Q (Lvm.QLink.qltPadded C.p (lay C))

/-- `qltAlias` on `qltPaddedF` (B1-IX-S: `qltPadded` costs 3.4 s at P20 [measured]). -/
def qltAliasF (C : QCfg) (Q : Program) : Array (Array (Option (List ℕ))) :=
  qltAliasE C Q (QTyped.qltPaddedF C.p (lay C))

theorem qltAliasF_eq (C : QCfg) (Q : Program) : qltAliasF C Q = qltAlias C Q := by
  unfold qltAliasF qltAlias
  rw [QTyped.qltPaddedF_eq]

/-- An auxiliary block with its free words moved by `d`. -/
def moveAux (d : ℕ) (A : ABlk) : ABlk :=
  let mv : AOp → AOp := fun
    | .word b s => .word (b + d) s
    | a => a
  ⟨A.l, A.rows.map fun r ↦ ⟨r.ops.map fun e ↦ (e.1, mv e.2.1, e.2.2)⟩⟩

/-- **The layout specification of a node program `Q` of `C`**, reference form (the bus program `QT` or the B
program `QB`): the input regions, QLT's aliases, `BITS` as typed rows (B1-Q's `bitsAux`, 64 words per real row). -/
def specQRef (C : QCfg) (Q : Program) : LSpec :=
  let al := qltAlias C Q
  -- B1-Q's blocks per class at base `0`, built once, then moved to the solver's bases (`QTyped.bitsAux C bw`)
  let blks0 : Array (List ABlk) := ((bspecs C QTyped.noData).map fun S ↦ S.ablks 0).toArray
  ⟨inRegs C, fun b t ↦ (al.getD b #[]).getD t none, QTyped.bitsWords C,
    fun bw ↦ (List.range blks0.size).flatMap (fun k ↦ (blks0.getD k []).map (moveAux (bw k))), qltCst C,
    inLanesQ⟩

/-- **The layout specification of a node program `Q` of `C`**: `specQRef` (`specQ_eq`) with the `BITS` classes'
cell functions and QLT's entries computed on their parameters once (B1-IX-S: `bspecsF`, `qltAliasF`, `qltCstF`). -/
def specQ (C : QCfg) (Q : Program) : LSpec :=
  let al := qltAliasF C Q
  let bs := QTyped.bspecsF C QTyped.noData
  let blks0 : Array (List ABlk) := (bs.map fun S ↦ S.ablks 0).toArray
  ⟨inRegs C, fun b t ↦ (al.getD b #[]).getD t none, bs.map fun S ↦ 64 * S.n,
    fun bw ↦ (List.range blks0.size).flatMap (fun k ↦ (blks0.getD k []).map (moveAux (bw k))), qltCstF C,
    inLanesQ⟩

theorem specQ_eq (C : QCfg) (Q : Program) : specQ C Q = specQRef C Q := by
  unfold specQ specQRef
  rw [qltAliasF_eq, QTyped.bspecsF_eq, qltCstF_eq]
  rfl

end Lvm.Typed

end ScopeLvmTypedLayQ

section ScopeLvmE2VGkrSpec
-- New for lvm2 S1 (E2-F, E2F-V): the tape's `24 × 1` Keccak GKR at `E2` in the doom calculus (the twins of
-- `LvmKeccakLayer.layerSpec`/`LvmKeccakCandidate.layerSpecS`, `LvmKeccakGkr.layersSpecS`/`tapeGkrSpec`) with
-- ground challenges (`doomE2Sample`, `sumcheckGSpec`, `packGSpec`) at one candidate and `εS`.




/-!
# The tape's GKR at `E2`

* the groups at `εS` (S2GF's `(c, g)`): `errG_c1`, `errG_c2`, `errG_c3`, `errG_c46`;
* `product_checkF`, `s_escapeG`, `quad_escapeG`, `final_checkF`: a layer's checks and escapes;
* **`layerSpecE2`**: one layer, from doom of the claim after the round to doom of the next claim;
* **`layersSpecE2`**: the 24 layers; **`tapeGkrSpecE2W`**: the lanes' zero test and the layers.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States stAt Lb sbit Shape layerRCS afterRoundS statesOfS
  statesOfS_round segStateS laneWord tapeStates)
open Lvm.ASM (εS)
open Finset Polynomial
open scoped ENNReal

/-! ## The groups at `εS` (S2GF's grinding) -/

/-- One candidate, a ground group of numerator `c` at `g` bits, within `εS`. -/
theorem errG_le_εS {c g : ℕ} (h : grpEps 1 c g ≤ epsS) : ((1 : ℕ) : ℝ≥0∞) * errG g c + 0 ≤ εS := by
  rw [add_zero, errG_grpEpsE, grpEpsE_eq, εS, epsS_eq]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h)

theorem errG_c1 : ((1 : ℕ) : ℝ≥0∞) * errG gC1 1 + 0 ≤ εS := errG_le_εS table_min.2.1.1
theorem errG_c2 : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + 0 ≤ εS := errG_le_εS table_min.2.1.2.1
theorem errG_c3 : ((1 : ℕ) : ℝ≥0∞) * errG gC3 3 + 0 ≤ εS := errG_le_εS table_min.2.1.2.2.1
theorem errG_c46 : ((1 : ℕ) : ℝ≥0∞) * errG gC46 46 + 0 ≤ εS := errG_le_εS table_min.2.1.2.2.2

/-! ## Claims -/

theorem sumF_mu {mu : List E2} (h : mu.length = 16) : sumF mu = ∑ i ∈ range 16, mu.getD i 0 := by
  rw [sumF_eq_sum, list_sum_getDF, h]

/-- **The product check** at a shape. -/
theorem product_checkF {sh : Shape} (hsh : sh.Ok) (T : States) (step P : ℕ) (claim : KClaim E2)
    (hshape : ClaimShapeF P claim) (product : List E2)
    (hG : ∀ c < 47, product.getD c 0 = (GpolyF T P claim.point claim.weights).coeff c)
    (hc : projectedF claim product + iotaSF sh (sh.logSteps P) step claim * sumF claim.mu =
      claim.value) :
    ClaimTrueF (afterRoundS sh T step) P claim := by
  rw [ClaimTrueF, claimSumF_roundS sh T step P _ _ _ hshape.2.1, ← hc, projectedF,
    projected_eqF claim.mu product hshape.1 _ hG, iota_eqSF hsh step P claim hshape.2.1,
    sumF_mu hshape.1]

/-- **The evaluation point's escape** at `E2`. -/
theorem s_escapeG {g : ℕ} (hg : g ≤ 64) {product : List E2} (hlen : product.length = 47)
    {G : E2[X]} (hG : G.natDegree ≤ 46) (h : ¬ ∀ c < 47, product.getD c 0 = G.coeff c) :
    avgE (fun c ↦ indE (powOK g c ∧ polyEvalF product (e2OfE c) = G.eval (e2OfE c))) ≤
      errG g 46 := by
  have hne : listPolyF product ≠ G := by
    intro he
    refine h fun c hc ↦ ?_
    rw [← he, listPolyF, finsetSum_coeff, Finset.sum_eq_single c]
    · simp
    · intro b _ hb; simp [coeff_C_mul, coeff_X_pow, Ne.symm hb]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  refine (avgE_mono fun s ↦ indE_mono fun hs ↦ ⟨hs.1, ?_⟩).trans
    (sampleG_escape hg hne ((natDegree_listPolyF product).trans (by omega)) hG)
  rw [eval_listPolyF]; exact hs.2

/-- **β's escape** at `E2`: distinct triples give distinct quadratics. -/
theorem quad_escapeG {g : ℕ} (hg : g ≤ 64) {t0 t1 t2 a0 a1 a2 : E2}
    (h : ¬ (t0 = a0 ∧ t1 = a1 ∧ t2 = a2)) :
    avgE (fun c ↦ indE (powOK g c ∧ t0 + e2OfE c * (t1 + e2OfE c * t2) =
      a0 + e2OfE c * (a1 + e2OfE c * a2))) ≤ errG g 2 := by
  let p : E2[X] := C t0 + C t1 * X + C t2 * X ^ 2
  let q : E2[X] := C a0 + C a1 * X + C a2 * X ^ 2
  have hdeg : ∀ x y z : E2, (C x + C y * X + C z * X ^ 2 : E2[X]).natDegree ≤ 2 := fun x y z ↦
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      ((natDegree_C _).trans_le (by norm_num)) ((natDegree_C_mul_le _ _).trans (by simp)))
      ((natDegree_C_mul_le _ _).trans (by simp))
  have hne : p ≠ q := by
    intro he
    refine h ⟨?_, ?_, ?_⟩
    · have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa [p, q] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 1) he; simpa [p, q, coeff_X] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 2) he; simpa [p, q, coeff_X] using this
  refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, ?_⟩).trans
    (sampleG_escape hg hne (hdeg _ _ _) (hdeg _ _ _))
  simp only [p, q, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  linear_combination hb.2

/-- **The final check**. -/
theorem final_checkF (T : States) (P : ℕ) (s : E2) (w c L : List E2) (scale value : E2)
    (t : List E2) (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = TkF T P s c 0 L ∧ t.getD 1 0 = TkF T P s c 1 L ∧
      t.getD 2 0 = TkF T P s c 2 L)
    (hc : scale * dotF ((eqKernelF L).take keccakBits) w *
      (sumF (instWeightsF s) * t.getD 0 0 +
        (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) = value) :
    value = scale * phiF T P s w c L := by
  rw [← hc, dot_weightsF w L hL hw, kappa_eqF, ht.1, ht.2.1, ht.2.2, phiF]
  ring

/-! ## The layer as a program with projections -/

/-- A layer's tail: `t`, the final check, `β`, the next claim. -/
def layerTailE2 (claim : KClaim E2) (s : E2) (vsp : E2 × E2 × List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 3 >>= fun t ↦
  VerifierProgram.require (vsp.2.1 * dotF ((eqKernelF lv.1).take keccakBits) claim.weights *
    (sumF (instWeightsF s) * t.getD 0 0 + (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) =
      lv.2) >>= fun _ ↦
  e2Sample gC2 >>= fun beta ↦
  pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), instWeightsF s, vsp.2.2,
    linearTransposeF (batchWF lv.1 beta)⟩

/-- A layer at a shape, with projections. -/
def layerProgE2 (sh : Shape) (logSteps step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sep >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsE2 gC3 claim.point (polyEvalF product s) 1 >>= fun vsp ↦
  sumcheckE2 gC3 vsp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  layerTailE2 claim s vsp lv

theorem verifyKeccakLayerE2_eq (sh : Shape) (logSteps step : ℕ) (claim : KClaim E2) :
    verifyKeccakLayerE2 sh logSteps step claim = layerProgE2 sh logSteps step claim := rfl

/-! ## The specifications -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

/-- The separator keeps doom. -/
noncomputable def sepSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (A : β → Prop) {T' : ℝ≥0∞} :
    Spec e2Sep (Doomed C A) (fun _ h ↦ Doomed C A h) εS T' T' :=
  ((LeanVM.Protocol.EndToEnd.Front.doomSample (εmax := εS) (T := T') hst hcard A (fun _ ↦ A) 0
      fun q hq ↦ (avgE_le_of_le fun c ↦ (indE_of_not hq).le)).mono (fun _ h ↦ h)
      (fun _ _ h ↦ h) le_rfl (le_of_eq (by simp)) le_rfl).bind' fun _ ↦
    Spec.ret (Post := fun _ h ↦ Doomed C A h) ()

open Classical in
/-- The tail of a layer at `E2`. -/
noncomputable def tailSpecE2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim) (s : E2)
    (res : E2 × E2 × List E2) (hres : res.2.2.length = P + 1) (res2 : List E2 × E2)
    (hres2 : res2.1.length = 11) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerTailE2 claim s res res2)
      (Doomed C (fun q ↦ res2.2 = res.2.1 * phiF (Tq q) P s claim.weights res.2.2 res2.1 ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 2).bind' fun t ↦
    (Spec.require (Pre := fun h ↦ t.length = 2 + 1 ∧ Doomed C (fun q ↦ res2.2 =
        res.2.1 * phiF (Tq q) P s claim.weights res.2.2 res2.1 ∧ R q) h)
      (Post := fun _ h ↦ Doomed C (fun q ↦ (t.getD 0 0 = TkF (Tq q) P s res.2.2 0 res2.1 ∧
        t.getD 1 0 = TkF (Tq q) P s res.2.2 1 res2.1 ∧
        t.getD 2 0 = TkF (Tq q) P s res.2.2 2 res2.1) ∧ R q) h)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht, hR⟩ ↦
        ⟨final_checkF (Tq q) P s claim.weights res.2.2 res2.1 res.2.1 res2.2 t hres2
          hshape.2.2 ht hc, hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
        (fun b q ↦ t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
          TkF (Tq q) P s res.2.2 0 res2.1 + b * (TkF (Tq q) P s res.2.2 1 res2.1 +
            b * TkF (Tq q) P s res.2.2 2 res2.1) ∧ R q) (errG gC2 2)
        (fun q hq ↦ by
          by_cases hR : R q
          · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (quad_escapeG (by norm_num) fun h ↦ hq ⟨h, hR⟩)
          · exact (avgE_mono fun b ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun b ↦
        (Spec.ret (Post := fun c h ↦ ClaimShapeF P c ∧
            Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h)
          (⟨t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0), instWeightsF s, res.2.2,
            linearTransposeF (batchWF res2.1 b)⟩ : KClaim E2)).mono
          (fun h hd ↦ ⟨⟨instWeightsF_length s, hres, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
              ⟨htrue.trans (batch_eqF (Tq q) P s res.2.2 res2.1 hres2 b).symm, hR⟩⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **One layer of the tape's GKR at `E2`**: from doom of "the claim holds of the states after the
round" to doom of "the next claim holds of the states before it". Lead `0`; groups `(46, 6)`,
`(3, 2)` per round, `(2, 2)` for `β` with the follower's `T`. -/
noncomputable def layerSpecE2 {sh : Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (verifyKeccakLayerE2 sh (sh.logSteps P) step claim)
      (Doomed C (fun q ↦ ClaimTrueF (afterRoundS sh (Tq q) step) P claim ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h) εS 0 T :=
  Spec.congr (verifyKeccakLayerE2_eq sh (sh.logSteps P) step claim).symm <|
  (e2ReadsSpec (T := 0) hst _ zero_le 46).bind' fun product ↦
  (Spec.require
    (Pre := fun h ↦ product.length = 46 + 1 ∧
      Doomed C (fun q ↦ ClaimTrueF (afterRoundS sh (Tq q) step) P claim ∧ R q) h)
    (Post := fun _ h ↦ product.length = 47 ∧ Doomed C (fun q ↦ (∀ c < 47, product.getD c 0 =
      (GpolyF (Tq q) P claim.point claim.weights).coeff c) ∧ R q) h)
    fun _ hpre hc ↦ ⟨hpre.1, Doomed.mono hpre.2 fun q ⟨hG, hR⟩ ↦
      ⟨product_checkF hsh (Tq q) step P claim hshape product hG hc, hR⟩⟩).bind' fun _ ↦
  if hlen : product.length = 47 then
    ((sepSpec (T' := 0) hst hcard _).mono (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl).bind' fun _ ↦
    (doomE2SampleSpec (εmax := εS) (T := 0) hst hcard _
      (fun s q ↦ polyEvalF product s = (GpolyF (Tq q) P claim.point claim.weights).eval s ∧ R q)
      (errG gC46 46) (fun q hq ↦ by
        by_cases hR : R q
        · exact (avgE_mono fun s ↦ indE_mono fun hs ↦ ⟨hs.1, hs.2.1⟩).trans
            (s_escapeG (by norm_num) hlen (natDegree_GpolyF _ _ _ _) fun h ↦ hq ⟨h, hR⟩)
        · exact (avgE_mono fun s ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) errG_c46).bind'
      fun s ↦
    ((packGSpec (T := 0) hst hcard R (FPF_eqFamily P s claim.weights Tq claim.point hshape.2.1)
      le_rfl (g := gC3) (by norm_num) errG_c3 claim.point [] (polyEvalF product s) 1 rfl).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨by
        rw [hv, one_mul, FPF_nil], hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
    if hres : res.2.2.length = P + 1 then
      ((sumcheckGSpec (T := 0) hst hcard R
        (FXF_plainFamily P s claim.weights Tq res.2.2 res.2.1) (count := 4) (by norm_num)
        (by norm_num) (g := gC3) (by norm_num) errG_c3 11 [] res.1 (by simp)).mono
        (fun _ (hd : res.2.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, FXF_nil, List.nil_append, FPF_full _ _ _ _ _ _ hshape.2.1 hres], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res2 ↦
      if hres2 : res2.1.length = 11 then
        (tailSpecE2 hst hcard R Tq P claim hshape s res hres res2 hres2 hβ).mono
          (fun _ (hd : res2.1.length = 11 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
            ⟨by rw [hv, List.nil_append, FXF_full _ _ _ _ _ _ _ hres2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hres2 h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem claimTrue_roundSF {sh : Shape} (hsh : sh.Ok) (P : ℕ) (I : ℕ → ℕ → KeccakState) {d : ℕ}
    (hd : d < sh.depth) (c : KClaim E2) :
    ClaimTrueF (statesOfS sh P I d) P c ↔
      ClaimTrueF (afterRoundS sh (statesOfS sh P I (d + 1)) d) P c := by
  unfold ClaimTrueF
  rw [claimSumF_congr P (fun m x j hm hj ↦ statesOfS_round hsh P I hd m x j hm hj)]

open Classical in
/-- **The layers at a shape at `E2`, from depth `d`** (the twin of `layersSpecS`): lead `0`; each
layer's groups `(46, 6)`, `(3, 2)`, `(2, 2)` at one candidate, the last one's follower lead `T`. -/
noncomputable def layersSpecE2 {sh : Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ)
    (hβ : errG gC2 2 + T ≤ εS) :
    (n d : ℕ) → d + n + 1 = sh.depth → (claim : KClaim E2) → ClaimShapeF P claim →
      Spec (keccakLayersE2 sh (sh.logSteps P) (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) d) P claim ∧ R q))
        (fun c h ↦ ClaimShapeF P c ∧
          Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) sh.depth) P c ∧ R q) h) εS 0 T
  | 0, d, hd, claim, hs =>
    ((layerSpecE2 (T := T) hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF hsh P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c h ↦ ClaimShapeF P c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) sh.depth) P c ∧ R q) h) c).mono
      (fun _ h' ↦ by rw [show d + 1 = sh.depth by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpecE2 (T := 0) hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF hsh P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeF P c then
      (layersSpecE2 hsh hst hcard R Iq P hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm.E2V

end ScopeLvmE2VGkrSpec

section ScopeLvmQTypedData
-- New for lvm2 (roll 8 = B1, B1-IX): the B program's static data from its typed layout. The frozen placements
-- (`TFrz`: the word space's regions with their `C_main`/`C_rec` targets, the mini-bus's column words) give B1-Q's
-- `TData` (the circuit's) and B1-V's `TNat` (V_S's); `frzOf` computes them from a layout (the generator,
-- `qasm genb`, writes them as data, `LvmQAsmDataB20`/`B8`).




/-!
# The B program's static data

* **Targets** (B1-IX's layout of `C_main`, `layout0`): the committed region `[0, 2^comLog)` of the word space is
  `C_main`'s typed region `T` from `(layout0 p).t`; a `KS` alias region (`inRegs`' `xs` column `l`, `ys` lane `l`,
  `md` word `l`) is its `C_main` run (`ksDst`: `X_l` from row 0, `KS` lane `l` from the split, lane `l`'s last trace
  row; M′: `X_l` is the stream block's column `l` from the split, `xCol`); `σ′`'s region is the stream block's column
17 from row 0 (`sCol p 17`, a `C_main` word); `S_flat`'s is the stream from position 0; `PUB`'s the header
  from lane 0.
* **The mini-bus's columns** sit past the fixed blocks (`(layout0 p).freeLo`), largest first, aligned (`mbPlace`):
  the read tables' count columns and the seeds' finalize columns; the read tables' address and value columns are the
  layout's words of `capTpl`'s cells (`mbW`).
* **`tdataOf C F`** (the circuit's `TData`) and **`tnatOf C lay F c`** (V_S's `TNat`, `Φ_Q` = `PhiQC c`) read one
  `TFrz`, so the circuit and V_S see the same regions and tables.
-/

set_option autoImplicit false

namespace Lvm.QTyped

open Lvm Lvm.Loop Lvm.QAsm Lvm.Typed
open Lvm.M3 (Tab pushLeavesR sumcheckTabs)

/-- **The frozen placements** of the B program's static data. -/
structure TFrz where
  /-- The committed regions (word space → `C_main`). -/
  com : List TReg
  /-- The `KS` alias regions (word space → `C_main`'s `KS` blocks). -/
  ks : List TReg
  /-- `σ′`'s regions (word space → `C_main`: M′, the stream block's column 17). -/
  sig : List TReg
  /-- `S_flat`'s base in the word space. -/
  sflat : Nat
  /-- `PUB`'s base. -/
  pub : Nat
  /-- The word `1`. -/
  one : Nat
  /-- The `C_main` word of each `K` cell a read table reads (`capTpl`'s address and result cells at iteration 0). -/
  mbW : List (Nat × Nat)
  /-- The seeds' finalize columns (`C_main` words). -/
  mbFin : List Nat
  /-- The read tables' count columns (`C_main` words). -/
  mbCnt : List Nat
  deriving Repr, Inhabited, DecidableEq

/-- The `C_main` word of a read table's cell. -/
def TFrz.wordK (F : TFrz) (n : Nat) : Nat := ((F.mbW.find? (·.1 == n)).map (·.2)).getD 0

/-- **The mini-bus's tables** at the frozen placements (B1-Q's `mbT`). -/
def mbTOf (C : QCfg) (F : TFrz) : List Tab :=
  mbT C F.wordK (fun k => (false, F.mbFin.getD k 0)) (fun k => F.mbCnt.getD k 0)

/-- **The circuit's static data** at the frozen placements (QLT's cells are constants of `Φ_Q`: no region). -/
def tdataOf (C : QCfg) (F : TFrz) : TData :=
  let ts := mbTOf C F
  ⟨F.com, F.ks, F.sig, F.sflat, F.pub, F.one, none, ts.map Tab.shape, (ts.map (·.τ)).foldl max 0, mbFixOf C,
    log2Ceil (pushLeavesR ts)⟩

/-- The target of a word-space region of base `b` (the frozen `com`, `ks`, `σ′` regions; `0` for the others). -/
def TFrz.dst (F : TFrz) (b : Nat) : Nat :=
  (((F.com ++ F.ks ++ F.sig).find? (·.base == b)).map (·.off)).getD 0

/-- **V_S's regions**: the layout's, with the frozen targets. -/
def nregsOf (lay : Typed.Lay) (F : TFrz) : List TypedV.NReg := lay.yregs.map fun y => ⟨y.base, y.log, y.src, F.dst y.base⟩

/-- The executable regions are the layout's (`TypedV.TNat.layOk`, restated here so that V's instance does not import the
specification; `layOkN_eq` in `LvmSubmissionST`). -/
def layOkN (N : TypedV.TNat) (lay : Typed.Lay) : Bool :=
  lay.yregs == N.regs.map fun r ↦ (⟨r.base, r.log, r.src⟩ : YReg)

/-- **V_S's typed instance** on a layout, the frozen placements and an evaluator cache. -/
def tnatOf (C : QCfg) (lay : Typed.Lay) (F : TFrz) (c : PhiCache) : TypedV.TNat := ⟨nregsOf lay F, PhiQC c, mbTOf C F⟩

/-! ## The placements of a layout (the generator) -/

/-- The `C_main` word of `KS`'s output lane `l`'s row 0: slot `50 + l` of the `KS` block up to S2GT; at stage `3`
(S2GU, lvm2 U-TAPE) lane `l` of the `Y` block (`(layout0 p).ks` holds the `Y` block there). -/
def ksYCol (p : Params) (l : Nat) : Nat :=
  if p.stage = 3 then (layout0 p).ks + 2 ^ p.ksLog * l else (layout0 p).ks + 2 ^ p.ksLog * (50 + l)

/-- The `C_main` word of the `KS` alias region from input cell `lo` (`inRegs`' entries). -/
def ksDst (C : QCfg) (lo : Nat) : Nat :=
  let p := C.p
  if lo < ysB C then Lvm.xCol p ((lo - xsB C) / 2 ^ 9) + (lo - xsB C) % 2 ^ 9
  else if lo < mdB C then ksYCol p ((lo - ysB C) / 2 ^ ysLog C) + ysRow0 C + (lo - ysB C) % 2 ^ ysLog C
  else ksYCol p (lo - mdB C) + (spongeBlocks p - 1)

/-- The `C_main` word of lane `l`'s row 0 of a lane-split `KS` alias region from input cell `lo` (`xs`: `X_l`;
`ys`: `KS` output lane `l` from the split). -/
def ksDstL (C : QCfg) (lo l : Nat) : Nat :=
  let p := C.p
  if lo < ysB C then Lvm.xCol p l else ksYCol p l + ysRow0 C

/-- Offsets for items of log-heights `items`, largest first (stable), aligned, from `lo` (by item index). -/
def mbPlace (items : List Nat) (lo : Nat) : List Nat := Id.run do
  let sorted := items.zipIdx.mergeSort fun a b => decide (b.1 ≤ a.1)
  let top := (sorted.head?.map (·.1)).getD 0
  let mut off := (lo + 2 ^ top - 1) / 2 ^ top * 2 ^ top
  let mut out := Array.replicate items.length 0
  for (τ, i) in sorted do
    out := out.set! i off
    off := off + 2 ^ τ
  return out.toList

/-- The read tables' `(block, row)`s and their log-heights. -/
def readRowsOf (C : QCfg) : List ((Nat × Nat) × Nat) :=
  let Q := qlinkProg C
  (capReadRows Q).map fun x => (x, (Q.blk x.1).lsize)

/-- **The placements of a layout** (`qasm genb`). -/
def frzOf (C : QCfg) (lay : Typed.Lay) : TFrz :=
  let p := C.p
  let L := layout0 p
  let ins := (inRegs C).zip lay.inp
  let reg (e : (ℕ × ℕ × YSrc) × DReg) (dst : Nat) : TReg := ⟨e.2.bases.headD 0, Typed.clog2 (e.1.2.1 - e.1.1), dst⟩
  let comLog := (lay.yregs.headD default).log
  let Q := qlinkProg C
  let rr := readRowsOf C
  let nSeed := (mbBlocks p).length
  let offs := mbPlace (rr.map (·.2) ++ List.replicate nSeed mbBlk) L.freeLo
  { com := [⟨0, comLog, L.t⟩]
    ks := (ins.filter (·.1.2.2 == .ks)).flatMap fun e =>
      if e.2.lanes ≤ 1 then [reg e (ksDst C e.1.1)]
      else (List.range e.2.lanes).map fun l =>
        ⟨e.2.laneBases.getD l 0, Typed.clog2 (e.2.n / e.2.lanes), ksDstL C e.1.1 l⟩
    sig := (ins.filter (·.1.2.2 == .sigma)).map fun e => reg e (Lvm.sCol p recStreamCols)
    sflat := ((ins.find? (·.1.2.2 == .sflat)).map (·.2.bases.headD 0)).getD 0
    pub := ((ins.find? (·.1.2.2 == .pub)).map (·.2.bases.headD 0)).getD 0
    one := lay.one
    mbW := rr.flatMap fun x =>
      [(adrCell Q x.1.1 x.1.2 0, L.t + lay.wordK (adrCell Q x.1.1 x.1.2 0)),
       (resCell Q x.1.1 x.1.2 0, L.t + lay.wordK (resCell Q x.1.1 x.1.2 0))]
    mbFin := offs.drop rr.length
    mbCnt := offs.take rr.length }

/-- The words the mini-bus's columns occupy past `freeLo` (their end). -/
def mbTop (C : QCfg) (F : TFrz) : Nat :=
  let rr := readRowsOf C
  ((rr.zip F.mbCnt).map (fun (x : ((Nat × Nat) × Nat) × Nat) => x.2 + 2 ^ x.1.2) ++
    F.mbFin.map (· + 2 ^ mbBlk)).foldl max (layout0 C.p).freeLo

end Lvm.QTyped

end ScopeLvmQTypedData

section ScopeLvm6KPackLayer
-- New for lvm6 K0: roll #34's Keccak GKR layer at `E2` (`LvmE2VProg.verifyKeccakLayerE2`,
-- `LvmE2VGkrSpec.layerSpecE2`/`layersSpecE2`) with the normalized pack rounds of leanVM #767 (`Lvm6KPack`), as
-- leanVM formal's `verifyKeccakLayerPacked` (`Protocol/Verifier/KeccakPack.lean`, `fdb317982`) reads it.



/-!
# The normalized Keccak layer at `E2`

`verifyKeccakLayerE2N` is `crates/verifier/src/keccak.rs:120-207` (`verify_keccak_layer`) on season 1's `E2`
transcript (ground challenges with their nonces, the separator after `U`): the product polynomial and its check,
`s`, the pack and segment rounds **normalized** (`packRoundsN`), the eleven position rounds, `t`, the final check
`dot(eq, w) · (κ t0 + (κ + t1) t2) = value` with **no scale factor**, `β`, the next claim. It differs from #34's
`verifyKeccakLayerE2` only in those two places.

* **`layerSpecE2N`**: from doom of "the claim holds of the states after the round" to doom of "the next claim
  holds of the states before it", the groups of #34's `layerSpecE2` (`(46, 6)`, `(3, 2)` per round, `(2, 2)`);
  the pack rounds through `packGNSpec` on `FPF_eqFamily` (unchanged: `FPF` is the normalized family), the
  position rounds on `FXF … 1`;
* **`layersSpecE2N`**: the layers of a shape from depth `d` (the twin of `layersSpecE2`).
-/

set_option autoImplicit false

namespace Lvm6.KPack

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)
open Lvm.E2V
open Lvm.ASM (εS)
open scoped ENNReal

/-! ## The programs -/

/-- A normalized layer's tail: `t`, the final check (no scale), `β`, the next claim. -/
def layerTailE2N (claim : KClaim E2) (s : E2) (point : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 3 >>= fun t ↦
  VerifierProgram.require (dotF ((eqKernelF lv.1).take keccakBits) claim.weights *
    (sumF (instWeightsF s) * t.getD 0 0 + (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) =
      lv.2) >>= fun _ ↦
  e2Sample gC2 >>= fun beta ↦
  pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), instWeightsF s, point,
    linearTransposeF (batchWF lv.1 beta)⟩

/-- **One normalized layer of the GKR at the shape `sh`** at `E2` (`verifyKeccakLayerPacked`). -/
def verifyKeccakLayerE2N (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (claim : KClaim E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sep >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  layerTailE2N claim s vp.2 lv

/-- The normalized layers (`keccakLayersE2` with `verifyKeccakLayerE2N`). -/
def keccakLayersE2N (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps : ℕ) : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim =>
    verifyKeccakLayerE2N sh logSteps step claim >>= fun claim ↦ keccakLayersE2N sh logSteps steps claim

/-! ## The specifications -/

/-- **The final check, normalized**. -/
theorem final_checkFN (T : States) (P : ℕ) (s : E2) (w c L : List E2) (value : E2)
    (t : List E2) (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = TkF T P s c 0 L ∧ t.getD 1 0 = TkF T P s c 1 L ∧
      t.getD 2 0 = TkF T P s c 2 L)
    (hc : dotF ((eqKernelF L).take keccakBits) w *
      (sumF (instWeightsF s) * t.getD 0 0 +
        (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) = value) :
    value = 1 * phiF T P s w c L :=
  final_checkF T P s w c L 1 value t hL hw ht (by rw [one_mul]; exact hc)

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- The tail of a normalized layer at `E2`. -/
noncomputable def tailSpecE2N (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim) (s : E2)
    (point : List E2) (hpoint : point.length = P + 1) (res2 : List E2 × E2)
    (hres2 : res2.1.length = 11) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerTailE2N claim s point res2)
      (Doomed C (fun q ↦ res2.2 = 1 * phiF (Tq q) P s claim.weights point res2.1 ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 2).bind' fun t ↦
    (Spec.require (Pre := fun h ↦ t.length = 2 + 1 ∧ Doomed C (fun q ↦ res2.2 =
        1 * phiF (Tq q) P s claim.weights point res2.1 ∧ R q) h)
      (Post := fun _ h ↦ Doomed C (fun q ↦ (t.getD 0 0 = TkF (Tq q) P s point 0 res2.1 ∧
        t.getD 1 0 = TkF (Tq q) P s point 1 res2.1 ∧
        t.getD 2 0 = TkF (Tq q) P s point 2 res2.1) ∧ R q) h)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht, hR⟩ ↦
        ⟨final_checkFN (Tq q) P s claim.weights point res2.1 res2.2 t hres2
          hshape.2.2 ht hc, hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
        (fun b q ↦ t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
          TkF (Tq q) P s point 0 res2.1 + b * (TkF (Tq q) P s point 1 res2.1 +
            b * TkF (Tq q) P s point 2 res2.1) ∧ R q) (errG gC2 2)
        (fun q hq ↦ by
          by_cases hR : R q
          · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (quad_escapeG (by norm_num) fun h ↦ hq ⟨h, hR⟩)
          · exact (avgE_mono fun b ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun b ↦
        (Spec.ret (Post := fun c h ↦ ClaimShapeF P c ∧
            Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h)
          (⟨t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0), instWeightsF s, point,
            linearTransposeF (batchWF res2.1 b)⟩ : KClaim E2)).mono
          (fun h hd ↦ ⟨⟨instWeightsF_length s, hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
              ⟨htrue.trans (batch_eqF (Tq q) P s point res2.1 hres2 b).symm, hR⟩⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **One normalized layer of the GKR at `E2`**: from doom of "the claim holds of the states after the
round" to doom of "the next claim holds of the states before it". Lead `0`; groups `(46, 6)`, `(3, 2)` per
round, `(2, 2)` for `β` with the follower's `T`. -/
noncomputable def layerSpecE2N {sh : LeanVM.Protocol.KeccakGkr.Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (verifyKeccakLayerE2N sh (sh.logSteps P) step claim)
      (Doomed C (fun q ↦ ClaimTrueF (afterRoundS sh (Tq q) step) P claim ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 46).bind' fun product ↦
  (Spec.require
    (Pre := fun h ↦ product.length = 46 + 1 ∧
      Doomed C (fun q ↦ ClaimTrueF (afterRoundS sh (Tq q) step) P claim ∧ R q) h)
    (Post := fun _ h ↦ product.length = 47 ∧ Doomed C (fun q ↦ (∀ c < 47, product.getD c 0 =
      (GpolyF (Tq q) P claim.point claim.weights).coeff c) ∧ R q) h)
    fun _ hpre hc ↦ ⟨hpre.1, Doomed.mono hpre.2 fun q ⟨hG, hR⟩ ↦
      ⟨product_checkF hsh (Tq q) step P claim hshape product hG hc, hR⟩⟩).bind' fun _ ↦
  if hlen : product.length = 47 then
    ((sepSpec (T' := 0) hst hcard _).mono (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl).bind' fun _ ↦
    (doomE2SampleSpec (εmax := εS) (T := 0) hst hcard _
      (fun s q ↦ polyEvalF product s = (GpolyF (Tq q) P claim.point claim.weights).eval s ∧ R q)
      (errG gC46 46) (fun q hq ↦ by
        by_cases hR : R q
        · exact (avgE_mono fun s ↦ indE_mono fun hs ↦ ⟨hs.1, hs.2.1⟩).trans
            (s_escapeG (by norm_num) hlen (natDegree_GpolyF _ _ _ _) fun h ↦ hq ⟨h, hR⟩)
        · exact (avgE_mono fun s ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) errG_c46).bind'
      fun s ↦
    ((packGNSpec (T := 0) hst hcard R
      (EqFamilyF.mono (FPF_eqFamily P s claim.weights Tq claim.point hshape.2.1) (by norm_num : 2 ≤ 3))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point [] (polyEvalF product s) rfl).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨by
        rw [hv, FPF_nil], hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
    if hres : res.2.length = P + 1 then
      ((sumcheckGSpec (T := 0) hst hcard R
        (FXF_plainFamily P s claim.weights Tq res.2 1) (count := 4) (by norm_num)
        (by norm_num) (g := gC3) (by norm_num) errG_c3 11 [] res.1 (by simp)).mono
        (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, FXF_nil, List.nil_append, FPF_full _ _ _ _ _ _ hshape.2.1 hres, one_mul], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res2 ↦
      if hres2 : res2.1.length = 11 then
        (tailSpecE2N hst hcard R Tq P claim hshape s res.2 hres res2 hres2 hβ).mono
          (fun _ (hd : res2.1.length = 11 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
            ⟨by rw [hv, List.nil_append, FXF_full _ _ _ _ _ _ _ hres2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hres2 h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **The normalized layers at a shape at `E2`, from depth `d`** (the twin of `layersSpecE2`): lead `0`;
each layer's groups `(46, 6)`, `(3, 2)`, `(2, 2)` at one candidate, the last one's follower lead `T`. -/
noncomputable def layersSpecE2N {sh : LeanVM.Protocol.KeccakGkr.Shape} (hsh : sh.Ok) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (Iq : β → ℕ → ℕ → KeccakState) (P : ℕ)
    (hβ : errG gC2 2 + T ≤ εS) :
    (n d : ℕ) → d + n + 1 = sh.depth → (claim : KClaim E2) → ClaimShapeF P claim →
      Spec (keccakLayersE2N sh (sh.logSteps P) (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) d) P claim ∧ R q))
        (fun c h ↦ ClaimShapeF P c ∧
          Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) sh.depth) P c ∧ R q) h) εS 0 T
  | 0, d, hd, claim, hs =>
    ((layerSpecE2N (T := T) hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      (by rw [Nat.cast_one, one_mul]; exact hβ)).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF hsh P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post := fun c h ↦ ClaimShapeF P c ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS sh P (Iq q) sh.depth) P c ∧ R q) h) c).mono
      (fun _ h' ↦ by rw [show d + 1 = sh.depth by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1, d, hd, claim, hs =>
    ((layerSpecE2N (T := 0) hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      errG_c2).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF hsh P (Iq q) (by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc : ClaimShapeF P c then
      (layersSpecE2N hsh hst hcard R Iq P hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.KPack

end ScopeLvm6KPackLayer

section ScopeLvmQTypedGuard
-- New for lvm2 (roll 8 = B1, B1-IX): the B program's one-pass builder, the typed static guard and its facts, generic
-- in the configuration (split out of `LvmQTypedInst` so that `P8`'s instance, `LvmQTypedInst8`, does not import
-- `P20`'s closed constants: every executable initialises the closed constants of the modules it imports).








-- (GOLF2: 16 declarations that `certified` does not use moved verbatim to `LvmE2VWidthsFOff`, outside its import closure.)

-- ===== merged from `LvmFinSegs` (GOLF module merge: `LvmFinSegs.lean` is now a stub importing `LvmQTypedGuard`) =====
section
-- Split out of `LvmFinStatic` (lvm2 roll 8, B1-IX): QL's one-pass program check (`segsOkF`, `segsOkF_eq`), generic
-- in the program, so that the typed path's static guard (`LvmQTypedInst`) reads it without importing the bus
-- program's closed constants.

set_option autoImplicit false

namespace Lvm.Fin

open Lvm Lvm.Loop Lvm.Loop.Build

/-! ## The program check in one pass per block (adapted from WP-16a-QFX's uncommitted
`LvmQAsmFactsFast`): `blockOkAt` recomputes a row's rank (a prefix of the template) per row, quadratic
in the template (6.3 s natively at `P20`); `rowsOkF` advances a pointer, with the block's widths
computed once. -/

/-- A block's rows from the pointer `c` on (the pointer advanced past each row). -/
def rowsOkF (dims : List Nat) (tw : Ty → Nat) : Ptr → List Row → Bool
  | _, [] => true
  | c, r :: rs => rowOkC c.at dims tw r && rowsOkF dims tw (c.adv [.row r]) rs

/-- The widths `k`, `e` as a function of the memory (built inside the per-row check: the compiler
must not re-evaluate `B.tw` per operand). -/
def twKE (k e : Nat) : Ty → Nat
  | .K => k
  | .E => e

/-- A block's rows with the widths passed as numbers (evaluated once, at the call). -/
def rowsOkKE (dims : List Nat) (k e : Nat) : Ptr → List Row → Bool
  | _, [] => true
  | c, r :: rs => rowOkC c.at dims (twKE k e) r && rowsOkKE dims k e (c.adv [.row r]) rs

theorem rowsOkKE_eq (dims : List Nat) (k e : Nat) : ∀ (c : Ptr) (rs : List Row),
    rowsOkKE dims k e c rs = rowsOkF dims (twKE k e) c rs
  | _, [] => rfl
  | c, r :: rs => by rw [rowsOkKE, rowsOkF, rowsOkKE_eq dims k e _ rs]

theorem twKE_tw (B : Block) : twKE (B.tw .K) (B.tw .E) = B.tw := by
  funext τ; cases τ <;> rfl

/-- `blockOkAt` in one pass. -/
def blockOkF (p : Ptr) (B : Block) : Bool := rowsOkKE B.dims (B.tw .K) (B.tw .E) p B.tpl

/-- `segsOk` with `blockOkF`. -/
def segsOkF : Ptr → List Seg → Bool
  | _, [] => true
  | p, .row r :: δ => rowOkC p.at [] (fun _ => 0) r && segsOkF (p.adv [.row r]) δ
  | p, .blk B :: δ => blockOkF p B && segsOkF (p.adv [.blk B]) δ

theorem adv_row_at (c : Ptr) (r : Row) (τ : Ty) : (c.adv [.row r]).at τ = c.at τ + r.w τ := by
  cases τ <;> simp [Ptr.adv, Ptr.at, segsW, Seg.w]

theorem rowsOkF_eq (dims : List Nat) (tw : Ty → Nat) : ∀ (c : Ptr) (rs : List Row),
    rowsOkF dims tw c rs = (List.range rs.length).all fun t =>
      rowOkC (fun τ => c.at τ + ((rs.take t).map (Row.w τ)).sum) dims tw (rs.getD t default)
  | c, [] => by simp [rowsOkF]
  | c, r :: rs => by
    rw [rowsOkF, rowsOkF_eq dims tw _ rs, List.length_cons, List.range_succ_eq_map, List.all_cons,
      List.all_map]
    have h0 : (fun τ => c.at τ + (((r :: rs).take 0).map (Row.w τ)).sum) = c.at := by
      funext τ; simp
    have h1 : ∀ t, (fun τ => c.at τ + (((r :: rs).take (t + 1)).map (Row.w τ)).sum) =
        fun τ => (c.adv [.row r]).at τ + ((rs.take t).map (Row.w τ)).sum := fun t => by
      funext τ; rw [adv_row_at]; simp [Nat.add_assoc]
    simp only [h0, List.getD_cons_zero, Function.comp_def, h1, List.getD_cons_succ]

theorem blockOkF_eq (p : Ptr) (B : Block) : blockOkF p B = blockOkAt p B := by
  rw [blockOkF, rowsOkKE_eq, twKE_tw, rowsOkF_eq]; rfl

theorem segsOkF_eq : ∀ (p : Ptr) (δ : List Seg), segsOkF p δ = segsOk p δ
  | _, [] => rfl
  | p, .row r :: δ => by rw [segsOkF, segsOk, segsOkF_eq _ δ]
  | p, .blk B :: δ => by rw [segsOkF, segsOk, segsOkF_eq _ δ, blockOkF_eq]

end Lvm.Fin
end
-- ===== end of `LvmFinSegs` =====

-- ===== merged from `LvmQTypedSCache` (GOLF module merge: `LvmQTypedSCache.lean` is now a stub importing `LvmQTypedGuard`) =====
section
-- New for lvm2 (roll 8 = B1, B1-IX-S): the typed V_S's start-up. `Φ_Q`'s entries tabulated once (`EntTab`), read
-- by the class derivation and by the class check: one enumeration instead of two.

/-!
# One table of the entries

`EntTab.of G`: every row's entries at every iteration (`FLF`'s), as arrays: `rows[b][t][jf]`, `aux[k][r][j]`.
`EntTab.get`: a lookup, else the entries (`EntTab.get_of`: it *is* the entry function, at every row and
iteration). The derivation (`deriveTermsG`) and the check (`checkTermsGA`) both read it.
-/

set_option autoImplicit false

namespace Lvm.Typed.K

open Lvm.Loop

/-- A function of three indices tabulated on `i < n`, `j < m i`, `l < k i j`. -/
def tab3 {α : Type} (n : ℕ) (m : ℕ → ℕ) (k : ℕ → ℕ → ℕ) (f : ℕ → ℕ → ℕ → α) : Array (Array (Array α)) :=
  (Array.range n).map fun i ↦ (Array.range (m i)).map fun j ↦ (Array.range (k i j)).map fun l ↦ f i j l

/-- A lookup in a three-index table, else `d ()`. -/
def look3 {α : Type} (A : Array (Array (Array α))) (i j l : ℕ) (d : Unit → α) : α :=
  match (A[i]?.bind (·[j]?)).bind (·[l]?) with
  | some x => x
  | none => d ()

/-- **Every row's entries at every iteration**, as arrays. -/
structure EntTab where
  /-- `rows[b][t][jf]`: template row `t` of block `b`. -/
  rows : Array (Array (Array (Array Ent)))
  /-- `aux[k][r][j]`: row `r` of auxiliary block `k`. -/
  aux : Array (Array (Array (Array Ent)))

/-- **The table of `FLF`'s entries.** -/
def EntTab.of (G : FLF) : EntTab :=
  ⟨tab3 G.F.qb.size (fun b ↦ (G.F.tpls.getD b #[]).size) (fun b t ↦ 2 ^ G.F.srcL (.row b t))
      (fun b t jf ↦ (G.srcEnts (.row b t) jf).toArray),
    tab3 G.F.lay.aux.length (fun k ↦ (G.F.lay.aux.getD k default).rows.length) (fun k r ↦ 2 ^ G.F.srcL (.aux k r))
      (fun k r j ↦ (G.srcEnts (.aux k r) j).toArray)⟩

/-- A row's entries at an iteration, from the table (else computed). -/
def EntTab.get (E : EntTab) (G : FLF) : TSrc → ℕ → Array Ent
  | .row b t, jf => look3 E.rows b t jf fun _ ↦ (G.srcEnts (.row b t) jf).toArray
  | .aux k r, j => look3 E.aux k r j fun _ ↦ (G.srcEnts (.aux k r) j).toArray

/-- **The terms and their check on one table** (`G = FLF.ofLay Q lay`): `(terms, check)`. -/
def termsChecked (G : FLF) : Array CTerm × Bool :=
  let ea := (EntTab.of G).get G
  let ts := deriveTermsG ea G.F
  (ts, checkTermsGA ea CTerm.atF ts)

end Lvm.Typed.K
end
-- ===== end of `LvmQTypedSCache` =====

/-!
# The typed static guard, generic in the configuration

The B program's one-pass builder (`qprogBF`, V-PERF's phases 4–7 with `wireGadgetF`), the mini-bus read tables' fit
(`mbFitB`, `mbFitBF`), the typed static guard (`staticOkTC`, `staticOkTS`, `staticOkTOf`) and the facts it gives
(`StaticFactsT`, `staticFactsTC`/`TS`/`TOf`), the cache of a term array (`cacheOfTerms`). The instances are
`LvmQTypedInst` (`P20`, the badge's) and `LvmQTypedInst8` (`P8`); this module has no closed constants of either.
-/

set_option autoImplicit false

namespace Lvm.QTyped

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm Lvm.Typed
open Lvm.M3 (Tab pushLeavesR)

/-! ## The B program's segments in one pass (V-PERF's phases 4–7) -/

section
open Lvm.Har Lvm.Loop.QRing Lvm.Q1

/-- QW's `wireGadget` with V-PERF's `loopF` (its text otherwise; B1-IX-S: `loop`'s ranks are quadratic in its
template, and the wiring's glue templates are long: 3.7 s of the builder's 4.5 s at P20 [measured]). -/
def wireGadgetF (P qw : Nat) (cv : Nat → Cell) (mb sb : List Cell) (b : Cell) (zE : Nat) : BM Lvm.Q1.WireOut :=
  let w := P + 5
  let D := Nat.log2 (2 * w - 1)
  let G := Lvm.Q1.preW P (fun j => gkS (cv j)) (mb.map gkS) (sb.map gkS) (gkS b) 0
  VF.loopF [] (tplOf G.2) >>= fun pre =>
  scGadget D 2 qw .plain (G.1.target.gkCell pre) >>= fun sc =>
  let σ := (List.range w).map fun i => sc.cell 2 i
  let H := Lvm.Q1.postW P (qw + 15 * w) (fun j => gkS (cv j)) (mb.map gkS) (σ.map gkS)
    (G.1.lt.map (Src.gkOut pre)) (G.1.z.gkOut pre) (G.1.one.gkOut pre) (gkS (sc.cell 5 (w - 1))) (gkS b) 0
  VF.loopF [] (tplOf H.2) >>= fun post =>
  scGadget 1 2 (qw + 15 * w + 3) .plain (H.1.gkCell post) >>= fun sl =>
  let τ := (List.range 2).map fun i => sl.cell 2 i
  VF.loopF [] (tplOf (Lvm.Q1.slotW (qw + 15 * w + 33) (G.1.om.map (Src.gkOut pre)) (τ.map gkS) (G.1.z.gkOut pre)
    (G.1.one.gkOut pre) (gkS (sl.cell 5 1)) (gkS b) 0).2) >>= fun _ =>
  ringG (qw + 15 * w + 225) (qw + 15 * w + 33) zE >>= fun rg =>
  pure ⟨σ, H.1.gkCell post, τ, rg⟩

/-- V-PERF's `phases47F` with `wireGadgetF`. -/
def phases47S (C : QCfg) : BM Lvm.Har.P47Out := do
  let g := kc (pbB C)
  let p := C.p
  let r ← Lvm.Har.loadEs (QAsm.clog2 p.logN) (Lvm.Har.aLane p 0) 9
  let v ← Lvm.Har.loadEs 5 (Lvm.Har.aLane p 1) 3
  let tp ← VF.tapeGadgetF (p.logN - 5) (Lvm.Har.aLane p 2) (fun i => r.cell 0 i) (fun l => v.cell 0 l) g
  let z ← const .E 0 (kc 0)
  let one ← const .E 1 (kc 0)
  let mb ← Lvm.Har.borrow ((sigIn C).bn + 2) one.n p.logN
  let wo ← wireGadgetF (p.logN - 5) (Lvm.Har.aLane p 3) tp.cv mb (Lvm.Har.sbCells C) g z.n
  let rk ← Lvm.Har.loadEs (QAsm.clog2 p.ksLog) (Lvm.Har.aLane p 4) 9
  let vk ← Lvm.Har.loadEs 5 (Lvm.Har.aLane p 5) 3
  let kko ← VF.gkrGadgetF (p.ksLog - 4) (Lvm.Har.aLane p 6) (fun i => rk.cell 0 i) (fun l => vk.cell 0 l) g
  Lvm.Q1.ksLinkGadget p (QAsm.clog2 p.ksLog) (Lvm.Har.aLane p 7) g
  pure ⟨(List.range p.logN).map (r.cell 0), (List.range 25).map (v.cell 0), tp, mb, wo,
    (List.range p.ksLog).map (rk.cell 0), (List.range 25).map (vk.cell 0), kko⟩

end

/-- The B program's segments with V-PERF's linear-time phases 4–7 (`wireGadgetF`: B1-IX-S). -/
def qprogBF (C : QCfg) (T : TData) : BM Unit := do
  Lvm.QLink.qlink C.p (lay C)
  let _ ← Lvm.QSig.qsig (sigIn C)
  phases47S C >>= qarithB C T

/-! ## The layout's fit of the mini-bus's read tables -/

/-- **`MbFit`, decided** on a word map `wk` of `K` cells (`C_main` words). -/
def mbFitBW (C : QCfg) (wk : Nat → Nat) : Bool :=
  let Q := qlinkProg C
  (capReadRows Q).all fun x =>
    (List.range (2 ^ (Q.blk x.1).lsize)).all fun jf =>
      wk (adrCell Q x.1 x.2 jf) == wk (adrCell Q x.1 x.2 0) + jf &&
        wk (resCell Q x.1 x.2 jf) == wk (resCell Q x.1 x.2 0) + jf

/-- **`MbFit`, decided** on the layout's words (`C_main` words from `T`'s offset). -/
def mbFitB (C : QCfg) (lay : Typed.Lay) : Bool := mbFitBW C fun n => (layout0 C.p).t + lay.wordK n

/-- `mbFitB` on the layout's array caches (B1-IX-S: `K.FL.wordK`'s owner is a binary search, `Lay.wordK`'s a scan of
the blocks; `mbFitBF_eq` on a checked layout). -/
def mbFitBF (C : QCfg) (Q : Program) (lay : Typed.Lay) : Bool :=
  let t := (layout0 C.p).t
  let F := K.FL.ofLay Q lay
  mbFitBW C fun n => t + F.wordK n

theorem mbFitBF_eq (C : QCfg) (Q : Program) (lay : Typed.Lay) (hlay : lay.Ok Q) : mbFitBF C Q lay = mbFitB C lay := by
  unfold mbFitBF mbFitB
  simp only [K.fl_wordK Q lay hlay]

theorem mbFit_of (C : QCfg) (lay : Typed.Lay) (h : mbFitB C lay = true) :
    MbFit C fun n => (layout0 C.p).t + lay.wordK n := by
  intro x hx jf hjf
  simp only [mbFitB, mbFitBW, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact h x hx jf hjf

/-! ## The static guard -/

/-- **The facts the typed guard gives**, in their consumers' forms. -/
structure StaticFactsT (C : QCfg) (T : TData) (F : TFrz) (Q : Program) (lay : Typed.Lay) (c : PhiCache)
    (N : TypedV.TNat) : Prop where
  /-- `typed_sound`'s `hwf`. -/
  wf : Q.wf = true
  /-- `typed_sound`'s `hlay`, `PhiQC_eq`'s `hlay`. -/
  hlay : lay.Ok Q
  /-- `PhiQC_eq`'s `hc`. -/
  cache : c.okB Q lay = true
  /-- V_S's region check (B1-V's closed forms). -/
  regs : N.okB C.p.nuMain C.p.nuRec = true
  /-- V_S's regions are the layout's (`TNat.layOk`, `layOkN_eq`; `src?_inst`). -/
  hlayOk : layOkN N lay = true
  /-- The record is the mini-bus's. -/
  mini : TypedV.fitsMiniB C.p N.mbT = true
  /-- The layout places the read tables' cells consecutively (`MbFit`). -/
  mbFit : MbFit C fun n => (layout0 C.p).t + lay.wordK n
  /-- The frozen read words are the layout's. -/
  mbW : ∀ e ∈ F.mbW, e.2 = (layout0 C.p).t + lay.wordK e.1
  /-- **QLT's cells are the layout's constants** (`typed_sound`'s `Inputs` on QLT, L-D's `NodeSound`). -/
  cst : lay.cst = qltCst C
  /-- `typed_sound`'s `hinj` (`g`-injectivity below the cell bound). -/
  inj : GInj (max (Q.cells .K) (Q.cells .E))
  /-- lvm2 E2F: no `E2` row (the old typed path's `holds_of_wiring`). -/
  noE2 : Typed.NoE2 Q

/-! ## The cache of a term array -/

/-- The cache of a term array (`cacheW`'s form, compiled by the fast `K.compileTF`, which is `K.compileT`:
`K.compileTF_eq`; CTF). -/
def cacheOfTerms (ts : Array CTerm) : PhiCache := ⟨ts.toList, K.compileTF ts⟩

end Lvm.QTyped

end ScopeLvmQTypedGuard
