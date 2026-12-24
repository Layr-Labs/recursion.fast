import LvmSchedule
import PackedBundle0037
import PackedBundle0063
import PackedBundle0063Part1
import LvmKeccakSpec

section ScopeLvmDecideV0






-- ===== merged from `LvmDecideM3` (GOLF module merge: `LvmDecideM3.lean` is now a stub importing `LvmDecideV0`) =====
section

/-!
# The decision `F`: the interface to the M3 instance (bus, tables, links, layout, LoopIR)

`F` (`LvmDecide`) runs the protocol pieces whose shape BLUEPRINT §4 fixes and leanVM implements
(sumchecks, the two Keccak GKRs, ring switching, the bus GKR, the table sumcheck, the WHIR
openings). What the arithmetisation decides is behind this interface, `M3`, filled by the
packages that own it:

* `chBlock`, `ksBlock`: where the two Keccak tables' 64-slot blocks sit in `C_main` (BLUEPRINT
  §11 A7; WP-14's layout);
* `busFinal`: the bus leaf decomposition (WP-9): from the bus challenges, the GKR point and the
  three trees' values there, and the leaf-decomposition scalars, the check, the column claims,
  each table's form per side and the three sides' totals (leanVM `verifyBusBalance`'s pure part,
  `LeanVmVerifier.lean:1237-1305`);
* `tables`, `tableClaims`: the tables of the table sumcheck and the column claims their
  evaluations make on the commitments (WP-9: every column, fixed ones too, is an evaluation the
  prover sends, leanVM's derived columns; the committed ones become claims);
* `fixVals`, `fixSent`, `pubCheck` (A23, BLUEPRINT §12): the fixed columns `fixCols` (every fixed
  column but `PUB`'s value column) are not checked one by one: their sent evaluations are batched
  into the accumulator (`fixSent`, `κ`), whose folded claim `V` checks with one sweep of their
  closed forms (`fixVals`, `PhiC`); `PUB`'s value column is checked against the header
  (`pubCheck`);
* `chShiftTarget`, `chSc2Target`, `chLink`, `ksShiftTarget`, `ksLink`: the `CH` and `KS` links
  (WP-8, BLUEPRINT §11 A17);
* `ksOutputClaims`: the openings of `KS`'s 25 output lanes (A6, A7).

**The instance** (INT-2, frozen): `M3.real p tabs` (`LvmDecideM3Real`), WP-9's bus and tables on
the layout and links of `M3.ofParts` (`LvmDecideV0`). `V_S` is `VS p (M3.real p tabs)`
(`LvmVerifierS`). The concrete parts of `F` (Keccak GKRs, ring switching, WHIR, the `CH` boundary
claims) are not behind the interface.
-/

set_option autoImplicit false

namespace Lvm

/-- **An accumulator** (A23, BLUEPRINT §12.2): the claim `Φ̃(pt) = y` on the fixed multilinear `Φ`
in `accVars` variables (`pt` = the table point's `tableRounds` coordinates, then `κ`). -/
structure Acc where
  /-- The point (`accVars` coordinates). -/
  pt : List FE
  /-- The claimed value. -/
  y : FE
  deriving Inhabited

/-- The public values `F` has: the arguments `vk`, `c`, and the header in the stream (the seed
query). Digests are four lanes; `σ_leaf` is its 597 lanes (`idx`, 133 chain values, 16
siblings). The child-header checks of the circuit (A2, A3: `vk' = vk`, the statement equation,
`b' = 0 ⇒ c_L' = 0 ∧ σ_leaf' = 0`, `b' = 1 ⇒ σ_leaf' = σ_leaf`) read them. -/
structure Pub where
  /-- The public key (`V`'s argument). -/
  vk : List FK
  /-- The statement (`V`'s argument). -/
  c : List FK
  /-- The flag (0 leaf, 1 node): the gate of the circuit's assertions. -/
  b : Nat
  /-- The left child's statement. -/
  cL : List FK
  /-- The chain start's four lanes. -/
  s : List FK
  /-- The chain length. -/
  n : Nat
  /-- The chain end's four lanes. -/
  h : List FK
  /-- `σ_leaf`'s 597 lanes. -/
  sigLeaf : List FK
  /-- The incoming accumulator `acc_in` (A23; header bytes `[4928, 5984)`). -/
  accIn : Acc
  deriving Inhabited

/-- The header lanes of `PUB` (A23): 747 = 615 + 132 (`accVars = 43`, B1). -/
def pubLanes : Nat := 615 + 3 * (accVars + 1)

theorem pubLanes_eq : pubLanes = 747 := by decide

/-- An `E` scalar's three lanes `c₀, c₁, c₂` (its 24 header bytes). -/
def FE.lanes (e : FE) : List FK := [e.c₀, e.c₁, e.c₂]

/-- **The header's lanes from byte 8** (`PUB`'s values, BLUEPRINT A19, A23): `b`, `vk`, `c_L`, `s`,
`n`, `h`, `σ_leaf` (615 lanes), then `acc_in`'s `pt` and `y` (87 lanes, three per scalar). -/
def Pub.hdrLanes (P : Pub) : List FK :=
  [⟨P.b.toUInt64⟩] ++ P.vk ++ P.cL ++ P.s ++ [⟨P.n.toUInt64⟩] ++ P.h ++ P.sigLeaf ++
    (P.accIn.pt ++ [P.accIn.y]).flatMap FE.lanes

/-- The bus phase's values for the leaf decomposition. -/
structure BusIn where
  /-- The tuple-batching challenges (`busBits`). -/
  alphas : List FE
  /-- The fingerprint shift. -/
  beta : FE
  /-- The count tree's root. -/
  countRoot : FE
  /-- The GKR point. -/
  point : List FE
  /-- The push, pull and count trees' values at the point. -/
  values : List FE
  /-- The leaf-decomposition scalars. -/
  leafdec : List FE
  /-- The header's public values. -/
  pub : Pub

/-- What the leaf decomposition gives (leanVM `BusResult`). -/
structure BusOut where
  /-- The decomposition's check. -/
  ok : Bool
  /-- Column claims on the commitments. -/
  claims : List (Com × BlockClaim)
  /-- Each table's form per side (push, pull, count). -/
  forms : List (List Form)
  /-- The three sides' totals. -/
  totals : List FE

/-- The `CH` link phase's values (WP-0's [model]: `ρ, λ, ζ`, the shift sumcheck, the 64 slices of
`in`, a ring switch, a two-round sumcheck, the 64 slices of `Y`, a ring switch, 5 lane
challenges). A ring switch is its target and its Frobenius coefficients (`ringCoefficients`);
the claim it makes is the link's to place. -/
structure ChLinkIn where
  /-- `ρ, λ, ζ`: `logN + 9` challenges. -/
  chal : List FE
  /-- The shift sumcheck's point and final claim. -/
  shift : List FE × FE
  /-- The 64 slices of `in`. -/
  inSlices : List FE
  /-- The first ring switch: target and coefficients. -/
  ringIn : FE × List FE
  /-- The two-round sumcheck's point and final claim. -/
  sc2 : List FE × FE
  /-- The 64 slices of `Y`. -/
  ySlices : List FE
  /-- The second ring switch. -/
  ringY : FE × List FE
  /-- The constant-lane challenges. -/
  constLanes : List FE
  /-- The `CH` GKR's instance point. -/
  inst : List FE
  /-- The 25 output lanes sent before the GKR. -/
  lanesOut : List FE
  /-- The header's public values. -/
  pub : Pub

/-- The `KS` link phase's values (WP-0's [model]). -/
structure KsLinkIn where
  /-- `ρ, λ`: `ksLog + 5` challenges. -/
  chal : List FE
  /-- The shift sumcheck's point and final claim. -/
  shift : List FE × FE
  /-- The four scalars `Y^l(ρ'), in^l(ρ), M^l, X^l`. -/
  vals : List FE
  /-- The `KS` GKR's instance point. -/
  inst : List FE
  /-- The header's public values. -/
  pub : Pub

/-- **The M3 instance as `F` sees it.** -/
structure M3 where
  /-- `CH`'s 64-slot block in `C_main` (`logN + 6` variables; slot `s` = the high 6 bits). -/
  chBlock : Placement
  /-- `KS`'s 64-slot block in `C_main` (`ksLog + 6` variables). -/
  ksBlock : Placement
  /-- The first of `CH`'s four `Y` slots (`in` is slots 0–24, `mid` 25–49); 4-aligned. -/
  chYSlot : Nat
  /-- The bus leaf decomposition. -/
  busFinal : BusIn → BusOut
  /-- The tables of the table sumcheck (their widths sum to `Params.tableEvals`); the public values
  may enter fixed columns' closed forms (WP-9b's PUB array), not the tables' shapes. -/
  tables : Pub → List TableSpec
  /-- The column claims of the tables' evaluations (each table's point and values). -/
  tableClaims : Pub → List (List FE × List FE) → List (Com × BlockClaim)
  /-- **The fixed columns' closed forms** (A23): at a point `p ∈ E^tableRounds`, the extension of
  each column of `fixCols` (table order, then column order; every fixed column but `PUB`'s value
  column) at `p.take τ` of its table. `Φ`'s columns: `PhiC` dots them with `eq(κ, ·)`. -/
  fixVals : Pub → List FE → List FE
  /-- The sent evaluations of `fixCols`, in `fixVals`' order, from the tables' evaluations. -/
  fixSent : Pub → List (List FE × List FE) → List FE
  /-- The check of `PUB`'s value-column evaluation against the header lanes (`pubEval`). -/
  pubCheck : Pub → List (List FE × List FE) → Bool
  /-- The shift sumcheck's claim from `ρ, λ, ζ`. -/
  chShiftTarget : List FE → FE
  /-- The two-round sumcheck's claim from `ρ, λ, ζ`, the shift sumcheck and the `in` slices. -/
  chSc2Target : List FE → List FE × FE → List FE → FE
  /-- The `CH` link's final checks and claims. -/
  chLink : ChLinkIn → Bool × List (Com × BlockClaim)
  /-- The openings of `KS`'s 25 output lanes at the instance point. -/
  ksOutputClaims : List FE → List FE → List (Com × BlockClaim)
  /-- The `KS` shift sumcheck's claim from `ρ, λ`. -/
  ksShiftTarget : List FE → FE
  /-- The `KS` link's final checks and claims. -/
  ksLink : KsLinkIn → Bool × List (Com × BlockClaim)

end Lvm
end
-- ===== end of `LvmDecideM3` =====

/-!
# The decision `F`: the layout and the links of the M3 instance (`M3.ofParts`)

The layout and the `CH`/`KS` links of WP-15a's protocol (`docs/lvm/stages/WP-15a.md`), normative
since WP-8 proved them (BLUEPRINT §11 A17). `M3.ofParts p bus tables claims check` is the M3
instance with these and the given bus and table parts; the instance of `V_S` is
`M3.real p tabs = M3.ofParts p (busFinalR …) …` (`LvmDecideM3Real`, WP-9, INT-2). The earlier
null instance `M3.v0` (no flush, no table constraint) is gone (INT-2).

**Layout** (offsets in `K` words; `layout0`).
* `P20` (`ν_main = logN + 6`): `CH` block at 0 (`in` slots 0–24, `mid` 25–49, `Y` lanes 0–3 at
  slots 52–55, a 4-aligned subcube); `KS` block at `50 · 2^logN` (`CH` slots 50–51; `KS` `in`
  0–24, `mid` 25–49, `Y` lanes 0–13 at `KS` slots 50–63); `KS` `Y` lanes `14 + c` at
  `56 · 2^logN + c · 2^ksLog`; `X_l` at `56 · 2^logN + 2^(ksLog+4) + l · 2^recRowsLog`.
* `P8` (larger `C_main`): `KS` block at 0, `CH` block at `2^(ksLog+6)`, `KS` `Y` lanes 14–24 at
  `2^(ksLog+7) + c · 2^ksLog`, `X_l` at `2^(ksLog+7) + 2^(ksLog+4) + l · 2^recRowsLog`.
* M′ (lvm2 roll 11, `S2GM`): no `C_rec`; its old content is `C_main`'s stream block `S` (`layout0`'s `s`): column
  `c` at `S + c · 2^recRowsLog`: `M_l` (`l < 17`) columns 0–16, `σ'` column 17.

**`CH` link** (`chal = ρ (logN) ‖ λ (3) ‖ ζ (6)`; `ω(l, p) = eq(λ, l) · eq(ζ, p)`, `l < 8`,
`p < 64`). `Pad43` sends bit `q` of `Y` lane `m` to bit `q + 8` of `in` lane `m` (`q ≤ 55`) or bit
`q − 56` of lane `m + 1`: `W(m, q) = ω(m, q + 8)` or `ω(m + 1, q − 56)`; the constant bits are
`C = Σ_{p<8} ω(0, p) bit_p(0x43) + ω(4, 8)`. One sumcheck over the row `k` of
`S(ρ, k) g(k) + Eq'(ρ, k) h_Y(k)` with claim `C (1 + eq(ρ, 1^logN))`, where
`S(ρ, k) = Σ_{i ≤ N−2} eq(ρ, i) [k = i + 1]` (the non-cyclic shift, `shiftEval`) and
`Eq'(ρ, k) = eq(ρ, k) + eq(ρ, 1^n) eq(1^n, k)` (row `N − 1` masked). Its final `f₁` at `ρ'`
becomes, with the 64 `in` slices at `(ρ', λ, 0, 0, 0)`, the claim
`f₁ + S(ρ, ρ') Σ_p eq(ζ, p) inS_p` of a two-round sumcheck over the `Y` lane `m`, ending at `μ`
with `f₂ = Eq'(ρ, ρ') Σ_q W̃(μ, q) yS_q`, the `Y` slices at `(ρ', μ, 1, 0, 1, 1)` (slot `52 + m`).
Claims: the two ring switches at those points, and the constant lanes `in_l = c_l`
(`l = 8 … 24`; `c_16 = 0x80 << 56`) at `(ρ', slot l)`.

**`KS` link** (`kchal = ρ (ksLog) ‖ λ (5)`; `ω_l = eq(λ, l)`). For every row,
`in_i[l] = cont_i Y_{i−1}[l] + [l < 17] Msg_l[i]` (`cont_0 = 0`). One sumcheck with claim `0` of
`Sc(ρ, k) Y_ω(k) + eq(ρ, k) (in_ω(k) + Msg_ω(k))`, `Sc(ρ, k) = eq(ρ, k + 1) cont_{k+1}`,
`Msg_l[k] = M_l[k]` below the split `S = ksSplit p` and `X_l[k − S]` from it (`X`: 17 columns of
`2^xl` rows, `xl = ksXLog p`); the rows from `S` are the subcube with coordinates `xl … ksLog − 1` all one,
selector `sel(x) = Π_{j ≥ xl} x_j`. At `ρ'` the four scalars `Y_ω, in_ω, M_ω, X_ω` and the check
`f = Sc(ρ, ρ') Y_ω + eq(ρ, ρ')(in_ω + M_ω + sel(ρ') X_ω)`, `M_ω` the claim on `M`'s rows below `S`
(KS14, `ksLog ≤ recRowsLog`, `P20`: `M_l`'s extension at `ρ'` plus `sel(ρ')` times its top `2^xl` rows' at
`ρ'_{<xl}`; lvm2 CR-K) or, in v1's layout (`ksLog = recRowsLog + 1`, `P8`: `S = 2^recRowsLog`, `sel = ρ'_r`),
`M_l(ρ'_lo)` scaled by `1 + ρ'_r` in the check. `cont` is 1 on the trace rows `1 … B − 1`
(`B = spongeBlocks`) and on rows 1–31 of the WOTS leaf group (`KS` rows from `S`: 399 chain steps, 32 leaf
rows, 16 path rows, `leafStmt`, `nodeStmt`). `Sc(ρ, ρ')` is summed over the `cont` rows from two `eq` tables.
-/

set_option autoImplicit false

namespace Lvm

/-- Offsets in `C_main` (in `K` words) of the fixed blocks (lvm2 FRZ-0's layout). -/
structure Layout0 where
  /-- The digest column `D`'s block (lvm2 S2: `D_l[i]` at `ch + l · 2^logN`, `l < 4`). -/
  ch : Nat
  /-- `KS`'s block. -/
  ks : Nat
  /-- `KS`'s `Y` lanes 14–24. -/
  ksY2 : Nat
  /-- The `X` message columns. -/
  x : Nat
  /-- The first word past the fixed blocks (`free_lo`). -/
  freeLo : Nat
  /-- The typed committed region `T` (lvm2 roll 8, B1: `z`'s committed words, `2^tLog` from here). -/
  t : Nat
  /-- The stream block `S` (lvm2 roll 11, M′: `C_rec`'s old content, `2^nuRec` words: the 17 `KS` message columns
  at `+ l·2^recRowsLog`, `σ'` at `+ 17·2^recRowsLog`). -/
  s : Nat
  deriving DecidableEq, Repr

/-- The fixed blocks' sizes as logs, in the tie order `D`, `KS`, `KSY2`, `X`: `D` is 4 lanes of
`2^logN` rows, `KS` 64 slots of `2^ksLog`, `KSY2` 16 slots of `2^ksLog`, `X` 32 columns of
`2^recRowsLog`; with KS14/KS13 (`ksLog ≤ recRowsLog`, lvm2 CR-G0) `X` is 17 columns of `2^(ksLog − 4)` (the messages of
`KS` rows `≥ 2^ksLog − 2^(ksLog − 4)`) in a `2^(ksLog + 1)` block. -/
def layoutLogs (p : Params) : List Nat :=
  [p.logN + 2, p.ksLog + slotLog, p.ksLog + 4, if p.ksLog ≤ p.recRowsLog then p.ksLog + 1 else p.recRowsLog + 5]

/-- `log₂` of the typed committed region `T` (lvm2 roll 8, B1: B1-K's layout's `comLog`, `2^xVars` words). -/
abbrev tLog : Nat := 20

/-- The offset of block `i` under FRZ-0's rule: the blocks placed largest first from word 0 (ties
in the order of `layoutLogs`), so each is aligned to its size. -/
def layoutOff (logs : List Nat) (i : Nat) : Nat :=
  let s := logs.getD i 0
  ((List.range logs.length).filter fun j =>
    decide (s < logs.getD j 0) || (logs.getD j 0 == s && decide (j < i))).foldl
    (fun acc j => acc + 2 ^ logs.getD j 0) 0

/-- The blocks above `D` (lvm2 roll 8, B1): `T`, `KS`, `KSY2`, `X`. -/
def upperLogs (p : Params) : List Nat := tLog :: (layoutLogs p).tail

/-- **The `S2GM` layout rule** (stages 0–2; lvm2 roll 11, M′, R11-E's rule `S2GM`): `D` at word 0; `T` at `2^22` (the big
shape's `D` extent, so that `T` and the `KS` aliases lie in the small shape's room `[4·2^20, 7·2^20)`,
`TypedV.TNat.okB`); `KS` at `5·2^20`; the stream block `S` (`2^nuRec`) at `KS`'s end rounded up to `2^nuRec`;
`X` = `S + ksSplit` (rows of `S`'s columns); `KSY2` after `σ'` (`S + 17·2^recRowsLog + 2^10`) rounded up to
`2^ksLog`; `free_lo` after `KSY2`'s 11 lanes. At `P20` (KS13): `D` 0, `T` 4,194,304, `KS` 5,242,880, `S` 5,767,168,
`X` 5,774,848, `KSY2` 6,053,888, `free_lo` 6,144,000; at `P8` (KS14): `S` 6,291,456, `X` 6,306,816, `KSY2`
6,586,368, `free_lo` 6,766,592 (`layout0_P20`, `layout0_P8`). -/
def layoutM (p : Params) : Layout0 :=
  let ks := 2 ^ 22 + 2 ^ tLog
  let s := (ks + 2 ^ (p.ksLog + slotLog) + 2 ^ p.nuRec - 1) / 2 ^ p.nuRec * 2 ^ p.nuRec
  let y2 := (s + recStreamCols * 2 ^ p.recRowsLog + 2 ^ 10 + 2 ^ p.ksLog - 1) / 2 ^ p.ksLog * 2 ^ p.ksLog
  ⟨0, ks, y2, s + ksSplit p, y2 + 11 * 2 ^ p.ksLog, 2 ^ 22, s⟩

/-- **The layout of stage `S2GU`** (lvm2 U-TAPE, Lean stage `3`: `KS` merged into the tape, no `KS` block, no `KSY2`):
`D` at word 0, `T` at `2^22`, the stream block `S` (`2^nuRec`) at `T`'s end, `X = S + ksSplit`, the **`Y` block**
(`KS13`'s 25 `Y` lanes, lane `l` at `+ l·2^ksLog`, in a `2^(ksLog + 5)` block) at `S`'s end, `free_lo` after its 25
lanes. The field `ks` holds the `Y` block (there is no `KS` block) and `ksY2` its lane 14 (`Y` lanes 14–24 at
`ksY2 + c·2^ksLog`, as the field's name says). At `P20U`: `S` 5,242,880, `X` 5,250,560, `Y` 5,767,168, `free_lo`
5,971,968 (`LvmLayout`'s `sOffU20` …). -/
def layoutU (p : Params) : Layout0 :=
  let s := 2 ^ 22 + 2 ^ tLog
  let y := s + 2 ^ p.nuRec
  ⟨0, y, y + 14 * 2 ^ p.ksLog, s + ksSplit p, y + lanes * 2 ^ p.ksLog, 2 ^ 22, s⟩

/-- **The layout of a parameter set**: `S2GU`'s (`layoutU`) at stage `3`, the `S2GM` rule (`layoutM`) otherwise. -/
def layout0 (p : Params) : Layout0 := if p.stage = 3 then layoutU p else layoutM p

/-- **The stream block's column `c`** (M′: `C_rec`'s old column `c`): `S + c·2^recRowsLog`. -/
def sCol (p : Params) (c : Nat) : Nat := (layout0 p).s + c * 2 ^ p.recRowsLog

/-- **`X_l`** (M′): rows `ksSplit …` of the stream block's column `l`, `(layout0 p).x + l·2^recRowsLog`. -/
def xCol (p : Params) (l : Nat) : Nat := (layout0 p).x + l * 2 ^ p.recRowsLog

/-- The rule's layout at `P20` is the shared one (`LvmLayout`, generated from `params.py`). -/
theorem layout0_P20 : layout0 P20 =
    ⟨CMain.dOff20, CMain.ksOff20, CMain.ksY2Off20, CMain.xOff20, CMain.freeLo20, CMain.tOff20, CMain.sOff20⟩ := by
  decide +kernel

/-- The rule's layout at `P8` is the shared one. -/
theorem layout0_P8 :
    layout0 P8 =
      ⟨CMain.dOff8, CMain.ksOff8, CMain.ksY2Off8, CMain.xOff8, CMain.freeLo8, CMain.tOff8, CMain.sOff8⟩ := by
  decide +kernel

/-- **`D`'s block** (lvm2 BLUEPRINT2 §1.1, FRZ-0): `4 · 2^logN` words, lane `l` of row `i` at word
`i + 2^logN · l`; a point on it is the `logN` row coordinates, then the 2 lane bits. -/
def dBlock (p : Params) : Placement := ⟨p.logN + 2, (layout0 p).ch⟩

/-- `eq(x, 1^n)`. -/
def eqOnes (x : List FE) : FE := prodE x

/-- `S(x, y) = Σ_{i ≤ N−2} eq(x, i) eq(y, i + 1)`, little-endian: the carry stops at bit `j`. -/
def shiftEval (x y : List FE) : FE :=
  let n := x.length
  sumE ((List.range n).map fun j =>
    prodE ((List.range j).map fun t => x.getD t 0 * (1 + y.getD t 0)) *
      ((1 + x.getD j 0) * y.getD j 0) *
      prodE ((List.range (n - j - 1)).map fun u =>
        1 + x.getD (j + 1 + u) 0 + y.getD (j + 1 + u) 0))

/-- `Eq'(x, y) = eq(x, y) + eq(x, 1^n) eq(1^n, y)`: `eq` with the last row masked. -/
def eqMasked (x y : List FE) : FE := eqEval x y + eqOnes x * eqOnes y

/-- A claim made of several point claims on one commitment of `nu` variables:
`Σ_j c_j · [block_j's extension at z_j]`, as one weight on the whole cube. -/
def sumClaim (nu : Nat) (parts : List (FE × Placement × List FE)) (value : FE) : BlockClaim :=
  ⟨⟨nu, 0⟩, fun x => sumE (parts.map fun (c, blk, z) =>
    c * blk.eqAbove x * eqEval z (x.take blk.variableCount)), value⟩

/-! ## The `CH` link -/

/-- The split of the `CH` link's challenges: `ρ`, `λ`, `ζ`. -/
def chSplit (p : Params) (chal : List FE) : List FE × List FE × List FE :=
  (chal.take p.logN, (chal.drop p.logN).take 3, chal.drop (p.logN + 3))

/-- `ω(l, p)` as a table: row `l < 8`, column `p < 64`. -/
def omegaCH (lam zeta : List FE) : Array (Array FE) :=
  let eL := eqKernelA lam
  let eZ := eqKernelA zeta
  eL.map fun a => eZ.map (a * ·)

/-- `W(m, q)`, the weight of bit `q` of `Y` lane `m` through `Pad43`. -/
def padWeight (om : Array (Array FE)) (m q : Nat) : FE :=
  if q ≤ 55 then (om.getD m #[]).getD (q + 8) 0 else (om.getD (m + 1) #[]).getD (q - 56) 0

/-- The constant bits of `Pad43`'s lanes 0–7: `0x43` in byte 0, `0x01` in byte 33. -/
def padConst (om : Array (Array FE)) : FE :=
  sumE ((List.range 8).filterMap fun p =>
    if (0x43 : Nat).testBit p then some ((om.getD 0 #[]).getD p 0) else none) +
    (om.getD 4 #[]).getD 8 0

/-- The shift sumcheck's claim `C (1 + eq(ρ, 1^logN))`. -/
def chShiftTarget0 (p : Params) (chal : List FE) : FE :=
  let (rho, lam, zeta) := chSplit p chal
  padConst (omegaCH lam zeta) * (1 + eqOnes rho)

/-- The two-round sumcheck's claim `f₁ + S(ρ, ρ') Σ_p eq(ζ, p) inS_p`. -/
def chSc2Target0 (p : Params) (chal : List FE) (shift : List FE × FE) (inS : List FE) : FE :=
  let (rho, _, zeta) := chSplit p chal
  shift.2 + shiftEval rho shift.1 * dot (eqKernel zeta) inS

/-- The `CH` link's check and claims. -/
def chLink0 (p : Params) (blk : Placement) (ySlot : Nat) (i : ChLinkIn) : Bool × List (Com × BlockClaim) :=
  let (rho, lam, zeta) := chSplit p i.chal
  let om := omegaCH lam zeta
  let rho' := i.shift.1
  let mu := i.sc2.1
  let eMu := eqKernel mu
  let wt (q : Nat) : FE := sumE ((List.range 4).map fun m => eMu.getD m 0 * padWeight om m q)
  let ok := i.sc2.2 == eqMasked rho rho' * sumE ((List.range 64).map fun q => wt q * i.ySlices.getD q 0)
  let inPt := rho' ++ lam ++ [0, 0, 0]
  let yPt := rho' ++ mu ++ selectorPoint (ySlot >>> 2) (slotLog - 2)
  let ring (pt : List FE) (r : FE × List FE) : BlockClaim := ⟨blk, fun x => ringWeight pt x r.2, r.1⟩
  let consts := (List.range 17).map fun j =>
    let l := 8 + j
    BlockClaim.point blk (rho' ++ selectorPoint l slotLog)
      (FE.ofK (if l = 16 then ⟨(0x80 : UInt64) <<< 56⟩ else 0))
  (ok, ([ring inPt i.ringIn, ring yPt i.ringY] ++ consts).map (.main, ·))

/-! ## The `KS` link -/

/-- `KS`'s `Y` lane `l` as a placement (`ksLog` variables, or the block's slot). -/
def ksYPart (p : Params) (L : Layout0) (l : Nat) (pt : List FE) : Placement × List FE :=
  if l < 14 then (⟨p.ksLog + slotLog, L.ks⟩, pt ++ selectorPoint (50 + l) slotLog)
  else (⟨p.ksLog, L.ksY2 + (l - 14) * 2 ^ p.ksLog⟩, pt)

/-- The rows where `cont = 1`: the trace's continuation rows and rows 1–31 of the WOTS leaf (the WOTS group
starts at the split, lvm2 CR-K). -/
def contRows (p : Params) : List Nat :=
  (List.range (spongeBlocks p - 1)).map (· + 1) ++
    (List.range 31).map (ksSplit p + 399 + 1 + ·)

/-- `Sc(ρ, ρ') = Σ_{i : cont_i = 1} eq(ρ, i) eq(ρ', i − 1)`. -/
def contShift (p : Params) (rho rho' : List FE) : FE :=
  let e := eqKernelA rho
  let e' := eqKernelA rho'
  (contRows p).foldl (fun acc i => acc + e.getD i 0 * e'.getD (i - 1) 0) 0

/-- The `KS` link's check and claims in v1's layout (`ksLog = recRowsLog + 1`: `P8`). -/
def ksLinkV1 (p : Params) (i : KsLinkIn) : Bool × List (Com × BlockClaim) :=
  let L := layout0 p
  let rho := i.chal.take p.ksLog
  let om := eqKernel (i.chal.drop p.ksLog)
  let rho' := i.shift.1
  let lo := rho'.take p.recRowsLog
  let xr := rho'.getD p.recRowsLog 0
  let y := i.vals.getD 0 0
  let inv := i.vals.getD 1 0
  let mv := i.vals.getD 2 0
  let xv := i.vals.getD 3 0
  let ok := i.shift.2 == contShift p rho rho' * y + eqEval rho rho' * (inv + (1 + xr) * mv + xr * xv)
  let lanes25 := List.range 25
  let lanes17 := List.range 17
  let yC := sumClaim p.nuMain (lanes25.map fun l =>
    let (b, z) := ksYPart p L l rho'
    (om.getD l 0, b, z)) y
  let inC := sumClaim p.nuMain (lanes25.map fun l =>
    (om.getD l 0, (⟨p.ksLog + slotLog, L.ks⟩ : Placement), rho' ++ selectorPoint l slotLog)) inv
  let mC := sumClaim p.nuMain (lanes17.map fun l =>
    (om.getD l 0, (⟨p.recRowsLog, L.s + l * 2 ^ p.recRowsLog⟩ : Placement), lo)) mv
  let xC := sumClaim p.nuMain (lanes17.map fun l =>
    (om.getD l 0, (⟨p.recRowsLog, L.x + l * 2 ^ p.recRowsLog⟩ : Placement), lo)) xv
  (ok, [(.main, yC), (.main, inC), (.main, mC), (.main, xC)])

/-- The `KS` link's check and claims under KS14 (`ksLog ≤ recRowsLog`: `P20`; lvm2 CR-K): `M`'s claim on the rows
below the split (`l·2^r + k`, `k < S`) as the extension of `M_l`'s first `2^ksLog` rows at `ρ'` plus `sel(ρ')` times
its rows `S …` at `ρ'_{<xl}`; `X`'s at `ρ'_{<xl}`. M′ (lvm2 roll 11, `S2GM`): every claim is on `C_main`; `M_l` is the
stream block's column `l` and `X_l` its rows from the split (the same words as `M`'s top correction). -/
def ksLink14 (p : Params) (i : KsLinkIn) : Bool × List (Com × BlockClaim) :=
  let L := layout0 p
  let xl := ksXLog p
  let R := 2 ^ p.recRowsLog
  let rho := i.chal.take p.ksLog
  let om := eqKernel (i.chal.drop p.ksLog)
  let rho' := i.shift.1
  let xlo := rho'.take xl
  let sel := prodE (rho'.drop xl)
  let y := i.vals.getD 0 0
  let inv := i.vals.getD 1 0
  let mv := i.vals.getD 2 0
  let xv := i.vals.getD 3 0
  let ok := i.shift.2 == contShift p rho rho' * y + eqEval rho rho' * (inv + mv + sel * xv)
  let lanes25 := List.range 25
  let lanes17 := List.range 17
  let yC := sumClaim p.nuMain (lanes25.map fun l =>
    let (b, z) := ksYPart p L l rho'
    (om.getD l 0, b, z)) y
  let inC := sumClaim p.nuMain (lanes25.map fun l =>
    (om.getD l 0, (⟨p.ksLog + slotLog, L.ks⟩ : Placement), rho' ++ selectorPoint l slotLog)) inv
  let mC := sumClaim p.nuMain (lanes17.map (fun l => (om.getD l 0, (⟨p.ksLog, L.s + l * R⟩ : Placement), rho')) ++
    lanes17.map fun l => (om.getD l 0 * sel, (⟨xl, L.s + l * R + ksSplit p⟩ : Placement), xlo)) mv
  let xC := sumClaim p.nuMain (lanes17.map fun l =>
    (om.getD l 0, (⟨xl, L.x + l * R⟩ : Placement), xlo)) xv
  (ok, [(.main, yC), (.main, inC), (.main, mC), (.main, xC)])

/-- **The `KS` link's check and claims**: KS14's when `ksLog ≤ recRowsLog`, else v1's. -/
def ksLink0 (p : Params) (i : KsLinkIn) : Bool × List (Com × BlockClaim) :=
  if p.ksLog ≤ p.recRowsLog then ksLink14 p i else ksLinkV1 p i

/-- The openings of `KS`'s 25 output lanes at the instance point, in lane order. -/
def ksOutputClaims0 (p : Params) (rk v : List FE) : List (Com × BlockClaim) :=
  (List.range 25).map fun l =>
    let (b, z) := ksYPart p (layout0 p) l rk
    (.main, BlockClaim.point b z (v.getD l 0))

/-! ## The instance -/

/-- v1's `CH` slot of `Y` lane 0 (dead at lvm2 S2, where `D` has its own block; kept for v1's `CH`
link code until the circuit drops it; S2's `LvmLayout` has no `chYSlot`). -/
def chYSlotV1 : Nat := 52 -- layout-lint: allow

/-- **The M3 instance from its bus and table parts**: the v0 layout and WP-15a's links (A17),
`busFinal`, `tables`, `tableClaims`, `fixVals`, `fixSent`, `pubCheck` given (A23). -/
def M3.ofParts (p : Params) (busFinal : BusIn → BusOut) (tables : Pub → List TableSpec)
    (tableClaims : Pub → List (List FE × List FE) → List (Com × BlockClaim))
    (fixVals : Pub → List FE → List FE) (fixSent : Pub → List (List FE × List FE) → List FE)
    (pubCheck : Pub → List (List FE × List FE) → Bool) : M3 :=
  let L := layout0 p
  let ch : Placement := dBlock p
  { chBlock := ch
    ksBlock := ⟨p.ksLog + slotLog, L.ks⟩
    chYSlot := Lvm.chYSlotV1
    busFinal := busFinal
    tables := tables
    tableClaims := tableClaims
    fixVals := fixVals
    fixSent := fixSent
    pubCheck := pubCheck
    chShiftTarget := chShiftTarget0 p
    chSc2Target := chSc2Target0 p
    chLink := chLink0 p ch Lvm.chYSlotV1
    ksOutputClaims := ksOutputClaims0 p
    ksShiftTarget := fun _ => 0
    ksLink := ksLink0 p }

end Lvm

end ScopeLvmDecideV0

section ScopeLvmDecideTape
-- New for lvm2 (WP T-V, stage S2): V_S's tape (T1–T2) and wire (T3–T5) phases on the reader `DM`
-- (lvm2 BLUEPRINT2 §1.2, §2.2; FRZ-0's schedule; T-P1's "Conventions").


/-!
# The decision `F`: the tape and the wire (lvm2 stage S2)

The chain digest-only tape replaces v1's `CH` and `CH` link phases (BLUEPRINT2 §2.2).

* **Tape** (`dTape`; T1, T2): the instance point `r ∈ E^logN`, the 25 output scalars `a_l`
  (`a_0 … a_3` are `D̃_l(r)`, the rest free, BLUEPRINT2 §1.5), then leanVM's `verify_keccak` with
  `Shape { logN, 24 }` (one segment): five lane challenges, the first claim (`tapeFirstClaimF`, no
  segment factor, no committed output) and 24 layers (`verifyKeccakLayerG`, v1's layer with the
  depth and the segment count as parameters). No opening. The result is the input claim
  `C_in = Σ_i ι(i)·⟨ω, in(i)⟩` (T-G's `claimTrue_tapeStates`). This is T-G's `tapeGkr` in its flat
  form `tapeGkr_eq`, over `FE`.
* **Wire** (`dWire`; T3, T4): T-W's `wireChProg` over `FE`, read for read: the wiring sumcheck from
  `wireTargetF` (`C_in + ι(0)·⟨ω, Pad43(s)⟩ + ⟨ω, c43⟩·Σ_{i ≤ m} ι(i) + ⟨ω, c43⟩·ι(0)`) over the
  `logN` row variables, `g_D`, the check `final = K̃_ch(σ)·g_D` (`msEvalF`), then `D`'s slot
  reduction (two rounds over the lane bits), the 64 slices, the slot check, and the ring switch at
  `σ ‖ τ ‖ sel(dsel)` on `C_main`.
* **Claims** (`tapeClaims`; T1, T4, T5, T-P1's C.7 order): the four word claims `D̃_l(r) = a_l`, the
  ring-switched slices, the four boundary claims `D̃_l(bits(m)) = h_l`.

The `FE` twins of T-K's evaluators (`eqAtF`, `iotaF`, `msEvalF`, `thrEvalF`) and of T-W's dot
products (`padDotF`, `c43DotF`, `slotWF`) are transcriptions; `LvmVEqWire` proves them equal to
the originals through `FE.toExt3`.
-/

set_option autoImplicit false

namespace Lvm

open DM

/-! ## The generic Keccak layer (T-G's `verifyKeccakLayerS` over `FE`) -/

/-- `verify_layer` for `segs` segments of `depth` rounds: v1's `verifyKeccakLayer` with
`gkrSegments`, `gkrDepth` as parameters (T-G's `verifyKeccakLayerS ⟨depth, segs⟩`). -/
def verifyKeccakLayerG (depth segs logSteps step : Nat) (claim : KeccakClaim) : DM KeccakClaim := do
  let packLog := logSteps - 4
  let product ← readEs productBits
  let projected := sumE ((List.range productBits).map fun c =>
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) =>
      if mask.testBit c then some m else none) * product.getD c 0)
  let segments := eqKernel (claim.point.drop packLog)
  let iota := sumE ((List.range segs).map fun segment =>
    let constant := keccakRC.getD (depth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumE ((List.range 64).filterMap fun z =>
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))
  require (projected + iota * sumE claim.mu == claim.value)
  let s ← sampleE
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  let (value, scale, point) ← keccakPackRounds claim.point (polyEval product s) 1
  let (localPoint, value) ← sumcheck value 4 (List.replicate localBits none)
  let t ← readEs 3
  let eqZ := eqKernelA (localPoint.take 6)
  let eqL := eqKernelA (localPoint.drop 6)
  let w := claim.weights.toArray
  let t0 := t.getD 0 0
  let t1 := t.getD 1 0
  let t2 := t.getD 2 0
  let weighted := sumE ((List.range 25).map fun l => eqL.getD l 0 *
    sumE ((List.range 64).map fun z => eqZ.getD z 0 * w.getD (64 * l + z) 0))
  require (scale * weighted * (kappa * t0 + (kappa + t1) * t2) == value)
  let beta ← sampleE
  let laneW := ((List.range 25).map fun l => eqL.getD l 0 + beta *
    (eqL.getD (keccakAlong (64 * l) 4 / 64) 0 + beta * eqL.getD (keccakAlong (64 * l) 3 / 64) 0)).toArray
  let weights := (List.range keccakBits).map fun j => eqZ.getD (j % 64) 0 * laneW.getD (j / 64) 0
  pure ⟨t0 + beta * (t1 + beta * t2), mu, point, keccakLinearTranspose weights⟩

/-- The layers, `step` over the given list. -/
def keccakLayersG (depth segs logSteps : Nat) : List Nat → KeccakClaim → DM KeccakClaim
  | [], claim => pure claim
  | step :: steps, claim => do
    let claim ← verifyKeccakLayerG depth segs logSteps step claim
    keccakLayersG depth segs logSteps steps claim

/-- v1's layer is the generic layer at `12 × 2`. -/
theorem verifyKeccakLayer_eq_G (logSteps step : Nat) (claim : KeccakClaim) :
    verifyKeccakLayer logSteps step claim =
      verifyKeccakLayerG gkrDepth gkrSegments logSteps step claim := rfl

/-! ## T1 and T2: the tape -/

/-- **The tape's first claim** (T-G's `tapeFirstClaim` over `FE`): one segment, no committed
output: value `Σ_{l<25} eq(lanes, l)·a_l`, the instance weights of `r_{0..3}`, the point `r_{4..}`,
the weight of bit `j` `eq(lanes, j / 64)·x^(j mod 64)`. -/
def tapeFirstClaimF (inst lanePoint output : List FE) : KeccakClaim :=
  let lanes := eqKernel lanePoint
  ⟨dot (lanes.take 25) output, eqKernel (inst.take 4), inst.drop 4,
    (List.range keccakBits).map fun j => lanes.getD (j / 64) 0 * eOfNat (2 ^ (j % 64))⟩

/-- What the tape phase leaves: `r`, the 25 scalars, the lane point, the input claim. -/
structure TapeRes where
  /-- The instance point `r` (`logN` challenges). -/
  r : List FE
  /-- The 25 output scalars `a_l`. -/
  v : List FE
  /-- The five lane challenges. -/
  lanePt : List FE
  /-- The input claim `(C_in, μ, ρ, ω)`. -/
  claim : KeccakClaim

/-- **T2** on a tape of `2^logSteps` rows (T-G's `tapeGkr_eq` over `FE`): five lane challenges,
then the 24 layers from the first claim. -/
def tapeGkrF (logSteps : Nat) (inst output : List FE) : DM (List FE × KeccakClaim) := do
  let lanePt ← samples laneBits
  let claim ← keccakLayersG tapeDepth 1 logSteps (List.range tapeDepth)
    (tapeFirstClaimF inst lanePt output)
  pure (lanePt, claim)

/-- **The tape phase** (T1, T2; schedule phase `tape`): `r ← logN` challenges, the 25 scalars, the
GKR. -/
def dTape (logN : Nat) : DM TapeRes := do
  let r ← samples logN
  let v ← readEs lanes
  let (lanePt, claim) ← tapeGkrF logN r v
  pure ⟨r, v, lanePt, claim⟩

/-! ## The `FE` twins of T-K's kernels (`LvmWireKernel`) -/

/-- `eqAt` over `FE`: the equality weight of index `w` at `pt`, the first coordinate lowest. -/
def eqAtF : List FE → Nat → FE
  | [], _ => 1
  | r :: rs, w => (if w % 2 = 1 then r else 1 + r) * eqAtF rs (w / 2)

/-- `ι(i) = eq(ρ, i ≫ 4)·μ[i & 15]` (T-K's `iota`). -/
def iotaF (rho mu : List FE) (i : Nat) : FE := eqAtF rho (i / 16) * mu.getD (i % 16) 0

/-- `eqBit` over `FE`. -/
def eqBitF (a : FE) (b : Bool) : FE := if b then a else 1 + a

/-- T-K's `MS4` over `FE`. -/
structure MS4F where
  v00 : FE
  v01 : FE
  v10 : FE
  v11 : FE

/-- Entry `(c, s)`. -/
def MS4F.get (q : MS4F) : Bool → Bool → FE
  | false, false => q.v00
  | false, true => q.v01
  | true, false => q.v10
  | true, true => q.v11

/-- The strict flag after a bit (T-K's `nextS`). -/
def nextSF (y0 s tb : Bool) : Bool := if tb then y0 && s else y0 || s

/-- T-K's `msStep` over `FE`. -/
def msStepF (a r : FE) (tb : Bool) (q : MS4F) : MS4F :=
  let f : Bool → Bool → FE := fun c s =>
    (1 + a) * eqBitF r c * q.get false (nextSF c s tb) +
      a * eqBitF r (!c) * q.get c (nextSF (!c) s tb)
  ⟨f false false, f false true, f true false, f true true⟩

/-- T-K's `msTail` over `FE`. -/
def msTailF : List FE → List FE → Nat → MS4F
  | a :: σ, r :: ρ, t => msStepF a r (t % 2 == 1) (msTailF σ ρ (t / 2))
  | _, _, t => ⟨1, if 1 ≤ t then 1 else 0, 0, 0⟩

/-- **`MS_w^base(σ; t)`** (T-K's `msEval`) over `FE`: `K̃_ch(σ) = msEvalF ρ μ σ 0 m`. -/
def msEvalF (rho mu sigma : List FE) (base t : Nat) : FE :=
  let q := msTailF (sigma.drop 4) (rho.take (sigma.length - 4)) (t / 16)
  eqAtF (rho.drop (sigma.length - 4)) (base / 2 ^ sigma.length) *
    sumE ((List.range 16).map fun d =>
      eqAtF (sigma.take 4) d * mu.getD ((d + 1) % 16) 0 *
        q.get (d == 15) (decide (t % 16 < (d + 1) % 16)))

/-- T-K's `thrTail` over `FE`. -/
def thrTailF : List FE → Nat → FE × FE
  | r :: ρ, t =>
    let q := thrTailF ρ (t / 2)
    let tb := t % 2 == 1
    let g : Bool → FE := fun s =>
      (1 + r) * (if nextSF false s tb then q.2 else q.1) +
        r * (if nextSF true s tb then q.2 else q.1)
    (g false, g true)
  | [], t => (1, if 1 ≤ t then 1 else 0)

/-- **`Σ_{i ≤ t} ι(i)`** (T-K's `thrEval`) over `FE`. -/
def thrEvalF (rho mu : List FE) (t : Nat) : FE :=
  let q := thrTailF rho (t / 16)
  sumE ((List.range 16).map fun d => mu.getD d 0 * (if t % 16 < d then q.2 else q.1))

/-! ## The `FE` twins of T-W's dot products (`LvmWireSpec`) -/

/-- `⟨ω, c43⟩` (T-W's `c43Dot`): the constant bits of `Pad43`, `0x43` (bits 0, 1, 6), `0x01` at
bit 264, `0x80` at bit 1087. -/
def c43DotF (w : Array FE) : FE :=
  w.getD 0 0 + w.getD 1 0 + w.getD 6 0 + w.getD 264 0 + w.getD 1087 0

/-- `⟨ω, Pad43(d)⟩` (T-W's `padDot`) for the digest's four lanes `d`: the digest's set bits `p`
weigh `ω(8 + p)`, plus `⟨ω, c43⟩`. -/
def padDotF (w : Array FE) (d : List FK) : FE :=
  c43DotF w + sumE ((List.range 256).map fun p =>
    if (d.getD (p / 64) 0).val.toNat.testBit (p % 64) then w.getD (8 + p) 0 else 0)

/-- **The wiring target** (T-W's `wireTarget`): `C_in + ι(0)·⟨ω, Pad43(s)⟩ +
⟨ω, c43⟩·(Σ_{i ≤ m} ι(i) + ι(0))`, `m = n − 1`. -/
def wireTargetF (s : List FK) (n : Nat) (claim : KeccakClaim) : FE :=
  let w := claim.weights.toArray
  let i0 := iotaF claim.point claim.mu 0
  claim.value + i0 * padDotF w s + c43DotF w * (thrEvalF claim.point claim.mu (n - 1) + i0)

/-- **`D`'s slot weights at `τ`** (T-W's `slotWE 2 (dW ω) τ`): for each bit `z < 64`,
`Σ_{l<4} eq(τ, l)·ω(8 + 64 l + z)`. -/
def slotWF (w : Array FE) (tau : List FE) : List FE :=
  let e := eqKernel tau
  (List.range 64).map fun z =>
    sumE ((List.range 4).map fun l => e.getD l 0 * w.getD (8 + 64 * l + z) 0)

/-! ## T3, T4: the wire -/

/-- What the wire phase leaves (T-W's `WireChOut` over `FE`). -/
structure WireOut where
  /-- The wiring point `σ` and the final claim. -/
  sc : List FE × FE
  /-- `[g_D]`. -/
  g : List FE
  /-- The slot point `τ` and its final claim. -/
  sl : List FE × FE
  /-- The 64 slices of `D` at `(σ, τ)`. -/
  sv : List FE
  /-- The ring switch: the target and the weight over `C_main`. -/
  ring : FE × (List FE → FE)

/-- `D`'s block index among the `2^(nuMain − logN − 2)` aligned blocks of its size (T-W's `dsel`). -/
def dSel (p : Params) : Nat := (layout0 p).ch / 2 ^ (p.logN + 2)

/-- The selector bits above `D`'s block (T-W's `sb`): `nuMain − logN − 2`. -/
def dSelBits (p : Params) : Nat := p.nuMain - (p.logN + 2)

/-- **The wire phase** (T3, T4; schedule phase `wire`; T-W's `wireChProg p.logN (dSelBits p)
(dSel p) s n claim` over `FE`, read for read): the wiring sumcheck, `g_D`, the check
`final = K̃_ch(σ)·g_D`, `D`'s slot reduction over the two lane bits, the 64 slices, the slot check,
the ring switch at `σ ‖ τ ‖ sel(dSel)`. -/
def dWire (p : Params) (pub : Pub) (claim : KeccakClaim) : DM WireOut := do
  let sc ← sumcheck (wireTargetF pub.s pub.n claim) 3 (List.replicate p.logN none)
  let g ← readEs 1
  require (sc.2 == msEvalF claim.point claim.mu sc.1 0 (pub.n - 1) * g.getD 0 0)
  let sl ← sumcheck (g.getD 0 0) 3 [none, none]
  let sv ← readEs kBits
  require (sl.2 == dot (slotWF claim.weights.toArray sl.1) sv)
  let ring ← ringSwitch (sc.1 ++ sl.1 ++ selectorPoint (dSel p) (dSelBits p)) sv
  pure ⟨sc, g, sl, sv, ring⟩

/-- **A1's range of `n`** (`1 ≤ n ≤ 2^logN`), checked before the wire: the wiring identity and
`K_ch` need it. `parseOk` checks it too; this copy makes the phase's specification unconditional
(no transcript change). -/
def dRange (p : Params) (pub : Pub) : DM Unit := require (decide (1 ≤ pub.n ∧ pub.n ≤ 2 ^ p.logN))

/-! ## The tape's claims (T1, T4, T5) -/

/-- **The tape's claims on `C_main`** (T-P1's C.7 order): `D̃_l(r) = a_l` for `l < 4` (T1), the
ring-switched slices on `C_main` (T4), `D̃_l(bits(n − 1)) = h_l` for `l < 4` (T5, A1: `n ≥ 1`). -/
def tapeClaims (p : Params) (t : TapeRes) (wo : WireOut) (pub : Pub) : List BlockClaim :=
  let blk := dBlock p
  ((List.range dLanes).map fun l =>
    BlockClaim.point blk (t.r ++ selectorPoint l 2) (t.v.getD l 0)) ++
  [⟨⟨p.nuMain, 0⟩, wo.ring.2, wo.ring.1⟩] ++
  (pub.h.zipIdx.map fun (w, l) =>
    BlockClaim.point blk (selectorPoint (pub.n - 1) p.logN ++ selectorPoint l 2) (FE.ofK w))

end Lvm

end ScopeLvmDecideTape

section ScopeLvmShapeVN
-- New for lvm2 (CR-V, roll 7 SH2-Z; CR-DES §1.5): V_S's executable small shape. The `FE` side of
-- `LvmShape` (its definitions, moved here unchanged so that V_S can run them; `zStarF` computed from
-- Keccak-f directly) and V_S's new steps: the shape bit, the wire phase that also returns the ring
-- coefficients, the tail values per claim kind, the small `C_main` opening.



/-!
# V_S's small shape (executable)

* **The `FE` side of `LvmShape`'s interface** (definitions unchanged, moved below V_S): `regions`,
  `relocF`, `onStackZF`, `meets`, `onStackZB`, `InStack`, `tailDF`, `tailPtF`, `ringTailF`,
  `onStackZsF`. `zStarF l` is lane `l` of `Keccak-f(0)` (computed once, `zStarsF`); `LvmShape` proves
  it is `FE.ofK (ofBF64 (zStar l))`.
* **`smallP p pub`**: `P20`'s record and `n ≤ 2^18` (the header's `n`, bound by the seed query).
* **`ringSwitchC`**, **`dWireC`**: `ringSwitch` and `dWire` that also return the Frobenius
  coefficients (`ringSwitch_eqC`, `dWire_eqC`: the old steps are their first components).
* **`tapeTails`**: the tail values of the tape's claims in closed form (`tailDF`, `ringTailN`, `0`);
  **`dClaimsZ`**: `dClaims` with a tail value per claim (`0` for every claim off `D`);
  **`dOpenZ`**: `C_main`'s claims through `onStackZsF (smallP p pub)`.
-/

set_option autoImplicit false

namespace Lvm.Shape

open Lvm DM

/-! ## The `FE` side of `LvmShape` -/

/-- The small logical table's variables. -/
abbrev sLog : ℕ := CMain.nu20s

/-- The relocated regions `(k, ob, os)`: `2^k` words at big word `ob`, small logical word `os` (both
`2^k`-aligned); they cover the small logical table. lvm2 roll 8 (B1, physical ν = 23, logical ν = 22): `D_l`'s live
rows and the three `2^20` blocks above `D` (`TypedV.regionsN 23`). -/
def regions : List (ℕ × ℕ × ℕ) :=
  ((List.range 4).map fun l ↦ (18, l * 2 ^ 20, l * 2 ^ 18)) ++
    ((List.range (2 ^ (CMain.nu20 - 21) - 1)).map fun j ↦ (20, (4 + j) * 2 ^ 20, (1 + j) * 2 ^ 20))

/-- The 25 lanes of `Keccak-f(0)` over `FE` (a closed term: computed once). -/
def zStarsF : Array FE :=
  (LeanVM.Semantics.keccakF1600 (Vector.replicate 25 0)).toArray.map fun w ↦ FE.ofK ⟨w⟩

/-- `z*_l` over `FE`: lane `l` of `Keccak-f(0)`. -/
def zStarF (l : ℕ) : FE := zStarsF.getD l 0

/-- `relocE` over `FE`. -/
def relocF (x : List FE) (r : ℕ × ℕ × ℕ) : List FE :=
  (x.tail ++ List.replicate sLog 0).take r.1 ++ Lvm.selectorPoint (r.2.1 >>> r.1) (CMain.nu20 - r.1)

/-- **`onStackZ` over `FE`** on a executable big-stack claim, its tail value `t` given. -/
def onStackZF (c : Lvm.StackClaim) (t : FE) : Lvm.StackClaim :=
  (fun x ↦ (1 - x.headD 0) * (regions.map fun r ↦
      (⟨r.1, r.2.2⟩ : Lvm.Placement).eqAbove x.tail * c.1 (relocF x r)).sum,
    c.2 - t)

/-- A block meets a region (their word ranges intersect). -/
def meets (b : Lvm.Placement) (r : ℕ × ℕ × ℕ) : Bool :=
  decide (b.index < r.2.1 + 2 ^ r.1 ∧ r.2.1 < b.index + 2 ^ b.variableCount)

/-- **V_S's small claim of a block claim**: `onStackZF` over the regions the block meets only. -/
def onStackZB (c : Lvm.BlockClaim) (t : FE) : Lvm.StackClaim :=
  (fun x ↦ (1 - x.headD 0) * ((regions.filter (meets c.block)).map fun r ↦
      (⟨r.1, r.2.2⟩ : Lvm.Placement).eqAbove x.tail * c.onStack.1 (relocF x r)).sum,
    c.value - t)

/-- An aligned block inside `C_main`'s `2^ν` words. -/
def InStack (b : Lvm.Placement) : Prop :=
  b.variableCount ≤ CMain.nu20 ∧ b.index % 2 ^ b.variableCount = 0 ∧ b.index < 2 ^ CMain.nu20

/-- A `D` point claim's tail at `r ‖ sel(l)` (`r` the 20 row coordinates). -/
def tailDF (r : List FE) (l : ℕ) : FE := (1 - (1 - r.getD 18 0) * (1 - r.getD 19 0)) * zStarF l

/-- The tail of one Frobenius term at the point `ρ` (`ν` coordinates: 20 rows, 2 lanes, `ν − 22` block bits; one
at B1's ν = 23). -/
def tailPtF (ρ : List FE) : FE :=
  (1 - (1 - ρ.getD 18 0) * (1 - ρ.getD 19 0)) *
    ((List.range 4).map fun l ↦ Lvm.eqEval ((ρ.drop 20).take 2) (Lvm.selectorPoint l 2) * zStarF l).sum *
    Lvm.eqEval (ρ.drop 22) (Lvm.selectorPoint 0 (CMain.nu20 - 22))

/-- The tape's ring claim's tail: `Σ_k c_k · tailPtF (pt^(2^k))`. -/
def ringTailF (pt cs : List FE) : FE := (cs.zipIdx.map fun e ↦ e.1 * tailPtF (pt.map (· ^ 2 ^ e.2))).sum

/-- V_S's `C_main` claims on its shape's stack: each with its tail value (closed form). -/
def onStackZsF (s : Bool) (cs : List (Lvm.BlockClaim × FE)) : List Lvm.StackClaim :=
  if s then cs.map fun e ↦ onStackZB e.1 e.2 else cs.map (·.1.onStack)

/-! ## V_S's new steps -/

/-- **The shape bit** (CR-DES §1.3): `P20`'s record and `n ≤ 2^18`. -/
def smallP (p : Params) (pub : Pub) : Bool :=
  p.logN == 20 && p.nuMain == CMain.nu20 && decide (pub.n ≤ 2 ^ CMain.smallLogN20)

/-- `ringSwitch` returning the target and the Frobenius coefficients (no closure). -/
def ringSwitchC (s : List FE) : DM (FE × List FE) := do
  let challenges ← samples ringStages
  pure (polyEval (s.map (phiMap · challenges)) gen, ringCoefficients challenges)

/-- `ringSwitch` is `ringSwitchC` with the weight closure. -/
theorem ringSwitch_eqC (point s : List FE) :
    ringSwitch point s =
      ringSwitchC s >>= fun rc ↦ pure (rc.1, fun rPrime ↦ ringWeight point rPrime rc.2) := by
  simp only [ringSwitch, ringSwitchC, bind_assoc, pure_bind]

/-- The ring switch's point of the wire phase (`σ ‖ τ ‖ sel(dSel)`). -/
def wirePt (p : Params) (wo : WireOut) : List FE := wo.sc.1 ++ wo.sl.1 ++ selectorPoint (dSel p) (dSelBits p)

/-- **The wire phase with the ring coefficients** (`dWire`, read for read). -/
def dWireC (p : Params) (pub : Pub) (claim : KeccakClaim) : DM (WireOut × List FE) := do
  let sc ← sumcheck (wireTargetF pub.s pub.n claim) 3 (List.replicate p.logN none)
  let g ← readEs 1
  require (sc.2 == msEvalF claim.point claim.mu sc.1 0 (pub.n - 1) * g.getD 0 0)
  let sl ← sumcheck (g.getD 0 0) 3 [none, none]
  let sv ← readEs kBits
  require (sl.2 == dot (slotWF claim.weights.toArray sl.1) sv)
  let rc ← ringSwitchC sv
  pure (⟨sc, g, sl, sv, (rc.1, fun rPrime ↦ ringWeight (sc.1 ++ sl.1 ++ selectorPoint (dSel p) (dSelBits p))
    rPrime rc.2)⟩, rc.2)

/-- `dWire` is `dWireC`'s first component. -/
theorem dWire_eqC (p : Params) (pub : Pub) (claim : KeccakClaim) :
    dWire p pub claim = dWireC p pub claim >>= fun x ↦ pure x.1 := by
  simp only [dWire, dWireC, ringSwitch_eqC, bind_assoc, pure_bind]

/-- The ring's tail by repeated squaring of the six coordinates `tailPtF` reads (`ringTailN_eq`:
`ringTailF`). -/
def ringTailN (pt cs : List FE) : FE :=
  (cs.foldl (fun (acc : FE × List FE) c ↦
    (acc.1 + c * tailPtF (List.replicate 18 0 ++ acc.2), acc.2.map FE.sq)) (0, pt.drop 18)).1

/-- **The tails of the tape's claims** (`tapeClaims`' order): `tailDF r l` for the four `D` point
claims, the ring claim's `ringTailN`, `0` for the boundary claims. -/
def tapeTails (p : Params) (t : TapeRes) (wo : WireOut) (cs : List FE) (pub : Pub) : List FE :=
  ((List.range dLanes).map fun l ↦ tailDF t.r l) ++ [ringTailN (wirePt p wo) cs] ++ pub.h.map fun _ ↦ 0

/-- Claims with tail `0`. -/
def zeroTails (l : List (Com × BlockClaim)) : List (Com × BlockClaim × FE) := l.map fun e ↦ (e.1, e.2, 0)

/-- **`dClaims` with a tail value per claim.** -/
def dClaimsZ (m : M3) (p : Params) (pub : Pub) (busClaims : List (Com × BlockClaim))
    (evals : List (List FE × List FE))
    (tp : TapeRes) (wo : WireOut) (cs : List FE)
    (rk vks : List FE) (ksClaims : List BlockClaim)
    (kLinkClaims : List (Com × BlockClaim)) : List (Com × BlockClaim × FE) :=
  zeroTails (busClaims ++ m.tableClaims pub evals) ++
    (((tapeClaims p tp wo pub).zip (tapeTails p tp wo cs pub)).map (fun e ↦ (Com.main, e.1, e.2)) ++
      zeroTails (ksClaims.map (.main, ·))) ++
    zeroTails (m.ksOutputClaims rk vks ++ kLinkClaims)

/-- **The openings in both shapes** (phases 8–9): `C_rec`'s as before; `C_main`'s claims through
`onStackZsF s`. -/
def dOpenZ (p : Params) (s : Bool) (claims : List (Com × BlockClaim × FE)) : DM Unit := do
  verifyStackedOpening p.recLevels p.nuRec ((claims.filter (·.1 == .crec)).map (·.2.1.onStack)) false
    p.grind p.recOod
  verifyStackedOpening p.mainLevels p.nuMain (onStackZsF s ((claims.filter (·.1 == .main)).map (·.2)))
    false p.grind p.mainOod

theorem map_zeroTails (l : List (Com × BlockClaim)) :
    (zeroTails l).map (fun e ↦ (e.1, e.2.1)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [zeroTails, List.map_cons, List.map_map] at ih ⊢; rw [ih]

theorem length_tapeTails (p : Params) (tp : TapeRes) (wo : WireOut) (cs : List FE) (pub : Pub) :
    (tapeTails p tp wo cs pub).length = (tapeClaims p tp wo pub).length := by
  simp [tapeTails, tapeClaims]

/-- **Without the tails, `dClaimsZ` is V_S's claim list** (`decideProg`'s before roll 7). -/
theorem dClaimsZ_fst (m : M3) (p : Params) (pub : Pub) (busClaims : List (Com × BlockClaim))
    (evals : List (List FE × List FE)) (tp : TapeRes) (wo : WireOut) (cs rk vks : List FE)
    (ksClaims : List BlockClaim) (kl : List (Com × BlockClaim)) :
    (dClaimsZ m p pub busClaims evals tp wo cs rk vks ksClaims kl).map (fun e ↦ (e.1, e.2.1)) =
      busClaims ++ m.tableClaims pub evals ++ (tapeClaims p tp wo pub ++ ksClaims).map (.main, ·) ++
        m.ksOutputClaims rk vks ++ kl := by
  have hz : List.map (fun e ↦ (e.1, e.2.1)) (List.map
      (fun e ↦ ((Com.main, e.1, e.2) : Com × BlockClaim × FE))
        ((tapeClaims p tp wo pub).zip (tapeTails p tp wo cs pub))) =
      (tapeClaims p tp wo pub).map (.main, ·) := by
    have h := List.map_fst_zip (l₁ := tapeClaims p tp wo pub) (l₂ := tapeTails p tp wo cs pub)
      (Nat.le_of_eq (length_tapeTails _ _ _ _ _).symm)
    calc _ = List.map (fun x ↦ (Com.main, x))
          (List.map Prod.fst ((tapeClaims p tp wo pub).zip (tapeTails p tp wo cs pub))) := by
            rw [List.map_map, List.map_map]; rfl
      _ = _ := by rw [h]
  unfold dClaimsZ
  simp only [List.map_append, map_zeroTails, hz, List.append_assoc]

/-- Filtering by the commitment commutes with forgetting the tails. -/
theorem filter_fst (l : List (Com × BlockClaim × FE)) (com : Com) :
    (l.filter (·.1 == com)).map (fun e ↦ (e.1, e.2.1)) =
      (l.map (fun e ↦ (e.1, e.2.1))).filter (·.1 == com) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : (a.1 == com) = true
    · simp [h, ih]
    · simp [h, ih]

/-- **The big shape's openings are V_S's before roll 7** (`C_main`'s claims on the stack as they are). -/
theorem dOpenZ_false (p : Params) (claims : List (Com × BlockClaim × FE)) :
    dOpenZ p false claims = (do
      let on (com : Com) := ((claims.map (fun e ↦ (e.1, e.2.1))).filter (·.1 == com)).map (·.2.onStack)
      verifyStackedOpening p.recLevels p.nuRec (on .crec) false p.grind p.recOod
      verifyStackedOpening p.mainLevels p.nuMain (on .main) false p.grind p.mainOod) := by
  simp only [dOpenZ, onStackZsF, Bool.false_eq_true, ite_false, ← filter_fst, List.map_map]
  rfl

end Lvm.Shape

end ScopeLvmShapeVN

section ScopeLvmDecide




-- (GOLF2: 2 declarations that `certified` does not use moved verbatim to `LvmE2QPinOpenFOff`, outside its import closure.)

/-!
# The decision `F vk c Σ` (BLUEPRINT §4.6, §5 step 3)

`F` reads the stream `Σ` (LvmDriver's `streamOf`) phase by phase, in the schedule's order
(`LvmSchedule.phases`), and decides:

1. **commit**: the caps of `C_main` and `C_rec` (skipped: the driver checks the openings
   against them);
2. **bus**: `α ∈ E^4`, `β`, the grand-product GKR (`verifyGkrGrandProducts`, leanVM), the count
   root nonzero, the leaf-decomposition scalars (`Params.leafdecReads`; WP-9: one scalar, which
   must be zero), the leaf decomposition (`M3.busFinal`);
3. **tables**: `ξ`, the table sumcheck (leanVM `tablePhase`/`tableSumcheck` on `M3.tables`), then
   (A23, BLUEPRINT §12.4, "phase 3b") `PUB`'s check (`M3.pubCheck`) and the accumulator fold: `κ`,
   the line polynomial `h` (`accVars + 1` coefficients), `t`, one zero scalar; `h(0) = acc_in.y`,
   `h(1) = y_own = Σ_k eq(κ, k)·v_fix[k]`; the folded claim `accOut = (line(t), h(t))` is the
   program's value;
4. **tape** (lvm2 stage S2, BLUEPRINT2 §2.2; `LvmDecideTape.dTape`): the instance point
   `r ∈ E^logN`, the 25 output scalars, the depth-24 Keccak GKR on one segment; it leaves the input
   claim `C_in`;
5. **wire** (`dWire`): the wiring sumcheck, `g_D`, `D`'s slot reduction and ring switch; claims
   (`tapeClaims`): `D̃_l(r) = a_l` (`l < 4`), the ring-switched slices, and the **boundary claims**
   `D̃(bits(n − 1)) = h` (A1). v1's `CH` link is gone (the wiring is the link);
6. **KS**: the same GKR on `2^ksLog` instances; claims: `M3.ksOutputClaims`, the word, the ring;
7. **KS link** ([model], `M3.ksLink`): `ρ, λ`, the shift sumcheck, 4 scalars;
8. **openings**: `C_rec`'s claims batched into its one-level WHIR, then `C_main`'s into its
   three-level WHIR (leanVM `verifyStackedOpening`; WHIR's glue and terminal check of the final, no
   direct check of the opened positions: A20 drops A10's for `C_rec`). `C_main`'s opening takes the
   out-of-domain samples when `p.mainOod` (lvm2 JB-VQP, J1: the Johnson radius), `C_rec`'s when `p.recOod` (J2′).
   Roll 7 (SH2-Z, `LvmShapeVN`): when `smallP p pub` (`P20`, `n ≤ 2^18`), `C_main`'s claims go on the
   small stack (`onStackZsF`: odd words weightless, each claim's mass on `D`'s tail times `z*` subtracted
   in closed form, `dClaimsZ`); the wire phase also returns the ring coefficients (`dWireC`).

`F` accepts iff every check held and the reading ended exactly at the end of `Σ` (so its reading
and the driver's writing follow one schedule) (`decideCore`), and the folded claim holds
(`AccOk (accOutOf Σ)`: the only executable evaluation of the fixed columns, one sweep of their closed
forms, `PhiC`). `F` reads no length lane and no FS state: those are the driver's (`Q_link` in the
circuit).
-/

set_option autoImplicit false

namespace Lvm

open DM

/-- The 25 lanes of the first sponge block of `0x43 ‖ d` (`chainStep`'s permutation input,
BLUEPRINT §4.1), from `d`'s four lanes: byte 0 `0x43`, bytes 1–32 `d`, byte 33 `0x01`, byte 135
`0x80`, capacity lanes zero. -/
def pad43 (d : List FK) : List FK :=
  let w (i : Nat) : UInt64 := (d.getD i 0).val
  [⟨(0x43 : UInt64) ||| (w 0 <<< 8)⟩, ⟨(w 0 >>> 56) ||| (w 1 <<< 8)⟩, ⟨(w 1 >>> 56) ||| (w 2 <<< 8)⟩,
    ⟨(w 2 >>> 56) ||| (w 3 <<< 8)⟩, ⟨(w 3 >>> 56) ||| ((0x01 : UInt64) <<< 8)⟩] ++
  List.replicate 11 (0 : FK) ++ [⟨(0x80 : UInt64) <<< 56⟩] ++ List.replicate 8 (0 : FK)

/-- A digest's four lanes. -/
def digestLanes (d : Vector UInt8 32) : List FK :=
  (List.range 4).map fun i => ⟨(List.range 8).foldl (fun w j =>
    w ||| ((d.toArray.getD (8 * i + j) 0).toUInt64 <<< (8 * j).toUInt64)) 0⟩

/-- The public values: the arguments, and the header in `Σ` (the seed query). -/
def pubOf (vk c : Vector UInt8 32) (sig : ByteArray) : Pub where
  vk := digestLanes vk
  c := digestLanes c
  b := (laneAt sig (headerAt 8)).toNat
  cL := (List.range 4).map fun i => kAt sig (headerAt 48 + 8 * i)
  s := (List.range 4).map fun i => kAt sig (headerAt 80 + 8 * i)
  n := (laneAt sig (headerAt 112)).toNat
  h := (List.range 4).map fun i => kAt sig (headerAt 120 + 8 * i)
  sigLeaf := (List.range (sigBytes / 8)).map fun i => kAt sig (headerAt 152 + 8 * i)
  accIn := ⟨(List.range accVars).map fun i => feAt sig (headerAt (offAcc + eBytes * i)),
    feAt sig (headerAt (offAcc + eBytes * accVars))⟩

/-! ## The accumulator (A23, BLUEPRINT §12.2, §12.4) -/

/-- **`Φ̃` natively**: at `pt = (p, κ)` (`p` the first `tableRounds` coordinates),
`Σ_k eq(κ, k)·F̃_k(p.take τ_k)` over `fixCols` (`M3.fixVals`: one sweep of the closed forms; then a
dot product with the `eq(κ, ·)` table, low bit first; columns past `nFix` weigh 0). -/
def PhiC (P : Params) (m : M3) (pub : Pub) (pt : List FE) : FE :=
  dot (eqKernel (pt.drop P.tableRounds)) (m.fixVals pub (pt.take P.tableRounds))

/-- **The accumulator's claim holds**: `Φ̃(a.pt) = a.y`. -/
def AccOk (P : Params) (m : M3) (pub : Pub) (a : Acc) : Bool := PhiC P m pub a.pt == a.y

/-- The line through `a` (at 0) and `b` (at 1), at `t`: `a_i + t·(a_i + b_i)` (characteristic 2). -/
def accLine (a b : List FE) (t : FE) : List FE := List.zipWith (fun x z => x + t * (x + z)) a b

@[simp] theorem length_accLine (a b : List FE) (t : FE) :
    (accLine a b t).length = min a.length b.length := by simp [accLine]

/-- The table point from the tables' evaluations: the longest of their points (each is a prefix
`point.take τ` of the sumcheck point `challenges.reverse`, the last round's challenge first; the
tallest table has `τ = tableRounds`, `fitsR`). -/
def tablePoint (evs : List (List FE × List FE)) : List FE :=
  evs.foldl (fun r e => if r.length < e.1.length then e.1 else r) []

/-- **Phase 3b** (A23): from the tables' evaluations, `PUB`'s check, `κ`, `h`, `t`, the zero scalar;
`h(0) = acc_in.y`, `h(1) = y_own`; the value is the folded claim `(line(t), h(t))` with
`line(0) = acc_in.pt`, `line(1) = r ++ κ`. -/
def accFold (P : Params) (m : M3) (pub : Pub) (evals : List (List FE × List FE)) : DM Acc := do
  require (m.pubCheck pub evals)
  let kappa ← samples P.accLog
  let h ← readEs (accVars + 1)
  let t ← sampleE
  let z ← readE
  let yOwn := dot (eqKernel kappa) (m.fixSent pub evals)
  require (h.headD 0 == pub.accIn.y)
  require (sumE h == yOwn)
  require (z == 0)
  pure ⟨accLine pub.accIn.pt (tablePoint evals ++ kappa) t, polyEval h t⟩

/-- A ring switch whose claim the caller places: its 6 challenges' Frobenius coefficients and
the target `Σ_i g^i Φ(s_i)` (leanVM `ringSwitch` without the weight closure). -/
def ringRaw (s : List FE) : DM (FE × List FE) := do
  let challenges ← samples ringStages
  pure (polyEval (s.map (phiMap · challenges)) gen, ringCoefficients challenges)

/-- The claims of one Keccak table: the word claim and the ring-switched slices on its block. -/
def keccakClaims (blk : Placement) (ko : KeccakOut) (ring : FE × (List FE → FE)) :
    List BlockClaim :=
  [BlockClaim.point blk ko.wordPoint ko.word, ⟨blk, ring.2, ring.1⟩]

/-- **The decision program**: every phase of the schedule, in order; its value is the folded
accumulator (phase 3b). -/
def decideProg (p : Params) (m : M3) (vk c : Vector UInt8 32) : DM Acc := do
  let sig ← read
  let pub := pubOf vk c sig
  -- 1] commit
  skip (nodeBytes * 2 ^ (p.level ⟨.main, 0⟩).cap)
  skip (nodeBytes * 2 ^ (p.level ⟨.crec, 0⟩).cap)
  -- 2] bus
  let alphas ← samples busBits
  let beta ← sampleE
  let (countRoot, point, values) ← verifyGkrGrandProducts p.busDepth
  require (countRoot != 0)
  let leafdec ← readEs p.leafdecReads
  let bus := m.busFinal ⟨alphas, beta, countRoot, point, values, leafdec, pub⟩
  require bus.ok
  -- 3] tables
  let xi ← sampleE
  let tables := m.tables pub
  let nC := (tables.map (·.nConstraints)).sum
  let xiPowers := powers xi (nC + 3)
  let formPowers := xiPowers.drop nC
  let evals ← tableSumcheck p.tableRounds tables bus.forms (xiPowers.take nC) formPowers
    point (dot formPowers bus.totals)
  let accOut ← accFold p m pub evals
  -- 4] the tape (lvm2 S2, T1–T2)
  let tp ← dTape p.logN
  -- 5] the wire (T3–T4), after A1's range of `n`
  dRange p pub
  let (wo, rcs) ← Shape.dWireC p pub tp.claim
  -- 6] KS
  let rk ← samples p.ksLog
  let vks ← readEs lanes
  let kko ← verifyKeccak p.ksLog rk vks
  let kring ← ringSwitch kko.slicePoint kko.slices
  let ksClaims := keccakClaims m.ksBlock kko kring
  -- 7] KS link
  let kchal ← samples (p.ksLog + laneBits)
  let kshift ← sumcheck (m.ksShiftTarget kchal) 3 (List.replicate p.ksLog none)
  let kvals ← readEs 4
  let (okK, kLinkClaims) := m.ksLink ⟨kchal, kshift, kvals, rk, pub⟩
  require okK
  -- 8] the openings (roll 7, SH2-Z: `C_main`'s claims on the small stack when `smallP p pub`, each
  -- with its tail value)
  Shape.dOpenZ p (Shape.smallP p pub)
    (Shape.dClaimsZ m p pub bus.claims evals tp wo rcs rk vks ksClaims kLinkClaims)
  pure accOut

/-- **`decideCore`**: every check of the decision program held and it read `Σ` to the end
(every check of `F` but the folded claim's, A23). -/
def decideCore (p : Params) (m : M3) (vk c : Vector UInt8 32) (sig : ByteArray) : Bool :=
  let (_, s) := (decideProg p m vk c).runOn sig
  s.ok && s.ent == sig.size && s.msg == 0

/-- **`accOutOf Σ`**: the folded accumulator, a function of the stream (phase 3b's value). -/
def accOutOf (p : Params) (m : M3) (vk c : Vector UInt8 32) (sig : ByteArray) : Acc :=
  ((decideProg p m vk c).runOn sig).1

/-- **`F vk c Σ`**: `decideCore` and the folded claim (`AccOk`), from one run of the program. -/
def decideF (p : Params) (m : M3) (vk c : Vector UInt8 32) (sig : ByteArray) : Bool :=
  let (a, s) := (decideProg p m vk c).runOn sig
  (s.ok && s.ent == sig.size && s.msg == 0) && AccOk p m (pubOf vk c sig) a

end Lvm

end ScopeLvmDecide

section ScopeLvmQAsmHarRun
-- New for lvm (HAR): `F`'s decision program cut into its phases (`decideProg` = `decideProgH`, by
-- `rfl`), the cursor convention the Q_arith phase lemmas are stated in, and the stream binding of
-- the node program's input cells to `Σ`.


-- (GOLF2: 5 declarations that `certified` does not use moved verbatim to `LvmE2QHarPosOff`, outside its import closure.)

/-!
# `decideProg` by phases

`decideProgH p m vk c` is `decideProg p m vk c` (`decideProg_eq`, definitional) written as a
sequence of phase programs, each of which a Q_arith gadget family replays:

| phase | program | reads |
|---|---|---|
| 2 bus | `busPh p` | `α`, `β`, the grand-product GKR, `count ≠ 0`, the leaf-decomposition scalars |
| 3 tables | `tabPh p m pub bus point` | `ξ`, the table sumcheck and the evaluations |
| 3b accumulator | `accFold p m pub evals` (AC-V, A23) | `pubCheck`, `κ`, `h`, `t`, the zero scalar (Q_acc: AC-Q) |
| 4 tape (lvm2 S2) | `tapePh p` | `r`, the 25 scalars, the tape GKR (T-V's `dTape`) |
| 5 wire | `wirePhC p pub claim` | A1's range of `n` (`dRange`), the wiring (T-V's `dWire`; roll 7: `dWireC`, with the ring coefficients) |
| 6 KS | `ksPh p` | as `chPh` on `2^ksLog` instances |
| 7 KS link | `ksLinkPh p m rk pub` | the link |
| 8–9 openings | `openPhZ p pub claims` | `C_rec`'s, then `C_main`'s stacked WHIR opening (roll 7: on the shape's stack) |

**Cursor convention.** Every read of `F` but `openingR` depends only on `pos s = s.ent + s.msg`:
`readE` reads the scalar at byte `pos + 40` and adds 24; `sampleE` reads the answer at byte
`pos + 40` and sets `ent := pos + 72`, `msg := 0`. A value at byte `8 q` is stream lane `q`
(`Streamed M Σ T`: `M.k q = kAt Σ (8 q)`, QA1's binding). Phase lemmas take the start as
`s.ent + s.msg = P` and state the position after.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm DM

/-- The reader's position (`ent + msg`). -/
def pos (s : RS) : Nat := s.ent + s.msg

/-- **Phase 2**: the bus challenges, the grand-product GKR, `count ≠ 0`, the leaf-decomposition
scalars. -/
def busPh (p : Params) : DM (List FE × FE × FE × List FE × List FE × List FE) := do
  let alphas ← samples busBits
  let beta ← sampleE
  let (countRoot, point, values) ← verifyGkrGrandProducts p.busDepth
  require (countRoot != 0)
  let leafdec ← readEs p.leafdecReads
  pure (alphas, beta, countRoot, point, values, leafdec)

/-- **Phase 3**: `ξ`, its powers, the table sumcheck; the evaluations (A23: then `accFold`, phase 3b). -/
def tabPh (p : Params) (m : M3) (pub : Pub) (bus : BusOut) (point : List FE) :
    DM (List (List FE × List FE)) := do
  let xi ← sampleE
  let tables := m.tables pub
  let nC := (tables.map (·.nConstraints)).sum
  let xiPowers := powers xi (nC + 3)
  let formPowers := xiPowers.drop nC
  tableSumcheck p.tableRounds tables bus.forms (xiPowers.take nC) formPowers
    point (dot formPowers bus.totals)

/-- **Phase 4** (lvm2 S2): the tape (T1–T2, T-V's `dTape`). -/
def tapePh (p : Params) : DM TapeRes := dTape p.logN

/-- **Phase 5** (roll 7, SH2-Z): `wirePh` with the ring coefficients (`dWireC`). -/
def wirePhC (p : Params) (pub : Pub) (claim : KeccakClaim) : DM (WireOut × List FE) := do
  dRange p pub
  Shape.dWireC p pub claim

/-- **Phase 6**: `KS`'s instance point, lanes, GKR, ring switch. -/
def ksPh (p : Params) : DM (List FE × List FE × KeccakOut × (FE × (List FE → FE))) := do
  let rk ← samples p.ksLog
  let vks ← readEs lanes
  let kko ← verifyKeccak p.ksLog rk vks
  let kring ← ringSwitch kko.slicePoint kko.slices
  pure (rk, vks, kko, kring)

/-- **Phase 7**: the `KS` link. -/
def ksLinkPh (p : Params) (m : M3) (rk : List FE) (pub : Pub) : DM (Bool × List (Com × BlockClaim)) := do
  let kchal ← samples (p.ksLog + laneBits)
  let kshift ← sumcheck (m.ksShiftTarget kchal) 3 (List.replicate p.ksLog none)
  let kvals ← readEs 4
  pure (m.ksLink ⟨kchal, kshift, kvals, rk, pub⟩)

/-- The claims of phase 8 (roll 7, SH2-Z: each with its tail value, `dClaimsZ`). -/
def claimsOfZ (p : Params) (m : M3) (pub : Pub) (bus : BusOut) (evals : List (List FE × List FE))
    (tp : TapeRes) (wo : WireOut × List FE) (rk vks : List FE) (kko : KeccakOut)
    (kring : FE × (List FE → FE)) (kLinkClaims : List (Com × BlockClaim)) : List (Com × BlockClaim × FE) :=
  Shape.dClaimsZ m p pub bus.claims evals tp wo.1 wo.2 rk vks (keccakClaims m.ksBlock kko kring) kLinkClaims

/-- **Phases 8–9** (roll 7, SH2-Z): `C_main`'s claims on the statement's shape's stack. -/
def openPhZ (p : Params) (pub : Pub) (claims : List (Com × BlockClaim × FE)) : DM Unit :=
  Shape.dOpenZ p (Shape.smallP p pub) claims

/-- **`decideProg` by phases.** -/
def decideProgH (p : Params) (m : M3) (vk c : Vector UInt8 32) : DM Acc := do
  let sig ← read
  let pub := pubOf vk c sig
  skip (nodeBytes * 2 ^ (p.level ⟨.main, 0⟩).cap)
  skip (nodeBytes * 2 ^ (p.level ⟨.crec, 0⟩).cap)
  let (alphas, beta, countRoot, point, values, leafdec) ← busPh p
  let bus := m.busFinal ⟨alphas, beta, countRoot, point, values, leafdec, pub⟩
  require bus.ok
  let evals ← tabPh p m pub bus point
  let accOut ← accFold p m pub evals
  let tp ← tapePh p
  let wo ← wirePhC p pub tp.claim
  let (rk, vks, kko, kring) ← ksPh p
  let (okK, kLinkClaims) ← ksLinkPh p m rk pub
  require okK
  openPhZ p pub (claimsOfZ p m pub bus evals tp wo rk vks kko kring kLinkClaims)
  pure accOut

set_option maxHeartbeats 4000000 in
theorem decideProg_eq (p : Params) (m : M3) (vk c : Vector UInt8 32) :
    decideProg p m vk c = decideProgH p m vk c := by
  funext sig s
  simp only [decideProg, decideProgH, busPh, tabPh, tapePh, wirePhC, ksPh, ksLinkPh, openPhZ, claimsOfZ,
    bind_assoc, pure_bind]

end Lvm.Har

end ScopeLvmQAsmHarRun
