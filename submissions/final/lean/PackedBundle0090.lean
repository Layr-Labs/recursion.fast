import LvmSchedule
import PackedBundle0037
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

end Lvm

end ScopeLvmDecideV0
