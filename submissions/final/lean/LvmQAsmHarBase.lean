import LvmDecide
import LvmQRingG
import LvmQLinkSigma
import LvmQSumcheckCore
import LvmLoopMleFast
import LvmQSigHdr

section
-- LvmQAsmHarRun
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

end

-- New for lvm (HAR): the interface between Q_arith's phase gadgets and `F`'s phases: the claims as
-- circuit cells (`CClaim`), the phase-replay statement (`Replays`), table shapes (`TShape`), and the
-- binding of the node program's stream cells to `Σ` (`streamed_sigma`).

/-!
# Q_arith's phase interface

* **`Replays c M sig F g p P P' R`**: wherever the gadget `g`'s rows hold and assert (`Ok`, the gate
  on), `F` run from any state at position `P` (`pos s = s.ent + s.msg`) with `ok` keeps `ok`, ends at
  position `P'`, and its result is related by `R` to the gadget's output. Every phase family proves
  its phase in this form (soundness direction, BLUEPRINT §4.6 `Q_arith_eq`); `harith` composes them.
* **`CClaim`**: a claim of phase 8 as cells: its commitment, its weight's form (a point claim, a
  ring-switch claim, a sum of point claims) with the point/coefficient cells, its value cell.
  `CClaim.val M` is the `F`-side claim (`BlockClaim.point`, the ring weight closure of `ringSwitch`/
  `chLink0`, `sumClaim`) with the cells' values: a phase proves `claims.map (CClaim.val M) = F's claims`.
* **`TShape`**: what a table contributes to the table phase other than its fixed columns' closed
  forms (height, constraints, keys, column kinds); the circuit is built from shapes (`Tab.shape`).
* **`streamed_sigma`**: the node program's stream cells (`InMapN.stream`) are `Σ`'s lanes.
-/

set_option autoImplicit false

namespace Lvm.Har

open RecursionFast Lvm Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm.M3 Lvm.Replay Lvm.Q1 DM

/-! ## Replaying a phase -/

/-- **A gadget replays a phase of `F`** (soundness direction). -/
def Replays {α β : Type} (c : Ctx) (M : Mem) (sig : ByteArray) (F : DM α) (g : BM β) (p : Ptr)
    (P P' : Nat) (R : α → β → Prop) : Prop :=
  Lvm.QSig.Ok c M g p → ∀ s : RS, pos s = P → s.ok = true →
    (F sig s).2.ok = true ∧ pos (F sig s).2 = P' ∧ R (F sig s).1 (g p).1

/-! ## Claims as cells -/

/-- The weight form of a claim. -/
inductive CW where
  /-- `BlockClaim.point blk z v`: the block's extension at the point `z`. -/
  | point (blk : Placement) (z : List Cell)
  /-- A ring-switch claim `⟨blk, fun x => ringWeight pt x cs, v⟩` (`ringSwitch`, `chLink0`). -/
  | ring (blk : Placement) (pt cs : List Cell)
  /-- `sumClaim nu parts v` (`ksLink0`): coefficient, block, point per part. -/
  | sum (nu : Nat) (parts : List (Cell × Placement × List Cell))

/-- A claim of phase 8 as cells. -/
structure CClaim where
  /-- The commitment. -/
  com : Com
  /-- The weight. -/
  cw : CW
  /-- The value. -/
  value : Cell


/-- **The claim a `CClaim` stands for** in memory `M`. -/
def CClaim.val (M : Mem) (cc : CClaim) : Com × BlockClaim :=
  (cc.com, match cc.cw with
    | .point blk z => BlockClaim.point blk (vs M z) (cc.value.val M)
    | .ring blk pt cs => ⟨blk, fun x => ringWeight (vs M pt) x (vs M cs), cc.value.val M⟩
    | .sum nu parts => sumClaim nu (parts.map fun (k, blk, z) => (k.val M, blk, vs M z)) (cc.value.val M))

/-! ## Table shapes -/

/-- A table without its fixed columns' contents. -/
structure TShape where
  /-- Log-height. -/
  τ : Nat
  /-- Column kinds: a committed column's placement, `none` for a fixed column. -/
  cols : List (Option (Bool × Nat))
  /-- Constraints. -/
  cons : List CPoly
  /-- Reads. -/
  reads : List (Key × Nat)
  /-- Seeds. -/
  seeds : List (Key × Nat)

/-- A column's kind. -/
def colKind : ColSrc → Option (Bool × Nat)
  | .com rec off => some (rec, off)
  | .fix _ _ => none

/-- The shape of a table. -/
def _root_.Lvm.M3.Tab.shape (t : Tab) : TShape := ⟨t.τ, t.cols.map colKind, t.cons, t.reads, t.seeds⟩

/-! ## The stream -/

/-- `Σ`'s lane `j` is the stream's lane `j` (inside the hashed bytes). -/
theorem kAt_sigma (p : Params) (ws : List Word) (j : Nat) (hj : 8 * j + 8 ≤ hashedLen p)
    (hl : j < ws.length) : kAt (sigma p ws) (8 * j) = laneK ws j := by
  have hb : ∀ i < 8, (sigma p ws).get! (8 * j + i) = (wordsBytes ws).getD (8 * j + i) 0 := by
    intro i hi
    rw [get!_bl, sigma, bl_mk, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take, if_pos (by (clear * - hj hi; omega))]
  have e : (List.range 8).map (fun i => (sigma p ws).get! (8 * j + i)) = wordBytes (ws.getD j 0) := by
    have hwb := wordsBytes_slice ws j 1
    rw [List.take_one, show (ws.drop j).head? = some (ws.getD j 0) by
      simp [List.getD_eq_getElem?_getD, List.head?_drop, List.getElem?_eq_getElem hl]] at hwb
    simp only [Option.toList_some] at hwb
    rw [show wordsBytes [ws.getD j 0] = wordBytes (ws.getD j 0) by simp [wordsBytes]] at hwb
    rw [← hwb]
    refine List.ext_getElem (by simp [wordsBytes_length]; (clear * - hl; omega)) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, hb i h1, List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
    · rfl
  have hu : (laneAt (sigma p ws) (8 * j)).toNat = (ws.getD j 0).toNat := by
    show u64At (sigma p ws) (8 * j) = _
    rw [u64At_eq, e, ofLE_wordBytes]
  unfold kAt laneK
  congr 1
  apply UInt64.toNat.inj
  rw [hu]
  rfl

/-- **The stream cells are `Σ`'s lanes** (the node program's stream region at cell `0`). -/
theorem streamed_sigma {M : Mem} (p : Params) (ws : List Word) {N T : Nat}
    (hst : ∀ j < N, M.k j = laneK ws j) (hTN : T ≤ N) (hT : 8 * T ≤ hashedLen p) (hl : T ≤ ws.length) :
    Streamed M (sigma p ws) T := fun j hj =>
  (hst j (by (clear * - hTN hj; omega))).trans (kAt_sigma p ws j (by (clear * - hT hj; omega)) (by (clear * - hl hj; omega))).symm

end Lvm.Har
