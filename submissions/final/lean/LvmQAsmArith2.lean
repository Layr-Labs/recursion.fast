import LvmQAsmArith2P47
import LvmQAsmHarBase
import LvmQAsmArith2Bus
import LvmQAsmArith2WhirG
import LvmQAsmArith2WhirBasis
import LvmQShapeB
import LvmQAsmArith2Tab
import LvmQBusBase
import LvmQAcc
import LvmQAsmTabs
import LvmQRingG
import LvmQAsmBorrow
import LvmQSigDefs
import LvmQWhirBatch

section
-- LvmQAsmArith2WhirPD
section
-- LvmQAsmArith2WhirD
section
-- LvmQAsmArith2WhirOk
-- Moved out of `LvmQAsmArith2WhirLS` (`okb`) and `LvmQAsmArith2WhirGS` (`adv_e_le`) (lvm2 roll 8, wave L, L-W; a pure
-- move): the two pointer/`Ok` lemmas that the typed HAR (`LvmQTypedHar*`) reads through the B program's definitions'
-- path, so that path need not import `LvmQAsmArith2WhirLS` (a shorter build critical path).

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build DM

variable {c : Ctx} {M : Mem}

theorem adv_e_le (p : Ptr) (δ : List Seg) : p.e ≤ (p.adv δ).e := Nat.le_add_right _ _

theorem okb {α β : Type} {m : BM α} {f : α → BM β} {p : Ptr} (h : Lvm.QSig.Ok c M (m >>= f) p) :
    Lvm.QSig.Ok c M m p ∧ Lvm.QSig.Ok c M (f (m p).1) (p.adv (m p).2) := by
  obtain ⟨h1, h2⟩ := h
  rw [hold_bind] at h1; rw [assert_bind] at h2
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

end Lvm.Har

end

section
-- LvmQAsmArith2WhirL
-- New for lvm (HAR-WH): the levels of one stacked WHIR opening as one gadget (`levelsG`, the
-- circuit's `whirLevels`) and its static checks (`lvOk`).

/-!
# The levels of a stacked opening

`levelsG C pc zc oc g zk bas Ls i f V q gl` is `F`'s `whirLevels` on the levels `Ls` (level `i` of the
opening, `f` fold challenges before it, first lane `V`, running quadratic `q`, glued claims `gl` as
`(λ, W)` cells): per level the fold rounds (`roundsG`), `λ`, its powers, the fold `eq` table
(reversed at level 0), the row folds and the enforced sum (`foldsG`), the intro polynomial and the
glue, the roots/inverses and the column weight (`colWG`); at the final level the tail rounds, the
residual's evaluation (`mleFold`), the weight `basis + Σ λ_i W_i` (`wsumG`) and the terminal check
under the gate `g`. All fold and tail challenges are the `E` cells `pc + k` (`chLanes`' order).

`lvOk C T Ls i f V` is the static side: message logs, row strides, at level 0 a fold `ℓ ≥ 1` and a
leaf of at most `2^ℓ` words, position chunks covering `t`, coordinate chunks covering `κ`, lanes
below `T`, final `κ ≥ 1`. (At `ℓ = 0` the reversed table is the existing one-cell table, so the
window would not start after the level's zero cells; no shipped level folds 0 variables.)

A level-0 leaf of `w < 2^ℓ` words (the stack's occupied lanes, `Level.row = 8w`) is folded against a
window of the reversed `eq` table followed by `2^ℓ − w` zero cells (`lvPre`), so that the loop keeps
its `2^ℓ` iterations and word `k` meets `eq[w − 1 − k]`, `F`'s `foldRow0` of `w` words.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build

/-- The static configuration of one stacked opening. -/
structure SCfg where
  /-- The WHIR levels. -/
  levels : List Level
  /-- The stack's variables. -/
  nu : Nat
  /-- The first lane: the opening starts at position `8 U`. -/
  U : Nat
  /-- Level `i`'s positions are the `K` cells `pb i + j`. -/
  pb : Nat → Nat
  /-- Level `i`'s position chunks (logs). -/
  pch : Nat → List Nat
  /-- Level `i`'s coordinate chunks for its column weight (logs, `Σ 2^c = κ`). -/
  cch : Nat → List Nat
  /-- The PoW bits per level (PI-GRIND; `0`: no grinding). -/
  g : Nat
  /-- The OOD items after each next cap (JB-L §3; J1: `C_main`). -/
  ood : Bool
  /-- Level `i`'s PoW field: the `K` cell `pw i` holds lane 2 of its PoW challenge's answer below `2^(64−g)`
  (a `BITS` field, `powSpec`). -/
  pw : Nat → Nat

/-- `Σ 2^a`. -/
def pw (as : List Nat) : Nat := (as.map (2 ^ ·)).sum

/-- The PoW check of level `i` (PI-GRIND): lane 2 of the PoW challenge's answer (lane `V2 − 2`) equals
the `BITS` field `pw i` (gated); nothing without grinding. -/
def powG (C : SCfg) (V2 i : Nat) (g : Cell) : BM Unit :=
  if C.g = 0 then pure () else assertEq (kc (V2 - 2)) (kc (C.pw i)) g

/-- **One level up to its column weight**: the fold rounds, `λ` and its powers, the fold `eq` table,
the row folds and the enforced sum, the intro polynomial; with the OOD items (`C.ood`, a next level),
the OOD point (`κ` loads), its answer and intro polynomial, `λ²`, and the glue `q + λ·intro_ood + λ²·intro`
(else `q + λ·intro`); the roots/inverses and the column weight; the OOD weight `eq(z, ·)` at the point's
suffix; with grinding (`C.g ≠ 0`), the PoW check: lane 2 of the PoW answer equals the `BITS` field `pw i`
(gated). The running quadratic after the glue and the glued `(scalar, weight)` cells. -/
def lvPre (C : SCfg) (pc : Nat) (zc oc g : Cell) (zk : Nat) (L : Level) (nxt : Option Level)
    (i f V : Nat) (q : Cell × Cell × Cell) : BM ((Cell × Cell × Cell) × List (Cell × Cell)) := do
  let ll := lvLanes C.g C.ood L nxt V
  let q ← roundsG pc f V L.fold q
  let lam ← ldEW (ll.V3 + 5)
  let lp ← pows (Nat.clog 2 (pw (C.pch i))) lam oc zc
  let er0 ← eqTab (fun j => ec (pc + f + j)) zc oc (decide (L.level = 0)) L.fold
  -- A level-0 leaf of `w < 2^ℓ` words (the stack's occupied lanes) is folded by the window `er0 + z`
  -- of the reversed table and the `z = 2^ℓ − w` zero cells after it: word `k < w` meets
  -- `eq[w − 1 − k]`, and the `z` lanes the loop reads past the leaf meet zero cells.
  let er ← if L.level = 0 ∧ L.row / 8 < 2 ^ L.fold then do
      let _ ← seqAll ((List.range (2 ^ L.fold - L.row / 8)).map fun _ => lin .E 0 0 zc zc)
      pure (er0 + (2 ^ L.fold - L.row / 8))
    else pure er0
  let enf ← foldsG (decide (L.level = 0)) L.fold (ll.V4 + 1) (oStr L) er lp L.t zc 0 (C.pch i)
  let it ← rdQ ll.V5 enf
  let cp ← getPtr
  iwConsts L.kappa g
  let W ← colWG (C.cch i) (pc + (f + L.fold)) (cp.k + L.kappa) cp.k lp (C.pb i) L.t zc zk 0 (C.pch i)
  powG C ll.V2 i g
  if C.ood && nxt.isSome then do
    let zb ← preloadG ((List.range L.kappa).map fun j => ll.Vc + 9 * j + 5)
    let y ← ldEW (ll.Vc + 9 * L.kappa + 5)
    let io ← rdQ (ll.Vc + 9 * L.kappa + 3) y
    let lam2 ← mulAdd .E lam lam zc
    let q ← glueG lam q io
    let q ← glueG lam2 q it
    let Wo ← eqZG zc ((List.range L.kappa).map fun j => (ec (zb + j), ec (pc + (f + L.fold) + j))) oc
    pure (q, [(lam, Wo), (lam2, W)])
  else do
    let q ← glueG lam q it
    pure (q, [(lam, W)])

/-- **The levels from level `i`** (see the module doc). -/
def levelsG (C : SCfg) (pc : Nat) (zc oc g : Cell) (zk : Nat) (bas : Cell) :
    List Level → Nat → Nat → Nat → Cell × Cell × Cell → List (Cell × Cell) → BM Unit
  | [], _, _, _, _, _ => pure ()
  | L :: rest, i, f, V, q, gl => do
    let r ← lvPre C pc zc oc g zk L rest.head? i f V q
    match rest with
    | [] => do
      let ll := lvLanes C.g C.ood L none V
      let tgt ← tailG pc (f + L.fold) ll.V6 L.kappa r.1
      let mle ← mleFold L.kappa (ll.V1 + 5) (fun j => ec (pc + (f + L.fold) + j))
      let w ← wsumG bas (gl ++ r.2)
      terminalCheck w mle tgt g
    | N :: rest' =>
      levelsG C pc zc oc g zk bas (N :: rest') (i + 1) (f + L.fold) (lvLanes C.g C.ood L (some N) V).V6 r.1
        (gl ++ r.2)

/-- **The static checks of the levels from level `i`.** -/
def lvOk (C : SCfg) (T : Nat) : List Level → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | L :: rest, i, f, V =>
    let ll := lvLanes C.g C.ood L rest.head? V
    decide (f + L.fold + L.kappa = C.nu) && decide (L.row % 8 = 0) &&
    decide (L.level ≠ 0 ∨ (0 < L.fold ∧ L.row / 8 ≤ 2 ^ L.fold)) && decide (1 ≤ L.t) &&
    decide (L.t ≤ pw (C.pch i)) &&
    (List.range (C.pch i).length).all (fun k => decide (pw ((C.pch i).take k) < L.t)) &&
    decide (csum (C.cch i) = L.kappa) &&
    decide (ll.V4 + 1 + oStr L * (L.t - 1) + 3 * 2 ^ L.fold + 2 < T) &&
    decide (ll.V6 + 15 * (L.kappa - 1) + 8 < T) && decide (1 ≤ L.kappa) && decide (C.g ≤ 64) &&
    match rest with
    | [] => true
    | N :: rest' => lvOk C T (N :: rest') (i + 1) (f + L.fold) ll.V6

/-- The values of the challenge cells: `F`'s point (`s.folds ++ tailFolds` at the end). -/
def ptv (M : Mem) (pc ν : Nat) : List FE := (List.range ν).map fun k => M.e (pc + k)

end Lvm.Har

end

-- Moved out of `LvmQAsmArith2Whir` (lvm2 roll 8, wave L, L-W; a pure move): the definitions of phases 8–9's gadgets
-- (`stackGWG`, `stackGW`, `LayOk`, `StackOk`, `stackGZ`, `onCom`, `openG`, `claimsT`), so that the B program's
-- definitions do not wait for `LvmQAsmArith2WhirLS`'s proofs (a shorter build critical path). The proofs stay in
-- `LvmQAsmArith2Whir`. It imports `LvmQAsmArith2WhirOk` (`okb`, `adv_e_le`), which the typed HAR reads along this path.

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build DM

/-- The first level's fold (`whirLevels`' `laneFolds`). -/
def SCfg.lf (C : SCfg) : Nat := (C.levels.head?.map (·.fold)).getD 0

/-- **One stacked opening, generic in its batching** (roll 7, CR-Q): `pre` runs first (`C_main`'s shape cell
and muxed claims), then the challenges, the batching powers (`n` claims), the target `tg`, the basis point's
copies, the basis `bg`, the levels. -/
def stackGWG {β : Type} (C : SCfg) (n : Nat) (pre : BM β) (tg : β → Nat → BM Cell)
    (bg : β → Nat → Nat → BM Cell) (zc oc g : Cell) : BM Unit := do
  let w ← pre
  let pc ← preloadG (chLanes C.g C.ood C.levels (C.U + 15))
  let sb ← ldEW (C.U + 5)
  let sp ← pows (Nat.clog 2 n) sb oc zc
  let tgt ← tg w sp
  let pt := (List.range C.nu).map fun k => ec (pc + k)
  let xb ← copiesG (pt.drop C.lf ++ pt.take C.lf)
  let bas ← bg w sp xb
  let zk ← const .K 0 g
  let q ← rdQ (C.U + 9) tgt
  levelsG C pc zc oc g zk.n bas C.levels 0 0 (C.U + 15) q []

/-- **One stacked opening** (see the module doc). -/
def stackGW (C : SCfg) (cl : List CClaim) (zc oc g : Cell) : BM Unit :=
  stackGWG C cl.length (pure ()) (fun _ sp => targetG cl sp zc) (fun _ sp xb => basisG C.nu cl sp xb zc oc g) zc oc g

/-- **The static layout checks of one stacked opening** (stream lanes below `T`). -/
def LayOk (C : SCfg) (T : Nat) : Bool :=
  lvOk C T C.levels 0 0 (C.U + 15) && (chLanes C.g C.ood C.levels (C.U + 15)).all (fun v => decide (v + 2 < T)) &&
    decide (C.U + 20 < T) && decide (C.lf ≤ C.nu)

/-- **The static checks of one stacked opening**: the layout and the claims' shapes. -/
def StackOk (C : SCfg) (cl : List CClaim) (T : Nat) : Bool := LayOk C T && ClaimsWF C.nu cl

section Z

open Lvm.QShape Lvm.Shape

/-- **`C_main`'s stacked opening in both shapes**: the shape cell `σ'` and the muxed claims (`pre`), the target
over the muxed values, the basis over the muxed point `x^σ` (`basisZ`). -/
def stackGZ (C : SCfg) (cl : List CClaim) (mb : List Cell) (zc oc g : Cell) : BM Unit :=
  stackGWG C cl.length
    (do
      let σ ← sigmaG mb zc
      let zs ← zClaimsG σ zc oc cl
      pure (σ, zs))
    (fun w sp => targetG (w.2.map (·.1)) sp zc)
    (fun w sp xb => do
      let ms ← muxPtG w.1 xb (List.range CMain.nu20)
      let xs ← copiesG ms
      basisZ w.2 sp xs zc oc w.1)
    zc oc g

end Z

/-- The claims of one commitment. -/
def onCom (cs : List CClaim) (com : Com) : List CClaim := cs.filter fun cc => cc.com == com

/-- **Phase 9** (M′, lvm2 roll 11 `S2GM`: the child has no `C_rec`, so no `C_rec` opening): `C_main`'s stacked
opening; with `zon` (the record has a small shape, `P20`) in both shapes (`stackGZ`, the child's shape cell from
`n' − 1`'s bits `mb`). -/
def openG (Cm : SCfg) (zon : Bool) (cs : List CClaim) (mb : List Cell) (zc oc g : Cell) : BM Unit := do
  if zon then stackGZ Cm (onCom cs .main) mb zc oc g else stackGW Cm (onCom cs .main) zc oc g

/-- The claims with their tails (the cells' closed forms, `tailC`). -/
def claimsT (M : Mem) (cs : List CClaim) : List (Com × BlockClaim × FE) :=
  cs.map fun cc => (cc.com, (cc.val M).2, Lvm.QShape.tailC M cc)

end Lvm.Har

end

-- Moved out of `LvmQAsmArith2WhirP` (lvm2 roll 8, wave L, L-W; a pure move): the configurations of phases 8–9
-- (`phByte`, `openU`, `pchOf`, `bitsDesc`, `cfgRec`, `cfgMain`), so that `LvmQAsmArith2` (the B program's Q_arith)
-- does not import the openings' proofs. Their static checks stay in `LvmQAsmArith2WhirP`.

set_option autoImplicit false

namespace Lvm.Har

open Lvm

/-- The byte offset of phase `ph`'s first trace entry. -/
def phByte (p : Params) (ph : Phase) : Nat := ((phaseFirst p).find? (·.1 == ph)).elim 0 (·.2.2)

/-- The start lane of phase 9 (M′, lvm2 roll 11 `S2GM`: no `C_rec`, so `C_main`'s opening is the `openMain`
phase, right after phase 7, which leaves four scalars pending). -/
def openU (p : Params) : Nat := (phByte p .openMain + 96) / 8

/-- Position chunks: `2^⌊log t⌋`, then the rest rounded up to a power of two. -/
def pchOf (t : Nat) : List Nat :=
  if 2 ^ Nat.log2 t = t then [Nat.log2 t] else [Nat.log2 t, Nat.clog 2 (t - 2 ^ Nat.log2 t)]

/-- The binary digits of `n < 64`, high first. -/
def bitsDesc (n : Nat) : List Nat := (List.range 6).reverse.filter fun b => n.testBit b

/-- `C_rec`'s opening (B1; dead at M′, where `recLevels = []`: kept for the bus path's statements). -/
def cfgRec (p : Params) (pb pw : Nat → Nat) : SCfg :=
  ⟨p.recLevels, p.nuRec, openU p, pb, fun i => pchOf (p.recLevels.getD i default).t,
    fun i => bitsDesc (p.recLevels.getD i default).kappa, p.grind, p.recOod, pw⟩

/-- `C_main`'s opening (M′: the only one; opening `i` is `C_main`'s level `i`). -/
def cfgMain (p : Params) (pb pw : Nat → Nat) : SCfg :=
  ⟨p.mainLevels, p.nuMain, openU p, pb, fun i => pchOf (p.mainLevels.getD i default).t,
    fun i => bitsDesc (p.mainLevels.getD i default).kappa, p.grind, p.mainOod, pw⟩

end Lvm.Har

end

section
-- LvmQAccSound
-- New for lvm (AC-Q): Q_acc's soundness as a replay of phase 3b (`accFold`), HAR's `Replays` form,
-- and the bridges from M3.real's `fixSent`/`pubCheck`/`tablePoint` to the table gadget's cells.

-- (GOLF2: 15 declarations that `certified` does not use moved verbatim to `LvmQAccSoundOff`, outside its import closure.)

-- ===== merged from `LvmQAccFacts` (GOLF module merge: `LvmQAccFacts.lean` is now a stub importing `LvmQAccSound`) =====
section
-- New for lvm (AC-Q): the proof of Q_acc's facts (`qacc_facts`).

set_option autoImplicit false

namespace Lvm.QAcc

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1

-- adapted from LvmQSigParts.ok_bind' (WP-12)
theorem adv_e_le (p : Ptr) (δ : List Seg) : p.e ≤ (p.adv δ).e := by
  simp only [Ptr.adv]; exact Nat.le_add_right _ _

theorem kc_val_one {M : Mem} {n : Nat} (h : M.k n = 1) : (kc n).val M = 1 := by
  show FE.ofK (M.k n) = 1; rw [h]; rfl

-- `horner`'s recursion on the concrete coefficient list must not be unfolded by unification.
end Lvm.QAcc
end
-- ===== end of `LvmQAccFacts` =====

/-!
# `qacc_sound`

**`qacc_sound`** (BLUEPRINT §12.5, §12.6 node level; HAR's `Replays` unfolded): where Q_acc's rows
and assertions hold with the gate on and the child's stream bound, `accFold` (phase 3b) run from
position `8 L` with `ok` keeps `ok` (its four checks: `pubCheck`, `h₀ = acc_in'.y`, `Σh = y_own`, the
zero scalar), ends at `8 z0 + 24` (phase 4's start), and its value is the current proof's `acc_in`
(`accC M pb`, its `PUB` cells). With `decideProg` that is `accOutOf Σ' = accIn x` and the child's
`pubCheck`. Hypotheses on `m` (`hfs`, `hpc`, `htp`) say that the evaluations `F` read are the table
gadget's cells; for `M3.real` they follow from `evals = evV M evc` (`fixSentR_evV`, `pubCheckR_evV`,
`tablePoint_evV`).
-/

set_option autoImplicit false

namespace Lvm.QAcc

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1 DM

variable {M : Mem}

/-! ## `dot` with the `eq` table -/

theorem sumE_eq (l : List FE) : sumE l = l.sum := by
  rw [sumE, foldl_add_id, zero_add]

/-! ## The soundness of Q_acc -/

/-! ## M3.real's evaluations as the table gadget's cells -/

/-- `tablePoint` on cells. -/
def tablePointC (evc : List (List Cell × List Cell)) : List Cell :=
  evc.foldl (fun r e => if r.length < e.1.length then e.1 else r) []

end Lvm.QAcc

end

-- New for lvm (HAR): the rest of Q_arith (`qarithRest`): phases 2–3 (bus, table sumcheck), the ring
-- switches and the claims, phases 8–9 (the stacked WHIR openings of `C_rec` and `C_main`).
-- (GOLF2 import pruning: dropped LvmQAsmHar47: unused by this module.)

-- (GOLF2: 37 declarations that `certified` does not use moved verbatim to `LvmQAsmArith2Off`, outside its import closure.)

-- ===== merged from `LvmQAsmData20` (GOLF module merge: `LvmQAsmData20.lean` is now a stub importing `LvmQAsmArith2`) =====
section
-- Generated by the WP-16a assembler (`qasm gen`, docs/lvm/tools/qasm/QAsm.lean): the placement record of
-- the node program (autoGroups, committed columns placed largest first from the free region). Do not edit.

set_option autoImplicit false

namespace Lvm.QAsm

open Lvm.Loop Lvm.M3

set_option maxRecDepth 200000 in
/-- The placement record (`QData`). -/
def data20 : QData where
  groups := [
    ⟨⟨.lin, .K, [.K, .K]⟩, 16, [(3, 0), (4, 16384), (82, 24576), (104, 32768), (18, 40960), (32, 45056), (128, 49152), (147, 53248), (276, 57344), (312, 61440)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 15, [(46, 0), (75, 2048), (87, 4096), (97, 6144), (109, 8192), (166, 10240), (277, 12288), (314, 14336), (1463, 16384), (1479, 18432), (0, 20480), (83, 21504), (92, 22528), (105, 23552), (114, 24576), (171, 25600), (203, 26624), (316, 27648), (9, 28672), (19, 29184), (23, 29696), (33, 30208), (37, 30720), (51, 31232), (65, 31744), (119, 32256)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 14, [(129, 0), (133, 512), (138, 1024), (148, 1536), (152, 2048), (157, 2560), (185, 3072), (204, 3584), (301, 4096), (1233, 4608), (1255, 5120), (1307, 5632), (1531, 6144), (1553, 6656), (1607, 7168), (1, 7680), (2, 7936), (10, 8192), (24, 8448), (38, 8704), (47, 8960), (88, 9216), (110, 9472), (120, 9728), (139, 9984), (158, 10240), (167, 10496), (190, 10752), (205, 11008), (239, 11264), (278, 11520), (306, 11776), (318, 12032), (330, 12288), (456, 12544), (1237, 12800), (1259, 13056), (1460, 13312), (1467, 13568), (1476, 13824), (1483, 14080), (1535, 14336), (1557, 14592), (11, 14848), (25, 14976), (39, 15104), (56, 15232), (70, 15360), (93, 15488), (115, 15616), (121, 15744), (140, 15872), (159, 16000), (172, 16128), (176, 16256)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 12, [(202, 0), (279, 128), (320, 256), (331, 384), (1230, 512), (1252, 640), (1304, 768), (1323, 896), (1528, 1024), (1539, 1152), (1550, 1280), (1561, 1408), (1604, 1536), (1611, 1664), (1623, 1792), (1671, 1920), (12, 2048), (26, 2112), (40, 2176), (52, 2240), (57, 2304), (66, 2368), (122, 2432), (134, 2496), (141, 2560), (153, 2624), (160, 2688), (177, 2752), (186, 2816), (201, 2880), (254, 2944), (322, 3008), (1241, 3072), (1263, 3136), (1311, 3200), (1672, 3264), (58, 3328), (178, 3360), (191, 3392), (200, 3424), (256, 3456), (280, 3488), (284, 3520), (288, 3552), (292, 3584), (296, 3616), (1320, 3648), (1453, 3680), (1620, 3712), (1627, 3744), (59, 3776), (71, 3792), (179, 3808), (199, 3824), (281, 3840), (285, 3856), (289, 3872), (293, 3888), (297, 3904), (302, 3920), (307, 3936), (308, 3952), (310, 3968), (324, 3984), (1220, 4000), (1297, 4016), (1327, 4032), (1518, 4048), (1597, 4064), (198, 4080), (209, 4088)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 7, [(215, 0), (221, 8), (227, 16), (233, 24), (248, 32), (303, 40), (1221, 48), (1519, 56), (1673, 64), (197, 72), (210, 76), (216, 80), (222, 84), (228, 88), (234, 92), (257, 96), (304, 100), (1454, 104), (1520, 108), (1598, 112), (195, 116), (196, 118), (211, 120), (217, 122), (223, 124), (229, 126)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 5, [(235, 0), (249, 2), (258, 4), (282, 6), (286, 8), (290, 10), (294, 12), (298, 14), (300, 16), (305, 18), (1222, 20), (1298, 22), (250, 24), (283, 25), (287, 26), (291, 27), (295, 28), (299, 29), (309, 30), (311, 31)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 3, [(326, 0), (553, 1), (1189, 2), (1269, 3), (1333, 4), (1424, 5), (1490, 6), (1568, 7)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 1, [(1632, 0), (1674, 1)]⟩,
    ⟨⟨.readd, .K, [.K]⟩, 14, [(5, 0)]⟩,
    ⟨⟨.readd, .K, [.K]⟩, 12, [(6, 0), (81, 2048), (103, 2560), (17, 3072), (31, 3328), (45, 3584), (127, 3840)]⟩,
    ⟨⟨.readd, .K, [.K]⟩, 9, [(146, 0), (165, 256)]⟩,
    ⟨⟨.readd, .K, [.K]⟩, 7, [(64, 0), (184, 64)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 15, [(7, 0), (84, 8192), (106, 12288), (313, 16384), (8, 20480), (20, 22528), (34, 24576), (130, 26624), (149, 28672), (315, 30720)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 14, [(48, 0), (85, 1024), (89, 2048), (107, 3072), (111, 4096), (168, 5120), (317, 6144), (21, 7168), (35, 7680), (76, 8192), (94, 8704), (98, 9216), (116, 9728), (131, 10240), (150, 10752), (173, 11264), (267, 11776), (13, 12288), (27, 12544), (41, 12800), (49, 13056), (53, 13312), (67, 13568), (90, 13824), (112, 14080), (123, 14336), (135, 14592), (142, 14848), (154, 15104), (161, 15360), (169, 15616), (187, 15872), (319, 16128)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 11, [(77, 0), (95, 128), (99, 256), (117, 384), (174, 512), (192, 640), (321, 768), (14, 896), (28, 960), (42, 1024), (54, 1088), (60, 1152), (68, 1216), (72, 1280), (124, 1344), (136, 1408), (143, 1472), (155, 1536), (162, 1600), (180, 1664), (188, 1728), (269, 1792), (323, 1856), (193, 1920), (61, 1952), (73, 1968), (181, 1984), (259, 2000), (271, 2016), (325, 2032)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 4, [(260, 0), (273, 4), (253, 8), (261, 9), (275, 10), (327, 11), (1270, 12), (1334, 13), (1491, 14), (1569, 15)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 0, [(1633, 0)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 15, [(86, 0), (108, 4096), (22, 8192), (36, 10240), (132, 12288), (151, 14336), (1464, 16384), (1480, 18432), (50, 20480), (91, 21504), (113, 22528), (170, 23552), (206, 24576), (78, 25600), (96, 26112), (100, 26624), (118, 27136), (175, 27648), (207, 28160), (266, 28672), (1234, 29184), (1256, 29696), (1308, 30208), (1532, 30720), (1554, 31232), (1608, 31744), (15, 32256), (29, 32512)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 12, [(43, 0), (55, 256), (69, 512), (79, 768), (101, 1024), (125, 1280), (137, 1536), (144, 1792), (156, 2048), (163, 2304), (189, 2560), (208, 2816), (1238, 3072), (1260, 3328), (1468, 3584), (1484, 3840)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 11, [(1536, 0), (1558, 256), (16, 512), (30, 640), (44, 768), (80, 896), (102, 1024), (126, 1152), (145, 1280), (164, 1408), (194, 1536), (240, 1664), (255, 1792), (1324, 1920)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 10, [(1540, 0), (1562, 128), (1612, 256), (1624, 384), (1675, 512), (62, 640), (74, 704), (182, 768), (241, 832), (268, 896), (1242, 960)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 8, [(1264, 0), (1312, 64), (63, 128), (183, 160), (242, 192), (1628, 224)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 7, [(243, 0), (262, 16), (270, 32), (1328, 48), (1676, 64), (212, 80), (218, 88), (224, 96), (230, 104), (236, 112), (244, 120)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 5, [(251, 0), (263, 8), (213, 16), (219, 20), (225, 24), (231, 28)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 4, [(237, 0), (245, 4), (272, 8), (214, 12), (220, 14)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 3, [(226, 0), (232, 2), (238, 4), (246, 6)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 2, [(252, 0), (264, 2)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 1, [(247, 0), (265, 1)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 0, [(274, 0)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 13, [(346, 0), (479, 2048), (1038, 4096), (361, 6144), (1286, 7168)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 12, [(1507, 0), (1512, 1024), (1586, 2048), (1640, 3072)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 11, [(1039, 0), (1339, 512), (347, 1024), (1291, 1280), (1591, 1536), (362, 1792), (509, 1920)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 10, [(1664, 0), (393, 128), (412, 192), (438, 256), (846, 320), (1023, 384), (1103, 448), (1130, 512), (328, 576), (329, 608), (394, 640), (455, 672), (536, 704), (706, 736), (735, 768), (770, 800), (805, 832), (1665, 864), (454, 896), (480, 912), (493, 928), (505, 944), (537, 960), (540, 976), (642, 992), (671, 1008)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 9, [(776, 0), (811, 16), (847, 32), (858, 48), (1104, 64), (1146, 80), (1177, 96), (1271, 112), (1338, 128), (1372, 144), (1492, 160), (1570, 176), (1638, 192), (494, 208), (499, 216), (506, 224), (563, 232), (573, 240), (584, 248), (596, 256), (607, 264), (613, 272), (625, 280), (636, 288), (654, 296), (665, 304), (677, 312), (689, 320), (700, 328), (707, 336), (718, 344), (729, 352), (736, 360), (741, 368), (753, 376), (764, 384), (771, 392), (788, 400), (799, 408), (806, 416), (817, 424), (829, 432), (840, 440), (1105, 448), (1190, 456), (1272, 464), (1373, 472), (1425, 480), (1493, 488), (1571, 496), (335, 504), (408, 508)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 7, [(419, 0), (460, 4), (500, 8), (554, 12), (567, 16), (574, 20), (590, 24), (597, 28), (619, 32), (626, 36), (643, 40), (648, 44), (655, 48), (672, 52), (683, 56), (690, 60), (712, 64), (719, 68), (747, 72), (754, 76), (777, 80), (782, 84), (789, 88), (812, 92), (823, 96), (830, 100), (852, 104), (1040, 108), (1106, 112), (1147, 116), (1178, 120), (1191, 124)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 6, [(1426, 0), (1494, 4), (409, 8), (420, 10), (461, 12), (541, 14), (555, 16), (575, 18), (585, 20), (598, 22), (608, 24), (614, 26), (627, 28), (637, 30), (656, 32), (666, 34), (678, 36), (691, 38), (701, 40), (720, 42), (730, 44), (742, 46), (755, 48), (765, 50), (790, 52), (800, 54), (818, 56), (831, 58), (841, 60), (1041, 62)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 5, [(1107, 0), (1148, 2), (1192, 4), (1219, 6), (1296, 8), (1427, 10), (1452, 12), (1495, 14), (1517, 16), (1572, 18), (1596, 20), (1639, 22), (336, 24), (397, 25), (462, 26), (510, 27), (556, 28), (564, 29), (568, 30), (576, 31)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 4, [(591, 0), (599, 1), (620, 2), (628, 3), (649, 4), (657, 5), (684, 6), (692, 7), (713, 8), (721, 9), (748, 10), (756, 11), (783, 12), (791, 13), (824, 14), (832, 15)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 3, [(853, 0), (1108, 1), (1149, 2), (1193, 3), (1273, 4), (1374, 5), (1428, 6), (1666, 7)]⟩,
    ⟨⟨.lin, .E, [.K, .K]⟩, 5, [(344, 0), (471, 16)]⟩,
    ⟨⟨.lin, .E, [.K, .K]⟩, 4, [(359, 0), (374, 8), (552, 10), (1043, 12), (332, 14), (380, 15)]⟩,
    ⟨⟨.lin, .E, [.K, .K]⟩, 1, [(457, 0), (511, 1)]⟩,
    ⟨⟨.lin, .E, [.K, .K]⟩, 0, [(533, 0)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 15, [(345, 0), (360, 16384), (472, 24576)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 14, [(473, 0), (474, 4096), (1419, 6144), (475, 8192), (1015, 9216), (1027, 10240), (476, 11264), (1028, 11776), (1365, 12288), (1641, 12800), (477, 13312), (1016, 13568), (1340, 13824), (1459, 14080), (1475, 14336), (1643, 14592), (381, 14848), (402, 14976), (542, 15104), (1229, 15232), (1251, 15360), (1303, 15488), (1342, 15616), (1380, 15744), (1445, 15872), (1449, 16000), (1469, 16128), (1485, 16256)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 11, [(1527, 0), (1549, 128), (1603, 256), (1645, 384), (342, 512), (382, 576), (452, 640), (468, 704), (1017, 768), (1029, 832), (1144, 896), (1187, 960), (1212, 1024), (1216, 1088), (1243, 1152), (1265, 1216), (1288, 1280), (1313, 1344), (1344, 1408), (1389, 1472), (1393, 1536), (1398, 1600), (1407, 1664), (1411, 1728), (1509, 1792), (1514, 1856), (1541, 1920), (1563, 1984)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 10, [(1588, 0), (1613, 64), (1647, 128), (383, 192), (395, 224), (403, 256), (848, 288), (1018, 320), (1030, 352), (1109, 384), (1319, 416), (1346, 448), (1420, 480), (1619, 512), (1649, 544), (333, 576), (458, 592), (478, 608), (512, 624), (521, 640), (538, 656), (543, 672), (708, 688), (737, 704), (772, 720), (807, 736), (849, 752), (874, 768), (1024, 784), (1031, 800), (1110, 816), (1207, 832), (1266, 848), (1293, 864), (1329, 880), (1348, 896), (1366, 912), (1381, 928), (1387, 944), (1405, 960), (1421, 976), (1455, 992), (1471, 1008)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 9, [(1486, 0), (1564, 16), (1593, 32), (1629, 48), (1651, 64), (343, 80), (384, 88), (495, 96), (507, 104), (522, 112), (580, 120), (603, 128), (632, 136), (644, 144), (661, 152), (673, 160), (696, 168), (709, 176), (725, 184), (738, 192), (760, 200), (773, 208), (778, 216), (795, 224), (808, 232), (813, 240), (836, 248), (863, 256), (875, 264), (1019, 272), (1111, 280), (1188, 288), (1208, 296), (1223, 304), (1245, 312), (1299, 320), (1315, 328), (1330, 336), (1350, 344), (1367, 352), (1384, 360), (1399, 368), (1422, 376), (1487, 384), (1521, 392), (1543, 400), (1599, 408), (1615, 416), (1630, 424), (1653, 432), (391, 440), (404, 444), (406, 448), (491, 452), (497, 456), (501, 460), (503, 464), (513, 468), (523, 472), (534, 476), (560, 480), (586, 484), (609, 488), (615, 492), (638, 496), (645, 500), (667, 504), (674, 508)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 8, [(679, 0), (702, 4), (731, 8), (743, 12), (766, 16), (779, 20), (801, 24), (814, 28), (819, 32), (842, 36), (876, 40), (1020, 44), (1032, 48), (1112, 52), (1209, 56), (1218, 60), (1225, 64), (1247, 68), (1267, 72), (1295, 76), (1352, 80), (1368, 84), (1402, 88), (1442, 92), (1451, 96), (1516, 100), (1523, 104), (1545, 108), (1565, 112), (1595, 116), (1631, 120), (1655, 124), (385, 128), (392, 130), (407, 132), (410, 134), (413, 136), (469, 138), (492, 140), (498, 142), (504, 144), (524, 146), (535, 148), (544, 150), (557, 152), (561, 154), (569, 156), (581, 158), (587, 160), (592, 162), (604, 164), (610, 166), (616, 168), (621, 170), (633, 172), (639, 174), (650, 176), (662, 178), (668, 180), (680, 182), (685, 184), (697, 186), (703, 188), (714, 190), (726, 192), (732, 194), (744, 196), (749, 198), (761, 200), (767, 202), (784, 204), (796, 206), (802, 208), (820, 210), (825, 212), (837, 214), (843, 216), (854, 218), (864, 220), (1021, 222), (1072, 224), (1145, 226), (1268, 228), (1331, 230), (1354, 232), (1369, 234), (1382, 236), (1400, 238), (1423, 240), (1443, 242), (1457, 244), (1473, 246), (1488, 248), (1525, 250), (1547, 252), (1566, 254)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 7, [(1601, 0), (1617, 2), (1657, 4), (334, 6), (421, 7), (423, 8), (425, 9), (427, 10), (429, 11), (431, 12), (451, 13), (453, 14), (459, 15), (470, 16), (570, 17), (582, 18), (593, 19), (605, 20), (622, 21), (634, 22), (651, 23), (663, 24), (686, 25), (698, 26), (715, 27), (727, 28), (750, 29), (762, 30), (785, 31), (797, 32), (826, 33), (838, 34), (855, 35), (865, 36), (868, 37), (870, 38), (872, 39), (880, 40), (882, 41), (884, 42), (886, 43), (888, 44), (890, 45), (892, 46), (894, 47), (896, 48), (898, 49), (900, 50), (902, 51), (904, 52), (906, 53), (908, 54), (910, 55), (912, 56), (914, 57), (916, 58), (918, 59), (920, 60), (922, 61), (924, 62), (926, 63), (928, 64), (930, 65), (932, 66), (934, 67), (936, 68), (938, 69), (940, 70), (942, 71), (944, 72), (946, 73), (948, 74), (950, 75), (952, 76), (954, 77), (956, 78), (958, 79), (960, 80), (962, 81), (964, 82), (966, 83), (968, 84), (970, 85), (972, 86), (974, 87), (976, 88), (978, 89), (980, 90), (982, 91), (984, 92), (986, 93), (988, 94), (990, 95), (992, 96), (994, 97), (996, 98), (998, 99), (1000, 100), (1002, 101), (1004, 102), (1006, 103), (1008, 104), (1010, 105), (1022, 106), (1045, 107), (1047, 108), (1049, 109), (1051, 110), (1053, 111), (1055, 112), (1057, 113), (1059, 114), (1061, 115), (1075, 116), (1077, 117), (1079, 118), (1081, 119), (1083, 120), (1085, 121), (1087, 122), (1089, 123), (1091, 124), (1093, 125), (1095, 126), (1115, 127)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 6, [(1117, 0), (1119, 1), (1121, 2), (1123, 3), (1143, 4), (1151, 5), (1153, 6), (1155, 7), (1157, 8), (1159, 9), (1161, 10), (1163, 11), (1165, 12), (1167, 13), (1169, 14), (1171, 15), (1173, 16), (1175, 17), (1179, 18), (1195, 19), (1197, 20), (1199, 21), (1201, 22), (1203, 23), (1205, 24), (1210, 25), (1214, 26), (1227, 27), (1244, 28), (1249, 29), (1278, 30), (1280, 31), (1282, 32), (1284, 33), (1290, 34), (1301, 35), (1314, 36), (1317, 37), (1332, 38), (1356, 39), (1370, 40), (1392, 41), (1410, 42), (1430, 43), (1432, 44), (1434, 45), (1436, 46), (1438, 47), (1440, 48), (1447, 49), (1470, 50), (1489, 51), (1499, 52), (1501, 53), (1503, 54), (1505, 55), (1511, 56), (1542, 57), (1567, 58), (1578, 59), (1580, 60), (1582, 61), (1584, 62), (1590, 63)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 1, [(1614, 0), (1659, 1)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 0, [(1667, 0)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 16, [(348, 0), (481, 16384), (363, 32768), (520, 40960), (1033, 45056), (1375, 49152), (1412, 53248), (349, 57344), (386, 59392), (439, 61440), (482, 63488)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 15, [(1012, 0), (1034, 2048), (1131, 4096), (1376, 6144), (1462, 8192), (1478, 10240), (364, 12288), (387, 13312), (441, 14336), (1133, 15360), (1287, 16384), (1388, 17408), (1391, 18432), (1406, 19456), (1409, 20480), (1508, 21504), (1513, 22528), (1587, 23552), (350, 24576), (443, 25088), (1097, 25600), (1135, 26112), (1176, 26624), (1232, 27136), (1254, 27648), (1306, 28160), (1358, 28672), (1385, 29184), (1390, 29696), (1530, 30208), (1552, 30720), (1606, 31232), (1642, 31744), (365, 32256), (398, 32512)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 13, [(414, 0), (445, 256), (483, 512), (514, 768), (525, 1024), (545, 1280), (558, 1536), (1137, 1792), (1174, 2048), (1236, 2304), (1258, 2560), (1292, 2816), (1341, 3072), (1403, 3328), (1408, 3584), (1413, 3840), (1429, 4096), (1466, 4352), (1482, 4608), (1534, 4864), (1556, 5120), (1592, 5376), (1644, 5632), (351, 5888), (399, 6016), (447, 6144), (515, 6272), (546, 6400), (559, 6528), (859, 6656), (1139, 6784), (1172, 6912), (1181, 7040), (1194, 7168), (1277, 7296), (1322, 7424), (1343, 7552), (1359, 7680), (1446, 7808), (1450, 7936), (1498, 8064)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 12, [(1538, 0), (1560, 128), (1577, 256), (1610, 384), (1622, 512), (1646, 640), (1661, 768), (337, 896), (352, 960), (366, 1024), (396, 1088), (415, 1152), (440, 1216), (442, 1280), (444, 1344), (446, 1408), (448, 1472), (449, 1536), (450, 1600), (463, 1664), (484, 1728), (526, 1792), (850, 1856), (860, 1920), (945, 1984), (991, 2048), (1035, 2112), (1084, 2176), (1096, 2240), (1098, 2304), (1132, 2368), (1134, 2432), (1136, 2496), (1138, 2560), (1140, 2624), (1141, 2688), (1142, 2752), (1170, 2816), (1182, 2880), (1206, 2944), (1213, 3008), (1217, 3072), (1240, 3136), (1262, 3200), (1289, 3264), (1310, 3328), (1345, 3392), (1360, 3456), (1377, 3520), (1414, 3584), (1441, 3648), (1510, 3712), (1515, 3776), (1589, 3840), (1648, 3904), (338, 3968), (353, 4000), (367, 4032), (388, 4064)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 11, [(422, 0), (437, 32), (464, 64), (527, 96), (539, 128), (710, 160), (739, 192), (774, 224), (809, 256), (861, 288), (943, 320), (963, 352), (989, 384), (1001, 416), (1011, 448), (1025, 480), (1036, 512), (1052, 544), (1062, 576), (1082, 608), (1094, 640), (1114, 672), (1129, 704), (1158, 736), (1168, 768), (1180, 800), (1183, 832), (1204, 864), (1347, 896), (1378, 928), (1394, 960), (1439, 992), (1496, 1024), (1626, 1056), (1650, 1088), (339, 1120), (368, 1136), (400, 1152), (424, 1168), (436, 1184), (465, 1200), (485, 1216), (496, 1232), (508, 1248), (516, 1264), (528, 1280), (577, 1296), (600, 1312), (629, 1328), (646, 1344), (658, 1360), (675, 1376), (693, 1392), (722, 1408), (757, 1424), (780, 1440), (792, 1456), (815, 1472), (833, 1488), (851, 1504), (873, 1520), (877, 1536), (913, 1552), (927, 1568), (941, 1584), (953, 1600), (961, 1616), (971, 1632), (979, 1648), (987, 1664), (999, 1680), (1009, 1696), (1026, 1712), (1050, 1728), (1060, 1744), (1070, 1760), (1080, 1776), (1092, 1792), (1099, 1808), (1116, 1824), (1128, 1840), (1156, 1856), (1166, 1872), (1202, 1888), (1274, 1904), (1285, 1920), (1294, 1936), (1326, 1952), (1335, 1968), (1349, 1984), (1386, 2000), (1395, 2016), (1404, 2032)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 10, [(1415, 0), (1437, 16), (1506, 32), (1573, 48), (1585, 64), (1594, 80), (1634, 96), (1652, 112), (1662, 128), (389, 144), (426, 152), (435, 160), (502, 168), (529, 176), (547, 184), (565, 192), (588, 200), (611, 208), (617, 216), (640, 224), (669, 232), (681, 240), (704, 248), (711, 256), (733, 264), (740, 272), (745, 280), (768, 288), (775, 296), (803, 304), (810, 312), (821, 320), (844, 328), (871, 336), (887, 344), (893, 352), (899, 360), (905, 368), (911, 376), (919, 384), (925, 392), (933, 400), (939, 408), (951, 416), (959, 424), (969, 432), (977, 440), (985, 448), (997, 456), (1007, 464), (1013, 472), (1048, 480), (1058, 488), (1071, 496), (1078, 504), (1090, 512), (1100, 520), (1118, 528), (1127, 536), (1154, 544), (1164, 552), (1184, 560), (1200, 568), (1275, 576), (1283, 584), (1351, 592), (1361, 600), (1383, 608), (1396, 616), (1416, 624), (1435, 632), (1504, 640), (1574, 648), (1583, 656), (1654, 664), (340, 672), (411, 676), (416, 680), (428, 684), (434, 688), (466, 692), (517, 696), (530, 700), (548, 704), (566, 708), (571, 712), (578, 716), (594, 720), (601, 724), (623, 728), (630, 732), (647, 736), (652, 740), (659, 744), (676, 748), (687, 752), (694, 756), (716, 760), (723, 764), (751, 768), (758, 772), (781, 776), (786, 780), (793, 784), (816, 788), (827, 792), (834, 796), (856, 800), (869, 804), (878, 808), (881, 812), (885, 816), (891, 820), (897, 824), (903, 828), (909, 832), (917, 836), (923, 840), (931, 844), (937, 848), (949, 852), (957, 856), (967, 860), (975, 864), (983, 868), (995, 872), (1005, 876), (1014, 880), (1037, 884), (1046, 888), (1056, 892), (1076, 896), (1088, 900), (1101, 904), (1120, 908), (1126, 912), (1152, 916), (1162, 920), (1185, 924), (1198, 928), (1276, 932), (1281, 936), (1336, 940), (1353, 944), (1362, 948), (1379, 952), (1401, 956), (1433, 960), (1502, 964), (1575, 968), (1581, 972), (1635, 976), (1656, 980), (417, 984), (430, 986), (433, 988), (467, 990), (549, 992), (579, 994), (589, 996), (602, 998), (612, 1000), (618, 1002), (631, 1004), (641, 1006), (660, 1008), (670, 1010), (682, 1012), (695, 1014), (705, 1016), (724, 1018), (734, 1020), (746, 1022)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 6, [(759, 0), (769, 2), (794, 4), (804, 6), (822, 8), (835, 10), (845, 12), (867, 14), (879, 16), (883, 18), (889, 20), (895, 22), (901, 24), (907, 26), (915, 28), (921, 30), (929, 32), (935, 34), (947, 36), (955, 38), (965, 40), (973, 42), (981, 44), (993, 46), (1003, 48), (1044, 50), (1054, 52), (1074, 54), (1086, 56), (1102, 58), (1122, 60), (1125, 62)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 5, [(1150, 0), (1160, 2), (1196, 4), (1279, 6), (1355, 8), (1363, 10), (1397, 12), (1417, 14), (1431, 16), (1500, 18), (1579, 20), (1636, 22), (1658, 24), (341, 26), (401, 27), (432, 28), (518, 29), (531, 30), (550, 31)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 4, [(572, 0), (595, 1), (624, 2), (653, 3), (688, 4), (717, 5), (752, 6), (787, 7), (828, 8), (857, 9), (862, 10), (1124, 11), (1186, 12), (1337, 13), (1357, 14), (1418, 15)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 2, [(1497, 0), (1576, 1), (1637, 2), (1660, 3)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 14, [(1444, 0), (1448, 8192)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 13, [(1211, 0), (1215, 4096)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 9, [(354, 0), (486, 128), (355, 256), (369, 320), (487, 384), (356, 448), (370, 480)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 6, [(488, 0), (357, 32), (371, 48)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 4, [(489, 0)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 3, [(372, 0)]⟩,
    ⟨⟨.assert0, .K, [.E, .K]⟩, 7, [(358, 0), (490, 32), (1113, 64), (373, 96), (562, 112), (866, 114), (405, 116), (418, 117), (519, 118), (532, 119), (551, 120), (583, 121), (606, 122), (635, 123), (664, 124), (699, 125), (728, 126), (763, 127)]⟩,
    ⟨⟨.assert0, .K, [.E, .K]⟩, 2, [(798, 0), (839, 1), (1042, 2), (1073, 3)]⟩,
    ⟨⟨.assert0, .K, [.E, .K]⟩, 1, [(1364, 0), (1663, 1)]⟩,
    ⟨⟨.lin, .E, [.K, .E]⟩, 4, [(375, 0)]⟩,
    ⟨⟨.lin, .E, [.K, .E]⟩, 2, [(376, 0)]⟩,
    ⟨⟨.muladd, .E, [.E, .K, .E]⟩, 13, [(1461, 0), (1477, 2048), (1063, 4096), (1231, 4608), (1253, 5120), (1305, 5632), (1529, 6144), (1551, 6656), (1605, 7168), (390, 7680), (1235, 7936)]⟩,
    ⟨⟨.muladd, .E, [.E, .K, .E]⟩, 11, [(1257, 0), (1465, 256), (1481, 512), (1533, 768), (1555, 1024), (1064, 1280), (1321, 1408), (1537, 1536), (1559, 1664), (1609, 1792), (1621, 1920)]⟩,
    ⟨⟨.muladd, .E, [.E, .K, .E]⟩, 9, [(1239, 0), (1261, 64), (1309, 128), (1668, 192), (1065, 256), (1625, 288), (377, 320), (1066, 336), (1325, 352), (1456, 368), (1472, 384), (1669, 400), (1067, 416), (1224, 424), (1246, 432), (1300, 440), (1316, 448), (1522, 456), (1544, 464), (1600, 472), (1616, 480), (1068, 488), (1226, 492), (1248, 496), (1524, 500), (1546, 504), (378, 508), (1069, 510)]⟩,
    ⟨⟨.muladd, .E, [.E, .K, .E]⟩, 4, [(1458, 0), (1474, 2), (1526, 4), (1548, 6), (1602, 8), (1618, 10), (1670, 12), (379, 14), (1228, 15)]⟩,
    ⟨⟨.muladd, .E, [.E, .K, .E]⟩, 1, [(1250, 0), (1302, 1)]⟩,
    ⟨⟨.muladd, .E, [.E, .K, .E]⟩, 0, [(1318, 0)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .K]⟩, 2, [(1371, 0)]⟩]
  gpl := [
    [5570560, 5636096, 5701632, 5767168, 5832704, 5898240],
    [7012352, 7045120, 7077888, 7110656, 7143424, 7176192],
    [8585216, 8601600, 8617984, 8634368, 8650752, 8667136],
    [9986048, 9990144, 9994240, 9998336, 10002432, 10006528],
    [10603520, 10603648, 10603776, 10603904, 10604032, 10604160],
    [10655872, 10655904, 10655936, 10655968, 10656000, 10656032],
    [10661728, 10661736, 10661744, 10661752, 10661760, 10661768],
    [10663824, 10663826, 10663828, 10663830, 10663832, 10663834],
    [8683520, 8699904, 8716288, 8732672, 8749056],
    [10010624, 10014720, 10018816, 10022912, 10027008],
    [10559488, 10560000, 10560512, 10561024, 10561536],
    [10604288, 10604416, 10604544, 10604672, 10604800],
    [7208960, 7241728, 7274496, 7307264],
    [8765440, 8781824, 8798208, 8814592],
    [10170368, 10172416, 10174464, 10176512],
    [10660384, 10660400, 10660416, 10660432],
    [10663932, 10663933, 10663934, 10663935],
    [7340032, 7372800, 7405568, 7438336, 7471104, 7503872, 7536640, 7569408],
    [10031104, 10035200, 10039296, 10043392, 10047488, 10051584, 10055680, 10059776],
    [10178560, 10180608, 10182656, 10184704, 10186752, 10188800, 10190848, 10192896],
    [10440704, 10441728, 10442752, 10443776, 10444800, 10445824, 10446848, 10447872],
    [10598400, 10598656, 10598912, 10599168, 10599424, 10599680, 10599936, 10600192],
    [10604928, 10605056, 10605184, 10605312, 10605440, 10605568, 10605696, 10605824],
    [10656064, 10656096, 10656128, 10656160, 10656192, 10656224, 10656256, 10656288],
    [10660448, 10660464, 10660480, 10660496, 10660512, 10660528, 10660544, 10660560],
    [10661776, 10661784, 10661792, 10661800, 10661808, 10661816, 10661824, 10661832],
    [10662568, 10662572, 10662576, 10662580, 10662584, 10662588, 10662592, 10662596],
    [10663836, 10663838, 10663840, 10663842, 10663844, 10663846, 10663848, 10663850],
    [10663936, 10663937, 10663938, 10663939, 10663940, 10663941, 10663942, 10663943],
    [9535488, 9543680, 9551872, 9560064, 9568256, 9576448, 9584640, 9592832, 9601024, 9609216],
    [10063872, 10067968, 10072064, 10076160, 10080256, 10084352, 10088448, 10092544, 10096640, 10100736],
    [10194944, 10196992, 10199040, 10201088, 10203136, 10205184, 10207232, 10209280, 10211328, 10213376],
    [10448896, 10449920, 10450944, 10451968, 10452992, 10454016, 10455040, 10456064, 10457088, 10458112],
    [10562048, 10562560, 10563072, 10563584, 10564096, 10564608, 10565120, 10565632, 10566144, 10566656],
    [10605952, 10606080, 10606208, 10606336, 10606464, 10606592, 10606720, 10606848, 10606976, 10607104],
    [10652544, 10652608, 10652672, 10652736, 10652800, 10652864, 10652928, 10652992, 10653056, 10653120],
    [10656320, 10656352, 10656384, 10656416, 10656448, 10656480, 10656512, 10656544, 10656576, 10656608],
    [10660576, 10660592, 10660608, 10660624, 10660640, 10660656, 10660672, 10660688, 10660704, 10660720],
    [10661840, 10661848, 10661856, 10661864, 10661872, 10661880, 10661888, 10661896, 10661904, 10661912],
    [10656640, 10656672, 10656704, 10656736, 10656768, 10656800, 10656832, 10656864],
    [10660736, 10660752, 10660768, 10660784, 10660800, 10660816, 10660832, 10660848],
    [10663852, 10663854, 10663856, 10663858, 10663860, 10663862, 10663864, 10663866],
    [10663944, 10663945, 10663946, 10663947, 10663948, 10663949, 10663950, 10663951],
    [7602176, 7634944, 7667712, 7700480, 7733248, 7766016, 7798784, 7831552, 7864320, 7897088, 7929856, 7962624],
    [8830976, 8847360, 8863744, 8880128, 8896512, 8912896, 8929280, 8945664, 8962048, 8978432, 8994816, 9011200],
    [10215424, 10217472, 10219520, 10221568, 10223616, 10225664, 10227712, 10229760, 10231808, 10233856, 10235904, 10237952],
    [10459136, 10460160, 10461184, 10462208, 10463232, 10464256, 10465280, 10466304, 10467328, 10468352, 10469376, 10470400],
    [10567168, 10567680, 10568192, 10568704, 10569216, 10569728, 10570240, 10570752, 10571264, 10571776, 10572288, 10572800],
    [10600448, 10600704, 10600960, 10601216, 10601472, 10601728, 10601984, 10602240, 10602496, 10602752, 10603008, 10603264],
    [10607232, 10607360, 10607488, 10607616, 10607744, 10607872, 10608000, 10608128, 10608256, 10608384, 10608512, 10608640],
    [10653184, 10653248, 10653312, 10653376, 10653440, 10653504, 10653568, 10653632, 10653696, 10653760, 10653824, 10653888],
    [10663868, 10663870, 10663872, 10663874, 10663876, 10663878, 10663880, 10663882, 10663884, 10663886, 10663888, 10663890],
    [10663952, 10663953, 10663954, 10663955, 10663956, 10663957, 10663958, 10663959, 10663960, 10663961, 10663962, 10663963],
    [5963776, 6029312, 6094848, 6160384, 6225920, 6291456, 6356992, 6422528, 6488064, 6553600, 6619136, 6684672, 6750208, 6815744, 6881280, 6946816],
    [7995392, 8028160, 8060928, 8093696, 8126464, 8159232, 8192000, 8224768, 8257536, 8290304, 8323072, 8355840, 8388608, 8421376, 8454144, 8486912],
    [9617408, 9625600, 9633792, 9641984, 9650176, 9658368, 9666560, 9674752, 9682944, 9691136, 9699328, 9707520, 9715712, 9723904, 9732096, 9740288],
    [10104832, 10108928, 10113024, 10117120, 10121216, 10125312, 10129408, 10133504, 10137600, 10141696, 10145792, 10149888, 10153984, 10158080, 10162176, 10166272],
    [10240000, 10242048, 10244096, 10246144, 10248192, 10250240, 10252288, 10254336, 10256384, 10258432, 10260480, 10262528, 10264576, 10266624, 10268672, 10270720],
    [10471424, 10472448, 10473472, 10474496, 10475520, 10476544, 10477568, 10478592, 10479616, 10480640, 10481664, 10482688, 10483712, 10484736, 10485760, 10486784],
    [10653952, 10654016, 10654080, 10654144, 10654208, 10654272, 10654336, 10654400, 10654464, 10654528, 10654592, 10654656, 10654720, 10654784, 10654848, 10654912],
    [10656896, 10656928, 10656960, 10656992, 10657024, 10657056, 10657088, 10657120, 10657152, 10657184, 10657216, 10657248, 10657280, 10657312, 10657344, 10657376],
    [10660864, 10660880, 10660896, 10660912, 10660928, 10660944, 10660960, 10660976, 10660992, 10661008, 10661024, 10661040, 10661056, 10661072, 10661088, 10661104],
    [10662600, 10662604, 10662608, 10662612, 10662616, 10662620, 10662624, 10662628, 10662632, 10662636, 10662640, 10662644, 10662648, 10662652, 10662656, 10662660],
    [9027584, 9043968, 9060352, 9076736, 9093120, 9109504, 9125888, 9142272, 9158656, 9175040, 9191424, 9207808, 9224192, 9240576],
    [9748480, 9756672, 9764864, 9773056, 9781248, 9789440, 9797632, 9805824, 9814016, 9822208, 9830400, 9838592, 9846784, 9854976],
    [10573312, 10573824, 10574336, 10574848, 10575360, 10575872, 10576384, 10576896, 10577408, 10577920, 10578432, 10578944, 10579456, 10579968],
    [10654976, 10655040, 10655104, 10655168, 10655232, 10655296, 10655360, 10655424, 10655488, 10655552, 10655616, 10655680, 10655744, 10655808],
    [10661120, 10661136, 10661152, 10661168, 10661184, 10661200, 10661216, 10661232, 10661248, 10661264, 10661280, 10661296, 10661312, 10661328],
    [10661920, 10661928, 10661936, 10661944, 10661952, 10661960, 10661968, 10661976, 10661984, 10661992, 10662000, 10662008, 10662016, 10662024],
    [10608768, 10608896, 10609024, 10609152, 10609280, 10609408],
    [10662664, 10662668, 10662672, 10662676, 10662680, 10662684],
    [10663892, 10663894, 10663896, 10663898, 10663900, 10663902],
    [10661344, 10661360, 10661376, 10661392, 10661408, 10661424, 10661440, 10661456, 10661472, 10661488],
    [10662688, 10662692, 10662696, 10662700, 10662704, 10662708, 10662712, 10662716, 10662720, 10662724],
    [9863168, 9871360, 9879552, 9887744, 9895936, 9904128, 9912320, 9920512, 9928704, 9936896, 9945088, 9953280, 9961472, 9969664],
    [10272768, 10274816, 10276864, 10278912, 10280960, 10283008, 10285056, 10287104, 10289152, 10291200, 10293248, 10295296, 10297344, 10299392],
    [10580480, 10580992, 10581504, 10582016, 10582528, 10583040, 10583552, 10584064, 10584576, 10585088, 10585600, 10586112, 10586624, 10587136],
    [10661504, 10661520, 10661536, 10661552, 10661568, 10661584, 10661600, 10661616, 10661632, 10661648, 10661664, 10661680, 10661696, 10661712],
    [10663904, 10663906, 10663908, 10663910, 10663912, 10663914, 10663916, 10663918, 10663920, 10663922, 10663924, 10663926, 10663928, 10663930],
    [10663964, 10663965, 10663966, 10663967, 10663968, 10663969, 10663970, 10663971, 10663972, 10663973, 10663974, 10663975, 10663976, 10663977],
    [10662728, 10662732, 10662736, 10662740, 10662744, 10662748, 10662752, 10662756, 10662760, 10662764, 10662768, 10662772, 10662776, 10662780]]
  afin := [9256960, 9273344, 9289728, 9306112, 9322496, 9338880, 9355264, 9371648, 9388032, 9404416, 9420800, 9437184, 9453568, 9469952, 9486336, 9502720, 9519104, 10487808, 10587648, 10588160, 10588672, 10589184, 10589696, 10590208, 10590720, 10591232, 10591744, 10592256, 10592768, 10593280, 10593792, 10594304, 10594816, 10595328, 10595840, 10596352, 10596864, 10597376, 10597888, 10663978, 10663979, 10663980, 10663981, 10488832, 9977856, 8519680]
  aval := 8552448
  bpl := [
    [10663982, 10663983, 10663984, 10663985, 10663986, 10663987, 10663988, 10663989, 10663990, 10663991, 10663992, 10663993, 10663994, 10663995, 10663996, 10663997, 10663998, 10663999, 10664000, 10664001, 10664002, 10664003, 10664004, 10664005, 10664006, 10664007, 10664008, 10664009, 10664010, 10664011, 10664012, 10664013, 10664014, 10664015, 10664016, 10664017, 10664018, 10664019, 10664020, 10664021, 10664022, 10664023, 10664024, 10664025, 10664026, 10664027, 10664028, 10664029, 10664030, 10664031, 10664032, 10664033, 10664034, 10664035, 10664036, 10664037, 10664038, 10664039, 10664040, 10664041, 10664042, 10664043, 10664044, 10664045, 10664046, 10664047, 10664048, 10664049, 10664050, 10664051, 10664052, 10664053, 10664054, 10664055, 10664056, 10664057, 10664058, 10664059, 10664060, 10664061, 10664062, 10664063, 10664064, 10664065],
    [10662784, 10662788, 10662792, 10662796, 10662800, 10662804, 10662808, 10662812, 10662816, 10662820, 10662824, 10662828, 10662832, 10662836, 10662840, 10662844, 10662848, 10662852, 10662856, 10662860, 10662864, 10662868, 10662872, 10662876, 10662880, 10662884, 10662888, 10662892, 10662896, 10662900, 10662904, 10662908, 10662912, 10662916, 10662920, 10662924, 10662928, 10662932, 10662936, 10662940, 10662944, 10662948, 10662952, 10662956, 10662960, 10662964, 10662968, 10662972, 10662976, 10662980, 10662984, 10662988, 10662992, 10662996, 10663000, 10663004, 10663008, 10663012, 10663016, 10663020, 10663024, 10663028, 10663032, 10663036, 10663040, 10663044, 10663048, 10663052, 10663056, 10663060, 10663064, 10663068, 10663072, 10663076, 10663080, 10663084, 10663088, 10663092, 10663096, 10663100, 10663104, 10663108, 10663112, 10663116, 10663120, 10663124, 10663128, 10663132, 10663136, 10663140, 10663144, 10663148, 10663152, 10663156, 10663160, 10663164, 10663168, 10663172, 10663176, 10663180, 10663184, 10663188, 10663192, 10663196, 10663200, 10663204, 10663208, 10663212, 10663216, 10663220, 10663224, 10663228, 10663232, 10663236, 10663240, 10663244, 10663248, 10663252, 10663256, 10663260, 10663264, 10663268, 10663272, 10663276, 10663280, 10663284, 10663288, 10663292, 10663296, 10663300],
    [10664066, 10664067, 10664068, 10664069, 10664070, 10664071, 10664072, 10664073, 10664074, 10664075, 10664076, 10664077, 10664078, 10664079, 10664080, 10664081, 10664082, 10664083, 10664084, 10664085, 10664086, 10664087, 10664088, 10664089, 10664090, 10664091, 10664092, 10664093, 10664094, 10664095, 10664096, 10664097, 10664098, 10664099, 10664100, 10664101, 10664102, 10664103, 10664104, 10664105, 10664106, 10664107, 10664108, 10664109, 10664110, 10664111, 10664112, 10664113, 10664114, 10664115, 10664116, 10664117, 10664118, 10664119, 10664120, 10664121, 10664122, 10664123, 10664124, 10664125, 10664126, 10664127, 10664128, 10664129, 10664130, 10664131, 10664132, 10664133, 10664134, 10664135, 10664136, 10664137, 10664138, 10664139, 10664140, 10664141],
    [10301440, 10303488, 10305536, 10307584, 10309632, 10311680, 10313728, 10315776, 10317824, 10319872, 10321920, 10323968, 10326016, 10328064, 10330112, 10332160, 10334208, 10336256, 10338304, 10340352, 10342400, 10344448, 10346496, 10348544, 10350592, 10352640, 10354688, 10356736, 10358784, 10360832, 10362880, 10364928, 10366976, 10369024, 10371072, 10373120, 10375168, 10377216, 10379264, 10381312, 10383360, 10385408, 10387456, 10389504, 10391552, 10393600, 10395648, 10397696, 10399744, 10401792, 10403840, 10405888, 10407936, 10409984, 10412032, 10414080, 10416128, 10418176, 10420224, 10422272, 10424320, 10426368, 10428416, 10430464, 10432512, 10434560, 10436608, 10438656],
    [10489856, 10490880, 10491904, 10492928, 10493952, 10494976, 10496000, 10497024, 10498048, 10499072, 10500096, 10501120, 10502144, 10503168, 10504192, 10505216, 10506240, 10507264, 10508288, 10509312, 10510336, 10511360, 10512384, 10513408, 10514432, 10515456, 10516480, 10517504, 10518528, 10519552, 10520576, 10521600, 10522624, 10523648, 10524672, 10525696, 10526720, 10527744, 10528768, 10529792, 10530816, 10531840, 10532864, 10533888, 10534912, 10535936, 10536960, 10537984, 10539008, 10540032, 10541056, 10542080, 10543104, 10544128, 10545152, 10546176, 10547200, 10548224, 10549248, 10550272, 10551296, 10552320, 10553344, 10554368, 10555392, 10556416, 10557440, 10558464],
    [10664142, 10664143, 10664144, 10664145, 10664146, 10664147, 10664148, 10664149, 10664150, 10664151, 10664152, 10664153, 10664154, 10664155, 10664156, 10664157, 10664158, 10664159, 10664160, 10664161, 10664162, 10664163, 10664164, 10664165, 10664166, 10664167, 10664168, 10664169, 10664170, 10664171, 10664172, 10664173, 10664174, 10664175, 10664176, 10664177, 10664178, 10664179, 10664180, 10664181, 10664182, 10664183, 10664184, 10664185, 10664186, 10664187, 10664188, 10664189, 10664190, 10664191, 10664192, 10664193, 10664194, 10664195, 10664196, 10664197, 10664198, 10664199, 10664200, 10664201, 10664202, 10664203, 10664204, 10664205, 10664206, 10664207, 10664208, 10664209, 10664210, 10664211, 10664212, 10664213, 10664214, 10664215, 10664216, 10664217, 10664218, 10664219, 10664220, 10664221, 10664222, 10664223, 10664224, 10664225, 10664226, 10664227, 10664228, 10664229, 10664230, 10664231, 10664232],
    [10609536, 10609664, 10609792, 10609920, 10610048, 10610176, 10610304, 10610432, 10610560, 10610688, 10610816, 10610944, 10611072, 10611200, 10611328, 10611456, 10611584, 10611712, 10611840, 10611968, 10612096, 10612224, 10612352, 10612480, 10612608, 10612736, 10612864, 10612992, 10613120, 10613248, 10613376, 10613504, 10613632, 10613760, 10613888, 10614016, 10614144, 10614272, 10614400, 10614528, 10614656, 10614784, 10614912, 10615040, 10615168, 10615296, 10615424, 10615552, 10615680, 10615808, 10615936, 10616064, 10616192, 10616320, 10616448, 10616576, 10616704, 10616832, 10616960, 10617088, 10617216, 10617344, 10617472, 10617600, 10617728, 10617856, 10617984, 10618112, 10618240, 10618368, 10618496, 10618624, 10618752, 10618880, 10619008, 10619136, 10619264, 10619392, 10619520, 10619648, 10619776, 10619904, 10620032, 10620160, 10620288, 10620416, 10620544, 10620672, 10620800, 10620928, 10621056, 10621184, 10621312, 10621440, 10621568, 10621696, 10621824, 10621952, 10622080, 10622208, 10622336, 10622464, 10622592, 10622720, 10622848, 10622976, 10623104, 10623232, 10623360, 10623488, 10623616, 10623744, 10623872, 10624000, 10624128, 10624256, 10624384, 10624512, 10624640, 10624768, 10624896, 10625024, 10625152, 10625280, 10625408, 10625536, 10625664, 10625792, 10625920, 10626048, 10626176, 10626304, 10626432, 10626560, 10626688, 10626816, 10626944, 10627072, 10627200, 10627328, 10627456, 10627584, 10627712, 10627840, 10627968, 10628096, 10628224, 10628352, 10628480, 10628608, 10628736, 10628864, 10628992, 10629120, 10629248, 10629376, 10629504, 10629632, 10629760, 10629888, 10630016, 10630144, 10630272, 10630400, 10630528, 10630656, 10630784, 10630912, 10631040, 10631168, 10631296, 10631424, 10631552],
    [10631680, 10631808, 10631936, 10632064, 10632192, 10632320, 10632448, 10632576, 10632704, 10632832, 10632960, 10633088, 10633216, 10633344, 10633472, 10633600, 10633728, 10633856, 10633984, 10634112, 10634240, 10634368, 10634496, 10634624, 10634752, 10634880, 10635008, 10635136, 10635264, 10635392, 10635520, 10635648, 10635776, 10635904, 10636032, 10636160, 10636288, 10636416, 10636544, 10636672, 10636800, 10636928, 10637056, 10637184, 10637312, 10637440, 10637568, 10637696, 10637824, 10637952, 10638080, 10638208, 10638336, 10638464, 10638592, 10638720, 10638848, 10638976, 10639104, 10639232, 10639360, 10639488, 10639616, 10639744, 10639872, 10640000, 10640128, 10640256, 10640384, 10640512, 10640640, 10640768, 10640896, 10641024, 10641152, 10641280, 10641408, 10641536, 10641664, 10641792, 10641920, 10642048, 10642176, 10642304, 10642432, 10642560, 10642688, 10642816, 10642944, 10643072, 10643200, 10643328, 10643456, 10643584, 10643712, 10643840, 10643968, 10644096, 10644224, 10644352, 10644480, 10644608, 10644736, 10644864, 10644992, 10645120, 10645248, 10645376, 10645504, 10645632, 10645760, 10645888, 10646016, 10646144, 10646272, 10646400, 10646528, 10646656, 10646784, 10646912, 10647040, 10647168, 10647296, 10647424, 10647552, 10647680, 10647808, 10647936, 10648064, 10648192, 10648320, 10648448, 10648576, 10648704, 10648832, 10648960, 10649088, 10649216, 10649344, 10649472, 10649600, 10649728, 10649856, 10649984, 10650112, 10650240, 10650368, 10650496, 10650624, 10650752, 10650880, 10651008, 10651136, 10651264, 10651392, 10651520, 10651648, 10651776, 10651904, 10652032, 10652160, 10652288, 10652416],
    [10657408, 10657440, 10657472, 10657504, 10657536, 10657568, 10657600, 10657632, 10657664, 10657696, 10657728, 10657760, 10657792, 10657824, 10657856, 10657888, 10657920, 10657952, 10657984, 10658016, 10658048, 10658080, 10658112, 10658144, 10658176, 10658208, 10658240, 10658272, 10658304, 10658336, 10658368, 10658400, 10658432, 10658464, 10658496, 10658528, 10658560, 10658592, 10658624, 10658656, 10658688, 10658720, 10658752, 10658784, 10658816, 10658848, 10658880, 10658912, 10658944, 10658976, 10659008, 10659040, 10659072, 10659104, 10659136, 10659168, 10659200, 10659232, 10659264, 10659296, 10659328, 10659360, 10659392, 10659424, 10659456, 10659488, 10659520, 10659552, 10659584, 10659616, 10659648, 10659680, 10659712, 10659744, 10659776, 10659808, 10659840, 10659872, 10659904, 10659936, 10659968, 10660000, 10660032, 10660064, 10660096, 10660128, 10660160, 10660192, 10660224, 10660256, 10660288, 10660320, 10660352],
    [10663304, 10663308, 10663312, 10663316, 10663320, 10663324, 10663328, 10663332, 10663336, 10663340, 10663344, 10663348, 10663352, 10663356, 10663360, 10663364, 10663368, 10663372, 10663376, 10663380, 10663384, 10663388, 10663392, 10663396, 10663400, 10663404, 10663408, 10663412, 10663416, 10663420, 10663424, 10663428, 10663432, 10663436, 10663440, 10663444, 10663448, 10663452, 10663456, 10663460, 10663464, 10663468, 10663472, 10663476, 10663480, 10663484, 10663488, 10663492, 10663496, 10663500, 10663504, 10663508, 10663512, 10663516, 10663520, 10663524, 10663528, 10663532, 10663536, 10663540, 10663544, 10663548, 10663552, 10663556, 10663560, 10663564, 10663568, 10663572, 10663576, 10663580, 10663584, 10663588, 10663592, 10663596, 10663600, 10663604, 10663608, 10663612, 10663616, 10663620, 10663624, 10663628, 10663632, 10663636, 10663640, 10663644, 10663648, 10663652, 10663656, 10663660, 10663664, 10663668, 10663672, 10663676, 10663680, 10663684, 10663688, 10663692, 10663696, 10663700, 10663704, 10663708, 10663712, 10663716, 10663720, 10663724, 10663728, 10663732, 10663736, 10663740, 10663744, 10663748, 10663752, 10663756, 10663760, 10663764, 10663768, 10663772, 10663776, 10663780, 10663784, 10663788, 10663792, 10663796, 10663800, 10663804, 10663808, 10663812, 10663816, 10663820],
    [10662032, 10662040, 10662048, 10662056, 10662064, 10662072, 10662080, 10662088, 10662096, 10662104, 10662112, 10662120, 10662128, 10662136, 10662144, 10662152, 10662160, 10662168, 10662176, 10662184, 10662192, 10662200, 10662208, 10662216, 10662224, 10662232, 10662240, 10662248, 10662256, 10662264, 10662272, 10662280, 10662288, 10662296, 10662304, 10662312, 10662320, 10662328, 10662336, 10662344, 10662352, 10662360, 10662368, 10662376, 10662384, 10662392, 10662400, 10662408, 10662416, 10662424, 10662432, 10662440, 10662448, 10662456, 10662464, 10662472, 10662480, 10662488, 10662496, 10662504, 10662512, 10662520, 10662528, 10662536, 10662544, 10662552, 10662560]]

end Lvm.QAsm
end
-- ===== end of `LvmQAsmData20` =====

-- ===== merged from `LvmQAsmData8` (GOLF module merge: `LvmQAsmData8.lean` is now a stub importing `LvmQAsmArith2`) =====
section
-- Generated by the WP-16a assembler (`qasm gen`, docs/lvm/tools/qasm/QAsm.lean): the placement record of
-- the node program (autoGroups, committed columns placed largest first from the free region). Do not edit.

set_option autoImplicit false

namespace Lvm.QAsm

open Lvm.Loop Lvm.M3

set_option maxRecDepth 200000 in
/-- The placement record (`QData`). -/
def data8 : QData where
  groups := [
    ⟨⟨.lin, .K, [.K, .K]⟩, 15, [(3, 0), (4, 16384), (278, 24576), (314, 28672)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 14, [(94, 0), (279, 2048), (316, 4096), (16, 6144), (99, 7168), (138, 8192), (207, 9216), (318, 10240), (104, 11264), (182, 11776), (208, 12288), (303, 12800), (1447, 13312), (0, 13824), (21, 14080), (50, 14336), (87, 14592), (95, 14848), (143, 15104), (194, 15360), (209, 15616), (243, 15872), (280, 16128)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 12, [(308, 0), (320, 256), (332, 512), (490, 768), (9, 1024), (17, 1152), (33, 1280), (55, 1408), (72, 1536), (88, 1664), (100, 1792), (116, 1920), (131, 2048), (139, 2176), (148, 2304), (160, 2432), (206, 2560), (281, 2688), (322, 2816), (333, 2944), (1241, 3072), (1513, 3200), (10, 3328), (43, 3392), (60, 3456), (77, 3520), (105, 3584), (121, 3648), (132, 3712), (175, 3776), (183, 3840), (205, 3904), (258, 3968), (324, 4032)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 10, [(1245, 0), (1302, 64), (1444, 128), (1517, 192), (1587, 256), (1, 320), (2, 352), (22, 384), (38, 416), (44, 448), (51, 480), (65, 512), (82, 544), (126, 576), (144, 608), (165, 640), (176, 672), (187, 704), (195, 736), (204, 768), (282, 800), (286, 832), (290, 864), (294, 896), (298, 928), (1238, 960), (1312, 992)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 9, [(1437, 0), (1451, 32), (1510, 64), (1603, 96), (26, 128), (34, 144), (56, 160), (66, 176), (73, 192), (109, 208), (117, 224), (149, 240), (153, 256), (161, 272), (170, 288), (188, 304), (203, 320), (260, 336), (283, 352), (287, 368), (291, 384), (295, 400), (299, 416), (304, 432), (309, 448), (310, 464), (312, 480), (326, 496)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 8, [(1231, 0), (1295, 16), (1299, 32), (1463, 48), (1500, 64), (1521, 80), (1577, 96), (1584, 112), (27, 128), (61, 136), (78, 144), (110, 152), (122, 160), (154, 168), (202, 176), (213, 184), (219, 192), (225, 200), (231, 208), (237, 216), (252, 224), (261, 232), (305, 240), (1232, 248)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 7, [(1257, 0), (1309, 8), (1501, 16), (1535, 24), (1591, 32), (1600, 40), (39, 48), (83, 52), (127, 56), (166, 60), (201, 64), (214, 68), (220, 72), (226, 76), (232, 80), (238, 84), (306, 88), (1261, 92), (1539, 96), (1607, 100), (1649, 104), (171, 108), (199, 110), (200, 112), (215, 114), (221, 116), (227, 118), (233, 120), (239, 122), (253, 124), (262, 126)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 5, [(284, 0), (288, 2), (292, 4), (296, 6), (300, 8), (302, 10), (307, 12), (1254, 14), (1438, 16), (1460, 18), (1502, 20), (1532, 22), (1578, 24), (1650, 26), (254, 28), (263, 29), (285, 30), (289, 31)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 4, [(293, 0), (297, 1), (301, 2), (311, 3), (313, 4), (328, 5), (585, 6), (1200, 7), (1267, 8), (1317, 9), (1407, 10), (1467, 11), (1473, 12), (1543, 13), (1549, 14), (1613, 15)]⟩,
    ⟨⟨.lin, .K, [.K, .K]⟩, 0, [(1651, 0)]⟩,
    ⟨⟨.readd, .K, [.K]⟩, 14, [(5, 0)]⟩,
    ⟨⟨.readd, .K, [.K]⟩, 11, [(6, 0)]⟩,
    ⟨⟨.readd, .K, [.K]⟩, 8, [(93, 0), (15, 128), (137, 192)]⟩,
    ⟨⟨.readd, .K, [.K]⟩, 6, [(49, 0), (181, 32)]⟩,
    ⟨⟨.readd, .K, [.K]⟩, 5, [(71, 0), (193, 16)]⟩,
    ⟨⟨.readd, .K, [.K]⟩, 4, [(32, 0), (115, 8)]⟩,
    ⟨⟨.readd, .K, [.K]⟩, 3, [(159, 0)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 14, [(7, 0), (315, 8192), (8, 12288), (317, 14336)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 12, [(96, 0), (319, 1024), (18, 2048), (101, 2560), (140, 3072), (269, 3584)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 11, [(97, 0), (106, 256), (184, 512), (321, 768), (19, 1024), (23, 1152), (52, 1280), (89, 1408), (102, 1536), (141, 1664), (145, 1792), (196, 1920)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 10, [(323, 0), (11, 128), (35, 192), (57, 256), (74, 320), (107, 384), (118, 448), (133, 512), (150, 576), (162, 640), (185, 704), (271, 768), (325, 832), (24, 896), (45, 928), (53, 960), (62, 992)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 9, [(79, 0), (90, 32), (123, 64), (146, 96), (177, 128), (197, 160), (12, 192), (36, 208), (40, 224), (58, 240), (67, 256), (75, 272), (84, 288), (119, 304), (128, 320), (134, 336), (151, 352), (163, 368), (167, 384), (189, 400), (264, 416), (273, 432), (327, 448), (28, 464), (46, 472), (63, 480), (80, 488), (111, 496), (124, 504)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 6, [(155, 0), (172, 8), (178, 16), (41, 24), (68, 28), (85, 32), (129, 36), (168, 40), (190, 44), (265, 48), (275, 52), (29, 56), (112, 58), (156, 60), (173, 62)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 3, [(257, 0), (266, 1), (277, 2), (329, 3), (1268, 4), (1318, 5), (1474, 6), (1550, 7)]⟩,
    ⟨⟨.assert0, .K, [.K, .K]⟩, 0, [(1614, 0)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 13, [(98, 0), (210, 1024), (20, 2048), (103, 2560), (142, 3072), (211, 3584), (268, 4096), (1448, 4608), (108, 5120), (186, 5376), (212, 5632), (25, 5888), (54, 6016), (147, 6144), (198, 6272), (244, 6400), (259, 6528), (1242, 6656), (1514, 6784), (37, 6912), (59, 6976), (76, 7040), (91, 7104), (120, 7168), (152, 7232), (164, 7296), (245, 7360), (270, 7424), (1246, 7488), (1303, 7552), (1518, 7616), (1588, 7680), (13, 7744), (64, 7776), (81, 7808), (92, 7840), (125, 7872), (135, 7904), (246, 7936), (1313, 7968), (1452, 8000), (1604, 8032), (14, 8064), (42, 8080), (47, 8096), (86, 8112), (130, 8128), (136, 8144), (169, 8160), (179, 8176)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 8, [(247, 0), (267, 16), (272, 32), (1464, 48), (1522, 64), (1652, 80), (48, 96), (69, 104), (174, 112), (180, 120), (191, 128), (216, 136), (222, 144), (228, 152), (234, 160), (240, 168), (248, 176), (255, 184), (1258, 192), (1536, 200), (1592, 208), (1653, 216), (30, 224), (70, 228), (113, 232), (157, 236), (192, 240), (217, 244), (223, 248), (229, 252)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 5, [(235, 0), (241, 4), (249, 8), (274, 12), (1262, 16), (1540, 20), (1608, 24), (31, 28), (114, 30)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 4, [(158, 0), (218, 2), (224, 4), (230, 6), (236, 8), (242, 10), (250, 12), (256, 14)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 2, [(1654, 0), (251, 2), (276, 3)]⟩,
    ⟨⟨.muladd, .K, [.K, .K, .K]⟩, 1, [(1468, 0), (1544, 1)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 13, [(513, 0), (1065, 2048), (359, 4096), (360, 5120), (387, 5632), (1619, 6144), (388, 6656), (1066, 6912), (1325, 7168), (1489, 7424), (361, 7680), (543, 7808), (1067, 7936), (1284, 8064)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 11, [(1566, 0), (362, 128), (389, 192), (446, 256), (472, 320), (878, 384), (1049, 448), (1134, 512), (1161, 576), (1289, 640), (1571, 704), (331, 768), (363, 800), (390, 832), (428, 864), (489, 896), (570, 928), (738, 960), (767, 992), (802, 1024), (837, 1056), (330, 1088), (364, 1104), (391, 1120), (429, 1136), (488, 1152), (514, 1168), (527, 1184), (539, 1200), (571, 1216), (574, 1232), (674, 1248), (703, 1264), (808, 1280), (843, 1296), (879, 1312), (890, 1328), (1068, 1344), (1135, 1360), (1177, 1376), (1190, 1392), (1269, 1408), (1344, 1424), (1475, 1440), (1494, 1456), (1551, 1472), (1618, 1488), (392, 1504), (528, 1512), (533, 1520), (540, 1528), (595, 1536), (605, 1544), (616, 1552), (628, 1560), (639, 1568), (645, 1576), (657, 1584), (668, 1592), (686, 1600), (697, 1608), (709, 1616), (721, 1624), (732, 1632), (739, 1640), (750, 1648), (761, 1656), (768, 1664), (773, 1672), (785, 1680), (796, 1688), (803, 1696), (820, 1704), (831, 1712), (838, 1720), (849, 1728), (861, 1736), (872, 1744), (1136, 1752), (1201, 1760), (1270, 1768), (1322, 1776), (1345, 1784), (1408, 1792), (1476, 1800), (1552, 1808), (1645, 1816), (337, 1824), (442, 1828), (453, 1832), (494, 1836), (534, 1840), (586, 1844), (599, 1848), (606, 1852), (622, 1856), (629, 1860), (651, 1864), (658, 1868), (675, 1872), (680, 1876), (687, 1880), (704, 1884), (715, 1888), (722, 1892), (744, 1896), (751, 1900), (779, 1904), (786, 1908), (809, 1912), (814, 1916), (821, 1920), (844, 1924), (855, 1928), (862, 1932), (884, 1936), (1069, 1940), (1137, 1944), (1178, 1948), (1202, 1952), (1323, 1956), (1409, 1960), (1477, 1964), (443, 1968), (454, 1970), (495, 1972), (575, 1974), (587, 1976), (607, 1978), (617, 1980), (630, 1982), (640, 1984), (646, 1986), (659, 1988), (669, 1990), (688, 1992), (698, 1994), (710, 1996), (723, 1998), (733, 2000), (752, 2002), (762, 2004), (774, 2006), (787, 2008), (797, 2010), (822, 2012), (832, 2014), (850, 2016), (863, 2018), (873, 2020), (1070, 2022), (1138, 2024), (1179, 2026), (1191, 2028), (1203, 2030), (1230, 2032), (1294, 2034), (1324, 2036), (1410, 2038), (1436, 2040), (1499, 2042), (1576, 2044), (338, 2046), (432, 2047)]⟩,
    ⟨⟨.loadE, .E, [.K, .K, .K]⟩, 5, [(496, 0), (544, 1), (588, 2), (596, 3), (600, 4), (608, 5), (623, 6), (631, 7), (652, 8), (660, 9), (681, 10), (689, 11), (716, 12), (724, 13), (745, 14), (753, 15), (780, 16), (788, 17), (815, 18), (823, 19), (856, 20), (864, 21), (885, 22), (1071, 23), (1139, 24), (1180, 25), (1192, 26), (1204, 27), (1411, 28), (1478, 29), (1553, 30), (1646, 31)]⟩,
    ⟨⟨.lin, .E, [.K, .K]⟩, 5, [(349, 0), (505, 16)]⟩,
    ⟨⟨.lin, .E, [.K, .K]⟩, 4, [(377, 0), (405, 8), (584, 10), (1073, 12), (334, 14), (409, 15)]⟩,
    ⟨⟨.lin, .E, [.K, .K]⟩, 1, [(491, 0), (545, 1)]⟩,
    ⟨⟨.lin, .E, [.K, .K]⟩, 0, [(567, 0)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 15, [(350, 0), (506, 8192), (351, 16384), (378, 20480), (507, 24576), (352, 28672), (379, 30720)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 13, [(508, 0), (353, 2048), (380, 3072), (509, 4096), (1043, 5120), (1053, 6144), (1400, 7168)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 12, [(381, 0), (510, 512), (1401, 1024), (354, 1536), (511, 1792), (1054, 2048), (1402, 2304), (1620, 2560), (355, 2816), (382, 2944), (410, 3072), (576, 3200), (1044, 3328), (1055, 3456), (1326, 3584), (1403, 3712), (1622, 3840), (356, 3968), (383, 4032)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 11, [(437, 0), (486, 64), (502, 128), (1045, 192), (1175, 256), (1197, 320), (1328, 384), (1355, 448), (1371, 512), (1377, 576), (1391, 640), (1395, 704), (1443, 768), (1624, 832), (344, 896), (357, 928), (384, 960), (411, 992), (880, 1024), (1046, 1056), (1056, 1088), (1140, 1120), (1237, 1152), (1330, 1184), (1378, 1216), (1429, 1248), (1453, 1280), (1509, 1312), (1626, 1344), (335, 1376), (345, 1392), (358, 1408), (385, 1424), (412, 1440), (430, 1456), (492, 1472), (512, 1488), (546, 1504), (555, 1520), (572, 1536), (577, 1552), (740, 1568), (769, 1584), (804, 1600), (839, 1616), (881, 1632), (908, 1648), (1047, 1664), (1050, 1680), (1057, 1696), (1141, 1712), (1218, 1728), (1223, 1744), (1247, 1760), (1264, 1776), (1298, 1792), (1332, 1808), (1369, 1824), (1379, 1840), (1389, 1856), (1425, 1872), (1439, 1888), (1455, 1904), (1470, 1920), (1491, 1936), (1523, 1952), (1546, 1968), (1583, 1984), (1628, 2000), (346, 2016), (386, 2024), (413, 2032), (529, 2040)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 9, [(541, 0), (556, 8), (612, 16), (635, 24), (664, 32), (676, 40), (693, 48), (705, 56), (728, 64), (741, 72), (757, 80), (770, 88), (792, 96), (805, 104), (810, 112), (827, 120), (840, 128), (845, 136), (868, 144), (897, 152), (909, 160), (1058, 168), (1142, 176), (1219, 184), (1233, 192), (1249, 200), (1286, 208), (1296, 216), (1304, 224), (1306, 232), (1308, 240), (1315, 248), (1334, 256), (1404, 264), (1426, 272), (1471, 280), (1503, 288), (1525, 296), (1568, 304), (1579, 312), (1593, 320), (1595, 328), (1599, 336), (1610, 344), (1630, 352), (347, 360), (414, 364), (426, 368), (440, 372), (525, 376), (531, 380), (535, 384), (537, 388), (547, 392), (557, 396), (568, 400), (592, 404), (618, 408), (641, 412), (647, 416), (670, 420), (677, 424), (699, 428), (706, 432), (711, 436), (734, 440), (763, 444), (775, 448), (798, 452), (811, 456), (833, 460), (846, 464), (851, 468), (874, 472), (910, 476), (1048, 480), (1059, 484), (1143, 488), (1198, 492), (1220, 496), (1229, 500), (1235, 504), (1251, 508)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 8, [(1265, 0), (1291, 4), (1293, 8), (1314, 12), (1336, 16), (1356, 20), (1366, 24), (1386, 28), (1405, 32), (1435, 36), (1498, 40), (1505, 44), (1527, 48), (1547, 52), (1573, 56), (1575, 60), (1609, 64), (1632, 68), (1647, 72), (415, 76), (427, 78), (441, 80), (444, 82), (447, 84), (503, 86), (526, 88), (532, 90), (538, 92), (558, 94), (569, 96), (578, 98), (589, 100), (593, 102), (601, 104), (613, 106), (619, 108), (624, 110), (636, 112), (642, 114), (648, 116), (653, 118), (665, 120), (671, 122), (682, 124), (694, 126), (700, 128), (712, 130), (717, 132), (729, 134), (735, 136), (746, 138), (758, 140), (764, 142), (776, 144), (781, 146), (793, 148), (799, 150), (816, 152), (828, 154), (834, 156), (852, 158), (857, 160), (869, 162), (875, 164), (886, 166), (898, 168), (1102, 170), (1176, 172), (1253, 174), (1316, 176), (1338, 178), (1357, 180), (1363, 182), (1406, 184), (1459, 186), (1472, 188), (1531, 190), (1548, 192), (1611, 194), (1634, 196), (336, 198), (348, 199), (438, 200), (455, 201), (457, 202), (459, 203), (461, 204), (463, 205), (465, 206), (485, 207), (487, 208), (493, 209), (504, 210), (602, 211), (614, 212), (625, 213), (637, 214), (654, 215), (666, 216), (683, 217), (695, 218), (718, 219), (730, 220), (747, 221), (759, 222), (782, 223), (794, 224), (817, 225), (829, 226), (858, 227), (870, 228), (887, 229), (899, 230), (902, 231), (904, 232), (906, 233), (914, 234), (916, 235), (918, 236), (920, 237), (922, 238), (924, 239), (926, 240), (928, 241), (930, 242), (932, 243), (934, 244), (936, 245), (938, 246), (940, 247), (942, 248), (944, 249), (946, 250), (948, 251), (950, 252), (952, 253), (954, 254), (956, 255)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 7, [(958, 0), (960, 1), (962, 2), (964, 3), (966, 4), (968, 5), (970, 6), (972, 7), (974, 8), (976, 9), (978, 10), (980, 11), (982, 12), (984, 13), (986, 14), (988, 15), (990, 16), (992, 17), (994, 18), (996, 19), (998, 20), (1000, 21), (1002, 22), (1004, 23), (1006, 24), (1008, 25), (1010, 26), (1012, 27), (1014, 28), (1016, 29), (1018, 30), (1020, 31), (1022, 32), (1024, 33), (1026, 34), (1028, 35), (1030, 36), (1032, 37), (1034, 38), (1075, 39), (1077, 40), (1079, 41), (1081, 42), (1083, 43), (1085, 44), (1087, 45), (1089, 46), (1091, 47), (1105, 48), (1107, 49), (1109, 50), (1111, 51), (1113, 52), (1115, 53), (1117, 54), (1119, 55), (1121, 56), (1123, 57), (1125, 58), (1146, 59), (1148, 60), (1150, 61), (1152, 62), (1154, 63), (1174, 64), (1182, 65), (1184, 66), (1186, 67), (1188, 68), (1193, 69), (1199, 70), (1206, 71), (1208, 72), (1210, 73), (1212, 74), (1214, 75), (1216, 76), (1221, 77), (1225, 78), (1227, 79), (1248, 80), (1263, 81), (1266, 82), (1276, 83), (1278, 84), (1280, 85), (1282, 86), (1288, 87), (1305, 88), (1340, 89), (1346, 90), (1358, 91), (1360, 92), (1376, 93), (1380, 94), (1394, 95), (1413, 96), (1415, 97), (1417, 98), (1419, 99), (1421, 100), (1423, 101), (1427, 102), (1431, 103), (1433, 104), (1441, 105), (1454, 106), (1457, 107), (1469, 108), (1481, 109), (1483, 110), (1485, 111), (1487, 112), (1493, 113), (1496, 114), (1507, 115), (1524, 116), (1529, 117), (1545, 118), (1558, 119), (1560, 120), (1562, 121), (1564, 122), (1570, 123), (1581, 124), (1594, 125), (1597, 126), (1612, 127)]⟩,
    ⟨⟨.lin, .E, [.E, .E]⟩, 0, [(1636, 0)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 16, [(365, 0), (515, 16384), (393, 32768), (554, 40960), (1060, 45056), (1396, 49152), (416, 53248), (473, 55296), (516, 57344), (1162, 59392), (1347, 61440), (366, 63488), (475, 64512)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 14, [(1036, 0), (1061, 1024), (1164, 2048), (1348, 3072), (1370, 4096), (1375, 5120), (1390, 6144), (1393, 7168), (367, 8192), (394, 8704), (417, 9216), (477, 9728), (1037, 10240), (1062, 10752), (1127, 11264), (1166, 11776), (1349, 12288), (1446, 12800), (368, 13312), (395, 13568), (418, 13824), (448, 14080), (479, 14336), (517, 14592), (548, 14848), (559, 15104), (579, 15360), (590, 15616), (1038, 15872), (1168, 16128)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 13, [(1350, 0), (1367, 256), (1374, 512), (1387, 768), (1392, 1024), (1490, 1280), (1621, 1536), (396, 1792), (419, 1920), (433, 2048), (481, 2176), (549, 2304), (580, 2432), (591, 2560), (891, 2688), (1039, 2816), (1063, 2944), (1128, 3072), (1170, 3200), (1195, 3328), (1240, 3456), (1285, 3584), (1327, 3712), (1351, 3840), (1364, 3968), (1373, 4096), (1512, 4224), (1567, 4352), (1623, 4480), (1638, 4608), (339, 4736), (369, 4800), (420, 4864), (449, 4928), (474, 4992), (476, 5056), (478, 5120), (480, 5184), (482, 5248), (483, 5312), (484, 5376), (497, 5440), (518, 5504), (560, 5568), (882, 5632), (892, 5696), (999, 5760), (1114, 5824), (1126, 5888), (1163, 5952), (1165, 6016), (1167, 6080), (1169, 6144), (1171, 6208), (1172, 6272), (1173, 6336), (1217, 6400), (1244, 6464), (1290, 6528), (1301, 6592), (1329, 6656), (1361, 6720), (1372, 6784), (1412, 6848), (1424, 6912), (1516, 6976), (1572, 7040), (1586, 7104), (1625, 7168), (1639, 7232), (340, 7296), (370, 7328), (397, 7360), (421, 7392), (431, 7424), (434, 7456), (456, 7488), (471, 7520), (498, 7552), (561, 7584), (573, 7616), (742, 7648), (771, 7680), (806, 7712), (841, 7744), (997, 7776), (1017, 7808), (1035, 7840), (1040, 7872), (1051, 7904), (1082, 7936), (1092, 7968), (1112, 8000), (1124, 8032), (1145, 8064), (1160, 8096), (1189, 8128), (1194, 8160)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 11, [(1205, 0), (1215, 32), (1311, 64), (1331, 96), (1397, 128), (1422, 160), (1430, 192), (1450, 224), (1479, 256), (1480, 288), (1602, 320), (1627, 352), (1640, 384), (341, 416), (371, 432), (398, 448), (422, 464), (458, 480), (470, 496), (499, 512), (519, 528), (530, 544), (542, 560), (550, 576), (562, 592), (609, 608), (632, 624), (661, 640), (678, 656), (690, 672), (707, 688), (725, 704), (754, 720), (789, 736), (812, 752), (824, 768), (847, 784), (865, 800), (883, 816), (893, 832), (907, 848), (911, 864), (945, 880), (959, 896), (973, 912), (987, 928), (995, 944), (1007, 960), (1015, 976), (1025, 992), (1033, 1008), (1041, 1024), (1052, 1040), (1080, 1056), (1090, 1072), (1100, 1088), (1110, 1104), (1122, 1120), (1129, 1136), (1147, 1152), (1159, 1168), (1187, 1184), (1213, 1200), (1224, 1216), (1271, 1232), (1275, 1248), (1283, 1264), (1319, 1280), (1333, 1296), (1368, 1312), (1381, 1328), (1388, 1344), (1420, 1360), (1462, 1376), (1488, 1392), (1492, 1408), (1495, 1424), (1520, 1440), (1554, 1456), (1557, 1472), (1565, 1488), (1615, 1504), (1629, 1520), (1641, 1536), (399, 1552), (423, 1560), (435, 1568), (460, 1576), (469, 1584), (536, 1592), (563, 1600), (581, 1608), (597, 1616), (620, 1624), (643, 1632), (649, 1640), (672, 1648), (701, 1656), (713, 1664), (736, 1672), (743, 1680), (765, 1688), (772, 1696), (777, 1704), (800, 1712), (807, 1720), (835, 1728), (842, 1736), (853, 1744), (876, 1752), (905, 1760), (925, 1768), (931, 1776), (937, 1784), (943, 1792), (951, 1800), (957, 1808), (965, 1816), (971, 1824), (979, 1832), (985, 1840), (993, 1848), (1005, 1856), (1013, 1864), (1023, 1872), (1031, 1880), (1078, 1888), (1088, 1896), (1101, 1904), (1108, 1912), (1120, 1920), (1130, 1928), (1149, 1936), (1158, 1944), (1185, 1952), (1211, 1960), (1256, 1968), (1272, 1976), (1281, 1984), (1287, 1992), (1335, 2000), (1382, 2008), (1418, 2016), (1486, 2024), (1534, 2032), (1555, 2040)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 9, [(1563, 0), (1569, 8), (1590, 16), (1631, 24), (1642, 32), (342, 40), (424, 44), (445, 48), (450, 52), (462, 56), (468, 60), (500, 64), (551, 68), (564, 72), (582, 76), (598, 80), (603, 84), (610, 88), (626, 92), (633, 96), (655, 100), (662, 104), (679, 108), (684, 112), (691, 116), (708, 120), (719, 124), (726, 128), (748, 132), (755, 136), (783, 140), (790, 144), (813, 148), (818, 152), (825, 156), (848, 160), (859, 164), (866, 168), (888, 172), (894, 176), (903, 180), (912, 184), (915, 188), (919, 192), (923, 196), (929, 200), (935, 204), (941, 208), (949, 212), (955, 216), (963, 220), (969, 224), (977, 228), (983, 232), (991, 236), (1003, 240), (1011, 244), (1021, 248), (1029, 252), (1076, 256), (1086, 260), (1106, 264), (1118, 268), (1131, 272), (1151, 276), (1157, 280), (1183, 284), (1196, 288), (1209, 292), (1260, 296), (1279, 300), (1292, 304), (1337, 308), (1342, 312), (1365, 316), (1383, 320), (1385, 324), (1398, 328), (1416, 332), (1484, 336), (1538, 340), (1556, 344), (1561, 348), (1574, 352), (1606, 356), (1616, 360), (1633, 364), (436, 368), (451, 370), (464, 372), (467, 374), (501, 376), (611, 378), (621, 380), (634, 382), (644, 384), (650, 386), (663, 388), (673, 390), (692, 392), (702, 394), (714, 396), (727, 398), (737, 400), (756, 402), (766, 404), (778, 406), (791, 408), (801, 410), (826, 412), (836, 414), (854, 416), (867, 418), (877, 420), (895, 422), (901, 424), (913, 426), (917, 428), (921, 430), (927, 432), (933, 434), (939, 436), (947, 438), (953, 440), (961, 442), (967, 444), (975, 446), (981, 448), (989, 450), (1001, 452), (1009, 454), (1019, 456), (1027, 458), (1064, 460), (1074, 462), (1084, 464), (1104, 466), (1116, 468), (1132, 470), (1153, 472), (1156, 474), (1181, 476), (1207, 478), (1273, 480), (1277, 482), (1320, 484), (1339, 486), (1352, 488), (1362, 490), (1399, 492), (1414, 494), (1482, 496), (1559, 498), (1635, 500), (343, 502), (466, 503), (552, 504), (565, 505), (604, 506), (627, 507), (656, 508), (685, 509), (720, 510), (749, 511)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 4, [(784, 0), (819, 1), (860, 2), (889, 3), (896, 4), (1042, 5), (1133, 6), (1155, 7), (1228, 8), (1274, 9), (1321, 10), (1341, 11), (1353, 12), (1359, 13), (1384, 14), (1434, 15)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 2, [(1466, 0), (1497, 1), (1542, 2), (1617, 3)]⟩,
    ⟨⟨.muladd, .E, [.E, .E, .E]⟩, 1, [(1637, 0), (1643, 1)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 11, [(1428, 0)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 10, [(1222, 0)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 9, [(372, 0), (520, 128), (373, 256), (400, 320), (521, 384), (1226, 448)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 7, [(1432, 0), (374, 64), (401, 96)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 6, [(522, 0), (375, 32), (402, 48)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 4, [(523, 0)]⟩,
    ⟨⟨.muladd, .E, [.K, .E, .E]⟩, 3, [(403, 0)]⟩,
    ⟨⟨.assert0, .K, [.E, .K]⟩, 7, [(376, 0), (524, 32), (1144, 64), (404, 96), (594, 112), (900, 114), (439, 116), (452, 117), (553, 118), (566, 119), (583, 120), (615, 121), (638, 122), (667, 123), (696, 124), (731, 125), (760, 126), (795, 127)]⟩,
    ⟨⟨.assert0, .K, [.E, .K]⟩, 2, [(830, 0), (871, 1), (1072, 2), (1103, 3)]⟩,
    ⟨⟨.assert0, .K, [.E, .K]⟩, 1, [(1343, 0), (1644, 1)]⟩,
    ⟨⟨.lin, .E, [.K, .E]⟩, 3, [(406, 0)]⟩,
    ⟨⟨.lin, .E, [.K, .E]⟩, 0, [(407, 0)]⟩,
    ⟨⟨.muladd, .E, [.E, .K, .E]⟩, 11, [(1093, 0), (1445, 512), (425, 1024), (1094, 1280), (1239, 1408), (1511, 1536), (1243, 1664), (1300, 1728), (1515, 1792), (1585, 1856), (1095, 1920), (1310, 1952), (1449, 1984), (1601, 2016)]⟩,
    ⟨⟨.muladd, .E, [.E, .K, .E]⟩, 7, [(1096, 0), (1440, 16), (1456, 32), (1461, 48), (1519, 64), (408, 80), (1097, 88), (1234, 96), (1250, 104), (1255, 112), (1297, 120)]⟩,
    ⟨⟨.muladd, .E, [.E, .K, .E]⟩, 6, [(1307, 0), (1504, 8), (1526, 16), (1533, 24), (1580, 32), (1589, 40), (1596, 48), (1098, 56), (1236, 60)]⟩,
    ⟨⟨.muladd, .E, [.E, .K, .E]⟩, 5, [(1252, 0), (1259, 4), (1354, 8), (1506, 12), (1528, 16), (1537, 20), (1605, 24), (1099, 28), (1648, 30)]⟩,
    ⟨⟨.muladd, .E, [.E, .K, .E]⟩, 3, [(1442, 0), (1458, 1), (1465, 2), (1508, 3), (1530, 4), (1541, 5), (1582, 6), (1598, 7)]⟩]
  gpl := [
    [2818048, 2850816, 2883584, 2916352, 2949120, 2981888],
    [3407872, 3424256, 3440640, 3457024, 3473408, 3489792],
    [4440064, 4444160, 4448256, 4452352, 4456448, 4460544],
    [4823040, 4824064, 4825088, 4826112, 4827136, 4828160],
    [4919296, 4919808, 4920320, 4920832, 4921344, 4921856],
    [4956672, 4956928, 4957184, 4957440, 4957696, 4957952],
    [4964608, 4964736, 4964864, 4964992, 4965120, 4965248],
    [4973632, 4973664, 4973696, 4973728, 4973760, 4973792],
    [4975264, 4975280, 4975296, 4975312, 4975328, 4975344],
    [4984396, 4984397, 4984398, 4984399, 4984400, 4984401],
    [3506176, 3522560, 3538944, 3555328, 3571712],
    [4530176, 4532224, 4534272, 4536320, 4538368],
    [4958208, 4958464, 4958720, 4958976, 4959232],
    [4971264, 4971328, 4971392, 4971456, 4971520],
    [4973824, 4973856, 4973888, 4973920, 4973952],
    [4975360, 4975376, 4975392, 4975408, 4975424],
    [4981584, 4981592, 4981600, 4981608, 4981616],
    [3588096, 3604480, 3620864, 3637248],
    [4464640, 4468736, 4472832, 4476928],
    [4540416, 4542464, 4544512, 4546560],
    [4829184, 4830208, 4831232, 4832256],
    [4922368, 4922880, 4923392, 4923904],
    [4971584, 4971648, 4971712, 4971776],
    [4981624, 4981632, 4981640, 4981648],
    [4984402, 4984403, 4984404, 4984405],
    [3915776, 3923968, 3932160, 3940352, 3948544, 3956736, 3964928, 3973120],
    [4959488, 4959744, 4960000, 4960256, 4960512, 4960768, 4961024, 4961280],
    [4973984, 4974016, 4974048, 4974080, 4974112, 4974144, 4974176, 4974208],
    [4975440, 4975456, 4975472, 4975488, 4975504, 4975520, 4975536, 4975552],
    [4983160, 4983164, 4983168, 4983172, 4983176, 4983180, 4983184, 4983188],
    [4984320, 4984322, 4984324, 4984326, 4984328, 4984330, 4984332, 4984334],
    [3981312, 3989504, 3997696, 4005888, 4014080, 4022272, 4030464, 4038656, 4046848, 4055040],
    [4548608, 4550656, 4552704, 4554752, 4556800, 4558848, 4560896, 4562944, 4564992, 4567040],
    [4974240, 4974272, 4974304, 4974336, 4974368, 4974400, 4974432, 4974464, 4974496, 4974528],
    [4974560, 4974592, 4974624, 4974656, 4974688, 4974720, 4974752, 4974784],
    [4975568, 4975584, 4975600, 4975616, 4975632, 4975648, 4975664, 4975680],
    [4984336, 4984338, 4984340, 4984342, 4984344, 4984346, 4984348, 4984350],
    [4984406, 4984407, 4984408, 4984409, 4984410, 4984411, 4984412, 4984413],
    [3014656, 3047424, 3080192, 3112960, 3145728, 3178496, 3211264, 3244032, 3276800, 3309568, 3342336, 3375104],
    [4063232, 4071424, 4079616, 4087808, 4096000, 4104192, 4112384, 4120576, 4128768, 4136960, 4145152, 4153344],
    [4481024, 4485120, 4489216, 4493312, 4497408, 4501504, 4505600, 4509696, 4513792, 4517888, 4521984, 4526080],
    [4569088, 4571136, 4573184, 4575232, 4577280, 4579328, 4581376, 4583424, 4585472, 4587520, 4589568, 4591616],
    [4924416, 4924928, 4925440, 4925952, 4926464, 4926976, 4927488, 4928000, 4928512, 4929024, 4929536, 4930048],
    [4961536, 4961792, 4962048, 4962304, 4962560, 4962816, 4963072, 4963328, 4963584, 4963840, 4964096, 4964352],
    [4965376, 4965504, 4965632, 4965760, 4965888, 4966016, 4966144, 4966272, 4966400, 4966528, 4966656, 4966784],
    [4984414, 4984415, 4984416, 4984417, 4984418, 4984419, 4984420, 4984421, 4984422, 4984423, 4984424, 4984425],
    [1638400, 1703936, 1769472, 1835008, 1900544, 1966080, 2031616, 2097152, 2162688, 2228224, 2293760, 2359296, 2424832, 2490368, 2555904, 2621440],
    [3653632, 3670016, 3686400, 3702784, 3719168, 3735552, 3751936, 3768320, 3784704, 3801088, 3817472, 3833856, 3850240, 3866624, 3883008, 3899392],
    [4161536, 4169728, 4177920, 4186112, 4194304, 4202496, 4210688, 4218880, 4227072, 4235264, 4243456, 4251648, 4259840, 4268032, 4276224, 4284416],
    [4593664, 4595712, 4597760, 4599808, 4601856, 4603904, 4605952, 4608000, 4610048, 4612096, 4614144, 4616192, 4618240, 4620288, 4622336, 4624384],
    [4930560, 4931072, 4931584, 4932096, 4932608, 4933120, 4933632, 4934144, 4934656, 4935168, 4935680, 4936192, 4936704, 4937216, 4937728, 4938240],
    [4975696, 4975712, 4975728, 4975744, 4975760, 4975776, 4975792, 4975808, 4975824, 4975840, 4975856, 4975872, 4975888, 4975904, 4975920, 4975936],
    [4983192, 4983196, 4983200, 4983204, 4983208, 4983212, 4983216, 4983220, 4983224, 4983228, 4983232, 4983236, 4983240, 4983244, 4983248, 4983252],
    [4984352, 4984354, 4984356, 4984358, 4984360, 4984362, 4984364, 4984366, 4984368, 4984370, 4984372, 4984374, 4984376, 4984378, 4984380, 4984382],
    [4626432, 4628480, 4630528, 4632576, 4634624, 4636672, 4638720, 4640768, 4642816, 4644864, 4646912, 4648960, 4651008, 4653056],
    [4833280, 4834304, 4835328, 4836352, 4837376, 4838400, 4839424, 4840448, 4841472, 4842496, 4843520, 4844544, 4845568, 4846592],
    [4938752, 4939264, 4939776, 4940288, 4940800, 4941312, 4941824, 4942336, 4942848, 4943360, 4943872, 4944384, 4944896, 4945408],
    [4966912, 4967040, 4967168, 4967296, 4967424, 4967552, 4967680, 4967808, 4967936, 4968064, 4968192, 4968320, 4968448, 4968576],
    [4971840, 4971904, 4971968, 4972032, 4972096, 4972160, 4972224, 4972288, 4972352, 4972416, 4972480, 4972544, 4972608, 4972672],
    [4975952, 4975968, 4975984, 4976000, 4976016, 4976032, 4976048, 4976064, 4976080, 4976096, 4976112, 4976128, 4976144, 4976160],
    [4981656, 4981664, 4981672, 4981680, 4981688, 4981696, 4981704, 4981712, 4981720, 4981728, 4981736, 4981744, 4981752, 4981760],
    [4968704, 4968832, 4968960, 4969088, 4969216, 4969344],
    [4983256, 4983260, 4983264, 4983268, 4983272, 4983276],
    [4984384, 4984386, 4984388, 4984390, 4984392, 4984394],
    [4981768, 4981776, 4981784, 4981792, 4981800, 4981808, 4981816, 4981824, 4981832, 4981840],
    [4984426, 4984427, 4984428, 4984429, 4984430, 4984431, 4984432, 4984433, 4984434, 4984435],
    [4655104, 4657152, 4659200, 4661248, 4663296, 4665344, 4667392, 4669440, 4671488, 4673536, 4675584, 4677632, 4679680, 4681728],
    [4969472, 4969600, 4969728, 4969856, 4969984, 4970112, 4970240, 4970368, 4970496, 4970624, 4970752, 4970880, 4971008, 4971136],
    [4972736, 4972800, 4972864, 4972928, 4972992, 4973056, 4973120, 4973184, 4973248, 4973312, 4973376, 4973440, 4973504, 4973568],
    [4974816, 4974848, 4974880, 4974912, 4974944, 4974976, 4975008, 4975040, 4975072, 4975104, 4975136, 4975168, 4975200, 4975232],
    [4981848, 4981856, 4981864, 4981872, 4981880, 4981888, 4981896, 4981904, 4981912, 4981920, 4981928, 4981936, 4981944, 4981952]]
  afin := [4292608, 4300800, 4308992, 4317184, 4325376, 4333568, 4341760, 4349952, 4358144, 4366336, 4374528, 4382720, 4390912, 4399104, 4407296, 4415488, 4423680, 4847616, 4945920, 4946432, 4946944, 4947456, 4947968, 4948480, 4948992, 4949504, 4950016, 4950528, 4951040, 4951552, 4952064, 4952576, 4953088, 4953600, 4954112, 4954624, 4955136, 4955648, 4956160, 4984436, 4984437, 4984438, 4984439, 4848640, 4431872, 2686976]
  aval := 2752512
  bpl := [
    [4984440, 4984441, 4984442, 4984443, 4984444, 4984445, 4984446, 4984447, 4984448, 4984449, 4984450, 4984451, 4984452, 4984453, 4984454, 4984455, 4984456, 4984457, 4984458, 4984459, 4984460, 4984461, 4984462, 4984463, 4984464, 4984465, 4984466, 4984467, 4984468, 4984469, 4984470, 4984471, 4984472, 4984473, 4984474, 4984475, 4984476, 4984477, 4984478, 4984479, 4984480, 4984481, 4984482, 4984483, 4984484, 4984485, 4984486, 4984487, 4984488, 4984489, 4984490, 4984491, 4984492, 4984493, 4984494, 4984495, 4984496, 4984497, 4984498, 4984499, 4984500, 4984501, 4984502, 4984503, 4984504, 4984505, 4984506, 4984507, 4984508, 4984509, 4984510, 4984511, 4984512, 4984513, 4984514, 4984515, 4984516, 4984517, 4984518, 4984519, 4984520, 4984521, 4984522, 4984523],
    [4983280, 4983284, 4983288, 4983292, 4983296, 4983300, 4983304, 4983308, 4983312, 4983316, 4983320, 4983324, 4983328, 4983332, 4983336, 4983340, 4983344, 4983348, 4983352, 4983356, 4983360, 4983364, 4983368, 4983372, 4983376, 4983380, 4983384, 4983388, 4983392, 4983396, 4983400, 4983404, 4983408, 4983412, 4983416, 4983420, 4983424, 4983428, 4983432, 4983436, 4983440, 4983444, 4983448, 4983452, 4983456, 4983460, 4983464, 4983468, 4983472, 4983476, 4983480, 4983484, 4983488, 4983492, 4983496, 4983500, 4983504, 4983508, 4983512, 4983516, 4983520, 4983524, 4983528, 4983532, 4983536, 4983540, 4983544, 4983548, 4983552, 4983556, 4983560, 4983564, 4983568, 4983572, 4983576, 4983580, 4983584, 4983588, 4983592, 4983596, 4983600, 4983604, 4983608, 4983612, 4983616, 4983620, 4983624, 4983628, 4983632, 4983636, 4983640, 4983644, 4983648, 4983652, 4983656, 4983660, 4983664, 4983668, 4983672, 4983676, 4983680, 4983684, 4983688, 4983692, 4983696, 4983700, 4983704, 4983708, 4983712, 4983716, 4983720, 4983724, 4983728, 4983732, 4983736, 4983740, 4983744, 4983748, 4983752, 4983756, 4983760, 4983764, 4983768, 4983772, 4983776, 4983780, 4983784, 4983788, 4983792, 4983796],
    [4984524, 4984525, 4984526, 4984527, 4984528, 4984529, 4984530, 4984531, 4984532, 4984533, 4984534, 4984535, 4984536, 4984537, 4984538, 4984539, 4984540, 4984541, 4984542, 4984543, 4984544, 4984545, 4984546, 4984547, 4984548, 4984549, 4984550, 4984551, 4984552, 4984553, 4984554, 4984555, 4984556, 4984557, 4984558, 4984559, 4984560, 4984561, 4984562, 4984563, 4984564, 4984565, 4984566, 4984567, 4984568, 4984569, 4984570, 4984571, 4984572, 4984573, 4984574, 4984575, 4984576, 4984577, 4984578, 4984579, 4984580, 4984581, 4984582, 4984583, 4984584, 4984585, 4984586, 4984587, 4984588, 4984589, 4984590, 4984591, 4984592, 4984593, 4984594, 4984595, 4984596, 4984597, 4984598, 4984599],
    [4683776, 4685824, 4687872, 4689920, 4691968, 4694016, 4696064, 4698112, 4700160, 4702208, 4704256, 4706304, 4708352, 4710400, 4712448, 4714496, 4716544, 4718592, 4720640, 4722688, 4724736, 4726784, 4728832, 4730880, 4732928, 4734976, 4737024, 4739072, 4741120, 4743168, 4745216, 4747264, 4749312, 4751360, 4753408, 4755456, 4757504, 4759552, 4761600, 4763648, 4765696, 4767744, 4769792, 4771840, 4773888, 4775936, 4777984, 4780032, 4782080, 4784128, 4786176, 4788224, 4790272, 4792320, 4794368, 4796416, 4798464, 4800512, 4802560, 4804608, 4806656, 4808704, 4810752, 4812800, 4814848, 4816896, 4818944, 4820992],
    [4849664, 4850688, 4851712, 4852736, 4853760, 4854784, 4855808, 4856832, 4857856, 4858880, 4859904, 4860928, 4861952, 4862976, 4864000, 4865024, 4866048, 4867072, 4868096, 4869120, 4870144, 4871168, 4872192, 4873216, 4874240, 4875264, 4876288, 4877312, 4878336, 4879360, 4880384, 4881408, 4882432, 4883456, 4884480, 4885504, 4886528, 4887552, 4888576, 4889600, 4890624, 4891648, 4892672, 4893696, 4894720, 4895744, 4896768, 4897792, 4898816, 4899840, 4900864, 4901888, 4902912, 4903936, 4904960, 4905984, 4907008, 4908032, 4909056, 4910080, 4911104, 4912128, 4913152, 4914176, 4915200, 4916224, 4917248, 4918272],
    [4984600, 4984601, 4984602, 4984603, 4984604, 4984605, 4984606, 4984607, 4984608, 4984609, 4984610, 4984611, 4984612, 4984613, 4984614, 4984615, 4984616, 4984617, 4984618, 4984619, 4984620, 4984621, 4984622, 4984623, 4984624, 4984625, 4984626, 4984627, 4984628, 4984629, 4984630, 4984631, 4984632, 4984633, 4984634, 4984635, 4984636, 4984637, 4984638, 4984639, 4984640, 4984641, 4984642, 4984643, 4984644, 4984645, 4984646, 4984647, 4984648, 4984649, 4984650, 4984651, 4984652, 4984653, 4984654, 4984655, 4984656, 4984657, 4984658, 4984659, 4984660, 4984661, 4984662, 4984663, 4984664, 4984665, 4984666, 4984667, 4984668, 4984669, 4984670, 4984671, 4984672, 4984673, 4984674, 4984675, 4984676, 4984677, 4984678, 4984679],
    [4976176, 4976192, 4976208, 4976224, 4976240, 4976256, 4976272, 4976288, 4976304, 4976320, 4976336, 4976352, 4976368, 4976384, 4976400, 4976416, 4976432, 4976448, 4976464, 4976480, 4976496, 4976512, 4976528, 4976544, 4976560, 4976576, 4976592, 4976608, 4976624, 4976640, 4976656, 4976672, 4976688, 4976704, 4976720, 4976736, 4976752, 4976768, 4976784, 4976800, 4976816, 4976832, 4976848, 4976864, 4976880, 4976896, 4976912, 4976928, 4976944, 4976960, 4976976, 4976992, 4977008, 4977024, 4977040, 4977056, 4977072, 4977088, 4977104, 4977120, 4977136, 4977152, 4977168, 4977184, 4977200, 4977216, 4977232, 4977248, 4977264, 4977280, 4977296, 4977312, 4977328, 4977344, 4977360, 4977376, 4977392, 4977408, 4977424, 4977440, 4977456, 4977472, 4977488, 4977504, 4977520, 4977536, 4977552, 4977568, 4977584, 4977600, 4977616, 4977632, 4977648, 4977664, 4977680, 4977696, 4977712, 4977728, 4977744, 4977760, 4977776, 4977792, 4977808, 4977824, 4977840, 4977856, 4977872, 4977888, 4977904, 4977920, 4977936, 4977952, 4977968, 4977984, 4978000, 4978016, 4978032, 4978048, 4978064, 4978080, 4978096, 4978112, 4978128, 4978144, 4978160, 4978176, 4978192, 4978208, 4978224, 4978240, 4978256, 4978272, 4978288, 4978304, 4978320, 4978336, 4978352, 4978368, 4978384, 4978400, 4978416, 4978432, 4978448, 4978464, 4978480, 4978496, 4978512, 4978528, 4978544, 4978560, 4978576, 4978592, 4978608, 4978624, 4978640, 4978656, 4978672, 4978688, 4978704, 4978720, 4978736, 4978752, 4978768, 4978784, 4978800, 4978816, 4978832, 4978848, 4978864, 4978880, 4978896, 4978912, 4978928, 4978944, 4978960, 4978976],
    [4978992, 4979008, 4979024, 4979040, 4979056, 4979072, 4979088, 4979104, 4979120, 4979136, 4979152, 4979168, 4979184, 4979200, 4979216, 4979232, 4979248, 4979264, 4979280, 4979296, 4979312, 4979328, 4979344, 4979360, 4979376, 4979392, 4979408, 4979424, 4979440, 4979456, 4979472, 4979488, 4979504, 4979520, 4979536, 4979552, 4979568, 4979584, 4979600, 4979616, 4979632, 4979648, 4979664, 4979680, 4979696, 4979712, 4979728, 4979744, 4979760, 4979776, 4979792, 4979808, 4979824, 4979840, 4979856, 4979872, 4979888, 4979904, 4979920, 4979936, 4979952, 4979968, 4979984, 4980000, 4980016, 4980032, 4980048, 4980064, 4980080, 4980096, 4980112, 4980128, 4980144, 4980160, 4980176, 4980192, 4980208, 4980224, 4980240, 4980256, 4980272, 4980288, 4980304, 4980320, 4980336, 4980352, 4980368, 4980384, 4980400, 4980416, 4980432, 4980448, 4980464, 4980480, 4980496, 4980512, 4980528, 4980544, 4980560, 4980576, 4980592, 4980608, 4980624, 4980640, 4980656, 4980672, 4980688, 4980704, 4980720, 4980736, 4980752, 4980768, 4980784, 4980800, 4980816, 4980832, 4980848, 4980864, 4980880, 4980896, 4980912, 4980928, 4980944, 4980960, 4980976, 4980992, 4981008, 4981024, 4981040, 4981056, 4981072, 4981088, 4981104, 4981120, 4981136, 4981152, 4981168, 4981184, 4981200, 4981216, 4981232, 4981248, 4981264, 4981280, 4981296, 4981312, 4981328, 4981344, 4981360, 4981376, 4981392, 4981408, 4981424, 4981440, 4981456, 4981472, 4981488, 4981504, 4981520, 4981536, 4981552, 4981568],
    [4981960, 4981968, 4981976, 4981984, 4981992, 4982000, 4982008, 4982016, 4982024, 4982032, 4982040, 4982048, 4982056, 4982064, 4982072, 4982080, 4982088, 4982096, 4982104, 4982112, 4982120, 4982128, 4982136, 4982144, 4982152, 4982160, 4982168, 4982176, 4982184, 4982192, 4982200, 4982208, 4982216, 4982224, 4982232, 4982240, 4982248, 4982256, 4982264, 4982272, 4982280, 4982288, 4982296, 4982304, 4982312, 4982320, 4982328, 4982336, 4982344, 4982352, 4982360, 4982368, 4982376, 4982384, 4982392, 4982400, 4982408, 4982416, 4982424, 4982432, 4982440, 4982448, 4982456, 4982464, 4982472, 4982480, 4982488, 4982496, 4982504, 4982512, 4982520, 4982528, 4982536, 4982544, 4982552, 4982560, 4982568, 4982576, 4982584, 4982592, 4982600, 4982608, 4982616],
    [4983800, 4983804, 4983808, 4983812, 4983816, 4983820, 4983824, 4983828, 4983832, 4983836, 4983840, 4983844, 4983848, 4983852, 4983856, 4983860, 4983864, 4983868, 4983872, 4983876, 4983880, 4983884, 4983888, 4983892, 4983896, 4983900, 4983904, 4983908, 4983912, 4983916, 4983920, 4983924, 4983928, 4983932, 4983936, 4983940, 4983944, 4983948, 4983952, 4983956, 4983960, 4983964, 4983968, 4983972, 4983976, 4983980, 4983984, 4983988, 4983992, 4983996, 4984000, 4984004, 4984008, 4984012, 4984016, 4984020, 4984024, 4984028, 4984032, 4984036, 4984040, 4984044, 4984048, 4984052, 4984056, 4984060, 4984064, 4984068, 4984072, 4984076, 4984080, 4984084, 4984088, 4984092, 4984096, 4984100, 4984104, 4984108, 4984112, 4984116, 4984120, 4984124, 4984128, 4984132, 4984136, 4984140, 4984144, 4984148, 4984152, 4984156, 4984160, 4984164, 4984168, 4984172, 4984176, 4984180, 4984184, 4984188, 4984192, 4984196, 4984200, 4984204, 4984208, 4984212, 4984216, 4984220, 4984224, 4984228, 4984232, 4984236, 4984240, 4984244, 4984248, 4984252, 4984256, 4984260, 4984264, 4984268, 4984272, 4984276, 4984280, 4984284, 4984288, 4984292, 4984296, 4984300, 4984304, 4984308, 4984312, 4984316],
    [4982624, 4982632, 4982640, 4982648, 4982656, 4982664, 4982672, 4982680, 4982688, 4982696, 4982704, 4982712, 4982720, 4982728, 4982736, 4982744, 4982752, 4982760, 4982768, 4982776, 4982784, 4982792, 4982800, 4982808, 4982816, 4982824, 4982832, 4982840, 4982848, 4982856, 4982864, 4982872, 4982880, 4982888, 4982896, 4982904, 4982912, 4982920, 4982928, 4982936, 4982944, 4982952, 4982960, 4982968, 4982976, 4982984, 4982992, 4983000, 4983008, 4983016, 4983024, 4983032, 4983040, 4983048, 4983056, 4983064, 4983072, 4983080, 4983088, 4983096, 4983104, 4983112, 4983120, 4983128, 4983136, 4983144, 4983152]]

end Lvm.QAsm
end
-- ===== end of `LvmQAsmData8` =====

-- ===== merged from `LvmQAsmArith2Ring` (GOLF module merge: `LvmQAsmArith2Ring.lean` is now a stub importing `LvmQAsmArith2`) =====
section
-- New for lvm (HAR-RC): Q_arith's four ring switches (`CH` and `KS` after their Keccak GKRs, the two
-- raw switches of the `CH` link) as one gadget `ringG` reading its six challenges and 64 slices from
-- the stream, on QA2's `coeffs` (`coeffs_eq`) and `ringTargetG` (`ringTarget_eq`); reading lemmas
-- against `F` (`ringSwitch`, `ringRaw`, HAR's `ringAt`). Searched for reuse: QA2 `LvmQRing*` (used),
-- HAR `LvmQAsmHar47` (`ringAt`, `ringSwitch_run`, used), QA1 `LvmQLinkArithRead` (`ringOf`,
-- `ringRaw_run`, used), `LvmQEqKeccakGkr` (`vk_facts`, used for the slices' lanes).

/-!
# Q_arith: the ring switches

* `loadAt qs`: one `loadE` row per stream lane `q` (the `E` scalar of lanes `q, q + 1, q + 2`), the
  cells consecutive from the pointer (`loadAt_out`); `loadAt_e`, `loadAt_vs`: the cells are
  `feAt Σ (8 q)`.
* **`ringG q lb z`**: the six challenges from lanes `q + 9 i` (`sampleE` answers: the reader at
  `8 q − 40`), QA2's `coeffs` (131 rows) and `ringTargetG` over the slices at lanes `lb + 3 k`
  (4,546 rows); outputs `RingOut` = the 64 coefficient cells and the target cell.
* **`ringG_spec`**: the coefficients are `ringCoefficients (chsAt Σ q)`, the target is
  `polyEval ((slAt Σ lb).map (phiMap · chs)) gen`; `ringG_ringAt`: HAR's `ringAt` from `8 q − 40` is
  `(target, ringWeight pt · cs)`.
* **`ringSwitch_replays`**, **`ringRaw_replays`**: `Replays` of `F`'s `ringSwitch pt (slAt Σ lb)` and
  `ringRaw (slAt Σ lb)` from position `8 q − 40` to `8 q + 392`.
* `vkSpec_slices`: the slices `F`'s Keccak GKR returns are `slAt Σ (gkrEnd P qs − 192)` (the ring
  switch after a GKR reads them back from there: `ringGkr`).
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Loop.QRing Lvm.Q1 DM

variable {c : Ctx} {M : Mem}

/-! ## Against `F` -/

/-! ## After a Keccak GKR -/

/-- The ring switch after a Keccak GKR whose first FS answer is at lane `qs` (`P = ls − 4`). -/
def ringGkr (P qs z : Nat) : BM RingOut := ringG (gkrEnd P qs) (gkrEnd P qs - 192) z

end Lvm.Har
end
-- ===== end of `LvmQAsmArith2Ring` =====

-- ===== merged from `LvmQAsmArith2Claim` (GOLF module merge: `LvmQAsmArith2Claim.lean` is now a stub importing `LvmQAsmArith2`) =====
section
-- New for lvm (HAR-RC): the claims of phases 4 and 6 as cells (`CClaim`): the Keccak tables' word
-- and ring claims, `CH`'s output-lane openings and its boundary claims `in_0 = Pad43(s)`,
-- `Y(bits(n − 1)) = h` (BLUEPRINT §4.1, A1), and `KS`'s output-lane openings. Searched for reuse:
-- `LvmChainTable` (`pad43St`: a bit-level `Pad43`, not the lane form `F` claims), `LvmLayoutArith`
-- (`eOfNat_bit`, on the protocol's `E`; restated here on `Lvm.FE`), QL/QSig (`Out1`, `w64`, the
-- `BITS` output form), core `Nat.testBit_*`, `List.zipIdx_map`. The borrow chain and the lane
-- disjointness facts are new.

/-!
# Q_arith: the claims of phases 4 and 6

* `selC z o sel len`: the cells of `selectorPoint sel len` (`z`, `o` `E` cells holding `0`, `1`;
  `selC_vs`).
* `kClaimsC blk ko rg`: `keccakClaims blk ko ring` (word claim, ring claim) as cells
  (`kClaimsC_val`).
* **`chFixedG`** (`CH`'s fixed claims, `chFixedClaims`): the four `Y` openings at `r`; the 25
  boundary claims `in_0 = Pad43(s')` at row 0 (lanes 0–4 from the byte shifts `s'_l << 8`,
  `s'_l >> 56` of the child's `s'` lanes, `K` rows `x + y` / `x + k`, disjoint bits; the constant
  lanes `0`, `0x80 << 56`); the four claims `Y(bits(n' − 1)) = h'`, the point from the `BITS` bits
  of `n'` by a borrow chain (`borrow`: `d_j = b_j + c_j`, `c_{j+1} = c_j·b_j + c_j`, `c_0 = 1`;
  `borrow_vs`: `selectorPoint (n' − 1)`, `n' ≥ 1`). **`chClaims_val`**: with the stream bound
  (`Streamed`) and the `BITS` cells (`SBits`, `NBits`), the cells are
  `(keccakClaims m.chBlock ko ring ++ chFixedClaims p m.chBlock m.chYSlot r v pub).map (.main, ·)`
  for `pub = pubOf vk c Σ` and `m = M3.ofParts p …` (any bus/table parts).
* `ksOutC`: `m.ksOutputClaims rk vks` as cells (`ksOutC_val`); `KS`'s `keccakClaims` is
  `kClaimsC_val` (no rows).
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Loop.QRing Lvm.Q1 Lvm.QSig Lvm.Bits

variable {c : Ctx} {M : Mem}

/-! ## Constant points -/

/-- The cells of `selectorPoint sel len` (`z`, `o`: `E` cells holding `0`, `1`). -/
def selC (z o sel len : Nat) : List Cell :=
  (List.range len).map fun b => if (sel >>> b) % 2 = 1 then ec o else ec z

theorem eOfNat_zero_fe : eOfNat 0 = 0 := rfl
theorem eOfNat_one_fe : eOfNat 1 = 1 := rfl

theorem selC_vs {z o : Nat} (hz : M.e z = 0) (ho : M.e o = 1) (sel len : Nat) :
    vs M (selC z o sel len) = selectorPoint sel len := by
  simp only [selC, vs, selectorPoint, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (sel >>> b) with h | h
  · simp only [Function.comp_apply, h, if_neg (by decide : ¬ (0 = 1)), Cell.val_E, hz]
    try exact eOfNat_zero_fe.symm
  · simp only [Function.comp_apply, h, if_true, Cell.val_E, ho]
    try exact eOfNat_one_fe.symm

/-! ## The Keccak tables' claims -/

/-- `keccakClaims blk ko ring` as cells: the committed-output word claim and the ring claim. -/
def kClaimsC (blk : Placement) (ko : GkrOut) (rg : RingOut) : List CClaim :=
  [⟨.main, .point blk ko.wordPoint, ko.word⟩, ⟨.main, .ring blk ko.slicePoint rg.cs, rg.target⟩]

/-! ## `BITS` outputs -/

theorem bit_word (w : UInt64) {z : Nat} (hz : z < 64) :
    (BOut.bit z).word w = if w.toNat.testBit z then 1 else 0 := by
  simp only [BOut.word]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
  have hz' : z.toUInt64.toNat % 64 = z := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; (clear * - z hz; omega)
  rw [hz', show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  split_ifs with h <;> simp [Nat.testBit, Nat.shiftRight_eq_div_pow] at h ⊢ <;> (clear * - h; omega)

/-! ## The child's header lanes in the stream -/

/-- The stream lane of header byte `j` (`headerAt`). -/
def hdrLane (j : Nat) : Nat := headerAt j / 8

/-- The child's `s'` lane `l`, `n'`, `h'` lane `l` (stream lanes `20 + l`, `24`, `25 + l`). -/
def sLane (l : Nat) : Nat := hdrLane (80 + 8 * l)
def nLane : Nat := hdrLane 112
def hLane (l : Nat) : Nat := hdrLane (120 + 8 * l)

theorem sLane_eq (l : Nat) : sLane l = 20 + l := by simp only [sLane, hdrLane, headerAt]; omega
theorem nLane_eq : nLane = 24 := rfl
theorem hLane_eq (l : Nat) : hLane l = 25 + l := by simp only [hLane, hdrLane, headerAt]; omega

/-- **The bits of the child's `n'`** at `nb + j`, `j < n` (Q_sig's `bn + 2 + j`, `SigBits.n_bit`). -/
def NBits (v : Nat → FK) (nb n : Nat) : Prop := ∀ j < n, Out1 v nLane (.bit j) (nb + j)

theorem pub_s {sig : ByteArray} {T : Nat} (hS : Streamed M sig T) (hT : 29 ≤ T) (vk c' : Vector UInt8 32) :
    (pubOf vk c' sig).s = (List.range 4).map fun l => M.k (sLane l) := by
  simp only [pubOf]
  refine List.map_congr_left fun l hl => ?_
  have hl' := List.mem_range.mp hl
  rw [hS _ (by rw [sLane_eq]; (clear * - hT hl'; omega))]
  exact congrArg (kAt sig) (by simp only [sLane, hdrLane, headerAt]; (clear * - hl'; omega))

theorem pub_h {sig : ByteArray} {T : Nat} (hS : Streamed M sig T) (hT : 29 ≤ T) (vk c' : Vector UInt8 32) :
    (pubOf vk c' sig).h = (List.range 4).map fun l => M.k (hLane l) := by
  simp only [pubOf]
  refine List.map_congr_left fun l hl => ?_
  have hl' := List.mem_range.mp hl
  rw [hS _ (by rw [hLane_eq]; (clear * - hT hl'; omega))]
  exact congrArg (kAt sig) (by simp only [hLane, hdrLane, headerAt]; (clear * - hl'; omega))

theorem pub_n {sig : ByteArray} {T : Nat} (hS : Streamed M sig T) (hT : 29 ≤ T) (vk c' : Vector UInt8 32) :
    (pubOf vk c' sig).n = (M.k nLane).val.toNat := by
  rw [hS _ (by rw [nLane_eq]; (clear * - hT; omega))]
  rfl

/-! ## The tape's claims (lvm2 S2; T-V's `tapeClaims`) -/

/-- **The tape's claims as cells** (T-V's `tapeClaims` order): `D̃_l(r) = a_l` (`l < 4`) on `dBlock`, the
ring-switched slices of `D` on `C_main` at `σ ‖ τ ‖ sel(dSel)`, the boundary claims `D̃_l(bits(m)) = h_l`
(`m`'s bits the borrow chain's cells, `h_l` the child's header lanes). -/
def tapeClaimsC (p : Params) (z o : Nat) (oP : P47Out) : List CClaim :=
  ((List.range dLanes).map fun l => ⟨.main, .point (dBlock p) (oP.r ++ selC z o l 2), oP.v.getD l default⟩) ++
  [⟨.main, .ring ⟨p.nuMain, 0⟩ (oP.wire.sigma ++ oP.wire.tau ++ selC z o (dSel p) (dSelBits p)) oP.wire.ring.cs,
    oP.wire.ring.target⟩] ++
  (List.range 4).map fun l => ⟨.main, .point (dBlock p) (oP.mb ++ selC z o l 2), kc (hLane l)⟩

/-! ## `KS`'s output-lane claims -/

/-- `ksYPart` with the point as cells. -/
def ksYPartC (p : Params) (l : Nat) (ptc : List Cell) (z o : Nat) : Placement × List Cell :=
  if l < 14 then (⟨p.ksLog + slotLog, (layout0 p).ks⟩, ptc ++ selC z o (50 + l) slotLog)
  else (⟨p.ksLog, (layout0 p).ksY2 + (l - 14) * 2 ^ p.ksLog⟩, ptc)

/-- **`KS`'s output-lane openings** (`ksOutputClaims0`) as cells: `rk` the instance point, `vk` the
25 lanes. -/
def ksOutC (p : Params) (rk vk : List Cell) (z o : Nat) : List CClaim :=
  (List.range 25).map fun l =>
    ⟨.main, .point (ksYPartC p l rk z o).1 (ksYPartC p l rk z o).2, vk.getD l default⟩

end Lvm.Har
end
-- ===== end of `LvmQAsmArith2Claim` =====

-- ===== merged from `LvmQAsmArith2ClaimLink` (GOLF module merge: `LvmQAsmArith2ClaimLink.lean` is now a stub importing `LvmQAsmArith2`) =====
section
-- New for lvm (HAR-RC): the claims of the link phases (5: `CH` link, `chLink0`'s two ring claims and
-- 17 constant-lane claims; 7: `KS` link, `ksLink0`'s four `sumClaim`s) as cells, every challenge and
-- scalar loaded from its stream lanes. Reused: QA1's reading (`chLinkView`, `ksLinkView`, lane
-- functions `chQ1 … chQC`, `take_range_map`, `drop_range_map`, `scSpec_fst_getD`), HAR's
-- `chLinkPh_run`/`ksLinkPh_run`, QA2's `eqTab_eq` (the `KS` link's `eq(λ, ·)`), this family's `ringG`.

/-!
# Q_arith: the claims of the link phases

* **`chLinkG n Q z o blk ySlot`** (phase 5 from the reader at `P`, `P + 40 = 8 Q`): loads `ρ'` (the
  shift sumcheck's `n` challenges), `λ` (3), `μ` (the two-round sumcheck's 2 challenges), the two
  ring switches (`ringG` on the `in`/`Y` slices and their challenges), one constant cell; returns
  `chLinkC`: the two ring claims at `(ρ', λ, 0, 0, 0)` and `(ρ', μ, slot bits)`, the 17 constant
  lanes at `(ρ', slot l)`. **`chLinkG_val`**: the cells are `(chLink0 p blk ySlot (chLinkView …)).2`;
  `chLinkPh_claims`: `F`'s phase-5 claims (`chLinkPh`) for `m = M3.ofParts p …` (any bus/table parts).
* **`ksLinkG p Q z o`** (phase 7): loads `λ` (5), `ρ'` (`ksLog`), the four scalars; `eq(λ, ·)` by
  QA2's `eqTab`; returns `ksLinkC`: the four `sumClaim`s. **`ksLinkG_val`**, `ksLinkPh_claims`.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Loop.QRing Lvm.Q1 Lvm.QSig DM

variable {c : Ctx} {M : Mem}

/-! ## `F`'s side -/

/-! ## The `KS` link -/

/-- `λ`'s lanes (samples `ksLog … ksLog + 4`), `ρ'`'s (the shift sumcheck's answers), the four
scalars'. -/
def ksLamL (p : Params) (Q : Nat) : List Nat := (List.range laneBits).map fun j => Q + 9 * (p.ksLog + j)
def ksRhoL (p : Params) (Q : Nat) : List Nat :=
  (List.range p.ksLog).map fun i => Q + 9 * (p.ksLog + laneBits) + 6 + 15 * i
def ksValL (p : Params) (Q : Nat) : List Nat :=
  (List.range 4).map fun k => Q + 9 * (p.ksLog + laneBits) + 15 * p.ksLog + 3 * k

/-- The `KS` link's claims as cells (`om`: `eq(λ, ·)`, `rho'`, `vals`: the four scalars). -/
def ksLinkC (p : Params) (z o : Nat) (om rho' vals : List Cell) : List CClaim :=
  let L := layout0 p
  let lo := rho'.take p.recRowsLog
  [⟨.main, .sum p.nuMain ((List.range 25).map fun l =>
      (om.getD l default, (ksYPartC p l rho' z o).1, (ksYPartC p l rho' z o).2)), vals.getD 0 default⟩,
    ⟨.main, .sum p.nuMain ((List.range 25).map fun l =>
      (om.getD l default, ⟨p.ksLog + slotLog, L.ks⟩, rho' ++ selC z o l slotLog)), vals.getD 1 default⟩,
    ⟨.main, .sum p.nuMain ((List.range 17).map fun l =>
      (om.getD l default, ⟨p.recRowsLog, L.s + l * 2 ^ p.recRowsLog⟩, lo)), vals.getD 2 default⟩,
    ⟨.main, .sum p.nuMain ((List.range 17).map fun l =>
      (om.getD l default, ⟨p.recRowsLog, L.x + l * 2 ^ p.recRowsLog⟩, lo)), vals.getD 3 default⟩]

/-- **The `KS` link's claims in v1's layout** (phase 7; `P + 40 = 8 Q`). -/
def ksLinkGV1 (p : Params) (Q z o : Nat) : BM (List CClaim) := do
  let pl ← getPtr
  let _ ← loadAt (ksLamL p Q)
  let rho' ← loadAt (ksRhoL p Q)
  let vals ← loadAt (ksValL p Q)
  let eb ← eqTab (fun i => ec (pl.e + i)) (ec z) (ec o) false laneBits
  pure (ksLinkC p z o ((List.range 32).map fun l => ec (eb + l)) rho' vals)

/-! ### KS14 (lvm2 CR-K)

`M`'s claim has 17 more parts on the rows from the split, with coefficients `eq(λ, l)·sel(ρ')`: entries
`l + 32·(2^w − 1)` of a second `eq` table over `λ ‖ ρ'_{xl…}` (`w = ksLog − xl` coordinates of `ρ'`, all one). -/

/-- The second table's width: `λ`'s 5 coordinates and `ρ'`'s `ksLog − xl`. -/
def ksSelW (p : Params) : Nat := laneBits + (p.ksLog - ksXLog p)

/-- The index of `eq(λ, l)·sel` in the second table. -/
def ksTop (p : Params) : Nat := 32 * (2 ^ (p.ksLog - ksXLog p) - 1)

/-- The second table's coordinate cells: `λ`'s (`pl.e + i`), then `ρ'`'s from `xl`. -/
def ksSelAl (p : Params) (pe : Nat) (rho' : List Cell) (i : Nat) : Cell :=
  if i < laneBits then ec (pe + i) else ec ((rho'.getD (ksXLog p + (i - laneBits)) (ec 0)).n)

/-- The `KS` link's claims as cells under KS14 (`om`: `eq(λ, ·)`; `oms`: `eq(λ ‖ ρ'_{xl…}, ·)`). -/
def ksLinkC14 (p : Params) (z o : Nat) (om oms rho' vals : List Cell) : List CClaim :=
  let L := layout0 p
  let xl := ksXLog p
  let R := 2 ^ p.recRowsLog
  let xlo := rho'.take xl
  [⟨.main, .sum p.nuMain ((List.range 25).map fun l =>
      (om.getD l default, (ksYPartC p l rho' z o).1, (ksYPartC p l rho' z o).2)), vals.getD 0 default⟩,
    ⟨.main, .sum p.nuMain ((List.range 25).map fun l =>
      (om.getD l default, ⟨p.ksLog + slotLog, L.ks⟩, rho' ++ selC z o l slotLog)), vals.getD 1 default⟩,
    ⟨.main, .sum p.nuMain ((List.range 17).map (fun l =>
      (om.getD l default, ⟨p.ksLog, L.s + l * R⟩, rho')) ++ (List.range 17).map fun l =>
      (oms.getD (ksTop p + l) default, ⟨xl, L.s + l * R + ksSplit p⟩, xlo)), vals.getD 2 default⟩,
    ⟨.main, .sum p.nuMain ((List.range 17).map fun l =>
      (om.getD l default, ⟨xl, L.x + l * R⟩, xlo)), vals.getD 3 default⟩]

/-- **The `KS` link's claims under KS14** (phase 7; `P + 40 = 8 Q`). -/
def ksLinkG14 (p : Params) (Q z o : Nat) : BM (List CClaim) := do
  let pl ← getPtr
  let _ ← loadAt (ksLamL p Q)
  let rho' ← loadAt (ksRhoL p Q)
  let vals ← loadAt (ksValL p Q)
  let eb ← eqTab (fun i => ec (pl.e + i)) (ec z) (ec o) false laneBits
  let es ← eqTab (ksSelAl p pl.e rho') (ec z) (ec o) false (ksSelW p)
  pure (ksLinkC14 p z o ((List.range 32).map fun l => ec (eb + l))
    ((List.range (2 ^ ksSelW p)).map fun l => ec (es + l)) rho' vals)

/-- **The `KS` link's claims** (phase 7): KS14's or v1's. -/
def ksLinkG (p : Params) (Q z o : Nat) : BM (List CClaim) :=
  if p.ksLog ≤ p.recRowsLog then ksLinkG14 p Q z o else ksLinkGV1 p Q z o

/-! ## Instances: `P20`, `P8` (reader positions from `phaseFirst`, WP-16a's `aLane`) -/

end Lvm.Har
end
-- ===== end of `LvmQAsmArith2ClaimLink` =====

-- ===== merged from `LvmQAsmHarClaims` (GOLF module merge: `LvmQAsmHarClaims.lean` is now a stub importing `LvmQAsmArith2`) =====
section
-- New for lvm (HAR): phase 8–9's claim list as cells, in `decideProg`'s order (`claimsOf`): the table
-- claims, the Keccak and fixed claims of `CH`, the Keccak claims of `KS`, the `CH` link's, `KS`'s outputs,
-- the `KS` link's.

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop

/-- **The claims as cells** in `claimsOf`'s order (lvm2 S2; `bus.claims = []` for the lvm instance). -/
def claimsC (tabCs tapeCs ksCs ksOut clK : List CClaim) : List CClaim :=
  tabCs ++ (tapeCs ++ ksCs) ++ ksOut ++ clK

end Lvm.Har
end
-- ===== end of `LvmQAsmHarClaims` =====

/-!
# Q_arith after phases 4–7 (`qarithRest`)

`LvmQAsmProg.qarith C = phases47 C >>= qarithRest C` (BLUEPRINT A19, A23). Phase families (owners
in `docs/lvm/stages/HAR.md`): bus/tables (`LvmQAsmArith2Bus*`, `LvmQAsmArith2Tab*`), rings and claims
(`LvmQAsmArith2Ring*`, `LvmQAsmArith2Claim*`), stacked WHIR (`LvmQAsmArith2Whir*`). `Q_acc` (phase
3b, A23) is AC-Q's.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm Lvm.M3 Lvm.QAcc Lvm.QLink

/-- The placement record of a configuration (`P20`: `data20`, else `data8`). -/
def dataOf (C : QCfg) : QData := if C.rl = 14 then data20 else data8

/-- A placeholder cache: the circuit reads only the tables' shapes (`tabs_shape`). -/
def G0 : PG := cacheG (toProgram 0 0 (pure ()))

/-- `arrs` with empty public values (`PUB`, `QLT`): the same shapes (`arrsS_shape`), built without
`qltData` (4.5 s at `P20`). -/
def arrsS (C : QCfg) (D : QData) : List InArr :=
  (List.range 17).map (fun l => ⟨.K, C.rl, l, 17, [(false, Lvm.sCol C.p l)], fin D l, none⟩) ++
  [⟨.K, sgLog C, sgB C, 1, [(false, Lvm.sCol C.p 17)], fin D 17, none⟩] ++
  (List.range 17).map (fun l => ⟨.K, 9, xsB C + l, 17, [(false, Lvm.QAsm.xCol C l)], fin D (18 + l), none⟩) ++
  (List.range 4).map (fun l => ⟨.K, ysLog C, ysB C + l, 4, [(false, ksY C l + ysRow0 C)], fin D (35 + l), none⟩) ++
  (List.range 4).map (fun l =>
    ⟨.K, 0, mdB C + l, 4, [(false, ksY C l + (spongeBlocks C.p - 1))], fin D (39 + l), none⟩) ++
  [pubArr 10 (pbB C) 1 (false, 0) (fin D 43) [],
   pubArr C.aQT (qtB C) 1 (false, 0) (fin D 44) [],
   ⟨.K, C.bo, obB C, 1, [(false, D.aval)], fin D 45, none⟩]

/-- The tables with empty public values and the placeholder cache (`tabs`' shapes). -/
def tabsS (C : QCfg) (D : QData) : List Tab := lvmTabsC G0 (plOf D) D.groups (arrsS C D) (aux C D)

/-- **The sumcheck tables' shapes** of the record `D` (the table phase is built from them;
`shapesOf_eq`: those of `tabs C G D pub`, any `G`, `pub`). -/
def shapesOf (C : QCfg) (D : QData) : List TShape :=
  (sumcheckTabs (tabsS C D)).map Tab.shape

/-- `fixCols`' (table, column) indices, on shapes (`fixColsR_idx`). -/
def fixIdx (S : List TShape) (pubTab : Nat) : List (Nat × Nat) :=
  S.zipIdx.flatMap fun x => x.1.cols.zipIdx.filterMap fun ci => match ci.1 with
    | some _ => none
    | none => if x.2 == pubTab && ci.2 == 0 then none else some (x.2, ci.2)

/-- `Q_acc`'s inputs from the table gadget's output (BLUEPRINT §12.5; AC-Q's `AccIn`), on the sumcheck
tables' shapes `S` (`shapesOf C D`). -/
def accInOf (C : QCfg) (S : List TShape) (tab : List (List Cell × List Cell)) (z : Cell) : AccIn where
  L := tabEnd S C.p.tableRounds (tabPos C.p) / 8
  dk := C.p.accLog
  la := C.p.accLog / 2
  τp := 10
  pb := pbB C
  rc := tablePointC tab
  ppt := (tab.getD C.p.pubTab default).1
  pv := (tab.getD C.p.pubTab default).2.getD 0 z
  fx := (fixIdx S C.p.pubTab).map fun ji => (tab.getD ji.1 default).2.getD ji.2 z

/-! ## Padding the record-dependent rows

The record `D` (groups, placements) is computed from the program, and the table phase is built from
`D`: per row shape the groups are the binary decomposition of the shape's total rows, so a few rows more
or less of a shape change the groups and the iteration `D ↦ mkData (QT C D)` need not settle. `withPad`
pads the rows `m` emits, per shape, to a rounded total (`roundUp6`, at most ≈ 3 % more) with dummy rows
of the shape that read only zero cells. -/

/-- Add `k` rows of shape `σ` to per-shape counts (shapes in order of first use). -/
def addCnt (σ : Shape) (k : Nat) : List (Shape × Nat) → List (Shape × Nat)
  | [] => [(σ, k)]
  | (σ', n) :: l => if σ' = σ then (σ', n + k) :: l else (σ', n) :: addCnt σ k l

/-- **Rows per shape** of segments: a straight-line row is one row, a loop block's template row
`2^lsize` rows. -/
def rowsByShape (δ : List Seg) : List (Shape × Nat) :=
  δ.foldl (fun acc s => match s with
    | .row r => addCnt r.shape 1 acc
    | .blk B => B.tpl.foldl (fun acc r => addCnt r.shape (2 ^ B.lsize) acc) acc) []

/-- `n` rounded up to a multiple of `2^e`, `e = log₂ n − 5` (`0` below 64). -/
def roundUp6 (n : Nat) : Nat :=
  let g := 2 ^ (n.log2 - 5)
  (n + g - 1) / g * g

/-- A dummy row of shape `σ` reading the zero cells `zK`, `zE` (none for `fixmul`, `readd`). -/
def padRow (zK zE : Cell) (σ : Shape) : Option Row :=
  let args := σ.args.map fun t => match t with
    | .K => zK.addr
    | .E => zE.addr
  match σ.kind with
  | .muladd => some ⟨.muladd, σ.ty, args⟩
  | .lin => some ⟨.lin 0 0, σ.ty, args⟩
  | .assert0 => some ⟨.assert0, .K, args⟩
  | .loadE => some ⟨.loadE, σ.ty, args⟩
  | _ => none

/-- The padding rows of per-shape counts `cs`. -/
def padSegs (zK zE : Cell) (cs : List (Shape × Nat)) : List Seg :=
  cs.flatMap fun x => match padRow zK zE x.1 with
    | some r => List.replicate (roundUp6 x.2 - x.2) (.row r)
    | none => []

/-- **`m`, then its rows padded per shape** (`roundUp6`) with dummy rows on the zero cells. -/
def withPad {α : Type} (zK zE : Cell) (m : BM α) : BM α := fun p =>
  let r := m p
  (r.1, r.2 ++ padSegs zK zE (rowsByShape r.2))

/-- The position cells of opening `k` (`C_rec` 0, `C_main`'s levels 1…): Q_link's `pt.k + posIdx p k j`. -/
def posBase (C : QCfg) (k : Nat) : Nat := nK C + posIdx C.p k 0

/-- Opening `k`'s PoW field (`powSpec`'s output). -/
def pwBase (C : QCfg) (k : Nat) : Nat := pwB C + k

/-- **The rest of Q_arith built from a placement record `D`** (the assembler iterates
`D ↦ mkData (QT C D)` to a fixed point): phase 2, phase 3, `Q_acc`, the ring switches and claims,
phases 8–9, padded per row shape (`withPad`: the assembler's iteration settles). The table shapes `S`
are built once. -/
def qarithT (C : QCfg) (D : QData) (o : P47Out) : BM Unit := do
  let g := kc (pbB C)
  let p := C.p
  let S := shapesOf C D
  let z ← const .E 0 (kc 0)
  let one ← const .E 1 (kc 0)
  let zK ← const .K 0 (kc 0)
  let ksB : Placement := ⟨p.ksLog + slotLog, (layout0 p).ks⟩
  withPad zK z do
    -- phases 2–3 (HAR-BT), 3b (AC-Q)
    let bus ← busG p z one g (busPos p)
    let tab ← tabG S p.tableRounds (tabPos p) z one g bus
    qacc (accInOf C S tab z)
    -- ring switch and claims of phases 4–7 (HAR-RC; lvm2 S2: the tape's claims, `KS`'s)
    let rgK ← ringGkr (p.ksLog - 4) (aLane p 6) z.n
    let clK ← ksLinkG p (aLane p 7) z.n one.n
    let cs := claimsC (tabClaims S tab z) (tapeClaimsC p z.n one.n o) (kClaimsC ksB o.kko rgK)
      (ksOutC p o.rk o.vk z.n one.n) clK
    openG (cfgMain p (posBase C) (pwBase C)) (p.logN == 20 && p.nuMain == CMain.nu20)
      cs o.mb z one g

/-- **The rest of Q_arith** on the configuration's own record. -/
def qarithRest (C : QCfg) (o : P47Out) : BM Unit := qarithT C (dataOf C) o

end Lvm.Har
