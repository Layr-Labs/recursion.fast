/-
R9 (CryptoOps RECURSION): the T24 recursive tree gadget, a standalone evaluation harness and its
measurements.

  * `treeProg24` (spec side): FORMAT6 §6.2 rows 1–10 at Keccak-GKR shape `24 × 1`, written only from
    definitions of the PR #46 / #77 Lean tree (the parent's `kReads`, `gPoint`, `e2Reads`, `e2Sample`,
    `oLow`, `treeEnd6`) and the shape-generic tape definitions (`firstClaimSF Shape.tape`,
    `layers6Sh Shape.tape`), whose soundness at any `Shape.Ok` shape is PR #46's `layersSpec6`
    (instantiated at `Shape.tape` in `T24Spec.lean`). No middle-state commitment, no `c_st`, no middle
    opening; the input end is the parent's `treeEnd6` on a claim without a segment coordinate.
  * `treeG24` (gadget side): the circuit, built from the parent's gadget pieces. The head reads the lane
    point `G(3) D(4)` and no `c_st`; each layer is the parent's layer body at `κ − 1` with both iota
    slots holding `RC[23 − step]` (the identical-round-constant route of `LvmQKeccakGkr` §"The tape":
    `(1 + r)·ι + r·ι = ι` in characteristic 2), or one iota (`slim`); the input end is the parent's
    `treeEndG` (its segment terms meet the zero cell) or a trimmed copy without them.
  * `progMbQ24` (size estimate only): the deployed node program with the tree gadget replaced by `treeG24`,
    the later parts moved up by the tree's extra stream lanes, the CC fed placeholder middle-claim cells
    (an upper bound: the parent's middle claim rows are kept).
  * (`T24Gad.lean`) `main`: runs the spec (`VerifierProgram.after`) and the gadget (`Program.interp`) on the transcript
    events an instrumented copy of R4's T24 reference verifier logged on an honest R4 T24 tree proof, and
    prints every intermediate claim for a three-way comparison; or prints circuit statistics.

The depth-24 data tree is PR #44's idea; the gadget pieces reused here are PR #40/#46's (unchanged in #77).
Model-assisted (claude-opus-5-5) development code; not a certificate.
-/
import Lvm6QKTree
import Lvm6KLayer
import Lvm6NodeTiQ
import Lvm6NodeLay
import LvmE2VZero

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace R9T24

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK Lvm.Q1
open Lvm6 (Item rep rnd)

/-! ## 1. The T24 tree batch program (spec) -/

/-- §6.2 rows 1–7 at `24 × 1`: `δ`, `ρ`, `D⁰ D¹`, `u`, `o₄ … o₂₄`, the lane point (`G(3) D(4)`). -/
abbrev HeadV24 : Type := List K × List E2 × List E2 × E2 × List E2 × List E2

def treeHeadProg24 (κ : ℕ) : VerifierProgram HeadV24 :=
  kReads 4 >>= fun δ ↦ gPoint gRho (κ - 2) >>= fun ρ ↦ e2Reads 8 >>= fun dd ↦ e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦ gPoint gSeg 4 >>= fun lp ↦ pure (δ, ρ, dd, u, o', lp)

/-- The first claim: upstream `firstClaimS Shape.tape` (no segment, `committed = 0`) at `E2`. K1z: at the lane point
`(r₀, r₁, 0, 0, 0)` from the drawn `(r₀, …, r₄)`, whose `eq` weight vanishes on every output lane `ℓ ≥ 4`: the claim
is on the digest lanes `0 … 3` only. -/
def firstClaim24 (v : HeadV24) : KClaim E2 :=
  firstClaimSF Shape.tape (v.2.2.2.1 :: v.2.1) [] (v.2.2.2.2.2.take 2 ++ [0, 0, 0]) (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1) 0

structure TreeOut24 where
  v : HeadV24
  claim : KClaim E2
  en : EndOut

/-- K1b: `layer6Sh` whose position rounds 9–11 (lane bits 2–4) are vacuous (`sumcheckVacE2`): the tree's layer 0,
whose first claim (K1z) has no weight on a position `j ≥ 2^8`. -/
def layer6ShK (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  e2Reads LeanVM.Protocol.Verifier.productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckVacE2 gC3 vp.1 4 8 3 >>= fun lv ↦
  layerTailE2N claim s vp.2 lv

/-- K1b: `treeEnd6` whose rounds 9–11 (slot bits 3–5) are vacuous: with no segment coordinate (`r'_seg = 0`) no slot
`≥ 8` carries weight. -/
def treeEnd6K (P : ℕ) (claim : KClaim E2) : VerifierProgram EndOut :=
  sumcheckVacE2 gC2 (treeV' P claim) 3 8 3 >>= fun lv ↦
  e2Reads 64 >>= fun s ↦
  VerifierProgram.require (multilinearEvalF claim.mu (lv.1.take 4) *
    ∑ z ∈ Finset.range 64, treeWt (claim.point.getD P 0) (claim.point.getD (P - 1) 0) (lv.1.getD 4 0)
      claim.weights (lv.1.drop 5) z * s.getD z 0 = lv.2) >>= fun _ ↦
  pure ⟨lv.1, lv.1.take 4 ++ claim.point.take (P - 1) ++ [lv.1.getD 4 0] ++ lv.1.drop 5, s⟩

/-- **The T24 tree batch** for `2^κ` rows: head, 24 tape layers (`RC[23 − step]`), the input end. K1b: layer 0
(`layer6ShK`) and the input end (`treeEnd6K`) bind their last three rounds to `0`. -/
def treeProg24 (κ : ℕ) : VerifierProgram TreeOut24 :=
  treeHeadProg24 κ >>= fun v ↦
  layer6ShK Shape.tape κ 0 (firstClaim24 v) >>= fun c0 ↦
  layers6Sh Shape.tape κ (List.range' 1 23) c0 >>= fun claim ↦
  treeEnd6K (κ - 4) claim >>= fun en ↦ pure ⟨v, claim, en⟩

/-! ## 2. Stream items -/

def headItems24 (κ : ℕ) : List Lvm6.Item := [.K 4, .G 5, .D (κ - 2), .E 8, .G 1, .E 21, .G 3, .D 4]

def treeItems24 (κ : ℕ) : List Lvm6.Item := headItems24 κ ++ rep 24 (Lvm6.P18.layer (κ - 1)) ++ treeEndItems

/-! ## 3. The gadget -/

structure HeadC24 where
  δ : List Cell
  ρ : List C2
  dd : List C2
  u : C2
  o : List C2
  lp : List C2
  lanes : List C2
  mu : List C2
  value : C2

/-- The lane point `G(3) D(4)`: five coordinates, from lane `hA5`. -/
def lpL (κ a : ℕ) : List C2 := ld2 (hA5 κ a + 1) :: (List.range 4).map fun i ↦ ld2 (hA5 κ a + 10 + 9 * i)

/-- **The T24 head gadget**: the parent's rows 1–5, then the first claim `Σ_l eq(r_lane, l)·o_l`. -/
def treeHeadG24 (κ a : ℕ) : BM HeadC24 :=
  let δ := (List.range 4).map fun i ↦ kc (a + i)
  let ρ := ld2 (hA1 a + 1) :: (List.range (κ - 2)).map fun i ↦ ld2 (hA1 a + 10 + 9 * i)
  let dd := ddL κ a
  let u := ld2 (hA3 κ a + 1)
  let o' := (List.range 21).map fun i ↦ ld2 (hA4 κ a + 2 * i)
  let lp := lpL κ a
  g2Zero u >>= fun z ↦ g2One z >>= fun one ↦ g2One u >>= fun u1 ↦
  mapB (oLowG z u u1 dd) (List.range 4) >>= fun ol ↦
  -- K1z: the lane point `(r₀, r₁, 0, 0, 0)`, its zeros the head's own zero cell `z` (no new row).
  let lpz := lp.take 2 ++ [z, z, z]
  g2EqTab z [one] lpz >>= fun lanes ↦
  g2Dot z ((lanes.take 25).zip (ol ++ o')) >>= fun value ↦
  g2EqTab z [one] ((u :: ρ).take 4) >>= fun mu ↦
  pure ⟨δ, ρ, dd, u, ol ++ o', lpz, lanes, mu, value⟩

def claim24 (hd : HeadC24) : ClaimC := ⟨hd.value, hd.mu, (hd.u :: hd.ρ).drop 4, .first hd.lp⟩

/-- How a layer forms `ι`. `idRC`: the parent's two slots and mix, both slots `RC[23 − s]`.
`slim`: one slot. `parentRC`: the parent's slots `RC[11 − s]`, `RC[23 − s]` (a control: wrong at T24). -/
inductive IotaMode where
  | idRC
  | slim
  | parentRC
  deriving DecidableEq, Repr

def iotaM (mode : IotaMode) (z r : C2) (rcs : ℕ) (fs : List C2) : BM C2 :=
  match mode with
  | .idRC => iotaG z rcs 1 fs >>= fun i0 ↦ iotaG z rcs 1 fs >>= fun i1 ↦
      g2One r >>= fun r1 ↦ g2Mul r1 i0 z >>= fun u ↦ g2Mul r i1 u
  | .slim => iotaG z rcs 1 fs
  | .parentRC => iotaG z rcs 0 fs >>= fun i0 ↦ iotaG z rcs 1 fs >>= fun i1 ↦
      g2One r >>= fun r1 ↦ g2Mul r1 i0 z >>= fun u ↦ g2Mul r i1 u

/-- The parent's `layBody` with the iota of `iotaM`; `κ'` is the layer's `κ` (`κ − 1` at T24: `κ − 4`
eq rounds), `rcs` the step whose constant `RC[23 − rcs]` it uses. -/
def layBody24 (mode : IotaMode) (κ' rcs q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) : BM ClaimC :=
  let prodC := (List.range 47).map fun k ↦ ld2 (q + 2 * k)
  let s := ld2 (lA q + 1)
  let t0 := ld2 (lD κ' q)
  let t1 := ld2 (lD κ' q + 2)
  let t2 := ld2 (lD κ' q + 4)
  let β := ld2 (lE κ' q + 1)
  let r := claim.point.getD (κ' - 4) z
  projG z claim.mu prodC >>= fun proj ↦
  iotaM mode z r rcs fs >>= fun iota ↦
  g2Sum z claim.mu >>= fun sm ↦ g2Mul iota sm proj >>= fun e1 ↦ g2Add e1 claim.value >>= fun e1' ↦
  g2Assert e1' gate >>= fun _ ↦
  instG z one s >>= fun mu' ↦ g2Sum z mu' >>= fun kap ↦
  hornerG z s prodC >>= fun v0 ↦
  eqRounds6 (lB q) v0 claim.point >>= fun vp ↦
  sc4 11 (lC κ' q) vp.1 >>= fun lc ↦
  dotG lc.1 >>= fun dot ↦
  g2Mul kap t0 z >>= fun kt0 ↦ g2Add kap t1 >>= fun k1 ↦ g2Mul k1 t2 kt0 >>= fun m ↦
  g2Mul dot m lc.2 >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  pure ⟨v', mu', vp.2, .lt lc.1 β⟩

/-- K1b: a vacuous plain round of count 4 at lane `q`: `sc4Round`'s five rows with the challenge read as `z` and the
last row's `c₀` as the round's claim (`nc = t'·z + claim`, the claim itself when `z = 0`). -/
def sc4VacRound (q : ℕ) (z claim : C2) : BM (C2 × C2) :=
  let c2 := ld2 (q + 2)
  let c3 := ld2 (q + 4)
  g2Add claim c2 >>= fun s ↦ g2Add s c3 >>= fun c1 ↦ g2Mul c3 z c2 >>= fun t ↦
    g2Mul t z c1 >>= fun t' ↦ g2Mul t' z claim >>= fun nc ↦ pure (z, nc)

/-- K1b: `R` vacuous rounds of count 4 from lane `q` (16 lanes apart, as `sc4`). -/
def sc4Vac (z : C2) : ℕ → ℕ → C2 → BM (List C2 × C2)
  | 0, _, claim => pure ([], claim)
  | R + 1, q, claim => sc4VacRound q z claim >>= fun rc ↦ sc4Vac z R (q + 16) rc.2 >>= fun res ↦
    pure (rc.1 :: res.1, res.2)

/-- K1b: a vacuous plain round of count 3 at lane `q`: `scRound2`'s three rows with the challenge read as `z` and the
last row's `c₀` as the round's claim. -/
def scRound2Vac (q : ℕ) (z claim : C2) : BM (C2 × C2) :=
  let c2 := ld2 (q + 2)
  g2Add claim c2 >>= fun c1 ↦ g2Mul c2 z c1 >>= fun t ↦ g2Mul t z claim >>= fun nc ↦ pure (z, nc)

/-- K1b: `R` vacuous rounds of count 3 from lane `q` (`roundLanes2` apart, as `sc2`). -/
def sc2Vac (z : C2) : ℕ → ℕ → C2 → BM (List C2 × C2)
  | 0, _, claim => pure ([], claim)
  | R + 1, q, claim => scRound2Vac q z claim >>= fun rc ↦ sc2Vac z R (q + roundLanes2) rc.2 >>= fun res ↦
    pure (rc.1 :: res.1, res.2)

/-- K1b: `k` plain rounds of count 4 (`sc4`), then `m` vacuous ones (`sc4Vac`): `sumcheckVacE2`'s gadget. -/
def sc4K (z : C2) (k m q : ℕ) (claim : C2) : BM (List C2 × C2) :=
  sc4 k q claim >>= fun la ↦ sc4Vac z m (q + 16 * k) la.2 >>= fun lb ↦ pure (la.1 ++ lb.1, lb.2)

/-- K1b: `k` plain rounds of count 3 (`sc2`), then `m` vacuous ones (`sc2Vac`): `sumcheckVacE2`'s gadget. -/
def sc2K (z : C2) (k m q : ℕ) (claim : C2) : BM (List C2 × C2) :=
  sc2 k q claim >>= fun la ↦ sc2Vac z m (q + 14 * k) la.2 >>= fun lb ↦ pure (la.1 ++ lb.1, lb.2)

/-- K1b: `layBody24` for the tree's layer 0: the position rounds 9–11 are `sc4Vac` (their coordinates the layer's zero
cell `z`), so the final check and the next layer read the local point `(ℓ₀, …, ℓ₇, 0, 0, 0)`. -/
def layBody24K (mode : IotaMode) (κ' rcs q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) : BM ClaimC :=
  let prodC := (List.range 47).map fun k ↦ ld2 (q + 2 * k)
  let s := ld2 (lA q + 1)
  let t0 := ld2 (lD κ' q)
  let t1 := ld2 (lD κ' q + 2)
  let t2 := ld2 (lD κ' q + 4)
  let β := ld2 (lE κ' q + 1)
  let r := claim.point.getD (κ' - 4) z
  projG z claim.mu prodC >>= fun proj ↦
  iotaM mode z r rcs fs >>= fun iota ↦
  g2Sum z claim.mu >>= fun sm ↦ g2Mul iota sm proj >>= fun e1 ↦ g2Add e1 claim.value >>= fun e1' ↦
  g2Assert e1' gate >>= fun _ ↦
  instG z one s >>= fun mu' ↦ g2Sum z mu' >>= fun kap ↦
  hornerG z s prodC >>= fun v0 ↦
  eqRounds6 (lB q) v0 claim.point >>= fun vp ↦
  sc4K z 8 3 (lC κ' q) vp.1 >>= fun lc ↦
  dotG lc.1 >>= fun dot ↦
  g2Mul kap t0 z >>= fun kt0 ↦ g2Add kap t1 >>= fun k1 ↦ g2Mul k1 t2 kt0 >>= fun m ↦
  g2Mul dot m lc.2 >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  pure ⟨v', mu', vp.2, .lt lc.1 β⟩

def layW24 (mode : IotaMode) (κ' rcs q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) : WRep → BM ClaimC
  | .first rl =>
    g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B >>= fun fs ↦
      layBody24K mode κ' rcs q claim gate z one fs (firstDotG z one B)
  | .lt pos β =>
    if pos.length = 11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBody24 mode κ' rcs q claim gate z one fs (ltDotG z one B (pos.take 6))
    else failG claim one gate

def layer24G (mode : IotaMode) (κ' rcs q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layW24 mode κ' rcs q claim gate z one claim.w

/-- The layers with constant steps `rcss` (normally `0 … 23`), lanes advancing one layer each; every
claim after a layer. -/
def lays24G (mode : IotaMode) (κ' : ℕ) : List ℕ → ℕ → ClaimC → Cell → BM (List ClaimC)
  | [], _, _, _ => pure []
  | rcs :: rcss, q, claim, gate =>
    layer24G mode κ' rcs q claim gate >>= fun o ↦
    lays24G mode κ' rcss (layEnd (Lvm6.P18.layer κ') q) o gate >>= fun os ↦ pure (o :: os)

/-! ### The trimmed input end (no segment terms) -/

def vG24 (κ : ℕ) (z : C2) (claim : ClaimC) (cwp cwl : C2) : BM C2 :=
  g2Sum z claim.mu >>= fun msum ↦ g2Add cwp cwl >>= fun d ↦
  g2Mul (claim.point.getD (κ - 4 - 1) z) d cwp >>= fun inner ↦
  g2Mul msum inner claim.value

def rotTabsG24 (z : C2) (sl ta : List C2) : BM (List C2 × List C2) :=
  mapB (fun t ↦ g2Dot z ((List.range 56).map fun i ↦ (sl.getD i z, ta.getD ((i + 8 + t) % 64) z)))
    (List.range 64) >>= fun rh ↦
  mapB (fun t ↦ g2Dot z ((List.range 8).map fun i ↦ (sl.getD (56 + i) z, ta.getD ((i + t) % 64) z)))
    (List.range 64) >>= fun rl ↦ pure (rh, rl)

def treeTotG24 (z one : C2) (ta bc sl : List C2) (rtop : C2) (ϱ : List C2) : BM C2 :=
  rotTabsG24 z sl ta >>= fun R ↦
  g2EqTab z [one] (ϱ.drop 5) >>= fun te ↦
  mapB (fun o ↦ laneFormG z bc (fun k ↦ R.1.getD (k % 64) z) o >>= fun a ↦
    laneFormG z bc (fun k ↦ R.2.getD (k % 64) z) (o + 1) >>= fun b ↦ g2Add a b)
    (List.range 8) >>= fun X ↦
  g2Dot z ((List.range 8).map fun o ↦ (te.getD o z, X.getD o z)) >>= fun T1 ↦
  g2Dot z ((List.range 4).map fun o ↦ (te.getD o z, X.getD o z)) >>= fun T2 ↦
  g2One rtop >>= fun rtop1 ↦ g2One (ϱ.getD 4 z) >>= fun ϱtop1 ↦
  g2Mul rtop1 ϱtop1 z >>= fun cP ↦ g2Mul rtop (ϱ.getD 4 z) z >>= fun cL ↦
  g2Mul cP T1 z >>= fun a1 ↦ g2Mul cL T2 a1

def treeEndCore24 (κ q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell) :
    BM (List C2 × List C2 × List C2) :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  En.wDataG z one pos β >>= fun wd ↦
  En.cwG z wd.1 wd.2 cPbits >>= fun cwp ↦ En.cwG z wd.1 wd.2 cLbits >>= fun cwl ↦
  vG24 κ z claim cwp cwl >>= fun v' ↦
  sc2K z 8 3 q v' >>= fun lv ↦
  En.mleG claim.mu (lv.1.take 4) >>= fun mf ↦
  treeTotG24 z one wd.1 wd.2 (En.slC 11 q) (claim.point.getD (κ - 4 - 1) z) lv.1 >>= fun tot ↦
  g2Mul (mf.headD z) tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
  pure (lv.1, lv.1.take 4 ++ claim.point.take (κ - 4 - 1) ++ [lv.1.getD 4 z] ++ lv.1.drop 5, En.slC 11 q)

def treeEndG24 (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  match claim.w with
  | .lt pos β => treeEndCore24 κ q claim pos β gate
  | .first _ => pure ([], [], [])

/-- K1b: the parent's tree end (`En.treeEndCore`) with its rounds 9–11 vacuous (`sc2Vac`, coordinates the end's zero
cell `z`). -/
def treeEndCoreK (κ q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell) :
    BM (List C2 × List C2 × List C2) :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  En.wDataG z one pos β >>= fun wd ↦
  En.cwG z wd.1 wd.2 cPbits >>= fun cwp ↦ En.cwG z wd.1 wd.2 cLbits >>= fun cwl ↦
  En.vG κ z claim cwp cwl >>= fun v' ↦
  sc2K z 8 3 q v' >>= fun lv ↦
  En.mleG claim.mu (lv.1.take 4) >>= fun mf ↦
  En.treeTotG z one wd.1 wd.2 (En.slC 11 q) (claim.point.getD (κ - 4) z) (claim.point.getD (κ - 4 - 1) z)
    lv.1 >>= fun tot ↦
  g2Mul (mf.headD z) tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
  pure (lv.1, lv.1.take 4 ++ claim.point.take (κ - 4 - 1) ++ [lv.1.getD 4 z] ++ lv.1.drop 5, En.slC 11 q)

def treeEndGK (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  match claim.w with
  | .lt pos β => treeEndCoreK κ q claim pos β gate
  | .first _ => pure ([], [], [])

/-! ### The T24 tree gadget -/

structure TreeOut24C where
  hd : HeadC24
  claims : List ClaimC
  en : List C2 × List C2 × List C2

/-- **The T24 tree batch gadget** for `2^κ` rows, lanes from `a`. `rcss` the layers' constant steps
(`List.range 24`), `κ'` the layers' `κ` (`κ − 1`). -/
def treeG24 (mode : IotaMode) (slimEnd : Bool) (κ' : ℕ) (rcss : List ℕ) (κ a : ℕ) (gate : Cell) :
    BM TreeOut24C :=
  let q1 := layEnd (headItems24 κ) a
  let q2 := layEnd (rep rcss.length (Lvm6.P18.layer κ')) q1
  treeHeadG24 κ a >>= fun hd ↦
  lays24G mode κ' rcss q1 (claim24 hd) gate >>= fun cls ↦
  (if slimEnd then treeEndG24 κ q2 (cls.getLastD (claim24 hd)) gate
   else treeEndGK κ q2 (cls.getLastD (claim24 hd)) gate) >>= fun en ↦
  pure ⟨hd, cls, en⟩

/-! ### K1b: the vacuous rounds re-execute `vacRoundsE2` -/

section K1bRuns

variable {c : Ctx} {M : Mem}

theorem bm_bind_assocK {α β γ : Type} (m : BM α) (f : α → BM β) (g : β → BM γ) :
    (m >>= f) >>= g = m >>= fun x ↦ f x >>= g := by
  funext p
  simp only [bind_apply, List.append_assoc, Ptr.adv_append]

theorem bm_pure_bindK {α β : Type} (a : α) (f : α → BM β) : ((pure a : BM α) >>= f) = f a := by
  funext p
  simp only [bind_apply, pure_apply, Ptr.adv_nil, List.nil_append]

theorem rep_addK (k m : ℕ) (l : List Lvm6.Item) : rep (k + m) l = rep k l ++ rep m l := by
  simp only [rep, List.replicate_add, List.flatten_append]

theorem layEnd_rep3K (g : ℕ) : ∀ (n a : ℕ), layEnd (rep n (rnd 3 g)) a = a + 16 * n
  | 0, a => rfl
  | n + 1, a => by
    rw [rep_succ, layEnd_append, layEnd_rep3K g n]
    simp only [rnd, layEnd]; ring

theorem layEnd_rep2K (g : ℕ) : ∀ (n a : ℕ), layEnd (rep n (rnd 2 g)) a = a + 14 * n
  | 0, a => rfl
  | n + 1, a => by
    rw [rep_succ, layEnd_append, layEnd_rep2K g n]
    simp only [rnd, layEnd]; ring

theorem hs_sc4VacRound {z : C2} (hz : z.val M = 0) (q : ℕ) (claim : C2) :
    Hs c M (sc4VacRound q z claim) (fun rc ↦ rc.1 = z ∧ ev2 M rc.2 = ev2 M claim) :=
  hs_bind (hs_g2Add _ _) fun _ _ ↦ hs_bind (hs_g2Add _ _) fun _ _ ↦
    hs_bind (hs_g2Mul _ _ _) fun _ _ ↦ hs_bind (hs_g2Mul _ _ _) fun _ _ ↦
      hs_bind (hs_g2Mul _ _ _) fun _ hnc ↦ hs_pure ⟨rfl, by
        rw [ev2_mul hnc, ev2_zero hz, mul_zero, zero_add]⟩

theorem hs_scRound2Vac {z : C2} (hz : z.val M = 0) (q : ℕ) (claim : C2) :
    Hs c M (scRound2Vac q z claim) (fun rc ↦ rc.1 = z ∧ ev2 M rc.2 = ev2 M claim) :=
  hs_bind (hs_g2Add _ _) fun _ _ ↦ hs_bind (hs_g2Mul _ _ _) fun _ _ ↦
    hs_bind (hs_g2Mul _ _ _) fun _ hnc ↦ hs_pure ⟨rfl, by
      rw [ev2_mul hnc, ev2_zero hz, mul_zero, zero_add]⟩

theorem hs_sc4Vac_pt {z : C2} (hz : z.val M = 0) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc4Vac z R q claim) fun o ↦ o.1 = List.replicate R z
  | 0, _, _ => hs_pure rfl
  | R + 1, q, claim => hs_bind (hs_sc4VacRound hz q claim) fun rc hrc ↦
      hs_bind (hs_sc4Vac_pt hz R (q + 16) rc.2) fun res hres ↦ hs_pure (by
        show rc.1 :: res.1 = z :: List.replicate R z
        rw [hrc.1, hres])

theorem hs_sc2Vac_pt {z : C2} (hz : z.val M = 0) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc2Vac z R q claim) fun o ↦ o.1 = List.replicate R z
  | 0, _, _ => hs_pure rfl
  | R + 1, q, claim => hs_bind (hs_scRound2Vac hz q claim) fun rc hrc ↦
      hs_bind (hs_sc2Vac_pt hz R (q + roundLanes2) rc.2) fun res hres ↦ hs_pure (by
        show rc.1 :: res.1 = z :: List.replicate R z
        rw [hrc.1, hres])

/-- **`sc4Vac` re-executes the vacuous rounds of count 4.** -/
theorem sc4Vac_runs (g : ℕ) (hg : g ≤ 64) {z : C2} (hz : z.val M = 0) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc4Vac z R q claim) fun o ↦
      Runs M (layItems (rep R (rnd 3 g)) q) (vacRoundsE2 g (ev2 M claim) 4 R)
        (fun res ↦ res.1 = o.1.map (ev2 M) ∧ res.2 = ev2 M o.2)
  | 0, _, _ => hs_pure (runs_pure ⟨rfl, rfl⟩)
  | R + 1, q, claim => by
    refine hs_bind (hs_sc4VacRound hz q claim) fun rc ⟨h1, h2⟩ ↦
      hs_bind (sc4Vac_runs g hg hz R (q + 16) rc.2) fun res hres ↦ hs_pure ?_
    rw [lay_rnd3']
    rw [h2] at hres
    have e : vacRoundsE2 g (ev2 M claim) 4 (R + 1) =
        ((roundPolyE2 4 (ev2 M claim) none >>= fun msg ↦ e2Sample g >>= fun ch ↦ pure (msg, ch)) >>=
          fun _ ↦ vacRoundsE2 g (ev2 M claim) 4 R >>= fun r ↦ pure ((0 : E2) :: r.1, r.2)) := by
      simp only [vacRoundsE2, bind_assoc, pure_bind]
    rw [e]
    refine runs_bind' (l₂ := layItems (rep R (rnd 3 g)) (q + 16)) rfl (runs_plain4 g hg q _) fun _ _ ↦ ?_
    refine runs_bind' (l₂ := []) (List.append_nil _).symm hres fun r hr ↦ runs_pure ?_
    show (0 : E2) :: r.1 = (rc.1 :: res.1).map (ev2 M) ∧ r.2 = ev2 M res.2
    rw [hr.1, hr.2, h1, List.map_cons, ev2_zero hz]
    exact ⟨rfl, rfl⟩

/-- **`sc2Vac` re-executes the vacuous rounds of count 3.** -/
theorem sc2Vac_runs (g : ℕ) (hg : g ≤ 64) {z : C2} (hz : z.val M = 0) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc2Vac z R q claim) fun o ↦
      Runs M (layItems (rep R (rnd 2 g)) q) (vacRoundsE2 g (ev2 M claim) 3 R)
        (fun res ↦ res.1 = o.1.map (ev2 M) ∧ res.2 = ev2 M o.2)
  | 0, _, _ => hs_pure (runs_pure ⟨rfl, rfl⟩)
  | R + 1, q, claim => by
    refine hs_bind (hs_scRound2Vac hz q claim) fun rc ⟨h1, h2⟩ ↦
      hs_bind (sc2Vac_runs g hg hz R (q + roundLanes2) rc.2) fun res hres ↦ hs_pure ?_
    rw [rep_succ, lay_rnd2]
    rw [h2] at hres
    have e : vacRoundsE2 g (ev2 M claim) 3 (R + 1) =
        ((roundPolyE2 3 (ev2 M claim) none >>= fun msg ↦ e2Sample g >>= fun ch ↦ pure (msg, ch)) >>=
          fun _ ↦ vacRoundsE2 g (ev2 M claim) 3 R >>= fun r ↦ pure ((0 : E2) :: r.1, r.2)) := by
      simp only [vacRoundsE2, bind_assoc, pure_bind]
    rw [e]
    refine runs_bind' (l₂ := layItems (rep R (rnd 2 g)) (q + 14)) rfl (runs_plain3 g hg q _) fun _ _ ↦ ?_
    refine runs_bind' (l₂ := []) (List.append_nil _).symm hres fun r hr ↦ runs_pure ?_
    show (0 : E2) :: r.1 = (rc.1 :: res.1).map (ev2 M) ∧ r.2 = ev2 M res.2
    rw [hr.1, hr.2, h1, List.map_cons, ev2_zero hz]
    exact ⟨rfl, rfl⟩

/-- **`sc4K` re-executes `sumcheckVacE2` at count 4**; its point has `k + m` cells. -/
theorem sc4K_runs (g : ℕ) (hg : g ≤ 64) {z : C2} (hz : z.val M = 0) (k m q : ℕ) (claim : C2) :
    Hs c M (sc4K z k m q claim) fun o ↦
      Runs M (layItems (rep (k + m) (rnd 3 g)) q) (sumcheckVacE2 g (ev2 M claim) 4 k m)
        (fun res ↦ res.1 = o.1.map (ev2 M) ∧ res.2 = ev2 M o.2) ∧ o.1.length = k + m := by
  unfold sc4K
  refine hs_bind (hs_and (sc4_runs g hg k q claim) (hs_sc4_len k q claim)) fun la ⟨hla, hlal⟩ ↦
    hs_bind (hs_and (sc4Vac_runs g hg hz m (q + 16 * k) la.2) (hs_sc4Vac_pt hz m _ la.2))
      fun lb ⟨hlb, hlbp⟩ ↦ hs_pure ⟨?_, ?_⟩
  · rw [rep_addK, layItems_append, layEnd_rep3K]
    unfold sumcheckVacE2
    refine runs_bind hla fun a ha ↦ ?_
    rw [ha.2]
    refine runs_bind' (l₂ := []) (List.append_nil _).symm hlb fun b hb ↦ runs_pure ⟨?_, hb.2⟩
    show a.1 ++ b.1 = (la.1 ++ lb.1).map (ev2 M)
    rw [ha.1, hb.1, List.map_append]
  · show (la.1 ++ lb.1).length = k + m
    rw [List.length_append, hlal, hlbp, List.length_replicate]

/-- **`sc2K` re-executes `sumcheckVacE2` at count 3**; its point has `k + m` cells. -/
theorem sc2K_runs (g : ℕ) (hg : g ≤ 64) {z : C2} (hz : z.val M = 0) (k m q : ℕ) (claim : C2) :
    Hs c M (sc2K z k m q claim) fun o ↦
      Runs M (layItems (rep (k + m) (rnd 2 g)) q) (sumcheckVacE2 g (ev2 M claim) 3 k m)
        (fun res ↦ res.1 = o.1.map (ev2 M) ∧ res.2 = ev2 M o.2) ∧ o.1.length = k + m := by
  unfold sc2K
  refine hs_bind (hs_and (sc2_runs g hg k q claim) (hs_sc2 k q claim)) fun la ⟨hla, hlal, _⟩ ↦
    hs_bind (hs_and (sc2Vac_runs g hg hz m (q + 14 * k) la.2) (hs_sc2Vac_pt hz m _ la.2))
      fun lb ⟨hlb, hlbp⟩ ↦ hs_pure ⟨?_, ?_⟩
  · rw [rep_addK, layItems_append, layEnd_rep2K]
    unfold sumcheckVacE2
    refine runs_bind hla fun a ha ↦ ?_
    rw [ha.2]
    refine runs_bind' (l₂ := []) (List.append_nil _).symm hlb fun b hb ↦ runs_pure ⟨?_, hb.2⟩
    show a.1 ++ b.1 = (la.1 ++ lb.1).map (ev2 M)
    rw [ha.1, hb.1, List.map_append]
  · show (la.1 ++ lb.1).length = k + m
    rw [List.length_append, hlal, hlbp, List.length_replicate, List.length_map, sc2Ans_length]

theorem hs_scRound2Vac_fst (q : ℕ) (z claim : C2) : Hs c M (scRound2Vac q z claim) (fun rc ↦ rc.1 = z) :=
  hs_bind (hs_g2Add _ _) fun _ _ ↦ hs_bind (hs_g2Mul _ _ _) fun _ _ ↦ hs_bind (hs_g2Mul _ _ _) fun _ _ ↦ hs_pure rfl

theorem hs_sc2Vac_len (z : C2) : ∀ (R q : ℕ) (claim : C2), Hs c M (sc2Vac z R q claim) fun o ↦ o.1.length = R
  | 0, _, _ => hs_pure rfl
  | R + 1, q, claim => hs_bind (hs_scRound2Vac_fst q z claim) fun rc _ ↦
      hs_bind (hs_sc2Vac_len z R (q + roundLanes2) rc.2) fun res hres ↦ hs_pure (by
        show (rc.1 :: res.1).length = R + 1
        rw [List.length_cons, hres])

/-- `sc2K`'s point has `k + m` cells (no value hypothesis: for the shape lemmas). -/
theorem hs_sc2K_len (z : C2) (k m q : ℕ) (claim : C2) : Hs c M (sc2K z k m q claim) fun o ↦ o.1.length = k + m := by
  unfold sc2K
  exact hs_bind (hs_sc2 k q claim) fun la hla ↦ hs_bind (hs_sc2Vac_len z m _ la.2) fun lb hlb ↦ hs_pure (by
    show (la.1 ++ lb.1).length = k + m
    rw [List.length_append, hla.1, hlb, List.length_map, sc2Ans_length])

end K1bRuns

end R9T24

/-! ## 4. The T24-substituted node program (size estimate; not a deployable circuit) -/

namespace Lvm6.Node.Ti
open Lvm6.Node.Mb Lvm6.Node.Dep Lvm6.BF
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

/-- The tree's extra stream lanes at T24 (the later parts' lanes move up by this). -/
def dT24 : ℕ := layEnd (R9T24.treeItems24 18) 0 - layEnd (treeItems 18) 0

/-- `node6EF` with the T24 tree gadget; the link at `B K₁ K₂`; the CC's middle claim fed placeholder cells. -/
def node6EF24 (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) (B K₁ K₂ : ℕ) (slim : Bool := false) : FM Lvm6.Node.NodeOutE :=
  lift (R9T24.treeG24 (if slim then .slim else .idRC) slim 17 (List.range 24) 18 aTree gate) >>= fun t ↦
  spG6F 13 (aSp + dT24) gate >>= fun s ↦
  lift (ksLinkG6 13 10 B K₁ K₂ (aLink + dT24) gate) >>= fun l ↦
  lift (Lvm6.QD.ty6 Ti pubC ain yIn own ownY (aTy + dT24) gate) >>= fun y ↦
  pure ⟨⟨t.hd.δ, t.hd.ρ, t.hd.dd, t.hd.u, List.replicate 6 t.hd.u, t.hd.u, t.en.2.1, t.en.2.2⟩, s, l, y⟩

def preQ24 (lay : Lvm.Typed.Lay) (B K₁ K₂ : ℕ) (slim : Bool := false) : FM Lvm6.Node.NodeOutE :=
  node6EF24 (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC B K₁ K₂ slim >>= fun o ↦
    lift famR >>= fun _ ↦ pure o

/-- **`progMbQ` with the T24 tree** (size estimate); `slim`: one iota per layer and the trimmed end. -/
def progMbQ24 (lay : Lvm.Typed.Lay) (B K₁ K₂ : ℕ) (slim : Bool := false) : Lvm.Loop.Program × List Lvm.M3.Tab :=
  let r := preQ24 lay B K₁ K₂ slim st0Q
  let T := mbTLF (mbPar6 lay) (progOfSt r.2) lay
  (progOfSt (ccGoF r.1 lay T ccbC gateC r.2).2, T)

end Lvm6.Node.Ti
