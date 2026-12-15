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

/-- **The T24 tree batch** for `2^κ` rows: head, 24 tape layers (`RC[23 − step]`), the input end. -/
def treeProg24 (κ : ℕ) : VerifierProgram TreeOut24 :=
  treeHeadProg24 κ >>= fun v ↦
  layers6Sh Shape.tape κ (List.range 24) (firstClaim24 v) >>= fun claim ↦
  treeEnd6 (κ - 4) claim >>= fun en ↦ pure ⟨v, claim, en⟩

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

def layW24 (mode : IotaMode) (κ' rcs q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) : WRep → BM ClaimC
  | .first rl =>
    g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B >>= fun fs ↦
      layBody24 mode κ' rcs q claim gate z one fs (firstDotG z one B)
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
  sc2 11 q v' >>= fun lv ↦
  En.mleG claim.mu (lv.1.take 4) >>= fun mf ↦
  treeTotG24 z one wd.1 wd.2 (En.slC 11 q) (claim.point.getD (κ - 4 - 1) z) lv.1 >>= fun tot ↦
  g2Mul (mf.headD z) tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
  pure (lv.1, lv.1.take 4 ++ claim.point.take (κ - 4 - 1) ++ [lv.1.getD 4 z] ++ lv.1.drop 5, En.slC 11 q)

def treeEndG24 (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  match claim.w with
  | .lt pos β => treeEndCore24 κ q claim pos β gate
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
   else En.treeEndG κ q2 (cls.getLastD (claim24 hd)) gate) >>= fun en ↦
  pure ⟨hd, cls, en⟩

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
