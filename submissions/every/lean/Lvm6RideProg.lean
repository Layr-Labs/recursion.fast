-- New for M-c3 (C7 stage 2, package 3): the step verifier's tree phase hosting riders, at the specification level
-- (`E2` DSL), the compact-front recovery of `t₀` at a close with riders, an executable model of the rider
-- bookkeeping on a synthetic honest transcript, and the counted verifier cost against ALLCS.
import Lvm6RideWire
import Lvm6KProg
import LvmFieldE2Correct

/-!
# The stage-2 tree phase with riders (`treeProgR`)

The program walks `stage2A`'s tree part (`Lvm6RideWire.wire2`): the tree head, the riders' preamble (`Driver.pre`),
24 host layers (`layerR`), the tree's input end. A host layer is today's `layer6`/`layer6K` (product, projection and
`ι` check, `s`, 14 equality rounds) followed by
* `rideRounds`: per position round `h` a fresh `G 1` join per stretch starting there (`c ← c + μ·b`, `b` the rider's
  start claim or its claim held from the last crossing), the host's cubic message (`roundPolyE2 4`, unchanged
  format), the host's `G 2` challenge (bound into every rider of the round), then the end of every sub-chain whose
  last round it was (`Driver.endP` reads its end values; `c ← c + μ·endF`), `Lvm6RideSound.split_end`;
* `closeR`: `t₀ t₁ t₂`, then one claim `b` per rider in flight; today's closing checked against `c + Σ μ·b`
  (`Lvm6RideSound.split_cross`, subtraction rule); `β`; the held claims are kept for the re-join.
The riders' own phases enter only through a `Driver` (preamble, start claims, end programs): that is the interface
package 2 fixed (`directions/M-c2/STATUS.md`, "Interface").

`t0_recover`: the close's equation determines `t₀` (for `W, S ≠ 0`), so the compact front keeps deriving it.
`Sim`: an executable model (honest prover, verifier, compact decoder) on `FE2`.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm.E2V Lvm6.KPack

/-- The join draw's grind (`(1, 1)` group of the ledger). -/
abbrev gJoin : ℕ := 1

/-! ## The schedule queries the program uses -/

def startsAt (P : List Ride.Stretch) (L h : ℕ) : List Ride.Stretch :=
  P.filter fun s => s.layer == L && s.h₀ == h

def endingAt (P : List Ride.Stretch) (L h : ℕ) : List Ride.Stretch :=
  P.filter fun s => s.layer == L && s.h₀ + s.n == h + 1 && s.k₀ + s.n == s.r.len

def inflightAt (P : List Ride.Stretch) (L : ℕ) : List Ride.Stretch := Ride.Wire.inflightW P L

/-! ## The program -/

/-- **What the riders' phases provide**: the preamble after the tree head (`τ`, the caller, the core head, the link
draws), each sub-chain's start claim in plain form, and its end program (reads the end values given the sub-chain's
challenges, returns `endF` in plain form and the new state; it may draw, e.g. `γ`, `β`, A23's `κ`, `t`). -/
structure Driver (σ : Type) where
  pre : VerifierProgram σ
  start : Ride.Rider → σ → E2
  endP : Ride.Rider → List E2 → σ → VerifierProgram (E2 × σ)

/-- The riders' state through the tree: the driver's, each sub-chain's challenges so far, the claims held at the
last crossing. -/
structure St (σ : Type) where
  d : σ
  pts : Ride.Rider → List E2
  held : Ride.Rider → E2

/-- The join scalar of a rider on the current layer. -/
def muOf (acts : List (Ride.Rider × E2)) (r : Ride.Rider) : E2 :=
  ((acts.find? fun a => a.1 == r).map (·.2)).getD 0

variable {σ : Type}

/-- Joins before a host round: one `G 1` draw per stretch, `c ← c + μ·b`. -/
def joins (D : Driver σ) (st : St σ) :
    List Ride.Stretch → E2 → List (Ride.Rider × E2) → VerifierProgram (E2 × List (Ride.Rider × E2))
  | [], c, acts => pure (c, acts)
  | s :: ss, c, acts => e2Sample gJoin >>= fun μ =>
      joins D st ss (c + μ * (if s.k₀ = 0 then D.start s.r st.d else st.held s.r)) ((s.r, μ) :: acts)

/-- Ends after a host round: the end program of every sub-chain that ended, `c ← c + μ·endF` (char 2). -/
def ends (D : Driver σ) (acts : List (Ride.Rider × E2)) :
    List Ride.Stretch → E2 → St σ → VerifierProgram (E2 × St σ)
  | [], c, st => pure (c, st)
  | s :: ss, c, st => D.endP s.r (st.pts s.r) st.d >>= fun ed =>
      ends D acts ss (c + muOf acts s.r * ed.1) { st with d := ed.2 }

/-- The host's challenge of round `h` is the challenge of every rider on that round. -/
def bindPt (P : List Ride.Stretch) (L h : ℕ) (x : E2) (st : St σ) : St σ :=
  { st with pts := fun r => if (Ride.ridersAt P L h).any (fun rk => rk.1 == r) then st.pts r ++ [x] else st.pts r }

/-- **The position rounds of host layer `L` with riders.** -/
def rideRounds (D : Driver σ) (P : List Ride.Stretch) (L : ℕ) :
    List ℕ → E2 → List (Ride.Rider × E2) → St σ →
      VerifierProgram (List E2 × E2 × List (Ride.Rider × E2) × St σ)
  | [], c, acts, st => pure ([], c, acts, st)
  | h :: hs, c, acts, st =>
    joins D st (startsAt P L h) c acts >>= fun ja =>
    roundPolyE2 4 ja.1 none >>= fun msg => e2Sample gC3 >>= fun x =>
    ends D ja.2 (endingAt P L h) (polyEvalF msg x) (bindPt P L h x st) >>= fun ec =>
    rideRounds D P L hs ec.1 ja.2 ec.2 >>= fun res => pure (x :: res.1, res.2)

/-- `Σ μ_j b_j` over the riders in flight. -/
def bsum (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × E2)) (bs : List E2) : E2 :=
  (List.zipWith (fun (sx : Ride.Stretch) b => muOf acts sx.r * b) (inflightAt P L) bs).sum

/-- **The close with riders in flight** (subtraction rule): `t`, the riders' claims, today's closing against
`c + Σ μ b`, `β`; the claims are held. With no rider in flight this is `layerTailE2N`. -/
def closeR (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × E2)) (st : St σ) (claim : KClaim E2) (s : E2)
    (point : List E2) (lv : List E2 × E2) : VerifierProgram (KClaim E2 × St σ) :=
  e2Reads 3 >>= fun t =>
  e2Reads (inflightAt P L).length >>= fun bs =>
  VerifierProgram.require (dotF ((eqKernelF lv.1).take keccakBits) claim.weights *
      (sumF (instWeightsF s) * t.getD 0 0 + (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) =
    lv.2 + bsum P L acts bs) >>= fun _ =>
  e2Sample gC2 >>= fun beta =>
  pure (⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), instWeightsF s, point,
      linearTransposeF (batchWF lv.1 beta)⟩,
    { st with held := fun r => match ((inflightAt P L).zip bs).find? (fun p => p.1.r == r) with
        | some p => p.2
        | none => st.held r })

/-- **A host layer** (`layer6`, and `layer6K`'s vacuous rounds 8–10 on layer 0), with riders. -/
def layerR (D : Driver σ) (P : List Ride.Stretch) (κ L : ℕ) (claim : KClaim E2) (st : St σ) :
    VerifierProgram (KClaim E2 × St σ) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF Shape.tape κ L claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  (if L = 0 then
      rideRounds D P L (List.range 8) vp.1 [] st >>= fun rr =>
        vacRoundsE2 gC3 rr.2.1 4 3 >>= fun v => pure (rr.1 ++ v.1, v.2, rr.2.2.1, rr.2.2.2)
    else rideRounds D P L (List.range 11) vp.1 [] st) >>= fun rr =>
  closeR P L rr.2.2.1 rr.2.2.2 claim s vp.2 (rr.1, rr.2.1)

def layersR (D : Driver σ) (P : List Ride.Stretch) (κ : ℕ) :
    List ℕ → KClaim E2 → St σ → VerifierProgram (KClaim E2 × St σ)
  | [], c, st => pure (c, st)
  | L :: Ls, c, st => layerR D P κ L c st >>= fun r => layersR D P κ Ls r.1 r.2

/-- **The tree phase hosting riders** (stage 2 with `P = P2`): the head (`treeProg`'s rows 1–5 and the lane point),
the riders' preamble, 24 host layers, the tree's input end. Returns today's `TreeOut` and the riders' state. -/
def treeProgR (D : Driver σ) (P : List Ride.Stretch) (κ : ℕ) : VerifierProgram (TreeOut × σ) :=
  kReads 4 >>= fun δ ↦ gPoint gRho (κ - 2) >>= fun ρ ↦ e2Reads 8 >>= fun dd ↦ e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦ gPoint gSeg 4 >>= fun lanes ↦ D.pre >>= fun d ↦
  layersR D P κ (List.range 24) (firstClaimT (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLow u dd ++ o'))
    ⟨d, fun _ => [], fun _ => 0⟩ >>= fun r ↦
  treeEnd6 κ r.1 >>= fun en ↦
  pure (⟨δ, ρ, dd, u, oLow u dd ++ o', ⟨lanes, r.1⟩, en⟩, r.2.d)

/-! ## The compact front: `t₀` is still determined at every close -/

section Recover

variable {F : Type} [Field F] [CharP F 2]

/-- The recovered `t₀` from the close's right side `v = c + Σ μ b`. -/
def t0Of (W S v t1 t2 : F) : F := (v / W + (S + t1) * t2) / S

/-- **Recovery at a close**: for `W, S ≠ 0` the closing equation holds iff `t₀` is the recovered value; so the
decoder that writes `t0Of` and the verifier that reads `t₀` accept the same compact proofs. -/
theorem t0_recover (W S v t0 t1 t2 : F) (hW : W ≠ 0) (hS : S ≠ 0) :
    W * (S * t0 + (S + t1) * t2) = v ↔ t0 = t0Of W S v t1 t2 := by
  unfold t0Of
  rw [eq_div_iff hS]
  constructor
  · intro h
    have e : S * t0 + (S + t1) * t2 = v / W := by rw [eq_div_iff hW, mul_comm]; exact h
    rw [mul_comm t0 S, ← e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro h
    rw [mul_comm t0 S] at h
    rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    field_simp

end Recover

/-! ## The counted verifier cost against ALLCS -/

/-- Field multiplications a rider round costs the verifier today when it runs on its own: an equality-mode round
`c₀ = v + r(c₁+c₂)` and a quadratic evaluation (3), a cubic plain round (3), a quadratic plain round (2). -/
def ownRoundMuls : Ride.Rider → ℕ → ℕ
  | .zc, _ | .spL0, _ | .spL1, _ | .spL2, _ | .spL3, _ | .spL4, _ | .spL5, _ => 3
  | _, _ => 2

/-- The removed work: every rider round's own message evaluation (its challenges are now the host's). -/
def removedMuls (P : List Ride.Stretch) : ℕ :=
  (P.map fun s => ((List.range s.n).map fun j => ownRoundMuls s.r (s.k₀ + j)).sum).sum

/-- The added work: one product per join (`μ·b`), per end (`μ·endF`), per carried claim at a crossing (`μ·b`),
the equality prefix of the equality-mode riders (one product per coordinate: zc 20, each sponge layer 14) and its
product into the sponge layers' ends (6). -/
def addedMuls (P : List Ride.Stretch) : ℕ :=
  P.length + ((P.filter fun s => s.k₀ + s.n == s.r.len).length) + Ride.crossings P + (20 + 6 * 14) + 6

theorem cost_PH : removedMuls Ride.PH = 608 ∧ addedMuls Ride.PH = 184 ∧
    Ride.qSS Ride.stage2A + 228 = Ride.qSS Ride.cur := by
  decide +kernel

/-! ## An executable model: honest prover, verifier, compact decoder (`FE2`) -/

namespace Sim

open Lvm

def fe (a b : UInt64) : FE2 := ⟨FK.ofUInt64 a, FK.ofUInt64 b⟩

/-- A deterministic stream of field elements (the model's challenges and random tables). -/
def rnd (k : ℕ) : FE2 :=
  fe (UInt64.ofNat (k * 0x9E3779B97F4A7C15 + 0x632BE59BD9B4E019)) (UInt64.ofNat (k * 0xC2B2AE3D27D4EB4F + 0x165667B1))

def pmul (a b : List FE2) : List FE2 :=
  (List.range (a.length + b.length - 1)).map fun k => ((List.range (k + 1)).map fun i => a.getD i 0 * b.getD (k - i) 0).sum

def padd (a b : List FE2) : List FE2 := (List.range (max a.length b.length)).map fun k => a.getD k 0 + b.getD k 0

def pscale (m : FE2) (a : List FE2) : List FE2 := a.map (m * ·)

def peval (c : List FE2) (x : FE2) : FE2 := c.foldr (fun a acc => a + x * acc) 0

/-- The round polynomial (coefficients `c₀..c₃`) of the product of multilinear tables, first variable = low bit. -/
def roundPoly (ts : List (Array FE2)) : List FE2 :=
  let m := (ts.headD #[]).size / 2
  (List.range m).foldl (fun acc i =>
    padd acc (ts.foldl (fun p t => pmul p [t[2 * i]!, t[2 * i]! + t[2 * i + 1]!]) [1])) [0, 0, 0, 0]

def fold (x : FE2) (t : Array FE2) : Array FE2 :=
  (Array.range (t.size / 2)).map fun i => t[2 * i]! + x * (t[2 * i]! + t[2 * i + 1]!)

def tsum (ts : List (Array FE2)) : FE2 :=
  (List.range (ts.headD #[]).size).foldl (fun acc i => acc + ts.foldl (fun p t => p * t[i]!) 1) 0

def table (seed n : ℕ) : Array FE2 := (Array.range (2 ^ n)).map fun i => rnd (seed * 100003 + i)

/-- `eq(τ, ·)` as a table: `Π (1 + τ_i + x_i)`. -/
def eqTable (τ : List FE2) : Array FE2 :=
  (Array.range (2 ^ τ.length)).map fun i =>
    ((List.range τ.length).map fun j => if i.testBit j then τ.getD j 0 else 1 + τ.getD j 0).prod

def eqPre (r acc : List FE2) : FE2 := ((r.zip acc).map fun p => 1 + p.1 + p.2).prod

/-- The model: host layers A, B (11 cubic rounds each, three random tables); one equality-mode rider of 13 rounds
(`eq(τ,·)·a·b`), rounds 0–10 on A (crossing at A's close), 11–12 on B rounds 0–1, then its end values `a(pt), b(pt)`. -/
structure Msgs where
  μ1 : FE2
  rA : List (List FE2)   -- per round: c₀ c₂ c₃
  tA : List FE2          -- t₀ t₁ t₂
  bA : FE2               -- the rider's claim at A's close
  μ2 : FE2
  rB : List (List FE2)
  ends : List FE2        -- a(pt), b(pt)
  tB : List FE2
deriving Inhabited

def τ : List FE2 := (List.range 13).map fun i => rnd (7000 + i)
def hA : List (Array FE2) := [table 1 11, table 2 11, table 3 11]
def hB : List (Array FE2) := [table 4 11, table 5 11, table 6 11]
def rid : List (Array FE2) := [eqTable τ, table 7 13, table 8 13]
def xA (h : ℕ) : FE2 := rnd (9000 + h)
def xB (h : ℕ) : FE2 := rnd (9100 + h)
def WA : FE2 := rnd 501
def SA : FE2 := rnd 502
def WB : FE2 := rnd 503
def SB : FE2 := rnd 504

/-- **The honest prover.** -/
def prove : Msgs :=
  let μ1 := rnd 1001
  let (rA, hAf, rf) := (List.range 11).foldl (fun (acc : List (List FE2) × List (Array FE2) × List (Array FE2)) h =>
    let (ms, hs, rs) := acc
    let S := padd (roundPoly hs) (pscale μ1 (roundPoly rs))
    (ms ++ [[S.getD 0 0, S.getD 2 0, S.getD 3 0]], hs.map (fold (xA h)), rs.map (fold (xA h)))) ([], hA, rid)
  let HA := hAf.foldl (fun p t => p * t[0]!) 1
  let t1 := rnd 601
  let t2 := rnd 602
  let tA := [t0Of WA SA HA t1 t2, t1, t2]
  let bA := tsum rf
  let μ2 := rnd 1002
  let (rB, hBf, rg) := (List.range 11).foldl (fun (acc : List (List FE2) × List (Array FE2) × List (Array FE2)) h =>
    let (ms, hs, rs) := acc
    let S := if h < 2 then padd (roundPoly hs) (pscale μ2 (roundPoly rs)) else roundPoly hs
    (ms ++ [[S.getD 0 0, S.getD 2 0, S.getD 3 0]], hs.map (fold (xB h)),
      if h < 2 then rs.map (fold (xB h)) else rs)) ([], hB, rf)
  let ends := [(rg.getD 1 #[])[0]!, (rg.getD 2 #[])[0]!]
  let HB := hBf.foldl (fun p t => p * t[0]!) 1
  let u1 := rnd 603
  let u2 := rnd 604
  { μ1, rA, tA, bA, μ2, rB, ends, tB := [t0Of WB SB HB u1 u2, u1, u2] }

/-- One host round of the verifier: `c₁ = c + c₂ + c₃` derived, the new claim `S(x)`. -/
def vround (c : FE2) (m : List FE2) (x : FE2) : FE2 :=
  peval [m.getD 0 0, c + m.getD 1 0 + m.getD 2 0, m.getD 1 0, m.getD 2 0] x

def closeOK (W S v : FE2) (t : List FE2) : Bool :=
  W * (S * t.getD 0 0 + (S + t.getD 1 0) * t.getD 2 0) == v

/-- **The verifier** (the program's arithmetic, in order): joins, combined rounds, the crossing at A's close with the
subtraction rule, the re-join on B, the rider's end split, B's close. Inputs: the true start claims of the host
layers and of the rider (the model's stand-ins for the preceding phase). -/
def verify (m : Msgs) : Bool :=
  let cA0 := tsum hA
  let b0 := tsum rid
  let cA := (List.range 11).foldl (fun c h => vround c (m.rA.getD h []) (xA h)) (cA0 + m.μ1 * b0)
  let okA := closeOK WA SA (cA + m.μ1 * m.bA) m.tA
  let cB0 := tsum hB
  let ptB := ((List.range 11).map xA) ++ ((List.range 2).map xB)
  let endF := eqPre τ ptB * (m.ends.getD 0 0 * m.ends.getD 1 0)
  let cB := (List.range 11).foldl (fun c h =>
    let c' := vround c (m.rB.getD h []) (xB h)
    if h = 1 then c' + m.μ2 * endF else c') (cB0 + m.μ2 * m.bA)
  okA && closeOK WB SB cB m.tB

/-- The same verifier written as the fast twin would run it: one pass over a flat word list
(`μ1, 33 round words, t(3), b, μ2, 33 round words, 2 end values, t(3)`). -/
def flat (m : Msgs) : List FE2 :=
  [m.μ1] ++ m.rA.flatten ++ m.tA ++ [m.bA, m.μ2] ++ m.rB.flatten ++ m.ends ++ m.tB

def unflat (w : List FE2) : Msgs :=
  let g (o : ℕ) (n : ℕ) := (w.drop o).take n
  let rounds (o : ℕ) := (List.range 11).map fun h => g (o + 3 * h) 3
  { μ1 := w.getD 0 0, rA := rounds 1, tA := g 34 3, bA := w.getD 37 0, μ2 := w.getD 38 0, rB := rounds 39,
    ends := g 72 2, tB := g 74 3 }

def verifyFast (w : List FE2) : Bool := verify (unflat w)

/-- **The compact decoder**: the front without the two `t₀` (derived), recovered from the closes' equations. -/
def compact (m : Msgs) : List FE2 := (flat m).eraseIdx 74 |>.eraseIdx 34

def decode (w : List FE2) : List FE2 :=
  let m0 := unflat (w.take 34 ++ [0] ++ (w.drop 34).take 39 ++ [0] ++ w.drop 73)
  let cA := (List.range 11).foldl (fun c h => vround c (m0.rA.getD h []) (xA h)) (tsum hA + m0.μ1 * tsum rid)
  let t0A := t0Of WA SA (cA + m0.μ1 * m0.bA) (m0.tA.getD 1 0) (m0.tA.getD 2 0)
  let ptB := ((List.range 11).map xA) ++ ((List.range 2).map xB)
  let endF := eqPre τ ptB * (m0.ends.getD 0 0 * m0.ends.getD 1 0)
  let cB := (List.range 11).foldl (fun c h =>
    let c' := vround c (m0.rB.getD h []) (xB h)
    if h = 1 then c' + m0.μ2 * endF else c') (tsum hB + m0.μ2 * m0.bA)
  let t0B := t0Of WB SB cB (m0.tB.getD 1 0) (m0.tB.getD 2 0)
  w.take 34 ++ [t0A] ++ (w.drop 34).take 39 ++ [t0B] ++ w.drop 73

def tamper (w : List FE2) (i : ℕ) : List FE2 := w.set i (w.getD i 0 + 1)

/-- **The agreement check**: the honest transcript is accepted by the verifier and by its flat twin; the decoder
rebuilds the raw transcript from the compact one exactly; changing the rider's end value `a(pt)` (stand-in for
`A`), its claim `b` at the crossing, or one combined round value carrying the rider, is rejected. -/
def agree : Bool :=
  let m := prove
  let w := flat m
  verify m && verifyFast w && decode (compact m) == w &&
    !verifyFast (tamper w 72) && !verifyFast (tamper w 37) && !verifyFast (tamper w 5) &&
    !verifyFast (tamper w 40)


end Sim

end Lvm6.K.RideP
