-- New for M-f1 (H(0) fold, package F1): the stage-2 tree phase hosting riders over host layers of either kind
-- (`Ride.LKind`): `K` today's layer (`layerR`), `H` the H(0) layer (six `z` rounds, three slot rounds, the pivot).
import Lvm6RideProg
import Lvm6KHFam

/-!
# The tree phase with riders on layers of two kinds (`treeProgRK`)

* `cntR kd P L h`: the number of coefficients host round `h` of layer `L` reads (`roundPolyE2`'s count): `4` on a
  `K` layer (three values, as today); on an `H` layer `hostDegK + 1` (three values on the `z` rounds; two on a slot
  round without a cubic rider, three with one), matching `Ride.roundKindsK`.
* `rideRoundsN`: `rideRounds` with the count per round (`rideRoundsN_four`: count `4` everywhere is `rideRounds`).
* `pivotR`: the pivot with riders in flight, in the order of the schedule (`Ride.pivotOf`) and of the prover:
  `m₀ m₁`, then the held rider claims `bs`, then `β`; the host's value is `v := c + Σ μ·heldFac·b` (`bsumP`;
  subtraction rule, as at `closeR`, each held claim weighted by the challenges of the rounds it was paused through,
  `heldFac`); `β` binds no rider. The next claim is `Lvm6.KH.pivotClaim` at `rz` (the six `z` challenges) and `ρ`
  (the three slot challenges).
* `layerRH` (an `H` layer), `layerRK kd` (`layerR` where `kd L = K`), `layersRK kd`, `treeProgRK kd`;
  `layerRK_kdK`, `layersRK_kdK`, `treeProgRK_kdK`: at today's kinds `kdK` these are today's programs.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm.E2V Lvm6.KPack

/-- **Coefficients host round `h` of layer `L` reads** (`roundPolyE2`'s count, one more than the values sent). -/
def cntR (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (L h : ℕ) : ℕ :=
  match kd L with
  | .K => 4
  | .H => Ride.hostDegK kd L h (Ride.ridersAt P L h) + 1

variable {σ : Type}

/-- **The host rounds of layer `L` with riders**, round `h` reading `cnt h` coefficients. -/
def rideRoundsN (D : Driver σ) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    List ℕ → E2 → List (Ride.Rider × E2) → St σ →
      VerifierProgram (List E2 × E2 × List (Ride.Rider × E2) × St σ)
  | [], c, acts, st => pure ([], c, acts, st)
  | h :: hs, c, acts, st =>
    joins D st (startsAt P L h) c acts >>= fun ja =>
    roundPolyE2 (cnt h) ja.1 none >>= fun msg => e2Sample gC3 >>= fun x =>
    ends D ja.2 (endingAt P L h) (polyEvalF msg x) (bindPt P L h x st) >>= fun ec =>
    rideRoundsN D P L cnt hs ec.1 ja.2 ec.2 >>= fun res => pure (x :: res.1, res.2)

/-- Count `4` on every round is today's `rideRounds`. -/
theorem rideRoundsN_four (D : Driver σ) (P : List Ride.Stretch) (L : ℕ) : ∀ (hs : List ℕ) (c : E2)
    (acts : List (Ride.Rider × E2)) (st : St σ),
    rideRoundsN D P L (fun _ ↦ 4) hs c acts st = rideRounds D P L hs c acts st
  | [], _, _, _ => rfl
  | h :: hs, c, acts, st => by
    simp only [rideRoundsN, rideRounds]
    congr; funext ja; congr; funext msg; congr; funext x; congr; funext ec
    rw [rideRoundsN_four D P L hs]

/-- The held claims after a close or a pivot (`closeR`'s update). -/
def heldOf (P : List Ride.Stretch) (L : ℕ) (bs : List E2) (old : Ride.Rider → E2) (r : Ride.Rider) : E2 :=
  match ((inflightAt P L).zip bs).find? (fun p => p.1.r == r) with
  | some p => p.2
  | none => old r

/-! ## The weight of a held claim paused through the end of its layer (main's decision (a), 2026-12-18) -/

/-- **The pause factor** of a stretch in flight on a layer with `nh` host rounds whose challenges are `xs`: the
product of the challenges of the rounds after its last ridden round (`s.h₀ + s.n − 1`) to the layer's end. A round's
`c₁` is derived from the running claim, so a held share `μ·b` the prover leaves out of the round messages is carried
as `μ·b·x` per paused round. Empty product (no pause, e.g. every stretch of `P2`) is `1`. -/
def heldFac (nh : ℕ) (s : Ride.Stretch) (xs : List E2) : E2 :=
  ((List.range' (s.h₀ + s.n) (nh - (s.h₀ + s.n))).map fun h => xs.getD h 0).prod

/-- **`Σ μ_j · heldFac_j · b_j`** over the riders in flight: the held claims' share of the running claim at the
pivot (`v = lv.2 + bsumP P L acts 9 lv.1 bs`). -/
def bsumP (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × E2)) (nh : ℕ) (xs : List E2)
    (bs : List E2) : E2 :=
  (List.zipWith (fun (sx : Ride.Stretch) b => muOf acts sx.r * heldFac nh sx xs * b) (inflightAt P L) bs).sum

/-- **The pivot of an `H` layer with riders in flight**: `m₀ m₁`, the riders' claims `bs`, `β`; the host's value
after the slot rounds is `lv.2 + Σ μ·heldFac·b` (`bsumP`: a rider paused after its last ridden round carries the
challenges of the paused rounds, `heldFac`; `1` with no pause); the next claim is the pivot's at `rz = lv.1.take 6`, `ρ = lv.1.drop 6`; the
claims are held. With no rider in flight this is `Lvm6.KH.pivotH`. -/
def pivotR (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × E2)) (st : St σ) (claim : KClaim E2) (s : E2)
    (point : List E2) (lv : List E2 × E2) : VerifierProgram (KClaim E2 × St σ) :=
  e2Reads 2 >>= fun m =>
  e2Reads (inflightAt P L).length >>= fun bs =>
  e2Sample gC2 >>= fun beta =>
  pure (KH.pivotClaim claim.weights s point (lv.1.take 6) (lv.1.drop 6) (lv.2 + bsumP P L acts 9 lv.1 bs)
      (m.getD 0 0) (m.getD 1 0) beta,
    { st with held := heldOf P L bs st.held })

/-- **An `H` layer with riders**: today's head (product, projection and `ι` check, `s`, the equality rounds), the
nine host rounds (`z` rounds h0–5, slot rounds h6–8) with riders, the pivot. -/
def layerRH (D : Driver σ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ) (claim : KClaim E2)
    (st : St σ) : VerifierProgram (KClaim E2 × St σ) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF Shape.tape κ L claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  rideRoundsN D P L (cntR kd P L) (List.range 9) vp.1 [] st >>= fun rr =>
  pivotR P L rr.2.2.1 rr.2.2.2 claim s vp.2 (rr.1, rr.2.1)

/-- **A host layer of the kind `kd L`.** -/
def layerRK (kd : ℕ → Ride.LKind) (D : Driver σ) (P : List Ride.Stretch) (κ L : ℕ) (claim : KClaim E2)
    (st : St σ) : VerifierProgram (KClaim E2 × St σ) :=
  match kd L with
  | .K => layerR D P κ L claim st
  | .H => layerRH D kd P κ L claim st

def layersRK (kd : ℕ → Ride.LKind) (D : Driver σ) (P : List Ride.Stretch) (κ : ℕ) :
    List ℕ → KClaim E2 → St σ → VerifierProgram (KClaim E2 × St σ)
  | [], c, st => pure (c, st)
  | L :: Ls, c, st => layerRK kd D P κ L c st >>= fun r => layersRK kd D P κ Ls r.1 r.2

/-- **The tree phase hosting riders on layers of the kinds `kd`.** -/
def treeProgRK (kd : ℕ → Ride.LKind) (D : Driver σ) (P : List Ride.Stretch) (κ : ℕ) :
    VerifierProgram (TreeOut × σ) :=
  kReads 4 >>= fun δ ↦ gPoint gRho (κ - 2) >>= fun ρ ↦ e2Reads 8 >>= fun dd ↦ e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦ gPoint gSeg 4 >>= fun lanes ↦ D.pre >>= fun d ↦
  layersRK kd D P κ (List.range 24) (firstClaimT (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLow u dd ++ o'))
    ⟨d, fun _ => [], fun _ => 0⟩ >>= fun r ↦
  treeEnd6 κ r.1 >>= fun en ↦
  pure (⟨δ, ρ, dd, u, oLow u dd ++ o', ⟨lanes, r.1⟩, en⟩, r.2.d)

/-! ## Today's instance -/

theorem layerRK_K {kd : ℕ → Ride.LKind} {L : ℕ} (hk : kd L = .K) (D : Driver σ) (P : List Ride.Stretch) (κ : ℕ)
    (claim : KClaim E2) (st : St σ) : layerRK kd D P κ L claim st = layerR D P κ L claim st := by
  simp only [layerRK, hk]

theorem layerRK_H {kd : ℕ → Ride.LKind} {L : ℕ} (hk : kd L = .H) (D : Driver σ) (P : List Ride.Stretch) (κ : ℕ)
    (claim : KClaim E2) (st : St σ) : layerRK kd D P κ L claim st = layerRH D kd P κ L claim st := by
  simp only [layerRK, hk]

theorem layersRK_kdK (D : Driver σ) (P : List Ride.Stretch) (κ : ℕ) : ∀ (Ls : List ℕ) (c : KClaim E2) (st : St σ),
    layersRK Ride.kdK D P κ Ls c st = layersR D P κ Ls c st
  | [], _, _ => rfl
  | L :: Ls, c, st => by
    simp only [layersRK, layersR, layerRK_K (rfl : Ride.kdK L = .K)]
    congr; funext r; exact layersRK_kdK D P κ Ls r.1 r.2

theorem treeProgRK_kdK (D : Driver σ) (P : List Ride.Stretch) (κ : ℕ) :
    treeProgRK Ride.kdK D P κ = treeProgR D P κ := by
  simp only [treeProgRK, treeProgR, layersRK_kdK]

end Lvm6.K.RideP
