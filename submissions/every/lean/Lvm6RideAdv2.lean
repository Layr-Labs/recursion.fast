-- New for M-c3v (C7 stage 2, deployed verifier, item 2): the advice for the derived words of the stage-2 tree phase
-- (the riders' host), as a state machine that carries the fast twin's state between calls.
import Lvm6RideTwinS
import Lvm6RideFill2
import GkrAdvice
import Lvm6RideAdvDrv
import Lvm6PQ2Params17

/-!
# The stage-2 advice for the derived words in front of the openings

Of stage 2's 196 derived words (98 values), 30 values are zero in an honest proof and need no advice: the head's
`o₄ … o₂₄` (their weight `eq(ℓ₀ ℓ₁ 0 0 0, ·)` is zero) and layer 0's three vacuous rounds (read and ignored). The
tail's 18 values are `TailAdvice`'s. The other 50 calls are this module's, in schedule order:

* kind 0, each layer's first product coefficient (`deriveP0`): `fLayerR`'s projection check is affine in it;
* kind 1, each layer's close `t₀` (`t0CloseF`, M-c3u): `fCloseR`'s check, with the running claim of the twin's
  position rounds (it carries every join and rider end of the layer);
* kind 2, the A23 line `h(0) h(1)` (32 bytes) at the wiring rider's end, today's formula;
* kind 3, the tree input end's first slice (`deriveS0`): `fTreeEnd6`'s check is affine in it.

`lens2` (the segment lengths) and `callKinds` are computed from `stage2A`. The state carries the claim entering the
layer and the twin's rider state `StF RStF`, so each call replays only the transcript entries added since the last
one (`pos`): the replay is linear. Every value is found by solving the check it enters (`solve`, affine in one
unknown, characteristic 2), so the advice agrees with the fast program by construction. The advice is untrusted
(`verifyFill_sound` holds for every advice function); this module is about completeness and cost only.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP.Adv2

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open RecursionFast Lvm Lvm.E2V Lvm6.KPack Lvm6.V

/-! ## Where the calls are -/

/-- An entry whose derived value the advice writes: a product, a close, the tree end's slices (`3, 0, …`), the A23
line (`2, 3, …`). The head's `o`'s (`3, 3, …`), the vacuous rounds (`3, 3, 3`) and the tail (`3, 3`) are not. -/
def advised : Ride.Ent → Bool
  | .e (3 :: 0 :: _) => true
  | .e (2 :: 3 :: _) => true
  | _ => false

/-- The call's kind: 0 product, 1 close, 2 the A23 line, 3 the tree end's slices. -/
def kindOf : Ride.Ent → Nat
  | .e (2 :: _) => 2
  | .e ks => if ks.length = 47 then 0 else if ks.length = 64 then 3 else 1
  | _ => 9

/-- Segment lengths: the entries in front of each advised entry, counted from the previous one. -/
def lensAux : Nat → List Ride.Ent → List Nat
  | _, [] => []
  | n, e :: es => if advised e then n :: lensAux 1 es else lensAux (n + 1) es

def lens2 : List Nat := lensAux 0 Lvm6.PQ2Params17.stage2PQ2

def callKinds : List Nat := (Lvm6.PQ2Params17.stage2PQ2.filter advised).map kindOf

/-! ## Solving a check for its one unknown -/

/-- The root of the affine `f` at `target` (characteristic 2): `(target + f 0) / (f 1 + f 0)`. -/
def solve (f : FE2 → FE2) (target : FE2) : FE2 := (target + f 0) * (f 1 + f 0)⁻¹

/-- A layer's first product coefficient from `fLayerR`'s projection check; the other 46 read at `o + 16 …`. -/
def deriveP0 (κ L : ℕ) (c : LClaim) (front : ByteArray) (o : ℕ) : FE2 :=
  let rest := (List.range 46).map fun i => fe2At front (o + 16 * (i + 1))
  solve (fun x => projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) (x :: rest) +
    iotaG Shape.tape κ L c.point c.W.rc * sumF c.mu) c.value

/-- The tree end's first slice from `fTreeEnd6`'s check; the other 63 read at `o + 16 …`. -/
def deriveS0 (κ : ℕ) (kc : KClaimF) (lv : List FE2 × FE2) (front : ByteArray) (o : ℕ) : FE2 :=
  let tail := (List.range 63).map fun i => fe2At front (o + 16 * (i + 1))
  solve (fun x => multilinearEvalF kc.mu (lv.1.take 4) * treeSumF κ kc lv.1 (x :: tail)) lv.2

/-- The close's `t₀` (`t0CloseF`), `t₁ t₂` and the riders' claims read at `o + 16`, `o + 32`, `o + 48 …`. -/
def deriveT0 (L : ℕ) (c : LClaim) (s : FE2) (rr : List FE2 × FE2 × List (Ride.Rider × FE2) × StF RStF)
    (front : ByteArray) (o : ℕ) : FE2 :=
  let bs := (List.range (inflightAt Ride.P2 L).length).map fun i => fe2At front (o + 48 + 16 * i)
  t0CloseF Ride.P2 L rr.2.2.1 c s (rr.1, rr.2.1) (fe2At front (o + 16)) (fe2At front (o + 32)) bs

/-- The A23 line `h(0) h(1)` (today's `GkrAdvice` formula): `h(0)` is the header's accumulator value, `h(1)` the
selector-weighted sum of the wire values `vs` (144 bytes before the line) with `κ` (the last two draws, `acc` newest
first), plus `h(0)` and the line's other 42 values. -/
def deriveLine (front : ByteArray) (o : ℕ) (acc : List NV) : Option ByteArray :=
  match acc with
  | .draw b :: _ :: .draw a :: _ =>
    let h0 := fe2At front (Lvm6.hdrLen P17 - 16)
    let vs := (List.range 4).map fun i => fe2At front (o - 144 + 16 * i)
    let rest := sumF ((List.range 42).map fun i => fe2At front (o + 16 * (i + 2)))
    some (GkrAdvice.bytes16 h0 ++ GkrAdvice.bytes16 (yOwnF vs [fe2OfAns a, fe2OfAns b] + h0 + rest))
  | _ => none

/-! ## The replay pieces -/

/-- The rider state at the tree's start. -/
def st0F : StF RStF := ⟨{}, fun _ => [], fun _ => 0⟩

/-- The commitment, the tree head and the riders' preamble, up to layer 0's product: the first claim and the
riders' state (`fTreeProgR`'s prefix). -/
def headF (DF : DriverF RStF) (κ : ℕ) : VF (LClaim × StF RStF) :=
  VF.bind (fCommit6B P17) fun _ =>
  VF.bind (fKReads 4) fun _ =>
  VF.bind (fGPoint gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPoint gSeg 4) fun lanes =>
  VF.bind DF.pre fun d =>
  VF.pure (fFirst (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLowF u dd ++ o'), { st0F with d := d })

/-- A layer from its product to its close (`fLayerR` without the projection check and the close). -/
def preCloseF (DF : DriverF RStF) (L : ℕ) (c : LClaim) (st : StF RStF) :
    VF (FE2 × List FE2 × (List FE2 × FE2 × List (Ride.Rider × FE2) × StF RStF)) :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fRoundsR DF Ride.P2 L vp.1 st) fun rr =>
  VF.pure (s, vp.2, rr)

/-! ## The advice -/

/-- The state between calls. -/
structure AdvSt where
  /-- Calls served. -/
  cut : Nat
  /-- Transcript entries replayed. -/
  pos : Nat
  /-- The current layer. -/
  L : Nat
  /-- The claim entering it (after kind 3: the tree's last claim). -/
  c : LClaim
  /-- The riders' state entering it. -/
  st : StF RStF
  /-- Its `s`, pack point and position rounds' result (after a kind-1 call). -/
  s : FE2
  pt : List FE2
  rr : List FE2 × FE2 × List (Ride.Rider × FE2) × StF RStF

def init : AdvSt := ⟨0, 0, 0, ⟨0, [], [], .mat #[]⟩, st0F, 0, [], ([], 0, [], st0F)⟩

/-- The close of the current layer, as `fLayerR` ends it. -/
def closeF (S : AdvSt) : VF (LClaim × StF RStF) :=
  fCloseR Ride.P2 S.L S.rr.2.2.1 S.rr.2.2.2 S.c S.s S.pt (S.rr.1, S.rr.2.1)

/-- **The stage-2 advice** with the riders' fast driver `DF`: the next derived value's bytes at `off`, from the
front as filled so far and the transcript `acc` (newest first). An empty answer makes the caller write nothing. -/
def advise (DF : DriverF RStF) (S : AdvSt) (front : ByteArray) (off : Nat) (acc : List NV) : AdvSt × ByteArray :=
  let κ := P17.logN + 1
  let n := acc.length
  let ev := (acc.take (n - S.pos)).reverse
  let S1 := { S with cut := S.cut + 1 }
  let fail : AdvSt × ByteArray := (S1, ByteArray.empty)
  match callKinds.getD S.cut 9 with
  | 0 =>
    if S.cut = 0 then
      match headF DF κ front ev with
      | some ((c, st), _) => ({ S1 with pos := n, L := 0, c := c, st := st }, GkrAdvice.bytes16 (deriveP0 κ 0 c front off))
      | none => fail
    else
      match closeF S front ev with
      | some ((c, st), _) =>
        ({ S1 with pos := n, L := S.L + 1, c := c, st := st },
          GkrAdvice.bytes16 (deriveP0 κ (S.L + 1) c front off))
      | none => fail
  | 1 =>
    match preCloseF DF S.L S.c S.st front ev with
    | some ((s, pt, rr), _) =>
      ({ S1 with pos := n, s := s, pt := pt, rr := rr }, GkrAdvice.bytes16 (deriveT0 S.L S.c s rr front off))
    | none => fail
  | 2 =>
    match deriveLine front off acc with
    | some b => (S1, b)
    | none => fail
  | 3 =>
    match VF.bind (closeF S) (fun r => VF.bind (fSumcheck gC2 (treeV'F κ (toKF r.1)) 3 (List.replicate 8 none))
        fun lv => VF.pure (r, lv)) front ev with
    | some (((c, st), lv), _) =>
      ({ S1 with pos := n, c := c, st := st }, GkrAdvice.bytes16 (deriveS0 κ (toKF c) lv front off))
    | none => fail
  | _ => fail

/-! ## M-c9b: the lean replay

The same replay as `advise`, without what serves only the decision's checks: no proof-of-work test on a draw
(`lSample`), no close check (`closeL`: the next claim only), the wiring rider's accumulator reads skipped whole, and
the products on `m2B` (`polyEvalFB`, `eqKernelAFB`, `laneWAB`, `outerUGFB`, `WRep.dotB`, `treeSumFB`,
`spSumMultiFB`). Each derived value is solved with its constant parts evaluated once (`deriveP0L`, `deriveS0L`). Every
value the advice writes is the one `advise` writes; nothing here is proved, and nothing needs to be (a wrong value
only makes an honest proof fail). -/

/-- A draw's value, its nonce read skipped, without the proof-of-work test. -/
def lSample : VF FE2 := VF.bind fRead fun _ => VF.bind fSample fun a => VF.pure (fe2OfAns a)

/-- Skip `n` transcript entries. -/
def lSkip (n : Nat) : VF Unit := fun _ tr => some ((), tr.drop n)

/-- `batchWFast` on `m2B`. -/
def batchWL (p : List FE2) (beta : FE2) : List FE2 :=
  if p.length = 11 then outerUGFB (eqKernelAFB (p.take 6)) (laneWAB (eqKernelAFB (p.drop 6)) beta)
  else batchWF p beta

/-- `dotKFast` on `m2B`. -/
def dotKL (lv w : List FE2) : FE2 :=
  if lv.length = 11 then weightedRefFB (eqKernelAFB (lv.take 6)) (eqKernelAFB (lv.drop 6)) w
  else dotF ((eqKernelF lv).take LeanVM.Protocol.Verifier.keccakBits) w

/-- `linearTransposeF` on arrays (characteristic 2: the column sums in any order). -/
def rhoA : Array Nat := #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def piL (i : Nat) : Nat := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

def ltA (w : Array FE2) : Array FE2 := Id.run do
  let mut g : Array FE2 := Array.replicate 1600 0
  for lane in [0:25] do
    for z in [0:64] do
      g := g.set! (64 * lane + z) (w.getD (64 * piL lane + (z + rhoA.getD lane 0) % 64) 0)
  let mut col : Array FE2 := Array.replicate 320 0
  for x in [0:5] do
    for z in [0:64] do
      col := col.set! (64 * x + z) (g.getD (64 * x + z) 0 + g.getD (64 * (x + 5) + z) 0 +
        g.getD (64 * (x + 10) + z) 0 + g.getD (64 * (x + 15) + z) 0 + g.getD (64 * (x + 20) + z) 0)
  let mut out : Array FE2 := #[]
  for lane in [0:25] do
    for z in [0:64] do
      out := out.push (g.getD (64 * lane + z) 0 + col.getD (64 * ((lane % 5 + 1) % 5) + z) 0 +
        col.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0)
  return out

/-- Zero-GMP `rcOuterF` on `m2B` for `.tro`. -/
def rcOuterFB_adv (A laneW : Array FE2) (rc : UInt64) : FE2 := Id.run do
  let mut bits : Array Nat := Array.mkEmpty 64
  for z in [0:64] do
    if ((rc >>> z.toUInt64) &&& 1) == 1 then bits := bits.push z
  let sh (l off : Nat) : FE2 :=
    let r := rhoA.getD l 0
    bits.foldl (fun acc z => acc + A.getD ((z + off + r) % 64) 0) 0
  let mut acc : FE2 := m2B (laneW.getD (Lvm.keccakPi 0) 0) (sh 0 0)
  for y in [0:5] do
    acc := acc + m2B (laneW.getD (Lvm.keccakPi (1 + 5 * y)) 0) (sh (1 + 5 * y) 0) +
      m2B (laneW.getD (Lvm.keccakPi (4 + 5 * y)) 0) (sh (4 + 5 * y) 1)
  return acc

/-- Zero-list `weightedRefFB` directly on `Array FE2`. -/
def weightedRefArr (eqZ eqL w : Array FE2) : FE2 := Id.run do
  let mut acc : FE2 := 0
  for l in [0:25] do
    let mut s : FE2 := 0
    let base := 64 * l
    for z in [0:64] do
      s := s + m2B (eqZ.getD z 0) (w.getD (base + z) 0)
    acc := acc + m2B (eqL.getD l 0) s
  return acc

/-- Zero-list `dotK` directly on `WRep` (no `ltA` or `List` conversion). -/
def dotKArr (lv : List FE2) (W : WRep) : FE2 :=
  if lv.length = 11 then
    match W with
    | .mat w => weightedRefArr (eqKernelAFB (lv.take 6)) (eqKernelAFB (lv.drop 6)) w
    | .tro _ _ _ _ _ => W.dotB (z6 lv) (eqKernelAFB (z6 lv)) (eqKernelAFB (lv.drop 6))
  else dotF ((eqKernelF lv).take LeanVM.Protocol.Verifier.keccakBits) W.arrB.toList

/-- Fast `m2B` `eqPreF`. -/
def eqPreFB_adv : List FE2 → List FE2 → FE2
  | [], [] => 1
  | r :: rs, a :: as => m2B (1 + r + a) (eqPreFB_adv rs as)
  | _, _ => 1

/-- Fast `m2B` `eqEvalF`. -/
def eqEvalFB_adv (left right : List FE2) : FE2 :=
  (List.zipWith (fun x z => 1 + x + z) left right).foldl m2B 1

/-- Fast `m2B` `wBatchF`, `wGF`, `oLowF`, `iotaG`, `fRoundPoly`, `fEnds`, `fFirst`. -/
def wBatchFB_adv (γ : FE2) (v : List FE2) : FE2 :=
  v.getD 0 0 + m2B γ (v.getD 1 0) + m2B (m2B γ γ) (v.getD 2 0)

def wGFB_adv (γ : FE2) (vs : List FE2) : FE2 :=
  vs.getD 0 0 + m2B γ (vs.getD 1 0) + m2B (m2B γ γ) (vs.getD 2 0 + vs.getD 3 0)

def oLowFB_adv (u : FE2) (dd : List FE2) : List FE2 :=
  (List.range 4).map fun m => m2B (1 + u) (dd.getD m 0) + m2B u (dd.getD (4 + m) 0)

def iotaGB_adv (sh : LeanVM.Protocol.KeccakGkr.Shape) (logSteps step : ℕ) (point : List FE2) (rc : UInt64 → FE2) : FE2 :=
  let segments := eqKernelAFB (point.drop (logSteps - 4))
  sumRangeFE2 sh.segments fun segment =>
    m2B (segments.getD segment 0) (rc (Lvm.keccakRC.getD (sh.depth * (segment + 1) - step - 1) 0))

def fRoundPolyB_adv (count : ℕ) (claim : FE2) : Option FE2 → VF (List FE2)
  | none => VF.bind fReadF fun c0 => VF.bind (fE2Reads (count - 2)) fun tail =>
      VF.pure (c0 :: (claim + sumF tail) :: tail)
  | some r => VF.bind (fE2Reads (count - 1)) fun tail => VF.pure ((claim + m2B r (sumF tail)) :: tail)

def fEndsB_adv (DF : DriverF RStF) (acts : List (Ride.Rider × FE2)) :
    List Ride.Stretch → FE2 → StF RStF → VF (FE2 × StF RStF)
  | [], c, st => VF.pure (c, st)
  | s :: ss, c, st => VF.bind (DF.endP s.r (st.pts s.r) st.d) fun ed =>
      fEndsB_adv DF acts ss (c + m2B (muOfF acts s.r) ed.1) { st with d := ed.2 }

def fBsumB_adv (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (bs : List FE2) : FE2 :=
  (List.zipWith (fun (sx : Ride.Stretch) b => m2B (muOfF acts sx.r) b) (inflightAt P L) bs).sum

private def prodB_adv : List FE2 → FE2
  | [] => 1
  | x :: xs => m2B x (prodB_adv xs)

def heldFacFB_adv (nh : ℕ) (s : Ride.Stretch) (xs : List FE2) : FE2 :=
  prodB_adv ((List.range' (s.h₀ + s.n) (nh - (s.h₀ + s.n))).map fun h => xs.getD h 0)

def fBsumPB_adv (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (nh : ℕ) (xs : List FE2)
    (bs : List FE2) : FE2 :=
  (List.zipWith (fun (sx : Ride.Stretch) b => m2B (m2B (muOfF acts sx.r) (heldFacFB_adv nh sx xs)) b)
    (inflightAt P L) bs).sum

@[inline] def khGB_adv (corr : ℕ → FE2) (ℓ : Array FE2) (l : ℕ) : FE2 :=
  m2B (ℓ.getD (Lvm.keccakPi l) 0) (corr (Lvm.keccakRho.getD l 0))

@[inline] def khHB_adv (corr : ℕ → FE2) (ℓ : Array FE2) (l : ℕ) : FE2 :=
  m2B (ℓ.getD (Lvm.keccakPi l) 0) (corr ((Lvm.keccakRho.getD l 0 + 1) % 64))

def lanesCFB_adv (corr : ℕ → FE2) (ℓ : Array FE2) : Array FE2 :=
  let g := (Array.range 25).map (khGB_adv corr ℓ)
  let h := (Array.range 25).map (khHB_adv corr ℓ)
  let col (a : Array FE2) (c : ℕ) : FE2 :=
    a.getD c 0 + a.getD (c + 5) 0 + a.getD (c + 10) 0 + a.getD (c + 15) 0 + a.getD (c + 20) 0
  (Array.range 25).map fun m => g.getD m 0 + col g ((m % 5 + 1) % 5) + col h ((m % 5 + 4) % 5)

def laneRefFB_adv (eqZ w : Array FE2) (l : ℕ) : FE2 :=
  sumRangeFE2 64 fun z => m2B (eqZ.getD z 0) (w.getD (64 * l + z) 0)

def lanesB_adv : WRep → List FE2 → Array FE2
  | .mat w, q => (Array.range 25).map (laneRefFB_adv (eqKernelAFB q) w)
  | .tro pA _ ℓ _ _, q => lanesCFB_adv (corrAFB (corrTabFB q pA)) ℓ

@[inline] def rowBcB_adv (w e : ℕ → FE2) (x : ℕ) : FE2 :=
  if x = 1 then m2B (e 0) (w 4) + m2B (e 1) (w 0)
  else if x = 3 then m2B (e 1) (w 1) + m2B (e 2) (w 2)
  else if x = 4 then m2B (e 0) (w 3)
  else 0

@[inline] def bCoefB_adv (κ : FE2) (W e : ℕ → FE2) (l : ℕ) : FE2 :=
  rowBcB_adv (fun x => W (x + 5 * (l / 5))) (fun i => e (i + 3 * (l / 5))) (l % 5) +
    m2B (e 15) (m2B κ (W l + W (Lvm6.KH.laneAlong l 3)))

def pivotCoefEB_adv (κ : FE2) (W e0 e1 : ℕ → FE2) (m0 m1 beta : FE2) (l : ℕ) : FE2 :=
  m2B m0 (bCoefB_adv κ W e0 l) + m2B m1 (bCoefB_adv κ W e1 l) +
    m2B beta (Lvm6.KH.aCoef e0 l + m2B beta (Lvm6.KH.aCoef e1 l))

def fPivotNextB_adv (c : LClaim) (s : FE2) (point rz ρ : List FE2) (v m0 m1 beta : FE2) : LClaim :=
  let Wl := lanesB_adv c.W (z6 rz)
  let e0 := eqKernelAFB (ρ ++ [0])
  let e1 := eqKernelAFB (ρ ++ [1])
  let coef := (Array.range 25).map
    (pivotCoefEB_adv (sumF (instWeightsF s)) (fun i => Wl.getD i 0) (fun o => e0.getD o 0) (fun o => e1.getD o 0)
      m0 m1 beta)
  ⟨v + m2B beta (m0 + m2B beta (m1 + e1.getD 15 0)), instWeightsF s, point,
    .tro (z6 rz) (eqKernelAFB (z6 rz)) coef (z6_length _) (eqKernelAFB_eq (z6 rz))⟩

/-- `rcRefF` on an array (only the first 64 weights enter). -/
def rcA (w : Array FE2) (rc : UInt64) : FE2 := Id.run do
  let mut s : FE2 := 0
  for z in [0:64] do
    if (rc >>> z.toUInt64) &&& 1 == 1 then s := s + w.getD z 0
  return s

/-- `WRep.rc` without the array's conversion to a list and zero-GMP `.tro`. -/
def rcL : WRep → UInt64 → FE2
  | .mat w, rc => rcA w rc
  | .tro _ A ℓ _ _, rc => rcOuterFB_adv A ℓ rc

/-- `drvStartF`, lean. -/
def drvStartFL : Ride.Rider → RStF → FE2
  | .wire, d => wBatchFB_adv d.γ d.abc
  | .spL0, d => d.cl.value + KB.iotaGB hS (spStep .spL0) d.cl.point (rcL d.cl.W)
  | .spL1, d => d.cl.value + KB.iotaGB hS (spStep .spL1) d.cl.point (rcL d.cl.W)
  | .spL2, d => d.cl.value + KB.iotaGB hS (spStep .spL2) d.cl.point (rcL d.cl.W)
  | .spL3, d => d.cl.value + KB.iotaGB hS (spStep .spL3) d.cl.point (rcL d.cl.W)
  | .spL4, d => d.cl.value + KB.iotaGB hS (spStep .spL4) d.cl.point (rcL d.cl.W)
  | .spL5, d => d.cl.value + KB.iotaGB hS (spStep .spL5) d.cl.point (rcL d.cl.W)
  | r, d => drvStartF r d

/-- `linkV` with `contShiftHB` + `m2B`. -/
def linkVL (kchal pt vals : List FE2) : FE2 :=
  m2B (contShiftHB SP.contRows6 (kchal.take hS) pt) (vals.getD 0 0) +
    m2B (eqEvalFB_adv (kchal.take hS) pt) (vals.getD 1 0 + vals.getD 2 0 + m2B (selXF 10 pt) (vals.getD 3 0))

/-- `spLayerEndF`, lean: zero-list `.tro` (no `ltA` / `outerUGFB` / `weightedRefFB`). -/
def spLayerEndL (pt : List FE2) (d : RStF) : VF (FE2 × RStF) :=
  VF.bind (fE2Reads 3) fun t => VF.bind lSample fun beta =>
  let n := d.cl.point.length
  let lv := pt.drop n
  let nextW : WRep :=
    if lv.length = 11 then
      .tro (z6 lv) (eqKernelAFB (z6 lv)) (laneWAB (eqKernelAFB (lv.drop 6)) beta) (z6_length _) (eqKernelAFB_eq _)
    else
      .mat (ltA (batchWF lv beta).toArray)
  VF.pure (m2B (eqPreFB_adv d.cl.point (pt.take n))
      (m2B (dotKArr lv d.cl.W) (t.getD 0 0 + m2B (1 + t.getD 1 0) (t.getD 2 0))),
    { d with cl := ⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), [], pt.take n, nextW⟩ })

/-- `drvEndFA`, lean (`m2B` everywhere). -/
def drvEndFL (Ti : Ty.TInst6) (pw : ℕ → FK) (acc : List E2 × E2) :
    Ride.Rider → List FE2 → RStF → VF (FE2 × RStF)
  | .zc, pt, d => VF.bind (fE2Reads 3) fun v => VF.bind lSample fun γ =>
      VF.pure (m2B (eqPreFB_adv d.τ pt) (m2B (v.getD 0 0) (v.getD 1 0) + v.getD 2 0), { d with rx := pt, abc := v, γ := γ })
  | .wire, pt, d => VF.bind (fE2Reads 4) fun vs => VF.bind (fE2Reads 4) fun rv =>
      VF.bind (lSkip (2 * Lvm6.Ty.selBitsE + Lvm6.Ty.phiVarsE + 3)) fun _ =>
      VF.pure (m2B (wGFB_adv d.γ vs) (sumF rv + virtW Ti pw pt), { d with ry := pt, vs := vs, rv := rv })
  | .spL0, pt, d => spLayerEndL pt d
  | .spL1, pt, d => spLayerEndL pt d
  | .spL2, pt, d => spLayerEndL pt d
  | .spL3, pt, d => spLayerEndL pt d
  | .spL4, pt, d => spLayerEndL pt d
  | .spL5, pt, d => spLayerEndL pt d
  | .spEnd, pt, d => VF.bind fReadF fun v =>
      VF.pure (v, { d with en := ⟨pt, d.cl.point.take hS ++ pt, [v]⟩ })
  | .spOut, pt, d => VF.bind fReadF fun cout =>
      VF.pure (m2B (midWtMultiFB (d.sl.take 2) (d.sl.drop 2) pt) cout, { d with ϱm := pt, cout := cout })
  | .link, pt, d => VF.bind (fE2Reads 4) fun vals =>
      let v := linkVL d.kchal pt vals
      VF.pure (v, { d with lpt := pt, lfin := v, vals := vals })

/-- **The advice's lean driver.** -/
def drvFL (Ti : Ty.TInst6) (pw : ℕ → FK) (acc : List E2 × E2) : DriverF RStF :=
  ⟨drvPreF, drvStartFL, drvEndFL Ti pw acc⟩

/-- `fPackRoundsN`, lean. -/
def lPackRounds : List FE2 → FE2 → VF (FE2 × List FE2)
  | [], value => VF.pure (value, [])
  | r :: rs, value => VF.bind (fRoundPolyB_adv 3 value (some r)) fun msg => VF.bind lSample fun c =>
      VF.bind (lPackRounds rs (polyEvalFB msg c)) fun res => VF.pure (res.1, c :: res.2)

/-- The riders, in a fixed order, and each one's index in it. -/
def allR : List Ride.Rider := [.zc, .wire, .spL0, .spL1, .spL2, .spL3, .spL4, .spL5, .spEnd, .spOut, .link]

def rIx : Ride.Rider → Nat
  | .zc => 0 | .wire => 1 | .spL0 => 2 | .spL1 => 3 | .spL2 => 4 | .spL3 => 5 | .spL4 => 6 | .spL5 => 7
  | .spEnd => 8 | .spOut => 9 | .link => 10

/-- A function of the rider from a table (the table is evaluated once, when the function is made). -/
@[noinline] def ofTab {α : Type} (d : α) (a : Array α) : Ride.Rider → α := fun r => a.getD (rIx r) d

/-- One host round's schedule at stage 2: the stretches starting, the stretches ending, the riders on it. -/
structure RndS where
  starts : List Ride.Stretch
  ends : List Ride.Stretch
  riders : List (Ride.Rider × Nat)

/-- The schedule of all `24 × 11` host rounds (a closed term: computed once). -/
def schedTab : Array RndS :=
  ((List.range 24).flatMap fun L => (List.range 11).map fun h =>
    (⟨startsAt Ride.P2 L h, endingAt Ride.P2 L h, Ride.ridersAt Ride.P2 L h⟩ : RndS)).toArray

def schedAt (L h : Nat) : RndS := schedTab.getD (11 * L + h) ⟨[], [], []⟩

/-- The riders in flight at each layer's close (a closed term). -/
def inflTab : Array (List Ride.Stretch) := ((List.range 24).map fun L => inflightAt Ride.P2 L).toArray

def inflAt (L : Nat) : List Ride.Stretch := inflTab.getD L []

/-- `fBindPt` with the points as a table (`fBindPt` chains one closure a round, and an end walks the chain). -/
def lBindPt (rs : List (Ride.Rider × Nat)) (x : FE2) (st : StF RStF) : StF RStF :=
  { st with pts := ofTab [] (allR.map fun r => if rs.any (fun rk => rk.1 == r) then st.pts r ++ [x] else st.pts r).toArray }

/-- `fJoins`, lean. -/
def lJoins (DF : DriverF RStF) (st : StF RStF) :
    List Ride.Stretch → FE2 → List (Ride.Rider × FE2) → VF (FE2 × List (Ride.Rider × FE2))
  | [], c, acts => VF.pure (c, acts)
  | s :: ss, c, acts => VF.bind lSample fun μ =>
      lJoins DF st ss (c + m2B μ (if s.k₀ = 0 then DF.start s.r st.d else st.held s.r)) ((s.r, μ) :: acts)

/-- `fRideRounds`, lean. -/
def lRideRounds (DF : DriverF RStF) (P : List Ride.Stretch) (L : ℕ) :
    List ℕ → FE2 → List (Ride.Rider × FE2) → StF RStF →
      VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF RStF)
  | [], c, acts, st => VF.pure ([], c, acts, st)
  | h :: hs, c, acts, st =>
    let sc := schedAt L h
    VF.bind (lJoins DF st sc.starts c acts) fun ja =>
    VF.bind (fRoundPolyB_adv 4 ja.1 none) fun msg => VF.bind lSample fun x =>
    VF.bind (fEndsB_adv DF ja.2 sc.ends (polyEvalFB msg x) (lBindPt sc.riders x st)) fun ec =>
    VF.bind (lRideRounds DF P L hs ec.1 ja.2 ec.2) fun res => VF.pure (x :: res.1, res.2)

/-- `fRoundsR`, lean (layer 0's three vacuous rounds skipped: 15 entries, points `0`). -/
def lRoundsR (DF : DriverF RStF) (P : List Ride.Stretch) (L : ℕ) (v : FE2) (st : StF RStF) :
    VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF RStF) :=
  if L = 0 then
    VF.bind (lRideRounds DF P L (List.range 8) v [] st) fun rr =>
      VF.bind (lSkip 15) fun _ => VF.pure (rr.1 ++ [0, 0, 0], rr.2.1, rr.2.2.1, rr.2.2.2)
  else lRideRounds DF P L (List.range 11) v [] st

/-- `preCloseF`, lean. -/
def preCloseL (DF : DriverF RStF) (L : ℕ) (c : LClaim) (st : StF RStF) :
    VF (FE2 × List FE2 × (List FE2 × FE2 × List (Ride.Rider × FE2) × StF RStF)) :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.bind lSample fun s =>
  VF.bind (lPackRounds c.point (polyEvalFB product s)) fun vp =>
  VF.bind (lRoundsR DF Ride.P2 L vp.1 st) fun rr =>
  VF.pure (s, vp.2, rr)

/-- `closeF` without the close's check: the next claim and the held claims. -/
def closeL (S : AdvSt) : VF (LClaim × StF RStF) :=
  VF.bind (fE2Reads 3) fun t =>
  VF.bind (fE2Reads (inflAt S.L).length) fun bs =>
  VF.bind lSample fun beta =>
  VF.pure (⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), instWeightsF S.s, S.pt,
    .tro (z6 S.rr.1) (eqKernelAFB (z6 S.rr.1)) (laneWAB (eqKernelAFB (S.rr.1.drop 6)) beta) (z6_length _)
      (eqKernelAFB_eq _)⟩,
    { S.rr.2.2.2 with held := ofTab 0 (allR.map (heldOfF Ride.P2 S.L S.rr.2.2.2.held bs)).toArray })

/-- `projectedF`'s coefficient of each of the 47 product entries. -/
def projCoefs (mu : List FE2) : Array FE2 :=
  (Array.range 47).map fun c =>
    sumF ((List.zip mu LeanVM.Protocol.Verifier.rmfeProject).filterMap fun (m, mask) => if Nat.testBit mask c then some m else none)

/-- `deriveP0`, its constant part once: `(value + P(0 :: rest) + ι) / P([1])` (`P` is linear in the product). -/
def deriveP0L (κ L : ℕ) (c : LClaim) (front : ByteArray) (o : ℕ) : FE2 :=
  let K := projCoefs c.mu
  let g0 := (List.range 46).foldl (fun a i => a + m2B (K.getD (i + 1) 0) (fe2At front (o + 16 * (i + 1)))) 0
  m2B (c.value + g0 + m2B (iotaGB_adv Shape.tape κ L c.point (rcL c.W)) (sumF c.mu)) (K.getD 0 0)⁻¹

/-- `deriveT0` with the close's weight on `m2B`. -/
def deriveT0L (L : ℕ) (c : LClaim) (s : FE2) (rr : List FE2 × FE2 × List (Ride.Rider × FE2) × StF RStF)
    (front : ByteArray) (o : ℕ) : FE2 :=
  let bs := (List.range (inflAt L).length).map fun i => fe2At front (o + 48 + 16 * i)
  t0Of (c.W.dotB (z6 rr.1) (eqKernelAFB (z6 rr.1)) (eqKernelAFB (rr.1.drop 6))) (sumF (instWeightsF s))
    (rr.2.1 + fBsumB_adv Ride.P2 L rr.2.2.1 bs) (fe2At front (o + 16)) (fe2At front (o + 32))

/-- `deriveS0`, its parts once. -/
def deriveS0L (κ : ℕ) (kc : KClaimF) (lv : List FE2 × FE2) (front : ByteArray) (o : ℕ) : FE2 :=
  let tail := (List.range 63).map fun i => fe2At front (o + 16 * (i + 1))
  let M := multilinearEvalF kc.mu (lv.1.take 4)
  let T0 := treeSumFB κ kc lv.1 (0 :: tail)
  let T1 := treeSumFB κ kc lv.1 (1 :: tail)
  m2B (lv.2 + m2B M T0) (m2B M (T1 + T0))⁻¹

/-- `fSumcheck`, lean. -/
def lSumcheck (claim : FE2) (count : ℕ) : List (Option FE2) → VF (List FE2 × FE2)
  | [] => VF.pure ([], claim)
  | mode :: modes => VF.bind (fRoundPolyB_adv count claim mode) fun msg => VF.bind lSample fun c =>
      VF.bind (lSumcheck (polyEvalFB msg c) count modes) fun res => VF.pure (c :: res.1, res.2)

/-- **The lean stage-2 advice** (`advise` with the lean pieces). -/
def adviseL (DF : DriverF RStF) (S : AdvSt) (front : ByteArray) (off : Nat) (acc : List NV) : AdvSt × ByteArray :=
  let κ := P17.logN + 1
  let n := acc.length
  let ev := (acc.take (n - S.pos)).reverse
  let S1 := { S with cut := S.cut + 1 }
  let fail : AdvSt × ByteArray := (S1, ByteArray.empty)
  match callKinds.getD S.cut 9 with
  | 0 =>
    if S.cut = 0 then
      match headF DF κ front ev with
      | some ((c, st), _) => ({ S1 with pos := n, L := 0, c := c, st := st }, GkrAdvice.bytes16 (deriveP0L κ 0 c front off))
      | none => fail
    else
      match closeL S front ev with
      | some ((c, st), _) =>
        ({ S1 with pos := n, L := S.L + 1, c := c, st := st },
          GkrAdvice.bytes16 (deriveP0L κ (S.L + 1) c front off))
      | none => fail
  | 1 =>
    match preCloseL DF S.L S.c S.st front ev with
    | some ((s, pt, rr), _) =>
      ({ S1 with pos := n, s := s, pt := pt, rr := rr }, GkrAdvice.bytes16 (deriveT0L S.L S.c s rr front off))
    | none => fail
  | 2 =>
    match deriveLine front off acc with
    | some b => (S1, b)
    | none => fail
  | 3 =>
    match VF.bind (closeL S) (fun r => VF.bind (lSumcheck (treeV'F κ (toKFB r.1)) 3 (List.replicate 8 none))
        fun lv => VF.pure (r, lv)) front ev with
    | some (((c, st), lv), _) =>
      ({ S1 with pos := n, c := c, st := st }, GkrAdvice.bytes16 (deriveS0L κ (toKFB c) lv front off))
    | none => fail
  | _ => fail

/-! ## M-f1c: the lean replay per layer kind

With two layer kinds (`kd`, `Ride.LKind`), a `K` layer is replayed as above (product, position rounds, close; its
`t₀` is a kind-1 call). An `H` layer (`fLayerRH`) has no derived close: its nine host rounds read `cntR kd P L h`
coefficients each, and its pivot (`fPivotR`) reads `m₀ m₁`, the held claims and `β`, with the running value
`lv.2 + fBsumP P L acts 9 lv.1 bs` (each held claim weighted by `μ` and the challenges of the rounds it was paused
through). Its only advised value is its product's first coefficient (kind 0, `deriveP0L` as before); the next kind-0
call, or the tree end's (kind 3), replays the whole layer (`layerHL`). `Cfg` carries the kinds, the stretches, the
call kinds and the schedule's tables (closed terms of each instance, computed once). `adviseLK DF cfgK` is today's
`adviseL DF` (`adviseLK_kdK`); the `kdH, PH` instance is `cfgH` (side module `Lvm6RideAdv2H`). -/

/-- An instance of the replay: layer kinds, stretches, call kinds, and per `(L, h)` the round's schedule, its
coefficient count, and per layer the stretches in flight at its close or pivot. -/
structure Cfg where
  kd : ℕ → Ride.LKind
  P : List Ride.Stretch
  calls : List Nat
  sched : ℕ → ℕ → RndS
  cnt : ℕ → ℕ → ℕ
  infl : ℕ → List Ride.Stretch

/-- Today's instance. -/
def cfgK : Cfg := ⟨Ride.kdK, Ride.P2, callKinds, schedAt, fun _ _ => 4, inflAt⟩

/-- An instance's tables, `24 × 11` rounds and 24 layers (instances make them closed terms). -/
def schedTabOf (P : List Ride.Stretch) : Array RndS :=
  ((List.range 24).flatMap fun L => (List.range 11).map fun h =>
    (⟨startsAt P L h, endingAt P L h, Ride.ridersAt P L h⟩ : RndS)).toArray

def cntTabOf (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) : Array Nat :=
  ((List.range 24).flatMap fun L => (List.range 11).map fun h => cntR kd P L h).toArray

def inflTabOf (P : List Ride.Stretch) : Array (List Ride.Stretch) :=
  ((List.range 24).map fun L => inflightAt P L).toArray

/-- The call kinds of a stage-2 schedule (`callKinds` is `callsOf Ride.stage2A`). -/
def callsOf (S : List Ride.Ent) : List Nat := (S.filter advised).map kindOf

/-- `lRideRounds` with the instance's schedule and per-round counts. -/
def lRideRoundsK (DF : DriverF RStF) (C : Cfg) (L : ℕ) :
    List ℕ → FE2 → List (Ride.Rider × FE2) → StF RStF →
      VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF RStF)
  | [], c, acts, st => VF.pure ([], c, acts, st)
  | h :: hs, c, acts, st =>
    let sc := C.sched L h
    VF.bind (lJoins DF st sc.starts c acts) fun ja =>
    VF.bind (fRoundPolyB_adv (C.cnt L h) ja.1 none) fun msg => VF.bind lSample fun x =>
    VF.bind (fEndsB_adv DF ja.2 sc.ends (polyEvalFB msg x) (lBindPt sc.riders x st)) fun ec =>
    VF.bind (lRideRoundsK DF C L hs ec.1 ja.2 ec.2) fun res => VF.pure (x :: res.1, res.2)

/-- The position rounds by kind: `K` as `lRoundsR`, `H` nine rounds. -/
def lRoundsRK (DF : DriverF RStF) (C : Cfg) (L : ℕ) (v : FE2) (st : StF RStF) :
    VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF RStF) :=
  match C.kd L with
  | .K =>
    if L = 0 then
      VF.bind (lRideRoundsK DF C L (List.range 8) v [] st) fun rr =>
        VF.bind (lSkip 15) fun _ => VF.pure (rr.1 ++ [0, 0, 0], rr.2.1, rr.2.2.1, rr.2.2.2)
    else lRideRoundsK DF C L (List.range 11) v [] st
  | .H => lRideRoundsK DF C L (List.range 9) v [] st

/-- `preCloseL` by kind. -/
def preCloseLK (DF : DriverF RStF) (C : Cfg) (L : ℕ) (c : LClaim) (st : StF RStF) :
    VF (FE2 × List FE2 × (List FE2 × FE2 × List (Ride.Rider × FE2) × StF RStF)) :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.bind lSample fun s =>
  VF.bind (lPackRounds c.point (polyEvalFB product s)) fun vp =>
  VF.bind (lRoundsRK DF C L vp.1 st) fun rr =>
  VF.pure (s, vp.2, rr)

/-- `closeL` of the instance (a `K` layer's close). -/
def closeLC (C : Cfg) (S : AdvSt) : VF (LClaim × StF RStF) :=
  VF.bind (fE2Reads 3) fun t =>
  VF.bind (fE2Reads (C.infl S.L).length) fun bs =>
  VF.bind lSample fun beta =>
  VF.pure (⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), instWeightsF S.s, S.pt,
    .tro (z6 S.rr.1) (eqKernelAFB (z6 S.rr.1)) (laneWAB (eqKernelAFB (S.rr.1.drop 6)) beta) (z6_length _)
      (eqKernelAFB_eq _)⟩,
    { S.rr.2.2.2 with held := ofTab 0 (allR.map (heldOfF C.P S.L S.rr.2.2.2.held bs)).toArray })

/-- `fPivotR` without the proof-of-work test (an `H` layer's pivot): `m₀ m₁`, the held claims, `β`; the running
value with the paused riders' weighted shares; the held claims as a table. -/
def pivotL (C : Cfg) (L : ℕ) (acts : List (Ride.Rider × FE2)) (st : StF RStF) (c : LClaim) (s : FE2)
    (pt : List FE2) (lv : List FE2 × FE2) : VF (LClaim × StF RStF) :=
  VF.bind (fE2Reads 2) fun m =>
  VF.bind (fE2Reads (C.infl L).length) fun bs =>
  VF.bind lSample fun beta =>
  VF.pure (fPivotNextB_adv c s pt (lv.1.take 6) (lv.1.drop 6) (lv.2 + fBsumPB_adv C.P L acts 9 lv.1 bs) (m.getD 0 0)
      (m.getD 1 0) beta,
    { st with held := ofTab 0 (allR.map (heldOfF C.P L st.held bs)).toArray })

/-- An `H` layer from its product to its pivot (`fLayerRH` without the projection check). -/
def layerHL (DF : DriverF RStF) (C : Cfg) (L : ℕ) (c : LClaim) (st : StF RStF) : VF (LClaim × StF RStF) :=
  VF.bind (preCloseLK DF C L c st) fun r =>
    pivotL C L r.2.2.2.2.1 r.2.2.2.2.2 c r.1 r.2.1 (r.2.2.1, r.2.2.2.1)

/-- The end of the current layer by its kind: a `K` layer's close (after its kind-1 call), or the whole `H` layer. -/
def closeLK (DF : DriverF RStF) (C : Cfg) (S : AdvSt) : VF (LClaim × StF RStF) :=
  match C.kd S.L with
  | .K => closeLC C S
  | .H => layerHL DF C S.L S.c S.st

/-- `deriveT0L` of the instance. -/
def deriveT0LK (C : Cfg) (L : ℕ) (c : LClaim) (s : FE2)
    (rr : List FE2 × FE2 × List (Ride.Rider × FE2) × StF RStF) (front : ByteArray) (o : ℕ) : FE2 :=
  let bs := (List.range (C.infl L).length).map fun i => fe2At front (o + 48 + 16 * i)
  t0Of (c.W.dotB (z6 rr.1) (eqKernelAFB (z6 rr.1)) (eqKernelAFB (rr.1.drop 6))) (sumF (instWeightsF s))
    (rr.2.1 + fBsumB_adv C.P L rr.2.2.1 bs) (fe2At front (o + 16)) (fe2At front (o + 32))

/-- **The lean stage-2 advice of an instance** (`adviseL` with the replay by layer kind). -/
def adviseLK (DF : DriverF RStF) (C : Cfg) (S : AdvSt) (front : ByteArray) (off : Nat) (acc : List NV) :
    AdvSt × ByteArray :=
  let κ := P17.logN + 1
  let n := acc.length
  let ev := (acc.take (n - S.pos)).reverse
  let S1 := { S with cut := S.cut + 1 }
  let fail : AdvSt × ByteArray := (S1, ByteArray.empty)
  match C.calls.getD S.cut 9 with
  | 0 =>
    if S.cut = 0 then
      match headF DF κ front ev with
      | some ((c, st), _) => ({ S1 with pos := n, L := 0, c := c, st := st }, GkrAdvice.bytes16 (deriveP0L κ 0 c front off))
      | none => fail
    else
      match closeLK DF C S front ev with
      | some ((c, st), _) =>
        ({ S1 with pos := n, L := S.L + 1, c := c, st := st },
          GkrAdvice.bytes16 (deriveP0L κ (S.L + 1) c front off))
      | none => fail
  | 1 =>
    match preCloseLK DF C S.L S.c S.st front ev with
    | some ((s, pt, rr), _) =>
      ({ S1 with pos := n, s := s, pt := pt, rr := rr }, GkrAdvice.bytes16 (deriveT0LK C S.L S.c s rr front off))
    | none => fail
  | 2 =>
    match deriveLine front off acc with
    | some b => (S1, b)
    | none => fail
  | 3 =>
    match VF.bind (closeLK DF C S) (fun r => VF.bind (lSumcheck (treeV'F κ (toKFB r.1)) 3 (List.replicate 8 none))
        fun lv => VF.pure (r, lv)) front ev with
    | some (((c, st), lv), _) =>
      ({ S1 with pos := n, c := c, st := st }, GkrAdvice.bytes16 (deriveS0L κ (toKFB c) lv front off))
    | none => fail
  | _ => fail

/-- **Today's instance is today's advice.** -/
theorem adviseLK_kdK (DF : DriverF RStF) : adviseLK DF cfgK = adviseL DF := rfl

/-- The deployed verifier's advice at an instance (`adviseOf` is `adviseOfK cfgK`). -/
def adviseOfK (C : Cfg) (Ti : Ty.TInst6) (pw : ℕ → FK) (_ev : List FE2 → FE2) (acc : List E2 × E2) :
    AdvSt → ByteArray → Nat → List NV → AdvSt × ByteArray :=
  adviseLK (drvFL Ti pw acc) C

def schedTabH : Array RndS := schedTabOf Ride.PH

def cntTabH : Array Nat := cntTabOf Ride.kdH Ride.PH

def inflTabH : Array (List Ride.Stretch) := inflTabOf Ride.PH

/-- **The replay's instance at the tree's schedule** (`kdH`, `PH`; call kinds `[0, 1]`, 23 × `[0]`, `[2, 3]`). -/
def cfgH : Cfg :=
  ⟨Ride.kdH, Ride.PH, callKinds, fun L h => schedTabH.getD (11 * L + h) ⟨[], [], []⟩,
    fun L h => cntTabH.getD (11 * L + h) 0, fun L => inflTabH.getD L []⟩

/-- **The advice of the deployed verifier** (the H(0) switch: `adviseLK` at `cfgH`; S4's was `adviseL` with the lean
driver, `adviseOfK cfgK`). `ev` is unused (the accumulator check is the decision's). -/
def adviseOf (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) :
    AdvSt → ByteArray → Nat → List NV → AdvSt × ByteArray :=
  adviseOfK cfgH Ti pw ev acc

end Lvm6.K.RideP.Adv2
