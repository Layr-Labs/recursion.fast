import Lvm6VM2K
import Lvm6VTwTTy

/-!
# Advice for the derived words

The compact proof omits 49 scalars of the tree phase that the verifier's own checks determine:
the constant coefficient of every layer's product polynomial (the projection check is linear in
it), the first of the three values that close every layer (the layer's final check is linear in
it), and the first slice value of the tree's input end (its check is linear in it). `adviseSponge`
does the same for six scalars of the sponge phase (a closing value per layer, the middle value,
a slice value, a link value) and three of the typed phase (a zerocheck value; the accumulator
line's first two coefficients, from its values at 0, the header's, and at 1). The last call
returns both coefficients, 32 bytes.

`advise` computes them, one per call, from the front as filled so far and the driver's transcript.
It is untrusted: `SmallCapsDerive.verifyFill_sound` holds for every advice function. What that
theorem gives is that every acceptance is an acceptance of the unchanged verifier on some front
that differs from the expanded one only inside `[fillLo, fillHi)`; the unchanged decision checks
every equation on that front. An advice that fails (a transcript of another shape, a zero
divisor: `0⁻¹ = 0` here) returns no bytes or other bytes, and the decision then judges the front
as it stands.
-/

set_option autoImplicit false

namespace GkrAdvice

open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V

/-- The lengths of the schedule segments that end in front of a derived scalar of the tree phase:
its head, then per layer the rounds and the layer's close, then the input end's rounds. -/
def lensTree : List Nat := 13 :: ((List.replicate 23 [52, 2]).flatten ++ [52, 18])

/-- The same for the sponge phase: up to the first layer's close, the other two layers, the
middle rounds, the input end's rounds, the link's rounds. -/
def lensSponge : List Nat := [69, 54, 54, 18, 17, 42]

/-- The typed phase: up to the zerocheck's three values, then up to the accumulator's line. -/
def lensTyped : List Nat := [61, 48]

def lens : List Nat := lensTree ++ lensSponge ++ lensTyped

/-- The weights of the advice's running claim: the first claim's outer product
`E[j / 64]·x^(j mod 64)` (`firstWArrB`, kept as `E`), or `T(A ⊗ ℓ)` after a layer (`WRep.tro`). -/
inductive AW where
  | first (E : Array FE2)
  | tro (pA : List FE2) (A ℓ : Array FE2)

/-- The advice's running claim (`LClaim` with `AW` weights). -/
structure AC where
  value : FE2
  mu : List FE2
  point : List FE2
  W : AW

/-- The state carried between calls. -/
structure St where
  /-- Calls served. -/
  cut : Nat
  /-- The claim entering the current layer. -/
  c : AC
  /-- The current layer's instance weights at its `s`. -/
  iw : List FE2
  /-- The current layer's point after the pack rounds. -/
  pt : List FE2
  /-- The first six local challenges of the current layer, and the kernels of them and of the rest. -/
  q : List FE2
  eqZ : Array FE2
  eqL : Array FE2
  /-- The sponge head's segment and lane point. -/
  sl : List FE2
  /-- The sponge head's committed value. -/
  cst : FE2

def init : St := ⟨0, ⟨0, [], [], .first #[]⟩, [], [], [], #[], #[], [], 0⟩

/-- The sixteen bytes of a scalar. -/
def bytes16 (a : FE2) : ByteArray := ⟨(FE2.toBytes a).toArray⟩

/-- `WRep.rc` of the weights. -/
def rcOf (W : AW) (rc : UInt64) : FE2 :=
  match W with
  | .first E => m2B (E.getD 0 0)
      (sumF ((List.range 64).filterMap fun z => if rc.toNat.testBit z then some (xsTab.getD z 0) else none))
  | .tro _ A ℓ => rcOuterF A ℓ rc

/-- All 64 values of `corrAFB t`, low bits first: the two states of every prefix, 378 products. -/
def corrAll (t : Array (FE2 × FE2 × FE2)) : Array FE2 :=
  let st := (List.range 6).foldl (fun (st : Array (FE2 × FE2)) k =>
    match t.getD k (0, 0, 0) with
    | (m01, m10, d) =>
      st.map (fun v => (m2B v.1 d + m2B v.2 m01, m2B v.2 m10)) ++
        st.map (fun v => (m2B v.1 m01, m2B v.1 m10 + m2B v.2 d))) #[(1, 0)]
  st.map fun v => v.1 + v.2

/-- `WRep.dotB` of the weights at `q` with the kernels `eqZ = eq(q)` and `eqL`. -/
def dotOf (W : AW) (q : List FE2) (eqZ eqL : Array FE2) : FE2 :=
  match W with
  | .first E => m2B (sumF ((List.range 25).map fun l => m2B (eqL.getD l 0) (E.getD l 0)))
      (sumF ((List.range 64).map fun z => m2B (eqZ.getD z 0) (xsTab.getD z 0)))
  | .tro pA _ ℓ =>
    let tab := corrAll (corrTabF q pA)
    weightedCFB (fun r => tab.getD r 0) eqL ℓ

/-- `toKFB` of the claim. -/
def toK (c : AC) : KClaimF :=
  ⟨c.value, c.mu, c.point,
    match c.W with
    | .first E => ((List.range keccakBits).map fun j => m2B (E.getD (j / 64) 0) (xsTab.getD (j % 64) 0)).toArray
    | .tro _ A ℓ => (linearTransposeF (outerUGFB A ℓ)).toArray⟩

/-- The constant product coefficient from the projection check, the other 46 read at `o + 16 …`:
`Σ_c w_c·p_c` with `w_c = Σ {m | mask ∋ c}` is `Σ_m m·Σ {p_c | c ∈ mask}`. -/
def deriveP0 (κ step : Nat) (c : AC) (front : ByteArray) (o : Nat) : FE2 :=
  let rhs := c.value + m2B (iotaG LeanVM.Protocol.KeccakGkr.Shape.tape κ step c.point (rcOf c.W)) (sumF c.mu)
  let ps : Array FE2 := (Array.range 47).map fun i => if i = 0 then 0 else fe2At front (o + 16 * i)
  let idx := List.range 47
  let zs := List.zip c.mu rmfeProject
  let rest := sumF (zs.map fun mm =>
    m2B mm.1 (idx.foldl (fun a i => if mm.2.testBit i then a + ps.getD i 0 else a) 0))
  let w0 := sumF (zs.filterMap fun mm => if mm.2.testBit 0 then some mm.1 else none)
  m2B (rhs + rest) w0⁻¹

/-- The layer up to its close, at the claim's point. In the tree's first layer (`first`) the last
three of the eleven local rounds are vacuous, as in `fLayerKB`: their messages and challenges are
read and ignored, the claim is kept and the three coordinates are zero. -/
def layerPre (first : Bool) (pt : List FE2) : VF (FE2 × (FE2 × List FE2) × (List FE2 × FE2)) :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 pt (polyEvalFB product s)) fun vp =>
  VF.bind (if first then fSumcheckVacB gC3 vp.1 4 8 3
    else fSumcheckB gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  VF.pure (s, vp, lv)

/-- The first closing value from the layer's final check `d·(k·t₀ + (k + t₁)·t₂) = v`, the other
two read at `o + 16`, `o + 32`. -/
def deriveT0 (k d v : FE2) (front : ByteArray) (o : Nat) : FE2 :=
  m2B (m2B v d⁻¹ + m2B (k + fe2At front (o + 16)) (fe2At front (o + 32))) k⁻¹

/-- The next layer's claim from the closing values at `o` and the challenge `β`. -/
def nextClaim (st : St) (mu : List FE2) (front : ByteArray) (o : Nat) (beta : FE2) : AC :=
  ⟨fe2At front o + m2B beta (fe2At front (o + 16) + m2B beta (fe2At front (o + 32))),
    mu, st.pt, .tro st.q st.eqZ (laneWAB st.eqL beta)⟩

/-- The head of the tree phase, up to the first layer's claim (`fFirstB` at the lane point
`(r₀, r₁, 0, 0, 0)`, as in `fKHead6B`). -/
def treeHead (κ : Nat) : VF AC :=
  VF.bind (fKReads 4) fun _ =>
  VF.bind (fGPoint Lvm6.K.gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample Lvm6.K.gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPoint Lvm6.K.gSeg 4) fun lanes =>
  let lp : List FE2 := lanes.take 2 ++ [0, 0, 0]
  VF.pure ⟨dotF ((eqKernelF lp).take 25) (oLowF u dd ++ o'), eqKernelF ((u :: ρ).take 4), (u :: ρ).drop 4,
    .first (eqKernelAFB lp)⟩

/-- The first slice value from the input end's check, the other 63 read at `o + 16 …`. -/
def deriveS0 (κ : Nat) (c : KClaimF) (lv : List FE2 × FE2) (front : ByteArray) (o : Nat) : FE2 :=
  let m := multilinearEvalF c.mu (lv.1.take 4)
  let tail := (List.range 63).map fun i => fe2At front (o + 16 * (i + 1))
  let coef := treeSumFB κ c lv.1 (1 :: List.replicate 63 0)
  let rest := treeSumFB κ c lv.1 (0 :: tail)
  m2B (m2B lv.2 m⁻¹ + rest) coef⁻¹

/-- The close of a layer in the transcript: three reads, the nonce and the draw of `β`. -/
def closeOf : List NV → Option (Nat × FE2 × List NV)
  | .rd o _ :: _ :: _ :: _ :: .draw a :: rest => some (o, fe2OfAns a, rest)
  | _ => none

/-- The transcript entries added by the segment in front of call `cut`: the head of the tree phase
(85), a layer's rounds (160), a layer's close (5), the last close with the input end's rounds (37);
then the sponge phase's six segments and the typed phase's two. -/
def newEvents (cut : Nat) : Nat :=
  if cut = 0 then 85
  else if cut < 48 then (if cut % 2 = 1 then 160 else 5)
  else if cut = 48 then 37
  else if cut = 49 then 238
  else if cut = 50 then 120
  else if cut = 51 then 120
  else if cut = 52 then 37
  else if cut = 53 then 33
  else if cut = 54 then 146
  else if cut = 55 then 124
  else 101

/-- A sponge layer up to its close. -/
def spLayerPre (h step : Nat) (c : AC) : VF ((FE2 × List FE2) × (List FE2 × FE2)) :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + Lvm6.KB.iotaGB h step c.point (rcOf c.W))) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  VF.pure (vp, lv)

/-- The first closing value of a sponge layer from `d·(t₀ + (1 + t₁)·t₂) = v`, the other two read
at `o + 16`, `o + 32`. -/
def deriveT0Sp (d v : FE2) (front : ByteArray) (o : Nat) : FE2 :=
  m2B v d⁻¹ + m2B (1 + fe2At front (o + 16)) (fe2At front (o + 32))

/-- `contShiftHB rows ρ ρ'` for two 12-coordinate points, by blocks of 64 rows: inside a block the
row `i` and its predecessor share the high six bits, so the block's sum is
`hi[b]·hi'[b]·Σ lo[j]·lo'[j − 1]`; a row at a block's start is taken as it stands. -/
def contShiftFast (rows : List ℕ) (ρ ρ' : List FE2) : FE2 :=
  if ρ.length = 12 ∧ ρ'.length = 12 then
    let lo := eqKernelAFB (ρ.take 6)
    let hi := eqKernelAFB (ρ.drop 6)
    let lo' := eqKernelAFB (ρ'.take 6)
    let hi' := eqKernelAFB (ρ'.drop 6)
    let P : Array FE2 := (Array.range 64).map fun j => m2B (lo.getD j 0) (lo'.getD (j - 1) 0)
    let r := rows.foldl (fun (r : Array FE2 × FE2) i =>
      match r with
      | (S, z) =>
        if i % 64 = 0 ∨ 4096 ≤ i then
          (S, z + m2B (eqSpHB ρ true 4096 lo hi i) (eqSpHB ρ' true 4096 lo' hi' (i - 1)))
        else (S.modify (i / 64) (· + P.getD (i % 64) 0), z)) (Array.replicate 64 0, 0)
    r.2 + sumF ((List.range 64).map fun b => m2B (r.1.getD b 0) (m2B (hi.getD b 0) (hi'.getD b 0)))
  else contShiftHB rows ρ ρ'

/-- The sponge head: skip the tree's 64 slice values, then the caller's challenges and values, the
segment point and the committed value. -/
def spongeHead (h : Nat) : VF (List FE2 × List FE2 × List FE2 × FE2) :=
  VF.bind (fE2Reads 64) fun _ =>
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fE2Reads 25) fun v =>
  VF.bind (fGPoint Lvm6.KB.gSegB 7) fun sl =>
  VF.bind fReadF fun cst => VF.pure (r, v, sl, cst)

/-- The last two draws of a chronological transcript slice that ends `… nonce, draw, nonce, draw`. -/
def lastTwoDraws (ev : List NV) : Option (FE2 × FE2) :=
  match ev.reverse with
  | .draw b :: _ :: .draw a :: _ => some (fe2OfAns a, fe2OfAns b)
  | _ => none

/-- The state after a layer's rounds: its kernels, kept for the close and the next claim. -/
def withLayer (st : St) (iw pt lv : List FE2) : St :=
  { st with
    cut := st.cut + 1
    iw := iw
    pt := pt
    q := z6 lv
    eqZ := eqKernelAFB (z6 lv)
    eqL := eqKernelAFB (lv.drop 6) }

/-- One call of the sponge or typed phase, `cut ≥ 49`. -/
def adviseSponge (st : St) (front : ByteArray) (off : Nat) (ev : List NV) : St × ByteArray :=
  let h := 12
  let fail : St × ByteArray := ({ st with cut := st.cut + 1 }, ByteArray.empty)
  if st.cut = 49 then
    match spongeHead h front ev with
    | some ((r, v, sl, cst), rest) =>
      -- `fFirstMultiB r (sl.take 3) (sl.drop 3) v cst`
      let c : AC := ⟨cst + (eqKernelF (sl.take 3)).getD 7 0 * dotF ((eqKernelF (sl.drop 3)).take 25) v, [],
        r ++ sl.take 3, .first (eqKernelAFB (sl.drop 3))⟩
      match spLayerPre h 0 c front rest with
      | some ((vp, lv), _) =>
        let st' := withLayer { st with c := c, sl := sl, cst := cst } [] vp.2 lv.1
        (st', bytes16 (deriveT0Sp (dotOf c.W st'.q st'.eqZ st'.eqL) lv.2 front off))
      | none => fail
    | none => fail
  else if st.cut = 50 ∨ st.cut = 51 then
    match closeOf ev with
    | some (o, beta, rest) =>
      let c := nextClaim st [] front o beta
      match spLayerPre h (st.cut - 49) c front rest with
      | some ((vp, lv), _) =>
        let st' := withLayer { st with c := c } [] vp.2 lv.1
        (st', bytes16 (deriveT0Sp (dotOf c.W st'.q st'.eqZ st'.eqL) lv.2 front off))
      | none => fail
    | none => fail
  else if st.cut = 52 then
    match closeOf ev with
    | some (o, beta, rest) =>
      let c := nextClaim st [] front o beta
      match fSumcheckB gC2 st.cst 3 (List.replicate 8 none) front rest with
      | some (om, _) =>
        ({ st with cut := 53, c := c },
          bytes16 (m2B om.2 (midWtMultiFB (st.sl.take 3) (st.sl.drop 3) om.1)⁻¹))
      | none => fail
    | none => fail
  else if st.cut = 53 then
    let kc := toK st.c
    match VF.bind fReadF (fun _ => fSumcheckB gC2 kc.value 3 (List.replicate 8 none)) front ev with
    | some (lv, _) =>
      let tail := (List.range 63).map fun i => fe2At front (off + 16 * (i + 1))
      ({ st with cut := 54 },
        bytes16 (m2B (lv.2 + spSumMultiFB h kc lv.1 (0 :: tail))
          (spSumMultiFB h kc lv.1 (1 :: List.replicate 63 0))⁻¹))
    | none => fail
  else if st.cut = 54 then
    match VF.bind (fE2Reads 64) (fun _ => VF.bind (fE2Samples gC1 17) fun kchal =>
        VF.bind (fSumcheckB gC2 0 3 (List.replicate 12 none)) fun kshift => VF.pure (kchal, kshift))
        front ev with
    | some ((kchal, kshift), _) =>
      let v1 := fe2At front (off + 16)
      let v2 := fe2At front (off + 32)
      let v3 := fe2At front (off + 48)
      ({ st with cut := 55 },
        bytes16 (m2B (kshift.2 + m2B (eqEvalF (kchal.take 12) kshift.1) (v1 + v2 + m2B (selXF 10 kshift.1) v3))
          (contShiftFast SP.contRows6 (kchal.take 12) kshift.1)⁻¹))
    | none => fail
  else if st.cut = 55 then
    -- the typed zerocheck closes with `claim = v₀·v₁ + v₂`
    match VF.bind (fE2Reads 4) (fun _ => VF.bind (fE2Samples Lvm6.Ty.gTau Lvm.Typed.xVars) fun τ =>
        fSumcheckB Lvm6.Ty.gZero 0 3 (τ.map some)) front ev with
    | some (rf, _) =>
      ({ st with cut := 56 },
        bytes16 (m2B (rf.2 + fe2At front (off + 32)) (fe2At front (off + 16))⁻¹))
    | none => fail
  else
    -- the accumulator's line `h`: `h(0)` is the header's accumulator value and `h(1)` is the
    -- selector-weighted sum of the four wire values (read 144 bytes before the line)
    match lastTwoDraws ev with
    | some (k0, k1) =>
      let h0 := fe2At front (hdrLen P17 - 16)
      let vs := (List.range 4).map fun i => fe2At front (off - 144 + 16 * i)
      let rest := sumF ((List.range 42).map fun i => fe2At front (off + 16 * (i + 2)))
      ({ st with cut := st.cut + 1 }, bytes16 h0 ++ bytes16 (yOwnF vs [k0, k1] + h0 + rest))
    | none => fail

/-- **The advice**: the next derived scalar's 16 bytes at offset `off`, from the front as filled
so far and the transcript (newest first). An empty answer makes the caller write nothing. -/
def advise (st : St) (front : ByteArray) (off : Nat) (acc : List NV) : St × ByteArray :=
  let κ := P17.logN + 1
  let ev := (acc.take (newEvents st.cut)).reverse
  let fail : St × ByteArray := ({ st with cut := st.cut + 1 }, ByteArray.empty)
  if 49 ≤ st.cut then adviseSponge st front off ev
  else if st.cut = 0 then
    match VF.bind (fCommit6B P17) (fun _ => treeHead κ) front ev with
    | some (c, _) =>
      ({ st with cut := 1, c := c }, bytes16 (deriveP0 κ 0 c front off))
    | none => fail
  else if st.cut % 2 = 1 then
    match layerPre (st.cut == 1) st.c.point front ev with
    | some ((s, vp, lv), _) =>
      let st' := withLayer st (instWeightsF s) vp.2 lv.1
      (st', bytes16 (deriveT0 (sumF st'.iw) (dotOf st.c.W st'.q st'.eqZ st'.eqL) lv.2 front off))
    | none => fail
  else
    match closeOf ev with
    | some (o, beta, rest) =>
      let c := nextClaim st st.iw front o beta
      if st.cut = 48 then
        let kc := toK c
        match fSumcheckB gC2 (treeV'F κ kc) 3 (List.replicate 8 none) front rest with
        | some (lv, _) =>
          ({ st with cut := 49, c := c }, bytes16 (deriveS0 κ kc lv front off))
        | none => fail
      else
        ({ st with cut := st.cut + 1, c := c },
          bytes16 (deriveP0 κ (st.cut / 2) c front off))
    | none => fail

end GkrAdvice
