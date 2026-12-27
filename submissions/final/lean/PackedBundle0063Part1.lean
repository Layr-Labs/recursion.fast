import LvmDecideBase

section ScopeLvmDecideSumcheck


/-!
# The decision `F`: sumcheck rounds, the grand-product GKR, the table sumcheck

Ported from leanVM `formal/Statement/LeanVmVerifier.lean` on the reader `DM` (`LvmDecideBase`):

* `sumcheckRoundPoly`, `sumcheck` (`:1143-1164`; `transcript.rs:188-233`): a round polynomial
  of `count` coefficients is sent with one left out, which the running claim fixes (plain mode:
  `q(0) + q(1) = claim` fixes `c₁`; equality mode with `eq_factor = r`:
  `(1 + r) q(0) + r q(1) = claim` fixes `c₀`);
* `gkrStep`, `gkrLayers`, `verifyGkrGrandProducts` (`:1176-1218`; `bus.rs:14-51`): the push,
  pull and count trees batched, two levels a step, one when the remaining depth is odd;
* `tableWeights`, `tableTerms`, `tableSumcheck` (`:1315-1352`; `bus.rs:215-259`), generic over
  the tables (`TableSpec`): leanVM's six instruction tables are replaced by the M3 instance's
  tables (LoopIR blocks and `BITS`, WP-9/WP-10), whose constraints also read the table's point
  (the fixed columns' values there, the self-evaluation of BLUEPRINT §4.5).

Deviation: `require` records a failed check and goes on (LvmDecideBase), where leanVM fails.
-/

set_option autoImplicit false

namespace Lvm

open DM

/-- `Transcript::sumcheck_round_poly(count, claim, eq_factor)`: the round polynomial's
coefficients, constant first (`LeanVmVerifier.lean:1146-1153`). -/
def sumcheckRoundPoly (count : Nat) (claim : FE) : Option FE → DM (List FE)
  | none => do
    let constant ← readE
    let tail ← readEs (count - 2)
    pure (constant :: (claim + sumE tail) :: tail)
  | some eqFactor => do
    let tail ← readEs (count - 1)
    pure ((claim + eqFactor * sumE tail) :: tail)

/-- `sumcheck(transcript, claim, count, equalities)`: one round per entry; the challenges and the
final claim (`LeanVmVerifier.lean:1158-1164`). -/
def sumcheck (claim : FE) (count : Nat) : List (Option FE) → DM (List FE × FE)
  | [] => pure ([], claim)
  | equality :: equalities => do
    let message ← sumcheckRoundPoly count claim equality
    let challenge ← sampleE
    let (point, final) ← sumcheck (polyEval message challenge) count equalities
    pure (challenge :: point, final)

/-! ## The grand-product GKR (`LeanVmVerifier.lean:1176-1218`) -/

/-- The push, pull and count trees' values at `point`. -/
structure GkrState where
  /-- The three trees' values. -/
  values : List FE
  /-- Their point. -/
  point : List FE

/-- One step of `step` levels (`bus.rs:21-47`). -/
def gkrStep (step : Nat) (state : GkrState) : DM GkrState := do
  let combiner ← sampleE
  let claim := polyEval state.values combiner
  let (x, claim) ← sumcheck claim (2 ^ step + 1) (state.point.map some)
  let child0 ← readEs (2 ^ step)
  let child1 ← readEs (2 ^ step)
  let child2 ← readEs (2 ^ step)
  let children := [child0, child1, child2]
  let products := children.map prodE
  require (claim == polyEval products combiner)
  let y ← samples step
  let values := children.map (multilinearEval · y)
  pure ⟨values, y ++ x⟩

/-- The `while layer > 0` loop (`bus.rs`; `LeanVmVerifier.lean:1199-1210`). -/
def gkrLayers : Nat → GkrState → DM GkrState
  | 0, s => pure s
  | 1, s => gkrStep 1 s
  | n + 2, s =>
    if n % 2 = 1 then do
      let s ← gkrStep 1 s
      gkrLayers (n + 1) s
    else do
      let s ← gkrStep 2 s
      gkrLayers n s

/-- `verify_gkr_grand_products(depth)`: the count root, the point, the three trees' values
(`bus.rs:14-51`). -/
def verifyGkrGrandProducts (depth : Nat) : DM (FE × List FE × List FE) := do
  let shared ← readE
  let count ← readE
  let s ← gkrLayers depth ⟨[shared, shared, count], []⟩
  pure (count, s.point, s.values)

/-! ## The table sumcheck (`LeanVmVerifier.lean:1315-1352`) -/

/-- A table of the M3 instance, as the table sumcheck sees it. -/
structure TableSpec where
  /-- Its log-height. -/
  logHeight : Nat
  /-- Its columns (the evaluations the prover sends). -/
  width : Nat
  /-- Its constraint count. -/
  nConstraints : Nat
  /-- Its constraints at the table's point, from the columns' values there (the fixed columns'
  values at the point are the table's own business: LoopIR self-evaluation). -/
  constraints : List FE → List FE → List FE

/-- The tables' weights at the point (`bus.rs:231-237`). -/
def tableWeights (heights : List Nat) (equalityPoint point : List FE) : List FE :=
  point.zipIdx.foldl (fun weights (challenge, coord) =>
    let equality := 1 + equalityPoint.getD coord 0 + challenge
    List.zipWith (fun weight height => weight * if coord < height then equality else challenge)
      weights heights) (heights.map fun _ => 1)

/-- The per-table loops of `table_sumcheck` (`bus.rs:239-257`). -/
def tableTerms (constraintPowers formPowers point : List FE) :
    List (TableSpec × List Form × FE) → Nat → FE → DM (FE × List (List FE × List FE))
  | [], _, final => pure (final, [])
  | (table, forms, weight) :: rest, cursor, final => do
    let evaluations ← readEs table.width
    let tpoint := point.take table.logHeight
    let summand := dot ((constraintPowers.drop cursor).take table.nConstraints)
      (table.constraints tpoint evaluations)
    let final := final +
      weight * (summand + dot formPowers (forms.map (·.value (evaluations.getD · 0))))
    let (final, rows) ← tableTerms constraintPowers formPowers point rest
      (cursor + table.nConstraints) final
    pure (final, (tpoint, evaluations) :: rows)

/-- `table_sumcheck(…)` (`bus.rs:218-259`): each table's point and its columns' values there.
`rounds` is the schedule's (`Params.tableRounds`); leanVM takes the tallest table's height. -/
def tableSumcheck (rounds : Nat) (tables : List TableSpec) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List FE) (target : FE) :
    DM (List (List FE × List FE)) := do
  let (challenges, claim) ← sumcheck target 4 (List.replicate rounds none)
  let point := challenges.reverse
  let weights := tableWeights (tables.map (·.logHeight)) equalityPoint point
  let rows := List.zip tables (List.zip busForms weights)
  let (final, evaluations) ← tableTerms constraintPowers formPowers point rows 0 0
  require (final == claim)
  pure evaluations

end Lvm

end ScopeLvmDecideSumcheck

section ScopeLvmDecideKeccak


/-!
# The decision `F`: Keccak by GKR over its rounds, and ring switching

Ported from leanVM `formal/Statement/LeanVmVerifier.lean` (`:1596-1899`; `crates/verifier/src/
keccak.rs`, `ring_switch.rs`, protocol `doc/leanvm/body/c-keccak-gkr.tex`) on the reader `DM`:
the RMFE embedding (`carryless`, `carrylessDivmod`, `rmfeFactor`, `rmfe`), the claims and the
round's linear map (`keccakAlong`, `keccakLinearTranspose`, `keccakInstanceWeights`), a layer
(`keccakPackRounds`, `verifyKeccakLayer`), the openings (`keccakSlotWeights`, `keccakOpen`),
`keccakFirstClaim`, `verifyKeccak`, and ring switching (`phiMap`, `ringWeight`,
`ringCoefficients`, `ringSwitch`). `KECCAK_RC`, `KECCAK_RHO`, `KECCAK_PI` are leanVM
`Statement/Keccak.lean:27-41`.

Adaptations (BLUEPRINT §4.1–4.2, §11 A6). A layer's bit-position kernel is split as the Rust
splits it, `eq(local, j) = eq_z[z] · eq_lane[lane]` (`keccak.rs:166-189`; leanVM's Lean uses the
one kernel `eqKernel localPoint`, the same values), and the weight of `j` after `β` is `eq_z[z]`
times a factor of the lane (`along` keeps `z`): about 2,000 fewer `E` products per layer.
Powers `a^(2^k)` are `FE.frob k a` (`k` squarings). the GKR runs on a table of `2^logSteps` instances, a
parameter (`CH`: `logN`, `KS`: `ksLog`); the caller's instance point and its 25 output lanes are
read before it (prover-sent scalars, bound before any lane challenge). `verifyKeccak` returns the
committed-output word claim, the slice point and the 64 slices; the caller turns them into
claims on its table's 64-slot block (`LvmDecide`). Checks record and continue (`require`).
-/

set_option autoImplicit false

namespace Lvm

open DM

/-! ## Constants (`Statement/Keccak.lean:27-41`; `keccak.rs:14-17`) -/

/-- `KECCAK_RC` (`hash.rs:11-36`). -/
def keccakRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `KECCAK_RHO` (`hash.rs:37-39`): the rotation of lane `x + 5y`. -/
def keccakRho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- `KECCAK_PI` (`hash.rs:40-49`): where lane `i = x + 5y` lands. -/
def keccakPi (i : Nat) : Nat := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/-- The bits of a Keccak state. -/
def keccakBits : Nat := 1600

/-- `EMBED_BITS` (`keccak.rs:16`). -/
def embedBits : Nat := 24

/-- The slot bits of a table's 64-slot block (leanVM `qkeccakSlotBits = ⌈log₂ 50⌉ = 6`). -/
def keccakSlotBits : Nat := slotLog

/-- The RMFE moduli and the bits each holds. -/
def rmfeFactors : List (Nat × Nat) :=
  [(0b10, 1), (0b11, 1), (0b1011, 2), (0b1101, 2), (0b100101, 3), (0b101001, 3), (0b101111, 3)]

/-! ## The embedding (`keccak.rs:22-46`; `LeanVmVerifier.lean:1611-1680`) -/

/-- The loop of `carryless`. -/
def carrylessAux : (fuel a b out : Nat) → Nat
  | 0, _, _, out => out
  | fuel + 1, a, b, out =>
    if b = 0 then out
    else carrylessAux fuel (a <<< 1) (b >>> 1) (if b % 2 = 1 then out ^^^ a else out)

/-- The product of two binary polynomials. -/
def carryless (a b : Nat) : Nat := carrylessAux b a b 0

/-- The loop of `carrylessDivmod`. -/
def carrylessDivmodAux : (fuel f quotient a : Nat) → Nat × Nat
  | 0, _, quotient, a => (quotient, a)
  | fuel + 1, f, quotient, a =>
    if a ≠ 0 ∧ bitLength f ≤ bitLength a then
      let shift := bitLength a - bitLength f
      carrylessDivmodAux fuel f (quotient ||| (1 <<< shift)) (a ^^^ (f <<< shift))
    else (quotient, a)

/-- Quotient and remainder of binary polynomials. -/
def carrylessDivmod (a f : Nat) : Nat × Nat := carrylessDivmodAux (bitLength a + 1) f 0 a

/-- The parity of the set bits. -/
def bitParity (n : Nat) : Nat := ((List.range (bitLength n)).countP fun i => n.testBit i) % 2

/-- The product of the moduli. -/
def rmfeModulus : Nat :=
  match rmfeFactors.map Prod.fst with
  | [] => 0
  | f :: fs => fs.foldl carryless f

/-- One factor's share of `rmfe`: its bits' embeddings and per bit the projection mask. -/
def rmfeFactor (modulus f bits : Nat) : List Nat × List Nat :=
  let cofactor := (carrylessDivmod modulus f).1
  let degree := bitLength f - 1
  let inverse := (((List.range (2 ^ degree)).drop 1).find? fun g =>
    (carrylessDivmod (carryless (carrylessDivmod cofactor f).2 g) f).2 = 1).getD 0
  let lift := (carrylessDivmod (carryless cofactor inverse) modulus).2
  let residues : List Nat := if bits = 1 then [1] else if bits = 2 then [0b11, 0b10]
    else [0b011, 0b010, 0b110]
  let embed := residues.map fun r => (carrylessDivmod (carryless lift r) modulus).2
  let masks := (List.range productBits).foldl (fun masks c =>
    let g := (carrylessDivmod (1 <<< c) f).2
    let atZero := g % 2
    let atOne := bitParity g
    let values : List Nat := if bits = 1 then [if f = 0b10 then atZero else atOne]
      else if bits = 2 then [atZero, atOne] else [atZero, atOne, g >>> 4]
    List.zipWith (fun mask value => mask ||| (value <<< c)) masks values)
    (List.replicate bits 0)
  (embed, masks)

/-- The embedding: sixteen bits in a binary polynomial of degree at most 23, a product of two
embeddings projecting to the AND (`keccak.rs:22-24`). -/
def rmfe : List Nat × List Nat :=
  let (embed, project) := rmfeFactors.foldl (fun (acc : List Nat × List Nat) (f, bits) =>
    let (e, p) := rmfeFactor rmfeModulus f bits
    (acc.1 ++ e, acc.2 ++ p)) ([], [])
  (embed ++ [rmfeModulus], project ++ [1 <<< (productBits - 1)])

/-- `RMFE_EMBED` (`keccak.rs:25-28`). -/
def rmfeEmbed : List Nat := rmfe.1

/-- `RMFE_PROJECT` (`keccak.rs:29-46`). -/
def rmfeProject : List Nat := rmfe.2

/-! ## Claims and the linear map (`keccak.rs:70-113`) -/

/-- `Claim` (`keccak.rs:70-75`): value, instance weights of a pack, point (pack, then segment),
bit-position weights. -/
structure KeccakClaim where
  /-- The claimed value. -/
  value : FE
  /-- The weight of each instance of a pack. -/
  mu : List FE
  /-- The point: a pack index, then a segment index. -/
  point : List FE
  /-- The weight of each bit position. -/
  weights : List FE
  deriving Inhabited

/-- `along(j, k)` (`keccak.rs:77-81`). -/
def keccakAlong (j k : Nat) : Nat :=
  let lane := j / 64
  let z := j % 64
  64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z

/-- `linear_transpose(w)`: the transpose of θ, ρ, π on weight vectors (`keccak.rs:83-101`). -/
def keccakLinearTranspose (w : List FE) : List FE :=
  let w := w.toArray
  let g : Array FE := (List.range 25).foldl (fun g lane => (List.range 64).foldl (fun g z =>
    g.setIfInBounds (64 * lane + z)
      (w.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
    (Array.replicate keccakBits 0)
  let columns : Array FE := ((List.range 5).flatMap fun x => (List.range 64).map fun z =>
    sumE ((List.range 5).map fun y => g.getD (64 * (x + 5 * y) + z) 0)).toArray
  (List.range 25).flatMap fun lane => (List.range 64).map fun z =>
    g.getD (64 * lane + z) 0 + columns.getD (64 * ((lane % 5 + 1) % 5) + z) 0 +
      columns.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0

/-- `instance_weights(s)` (`keccak.rs:103-113`). -/
def keccakInstanceWeights (s : FE) : List FE :=
  let sPowers := powers s embedBits
  rmfeEmbed.map fun e =>
    sumE ((List.range embedBits).filterMap fun b =>
      if e.testBit b then some (sPowers.getD b 0) else none)

/-! ## A layer (`keccak.rs:115-196`) -/

/-- Step 3 of a layer, the pack and the segment (`keccak.rs:152-161`). -/
def keccakPackRounds : List FE → FE → FE → DM (FE × FE × List FE)
  | [], value, scale => pure (value, scale, [])
  | r :: rs, value, scale => do
    let message ← sumcheckRoundPoly 3 value (some r)
    let challenge ← sampleE
    let (value, scale, point) ← keccakPackRounds rs
      ((1 + r + challenge) * polyEval message challenge) (scale * (1 + r + challenge))
    pure (value, scale, challenge :: point)

/-- `verify_layer(transcript, shape, step, claim)` (`keccak.rs:115-196`). -/
def verifyKeccakLayer (logSteps step : Nat) (claim : KeccakClaim) : DM KeccakClaim := do
  let packLog := logSteps - 4
  let product ← readEs productBits
  let projected := sumE ((List.range productBits).map fun c =>
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) =>
      if mask.testBit c then some m else none) * product.getD c 0)
  let segments := eqKernel (claim.point.drop packLog)
  let iota := sumE ((List.range gkrSegments).map fun segment =>
    let constant := keccakRC.getD (gkrDepth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumE ((List.range 64).filterMap fun z =>
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))
  require (projected + iota * sumE claim.mu == claim.value)
  let s ← sampleE
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  let (value, scale, point) ← keccakPackRounds claim.point (polyEval product s) 1
  let (localPoint, value) ← sumcheck value 4 (List.replicate localBits none)
  let t ← readEs 3
  -- `eq(local, j) = eq_z[z] · eq_lane[lane]`, `j = 64 · lane + z` (`keccak.rs:166-189`)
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
  -- `along` keeps `z`: the weight of `j` is `eq_z[z]` times a per-lane factor
  let laneW := ((List.range 25).map fun l => eqL.getD l 0 + beta *
    (eqL.getD (keccakAlong (64 * l) 4 / 64) 0 + beta * eqL.getD (keccakAlong (64 * l) 3 / 64) 0)).toArray
  let weights := (List.range keccakBits).map fun j => eqZ.getD (j % 64) 0 * laneW.getD (j / 64) 0
  pure ⟨t0 + beta * (t1 + beta * t2), mu, point, keccakLinearTranspose weights⟩

/-- The layers, `step` from `0` to `gkrDepth − 1` (`keccak.rs:264-267`). -/
def keccakLayers (logSteps : Nat) : List Nat → KeccakClaim → DM KeccakClaim
  | [], claim => pure claim
  | step :: steps, claim => do
    let claim ← verifyKeccakLayer logSteps step claim
    keccakLayers logSteps steps claim

/-! ## Openings (`keccak.rs:198-294`) -/

/-- The weights of `open` on each `(slot, z)` (`keccak.rs:208-221`). -/
def keccakSlotWeights (logSteps : Nat) (claim : KeccakClaim) (first count : Nat) :
    List (List FE) :=
  let segments := eqKernel (claim.point.drop (logSteps - 4))
  let weights := claim.weights.toArray
  let rows : Array (Array FE) := (List.range count).foldl (fun rows segment =>
    (List.range keccakBits).foldl (fun rows j =>
      rows.modify (25 * (first + segment) + j / 64) fun row =>
        row.setIfInBounds (j % 64) (segments.getD segment 0 * weights.getD j 0)) rows)
    (Array.replicate (2 ^ keccakSlotBits) (Array.replicate 64 0))
  rows.toList.map Array.toList

/-- `open(transcript, shape, claim, first, count, value)` (`keccak.rs:198-223`). -/
def keccakOpen (logSteps : Nat) (claim : KeccakClaim) (first count : Nat) (value : FE) :
    DM (List FE × List FE × FE) := do
  let (slot, value) ← sumcheck value 3 (List.replicate keccakSlotBits none)
  let rows := slot.foldl (fun rows challenge =>
    (List.range (rows.length / 2)).map fun i =>
      List.zipWith (fun lo hi => lo + challenge * (lo + hi)) (rows.getD (2 * i) [])
        (rows.getD (2 * i + 1) [])) (keccakSlotWeights logSteps claim first count)
  pure (slot, rows.headD [], value)

/-- The first claim of `verify_keccak` (`keccak.rs:247-263`). -/
def keccakFirstClaim (inst segment lanePoint output : List FE) (committed : FE) : KeccakClaim :=
  let lanes := eqKernel lanePoint
  let weights := (List.range keccakBits).map fun j => lanes.getD (j / 64) 0 * eOfNat (2 ^ (j % 64))
  let last := (eqKernel segment).getD (gkrSegments - 1) 0 * dot (lanes.take 25) output
  ⟨committed + last, eqKernel (inst.take 4), inst.drop 4 ++ segment, weights⟩

/-- What `verify_keccak` leaves: the committed outputs as a word claim (its point over the
block's `logSteps + 6` variables, its value), the slice point and the 64 slices. -/
structure KeccakOut where
  /-- The point of the committed-output word claim. -/
  wordPoint : List FE
  /-- Its value. -/
  word : FE
  /-- The point of the 64 slice claims. -/
  slicePoint : List FE
  /-- The slices. -/
  slices : List FE

/-- `verify_keccak(transcript, shape, instance, output)` (`keccak.rs:225-294`), on a table of
`2^logSteps` instances. -/
def verifyKeccak (logSteps : Nat) (inst output : List FE) : DM KeccakOut := do
  let packLog := logSteps - 4
  let rLow := inst.take 4
  let segment ← samples segmentBits
  let lanePoint ← samples laneBits
  let committed ← readE
  let first := keccakFirstClaim inst segment lanePoint output committed
  let claim ← keccakLayers logSteps (List.range gkrDepth) first
  let (slot, weights, value) ← keccakOpen logSteps first 1 (gkrSegments - 1) committed
  let word ← readE
  require (weights.headD 0 * word == value)
  let (low, value) ← sumcheck claim.value 3 (List.replicate 4 none)
  let (slot', weights', value) ← keccakOpen logSteps claim 0 gkrSegments value
  let slices ← readEs kBits
  require (multilinearEval claim.mu low * dot weights' slices == value)
  pure ⟨rLow ++ inst.drop 4 ++ slot, word, low ++ claim.point.take packLog ++ slot', slices⟩

/-! ## Ring switching (`ring_switch.rs`; `LeanVmVerifier.lean:1866-1899`) -/

/-- `RING_MAP_SHIFTS` (`ring_switch.rs:9`). -/
def ringMapShifts : List Nat := [32, 16, 8, 4, 2, 1]

/-- `ring_map(value, challenges)` (`ring_switch.rs:11-17`). -/
def phiMap (value : FE) (challenges : List FE) : FE :=
  (List.zip challenges ringMapShifts).foldl
    (fun value (challenge, shift) => value + challenge * FE.frob shift value) value

/-- `ring_weight(r, r_prime, coefficients)`: `Σ_k c_k Π_n (1 + r_n^(2^k) + r'_n)`
(`ring_switch.rs:19-34`). -/
def ringWeight (r rPrime coefficients : List FE) : FE :=
  (coefficients.foldl (fun (acc : FE × List FE) c =>
    let product := (List.zip acc.2 rPrime).foldl
      (fun product (value, challenge) => product * (1 + value + challenge)) c
    (acc.1 + product, acc.2.map FE.sq)) (0, r)).1

/-- The Frobenius coefficients of the drawn map (`ring_switch.rs:42-50`). -/
def ringCoefficients (challenges : List FE) : List FE :=
  (List.range kBits).map fun k =>
    ((List.zip challenges ringMapShifts).filter fun (_, s) => k &&& s ≠ 0).foldl
      (fun acc (f, s) => acc * FE.frob (k % s) f) 1

/-- `ring_switch(point, s, transcript)` (`ring_switch.rs:36-54`): the target `Σ_i g^i Φ(s_i)`
and the weight `W(u) = Φ(eq(point, u))` over the opening point. -/
def ringSwitch (point s : List FE) : DM (FE × (List FE → FE)) := do
  let challenges ← samples ringStages
  let coefficients := ringCoefficients challenges
  let target := polyEval (s.map (phiMap · challenges)) gen
  pure (target, fun rPrime => ringWeight point rPrime coefficients)

end Lvm

end ScopeLvmDecideKeccak

section ScopeLvmDecideWhir


/-!
# The decision `F`: WHIR in the unique-decoding regime, and the stacked opening

Ported from leanVM `formal/Statement/LeanVmVerifier.lean` (`:1380-1571`; `crates/verifier/src/
whir.rs`, `lib.rs:122-139`, Annex B), on the reader `DM`: `subspaceRoots`, `inducedWeight`,
`GluedClaim`, `WhirState`, `foldRounds`, `tailRounds`, `glue`, the level loop `whirLevels`,
`verifyWhir`, `verifyStackedOpening`.

Deviations (BLUEPRINT §1, §3.1, §11 A10, A11; WP-0):
* **OOD only with the flag `ood`** (lvm2 JB-VQP, J1: `C_main`). A non-final level's next
  commitment is a cap (`2^c` nodes, skipped here: the driver checks every opening against it).
  Without `ood` (v1, `C_rec`) no out-of-domain sample, value or intro round follows it. With `ood`
  (`oodStep`, `LvmWhirProgJ.whirLevelsJ`, JB-L §3) the cap is followed by the OOD point `z`
  (`κ` samples, `κ` the folded message's variables), its answer `y` and its intro polynomial, and
  the level glues `(intro, eq(z, ·))` at `λ¹` and the queries at `λ²` (position `q` at `λ^(2+q)`).
* **Grinding in the answer** (PI-GRIND, `g = Params.grind`): with `g > 0`, after the cap or the
  final, a separating challenge, the nonce (one scalar) and the PoW challenge, whose top `g` bits
  must be zero (`grindPreR`, `powCheckR`), before the positions; leanVM's nonce is a `grind`
  query instead. `g = 0` reads nothing more (v1).
* **Positions** are 8 per FS answer (`positionsR`), not leanVM's `192 / depth` per sample.
* **Parameters** are the record's (`Level`), not leanVM's Johnson ladder and query table.
* **Rows** are read from `Σ` in place: a level-0 row is `2^ℓ` `K` words, word `t` the code of
  lane block `63 − t` (leanVM's `row.reverse.map ofK`), and its fold is
  `Σ_k eq(α, k) · word[2^ℓ − 1 − k]` (`foldRow0`); a later row is `2^ℓ` `E` scalars (`ext_row`),
  folded by `foldRowE`. leanVM's `enforcedSum` is `Σ_q w_q · fold_q`.
* **`C_rec`'s final in the clear** (A10; unused since A20, `direct = false` in `F`): with `direct`, the final level also checks every opened
  position `q` directly, `fold_q = Enc(f₁)(x_q)`, `Enc` the novel-basis (LCH) encoding of the
  residual `f₁` on `span(x^0 … x^(height−1))`, computed by one additive NTT (`lchEncode`),
  pruned to the blocks that hold a queried position (`lchEncodeAt`, about 57% of the
  butterflies at `P20`). This is the agreement the extractor's set `A` is built on (BLUEPRINT §6.2).
-/

set_option autoImplicit false

namespace Lvm

open DM

/-! ## Subspace polynomials (`whir.rs:92-126`) -/

/-- The layers of `subspace_roots` (`whir.rs:96-102`). -/
def subspaceRootsAux : Nat → FE → List FE → List FE
  | 0, _, _ => []
  | n + 1, last, layer =>
    match layer.map fun value => FE.sq value + last * value with
    | [] => []
    | root :: rest => root :: subspaceRootsAux n root rest

/-- `subspace_roots(log_n)`: `1`, then `W_i(x^i)` for `i = 1 … log_n` (`whir.rs:92-104`). -/
def subspaceRoots (logN : Nat) : List FE :=
  1 :: subspaceRootsAux logN 1 ((List.range logN).map fun i => eOfNat (2 ^ (i + 1)))

/-- `induced_weight(message_log, queries, query_weights, point)`:
`Σ_q w_q Π_k (1 + p_k (1 + Ŵ_k(x_q)))` (`whir.rs:106-126`). -/
def inducedWeight (messageLog : Nat) (queries : List Nat) (queryWeights point : List FE) : FE :=
  let roots := subspaceRoots messageLog
  let inverses := roots.map fun value => if value == 0 then 0 else value⁻¹
  (List.zip queryWeights queries).foldl (fun total (weight, query) =>
    let product := point.zipIdx.foldl (fun (acc : FE × FE) (challenge, coordinate) =>
      (acc.1 * (1 + challenge * (1 + acc.2 * inverses.getD coordinate 0)),
        FE.sq acc.2 + roots.getD coordinate 0 * acc.2)) (weight, eOfNat query)
    total + product.1) 0

/-! ## The novel-basis encoding by one additive NTT (Lin–Chung–Han) -/

/-- `Ŵ_i(x^j)` for `i < n`, `j < m`, as `K` words: `W_0(X) = X`,
`W_{i+1} = W_i^2 + W_i(x^i) W_i`, `Ŵ_i = W_i / W_i(x^i)` (the normalisation of
`subspace_roots`/`induced_weight`). Row `i`, column `j`. -/
def normSubspaceTable (n m : Nat) : Array (Array FK) := Id.run do
  let mut layer : Array FK := (Array.range m).map fun j => (FK.x ^ j)
  let mut out : Array (Array FK) := #[]
  for i in [0:n] do
    let wi := layer.getD i 0
    let inv := wi⁻¹
    out := out.push (layer.map (· * inv))
    layer := layer.map fun v => FK.sq v + wi * v
  return out

/-- `Ŵ_i(β)` for `β = Σ_j bit_j(β) x^j`, by `F₂`-linearity from a row of `normSubspaceTable`. -/
def whatAt (row : Array FK) (beta : Nat) (m : Nat) : FK := Id.run do
  let mut acc : FK := 0
  for j in [0:m] do
    if (beta >>> j) % 2 = 1 then acc := acc + row.getD j 0
  return acc

/-- **The novel-basis encoding** of `2^k` coefficients `a` (`a_v` the coefficient of
`X_v = Π_i Ŵ_i^{v_i}`) at the `2^(k+c)` points `x_q = Σ_j bit_j(q) x^j`, `q < 2^(k+c)`: per coset
`β = q >> k << k`, the LCH butterflies `lo = a_j + Ŵ_i(β') a_{j+h}`, `hi = lo + a_{j+h}`
(`Ŵ_i` is constant `Ŵ_i(β')` on the coset `β' + span(x^0 … x^(i−1))` and grows by `1` across
`x^i`). Value `q` of the result is `Enc(a)(x_q)`. -/
def lchEncode (a : Array FE) (k c : Nat) : Array FE := Id.run do
  let m := k + c
  let tbl := normSubspaceTable k m
  let mut out : Array FE := Array.emptyWithCapacity (2 ^ m)
  for coset in [0:2 ^ c] do
    let mut A := a
    for lvl in [0:k] do
      let i := k - 1 - lvl
      let h := 2 ^ i
      let row := tbl.getD i #[]
      for blk in [0:2 ^ lvl] do
        let o := blk * (2 * h)
        let cst := whatAt row ((coset <<< k) ||| o) m
        for jj in [0:h] do
          let x := A.getD (o + jj) 0
          let y := A.getD (o + jj + h) 0
          let lo := x + FE.smulBase cst y
          A := (A.set! (o + jj) lo).set! (o + jj + h) (lo + y)
    out := out ++ A
  return out

/-- The distinct values of a list, ascending. -/
def dedupSorted (l : List Nat) : List Nat :=
  (l.mergeSort (· ≤ ·)).foldr (fun x acc => match acc with
    | y :: _ => if x = y then acc else x :: acc
    | [] => [x]) []

/-- **`lchEncode` at the positions `qs` only**: the same butterflies, restricted per coset and
level to the blocks that contain a queried position (a block's inputs are its parent block's
outputs, so the parent is always computed). The values `Enc(a)(x_q)`, in the order of `qs`. -/
def lchEncodeAt (a : Array FE) (k c : Nat) (qs : List Nat) : List FE := Id.run do
  let m := k + c
  let tbl := normSubspaceTable k m
  let mask := 2 ^ k - 1
  let mut vals : Array FE := Array.replicate (2 ^ m) 0
  for coset in [0:2 ^ c] do
    let loc := (qs.filter fun q => q >>> k == coset).map (· &&& mask)
    if loc.isEmpty then continue
    let mut A := a
    for lvl in [0:k] do
      let i := k - 1 - lvl
      let h := 2 ^ i
      let row := tbl.getD i #[]
      for blk in dedupSorted (loc.map (· >>> (i + 1))) do
        let o := blk * (2 * h)
        let cst := whatAt row ((coset <<< k) ||| o) m
        for jj in [0:h] do
          let x := A.getD (o + jj) 0
          let y := A.getD (o + jj + h) 0
          let lo := x + FE.smulBase cst y
          A := (A.set! (o + jj) lo).set! (o + jj + h) (lo + y)
    for q in loc do
      vals := vals.set! ((coset <<< k) ||| q) (A.getD q 0)
  return qs.map fun q => vals.getD q 0

/-! ## Row folds -/

/-- The fold of a level-0 row of `w` `K` words at byte `o` of `Σ`:
`Σ_k eq[k] · word[w − 1 − k]`. -/
def foldRow0 (sig : ByteArray) (eq : Array FE) (o w : Nat) : FE := Id.run do
  let mut acc : FE := 0
  for k in [0:w] do
    acc := acc + FE.smulBase (kAt sig (o + 8 * (w - 1 - k))) (eq.getD k 0)
  return acc

/-- The fold of a later row of `w` `E` scalars at byte `o`: `Σ_k eq[k] · row[k]` (`ext_row`). -/
def foldRowE (sig : ByteArray) (eq : Array FE) (o w : Nat) : FE := Id.run do
  let mut acc : FE := 0
  for k in [0:w] do
    acc := acc + feAt sig (o + 24 * k) * eq.getD k 0
  return acc

/-! ## The level loop (`whir.rs:158-264`) -/

/-- A claim glued into the running sumcheck and the weight it owes (`whir.rs:130-139`). -/
structure GluedClaim where
  /-- The power of `λ` it was glued with. -/
  scalar : FE
  /-- The fold challenges before its level. -/
  foldStart : Nat
  /-- Its weight at the terminal point, over the level's message coordinates. -/
  weightAt : List FE → FE

/-- The running state of `verify_whir`. -/
structure WhirState where
  /-- The running sumcheck's quadratic. -/
  runningQuad : List FE
  /-- Every fold challenge so far. -/
  folds : List FE
  /-- The glued claims so far. -/
  glued : List GluedClaim

/-- A level's fold rounds (`whir.rs:159-165`). -/
def foldRounds : Nat → WhirState → List FE → DM (WhirState × List FE)
  | 0, s, levelFolds => pure (s, levelFolds)
  | n + 1, s, levelFolds => do
    let challenge ← sampleE
    let quad ← sumcheckRoundPoly 3 (polyEval s.runningQuad challenge) none
    foldRounds n { s with runningQuad := quad, folds := s.folds ++ [challenge] }
      (levelFolds ++ [challenge])

/-- The final level's tail rounds (`whir.rs:237-246`); none fails. -/
def tailRounds : Nat → List FE → DM (List FE × FE)
  | 0, _ => do require false; pure ([], 0)
  | n + 1, quad => do
    let challenge ← sampleE
    let target := polyEval quad challenge
    if n = 0 then pure ([challenge], target)
    else do
      let quad ← sumcheckRoundPoly 3 target none
      let (rest, target) ← tailRounds n quad
      pure (challenge :: rest, target)

/-- Glue a level's pending claims with powers of `λ` (`whir.rs:221-232`). -/
def glue (lam : FE) (state : WhirState) (pending : List (List FE × (List FE → FE))) : WhirState :=
  (pending.foldl (fun (acc : WhirState × FE) (intro, weightAt) =>
    let scalar := acc.2 * lam
    let state := acc.1
    ({ state with
        runningQuad := List.zipWith (fun q i => q + scalar * i) state.runningQuad intro,
        glued := state.glued ++ [⟨scalar, state.folds.length, weightAt⟩] }, scalar)) (state, 1)).1

/-- **The out-of-domain step** of a level with a next commitment (lvm2 JB-VQP;
`LvmWhirProgJ.whirLevelsJ`, JB-L §3): with `ood`, the OOD point `z` (`κ` samples, `z_0` first),
its answer `y` (one scalar) and its intro polynomial (`sumcheckRoundPoly 3 y none`), and the
pending claim `(intro, eq(z, ·))`, whose weight is evaluated, as every glued weight, at the fold
challenges after the level, then the tail challenges. Without `ood`, nothing. -/
def oodStep (ood : Bool) (kappa : Nat) : DM (List (List FE × (List FE → FE))) :=
  if ood then do
    let z ← samples kappa
    let y ← readE
    let intro ← sumcheckRoundPoly 3 y none
    pure [(intro, fun x => eqEval z x)]
  else pure []

/-- Every opened position agrees with the encoding of the residual (`direct`, A10). -/
def directFinal (residual : List FE) (L : Level) (queries : List Nat) (folds : List FE) : Bool :=
  (List.zip (lchEncodeAt residual.toArray L.kappa L.rate queries) folds).all fun (e, f) => e == f

/-- **One level of the WHIR and every level after it** (`whir.rs:158-262`; the proof of work of
`g` bits before the positions; with `ood`, the out-of-domain step after a next cap). -/
def whirLevels (logN laneFolds : Nat) (evaluateBasis : List FE → FE) (direct : Bool) (g : Nat)
    (ood : Bool) : List Level → WhirState → DM Unit
  | [], _ => require false
  | L :: rest, s => do
    let (s, levelFolds) ← foldRounds L.fold s []
    let messageLog := logN - s.folds.length
    let residual ← match rest with
      | [] => readEs (2 ^ messageLog)
      | N :: _ => do skip (nodeBytes * 2 ^ N.cap); pure []
    let oodClaims ← match rest with
      | [] => pure []
      | _ :: _ => oodStep ood messageLog
    grindPreR g
    powCheckR g
    let queries ← positionsR L
    let lam ← sampleE
    let queryWeights := powers lam queries.length
    let rowOffs ← openingR L
    let sig ← read
    let eq := eqKernelA levelFolds
    let folds := rowOffs.map fun o =>
      if L.level = 0 then foldRow0 sig eq o (L.row / 8) else foldRowE sig eq o (2 ^ L.fold)
    let enforced := dot queryWeights folds
    let intro ← sumcheckRoundPoly 3 enforced none
    let s := glue lam s (oodClaims ++ [(intro, fun x => inducedWeight messageLog queries queryWeights x)])
    match rest with
    | [] => do
      if direct then require (directFinal residual L queries folds)
      let (tailFolds, target) ← tailRounds messageLog s.runningQuad
      let point := s.folds ++ tailFolds
      let weight := s.glued.foldl
        (fun weight claim =>
          weight + claim.scalar * claim.weightAt (s.folds.drop claim.foldStart ++ tailFolds))
        (evaluateBasis (point.drop laneFolds ++ point.take laneFolds))
      let terminal := weight * multilinearEval residual tailFolds
      require (terminal == target)
    | _ :: _ => whirLevels logN laneFolds evaluateBasis direct g ood rest s

/-- `verify_whir(…, log_n, …, target, root, evaluate_basis)` on the record's levels
(`whir.rs:141-265`; `ood`: the out-of-domain steps). -/
def verifyWhir (levels : List Level) (logN : Nat) (target : FE) (evaluateBasis : List FE → FE)
    (direct : Bool) (g : Nat) (ood : Bool) : DM Unit := do
  let quad ← sumcheckRoundPoly 3 target none
  whirLevels logN ((levels.head?.map (·.fold)).getD 0) evaluateBasis direct g ood levels ⟨quad, [], []⟩

/-- **`verify_stacked_opening`**: the claims batched with powers of one challenge into one WHIR
opening (`lib.rs:122-139`), `g` PoW bits per level, out-of-domain samples with `ood`. -/
def verifyStackedOpening (levels : List Level) (stackLog : Nat) (claims : List StackClaim)
    (direct : Bool) (g : Nat) (ood : Bool) : DM Unit := do
  let scales := powers (← sampleE) claims.length
  verifyWhir levels stackLog (dot scales (claims.map (·.2)))
    (fun point => dot scales (claims.map fun c => c.1 point)) direct g ood

end Lvm

end ScopeLvmDecideWhir

section ScopeLvmQKeccakSpec


/-!
# QA1: the structured forms the circuit computes for the Keccak GKR verifier

`F` (`LvmDecideKeccak`, leanVM's verifier) materialises a claim's `1600` position weights: after a
layer they are `Lᵀ(w)` (`keccakLinearTranspose`) of the product weights
`w(64ℓ + z) = eq(a, z)·B(ℓ)` (`a` the layer's six slice challenges, `B` its 25 batched lane weights),
and the next layer reads them in three places: the iota term (lane `0`), the final check
(`Σ_ℓ eq_L(ℓ) Σ_z eq_Z(z) W(64ℓ + z)`) and, after the last layer, the input opening
(`Σ_z W(64ℓ + z)·slice_z`). The circuit never writes the `1600` weights (WP-0: that would cost
≈ 9 k rows per layer); it keeps `(a, B)` and evaluates these through the guest's structured forms
(leanVM `crates/rec_aggregation/guests/lean_ethereum.py:2570-2700`, `keccak_shifts_eq`,
`keccak_form`), defined here:

* `rotSum u A s = Σ_{z<64} u(z)·A((z + s) mod 64)`: a slice vector against `A` rotated by `s`;
* `laneForm B R ℓ`: `Σ_z u(z)·Lᵀ(w)(64ℓ + z)` in terms of `R = rotSum u A` (θ's transpose is the
  lane plus two column sums, `ρπ` moves lanes and rotates slices): three groups of `B·R`;
* `lowTab`, `highTab`, `shiftLH`: `rotSum (eq b) (eq a) r` through the split `r = r_l + 8 r_h`
  (the guest's `keccak_shifts_eq`): two 8-entry tables for the low three bits by carry, one
  8-entry table for the high three, `shift(r) = L₀(r_l)·H(r_h) + L₁(r_l)·H(r_h + 1)`.

The equalities with `F`'s materialised forms are in `LvmQEqKeccakAlg`.
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm

/-- `eq(a, z)`: entry `z` of `F`'s `eqKernel a` (first coordinate the lowest bit). -/
def eqAt (a : List FE) (z : Nat) : FE := (eqKernel a).getD z 0

/-- The product weights `w(64ℓ + z) = A(z)·B(ℓ)` on the `1600` positions. -/
def prodW (A : Nat → FE) (B : List FE) : List FE :=
  (List.range keccakBits).map fun j => A (j % 64) * B.getD (j / 64) 0

/-- `Σ_{z<64} u(z)·A((z + s) mod 64)`. -/
def rotSum (u A : Nat → FE) (s : Nat) : FE := sumE ((List.range 64).map fun z => u z * A ((z + s) % 64))

/-- The rotation of lane `ℓ` (`keccakRho`). -/
def rho (l : Nat) : Nat := keccakRho.getD l 0

/-- **Lane `ℓ`'s form**: `Σ_z u(z)·Lᵀ(w)(64ℓ + z)` from `R = rotSum u A`: the lane itself, the
column `x + 1` at the same slice, the column `x − 1` one slice up (`x = ℓ mod 5`). -/
def laneForm (B : List FE) (R : Nat → FE) (l : Nat) : FE :=
  B.getD (keccakPi l) 0 * R (rho l) +
  sumE ((List.range 5).map fun y =>
    B.getD (keccakPi ((l % 5 + 1) % 5 + 5 * y)) 0 * R (rho ((l % 5 + 1) % 5 + 5 * y))) +
  sumE ((List.range 5).map fun y =>
    B.getD (keccakPi ((l % 5 + 4) % 5 + 5 * y)) 0 * R ((rho ((l % 5 + 4) % 5 + 5 * y) + 1) % 64))

/-- **The final check's weight** in the guest's grouping (`keccak_form`): `Σ_ℓ f(ℓ)·laneForm`,
the column sums shared. -/
def kForm (B : List FE) (R : Nat → FE) (f : List FE) : FE :=
  let moved (l : Nat) : FE := B.getD (keccakPi l) 0 * R (rho l)
  let movedN (l : Nat) : FE := B.getD (keccakPi l) 0 * R ((rho l + 1) % 64)
  let col (x : Nat) : FE := sumE ((List.range 5).map fun y => moved (x + 5 * y))
  let colN (x : Nat) : FE := sumE ((List.range 5).map fun y => movedN (x + 5 * y))
  let fcol (x : Nat) : FE := sumE ((List.range 5).map fun y => f.getD (x + 5 * y) 0)
  sumE ((List.range 25).map fun l => f.getD l 0 * moved l) +
    sumE ((List.range 5).map fun x => fcol x * (col ((x + 1) % 5) + colN ((x + 4) % 5)))

/-- `F`'s final-check weight on materialised weights `W`: `Σ_{ℓ<25} f(ℓ) Σ_{z<64} e(z)·W(64ℓ + z)`. -/
def weightedF (f e W : List FE) : FE :=
  sumE ((List.range 25).map fun l => f.getD l 0 * sumE ((List.range 64).map fun z => e.getD z 0 * W.getD (64 * l + z) 0))

/-! ## The rotated `eq` sum through two 8-entry tables (`keccak_shifts_eq`) -/

/-- `L_c(r_l) = Σ_{z<8, carry(z + r_l) = c} eq(b_lo, z)·eq(a_lo, (z + r_l) mod 8)`. -/
def lowTab (a b : List FE) (c rl : Nat) : FE :=
  sumE ((List.range 8).map fun z =>
    if (z + rl) / 8 = c then eqAt (b.take 3) z * eqAt (a.take 3) ((z + rl) % 8) else 0)

/-- `H(k) = Σ_{z<8} eq(b_hi, z)·eq(a_hi, (z + k) mod 8)`. -/
def highTab (a b : List FE) (k : Nat) : FE :=
  sumE ((List.range 8).map fun z => eqAt (b.drop 3) z * eqAt (a.drop 3) ((z + k) % 8))

/-- **`shift(r)` from the tables**: `L₀(r mod 8)·H(r / 8) + L₁(r mod 8)·H(r / 8 + 1)`. -/
def shiftLH (a b : List FE) (r : Nat) : FE :=
  lowTab a b 0 (r % 8) * highTab a b (r / 8) + lowTab a b 1 (r % 8) * highTab a b ((r / 8 + 1) % 8)

/-! ## The iota term -/

/-- The bit positions a round constant can use: `2^i − 1`, `i < 7`. -/
def iotaPos (i : Nat) : Nat := 2 ^ i - 1

/-- `flip_i`: the weight of slice `2^i − 1` of lane `0`, `Σ_z [z = 2^i−1]·Lᵀ(w)(z)`, as a lane form. -/
def flipForm (B : List FE) (A : Nat → FE) (i : Nat) : FE :=
  laneForm B (fun s => A ((iotaPos i + s) % 64)) 0

/-- Bit `2^i − 1` of a round constant, as `0` or `1`. -/
def rcBit (rc : UInt64) (i : Nat) : FE := if rc.toNat.testBit (iotaPos i) then 1 else 0

/-- `F`'s iota sum on a weight vector `W`: `Σ_{z ∈ bits(rc)} W(z)`. -/
def iotaF (rc : UInt64) (W : List FE) : FE :=
  sumE ((List.range 64).filterMap fun z => if rc.toNat.testBit z then some (W.getD z 0) else none)

end Lvm.Q1

end ScopeLvmQKeccakSpec
