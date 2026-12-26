import Lvm6VM2W
import SmallCapsVerify

/-!
# Advice for the nine tail rounds

The opening ends with a sumcheck of nine rounds (`fFinArray`: `fSumP 2 Φ μ 9 [] c`) for
`Σ_{b ∈ {0,1}^9} Φ(b)·μ(b) = c`. Round `j` sends `c₀ = h_j(0)` and `c₂`, the `X²` coefficient of
`h_j(X) = Σ_b Φ(r_<j, X, b)·μ(r_<j, X, b)`. A compact proof may omit these 18 scalars: `advise`
computes them, round by round, from the transcript (newest first) and the front as filled so far.

It is untrusted advice in the sense of `SmallCapsDerive.walkFill`: nothing here is proved, and
nothing needs to be. A wrong or empty answer makes the unchanged decision reject.

## What is computed

`μ(b) = s[b]` (`mleLF 9 s`; bit `i` of the index is coordinate `i`, and the sumcheck binds
coordinate 0 first). `Φ` is the glued weight at the fold challenges. With the stack point
`x = (α¹, α², b, α⁰)` (`α⁰`, `α¹`, `α²` the fold challenges of the three levels, 5 + 4 + 4):

* `Φ₀(b) = f(x)`, the batched stack claim `Σ_i λ^i f_i(x)` of 49 claims: point claims `eq(p, x)`
  (the first claim, the tree's columns, the sponge's), lane sums, claim 44's carry sum, the typed
  phase's region claims, and the two ring claims `Σ_{k<64} c_k·eq(p^(2^k), x)`;
* level 0's glue `λ₀·eq(z⁰, (α¹, α², b)) + Σ_{k<75} λ₀^(k+2)·col_17(Ŵ(p_k), (α¹, α², b))`;
* level 1's glue `λ₁·eq(z¹, (α², b)) + Σ_{k<46} λ₁^(k+2)·col_13(Ŵ(p'_k), (α², b))`.

Every term is a tensor product over the nine cube variables, times a scalar from the bound ones:

* an `eq` kernel is tabulated by doubling (one product per pair); a point that ends in literal
  bits only touches the matching slice of the table; two kernels of general points are tabulated
  together, one product an entry (`pairTab`);
* a column `Π_i Ŵ_{o+i}(p)^{b_i}` has factors in `K`, and `Ŵ_i` is `F₂`-linear in `p` (a table
  by nibbles of `p`), depending on the bits of `p` from `i` up only. Level 0's 75 columns sit in
  eight classes of the top three bits: their table is built down the bits of `p` (`colTree`,
  `colsTop`), a product in `K × E2` per entry and group of columns that share the bits above.
  Level 1's 46 columns share little: they are tabulated as `T[lo, hi] = Σ_k L_k[lo]·H_k[hi]` with
  `L_k` in `K` (32 entries), `H_k` in `E2` (16 entries, the coefficient inside), in pairs
  (`colsPairs`): `(L_k[lo] + H_k'[hi])·(L_k'[lo] + H_k[hi])` is both terms and two corrections
  that depend on `lo` or `hi` alone, so one product in `K` per column, word of `E2` and entry,
  accumulated unreduced with one reduction per entry;
* a ring claim on the cube is `Σ_k a_k·E(b)^(2^k)` with `E = eq(p_cube, ·)`: an `F₂`-linear map
  of `E(b)`, applied through its values on the 128 basis elements `x^t`, `x^t·X` (the same pairing
  against the constants `(x^t)^(2^k)`; the map is applied by nibbles);
* claim 44's sum over `17x + ℓ` is cut at the address's low byte: a carry automaton over the eight
  bound low bits, then one term per `(x div 256, carry)`.

Then the table sumcheck: `c₀ = Σ T[2m]·M[2m]`, `c₂ = Σ (T[2m] + T[2m+1])·(M[2m] + M[2m+1])`, both
tables folded by the round's challenge.
-/

set_option autoImplicit false

namespace TailAdvice

open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V
open Multiproof.SmallCaps.L2Recover (fkReduce fkSq fkMul fkMulK)

/-! ## Words -/

/-- A scalar from its two words. -/
@[inline] def mk (re im : UInt64) : FE2 := ⟨⟨re⟩, ⟨im⟩⟩

/-- `x·w` in `K`. -/
@[inline] def mulX (w : UInt64) : UInt64 := (w <<< 1) ^^^ (((0 : UInt64) - (w >>> 63)) &&& 0x1B)

/-- The square of a scalar: `(a₀² + a₁²) + x·a₁²·X`. -/
@[inline] def sqE (a : FE2) : FE2 :=
  let s0 := fkSq a.re.val
  let s1 := fkSq a.im.val
  mk (s0 ^^^ s1) (mulX s1)

/-- A word with its bit reversal: the operands of a product's low and high words. -/
structure W2 where
  w : UInt64
  r : UInt64

@[inline] def w2 (w : UInt64) : W2 := ⟨w, rev64 w⟩

/-- A scalar's two words with their reversals. -/
structure W4 where
  re : UInt64
  im : UInt64
  rre : UInt64
  rim : UInt64

@[inline] def w4 (a : FE2) : W4 := ⟨a.re.val, a.im.val, rev64 a.re.val, rev64 a.im.val⟩

/-- The value in `K` of an unreduced sum of products: the sum of the low words, and of the low
words of the reversed operands' products. -/
@[inline] def red (lo rhi : UInt64) : UInt64 := fkReduce lo (rev64 rhi >>> 1)

/-- The sixteen bytes of a scalar (`GkrAdvice.bytes16`). -/
def bytes16 (a : FE2) : ByteArray := ⟨(FE2.toBytes a).toArray⟩

/-- The low `m` bits of `z` as scalars, lowest first. -/
def bitsE : Nat → Nat → List FE2
  | _, 0 => []
  | z, m + 1 => (if z % 2 = 1 then 1 else 0) :: bitsE (z / 2) m

/-! ## The weight's inputs -/

/-- The challenges the batched stack claim is made of. -/
structure Pts where
  /-- The first claim's point (22). -/
  z : List FE2
  /-- The tree's row point (17). -/
  rho : List FE2
  /-- The last tree layer's pack challenges (14). -/
  q : List FE2
  /-- The tree end's challenges (8). -/
  e : List FE2
  /-- The sponge caller's point (12). -/
  r : List FE2
  /-- The last sponge layer's pack challenges (15). -/
  pk : List FE2
  /-- The middle state's point (8). -/
  rm : List FE2
  /-- The sponge end's challenges (8). -/
  es : List FE2
  /-- The link's challenges (17) and its sumcheck point (12). -/
  kchal : List FE2
  kshift : List FE2
  /-- The wiring sumcheck's point (21). -/
  ry : List FE2
  /-- The ring phase's 33 draws. -/
  ring : List FE2

/-- What a level with a next one adds to the weight. -/
structure Lv where
  /-- Its fold challenges. -/
  alphas : List FE2
  /-- The out-of-domain point. -/
  zv : List FE2
  /-- The glue's challenge. -/
  lam : FE2
  /-- The query positions. -/
  ps : List Nat

/-- Everything the weight is made of. -/
structure Ctx where
  pts : Pts
  l0 : Lv
  l1 : Lv
  /-- The final level's fold challenges. -/
  a2 : List FE2
  /-- The final coefficients. -/
  s : List FE2

/-! ## Reading the transcript -/

/-- Skip `n` transcript entries. -/
def skip (n : Nat) : VF Unit := fun _ tr => some ((), tr.drop n)

/-- The next `n` draws. -/
def draws : Nat → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => fun π tr =>
    match tr with
    | .draw a :: rest => (draws n π rest).map fun r => (fe2OfAns a :: r.1, r.2)
    | _ => none

/-- The challenges of `n` rounds, each `k` reads and a ground group (a nonce and a draw). -/
def chals (k : Nat) : Nat → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => fun π tr =>
    match tr.drop k with
    | .rd _ _ :: .draw a :: rest => (chals k n π rest).map fun r => (fe2OfAns a :: r.1, r.2)
    | _ => none

/-- A point group: a ground group and `n` further draws. -/
def grp (n : Nat) : VF (List FE2) :=
  VF.bind (chals 0 1) fun c => VF.bind (draws n) fun cs => VF.pure (c ++ cs)

/-- The phases in front of the opening, as the schedule lays them out (`sched6 P17`): only the
challenges that enter a claim's weight are decoded.

* commitment: `cap B G17 D21 E1`;
* tree: `K4 G5 D16 E8 G1 E21 G3 D4`, 24 layers of 165 entries (`E47 G6`, 14 pack rounds `E2 G2`,
  11 local rounds `E3 G2`, `E3 G2`), the end's 8 rounds `E2 G2`, `E64`;
* sponge: 12 `G1`, `E25 G4 D7 E1`, 3 layers of 120 entries (15 pack rounds, 11 local rounds,
  `E3 G2`), the middle's 8 rounds, `E1`, the end's 8 rounds, `E64`, the link's 17 `G1`, 12 rounds,
  `E4`;
* typed: 20 `G1`, 20 rounds, `E3 G2`, 21 rounds, `E4 E4 G1 G1 E44 G6`;
* ring: `B G13 D32`. -/
def readPts : VF Pts :=
  VF.bind (skip 2) fun _ => VF.bind (grp 21) fun z => VF.bind (skip 1) fun _ =>
  VF.bind (skip 4) fun _ => VF.bind (grp 16) fun rho => VF.bind (skip (8 + 2 + 21 + 6)) fun _ =>
  VF.bind (skip (23 * 165 + 49)) fun _ => VF.bind (chals 2 14) fun q => VF.bind (skip 60) fun _ =>
  VF.bind (chals 2 8) fun e => VF.bind (skip 64) fun _ =>
  VF.bind (chals 0 12) fun r => VF.bind (skip (25 + 9 + 1 + 240)) fun _ =>
  VF.bind (chals 2 15) fun pk => VF.bind (skip 60) fun _ =>
  VF.bind (chals 2 8) fun rm => VF.bind (skip 1) fun _ =>
  VF.bind (chals 2 8) fun es => VF.bind (skip 64) fun _ =>
  VF.bind (chals 0 17) fun kchal => VF.bind (chals 2 12) fun kshift => VF.bind (skip 4) fun _ =>
  VF.bind (skip (40 + 80 + 3 + 2)) fun _ => VF.bind (chals 2 21) fun ry =>
  VF.bind (skip (8 + 4 + 44 + 2)) fun _ =>
  VF.bind (skip 2) fun _ => VF.bind (draws 33) fun ring =>
  VF.pure ⟨z, rho, q, e, r, pk, rm, es, kchal, kshift, ry, ring⟩

/-- `fMidB`'s reads (`i ko ℓ h h' ℓ' kq t c gQ`), without the rows' values. -/
def readMid (i ko ℓ h h' ℓ' kq t c gQ : Nat) : VF Lv :=
  VF.bind (fRounds (Lvm6.Params17.foldGrindAt i) ℓ) fun rs =>
  VF.bind (fTail ℓ h' (2 * 2 ^ ℓ') i (Lvm6.Params17.midOodGrind i) ko gQ kq (posListF h c t)
    (fun _ _ _ _ => [])) fun o =>
  VF.pure ⟨alphasF ℓ rs, o.zv, o.qv.getD (kq + 1) 0, posListF h c t o.qv⟩

/-- `fFinArray`'s reads up to the tail: the fold challenges and the final coefficients. -/
def readFin : VF (List FE2 × List FE2) :=
  VF.bind (fRounds 9 4) fun rs => VF.bind (fE2Reads 516) fun s => VF.bind fSep fun _ =>
  VF.bind (fGrp 16 4) fun qv => VF.bind (fQuery 2 (posListF 17 7 29 qv)) fun _ =>
  VF.pure (alphasF 4 rs, s)

/-- The transcript (oldest first) in front of the tail, read whole. -/
def readCtx : VF Ctx :=
  VF.bind readPts fun pts =>
  VF.bind (readMid 0 16 5 20 18 4 12 75 6 17) fun l0 =>
  VF.bind (readMid 1 12 4 18 17 4 6 46 7 16) fun l1 =>
  VF.bind readFin fun fin => VF.pure ⟨pts, l0, l1, fin.1, fin.2⟩

/-! ## `eq` kernels on the cube -/

/-- `c₀·eq(pts, ·)`: entry `b` is `c₀·Π_i (b_i ? pts_i : 1 + pts_i)`, one product per pair. -/
def eqTabFrom (c₀ : FE2) (pts : List FE2) : Array FE2 :=
  pts.foldl (fun out r =>
    let hi := out.map fun v => m2B v r
    Array.zipWith (· + ·) out hi ++ hi) #[c₀]

/-- `Π_i (1 + G_i + x_i)` over the coordinates both lists have. -/
def eqPair (xs G : List FE2) : FE2 :=
  (List.zip G xs).foldl (fun acc p => m2B acc (1 + p.1 + p.2)) 1

/-- The bound variables of the stack point `x = (α¹, α², b, α⁰)`. -/
structure Bound where
  /-- `x_0 … x_7`. -/
  pre : List FE2
  /-- `x_17 … x_21`. -/
  suf : List FE2
  /-- `eq(x_17 … x_21, v)` for `v < 32`. -/
  sufTab : Array FE2

/-- `coef·eq(P, x)` for a point of 22 general coordinates: the coefficient with the bound
variables' factors, and the cube's nine coordinates. -/
def genTerm (B : Bound) (coef : FE2) (P : List FE2) : FE2 × List FE2 :=
  (m2B coef (m2B (eqPair B.pre P) (eqPair B.suf (P.drop 17))), (P.drop 8).take 9)

/-- `c₁·eq(P₁, ·) + c₂·eq(P₂, ·)` on the cube (nine coordinates each), one product an entry: with
`c·eq(P, b) = A[lo]·B[hi]` (five and four variables), `(A₁[lo] + B₂[hi])·(A₂[lo] + B₁[hi])` is
the sum and `A₁[lo]·A₂[lo] + B₁[hi]·B₂[hi]`. -/
def pairTab (t1 t2 : FE2 × List FE2) : Array FE2 :=
  let A1 := eqTabFrom t1.1 (t1.2.take 5)
  let B1 := eqTabFrom 1 ((t1.2.drop 5).take 4)
  let A2 := eqTabFrom t2.1 (t2.2.take 5)
  let B2 := eqTabFrom 1 ((t2.2.drop 5).take 4)
  let X := Array.zipWith m2B A1 A2
  let Y := Array.zipWith m2B B1 B2
  (Array.range 512).map fun b =>
    m2B (A1.getD (b % 32) 0 + B2.getD (b / 32) 0) (A2.getD (b % 32) 0 + B1.getD (b / 32) 0) +
      (X.getD (b % 32) 0 + Y.getD (b / 32) 0)

/-- `Σ c·eq(P, ·)` on the cube over terms of nine coordinates, in pairs. -/
def genTab : List (FE2 × List FE2) → Array FE2
  | t1 :: t2 :: rest => Array.zipWith (· + ·) (pairTab t1 t2) (genTab rest)
  | [t] => eqTabFrom t.1 t.2
  | [] => Array.replicate 512 0

/-- Add `E` to the slice of `T` at `base`. -/
def addSlice (E : Array FE2) (base : Nat) : Nat → Array FE2 → Array FE2
  | 0, T => T
  | n + 1, T => addSlice E base n (T.modify (base + n) (· + E.getD n 0))

/-- Add `c·E` to the slice of `T` at `base`. -/
def addSliceMul (E : Array FE2) (c : FE2) (base : Nat) : Nat → Array FE2 → Array FE2
  | 0, T => T
  | n + 1, T => addSliceMul E c base n (T.modify (base + n) (· + m2B c (E.getD n 0)))

/-- Add `c[h]·E` to the slice `h` of `T`, for the slices `h < n` with `c[h] ≠ 0`. -/
def addSlices (E c : Array FE2) (m : Nat) : Nat → Array FE2 → Array FE2
  | 0, T => T
  | n + 1, T =>
    let v := c.getD n 0
    addSlices E c m n (if v == 0 then T else addSliceMul E v (2 ^ m * n) (2 ^ m) T)

/-- `Σ coef·eq(G ++ bits(v, 22 − |G|), x)` over the terms `(coef, v)`, for `8 ≤ |G| ≤ 17` general
coordinates: the cube's part is `eq(G_8 …, ·)` on the slice the bits of `v` select; the terms of a
slice are added up first. -/
def addFam (B : Bound) (T : Array FE2) (G : List FE2) (terms : List (FE2 × Nat)) : Array FE2 :=
  let m := G.length - 8
  let nhi := 9 - m
  let g := eqPair B.pre G
  match terms with
  | [t] =>
    let c := m2B t.1 (B.sufTab.getD (t.2 / 2 ^ nhi % 32) 0)
    addSlice (eqTabFrom (m2B c g) (G.drop 8)) (2 ^ m * (t.2 % 2 ^ nhi)) (2 ^ m) T
  | _ =>
    let c := terms.foldl (fun (c : Array FE2) t =>
      c.modify (t.2 % 2 ^ nhi) (· + m2B t.1 (B.sufTab.getD (t.2 / 2 ^ nhi % 32) 0))) (Array.replicate (2 ^ nhi) 0)
    addSlices (eqTabFrom g (G.drop 8)) c m (2 ^ nhi) T

/-- `coef·eq(bits(v, 22), x)`: one entry. -/
def addBits (B : Bound) (T : Array FE2) (coef : FE2) (v : Nat) : Array FE2 :=
  T.modify (v / 256 % 512)
    (· + m2B coef (m2B (eqAtFB B.pre (v % 256)) (B.sufTab.getD (v / 2 ^ 17 % 32) 0)))

/-! ## The typed phase's regions -/

/-- The regions of the deployed typed layout (`base6.Ti.lay.yregs`) by source, each as
`(log, base / 2^log, w(base) / 2^log)` with `w` the source's word map; every one is aligned
(`regTermF`'s factored branch). `test/ProbeRegs.lean` prints them from the layout. M-c9: the four one-word `ks`
regions at the stage-2 circuit's words (stage 1: 3017702, 3021798, 3025894, 3029990; printed from `base6` by
`src/M-c9-tools/trace/M9Trace.lean`). -/
def sflatRegs : List (Nat × Nat × Nat) := [(16, 16, 0)]

def sigmaRegs : List (Nat × Nat × Nat) := [(11, 544, 31)]

def comRegs : List (Nat × Nat × Nat) := [(20, 0, 3)]

def ksRegs : List (Nat × Nat × Nat) :=
  (List.range 17).map (fun j => (10, 1091 + j, 2464 + j)) ++
    [(10, 1108, 2563), (10, 1109, 2567), (10, 1110, 2571), (10, 1111, 2575),
      (9, 2224, 5127), (9, 2225, 5135), (9, 2226, 5143), (9, 2227, 5151),
      (0, 1140736, 2624323), (0, 1140737, 2628419), (0, 1140738, 2632515), (0, 1140739, 2636611)]

/-- The stack address above the `l` own variables of a region's term, for a claim on `n` variables;
the 16-variable claims are placed at `recOff` (`recClaimF`). -/
def regV (n l w : Nat) : Nat :=
  if n = 16 then w % 2 ^ (16 - l) + 2 ^ (16 - l) * (Lvm6.Ty.recOff / 2 ^ 16) else w % 2 ^ (22 - l)

/-- Whether a region of `2^l` words is a slice of the cube's table. -/
def regSlice (l : Nat) : Bool := l == 0 || (decide (8 ≤ l) && decide (l ≤ 17))

/-- A claim's regions `coef·eq(r_hi, base)·eq(X_hi, w)·eq(r_lo, X_lo)` (`regTermF`) that are slices
of the table, the regions of one size together. -/
def addRegs (B : Bound) (ry : List FE2) (n : Nat) (coef : FE2) (T : Array FE2)
    (regs : List (Nat × Nat × Nat)) : Array FE2 :=
  ((regs.map (·.1)).eraseDups).foldl (fun T l =>
    let terms := (regs.filter fun reg => reg.1 == l).map fun reg =>
      (m2B coef (eqAtFB (ry.drop l) reg.2.1), regV n l reg.2.2)
    if l = 0 then terms.foldl (fun T t => addBits B T t.1 t.2) T
    else if regSlice l then addFam B T (ry.take l) terms
    else T) T

/-- A claim's other regions, as terms of general coordinates. -/
def regGen (B : Bound) (ry : List FE2) (n : Nat) (coef : FE2) (regs : List (Nat × Nat × Nat)) :
    List (FE2 × List FE2) :=
  (regs.filter fun reg => !regSlice reg.1).map fun reg =>
    genTerm B (m2B coef (eqAtFB (ry.drop reg.1) reg.2.1))
      (ry.take reg.1 ++ bitsE (regV n reg.1 reg.2.2) (22 - reg.1))

/-! ## Claim 44 -/

/-- One low bit of claim 44's sum `Σ_{x, ℓ < 17} eq(ρ, x)·eq(λ, ℓ)·eq(Y, 17x + ℓ)`: the state
`2c + f` is the carry `c ≤ 17` and whether the bits of `ℓ` so far are all zero (`ℓ = 16` is the only
value with bit 4). `a`, `r`, `l` are the address's, `x`'s and `ℓ`'s coordinate `k`. -/
def cmStep (k : Nat) (a r l : FE2) (V : Array FE2) : Array FE2 :=
  let lb := if k < 5 then 2 else 1
  -- the weights by `4·parity + 2·(bit of x) + (bit of ℓ)`
  let u : Array FE2 := #[if k < 5 then m2B (1 + r) (1 + l) else 1 + r, m2B (1 + r) l,
    if k < 5 then m2B r (1 + l) else r, m2B r l]
  let w : Array FE2 := u.map (fun v => m2B v (1 + a)) ++ u.map (fun v => m2B v a)
  (List.range 36).foldl (fun V' s =>
    let v := V.getD s 0
    if v == 0 then V' else
      let c := s / 2
      let f := s % 2
      (List.range 2).foldl (fun V' xa =>
        (List.range lb).foldl (fun V' b =>
          if k = 4 ∧ b = 1 ∧ f = 0 then V' else
            let f' := if k < 4 ∧ b = 0 then f else 0
            V'.modify (2 * ((17 * xa + b + c) / 2) + f')
              (· + m2B v (w.getD (4 * ((xa + b + c) % 2) + 2 * xa + b) 0))) V') V')
    (Array.replicate 36 0)

/-- `coef·eq(x_16 …, 39)·cm(ρ', λ, x_0 … x_15)` (`cMFB`; S4: `C_rec = ⟨16, 39·2^16⟩`, before 45): the low byte of the address is bound,
so the sum is over `(x div 256, carry)`, the address's high byte being `17·(x div 256) + carry`. -/
def addCM (B : Bound) (T : Array FE2) (coef : FE2) (rho lam : List FE2) : Array FE2 :=
  let V := (List.range 8).foldl (fun V k =>
    cmStep k (B.pre.getD k 0) (rho.getD k 0) (lam.getD k 0) V) ((Array.replicate 36 (0 : FE2)).set! 1 1)
  -- `39 = 1 + 2·19`: `x_16 = 1` (the table's bit 8, offset 256) and `x_17 … x_21 = bits(19)` (the bound part)
  let E := eqTabFrom (m2B coef (B.sufTab.getD 19 0)) (rho.drop 8)
  (List.range 12).foldl (fun T xh =>
    (List.range 18).foldl (fun T c =>
      T.modify (256 + 17 * xh + c) (· + m2B (E.getD xh 0) (V.getD (2 * c) 0 + V.getD (2 * c + 1) 0))) T) T

/-! ## The stack claims outside the ring -/

/-- `Σ_i pw_i·f_i(x)` on the cube for the 47 claims that are not ring claims (`placeRingF`'s
order: the first claim at 0, the tree's columns at 2 … 13, the sponge's 30 claims at 15 … 44, the
typed phase's four at 45 … 48), without the terms of general coordinates (`stackGen`). -/
def stackTab (B : Bound) (P : Pts) (pw : Array FE2) : Array FE2 :=
  let p := fun i => pw.getD i 0
  let T : Array FE2 := Array.replicate 512 0
  -- the tree's four columns at the zero row
  let T := (List.range 4).foldl (fun T m => addBits B T (p (10 + m)) ((4 + m) * 2 ^ 18)) T
  -- the sponge: the 25 output lanes, the link's lane sums and claim 44
  let T := addFam B T P.r ((List.range 25).map fun l => (p (16 + l), 640 + l))
  let lam := P.kchal.drop 12
  let lamTab := eqTabFrom 1 lam
  let T := addFam B T P.kshift
    (((List.range 25).map fun l => (m2B (p 41) (lamTab.getD l 0), 640 + l)) ++
      (List.range 25).map fun l => (m2B (p 42) (lamTab.getD l 0), 512 + l))
  let T := addCM B T (p 43) P.kshift lam
  let T := addFam B T (P.kshift.take 10) ((List.range 17).map fun l => (m2B (p 44) (lamTab.getD l 0), 2464 + l))
  -- the typed phase
  let T := addRegs B P.ry 16 (p 45) T sflatRegs
  let T := addRegs B P.ry 16 (p 46) T sigmaRegs
  let T := addRegs B P.ry 22 (p 47) T comRegs
  addRegs B P.ry 22 (p 48) T ksRegs

/-- The same claims' terms of general coordinates: the first claim, the tree's columns
`ρ ++ [0] ++ bits(m, 3) ++ [0]`, `m < 8` (one kernel), the sponge's middle state, and the typed
phase's regions that are not slices. -/
def stackGen (B : Bound) (P : Pts) (pw : Array FE2) : List (FE2 × List FE2) :=
  let p := fun i => pw.getD i 0
  let cρ := (List.range 8).foldl (fun a m => a + m2B (p (2 + m)) (B.sufTab.getD (2 * m) 0)) 0
  [genTerm B (p 0) P.z, (m2B cρ (eqPair B.pre P.rho), (P.rho.drop 8).take 9),
      genTerm B (p 15) (P.r ++ P.rm ++ [0, 1])] ++
    regGen B P.ry 16 (p 45) sflatRegs ++ regGen B P.ry 16 (p 46) sigmaRegs ++
    regGen B P.ry 22 (p 47) comRegs ++ regGen B P.ry 22 (p 48) ksRegs

/-! ## The ring claims -/

/-- `(x^t)^(2^k)` at `64 k + t`, with its reversal. -/
def frobS : Array W2 :=
  let row0 : Array UInt64 := (Array.range 64).map fun t => (1 : UInt64) <<< t.toUInt64
  ((List.range 63).foldl (fun (st : Array UInt64 × Array UInt64) _ =>
    let row := st.2.map fkSq
    (st.1 ++ row, row)) (row0, row0)).1.map w2

/-- `Σ_{j<32} (x^t)^(2^(2j))·(x^t)^(2^(2j+1))`, `t < 64`. -/
def frobEta : Array UInt64 :=
  (Array.range 64).map fun t =>
    (List.range 32).foldl (fun (acc : UInt64) j =>
      acc ^^^ fkMul (frobS.getD (128 * j + t) ⟨0, 0⟩).w (frobS.getD (128 * j + 64 + t) ⟨0, 0⟩).w) 0

/-- `X^(2^k)`, `k < 64`. -/
def frobX : Array FE2 :=
  ((List.range 63).foldl (fun (st : Array FE2 × FE2) _ =>
    let y := sqE st.2
    (st.1.push y, y)) (#[mk 0 1], mk 0 1)).1

/-- The coefficients `a_k = coef·c_k·Π_{n bound} (1 + p_n^(2^k) + x_n)` of a ring claim's weight on
the cube, `Σ_k a_k·E(b)^(2^k)`. -/
def ringCoefs (B : Bound) (coef : FE2) (pt f g : List FE2) : Array FE2 :=
  ((ringCoefficientsB f g).foldl (fun (st : Array FE2 × List (FE2 × FE2)) c =>
    (st.1.push (st.2.foldl (fun acc p => m2B acc (1 + p.1 + p.2)) (m2B coef c)),
      st.2.map fun p => (sqE p.1, p.2)))
    (Array.mkEmpty 64, List.zip (pt.take 8) B.pre ++ List.zip (pt.drop 17) B.suf)).1

/-- `Σ_{j<n} (a_{2j} + S[2j+1][t])·(a_{2j+1} + S[2j][t])` with `S = frobS`, in each of the two words
of `a`, unreduced: it is `Σ_k a_k·S[k][t]` and the corrections `xiOf`, `frobEta[t]`. -/
def ringDot (A : Array W4) (t : Nat) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → FE2
  | 0, al, ah, bl, bh => mk (red al ah) (red bl bh)
  | j + 1, al, ah, bl, bh =>
    let s0 := frobS.getD (128 * j + t) ⟨0, 0⟩
    let s1 := frobS.getD (128 * j + 64 + t) ⟨0, 0⟩
    let a0 := A.getD (2 * j) ⟨0, 0, 0, 0⟩
    let a1 := A.getD (2 * j + 1) ⟨0, 0, 0, 0⟩
    ringDot A t j (al ^^^ bmul64 (a0.re ^^^ s1.w) (a1.re ^^^ s0.w)) (ah ^^^ bmul64 (a0.rre ^^^ s1.r) (a1.rre ^^^ s0.r))
      (bl ^^^ bmul64 (a0.im ^^^ s1.w) (a1.im ^^^ s0.w)) (bh ^^^ bmul64 (a0.rim ^^^ s1.r) (a1.rim ^^^ s0.r))

/-- `Σ_{j<n} a_{2j}·a_{2j+1}` in each of the two words. -/
def xiOf (A : Array W4) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → FE2
  | 0, al, ah, bl, bh => mk (red al ah) (red bl bh)
  | j + 1, al, ah, bl, bh =>
    let a0 := A.getD (2 * j) ⟨0, 0, 0, 0⟩
    let a1 := A.getD (2 * j + 1) ⟨0, 0, 0, 0⟩
    xiOf A j (al ^^^ bmul64 a0.re a1.re) (ah ^^^ bmul64 a0.rre a1.rre)
      (bl ^^^ bmul64 a0.im a1.im) (bh ^^^ bmul64 a0.rim a1.rim)

/-- The values at `x^t`, `t < 64`, of `u ↦ Σ_{k<64} a_k·u^(2^k)` on `K`. -/
def linImages (a : Array FE2) : Array FE2 :=
  let A := a.map w4
  let xi := xiOf A 32 0 0 0 0
  (Array.range 64).map fun t =>
    let v := ringDot A t 32 0 0 0 0
    let e := frobEta.getD t 0
    mk (v.re.val ^^^ xi.re.val ^^^ e) (v.im.val ^^^ xi.im.val ^^^ e)

/-- Append the sums of the last `n` entries with `v`. -/
def dblAdd (v : FE2) (base : Nat) : Nat → Nat → Array FE2 → Array FE2
  | 0, _, out => out
  | n + 1, j, out => dblAdd v base n (j + 1) (out.push (out.getD (base + j) 0 + v))

/-- The sums of the images by nibbles: `Σ_{s ∈ v} I[4i + s]` at `16 i + v`, `i < 16`. -/
def nibTab (I : Array FE2) : Array FE2 :=
  (List.range 16).foldl (fun out i =>
    (List.range 4).foldl (fun out s => dblAdd (I.getD (4 * i + s) 0) (16 * i) (2 ^ s) 0 out) (out.push 0))
    (Array.mkEmpty 256)

/-- The linear map's value at `z = zr + zi·X` from the nibble tables of its values at `x^t` and at
`x^t·X`. -/
def ringApply (N1 N2 : Array FE2) (zr zi : UInt64) : Nat → UInt64 → UInt64 → FE2
  | 0, r, i => mk r i
  | n + 1, r, i =>
    let v1 := N1.getD (16 * n + ((zr >>> (4 * n).toUInt64) &&& 15).toNat) 0
    let v2 := N2.getD (16 * n + ((zi >>> (4 * n).toUInt64) &&& 15).toNat) 0
    ringApply N1 N2 zr zi n (r ^^^ v1.re.val ^^^ v2.re.val) (i ^^^ v1.im.val ^^^ v2.im.val)

/-- `coef·(ring weight)(x)` on the cube (`ringOfFB`): `L(E(b))` for the `F₂`-linear map
`L(z) = Σ_k a_k z^(2^k)`, by its values on the basis `x^t`, `x^t·X`. -/
def ringTab (B : Bound) (coef : FE2) (pt f g : List FE2) : Array FE2 :=
  let a := ringCoefs B coef pt f g
  let N1 := nibTab (linImages a)
  let N2 := nibTab (linImages (Array.zipWith m2B a frobX))
  (eqTabFrom 1 ((pt.drop 8).take 9)).map fun z => ringApply N1 N2 z.re.val z.im.val 16 0 0

/-! ## The query columns -/

/-- The roots `W_i(e_i)` and their inverses as words. -/
def rootsW : Array UInt64 := (rootsN.map (·.val)).toArray

def invRootsW : Array UInt64 := (invRootsN.map (·.val)).toArray

/-- `[Ŵ_0(a), …, Ŵ_{n−1}(a)]` by the recurrence (`nwFH`). -/
def nwRec (a : UInt64) (n : Nat) : Array UInt64 :=
  ((List.range n).foldl (fun (st : UInt64 × Array UInt64) i =>
    (fkSq st.1 ^^^ fkMul (rootsW.getD i 0) st.1, st.2.push (fkMul st.1 (invRootsW.getD i 0))))
    (a, Array.mkEmpty n)).2

/-- `Ŵ_i` is `F₂`-linear: `Ŵ_i(v·x^(4j))` for `i < 17`, `j < 5`, `v < 16`, at `16·(5 i + j) + v`. -/
def nwNib : Array UInt64 :=
  let basis : Array (Array UInt64) := (Array.range 20).map fun t => nwRec ((1 : UInt64) <<< t.toUInt64) 17
  (Array.range (17 * 5 * 16)).map fun idx =>
    (List.range 4).foldl (fun (acc : UInt64) s =>
      if (idx % 16).testBit s then acc ^^^ (basis.getD (4 * (idx / 16 % 5) + s) #[]).getD (idx / 80) 0
      else acc) 0

/-- `[Ŵ_0(p), …, Ŵ_{n−1}(p)]` at the position `p`: by nibbles of `p` when `p < 2^20`, `n ≤ 17`. -/
def nwW (p n : Nat) : Array UInt64 :=
  if p < 1048576 ∧ n ≤ 17 then
    let q := p.toUInt64
    let n0 := (q &&& 15).toNat
    let n1 := ((q >>> 4) &&& 15).toNat
    let n2 := ((q >>> 8) &&& 15).toNat
    let n3 := ((q >>> 12) &&& 15).toNat
    let n4 := ((q >>> 16) &&& 15).toNat
    (Array.range n).map fun i =>
      nwNib.getD (80 * i + n0) 0 ^^^ nwNib.getD (80 * i + 16 + n1) 0 ^^^ nwNib.getD (80 * i + 32 + n2) 0 ^^^
        nwNib.getD (80 * i + 48 + n3) 0 ^^^ nwNib.getD (80 * i + 64 + n4) 0
  else nwRec p.toUInt64 n

/-- The columns' factors: per column 32 words `L` (the products of `Ŵ_o … Ŵ_{o+4}`) and 16 scalars
`H` (the coefficient times the products of `Ŵ_{o+5} … Ŵ_{o+8}`), with their reversals. -/
structure Cols where
  L : Array W2
  H : Array W4

/-- Append the products of the `n` entries from `base` with `w`. -/
def dblL (w rw : UInt64) (base : Nat) : Nat → Nat → Array W2 → Array W2
  | 0, _, out => out
  | n + 1, j, out =>
    let a := out.getD (base + j) ⟨0, 0⟩
    dblL w rw base n (j + 1) (out.push (w2 (red (bmul64 a.w w) (bmul64 a.r rw))))

def dblH (w rw : UInt64) (base : Nat) : Nat → Nat → Array W4 → Array W4
  | 0, _, out => out
  | n + 1, j, out =>
    let a := out.getD (base + j) ⟨0, 0, 0, 0⟩
    let re := red (bmul64 a.re w) (bmul64 a.rre rw)
    let im := red (bmul64 a.im w) (bmul64 a.rim rw)
    dblH w rw base n (j + 1) (out.push ⟨re, im, rev64 re, rev64 im⟩)

/-- `c·Π_i ((1 + a_i) + a_i·W_i)` over the bound variables `a`. -/
def boundCoef (W : Array UInt64) : List FE2 → Nat → FE2 → FE2
  | [], _, acc => acc
  | a :: as, i, acc =>
    let w1 := W.getD i 0 ^^^ 1
    let rw1 := rev64 w1
    boundCoef W as (i + 1) (m2B acc (mk (fkMulK a.re.val w1 rw1 ^^^ 1) (fkMulK a.im.val w1 rw1)))

/-- A column: its position, `[Ŵ_0(p), …]`, and its coefficient with the bound variables' factors. -/
structure Col where
  p : Nat
  W : Array UInt64
  c : FE2

/-- A level's columns `λ^(k+2)·col(Ŵ(p_k), (a, b))` (`psum`): `o` variables are bound to `a`. -/
def colsOf (o : Nat) (a : List FE2) (lam : FE2) (ps : List Nat) : List Col :=
  (ps.foldl (fun (st : List Col × FE2) p =>
    let W := nwW p (o + 9)
    (⟨p, W, boundCoef W a 0 st.2⟩ :: st.1, m2B st.2 lam)) ([], m2B lam lam)).1

/-- `a·w` for `w` in `K`. -/
@[inline] def mulKW (a : FE2) (w rw : UInt64) : FE2 := mk (fkMulK a.re.val w rw) (fkMulK a.im.val w rw)

/-- The table `Σ c·Π_{i<m} Ŵ_{o+i}(p)^{b_i}` of columns whose positions agree from bit `o + m` up, by
the bits of `p` from the top: `Ŵ_{o+m−1}` is one value `w` on the columns with bit `o + m − 1` clear
and `w + 1` on the others, so the two halves are `A₀ + A₁` and `w·(A₀ + A₁) + A₁` for the two
groups' tables on `m − 1` variables. One product an entry and group, and a group is shared by all
its columns. -/
def colTree (o : Nat) : Nat → List Col → Array FE2
  | 0, cs => #[cs.foldl (fun a x => a + x.c) 0]
  | m + 1, cs =>
    match cs.partition (fun x => !x.p.testBit (o + m)) with
    | (x :: s0, []) =>
      let A := colTree o m (x :: s0)
      let w := x.W.getD (o + m) 0
      A ++ A.map (mulKW · w (rev64 w))
    | ([], y :: s1) =>
      let A := colTree o m (y :: s1)
      let w := y.W.getD (o + m) 0
      A ++ A.map (mulKW · w (rev64 w))
    | (x :: s0, y :: s1) =>
      let A1 := colTree o m (y :: s1)
      let S := Array.zipWith (· + ·) (colTree o m (x :: s0)) A1
      let w := x.W.getD (o + m) 0
      S ++ Array.zipWith (fun s a => mulKW s w (rev64 w) + a) S A1
    | ([], []) => Array.replicate (2 ^ (m + 1)) 0

/-- The sum of the tables' entries `e`. -/
def sumAt (e : Nat) : List (Array FE2) → UInt64 → UInt64 → FE2
  | [], r, i => mk r i
  | A :: rest, r, i =>
    let v := A.getD e 0
    sumAt e rest (r ^^^ v.re.val) (i ^^^ v.im.val)

/-- The columns' table on the cube, for positions below `2^h`: the columns are grouped by the bits
of `p` from `o + 9` up, a group `β` has the tables `A₀`, `A₁` on eight variables (`colTree`), and
`Ŵ_{o+8}` is `F₂`-linear in those bits, `w_β = Σ_{t ∈ β} ω_t`, so the upper half
`Σ_β (w_β·(A₀ + A₁) + A₁)` is `Σ_t ω_t·Σ_{β ∋ t} (A₀ + A₁)` and `Σ_β A₁`: a product an entry and bit. -/
def colsTop (o h : Nat) (cs : List Col) : Array FE2 :=
  let parts := ((cs.map fun x => x.p / 2 ^ (o + 9)).eraseDups).map fun key =>
    match (cs.filter fun x => x.p / 2 ^ (o + 9) == key).partition (fun x => !x.p.testBit (o + 8)) with
    | (s0, s1) =>
      let A1 := colTree o 8 s1
      (key, Array.zipWith (· + ·) (colTree o 8 s0) A1, A1)
  let Ss := parts.map (·.2.1)
  let A1s := parts.map (·.2.2)
  let ts := (List.range (h - (o + 9))).map fun t =>
    let ω := nwNib.getD (80 * (o + 8) + 16 * ((o + 9 + t) / 4) + 2 ^ ((o + 9 + t) % 4)) 0
    (ω, rev64 ω, (parts.filter fun q => q.1.testBit t).map (·.2.1))
  ((Array.range 256).map fun e => sumAt e Ss 0 0) ++
    (Array.range 256).map fun e =>
      ts.foldl (fun acc t => acc + mulKW (sumAt e t.2.2 0 0) t.1 t.2.1) (sumAt e A1s 0 0)

/-- A column's factors appended. -/
def pushCol (o : Nat) (C : Cols) (x : Col) : Cols :=
  let L := (List.range 5).foldl (fun (L : Array W2) i =>
    let w := x.W.getD (o + i) 0
    dblL w (rev64 w) (L.size - 2 ^ i) (2 ^ i) 0 L) (C.L.push (w2 1))
  let H := (List.range 4).foldl (fun (H : Array W4) i =>
    let w := x.W.getD (o + 5 + i) 0
    dblH w (rev64 w) (H.size - 2 ^ i) (2 ^ i) 0 H) (C.H.push (w4 x.c))
  ⟨L, H⟩

/-- `Σ_{j<n} (L_{2j}[lo] + H_{2j+1}[hi])·(L_{2j+1}[lo] + H_{2j}[hi])` in each of the two words of `H`,
unreduced: it is `Σ_k L_k[lo]·H_k[hi]` and the corrections `colXi[lo]`, `colEta[hi]`. A column
that is not there counts as zero. -/
def colDot (L : Array W2) (H : Array W4) (lo hi : Nat) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → FE2
  | 0, al, ah, bl, bh => mk (red al ah) (red bl bh)
  | j + 1, al, ah, bl, bh =>
    let a := L.getD (64 * j + lo) ⟨0, 0⟩
    let b := L.getD (64 * j + 32 + lo) ⟨0, 0⟩
    let c := H.getD (32 * j + hi) ⟨0, 0, 0, 0⟩
    let d := H.getD (32 * j + 16 + hi) ⟨0, 0, 0, 0⟩
    colDot L H lo hi j (al ^^^ bmul64 (a.w ^^^ d.re) (b.w ^^^ c.re)) (ah ^^^ bmul64 (a.r ^^^ d.rre) (b.r ^^^ c.rre))
      (bl ^^^ bmul64 (a.w ^^^ d.im) (b.w ^^^ c.im)) (bh ^^^ bmul64 (a.r ^^^ d.rim) (b.r ^^^ c.rim))

/-- `Σ_{j<n} L_{2j}[lo]·L_{2j+1}[lo]`. -/
def colXi (L : Array W2) (lo : Nat) : Nat → UInt64 → UInt64 → UInt64
  | 0, al, ah => red al ah
  | j + 1, al, ah =>
    let a := L.getD (64 * j + lo) ⟨0, 0⟩
    let b := L.getD (64 * j + 32 + lo) ⟨0, 0⟩
    colXi L lo j (al ^^^ bmul64 a.w b.w) (ah ^^^ bmul64 a.r b.r)

/-- `Σ_{j<n} H_{2j}[hi]·H_{2j+1}[hi]` in each of the two words. -/
def colEta (H : Array W4) (hi : Nat) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → FE2
  | 0, al, ah, bl, bh => mk (red al ah) (red bl bh)
  | j + 1, al, ah, bl, bh =>
    let c := H.getD (32 * j + hi) ⟨0, 0, 0, 0⟩
    let d := H.getD (32 * j + 16 + hi) ⟨0, 0, 0, 0⟩
    colEta H hi j (al ^^^ bmul64 c.re d.re) (ah ^^^ bmul64 c.rre d.rre)
      (bl ^^^ bmul64 c.im d.im) (bh ^^^ bmul64 c.rim d.rim)

/-- The columns' table by pairs. -/
def colsPairs (o : Nat) (cs : List Col) : Array FE2 :=
  let C := cs.foldl (pushCol o) ⟨#[], #[]⟩
  let n := (C.L.size / 32 + 1) / 2
  let xi : Array UInt64 := (Array.range 32).map fun lo => colXi C.L lo n 0 0
  let eta : Array FE2 := (Array.range 16).map fun hi => colEta C.H hi n 0 0 0 0
  (Array.range 512).map fun b =>
    let v := colDot C.L C.H (b % 32) (b / 32) n 0 0 0 0
    let x := xi.getD (b % 32) 0
    let e := eta.getD (b / 32) 0
    mk (v.re.val ^^^ x ^^^ e.re.val) (v.im.val ^^^ x ^^^ e.im.val)

/-! ## The weight -/

/-- The bound variables: `x_0 … x_7 = α¹ ++ α²`, `x_17 … x_21 = α⁰`. -/
def boundOf (c : Ctx) : Bound :=
  ⟨c.l1.alphas ++ c.a2, c.l0.alphas, eqTabFrom 1 c.l0.alphas⟩

/-- The tree's slice claim's point `(e_0 … e_3, q_0 … q_12, e_4 … e_7, 0)`. -/
def ringPt1 (P : Pts) : List FE2 := P.e.take 4 ++ P.q.take 13 ++ P.e.drop 4 ++ [0]

/-- The sponge's slice claim's point `(pk_0 … pk_11, es, 0, 1)`. -/
def ringPt2 (P : Pts) : List FE2 := P.pk.take 12 ++ P.es ++ [0, 1]

/-- The `eq` terms of the two glues. -/
def glueGen (c : Ctx) : List (FE2 × List FE2) :=
  let B := boundOf c
  [(m2B c.l0.lam (eqPair B.pre c.l0.zv), (c.l0.zv.drop 8).take 9),
    (m2B c.l1.lam (eqPair c.a2 c.l1.zv), (c.l1.zv.drop 4).take 9)]

/-- The columns of level 0's glue: the positions are below `2^20`, eight variables are bound. -/
def cols0 (c : Ctx) : List Col := colsOf 8 (boundOf c).pre c.l0.lam c.l0.ps

/-- The columns of level 1's glue: positions below `2^18`, four variables bound. -/
def cols1 (c : Ctx) : List Col := colsOf 4 c.a2 c.l1.lam c.l1.ps

/-- The glued weight `Φ` on the cube. -/
def phiTab (c : Ctx) : Array FE2 :=
  let B := boundOf c
  let P := c.pts
  let lam := P.ring.getD 32 0
  let pw := ((List.range 48).foldl (fun (st : Array FE2 × FE2) _ =>
    let n := m2B st.2 lam
    (st.1.push n, n)) (#[1], 1)).1
  let T := stackTab B P pw
  let T := Array.zipWith (· + ·) T (genTab (stackGen B P pw ++ glueGen c))
  let T := Array.zipWith (· + ·) T (ringTab B (pw.getD 1 0) (ringPt1 P) (P.ring.take 8) ((P.ring.drop 8).take 8))
  let T := Array.zipWith (· + ·) T
    (ringTab B (pw.getD 14 0) (ringPt2 P) ((P.ring.drop 16).take 8) ((P.ring.drop 24).take 8))
  let T := Array.zipWith (· + ·) T (colsTop 8 20 (cols0 c))
  Array.zipWith (· + ·) T (colsPairs 4 (cols1 c))

/-! ## The table sumcheck -/

/-- A round's `c₀ = Σ T[2m]·M[2m]` and `c₂ = Σ (T[2m] + T[2m+1])·(M[2m] + M[2m+1])`, `m < n`. -/
def roundGo (T M : Array FE2) : Nat → FE2 → FE2 → FE2 × FE2
  | 0, c0, c2 => (c0, c2)
  | m + 1, c0, c2 =>
    let t0 := T.getD (2 * m) 0
    let m0 := M.getD (2 * m) 0
    roundGo T M m (c0 + m2B t0 m0) (c2 + m2B (t0 + T.getD (2 * m + 1) 0) (m0 + M.getD (2 * m + 1) 0))

def roundOf (T M : Array FE2) : FE2 × FE2 := roundGo T M (T.size / 2) 0 0

/-- Bind the first variable to `v`. -/
def foldTab (T : Array FE2) (v : FE2) : Array FE2 :=
  (Array.range (T.size / 2)).map fun m =>
    let t0 := T.getD (2 * m) 0
    t0 + m2B v (t0 + T.getD (2 * m + 1) 0)

/-! ## The advice -/

/-- The state between calls: the rounds served, the weight's and the message's tables with the
rounds' variables bound. -/
structure St where
  round : Nat
  T : Array FE2
  M : Array FE2

def init : St := ⟨0, #[], #[]⟩

/-- Call `j` (0-based) is made when the fast driver stands in front of tail round `j`. `view` is
what the decision sees (`DriverFast.view`: the front as filled so far, then the opened rows), `acc`
is `DriverFast.fastAcc` at that moment (newest first: for `j = 0` its head is the `.rows 2 …` entry
of `open 2`; for `j > 0` it starts with round `j − 1`'s challenge). Returns the new state and the
32 bytes of round `j` (`c₀` then `c₂`); no bytes on any failure. -/
def advise (st : St) (view : ByteArray) (acc : List NV) : St × ByteArray :=
  let next : Option (Array FE2 × Array FE2) :=
    if st.round = 0 then
      match readCtx view acc.reverse with
      | some (c, []) => some (phiTab c, (c.s.take 512).toArray)
      | _ => none
    else
      match acc with
      | .draw a :: _ => some (foldTab st.T (fe2OfAns a), foldTab st.M (fe2OfAns a))
      | _ => none
  match next with
  | some (T, M) =>
    if 2 ≤ T.size ∧ T.size = M.size then
      let cc := roundOf T M
      (⟨st.round + 1, T, M⟩, bytes16 cc.1 ++ bytes16 cc.2)
    else (⟨st.round + 1, #[], #[]⟩, ByteArray.empty)
  | none => (⟨st.round + 1, #[], #[]⟩, ByteArray.empty)

end TailAdvice
