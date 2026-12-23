-- 2-level `(7+4) × (6+5)` checked structural interning for `l = 11` gather kinds (`GK`),
-- replacing `GK.valW8`/`GK.valWUnit` on `phiPlainTable6.gk[0]` and `phiEven6` with shared kernels
-- across `Plain`, `Even`, `Odd`, and `Diag`. Built and verified once at untimed CAF startup via
-- `List.mergeSort_perm` (zero kernel reduction on entries, standard axioms only).
import Lvm6VPhiDiag
import Lvm6VNine

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## Data structures and startup check -/

/-- One entry `(coef, j, w)` inside an `11 × 11` gather group (`j < 2048`, `w < 2048`). -/
abbrev GEnt := FE2 × ℕ × ℕ

/-- Default zero `GatherFactor` for out-of-bounds fallback in `Array.getD`. -/
def defaultGF : GatherFactor := ⟨0, 0, 0, 0, 0, 0⟩

/-- Total order on `GEnt` used to canonicalize per-group multisets via `List.mergeSort`. -/
def entLe (a b : GEnt) : Bool :=
  decide (a.2.1 < b.2.1) || (a.2.1 == b.2.1 && (decide (a.2.2 < b.2.2) || (a.2.2 == b.2.2 &&
    (decide (a.1.re.val < b.1.re.val) || (a.1.re.val == b.1.re.val && decide (a.1.im.val ≤ b.1.im.val))))))

/-- One deduplicated `7 × 6` (`128 × 64`) low-tile pattern (`loIdx = xl * 64 + yl < 8192`):
`unitIdx` holds `c = 1` entries (pure XORs, zero multiplications); `coeffGrps` groups non-unit
entries by identical coefficient `c`. -/
structure LoPat2L where
  unitIdx : Array ℕ
  coeffGrps : Array (FE2 × Array ℕ)
  deriving Inhabited

/-- Every packed low index fits `< 8192`. -/
def LoPat2L.okB (p : LoPat2L) : Bool :=
  p.unitIdx.all (fun idx => decide (idx < 8192)) &&
    p.coeffGrps.all (fun cg => cg.2.all (fun idx => decide (idx < 8192)))

/-- Expanded `(coef, loIdx)` entries of a low-tile pattern. -/
def LoPat2L.ents (p : LoPat2L) : List (FE2 × ℕ) :=
  p.unitIdx.toList.map (fun idx => (1, idx)) ++
    p.coeffGrps.toList.flatMap fun cg => cg.2.toList.map (fun idx => (cg.1, idx))

/-- The low nine bits select the middle tile. The remaining bits identify the shared low pattern.
The startup multiset check uses these same decoders. -/
@[inline] def midIndex2L (word : Nat) : Nat := word &&& 511
@[inline] def patIndex2L (word : Nat) : Nat := word >>> 9

/-- Four 14-bit slots per immediate word. Slot 8192 pads the last word. -/
@[inline] def lowSlot (a shift : USize) : USize := (a >>> shift) % 16384

private theorem lowSlot_lt (a shift : USize) : (lowSlot a shift).toNat < 16384 := by
  simp [lowSlot, USize.toNat_mod, Nat.mod_lt]

structure UnitRanges where
  words : Array Nat
  ends : Array Nat
  coefficients : Array (Array (FE2 × Array Nat))
  deriving Inhabited

def packUnitRanges (ps : Array LoPat2L) : UnitRanges := Id.run do
  let mut words := #[]
  let mut ends := #[0]
  let mut coefficients := #[]
  let mut weighted := false
  for p in ps do
    for block in [0:(p.unitIdx.size + 3) / 4] do
      let i := 4 * block
      let slot := fun j => p.unitIdx.getD (i + j) 8192
      words := words.push (slot 0 ||| (slot 1 <<< 14) ||| (slot 2 <<< 28) ||| (slot 3 <<< 42))
    ends := ends.push words.size
    coefficients := coefficients.push p.coeffGrps
    weighted := weighted || !p.coeffGrps.isEmpty
  return ⟨words, ends, if weighted then coefficients else #[]⟩

private def slotList (x : USize) : List Nat := if x.toNat < 8192 then [x.toNat] else []

private def wordList (n : Nat) : List Nat :=
  let v := n.toUSize
  slotList (lowSlot v 0) ++ slotList (lowSlot v 14) ++
    slotList (lowSlot v 28) ++ slotList (lowSlot v 42)

private def rangeIndices (r : UnitRanges) (i : Nat) : List Nat :=
  ((r.words.extract (r.ends.getD i 0) (r.ends.getD (i+1) 0)).toList).flatMap wordList

def validUnitRanges (ps : Array LoPat2L) (r : UnitRanges) : Bool :=
  (List.range ps.size).all fun i =>
    decide (rangeIndices r i = (ps.getD i default).unitIdx.toList) &&
      decide (r.coefficients.getD i #[] = (ps.getD i default).coeffGrps)

/-- A 2-level `(7+4) × (6+5)` plan for a `GK` with `l = 11`:
`loPats` stores unique `7 × 6` patterns; `grpMid[h]` lists `(midIdx < 512, patId)` for group `h`. -/
structure GK2L where
  loPats : Array LoPat2L
  grpMid : Array (Array ℕ)
  unitRanges : UnitRanges
  deriving Inhabited

/-- The `(coef, j, w)` entries of `GK` group `h`. -/
def gkGroupEnts (g : GK) (h : ℕ) : List GEnt :=
  (rg g.go h).flatMap fun c => (rg g.co c).map fun t => (g.coef t, g.lj.getD t 0, g.cw.getD c 0)

/-- The `(coef, j, w)` entries reconstructed from a group's `(midIdx, patId)` list. -/
def groupPlanEnts (plan : GK2L) (ms : Array ℕ) : List GEnt :=
  ms.toList.flatMap fun m =>
    (plan.loPats.getD (patIndex2L m) default).ents.map fun e =>
      (e.1, e.2 / 64 + 128 * ((midIndex2L m) / 32), e.2 % 64 + 64 * ((midIndex2L m) % 32))

/-- Startup check for one group `h`: bounds and exact multiset agreement via `List.mergeSort`. -/
def groupOk2L (g : GK) (plan : GK2L) (h : ℕ) : Bool :=
  let ms := plan.grpMid.getD h #[]
  ms.all (fun m => decide ((midIndex2L m) < 512) && decide ((patIndex2L m) < plan.loPats.size)) &&
    decide ((groupPlanEnts plan ms).mergeSort entLe = (gkGroupEnts g h).mergeSort entLe)

/-- Startup check for a `GK2L` plan against `g`. -/
def gk2lOk (g : GK) (plan : GK2L) : Bool :=
  plan.loPats.all LoPat2L.okB &&
    (plan.grpMid.size == g.gh.size) &&
    g.rows.all (fun r => decide (r.2.2.2 ≤ g.gh.size)) &&
    (List.range g.gh.size).all (groupOk2L g plan) && validUnitRanges plan.loPats plan.unitRanges

/-! ## Untrusted startup builder (`Id.run`, O(N) via `Std.HashMap`) -/

/-- Canonical injective key for interning a `LoPat2L` in `Std.HashMap`. -/
private def loPatKey (units : Array ℕ) (cgs : Array (FE2 × Array ℕ)) : List UInt64 := Id.run do
  let mut ks : Array UInt64 := Array.mkEmpty (2 + units.size + 3 * cgs.size)
  ks := ks.push units.size.toUInt64
  for u in units do
    ks := ks.push u.toUInt64
  ks := ks.push cgs.size.toUInt64
  for cg in cgs do
    ks := ks.push cg.1.re.val
    ks := ks.push cg.1.im.val
    ks := ks.push cg.2.size.toUInt64
    for idx in cg.2 do
      ks := ks.push idx.toUInt64
  return ks.toList

/-- Build a 2-level `(7+4) × (6+5)` plan for a `GK` with `l = 11` once at startup. -/
def buildGK2L (g : GK) : GK2L := Id.run do
  let mut loPats : Array LoPat2L := #[]
  let mut patMap : Std.HashMap (List UInt64) ℕ := {}
  let ng := g.gh.size
  let mut grpMid : Array (Array ℕ) := Array.mkEmpty ng
  for h in [0:ng] do
    let c0 := g.go.getD h 0
    let c1 := g.go.getD (h + 1) 0
    let mut byMid : Std.HashMap ℕ (Array (FE2 × ℕ)) := {}
    let mut mids : Array ℕ := #[]
    for c in [c0:c1] do
      let w := g.cw.getD c 0
      let ym := w / 64
      let yl := w % 64
      let t0 := g.co.getD c 0
      let t1 := g.co.getD (c + 1) 0
      for t in [t0:t1] do
        let j := g.lj.getD t 0
        let xm := j / 128
        let xl := j % 128
        let midIdx := xm * 32 + ym
        let loIdx := xl * 64 + yl
        let coef := g.coef t
        match byMid.get? midIdx with
        | some arr => byMid := byMid.insert midIdx (arr.push (coef, loIdx))
        | none =>
          mids := mids.push midIdx
          byMid := byMid.insert midIdx #[(coef, loIdx)]
    let sortedMids := mids.qsort fun a b => decide (a < b)
    let mut midArr : Array ℕ := Array.mkEmpty sortedMids.size
    for midIdx in sortedMids do
      let items := byMid.getD midIdx #[]
      let mut units : Array ℕ := #[]
      let mut byC : Std.HashMap (UInt64 × UInt64) (Array ℕ) := {}
      let mut ckeys : Array (UInt64 × UInt64) := #[]
      for item in items do
        let c := item.1
        let loIdx := item.2
        if c.re.val == 1 && c.im.val == 0 then
          units := units.push loIdx
        else
          let ck := (c.re.val, c.im.val)
          match byC.get? ck with
          | some arr => byC := byC.insert ck (arr.push loIdx)
          | none =>
            ckeys := ckeys.push ck
            byC := byC.insert ck #[loIdx]
      let sUnits := units.qsort fun a b => decide (a < b)
      let sKeys := ckeys.qsort fun a b => decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))
      let mut cgs : Array (FE2 × Array ℕ) := Array.mkEmpty sKeys.size
      for ck in sKeys do
        let idxs := (byC.getD ck #[]).qsort fun a b => decide (a < b)
        cgs := cgs.push (⟨⟨ck.1⟩, ⟨ck.2⟩⟩, idxs)
      let key := loPatKey sUnits cgs
      let patId ← match patMap.get? key with
        | some pid => pure pid
        | none =>
          let pid := loPats.size
          loPats := loPats.push ⟨sUnits, cgs⟩
          patMap := patMap.insert key pid
          pure pid
      midArr := midArr.push ((patId <<< 9) + midIdx)
    grpMid := grpMid.push midArr
  return ⟨loPats, grpMid, packUnitRanges loPats⟩

/-! ## Fast unreduced evaluator and soundness proofs -/

/-- Sum `wLo[idxs[i]]` for `i < idxs.size` in unboxed `UInt64` XOR registers. -/
@[specialize] def sumXorIdx (wLo : Array FE2) (idxs : Array ℕ) (i : ℕ) (r im : UInt64) : FE2 :=
  if h : i < idxs.size then
    let v := wLo.getD idxs[i] 0
    sumXorIdx wLo idxs (i + 1) (r ^^^ v.re.val) (im ^^^ v.im.val)
  else ⟨⟨r⟩, ⟨im⟩⟩
termination_by idxs.size - i

private theorem sumXorIdx_go (wLo : Array FE2) (idxs : Array ℕ) :
    ∀ (d i : ℕ) (r im : UInt64), idxs.size - i = d →
      sumXorIdx wLo idxs i r im = ⟨⟨r⟩, ⟨im⟩⟩ + ((idxs.toList.drop i).map fun idx => wLo.getD idx 0).sum
  | 0, i, r, im, hd => by
    rw [sumXorIdx, dif_neg (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    simp
  | d + 1, i, r, im, hd => by
    have hi : i < idxs.size := by omega
    rw [sumXorIdx, dif_pos hi, sumXorIdx_go wLo idxs d (i + 1) _ _ (by omega)]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [Array.getElem_toList, List.map_cons, List.sum_cons]
    rw [show (⟨⟨r ^^^ (wLo.getD idxs[i] 0).re.val⟩, ⟨im ^^^ (wLo.getD idxs[i] 0).im.val⟩⟩ : FE2) =
      ⟨⟨r⟩, ⟨im⟩⟩ + wLo.getD idxs[i] 0 from rfl, add_assoc]

theorem sumXorIdx_eq (wLo : Array FE2) (idxs : Array ℕ) :
    sumXorIdx wLo idxs 0 0 0 = (idxs.toList.map fun idx => wLo.getD idx 0).sum := by
  rw [sumXorIdx_go wLo idxs _ 0 0 0 rfl, List.drop_zero, fe2_zero_mk, zero_add]

/-! ## Specialized low-table products

Single-index groups can borrow the table value directly. For a base-field coefficient,
defer the common reduction until the whole group has been accumulated. -/

@[inline] private def groupValue (w : Array FE2) (idx : Array ℕ) : FE2 :=
  if h : idx.size = 1 then w.getD idx[0] 0 else sumXorIdx w idx 0 0 0

private theorem groupValue_eq (w : Array FE2) (idx : Array ℕ) :
    groupValue w idx = sumXorIdx w idx 0 0 0 := by
  unfold groupValue
  split
  · rename_i h
    rw [sumXorIdx, dif_pos (by omega), sumXorIdx, dif_neg (by omega)]
    simp
  · rfl

@[inline] private def scalarLow (c : UInt64) (s : FE2) : U6 :=
  let x := s.re.val
  let y := s.im.val
  let cr := rev64 c
  let xr := rev64 x
  let yr := rev64 y
  ⟨Nine.fast c x, 0, Nine.fast c (x ^^^ y), Nine.fast cr xr, 0, Nine.fast cr (xr ^^^ yr)⟩

private theorem scalarLow_eq (c : UInt64) (s : FE2) :
    scalarLow c s = m2U ⟨⟨c⟩, ⟨0⟩⟩ s := by
  have hb (x : UInt64) : bmul64 0 x = 0 := by simp [bmul64]
  simp only [scalarLow, m2U, Nine.fast_eq, rev64_zero, hb, UInt64.xor_zero]

@[inline] private def applyLowCoeff (c s : FE2) : U6 :=
  if c.im.val = 0 then scalarLow c.re.val s
  else if c.re.val = 0 ∧ c.im.val = 1 then U6.ofE (cmulK c s)
  else m2U c s

private theorem fin_applyLowCoeff (c s : FE2) : (applyLowCoeff c s).fin = c * s := by
  obtain ⟨⟨x⟩, ⟨y⟩⟩ := c
  simp only [applyLowCoeff]
  split
  · rename_i h
    subst y
    rw [scalarLow_eq, fin_m2U_eq]
  · split
    · rw [fin_ofE, cmulK_eq]
    · rw [fin_m2U_eq]

@[inline] private def gatherNine (a b : GatherFactor) : U6 :=
  ⟨Nine.fast a.re b.re, Nine.fast a.im b.im, Nine.fast a.mix b.mix,
    Nine.fast a.reversedRe b.reversedRe, Nine.fast a.reversedIm b.reversedIm,
    Nine.fast a.reversedMix b.reversedMix⟩

private theorem gatherNine_eq (a b : FE2) :
    gatherNine (prepareGatherFactor a) (prepareGatherFactor b) = m2U a b := by
  simp only [gatherNine, Nine.fast_eq]
  rfl

/-- Evaluate one `LoPat2L`: unit entries are pure XORs; non-unit groups accumulate in `U6`. -/
@[inline] def evalLoPat (wLo : Array FE2) (p : LoPat2L) : FE2 :=
  let u0 := sumXorIdx wLo p.unitIdx 0 0 0
  if p.coeffGrps.size = 0 then u0
  else
    u0 + sumArrU p.coeffGrps fun cg =>
      let s := groupValue wLo cg.2
      applyLowCoeff cg.1 s

theorem evalLoPat_eq (wLo : Array FE2) (p : LoPat2L) :
    evalLoPat wLo p = (p.ents.map fun e => e.1 * wLo.getD e.2 0).sum := by
  unfold evalLoPat LoPat2L.ents
  dsimp only
  rw [List.map_append, List.sum_append, List.map_map, sumXorIdx_eq]
  have hunit : (p.unitIdx.toList.map fun idx => wLo.getD idx 0).sum =
      (p.unitIdx.toList.map ((fun e : FE2 × ℕ => e.1 * wLo.getD e.2 0) ∘ fun idx => (1, idx))).sum := by
    refine congrArg List.sum (List.map_congr_left fun idx _ => ?_)
    simp
  rw [hunit]
  split
  · rename_i h0
    have hl : p.coeffGrps.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h0)
    simp [hl]
  · congr 1
    rw [sumArrU_eq, sum_map_flatMap]
    congr 1
    refine List.map_congr_left fun cg _ => ?_
    rw [List.map_map]
    have hmul : (cg.2.toList.map ((fun e : FE2 × ℕ => e.1 * wLo.getD e.2 0) ∘ fun idx => (cg.1, idx))).sum =
        cg.1 * (cg.2.toList.map fun idx => wLo.getD idx 0).sum := by
      rw [← List.sum_map_mul_left]
      rfl
    rw [hmul, ← sumXorIdx_eq, groupValue_eq, fin_applyLowCoeff]

namespace Prepared
open Lvm

/-- Components of a word shared across the nine low products. -/
structure Parts where
  x0 : UInt64
  x1 : UInt64
  x01 : UInt64
  x2 : UInt64
  x3 : UInt64
  x23 : UInt64
  x02 : UInt64
  x13 : UInt64
  allFour : UInt64

@[inline] def splitParts (x : UInt64) : Parts :=
  let x0 := Nine.lane x
  let x1 := Nine.lane (x >>> 1)
  let x2 := Nine.lane (x >>> 2)
  let x3 := Nine.lane (x >>> 2 >>> 1)
  ⟨x0, x1, x0 ^^^ x1, x2, x3, x2 ^^^ x3, x0 ^^^ x2, x1 ^^^ x3, (x0 ^^^ x2) ^^^ (x1 ^^^ x3)⟩

@[inline] def product (a b : Parts) : UInt64 :=
  Nine.pack (a.x0 * b.x0) (a.x1 * b.x1) (a.x01 * b.x01)
    (a.x2 * b.x2) (a.x3 * b.x3) (a.x23 * b.x23)
    (a.x02 * b.x02) (a.x13 * b.x13) (a.allFour * b.allFour)

theorem product_eq (x y : UInt64) : product (splitParts x) (splitParts y) = Nine.fast x y := rfl

structure WordParts where
  re : Parts
  im : Parts
  mix : Parts
  rr : Parts
  ri : Parts
  rm : Parts

def prepare (v : GatherFactor) : WordParts :=
  ⟨splitParts v.re, splitParts v.im, splitParts v.mix,
    splitParts v.reversedRe, splitParts v.reversedIm, splitParts v.reversedMix⟩

@[inline] def gather (a b : WordParts) : U6 :=
  ⟨product a.re b.re, product a.im b.im, product a.mix b.mix,
    product a.rr b.rr, product a.ri b.ri, product a.rm b.rm⟩

theorem gather_eq (x y : FE2) :
    gather (prepare (prepareGatherFactor x)) (prepare (prepareGatherFactor y)) = m2U x y := by
  simp only [gather,prepare,product_eq,Nine.fast_eq]
  rfl

def table (xlp : Array GatherFactor) (ylo6 : Array FE2) :=
  let xs := Array.ofFn (n := 128) fun i => prepare (xlp.getD i.val defaultGF)
  let ys := Array.ofFn (n := 64) fun i => prepare (prepareGatherFactor (ylo6.getD i.val 0))
  -- Fill the packed-slot lookup table directly. The upper half maps padding to zero.
  Vector.ofFn (n := 16384) fun i =>
    if h : i.val < 8192 then
      (gather (xs[(i.val / 64)]'(by simp [xs]; omega)) (ys[i.val % 64]'(by simp [ys]; omega))).fin
    else 0

theorem table_getD (xlo ylo : Array FE2) {i : Nat} (hi : i < 8192) :
    (table (prepareGather 128 (fun j => xlo.getD j 0)) ylo).toArray.getD i 0 = xlo.getD (i/64) 0 * ylo.getD (i%64) 0 := by
  have hx : i / 64 < 128 := by omega
  have hi' : i < 16384 := by omega
  simp [table,Vector.ofFn,prepareGather,Array.getD_eq_getD_getElem?,hi,hi',hx,gather_eq,fin_m2U_eq]

end Prepared

/-- The prepared outer product used by both circuit evaluators. -/
def mkWLo := Prepared.table

theorem mkWLo_getD (xlo7 ylo6 : Array FE2) {p : ℕ} (hp : p < 8192) :
    (mkWLo (prepareGather 128 (fun i => xlo7.getD i 0)) ylo6).toArray.getD p 0 =
      xlo7.getD (p / 64) 0 * ylo6.getD (p % 64) 0 := Prepared.table_getD _ _ hp

/-- Build the `16 × 32` mid outer-product table `wMidP[xm * 32 + ym] = prepareGatherFactor (xmid4[xm] * ymid5[ym])`. -/
def mkWMidP (xmid4 ymid5 : Array FE2) : Array GatherFactor :=
  Array.ofFn (n := 512) fun q =>
    prepareGatherFactor (mulE (xmid4.getD (q.val / 32) 0) (ymid5.getD (q.val % 32) 0))

theorem mkWMidP_getD (xmid4 ymid5 : Array FE2) {q : ℕ} (hq : q < 512) :
    (mkWMidP xmid4 ymid5).getD q defaultGF =
      prepareGatherFactor (xmid4.getD (q / 32) 0 * ymid5.getD (q % 32) 0) := by
  have hsz : q < (mkWMidP xmid4 ymid5).size := by simp [mkWMidP, hq]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
  simp only [mkWMidP, Array.getElem_ofFn, mulE_eq]

/-- Store pattern results in blocks of at most 4096 pointers. -/
abbrev LoTable := Array (Array GatherFactor)

@[inline] private def loTable (n : Nat) (f : Nat → GatherFactor) : LoTable :=
  Array.ofFn (n := (n + 4095) / 4096) fun block =>
    let start := block.val * 4096
    Array.ofFn (n := min 4096 (n - start)) fun i => f (start + i.val)

@[inline] private def loRead (xs : LoTable) (i : Nat) : GatherFactor :=
  (xs.getD (i >>> 12) #[]).getD (i &&& 4095) defaultGF

private theorem loRead_table (n : Nat) (f : Nat → GatherFactor) (i : Nat) (hi : i < n) :
    loRead (loTable n f) i = f i := by
  have hb : i / 4096 < (n + 4095) / 4096 := by omega
  have ho : i % 4096 < min 4096 (n - i / 4096 * 4096) := by omega
  unfold loRead
  rw [Nat.shiftRight_eq_div_pow, show 4095 = 2^12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2^12 = 4096 by decide]
  simp [loTable, Array.getD_eq_getD_getElem?, hb, ho, show i/4096*4096 + i%4096 = i by omega]

/-- Evaluate one `GK` group via unreduced `U6` accumulation over `(midIdx, patId)` pairs. -/
@[inline] def evalGroup2L (wMidP : Array GatherFactor) (loVals : LoTable) (ms : Array ℕ) : FE2 :=
  sumArrU ms fun m => gatherNine (wMidP.getD (midIndex2L m) defaultGF) (loRead loVals (patIndex2L m))

private def padWeights (w : Array FE2) : Vector FE2 16384 :=
  Vector.ofFn fun i => if i.val < 8192 then w.getD i.val 0 else 0

@[inline] private def readSlot (w : Vector FE2 16384) (a shift : USize) : FE2 :=
  w.toArray.uget (lowSlot a shift) (by rw [w.size_toArray]; exact lowSlot_lt _ _)

private theorem readSlot_eq (w : Array FE2) (a shift : USize) :
    readSlot (padWeights w) a shift =
      ((slotList (lowSlot a shift)).map (fun i => w.getD i 0)).sum := by
  simp only [readSlot, Array.uget, padWeights, Vector.ofFn, Array.getElem_ofFn]
  by_cases h : (lowSlot a shift).toNat < 8192 <;> simp [h, slotList]

@[inline] private def wordSum (w : Vector FE2 16384) (n : Nat) : FE2 :=
  let a := n.toUSize
  readSlot w a 0 + readSlot w a 14 + readSlot w a 28 + readSlot w a 42

private theorem wordSum_eq (w : Array FE2) (n : Nat) :
    wordSum (padWeights w) n = ((wordList n).map (fun i => w.getD i 0)).sum := by
  simp [wordSum, wordList, readSlot_eq, add_assoc]

@[inline] private def rangeSum (r : UnitRanges) (w : Vector FE2 16384) (i : Nat) : FE2 :=
  r.words.foldl (fun acc n => acc + wordSum w n) 0 (r.ends.getD i 0) (r.ends.getD (i+1) 0)

private theorem rangeSum_eq (r : UnitRanges) (w : Array FE2) (i : Nat) :
    rangeSum r (padWeights w) i = ((rangeIndices r i).map (fun j => w.getD j 0)).sum := by
  unfold rangeSum rangeIndices
  rw [Array.foldl_eq_foldl_extract, ← Array.foldl_toList, foldl_add_eq, zero_add, sum_map_flatMap]
  exact congrArg List.sum (List.map_congr_left fun n _ => wordSum_eq w n)

@[inline] private def addCoefficients (w : Array FE2) (u : FE2) (cs : Array (FE2 × Array Nat)) : FE2 :=
  if cs.size = 0 then u
  else u + sumArrU cs fun cg =>
    let s := groupValue w cg.2
    applyLowCoeff cg.1 s

private theorem pad_table (x : Array GatherFactor) (y : Array FE2) :
    padWeights (mkWLo x y).toArray = mkWLo x y := by
  apply Vector.ext
  intro i hi
  by_cases h : i < 8192 <;>
    simp [padWeights, mkWLo, Prepared.table, Vector.ofFn, Array.getD_eq_getD_getElem?, h, hi]

def mapLo2L (ps : Array LoPat2L) (r : UnitRanges) (w : Array FE2) (weights : Vector FE2 16384) : LoTable :=
  if r.coefficients.isEmpty then
    loTable ps.size fun i => prepareGatherFactor (rangeSum r weights i)
  else
    loTable ps.size fun i => prepareGatherFactor
      (addCoefficients w (rangeSum r weights i) (r.coefficients.getD i #[]))

theorem mapLo2L_eq (ps : Array LoPat2L) (r : UnitRanges) (w : Array FE2)
    (hok : validUnitRanges ps r = true) (i : Nat) (hi : i < ps.size) :
    loRead (mapLo2L ps r w (padWeights w)) i = prepareGatherFactor (evalLoPat w (ps.getD i default)) := by
  simp only [validUnitRanges, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hu, hg⟩ := hok i (List.mem_range.mpr hi)
  have hp : ps.getD i default = ps[i] := by simp [Array.getD_eq_getD_getElem?, hi]
  rw [hp] at hu hg ⊢
  unfold mapLo2L
  split
  · rename_i h
    have hc : r.coefficients = #[] := Array.isEmpty_iff.mp h
    rw [hc] at hg
    simp at hg
    rw [loRead_table _ _ _ hi]
    simp [evalLoPat, hg, rangeSum_eq, hu, sumXorIdx_eq]
  · rw [loRead_table _ _ _ hi]
    simp only [hg, evalLoPat, addCoefficients, rangeSum_eq, hu, sumXorIdx_eq]

/-- Evaluate a `GK` with `l = 11` using a 2-level `(7+4) × (6+5)` plan and pre-prepared `xlp`. -/
@[specialize] def evalGK2L (g : GK) (plan : GK2L) (fa xhi yhi : ℕ → FE2)
    (xlp : Array GatherFactor) (xmid4 ylo6 ymid5 : Array FE2) : FE2 :=
  let wLo := mkWLo xlp ylo6
  let wMidP := mkWMidP xmid4 ymid5
  let loVals := mapLo2L plan.loPats plan.unitRanges wLo.toArray wLo
  sumArrU g.rows fun r => m2U (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l)))
    (sumU (fun h => m2U (yhi (g.gh.getD h 0)) (evalGroup2L wMidP loVals (plan.grpMid.getD h #[])))
      r.2.2.1 r.2.2.2)

private theorem loPat_mem_lt (p : LoPat2L) (hok : p.okB = true) :
    ∀ e ∈ p.ents, e.2 < 8192 := by
  simp only [LoPat2L.okB, Bool.and_eq_true, ← Array.all_toList, List.all_eq_true, decide_eq_true_eq] at hok
  intro e he
  simp only [LoPat2L.ents, List.mem_append, List.mem_map, List.mem_flatMap] at he
  rcases he with ⟨idx, hidx, rfl⟩ | ⟨cg, hcg, idx, hidx, rfl⟩
  · exact hok.1 idx hidx
  · exact hok.2 cg hcg idx hidx

private theorem gkGroupEnts_val (g : GK) (xlo ylo : ℕ → FE2) (h : ℕ) :
    goSum (fun c => mulE (ylo (g.cw.getD c 0))
      (goSum (fun t => g.cmul t (xlo (g.lj.getD t 0))) (g.co.getD c 0) (g.co.getD (c + 1) 0) 0))
      (g.go.getD h 0) (g.go.getD (h + 1) 0) 0 =
    ((gkGroupEnts g h).map fun e => e.1 * xlo e.2.1 * ylo e.2.2).sum := by
  unfold gkGroupEnts rg
  rw [goSum_zero, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  rw [goSum_zero, mulE_eq, ← List.sum_map_mul_left, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply, GK.cmul_eq]
  ring

theorem evalGK2L_eq (g : GK) (plan : GK2L) (hok : gk2lOk g plan = true)
    (fa xlo xhi ylo yhi : ℕ → FE2) (xlo7 xmid4 ylo6 ymid5 : Array FE2)
    (hx : ∀ xl xm, xl < 128 → xm < 16 → xlo (xl + 128 * xm) = xlo7.getD xl 0 * xmid4.getD xm 0)
    (hy : ∀ yl ym, yl < 64 → ym < 32 → ylo (yl + 64 * ym) = ylo6.getD yl 0 * ymid5.getD ym 0) :
    evalGK2L g plan fa xhi yhi (prepareGather 128 (fun i => xlo7.getD i 0)) xmid4 ylo6 ymid5 =
      g.valW fa xlo xhi ylo yhi := by
  simp only [gk2lOk, Bool.and_eq_true, beq_iff_eq, ← Array.all_toList, List.all_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hPats, _⟩, hRows⟩, hGrps⟩, hUnit⟩ := hok
  unfold evalGK2L GK.valW
  dsimp only
  have hmap := mapLo2L_eq _ _ (mkWLo (prepareGather 128 fun i => xlo7.getD i 0) ylo6).toArray hUnit
  rw [pad_table] at hmap
  generalize hwLo : (mkWLo (prepareGather 128 fun i => xlo7.getD i 0) ylo6).toArray = wLo at hmap ⊢
  generalize hwMid : mkWMidP xmid4 ymid5 = wMidP
  generalize hloVals : mapLo2L plan.loPats plan.unitRanges wLo
    (mkWLo (prepareGather 128 fun i => xlo7.getD i 0) ylo6) = loVals at hmap ⊢
  have hwLo_at : ∀ {p : ℕ}, p < 8192 → wLo.getD p 0 = xlo7.getD (p / 64) 0 * ylo6.getD (p % 64) 0 := by
    intro p hp; rw [← hwLo]; exact mkWLo_getD xlo7 ylo6 hp
  have hwMid_at : ∀ {q : ℕ}, q < 512 → wMidP.getD q defaultGF =
      prepareGatherFactor (xmid4.getD (q / 32) 0 * ymid5.getD (q % 32) 0) := by
    intro q hq; rw [← hwMid]; exact mkWMidP_getD xmid4 ymid5 hq
  rw [sumArrU_eq, ← Array.foldl_toList, foldl_add_eq, zero_add]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [fin_m2U_eq, mulE_eq, mulE_eq, sumU_eq, goSum_zero]
  refine congrArg (fa r.2.1 * xhi (r.1 / 2 ^ g.l) * ·) ?_
  refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
  rw [fin_m2U_eq, mulE_eq]
  refine congrArg (yhi (g.gh.getD h 0) * ·) ?_
  have hlt : h < g.gh.size := by
    have hmem := List.mem_range'_1.mp hh
    have hrle := hRows r hr
    omega
  have hgok := hGrps h (List.mem_range.mpr hlt)
  simp only [groupOk2L, Bool.and_eq_true, ← Array.all_toList, List.all_eq_true, decide_eq_true_eq] at hgok
  obtain ⟨hBounds, hSort⟩ := hgok
  have hPlanVal : evalGroup2L wMidP loVals (plan.grpMid.getD h #[]) =
      ((groupPlanEnts plan (plan.grpMid.getD h #[])).map fun e => e.1 * xlo e.2.1 * ylo e.2.2).sum := by
    unfold evalGroup2L groupPlanEnts
    rw [sumArrU_eq, sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    obtain ⟨hm1, hm2⟩ := hBounds m hm
    have hlo := hmap (patIndex2L m) hm2
    rw [hwMid_at hm1, hlo, gatherNine_eq, fin_m2U_eq, evalLoPat_eq,
      ← List.sum_map_mul_left, List.map_map]
    have hpatOk : (plan.loPats.getD (patIndex2L m) default).okB = true := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm2, Option.getD_some]
      exact hPats plan.loPats[(patIndex2L m)] (by simp)
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    have he8 : e.2 < 8192 := loPat_mem_lt _ hpatOk e he
    simp only [Function.comp_apply]
    rw [hwLo_at he8,
      hx (e.2 / 64) ((midIndex2L m) / 32) (by omega) (by omega), hy (e.2 % 64) ((midIndex2L m) % 32) (by omega) (by omega)]
    ring
  rw [hPlanVal, gkGroupEnts_val]
  have hperm : List.Perm (groupPlanEnts plan (plan.grpMid.getD h #[])) (gkGroupEnts g h) :=
    (List.mergeSort_perm _ entLe).symm.trans (hSort ▸ List.mergeSort_perm _ entLe)
  exact (hperm.map _).sum_eq

/-! ## Shared-kernel evaluation of `Plain + Even + Odd + Diag` -/

/-- `evalTwin` reusing caller-computed `kerF` arrays (`lx, hx, ly, hy`). -/
def evalTwinShared (odd : Bool) (g : GK) (fa : ℕ → FE2) (b : List FE2)
    (m : List FE2) (lx hx ly hy : Array FE2) : FE2 :=
  let low := Array.ofFn (fun i : Fin 2048 => twinLow odd (b.headD 0) (fun j => ly.getD j 0) i)
  g.valWUnit fa (cubeAt (m.take 11) lx) (cubeAt (m.drop 11) hx)
    (fun w => low.getD w 0) (cubeAt (b.tail.drop 11) hy)

theorem evalTwinShared_eq (odd : Bool) (g : GK) (fa : ℕ → FE2) (m b : List FE2) :
    evalTwinShared odd g fa b m (kerF (m.take 11)) (kerF (m.drop 11))
      (kerF (b.tail.take 11)) (kerF (b.tail.drop 11)) =
      evalTwin odd g fa m b := rfl

/-- `phiDiagValue6` reusing caller-computed `mh = kerF (m.drop 11)` and `bh = kerF (b.drop 11)`. -/
def phiDiagValueShared (dgs : List DiagGroup) (a m b : List FE2) (mh bh : Array FE2) : FE2 :=
  (dgs.map fun g => g.val (eqAtF a) m b mh bh).sum

/-- **Combined 2-level evaluator for `phiFast6`**: shares all `kerF` tables (`sm`, `st`, `sb`) and
`xlp` across `Plain`, `Even`, `Odd`, and `Diag`, and runs 2-level `(7+4) × (6+5)` on `Plain.gk[0]`
and `Even`. -/
def evalPaired2L (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK) (dgs : List DiagGroup) (pt : List FE2) : FE2 :=
  let a := pt.take 2
  let m := (pt.drop 2).take 20
  let b := pt.drop 22
  let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
  let fa : ℕ → FE2 := fun o => if h : o < at4.size then at4[o] else eqAtF a o
  let sm := mkSEqF m
  let st := mkSEqF b.tail
  let sb := mkSEqF b
  let mLo7 := kerMargHi sm.lo 128 16
  let mMid4 := kerMargLo sm.lo 7 16
  let xlp := prepareGather 128 (fun i => mLo7.getD i 0)
  let bLo6 := kerMargHi sb.lo 64 32
  let bMid5 := kerMargLo sb.lo 6 32
  let btLo6 := kerMargHi st.lo 64 32
  let btMid5 := kerMargLo st.lo 6 32
  plainNoGK.evalW8 m b fa (fun x => sm.atI m x) (fun c => st.atI b.tail c) (fun y => sb.atI b y)
    sm.lo st.lo sb.lo sm.hi sb.hi +
  evalGK2L plainGK plainPlan fa (cubeAt (m.drop 11) sm.hi) (cubeAt (b.drop 11) sb.hi) xlp mMid4 bLo6 bMid5 +
  mulE (twT b) (evalGK2L even evenPlan fa (cubeAt (m.drop 11) sm.hi) (cubeAt (b.tail.drop 11) st.hi)
    xlp mMid4 btLo6 btMid5) +
  evalTwinShared true odd fa b m sm.lo sm.hi st.lo st.hi +
  phiDiagValueShared dgs a m b sm.hi sb.hi

private theorem split_take_11 (p : List FE2) (k : ℕ) (hk : k ≤ 11) (hp : 11 ≤ p.length) :
    p.take 11 = p.take k ++ (p.drop k).take (11 - k) ∧
      (p.take k).length = k ∧ ((p.drop k).take (11 - k)).length = 11 - k := by
  refine ⟨?_, by simp; omega, by simp; omega⟩
  rw [← List.drop_take]
  conv_lhs => rw [← List.take_append_drop k (p.take 11)]
  rw [List.take_take, Nat.min_eq_left hk]

private theorem eqAtF_take11_split (p : List FE2) (k u v : ℕ) (hk : k ≤ 11) (hp : 11 ≤ p.length)
    (hu : u < 2 ^ k) (hv : v < 2 ^ (11 - k)) :
    eqAtF (p.take 11) (u + 2 ^ k * v) =
      (kerMargHi (kerF (p.take 11)) (2 ^ k) (2 ^ (11 - k))).getD u 0 *
        (kerMargLo (kerF (p.take 11)) k (2 ^ (11 - k))).getD v 0 := by
  obtain ⟨hs, h1, h2⟩ := split_take_11 p k hk hp
  have hhi : kerMargHi (kerF (p.take 11)) (2 ^ k) (2 ^ (11 - k)) = kerF (p.take k) := by
    have := kerMargHi_kerF (p.take k) ((p.drop k).take (11 - k))
    rwa [h1, h2, ← hs] at this
  have hlo : kerMargLo (kerF (p.take 11)) k (2 ^ (11 - k)) = kerF ((p.drop k).take (11 - k)) := by
    have := kerMargLo_kerF (p.take k) ((p.drop k).take (11 - k))
    rwa [h1, h2, ← hs] at this
  rw [hhi, hlo, kerF_getD _ _ (by rw [h1]; exact hu), kerF_getD _ _ (by rw [h2]; exact hv)]
  have := eq_split (p.take 11) k u v (by simp; omega) hu
  rw [List.take_take, Nat.min_eq_left hk, List.drop_take] at this
  exact this

private theorem pt_noGK_okB (P : PT) (h : P.okB = true) : ({ P with gk := #[] } : PT).okB = true := by
  simp only [PT.okB, PT.kok, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, ⟨⟨⟨h.2.1.1.1, h.2.1.1.2⟩, by simp⟩, h.2.2⟩⟩

theorem evalPaired2L_eq (P : PT) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L) (odd : GK)
    (dgs : List DiagGroup) (pt : List FE2)
    (hlen : pt.length = 43)
    (hPok : P.okB = true) (hPgk : P.gk.size = 1) (hPgl : (P.gk.getD 0 default).l = 11)
    (hP2L : gk2lOk (P.gk.getD 0 default) plainPlan = true)
    (hEvOk : twinOK false even = true) (hEv2L : gk2lOk even evenPlan = true) :
    evalPaired2L { P with gk := #[] } (P.gk.getD 0 default) plainPlan even evenPlan odd dgs pt =
      evalPaired P even odd pt +
        (dgs.map fun g => g.val (eqAtF (pt.take 2)) ((pt.drop 2).take 20) (pt.drop 22)
          (kerF (((pt.drop 2).take 20).drop 11)) (kerF ((pt.drop 22).drop 11))).sum := by
  let a := pt.take 2
  let m := (pt.drop 2).take 20
  let b := pt.drop 22
  have hm : m.length = 20 := by simp [m, hlen]
  have hb : b.length = 21 := by simp [b, hlen]
  have hbt : b.tail.length = 20 := by simp [hb]
  have hbne : b ≠ [] := by intro h; rw [h] at hb; simp at hb
  have hfa : (fun o => if h : o < (((List.range 4).map fun o => eqAtF a o).toArray).size then
      (((List.range 4).map fun o => eqAtF a o).toArray)[o] else eqAtF a o) = eqAtF a := by
    funext o; split <;> simp
  have hfaC : cubeAt a (kerF a) = eqAtF a := funext (cubeAt_ker a)
  unfold evalPaired2L evalPaired
  rw [if_pos hlen]
  dsimp only
  change ({ P with gk := #[] } : PT).evalW8 m b _ _ _ _ _ _ _ _ _ +
      evalGK2L (P.gk.getD 0 default) plainPlan _ _ _ _ _ _ _ +
      mulE (twT b) (evalGK2L even evenPlan _ _ _ _ _ _ _) +
      evalTwinShared true odd _ b m _ _ _ _ +
      phiDiagValueShared dgs a m b _ _ =
    P.eval8 pt + evalTwin false even (cubeAt a (kerF a)) m b + evalTwin true odd (cubeAt a (kerF a)) m b +
      (dgs.map fun g => g.val (eqAtF a) m b (kerF (m.drop 11)) (kerF (b.drop 11))).sum
  -- 1. `plainNoGK.evalW8` = `({P with gk := #[]}).eval8 pt`
  have hP0 : ({ P with gk := #[] } : PT).evalW8 m b
      (fun o => if h : o < (((List.range 4).map fun o => eqAtF a o).toArray).size then
        (((List.range 4).map fun o => eqAtF a o).toArray)[o] else eqAtF a o)
      (fun x => (mkSEqF m).atI m x) (fun c => (mkSEqF b.tail).atI b.tail c) (fun y => (mkSEqF b).atI b y)
      (mkSEqF m).lo (mkSEqF b.tail).lo (mkSEqF b).lo (mkSEqF m).hi (mkSEqF b).hi =
      (({ P with gk := #[] } : PT).ents.map (qv (eqAtF a) (eqAtF m) (eqAtF b))).sum := by
    have he8 : ({ P with gk := #[] } : PT).eval8 pt = ({ P with gk := #[] } : PT).eval pt := PT.eval8_eq _ _
    unfold PT.eval8 PT.eval at he8
    rw [if_pos hlen, if_pos hlen] at he8
    dsimp only at he8
    rw [he8]
    exact evalW_eq _ (pt_noGK_okB P hPok) pt hlen _ _ _ _
      (fun o => by split <;> simp)
      (fun x => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      (fun c => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      (fun y => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      _ _ _ _ _ rfl (by show kerF ((pt.drop 22).tail.take 11) = kerF ((pt.drop 22).take 12).tail; cases pt.drop 22 <;> simp) rfl rfl rfl
  -- 2. `P.eval8 pt` = `(P.ents.map qv).sum`
  have hPfull : P.eval8 pt = (P.ents.map (qv (eqAtF a) (eqAtF m) (eqAtF b))).sum := by
    rw [PT.eval8_eq]
    unfold PT.eval
    rw [if_pos hlen]
    dsimp only
    exact evalW_eq P hPok pt hlen _ _ _ _
      (fun o => by split <;> simp)
      (fun x => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      (fun c => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      (fun y => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      _ _ _ _ _ rfl (by show kerF ((pt.drop 22).tail.take 11) = kerF ((pt.drop 22).take 12).tail; cases pt.drop 22 <;> simp) rfl rfl rfl
  -- 3. `evalGK2L plainGK` = `(plainGK.ents.map qv).sum`
  have hPlainGK : evalGK2L (P.gk.getD 0 default) plainPlan
      (fun o => if h : o < (((List.range 4).map fun o => eqAtF a o).toArray).size then
        (((List.range 4).map fun o => eqAtF a o).toArray)[o] else eqAtF a o)
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.drop 11) (mkSEqF b).hi)
      (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
      (kerMargLo (mkSEqF m).lo 7 16) (kerMargHi (mkSEqF b).lo 64 32) (kerMargLo (mkSEqF b).lo 6 32) =
      ((P.gk.getD 0 default).ents.map (qv (eqAtF a) (eqAtF m) (eqAtF b))).sum := by
    rw [hfa]
    rw [evalGK2L_eq (P.gk.getD 0 default) plainPlan hP2L (eqAtF a) (eqAtF (m.take 11))
      (cubeAt (m.drop 11) (mkSEqF m).hi) (eqAtF (b.take 11)) (cubeAt (b.drop 11) (mkSEqF b).hi)
      (kerMargHi (mkSEqF m).lo 128 16) (kerMargLo (mkSEqF m).lo 7 16)
      (kerMargHi (mkSEqF b).lo 64 32) (kerMargLo (mkSEqF b).lo 6 32)
      (fun xl xm hxl hxm => eqAtF_take11_split m 7 xl xm (by omega) (by omega) hxl hxm)
      (fun yl ym hyl hym => eqAtF_take11_split b 6 yl ym (by omega) (by omega) hyl hym)]
    have hgkOk : (P.gk.getD 0 default).okB = true := by
      simp only [PT.okB, PT.kok, Bool.and_eq_true, List.all_eq_true] at hPok
      have h0 : 0 < P.gk.size := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0, Option.getD_some]
      exact hPok.2.1.2 P.gk[0] (by simp)
    exact (P.gk.getD 0 default).valW_eq hgkOk (eqAtF a) m b hm hb _ _ _ _
      (fun j => by rw [hPgl]) (fun v => by rw [hPgl]; exact cubeAt_ker (m.drop 11) v)
      (fun w _ => rfl) (fun v => cubeAt_ker (b.drop 11) v)
  -- 4. `P0 + plainGK = P`
  have hPsplit : (({ P with gk := #[] } : PT).ents.map (qv (eqAtF a) (eqAtF m) (eqAtF b))).sum +
      ((P.gk.getD 0 default).ents.map (qv (eqAtF a) (eqAtF m) (eqAtF b))).sum =
      (P.ents.map (qv (eqAtF a) (eqAtF m) (eqAtF b))).sum := by
    have hgl : P.gk.toList = [P.gk.getD 0 default] := by
      have h0 : 0 < P.gk.size := by omega
      cases hL : P.gk.toList with
      | nil => have := congrArg List.length hL; simp [hPgk] at this
      | cons g rest =>
        cases rest with
        | nil =>
          have hg0 : P.gk.getD 0 default = g := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0, Option.getD_some,
              ← Array.getElem_toList h0]
            simp [hL]
          rw [hg0]
        | cons _ _ => have := congrArg List.length hL; simp [hPgk] at this
    unfold PT.ents PT.kents
    simp only [hgl, List.flatMap_nil, List.flatMap_cons, List.append_nil,
      List.map_append, List.sum_append]
    abel
  -- 5. `mulE (twT b) (evalGK2L even)` = `evalTwin false even`
  have hEven : mulE (twT b) (evalGK2L even evenPlan
      (fun o => if h : o < (((List.range 4).map fun o => eqAtF a o).toArray).size then
        (((List.range 4).map fun o => eqAtF a o).toArray)[o] else eqAtF a o)
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
      (kerMargLo (mkSEqF m).lo 7 16) (kerMargHi (mkSEqF b.tail).lo 64 32) (kerMargLo (mkSEqF b.tail).lo 6 32)) =
      evalTwin false even (cubeAt a (kerF a)) m b := by
    rw [hfa, hfaC, mulE_eq, evalTwin_eq false even hEvOk (eqAtF a) m b hm hb]
    have hevO := hEvOk
    simp only [twinOK, Bool.and_eq_true, beq_iff_eq] at hevO
    rw [evalGK2L_eq even evenPlan hEv2L (eqAtF a) (eqAtF (m.take 11))
      (cubeAt (m.drop 11) (mkSEqF m).hi) (eqAtF (b.tail.take 11)) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (kerMargHi (mkSEqF m).lo 128 16) (kerMargLo (mkSEqF m).lo 7 16)
      (kerMargHi (mkSEqF b.tail).lo 64 32) (kerMargLo (mkSEqF b.tail).lo 6 32)
      (fun xl xm hxl hxm => eqAtF_take11_split m 7 xl xm (by omega) (by omega) hxl hxm)
      (fun yl ym hyl hym => eqAtF_take11_split b.tail 6 yl ym (by omega) (by omega) hyl hym)]
    rw [GK.valW_factored_eq even hevO.1.1.1 (eqAtF a) m hm _ _ _ _ (eqAtF b.tail)
      (fun j => by rw [hevO.1.1.2])
      (fun v => by rw [hevO.1.1.2]; exact cubeAt_ker (m.drop 11) v)
      (fun c h hw => by
        simp only [mkSEqF, cubeAt_ker]
        exact (eq_split b.tail 11 _ _ (by omega) hw).symm)]
    rw [sum_map_flatMap, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    rw [expandTwins_val false b (eqAtF a) (eqAtF m) q]
    simp only [qv, twinWeight, Bool.toNat_false, add_zero, twin_al b hbne]
    ring
  -- 6. `Odd` and `Diag` match definitionally once `fa` is rewritten
  rw [hP0, hPlainGK, hPsplit, ← hPfull, hEven, hfa, hfaC]
  rfl

/-- **Combined 2-level evaluator with arbitrary 4-matrix weight vector `fa : ℕ → FE2`** (eliminates `vs` + `κ` in `typedProgB`). -/
def evalPaired2LFa (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK) (dgs : List DiagGroup) (fa : ℕ → FE2) (rxy : List FE2) : FE2 :=
  let m := rxy.take 20
  let b := rxy.drop 20
  let sm := mkSEqF m
  let st := mkSEqF b.tail
  let sb := mkSEqF b
  let mLo7 := kerMargHi sm.lo 128 16
  let mMid4 := kerMargLo sm.lo 7 16
  let xlp := prepareGather 128 (fun i => mLo7.getD i 0)
  let bLo6 := kerMargHi sb.lo 64 32
  let bMid5 := kerMargLo sb.lo 6 32
  let btLo6 := kerMargHi st.lo 64 32
  let btMid5 := kerMargLo st.lo 6 32
  plainNoGK.evalW8 m b fa (fun x => sm.atI m x) (fun c => st.atI b.tail c) (fun y => sb.atI b y)
    sm.lo st.lo sb.lo sm.hi sb.hi +
  evalGK2L plainGK plainPlan fa (cubeAt (m.drop 11) sm.hi) (cubeAt (b.drop 11) sb.hi) xlp mMid4 bLo6 bMid5 +
  mulE (twT b) (evalGK2L even evenPlan fa (cubeAt (m.drop 11) sm.hi) (cubeAt (b.tail.drop 11) st.hi)
    xlp mMid4 btLo6 btMid5) +
  evalTwinShared true odd fa b m sm.lo sm.hi st.lo st.hi +
  (dgs.map fun g => g.val fa m b sm.hi sb.hi).sum

theorem evalPaired2LFa_eq_sum (P : PT) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L) (odd : GK)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (rxy : List FE2)
    (hlen : rxy.length = 41)
    (hPok : P.okB = true) (hPgk : P.gk.size = 1) (hPgl : (P.gk.getD 0 default).l = 11)
    (hP2L : gk2lOk (P.gk.getD 0 default) plainPlan = true)
    (hEvOk : twinOK false even = true) (hEv2L : gk2lOk even evenPlan = true)
    (hOdOk : twinOK true odd = true)
    (hDg : ∀ g ∈ dgs, g.log ≤ 20) :
    evalPaired2LFa { P with gk := #[] } (P.gk.getD 0 default) plainPlan even evenPlan odd dgs fa rxy =
      (P.ents.map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
      ((even.ents.flatMap (expandTwins false)).map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
      ((odd.ents.flatMap (expandTwins true)).map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
      ((dgs.flatMap DiagGroup.ents).map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum := by
  let m := rxy.take 20
  let b := rxy.drop 20
  have hm : m.length = 20 := by simp [m, hlen]
  have hb : b.length = 21 := by simp [b, hlen]
  have hbne : b ≠ [] := by intro h; rw [h] at hb; simp at hb
  have hB12 : (mkSEqF b.tail).lo = kerF (b.take 12).tail := by
    show kerF (b.tail.take 11) = kerF (b.take 12).tail; cases b <;> simp
  unfold evalPaired2LFa
  dsimp only
  -- 1. `plainNoGK.evalW8`
  have hP0 : ({ P with gk := #[] } : PT).evalW8 m b fa
      (fun x => (mkSEqF m).atI m x) (fun c => (mkSEqF b.tail).atI b.tail c) (fun y => (mkSEqF b).atI b y)
      (mkSEqF m).lo (mkSEqF b.tail).lo (mkSEqF b).lo (mkSEqF m).hi (mkSEqF b).hi =
      (({ P with gk := #[] } : PT).ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
    refine (PT.evalW8_eq _ m b fa _ _ _ _ _ _ _ _ rfl hB12 rfl rfl rfl).trans ?_
    refine (PT.evalW7_eq _ m b fa _ _ _ _ _ _ _ _ fun y => ?_).trans ?_
    · have hat : (mkSEqF b).atI b y = eqAtF b y := by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at]
      rw [hat]; exact eq_split11 b (by omega) _ _ rfl rfl y
    exact evalW_eq_fa _ (pt_noGK_okB P hPok) m b hm hb fa _ _ _
      (fun x => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      (fun c => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      (fun y => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      _ _ _ _ _ rfl hB12 rfl rfl rfl
  -- 2. `evalGK2L plainGK`
  have hPlainGK : evalGK2L (P.gk.getD 0 default) plainPlan fa
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.drop 11) (mkSEqF b).hi)
      (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
      (kerMargLo (mkSEqF m).lo 7 16) (kerMargHi (mkSEqF b).lo 64 32) (kerMargLo (mkSEqF b).lo 6 32) =
      ((P.gk.getD 0 default).ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
    rw [evalGK2L_eq (P.gk.getD 0 default) plainPlan hP2L fa (eqAtF (m.take 11))
      (cubeAt (m.drop 11) (mkSEqF m).hi) (eqAtF (b.take 11)) (cubeAt (b.drop 11) (mkSEqF b).hi)
      (kerMargHi (mkSEqF m).lo 128 16) (kerMargLo (mkSEqF m).lo 7 16)
      (kerMargHi (mkSEqF b).lo 64 32) (kerMargLo (mkSEqF b).lo 6 32)
      (fun xl xm hxl hxm => eqAtF_take11_split m 7 xl xm (by omega) (by omega) hxl hxm)
      (fun yl ym hyl hym => eqAtF_take11_split b 6 yl ym (by omega) (by omega) hyl hym)]
    have hgkOk : (P.gk.getD 0 default).okB = true := by
      simp only [PT.okB, PT.kok, Bool.and_eq_true, List.all_eq_true] at hPok
      have h0 : 0 < P.gk.size := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0, Option.getD_some]
      exact hPok.2.1.2 P.gk[0] (by simp)
    exact (P.gk.getD 0 default).valW_eq hgkOk fa m b hm hb _ _ _ _
      (fun j => by rw [hPgl]) (fun v => by rw [hPgl]; exact cubeAt_ker (m.drop 11) v)
      (fun w _ => rfl) (fun v => cubeAt_ker (b.drop 11) v)
  -- 3. `P0 + plainGK = P`
  have hPsplit : (({ P with gk := #[] } : PT).ents.map (qv fa (eqAtF m) (eqAtF b))).sum +
      ((P.gk.getD 0 default).ents.map (qv fa (eqAtF m) (eqAtF b))).sum =
      (P.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
    have hgl : P.gk.toList = [P.gk.getD 0 default] := by
      have h0 : 0 < P.gk.size := by omega
      cases hL : P.gk.toList with
      | nil => have := congrArg List.length hL; simp [hPgk] at this
      | cons g rest =>
        cases rest with
        | nil =>
          have hg0 : P.gk.getD 0 default = g := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0, Option.getD_some,
              ← Array.getElem_toList h0]
            simp [hL]
          rw [hg0]
        | cons _ _ => have := congrArg List.length hL; simp [hPgk] at this
    unfold PT.ents PT.kents
    simp only [hgl, List.flatMap_nil, List.flatMap_cons, List.append_nil,
      List.map_append, List.sum_append]
    abel
  -- 4. `Even`
  have hEven : mulE (twT b) (evalGK2L even evenPlan fa
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
      (kerMargLo (mkSEqF m).lo 7 16) (kerMargHi (mkSEqF b.tail).lo 64 32) (kerMargLo (mkSEqF b.tail).lo 6 32)) =
      ((even.ents.flatMap (expandTwins false)).map (qv fa (eqAtF m) (eqAtF b))).sum := by
    rw [mulE_eq]
    have hevO := hEvOk
    simp only [twinOK, Bool.and_eq_true, beq_iff_eq] at hevO
    rw [evalGK2L_eq even evenPlan hEv2L fa (eqAtF (m.take 11))
      (cubeAt (m.drop 11) (mkSEqF m).hi) (eqAtF (b.tail.take 11)) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (kerMargHi (mkSEqF m).lo 128 16) (kerMargLo (mkSEqF m).lo 7 16)
      (kerMargHi (mkSEqF b.tail).lo 64 32) (kerMargLo (mkSEqF b.tail).lo 6 32)
      (fun xl xm hxl hxm => eqAtF_take11_split m 7 xl xm (by omega) (by omega) hxl hxm)
      (fun yl ym hyl hym => eqAtF_take11_split b.tail 6 yl ym (by omega) (by simp [hb]) hyl hym)]
    rw [GK.valW_factored_eq even hevO.1.1.1 fa m hm _ _ _ _ (eqAtF b.tail)
      (fun j => by rw [hevO.1.1.2])
      (fun v => by rw [hevO.1.1.2]; exact cubeAt_ker (m.drop 11) v)
      (fun c h hw => by
        simp only [mkSEqF, cubeAt_ker]
        exact (eq_split b.tail 11 _ _ (by simp [hb]) hw).symm)]
    rw [sum_map_flatMap, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    rw [expandTwins_val false b fa (eqAtF m) q]
    simp only [qv, twinWeight, Bool.toNat_false, add_zero, twin_al b hbne]
    ring
  -- 5. `Odd`
  have hOdd : evalTwinShared true odd fa b m (mkSEqF m).lo (mkSEqF m).hi (mkSEqF b.tail).lo (mkSEqF b.tail).hi =
      ((odd.ents.flatMap (expandTwins true)).map (qv fa (eqAtF m) (eqAtF b))).sum :=
    (evalTwinShared_eq true odd fa m b).trans (evalTwin_eq true odd hOdOk fa m b hm hb)
  -- 6. `Diag`
  have hDiag : (dgs.map fun g => g.val fa m b (mkSEqF m).hi (mkSEqF b).hi).sum =
      ((dgs.flatMap DiagGroup.ents).map (qv fa (eqAtF m) (eqAtF b))).sum := by
    rw [sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
    have hk := hDg g hg
    exact g.val_eq fa m b (by omega) (by omega) (by omega) (by omega)
  rw [hP0, hPlainGK, hPsplit, hEven, hOdd, hDiag]

theorem qv_sum_lin4 (L : List Q4) (fm fb : ℕ → FE2) (c0 c1 c2 c3 : FE2)
    (fa f0 f1 f2 f3 : ℕ → FE2)
    (hlin : ∀ o, fa o = c0 * f0 o + c1 * f1 o + c2 * f2 o + c3 * f3 o) :
    (L.map (qv fa fm fb)).sum =
      c0 * (L.map (qv f0 fm fb)).sum + c1 * (L.map (qv f1 fm fb)).sum +
      c2 * (L.map (qv f2 fm fb)).sum + c3 * (L.map (qv f3 fm fb)).sum := by
  induction L with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold qv
    rw [hlin q.2.1]
    ring

end Lvm6.V
