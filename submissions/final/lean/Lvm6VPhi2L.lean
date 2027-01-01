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
  /-- The coefficient groups again, flat (`flatDecode`): per group the coefficient's `re` and `im` words as
  32-bit halves, the index count `n`, then the `n` indices; small numbers only, read in place. -/
  cwords : Array Nat
  /-- Pattern `i`'s flat groups are `cwords[cends[i] .. cends[i+1])`. -/
  cends : Array Nat
  deriving Inhabited

def packUnitRanges (ps : Array LoPat2L) : UnitRanges := Id.run do
  let mut words := #[]
  let mut ends := #[0]
  let mut coefficients := #[]
  let mut weighted := false
  let mut cwords : Array Nat := #[]
  let mut cends : Array Nat := #[0]
  for p in ps do
    for block in [0:(p.unitIdx.size + 3) / 4] do
      let i := 4 * block
      let slot := fun j => p.unitIdx.getD (i + j) 8192
      words := words.push (slot 0 ||| (slot 1 <<< 14) ||| (slot 2 <<< 28) ||| (slot 3 <<< 42))
    ends := ends.push words.size
    coefficients := coefficients.push p.coeffGrps
    weighted := weighted || !p.coeffGrps.isEmpty
    for cg in p.coeffGrps do
      let re := cg.1.re.val.toNat
      let im := cg.1.im.val.toNat
      cwords := ((((cwords.push (re % 2 ^ 32)).push (re / 2 ^ 32)).push (im % 2 ^ 32)).push (im / 2 ^ 32)).push
        cg.2.size
      cwords := cwords ++ cg.2
    cends := cends.push cwords.size
  return ⟨words, ends, if weighted then coefficients else #[], cwords, cends⟩

/-- The coefficient of the flat group whose header starts at `j`. -/
@[inline] def flatCoef (cw : Array Nat) (j : Nat) : FE2 :=
  ⟨⟨(cw.getD j 0).toUInt64 ||| ((cw.getD (j + 1) 0).toUInt64 <<< 32)⟩,
    ⟨(cw.getD (j + 2) 0).toUInt64 ||| ((cw.getD (j + 3) 0).toUInt64 <<< 32)⟩⟩

/-- The `n` indices of a flat group, starting at `i`. -/
def flatIdx (cw : Array Nat) (i n : Nat) : Array Nat :=
  ((List.range' i n).map fun k => cw.getD k 0).toArray

/-- The groups stored in `cw[j .. stop)`; `fuel` bounds their number. -/
def flatDecode (cw : Array Nat) : Nat → Nat → Nat → List (FE2 × Array Nat)
  | 0, _, _ => []
  | fuel + 1, j, stop =>
    if j < stop then
      (flatCoef cw j, flatIdx cw (j + 5) (cw.getD (j + 4) 0)) ::
        flatDecode cw fuel (j + 5 + cw.getD (j + 4) 0) stop
    else []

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
      decide (r.coefficients.getD i #[] = (ps.getD i default).coeffGrps) &&
      decide (flatDecode r.cwords r.cwords.size (r.cends.getD i 0) (r.cends.getD (i + 1) 0) =
        (ps.getD i default).coeffGrps.toList)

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

/-! ### Power-of-two coefficients

Half of the inlined relation's coefficient groups have a base-field coefficient `2^k` (one set bit). Its four
carry-less products are shifts: `Nine.fast (1 <<< k) x = x <<< k`, and the reversed coefficient is
`1 <<< (63 - k)`. `monoLow k s` is `scalarLow (1 <<< k) s` without the products (`monoLow_eq`). -/

section PowerOfTwo
open Polynomial Lvm.FK

private theorem P_one_shiftLeft (k : UInt64) (hk : k < 64) : P (1 <<< k) = X ^ k.toNat := by
  have hk' : k.toNat < 64 := by simpa [UInt64.lt_iff_toNat_lt] using hk
  ext m
  rw [coeff_P, coeff_X_pow]
  have hs : ((1 : UInt64) <<< k).toBitVec = (1 : BitVec 64) <<< k.toNat := by
    simp [UInt64.toBitVec_shiftLeft, Nat.mod_eq_of_lt hk']
  rw [hs, BitVec.getLsbD_shiftLeft]
  by_cases hm : m = k.toNat
  · subst hm; simp [hk']
  · simp only [hm, ite_false]
    by_cases h1 : m < 64
    · by_cases h2 : m < k.toNat
      · simp [h2]
      · have : m - k.toNat ≠ 0 := by omega
        simp [h1, h2, BitVec.getLsbD_one, this]
    · simp [h1]

/-- A one-bit coefficient multiplies by a shift. -/
theorem fast_one_shiftLeft (k : UInt64) (hk : k < 64) (x : UInt64) :
    Nine.fast (1 <<< k) x = x <<< k := by
  have hk' : k.toNat < 64 := by simpa [UInt64.lt_iff_toNat_lt] using hk
  rw [Nine.fast_eq]
  apply P_inj
  ext n
  by_cases hn : n < 64
  · rw [bmul64_eq_lo, coeff_clmul64_lo _ _ hn, P_one_shiftLeft k hk, coeff_X_pow_mul', coeff_P, coeff_P]
    have hs : (x <<< k).toBitVec = x.toBitVec <<< k.toNat := by
      simp [UInt64.toBitVec_shiftLeft, Nat.mod_eq_of_lt hk']
    rw [hs, BitVec.getLsbD_shiftLeft]
    by_cases h2 : k.toNat ≤ n
    · simp [h2, hn, show ¬ n < k.toNat by omega]
    · simp [h2, show n < k.toNat by omega]
  · rw [coeff_P_of_ge _ (by omega), coeff_P_of_ge _ (by omega)]

private theorem rev64_one_shiftLeft_fin : ∀ i : Fin 64,
    rev64 (1 <<< (UInt64.ofNat i.val)) = 1 <<< (63 - UInt64.ofNat i.val) := by decide

/-- The reversal of a one-bit word is the mirrored bit. -/
theorem rev64_one_shiftLeft (k : UInt64) (hk : k < 64) : rev64 (1 <<< k) = 1 <<< (63 - k) := by
  have hk' : k.toNat < 64 := by simpa [UInt64.lt_iff_toNat_lt] using hk
  simpa using rev64_one_shiftLeft_fin ⟨k.toNat, hk'⟩

end PowerOfTwo

/-- `scalarLow (1 <<< k) s` with its four products as shifts (`k < 64`). -/
@[inline] private def monoLow (k : UInt64) (s : FE2) : U6 :=
  let x := s.re.val
  let y := s.im.val
  let xr := rev64 x
  let yr := rev64 y
  let t := 63 - k
  ⟨x <<< k, 0, (x ^^^ y) <<< k, xr <<< t, 0, (xr ^^^ yr) <<< t⟩

private theorem monoLow_eq (k : UInt64) (hk : k < 64) (s : FE2) : monoLow k s = scalarLow (1 <<< k) s := by
  have hk' : k.toNat < 64 := by simpa [UInt64.lt_iff_toNat_lt] using hk
  have ht : 63 - k < 64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le]; show k.toNat ≤ 63; omega)]
    show 63 - k.toNat < 64
    omega
  simp only [monoLow, scalarLow, rev64_one_shiftLeft k hk, fast_one_shiftLeft k hk, fast_one_shiftLeft _ ht]

/-- `applyLowCoeff` with the one-bit coefficients on `monoLow`. The bit is found at run time
(`log2`) and checked (`v = 1 <<< k`), so the result is `applyLowCoeff`'s for every input. -/
@[inline] private def applyLowCoeffP (c s : FE2) : U6 :=
  let v := c.re.val
  if c.im.val = 0 ∧ v &&& (v - 1) = 0 ∧ v = 1 <<< (v.log2 % 64) then monoLow (v.log2 % 64) s
  else applyLowCoeff c s

private theorem applyLowCoeffP_eq (c s : FE2) : applyLowCoeffP c s = applyLowCoeff c s := by
  unfold applyLowCoeffP
  dsimp only
  split
  · rename_i h
    obtain ⟨him, -, hv⟩ := h
    have hk : c.re.val.log2 % 64 < 64 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod]
      exact Nat.mod_lt _ (by decide)
    rw [monoLow_eq _ hk, ← hv]
    simp only [applyLowCoeff, him, ite_true]
  · rfl

/-- `sumXorIdx` over the indices `cw[i .. stop)`, read in place. -/
def flatXor (w : Array FE2) (cw : Array Nat) (i stop : Nat) (r im : UInt64) : FE2 :=
  if i < stop then
    let v := w.getD (cw.getD i 0) 0
    flatXor w cw (i + 1) stop (r ^^^ v.re.val) (im ^^^ v.im.val)
  else ⟨⟨r⟩, ⟨im⟩⟩
termination_by stop - i

private theorem flatXor_go (w : Array FE2) (cw : Array Nat) :
    ∀ (d i stop : ℕ) (r im : UInt64), stop - i = d →
      flatXor w cw i stop r im = ⟨⟨r⟩, ⟨im⟩⟩ + ((List.range' i d).map fun k => w.getD (cw.getD k 0) 0).sum
  | 0, i, stop, r, im, hd => by
    rw [flatXor, if_neg (by omega)]
    simp
  | d + 1, i, stop, r, im, hd => by
    rw [flatXor, if_pos (by omega), flatXor_go w cw d (i + 1) stop _ _ (by omega), List.range'_succ]
    simp only [List.map_cons, List.sum_cons]
    rw [show (⟨⟨r ^^^ (w.getD (cw.getD i 0) 0).re.val⟩, ⟨im ^^^ (w.getD (cw.getD i 0) 0).im.val⟩⟩ : FE2) =
      ⟨⟨r⟩, ⟨im⟩⟩ + w.getD (cw.getD i 0) 0 from rfl, add_assoc]

private theorem flatXor_eq (w : Array FE2) (cw : Array Nat) (i n : Nat) :
    flatXor w cw i (i + n) 0 0 = groupValue w (flatIdx cw i n) := by
  rw [groupValue_eq, sumXorIdx_eq, flatXor_go w cw n i (i + n) 0 0 (by omega), fe2_zero_mk, zero_add]
  simp only [flatIdx, List.toList_toArray, List.map_map]
  rfl

/-- The flat groups in `cw[j .. stop)` summed in `U6` words; `fuel` bounds their number. -/
def flatGo (w : Array FE2) (cw : Array Nat) :
    Nat → Nat → Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → U6
  | 0, _, _, l0, l1, lm, h0, h1, hm => ⟨l0, l1, lm, h0, h1, hm⟩
  | fuel + 1, j, stop, l0, l1, lm, h0, h1, hm =>
    if j < stop then
      let n := cw.getD (j + 4) 0
      let u := applyLowCoeffP (flatCoef cw j) (flatXor w cw (j + 5) (j + 5 + n) 0 0)
      flatGo w cw fuel (j + 5 + n) stop (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1)
        (hm ^^^ u.hm)
    else ⟨l0, l1, lm, h0, h1, hm⟩

private theorem fin_flatGo (w : Array FE2) (cw : Array Nat) :
    ∀ (fuel j stop : Nat) (l0 l1 lm h0 h1 hm : UInt64),
      (flatGo w cw fuel j stop l0 l1 lm h0 h1 hm).fin = (U6.mk l0 l1 lm h0 h1 hm).fin +
        ((flatDecode cw fuel j stop).map fun cg => (applyLowCoeff cg.1 (groupValue w cg.2)).fin).sum
  | 0, j, stop, l0, l1, lm, h0, h1, hm => by simp [flatGo, flatDecode]
  | fuel + 1, j, stop, l0, l1, lm, h0, h1, hm => by
    unfold flatGo flatDecode
    split
    · rw [fin_flatGo w cw fuel, List.map_cons, List.sum_cons, ← add_assoc, ← flatXor_eq, ← applyLowCoeffP_eq,
        ← fin_add]
      rfl
    · simp

/-- A pattern's unit sum `u` plus its flat coefficient groups `cw[a .. b)`. -/
@[inline] private def addFlat (w : Array FE2) (cw : Array Nat) (u : FE2) (a b : Nat) : FE2 :=
  if a < b then u + (flatGo w cw cw.size a b 0 0 0 0 0 0).fin else u

private theorem addFlat_eq (w : Array FE2) (cw : Array Nat) (u : FE2) (a b : Nat) :
    addFlat w cw u a b =
      u + ((flatDecode cw cw.size a b).map fun cg => (applyLowCoeff cg.1 (groupValue w cg.2)).fin).sum := by
  unfold addFlat
  split
  · rw [fin_flatGo, show U6.mk 0 0 0 0 0 0 = U6.zero from rfl, fin_zero, zero_add]
  · rename_i h
    have hd : flatDecode cw cw.size a b = [] := by
      generalize cw.size = f
      cases f <;> simp [flatDecode, h]
    simp [hd]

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
  Array.ofFn (n := 8192) fun i =>
    (gather (xs[(i.val / 64)]'(by simp [xs]; omega)) (ys[i.val % 64]'(by simp [ys]; omega))).fin

theorem table_getD (xlo ylo : Array FE2) {i : Nat} (hi : i < 8192) :
    (table (prepareGather 128 (fun j => xlo.getD j 0)) ylo).getD i 0 = xlo.getD (i/64) 0 * ylo.getD (i%64) 0 := by
  have hx : i / 64 < 128 := by omega
  simp [table, prepareGather_eq_ofFn, Array.getD_eq_getD_getElem?, hi, hx, gather_eq, fin_m2U_eq]

end Prepared

/-- The prepared outer product used by both circuit evaluators. -/
def mkWLo := Prepared.table

theorem mkWLo_getD (xlo7 ylo6 : Array FE2) {p : ℕ} (hp : p < 8192) :
    (mkWLo (prepareGather 128 (fun i => xlo7.getD i 0)) ylo6).getD p 0 =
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

/-- Evaluate one `GK` group via unreduced `U6` accumulation over `(midIdx, patId)` pairs. -/
@[inline] def evalGroup2L (wMidP loVals : Array GatherFactor) (ms : Array ℕ) : FE2 :=
  sumArrU ms fun m => gatherNine (wMidP.getD (midIndex2L m) defaultGF) (loVals.getD (patIndex2L m) defaultGF)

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

namespace CoefficientRuns
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
private theorem sumXorIdx_singleton (wLo : Array FE2) (idxs : Array ℕ) (h1 : idxs.size = 1) :
    wLo.getD (idxs[0]'(by omega)) 0 = sumXorIdx wLo idxs 0 0 0 := by
  rw [sumXorIdx, dite_eq_left (by omega), sumXorIdx, dite_eq_right (by omega)]
  simp

@[inline] private def ctz64 (x : UInt64) : UInt64 :=
  let c32 := (x &&& 0xFFFFFFFF) == 0
  let x := if c32 then x >>> 32 else x
  let n : UInt64 := if c32 then 32 else 0
  let c16 := (x &&& 0xFFFF) == 0
  let x := if c16 then x >>> 16 else x
  let n := if c16 then n + 16 else n
  let c8 := (x &&& 0xFF) == 0
  let x := if c8 then x >>> 8 else x
  let n := if c8 then n + 8 else n
  let c4 := (x &&& 0xF) == 0
  let x := if c4 then x >>> 4 else x
  let n := if c4 then n + 4 else n
  let c2 := (x &&& 0x3) == 0
  let x := if c2 then x >>> 2 else x
  let n := if c2 then n + 2 else n
  if (x &&& 0x1) == 0 then n + 1 else n

private theorem ctz_halve (w : ℕ) (hw : 0 < w) (hw2 : 2 * w ≤ 64)
    (x : UInt64) (hx0 : x ≠ 0) (hpow : x &&& (x - 1) = 0) (hlt : x.toNat < 2 ^ (2 * w)) :
    let mask : UInt64 := UInt64.ofNat (2 ^ w - 1)
    let cond := (x &&& mask) == 0
    let x' := if cond then x >>> UInt64.ofNat w else x
    let d : UInt64 := if cond then UInt64.ofNat w else 0
    x' ≠ 0 ∧ x' &&& (x' - 1) = 0 ∧ x'.toNat < 2 ^ w ∧
      (d.toNat = 0 ∨ d.toNat = w) ∧ x = x' <<< d := by
  have hw64 : w < 64 := by omega
  have h2w : 2 ^ w - 1 < 2 ^ 64 := by
    have h1 : 2 ^ w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ 32 < 2 ^ 64 := by decide
    omega
  have hxpos : 0 < x.toNat := by
    by_contra h
    apply hx0
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_zero]; omega
  have hsub : (x - 1).toNat = x.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_one]; exact hxpos))]
    rfl
  have hand0 : x.toNat &&& (x.toNat - 1) = 0 := by
    have h := congrArg UInt64.toNat hpow
    simpa [UInt64.toNat_and, hsub] using h
  have hmask : (UInt64.ofNat (2 ^ w - 1)).toNat = 2 ^ w - 1 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h2w]
  have hcond_iff : ((x &&& UInt64.ofNat (2 ^ w - 1)) == 0) = true ↔ x.toNat % 2 ^ w = 0 := by
    rw [beq_iff_eq, ← UInt64.toNat_inj]
    simp [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
  have hpow_w_pos : 0 < 2 ^ w := Nat.two_pow_pos w
  dsimp only
  by_cases hmod : x.toNat % 2 ^ w = 0
  · have hcond : ((x &&& UInt64.ofNat (2 ^ w - 1)) == 0) = true := hcond_iff.mpr hmod
    rw [ite_eq_left hcond, ite_eq_left hcond]
    have hq_eq : x.toNat = (x.toNat / 2 ^ w) * 2 ^ w := by
      have hdm := Nat.div_add_mod x.toNat (2 ^ w)
      rw [hmod, Nat.add_zero, Nat.mul_comm] at hdm
      exact hdm.symm
    have hw_lt_size : w < 2 ^ 64 := lt_of_lt_of_le hw64 (by norm_num)
    have hw_toNat : (UInt64.ofNat w).toNat = w := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hw_lt_size]
    have hshr : (x >>> UInt64.ofNat w).toNat = x.toNat / 2 ^ w := by
      rw [UInt64.toNat_shiftRight, hw_toNat, Nat.mod_eq_of_lt hw64, Nat.shiftRight_eq_div_pow]
    have hq_pos : 0 < x.toNat / 2 ^ w := by
      by_contra hq0
      have : x.toNat / 2 ^ w = 0 := by omega
      rw [this, Nat.zero_mul] at hq_eq
      omega
    have hq_lt : x.toNat / 2 ^ w < 2 ^ w := by
      have hpow2 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
      rw [hpow2] at hlt
      exact Nat.div_lt_of_lt_mul hlt
    have hx'ne : x >>> UInt64.ofNat w ≠ 0 := by
      intro h; have := congrArg UInt64.toNat h; rw [hshr, UInt64.toNat_zero] at this
      exact absurd this (Nat.ne_of_gt hq_pos)
    have hsub' : ((x >>> UInt64.ofNat w) - 1).toNat = x.toNat / 2 ^ w - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_one, hshr]; exact hq_pos)), hshr]
      rfl
    have hpow' : (x >>> UInt64.ofNat w) &&& ((x >>> UInt64.ofNat w) - 1) = 0 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, hshr, hsub', UInt64.toNat_zero]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      have hb1 : (x.toNat / 2 ^ w).testBit i = x.toNat.testBit (i + w) := by
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]
      have hsub_div : (x.toNat - 1) / 2 ^ w = x.toNat / 2 ^ w - 1 := by
        have hq1 : x.toNat - 1 = 2 ^ w * (x.toNat / 2 ^ w - 1) + (2 ^ w - 1) := by
          conv_lhs => rw [hq_eq]
          cases hq : x.toNat / 2 ^ w with
          | zero => omega
          | succ q' => simp [Nat.add_mul, Nat.mul_comm]; omega
        rw [hq1, Nat.mul_add_div hpow_w_pos,
          Nat.div_eq_of_lt (Nat.sub_lt hpow_w_pos Nat.zero_lt_one), Nat.add_zero]
      have hb2 : (x.toNat / 2 ^ w - 1).testBit i = (x.toNat - 1).testBit (i + w) := by
        rw [← hsub_div, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]
      rw [hb1, hb2, ← Nat.testBit_and, hand0, Nat.zero_testBit]
    have hshl : x = (x >>> UInt64.ofNat w) <<< UInt64.ofNat w := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftLeft, hshr, hw_toNat, Nat.mod_eq_of_lt hw64, Nat.shiftLeft_eq, ← hq_eq,
        Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 from x.toBitVec.isLt)]
    exact ⟨hx'ne, hpow', by rw [hshr]; exact hq_lt, Or.inr hw_toNat, hshl⟩
  · have hcond : ¬ ((x &&& UInt64.ofNat (2 ^ w - 1)) == 0) = true := by
      intro h; exact hmod (hcond_iff.mp h)
    rw [ite_eq_right hcond, ite_eq_right hcond]
    have hlt_w : x.toNat < 2 ^ w := by
      by_contra hge
      have hge' : 2 ^ w ≤ x.toNat := by omega
      have hq_pos : 0 < x.toNat / 2 ^ w := Nat.div_pos hge' hpow_w_pos
      have hm_pos : 0 < x.toNat % 2 ^ w := Nat.pos_of_ne_zero hmod
      have hsub_div : (x.toNat - 1) / 2 ^ w = x.toNat / 2 ^ w := by
        have hdm := Nat.div_add_mod x.toNat (2 ^ w)
        have hm_lt : x.toNat % 2 ^ w < 2 ^ w := Nat.mod_lt _ hpow_w_pos
        have hsub_eq : x.toNat - 1 = 2 ^ w * (x.toNat / 2 ^ w) + (x.toNat % 2 ^ w - 1) := by
          conv_lhs => rw [← hdm]
          exact Nat.add_sub_assoc hm_pos _
        rw [hsub_eq, Nat.mul_add_div hpow_w_pos,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hm_pos Nat.zero_lt_one) (Nat.le_of_lt hm_lt)),
          Nat.add_zero]
      have hdiv_and : (x.toNat &&& (x.toNat - 1)) / 2 ^ w = (x.toNat / 2 ^ w) &&& ((x.toNat - 1) / 2 ^ w) := by
        simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib]
      rw [hand0, Nat.zero_div, hsub_div, Nat.and_self] at hdiv_and
      omega
    refine ⟨hx0, hpow, hlt_w, Or.inl rfl, ?_⟩
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_shiftLeft, UInt64.toNat_zero, Nat.zero_mod, Nat.shiftLeft_zero]
    exact (Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 from x.toBitVec.isLt)).symm

private theorem u64_shl_add (a : UInt64) (d1 d2 : UInt64) (hsum : d1.toNat + d2.toNat < 64) :
    (a <<< d1) <<< d2 = a <<< (d1 + d2) := by
  have hd1 : d1.toNat % 64 = d1.toNat := Nat.mod_eq_of_lt (by omega)
  have hd2 : d2.toNat % 64 = d2.toNat := Nat.mod_eq_of_lt (by omega)
  have h12 : (d1 + d2).toNat = d1.toNat + d2.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h12m : (d1 + d2).toNat % 64 = d1.toNat + d2.toNat := by rw [h12, Nat.mod_eq_of_lt hsum]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftLeft, hd1, hd2, h12m, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← pow_add]

private theorem ctz64_spec (r : UInt64) (hr0 : r ≠ 0) (hpow : r &&& (r - 1) = 0) :
    (1 : UInt64) <<< ctz64 r = r ∧ (ctz64 r).toNat < 64 := by
  unfold ctz64
  dsimp only
  have s32 := ctz_halve 32 (by norm_num) (by norm_num) r hr0 hpow r.toBitVec.isLt
  dsimp only at s32
  rw [show UInt64.ofNat (2 ^ 32 - 1) = 0xFFFFFFFF from rfl, show UInt64.ofNat 32 = 32 from rfl] at s32
  obtain ⟨hx1, hp1, hlt1, hd1, heq1⟩ := s32
  set x1 := if (r &&& 0xFFFFFFFF) == 0 then r >>> 32 else r
  set d1 : UInt64 := if (r &&& 0xFFFFFFFF) == 0 then 32 else 0
  have s16 := ctz_halve 16 (by norm_num) (by norm_num) x1 hx1 hp1 hlt1
  dsimp only at s16
  rw [show UInt64.ofNat (2 ^ 16 - 1) = 0xFFFF from rfl, show UInt64.ofNat 16 = 16 from rfl] at s16
  obtain ⟨hx2, hp2, hlt2, hd2, heq2⟩ := s16
  set x2 := if (x1 &&& 0xFFFF) == 0 then x1 >>> 16 else x1
  set d2 : UInt64 := if (x1 &&& 0xFFFF) == 0 then 16 else 0
  have s8 := ctz_halve 8 (by norm_num) (by norm_num) x2 hx2 hp2 hlt2
  dsimp only at s8
  rw [show UInt64.ofNat (2 ^ 8 - 1) = 0xFF from rfl, show UInt64.ofNat 8 = 8 from rfl] at s8
  obtain ⟨hx3, hp3, hlt3, hd3, heq3⟩ := s8
  set x3 := if (x2 &&& 0xFF) == 0 then x2 >>> 8 else x2
  set d3 : UInt64 := if (x2 &&& 0xFF) == 0 then 8 else 0
  have s4 := ctz_halve 4 (by norm_num) (by norm_num) x3 hx3 hp3 hlt3
  dsimp only at s4
  rw [show UInt64.ofNat (2 ^ 4 - 1) = 0xF from rfl, show UInt64.ofNat 4 = 4 from rfl] at s4
  obtain ⟨hx4, hp4, hlt4, hd4, heq4⟩ := s4
  set x4 := if (x3 &&& 0xF) == 0 then x3 >>> 4 else x3
  set d4 : UInt64 := if (x3 &&& 0xF) == 0 then 4 else 0
  have s2 := ctz_halve 2 (by norm_num) (by norm_num) x4 hx4 hp4 hlt4
  dsimp only at s2
  rw [show UInt64.ofNat (2 ^ 2 - 1) = 0x3 from rfl, show UInt64.ofNat 2 = 2 from rfl] at s2
  obtain ⟨hx5, hp5, hlt5, hd5, heq5⟩ := s2
  set x5 := if (x4 &&& 0x3) == 0 then x4 >>> 2 else x4
  set d5 : UInt64 := if (x4 &&& 0x3) == 0 then 2 else 0
  have s1 := ctz_halve 1 (by norm_num) (by norm_num) x5 hx5 hp5 hlt5
  dsimp only at s1
  rw [show UInt64.ofNat (2 ^ 1 - 1) = 0x1 from rfl, show UInt64.ofNat 1 = 1 from rfl] at s1
  obtain ⟨hx6, _, hlt6, hd6, heq6⟩ := s1
  set x6 := if (x5 &&& 0x1) == 0 then x5 >>> 1 else x5
  set d6 : UInt64 := if (x5 &&& 0x1) == 0 then 1 else 0
  have hx6_one : x6 = 1 := by
    apply UInt64.toNat_inj.mp
    have hpos : 0 < x6.toNat := by
      by_contra h; apply hx6; apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_zero]; omega
    have hlt2' : x6.toNat < 2 := hlt6
    rw [show (1 : UInt64).toNat = 1 from rfl]; omega
  have hsum : d6.toNat + d5.toNat + d4.toNat + d3.toNat + d2.toNat + d1.toNat < 64 := by
    rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hd3 with h3 | h3 <;>
      rcases hd4 with h4 | h4 <;> rcases hd5 with h5 | h5 <;> rcases hd6 with h6 | h6 <;> omega
  have hk_nat : (d6 + d5 + d4 + d3 + d2 + d1).toNat =
      d6.toNat + d5.toNat + d4.toNat + d3.toNat + d2.toNat + d1.toNat := by
    simp only [UInt64.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have heq_all : r = (1 : UInt64) <<< (d6 + d5 + d4 + d3 + d2 + d1) := by
    rw [heq1, heq2, heq3, heq4, heq5, heq6, hx6_one]
    rw [u64_shl_add 1 d6 d5 (by omega), u64_shl_add 1 _ d4 (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega),
      u64_shl_add 1 _ d3 (by simp only [UInt64.toNat_add]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
      u64_shl_add 1 _ d2 (by simp only [UInt64.toNat_add]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
      u64_shl_add 1 _ d1 (by simp only [UInt64.toNat_add]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
  have h2 (a : UInt64) : (if (x1 &&& 0xFFFF) == 0 then a + 16 else a) = a + d2 := by
    change _ = a + if (x1 &&& 0xFFFF) == 0 then (16 : UInt64) else 0
    split_ifs <;> simp [UInt64.add_zero]
  have h3 (a : UInt64) : (if (x2 &&& 0xFF) == 0 then a + 8 else a) = a + d3 := by
    change _ = a + if (x2 &&& 0xFF) == 0 then (8 : UInt64) else 0
    split_ifs <;> simp [UInt64.add_zero]
  have h4 (a : UInt64) : (if (x3 &&& 0xF) == 0 then a + 4 else a) = a + d4 := by
    change _ = a + if (x3 &&& 0xF) == 0 then (4 : UInt64) else 0
    split_ifs <;> simp [UInt64.add_zero]
  have h5 (a : UInt64) : (if (x4 &&& 0x3) == 0 then a + 2 else a) = a + d5 := by
    change _ = a + if (x4 &&& 0x3) == 0 then (2 : UInt64) else 0
    split_ifs <;> simp [UInt64.add_zero]
  have h6 (a : UInt64) : (if (x5 &&& 0x1) == 0 then a + 1 else a) = a + d6 := by
    change _ = a + if (x5 &&& 0x1) == 0 then (1 : UInt64) else 0
    split_ifs <;> simp [UInt64.add_zero]
  have hcomm : d1 + d2 + d3 + d4 + d5 + d6 = d6 + d5 + d4 + d3 + d2 + d1 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add]
    congr 1; omega
  rw [h2 d1, h3 (d1 + d2), h4 (d1 + d2 + d3), h5 (d1 + d2 + d3 + d4), h6 (d1 + d2 + d3 + d4 + d5), hcomm]
  refine ⟨heq_all.symm, ?_⟩
  rw [hk_nat]
  exact hsum

private theorem fk_mul_pow2 (k : UInt64) (hk0 : 0 < k.toNat) (hk64 : k.toNat < 64) (a : UInt64) :
    Lvm.FK.mk (Lvm.FK.reduce (a <<< k) (a >>> (64 - k))) = Lvm.FK.mk (1 <<< k) * Lvm.FK.mk a := by
  change Lvm.FK.mk (Lvm.FK.reduce (a <<< k) (a >>> (64 - k))) =
    Lvm.FK.mul ⟨1 <<< k⟩ ⟨a⟩
  unfold Lvm.FK.mul
  dsimp only
  have hk_mod : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt hk64
  have hP1k : Lvm.FK.P ((1 : UInt64) <<< k) = Polynomial.X ^ k.toNat := by
    ext n
    rw [coeff_P, Polynomial.coeff_X_pow]
    simp only [UInt64.toBitVec_shiftLeft]
    have h1bv : (1 : UInt64).toBitVec = 1#64 := rfl
    rw [h1bv]
    simp [hk_mod]
    by_cases hnk : n = k.toNat
    · subst hnk; simp [hk64]
    · by_cases hlt : n < k.toNat
      · simp [hlt, hnk]
      · have hne0 : n - k.toNat ≠ 0 := by omega
        simp [hnk, hne0]
  have hlo : (Lvm.FK.clmul64 (1 <<< k) a).lo = a <<< k := by
    apply P_inj
    ext n
    by_cases hn : n < 64
    · rw [coeff_clmul64_lo _ _ hn, hP1k, Polynomial.coeff_X_pow_mul', coeff_P (a <<< k)]
      simp only [UInt64.toBitVec_shiftLeft]
      simp [hk_mod]
      by_cases hkn : k.toNat ≤ n
      · have h2 : n - k.toNat < 64 := by omega
        simp [hkn, coeff_P, hn, BitVec.getLsbD_eq_getElem h2]
      · simp [hkn]
    · rw [coeff_P_of_ge _ (by omega), coeff_P_of_ge _ (by omega)]
  have hhi : (Lvm.FK.clmul64 (1 <<< k) a).hi = a >>> (64 - k) := by
    apply P_inj
    ext n
    by_cases hn : n < 64
    · rw [coeff_clmul64_hi, hP1k, Polynomial.coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun h => absurd h (by omega)), coeff_P (a >>> (64 - k))]
      simp only [UInt64.toBitVec_shiftRight]
      simp [coeff_P]
      have heq : n + 64 - k.toNat = 64 - k.toNat + n := by omega
      have hmod' : (18446744073709551616 - k.toNat) % 64 = 64 - k.toNat := by omega
      rw [heq, hmod']
    · rw [coeff_P_of_ge _ (by omega), coeff_P_of_ge _ (by omega)]
  rw [hlo, hhi]

private theorem fe2_mul_fk_re0 (rv : UInt64) (s : FE2) :
    (⟨⟨rv⟩, 0⟩ : FE2) * s = ⟨⟨rv⟩ * s.re, ⟨rv⟩ * s.im⟩ := by
  change FE2.mul ⟨⟨rv⟩, 0⟩ s = ⟨⟨rv⟩ * s.re, ⟨rv⟩ * s.im⟩
  unfold FE2.mul
  apply fe2_ext_val <;> dsimp only
  · have : (⟨rv⟩ * s.re + (0 : Lvm.FK) * s.im) = ⟨rv⟩ * s.re := by ring
    rw [this]
  · have h2 : (2 : Lvm.FK) = 0 := by decide
    have : (((⟨rv⟩ : Lvm.FK) + 0) * (s.re + s.im) + ⟨rv⟩ * s.re + 0 * s.im + Lvm.FK.x * (0 * s.im)) =
        ⟨rv⟩ * s.im := by
      ring_nf; rw [h2, mul_zero, zero_add]
    rw [this]

@[noinline] private def m2U_ni (a b : @& FE2) : U6 := m2U a b
@[noinline] private def m2UK_ni (ar : UInt64) (b : @& FE2) : U6 := m2UK ar b
@[noinline] private def prepGF2 (r im : UInt64) : GatherFactor := prepareGatherFactor ⟨⟨r⟩, ⟨im⟩⟩
@[noinline] private def sumMulFinish (u0r u0im l0 l1 lm h0 h1 hm : UInt64) : GatherFactor :=
  let f := U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
  prepareGatherFactor ⟨⟨u0r ^^^ f.re.val⟩, ⟨u0im ^^^ f.im.val⟩⟩

/-- Second phase of `coeffGrps` (non-`pow2` / general elements): keeps `cg.2.size = 1` borrowed
(`ZERO lean_inc/dec`) and inlines `m2UK`/`m2U` (`ZERO U6` heap allocs) on the 97% hot path. -/
@[specialize] private def sumMulGrpsGF (wLo : @& Array FE2) (grps : @& Array (FE2 × Array ℕ)) (i : ℕ)
    (u0r u0im l0 l1 lm h0 h1 hm : UInt64) : GatherFactor :=
  if h : i < grps.size then
    let cg := grps[i]
    let c := cg.1
    if hsz1 : cg.2.size = 1 then
      let idx0 := cg.2[0]'(by omega)
      if hw0 : idx0 < wLo.size then
        let s := wLo[idx0]
        if c.im.val == 0 then
          if c.re.val == 1 then
            sumMulGrpsGF wLo grps (i + 1) (u0r ^^^ s.re.val) (u0im ^^^ s.im.val) l0 l1 lm h0 h1 hm
          else
            let u := m2UK c.re.val s
            sumMulGrpsGF wLo grps (i + 1) u0r u0im
              (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
        else if c.re.val == 0 && c.im.val == 1 then
          let sx := KT.mX s
          sumMulGrpsGF wLo grps (i + 1) (u0r ^^^ sx.re.val) (u0im ^^^ sx.im.val) l0 l1 lm h0 h1 hm
        else
          let u := m2U c s
          sumMulGrpsGF wLo grps (i + 1) u0r u0im
            (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
      else sumMulGrpsGF wLo grps (i + 1) u0r u0im l0 l1 lm h0 h1 hm
    else
      let s := sumXorIdx wLo cg.2 0 0 0
      if c.im.val == 0 then
        if c.re.val == 1 then
          sumMulGrpsGF wLo grps (i + 1) (u0r ^^^ s.re.val) (u0im ^^^ s.im.val) l0 l1 lm h0 h1 hm
        else
          let u := m2UK_ni c.re.val s
          sumMulGrpsGF wLo grps (i + 1) u0r u0im
            (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
      else if c.re.val == 0 && c.im.val == 1 then
        let sx := KT.mX s
        sumMulGrpsGF wLo grps (i + 1) (u0r ^^^ sx.re.val) (u0im ^^^ sx.im.val) l0 l1 lm h0 h1 hm
      else
        let u := m2U_ni c s
        sumMulGrpsGF wLo grps (i + 1) u0r u0im
          (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
  else
    sumMulFinish u0r u0im l0 l1 lm h0 h1 hm
termination_by grps.size - i

private theorem sumMulGrpsGF_go (wLo : Array FE2) (grps : Array (FE2 × Array ℕ)) :
    ∀ (d i : ℕ) (u0r u0im l0 l1 lm h0 h1 hm : UInt64), grps.size - i = d →
      sumMulGrpsGF wLo grps i u0r u0im l0 l1 lm h0 h1 hm =
        prepareGatherFactor ((⟨⟨u0r⟩, ⟨u0im⟩⟩ : FE2) + (U6.mk l0 l1 lm h0 h1 hm).fin +
          ((grps.toList.drop i).map fun cg => cg.1 * sumXorIdx wLo cg.2 0 0 0).sum)
  | 0, i, u0r, u0im, l0, l1, lm, h0, h1, hm, hd => by
    rw [sumMulGrpsGF, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    simp only [sumMulFinish, List.map_nil, List.sum_nil, add_zero]
    rfl
  | d + 1, i, u0r, u0im, l0, l1, lm, h0, h1, hm, hd => by
    have hi : i < grps.size := by omega
    rw [sumMulGrpsGF, dite_eq_left hi]; dsimp only
    rw [List.drop_eq_getElem_cons (by simpa using hi), Array.getElem_toList]
    simp only [List.map_cons, List.sum_cons]
    set s := sumXorIdx wLo grps[i].2 0 0 0
    set rv := grps[i].1.re.val
    set iv := grps[i].1.im.val
    have hcg1 : grps[i].1 = ⟨⟨rv⟩, ⟨iv⟩⟩ := rfl
    have hstep : ∀ (x : FE2), x = s →
        (if iv = 0 then
          if rv = 1 then
            sumMulGrpsGF wLo grps (i + 1) (u0r ^^^ x.re.val) (u0im ^^^ x.im.val) l0 l1 lm h0 h1 hm
          else
            let u := m2UK rv x
            sumMulGrpsGF wLo grps (i + 1) u0r u0im
              (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
        else if rv = 0 ∧ iv = 1 then
          let sx := KT.mX x
          sumMulGrpsGF wLo grps (i + 1) (u0r ^^^ sx.re.val) (u0im ^^^ sx.im.val) l0 l1 lm h0 h1 hm
        else
          let u := m2U grps[i].1 x
          sumMulGrpsGF wLo grps (i + 1) u0r u0im
            (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)) =
        prepareGatherFactor ((⟨⟨u0r⟩, ⟨u0im⟩⟩ : FE2) + (U6.mk l0 l1 lm h0 h1 hm).fin +
          (grps[i].1 * s + ((grps.toList.drop (i + 1)).map fun cg => cg.1 * sumXorIdx wLo cg.2 0 0 0).sum)) := by
      intro x hx
      subst hx
      by_cases him0 : iv = 0
      · rw [ite_eq_left him0]
        by_cases hre1 : rv = 1
        · rw [ite_eq_left hre1, sumMulGrpsGF_go wLo grps d (i + 1) _ _ l0 l1 lm h0 h1 hm (by omega)]
          congr 1
          have h1 : grps[i].1 = 1 := by rw [hcg1, hre1, him0]; rfl
          rw [h1, one_mul]
          have hadd : (⟨⟨u0r ^^^ s.re.val⟩, ⟨u0im ^^^ s.im.val⟩⟩ : FE2) = ⟨⟨u0r⟩, ⟨u0im⟩⟩ + s := rfl
          rw [hadd]; ring
        · rw [ite_eq_right hre1, sumMulGrpsGF_go wLo grps d (i + 1) u0r u0im _ _ _ _ _ _ (by omega)]
          congr 1
          have hadd : U6.mk (l0 ^^^ (m2UK rv s).l0) (l1 ^^^ (m2UK rv s).l1) (lm ^^^ (m2UK rv s).lm)
              (h0 ^^^ (m2UK rv s).h0) (h1 ^^^ (m2UK rv s).h1) (hm ^^^ (m2UK rv s).hm) =
              (U6.mk l0 l1 lm h0 h1 hm).add (m2UK rv s) := rfl
          rw [hadd, fin_add, fin_m2UK_eq rv s, hcg1, him0,
            show (⟨⟨rv⟩, ⟨(0 : UInt64)⟩⟩ : FE2) = ⟨⟨rv⟩, 0⟩ from rfl]; ring
      · rw [ite_eq_right him0]
        by_cases hx : rv = 0 ∧ iv = 1
        · rw [ite_eq_left hx, sumMulGrpsGF_go wLo grps d (i + 1) _ _ l0 l1 lm h0 h1 hm (by omega)]
          congr 1
          have hadd : (⟨⟨u0r ^^^ (KT.mX s).re.val⟩, ⟨u0im ^^^ (KT.mX s).im.val⟩⟩ : FE2) =
              ⟨⟨u0r⟩, ⟨u0im⟩⟩ + KT.mX s := rfl
          rw [hadd, KT.mX_eq s, hcg1, hx.1, hx.2,
            show ({ re := { val := (0 : UInt64) }, im := { val := (1 : UInt64) } } : FE2) = { re := 0, im := 1 } from rfl]
          ring
        · rw [ite_eq_right hx, sumMulGrpsGF_go wLo grps d (i + 1) u0r u0im _ _ _ _ _ _ (by omega)]
          congr 1
          have hadd : U6.mk (l0 ^^^ (m2U grps[i].1 s).l0) (l1 ^^^ (m2U grps[i].1 s).l1)
              (lm ^^^ (m2U grps[i].1 s).lm) (h0 ^^^ (m2U grps[i].1 s).h0)
              (h1 ^^^ (m2U grps[i].1 s).h1) (hm ^^^ (m2U grps[i].1 s).hm) =
              (U6.mk l0 l1 lm h0 h1 hm).add (m2U grps[i].1 s) := rfl
          rw [hadd, fin_add, fin_m2U_eq]; ring
    by_cases hsz1 : grps[i].2.size = 1
    · rw [dite_eq_left hsz1]
      by_cases hw0 : grps[i].2[0] < wLo.size
      · rw [dite_eq_left hw0]
        have hs1 : wLo[grps[i].2[0]] = s := by
          have hget : wLo[grps[i].2[0]] = wLo.getD (grps[i].2[0]'(by omega)) 0 := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw0]
          rw [hget]; exact sumXorIdx_singleton wLo grps[i].2 hsz1
        have hbr := hstep wLo[grps[i].2[0]] hs1
        simpa only [beq_iff_eq, Bool.and_eq_true] using hbr
      · rw [dite_eq_right hw0, sumMulGrpsGF_go wLo grps d (i + 1) u0r u0im l0 l1 lm h0 h1 hm (by omega)]
        have hs0 : s = 0 := by
          dsimp only [s]
          rw [← sumXorIdx_singleton wLo grps[i].2 hsz1]
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hw0)]
        rw [hs0, mul_zero, zero_add]
    · rw [dite_eq_right hsz1]
      have hbr := hstep s rfl
      have hm_ni : m2UK_ni rv s = m2UK rv s := rfl
      have hm2_ni : m2U_ni grps[i].1 s = m2U grps[i].1 s := rfl
      simpa only [beq_iff_eq, Bool.and_eq_true, hm_ni, hm2_ni] using hbr

@[specialize] private def sumMulGrpsGFU (wLo : @& Array FE2) (grps : @& Array (FE2 × Array ℕ))
    (i rem : USize) (hrem : i.toNat + rem.toNat ≤ grps.size) (hG : grps.size < 1073741824)
    (hW : wLo.size < 1073741824) (u0r u0im l0 l1 lm h0 h1 hm : UInt64) : GatherFactor :=
  if h0r : rem == 0 then
    sumMulFinish u0r u0im l0 l1 lm h0 h1 hm
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    let cg := grps.uget i (by omega)
    let c := cg.1
    if hsz1 : cg.2.size = 1 then
      let idx0 := cg.2.uget 0 (by rw [USize.toNat_zero]; omega)
      if hw0 : idx0 < wLo.size then
        have hw0U : (USize.ofNat idx0).toNat < wLo.size := by
          rw [usize_toNat_ofNat_lt idx0 (by omega)]; exact hw0
        let s := wLo.uget (USize.ofNat idx0) hw0U
        if c.im.val == 0 then
          if c.re.val == 1 then
            sumMulGrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
              (u0r ^^^ s.re.val) (u0im ^^^ s.im.val) l0 l1 lm h0 h1 hm
          else
            let u := m2UK c.re.val s
            sumMulGrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW u0r u0im
              (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
        else if c.re.val == 0 && c.im.val == 1 then
          let sx := KT.mX s
          sumMulGrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
            (u0r ^^^ sx.re.val) (u0im ^^^ sx.im.val) l0 l1 lm h0 h1 hm
        else
          let u := m2U c s
          sumMulGrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW u0r u0im
            (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
      else sumMulGrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW u0r u0im l0 l1 lm h0 h1 hm
    else
      let s := sumXorIdx wLo cg.2 0 0 0
      if c.im.val == 0 then
        if c.re.val == 1 then
          sumMulGrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
            (u0r ^^^ s.re.val) (u0im ^^^ s.im.val) l0 l1 lm h0 h1 hm
        else
          let u := m2UK_ni c.re.val s
          sumMulGrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW u0r u0im
            (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
      else if c.re.val == 0 && c.im.val == 1 then
        let sx := KT.mX s
        sumMulGrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
          (u0r ^^^ sx.re.val) (u0im ^^^ sx.im.val) l0 l1 lm h0 h1 hm
      else
        let u := m2U_ni c s
        sumMulGrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW u0r u0im
          (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
termination_by rem.toNat

private theorem sumMulGrpsGFU_eq (wLo : Array FE2) (grps : Array (FE2 × Array ℕ))
    (hG : grps.size < 1073741824) (hW : wLo.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat = grps.size)
      (u0r u0im l0 l1 lm h0 h1 hm : UInt64), rem.toNat = d →
      sumMulGrpsGFU wLo grps i rem (by omega) hG hW u0r u0im l0 l1 lm h0 h1 hm =
        sumMulGrpsGF wLo grps i.toNat u0r u0im l0 l1 lm h0 h1 hm := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem u0r u0im l0 l1 lm h0 h1 hm hd
    rw [sumMulGrpsGFU, sumMulGrpsGF]
    by_cases h0r : (rem == 0) = true
    · have hrz : rem.toNat = 0 := by rw [beq_iff_eq.mp h0r, USize.toNat_zero]
      rw [dite_eq_left h0r, dite_eq_right (by omega)]
    · have hrem1 : 1 ≤ rem.toNat := by
        by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
      have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
      have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
      rw [dite_eq_right h0r, dite_eq_left (show i.toNat < grps.size by omega)]
      dsimp only [Array.uget]
      by_cases hsz1 : grps[i.toNat].2.size = 1
      · rw [dite_eq_left hsz1, dite_eq_left hsz1]
        simp only [USize.toNat_zero]
        by_cases hw0 : grps[i.toNat].2[0] < wLo.size
        · rw [dite_eq_left hw0, dite_eq_left hw0]
          have hw0U : (USize.ofNat grps[i.toNat].2[0]).toNat = grps[i.toNat].2[0] :=
            usize_toNat_ofNat_lt _ (by omega)
          simp only [hw0U]
          split <;> [split; split] <;>
            [rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ _ _ rfl, hi1];
             rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ _ _ rfl, hi1];
             rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ _ _ rfl, hi1];
             rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ _ _ rfl, hi1]]
        · rw [dite_eq_right hw0, dite_eq_right hw0]
          rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ _ _ rfl, hi1]
      · rw [dite_eq_right hsz1, dite_eq_right hsz1]
        split <;> [split; split] <;>
          [rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ _ _ rfl, hi1];
           rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ _ _ rfl, hi1];
           rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ _ _ rfl, hi1];
           rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ _ _ rfl, hi1]]

/-- First phase of `coeffGrps`: register-only `pow2` shift-only loop (only 4 `UInt64` accumulators,
zero stack spills, borrowed `wLo[idx0]` with zero `lean_inc`/`lean_dec`), switching to `sumMulGrpsGF`
at the first non-`pow2` group. -/
@[specialize] private def sumPow2GrpsGF (wLo : @& Array FE2) (grps : @& Array (FE2 × Array ℕ)) (i : ℕ)
    (u0r u0im u0rh u0ih : UInt64) : GatherFactor :=
  if h : i < grps.size then
    let cg := grps[i]
    let c := cg.1
    if hpow : (c.im.val == 0) && (c.re.val != 0) && ((c.re.val &&& (c.re.val - 1)) == 0) then
      if h1 : cg.2.size = 1 then
        let idx0 := cg.2[0]'(by omega)
        if h0 : idx0 < wLo.size then
          let s := wLo[idx0]
          if c.re.val == 1 then
            sumPow2GrpsGF wLo grps (i + 1) (u0r ^^^ s.re.val) (u0im ^^^ s.im.val) u0rh u0ih
          else
            let k := ctz64 c.re.val
            let k' := (64 : UInt64) - k
            sumPow2GrpsGF wLo grps (i + 1)
              (u0r ^^^ (s.re.val <<< k)) (u0im ^^^ (s.im.val <<< k))
              (u0rh ^^^ (s.re.val >>> k')) (u0ih ^^^ (s.im.val >>> k'))
        else sumPow2GrpsGF wLo grps (i + 1) u0r u0im u0rh u0ih
      else
        let s := sumXorIdx wLo cg.2 0 0 0
        if c.re.val == 1 then
          sumPow2GrpsGF wLo grps (i + 1) (u0r ^^^ s.re.val) (u0im ^^^ s.im.val) u0rh u0ih
        else
          let k := ctz64 c.re.val
          let k' := (64 : UInt64) - k
          sumPow2GrpsGF wLo grps (i + 1)
            (u0r ^^^ (s.re.val <<< k)) (u0im ^^^ (s.im.val <<< k))
            (u0rh ^^^ (s.re.val >>> k')) (u0ih ^^^ (s.im.val >>> k'))
    else
      sumMulGrpsGF wLo grps i (FK.reduce u0r u0rh) (FK.reduce u0im u0ih) 0 0 0 0 0 0
  else
    prepGF2 (FK.reduce u0r u0rh) (FK.reduce u0im u0ih)
termination_by grps.size - i

private theorem sumPow2GrpsGF_go (wLo : Array FE2) (grps : Array (FE2 × Array ℕ)) :
    ∀ (d i : ℕ) (u0r u0im u0rh u0ih : UInt64), grps.size - i = d →
      sumPow2GrpsGF wLo grps i u0r u0im u0rh u0ih =
        prepareGatherFactor ((⟨⟨FK.reduce u0r u0rh⟩, ⟨FK.reduce u0im u0ih⟩⟩ : FE2) +
          ((grps.toList.drop i).map fun cg => cg.1 * sumXorIdx wLo cg.2 0 0 0).sum)
  | 0, i, u0r, u0im, u0rh, u0ih, hd => by
    rw [sumPow2GrpsGF, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    simp only [prepGF2, List.map_nil, List.sum_nil, add_zero]
  | d + 1, i, u0r, u0im, u0rh, u0ih, hd => by
    have hi : i < grps.size := by omega
    rw [sumPow2GrpsGF, dite_eq_left hi]; dsimp only
    set rv := grps[i].1.re.val
    set iv := grps[i].1.im.val
    have hcg1 : grps[i].1 = ⟨⟨rv⟩, ⟨iv⟩⟩ := rfl
    by_cases hpow : iv = 0 ∧ rv ≠ 0 ∧ rv &&& (rv - 1) = 0
    · obtain ⟨him0, hne0, hpow0⟩ := hpow
      have hpowB : ((iv == 0) && (rv != 0) && ((rv &&& (rv - 1)) == 0)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨him0, hne0⟩, hpow0⟩
      rw [dite_eq_left hpowB]
      rw [List.drop_eq_getElem_cons (by simpa using hi), Array.getElem_toList]
      simp only [List.map_cons, List.sum_cons]
      set s := sumXorIdx wLo grps[i].2 0 0 0
      have hpowStep : ∀ (x : FE2), x = s →
          (if rv == 1 then
            sumPow2GrpsGF wLo grps (i + 1) (u0r ^^^ x.re.val) (u0im ^^^ x.im.val) u0rh u0ih
          else
            let k := ctz64 rv
            let k' := (64 : UInt64) - k
            sumPow2GrpsGF wLo grps (i + 1)
              (u0r ^^^ (x.re.val <<< k)) (u0im ^^^ (x.im.val <<< k))
              (u0rh ^^^ (x.re.val >>> k')) (u0ih ^^^ (x.im.val >>> k'))) =
          prepareGatherFactor ((⟨⟨FK.reduce u0r u0rh⟩, ⟨FK.reduce u0im u0ih⟩⟩ : FE2) +
            (grps[i].1 * s + ((grps.toList.drop (i + 1)).map fun cg => cg.1 * sumXorIdx wLo cg.2 0 0 0).sum)) := by
        intro x hx; subst hx
        by_cases hre1 : rv = 1
        · have hreB : (rv == 1) = true := by simp [hre1]
          rw [ite_eq_left hreB, sumPow2GrpsGF_go wLo grps d (i + 1) _ _ u0rh u0ih (by omega)]
          congr 1
          have h1 : grps[i].1 = 1 := by rw [hcg1, hre1, him0]; rfl
          rw [h1, one_mul]
          have hadd : (⟨⟨FK.reduce (u0r ^^^ s.re.val) u0rh⟩, ⟨FK.reduce (u0im ^^^ s.im.val) u0ih⟩⟩ : FE2) =
              ⟨⟨FK.reduce u0r u0rh⟩, ⟨FK.reduce u0im u0ih⟩⟩ + s := by
            apply fe2_ext_val
            · change Lvm.FK.reduce (u0r ^^^ s.re.val) u0rh = Lvm.FK.reduce u0r u0rh ^^^ s.re.val
              rw [show u0rh = u0rh ^^^ 0 from UInt64.xor_zero.symm, reduce_xor, reduce_lo]; simp
            · change Lvm.FK.reduce (u0im ^^^ s.im.val) u0ih = Lvm.FK.reduce u0im u0ih ^^^ s.im.val
              rw [show u0ih = u0ih ^^^ 0 from UInt64.xor_zero.symm, reduce_xor, reduce_lo]; simp
          rw [hadd]; ring
        · have hreB : ¬ (rv == 1) = true := by simpa [beq_iff_eq] using hre1
          rw [ite_eq_right hreB, sumPow2GrpsGF_go wLo grps d (i + 1) _ _ _ _ (by omega)]
          congr 1
          obtain ⟨hsh, hk64⟩ := ctz64_spec rv hne0 hpow0
          have hk0 : 0 < (ctz64 rv).toNat := by
            by_contra hk0'
            have hkz : (ctz64 rv).toNat = 0 := by omega
            have hkz' : ctz64 rv = 0 := UInt64.toNat_inj.mp hkz
            rw [hkz'] at hsh
            exact hre1 hsh.symm
          have hfr := fk_mul_pow2 (ctz64 rv) hk0 hk64 s.re.val
          have hfi := fk_mul_pow2 (ctz64 rv) hk0 hk64 s.im.val
          rw [hsh] at hfr hfi
          have hadd : (⟨⟨FK.reduce (u0r ^^^ (s.re.val <<< ctz64 rv)) (u0rh ^^^ (s.re.val >>> (64 - ctz64 rv)))⟩,
              ⟨FK.reduce (u0im ^^^ (s.im.val <<< ctz64 rv)) (u0ih ^^^ (s.im.val >>> (64 - ctz64 rv)))⟩⟩ : FE2) =
              ⟨⟨FK.reduce u0r u0rh⟩, ⟨FK.reduce u0im u0ih⟩⟩ + (⟨⟨rv⟩, 0⟩ : FE2) * s := by
            rw [fe2_mul_fk_re0]
            apply fe2_ext_val
            · change FK.reduce (u0r ^^^ (s.re.val <<< ctz64 rv)) (u0rh ^^^ (s.re.val >>> (64 - ctz64 rv))) =
                FK.reduce u0r u0rh ^^^ (⟨rv⟩ * s.re).val
              rw [reduce_xor]; congr 1; exact congrArg FK.val hfr
            · change FK.reduce (u0im ^^^ (s.im.val <<< ctz64 rv)) (u0ih ^^^ (s.im.val >>> (64 - ctz64 rv))) =
                FK.reduce u0im u0ih ^^^ (⟨rv⟩ * s.im).val
              rw [reduce_xor]; congr 1; exact congrArg FK.val hfi
          rw [hadd, hcg1, him0, show (⟨⟨rv⟩, ⟨(0 : UInt64)⟩⟩ : FE2) = ⟨⟨rv⟩, 0⟩ from rfl]; ring
      by_cases h1 : grps[i].2.size = 1
      · rw [dite_eq_left h1]
        by_cases h0 : grps[i].2[0] < wLo.size
        · rw [dite_eq_left h0]
          have hs1 : wLo[grps[i].2[0]] = s := by
            have hget : wLo[grps[i].2[0]] = wLo.getD (grps[i].2[0]'(by omega)) 0 := by
              simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0]
            rw [hget]; exact sumXorIdx_singleton wLo grps[i].2 h1
          exact hpowStep wLo[grps[i].2[0]] hs1
        · rw [dite_eq_right h0, sumPow2GrpsGF_go wLo grps d (i + 1) u0r u0im u0rh u0ih (by omega)]
          have hs0 : s = 0 := by
            dsimp only [s]
            rw [← sumXorIdx_singleton wLo grps[i].2 h1]
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt h0)]
          rw [hs0, mul_zero, zero_add]
      · rw [dite_eq_right h1]
        exact hpowStep s rfl
    · have hpowB : ¬ ((iv == 0) && (rv != 0) && ((rv &&& (rv - 1)) == 0)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc]; exact hpow
      rw [dite_eq_right hpowB, sumMulGrpsGF_go wLo grps _ i _ _ 0 0 0 0 0 0 rfl,
        show U6.mk 0 0 0 0 0 0 = U6.zero from rfl, fin_zero, add_zero]

@[specialize] private def sumPow2GrpsGFU (wLo : @& Array FE2) (grps : @& Array (FE2 × Array ℕ))
    (i rem : USize) (hrem : i.toNat + rem.toNat ≤ grps.size) (hG : grps.size < 1073741824)
    (hW : wLo.size < 1073741824) (u0r u0im u0rh u0ih : UInt64) : GatherFactor :=
  if h0r : rem == 0 then
    prepGF2 (FK.reduce u0r u0rh) (FK.reduce u0im u0ih)
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    let cg := grps.uget i (by omega)
    let c := cg.1
    if hpow : (c.im.val == 0) && (c.re.val != 0) && ((c.re.val &&& (c.re.val - 1)) == 0) then
      if h1 : cg.2.size = 1 then
        let idx0 := cg.2.uget 0 (by rw [USize.toNat_zero]; omega)
        if h0 : idx0 < wLo.size then
          have h0U : (USize.ofNat idx0).toNat < wLo.size := by
            rw [usize_toNat_ofNat_lt idx0 (by omega)]; exact h0
          let s := wLo.uget (USize.ofNat idx0) h0U
          if c.re.val == 1 then
            sumPow2GrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
              (u0r ^^^ s.re.val) (u0im ^^^ s.im.val) u0rh u0ih
          else
            let k := ctz64 c.re.val
            let k' := (64 : UInt64) - k
            sumPow2GrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
              (u0r ^^^ (s.re.val <<< k)) (u0im ^^^ (s.im.val <<< k))
              (u0rh ^^^ (s.re.val >>> k')) (u0ih ^^^ (s.im.val >>> k'))
        else sumPow2GrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW u0r u0im u0rh u0ih
      else
        let s := sumXorIdx wLo cg.2 0 0 0
        if c.re.val == 1 then
          sumPow2GrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
            (u0r ^^^ s.re.val) (u0im ^^^ s.im.val) u0rh u0ih
        else
          let k := ctz64 c.re.val
          let k' := (64 : UInt64) - k
          sumPow2GrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
            (u0r ^^^ (s.re.val <<< k)) (u0im ^^^ (s.im.val <<< k))
            (u0rh ^^^ (s.re.val >>> k')) (u0ih ^^^ (s.im.val >>> k'))
    else
      sumMulGrpsGFU wLo grps i rem hrem hG hW (FK.reduce u0r u0rh) (FK.reduce u0im u0ih) 0 0 0 0 0 0
termination_by rem.toNat

private theorem sumPow2GrpsGFU_eq (wLo : Array FE2) (grps : Array (FE2 × Array ℕ))
    (hG : grps.size < 1073741824) (hW : wLo.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat = grps.size)
      (u0r u0im u0rh u0ih : UInt64), rem.toNat = d →
      sumPow2GrpsGFU wLo grps i rem (by omega) hG hW u0r u0im u0rh u0ih =
        sumPow2GrpsGF wLo grps i.toNat u0r u0im u0rh u0ih := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem u0r u0im u0rh u0ih hd
    rw [sumPow2GrpsGFU, sumPow2GrpsGF]
    by_cases h0r : (rem == 0) = true
    · have hrz : rem.toNat = 0 := by rw [beq_iff_eq.mp h0r, USize.toNat_zero]
      rw [dite_eq_left h0r, dite_eq_right (by omega)]
    · have hrem1 : 1 ≤ rem.toNat := by
        by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
      have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
      have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
      rw [dite_eq_right h0r, dite_eq_left (show i.toNat < grps.size by omega)]
      dsimp only [Array.uget]
      by_cases hpow : (grps[i.toNat].1.im.val == 0 && grps[i.toNat].1.re.val != 0 &&
          (grps[i.toNat].1.re.val &&& (grps[i.toNat].1.re.val - 1)) == 0) = true
      · rw [dite_eq_left hpow, dite_eq_left hpow]
        by_cases h1 : grps[i.toNat].2.size = 1
        · rw [dite_eq_left h1, dite_eq_left h1]
          simp only [USize.toNat_zero]
          by_cases h0 : grps[i.toNat].2[0] < wLo.size
          · rw [dite_eq_left h0, dite_eq_left h0]
            have h0U : (USize.ofNat grps[i.toNat].2[0]).toNat = grps[i.toNat].2[0] :=
              usize_toNat_ofNat_lt _ (by omega)
            simp only [h0U]
            split <;>
              [rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ rfl, hi1];
               rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ rfl, hi1]]
          · rw [dite_eq_right h0, dite_eq_right h0]
            rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ rfl, hi1]
        · rw [dite_eq_right h1, dite_eq_right h1]
          split <;>
            [rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ rfl, hi1];
             rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ _ _ rfl, hi1]]
      · rw [dite_eq_right hpow, dite_eq_right hpow]
        exact sumMulGrpsGFU_eq wLo grps hG hW rem.toNat i rem hrem _ _ 0 0 0 0 0 0 rfl

@[inline] private def sumPow2GrpsEntry (wLo : @& Array FE2) (grps : @& Array (FE2 × Array ℕ))
    (r im : UInt64) : GatherFactor :=
  if grps.size == 0 then prepGF2 r im
  else if hU : grps.size < 1073741824 ∧ wLo.size < 1073741824 then
    have hrem : (0 : USize).toNat + (USize.ofNat grps.size).toNat ≤ grps.size := by
      rw [USize.toNat_zero, usize_toNat_ofNat_lt grps.size (by omega), Nat.zero_add]
    sumPow2GrpsGFU wLo grps 0 (USize.ofNat grps.size) hrem hU.1 hU.2 r im 0 0
  else sumPow2GrpsGF wLo grps 0 r im 0 0

private theorem sumPow2GrpsEntry_eq (wLo : Array FE2) (grps : Array (FE2 × Array ℕ)) (r im : UInt64) :
    sumPow2GrpsEntry wLo grps r im =
      if grps.size == 0 then prepGF2 r im else sumPow2GrpsGF wLo grps 0 r im 0 0 := by
  unfold sumPow2GrpsEntry
  split
  · rfl
  · split
    · rename_i hU
      have hsz : (USize.ofNat grps.size).toNat = grps.size := usize_toNat_ofNat_lt grps.size (by omega)
      rw [sumPow2GrpsGFU_eq wLo grps hU.1 hU.2 grps.size 0 (USize.ofNat grps.size)
        (by rw [USize.toNat_zero, hsz, Nat.zero_add]) r im 0 0 hsz, USize.toNat_zero]
    · rfl


def finish (w : Array FE2) (u : FE2) (cs : Array (FE2 × Array Nat)) : GatherFactor :=
  sumPow2GrpsEntry w cs u.re.val u.im.val

theorem finish_eq (w : Array FE2) (u : FE2) (cs : Array (FE2 × Array Nat)) :
    finish w u cs = prepareGatherFactor
      (u + (cs.toList.map fun cg => cg.1 * sumXorIdx w cg.2 0 0 0).sum) := by
  rcases u with ⟨⟨r⟩,⟨im⟩⟩
  rw [finish, sumPow2GrpsEntry_eq]
  by_cases h : cs.size = 0
  · have hc : cs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    simp [hc,h,prepGF2]
  · simp only [beq_iff_eq, h, ↓reduceIte]
    rw [sumPow2GrpsGF_go w cs _ 0 r im 0 0 rfl]
    simp [reduce_lo]
end CoefficientRuns


private theorem finishCoefficients_eq (w : Array FE2) (u : FE2) (cs : Array (FE2 × Array Nat)) :
    CoefficientRuns.finish w u cs = prepareGatherFactor (addCoefficients w u cs) := by
  rw [CoefficientRuns.finish_eq]
  unfold addCoefficients
  split
  · rename_i h
    have hc : cs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    simp [hc]
  · simp only [sumArrU_eq, fin_applyLowCoeff, groupValue_eq]

def mapLo2L (ps : Array LoPat2L) (r : UnitRanges) (w : Array FE2) : Array GatherFactor :=
  let weights := padWeights w
  if r.coefficients.isEmpty then
    Array.ofFn fun i : Fin ps.size => prepareGatherFactor (rangeSum r weights i.val)
  else
    Array.ofFn fun i : Fin ps.size => prepareGatherFactor
      (addFlat w r.cwords (rangeSum r weights i.val) (r.cends.getD i.val 0) (r.cends.getD (i.val + 1) 0))

theorem mapLo2L_eq (ps : Array LoPat2L) (r : UnitRanges) (w : Array FE2)
    (hok : validUnitRanges ps r = true) :
    mapLo2L ps r w = ps.map (fun p => prepareGatherFactor (evalLoPat w p)) := by
  simp only [validUnitRanges, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  have he (i : Fin ps.size) := hok i.val (List.mem_range.mpr i.isLt)
  unfold mapLo2L
  dsimp only
  split
  · rename_i h
    have hc : r.coefficients = #[] := Array.isEmpty_iff.mp h
    apply Array.ext
    · simp
    · intro i ha hb
      have hi : i < ps.size := by simpa using hb
      obtain ⟨⟨hu, hg⟩, -⟩ := he ⟨i, hi⟩
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at hu hg
      rw [hc] at hg
      simp at hg
      simp [evalLoPat, ← hg, rangeSum_eq, hu, sumXorIdx_eq]
  · apply Array.ext
    · simp
    · intro i ha hb
      have hi : i < ps.size := by simpa using hb
      obtain ⟨⟨hu, -⟩, hf⟩ := he ⟨i, hi⟩
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at hu
      have hp : ps.getD i default = ps[i] := by simp [Array.getD_eq_getD_getElem?, hi]
      change flatDecode r.cwords r.cwords.size (r.cends.getD i 0) (r.cends.getD (i + 1) 0) =
        (ps.getD i default).coeffGrps.toList at hf
      rw [hp] at hf
      simp only [Array.getElem_ofFn, Array.getElem_map, addFlat_eq, hf, rangeSum_eq, hu]
      congr 1
      unfold evalLoPat
      dsimp only
      rw [sumXorIdx_eq]
      split
      · rename_i h0
        rw [Array.size_eq_zero_iff.mp h0]
        simp
      · rw [sumArrU_eq]

/-- Evaluate a `GK` with `l = 11` using a 2-level `(7+4) × (6+5)` plan and pre-prepared `xlp`. -/
@[specialize] def evalGK2L (g : GK) (plan : GK2L) (fa xhi yhi : ℕ → FE2)
    (xlp : Array GatherFactor) (xmid4 ylo6 ymid5 : Array FE2) : FE2 :=
  let wLo := mkWLo xlp ylo6
  let wMidP := mkWMidP xmid4 ymid5
  let loVals := mapLo2L plan.loPats plan.unitRanges wLo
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
  rw [mapLo2L_eq _ _ _ hUnit]
  generalize hwLo : mkWLo (prepareGather 128 fun i => xlo7.getD i 0) ylo6 = wLo
  generalize hwMid : mkWMidP xmid4 ymid5 = wMidP
  generalize hloVals : (plan.loPats.map fun p => prepareGatherFactor (evalLoPat wLo p)) = loVals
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
    have hlo : loVals.getD (patIndex2L m) defaultGF =
        prepareGatherFactor (evalLoPat wLo (plan.loPats.getD (patIndex2L m) default)) := by
      rw [← hloVals]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getElem?_eq_getElem hm2, Option.map_some, Option.getD_some]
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

/-- Evaluate the strided runs with index lists prepared from the concrete circuit. -/
private def evalPlainTables (P : PT) (keys : PTKs) (m b : List FE2) (fa : ℕ → FE2)
    (sm st sb : SEq FE2) : FE2 :=
  let tables := mkPTTabs keys m b sm.lo st.lo sb.lo sm.hi sb.hi
  P.evalW8With m b fa (fun x => sm.atI m x) (fun c => st.atI b.tail c)
    (fun y => sb.atI b y) tables sb.lo sm.hi sb.hi

private theorem evalPlainTables_eq (P : PT) (keys : PTKs) (m b : List FE2)
    (fa : ℕ → FE2) (hok : P.okB = true) (hm : m.length = 20) (hb : b.length = 21) :
    evalPlainTables P keys m b fa (mkSEqF m) (mkSEqF b.tail) (mkSEqF b) =
      P.evalW8 m b fa (fun x => (mkSEqF m).atI m x) (fun c => (mkSEqF b.tail).atI b.tail c)
        (fun y => (mkSEqF b).atI b y) (mkSEqF m).lo (mkSEqF b.tail).lo (mkSEqF b).lo
        (mkSEqF m).hi (mkSEqF b).hi := by
  apply P.evalW8With_eq_evalW8 hok keys m b hm hb
  · intro x; rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at]
  · intro c; rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at]
  · intro y; rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at]
  · rfl
  · show kerF (b.tail.take 11) = kerF (b.take 12).tail
    cases b <;> simp
  all_goals rfl

-- Every low-11 word index w in odd satisfies w % 64 < 63.
-- (moved doc comment off evalPaired2L)
def oddNoCarry64 (g : GK) : Bool :=
  g.cw.all fun v => decide (v % 64 < 63)

/-- 64-entry low word kernel for carry-free odd twins (`j < 63`: `b₀·btLo6[j] + X·(1+b₀)·btLo6[j+1]`). -/
def mkBtLo6Odd (b₀ : FE2) (btLo6 : Array FE2) : Array FE2 :=
  Array.ofFn fun j : Fin 64 =>
    if j.1 < 63 then mulE b₀ (btLo6.getD j.1 0) + KT.mX (mulE (1 + b₀) (btLo6.getD (j.1 + 1) 0)) else 0

/-- **Combined 2-level evaluator for `phiFast6`**: shares all `kerF` tables (`sm`, `st`, `sb`) and
`xlp` across `Plain`, `Even`, `Odd`, and `Diag`, and runs 2-level `(7+4) × (6+5)` on `Plain.gk[0]`
and `Even`. -/
def evalPaired2L (keys : PTKs) (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK) (oddPlan : GK2L) (dgs : List DiagGroup) (pt : List FE2) : FE2 :=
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
  evalPlainTables plainNoGK keys m b fa sm st sb +
  evalGK2L plainGK plainPlan fa (cubeAt (m.drop 11) sm.hi) (cubeAt (b.drop 11) sb.hi) xlp mMid4 bLo6 bMid5 +
  mulE (twT b) (evalGK2L even evenPlan fa (cubeAt (m.drop 11) sm.hi) (cubeAt (b.tail.drop 11) st.hi)
    xlp mMid4 btLo6 btMid5) +
  evalGK2L odd oddPlan fa (cubeAt (m.drop 11) sm.hi) (cubeAt (b.tail.drop 11) st.hi)
    xlp mMid4 (mkBtLo6Odd (b.headD 0) btLo6) btMid5 +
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

private theorem evalGK2L_odd_eq (odd : GK) (oddPlan : GK2L)
    (hOdOk : twinOK true odd = true) (hOdNC : oddNoCarry64 odd = true) (hOd2L : gk2lOk odd oddPlan = true)
    (fa : ℕ → FE2) (m b : List FE2) (hm : m.length = 20) (hb : b.length = 21) :
    evalGK2L odd oddPlan fa (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
      (kerMargLo (mkSEqF m).lo 7 16)
      (mkBtLo6Odd (b.headD 0) (kerMargHi (mkSEqF b.tail).lo 64 32))
      (kerMargLo (mkSEqF b.tail).lo 6 32) =
    ((odd.ents.flatMap (expandTwins true)).map (qv fa (eqAtF m) (eqAtF b))).sum := by
  have hodO := hOdOk
  simp only [twinOK, Bool.and_eq_true, beq_iff_eq] at hodO
  have hbt : b.tail.length = 20 := by simp [hb]
  let yloOdd : ℕ → FE2 := fun w => if w % 64 < 63 then twinLow true (b.headD 0) (eqAtF (b.tail.take 11)) w else 0
  rw [evalGK2L_eq odd oddPlan hOd2L fa (eqAtF (m.take 11))
    (cubeAt (m.drop 11) (mkSEqF m).hi) yloOdd (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
    (kerMargHi (mkSEqF m).lo 128 16) (kerMargLo (mkSEqF m).lo 7 16)
    (mkBtLo6Odd (b.headD 0) (kerMargHi (mkSEqF b.tail).lo 64 32))
    (kerMargLo (mkSEqF b.tail).lo 6 32)
    (fun xl xm hxl hxm => eqAtF_take11_split m 7 xl xm (by omega) (by omega) hxl hxm)
    (fun yl ym hyl hym => by
      have hmod : (yl + 64 * ym) % 64 = yl := by omega
      have hget : (mkBtLo6Odd (b.headD 0) (kerMargHi (mkSEqF b.tail).lo 64 32)).getD yl 0 =
          if yl < 63 then
            mulE (b.headD 0) ((kerMargHi (mkSEqF b.tail).lo 64 32).getD yl 0) +
            KT.mX (mulE (1 + b.headD 0) ((kerMargHi (mkSEqF b.tail).lo 64 32).getD (yl + 1) 0))
          else 0 := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [mkBtLo6Odd, hyl]), Option.getD_some]
        simp [mkBtLo6Odd]
      rw [hget]
      dsimp only [yloOdd]
      rw [hmod]
      split_ifs with hlt
      · have h1 := eqAtF_take11_split b.tail 6 yl ym (by omega) (by omega) hyl hym
        have h2 := eqAtF_take11_split b.tail 6 (yl + 1) ym (by omega) (by omega) (by omega) hym
        have hnext : yl + 64 * ym + 1 = yl + 1 + 64 * ym := by omega
        simp only [twinLow, if_true, mulE_eq, mX_xF, hnext]
        rw [show (mkSEqF b.tail).lo = kerF (b.tail.take 11) from rfl] at *
        norm_num at h1 h2
        rw [h1, h2]
        simp only [Array.getD_eq_getD_getElem?]
        ring
      · simp)]
  rw [GK.valW_factored_eq odd hodO.1.1.1 fa m hm _ _ _ _ (twinWeight true b)
    (fun j => by rw [hodO.1.1.2])
    (fun v => by rw [hodO.1.1.2]; exact cubeAt_ker (m.drop 11) v)
    (fun c h hw => by
      have hnc : odd.cw.getD c 0 % 64 < 63 := by
        by_cases hc : c < odd.cw.size
        · have hmem : odd.cw[c] ∈ odd.cw.toList := by simp
          have hnc' : odd.cw.toList.all (fun v => decide (v % 64 < 63)) = true := by simpa only [oddNoCarry64, ← Array.all_toList] using hOdNC
          have hall := List.all_eq_true.mp hnc' odd.cw[c] hmem
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc, Option.getD_some]
          exact of_decide_eq_true hall
        · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_gt hc)]
          decide
      have hcarry : true = true → odd.cw.getD c 0 + 1 < 2 ^ 11 := fun _ => by omega
      dsimp only [yloOdd]
      rw [if_pos hnc]
      simp only [mkSEqF, cubeAt_ker]
      cases b with
      | nil => simp at hb
      | cons b₀ bs => exact twinWeight_split true b₀ bs (by simp at hb; omega) (odd.cw.getD c 0) _ hw hcarry)]
  rw [sum_map_flatMap]
  exact congrArg List.sum (List.map_congr_left fun q _ => (expandTwins_val true b fa (eqAtF m) q).symm)

theorem evalPaired2L_eq (keys : PTKs) (P : PT) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L) (odd : GK)
    (oddPlan : GK2L) (dgs : List DiagGroup) (pt : List FE2)
    (hlen : pt.length = 43)
    (hPok : P.okB = true) (hPgk : P.gk.size = 1) (hPgl : (P.gk.getD 0 default).l = 11)
    (hP2L : gk2lOk (P.gk.getD 0 default) plainPlan = true)
    (hEvOk : twinOK false even = true) (hEv2L : gk2lOk even evenPlan = true)
    (hOdOk : twinOK true odd = true) (hOdNC : oddNoCarry64 odd = true) (hOd2L : gk2lOk odd oddPlan = true) :
    evalPaired2L keys { P with gk := #[] } (P.gk.getD 0 default) plainPlan even evenPlan odd oddPlan dgs pt =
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
  rw [evalPlainTables_eq _ keys m b _ (pt_noGK_okB P hPok) hm hb]
  change ({ P with gk := #[] } : PT).evalW8 m b _ _ _ _ _ _ _ _ _ +
      evalGK2L (P.gk.getD 0 default) plainPlan _ _ _ _ _ _ _ +
      mulE (twT b) (evalGK2L even evenPlan _ _ _ _ _ _ _) +
      evalGK2L odd oddPlan _ _ _ _ _ _ _ +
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
  -- 6. `Odd` via 2-level `evalGK2L`
  have hOdd : evalGK2L odd oddPlan
      (fun o => if h : o < (((List.range 4).map fun o => eqAtF a o).toArray).size then
        (((List.range 4).map fun o => eqAtF a o).toArray)[o] else eqAtF a o)
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
      (kerMargLo (mkSEqF m).lo 7 16)
      (mkBtLo6Odd (b.headD 0) (kerMargHi (mkSEqF b.tail).lo 64 32))
      (kerMargLo (mkSEqF b.tail).lo 6 32) =
      evalTwin true odd (cubeAt a (kerF a)) m b := by
    rw [hfa, hfaC, evalTwin_eq true odd hOdOk (eqAtF a) m b hm hb]
    exact evalGK2L_odd_eq odd oddPlan hOdOk hOdNC hOd2L (eqAtF a) m b hm hb
  rw [hP0, hPlainGK, hPsplit, ← hPfull, hEven, hOdd]
  rfl

/-- **Combined 2-level evaluator with arbitrary 4-matrix weight vector `fa : ℕ → FE2`** (eliminates `vs` + `κ` in `typedProgB`). -/
def evalPaired2LFa (keys : PTKs) (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK) (oddPlan : GK2L) (dgs : List DiagGroup) (fa : ℕ → FE2) (rxy : List FE2) : FE2 :=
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
  evalPlainTables plainNoGK keys m b fa sm st sb +
  evalGK2L plainGK plainPlan fa (cubeAt (m.drop 11) sm.hi) (cubeAt (b.drop 11) sb.hi) xlp mMid4 bLo6 bMid5 +
  mulE (twT b) (evalGK2L even evenPlan fa (cubeAt (m.drop 11) sm.hi) (cubeAt (b.tail.drop 11) st.hi)
    xlp mMid4 btLo6 btMid5) +
  evalGK2L odd oddPlan fa (cubeAt (m.drop 11) sm.hi) (cubeAt (b.tail.drop 11) st.hi)
    xlp mMid4 (mkBtLo6Odd (b.headD 0) btLo6) btMid5 +
  (dgs.map fun g => g.val fa m b sm.hi sb.hi).sum

theorem evalPaired2LFa_eq_sum (keys : PTKs) (P : PT) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L) (odd : GK)
    (oddPlan : GK2L) (dgs : List DiagGroup) (fa : ℕ → FE2) (rxy : List FE2)
    (hlen : rxy.length = 41)
    (hPok : P.okB = true) (hPgk : P.gk.size = 1) (hPgl : (P.gk.getD 0 default).l = 11)
    (hP2L : gk2lOk (P.gk.getD 0 default) plainPlan = true)
    (hEvOk : twinOK false even = true) (hEv2L : gk2lOk even evenPlan = true)
    (hOdOk : twinOK true odd = true) (hOdNC : oddNoCarry64 odd = true) (hOd2L : gk2lOk odd oddPlan = true)
    (hDg : ∀ g ∈ dgs, g.log ≤ 20) :
    evalPaired2LFa keys { P with gk := #[] } (P.gk.getD 0 default) plainPlan even evenPlan odd oddPlan dgs fa rxy =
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
  rw [evalPlainTables_eq _ keys m b _ (pt_noGK_okB P hPok) hm hb]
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
  have hOdd : evalGK2L odd oddPlan fa (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
      (kerMargLo (mkSEqF m).lo 7 16)
      (mkBtLo6Odd (b.headD 0) (kerMargHi (mkSEqF b.tail).lo 64 32))
      (kerMargLo (mkSEqF b.tail).lo 6 32) =
      ((odd.ents.flatMap (expandTwins true)).map (qv fa (eqAtF m) (eqAtF b))).sum :=
    evalGK2L_odd_eq odd oddPlan hOdOk hOdNC hOd2L fa m b hm hb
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
