-- 2-level `(7+4) × (6+5)` checked structural interning for `l = 11` gather kinds (`GK`),
-- replacing `GK.valW8`/`GK.valWUnit` on `phiPlainTable6.gk[0]` and `phiEven6` with shared kernels
-- across `Plain`, `Even`, `Odd`, and `Diag`. Built and verified once at untimed CAF startup via
-- `List.mergeSort_perm` (zero kernel reduction on entries, standard axioms only).
import Lvm6VPhiDiag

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

/-- A 2-level `(7+4) × (6+5)` plan for a `GK` with `l = 11`:
`loPats` stores unique `7 × 6` patterns; `grpMid[h]` lists packed `midIdx + 512 * patId` (`midIdx < 512`)
as unboxed small `Nat`s (zero heap-pair pointer chase). -/
structure GK2L where
  loPats : Array LoPat2L
  grpMid : Array (Array ℕ)
  deriving Inhabited

/-- The `(coef, j, w)` entries of `GK` group `h`. -/
def gkGroupEnts (g : GK) (h : ℕ) : List GEnt :=
  (rg g.go h).flatMap fun c => (rg g.co c).map fun t => (g.coef t, g.lj.getD t 0, g.cw.getD c 0)

/-- The `(coef, j, w)` entries reconstructed from a group's packed `(midIdx + 512 * patId)` list. -/
def groupPlanEnts (plan : GK2L) (ms : Array ℕ) : List GEnt :=
  ms.toList.flatMap fun pk =>
    let m1 := pk % 512
    let m2 := pk / 512
    (plan.loPats.getD m2 default).ents.map fun e =>
      (e.1, e.2 / 64 + 128 * (m1 / 32), e.2 % 64 + 64 * (m1 % 32))

/-- Startup check for one group `h`: bounds and exact multiset agreement via `List.mergeSort`. -/
def groupOk2L (g : GK) (plan : GK2L) (h : ℕ) : Bool :=
  let ms := plan.grpMid.getD h #[]
  ms.all (fun pk => decide (pk / 512 < plan.loPats.size)) &&
    decide ((groupPlanEnts plan ms).mergeSort entLe = (gkGroupEnts g h).mergeSort entLe)

/-- Startup check for a `GK2L` plan against `g`. -/
def gk2lOk (g : GK) (plan : GK2L) : Bool :=
  plan.loPats.all LoPat2L.okB &&
    (plan.grpMid.size == g.gh.size) &&
    g.rows.all (fun r => decide (r.2.2.2 ≤ g.gh.size)) &&
    (List.range g.gh.size).all (groupOk2L g plan)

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
      midArr := midArr.push (midIdx + 512 * patId)
    grpMid := grpMid.push midArr
  return ⟨loPats, grpMid⟩

/-- Structural equality on `LoPat2L` for cross-circuit `loVals` reuse check at startup. -/
def loPatEq (a b : LoPat2L) : Bool :=
  (a.unitIdx == b.unitIdx) && (a.coeffGrps.size == b.coeffGrps.size) &&
    (List.range a.coeffGrps.size).all fun i =>
      let ca := a.coeffGrps.getD i default
      let cb := b.coeffGrps.getD i default
      (ca.1.re.val == cb.1.re.val) && (ca.1.im.val == cb.1.im.val) && (ca.2 == cb.2)

theorem loPatEq_eq {a b : LoPat2L} (h : loPatEq a b = true) : a = b := by
  simp only [loPatEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hu, hsz⟩, hall⟩ := h
  cases a with
  | mk ua ca =>
    cases b with
    | mk ub cb =>
      dsimp only at hu hsz hall
      subst hu
      congr 1
      apply Array.ext hsz
      intro i hi1 hi2
      have hc := hall i hi1
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1,
        Array.getElem?_eq_getElem hi2, Option.getD_some] at hc
      obtain ⟨⟨hr, him⟩, hidxs⟩ := hc
      exact Prod.ext (fe2_ext_val _ _ hr him) hidxs

/-- Build an untrusted reuse index map from `src` into `dst`: `rmap[i] < src.size` means `src[rmap[i]] = dst[i]`,
else `src.size` means `dst[i]` must be evaluated directly. -/
def buildReuseMap (src dst : Array LoPat2L) : Array ℕ := Id.run do
  let mut m : Std.HashMap (List UInt64) ℕ := {}
  for i in [0:src.size] do
    let p := src.getD i default
    m := m.insert (loPatKey p.unitIdx p.coeffGrps) i
  let mut out : Array ℕ := Array.mkEmpty dst.size
  for i in [0:dst.size] do
    let p := dst.getD i default
    out := out.push (m.getD (loPatKey p.unitIdx p.coeffGrps) src.size)
  return out

/-- Startup check that every in-bounds reuse index in `rmap` points to an equal `LoPat2L`. -/
def reuseMapOk (src dst : Array LoPat2L) (rmap : Array ℕ) : Bool :=
  (rmap.size == dst.size) &&
    (List.range dst.size).all fun i =>
      let j := rmap.getD i src.size
      if j < src.size then loPatEq (src.getD j default) (dst.getD i default) else true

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
    rw [sumXorIdx, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    simp
  | d + 1, i, r, im, hd => by
    have hi : i < idxs.size := by omega
    rw [sumXorIdx, dite_eq_left hi, sumXorIdx_go wLo idxs d (i + 1) _ _ (by omega)]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [Array.getElem_toList, List.map_cons, List.sum_cons]
    rw [show (⟨⟨r ^^^ (wLo.getD idxs[i] 0).re.val⟩, ⟨im ^^^ (wLo.getD idxs[i] 0).im.val⟩⟩ : FE2) =
      ⟨⟨r⟩, ⟨im⟩⟩ + wLo.getD idxs[i] 0 from rfl, add_assoc]

theorem sumXorIdx_eq (wLo : Array FE2) (idxs : Array ℕ) :
    sumXorIdx wLo idxs 0 0 0 = (idxs.toList.map fun idx => wLo.getD idx 0).sum := by
  rw [sumXorIdx_go wLo idxs _ 0 0 0 rfl, List.drop_zero, fe2_zero_mk, zero_add]

/-- Evaluate one `LoPat2L`: unit entries are pure XORs; non-unit groups accumulate unreduced in `U6` via `m2UK`. -/
@[inline] def evalLoPat (wLo : Array FE2) (p : LoPat2L) : FE2 :=
  let u0 := sumXorIdx wLo p.unitIdx 0 0 0
  if p.coeffGrps.size = 0 then u0
  else
    u0 + sumArrU p.coeffGrps fun cg =>
      let s := sumXorIdx wLo cg.2 0 0 0
      if cg.1.im.val = 0 then
        if cg.1.re.val = 1 then U6.ofE s else m2UK cg.1.re.val s
      else if cg.1.re.val = 0 ∧ cg.1.im.val = 1 then U6.ofE (KT.mX s)
      else m2U cg.1 s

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
    rw [hmul, ← sumXorIdx_eq]
    obtain ⟨⟨r, im⟩, idxs⟩ := cg
    obtain ⟨rv⟩ := r; obtain ⟨iv⟩ := im
    dsimp only
    split
    · rename_i hi; subst hi
      split
      · rename_i hr; subst hr; rw [fin_ofE]; exact (one_mul _).symm
      · exact fin_m2UK_eq rv _
    · split
      · rename_i hx; obtain ⟨rfl, rfl⟩ := hx; rw [fin_ofE]; exact KT.mX_eq _
      · exact fin_m2U_eq _ _

/-- Build the `128 × 64` low outer-product table `wLo[xl * 64 + yl] = xlo7[xl] * ylo6[yl]` using
pre-prepared `xlp` (`128`) and `ylp` (`64`), avoiding `16,384` `rev64` calls. -/
def mkWLo (xlp : Array GatherFactor) (ylo6 : Array FE2) : Array FE2 :=
  let ylp := prepareGather 64 (fun j => ylo6.getD j 0)
  Array.ofFn (n := 8192) fun p =>
    (multiplyGatherFactors (xlp.getD (p.val / 64) defaultGF) (ylp.getD (p.val % 64) defaultGF)).fin

theorem mkWLo_getD (xlo7 ylo6 : Array FE2) {p : ℕ} (hp : p < 8192) :
    (mkWLo (prepareGather 128 (fun i => xlo7.getD i 0)) ylo6).getD p 0 =
      xlo7.getD (p / 64) 0 * ylo6.getD (p % 64) 0 := by
  unfold mkWLo
  dsimp only
  have hsz : p < (Array.ofFn (n := 8192) fun q =>
      (multiplyGatherFactors ((prepareGather 128 fun i => xlo7.getD i 0).getD (q.val / 64) defaultGF)
        ((prepareGather 64 fun j => ylo6.getD j 0).getD (q.val % 64) defaultGF)).fin).size := by
    simpa using hp
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some, Array.getElem_ofFn]
  have hx : p / 64 < (prepareGather 128 fun i => xlo7.getD i 0).size := by simp [prepareGather]; omega
  have hy : p % 64 < (prepareGather 64 fun j => ylo6.getD j 0).size := by simp [prepareGather]; omega
  have hgx : (prepareGather 128 (fun i => xlo7.getD i 0)).getD (p / 64) defaultGF =
      prepareGatherFactor (xlo7.getD (p / 64) 0) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hx, Option.getD_some]
    simp only [prepareGather, Array.getElem_ofFn]
  have hgy : (prepareGather 64 (fun j => ylo6.getD j 0)).getD (p % 64) defaultGF =
      prepareGatherFactor (ylo6.getD (p % 64) 0) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hy, Option.getD_some]
    simp only [prepareGather, Array.getElem_ofFn]
  rw [hgx, hgy, multiplyGatherFactors_eq, fin_m2U_eq]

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

private theorem nat_and_511 (n : ℕ) : n &&& 511 = n % 512 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 9

private theorem nat_shr_9 (n : ℕ) : n >>> 9 = n / 512 := by
  simpa using Nat.shiftRight_eq_div_pow n 9

/-- Evaluate one `GK` group via unreduced `U6` accumulation over packed `midIdx + 512 * patId` entries. -/
@[inline] def evalGroup2L (wMidP loVals : Array GatherFactor) (ms : Array ℕ) : FE2 :=
  sumArrU ms fun pk => multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)

/-- Shift every column index `cw` of a `GK` by `+1` (`twinOK true odd` guarantees `w + 1 < 2048`). -/
def shiftGKCols1 (g : GK) : GK := { g with cw := g.cw.map (· + 1) }

/-- Startup check that every column index referenced by `g`'s rows/groups is in-bounds of `g.cw`. -/
def gkColsInBounds (g : GK) : Bool :=
  g.rows.all (fun r => decide (r.2.2.2 ≤ g.gh.size)) &&
    (List.range g.gh.size).all fun h => decide (g.go.getD (h + 1) 0 ≤ g.cw.size)

/-- Evaluate a `GK` given precomputed `loVals` (inlines `evalGroup2L` over packed `Array ℕ`). -/
@[specialize] def evalGK2LWithLoVals (g : GK) (plan : GK2L) (fa xhi yhi : ℕ → FE2)
    (wMidP loVals : Array GatherFactor) : FE2 :=
  sumArrU g.rows fun r => m2U (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l)))
    (sumU (fun h => m2U (yhi (g.gh.getD h 0)) (evalGroup2L wMidP loVals (plan.grpMid.getD h #[])))
      r.2.2.1 r.2.2.2)

/-- Evaluate a `GK` with `l = 11` using a 2-level `(7+4) × (6+5)` plan and prebuilt `(wLo, wMidP)` tables
(inlines `Array.ofFn` directly so `evalLoPat` and `prepareGatherFactor` specialize with zero closure overhead). -/
@[specialize] def evalGK2LWithTables (g : GK) (plan : GK2L) (fa xhi yhi : ℕ → FE2)
    (wLo : Array FE2) (wMidP : Array GatherFactor) : FE2 :=
  let loVals := Array.ofFn (n := plan.loPats.size) fun i => prepareGatherFactor (evalLoPat wLo plan.loPats[i.1])
  evalGK2LWithLoVals g plan fa xhi yhi wMidP loVals

/-- Build `loVals` for `dst` reusing already-computed entries from `loValsSrc` whenever `rmap[i] < src.size`. -/
@[inline] def buildLoValsReuse (wLo : Array FE2) (dst : Array LoPat2L) (rmap : Array ℕ)
    (loValsSrc : Array GatherFactor) : Array GatherFactor :=
  Array.ofFn (n := dst.size) fun i =>
    let j := rmap.getD i.1 loValsSrc.size
    if h : j < loValsSrc.size then loValsSrc[j]
    else prepareGatherFactor (evalLoPat wLo dst[i.1])

theorem buildLoValsReuse_eq (wLo : Array FE2) (src dst : Array LoPat2L) (rmap : Array ℕ)
    (hOk : reuseMapOk src dst rmap = true) :
    buildLoValsReuse wLo dst rmap
        (Array.ofFn (n := src.size) fun i => prepareGatherFactor (evalLoPat wLo src[i.1])) =
      Array.ofFn (n := dst.size) fun i => prepareGatherFactor (evalLoPat wLo dst[i.1]) := by
  simp only [reuseMapOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hOk
  obtain ⟨_, hall⟩ := hOk
  apply Array.ext
  · simp [buildLoValsReuse]
  · intro i hi1 hi2
    have hi : i < dst.size := by simpa using hi2
    simp only [buildLoValsReuse, Array.getElem_ofFn, Array.size_ofFn]
    split
    · rename_i hj
      have hj' : rmap.getD i src.size < src.size := hj
      have hc := hall i hi
      simp only [hj', ↓reduceIte] at hc
      have heq := loPatEq_eq hc
      simp only [Array.getD_eq_getD_getElem?] at heq hj' ⊢
      rw [Array.getElem?_eq_getElem hj', Array.getElem?_eq_getElem hi,
        Option.getD_some, Option.getD_some] at heq
      rw [heq]
    · rfl

/-- Evaluate a `GK` with `l = 11` using a 2-level `(7+4) × (6+5)` plan and pre-prepared `xlp`. -/
@[specialize] def evalGK2L (g : GK) (plan : GK2L) (fa xhi yhi : ℕ → FE2)
    (xlp : Array GatherFactor) (xmid4 ylo6 ymid5 : Array FE2) : FE2 :=
  evalGK2LWithTables g plan fa xhi yhi (mkWLo xlp ylo6) (mkWMidP xmid4 ymid5)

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
  obtain ⟨⟨⟨hPats, _⟩, hRows⟩, hGrps⟩ := hok
  unfold evalGK2L evalGK2LWithTables evalGK2LWithLoVals GK.valW
  dsimp only
  generalize hwLo : mkWLo (prepareGather 128 fun i => xlo7.getD i 0) ylo6 = wLo
  generalize hwMid : mkWMidP xmid4 ymid5 = wMidP
  generalize hloVals : (Array.ofFn (n := plan.loPats.size) fun i => prepareGatherFactor (evalLoPat wLo plan.loPats[i.1])) = loVals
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
    refine congrArg List.sum (List.map_congr_left fun pk hpk => ?_)
    have hm1 : pk % 512 < 512 := Nat.mod_lt pk (by norm_num)
    have hm2 : pk / 512 < plan.loPats.size := hBounds pk hpk
    have hlo : loVals.getD (pk / 512) defaultGF =
        prepareGatherFactor (evalLoPat wLo (plan.loPats.getD (pk / 512) default)) := by
      rw [← hloVals]
      have hsz : pk / 512 < (Array.ofFn (n := plan.loPats.size) fun i => prepareGatherFactor (evalLoPat wLo plan.loPats[i.1])).size := by
        simpa using hm2
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some, Array.getElem_ofFn,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm2, Option.getD_some]
    rw [nat_and_511, nat_shr_9, hwMid_at hm1, hlo, multiplyGatherFactors_eq, fin_m2U_eq, evalLoPat_eq,
      ← List.sum_map_mul_left, List.map_map]
    have hpatOk : (plan.loPats.getD (pk / 512) default).okB = true := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm2, Option.getD_some]
      exact hPats plan.loPats[pk / 512] (by simp)
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    have he8 : e.2 < 8192 := loPat_mem_lt _ hpatOk e he
    simp only [Function.comp_apply]
    rw [hwLo_at he8,
      hx (e.2 / 64) ((pk % 512) / 32) (by omega) (by omega), hy (e.2 % 64) ((pk % 512) % 32) (by omega) (by omega)]
    ring
  rw [hPlanVal, gkGroupEnts_val]
  have hperm : List.Perm (groupPlanEnts plan (plan.grpMid.getD h #[])) (gkGroupEnts g h) :=
    (List.mergeSort_perm _ entLe).symm.trans (hSort ▸ List.mergeSort_perm _ entLe)
  exact (hperm.map _).sum_eq

theorem evalGK2LWithTables_eq (g : GK) (plan : GK2L) (hok : gk2lOk g plan = true)
    (fa xlo xhi ylo yhi : ℕ → FE2) (xlo7 xmid4 ylo6 ymid5 : Array FE2)
    (hx : ∀ xl xm, xl < 128 → xm < 16 → xlo (xl + 128 * xm) = xlo7.getD xl 0 * xmid4.getD xm 0)
    (hy : ∀ yl ym, yl < 64 → ym < 32 → ylo (yl + 64 * ym) = ylo6.getD yl 0 * ymid5.getD ym 0) :
    evalGK2LWithTables g plan fa xhi yhi
        (mkWLo (prepareGather 128 (fun i => xlo7.getD i 0)) ylo6) (mkWMidP xmid4 ymid5) =
      g.valW fa xlo xhi ylo yhi :=
  evalGK2L_eq g plan hok fa xlo xhi ylo yhi xlo7 xmid4 ylo6 ymid5 hx hy

/-- Evaluate an odd-twin `GK` using 2-level `(7+4) × (6+5)` plans on `odd` and `odd1 = shiftGKCols1 odd`,
reusing already-built `(wLoEven, wMidPEven)` tables (zero extra `mkWLo` / `mkWMidP` multiplies). -/
@[specialize] def evalOdd2L (odd odd1 : GK) (oddPlan odd1Plan : GK2L) (fa xhi yhi : ℕ → FE2)
    (b0 : FE2) (wLoEven : Array FE2) (wMidPEven : Array GatherFactor) : FE2 :=
  mulE b0 (evalGK2LWithTables odd oddPlan fa xhi yhi wLoEven wMidPEven) +
  KT.mX (mulE (1 + b0) (evalGK2LWithTables odd1 odd1Plan fa xhi yhi wLoEven wMidPEven))

private theorem list_sum_add {α : Type} (L : List α) (f g : α → FE2) :
    (L.map f).sum + (L.map g).sum = (L.map fun x => f x + g x).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

theorem shiftGKCols1_valW (g : GK) (hcb : gkColsInBounds g = true) (fa xlo xhi ylo yhi : ℕ → FE2) :
    (shiftGKCols1 g).valW fa xlo xhi ylo yhi = g.valW fa xlo xhi (fun w => ylo (w + 1)) yhi := by
  simp only [gkColsInBounds, Bool.and_eq_true, ← Array.all_toList, List.all_eq_true, decide_eq_true_eq] at hcb
  obtain ⟨hRows, hGo⟩ := hcb
  unfold GK.valW shiftGKCols1
  dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList, foldl_add_eq, foldl_add_eq, zero_add, zero_add]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [goSum_zero, goSum_zero]
  refine congrArg (mulE (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l))) ·) ?_
  refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
  have hlt : h < g.gh.size := by have := List.mem_range'_1.mp hh; have := hRows r hr; omega
  have hcle : g.go.getD (h + 1) 0 ≤ g.cw.size := hGo h (List.mem_range.mpr hlt)
  rw [goSum_zero, goSum_zero]
  refine congrArg (mulE (yhi (g.gh.getD h 0)) ·) ?_
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have hclt : c < g.cw.size := by have := List.mem_range'_1.mp hc; omega
  have hcw : (g.cw.map (· + 1)).getD c 0 = g.cw.getD c 0 + 1 := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hclt,
      Option.map_some, Option.getD_some]
  rw [hcw]
  rfl

theorem GK.valW_lin_ylo (g : GK) (fa xlo xhi ylo1 ylo2 yhi : ℕ → FE2) (c1 c2 : FE2) :
    c1 * g.valW fa xlo xhi ylo1 yhi + c2 * g.valW fa xlo xhi ylo2 yhi =
      g.valW fa xlo xhi (fun w => c1 * ylo1 w + c2 * ylo2 w) yhi := by
  unfold GK.valW
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    foldl_add_eq, foldl_add_eq, foldl_add_eq, zero_add, zero_add, zero_add,
    ← List.sum_map_mul_left, ← List.sum_map_mul_left, list_sum_add]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  simp only [mulE_eq, goSum_zero]
  rw [mul_left_comm c1, mul_left_comm c2, ← mul_add]
  refine congrArg (fa r.2.1 * xhi (r.1 / 2 ^ g.l) * ·) ?_
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, list_sum_add]
  refine congrArg List.sum (List.map_congr_left fun h _ => ?_)
  rw [mul_left_comm c1, mul_left_comm c2, ← mul_add]
  refine congrArg (yhi (g.gh.getD h 0) * ·) ?_
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, list_sum_add]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  ring

/-! ## Shared-kernel evaluation of `Plain + Even + Odd + Diag` -/

/-- `evalTwin` reusing caller-computed `kerF` arrays (`lx, hx, ly, hy`). -/
@[specialize] def evalTwinShared (odd : Bool) (g : GK) (fa : ℕ → FE2) (b : List FE2)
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

/-- Precomputed 2-level outer-product & `kerF` context for a 41-var point `rxy = m ++ b` (`20 + 21`),
shared across `Plain`, `Even`, `Odd`, `Diag` and across Copy 0 (`phiFast6G`) + Copy 1 (`phiFastLeafG`). -/
structure Paired2LFaCtx where
  m : List FE2
  b : List FE2
  sm : SEq FE2
  st : SEq FE2
  sb : SEq FE2
  wLoPlain : Array FE2
  wMidPPlain : Array GatherFactor
  wLoEven : Array FE2
  wMidPEven : Array GatherFactor

/-- Build the shared 2-level evaluation context for a 41-var point `rxy = m ++ b`. -/
def mkPaired2LFaCtx (rxy : List FE2) : Paired2LFaCtx :=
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
  { m, b, sm, st, sb,
    wLoPlain := mkWLo xlp bLo6,
    wMidPPlain := mkWMidP mMid4 bMid5,
    wLoEven := mkWLo xlp btLo6,
    wMidPEven := mkWMidP mMid4 btMid5 }

/-- **Shared-context 2-level evaluator with caller-supplied `loValsPlain` and prebuilt `PTTabs`** (shares one
`mkPTTabs` build across both `phiPlainNoGK6` and `phiPlainNoGKLeaf` inside `phiFastPairG`). -/
@[specialize] def evalPaired2LFaCtxWithLoTabs (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd odd1 : GK) (oddPlan odd1Plan : GK2L)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (ctx : Paired2LFaCtx) (tabs : PTTabs) (loValsPlain : Array GatherFactor) : FE2 :=
  let xhi := cubeAt (ctx.m.drop 11) ctx.sm.hi
  let yhiB := cubeAt (ctx.b.drop 11) ctx.sb.hi
  let yhiT := cubeAt (ctx.b.tail.drop 11) ctx.st.hi
  plainNoGK.evalW8With ctx.m ctx.b fa (fun x => ctx.sm.atI ctx.m x) (fun c => ctx.st.atI ctx.b.tail c)
    (fun y => ctx.sb.atI ctx.b y) tabs ctx.sb.lo ctx.sm.hi ctx.sb.hi +
  evalGK2LWithLoVals plainGK plainPlan fa xhi yhiB ctx.wMidPPlain loValsPlain +
  mulE (twT ctx.b) (evalGK2LWithTables even evenPlan fa xhi yhiT ctx.wLoEven ctx.wMidPEven) +
  evalOdd2L odd odd1 oddPlan odd1Plan fa xhi yhiT (ctx.b.headD 0) ctx.wLoEven ctx.wMidPEven +
  (dgs.map fun g => g.val fa ctx.m ctx.b ctx.sm.hi ctx.sb.hi).sum

/-- **Shared-context 2-level evaluator with `evalTwinShared` for small `Odd`, caller-supplied `loValsPlain` and `PTTabs`**. -/
@[specialize] def evalPaired2LFaCtxSharedWithLoTabs (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (ctx : Paired2LFaCtx) (tabs : PTTabs) (loValsPlain : Array GatherFactor) : FE2 :=
  let xhi := cubeAt (ctx.m.drop 11) ctx.sm.hi
  let yhiB := cubeAt (ctx.b.drop 11) ctx.sb.hi
  let yhiT := cubeAt (ctx.b.tail.drop 11) ctx.st.hi
  plainNoGK.evalW8With ctx.m ctx.b fa (fun x => ctx.sm.atI ctx.m x) (fun c => ctx.st.atI ctx.b.tail c)
    (fun y => ctx.sb.atI ctx.b y) tabs ctx.sb.lo ctx.sm.hi ctx.sb.hi +
  evalGK2LWithLoVals plainGK plainPlan fa xhi yhiB ctx.wMidPPlain loValsPlain +
  mulE (twT ctx.b) (evalGK2LWithTables even evenPlan fa xhi yhiT ctx.wLoEven ctx.wMidPEven) +
  evalTwinShared true odd fa ctx.b ctx.m ctx.sm.lo ctx.sm.hi ctx.st.lo ctx.st.hi +
  (dgs.map fun g => g.val fa ctx.m ctx.b ctx.sm.hi ctx.sb.hi).sum

/-- **Shared-context 2-level evaluator with caller-supplied `loValsPlain`** (enables cross-circuit reuse
of identical `plain6 ∩ plainL` `LoPat2L` entries inside `phiFastPairG`). -/
@[specialize] def evalPaired2LFaCtxWithLo (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd odd1 : GK) (oddPlan odd1Plan : GK2L)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (ctx : Paired2LFaCtx) (loValsPlain : Array GatherFactor) : FE2 :=
  let xhi := cubeAt (ctx.m.drop 11) ctx.sm.hi
  let yhiB := cubeAt (ctx.b.drop 11) ctx.sb.hi
  let yhiT := cubeAt (ctx.b.tail.drop 11) ctx.st.hi
  plainNoGK.evalW8 ctx.m ctx.b fa (fun x => ctx.sm.atI ctx.m x) (fun c => ctx.st.atI ctx.b.tail c)
    (fun y => ctx.sb.atI ctx.b y) ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi +
  evalGK2LWithLoVals plainGK plainPlan fa xhi yhiB ctx.wMidPPlain loValsPlain +
  mulE (twT ctx.b) (evalGK2LWithTables even evenPlan fa xhi yhiT ctx.wLoEven ctx.wMidPEven) +
  evalOdd2L odd odd1 oddPlan odd1Plan fa xhi yhiT (ctx.b.headD 0) ctx.wLoEven ctx.wMidPEven +
  (dgs.map fun g => g.val fa ctx.m ctx.b ctx.sm.hi ctx.sb.hi).sum

/-- **Shared-context 2-level evaluator with `evalTwinShared` for small `Odd` and caller-supplied `loValsPlain`** (`Copy 0`). -/
@[specialize] def evalPaired2LFaCtxSharedWithLo (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (ctx : Paired2LFaCtx) (loValsPlain : Array GatherFactor) : FE2 :=
  let xhi := cubeAt (ctx.m.drop 11) ctx.sm.hi
  let yhiB := cubeAt (ctx.b.drop 11) ctx.sb.hi
  let yhiT := cubeAt (ctx.b.tail.drop 11) ctx.st.hi
  plainNoGK.evalW8 ctx.m ctx.b fa (fun x => ctx.sm.atI ctx.m x) (fun c => ctx.st.atI ctx.b.tail c)
    (fun y => ctx.sb.atI ctx.b y) ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi +
  evalGK2LWithLoVals plainGK plainPlan fa xhi yhiB ctx.wMidPPlain loValsPlain +
  mulE (twT ctx.b) (evalGK2LWithTables even evenPlan fa xhi yhiT ctx.wLoEven ctx.wMidPEven) +
  evalTwinShared true odd fa ctx.b ctx.m ctx.sm.lo ctx.sm.hi ctx.st.lo ctx.st.hi +
  (dgs.map fun g => g.val fa ctx.m ctx.b ctx.sm.hi ctx.sb.hi).sum

/-- **Shared-context 2-level evaluator** for `Plain + Even + Odd + Diag`, running 2-level `(7+4) × (6+5)`
on `Plain.gk[0]`, `Even`, AND `Odd` (`odd + oddPlus1` reusing `(ctx.wLoEven, ctx.wMidPEven)`). -/
@[specialize] def evalPaired2LFaCtx (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd odd1 : GK) (oddPlan odd1Plan : GK2L)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (ctx : Paired2LFaCtx) : FE2 :=
  let loValsPlain := Array.ofFn (n := plainPlan.loPats.size) fun i => prepareGatherFactor (evalLoPat ctx.wLoPlain plainPlan.loPats[i.1])
  evalPaired2LFaCtxWithLo plainNoGK plainGK plainPlan even evenPlan odd odd1 oddPlan odd1Plan dgs fa ctx loValsPlain

/-- **Shared-context 2-level evaluator with `evalTwinShared` for small `Odd`** (Copy 0 `phiOdd6`: `21k` entries
runs `2×` faster via `evalTwinShared` than 2-level `evalOdd2L`, with zero `odd1Plan` CAF). -/
@[specialize] def evalPaired2LFaCtxShared (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (ctx : Paired2LFaCtx) : FE2 :=
  let loValsPlain := Array.ofFn (n := plainPlan.loPats.size) fun i => prepareGatherFactor (evalLoPat ctx.wLoPlain plainPlan.loPats[i.1])
  evalPaired2LFaCtxSharedWithLo plainNoGK plainGK plainPlan even evenPlan odd dgs fa ctx loValsPlain

/-- **Combined 2-level evaluator for `phiFast6` / `phiFastLeaf`** using `evalPaired2LFaCtx` (`Plain + Even + Odd2L + Diag`). -/
def evalPaired2L (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd odd1 : GK) (oddPlan odd1Plan : GK2L)
    (dgs : List DiagGroup) (pt : List FE2) : FE2 :=
  let a := pt.take 2
  let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
  let fa : ℕ → FE2 := fun o => if h : o < at4.size then at4[o] else eqAtF a o
  evalPaired2LFaCtx plainNoGK plainGK plainPlan even evenPlan odd odd1 oddPlan odd1Plan dgs fa
    (mkPaired2LFaCtx (pt.drop 2))

/-- **Combined 2-level evaluator using `evalTwinShared` for `Odd`** (`Copy 0`). -/
def evalPaired2LShared (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK)
    (dgs : List DiagGroup) (pt : List FE2) : FE2 :=
  let a := pt.take 2
  let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
  let fa : ℕ → FE2 := fun o => if h : o < at4.size then at4[o] else eqAtF a o
  evalPaired2LFaCtxShared plainNoGK plainGK plainPlan even evenPlan odd dgs fa
    (mkPaired2LFaCtx (pt.drop 2))

/-- **Combined 2-level evaluator using `evalTwinShared` for `Odd` and precomputed `PTKs`** (`Copy 0`, `phiFast6`). -/
def evalPaired2LSharedWithKs (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK)
    (dgs : List DiagGroup) (ks : PTKs) (pt : List FE2) : FE2 :=
  let a := pt.take 2
  let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
  let fa : ℕ → FE2 := fun o => if h : o < at4.size then at4[o] else eqAtF a o
  let ctx := mkPaired2LFaCtx (pt.drop 2)
  let tabs := mkPTTabs ks ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi
  let loValsPlain := Array.ofFn (n := plainPlan.loPats.size) fun i =>
    prepareGatherFactor (evalLoPat ctx.wLoPlain plainPlan.loPats[i.1])
  evalPaired2LFaCtxSharedWithLoTabs plainNoGK plainGK plainPlan even evenPlan odd dgs fa ctx tabs loValsPlain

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

theorem evalOdd2L_eq (odd : GK) (oddPlan odd1Plan : GK2L)
    (hOdOk : twinOK true odd = true) (hCb : gkColsInBounds odd = true)
    (hOd2L : gk2lOk odd oddPlan = true) (hOd12L : gk2lOk (shiftGKCols1 odd) odd1Plan = true)
    (fa : ℕ → FE2) (m b : List FE2) (hm : m.length = 20) (hb : b.length = 21) :
    evalOdd2L odd (shiftGKCols1 odd) oddPlan odd1Plan fa
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (b.headD 0)
      (mkWLo (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
        (kerMargHi (mkSEqF b.tail).lo 64 32))
      (mkWMidP (kerMargLo (mkSEqF m).lo 7 16) (kerMargLo (mkSEqF b.tail).lo 6 32)) =
    ((odd.ents.flatMap (expandTwins true)).map (qv fa (eqAtF m) (eqAtF b))).sum := by
  have hodO := hOdOk
  simp only [twinOK, Bool.and_eq_true, beq_iff_eq] at hodO
  have hbt : b.tail.length = 20 := by simp [hb]
  unfold evalOdd2L
  rw [mulE_eq, mX_xF, mulE_eq, ← mul_assoc]
  rw [evalGK2LWithTables_eq odd oddPlan hOd2L fa (eqAtF (m.take 11))
      (cubeAt (m.drop 11) (mkSEqF m).hi) (eqAtF (b.tail.take 11)) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (kerMargHi (mkSEqF m).lo 128 16) (kerMargLo (mkSEqF m).lo 7 16)
      (kerMargHi (mkSEqF b.tail).lo 64 32) (kerMargLo (mkSEqF b.tail).lo 6 32)
      (fun xl xm hxl hxm => eqAtF_take11_split m 7 xl xm (by omega) (by omega) hxl hxm)
      (fun yl ym hyl hym => eqAtF_take11_split b.tail 6 yl ym (by omega) (by omega) hyl hym)]
  rw [evalGK2LWithTables_eq (shiftGKCols1 odd) odd1Plan hOd12L fa (eqAtF (m.take 11))
      (cubeAt (m.drop 11) (mkSEqF m).hi) (eqAtF (b.tail.take 11)) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (kerMargHi (mkSEqF m).lo 128 16) (kerMargLo (mkSEqF m).lo 7 16)
      (kerMargHi (mkSEqF b.tail).lo 64 32) (kerMargLo (mkSEqF b.tail).lo 6 32)
      (fun xl xm hxl hxm => eqAtF_take11_split m 7 xl xm (by omega) (by omega) hxl hxm)
      (fun yl ym hyl hym => eqAtF_take11_split b.tail 6 yl ym (by omega) (by omega) hyl hym)]
  rw [shiftGKCols1_valW odd hCb, GK.valW_lin_ylo]
  have hlow : (fun w => b.headD 0 * eqAtF (b.tail.take 11) w +
        xF * (1 + b.headD 0) * eqAtF (b.tail.take 11) (w + 1)) =
      twinLow true (b.headD 0) (eqAtF (b.tail.take 11)) := by
    funext w; simp only [twinLow, ite_true, mulE_eq, mX_xF]; ring
  rw [hlow]
  refine (GK.valW_factored_eq odd hodO.1.1.1 fa m hm _ _ _ _ (twinWeight true b)
    (fun j => by rw [hodO.1.1.2])
    (fun v => by rw [hodO.1.1.2]; exact cubeAt_ker (m.drop 11) v) ?_).trans ?_
  · intro c h hw
    let w := odd.cw.getD c 0
    have hw' : w < 2048 := by simpa [w] using hw
    have hcarry : w + 1 < 2048 := by
      have hall : odd.cw.all (fun v => decide (v + 1 < 2048)) = true := by simpa using hodO.1.2
      by_cases hc : c < odd.cw.size
      · have hmem : odd.cw[c] ∈ odd.cw.toList := by simp
        have hcheck := List.all_eq_true.mp (by simpa only [Array.all_toList] using hall) odd.cw[c] hmem
        change odd.cw.getD c 0 + 1 < 2048
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc, Option.getD_some]
        exact of_decide_eq_true hcheck
      · dsimp only [w]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_gt hc)]
        decide
    simp only [mkSEqF, cubeAt_ker]
    cases b with
    | nil => simp at hb
    | cons b0 bs => exact twinWeight_split true b0 bs (by simp at hb; omega) w _ hw' (fun _ => hcarry)
  · rw [sum_map_flatMap]
    exact congrArg List.sum (List.map_congr_left fun q _ => (expandTwins_val true b fa (eqAtF m) q).symm)

theorem evalPaired2L_eq (P : PT) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L)
    (odd : GK) (oddPlan odd1Plan : GK2L) (dgs : List DiagGroup) (pt : List FE2)
    (hlen : pt.length = 43)
    (hPok : P.okB = true) (hPgk : P.gk.size = 1) (hPgl : (P.gk.getD 0 default).l = 11)
    (hP2L : gk2lOk (P.gk.getD 0 default) plainPlan = true)
    (hEvOk : twinOK false even = true) (hEv2L : gk2lOk even evenPlan = true)
    (hOdOk : twinOK true odd = true) (hOdCb : gkColsInBounds odd = true)
    (hOd2L : gk2lOk odd oddPlan = true) (hOd12L : gk2lOk (shiftGKCols1 odd) odd1Plan = true) :
    evalPaired2L { P with gk := #[] } (P.gk.getD 0 default) plainPlan even evenPlan
        odd (shiftGKCols1 odd) oddPlan odd1Plan dgs pt =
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
  have hd22 : (pt.drop 2).drop 20 = b := by simp [b, List.drop_drop]
  have hfa : (fun o => if h : o < (((List.range 4).map fun o => eqAtF a o).toArray).size then
      (((List.range 4).map fun o => eqAtF a o).toArray)[o] else eqAtF a o) = eqAtF a := by
    funext o; split <;> simp
  have hfaC : cubeAt a (kerF a) = eqAtF a := funext (cubeAt_ker a)
  unfold evalPaired2L evalPaired2LFaCtx evalPaired2LFaCtxWithLo mkPaired2LFaCtx evalPaired
  rw [ite_eq_left hlen]
  dsimp only
  rw [hd22]
  -- 1. `plainNoGK.evalW8` = `({P with gk := #[]}).eval8 pt`
  have hP0 : ({ P with gk := #[] } : PT).evalW8 m b
      (fun o => if h : o < (((List.range 4).map fun o => eqAtF a o).toArray).size then
        (((List.range 4).map fun o => eqAtF a o).toArray)[o] else eqAtF a o)
      (fun x => (mkSEqF m).atI m x) (fun c => (mkSEqF b.tail).atI b.tail c) (fun y => (mkSEqF b).atI b y)
      (mkSEqF m).lo (mkSEqF b.tail).lo (mkSEqF b).lo (mkSEqF m).hi (mkSEqF b).hi =
      (({ P with gk := #[] } : PT).ents.map (qv (eqAtF a) (eqAtF m) (eqAtF b))).sum := by
    have he8 : ({ P with gk := #[] } : PT).eval8 pt = ({ P with gk := #[] } : PT).eval pt := PT.eval8_eq _ _
    unfold PT.eval8 PT.eval at he8
    rw [ite_eq_left hlen, ite_eq_left hlen] at he8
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
    rw [ite_eq_left hlen]
    dsimp only
    exact evalW_eq P hPok pt hlen _ _ _ _
      (fun o => by split <;> simp)
      (fun x => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      (fun c => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      (fun y => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      _ _ _ _ _ rfl (by show kerF ((pt.drop 22).tail.take 11) = kerF ((pt.drop 22).take 12).tail; cases pt.drop 22 <;> simp) rfl rfl rfl
  -- 3. `evalGK2LWithTables plainGK` = `(plainGK.ents.map qv).sum`
  have hPlainGK : evalGK2LWithTables (P.gk.getD 0 default) plainPlan
      (fun o => if h : o < (((List.range 4).map fun o => eqAtF a o).toArray).size then
        (((List.range 4).map fun o => eqAtF a o).toArray)[o] else eqAtF a o)
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.drop 11) (mkSEqF b).hi)
      (mkWLo (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
        (kerMargHi (mkSEqF b).lo 64 32))
      (mkWMidP (kerMargLo (mkSEqF m).lo 7 16) (kerMargLo (mkSEqF b).lo 6 32)) =
      ((P.gk.getD 0 default).ents.map (qv (eqAtF a) (eqAtF m) (eqAtF b))).sum := by
    rw [hfa]
    rw [evalGK2LWithTables_eq (P.gk.getD 0 default) plainPlan hP2L (eqAtF a) (eqAtF (m.take 11))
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
  -- 5. `mulE (twT b) (evalGK2LWithTables even)` = `evalTwin false even`
  have hEven : mulE (twT b) (evalGK2LWithTables even evenPlan
      (fun o => if h : o < (((List.range 4).map fun o => eqAtF a o).toArray).size then
        (((List.range 4).map fun o => eqAtF a o).toArray)[o] else eqAtF a o)
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (mkWLo (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
        (kerMargHi (mkSEqF b.tail).lo 64 32))
      (mkWMidP (kerMargLo (mkSEqF m).lo 7 16) (kerMargLo (mkSEqF b.tail).lo 6 32))) =
      evalTwin false even (cubeAt a (kerF a)) m b := by
    rw [hfa, hfaC, mulE_eq, evalTwin_eq false even hEvOk (eqAtF a) m b hm hb]
    have hevO := hEvOk
    simp only [twinOK, Bool.and_eq_true, beq_iff_eq] at hevO
    rw [evalGK2LWithTables_eq even evenPlan hEv2L (eqAtF a) (eqAtF (m.take 11))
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
  -- 6. `evalOdd2L odd` = `evalTwin true odd`
  have hOdd : evalOdd2L odd (shiftGKCols1 odd) oddPlan odd1Plan
      (fun o => if h : o < (((List.range 4).map fun o => eqAtF a o).toArray).size then
        (((List.range 4).map fun o => eqAtF a o).toArray)[o] else eqAtF a o)
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (b.headD 0)
      (mkWLo (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
        (kerMargHi (mkSEqF b.tail).lo 64 32))
      (mkWMidP (kerMargLo (mkSEqF m).lo 7 16) (kerMargLo (mkSEqF b.tail).lo 6 32)) =
      evalTwin true odd (cubeAt a (kerF a)) m b := by
    rw [hfa, hfaC, evalOdd2L_eq odd oddPlan odd1Plan hOdOk hOdCb hOd2L hOd12L (eqAtF a) m b hm hb,
      evalTwin_eq true odd hOdOk (eqAtF a) m b hm hb]
  -- 7. Combine
  dsimp only [evalGK2LWithTables] at hPlainGK
  rw [hP0, hPlainGK, hPsplit, ← hPfull, hEven, hOdd, hfa]
  rfl

/-- **Combined 2-level evaluator with arbitrary 4-matrix weight vector `fa : ℕ → FE2`** (eliminates `vs` + `κ` in `typedProgB`). -/
def evalPaired2LFa (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd odd1 : GK) (oddPlan odd1Plan : GK2L)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (rxy : List FE2) : FE2 :=
  evalPaired2LFaCtx plainNoGK plainGK plainPlan even evenPlan odd odd1 oddPlan odd1Plan dgs fa
    (mkPaired2LFaCtx rxy)

theorem evalPaired2LFaCtx_eq_sum (P : PT) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L)
    (odd : GK) (oddPlan odd1Plan : GK2L)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (rxy : List FE2)
    (hlen : rxy.length = 41)
    (hPok : P.okB = true) (hPgk : P.gk.size = 1) (hPgl : (P.gk.getD 0 default).l = 11)
    (hP2L : gk2lOk (P.gk.getD 0 default) plainPlan = true)
    (hEvOk : twinOK false even = true) (hEv2L : gk2lOk even evenPlan = true)
    (hOdOk : twinOK true odd = true) (hOdCb : gkColsInBounds odd = true)
    (hOd2L : gk2lOk odd oddPlan = true) (hOd12L : gk2lOk (shiftGKCols1 odd) odd1Plan = true)
    (hDg : ∀ g ∈ dgs, g.log ≤ 20) :
    evalPaired2LFaCtx { P with gk := #[] } (P.gk.getD 0 default) plainPlan even evenPlan
        odd (shiftGKCols1 odd) oddPlan odd1Plan dgs fa (mkPaired2LFaCtx rxy) =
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
  unfold evalPaired2LFaCtx evalPaired2LFaCtxWithLo mkPaired2LFaCtx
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
  -- 2. `evalGK2LWithTables plainGK`
  have hPlainGK : evalGK2LWithTables (P.gk.getD 0 default) plainPlan fa
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.drop 11) (mkSEqF b).hi)
      (mkWLo (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
        (kerMargHi (mkSEqF b).lo 64 32))
      (mkWMidP (kerMargLo (mkSEqF m).lo 7 16) (kerMargLo (mkSEqF b).lo 6 32)) =
      ((P.gk.getD 0 default).ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
    rw [evalGK2LWithTables_eq (P.gk.getD 0 default) plainPlan hP2L fa (eqAtF (m.take 11))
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
  have hEven : mulE (twT b) (evalGK2LWithTables even evenPlan fa
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (mkWLo (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
        (kerMargHi (mkSEqF b.tail).lo 64 32))
      (mkWMidP (kerMargLo (mkSEqF m).lo 7 16) (kerMargLo (mkSEqF b.tail).lo 6 32))) =
      ((even.ents.flatMap (expandTwins false)).map (qv fa (eqAtF m) (eqAtF b))).sum := by
    rw [mulE_eq]
    have hevO := hEvOk
    simp only [twinOK, Bool.and_eq_true, beq_iff_eq] at hevO
    rw [evalGK2LWithTables_eq even evenPlan hEv2L fa (eqAtF (m.take 11))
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
  -- 5. `Odd` (via 2-level `evalOdd2L`)
  have hOdd : evalOdd2L odd (shiftGKCols1 odd) oddPlan odd1Plan fa
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (b.headD 0)
      (mkWLo (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
        (kerMargHi (mkSEqF b.tail).lo 64 32))
      (mkWMidP (kerMargLo (mkSEqF m).lo 7 16) (kerMargLo (mkSEqF b.tail).lo 6 32)) =
      ((odd.ents.flatMap (expandTwins true)).map (qv fa (eqAtF m) (eqAtF b))).sum :=
    evalOdd2L_eq odd oddPlan odd1Plan hOdOk hOdCb hOd2L hOd12L fa m b hm hb
  -- 6. `Diag`
  have hDiag : (dgs.map fun g => g.val fa m b (mkSEqF m).hi (mkSEqF b).hi).sum =
      ((dgs.flatMap DiagGroup.ents).map (qv fa (eqAtF m) (eqAtF b))).sum := by
    rw [sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
    have hk := hDg g hg
    exact g.val_eq fa m b (by omega) (by omega) (by omega) (by omega)
  dsimp only [evalGK2LWithTables] at hPlainGK
  rw [hP0, hPlainGK, hPsplit, hEven, hOdd, hDiag]

theorem evalPaired2LFa_eq_sum (P : PT) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L)
    (odd : GK) (oddPlan odd1Plan : GK2L)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (rxy : List FE2)
    (hlen : rxy.length = 41)
    (hPok : P.okB = true) (hPgk : P.gk.size = 1) (hPgl : (P.gk.getD 0 default).l = 11)
    (hP2L : gk2lOk (P.gk.getD 0 default) plainPlan = true)
    (hEvOk : twinOK false even = true) (hEv2L : gk2lOk even evenPlan = true)
    (hOdOk : twinOK true odd = true) (hOdCb : gkColsInBounds odd = true)
    (hOd2L : gk2lOk odd oddPlan = true) (hOd12L : gk2lOk (shiftGKCols1 odd) odd1Plan = true)
    (hDg : ∀ g ∈ dgs, g.log ≤ 20) :
    evalPaired2LFa { P with gk := #[] } (P.gk.getD 0 default) plainPlan even evenPlan
        odd (shiftGKCols1 odd) oddPlan odd1Plan dgs fa rxy =
      (P.ents.map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
      ((even.ents.flatMap (expandTwins false)).map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
      ((odd.ents.flatMap (expandTwins true)).map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
      ((dgs.flatMap DiagGroup.ents).map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum :=
  evalPaired2LFaCtx_eq_sum P plainPlan even evenPlan odd oddPlan odd1Plan dgs fa rxy hlen
    hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk hOdCb hOd2L hOd12L hDg

def evalPaired2LFaShared (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (rxy : List FE2) : FE2 :=
  evalPaired2LFaCtxShared plainNoGK plainGK plainPlan even evenPlan odd dgs fa
    (mkPaired2LFaCtx rxy)

theorem evalPaired2LFaCtxShared_eq_sum (P : PT) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L)
    (odd : GK) (dgs : List DiagGroup) (fa : ℕ → FE2) (rxy : List FE2)
    (hlen : rxy.length = 41)
    (hPok : P.okB = true) (hPgk : P.gk.size = 1) (hPgl : (P.gk.getD 0 default).l = 11)
    (hP2L : gk2lOk (P.gk.getD 0 default) plainPlan = true)
    (hEvOk : twinOK false even = true) (hEv2L : gk2lOk even evenPlan = true)
    (hOdOk : twinOK true odd = true)
    (hDg : ∀ g ∈ dgs, g.log ≤ 20) :
    evalPaired2LFaCtxShared { P with gk := #[] } (P.gk.getD 0 default) plainPlan even evenPlan
        odd dgs fa (mkPaired2LFaCtx rxy) =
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
  unfold evalPaired2LFaCtxShared evalPaired2LFaCtxSharedWithLo mkPaired2LFaCtx
  dsimp only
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
  have hPlainGK : evalGK2LWithTables (P.gk.getD 0 default) plainPlan fa
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.drop 11) (mkSEqF b).hi)
      (mkWLo (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
        (kerMargHi (mkSEqF b).lo 64 32))
      (mkWMidP (kerMargLo (mkSEqF m).lo 7 16) (kerMargLo (mkSEqF b).lo 6 32)) =
      ((P.gk.getD 0 default).ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
    rw [evalGK2LWithTables_eq (P.gk.getD 0 default) plainPlan hP2L fa (eqAtF (m.take 11))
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
  have hEven : mulE (twT b) (evalGK2LWithTables even evenPlan fa
      (cubeAt (m.drop 11) (mkSEqF m).hi) (cubeAt (b.tail.drop 11) (mkSEqF b.tail).hi)
      (mkWLo (prepareGather 128 fun i => (kerMargHi (mkSEqF m).lo 128 16).getD i 0)
        (kerMargHi (mkSEqF b.tail).lo 64 32))
      (mkWMidP (kerMargLo (mkSEqF m).lo 7 16) (kerMargLo (mkSEqF b.tail).lo 6 32))) =
      ((even.ents.flatMap (expandTwins false)).map (qv fa (eqAtF m) (eqAtF b))).sum := by
    rw [mulE_eq]
    have hevO := hEvOk
    simp only [twinOK, Bool.and_eq_true, beq_iff_eq] at hevO
    rw [evalGK2LWithTables_eq even evenPlan hEv2L fa (eqAtF (m.take 11))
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
  have hOdd : evalTwinShared true odd fa b m (mkSEqF m).lo (mkSEqF m).hi (mkSEqF b.tail).lo (mkSEqF b.tail).hi =
      ((odd.ents.flatMap (expandTwins true)).map (qv fa (eqAtF m) (eqAtF b))).sum := by
    rw [show evalTwinShared true odd fa b m (mkSEqF m).lo (mkSEqF m).hi (mkSEqF b.tail).lo (mkSEqF b.tail).hi =
        evalTwin true odd fa m b from rfl]
    exact evalTwin_eq true odd hOdOk fa m b hm hb
  have hDiag : (dgs.map fun g => g.val fa m b (mkSEqF m).hi (mkSEqF b).hi).sum =
      ((dgs.flatMap DiagGroup.ents).map (qv fa (eqAtF m) (eqAtF b))).sum := by
    rw [sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
    have hk := hDg g hg
    exact g.val_eq fa m b (by omega) (by omega) (by omega) (by omega)
  dsimp only [evalGK2LWithTables] at hPlainGK
  rw [hP0, hPlainGK, hPsplit, hEven, hOdd, hDiag]

theorem evalPaired2LShared_eq (P : PT) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L)
    (odd : GK) (dgs : List DiagGroup) (pt : List FE2)
    (hlen : pt.length = 43)
    (hPok : P.okB = true) (hPgk : P.gk.size = 1) (hPgl : (P.gk.getD 0 default).l = 11)
    (hP2L : gk2lOk (P.gk.getD 0 default) plainPlan = true)
    (hEvOk : twinOK false even = true) (hEv2L : gk2lOk even evenPlan = true)
    (hOdOk : twinOK true odd = true)
    (hDg : ∀ g ∈ dgs, g.log ≤ 20) :
    evalPaired2LShared { P with gk := #[] } (P.gk.getD 0 default) plainPlan even evenPlan
        odd dgs pt =
      evalPaired P even odd pt +
        (dgs.map fun g => g.val (eqAtF (pt.take 2)) ((pt.drop 2).take 20) (pt.drop 22)
          (kerF (((pt.drop 2).take 20).drop 11)) (kerF ((pt.drop 22).drop 11))).sum := by
  have hlen41 : (pt.drop 2).length = 41 := by simp [hlen]
  let a := pt.take 2
  let m := (pt.drop 2).take 20
  let b := pt.drop 22
  have hm : m.length = 20 := by simp [m, hlen]
  have hb : b.length = 21 := by simp [b, hlen]
  have hd22 : (pt.drop 2).drop 20 = b := by simp [b, List.drop_drop]
  have hfa : (fun o => if h : o < (((List.range 4).map fun o => eqAtF a o).toArray).size then
      (((List.range 4).map fun o => eqAtF a o).toArray)[o] else eqAtF a o) = eqAtF a := by
    funext o; split <;> simp
  unfold evalPaired2LShared
  rw [evalPaired2LFaCtxShared_eq_sum P plainPlan even evenPlan odd dgs _ (pt.drop 2) hlen41
    hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk hDg, hfa, hd22]
  unfold evalPaired
  rw [ite_eq_left hlen]
  dsimp only
  have hP8 : P.eval8 pt = (P.ents.map (qv (eqAtF a) (eqAtF m) (eqAtF b))).sum := by
    rw [PT.eval8_eq]
    unfold PT.eval
    rw [ite_eq_left hlen]; dsimp only
    exact evalW_eq P hPok pt hlen _ _ _ _
      (fun o => by split <;> simp)
      (fun x => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      (fun c => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      (fun y => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
      _ _ _ _ _ rfl
      (by show kerF ((pt.drop 22).tail.take 11) = kerF ((pt.drop 22).take 12).tail
          cases pt.drop 22 <;> simp)
      rfl rfl rfl
  have hfc : cubeAt a (kerF a) = eqAtF a := funext (cubeAt_ker a)
  have hdiag : ((dgs.flatMap DiagGroup.ents).map (qv (eqAtF a) (eqAtF m) (eqAtF b))).sum =
      (dgs.map fun g => g.val (eqAtF a) m b (kerF (m.drop 11)) (kerF (b.drop 11))).sum := by
    rw [sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
    have hk := hDg g hg
    exact (g.val_eq (eqAtF a) m b (by omega) (by omega) (by omega) (by omega)).symm
  rw [hP8, hfc, evalTwin_eq false even hEvOk (eqAtF a) m b hm hb,
    evalTwin_eq true odd hOdOk (eqAtF a) m b hm hb, hdiag]

theorem evalPaired2LFaCtxWithLoTabs_eq (plainNoGK : PT) (hok : plainNoGK.okB = true) (ks : PTKs)
    (plainGK : GK) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L) (odd odd1 : GK) (oddPlan odd1Plan : GK2L)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (rxy : List FE2) (hlen : rxy.length = 41)
    (loValsPlain : Array GatherFactor) :
    let ctx := mkPaired2LFaCtx rxy
    evalPaired2LFaCtxWithLoTabs plainNoGK plainGK plainPlan even evenPlan odd odd1 oddPlan odd1Plan dgs fa ctx
      (mkPTTabs ks ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi) loValsPlain =
    evalPaired2LFaCtxWithLo plainNoGK plainGK plainPlan even evenPlan odd odd1 oddPlan odd1Plan dgs fa ctx
      loValsPlain := by
  dsimp only [evalPaired2LFaCtxWithLoTabs, evalPaired2LFaCtxWithLo, mkPaired2LFaCtx]
  have hW := plainNoGK.evalW8With_eq_evalW8 hok ks (rxy.take 20) (rxy.drop 20) (by simp [hlen]) (by simp [hlen])
    fa (fun x => (mkSEqF (rxy.take 20)).atI (rxy.take 20) x)
    (fun c => (mkSEqF (rxy.drop 20).tail).atI (rxy.drop 20).tail c)
    (fun y => (mkSEqF (rxy.drop 20)).atI (rxy.drop 20) y)
    (fun x => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
    (fun c => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
    (fun y => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
    (mkSEqF (rxy.take 20)).lo (mkSEqF (rxy.drop 20).tail).lo (mkSEqF (rxy.drop 20)).lo
    (mkSEqF (rxy.take 20)).hi (mkSEqF (rxy.drop 20)).hi rfl
    (by show kerF ((rxy.drop 20).tail.take 11) = kerF ((rxy.drop 20).take 12).tail; cases rxy.drop 20 <;> simp)
    rfl rfl rfl
  rw [hW]

theorem evalPaired2LFaCtxSharedWithLoTabs_eq (plainNoGK : PT) (hok : plainNoGK.okB = true) (ks : PTKs)
    (plainGK : GK) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L) (odd : GK)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (rxy : List FE2) (hlen : rxy.length = 41)
    (loValsPlain : Array GatherFactor) :
    let ctx := mkPaired2LFaCtx rxy
    evalPaired2LFaCtxSharedWithLoTabs plainNoGK plainGK plainPlan even evenPlan odd dgs fa ctx
      (mkPTTabs ks ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi) loValsPlain =
    evalPaired2LFaCtxSharedWithLo plainNoGK plainGK plainPlan even evenPlan odd dgs fa ctx
      loValsPlain := by
  dsimp only [evalPaired2LFaCtxSharedWithLoTabs, evalPaired2LFaCtxSharedWithLo, mkPaired2LFaCtx]
  have hW := plainNoGK.evalW8With_eq_evalW8 hok ks (rxy.take 20) (rxy.drop 20) (by simp [hlen]) (by simp [hlen])
    fa (fun x => (mkSEqF (rxy.take 20)).atI (rxy.take 20) x)
    (fun c => (mkSEqF (rxy.drop 20).tail).atI (rxy.drop 20).tail c)
    (fun y => (mkSEqF (rxy.drop 20)).atI (rxy.drop 20) y)
    (fun x => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
    (fun c => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
    (fun y => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
    (mkSEqF (rxy.take 20)).lo (mkSEqF (rxy.drop 20).tail).lo (mkSEqF (rxy.drop 20)).lo
    (mkSEqF (rxy.take 20)).hi (mkSEqF (rxy.drop 20)).hi rfl
    (by show kerF ((rxy.drop 20).tail.take 11) = kerF ((rxy.drop 20).take 12).tail; cases rxy.drop 20 <;> simp)
    rfl rfl rfl
  rw [hW]

theorem evalPaired2LSharedWithKs_eq (P : PT) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L)
    (odd : GK) (dgs : List DiagGroup) (ks : PTKs) (pt : List FE2)
    (hlen : pt.length = 43)
    (hPok : P.okB = true) (hPgk : P.gk.size = 1) (hPgl : (P.gk.getD 0 default).l = 11)
    (hP2L : gk2lOk (P.gk.getD 0 default) plainPlan = true)
    (hEvOk : twinOK false even = true) (hEv2L : gk2lOk even evenPlan = true)
    (hOdOk : twinOK true odd = true)
    (hDg : ∀ g ∈ dgs, g.log ≤ 20) :
    evalPaired2LSharedWithKs { P with gk := #[] } (P.gk.getD 0 default) plainPlan even evenPlan
        odd dgs ks pt =
      evalPaired P even odd pt +
        (dgs.map fun g => g.val (eqAtF (pt.take 2)) ((pt.drop 2).take 20) (pt.drop 22)
          (kerF (((pt.drop 2).take 20).drop 11)) (kerF ((pt.drop 22).drop 11))).sum := by
  have hlen41 : (pt.drop 2).length = 41 := by simp [hlen]
  unfold evalPaired2LSharedWithKs
  rw [evalPaired2LFaCtxSharedWithLoTabs_eq { P with gk := #[] } (pt_noGK_okB P hPok) ks
    (P.gk.getD 0 default) plainPlan even evenPlan odd dgs _ (pt.drop 2) hlen41]
  exact evalPaired2LShared_eq P plainPlan even evenPlan odd dgs pt hlen hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk hDg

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
