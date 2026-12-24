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

-- On a one-hot word, a de Bruijn multiply gives a unique six-bit
-- table index. The specification covers all nonzero powers of two.
private def bitPositions : Array UInt64 := #[
  0, 1, 48, 2, 57, 49, 28, 3, 61, 58, 50, 42, 38, 29, 17, 4,
  62, 55, 59, 36, 53, 51, 43, 22, 45, 39, 33, 30, 24, 18, 12, 5,
  63, 47, 56, 27, 60, 41, 37, 16, 54, 35, 52, 21, 44, 32, 23, 11,
  46, 26, 40, 15, 34, 20, 31, 10, 25, 14, 19, 9, 13, 8, 7, 6]

@[inline] private def ctz64 (x : UInt64) : UInt64 :=
  bitPositions.getD ((x * 0x03f79d71b4cb0a89) >>> 58).toNat 0

-- Keep a singleton's data in the group record. Retain the original
-- index array for the group checker and the general evaluator.
structure CoeffRun where
  re : UInt64
  im : UInt64
  idxs : Array ℕ
  count : ℕ
  first : ℕ
  shift : UInt64
  power : Bool
  shift_eq : shift = ctz64 re
  power_eq : power = ((im == 0) && (re != 0) && ((re &&& (re - 1)) == 0))
  count_eq : count = idxs.size
  first_eq : first = idxs.getD 0 0

private def coeffRun (r i : UInt64) (xs : Array ℕ) : CoeffRun :=
  ⟨r, i, xs, xs.size, xs.getD 0 0, ctz64 r,
    (i == 0) && (r != 0) && ((r &&& (r - 1)) == 0), rfl, rfl, rfl, rfl⟩

instance : Inhabited CoeffRun := ⟨coeffRun 0 0 #[]⟩

abbrev CoeffRun.coeff (c : CoeffRun) : FE2 := ⟨⟨c.re⟩, ⟨c.im⟩⟩

theorem CoeffRun.ext (a b : CoeffRun) (hr : a.coeff.re.val = b.coeff.re.val)
    (hi : a.coeff.im.val = b.coeff.im.val) (hx : a.idxs = b.idxs) : a = b := by
  obtain ⟨ar, ai, ax, an, af, ak, ap, rfl, rfl, rfl, rfl⟩ := a
  obtain ⟨br, bi, bx, bn, bf, bk, bp, rfl, rfl, rfl, rfl⟩ := b
  simp only at hr hi
  dsimp only at hx
  subst br; subst bi; subst bx
  rfl

private theorem CoeffRun.first_single (c : CoeffRun) (h : c.idxs.size = 1) :
    c.first = c.idxs[0]'(by omega) := by
  rw [c.first_eq]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show 0 < c.idxs.size by omega)]

/-- One deduplicated `7 × 6` (`128 × 64`) low-tile pattern (`loIdx = xl * 64 + yl < 8192`):
`unitIdx` holds `c = 1` entries (pure XORs, zero multiplications); `coeffGrps` groups non-unit
entries by identical coefficient `c`. -/
structure LoPat2L where
  unitIdx : Array ℕ
  coeffGrps : Array CoeffRun
  bounded : Bool
  computed : bounded = unitIdx.all (fun i => decide (i < 8192))
  valid : bounded = true → ∀ j (h : j < unitIdx.size), unitIdx[j] < 8192

private def prepareLoPat (a : Array ℕ) (g : Array CoeffRun) : LoPat2L :=
  ⟨a, g, a.all (fun i => decide (i < 8192)), rfl, by
    intro ha j hj
    simp only [← Array.all_toList, List.all_eq_true, decide_eq_true_eq] at ha
    exact ha _ (by simp)⟩

instance : Inhabited LoPat2L := ⟨prepareLoPat #[] #[]⟩

/-- Every packed low index fits `< 8192`. -/
def LoPat2L.okB (p : LoPat2L) : Bool :=
  p.unitIdx.all (fun idx => decide (idx < 8192)) &&
    p.coeffGrps.all (fun cg => cg.idxs.all (fun idx => decide (idx < 8192)))

/-- Expanded `(coef, loIdx)` entries of a low-tile pattern. -/
def LoPat2L.ents (p : LoPat2L) : List (FE2 × ℕ) :=
  p.unitIdx.toList.map (fun idx => (1, idx)) ++
    p.coeffGrps.toList.flatMap fun cg => cg.idxs.toList.map (fun idx => (cg.coeff, idx))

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
private def loPatKey (units : Array ℕ) (cgs : Array CoeffRun) : List UInt64 := Id.run do
  let mut ks : Array UInt64 := Array.mkEmpty (2 + units.size + 3 * cgs.size)
  ks := ks.push units.size.toUInt64
  for u in units do
    ks := ks.push u.toUInt64
  ks := ks.push cgs.size.toUInt64
  for cg in cgs do
    ks := ks.push cg.coeff.re.val
    ks := ks.push cg.coeff.im.val
    ks := ks.push cg.idxs.size.toUInt64
    for idx in cg.idxs do
      ks := ks.push idx.toUInt64
  return ks.toList

-- Copy the finished tables in traversal order. The builder interleaves
-- them with temporary hash maps, lists and sorting buffers. The same
-- group-by-group circuit check validates the compact copy at startup.
private def denseIndices (xs : Array ℕ) : Array ℕ :=
  xs.foldl (fun out i => out.push i) (Array.mkEmpty xs.size)

private def densePatterns (ps : Array LoPat2L) : Array LoPat2L := Id.run do
  let mut out : Array LoPat2L := Array.mkEmpty ps.size
  for p in ps do
    let mut groups : Array CoeffRun := Array.mkEmpty p.coeffGrps.size
    for run in p.coeffGrps do
      groups := groups.push (coeffRun run.re run.im (denseIndices run.idxs))
    out := out.push (prepareLoPat (denseIndices p.unitIdx) groups)
  return out

-- Evaluate runs of similar lengths together, retaining the old order
-- within each class. The group checker validates the remapped indices.
private def orderPatterns (ps : Array LoPat2L) (gs : Array (Array ℕ)) : GK2L := Id.run do
  let mut order : Array (ℕ × ℕ) := Array.mkEmpty ps.size
  for i in [:ps.size] do
    let p := ps.getD i (prepareLoPat #[] #[])
    let key := 128 * min 32 p.coeffGrps.size + min 127 p.unitIdx.size
    order := order.push (key, i)
  order := order.qsort fun a b => decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))
  let mut perm := Array.replicate ps.size 0
  let mut sorted : Array LoPat2L := Array.mkEmpty ps.size
  for ref in order do
    perm := perm.setIfInBounds ref.2 sorted.size
    sorted := sorted.push (ps.getD ref.2 (prepareLoPat #[] #[]))
  let groups := gs.map fun xs => xs.map fun k => k % 512 + 512 * perm.getD (k / 512) 0
  return ⟨densePatterns sorted, groups.map denseIndices⟩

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
      let isPow2Ck : UInt64 × UInt64 → Bool := fun ck =>
        (ck.2 == 0) && (ck.1 != 0) && ((ck.1 &&& (ck.1 - 1)) == 0)
      let sKeys := ckeys.qsort fun a b =>
        let pa := isPow2Ck a
        let pb := isPow2Ck b
        if pa != pb then pa
        else decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))
      let mut cgs : Array CoeffRun := Array.mkEmpty sKeys.size
      for ck in sKeys do
        let idxs := (byC.getD ck #[]).qsort fun a b => decide (a < b)
        cgs := cgs.push (coeffRun ck.1 ck.2 idxs)
      let key := loPatKey sUnits cgs
      let patId ← match patMap.get? key with
        | some pid => pure pid
        | none =>
          let pid := loPats.size
          loPats := loPats.push (prepareLoPat sUnits cgs)
          patMap := patMap.insert key pid
          pure pid
      midArr := midArr.push (midIdx + 512 * patId)
    grpMid := grpMid.push midArr
  return orderPatterns loPats grpMid

/-- Structural equality on `LoPat2L` for cross-circuit `loVals` reuse check at startup. -/
def loPatEq (a b : LoPat2L) : Bool :=
  (a.unitIdx == b.unitIdx) && (a.coeffGrps.size == b.coeffGrps.size) &&
    (List.range a.coeffGrps.size).all fun i =>
      let ca := a.coeffGrps.getD i default
      let cb := b.coeffGrps.getD i default
      (ca.coeff.re.val == cb.coeff.re.val) && (ca.coeff.im.val == cb.coeff.im.val) && (ca.idxs == cb.idxs)

theorem loPatEq_eq {a b : LoPat2L} (h : loPatEq a b = true) : a = b := by
  simp only [loPatEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hu, hsz⟩, hall⟩ := h
  cases a with
  | mk ua ca ba ea va =>
    cases b with
    | mk ub cb bb eb vb =>
      dsimp only at hu hsz hall
      subst hu
      subst ba; subst bb
      congr 1
      apply Array.ext hsz
      intro i hi1 hi2
      have hc := hall i hi1
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1,
        Array.getElem?_eq_getElem hi2, Option.getD_some] at hc
      obtain ⟨⟨hr, him⟩, hidxs⟩ := hc
      exact CoeffRun.ext _ _ hr him hidxs

private def loPatHash (p : LoPat2L) : UInt64 := Id.run do
  let mut h : UInt64 := p.unitIdx.size.toUInt64 * 0x9e3779b97f4a7c15
  for u in p.unitIdx do
    h := (h ^^^ u.toUInt64) * 0xbf58476d1ce4e5b9
  h := (h ^^^ p.coeffGrps.size.toUInt64) * 0x94d049bb133111eb
  for cg in p.coeffGrps do
    h := (h ^^^ cg.coeff.re.val) * 0x9e3779b97f4a7c15
    h := (h ^^^ cg.coeff.im.val) * 0xbf58476d1ce4e5b9
    h := (h ^^^ cg.idxs.size.toUInt64) * 0x94d049bb133111eb
    for idx in cg.idxs do
      h := (h ^^^ idx.toUInt64) * 0x9e3779b97f4a7c15
  return h

/-- Build an untrusted reuse index map from `src` into `dst`: `rmap[i] < src.size` means `src[rmap[i]] = dst[i]`,
else `src.size` means `dst[i]` must be evaluated directly. O(N) via bucketed `UInt64` hash. -/
def buildReuseMap (src dst : Array LoPat2L) : Array ℕ := Id.run do
  let mut m : Std.HashMap UInt64 (List ℕ) := {}
  for i in [0:src.size] do
    let p := src.getD i default
    let h := loPatHash p
    let bucket := m.getD h []
    m := m.insert h (i :: bucket)
  let mut out : Array ℕ := Array.mkEmpty dst.size
  for i in [0:dst.size] do
    let p := dst.getD i default
    let h := loPatHash p
    let bucket := m.getD h []
    let hit := (bucket.find? fun j => loPatEq (src.getD j default) p).getD src.size
    out := out.push hit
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
    let idx := idxs[i]
    if h0 : idx < wLo.size then
      let v := wLo[idx]
      sumXorIdx wLo idxs (i + 1) (r ^^^ v.re.val) (im ^^^ v.im.val)
    else
      sumXorIdx wLo idxs (i + 1) r im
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
    rw [sumXorIdx, dite_eq_left hi]; dsimp only
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [Array.getElem_toList, List.map_cons, List.sum_cons]
    by_cases h0 : idxs[i] < wLo.size
    · rw [dite_eq_left h0, sumXorIdx_go wLo idxs d (i + 1) _ _ (by omega)]
      have hget : wLo[idxs[i]] = wLo.getD idxs[i] 0 := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0]
      rw [hget]
      rw [show (⟨⟨r ^^^ (wLo.getD idxs[i] 0).re.val⟩, ⟨im ^^^ (wLo.getD idxs[i] 0).im.val⟩⟩ : FE2) =
        ⟨⟨r⟩, ⟨im⟩⟩ + wLo.getD idxs[i] 0 from rfl, add_assoc]
    · rw [dite_eq_right h0, sumXorIdx_go wLo idxs d (i + 1) _ _ (by omega)]
      have hget : wLo.getD idxs[i] 0 = 0 := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt h0)]
      rw [hget, zero_add]

theorem sumXorIdx_eq (wLo : Array FE2) (idxs : Array ℕ) :
    sumXorIdx wLo idxs 0 0 0 = (idxs.toList.map fun idx => wLo.getD idx 0).sum := by
  rw [sumXorIdx_go wLo idxs _ 0 0 0 rfl, List.drop_zero, fe2_zero_mk, zero_add]

/-- Evaluate one `LoPat2L`: unit entries are pure XORs; non-unit groups accumulate unreduced in `U6` via `m2UK`. -/
@[inline] def evalLoPat (wLo : Array FE2) (p : LoPat2L) : FE2 :=
  let u0 := sumXorIdx wLo p.unitIdx 0 0 0
  if p.coeffGrps.size = 0 then u0
  else
    u0 + sumArrU p.coeffGrps fun cg =>
      let s := sumXorIdx wLo cg.idxs 0 0 0
      if cg.coeff.im.val = 0 then
        if cg.coeff.re.val = 1 then U6.ofE s else m2UK cg.coeff.re.val s
      else if cg.coeff.re.val = 0 ∧ cg.coeff.im.val = 1 then U6.ofE (KT.mX s)
      else m2U cg.coeff s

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
    have hmul : (cg.idxs.toList.map ((fun e : FE2 × ℕ => e.1 * wLo.getD e.2 0) ∘ fun idx => (cg.coeff, idx))).sum =
        cg.coeff * (cg.idxs.toList.map fun idx => wLo.getD idx 0).sum := by
      rw [← List.sum_map_mul_left]
      rfl
    rw [hmul, ← sumXorIdx_eq]
    obtain ⟨rv, iv, idxs, sz, first, k, pow, hk, hp, hs, hf⟩ := cg
    dsimp only [CoeffRun.coeff]
    by_cases hi : iv = 0
    · rw [ite_eq_left hi]; subst iv
      by_cases hr : rv = 1
      · rw [ite_eq_left hr]; subst rv; rw [fin_ofE]; exact (one_mul _).symm
      · rw [ite_eq_right hr]; exact fin_m2UK_eq rv _
    · rw [ite_eq_right hi]
      by_cases hx : rv = 0 ∧ iv = 1
      · rw [ite_eq_left hx]; obtain ⟨rfl, rfl⟩ := hx; rw [fin_ofE]; exact KT.mX_eq _
      · rw [ite_eq_right hx]; exact fin_m2U_eq _ _

private theorem sumXorIdx_singleton (wLo : Array FE2) (idxs : Array ℕ) (h1 : idxs.size = 1) :
    wLo.getD (idxs[0]'(by omega)) 0 = sumXorIdx wLo idxs 0 0 0 := by
  rw [sumXorIdx, dite_eq_left (by omega)]
  dsimp only
  by_cases h0 : idxs[0] < wLo.size
  · rw [dite_eq_left h0, sumXorIdx, dite_eq_right (by omega)]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0, UInt64.zero_xor]
  · rw [dite_eq_right h0, sumXorIdx, dite_eq_right (by omega)]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt h0)]; rfl

@[inline] private def ctzReference (x : UInt64) : UInt64 :=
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

private theorem ctzReference_spec (r : UInt64) (hr0 : r ≠ 0) (hpow : r &&& (r - 1) = 0) :
    (1 : UInt64) <<< ctzReference r = r ∧ (ctzReference r).toNat < 64 := by
  unfold ctzReference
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

private theorem bitPositions_ok : ∀ i : Fin 64,
    ctz64 ((1 : UInt64) <<< UInt64.ofNat i.val) = UInt64.ofNat i.val := by
  decide +kernel

private theorem ctz64_spec (r : UInt64) (hr0 : r ≠ 0) (hpow : r &&& (r - 1) = 0) :
    (1 : UInt64) <<< ctz64 r = r ∧ (ctz64 r).toNat < 64 := by
  obtain ⟨he, hlt⟩ := ctzReference_spec r hr0 hpow
  have ht := bitPositions_ok ⟨(ctzReference r).toNat, hlt⟩
  simp only [UInt64.ofNat_toNat, he] at ht
  rw [ht]
  exact ⟨he, hlt⟩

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

/-- Second phase of `coeffGrps` (non-`pow2` / general elements): keeps `cg.idxs.size = 1` borrowed
(`ZERO lean_inc/dec`) and inlines `m2UK`/`m2U` (`ZERO U6` heap allocs) on the 97% hot path. -/
@[specialize] private def sumMulGrpsGF (wLo : @& Array FE2) (grps : @& Array CoeffRun) (i : ℕ)
    (u0r u0im l0 l1 lm h0 h1 hm : UInt64) : GatherFactor :=
  if h : i < grps.size then
    let cg := grps[i]
    let c := cg.coeff
    if hsz1 : cg.idxs.size = 1 then
      let idx0 := cg.idxs[0]'(by omega)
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
      let s := sumXorIdx wLo cg.idxs 0 0 0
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

private theorem sumMulGrpsGF_go (wLo : Array FE2) (grps : Array CoeffRun) :
    ∀ (d i : ℕ) (u0r u0im l0 l1 lm h0 h1 hm : UInt64), grps.size - i = d →
      sumMulGrpsGF wLo grps i u0r u0im l0 l1 lm h0 h1 hm =
        prepareGatherFactor ((⟨⟨u0r⟩, ⟨u0im⟩⟩ : FE2) + (U6.mk l0 l1 lm h0 h1 hm).fin +
          ((grps.toList.drop i).map fun cg => cg.coeff * sumXorIdx wLo cg.idxs 0 0 0).sum)
  | 0, i, u0r, u0im, l0, l1, lm, h0, h1, hm, hd => by
    rw [sumMulGrpsGF, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    simp only [sumMulFinish, List.map_nil, List.sum_nil, add_zero]
    rfl
  | d + 1, i, u0r, u0im, l0, l1, lm, h0, h1, hm, hd => by
    have hi : i < grps.size := by omega
    rw [sumMulGrpsGF, dite_eq_left hi]; dsimp only
    rw [List.drop_eq_getElem_cons (by simpa using hi), Array.getElem_toList]
    simp only [List.map_cons, List.sum_cons]
    set s := sumXorIdx wLo grps[i].idxs 0 0 0
    set rv := grps[i].coeff.re.val
    set iv := grps[i].coeff.im.val
    have hcg1 : grps[i].coeff = ⟨⟨rv⟩, ⟨iv⟩⟩ := rfl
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
          let u := m2U grps[i].coeff x
          sumMulGrpsGF wLo grps (i + 1) u0r u0im
            (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)) =
        prepareGatherFactor ((⟨⟨u0r⟩, ⟨u0im⟩⟩ : FE2) + (U6.mk l0 l1 lm h0 h1 hm).fin +
          (grps[i].coeff * s + ((grps.toList.drop (i + 1)).map fun cg => cg.coeff * sumXorIdx wLo cg.idxs 0 0 0).sum)) := by
      intro x hx
      subst hx
      by_cases him0 : iv = 0
      · rw [ite_eq_left him0]
        by_cases hre1 : rv = 1
        · rw [ite_eq_left hre1, sumMulGrpsGF_go wLo grps d (i + 1) _ _ l0 l1 lm h0 h1 hm (by omega)]
          congr 1
          have h1 : grps[i].coeff = 1 := by rw [hcg1, hre1, him0]; rfl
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
          have hadd : U6.mk (l0 ^^^ (m2U grps[i].coeff s).l0) (l1 ^^^ (m2U grps[i].coeff s).l1)
              (lm ^^^ (m2U grps[i].coeff s).lm) (h0 ^^^ (m2U grps[i].coeff s).h0)
              (h1 ^^^ (m2U grps[i].coeff s).h1) (hm ^^^ (m2U grps[i].coeff s).hm) =
              (U6.mk l0 l1 lm h0 h1 hm).add (m2U grps[i].coeff s) := rfl
          rw [hadd, fin_add, fin_m2U_eq]; ring
    by_cases hsz1 : grps[i].idxs.size = 1
    · rw [dite_eq_left hsz1]
      by_cases hw0 : grps[i].idxs[0] < wLo.size
      · rw [dite_eq_left hw0]
        have hs1 : wLo[grps[i].idxs[0]] = s := by
          have hget : wLo[grps[i].idxs[0]] = wLo.getD (grps[i].idxs[0]'(by omega)) 0 := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw0]
          rw [hget]; exact sumXorIdx_singleton wLo grps[i].idxs hsz1
        have hbr := hstep wLo[grps[i].idxs[0]] hs1
        simpa only [beq_iff_eq, Bool.and_eq_true] using hbr
      · rw [dite_eq_right hw0, sumMulGrpsGF_go wLo grps d (i + 1) u0r u0im l0 l1 lm h0 h1 hm (by omega)]
        have hs0 : s = 0 := by
          dsimp only [s]
          rw [← sumXorIdx_singleton wLo grps[i].idxs hsz1]
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hw0)]
        rw [hs0, mul_zero, zero_add]
    · rw [dite_eq_right hsz1]
      have hbr := hstep s rfl
      have hm_ni : m2UK_ni grps[i].re s = m2UK grps[i].re s := rfl
      have hm2_ni : m2U_ni grps[i].coeff s = m2U grps[i].coeff s := rfl
      simpa only [beq_iff_eq, Bool.and_eq_true, hm_ni, hm2_ni] using! hbr

@[specialize] private def sumMulGrpsGFU (wLo : @& Array FE2) (grps : @& Array CoeffRun)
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
    let c := cg.coeff
    if hsz1 : cg.count = 1 then
      let idx0 := cg.first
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
      let s := sumXorIdx wLo cg.idxs 0 0 0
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

private theorem sumMulGrpsGFU_eq (wLo : Array FE2) (grps : Array CoeffRun)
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
      simp only [CoeffRun.count_eq]
      by_cases hsz1 : grps[i.toNat].idxs.size = 1
      · rw [dite_eq_left hsz1, dite_eq_left hsz1]
        simp only [CoeffRun.first_single _ hsz1]
        by_cases hw0 : grps[i.toNat].idxs[0] < wLo.size
        · rw [dite_eq_left hw0, dite_eq_left hw0]
          have hw0U : (USize.ofNat grps[i.toNat].idxs[0]).toNat = grps[i.toNat].idxs[0] :=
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
@[specialize] private def sumPow2GrpsGF (wLo : @& Array FE2) (grps : @& Array CoeffRun) (i : ℕ)
    (u0r u0im u0rh u0ih : UInt64) : GatherFactor :=
  if h : i < grps.size then
    let cg := grps[i]
    let c := cg.coeff
    if hpow : (c.im.val == 0) && (c.re.val != 0) && ((c.re.val &&& (c.re.val - 1)) == 0) then
      if h1 : cg.idxs.size = 1 then
        let idx0 := cg.idxs[0]'(by omega)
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
        let s := sumXorIdx wLo cg.idxs 0 0 0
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

private theorem sumPow2GrpsGF_go (wLo : Array FE2) (grps : Array CoeffRun) :
    ∀ (d i : ℕ) (u0r u0im u0rh u0ih : UInt64), grps.size - i = d →
      sumPow2GrpsGF wLo grps i u0r u0im u0rh u0ih =
        prepareGatherFactor ((⟨⟨FK.reduce u0r u0rh⟩, ⟨FK.reduce u0im u0ih⟩⟩ : FE2) +
          ((grps.toList.drop i).map fun cg => cg.coeff * sumXorIdx wLo cg.idxs 0 0 0).sum)
  | 0, i, u0r, u0im, u0rh, u0ih, hd => by
    rw [sumPow2GrpsGF, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    simp only [prepGF2, List.map_nil, List.sum_nil, add_zero]
  | d + 1, i, u0r, u0im, u0rh, u0ih, hd => by
    have hi : i < grps.size := by omega
    rw [sumPow2GrpsGF, dite_eq_left hi]; dsimp only
    set rv := grps[i].coeff.re.val
    set iv := grps[i].coeff.im.val
    have hcg1 : grps[i].coeff = ⟨⟨rv⟩, ⟨iv⟩⟩ := rfl
    by_cases hpow : iv = 0 ∧ rv ≠ 0 ∧ rv &&& (rv - 1) = 0
    · obtain ⟨him0, hne0, hpow0⟩ := hpow
      have hpowB : ((iv == 0) && (rv != 0) && ((rv &&& (rv - 1)) == 0)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨⟨him0, hne0⟩, hpow0⟩
      rw [dite_eq_left hpowB]
      rw [List.drop_eq_getElem_cons (by simpa using hi), Array.getElem_toList]
      simp only [List.map_cons, List.sum_cons]
      set s := sumXorIdx wLo grps[i].idxs 0 0 0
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
            (grps[i].coeff * s + ((grps.toList.drop (i + 1)).map fun cg => cg.coeff * sumXorIdx wLo cg.idxs 0 0 0).sum)) := by
        intro x hx; subst hx
        by_cases hre1 : rv = 1
        · have hreB : (rv == 1) = true := by simp [hre1]
          rw [ite_eq_left hreB, sumPow2GrpsGF_go wLo grps d (i + 1) _ _ u0rh u0ih (by omega)]
          congr 1
          have h1 : grps[i].coeff = 1 := by rw [hcg1, hre1, him0]; rfl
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
      by_cases h1 : grps[i].idxs.size = 1
      · rw [dite_eq_left h1]
        by_cases h0 : grps[i].idxs[0] < wLo.size
        · rw [dite_eq_left h0]
          have hs1 : wLo[grps[i].idxs[0]] = s := by
            have hget : wLo[grps[i].idxs[0]] = wLo.getD (grps[i].idxs[0]'(by omega)) 0 := by
              simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0]
            rw [hget]; exact sumXorIdx_singleton wLo grps[i].idxs h1
          exact hpowStep wLo[grps[i].idxs[0]] hs1
        · rw [dite_eq_right h0, sumPow2GrpsGF_go wLo grps d (i + 1) u0r u0im u0rh u0ih (by omega)]
          have hs0 : s = 0 := by
            dsimp only [s]
            rw [← sumXorIdx_singleton wLo grps[i].idxs h1]
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt h0)]
          rw [hs0, mul_zero, zero_add]
      · rw [dite_eq_right h1]
        exact hpowStep s rfl
    · have hpowB : ¬ ((iv == 0) && (rv != 0) && ((rv &&& (rv - 1)) == 0)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc]; exact hpow
      rw [dite_eq_right hpowB, sumMulGrpsGF_go wLo grps _ i _ _ 0 0 0 0 0 0 rfl,
        show U6.mk 0 0 0 0 0 0 = U6.zero from rfl, fin_zero, add_zero]

@[specialize] private def sumPow2GrpsGFU (wLo : @& Array FE2) (grps : @& Array CoeffRun)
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
    let c := cg.coeff
    if hpow : cg.power then
      if h1 : cg.count = 1 then
        let idx0 := cg.first
        if h0 : idx0 < wLo.size then
          have h0U : (USize.ofNat idx0).toNat < wLo.size := by
            rw [usize_toNat_ofNat_lt idx0 (by omega)]; exact h0
          let s := wLo.uget (USize.ofNat idx0) h0U
          if c.re.val == 1 then
            sumPow2GrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
              (u0r ^^^ s.re.val) (u0im ^^^ s.im.val) u0rh u0ih
          else
            let k := cg.shift
            let k' := (64 : UInt64) - k
            sumPow2GrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
              (u0r ^^^ (s.re.val <<< k)) (u0im ^^^ (s.im.val <<< k))
              (u0rh ^^^ (s.re.val >>> k')) (u0ih ^^^ (s.im.val >>> k'))
        else sumPow2GrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW u0r u0im u0rh u0ih
      else
        let s := sumXorIdx wLo cg.idxs 0 0 0
        if c.re.val == 1 then
          sumPow2GrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
            (u0r ^^^ s.re.val) (u0im ^^^ s.im.val) u0rh u0ih
        else
          let k := cg.shift
          let k' := (64 : UInt64) - k
          sumPow2GrpsGFU wLo grps (i + 1) (rem - 1) (by omega) hG hW
            (u0r ^^^ (s.re.val <<< k)) (u0im ^^^ (s.im.val <<< k))
            (u0rh ^^^ (s.re.val >>> k')) (u0ih ^^^ (s.im.val >>> k'))
    else
      sumMulGrpsGFU wLo grps i rem hrem hG hW (FK.reduce u0r u0rh) (FK.reduce u0im u0ih) 0 0 0 0 0 0
termination_by rem.toNat

private theorem sumPow2GrpsGFU_eq (wLo : Array FE2) (grps : Array CoeffRun)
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
      simp only [CoeffRun.count_eq, CoeffRun.shift_eq, CoeffRun.power_eq]
      by_cases hpow : (grps[i.toNat].im == 0 && grps[i.toNat].re != 0 &&
          (grps[i.toNat].re &&& (grps[i.toNat].re - 1)) == 0) = true
      · rw [dite_eq_left hpow, dite_eq_left hpow]
        by_cases h1 : grps[i.toNat].idxs.size = 1
        · rw [dite_eq_left h1, dite_eq_left h1]
          simp only [CoeffRun.first_single _ h1]
          by_cases h0 : grps[i.toNat].idxs[0] < wLo.size
          · rw [dite_eq_left h0, dite_eq_left h0]
            have h0U : (USize.ofNat grps[i.toNat].idxs[0]).toNat = grps[i.toNat].idxs[0] :=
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

@[inline] private def sumPow2GrpsEntry (wLo : @& Array FE2) (grps : @& Array CoeffRun)
    (r im : UInt64) : GatherFactor :=
  if grps.size == 0 then prepGF2 r im
  else if hU : grps.size < 1073741824 ∧ wLo.size < 1073741824 then
    have hrem : (0 : USize).toNat + (USize.ofNat grps.size).toNat ≤ grps.size := by
      rw [USize.toNat_zero, usize_toNat_ofNat_lt grps.size (by omega), Nat.zero_add]
    sumPow2GrpsGFU wLo grps 0 (USize.ofNat grps.size) hrem hU.1 hU.2 r im 0 0
  else sumPow2GrpsGF wLo grps 0 r im 0 0

private theorem sumPow2GrpsEntry_eq (wLo : Array FE2) (grps : Array CoeffRun) (r im : UInt64) :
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

/-- Scalar tail for remaining `0..3` `unitIdx` elements before transitioning to `sumPow2GrpsGF`. -/
@[specialize] private def sumXorIdxTailGF (wLo : @& Array FE2) (idxs : @& Array ℕ) (grps : @& Array CoeffRun)
    (i : ℕ) (r im : UInt64) : GatherFactor :=
  if h : i < idxs.size then
    let idx := idxs[i]
    if h0 : idx < wLo.size then
      let v := wLo[idx]
      sumXorIdxTailGF wLo idxs grps (i + 1) (r ^^^ v.re.val) (im ^^^ v.im.val)
    else
      sumXorIdxTailGF wLo idxs grps (i + 1) r im
  else sumPow2GrpsEntry wLo grps r im
termination_by idxs.size - i

private theorem sumXorIdxTailGF_go (wLo : Array FE2) (idxs : Array ℕ) (grps : Array CoeffRun) :
    ∀ (d i : ℕ) (r im : UInt64), idxs.size - i = d →
      sumXorIdxTailGF wLo idxs grps i r im =
        prepareGatherFactor (sumXorIdx wLo idxs i r im +
          if grps.size = 0 then 0 else (grps.toList.map fun cg => cg.coeff * sumXorIdx wLo cg.idxs 0 0 0).sum)
  | 0, i, r, im, hd => by
    rw [sumXorIdxTailGF, sumXorIdx, dite_eq_right (by omega), dite_eq_right (by omega), sumPow2GrpsEntry_eq]
    by_cases hg : grps.size = 0
    · simp [hg, prepGF2]
    · have hb : ¬ (grps.size == 0) = true := by simpa [beq_iff_eq] using hg
      rw [ite_eq_right hb, ite_eq_right hg, sumPow2GrpsGF_go wLo grps _ 0 r im 0 0 rfl,
        List.drop_zero, reduce_lo, reduce_lo]
  | d + 1, i, r, im, hd => by
    have hi : i < idxs.size := by omega
    rw [sumXorIdxTailGF, sumXorIdx, dite_eq_left hi, dite_eq_left hi]; dsimp only
    by_cases h0 : idxs[i] < wLo.size
    · rw [dite_eq_left h0, dite_eq_left h0]
      exact sumXorIdxTailGF_go wLo idxs grps d (i + 1) _ _ (by omega)
    · rw [dite_eq_right h0, dite_eq_right h0]
      exact sumXorIdxTailGF_go wLo idxs grps d (i + 1) _ _ (by omega)

/-- 4x-unrolled `unitIdx` XOR sum (overlapping 4 `wLo` pointer loads) transitioning to `sumPow2GrpsGF`. -/
@[specialize] private def sumXorIdxThenGrpsGF (wLo : @& Array FE2) (idxs : @& Array ℕ) (grps : @& Array CoeffRun)
    (i : ℕ) (r im : UInt64) : GatherFactor :=
  if h4 : i + 3 < idxs.size then
    let idx0 := idxs[i]'(by omega)
    let idx1 := idxs[i + 1]'(by omega)
    let idx2 := idxs[i + 2]'(by omega)
    let idx3 := idxs[i + 3]'(by omega)
    if h0123 : idx0 < wLo.size ∧ idx1 < wLo.size ∧ idx2 < wLo.size ∧ idx3 < wLo.size then
      let v0 := wLo[idx0]
      let v1 := wLo[idx1]
      let v2 := wLo[idx2]
      let v3 := wLo[idx3]
      sumXorIdxThenGrpsGF wLo idxs grps (i + 4)
        (((r ^^^ v0.re.val) ^^^ v1.re.val) ^^^ (v2.re.val ^^^ v3.re.val))
        (((im ^^^ v0.im.val) ^^^ v1.im.val) ^^^ (v2.im.val ^^^ v3.im.val))
    else
      sumXorIdxTailGF wLo idxs grps i r im
  else
    sumXorIdxTailGF wLo idxs grps i r im
termination_by idxs.size - i

private theorem sumXorIdxThenGrpsGF_go (wLo : Array FE2) (idxs : Array ℕ) (grps : Array CoeffRun) :
    ∀ (d i : ℕ) (r im : UInt64), idxs.size - i = d →
      sumXorIdxThenGrpsGF wLo idxs grps i r im =
        prepareGatherFactor (sumXorIdx wLo idxs i r im +
          if grps.size = 0 then 0 else (grps.toList.map fun cg => cg.coeff * sumXorIdx wLo cg.idxs 0 0 0).sum) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i r im hd
    rw [sumXorIdxThenGrpsGF]
    by_cases h4 : i + 3 < idxs.size
    · rw [dite_eq_left h4]; dsimp only
      by_cases h0123 : idxs[i] < wLo.size ∧ idxs[i + 1] < wLo.size ∧ idxs[i + 2] < wLo.size ∧ idxs[i + 3] < wLo.size
      · rw [dite_eq_left h0123]
        have hstep : sumXorIdx wLo idxs i r im =
            sumXorIdx wLo idxs (i + 4)
              (((r ^^^ wLo[idxs[i]].re.val) ^^^ wLo[idxs[i + 1]].re.val) ^^^
                (wLo[idxs[i + 2]].re.val ^^^ wLo[idxs[i + 3]].re.val))
              (((im ^^^ wLo[idxs[i]].im.val) ^^^ wLo[idxs[i + 1]].im.val) ^^^
                (wLo[idxs[i + 2]].im.val ^^^ wLo[idxs[i + 3]].im.val)) := by
          rw [sumXorIdx, dite_eq_left (by omega)]; dsimp only; rw [dite_eq_left h0123.1]
          rw [sumXorIdx, dite_eq_left (by omega)]; dsimp only; rw [dite_eq_left h0123.2.1]
          rw [sumXorIdx, dite_eq_left (by omega)]; dsimp only; rw [dite_eq_left h0123.2.2.1]
          rw [sumXorIdx, dite_eq_left (by omega)]; dsimp only; rw [dite_eq_left h0123.2.2.2]
          simp only [Nat.add_assoc]
          congr 1 <;> ac_rfl
        rw [ih (idxs.size - (i + 4)) (by omega) (i + 4) _ _ rfl, ← hstep]
      · rw [dite_eq_right h0123, sumXorIdxTailGF_go wLo idxs grps _ i r im rfl]
    · rw [dite_eq_right h4, sumXorIdxTailGF_go wLo idxs grps _ i r im rfl]

private theorem usize_toNat_three : (3 : USize).toNat = 3 :=
  usize_toNat_ofNat_lt 3 (by decide)

private theorem usize_toNat_four : (4 : USize).toNat = 4 :=
  usize_toNat_ofNat_lt 4 (by decide)

private theorem usize_toNat_add_three (x : USize) (hx : x.toNat + 3 < 4294967296) :
    (x + 3).toNat = x.toNat + 3 := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  rw [USize.toNat_add, usize_toNat_three, Nat.mod_eq_of_lt (by change x.toNat + 3 < USize.size; omega)]

private theorem usize_toNat_add_four (x : USize) (hx : x.toNat + 4 < 4294967296) :
    (x + 4).toNat = x.toNat + 4 := by
  have hs : (4294967296 : ℕ) ≤ USize.size := USize.le_size
  rw [USize.toNat_add, usize_toNat_four, Nat.mod_eq_of_lt (by change x.toNat + 4 < USize.size; omega)]

private theorem usize_toNat_sub_four (r : USize) (hr : 4 ≤ r.toNat) :
    (r - 4).toNat = r.toNat - 4 := by
  have hlt : r.toNat < 2 ^ System.Platform.numBits := USize.toNat_lt_size r
  rw [USize.toNat_sub, usize_toNat_four,
    show 2 ^ System.Platform.numBits - 4 + r.toNat = (r.toNat - 4) + 2 ^ System.Platform.numBits by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

@[specialize] private def sumXorIdxTailGFU (wLo : @& Array FE2) (idxs : @& Array ℕ) (grps : @& Array CoeffRun)
    (i rem : USize) (hrem : i.toNat + rem.toNat ≤ idxs.size) (hI : idxs.size < 1073741824)
    (r im : UInt64) : GatherFactor :=
  if h0r : rem == 0 then
    sumPow2GrpsEntry wLo grps r im
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    let idx := idxs.uget i (by omega)
    if h0 : idx < wLo.size then
      let v := wLo[idx]
      sumXorIdxTailGFU wLo idxs grps (i + 1) (rem - 1) (by omega) hI (r ^^^ v.re.val) (im ^^^ v.im.val)
    else
      sumXorIdxTailGFU wLo idxs grps (i + 1) (rem - 1) (by omega) hI r im
termination_by rem.toNat

private theorem sumXorIdxTailGFU_eq (wLo : Array FE2) (idxs : Array ℕ) (grps : Array CoeffRun)
    (hI : idxs.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat = idxs.size) (r im : UInt64), rem.toNat = d →
      sumXorIdxTailGFU wLo idxs grps i rem (by omega) hI r im = sumXorIdxTailGF wLo idxs grps i.toNat r im := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem r im hd
    rw [sumXorIdxTailGFU, sumXorIdxTailGF]
    by_cases h0r : (rem == 0) = true
    · have hrz : rem.toNat = 0 := by rw [beq_iff_eq.mp h0r, USize.toNat_zero]
      rw [dite_eq_left h0r, dite_eq_right (by omega), sumPow2GrpsEntry_eq]
    · have hrem1 : 1 ≤ rem.toNat := by
        by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
      have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
      have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
      rw [dite_eq_right h0r, dite_eq_left (show i.toNat < idxs.size by omega)]
      dsimp only [Array.uget]
      by_cases h0 : idxs[i.toNat] < wLo.size
      · rw [dite_eq_left h0, dite_eq_left h0]
        rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ rfl, hi1]
      · rw [dite_eq_right h0, dite_eq_right h0]
        rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ rfl, hi1]

@[specialize] private def sumXorIdxThenGrpsGFU (wLo : @& Array FE2) (idxs : @& Array ℕ) (grps : @& Array CoeffRun)
    (i rem : USize) (hrem : i.toNat + rem.toNat ≤ idxs.size) (hI : idxs.size < 1073741824)
    (r im : UInt64) : GatherFactor :=
  if h4 : (4 : USize) ≤ rem then
    have hrem4 : 4 ≤ rem.toNat := by
      simpa [usize_toNat_four] using (USize.le_iff_toNat_le.mp h4)
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hi2 : (i + 2).toNat = i.toNat + 2 := usize_toNat_add_two i (by omega)
    have hi3 : (i + 3).toNat = i.toNat + 3 := usize_toNat_add_three i (by omega)
    have hi4 : (i + 4).toNat = i.toNat + 4 := usize_toNat_add_four i (by omega)
    have hrm4 : (rem - 4).toNat = rem.toNat - 4 := usize_toNat_sub_four rem hrem4
    let idx0 := idxs.uget i (by omega)
    let idx1 := idxs.uget (i + 1) (by omega)
    let idx2 := idxs.uget (i + 2) (by omega)
    let idx3 := idxs.uget (i + 3) (by omega)
    if h0123 : idx0 < wLo.size ∧ idx1 < wLo.size ∧ idx2 < wLo.size ∧ idx3 < wLo.size then
      let v0 := wLo[idx0]
      let v1 := wLo[idx1]
      let v2 := wLo[idx2]
      let v3 := wLo[idx3]
      sumXorIdxThenGrpsGFU wLo idxs grps (i + 4) (rem - 4) (by omega) hI
        (((r ^^^ v0.re.val) ^^^ v1.re.val) ^^^ (v2.re.val ^^^ v3.re.val))
        (((im ^^^ v0.im.val) ^^^ v1.im.val) ^^^ (v2.im.val ^^^ v3.im.val))
    else
      sumXorIdxTailGFU wLo idxs grps i rem hrem hI r im
  else
    sumXorIdxTailGFU wLo idxs grps i rem hrem hI r im
termination_by rem.toNat

private theorem sumXorIdxThenGrpsGFU_eq (wLo : Array FE2) (idxs : Array ℕ) (grps : Array CoeffRun)
    (hI : idxs.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat = idxs.size) (r im : UInt64), rem.toNat = d →
      sumXorIdxThenGrpsGFU wLo idxs grps i rem (by omega) hI r im = sumXorIdxThenGrpsGF wLo idxs grps i.toNat r im := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem r im hd
    rw [sumXorIdxThenGrpsGFU, sumXorIdxThenGrpsGF]
    by_cases h4 : (4 : USize) ≤ rem
    · have hrem4 : 4 ≤ rem.toNat := by simpa [usize_toNat_four] using (USize.le_iff_toNat_le.mp h4)
      have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
      have hi2 : (i + 2).toNat = i.toNat + 2 := usize_toNat_add_two i (by omega)
      have hi3 : (i + 3).toNat = i.toNat + 3 := usize_toNat_add_three i (by omega)
      have hi4 : (i + 4).toNat = i.toNat + 4 := usize_toNat_add_four i (by omega)
      have hrm4 : (rem - 4).toNat = rem.toNat - 4 := usize_toNat_sub_four rem hrem4
      rw [dite_eq_left h4, dite_eq_left (show i.toNat + 3 < idxs.size by omega)]
      dsimp only [Array.uget]
      simp only [hi1, hi2, hi3]
      by_cases h0123 : idxs[i.toNat] < wLo.size ∧ idxs[i.toNat + 1] < wLo.size ∧
          idxs[i.toNat + 2] < wLo.size ∧ idxs[i.toNat + 3] < wLo.size
      · rw [dite_eq_left h0123, dite_eq_left h0123]
        rw [ih (rem - 4).toNat (by omega) (i + 4) (rem - 4) (by omega) _ _ rfl, hi4]
      · rw [dite_eq_right h0123, dite_eq_right h0123]
        exact sumXorIdxTailGFU_eq wLo idxs grps hI rem.toNat i rem hrem r im rfl
    · have h4n : rem.toNat < 4 := by
        by_contra hge
        exact h4 (USize.le_iff_toNat_le.mpr (by rw [usize_toNat_four]; omega))
      have hrem4 : ¬ i.toNat + 3 < idxs.size := by omega
      rw [dite_eq_right h4, dite_eq_right hrem4]
      exact sumXorIdxTailGFU_eq wLo idxs grps hI rem.toNat i rem hrem r im rfl

@[specialize] private def checkedTail (wLo : @& Array FE2) (idxs : @& Array ℕ) (grps : @& Array CoeffRun)
    (ok : ∀ j (h : j < idxs.size), idxs[j] < wLo.size)
    (i rem : USize) (hrem : i.toNat + rem.toNat ≤ idxs.size) (hI : idxs.size < 1073741824)
    (r im : UInt64) : GatherFactor :=
  if h0r : rem == 0 then
    sumPow2GrpsEntry wLo grps r im
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    let idx := idxs.uget i (by omega)
    have h0 : idx < wLo.size := ok _ (by omega)
    let v := wLo[idx]
    checkedTail wLo idxs grps ok (i + 1) (rem - 1) (by omega) hI (r ^^^ v.re.val) (im ^^^ v.im.val)
termination_by rem.toNat

private theorem checkedTail_eq (wLo : Array FE2) (idxs : Array ℕ) (grps : Array CoeffRun)
    (ok : ∀ j (h : j < idxs.size), idxs[j] < wLo.size)
    (hI : idxs.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat = idxs.size) (r im : UInt64), rem.toNat = d →
      checkedTail wLo idxs grps ok i rem (by omega) hI r im = sumXorIdxTailGF wLo idxs grps i.toNat r im := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem r im hd
    rw [checkedTail, sumXorIdxTailGF]
    by_cases h0r : (rem == 0) = true
    · have hrz : rem.toNat = 0 := by rw [beq_iff_eq.mp h0r, USize.toNat_zero]
      rw [dite_eq_left h0r, dite_eq_right (by omega), sumPow2GrpsEntry_eq]
    · have hrem1 : 1 ≤ rem.toNat := by
        by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
      have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
      have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
      rw [dite_eq_right h0r, dite_eq_left (show i.toNat < idxs.size by omega)]
      dsimp only [Array.uget]
      have h0 : idxs[i.toNat] < wLo.size := ok _ (by omega)
      rw [dite_eq_left h0]
      rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ _ rfl, hi1]

@[specialize] private def xorChecked (wLo : @& Array FE2) (idxs : @& Array ℕ) (grps : @& Array CoeffRun)
    (ok : ∀ j (h : j < idxs.size), idxs[j] < wLo.size)
    (i rem : USize) (hrem : i.toNat + rem.toNat ≤ idxs.size) (hI : idxs.size < 1073741824)
    (r im : UInt64) : GatherFactor :=
  if h4 : (4 : USize) ≤ rem then
    have hrem4 : 4 ≤ rem.toNat := by
      simpa [usize_toNat_four] using (USize.le_iff_toNat_le.mp h4)
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hi2 : (i + 2).toNat = i.toNat + 2 := usize_toNat_add_two i (by omega)
    have hi3 : (i + 3).toNat = i.toNat + 3 := usize_toNat_add_three i (by omega)
    have hi4 : (i + 4).toNat = i.toNat + 4 := usize_toNat_add_four i (by omega)
    have hrm4 : (rem - 4).toNat = rem.toNat - 4 := usize_toNat_sub_four rem hrem4
    let idx0 := idxs.uget i (by omega)
    let idx1 := idxs.uget (i + 1) (by omega)
    let idx2 := idxs.uget (i + 2) (by omega)
    let idx3 := idxs.uget (i + 3) (by omega)
    have h0 : idx0 < wLo.size := ok _ (by omega)
    have h1 : idx1 < wLo.size := ok _ (by omega)
    have h2 : idx2 < wLo.size := ok _ (by omega)
    have h3 : idx3 < wLo.size := ok _ (by omega)
    let v0 := wLo[idx0]
    let v1 := wLo[idx1]
    let v2 := wLo[idx2]
    let v3 := wLo[idx3]
    xorChecked wLo idxs grps ok (i + 4) (rem - 4) (by omega) hI
      (((r ^^^ v0.re.val) ^^^ v1.re.val) ^^^ (v2.re.val ^^^ v3.re.val))
      (((im ^^^ v0.im.val) ^^^ v1.im.val) ^^^ (v2.im.val ^^^ v3.im.val))
  else
    checkedTail wLo idxs grps ok i rem hrem hI r im
termination_by rem.toNat

private theorem xorChecked_eq (wLo : Array FE2) (idxs : Array ℕ) (grps : Array CoeffRun)
    (ok : ∀ j (h : j < idxs.size), idxs[j] < wLo.size)
    (hI : idxs.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat = idxs.size) (r im : UInt64), rem.toNat = d →
      xorChecked wLo idxs grps ok i rem (by omega) hI r im = sumXorIdxThenGrpsGF wLo idxs grps i.toNat r im := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem r im hd
    rw [xorChecked, sumXorIdxThenGrpsGF]
    by_cases h4 : (4 : USize) ≤ rem
    · have hrem4 : 4 ≤ rem.toNat := by simpa [usize_toNat_four] using (USize.le_iff_toNat_le.mp h4)
      have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
      have hi2 : (i + 2).toNat = i.toNat + 2 := usize_toNat_add_two i (by omega)
      have hi3 : (i + 3).toNat = i.toNat + 3 := usize_toNat_add_three i (by omega)
      have hi4 : (i + 4).toNat = i.toNat + 4 := usize_toNat_add_four i (by omega)
      have hrm4 : (rem - 4).toNat = rem.toNat - 4 := usize_toNat_sub_four rem hrem4
      rw [dite_eq_left h4, dite_eq_left (show i.toNat + 3 < idxs.size by omega)]
      dsimp only [Array.uget]
      simp only [hi1, hi2, hi3]
      have h0123 : idxs[i.toNat] < wLo.size ∧ idxs[i.toNat + 1] < wLo.size ∧
          idxs[i.toNat + 2] < wLo.size ∧ idxs[i.toNat + 3] < wLo.size :=
        ⟨ok _ (by omega), ok _ (by omega), ok _ (by omega), ok _ (by omega)⟩
      · rw [dite_eq_left h0123]
        rw [ih (rem - 4).toNat (by omega) (i + 4) (rem - 4) (by omega) _ _ rfl, hi4]
    · have h4n : rem.toNat < 4 := by
        by_contra hge
        exact h4 (USize.le_iff_toNat_le.mpr (by rw [usize_toNat_four]; omega))
      have hrem4 : ¬ i.toNat + 3 < idxs.size := by omega
      rw [dite_eq_right h4, dite_eq_right hrem4]
      exact checkedTail_eq wLo idxs grps ok hI rem.toNat i rem hrem r im rfl

@[inline] private def xorEntry (wLo : @& Array FE2) (p : @& LoPat2L)
    (hI : p.unitIdx.size < 1073741824)
    (hrem : (0 : USize).toNat + (USize.ofNat p.unitIdx.size).toNat ≤ p.unitIdx.size) : GatherFactor :=
  if h : p.bounded = true ∧ 8192 ≤ wLo.size then
    xorChecked wLo p.unitIdx p.coeffGrps (fun j hj => Nat.lt_of_lt_of_le (p.valid h.1 j hj) h.2)
      0 (USize.ofNat p.unitIdx.size) hrem hI 0 0
  else sumXorIdxThenGrpsGFU wLo p.unitIdx p.coeffGrps 0 (USize.ofNat p.unitIdx.size) hrem hI 0 0

private theorem xorEntry_eq (wLo : Array FE2) (p : LoPat2L) (hI hrem) :
    xorEntry wLo p hI hrem = sumXorIdxThenGrpsGF wLo p.unitIdx p.coeffGrps 0 0 0 := by
  have hs := usize_toNat_ofNat_lt p.unitIdx.size (by omega)
  unfold xorEntry
  split
  · rw [xorChecked_eq _ _ _ _ hI p.unitIdx.size 0 _ (by rw [USize.toNat_zero, hs, Nat.zero_add]) 0 0 hs, USize.toNat_zero]
  · rw [sumXorIdxThenGrpsGFU_eq _ _ _ hI p.unitIdx.size 0 _ (by rw [USize.toNat_zero, hs, Nat.zero_add]) 0 0 hs, USize.toNat_zero]

/-- Evaluate one `LoPat2L` directly to a `GatherFactor` (fast paths `unitIdx.size ≤ 3` + `USize` `Array.uget`). -/
@[inline] def evalLoPatGF (wLo : @& Array FE2) (p : @& LoPat2L) : GatherFactor :=
  let idxs := p.unitIdx
  let grps := p.coeffGrps
  let n := idxs.size
  if hn0 : n = 0 then
    if grps.size == 0 then defaultGF
    else if hU : grps.size < 1073741824 ∧ wLo.size < 1073741824 then
      have hrem : (0 : USize).toNat + (USize.ofNat grps.size).toNat ≤ grps.size := by
        rw [USize.toNat_zero, usize_toNat_ofNat_lt grps.size (by omega), Nat.zero_add]
      sumPow2GrpsGFU wLo grps 0 (USize.ofNat grps.size) hrem hU.1 hU.2 0 0 0 0
    else sumPow2GrpsGF wLo grps 0 0 0 0 0
  else if hn1 : n = 1 then
    let i0 := idxs[0]'(by omega)
    let (r, im) := if h0 : i0 < wLo.size then let v := wLo[i0]; (v.re.val, v.im.val) else (0, 0)
    sumPow2GrpsEntry wLo grps r im
  else if hn2 : n = 2 then
    let i0 := idxs[0]'(by omega); let i1 := idxs[1]'(by omega)
    if h01 : i0 < wLo.size ∧ i1 < wLo.size then
      let v0 := wLo[i0]; let v1 := wLo[i1]
      let r := v0.re.val ^^^ v1.re.val; let im := v0.im.val ^^^ v1.im.val
      sumPow2GrpsEntry wLo grps r im
    else if hI : idxs.size < 1073741824 then
      have hrem : (0 : USize).toNat + (USize.ofNat idxs.size).toNat ≤ idxs.size := by
        rw [USize.toNat_zero, usize_toNat_ofNat_lt idxs.size (by omega), Nat.zero_add]
      sumXorIdxTailGFU wLo idxs grps 0 (USize.ofNat idxs.size) hrem hI 0 0
    else sumXorIdxTailGF wLo idxs grps 0 0 0
  else if hn3 : n = 3 then
    let i0 := idxs[0]'(by omega); let i1 := idxs[1]'(by omega); let i2 := idxs[2]'(by omega)
    if h012 : i0 < wLo.size ∧ i1 < wLo.size ∧ i2 < wLo.size then
      let v0 := wLo[i0]; let v1 := wLo[i1]; let v2 := wLo[i2]
      let r := (v0.re.val ^^^ v1.re.val) ^^^ v2.re.val
      let im := (v0.im.val ^^^ v1.im.val) ^^^ v2.im.val
      sumPow2GrpsEntry wLo grps r im
    else if hI : idxs.size < 1073741824 then
      have hrem : (0 : USize).toNat + (USize.ofNat idxs.size).toNat ≤ idxs.size := by
        rw [USize.toNat_zero, usize_toNat_ofNat_lt idxs.size (by omega), Nat.zero_add]
      sumXorIdxTailGFU wLo idxs grps 0 (USize.ofNat idxs.size) hrem hI 0 0
    else sumXorIdxTailGF wLo idxs grps 0 0 0
  else if hI : idxs.size < 1073741824 then
    have hrem : (0 : USize).toNat + (USize.ofNat idxs.size).toNat ≤ idxs.size := by
      rw [USize.toNat_zero, usize_toNat_ofNat_lt idxs.size (by omega), Nat.zero_add]
    xorEntry wLo p hI hrem
  else sumXorIdxThenGrpsGF wLo idxs grps 0 0 0

private theorem sumXorIdx_lt4_fin (wLo : Array FE2) (idxs : Array ℕ) (grps : Array CoeffRun)
    (r im : UInt64) (hfin : sumXorIdx wLo idxs 0 0 0 = ⟨⟨r⟩, ⟨im⟩⟩) :
    (if (grps.size == 0) = true then prepGF2 r im else sumPow2GrpsGF wLo grps 0 r im 0 0) =
      prepareGatherFactor (sumXorIdx wLo idxs 0 0 0 +
        if grps.size = 0 then 0 else (grps.toList.map fun cg => cg.coeff * sumXorIdx wLo cg.idxs 0 0 0).sum) := by
  by_cases hg : grps.size = 0
  · have hb : (grps.size == 0) = true := beq_iff_eq.mpr hg
    rw [ite_eq_left hb, ite_eq_left hg, hfin, add_zero]; rfl
  · have hb : ¬ (grps.size == 0) = true := fun h => hg (beq_iff_eq.mp h)
    rw [ite_eq_right hb, ite_eq_right hg, sumPow2GrpsGF_go wLo grps _ 0 r im 0 0 rfl,
      List.drop_zero, reduce_lo, reduce_lo, hfin]

theorem evalLoPatGF_eq (wLo : Array FE2) (p : LoPat2L) :
    evalLoPatGF wLo p = prepareGatherFactor (evalLoPat wLo p) := by
  have heval : sumXorIdx wLo p.unitIdx 0 0 0 +
      (if p.coeffGrps.size = 0 then (0 : FE2)
       else (p.coeffGrps.toList.map fun cg => cg.coeff * sumXorIdx wLo cg.idxs 0 0 0).sum) =
      evalLoPat wLo p := by
    unfold evalLoPat; dsimp only
    by_cases hg : p.coeffGrps.size = 0
    · simp [hg]
    · rw [ite_eq_right hg, ite_eq_right hg, sumArrU_eq]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun cg _ => ?_)
      obtain ⟨rv, iv, idxs, sz, first, k, pow, hk, hp, hs, hf⟩ := cg
      dsimp only [CoeffRun.coeff]
      by_cases hi : iv = 0
      · rw [ite_eq_left hi]; subst iv
        by_cases hr : rv = 1
        · rw [ite_eq_left hr]; subst rv; rw [fin_ofE]; exact one_mul _
        · rw [ite_eq_right hr]; exact (fin_m2UK_eq rv _).symm
      · rw [ite_eq_right hi]
        by_cases hx : rv = 0 ∧ iv = 1
        · rw [ite_eq_left hx]; obtain ⟨rfl, rfl⟩ := hx; rw [fin_ofE]; exact (KT.mX_eq _).symm
        · rw [ite_eq_right hx]; exact (fin_m2U_eq _ _).symm
  have hmain : sumXorIdxThenGrpsGF wLo p.unitIdx p.coeffGrps 0 0 0 =
      prepareGatherFactor (evalLoPat wLo p) := by
    rw [sumXorIdxThenGrpsGF_go wLo p.unitIdx p.coeffGrps _ 0 0 0 rfl, heval]
  unfold evalLoPatGF
  dsimp only
  by_cases hn0 : p.unitIdx.size = 0
  · rw [dite_eq_left hn0]
    have hs0 : sumXorIdx wLo p.unitIdx 0 0 0 = 0 := by rw [sumXorIdx, dite_eq_right (by omega)]; rfl
    have hfin := sumXorIdx_lt4_fin wLo p.unitIdx p.coeffGrps 0 0 hs0
    rw [heval] at hfin
    by_cases hg : p.coeffGrps.size = 0
    · have hb : (p.coeffGrps.size == 0) = true := beq_iff_eq.mpr hg
      have hrz : rev64 0 = 0 := by decide
      have hdef : defaultGF = prepGF2 0 0 := by simp [defaultGF, prepGF2, prepareGatherFactor, hrz]
      rw [ite_eq_left hb] at hfin
      rw [ite_eq_left hb, hdef]; exact hfin
    · have hb : ¬ (p.coeffGrps.size == 0) = true := fun h => hg (beq_iff_eq.mp h)
      rw [ite_eq_right hb]; rw [ite_eq_right hb] at hfin
      split
      · rename_i hU
        have hsz : (USize.ofNat p.coeffGrps.size).toNat = p.coeffGrps.size :=
          usize_toNat_ofNat_lt p.coeffGrps.size (by omega)
        rw [sumPow2GrpsGFU_eq wLo p.coeffGrps hU.1 hU.2 p.coeffGrps.size 0 (USize.ofNat p.coeffGrps.size)
          (by rw [USize.toNat_zero, hsz, Nat.zero_add]) 0 0 0 0 hsz, USize.toNat_zero]; exact hfin
      · exact hfin
  · rw [dite_eq_right hn0]
    by_cases hn1 : p.unitIdx.size = 1
    · rw [dite_eq_left hn1, sumPow2GrpsEntry_eq]
      by_cases h0 : p.unitIdx[0]'(by omega) < wLo.size
      · rw [dite_eq_left h0]
        have hs1 : sumXorIdx wLo p.unitIdx 0 0 0 =
            ⟨⟨wLo[p.unitIdx[0]'(by omega)].re.val⟩, ⟨wLo[p.unitIdx[0]'(by omega)].im.val⟩⟩ := by
          rw [sumXorIdx, dite_eq_left (by omega)]; dsimp only
          rw [dite_eq_left h0, sumXorIdx, dite_eq_right (by omega)]
          simp [UInt64.zero_xor]
        have hfin := sumXorIdx_lt4_fin wLo p.unitIdx p.coeffGrps _ _ hs1
        rw [heval] at hfin; exact hfin
      · rw [dite_eq_right h0]
        have hs1 : sumXorIdx wLo p.unitIdx 0 0 0 = ⟨⟨0⟩, ⟨0⟩⟩ := by
          rw [sumXorIdx, dite_eq_left (by omega)]; dsimp only
          rw [dite_eq_right h0, sumXorIdx, dite_eq_right (by omega)]
        have hfin := sumXorIdx_lt4_fin wLo p.unitIdx p.coeffGrps 0 0 hs1
        rw [heval] at hfin; exact hfin
    · rw [dite_eq_right hn1]
      by_cases hn2 : p.unitIdx.size = 2
      · rw [dite_eq_left hn2]
        by_cases h01 : p.unitIdx[0]'(by omega) < wLo.size ∧ p.unitIdx[1]'(by omega) < wLo.size
        · rw [dite_eq_left h01, sumPow2GrpsEntry_eq]
          have hs2 : sumXorIdx wLo p.unitIdx 0 0 0 =
              ⟨⟨wLo[p.unitIdx[0]'(by omega)].re.val ^^^ wLo[p.unitIdx[1]'(by omega)].re.val⟩,
               ⟨wLo[p.unitIdx[0]'(by omega)].im.val ^^^ wLo[p.unitIdx[1]'(by omega)].im.val⟩⟩ := by
            rw [sumXorIdx, dite_eq_left (by omega)]; dsimp only; rw [dite_eq_left h01.1]
            rw [sumXorIdx, dite_eq_left (by omega)]; dsimp only; rw [dite_eq_left h01.2]
            rw [sumXorIdx, dite_eq_right (by omega)]
            simp [UInt64.zero_xor]
          have hfin := sumXorIdx_lt4_fin wLo p.unitIdx p.coeffGrps _ _ hs2
          rw [heval] at hfin; exact hfin
        · rw [dite_eq_right h01]
          split
          · rename_i hI
            have hsz : (USize.ofNat p.unitIdx.size).toNat = p.unitIdx.size :=
              usize_toNat_ofNat_lt p.unitIdx.size (by omega)
            rw [sumXorIdxTailGFU_eq wLo p.unitIdx p.coeffGrps hI p.unitIdx.size 0
              (USize.ofNat p.unitIdx.size) (by rw [USize.toNat_zero, hsz, Nat.zero_add]) 0 0 hsz,
              USize.toNat_zero, sumXorIdxTailGF_go wLo p.unitIdx p.coeffGrps _ 0 0 0 rfl, heval]
          · rw [sumXorIdxTailGF_go wLo p.unitIdx p.coeffGrps _ 0 0 0 rfl, heval]
      · rw [dite_eq_right hn2]
        by_cases hn3 : p.unitIdx.size = 3
        · rw [dite_eq_left hn3]
          by_cases h012 : p.unitIdx[0]'(by omega) < wLo.size ∧ p.unitIdx[1]'(by omega) < wLo.size ∧
              p.unitIdx[2]'(by omega) < wLo.size
          · rw [dite_eq_left h012, sumPow2GrpsEntry_eq]
            have hs3 : sumXorIdx wLo p.unitIdx 0 0 0 =
                ⟨⟨(wLo[p.unitIdx[0]'(by omega)].re.val ^^^ wLo[p.unitIdx[1]'(by omega)].re.val) ^^^
                    wLo[p.unitIdx[2]'(by omega)].re.val⟩,
                 ⟨(wLo[p.unitIdx[0]'(by omega)].im.val ^^^ wLo[p.unitIdx[1]'(by omega)].im.val) ^^^
                    wLo[p.unitIdx[2]'(by omega)].im.val⟩⟩ := by
              rw [sumXorIdx, dite_eq_left (by omega)]; dsimp only; rw [dite_eq_left h012.1]
              rw [sumXorIdx, dite_eq_left (by omega)]; dsimp only; rw [dite_eq_left h012.2.1]
              rw [sumXorIdx, dite_eq_left (by omega)]; dsimp only; rw [dite_eq_left h012.2.2]
              rw [sumXorIdx, dite_eq_right (by omega)]
              simp [UInt64.zero_xor]
            have hfin := sumXorIdx_lt4_fin wLo p.unitIdx p.coeffGrps _ _ hs3
            rw [heval] at hfin; exact hfin
          · rw [dite_eq_right h012]
            split
            · rename_i hI
              have hsz : (USize.ofNat p.unitIdx.size).toNat = p.unitIdx.size :=
                usize_toNat_ofNat_lt p.unitIdx.size (by omega)
              rw [sumXorIdxTailGFU_eq wLo p.unitIdx p.coeffGrps hI p.unitIdx.size 0
                (USize.ofNat p.unitIdx.size) (by rw [USize.toNat_zero, hsz, Nat.zero_add]) 0 0 hsz,
                USize.toNat_zero, sumXorIdxTailGF_go wLo p.unitIdx p.coeffGrps _ 0 0 0 rfl, heval]
            · rw [sumXorIdxTailGF_go wLo p.unitIdx p.coeffGrps _ 0 0 0 rfl, heval]
        · rw [dite_eq_right hn3]
          split
          · rename_i hI
            rw [xorEntry_eq]; exact hmain
          · exact hmain

private theorem nat_and_63 (n : ℕ) : n &&& 63 = n % 64 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 6

private theorem nat_shr_6 (n : ℕ) : n >>> 6 = n / 64 := by
  simpa using Nat.shiftRight_eq_div_pow n 6

private def mkWLoYl (xf : @& GatherFactor) (ylp : @& Array GatherFactor) (yl : ℕ) (acc : Array FE2) : Array FE2 :=
  if yl < 64 then
    mkWLoYl xf ylp (yl + 1) (acc.push (multiplyGatherFactors xf (ylp.getD yl defaultGF)).fin)
  else acc
termination_by 64 - yl

private theorem usize_toNat_64 : (64 : USize).toNat = 64 :=
  usize_toNat_ofNat_lt 64 (by decide)

private def mkWLoYlU (xf : @& GatherFactor) (ylp : @& Array GatherFactor) (hy : 64 ≤ ylp.size)
    (yl : USize) (hyl : yl.toNat ≤ 64) (acc : Array FE2) : Array FE2 :=
  if h : yl == 64 then acc
  else
    have hlt : yl.toNat < 64 := by
      by_contra hge
      have h64 : yl.toNat = 64 := by omega
      exact h (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [h64, usize_toNat_64])))
    have hyl1 : (yl + 1).toNat = yl.toNat + 1 := usize_toNat_add_one yl (by omega)
    let yv := ylp.uget yl (by omega)
    mkWLoYlU xf ylp hy (yl + 1) (by omega) (acc.push (multiplyGatherFactors xf yv).fin)
termination_by 64 - yl.toNat
decreasing_by
  simp_wf
  have hs : (4294967296 : ℕ) ≤ 2 ^ System.Platform.numBits := USize.le_size
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private def mkWLoXl (xlp ylp : @& Array GatherFactor) (xl : ℕ) (acc : Array FE2) : Array FE2 :=
  if xl < 128 then
    let acc' :=
      if hy : 64 ≤ ylp.size then mkWLoYlU (xlp.getD xl defaultGF) ylp hy 0 (by rw [USize.toNat_zero]; omega) acc
      else mkWLoYl (xlp.getD xl defaultGF) ylp 0 acc
    mkWLoXl xlp ylp (xl + 1) acc'
  else acc
termination_by 128 - xl

private theorem mkWLoYl_eq (xf : GatherFactor) (ylp : Array GatherFactor) :
    ∀ (d yl : ℕ) (acc : Array FE2), 64 - yl = d → yl ≤ 64 →
      (mkWLoYl xf ylp yl acc).toList =
        acc.toList ++ ((List.range' yl (64 - yl)).map fun j =>
          (multiplyGatherFactors xf (ylp.getD j defaultGF)).fin)
  | 0, yl, acc, hd, hle => by
    rw [mkWLoYl, ite_eq_right (by omega), hd, List.range'_zero]; simp
  | d + 1, yl, acc, hd, hle => by
    have hlt : yl < 64 := by omega
    rw [mkWLoYl, ite_eq_left hlt, mkWLoYl_eq xf ylp d (yl + 1) _ (by omega) (by omega),
      show 64 - yl = (64 - (yl + 1)) + 1 by omega, List.range'_succ]
    simp [Array.toList_push, List.append_assoc]

private theorem mkWLoYlU_eq (xf : GatherFactor) (ylp : Array GatherFactor) (hy : 64 ≤ ylp.size) :
    ∀ (d : ℕ) (yl : USize) (hyl : yl.toNat ≤ 64) (acc : Array FE2), 64 - yl.toNat = d →
      mkWLoYlU xf ylp hy yl hyl acc = mkWLoYl xf ylp yl.toNat acc
  | 0, yl, hyl, acc, hd => by
    have h64 : yl.toNat = 64 := by omega
    have hb : (yl == 64) = true := beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [h64, usize_toNat_64]))
    rw [mkWLoYlU, dite_eq_left hb, mkWLoYl, ite_eq_right (by omega)]
  | d + 1, yl, hyl, acc, hd => by
    have hlt : yl.toNat < 64 := by omega
    have hb : ¬ (yl == 64) = true := fun h => by
      have : yl.toNat = 64 := by rw [beq_iff_eq.mp h, usize_toNat_64]
      omega
    have hyl1 : (yl + 1).toNat = yl.toNat + 1 := usize_toNat_add_one yl (by omega)
    rw [mkWLoYlU, dite_eq_right hb, mkWLoYl, ite_eq_left hlt,
      mkWLoYlU_eq xf ylp hy d (yl + 1) (by omega) _ (by omega), hyl1]
    dsimp only [Array.uget]
    have hyget : ylp[yl.toNat]'(by omega) = ylp.getD yl.toNat defaultGF := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show yl.toNat < ylp.size by omega)]
    rw [hyget]

private theorem mkWLoXl_eq (xlp ylp : Array GatherFactor) :
    ∀ (d xl : ℕ) (acc : Array FE2), 128 - xl = d → xl ≤ 128 →
      (mkWLoXl xlp ylp xl acc).toList =
        acc.toList ++ ((List.range' (64 * xl) (64 * (128 - xl))).map fun p =>
          (multiplyGatherFactors (xlp.getD (p / 64) defaultGF) (ylp.getD (p % 64) defaultGF)).fin)
  | 0, xl, acc, hd, hle => by
    rw [mkWLoXl, ite_eq_right (by omega), hd, Nat.mul_zero, List.range'_zero]; simp
  | d + 1, xl, acc, hd, hle => by
    have hlt : xl < 128 := by omega
    have hylu : (if hy : 64 ≤ ylp.size then
        mkWLoYlU (xlp.getD xl defaultGF) ylp hy 0 (by rw [USize.toNat_zero]; omega) acc
      else mkWLoYl (xlp.getD xl defaultGF) ylp 0 acc) = mkWLoYl (xlp.getD xl defaultGF) ylp 0 acc := by
      split
      · rename_i hy; rw [mkWLoYlU_eq _ _ hy 64 0 (by rw [USize.toNat_zero]; omega) acc (by rw [USize.toNat_zero]),
          USize.toNat_zero]
      · rfl
    rw [mkWLoXl, ite_eq_left hlt, mkWLoXl_eq xlp ylp d (xl + 1) _ (by omega) (by omega),
      hylu, mkWLoYl_eq _ _ 64 0 _ rfl (by omega), Nat.sub_zero, List.append_assoc]
    congr 1
    have hsplit : 64 * (128 - xl) = 64 + 64 * (128 - (xl + 1)) := by omega
    rw [hsplit, ← List.range'_append, List.map_append, show 64 * xl + 64 = 64 * (xl + 1) by omega]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    have hj64 : j < 64 := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
      show (64 * xl + j) / 64 = xl by omega, show (64 * xl + j) % 64 = j by omega]

/-- Build the `128 × 64` low outer-product table `wLo[xl * 64 + yl] = xlo7[xl] * ylo6[yl]` using
pre-prepared `xlp` (`128`) and `ylp` (`64`), in sequential tile order with zero closures. -/
def mkWLo (xlp : Array GatherFactor) (ylo6 : Array FE2) : Array FE2 :=
  let ylp := prepareGather 64 (fun j => ylo6.getD j 0)
  mkWLoXl xlp ylp 0 (Array.mkEmpty 8192)

theorem mkWLo_getD (xlo7 ylo6 : Array FE2) {p : ℕ} (hp : p < 8192) :
    (mkWLo (prepareGather 128 (fun i => xlo7.getD i 0)) ylo6).getD p 0 =
      xlo7.getD (p / 64) 0 * ylo6.getD (p % 64) 0 := by
  unfold mkWLo
  dsimp only
  have hlist :
      (mkWLoXl (prepareGather 128 fun i => xlo7.getD i 0)
        (prepareGather 64 fun j => ylo6.getD j 0) 0 (Array.mkEmpty 8192)).toList =
      (List.range' 0 8192).map fun q =>
        (multiplyGatherFactors ((prepareGather 128 fun i => xlo7.getD i 0).getD (q / 64) defaultGF)
          ((prepareGather 64 fun j => ylo6.getD j 0).getD (q % 64) defaultGF)).fin := by
    rw [mkWLoXl_eq _ _ 128 0 _ rfl (by omega)]
    simp [Array.mkEmpty_eq]
  have hsz : p < (mkWLoXl (prepareGather 128 fun i => xlo7.getD i 0)
      (prepareGather 64 fun j => ylo6.getD j 0) 0 (Array.mkEmpty 8192)).size := by
    rw [← Array.length_toList, hlist, List.length_map, List.length_range']; exact hp
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some,
    ← Array.getElem_toList]
  have hp' : p < ((List.range' 0 8192).map fun q =>
      (multiplyGatherFactors ((prepareGather 128 fun i => xlo7.getD i 0).getD (q / 64) defaultGF)
        ((prepareGather 64 fun j => ylo6.getD j 0).getD (q % 64) defaultGF)).fin).length := by
    simp [hp]
  have hget : (mkWLoXl (prepareGather 128 fun i => xlo7.getD i 0)
      (prepareGather 64 fun j => ylo6.getD j 0) 0 (Array.mkEmpty 8192)).toList[p]'(by rw [hlist]; exact hp') =
      (multiplyGatherFactors ((prepareGather 128 fun i => xlo7.getD i 0).getD (p / 64) defaultGF)
        ((prepareGather 64 fun j => ylo6.getD j 0).getD (p % 64) defaultGF)).fin := by
    simp only [hlist, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
  rw [hget]
  have hx : p / 64 < (prepareGather 128 fun i => xlo7.getD i 0).size := by
    rw [prepareGather_eq_ofFn]; simp; omega
  have hy : p % 64 < (prepareGather 64 fun j => ylo6.getD j 0).size := by
    rw [prepareGather_eq_ofFn]; simp; omega
  have hgx : (prepareGather 128 (fun i => xlo7.getD i 0)).getD (p / 64) defaultGF =
      prepareGatherFactor (xlo7.getD (p / 64) 0) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hx, Option.getD_some]
    simp only [prepareGather_eq_ofFn, Array.getElem_ofFn]
  have hgy : (prepareGather 64 (fun j => ylo6.getD j 0)).getD (p % 64) defaultGF =
      prepareGatherFactor (ylo6.getD (p % 64) 0) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hy, Option.getD_some]
    simp only [prepareGather_eq_ofFn, Array.getElem_ofFn]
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

private theorem and511_lt (n : ℕ) : n &&& 511 < 512 := by
  rw [nat_and_511]; exact Nat.mod_lt n (by norm_num)

private theorem mulGF_default_right (a : GatherFactor) :
    multiplyGatherFactors a defaultGF = U6.zero := by
  simp [multiplyGatherFactors, defaultGF, bmul64, U6.zero]

@[specialize] private def evalGroup2LGo (wMidP loVals : Array GatherFactor) (hw : 512 ≤ wMidP.size)
    (ms : Array ℕ) (i : ℕ) (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if hi : i < ms.size then
    let pk := ms[i]
    let hiIdx := pk >>> 9
    if hlo : hiIdx < loVals.size then
      let a := wMidP[pk &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk) hw)
      let b := loVals[hiIdx]
      evalGroup2LGo wMidP loVals hw ms (i + 1)
        (l0 ^^^ bmul64 a.re b.re) (l1 ^^^ bmul64 a.im b.im) (lm ^^^ bmul64 a.mix b.mix)
        (h0 ^^^ bmul64 a.reversedRe b.reversedRe) (h1 ^^^ bmul64 a.reversedIm b.reversedIm)
        (hm ^^^ bmul64 a.reversedMix b.reversedMix)
    else evalGroup2LGo wMidP loVals hw ms (i + 1) l0 l1 lm h0 h1 hm
  else U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
termination_by ms.size - i

private theorem evalGroup2LGo_eq (wMidP loVals : Array GatherFactor) (hw : 512 ≤ wMidP.size) (ms : Array ℕ) :
    ∀ (d i : ℕ) (l0 l1 lm h0 h1 hm : UInt64), ms.size - i = d →
      evalGroup2LGo wMidP loVals hw ms i l0 l1 lm h0 h1 hm =
        (U6.mk l0 l1 lm h0 h1 hm).fin +
          ((ms.toList.drop i).map fun pk =>
            (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin).sum
  | 0, i, l0, l1, lm, h0, h1, hm, hd => by
    rw [evalGroup2LGo, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]; simp
  | d + 1, i, l0, l1, lm, h0, h1, hm, hd => by
    have hi : i < ms.size := by omega
    rw [evalGroup2LGo, dite_eq_left hi]; dsimp only
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [Array.getElem_toList, List.map_cons, List.sum_cons]
    have ha : wMidP[ms[i] &&& 511]'(Nat.lt_of_lt_of_le (and511_lt ms[i]) hw) =
        wMidP.getD (ms[i] &&& 511) defaultGF := by
      have hlt : ms[i] &&& 511 < wMidP.size := Nat.lt_of_lt_of_le (and511_lt ms[i]) hw
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    by_cases hlo : ms[i] >>> 9 < loVals.size
    · rw [dite_eq_left hlo, evalGroup2LGo_eq wMidP loVals hw ms d (i + 1) _ _ _ _ _ _ (by omega)]
      have hb : loVals[ms[i] >>> 9] = loVals.getD (ms[i] >>> 9) defaultGF := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlo]
      have hadd : U6.mk (l0 ^^^ bmul64 (wMidP[ms[i] &&& 511]'(Nat.lt_of_lt_of_le (and511_lt ms[i]) hw)).re
            (loVals[ms[i] >>> 9]).re)
          (l1 ^^^ bmul64 (wMidP[ms[i] &&& 511]'(Nat.lt_of_lt_of_le (and511_lt ms[i]) hw)).im
            (loVals[ms[i] >>> 9]).im)
          (lm ^^^ bmul64 (wMidP[ms[i] &&& 511]'(Nat.lt_of_lt_of_le (and511_lt ms[i]) hw)).mix
            (loVals[ms[i] >>> 9]).mix)
          (h0 ^^^ bmul64 (wMidP[ms[i] &&& 511]'(Nat.lt_of_lt_of_le (and511_lt ms[i]) hw)).reversedRe
            (loVals[ms[i] >>> 9]).reversedRe)
          (h1 ^^^ bmul64 (wMidP[ms[i] &&& 511]'(Nat.lt_of_lt_of_le (and511_lt ms[i]) hw)).reversedIm
            (loVals[ms[i] >>> 9]).reversedIm)
          (hm ^^^ bmul64 (wMidP[ms[i] &&& 511]'(Nat.lt_of_lt_of_le (and511_lt ms[i]) hw)).reversedMix
            (loVals[ms[i] >>> 9]).reversedMix) =
          (U6.mk l0 l1 lm h0 h1 hm).add
            (multiplyGatherFactors (wMidP.getD (ms[i] &&& 511) defaultGF) (loVals.getD (ms[i] >>> 9) defaultGF)) := by
        rw [ha, hb]; rfl
      rw [hadd, fin_add, add_assoc]
    · rw [dite_eq_right hlo, evalGroup2LGo_eq wMidP loVals hw ms d (i + 1) _ _ _ _ _ _ (by omega)]
      have hb : loVals.getD (ms[i] >>> 9) defaultGF = defaultGF := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlo)]
      rw [hb, mulGF_default_right, fin_zero, zero_add]

private theorem usize_toNat_sub_two (r : USize) (hr : 2 ≤ r.toNat) :
    (r - 2).toNat = r.toNat - 2 := by
  have hlt : r.toNat < 2 ^ System.Platform.numBits := USize.toNat_lt_size r
  rw [USize.toNat_sub, usize_toNat_two,
    show 2 ^ System.Platform.numBits - 2 + r.toNat = (r.toNat - 2) + 2 ^ System.Platform.numBits by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

@[specialize] private def evalGroup2LUGo (wMidP loVals : @& Array GatherFactor) (hw : 512 ≤ wMidP.size)
    (hWM : wMidP.size < 1073741824) (loSz : USize) (hloSz : loSz = USize.ofNat loVals.size)
    (hLS : loVals.size < 1073741824)
    (ms : @& Array ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat ≤ ms.size) (hM : ms.size < 1073741824)
    (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if h0r : rem == 0 then
    U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
  else if h1r : rem == 1 then
    let pk := ms.uget i (by have : rem.toNat = 1 := (by rw [beq_iff_eq.mp h1r, usize_toNat_one]); omega)
    if hpk : pk < 1073741824 then
      let pkU := USize.ofNat pk
      let hiU := pkU >>> (9 : USize)
      if hloU : hiU < loSz then
        have h9 : (9 : USize).toNat = 9 := usize_toNat_ofNat_lt 9 (by decide)
        have h511 : (511 : USize).toNat = 511 := usize_toNat_ofNat_lt 511 (by decide)
        have haU : (pkU &&& (511 : USize)).toNat < wMidP.size := by
          rw [USize.toNat_and, usize_toNat_ofNat_lt pk (by omega), h511]
          exact Nat.lt_of_lt_of_le (and511_lt pk) hw
        have hbU : hiU.toNat < loVals.size := by
          have h1 : hiU.toNat < loSz.toNat := USize.lt_iff_toNat_lt.mp hloU
          rw [hloSz, usize_toNat_ofNat_lt loVals.size (by omega)] at h1; exact h1
        let a := wMidP.uget (pkU &&& (511 : USize)) haU
        let b := loVals.uget hiU hbU
        U6.fin ⟨l0 ^^^ bmul64 a.re b.re, l1 ^^^ bmul64 a.im b.im, lm ^^^ bmul64 a.mix b.mix,
          h0 ^^^ bmul64 a.reversedRe b.reversedRe, h1 ^^^ bmul64 a.reversedIm b.reversedIm,
          hm ^^^ bmul64 a.reversedMix b.reversedMix⟩
      else U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
    else
      let hiIdx := pk >>> 9
      if hlo : hiIdx < loVals.size then
        let a := wMidP[pk &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk) hw)
        let b := loVals[hiIdx]
        U6.fin ⟨l0 ^^^ bmul64 a.re b.re, l1 ^^^ bmul64 a.im b.im, lm ^^^ bmul64 a.mix b.mix,
          h0 ^^^ bmul64 a.reversedRe b.reversedRe, h1 ^^^ bmul64 a.reversedIm b.reversedIm,
          hm ^^^ bmul64 a.reversedMix b.reversedMix⟩
      else U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
  else
    have hrem2 : 2 ≤ rem.toNat := by
      by_contra hn
      by_cases hz : rem.toNat = 0
      · exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero, hz])))
      · exact h1r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [usize_toNat_one]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hi2 : (i + 2).toNat = i.toNat + 2 := usize_toNat_add_two i (by omega)
    have hrm2 : (rem - 2).toNat = rem.toNat - 2 := usize_toNat_sub_two rem hrem2
    let pk0 := ms.uget i (by omega)
    let (l0', l1', lm', h0', h1', hm') :=
      if hpk0 : pk0 < 1073741824 then
        let pkU := USize.ofNat pk0
        let hiU := pkU >>> (9 : USize)
        if hloU : hiU < loSz then
          have h9 : (9 : USize).toNat = 9 := usize_toNat_ofNat_lt 9 (by decide)
          have h511 : (511 : USize).toNat = 511 := usize_toNat_ofNat_lt 511 (by decide)
          have haU : (pkU &&& (511 : USize)).toNat < wMidP.size := by
            rw [USize.toNat_and, usize_toNat_ofNat_lt pk0 (by omega), h511]
            exact Nat.lt_of_lt_of_le (and511_lt pk0) hw
          have hbU : hiU.toNat < loVals.size := by
            have h1 : hiU.toNat < loSz.toNat := USize.lt_iff_toNat_lt.mp hloU
            rw [hloSz, usize_toNat_ofNat_lt loVals.size (by omega)] at h1; exact h1
          let a := wMidP.uget (pkU &&& (511 : USize)) haU
          let b := loVals.uget hiU hbU
          (l0 ^^^ bmul64 a.re b.re, l1 ^^^ bmul64 a.im b.im, lm ^^^ bmul64 a.mix b.mix,
            h0 ^^^ bmul64 a.reversedRe b.reversedRe, h1 ^^^ bmul64 a.reversedIm b.reversedIm,
            hm ^^^ bmul64 a.reversedMix b.reversedMix)
        else (l0, l1, lm, h0, h1, hm)
      else
        let hi0 := pk0 >>> 9
        if hlo0 : hi0 < loVals.size then
          let a := wMidP[pk0 &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk0) hw)
          let b := loVals[hi0]
          (l0 ^^^ bmul64 a.re b.re, l1 ^^^ bmul64 a.im b.im, lm ^^^ bmul64 a.mix b.mix,
            h0 ^^^ bmul64 a.reversedRe b.reversedRe, h1 ^^^ bmul64 a.reversedIm b.reversedIm,
            hm ^^^ bmul64 a.reversedMix b.reversedMix)
        else (l0, l1, lm, h0, h1, hm)
    let pk1 := ms.uget (i + 1) (by omega)
    if hpk1 : pk1 < 1073741824 then
      let pkU := USize.ofNat pk1
      let hiU := pkU >>> (9 : USize)
      if hloU : hiU < loSz then
        have h9 : (9 : USize).toNat = 9 := usize_toNat_ofNat_lt 9 (by decide)
        have h511 : (511 : USize).toNat = 511 := usize_toNat_ofNat_lt 511 (by decide)
        have haU : (pkU &&& (511 : USize)).toNat < wMidP.size := by
          rw [USize.toNat_and, usize_toNat_ofNat_lt pk1 (by omega), h511]
          exact Nat.lt_of_lt_of_le (and511_lt pk1) hw
        have hbU : hiU.toNat < loVals.size := by
          have h1 : hiU.toNat < loSz.toNat := USize.lt_iff_toNat_lt.mp hloU
          rw [hloSz, usize_toNat_ofNat_lt loVals.size (by omega)] at h1; exact h1
        let a := wMidP.uget (pkU &&& (511 : USize)) haU
        let b := loVals.uget hiU hbU
        evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM
          (l0' ^^^ bmul64 a.re b.re) (l1' ^^^ bmul64 a.im b.im) (lm' ^^^ bmul64 a.mix b.mix)
          (h0' ^^^ bmul64 a.reversedRe b.reversedRe) (h1' ^^^ bmul64 a.reversedIm b.reversedIm)
          (hm' ^^^ bmul64 a.reversedMix b.reversedMix)
      else
        evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM l0' l1' lm' h0' h1' hm'
    else
      let hi1' := pk1 >>> 9
      if hlo1 : hi1' < loVals.size then
        let a := wMidP[pk1 &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk1) hw)
        let b := loVals[hi1']
        evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM
          (l0' ^^^ bmul64 a.re b.re) (l1' ^^^ bmul64 a.im b.im) (lm' ^^^ bmul64 a.mix b.mix)
          (h0' ^^^ bmul64 a.reversedRe b.reversedRe) (h1' ^^^ bmul64 a.reversedIm b.reversedIm)
          (hm' ^^^ bmul64 a.reversedMix b.reversedMix)
      else
        evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM l0' l1' lm' h0' h1' hm'
termination_by rem.toNat

private theorem evalGroup2LUGo_step (wMidP loVals : Array GatherFactor) (hw : 512 ≤ wMidP.size)
    (u0 u1 um v0 v1 vm : UInt64) (pk : ℕ) :
    (if hlo : pk >>> 9 < loVals.size then
       (U6.mk
         (u0 ^^^ bmul64 (wMidP[pk &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk) hw)).re (loVals[pk >>> 9]).re)
         (u1 ^^^ bmul64 (wMidP[pk &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk) hw)).im (loVals[pk >>> 9]).im)
         (um ^^^ bmul64 (wMidP[pk &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk) hw)).mix (loVals[pk >>> 9]).mix)
         (v0 ^^^ bmul64 (wMidP[pk &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk) hw)).reversedRe (loVals[pk >>> 9]).reversedRe)
         (v1 ^^^ bmul64 (wMidP[pk &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk) hw)).reversedIm (loVals[pk >>> 9]).reversedIm)
         (vm ^^^ bmul64 (wMidP[pk &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk) hw)).reversedMix (loVals[pk >>> 9]).reversedMix)).fin
     else (U6.mk u0 u1 um v0 v1 vm).fin) =
    (U6.mk u0 u1 um v0 v1 vm).fin +
      (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin := by
  have ha : wMidP[pk &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk) hw) = wMidP.getD (pk &&& 511) defaultGF := by
    have hlt : pk &&& 511 < wMidP.size := Nat.lt_of_lt_of_le (and511_lt pk) hw
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
  split
  · rename_i hlo
    rw [← ha, ← fin_add]; rfl
  · rename_i hlo
    simp only [mulGF_default_right, fin_zero, add_zero]

private theorem evalGroup2LUGo_ustep_nat (wMidP loVals : Array GatherFactor) (hw : 512 ≤ wMidP.size)
    (loSz : USize) (hloSz : loSz = USize.ofNat loVals.size) (hLS : loVals.size < 1073741824)
    (pk : ℕ) (hpk : pk < 1073741824) :
    let pkU := USize.ofNat pk
    let hiU := pkU >>> (9 : USize)
    (hiU < loSz ↔ pk >>> 9 < loVals.size) ∧
    (hiU.toNat = pk >>> 9) ∧
    ((pkU &&& (511 : USize)).toNat = pk &&& 511) := by
  have h9 : (9 : USize).toNat = 9 := usize_toNat_ofNat_lt 9 (by decide)
  have h511 : (511 : USize).toNat = 511 := usize_toNat_ofNat_lt 511 (by decide)
  have hhi : (USize.ofNat pk >>> (9 : USize)).toNat = pk >>> 9 := by
    rw [usize_toNat_shr_lt _ _ (by rw [h9]; decide), usize_toNat_ofNat_lt pk (by omega), h9]
  have hlo : (USize.ofNat pk &&& (511 : USize)).toNat = pk &&& 511 := by
    rw [USize.toNat_and, usize_toNat_ofNat_lt pk (by omega), h511]
  have hcmp : (USize.ofNat pk >>> (9 : USize) < loSz) ↔ (pk >>> 9 < loVals.size) := by
    rw [USize.lt_iff_toNat_lt, hhi, hloSz, usize_toNat_ofNat_lt loVals.size (by omega)]
  exact ⟨hcmp, hhi, hlo⟩

private theorem evalGroup2LUGo_eq (wMidP loVals : Array GatherFactor) (hw : 512 ≤ wMidP.size)
    (hWM : wMidP.size < 1073741824) (loSz : USize) (hloSz : loSz = USize.ofNat loVals.size)
    (hLS : loVals.size < 1073741824)
    (ms : Array ℕ) (hM : ms.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat ≤ ms.size)
      (l0 l1 lm h0 h1 hm : UInt64), rem.toNat = d →
      evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms i rem hrem hM l0 l1 lm h0 h1 hm =
        (U6.mk l0 l1 lm h0 h1 hm).fin +
          ((List.range' i.toNat rem.toNat).map fun idx =>
            let pk := ms.getD idx 0
            (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin).sum := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem l0 l1 lm h0 h1 hm hd
    rw [evalGroup2LUGo]
    have hstep : ∀ (u0 u1 um v0 v1 vm : UInt64) (idx : ℕ) (hidx : idx < ms.size),
        (let pk := ms[idx]
         if hlo : pk >>> 9 < loVals.size then
           let a := wMidP[pk &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk) hw)
           let b := loVals[pk >>> 9]
           (U6.mk (u0 ^^^ bmul64 a.re b.re) (u1 ^^^ bmul64 a.im b.im) (um ^^^ bmul64 a.mix b.mix)
              (v0 ^^^ bmul64 a.reversedRe b.reversedRe) (v1 ^^^ bmul64 a.reversedIm b.reversedIm)
              (vm ^^^ bmul64 a.reversedMix b.reversedMix)).fin
         else (U6.mk u0 u1 um v0 v1 vm).fin) =
        (U6.mk u0 u1 um v0 v1 vm).fin +
          (multiplyGatherFactors (wMidP.getD (ms.getD idx 0 &&& 511) defaultGF)
            (loVals.getD (ms.getD idx 0 >>> 9) defaultGF)).fin := by
      intro u0 u1 um v0 v1 vm idx hidx
      have hms : ms[idx] = ms.getD idx 0 := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx]
      dsimp only
      rw [evalGroup2LUGo_step wMidP loVals hw u0 u1 um v0 v1 vm ms[idx], hms]
    have hU6eq : ∀ (u0 u1 um v0 v1 vm : UInt64) (pk : ℕ) (hpk : pk < 1073741824)
        (hiU : USize) (hhiU : hiU = USize.ofNat pk >>> (9 : USize)),
        (if hloU : hiU < loSz then
           have h511 : (511 : USize).toNat = 511 := usize_toNat_ofNat_lt 511 (by decide)
           have haU : (USize.ofNat pk &&& (511 : USize)).toNat < wMidP.size := by
             rw [USize.toNat_and, usize_toNat_ofNat_lt pk (by omega), h511]
             exact Nat.lt_of_lt_of_le (and511_lt pk) hw
           have hbU : hiU.toNat < loVals.size := by
             have h1 : hiU.toNat < loSz.toNat := USize.lt_iff_toNat_lt.mp hloU
             rw [hloSz, usize_toNat_ofNat_lt loVals.size (by omega)] at h1; exact h1
           let a := wMidP.uget (USize.ofNat pk &&& (511 : USize)) haU
           let b := loVals.uget hiU hbU
           (U6.mk (u0 ^^^ bmul64 a.re b.re) (u1 ^^^ bmul64 a.im b.im) (um ^^^ bmul64 a.mix b.mix)
             (v0 ^^^ bmul64 a.reversedRe b.reversedRe) (v1 ^^^ bmul64 a.reversedIm b.reversedIm)
             (vm ^^^ bmul64 a.reversedMix b.reversedMix)).fin
         else (U6.mk u0 u1 um v0 v1 vm).fin) =
        (if hlo : pk >>> 9 < loVals.size then
           let a := wMidP[pk &&& 511]'(Nat.lt_of_lt_of_le (and511_lt pk) hw)
           let b := loVals[pk >>> 9]
           (U6.mk (u0 ^^^ bmul64 a.re b.re) (u1 ^^^ bmul64 a.im b.im) (um ^^^ bmul64 a.mix b.mix)
             (v0 ^^^ bmul64 a.reversedRe b.reversedRe) (v1 ^^^ bmul64 a.reversedIm b.reversedIm)
             (vm ^^^ bmul64 a.reversedMix b.reversedMix)).fin
         else (U6.mk u0 u1 um v0 v1 vm).fin) := by
      intro u0 u1 um v0 v1 vm pk hpk hiU hhiU
      subst hhiU
      obtain ⟨hcmp, hhi, hlo⟩ := evalGroup2LUGo_ustep_nat wMidP loVals hw loSz hloSz hLS pk hpk
      by_cases h : pk >>> 9 < loVals.size
      · rw [dite_eq_left (hcmp.mpr h), dite_eq_left h]
        dsimp only [Array.uget]
        simp only [hlo, hhi]
      · rw [dite_eq_right (fun hn => h (hcmp.mp hn)), dite_eq_right h]
    by_cases h0r : (rem == 0) = true
    · rw [dite_eq_left h0r]
      have hrz : rem.toNat = 0 := by rw [beq_iff_eq.mp h0r]; rfl
      rw [hrz, List.range'_zero, List.map_nil, List.sum_nil, add_zero]
    · rw [dite_eq_right h0r]
      by_cases h1r : (rem == 1) = true
      · rw [dite_eq_left h1r]
        have hr1 : rem.toNat = 1 := by rw [beq_iff_eq.mp h1r, usize_toNat_one]
        have h0s := hstep l0 l1 lm h0 h1 hm i.toNat (by omega)
        dsimp only [Array.uget] at h0s ⊢
        rw [hr1, show (1 : ℕ) = 0 + 1 from rfl, List.range'_succ, List.range'_zero, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        by_cases hpk : ms[i.toNat] < 1073741824
        · dsimp only [Array.uget] at hU6eq
          rw [dite_eq_left hpk, hU6eq _ _ _ _ _ _ _ hpk _ rfl]
          exact h0s
        · rw [dite_eq_right hpk]
          exact h0s
      · rw [dite_eq_right h1r]
        have hrem2 : 2 ≤ rem.toNat := by
          by_contra hn
          by_cases hz : rem.toNat = 0
          · exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero, hz])))
          · exact h1r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [usize_toNat_one]; omega)))
        have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
        have hi2 : (i + 2).toNat = i.toNat + 2 := usize_toNat_add_two i (by omega)
        have hrm2 : (rem - 2).toNat = rem.toNat - 2 := usize_toNat_sub_two rem hrem2
        dsimp only
        have hlist : (List.range' i.toNat rem.toNat).map (fun idx =>
              let pk := ms.getD idx 0
              (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin) =
            (multiplyGatherFactors (wMidP.getD (ms.getD i.toNat 0 &&& 511) defaultGF)
              (loVals.getD (ms.getD i.toNat 0 >>> 9) defaultGF)).fin ::
            (multiplyGatherFactors (wMidP.getD (ms.getD (i.toNat + 1) 0 &&& 511) defaultGF)
              (loVals.getD (ms.getD (i.toNat + 1) 0 >>> 9) defaultGF)).fin ::
            ((List.range' (i + 2).toNat (rem - 2).toNat).map fun idx =>
              let pk := ms.getD idx 0
              (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin) := by
          rw [show rem.toNat = (rem.toNat - 2) + 2 by omega, List.range'_succ, List.range'_succ,
            List.map_cons, List.map_cons, ← hrm2, hi2, Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl]
        rw [hlist, List.sum_cons, List.sum_cons]
        dsimp only [Array.uget]
        have hs0 := hstep l0 l1 lm h0 h1 hm i.toNat (by omega)
        dsimp only at hs0
        -- Collapse the `if hpk0` and `if hpk1` branches uniformly via step-tuple & continuation lemmas
        have hcont : ∀ (u0 u1 um v0 v1 vm : UInt64),
            (if hpk1 : ms[(i + 1).toNat]'(by omega) < 1073741824 then
               let pkU := USize.ofNat (ms[(i + 1).toNat]'(by omega))
               let hiU := pkU >>> (9 : USize)
               if hloU : hiU < loSz then
                 have h9 : (9 : USize).toNat = 9 := usize_toNat_ofNat_lt 9 (by decide)
                 have h511 : (511 : USize).toNat = 511 := usize_toNat_ofNat_lt 511 (by decide)
                 have haU : (pkU &&& (511 : USize)).toNat < wMidP.size := by
                   rw [USize.toNat_and, usize_toNat_ofNat_lt _ (by omega), h511]
                   exact Nat.lt_of_lt_of_le (and511_lt _) hw
                 have hbU : hiU.toNat < loVals.size := by
                   have h1 : hiU.toNat < loSz.toNat := USize.lt_iff_toNat_lt.mp hloU
                   rw [hloSz, usize_toNat_ofNat_lt loVals.size (by omega)] at h1; exact h1
                 let a := wMidP.uget (pkU &&& (511 : USize)) haU
                 let b := loVals.uget hiU hbU
                 evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM
                   (u0 ^^^ bmul64 a.re b.re) (u1 ^^^ bmul64 a.im b.im) (um ^^^ bmul64 a.mix b.mix)
                   (v0 ^^^ bmul64 a.reversedRe b.reversedRe) (v1 ^^^ bmul64 a.reversedIm b.reversedIm)
                   (vm ^^^ bmul64 a.reversedMix b.reversedMix)
               else
                 evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM u0 u1 um v0 v1 vm
             else
               let hi1' := (ms[(i + 1).toNat]'(by omega)) >>> 9
               if hlo1 : hi1' < loVals.size then
                 let a := wMidP[(ms[(i + 1).toNat]'(by omega)) &&& 511]'(Nat.lt_of_lt_of_le (and511_lt _) hw)
                 let b := loVals[hi1']
                 evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM
                   (u0 ^^^ bmul64 a.re b.re) (u1 ^^^ bmul64 a.im b.im) (um ^^^ bmul64 a.mix b.mix)
                   (v0 ^^^ bmul64 a.reversedRe b.reversedRe) (v1 ^^^ bmul64 a.reversedIm b.reversedIm)
                   (vm ^^^ bmul64 a.reversedMix b.reversedMix)
               else
                 evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM u0 u1 um v0 v1 vm) =
            (U6.mk u0 u1 um v0 v1 vm).fin +
              (multiplyGatherFactors (wMidP.getD (ms.getD (i.toNat + 1) 0 &&& 511) defaultGF)
                (loVals.getD (ms.getD (i.toNat + 1) 0 >>> 9) defaultGF)).fin +
              ((List.range' (i + 2).toNat (rem - 2).toNat).map fun idx =>
                let pk := ms.getD idx 0
                (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin).sum := by
          intro u0 u1 um v0 v1 vm
          have hbranch : ∀ (hlo : ms[(i + 1).toNat]'(by omega) >>> 9 < loVals.size),
              evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM
                (u0 ^^^ bmul64 (wMidP[ms[(i + 1).toNat]'(by omega) &&& 511]'(Nat.lt_of_lt_of_le (and511_lt _) hw)).re
                  (loVals[ms[(i + 1).toNat]'(by omega) >>> 9]).re)
                (u1 ^^^ bmul64 (wMidP[ms[(i + 1).toNat]'(by omega) &&& 511]'(Nat.lt_of_lt_of_le (and511_lt _) hw)).im
                  (loVals[ms[(i + 1).toNat]'(by omega) >>> 9]).im)
                (um ^^^ bmul64 (wMidP[ms[(i + 1).toNat]'(by omega) &&& 511]'(Nat.lt_of_lt_of_le (and511_lt _) hw)).mix
                  (loVals[ms[(i + 1).toNat]'(by omega) >>> 9]).mix)
                (v0 ^^^ bmul64 (wMidP[ms[(i + 1).toNat]'(by omega) &&& 511]'(Nat.lt_of_lt_of_le (and511_lt _) hw)).reversedRe
                  (loVals[ms[(i + 1).toNat]'(by omega) >>> 9]).reversedRe)
                (v1 ^^^ bmul64 (wMidP[ms[(i + 1).toNat]'(by omega) &&& 511]'(Nat.lt_of_lt_of_le (and511_lt _) hw)).reversedIm
                  (loVals[ms[(i + 1).toNat]'(by omega) >>> 9]).reversedIm)
                (vm ^^^ bmul64 (wMidP[ms[(i + 1).toNat]'(by omega) &&& 511]'(Nat.lt_of_lt_of_le (and511_lt _) hw)).reversedMix
                  (loVals[ms[(i + 1).toNat]'(by omega) >>> 9]).reversedMix) =
              (U6.mk u0 u1 um v0 v1 vm).fin +
                (multiplyGatherFactors (wMidP.getD (ms.getD (i.toNat + 1) 0 &&& 511) defaultGF)
                  (loVals.getD (ms.getD (i.toNat + 1) 0 >>> 9) defaultGF)).fin +
                ((List.range' (i + 2).toNat (rem - 2).toNat).map fun idx =>
                  let pk := ms.getD idx 0
                  (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin).sum := by
            intro hlo
            rw [ih (rem - 2).toNat (by omega) (i + 2) (rem - 2) _ _ _ _ _ _ _ rfl]
            have hs1 := hstep u0 u1 um v0 v1 vm (i + 1).toNat (by omega)
            dsimp only at hs1
            rw [dite_eq_left hlo] at hs1
            simp only [hi1] at hs1 ⊢
            rw [hs1]
          have hbranch_neg : ¬ (ms[(i + 1).toNat]'(by omega) >>> 9 < loVals.size) →
              evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM u0 u1 um v0 v1 vm =
              (U6.mk u0 u1 um v0 v1 vm).fin +
                (multiplyGatherFactors (wMidP.getD (ms.getD (i.toNat + 1) 0 &&& 511) defaultGF)
                  (loVals.getD (ms.getD (i.toNat + 1) 0 >>> 9) defaultGF)).fin +
                ((List.range' (i + 2).toNat (rem - 2).toNat).map fun idx =>
                  let pk := ms.getD idx 0
                  (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin).sum := by
            intro hlo
            rw [ih (rem - 2).toNat (by omega) (i + 2) (rem - 2) _ _ _ _ _ _ _ rfl]
            have hs1 := hstep u0 u1 um v0 v1 vm (i + 1).toNat (by omega)
            dsimp only at hs1
            rw [dite_eq_right hlo] at hs1
            simp only [hi1] at hs1
            conv_lhs => rw [hs1]
          by_cases hpk1 : ms[(i + 1).toNat]'(by omega) < 1073741824
          · rw [dite_eq_left hpk1]
            obtain ⟨hcmp1, hhi1, hlo1⟩ := evalGroup2LUGo_ustep_nat wMidP loVals hw loSz hloSz hLS _ hpk1
            by_cases h : ms[(i + 1).toNat]'(by omega) >>> 9 < loVals.size
            · rw [dite_eq_left (hcmp1.mpr h)]
              dsimp only [Array.uget]
              simp only [hlo1, hhi1]
              exact hbranch h
            · rw [dite_eq_right (fun hn => h (hcmp1.mp hn))]
              exact hbranch_neg h
          · rw [dite_eq_right hpk1]
            by_cases h : ms[(i + 1).toNat]'(by omega) >>> 9 < loVals.size
            · rw [dite_eq_left h]
              exact hbranch h
            · rw [dite_eq_right h]
              exact hbranch_neg h
        have hpair : ∀ (p : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64),
            (U6.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).fin =
              (U6.mk l0 l1 lm h0 h1 hm).fin +
                (multiplyGatherFactors (wMidP.getD (ms.getD i.toNat 0 &&& 511) defaultGF)
                  (loVals.getD (ms.getD i.toNat 0 >>> 9) defaultGF)).fin →
            (if hpk1 : ms[(i + 1).toNat]'(by omega) < 1073741824 then
               let pkU := USize.ofNat (ms[(i + 1).toNat]'(by omega))
               let hiU := pkU >>> (9 : USize)
               if hloU : hiU < loSz then
                 have h9 : (9 : USize).toNat = 9 := usize_toNat_ofNat_lt 9 (by decide)
                 have h511 : (511 : USize).toNat = 511 := usize_toNat_ofNat_lt 511 (by decide)
                 have haU : (pkU &&& (511 : USize)).toNat < wMidP.size := by
                   rw [USize.toNat_and, usize_toNat_ofNat_lt _ (by omega), h511]
                   exact Nat.lt_of_lt_of_le (and511_lt _) hw
                 have hbU : hiU.toNat < loVals.size := by
                   have h1 : hiU.toNat < loSz.toNat := USize.lt_iff_toNat_lt.mp hloU
                   rw [hloSz, usize_toNat_ofNat_lt loVals.size (by omega)] at h1; exact h1
                 let a := wMidP.uget (pkU &&& (511 : USize)) haU
                 let b := loVals.uget hiU hbU
                 evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM
                   (p.1 ^^^ bmul64 a.re b.re) (p.2.1 ^^^ bmul64 a.im b.im) (p.2.2.1 ^^^ bmul64 a.mix b.mix)
                   (p.2.2.2.1 ^^^ bmul64 a.reversedRe b.reversedRe) (p.2.2.2.2.1 ^^^ bmul64 a.reversedIm b.reversedIm)
                   (p.2.2.2.2.2 ^^^ bmul64 a.reversedMix b.reversedMix)
               else
                 evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM
                   p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
             else
               let hi1' := (ms[(i + 1).toNat]'(by omega)) >>> 9
               if hlo1 : hi1' < loVals.size then
                 let a := wMidP[(ms[(i + 1).toNat]'(by omega)) &&& 511]'(Nat.lt_of_lt_of_le (and511_lt _) hw)
                 let b := loVals[hi1']
                 evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM
                   (p.1 ^^^ bmul64 a.re b.re) (p.2.1 ^^^ bmul64 a.im b.im) (p.2.2.1 ^^^ bmul64 a.mix b.mix)
                   (p.2.2.2.1 ^^^ bmul64 a.reversedRe b.reversedRe) (p.2.2.2.2.1 ^^^ bmul64 a.reversedIm b.reversedIm)
                   (p.2.2.2.2.2 ^^^ bmul64 a.reversedMix b.reversedMix)
               else
                 evalGroup2LUGo wMidP loVals hw hWM loSz hloSz hLS ms (i + 2) (rem - 2) (by omega) hM
                   p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) =
            (U6.mk l0 l1 lm h0 h1 hm).fin +
              ((multiplyGatherFactors (wMidP.getD (ms.getD i.toNat 0 &&& 511) defaultGF)
                  (loVals.getD (ms.getD i.toNat 0 >>> 9) defaultGF)).fin +
                ((multiplyGatherFactors (wMidP.getD (ms.getD (i.toNat + 1) 0 &&& 511) defaultGF)
                    (loVals.getD (ms.getD (i.toNat + 1) 0 >>> 9) defaultGF)).fin +
                  ((List.range' (i + 2).toNat (rem - 2).toNat).map fun idx =>
                    let pk := ms.getD idx 0
                    (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin).sum)) := by
          intro p hp
          rw [hcont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2, hp, add_assoc, add_assoc]
        dsimp only [Array.uget] at hpair
        apply hpair
        by_cases hpk0 : ms[i.toNat] < 1073741824
        · rw [dite_eq_left hpk0]
          obtain ⟨hcmp0, hhi0, hlo0⟩ := evalGroup2LUGo_ustep_nat wMidP loVals hw loSz hloSz hLS _ hpk0
          by_cases h : ms[i.toNat] >>> 9 < loVals.size
          · rw [dite_eq_left (hcmp0.mpr h)]
            dsimp only [Array.uget]
            simp only [hlo0, hhi0]
            rw [dite_eq_left h] at hs0; exact hs0
          · rw [dite_eq_right (fun hn => h (hcmp0.mp hn))]
            rw [dite_eq_right h] at hs0; exact hs0
        · rw [dite_eq_right hpk0]
          by_cases h : ms[i.toNat] >>> 9 < loVals.size
          · rw [dite_eq_left h]; rw [dite_eq_left h] at hs0; exact hs0
          · rw [dite_eq_right h]; rw [dite_eq_right h] at hs0; exact hs0

@[inline] def evalGroup2LFast (wMidP loVals : @& Array GatherFactor) (hw : 512 ≤ wMidP.size) (ms : @& Array ℕ) : FE2 :=
  if h32 : ms.size < 1073741824 ∧ wMidP.size < 1073741824 ∧ loVals.size < 1073741824 then
    have hrem : (0 : USize).toNat + (USize.ofNat ms.size).toNat ≤ ms.size := by
      rw [USize.toNat_zero, usize_toNat_ofNat_lt ms.size (by omega), Nat.zero_add]
    evalGroup2LUGo wMidP loVals hw h32.2.1 (USize.ofNat loVals.size) rfl h32.2.2
      ms 0 (USize.ofNat ms.size) hrem h32.1 0 0 0 0 0 0
  else
    evalGroup2LGo wMidP loVals hw ms 0 0 0 0 0 0 0

/-- Evaluate one `GK` group via unreduced `U6` accumulation over packed `midIdx + 512 * patId` entries. -/
@[inline] def evalGroup2L (wMidP loVals : Array GatherFactor) (ms : Array ℕ) : FE2 :=
  sumArrU ms fun pk => multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)

private theorem evalGroup2LFast_eq (wMidP loVals : Array GatherFactor) (hw : 512 ≤ wMidP.size) (ms : Array ℕ) :
    evalGroup2LFast wMidP loVals hw ms = evalGroup2L wMidP loVals ms := by
  unfold evalGroup2LFast
  split
  · rename_i h32
    have hsz : (USize.ofNat ms.size).toNat = ms.size := usize_toNat_ofNat_lt ms.size (by omega)
    rw [evalGroup2LUGo_eq wMidP loVals hw h32.2.1 (USize.ofNat loVals.size) rfl h32.2.2 ms h32.1
        _ _ _ _ _ _ _ _ _ _ rfl, hsz,
      USize.toNat_zero, evalGroup2L, sumArrU_eq,
      show U6.mk 0 0 0 0 0 0 = U6.zero from rfl, fin_zero, zero_add]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    have hj : j < ms.size := by simpa using hj2
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some, Array.getElem_toList]
  · rw [evalGroup2LGo_eq wMidP loVals hw ms _ 0 0 0 0 0 0 0 rfl,
      evalGroup2L, sumArrU_eq, List.drop_zero, show U6.mk 0 0 0 0 0 0 = U6.zero from rfl, fin_zero, zero_add]

/-- Shift every column index `cw` of a `GK` by `+1` (`twinOK true odd` guarantees `w + 1 < 2048`). -/
def shiftGKCols1 (g : GK) : GK := { g with cw := g.cw.map (· + 1) }

/-- Startup check that every column index referenced by `g`'s rows/groups is in-bounds of `g.cw`. -/
def gkColsInBounds (g : GK) : Bool :=
  g.rows.all (fun r => decide (r.2.2.2 ≤ g.gh.size)) &&
    (List.range g.gh.size).all fun h => decide (g.go.getD (h + 1) 0 ≤ g.cw.size)

/-- Evaluate a `GK` given precomputed `loVals` (inlines `evalGroup2LFast` over packed `Array ℕ`). -/
@[specialize] def evalGK2LWithLoVals (g : GK) (plan : GK2L) (fa xhi yhi : ℕ → FE2)
    (wMidP loVals : Array GatherFactor) : FE2 :=
  if hw : 512 ≤ wMidP.size then
    sumArrU g.rows fun r => m2U (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l)))
      (sumU (fun h => m2U (yhi (g.gh.getD h 0)) (evalGroup2LFast wMidP loVals hw (plan.grpMid.getD h #[])))
        r.2.2.1 r.2.2.2)
  else
    sumArrU g.rows fun r => m2U (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l)))
      (sumU (fun h => m2U (yhi (g.gh.getD h 0)) (evalGroup2L wMidP loVals (plan.grpMid.getD h #[])))
        r.2.2.1 r.2.2.2)

/-- Evaluate a `GK` with `l = 11` using a 2-level `(7+4) × (6+5)` plan and prebuilt `(wLo, wMidP)` tables
(inlines `Array.ofFn` directly so `evalLoPat` and `prepareGatherFactor` specialize with zero closure overhead). -/
@[specialize] def evalGK2LWithTables (g : GK) (plan : GK2L) (fa xhi yhi : ℕ → FE2)
    (wLo : Array FE2) (wMidP : Array GatherFactor) : FE2 :=
  let loVals := Array.ofFn (n := plan.loPats.size) fun i => prepareGatherFactor (evalLoPat wLo plan.loPats[i.1])
  evalGK2LWithLoVals g plan fa xhi yhi wMidP loVals

/-- Tail-recursive `loVals` builder without `Array.ofFn` closure / `Fin` boxing. -/
def buildLoValsGo (wLo : @& Array FE2) (pats : @& Array LoPat2L) (i : ℕ) (acc : Array GatherFactor) :
    Array GatherFactor :=
  if h : i < pats.size then
    buildLoValsGo wLo pats (i + 1) (acc.push (evalLoPatGF wLo pats[i]))
  else acc
termination_by pats.size - i

private theorem buildLoValsGo_eq (wLo : Array FE2) (pats : Array LoPat2L) :
    ∀ (d i : ℕ) (acc : Array GatherFactor), pats.size - i = d → i ≤ pats.size →
      (buildLoValsGo wLo pats i acc).toList =
        acc.toList ++ ((List.range' i (pats.size - i)).map fun j =>
          prepareGatherFactor (evalLoPat wLo (pats.getD j default)))
  | 0, i, acc, hd, hi => by
    rw [buildLoValsGo, dite_eq_right (by omega), hd, List.range'_zero]
    simp
  | d + 1, i, acc, hd, hi => by
    have hlt : i < pats.size := by omega
    have hget : pats[i] = pats.getD i default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [buildLoValsGo, dite_eq_left hlt, buildLoValsGo_eq wLo pats d (i + 1) _ (by omega) (by omega),
      show pats.size - i = (pats.size - (i + 1)) + 1 by omega, List.range'_succ, evalLoPatGF_eq, hget]
    simp [Array.toList_push, List.append_assoc]

private def buildLoValsUGo (wLo : @& Array FE2) (pats : @& Array LoPat2L) (i rem : USize)
    (hrem : i.toNat + rem.toNat ≤ pats.size) (hP : pats.size < 1073741824)
    (acc : Array GatherFactor) : Array GatherFactor :=
  if h0r : rem == 0 then acc
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    let p := pats.uget i (by omega)
    buildLoValsUGo wLo pats (i + 1) (rem - 1) (by omega) hP (acc.push (evalLoPatGF wLo p))
termination_by rem.toNat

private theorem buildLoValsUGo_eq (wLo : Array FE2) (pats : Array LoPat2L) (hP : pats.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat = pats.size) (acc : Array GatherFactor), rem.toNat = d →
      buildLoValsUGo wLo pats i rem (by omega) hP acc = buildLoValsGo wLo pats i.toNat acc := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem acc hd
    rw [buildLoValsUGo, buildLoValsGo]
    by_cases h0r : (rem == 0) = true
    · have hrz : rem.toNat = 0 := by rw [beq_iff_eq.mp h0r, USize.toNat_zero]
      rw [dite_eq_left h0r, dite_eq_right (by omega)]
    · have hrem1 : 1 ≤ rem.toNat := by
        by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
      have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
      have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
      rw [dite_eq_right h0r, dite_eq_left (show i.toNat < pats.size by omega)]
      dsimp only [Array.uget]
      rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ rfl, hi1]

/-- Direct pre-allocated `loVals` builder (replaces `Array.ofFn`). -/
@[inline] def buildLoVals (wLo : Array FE2) (pats : Array LoPat2L) : Array GatherFactor :=
  if hP : pats.size < 1073741824 then
    have hrem : (0 : USize).toNat + (USize.ofNat pats.size).toNat ≤ pats.size := by
      rw [USize.toNat_zero, usize_toNat_ofNat_lt pats.size (by omega), Nat.zero_add]
    buildLoValsUGo wLo pats 0 (USize.ofNat pats.size) hrem hP (Array.mkEmpty pats.size)
  else
    buildLoValsGo wLo pats 0 (Array.mkEmpty pats.size)

theorem buildLoVals_eq (wLo : Array FE2) (pats : Array LoPat2L) :
    buildLoVals wLo pats =
      Array.ofFn (n := pats.size) fun i => prepareGatherFactor (evalLoPat wLo pats[i.1]) := by
  have hU : buildLoVals wLo pats = buildLoValsGo wLo pats 0 (Array.mkEmpty pats.size) := by
    unfold buildLoVals
    split
    · rename_i hP
      have hsz : (USize.ofNat pats.size).toNat = pats.size := usize_toNat_ofNat_lt pats.size (by omega)
      rw [buildLoValsUGo_eq wLo pats hP pats.size 0 (USize.ofNat pats.size)
        (by rw [USize.toNat_zero, hsz, Nat.zero_add]) _ hsz, USize.toNat_zero]
    · rfl
  apply Array.ext'
  rw [hU, buildLoValsGo_eq wLo pats pats.size 0 _ (Nat.sub_zero pats.size) (Nat.zero_le _)]
  simp only [Nat.sub_zero, Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < pats.size := by simpa using h2
    simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append, List.getElem_map, List.getElem_range',
      Nat.zero_add, Nat.one_mul, List.getElem_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
      Option.getD_some]

/-- Tail-recursive `loVals` builder for `dst` reusing entries from `loValsSrc` without closures. -/
def buildLoValsReuseGo (wLo : @& Array FE2) (dst : @& Array LoPat2L) (rmap : @& Array ℕ)
    (loValsSrc : @& Array GatherFactor) (i : ℕ) (acc : Array GatherFactor) : Array GatherFactor :=
  if h : i < dst.size then
    let j := rmap.getD i loValsSrc.size
    let v := if h2 : j < loValsSrc.size then loValsSrc[j]
      else evalLoPatGF wLo dst[i]
    buildLoValsReuseGo wLo dst rmap loValsSrc (i + 1) (acc.push v)
  else acc
termination_by dst.size - i

private def buildLoValsReuseUGo (wLo : @& Array FE2) (dst : @& Array LoPat2L) (rmap : @& Array ℕ)
    (loValsSrc : @& Array GatherFactor) (i rem : USize) (hrem : i.toNat + rem.toNat ≤ dst.size)
    (hD : dst.size < 1073741824) (hDR : dst.size ≤ rmap.size) (hL : loValsSrc.size < 1073741824)
    (acc : Array GatherFactor) : Array GatherFactor :=
  if h0r : rem == 0 then acc
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    let j := rmap.uget i (by omega)
    let v :=
      if h2 : j < loValsSrc.size then
        have hjU : (USize.ofNat j).toNat < loValsSrc.size := by
          rw [usize_toNat_ofNat_lt j (by omega)]; exact h2
        loValsSrc.uget (USize.ofNat j) hjU
      else evalLoPatGF wLo (dst.uget i (by omega))
    buildLoValsReuseUGo wLo dst rmap loValsSrc (i + 1) (rem - 1) (by omega) hD hDR hL (acc.push v)
termination_by rem.toNat

private theorem buildLoValsReuseUGo_eq (wLo : Array FE2) (dst : Array LoPat2L) (rmap : Array ℕ)
    (loValsSrc : Array GatherFactor) (hD : dst.size < 1073741824) (hDR : dst.size ≤ rmap.size)
    (hL : loValsSrc.size < 1073741824) :
    ∀ (d : ℕ) (i rem : USize) (hrem : i.toNat + rem.toNat = dst.size) (acc : Array GatherFactor), rem.toNat = d →
      buildLoValsReuseUGo wLo dst rmap loValsSrc i rem (by omega) hD hDR hL acc =
        buildLoValsReuseGo wLo dst rmap loValsSrc i.toNat acc := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i rem hrem acc hd
    rw [buildLoValsReuseUGo, buildLoValsReuseGo]
    by_cases h0r : (rem == 0) = true
    · have hrz : rem.toNat = 0 := by rw [beq_iff_eq.mp h0r, USize.toNat_zero]
      rw [dite_eq_left h0r, dite_eq_right (by omega)]
    · have hrem1 : 1 ≤ rem.toNat := by
        by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
      have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
      have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
      rw [dite_eq_right h0r, dite_eq_left (show i.toNat < dst.size by omega)]
      dsimp only [Array.uget]
      have hrmap : rmap[i.toNat] = rmap.getD i.toNat loValsSrc.size := by
        have hi : i.toNat < rmap.size := by omega
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
      by_cases h2 : rmap[i.toNat] < loValsSrc.size
      · have h2d : rmap.getD i.toNat loValsSrc.size < loValsSrc.size := by rw [← hrmap]; exact h2
        rw [dite_eq_left h2, dite_eq_left h2d]
        have hjU : (USize.ofNat rmap[i.toNat]).toNat = rmap[i.toNat] := usize_toNat_ofNat_lt _ (by omega)
        simp only [hrmap] at hjU ⊢
        simp only [hjU]
        rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ rfl, hi1]
      · have h2d : ¬ rmap.getD i.toNat loValsSrc.size < loValsSrc.size := by rw [← hrmap]; exact h2
        rw [dite_eq_right h2, dite_eq_right h2d]
        rw [ih (rem - 1).toNat (by omega) (i + 1) (rem - 1) (by omega) _ rfl, hi1]

private theorem buildLoValsReuseGo_eq (wLo : Array FE2) (dst : Array LoPat2L) (rmap : Array ℕ)
    (loValsSrc : Array GatherFactor) :
    ∀ (d i : ℕ) (acc : Array GatherFactor), dst.size - i = d → i ≤ dst.size →
      (buildLoValsReuseGo wLo dst rmap loValsSrc i acc).toList =
        acc.toList ++ ((List.range' i (dst.size - i)).map fun k =>
          let j := rmap.getD k loValsSrc.size
          if h2 : j < loValsSrc.size then loValsSrc[j]
          else prepareGatherFactor (evalLoPat wLo (dst.getD k default)))
  | 0, i, acc, hd, hi => by
    rw [buildLoValsReuseGo, dite_eq_right (by omega), hd, List.range'_zero]
    simp
  | d + 1, i, acc, hd, hi => by
    have hlt : i < dst.size := by omega
    have hget : dst[i] = dst.getD i default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [buildLoValsReuseGo, dite_eq_left hlt, buildLoValsReuseGo_eq wLo dst rmap loValsSrc d (i + 1) _ (by omega) (by omega),
      show dst.size - i = (dst.size - (i + 1)) + 1 by omega, List.range'_succ, evalLoPatGF_eq, hget]
    simp [Array.toList_push, List.append_assoc]

/-- Build `loVals` for `dst` reusing already-computed entries from `loValsSrc` whenever `rmap[i] < src.size`. -/
@[inline] def buildLoValsReuse (wLo : Array FE2) (dst : Array LoPat2L) (rmap : Array ℕ)
    (loValsSrc : Array GatherFactor) : Array GatherFactor :=
  if hU : dst.size < 1073741824 ∧ dst.size ≤ rmap.size ∧ loValsSrc.size < 1073741824 then
    have hrem : (0 : USize).toNat + (USize.ofNat dst.size).toNat ≤ dst.size := by
      rw [USize.toNat_zero, usize_toNat_ofNat_lt dst.size (by omega), Nat.zero_add]
    buildLoValsReuseUGo wLo dst rmap loValsSrc 0 (USize.ofNat dst.size) hrem hU.1 hU.2.1 hU.2.2
      (Array.mkEmpty dst.size)
  else
    buildLoValsReuseGo wLo dst rmap loValsSrc 0 (Array.mkEmpty dst.size)

theorem buildLoValsReuse_eq (wLo : Array FE2) (src dst : Array LoPat2L) (rmap : Array ℕ)
    (hOk : reuseMapOk src dst rmap = true) :
    buildLoValsReuse wLo dst rmap
        (Array.ofFn (n := src.size) fun i => prepareGatherFactor (evalLoPat wLo src[i.1])) =
      Array.ofFn (n := dst.size) fun i => prepareGatherFactor (evalLoPat wLo dst[i.1]) := by
  have hU : buildLoValsReuse wLo dst rmap
        (Array.ofFn (n := src.size) fun i => prepareGatherFactor (evalLoPat wLo src[i.1])) =
      buildLoValsReuseGo wLo dst rmap
        (Array.ofFn (n := src.size) fun i => prepareGatherFactor (evalLoPat wLo src[i.1]))
        0 (Array.mkEmpty dst.size) := by
    unfold buildLoValsReuse
    split
    · rename_i hU
      have hsz : (USize.ofNat dst.size).toNat = dst.size := usize_toNat_ofNat_lt dst.size (by omega)
      rw [buildLoValsReuseUGo_eq wLo dst rmap _ hU.1 hU.2.1 hU.2.2 dst.size 0 (USize.ofNat dst.size)
        (by rw [USize.toNat_zero, hsz, Nat.zero_add]) _ hsz, USize.toNat_zero]
    · rfl
  have hloop : buildLoValsReuse wLo dst rmap
      (Array.ofFn (n := src.size) fun i => prepareGatherFactor (evalLoPat wLo src[i.1])) =
      Array.ofFn (n := dst.size) fun i =>
        let loValsSrc := Array.ofFn (n := src.size) fun i => prepareGatherFactor (evalLoPat wLo src[i.1])
        let j := rmap.getD i.1 loValsSrc.size
        if h : j < loValsSrc.size then loValsSrc[j]
        else prepareGatherFactor (evalLoPat wLo dst[i.1]) := by
    apply Array.ext'
    rw [hU, buildLoValsReuseGo_eq _ _ _ _ dst.size 0 _ (Nat.sub_zero dst.size) (Nat.zero_le _)]
    simp only [Nat.sub_zero, Array.toList_ofFn]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < dst.size := by simpa using h2
      simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append, List.getElem_map, List.getElem_range',
        Nat.zero_add, Nat.one_mul, List.getElem_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
        Option.getD_some]
  rw [hloop]
  simp only [reuseMapOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hOk
  obtain ⟨_, hall⟩ := hOk
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have hi : i < dst.size := by simpa using hi2
    simp only [Array.getElem_ofFn, Array.size_ofFn]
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
  have hwMid_sz : 512 ≤ (mkWMidP xmid4 ymid5).size := by simp [mkWMidP]
  rw [dite_eq_left hwMid_sz]
  simp only [evalGroup2LFast_eq]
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

private def mkTwinLowOddGo (b0P b1P : PreparedField) (ly : Array FE2) (w : ℕ)
    (acc : Array FE2) : Array FE2 :=
  if w < 2048 then
    let v := m2Prepared b0P (ly.getD w 0) + KT.mX (m2Prepared b1P (ly.getD (w + 1) 0))
    mkTwinLowOddGo b0P b1P ly (w + 1) (acc.push v)
  else acc
termination_by 2048 - w

private theorem mkTwinLowOddGo_eq (b0 : FE2) (ly : Array FE2) :
    ∀ (d w : ℕ) (acc : Array FE2), 2048 - w = d → w ≤ 2048 →
      (mkTwinLowOddGo (prepareField b0) (prepareField (1 + b0)) ly w acc).toList =
        acc.toList ++ ((List.range' w (2048 - w)).map fun j =>
          twinLow true b0 (fun k => ly.getD k 0) j)
  | 0, w, acc, hd, hle => by
    rw [mkTwinLowOddGo, ite_eq_right (by omega), hd, List.range'_zero]; simp
  | d + 1, w, acc, hd, hle => by
    have hlt : w < 2048 := by omega
    rw [mkTwinLowOddGo, ite_eq_left hlt, mkTwinLowOddGo_eq b0 ly d (w + 1) _ (by omega) (by omega),
      show 2048 - w = (2048 - (w + 1)) + 1 by omega, List.range'_succ]
    simp only [Array.toList_push, List.map_cons, List.append_assoc, List.singleton_append]
    exact congrArg (acc.toList ++ · :: _) (by simp [twinLow, m2Prepared_eq, m2B_eq, KT.m2_eq, mulE_eq])

private theorem mkTwinLowOdd_eq (b0 : FE2) (ly : Array FE2) :
    mkTwinLowOddGo (prepareField b0) (prepareField (1 + b0)) ly 0 (Array.mkEmpty 2048) =
      Array.ofFn (fun i : Fin 2048 => twinLow true b0 (fun j => ly.getD j 0) i) := by
  apply Array.ext'
  rw [mkTwinLowOddGo_eq b0 ly 2048 0 _ rfl (by omega)]
  simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append, Nat.sub_zero, Array.toList_ofFn]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range', List.length_ofFn]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, List.getElem_ofFn]

/-- `evalTwinShared` reusing caller-computed `low` table for `odd = true` (zero closure / `Array.ofFn`). -/
@[specialize] def evalTwinSharedWithLow (g : GK) (fa : ℕ → FE2) (b m : List FE2)
    (lx hx hy low : Array FE2) : FE2 :=
  g.valWUnit fa (cubeAt (m.take 11) lx) (cubeAt (m.drop 11) hx)
    (fun w => low.getD w 0) (cubeAt (b.tail.drop 11) hy)

/-- `evalTwinSharedWithLow` reusing caller-prepared `xp` and `yp` (`Pure4` + `Leaf4` share `twinOddXP`/`twinOddYP`). -/
@[specialize] def evalTwinSharedWithLowXY (g : GK) (fa : ℕ → FE2) (b m : List FE2)
    (lx hx hy low : Array FE2) (xp yp : Array GatherFactor) : FE2 :=
  g.valWUnitWithXY fa (cubeAt (m.take 11) lx) (cubeAt (m.drop 11) hx)
    (fun w => low.getD w 0) (cubeAt (b.tail.drop 11) hy) xp yp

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
  twinLowOdd : Array FE2
  twinOddXP : Array GatherFactor
  twinOddYP : Array GatherFactor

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
  let b0 := b.headD 0
  let twinLowOdd := mkTwinLowOddGo (prepareField b0) (prepareField (1 + b0)) st.lo 0 (Array.mkEmpty 2048)
  let twinOddXP := prepareGather 2048 (cubeAt (m.take 11) sm.lo)
  let twinOddYP := prepareGather 2048 (fun w => twinLowOdd.getD w 0)
  { m, b, sm, st, sb,
    wLoPlain := mkWLo xlp bLo6,
    wMidPPlain := mkWMidP mMid4 bMid5,
    wLoEven := mkWLo xlp btLo6,
    wMidPEven := mkWMidP mMid4 btMid5,
    twinLowOdd,
    twinOddXP,
    twinOddYP }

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
  evalTwinSharedWithLowXY odd fa ctx.b ctx.m ctx.sm.lo ctx.sm.hi ctx.st.hi ctx.twinLowOdd
    ctx.twinOddXP ctx.twinOddYP +
  (dgs.map fun g => g.val fa ctx.m ctx.b ctx.sm.hi ctx.sb.hi).sum

/-- **Shared-context 2-level evaluator with `evalTwinSharedWithLow` for small `Odd`, caller-supplied `loValsPlain`,
`loValsEven`, and `PTTabs`** (enables cross-circuit `Plain` + `Even` `loVals` reuse inside `phiFastInner4Pair*`). -/
@[specialize] def evalPaired2LFaCtxSharedWithLoBothTabs (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK)
    (dgs : List DiagGroup) (fa : ℕ → FE2) (ctx : Paired2LFaCtx) (tabs : PTTabs)
    (loValsPlain loValsEven : Array GatherFactor) : FE2 :=
  let xhi := cubeAt (ctx.m.drop 11) ctx.sm.hi
  let yhiB := cubeAt (ctx.b.drop 11) ctx.sb.hi
  let yhiT := cubeAt (ctx.b.tail.drop 11) ctx.st.hi
  plainNoGK.evalW8With ctx.m ctx.b fa (fun x => ctx.sm.atI ctx.m x) (fun c => ctx.st.atI ctx.b.tail c)
    (fun y => ctx.sb.atI ctx.b y) tabs ctx.sb.lo ctx.sm.hi ctx.sb.hi +
  evalGK2LWithLoVals plainGK plainPlan fa xhi yhiB ctx.wMidPPlain loValsPlain +
  mulE (twT ctx.b) (evalGK2LWithLoVals even evenPlan fa xhi yhiT ctx.wMidPEven loValsEven) +
  evalTwinSharedWithLowXY odd fa ctx.b ctx.m ctx.sm.lo ctx.sm.hi ctx.st.hi ctx.twinLowOdd
    ctx.twinOddXP ctx.twinOddYP +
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

/-- **Combined 2-level `fa`-weighted evaluator reusing precomputed `PTKs`** (`phiFast*G`). -/
def evalPaired2LFaSharedWithKs (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK)
    (dgs : List DiagGroup) (ks : PTKs) (fa : ℕ → FE2) (rxy : List FE2) : FE2 :=
  let ctx := mkPaired2LFaCtx rxy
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
  rw [hW, show evalTwinSharedWithLowXY odd fa (rxy.drop 20) (rxy.take 20)
      (mkSEqF (rxy.take 20)).lo (mkSEqF (rxy.take 20)).hi (mkSEqF (rxy.drop 20).tail).hi
      (mkTwinLowOddGo (prepareField ((rxy.drop 20).headD 0)) (prepareField (1 + (rxy.drop 20).headD 0))
        (mkSEqF (rxy.drop 20).tail).lo 0 (Array.mkEmpty 2048))
      (prepareGather 2048 (cubeAt ((rxy.take 20).take 11) (mkSEqF (rxy.take 20)).lo))
      (prepareGather 2048 (fun w =>
        (mkTwinLowOddGo (prepareField ((rxy.drop 20).headD 0)) (prepareField (1 + (rxy.drop 20).headD 0))
          (mkSEqF (rxy.drop 20).tail).lo 0 (Array.mkEmpty 2048)).getD w 0)) =
      evalTwinShared true odd fa (rxy.drop 20) (rxy.take 20) (mkSEqF (rxy.take 20)).lo
        (mkSEqF (rxy.take 20)).hi (mkSEqF (rxy.drop 20).tail).lo (mkSEqF (rxy.drop 20).tail).hi by
      unfold evalTwinSharedWithLowXY evalTwinShared GK.valWUnit; rw [mkTwinLowOdd_eq]]

theorem evalPaired2LFaCtxSharedWithLoBothTabs_eq (plainNoGK : PT) (plainGK : GK) (plainPlan : GK2L)
    (even : GK) (evenPlan : GK2L) (odd : GK) (dgs : List DiagGroup) (fa : ℕ → FE2)
    (ctx : Paired2LFaCtx) (tabs : PTTabs) (loValsPlain : Array GatherFactor) :
    evalPaired2LFaCtxSharedWithLoBothTabs plainNoGK plainGK plainPlan even evenPlan odd dgs fa ctx tabs
        loValsPlain (Array.ofFn (n := evenPlan.loPats.size) fun i =>
          prepareGatherFactor (evalLoPat ctx.wLoEven evenPlan.loPats[i.1])) =
      evalPaired2LFaCtxSharedWithLoTabs plainNoGK plainGK plainPlan even evenPlan odd dgs fa ctx tabs
        loValsPlain := rfl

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

theorem evalPaired2LFaSharedWithKs_eq_sum (P : PT) (plainPlan : GK2L) (even : GK) (evenPlan : GK2L)
    (odd : GK) (dgs : List DiagGroup) (ks : PTKs) (fa : ℕ → FE2) (rxy : List FE2)
    (hlen : rxy.length = 41)
    (hPok : P.okB = true) (hPgk : P.gk.size = 1) (hPgl : (P.gk.getD 0 default).l = 11)
    (hP2L : gk2lOk (P.gk.getD 0 default) plainPlan = true)
    (hEvOk : twinOK false even = true) (hEv2L : gk2lOk even evenPlan = true)
    (hOdOk : twinOK true odd = true)
    (hDg : ∀ g ∈ dgs, g.log ≤ 20) :
    evalPaired2LFaSharedWithKs { P with gk := #[] } (P.gk.getD 0 default) plainPlan even evenPlan
        odd dgs ks fa rxy =
      (P.ents.map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
      ((even.ents.flatMap (expandTwins false)).map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
      ((odd.ents.flatMap (expandTwins true)).map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
      ((dgs.flatMap DiagGroup.ents).map (qv fa (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum := by
  unfold evalPaired2LFaSharedWithKs
  rw [evalPaired2LFaCtxSharedWithLoTabs_eq { P with gk := #[] } (pt_noGK_okB P hPok) ks
    (P.gk.getD 0 default) plainPlan even evenPlan odd dgs fa rxy hlen]
  exact evalPaired2LFaCtxShared_eq_sum P plainPlan even evenPlan odd dgs fa rxy
    hlen hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk hDg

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
