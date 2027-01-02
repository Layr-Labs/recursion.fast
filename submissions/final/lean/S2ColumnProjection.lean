import PackedBundle0353
import CompactProjection
import SparseProjection
import PackedBundle0301
import PrivateFront

/-! ## S2ColumnProjection: Exact 2-layer `S2` (`C0 = 31`, `f = 32`, `10` folding challenges, `d1 = 354`)
projection onto the 169 unchanged `J` pages (`SparsePages.rank < 169`, `346,112 E2` = `10,816` half-tiles of `32 E2`).
ZERO changes to `SparsePages`, `SparsePack000..023`, `CompactProjection`, or `Unified*`! -/
namespace Packed674.S2.Projection2L
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced Lvm6.Tower32 Lvm6.Subfield32.Fast
open LeanVM.Parameters LeanVM.Protocol.Whir BEEP Machine Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def numCols : Nat := 31
def numBands : Nat := 349
def livePages : Nat := 169
def liveHalfTiles : Nat := 10816   -- 169 * 64
def totalSlots : Nat := 357376     -- 32 * 32 * 349

theorem rank_unrank : ∀ i : Fin 256,
    SparsePages.rank i.val < 256 ∧ SparsePages.unrank i.val < 256 ∧
    SparsePages.unrank (SparsePages.rank i.val) = i.val ∧
    SparsePages.rank (SparsePages.unrank i.val) = i.val := by
  decide +kernel

def live2L (i : Nat) : Prop := SparsePages.rank (i / 8192) < livePages
instance (i : Nat) : Decidable (live2L i) := by unfold live2L; infer_instance

def usedSlot (idx : Nat) : Prop :=
  idx % 32 < numCols ∧ numCols * (idx / 1024) + idx % 32 < liveHalfTiles
instance (idx : Nat) : Decidable (usedSlot idx) := by unfold usedSlot; infer_instance

def halfTile (i : Nat) : Nat :=
  64 * SparsePages.rank (i / 8192) + (i % 8192) / 128

def toSlot (i : Nat) : Nat :=
  let h := halfTile i
  h % numCols + 32 * ((i % 128) / 4) + 1024 * (h / numCols)

def fromSlot (idx a : Nat) : Nat :=
  let h := numCols * (idx / 1024) + idx % 32
  8192 * SparsePages.unrank (h / 64) + 128 * (h % 64) + 4 * ((idx / 32) % 32) + a

theorem toSlot_spec {i : Nat} (hi : i < 2^21) (hl : live2L i) :
    toSlot i < totalSlots ∧ usedSlot (toSlot i) ∧ fromSlot (toSlot i) (i % 4) = i := by
  have hp : i / 8192 < 256 := by omega
  have hr : SparsePages.rank (i / 8192) < 169 := hl
  have hru := (rank_unrank ⟨i / 8192, hp⟩).2.2.1
  change SparsePages.unrank (SparsePages.rank (i / 8192)) = i / 8192 at hru
  have hh : halfTile i < 10816 := by unfold halfTile; omega
  have hdiv : halfTile i / 31 < 349 := by omega
  have hmod : halfTile i % 31 < 31 := Nat.mod_lt _ (by decide)
  have hl1 : (i % 128) / 4 < 32 := by omega
  have hs_mod32 : toSlot i % 32 = halfTile i % 31 := by
    unfold toSlot numCols; dsimp only; omega
  have hs_div1024 : toSlot i / 1024 = halfTile i / 31 := by
    unfold toSlot numCols; dsimp only; omega
  have hs_l1 : (toSlot i / 32) % 32 = (i % 128) / 4 := by
    unfold toSlot numCols; dsimp only; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold toSlot totalSlots numCols; dsimp only; omega
  · unfold usedSlot numCols liveHalfTiles
    rw [hs_mod32, hs_div1024]
    exact ⟨hmod, by omega⟩
  · unfold fromSlot numCols; dsimp only
    rw [hs_mod32, hs_div1024, hs_l1]
    have hre : 31 * (halfTile i / 31) + halfTile i % 31 = halfTile i := by omega
    rw [hre]
    have h64 : halfTile i / 64 = SparsePages.rank (i / 8192) := by unfold halfTile; omega
    have hm64 : halfTile i % 64 = (i % 8192) / 128 := by unfold halfTile; omega
    rw [h64, hm64, hru]
    omega

theorem fromSlot_spec {idx a : Nat} (_hidx : idx < totalSlots) (hu : usedSlot idx) (ha : a < 4) :
    fromSlot idx a < 2^21 ∧ live2L (fromSlot idx a) ∧
    toSlot (fromSlot idx a) = idx ∧ fromSlot idx a % 4 = a := by
  have hc : idx % 32 < 31 := hu.1
  have hh : 31 * (idx / 1024) + idx % 32 < 10816 := hu.2
  have hr : (31 * (idx / 1024) + idx % 32) / 64 < 169 := by omega
  have hru := rank_unrank ⟨(31 * (idx / 1024) + idx % 32) / 64, by omega⟩
  have hp_lt : SparsePages.unrank ((31 * (idx / 1024) + idx % 32) / 64) < 256 := hru.2.1
  have hp_rk : SparsePages.rank (SparsePages.unrank ((31 * (idx / 1024) + idx % 32) / 64)) =
      (31 * (idx / 1024) + idx % 32) / 64 := hru.2.2.2
  set h := 31 * (idx / 1024) + idx % 32
  set u := SparsePages.unrank (h / 64)
  set rem := 128 * (h % 64) + 4 * ((idx / 32) % 32) + a
  have hrem : rem < 8192 := by omega
  have hfs : fromSlot idx a = 8192 * u + rem := by
    unfold fromSlot numCols; dsimp only [h, u, rem]; omega
  have hlt : fromSlot idx a < 2^21 := by rw [hfs]; omega
  have hdiv8192 : fromSlot idx a / 8192 = u := by rw [hfs]; omega
  have hmod8192_raw : fromSlot idx a % 8192 = rem := by rw [hfs]; omega
  have hmod8192 : (fromSlot idx a % 8192) / 128 = h % 64 := by rw [hmod8192_raw]; omega
  have hmod128 : (fromSlot idx a % 128) / 4 = (idx / 32) % 32 := by rw [hfs]; omega
  have hmod4 : fromSlot idx a % 4 = a := by rw [hfs]; omega
  refine ⟨hlt, ?_, ?_, hmod4⟩
  · unfold live2L livePages
    rw [hdiv8192]
    change SparsePages.rank u < 169
    rw [hp_rk]; exact hr
  · unfold toSlot halfTile numCols
    rw [hdiv8192, hmod8192, hmod128]
    have hpu : SparsePages.rank u = h / 64 := hp_rk
    rw [hpu]
    have hh' : 64 * (h / 64) + h % 64 = h := by omega
    rw [hh']
    have h1 : h % 31 = idx % 32 := by omega
    have h2 : h / 31 = idx / 1024 := by omega
    dsimp only
    rw [h1, h2]
    omega

/-! ## Executable 2-call `applyPages2L` & `fastProject2L` -/

def pageRow2L (p : Array FE2) (q : Nat) : Array FE2 :=
  Array.ofFn fun j : Fin 128 => p.getD (j.val + 128 * q) 0

def applyPages2L (r : Packed674.Compact.Result) (lo : List FE2) (p : Array FE2) : FE2 :=
  Packed674.Compact.weighted r.sp r.wire r.μ r.state
    ⟨cacheEq lo.tail, fun j => p.getD (j % 8192) 0⟩ lo

def lowPoint2L (odd : Bool) (ws : List FE2) : List FE2 :=
  [dualCoordinates.1, dualCoordinates.2.1] ++ ws.drop 5 ++ [if odd then 1 else 0]

def routedPages2L (odd : Bool) (ws : List FE2) (poly : Array FE2) (k : Nat) : Array FE2 :=
  let ls := (Tables.eqTable ((ws.take 5).map (twist k))).read
  let vals := poly.map (twist k)
  let delta := if odd then 1 else 0
  Array.ofFn fun j : Fin 8192 =>
    let r := SparsePages.rank (j.val / 32)
    if r < livePages then
      let h := 64 * r + 2 * (j.val % 32) + delta
      ls (h % numCols) * vals.getD (h / numCols) 0
    else 0

def fastProject2L (r : Packed674.Compact.Result) (eq : Equation) : FE2 :=
  let ws := eq.alphas.toList
  let lo0 := lowPoint2L false ws
  let lo1 := lowPoint2L true ws
  BEEP.sumFour (fun k => twist ((4 - k) % 4) (
    applyPages2L r (lo0.map (twist k)) (routedPages2L false ws eq.poly k) +
    applyPages2L r (lo1.map (twist k)) (routedPages2L true ws eq.poly k)))
    eq.lambda dualCoordinates.2.2

def projectExtra2L (e : Packed674.Columns14.Internal.Extra) (eq : Equation) : FE2 :=
  let ws := eq.alphas.toList
  let lo0 := lowPoint2L false ws
  let lo1 := lowPoint2L true ws
  BEEP.sumFour (fun k => Id.run do
    let l0 := lo0.map (twist k)
    let l1 := lo1.map (twist k)
    let p0 := routedPages2L false ws eq.poly k
    let p1 := routedPages2L true ws eq.poly k
    let limb := fun i =>
      eqAtFB l0 i * p0.getD (i / 256) 0 + eqAtFB l1 i * p1.getD (i / 256) 0
    let word := fun a =>
      let i := 2 * (393216 + a)
      limb i + FE2.ofK FK.x * limb (i + 1)
    let mut v : FE2 := 0
    for (a, c) in e.terms do
      v := v + c * (word a + Packed674.Columns14.Internal.yUnit * word (a + 1))
    for (i, c) in e.raw do
      v := v + c * limb i
    return twist ((4 - k) % 4) v) eq.lambda dualCoordinates.2.2

/-! ## Specification & Exact Equivalence Proofs -/

noncomputable section

theorem kernel_eq (xs : List FE2) (n : Nat) :
    kernel xs n = eqAtF (xs.map FE2.toE2) n := by
  induction xs generalizing n with
  | nil => simp [kernel_empty]
  | cons a xs ih =>
    rw [kernel_cons, List.map_cons, eqAtF, ih, sub_eq_add_neg, CharTwo.neg_eq]

def cubeWeight (cl : FClaim) (i : Nat) : E2 := cl.dec.1 (boolPt 21 i)

theorem front_range (cl : FClaim) (h : Ring.Claim.Mle 21 cl.dec) (ws : List FE2)
    (len : ws.length = 21) :
    (cl.f ws).toE2 = ∑ i ∈ range (2^21), cubeWeight cl i * kernel ws i := by
  rw [front_mle cl h _ len, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [cubeWeight, frontWord, Whir.boolPt_eq, bitV, lane_bit_test]

private theorem page_split2L (p : Array FE2) (j : Nat) :
    p.getD (j % 8192) 0 = ∑ q ∈ range 64, pageDot (bitsF q 6) (pageRow2L p q) j := by
  let k := j % 8192 / 128
  have hk : k < 64 := by unfold k; have := Nat.mod_lt j (by decide : 0 < 8192); omega
  have he (q : Nat) (hq : q < 64) :
      eqAtFB (bitsF q 6) (j / 128) = if k = q then 1 else 0 := by
    rw [eqAtFB_eq, eqAtF_mod (bitsF q 6) (j / 128), bitsF_length]
    have hmod : (j / 128) % 2^6 = k := by unfold k; omega
    rw [hmod]
    exact eqAtF_bitsF_lt hq hk (m := 6)
  simp only [pageDot]
  rw [sum_eq_single k]
  · rw [he _ hk, ite_eq_left rfl, one_mul]
    have h : j % 128 < (pageRow2L p k).size := by simp [pageRow2L, Nat.mod_lt _ (by decide : 0 < 128)]
    conv => rhs; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
    simp only [pageRow2L, Option.getD_some, Array.getElem_ofFn]
    rw [show j % 128 + 128 * k = j % 8192 by unfold k; omega]
  · intro q hq hn
    rw [he q (mem_range.mp hq), ite_eq_right (Ne.symm hn), zero_mul]
  · exact fun hn => absurd (mem_range.mpr hk) hn

theorem applyPages2L_eq (x : Hdr) (r : Packed674.Compact.Result) (lo : List FE2) (p : Array FE2)
    (hb : r.sp.1.point.length = 15) (ht : r.sp.2.point.length = 15) (hl : lo.length = 8) :
    applyPages2L r lo p = ∑ q ∈ range 64,
      dot7 (Grid.Compact.combineF r.sp r.wire r.μ x r.state).f lo (bitsF q 6) (pageRow2L p q).toList := by
  let rows := fun q => pageDot (bitsF q 6) (pageRow2L p q)
  unfold applyPages2L
  rw [cacheEq_eq]
  rw [show (fun j => p.getD (j % 8192) 0) = fun j => ∑ q ∈ range 64, rows q j from funext (page_split2L p)]
  exact (Packed674.Compact.weighted_fuses _ _ _ _ lo (eqAtFB lo.tail) rows).trans
    (sum_congr rfl fun q _ => Packed674.Compact.weighted_eq x _ _ _ _ lo _ _ hb ht hl (bitsF_length q 6))

theorem page_sum2L (f : List FE2 → FE2) (lo : List FE2) (p : Array FE2) :
    ∑ q ∈ range 64, dot7 f lo (bitsF q 6) (pageRow2L p q).toList =
    ∑ j ∈ range 8192, f (lo ++ bitsF j 13) * p.getD j 0 := by
  rw [show 8192 = 128 * 64 by decide, sum_range_mulW]
  refine sum_congr rfl fun q _ => ?_
  rw [dot7, sumR_eq_sum']
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [sparse_cube_bits, sparse_bits (j + 128 * q) 7 6,
    show (j + 128 * q) / 2^7 = q by omega,
    show (bitsF (j + 128 * q) 7 : List FE2) = bitsF j 7 from sparse_shift 7 j q, List.append_assoc]
  simp only [pageRow2L, List.getD_eq_getElem?_getD, Array.getElem?_toList,
    Array.getElem?_ofFn, dite_eq_left h, Option.getD_some]

theorem applyPages2L_sum (x : Hdr) (r : Packed674.Compact.Result) (lo : List FE2) (p : Array FE2)
    (hb : r.sp.1.point.length = 15) (ht : r.sp.2.point.length = 15) (hl : lo.length = 8) :
    applyPages2L r lo p =
      ∑ j ∈ range 8192, (r.claim x).f (lo ++ bitsF j 13) * p.getD j 0 :=
  (applyPages2L_eq x r lo p hb ht hl).trans (page_sum2L _ _ _)

theorem expanded_pages2L (x : Hdr) (r : Packed674.Compact.Result)
    (h : Ring.Claim.Mle 21 (r.claim x).dec) (lo : List FE2) (p : Array FE2)
    (hb : r.sp.1.point.length = 15) (ht : r.sp.2.point.length = 15) (hl : lo.length = 8) :
    (applyPages2L r lo p).toE2 =
      ∑ i ∈ range (2^21), cubeWeight (r.claim x) i * kernel lo i * (p.getD (i / 256) 0).toE2 := by
  rw [applyPages2L_sum x r lo p hb ht hl, ← coe_tE, map_sum]
  simp only [coe_tE, FE2.fe2_mul_eq,
    fun j => front_range _ h (lo ++ bitsF j 13) (by simp [hl, bitsF_length]),
    kernel_append, hl, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have b : i / 256 < 8192 := by omega
  have eq (j : Nat) (hj : j < 8192) :
      kernel (bitsF j 13) (i / 2^8) = if i / 256 = j then 1 else 0 := by
    rw [kernel_eq, ← toE2_eqAtF, eqAtF_bitsF_lt (m := 13) (w := i / 2^8) hj b]
    rw [show 2^8 = (256 : Nat) by decide]
    split <;> simp
  rw [sum_eq_single (i / 256)]
  · rw [eq _ b, ite_eq_left rfl, mul_one]
  · intro j hj ne
    rw [eq _ (mem_range.mp hj), ite_eq_right (Ne.symm ne), mul_zero, mul_zero, zero_mul]
  · exact fun hn => absurd (mem_range.mpr b) hn

theorem lowPoint2L_length (odd : Bool) (ws : List FE2) (len : ws.length = 10) :
    (lowPoint2L odd ws).length = 8 := by
  simp [lowPoint2L, len]

/-- Key algebraic identity: the 2-call `lo0/p0 + lo1/p1` sum on any limb `i < 2^21` equals
`dual(i%4) * kernel ws (toSlot i) * poly[toSlot i / 1024]` when `live2L i`, else `0`! -/
theorem pair_weight_at (ws : List FE2) (len : ws.length = 10) (poly : Array FE2) (k : Fin 4)
    (i : Nat) (hi : i < 2^21) :
    dualCoordinates.2.2.toE2 * (twists k).symm (
      kernel ((lowPoint2L false ws).map (twist k.val)) i * ((routedPages2L false ws poly k.val).getD (i / 256) 0).toE2 +
      kernel ((lowPoint2L true ws).map (twist k.val)) i * ((routedPages2L true ws poly k.val).getD (i / 256) 0).toE2) =
    if live2L i then
      dual ⟨i % 4, Nat.mod_lt _ (by decide)⟩ * kernel ws (toSlot i) * (poly.getD (toSlot i / 1024) 0).toE2
    else 0 := by
  have hb : i / 256 < 8192 := by omega
  have hlo0 : (lowPoint2L false ws).length = 8 := lowPoint2L_length false ws len
  have hlo1 : (lowPoint2L true ws).length = 8 := lowPoint2L_length true ws len
  rw [kernel_twist, kernel_twist]
  have hbit (odd : Bool) :
      kernel (lowPoint2L odd ws) i =
        kernel [dualCoordinates.1, dualCoordinates.2.1] (i % 4) *
        kernel (ws.drop 5) ((i % 128) / 4) *
        (if ((i / 128) % 2 == if odd then 1 else 0) then 1 else 0) := by
    unfold lowPoint2L
    rw [kernel_append, kernel_append]
    have hlen1 : ([dualCoordinates.1, dualCoordinates.2.1] : List FE2).length = 2 := rfl
    have hlen2 : (ws.drop 5).length = 5 := by simp [len]
    rw [List.length_append, hlen1, hlen2]
    have hm1 : kernel [dualCoordinates.1, dualCoordinates.2.1] i =
        kernel [dualCoordinates.1, dualCoordinates.2.1] (i % 4) := by
      rw [← kernel_mod _ i]; rfl
    have hm2 : kernel (ws.drop 5) (i / 4) = kernel (ws.drop 5) ((i % 128) / 4) := by
      rw [← kernel_mod _ (i / 4), hlen2]
      congr 1; omega
    rw [show (2 : Nat)^2 = 4 by decide, show (2 : Nat)^(2 + 5) = 128 by decide]
    rw [hm1, hm2]
    have hlast : kernel [if odd then (1 : FE2) else 0] (i / 128) =
        if ((i / 128) % 2 == if odd then 1 else 0) then 1 else 0 := by
      rw [kernel_cons, kernel_empty, mul_one]
      have hmod2 : (i / 128) % 2 = 0 ∨ (i / 128) % 2 = 1 := by omega
      rcases hmod2 with h | h <;> cases odd <;>
        simp [h, show (1 : FE2).toE2 = 1 from rfl, show (0 : FE2).toE2 = 0 from rfl]
    rw [hlast]
  have hrp (odd : Bool) :
      ((routedPages2L odd ws poly k.val).getD (i / 256) 0).toE2 =
        if live2L i then
          let h := 64 * SparsePages.rank (i / 8192) + 2 * ((i / 256) % 32) + (if odd then 1 else 0)
          twists k (kernel (ws.take 5) (h % numCols) * (poly.getD (h / numCols) 0).toE2)
        else 0 := by
    rw [Array.getD_eq_getD_getElem?, routedPages2L, Array.getElem?_ofFn, dite_eq_left hb, Option.getD_some]
    have hd32 : i / 256 / 32 = i / 8192 := by omega
    rw [hd32]
    unfold live2L
    by_cases hl : SparsePages.rank (i / 8192) < livePages
    · simp only [hl, ↓reduceIte, Tables.eqTable_eq, cacheEq_eq, eqAtFB_eq, FE2.fe2_mul_eq, toE2_eqAtF,
        ← kernel_eq, kernel_twist, map_mul]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getD_eq_getD_getElem?]
      cases poly[(64 * SparsePages.rank (i / 8192) + 2 * (i / 256 % 32) + if odd then 1 else 0) / numCols]? with
      | none => simp
      | some v => simp [twist_spec]
    · simp [hl]
  rw [hrp false, hrp true]
  by_cases hl : live2L i
  · simp only [hl, ite_true, ← map_mul, ← map_add, RingEquiv.symm_apply_apply]
    rw [hbit false, hbit true]
    have pair : dualCoordinates.2.2.toE2 * kernel [dualCoordinates.1, dualCoordinates.2.1] (i % 4) =
        dual ⟨i % 4, Nat.mod_lt _ (by decide)⟩ := by
      simpa only [kernel_eq] using dual_spec ⟨i % 4, Nat.mod_lt _ (by decide)⟩
    have hsplit : kernel ws (toSlot i) =
        kernel (ws.take 5) (halfTile i % numCols) * kernel (ws.drop 5) ((i % 128) / 4) := by
      have ha := kernel_append (ws.take 5) (ws.drop 5) (toSlot i)
      rw [List.take_append_drop, show (ws.take 5).length = 5 by simp [len]] at ha
      rw [ha]
      have h1 : toSlot i % 32 = halfTile i % numCols := by unfold toSlot numCols; dsimp only; omega
      have h2 : (toSlot i / 32) % 32 = (i % 128) / 4 := by unfold toSlot numCols; dsimp only; omega
      rw [← kernel_mod (ws.take 5) (toSlot i), show (ws.take 5).length = 5 by simp [len],
        show 2^5 = 32 by decide, h1,
        ← kernel_mod (ws.drop 5) (toSlot i / 32), show (ws.drop 5).length = 5 by simp [len],
        show 2^5 = 32 by decide, h2]
    have hband : toSlot i / 1024 = halfTile i / numCols := by unfold toSlot numCols; dsimp only; omega
    by_cases hp : (i / 128) % 2 = 0
    · have hht : 64 * SparsePages.rank (i / 8192) + 2 * (i / 256 % 32) + 0 = halfTile i := by
        unfold halfTile; omega
      simp only [Bool.false_eq_true, ↓reduceIte, hp, beq_self_eq_true,
        show ((0 : Nat) == 1) = false by decide, mul_one, mul_zero, zero_mul, add_zero, hht, hsplit, hband]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, pair]
      ring
    · have hp1 : (i / 128) % 2 = 1 := by omega
      have hht : 64 * SparsePages.rank (i / 8192) + 2 * (i / 256 % 32) + 1 = halfTile i := by
        unfold halfTile; omega
      simp only [Bool.false_eq_true, ↓reduceIte, hp1, beq_self_eq_true,
        show ((1 : Nat) == 0) = false by decide, mul_one, mul_zero, zero_mul, zero_add, hht, hsplit, hband]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, pair]
      ring
  · simp [hl]

/-- Canonical 2-layer `S2` dual-word witness on `Fin totalSlots × Fin 4`. -/
def dualWord2L (cl : FClaim) (idx : Fin totalSlots) (u : Fin 4) : E2 :=
  if usedSlot idx.val then cubeWeight cl (fromSlot idx.val u.val) else 0

def column2L (w : Fin totalSlots → Fin 4 → E2) (idx : Fin totalSlots) (k : Fin 4) : E2 :=
  ∑ u : Fin 4, dual u * (twists k).symm (w idx u)

def project2LSpec (cl : FClaim) (eq : Equation) : E2 :=
  ∑ idx : Fin totalSlots,
    (∑ k : Fin 4, eq.lambda.toE2 ^ k.val * column2L (dualWord2L cl) idx k) *
      (kernel eq.alphas.toList idx.val * (eq.poly.getD (idx.val / 1024) 0).toE2)

private theorem sum_range_mul4 (g : Nat → E2) (n : Nat) :
    ∑ k ∈ range (4 * n), g k = ∑ idx ∈ range n, ∑ u ∈ range 4, g (4 * idx + u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun idx => ∑ u ∈ range 4, g (4 * idx + u)) n]

/-- Exact sum bijection between `{i < 2^21 | live2L i}` and `{(idx, u) : Fin totalSlots × Fin 4 | usedSlot idx}`! -/
theorem sum_live_eq_sum_slots (f : Nat → E2) :
    (∑ i ∈ range (2^21), if live2L i then f i else 0) =
    ∑ idx : Fin totalSlots, ∑ u : Fin 4, if usedSlot idx.val then f (fromSlot idx.val u.val) else 0 := by
  have hR : (∑ idx : Fin totalSlots, ∑ u : Fin 4, if usedSlot idx.val then f (fromSlot idx.val u.val) else 0) =
      ∑ k ∈ range (4 * totalSlots), if usedSlot (k / 4) then f (fromSlot (k / 4) (k % 4)) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun idx => ∑ u : Fin 4, if usedSlot idx then f (fromSlot idx u.val) else 0) totalSlots]
    have h4 : ∀ idx, (∑ u : Fin 4, if usedSlot idx then f (fromSlot idx u.val) else 0) =
        ∑ u ∈ range 4, if usedSlot idx then f (fromSlot idx u) else 0 :=
      fun idx => Fin.sum_univ_eq_sum_range (fun u => if usedSlot idx then f (fromSlot idx u) else 0) 4
    simp_rw [h4]
    rw [sum_range_mul4 (fun k => if usedSlot (k / 4) then f (fromSlot (k / 4) (k % 4)) else 0) totalSlots]
    refine sum_congr rfl fun idx _ => sum_congr rfl fun u hu => ?_
    have hu' := mem_range.mp hu
    rw [show (4 * idx + u) / 4 = idx by omega, show (4 * idx + u) % 4 = u by omega]
  rw [hR]
  symm
  refine Finset.sum_bij_ne_zero
    (fun k _ _ => fromSlot (k / 4) (k % 4))
    (fun k hk hne => by
      have hk' := mem_range.mp hk
      have hu : usedSlot (k / 4) := Classical.byContradiction fun hn => hne (ite_eq_right hn)
      exact mem_range.mpr (fromSlot_spec (by omega) hu (Nat.mod_lt k (by decide))).1)
    (fun k1 hk1 hne1 k2 hk2 hne2 heq => by
      have hk1' := mem_range.mp hk1
      have hk2' := mem_range.mp hk2
      have hu1 : usedSlot (k1 / 4) := Classical.byContradiction fun hn => hne1 (ite_eq_right hn)
      have hu2 : usedSlot (k2 / 4) := Classical.byContradiction fun hn => hne2 (ite_eq_right hn)
      have hf1 := fromSlot_spec (by omega) hu1 (Nat.mod_lt k1 (by decide))
      have hf2 := fromSlot_spec (by omega) hu2 (Nat.mod_lt k2 (by decide))
      have hdiv : k1 / 4 = k2 / 4 := by rw [← hf1.2.2.1, ← hf2.2.2.1, heq]
      have hmod : k1 % 4 = k2 % 4 := by rw [← hf1.2.2.2, ← hf2.2.2.2, heq]
      omega)
    (fun i hi hne => by
      have hi' := mem_range.mp hi
      have hl : live2L i := Classical.byContradiction fun hn => hne (ite_eq_right hn)
      have hs := toSlot_spec hi' hl
      have hdiv : (4 * toSlot i + i % 4) / 4 = toSlot i := by omega
      have hmod : (4 * toSlot i + i % 4) % 4 = i % 4 := by omega
      refine ⟨4 * toSlot i + i % 4, mem_range.mpr (by omega), ?_, ?_⟩
      · rw [hdiv, hmod, ite_eq_left hs.2.1, hs.2.2]
        exact fun h0 => hne (by rw [ite_eq_left hl, h0])
      · rw [hdiv, hmod, hs.2.2])
    (fun k hk hne => by
      have hk' := mem_range.mp hk
      have hu : usedSlot (k / 4) := Classical.byContradiction fun hn => hne (ite_eq_right hn)
      have hf := fromSlot_spec (by omega) hu (Nat.mod_lt k (by decide))
      rw [ite_eq_left hu, ite_eq_left hf.2.1])

/-- Main exactness theorem: executable 2-call `fastProject2L r eq` equals `project2LSpec (r.claim x) eq`! -/
theorem fastProject2L_eq (x : Hdr) (r : Packed674.Compact.Result)
    (h : Ring.Claim.Mle 21 (r.claim x).dec) (eq : Equation)
    (len : eq.alphas.toList.length = 10)
    (hb : r.sp.1.point.length = 15) (ht : r.sp.2.point.length = 15) :
    (fastProject2L r eq).toE2 = project2LSpec (r.claim x) eq := by
  let ws := eq.alphas.toList
  have hsum_k (k : Fin 4) :
      dualCoordinates.2.2.toE2 * (twists k).symm (
        (applyPages2L r ((lowPoint2L false ws).map (twist k.val)) (routedPages2L false ws eq.poly k.val) +
         applyPages2L r ((lowPoint2L true ws).map (twist k.val)) (routedPages2L true ws eq.poly k.val)).toE2) =
      ∑ idx : Fin totalSlots, column2L (dualWord2L (r.claim x)) idx k *
        (kernel ws idx.val * (eq.poly.getD (idx.val / 1024) 0).toE2) := by
    rw [toE2_add',
      expanded_pages2L x r h _ _ hb ht (by simp [lowPoint2L_length false ws len]),
      expanded_pages2L x r h _ _ hb ht (by simp [lowPoint2L_length true ws len]),
      ← sum_add_distrib, map_sum, mul_sum]
    have hrew : ∀ i ∈ range (2^21),
        dualCoordinates.2.2.toE2 * (twists k).symm
          (cubeWeight (r.claim x) i * kernel ((lowPoint2L false ws).map (twist k.val)) i *
              ((routedPages2L false ws eq.poly k.val).getD (i / 256) 0).toE2 +
           cubeWeight (r.claim x) i * kernel ((lowPoint2L true ws).map (twist k.val)) i *
              ((routedPages2L true ws eq.poly k.val).getD (i / 256) 0).toE2) =
        if live2L i then
          dual ⟨i % 4, Nat.mod_lt _ (by decide)⟩ * (twists k).symm (cubeWeight (r.claim x) i) *
            (kernel ws (toSlot i) * (eq.poly.getD (toSlot i / 1024) 0).toE2)
        else 0 := by
      intro i hi
      have hi' := mem_range.mp hi
      have hfac : cubeWeight (r.claim x) i * kernel ((lowPoint2L false ws).map (twist k.val)) i *
            ((routedPages2L false ws eq.poly k.val).getD (i / 256) 0).toE2 +
          cubeWeight (r.claim x) i * kernel ((lowPoint2L true ws).map (twist k.val)) i *
            ((routedPages2L true ws eq.poly k.val).getD (i / 256) 0).toE2 =
          cubeWeight (r.claim x) i * (
            kernel ((lowPoint2L false ws).map (twist k.val)) i * ((routedPages2L false ws eq.poly k.val).getD (i / 256) 0).toE2 +
            kernel ((lowPoint2L true ws).map (twist k.val)) i * ((routedPages2L true ws eq.poly k.val).getD (i / 256) 0).toE2) := by
        ring
      rw [hfac, map_mul, mul_left_comm, pair_weight_at ws len eq.poly k i hi']
      split <;> [ring; simp]
    rw [sum_congr rfl hrew, sum_live_eq_sum_slots]
    refine sum_congr rfl fun idx _ => ?_
    rw [column2L, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : usedSlot idx.val
    · have hf := fromSlot_spec idx.isLt hu u.isLt
      have hmod : (⟨fromSlot idx.val u.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = u :=
        Fin.ext hf.2.2.2
      rw [ite_eq_left hu, dualWord2L, ite_eq_left hu, hf.2.2.1, hmod]
    · rw [ite_eq_right hu, dualWord2L, ite_eq_right hu, map_zero, mul_zero, zero_mul]
  unfold fastProject2L project2LSpec
  rw [sumFour_eq]
  have hterm (k : Fin 4) :
      eq.lambda.toE2 ^ k.val * (dualCoordinates.2.2.toE2 *
        (twist ((4 - k.val) % 4)
          (applyPages2L r ((lowPoint2L false ws).map (twist k.val)) (routedPages2L false ws eq.poly k.val) +
           applyPages2L r ((lowPoint2L true ws).map (twist k.val)) (routedPages2L true ws eq.poly k.val))).toE2) =
      ∑ idx : Fin totalSlots,
        (eq.lambda.toE2 ^ k.val * column2L (dualWord2L (r.claim x)) idx k) *
          (kernel ws idx.val * (eq.poly.getD (idx.val / 1024) 0).toE2) := by
    rw [twist_inverse k, hsum_k k, mul_sum]
    refine sum_congr rfl fun idx _ => ?_
    ring
  rw [sum_congr rfl (fun k _ => hterm k), sum_comm]
  refine sum_congr rfl fun idx _ => ?_
  rw [sum_mul]

end
end Packed674.S2.Projection2L
