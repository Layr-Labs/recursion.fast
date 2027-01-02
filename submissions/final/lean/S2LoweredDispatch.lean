import S2SpeedDispatch
import SpeedTwist
import SpeedBank
import SpeedRows
import Batteries.Tactic.OpenPrivate

/-! ## S2LoweredDispatch (v4): Turbo 2-layer `S2` verifier (`fastDispatch2L`)
1. `Tables.memo` + `rankTab2L` (`8.5x` fewer routed page evaluations: `65,536 -> 7,680` live `m2B`s).
2. Unboxed `USize` `rowLoop2L` with `Triple` (`74%` 2-term `pairDot`, `26%` 3-term `tripleDot`),
   `valsTriples` once per twist, `common6` & `tail1` pulled completely outside the 150-lane loop,
   ZERO `m2B`/lane, ZERO `% 31`/`/ 31`, ZERO closures!
3. Fused `messagePair2L` (`l0.tail = base6 ++ [0]`, `l1.tail = base6 ++ [1]` -> half of `a.page` is 0,
   single `tSum` 4-term dot + single `hSum` outer window -> `-65,024` `dotGFArr` iters).
4. Zero-exploiting `Carry` (`c0 = 0` reuses `b.msg`, skips `Strides.weights` & `g.digits`, skips zero
   `x0` slots `0,1` and zero `x1` `v1` / `sigAt` halves).
5. Fused `l0 + l1` `fastScalarPair2L` skipping dead `SparsePages` (`5024..7423` identically `0`). -/
namespace Packed674.S2.Verifier2L
open RecursionFast Lvm Lvm.T Lvm.Bip Lvm.E2V Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674 Packed674.Wire Packed674.Columns14.Internal
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
open Packed674.S2 Packed674.S2.Layer2L Packed674.S2.TrialReader2L Packed674.S2.Projection2L
open Packed674.S2.Prefix2L Packed674.Machine.Chain Finset
open private Packed674.Unified.Terminal.Grid.Tables.Carry.planeDot_eq
  Packed674.Unified.Terminal.Grid.Tables.orbitPair
  Packed674.Unified.Terminal.Grid.Tables.lanes_eq
  Packed674.Unified.Terminal.Grid.Tables.memo_eq
  Packed674.Unified.Terminal.Grid.Tables.blend
  Packed674.Unified.Terminal.Grid.Tables.blend_eq
  Packed674.Unified.Terminal.Grid.Tables.laneContract
  Packed674.Unified.Terminal.Grid.Tables.laneContract_eq from SparsePack023
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ### 0. Small Static Tables & Basic `twist` / `SparsePages.rank` Lemmas -/

private def rankTab2L : Array Nat :=
  Array.ofFn fun i : Fin 256 => SparsePages.rank i.val

private theorem rankTab2L_eq {p : Nat} (hp : p < 256) :
    rankTab2L.getD p 256 = SparsePages.rank p := by
  rw [rankTab2L, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hp, Option.getD_some]

private theorem rank_lt_94 {p : Nat} (hp : p < 94) : SparsePages.rank p = p := by
  simp only [SparsePages.rank, SparsePages.packed, hp, ↓reduceIte, show p < 157 by omega]

private theorem rank_96_157 : ∀ p : Fin 256, 96 ≤ p.val → p.val < 157 →
    SparsePages.rank p.val = p.val := by
  decide +kernel

private theorem rank_dead_157_232 : ∀ p : Fin 256, 157 ≤ p.val → p.val < 232 →
    ¬ SparsePages.rank p.val < livePages := by
  decide +kernel

private theorem twist32_zero : twist32 0 = 0 := by
  apply FE2.toE2_injective
  have h := BEEP.twist_spec ⟨1, by decide⟩ 0
  simp only [twist, Nat.repeat] at h
  rw [h, toE2_zero', map_zero]

private theorem twist32_one : twist32 1 = 1 := by
  apply FE2.toE2_injective
  have h := BEEP.twist_spec ⟨1, by decide⟩ 1
  simp only [twist, Nat.repeat] at h
  rw [h, toE2_one', map_one]

private theorem twist_zero (k : Nat) : twist k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [twist, Nat.repeat] at ih ⊢; rw [ih, twist32_zero]

private theorem twist_one (k : Nat) : twist k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [twist, Nat.repeat] at ih ⊢; rw [ih, twist32_one]

private theorem routedPageFn_eq (odd : Bool) (ws : List FE2) (poly : Array FE2) (k j : Nat)
    (hj : j < 8192) :
    (let ls := (eqTable ((ws.take 5).map (twist k))).read
     let vals := poly.map (twist k)
     let r := rankTab2L.getD (j / 32) 256
     if r < livePages then
       let h := 64 * r + 2 * (j % 32) + (if odd then 1 else 0)
       m2B (ls (h % numCols)) (vals.getD (h / numCols) 0)
     else 0) = (routedPages2L odd ws poly k).getD j 0 := by
  dsimp only
  rw [rankTab2L_eq (by omega)]
  conv_rhs => rw [routedPages2L, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left hj, Option.getD_some]
  simp only [m2B_mul]

private def routedPageFn (odd : Bool) (lsArr : Array FE2) (vals : Array FE2) (j : Nat) : FE2 :=
  if j < 3000 ∨ (3072 ≤ j ∧ j < 5024) then
    let h := 2 * j + (if odd then 1 else 0)
    m2B (lsArr.getD (h % numCols) 0) (vals.getD (h / numCols) 0)
  else
    let r := rankTab2L.getD (j / 32) 256
    if r < livePages then
      let h := 64 * r + 2 * (j % 32) + (if odd then 1 else 0)
      m2B (lsArr.getD (h % numCols) 0) (vals.getD (h / numCols) 0)
    else 0

private structure RoutedCache2L where
  stream : Array FE2
  sig : Array FE2
  plane : Array FE2
  odd : Bool
  lsArr : Array FE2
  vals : Array FE2

private def RoutedCache2L.read (c : RoutedCache2L) (j : Nat) : FE2 :=
  let i := j % 8192
  if 7424 ≤ i ∧ i < 7712 then c.stream.getD (i - 7424) 0
  else if 7936 ≤ i ∧ i < 8004 then c.sig.getD (i - 7936) 0
  else if 8128 ≤ i ∧ i < 8192 then c.plane.getD (i - 8128) 0
  else routedPageFn c.odd c.lsArr c.vals i

private def routedMemo2L (odd : Bool) (lsArr : Array FE2) (vals : Array FE2) : RoutedCache2L :=
  ⟨Array.ofFn fun i : Fin 288 => routedPageFn odd lsArr vals (7424 + i.val),
   Array.ofFn fun i : Fin 68 => routedPageFn odd lsArr vals (7936 + i.val),
   Array.ofFn fun i : Fin 64 => routedPageFn odd lsArr vals (8128 + i.val),
   odd, lsArr, vals⟩

private theorem routedPageFn_fast_eq (odd : Bool) (ws : List FE2) (poly : Array FE2) (k j : Nat)
    (lsArr : Array FE2) (hj : j < 8192)
    (hls : ∀ t < 31, lsArr.getD t 0 = (eqTable ((ws.take 5).map (twist k))).read t) :
    routedPageFn odd lsArr (poly.map (twist k)) j = (routedPages2L odd ws poly k).getD j 0 := by
  unfold routedPageFn
  by_cases hlin : j < 3000 ∨ (3072 ≤ j ∧ j < 5024)
  · rw [ite_eq_left hlin]
    have hr : SparsePages.rank (j / 32) = j / 32 := by
      rcases hlin with h1 | ⟨h2, h3⟩
      · exact rank_lt_94 (by omega)
      · exact rank_96_157 ⟨j / 32, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hlt : SparsePages.rank (j / 32) < livePages := by rw [hr]; unfold livePages; omega
    have hh : 64 * SparsePages.rank (j / 32) + 2 * (j % 32) + (if odd then 1 else 0) =
        2 * j + (if odd then 1 else 0) := by rw [hr]; omega
    dsimp only
    simp only [numCols]
    rw [hls _ (Nat.mod_lt _ (by decide))]
    conv_rhs => rw [routedPages2L, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      dite_eq_left hj, Option.getD_some]
    simp only [hlt, ↓reduceIte, hh, numCols, m2B_mul]
  · rw [ite_eq_right hlin]
    dsimp only
    rw [rankTab2L_eq (show j / 32 < 256 by omega)]
    conv_rhs => rw [routedPages2L, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      dite_eq_left hj, Option.getD_some]
    by_cases hlt : SparsePages.rank (j / 32) < livePages
    · simp only [hlt, ↓reduceIte, numCols, m2B_mul]
      rw [hls _ (Nat.mod_lt _ (by decide))]
    · simp only [hlt, ↓reduceIte]

private theorem routedMemo2L_eq (odd : Bool) (ws : List FE2) (poly : Array FE2) (k : Nat)
    (lsArr : Array FE2)
    (hls : ∀ t < 31, lsArr.getD t 0 = (eqTable ((ws.take 5).map (twist k))).read t) :
    (routedMemo2L odd lsArr (poly.map (FaceTwist.applyTwist k))).read =
      fun j => (routedPages2L odd ws poly k).getD (j % 8192) 0 := by
  funext j
  unfold routedMemo2L RoutedCache2L.read
  dsimp only
  have hmod : j % 8192 < 8192 := Nat.mod_lt j (by decide)
  rw [FaceTwist.applyTwist_eq]
  split_ifs with h1 h2 h3
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some,
      show 7424 + (j % 8192 - 7424) = j % 8192 by omega]
    exact routedPageFn_fast_eq odd ws poly k (j % 8192) lsArr hmod hls
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some,
      show 7936 + (j % 8192 - 7936) = j % 8192 by omega]
    exact routedPageFn_fast_eq odd ws poly k (j % 8192) lsArr hmod hls
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some,
      show 8128 + (j % 8192 - 8128) = j % 8192 by omega]
    exact routedPageFn_fast_eq odd ws poly k (j % 8192) lsArr hmod hls
  · exact routedPageFn_fast_eq odd ws poly k (j % 8192) lsArr hmod hls

private theorem routedPages2L_lt_3000 (odd : Bool) (ws : List FE2) (poly : Array FE2) (k j : Nat)
    (hj : j < 3000) :
    (routedPages2L odd ws poly k).getD (j % 8192) 0 =
      (eqTable ((ws.take 5).map (twist k))).read ((2 * j + if odd then 1 else 0) % 31) *
        (poly.map (twist k)).getD ((2 * j + if odd then 1 else 0) / 31) 0 := by
  have hj8 : j < 8192 := by omega
  rw [Nat.mod_eq_of_lt hj8, routedPages2L, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left hj8, Option.getD_some]
  have hr : SparsePages.rank (j / 32) = j / 32 := rank_lt_94 (by omega)
  simp only [hr, show j / 32 < livePages by unfold livePages; omega, ↓reduceIte, numCols]
  have hh : 64 * (j / 32) + 2 * (j % 32) + (if odd then 1 else 0) =
      2 * j + (if odd then 1 else 0) := by omega
  rw [hh]

private theorem routedPages2L_3072_5024 (odd : Bool) (ws : List FE2) (poly : Array FE2) (k j : Nat)
    (hlo : 3072 ≤ j) (hhi : j < 5024) :
    (routedPages2L odd ws poly k).getD (j % 8192) 0 =
      (eqTable ((ws.take 5).map (twist k))).read ((2 * j + if odd then 1 else 0) % 31) *
        (poly.map (twist k)).getD ((2 * j + if odd then 1 else 0) / 31) 0 := by
  have hj8 : j < 8192 := by omega
  rw [Nat.mod_eq_of_lt hj8, routedPages2L, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left hj8, Option.getD_some]
  have hr : SparsePages.rank (j / 32) = j / 32 :=
    rank_96_157 ⟨j / 32, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  simp only [hr, show j / 32 < livePages by unfold livePages; omega, ↓reduceIte, numCols]
  have hh : 64 * (j / 32) + 2 * (j % 32) + (if odd then 1 else 0) =
      2 * j + (if odd then 1 else 0) := by omega
  rw [hh]

private theorem routedPages2L_dead (odd : Bool) (ws : List FE2) (poly : Array FE2) (k j : Nat)
    (hlo : 5024 ≤ j) (hhi : j < 7424) :
    (routedPages2L odd ws poly k).getD (j % 8192) 0 = 0 := by
  have hj8 : j < 8192 := by omega
  rw [Nat.mod_eq_of_lt hj8, routedPages2L, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left hj8, Option.getD_some]
  have hr : ¬ SparsePages.rank (j / 32) < livePages :=
    rank_dead_157_232 ⟨j / 32, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  simp only [hr, ↓reduceIte]

/-! ### 1. Unboxed `Triple` / `pairDot` / `tripleDot` (from `SpeedLanes4` pattern) -/

private structure Triple2L where
  are : UInt64
  aim : UInt64
  amix : UInt64
  areversedRe : UInt64
  areversedIm : UInt64
  areversedMix : UInt64
  bre : UInt64
  bim : UInt64
  bmix : UInt64
  breversedRe : UInt64
  breversedIm : UInt64
  breversedMix : UInt64
  cre : UInt64
  cim : UInt64
  cmix : UInt64
  creversedRe : UInt64
  creversedIm : UInt64
  creversedMix : UInt64

@[inline] private def mkTriple2L (a b c : GatherFactor) : Triple2L :=
  ⟨a.re, a.im, a.mix, a.reversedRe, a.reversedIm, a.reversedMix,
   b.re, b.im, b.mix, b.reversedRe, b.reversedIm, b.reversedMix,
   c.re, c.im, c.mix, c.reversedRe, c.reversedIm, c.reversedMix⟩

private def triple0 : Triple2L := mkTriple2L gf0 gf0 gf0

@[inline] private def merge2L (a b c d : UInt64) : UInt64 :=
  ((a &&& 0x1111111111111111) ||| (b &&& 0x2222222222222222) |||
   (c &&& 0x4444444444444444) ||| (d &&& 0x8888888888888888))

private theorem merge2L_add (a b c d e f g h : UInt64) :
    merge2L (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) =
      merge2L a b c d ^^^ merge2L e f g h := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let m := fun (x : UInt64) (n : Nat) => x.toBitVec.getLsbD n
  have one : ∀ j : Fin 64,
    (m 0x2222222222222222 j.val = false ∧ m 0x4444444444444444 j.val = false ∧ m 0x8888888888888888 j.val = false) ∨
    (m 0x1111111111111111 j.val = false ∧ m 0x4444444444444444 j.val = false ∧ m 0x8888888888888888 j.val = false) ∨
    (m 0x1111111111111111 j.val = false ∧ m 0x2222222222222222 j.val = false ∧ m 0x8888888888888888 j.val = false) ∨
    (m 0x1111111111111111 j.val = false ∧ m 0x2222222222222222 j.val = false ∧ m 0x4444444444444444 j.val = false) := by decide +kernel
  simp only [merge2L, UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_xor,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  specialize one ⟨i, hi⟩
  dsimp only [m] at one
  have hdist (x y z : Bool) : ((x ^^ y) && z) = ((x && z) ^^ (y && z)) := by
    cases x <;> cases y <;> cases z <;> rfl
  rcases one with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
    simp only [h₁, h₂, h₃, Bool.and_false, Bool.or_false, Bool.false_or, Bool.false_xor, hdist]

@[inline] private def res0 (x y : UInt64) :=
  ((x &&& 0x1111111111111111) * (y &&& 0x1111111111111111)) ^^^
  ((x &&& 0x2222222222222222) * (y &&& 0x8888888888888888)) ^^^
  ((x &&& 0x4444444444444444) * (y &&& 0x4444444444444444)) ^^^
  ((x &&& 0x8888888888888888) * (y &&& 0x2222222222222222))

@[inline] private def res1 (x y : UInt64) :=
  ((x &&& 0x1111111111111111) * (y &&& 0x2222222222222222)) ^^^
  ((x &&& 0x2222222222222222) * (y &&& 0x1111111111111111)) ^^^
  ((x &&& 0x4444444444444444) * (y &&& 0x8888888888888888)) ^^^
  ((x &&& 0x8888888888888888) * (y &&& 0x4444444444444444))

@[inline] private def res2 (x y : UInt64) :=
  ((x &&& 0x1111111111111111) * (y &&& 0x4444444444444444)) ^^^
  ((x &&& 0x2222222222222222) * (y &&& 0x2222222222222222)) ^^^
  ((x &&& 0x4444444444444444) * (y &&& 0x1111111111111111)) ^^^
  ((x &&& 0x8888888888888888) * (y &&& 0x8888888888888888))

@[inline] private def res3 (x y : UInt64) :=
  ((x &&& 0x1111111111111111) * (y &&& 0x8888888888888888)) ^^^
  ((x &&& 0x2222222222222222) * (y &&& 0x4444444444444444)) ^^^
  ((x &&& 0x4444444444444444) * (y &&& 0x2222222222222222)) ^^^
  ((x &&& 0x8888888888888888) * (y &&& 0x1111111111111111))

@[inline] private def grpMul2 (a b c d : UInt64) :=
  merge2L
    (res0 a b ^^^ res0 c d)
    (res1 a b ^^^ res1 c d)
    (res2 a b ^^^ res2 c d)
    (res3 a b ^^^ res3 c d)

@[inline] private def grpMul3 (a b c d e f : UInt64) :=
  merge2L
    (res0 a b ^^^ res0 c d ^^^ res0 e f)
    (res1 a b ^^^ res1 c d ^^^ res1 e f)
    (res2 a b ^^^ res2 c d ^^^ res2 e f)
    (res3 a b ^^^ res3 c d ^^^ res3 e f)

@[inline] private def grpMul4 (a b c d e f g h : UInt64) :=
  merge2L
    (res0 a b ^^^ res0 c d ^^^ res0 e f ^^^ res0 g h)
    (res1 a b ^^^ res1 c d ^^^ res1 e f ^^^ res1 g h)
    (res2 a b ^^^ res2 c d ^^^ res2 e f ^^^ res2 g h)
    (res3 a b ^^^ res3 c d ^^^ res3 e f ^^^ res3 g h)

@[inline] private def quadDot2L (a0 a1 a2 a3 b0 b1 b2 b3 : @& GatherFactor) : FE2 :=
  U6.fin ⟨grpMul4 a0.re b0.re a1.re b1.re a2.re b2.re a3.re b3.re,
    grpMul4 a0.im b0.im a1.im b1.im a2.im b2.im a3.im b3.im,
    grpMul4 a0.mix b0.mix a1.mix b1.mix a2.mix b2.mix a3.mix b3.mix,
    grpMul4 a0.reversedRe b0.reversedRe a1.reversedRe b1.reversedRe a2.reversedRe b2.reversedRe a3.reversedRe b3.reversedRe,
    grpMul4 a0.reversedIm b0.reversedIm a1.reversedIm b1.reversedIm a2.reversedIm b2.reversedIm a3.reversedIm b3.reversedIm,
    grpMul4 a0.reversedMix b0.reversedMix a1.reversedMix b1.reversedMix a2.reversedMix b2.reversedMix a3.reversedMix b3.reversedMix⟩

@[inline] private def pairDot2L_ok (x y : @& Triple2L) : FE2 :=
  U6.fin ⟨grpMul2 x.are y.are x.bre y.bre,
    grpMul2 x.aim y.aim x.bim y.bim,
    grpMul2 x.amix y.amix x.bmix y.bmix,
    grpMul2 x.areversedRe y.areversedRe x.breversedRe y.breversedRe,
    grpMul2 x.areversedIm y.areversedIm x.breversedIm y.breversedIm,
    grpMul2 x.areversedMix y.areversedMix x.breversedMix y.breversedMix⟩

@[inline] private def tripleDot2L (x y : @& Triple2L) : FE2 :=
  U6.fin ⟨grpMul3 x.are y.are x.bre y.bre x.cre y.cre,
    grpMul3 x.aim y.aim x.bim y.bim x.cim y.cim,
    grpMul3 x.amix y.amix x.bmix y.bmix x.cmix y.cmix,
    grpMul3 x.areversedRe y.areversedRe x.breversedRe y.breversedRe x.creversedRe y.creversedRe,
    grpMul3 x.areversedIm y.areversedIm x.breversedIm y.breversedIm x.creversedIm y.creversedIm,
    grpMul3 x.areversedMix y.areversedMix x.breversedMix y.breversedMix x.creversedMix y.creversedMix⟩

private theorem merge2L_res_eq (x y : UInt64) :
    merge2L (res0 x y) (res1 x y) (res2 x y) (res3 x y) = bmul64 x y := rfl

private theorem grpMul2_eq (a b c d : UInt64) :
    grpMul2 a b c d = (bmul64 a b) ^^^ (bmul64 c d) := by
  simp only [grpMul2, merge2L_add, merge2L_res_eq]

private theorem grpMul3_eq (a b c d e f : UInt64) :
    grpMul3 a b c d e f = (bmul64 a b) ^^^ (bmul64 c d) ^^^ (bmul64 e f) := by
  simp only [grpMul3, merge2L_add, merge2L_res_eq]

private theorem grpMul4_eq (a b c d e f g h : UInt64) :
    grpMul4 a b c d e f g h =
      (bmul64 a b) ^^^ (bmul64 c d) ^^^ (bmul64 e f) ^^^ (bmul64 g h) := by
  simp only [grpMul4, merge2L_add, merge2L_res_eq]

private theorem quadDot2L_eq (x0 x1 x2 x3 y0 y1 y2 y3 : FE2) :
    quadDot2L (prepareGatherFactor x0) (prepareGatherFactor x1) (prepareGatherFactor x2) (prepareGatherFactor x3)
      (prepareGatherFactor y0) (prepareGatherFactor y1) (prepareGatherFactor y2) (prepareGatherFactor y3) =
      x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 := by
  have hgf (a0 a1 a2 a3 b0 b1 b2 b3 : GatherFactor) :
      quadDot2L a0 a1 a2 a3 b0 b1 b2 b3 =
        ((((multiplyGatherFactors a0 b0).add (multiplyGatherFactors a1 b1)).add
          (multiplyGatherFactors a2 b2)).add (multiplyGatherFactors a3 b3)).fin := by
    simp only [quadDot2L, grpMul4_eq]; rfl
  rw [hgf, fin_add, fin_add, fin_add, multiplyGatherFactors_eq, multiplyGatherFactors_eq,
    multiplyGatherFactors_eq, multiplyGatherFactors_eq, fin_m2U_eq, fin_m2U_eq, fin_m2U_eq, fin_m2U_eq]

private theorem pairDot2L_eq (x0 x1 y0 y1 : FE2) (cx cy : GatherFactor) :
    pairDot2L_ok (mkTriple2L (prepareGatherFactor x0) (prepareGatherFactor x1) cx)
      (mkTriple2L (prepareGatherFactor y0) (prepareGatherFactor y1) cy) =
      x0 * y0 + x1 * y1 := by
  have hgf (a0 a1 b0 b1 : GatherFactor) :
      pairDot2L_ok (mkTriple2L a0 a1 cx) (mkTriple2L b0 b1 cy) =
        ((multiplyGatherFactors a0 b0).add (multiplyGatherFactors a1 b1)).fin := by
    simp only [pairDot2L_ok, mkTriple2L, grpMul2_eq]
    rfl
  rw [hgf, fin_add, multiplyGatherFactors_eq, multiplyGatherFactors_eq, fin_m2U_eq, fin_m2U_eq]

private theorem tripleDot2L_eq (x0 x1 x2 y0 y1 y2 : FE2) :
    tripleDot2L (mkTriple2L (prepareGatherFactor x0) (prepareGatherFactor x1) (prepareGatherFactor x2))
      (mkTriple2L (prepareGatherFactor y0) (prepareGatherFactor y1) (prepareGatherFactor y2)) =
      x0 * y0 + x1 * y1 + x2 * y2 := by
  have hgf (a0 a1 a2 b0 b1 b2 : GatherFactor) :
      tripleDot2L (mkTriple2L a0 a1 a2) (mkTriple2L b0 b1 b2) =
        (((multiplyGatherFactors a0 b0).add (multiplyGatherFactors a1 b1)).add
          (multiplyGatherFactors a2 b2)).fin := by
    simp only [tripleDot2L, mkTriple2L, grpMul3_eq]
    rfl
  rw [hgf, fin_add, fin_add, multiplyGatherFactors_eq, multiplyGatherFactors_eq,
    multiplyGatherFactors_eq, fin_m2U_eq, fin_m2U_eq, fin_m2U_eq]

/-! ### 2. Exact `mod-31` Collapse with Pulled-Out `common6`, `Triple2L`, and Unboxed `rowLoop2L` -/

private def mod31Entry (w20 lsEven lsOdd : Array GatherFactor) (s : Nat) : FE2 × FE2 × FE2 :=
  let lsArr := if s % 2 = 0 then lsEven else lsOdd
  let base := s / 2
  let m1 := (32 - s) / 2
  let m2 := min 20 ((63 - s) / 2)
  (dotGFArr w20 lsArr 0 base m1,
   dotGFArr w20 lsArr m1 (base + m1) (m2 - m1),
   if m2 < 20 then dotGFArr w20 lsArr m2 (base + m2) (20 - m2) else 0)

private def mod31Table (w20 lsEven lsOdd : Array GatherFactor) : Array (FE2 × FE2 × FE2) :=
  Array.ofFn fun s : Fin 31 => mod31Entry w20 lsEven lsOdd s.val

private theorem mod31Entry_third_zero (w20 lsEven lsOdd : Array GatherFactor) {s : Nat} (hs : s ≤ 23) :
    (mod31Entry w20 lsEven lsOdd s).2.2 = 0 := by
  simp only [mod31Entry, show min 20 ((63 - s) / 2) = 20 by omega, lt_self_iff_false, ↓reduceIte]

private theorem mod31Entry_eq (u ls : Pages) (vals : Array FE2) (b s : Nat) (hs : s < 31) :
    let e := mod31Entry (prepareGather 20 u)
      (prepareGather 50 fun i => ls ((2 * i) % 31))
      (prepareGather 50 fun i => ls ((2 * i + 1) % 31)) s
    e.1 * vals.getD b 0 + e.2.1 * vals.getD (b + 1) 0 + e.2.2 * vals.getD (b + 2) 0 =
      ∑ m ∈ range 20, u m * (ls ((31 * b + s + 2 * m) % 31) * vals.getD ((31 * b + s + 2 * m) / 31) 0) := by
  dsimp only [mod31Entry]
  set base := s / 2
  set m1 := (32 - s) / 2
  set m2 := min 20 ((63 - s) / 2)
  have hdot (off len : Nat) (h1 : off + len ≤ 20) :
      dotGFArr (prepareGather 20 u)
        (if s % 2 = 0 then prepareGather 50 (fun i => ls ((2 * i) % 31))
         else prepareGather 50 (fun i => ls ((2 * i + 1) % 31)))
        off (base + off) len =
      ∑ i ∈ range len, u (off + i) * ls ((31 * b + s + 2 * (off + i)) % 31) := by
    by_cases hp : s % 2 = 0
    · simp only [hp, ↓reduceIte]
      rw [gather_sum _ _ _ _ _ _ _ h1 (by omega)]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      have harg : (2 * (base + off + i)) % 31 = (31 * b + s + 2 * (off + i)) % 31 := by omega
      rw [harg]
    · simp only [hp, ↓reduceIte]
      rw [gather_sum _ _ _ _ _ _ _ h1 (by omega)]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      have harg : (2 * (base + off + i) + 1) % 31 = (31 * b + s + 2 * (off + i)) % 31 := by omega
      rw [harg]
  have h0 : dotGFArr (prepareGather 20 u)
      (if s % 2 = 0 then prepareGather 50 (fun i => ls ((2 * i) % 31))
       else prepareGather 50 (fun i => ls ((2 * i + 1) % 31))) 0 base m1 =
      ∑ i ∈ range m1, u i * ls ((31 * b + s + 2 * i) % 31) := by
    simpa only [Nat.add_zero, Nat.zero_add] using hdot 0 m1 (by omega)
  have h1 : dotGFArr (prepareGather 20 u)
      (if s % 2 = 0 then prepareGather 50 (fun i => ls ((2 * i) % 31))
       else prepareGather 50 (fun i => ls ((2 * i + 1) % 31))) m1 (base + m1) (m2 - m1) =
      ∑ i ∈ range (m2 - m1), u (m1 + i) * ls ((31 * b + s + 2 * (m1 + i)) % 31) :=
    hdot m1 (m2 - m1) (by omega)
  have h2 : (if m2 < 20 then
      dotGFArr (prepareGather 20 u)
        (if s % 2 = 0 then prepareGather 50 (fun i => ls ((2 * i) % 31))
         else prepareGather 50 (fun i => ls ((2 * i + 1) % 31))) m2 (base + m2) (20 - m2)
      else 0) =
      ∑ i ∈ range (20 - m2), u (m2 + i) * ls ((31 * b + s + 2 * (m2 + i)) % 31) := by
    by_cases hlt : m2 < 20
    · simp only [hlt, ↓reduceIte]
      exact hdot m2 (20 - m2) (by omega)
    · have heq : 20 - m2 = 0 := by omega
      simp only [hlt, ↓reduceIte, heq, range_zero, sum_empty]
  rw [h0, h1, h2, sum_mul, sum_mul, sum_mul]
  have h20 : (20 : Nat) = m1 + (m2 - m1) + (20 - m2) := by omega
  conv_rhs => rw [h20, sum_range_add, sum_range_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hd : (31 * b + s + 2 * i) / 31 = b := by omega
    rw [hd, mul_assoc]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hd : (31 * b + s + 2 * (m1 + i)) / 31 = b + 1 := by omega
    rw [hd, mul_assoc]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hd : (31 * b + s + 2 * (m2 + i)) / 31 = b + 2 := by omega
    rw [show m1 + (m2 - m1) + i = m2 + i by omega, hd, mul_assoc]

private def mod31Entry16 (w20 lsEven lsOdd : Array GatherFactor) (s : Nat) :
    (FE2 × FE2 × FE2) × (FE2 × FE2) :=
  let lsArr := if s % 2 = 0 then lsEven else lsOdd
  let base := s / 2
  let m1 := (32 - s) / 2
  let m2 := min 20 ((63 - s) / 2)
  let e0 := dotGFArr w20 lsArr 0 base m1
  let q1a := dotGFArr w20 lsArr m1 (base + m1) (16 - m1)
  let q1b := if 16 < m2 then dotGFArr w20 lsArr 16 (base + 16) (m2 - 16) else 0
  let e2 := if m2 < 20 then dotGFArr w20 lsArr m2 (base + m2) (20 - m2) else 0
  ((e0, q1a + q1b, e2), (e0, q1a))

private def mod31Table16 (w20 lsEven lsOdd : Array GatherFactor) :
    Array (FE2 × FE2 × FE2) × Array (FE2 × FE2) :=
  let raw := Array.ofFn fun s : Fin 31 => mod31Entry16 w20 lsEven lsOdd s.val
  (raw.map Prod.fst, raw.map Prod.snd)

@[inline] private def e16Eval (e16 : Array (FE2 × FE2)) (vals : Array FE2) (h : Nat) : FE2 :=
  let p := e16.getD (h % 31) (0, 0)
  m2B p.1 (vals.getD (h / 31) 0) + m2B p.2 (vals.getD (h / 31 + 1) 0)

private theorem mod31Entry16_fst (u ls : Pages) (s : Nat) (hs : s < 31) :
    (mod31Entry16 (prepareGather 20 u)
      (prepareGather 50 fun i => ls ((2 * i) % 31))
      (prepareGather 50 fun i => ls ((2 * i + 1) % 31)) s).1 =
    mod31Entry (prepareGather 20 u)
      (prepareGather 50 fun i => ls ((2 * i) % 31))
      (prepareGather 50 fun i => ls ((2 * i + 1) % 31)) s := by
  unfold mod31Entry16 mod31Entry
  dsimp only
  set base := s / 2
  set m1 := (32 - s) / 2
  set m2 := min 20 ((63 - s) / 2)
  have hm1 : m1 ≤ 16 := by omega
  have hm2 : 16 ≤ m2 ∧ m2 ≤ 20 := by omega
  congr 1; congr 1
  by_cases hp : s % 2 = 0
  · simp only [hp, ↓reduceIte]
    by_cases h16 : 16 < m2
    · simp only [h16, ↓reduceIte]
      rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
        gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
        gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
        show m2 - m1 = (16 - m1) + (m2 - 16) by omega, sum_range_add]
      refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)
      rw [show m1 + (16 - m1 + i) = 16 + i by omega, show base + m1 + (16 - m1 + i) = base + 16 + i by omega]
    · have hm2e : m2 = 16 := by omega
      simp [hm2e]
  · simp only [hp, ↓reduceIte]
    by_cases h16 : 16 < m2
    · simp only [h16, ↓reduceIte]
      rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
        gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
        gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
        show m2 - m1 = (16 - m1) + (m2 - 16) by omega, sum_range_add]
      refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)
      rw [show m1 + (16 - m1 + i) = 16 + i by omega, show base + m1 + (16 - m1 + i) = base + 16 + i by omega]
    · have hm2e : m2 = 16 := by omega
      simp [hm2e]

private theorem mod31Table16_fst (u ls : Pages) :
    (mod31Table16 (prepareGather 20 u)
      (prepareGather 50 fun i => ls ((2 * i) % 31))
      (prepareGather 50 fun i => ls ((2 * i + 1) % 31))).1 =
    mod31Table (prepareGather 20 u)
      (prepareGather 50 fun i => ls ((2 * i) % 31))
      (prepareGather 50 fun i => ls ((2 * i + 1) % 31)) := by
  unfold mod31Table16 mod31Table
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map, Array.getElem_ofFn]
    exact mod31Entry16_fst u ls i (by simpa using hi2)

private theorem mod31Entry16_snd_eq (u ls : Pages) (vals : Array FE2) (b s : Nat) (hs : s < 31) :
    let e := (mod31Entry16 (prepareGather 20 u)
      (prepareGather 50 fun i => ls ((2 * i) % 31))
      (prepareGather 50 fun i => ls ((2 * i + 1) % 31)) s).2
    e.1 * vals.getD b 0 + e.2 * vals.getD (b + 1) 0 =
      ∑ m ∈ range 16, u m * (ls ((31 * b + s + 2 * m) % 31) * vals.getD ((31 * b + s + 2 * m) / 31) 0) := by
  dsimp only [mod31Entry16]
  set base := s / 2
  set m1 := (32 - s) / 2
  have hdot (off len : Nat) (h1 : off + len ≤ 16) :
      dotGFArr (prepareGather 20 u)
        (if s % 2 = 0 then prepareGather 50 (fun i => ls ((2 * i) % 31))
         else prepareGather 50 (fun i => ls ((2 * i + 1) % 31)))
        off (base + off) len =
      ∑ i ∈ range len, u (off + i) * ls ((31 * b + s + 2 * (off + i)) % 31) := by
    by_cases hp : s % 2 = 0
    · simp only [hp, ↓reduceIte]
      rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
      refine sum_congr rfl fun i _ => ?_
      rw [show (2 * (base + off + i)) % 31 = (31 * b + s + 2 * (off + i)) % 31 by omega]
    · simp only [hp, ↓reduceIte]
      rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
      refine sum_congr rfl fun i _ => ?_
      rw [show (2 * (base + off + i) + 1) % 31 = (31 * b + s + 2 * (off + i)) % 31 by omega]
  have h0 : dotGFArr (prepareGather 20 u)
      (if s % 2 = 0 then prepareGather 50 (fun i => ls ((2 * i) % 31))
       else prepareGather 50 (fun i => ls ((2 * i + 1) % 31))) 0 base m1 =
      ∑ i ∈ range m1, u i * ls ((31 * b + s + 2 * i) % 31) := by
    simpa only [Nat.add_zero, Nat.zero_add] using hdot 0 m1 (by omega)
  have h1 : dotGFArr (prepareGather 20 u)
      (if s % 2 = 0 then prepareGather 50 (fun i => ls ((2 * i) % 31))
       else prepareGather 50 (fun i => ls ((2 * i + 1) % 31))) m1 (base + m1) (16 - m1) =
      ∑ i ∈ range (16 - m1), u (m1 + i) * ls ((31 * b + s + 2 * (m1 + i)) % 31) :=
    hdot m1 (16 - m1) (by omega)
  rw [h0, h1, sum_mul, sum_mul]
  conv_rhs => rw [show (16 : Nat) = m1 + (16 - m1) by omega, sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show (31 * b + s + 2 * i) / 31 = b by omega, mul_assoc]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show (31 * b + s + 2 * (m1 + i)) / 31 = b + 1 by omega, mul_assoc]

private theorem e16Eval_eq (odd : Bool) (ws : List FE2) (poly : Array FE2) (k : Nat)
    (u : Pages) (a : Nat) (ha : a + 16 ≤ 3000) :
    let ls := (eqTable ((ws.take 5).map (twist k))).read
    let vals := poly.map (twist k)
    let lsEven := prepareGather 50 fun i => ls ((2 * i) % 31)
    let lsOdd := prepareGather 50 fun i => ls ((2 * i + 1) % 31)
    let e16 := (mod31Table16 (prepareGather 20 u) lsEven lsOdd).2
    e16Eval e16 vals (2 * a + if odd then 1 else 0) =
      ∑ m ∈ range 16, u m * (routedPages2L odd ws poly k).getD ((a + m) % 8192) 0 := by
  dsimp only [e16Eval, mod31Table16]
  set h := 2 * a + if odd then 1 else 0
  have hs : h % 31 < 31 := Nat.mod_lt h (by decide)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn, dite_eq_left hs,
    Option.map_some, Option.getD_some]
  simp only [m2B_mul]
  rw [mod31Entry16_snd_eq u _ _ (h / 31) (h % 31) hs]
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_range.mp hm
  rw [routedPages2L_lt_3000 odd ws poly k (a + m) (by omega),
    show 31 * (h / 31) + h % 31 + 2 * m = 2 * (a + m) + if odd then 1 else 0 by omega]

private theorem fe2_add_self (x : FE2) : x + x = 0 := by
  apply FE2.toE2_injective
  simp [CharTwo.add_self_eq_zero]

/-! ### 2b. Dyadic Binary-Tree `mod-31` (`2.44x` fewer `FE2` muls, zero `dotGFArr` overhead) -/

@[noinline] private def m2N (a b : FE2) : FE2 := m2B a b

private theorem m2N_eq (a b : FE2) : m2N a b = a * b := m2B_mul a b

private theorem numBits_pow_ge_2l : 4294967296 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

private theorem usize_toNat_add_lt_2l (a b : USize) (h : a.toNat + b.toNat < 4294967296) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hsz := numBits_pow_ge_2l
  rw [USize.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem usize_toNat_sub_le_2l (a b : USize) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have hsz := numBits_pow_ge_2l
  have ha : a.toNat < 2 ^ System.Platform.numBits := a.toNat_lt_size
  rw [USize.toNat_sub]
  have heq : 2 ^ System.Platform.numBits - b.toNat + a.toNat =
      2 ^ System.Platform.numBits + (a.toNat - b.toNat) := by omega
  rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem array_push_getD_eq (arr : Array FE2) (v : FE2) (s : Nat) (f : Nat → FE2)
    (hsz : arr.size = s) (ha : ∀ j < s, arr.getD j 0 = f j) (hv : v = f s) :
    ∀ j < s + 1, (arr.push v).getD j 0 = f j := by
  intro j hj
  by_cases hjs : j < s
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt (by omega), Option.getD_some]
    have := ha j hjs
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at this
  · have hje : j = s := by omega
    subst hje; subst hv
    rw [← hsz, Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]

@[noinline] private def mulGFF (g : @& GatherFactor) (x : @& FE2) : FE2 :=
  (multiplyGatherFactors g (prepareGatherFactor x)).fin

@[noinline] private def mulGF2 (g1 g2 : @& GatherFactor) : FE2 :=
  (multiplyGatherFactors g1 g2).fin

/-- Single `U6.fin` 3-term linear combination with `@&` on all 6 inputs (zero alloc, 3x fewer `FK.reduce`). -/
@[noinline] private def lin3GF (g0 g1 g2 : @& GatherFactor) (x0 x1 x2 : @& FE2) : FE2 :=
  let r0 := x0.re.val; let i0 := x0.im.val; let rr0 := rev64 r0; let ri0 := rev64 i0
  let r1 := x1.re.val; let i1 := x1.im.val; let rr1 := rev64 r1; let ri1 := rev64 i1
  let r2 := x2.re.val; let i2 := x2.im.val; let rr2 := rev64 r2; let ri2 := rev64 i2
  U6.fin ⟨
    bmul64 g0.re r0 ^^^ bmul64 g1.re r1 ^^^ bmul64 g2.re r2,
    bmul64 g0.im i0 ^^^ bmul64 g1.im i1 ^^^ bmul64 g2.im i2,
    bmul64 g0.mix (r0 ^^^ i0) ^^^ bmul64 g1.mix (r1 ^^^ i1) ^^^ bmul64 g2.mix (r2 ^^^ i2),
    bmul64 g0.reversedRe rr0 ^^^ bmul64 g1.reversedRe rr1 ^^^ bmul64 g2.reversedRe rr2,
    bmul64 g0.reversedIm ri0 ^^^ bmul64 g1.reversedIm ri1 ^^^ bmul64 g2.reversedIm ri2,
    bmul64 g0.reversedMix (rr0 ^^^ ri0) ^^^ bmul64 g1.reversedMix (rr1 ^^^ ri1) ^^^ bmul64 g2.reversedMix (rr2 ^^^ ri2)⟩

private theorem lin3GF_eq (a0 a1 a2 x0 x1 x2 : FE2) :
    lin3GF (prepareGatherFactor a0) (prepareGatherFactor a1) (prepareGatherFactor a2) x0 x1 x2 =
      m2B a0 x0 + m2B a1 x1 + m2B a2 x2 := by
  let u0 := multiplyGatherFactors (prepareGatherFactor a0) (prepareGatherFactor x0)
  let u1 := multiplyGatherFactors (prepareGatherFactor a1) (prepareGatherFactor x1)
  let u2 := multiplyGatherFactors (prepareGatherFactor a2) (prepareGatherFactor x2)
  have h : lin3GF (prepareGatherFactor a0) (prepareGatherFactor a1) (prepareGatherFactor a2) x0 x1 x2 =
      ((u0.add u1).add u2).fin := rfl
  rw [h, fin_add, fin_add]
  simp only [u0, u1, u2, multiplyGatherFactors_eq, fin_m2U_eq, m2B_mul]

private theorem mulGFF_eq (a b : FE2) : mulGFF (prepareGatherFactor a) b = a * b := by
  unfold mulGFF; rw [multiplyGatherFactors_eq, fin_m2U_eq]

private theorem mulGFF_m2B (a b : FE2) : mulGFF (prepareGatherFactor a) b = m2B a b := by
  rw [mulGFF_eq, m2B_mul]

private theorem mulGF2_eq (a b : FE2) : mulGF2 (prepareGatherFactor a) (prepareGatherFactor b) = a * b := by
  unfold mulGF2; rw [multiplyGatherFactors_eq, fin_m2U_eq]

private structure Mod31Bot2L where
  e0 : Array FE2
  q1a : Array FE2
  e1 : Array FE2
  e2 : Array FE2

private structure Mod31Top2L where
  e0 : Array FE2
  e1 : Array FE2
  e2 : Array FE2

private structure DyadicWeights2L where
  u0GF : GatherFactor
  u1GF : GatherFactor
  u2GF : GatherFactor
  u3GF : GatherFactor
  c4GF : GatherFactor
  vblkGF : GatherFactor
  w0_7GF : GatherFactor
  w0_3GF : GatherFactor
  w0_1GF : GatherFactor
  w14_15GF : GatherFactor
  w12_15GF : GatherFactor
  w10_11GF : GatherFactor
  w4_5GF : GatherFactor
  w0GF : GatherFactor
  w2GF : GatherFactor
  w4GF : GatherFactor
  w7GF : GatherFactor
  w8GF : GatherFactor
  w11GF : GatherFactor
  w13GF : GatherFactor
  w15GF : GatherFactor
  v2_3GF : GatherFactor
  v0GF : GatherFactor
  v3GF : GatherFactor

private def mkDyadicWeights2L (p : List FE2) : DyadicWeights2L :=
  let u0 := p.getD 0 0; let u1 := p.getD 1 0; let u2 := p.getD 2 0
  let u3 := p.getD 3 0; let u4 := p.getD 4 0
  let c0 := 1 + u0; let c1 := 1 + u1; let c2 := 1 + u2; let c3 := 1 + u3; let c4 := 1 + u4
  let w0_7 := m2N c3 c4; let w8_15 := m2N u3 c4
  let w0_3 := m2N c2 w0_7; let w4_7 := m2N u2 w0_7
  let w8_11 := m2N c2 w8_15; let w12_15 := m2N u2 w8_15
  let w0_1 := m2N c1 w0_3; let w2_3 := m2N u1 w0_3
  let w4_5 := m2N c1 w4_7; let w6_7 := m2N u1 w4_7
  let w8_9 := m2N c1 w8_11; let w10_11 := m2N u1 w8_11
  let w12_13 := m2N c1 w12_15; let w14_15 := m2N u1 w12_15
  let vblk := m2N u4 (m2N c3 c2)
  let v0_1 := m2N c1 vblk; let v2_3 := m2N u1 vblk
  ⟨prepareGatherFactor u0, prepareGatherFactor u1, prepareGatherFactor u2, prepareGatherFactor u3,
   prepareGatherFactor c4, prepareGatherFactor vblk,
   prepareGatherFactor w0_7, prepareGatherFactor w0_3, prepareGatherFactor w0_1,
   prepareGatherFactor w14_15, prepareGatherFactor w12_15, prepareGatherFactor w10_11,
   prepareGatherFactor w4_5,
   prepareGatherFactor (m2N c0 w0_1), prepareGatherFactor (m2N c0 w2_3),
   prepareGatherFactor (m2N c0 w4_5), prepareGatherFactor (m2N u0 w6_7),
   prepareGatherFactor (m2N c0 w8_9), prepareGatherFactor (m2N u0 w10_11),
   prepareGatherFactor (m2N u0 w12_13), prepareGatherFactor (m2N u0 w14_15),
   prepareGatherFactor v2_3, prepareGatherFactor (m2N c0 v0_1), prepareGatherFactor (m2N u0 v2_3)⟩

private theorem u2_toNat : (2 : USize).toNat = 2 := usize_toNat_ofNat_lt 2 (by decide)
private theorem u9_toNat : (9 : USize).toNat = 9 := usize_toNat_ofNat_lt 9 (by decide)
private theorem u17_toNat : (17 : USize).toNat = 17 := usize_toNat_ofNat_lt 17 (by decide)
private theorem u22_toNat : (22 : USize).toNat = 22 := usize_toNat_ofNat_lt 22 (by decide)
private theorem u23_toNat : (23 : USize).toNat = 23 := usize_toNat_ofNat_lt 23 (by decide)
private theorem u25_toNat : (25 : USize).toNat = 25 := usize_toNat_ofNat_lt 25 (by decide)
private theorem u30_toNat : (30 : USize).toNat = 30 := usize_toNat_ofNat_lt 30 (by decide)
private theorem u31_toNat : (31 : USize).toNat = 31 := usize_toNat_ofNat_lt 31 (by decide)
private theorem u161_toNat : (161 : USize).toNat = 161 := usize_toNat_ofNat_lt 161 (by decide)

private theorem usize_mod31_step (i s : USize) (hi : i.toNat < 31) (hs : s.toNat < 31) :
    (if i + s < (31 : USize) then i + s else i + s - (31 : USize)).toNat = (i.toNat + s.toNat) % 31 := by
  have hadd : (i + s).toNat = i.toNat + s.toNat := usize_toNat_add_lt_2l i s (by omega)
  by_cases hlt : i + s < (31 : USize)
  · rw [ite_eq_left hlt]
    have hlt' : i.toNat + s.toNat < 31 := by
      have := USize.lt_iff_toNat_lt.mp hlt; rw [hadd, u31_toNat] at this; exact this
    rw [hadd, Nat.mod_eq_of_lt hlt']
  · rw [ite_eq_right hlt]
    have hge : 31 ≤ i.toNat + s.toNat := by
      have : ¬ (i + s).toNat < (31 : USize).toNat := fun h => hlt (USize.lt_iff_toNat_lt.mpr h)
      rw [hadd, u31_toNat] at this; omega
    rw [usize_toNat_sub_le_2l (i + s) 31 (by rw [hadd, u31_toNat]; omega), hadd, u31_toNat]
    omega

private def dyadicStepGFGo (ure uim umix urre urim urmix : UInt64)
    (arr : @& Array FE2) (diffGF : @& Array GatherFactor)
    (ha : 31 ≤ arr.size) (hd : 31 ≤ diffGF.size)
    (i : USize) (hi : i.toNat ≤ 31) (out : Array FE2) : Array FE2 :=
  if hlt : i < (31 : USize) then
    have hi31 : i.toNat < 31 := by
      have := USize.lt_iff_toNat_lt.mp hlt; rw [u31_toNat] at this; exact this
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    let a := arr.uget i (by omega)
    let d := diffGF.uget i (by omega)
    let p := U6.fin ⟨bmul64 ure d.re, bmul64 uim d.im, bmul64 umix d.mix,
                     bmul64 urre d.reversedRe, bmul64 urim d.reversedIm, bmul64 urmix d.reversedMix⟩
    dyadicStepGFGo ure uim umix urre urim urmix arr diffGF ha hd (i + 1) (by omega) (out.push (a + p))
  else out
termination_by 31 - i.toNat
decreasing_by omega

private theorem dyadicStepGFGo_get (uGF : GatherFactor) (arr : Array FE2) (diffGF : Array GatherFactor)
    (ha : 31 ≤ arr.size) (hd : 31 ≤ diffGF.size) :
    ∀ (rem : Nat) (i : USize) (hi : i.toNat ≤ 31) (out : Array FE2),
      rem = 31 - i.toNat → out.size = i.toNat →
      (∀ j < i.toNat, out.getD j 0 = arr.getD j 0 + (multiplyGatherFactors uGF (diffGF.getD j gf0)).fin) →
      ∀ j < 31, (dyadicStepGFGo uGF.re uGF.im uGF.mix uGF.reversedRe uGF.reversedIm uGF.reversedMix
        arr diffGF ha hd i hi out).getD j 0 = arr.getD j 0 + (multiplyGatherFactors uGF (diffGF.getD j gf0)).fin := by
  intro rem
  induction rem with
  | zero =>
    intro i hi out hrem _ hinv j hj
    have hge : ¬ i < (31 : USize) := by
      intro h; have := USize.lt_iff_toNat_lt.mp h; rw [u31_toNat] at this; omega
    rw [dyadicStepGFGo, dite_eq_right hge]; exact hinv j (by omega)
  | succ rem ih =>
    intro i hi out hrem hsz hinv j hj
    have hlt : i < (31 : USize) := USize.lt_iff_toNat_lt.mpr (by rw [u31_toNat]; omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    rw [dyadicStepGFGo, dite_eq_left hlt]
    dsimp only [Array.uget]
    have ha_eq : arr[i.toNat]'(by omega) = arr.getD i.toNat 0 := by simp [Array.getD_eq_getD_getElem?, show i.toNat < arr.size by omega]
    have hd_eq : diffGF[i.toNat]'(by omega) = diffGF.getD i.toNat gf0 := by simp [Array.getD_eq_getD_getElem?, show i.toNat < diffGF.size by omega]
    exact ih (i + 1) (by omega) _ (by omega) (by simp [hsz, hi1]) (fun k hk =>
      array_push_getD_eq out _ i.toNat _ hsz hinv (by rw [ha_eq, hd_eq]; rfl) k (by omega)) j hj

@[noinline] private def dyadicStepGF (uGF : @& GatherFactor) (arr : @& Array FE2)
    (diffGF : @& Array GatherFactor) : Array FE2 :=
  if h : 31 ≤ arr.size ∧ 31 ≤ diffGF.size then
    dyadicStepGFGo uGF.re uGF.im uGF.mix uGF.reversedRe uGF.reversedIm uGF.reversedMix
      arr diffGF h.1 h.2 0 (by rw [USize.toNat_zero]; decide) (Array.mkEmpty 31)
  else
    Array.ofFn fun t : Fin 31 =>
      arr.getD t.val 0 + (multiplyGatherFactors uGF (diffGF.getD t.val gf0)).fin

private theorem dyadicStepGF_get (uGF : GatherFactor) (arr : Array FE2) (diffGF : Array GatherFactor)
    (t : Nat) (ht : t < 31) :
    (dyadicStepGF uGF arr diffGF).getD t 0 = arr.getD t 0 + (multiplyGatherFactors uGF (diffGF.getD t gf0)).fin := by
  unfold dyadicStepGF
  split_ifs with h
  · exact dyadicStepGFGo_get uGF arr diffGF h.1 h.2 31 0 (by rw [USize.toNat_zero]; decide) (Array.mkEmpty 31)
      (by rw [USize.toNat_zero]) (by simp) (fun _ hj => by rw [USize.toNat_zero] at hj; omega) t ht
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left ht, Option.getD_some]

private def dyadicStepGo (ure uim umix urre urim urmix : UInt64)
    (arr : @& Array FE2) (ha : 31 ≤ arr.size) (step : USize) (hs : step.toNat < 31)
    (i : USize) (hi : i.toNat ≤ 31) (out : Array FE2) : Array FE2 :=
  if hlt : i < (31 : USize) then
    have hi31 : i.toNat < 31 := by
      have := USize.lt_iff_toNat_lt.mp hlt; rw [u31_toNat] at this; exact this
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    let a := arr.uget i (by omega)
    let v := i + step
    let idx := if v < (31 : USize) then v else v - (31 : USize)
    have hidx : idx.toNat < arr.size := by
      have hm := usize_mod31_step i step hi31 hs
      have : (i.toNat + step.toNat) % 31 < 31 := Nat.mod_lt _ (by decide)
      dsimp only [idx, v]; omega
    let b := arr.uget idx hidx
    let dr := a.re.val ^^^ b.re.val
    let di := a.im.val ^^^ b.im.val
    let drr := rev64 dr
    let dri := rev64 di
    let p := U6.fin ⟨bmul64 ure dr, bmul64 uim di, bmul64 umix (dr ^^^ di),
                     bmul64 urre drr, bmul64 urim dri, bmul64 urmix (drr ^^^ dri)⟩
    dyadicStepGo ure uim umix urre urim urmix arr ha step hs (i + 1) (by omega) (out.push (a + p))
  else out
termination_by 31 - i.toNat
decreasing_by omega

private theorem dyadicStepGo_get (uGF : GatherFactor) (arr : Array FE2) (ha : 31 ≤ arr.size)
    (step : USize) (hs : step.toNat < 31) :
    ∀ (rem : Nat) (i : USize) (hi : i.toNat ≤ 31) (out : Array FE2),
      rem = 31 - i.toNat → out.size = i.toNat →
      (∀ j < i.toNat, out.getD j 0 =
        arr.getD j 0 + (multiplyGatherFactors uGF (prepareGatherFactor (arr.getD j 0 + arr.getD ((j + step.toNat) % 31) 0))).fin) →
      ∀ j < 31, (dyadicStepGo uGF.re uGF.im uGF.mix uGF.reversedRe uGF.reversedIm uGF.reversedMix
        arr ha step hs i hi out).getD j 0 =
        arr.getD j 0 + (multiplyGatherFactors uGF (prepareGatherFactor (arr.getD j 0 + arr.getD ((j + step.toNat) % 31) 0))).fin := by
  intro rem
  induction rem with
  | zero =>
    intro i hi out hrem _ hinv j hj
    have hge : ¬ i < (31 : USize) := by
      intro h; have := USize.lt_iff_toNat_lt.mp h; rw [u31_toNat] at this; omega
    rw [dyadicStepGo, dite_eq_right hge]; exact hinv j (by omega)
  | succ rem ih =>
    intro i hi out hrem hsz hinv j hj
    have hi31 : i.toNat < 31 := by omega
    have hlt : i < (31 : USize) := USize.lt_iff_toNat_lt.mpr (by rw [u31_toNat]; omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    rw [dyadicStepGo, dite_eq_left hlt]
    dsimp only [Array.uget]
    have hidx_eq : (if i + step < (31 : USize) then i + step else i + step - (31 : USize)).toNat = (i.toNat + step.toNat) % 31 :=
      usize_mod31_step i step hi31 hs
    have ha_eq : arr[i.toNat]'(by omega) = arr.getD i.toNat 0 := by simp [Array.getD_eq_getD_getElem?, show i.toNat < arr.size by omega]
    have hb_eq : arr[(if i + step < (31 : USize) then i + step else i + step - (31 : USize)).toNat]'(by
        have := Nat.mod_lt (i.toNat + step.toNat) (by decide : 0 < 31); omega) =
        arr.getD ((i.toNat + step.toNat) % 31) 0 := by
      have hltm : (i.toNat + step.toNat) % 31 < arr.size := by
        have := Nat.mod_lt (i.toNat + step.toNat) (by decide : 0 < 31); omega
      simp only [hidx_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltm, Option.getD_some]
    exact ih (i + 1) (by omega) _ (by omega) (by simp [hsz, hi1]) (fun k hk =>
      array_push_getD_eq out _ i.toNat _ hsz hinv (by rw [ha_eq, hb_eq]; rfl) k (by omega)) j hj

@[noinline] private def dyadicStep (uGF : @& GatherFactor) (arr : @& Array FE2) (step : Nat) : Array FE2 :=
  if h : 31 ≤ arr.size ∧ step < 31 then
    let st := USize.ofNat step
    have hst : st.toNat < 31 := by rw [usize_toNat_ofNat_lt step (by omega)]; exact h.2
    dyadicStepGo uGF.re uGF.im uGF.mix uGF.reversedRe uGF.reversedIm uGF.reversedMix
      arr h.1 st hst 0 (by rw [USize.toNat_zero]; decide) (Array.mkEmpty 31)
  else
    Array.ofFn fun t : Fin 31 =>
      let a := arr.getD t.val 0
      let idx := if t.val + step < 31 then t.val + step else t.val + step - 31
      let b := arr.getD idx 0
      a + (multiplyGatherFactors uGF (prepareGatherFactor (a + b))).fin

private theorem dyadicStep_get (uGF : GatherFactor) (arr : Array FE2) (step : Nat) (hs : step < 31)
    (t : Nat) (ht : t < 31) :
    (dyadicStep uGF arr step).getD t 0 =
      arr.getD t 0 + (multiplyGatherFactors uGF (prepareGatherFactor (arr.getD t 0 + arr.getD ((t + step) % 31) 0))).fin := by
  unfold dyadicStep
  split_ifs with h
  · have hst : (USize.ofNat step).toNat = step := usize_toNat_ofNat_lt step (by omega)
    have hgo := dyadicStepGo_get uGF arr h.1 (USize.ofNat step) (by omega) 31 0 (by rw [USize.toNat_zero]; decide)
      (Array.mkEmpty 31) (by rw [USize.toNat_zero]) (by simp) (fun _ hj => by rw [USize.toNat_zero] at hj; omega) t ht
    simpa [hst] using hgo
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left ht, Option.getD_some]
    dsimp only
    rw [show (if t + step < 31 then t + step else t + step - 31) = (t + step) % 31 by split_ifs <;> omega]

private def dyadicScaleGo (gre gim gmix grre grim grmix : UInt64)
    (arr : @& Array FE2) (ha : 31 ≤ arr.size) (shift : USize) (hs : shift.toNat < 31)
    (i : USize) (hi : i.toNat ≤ 31) (out : Array FE2) : Array FE2 :=
  if hlt : i < (31 : USize) then
    have hi31 : i.toNat < 31 := by
      have := USize.lt_iff_toNat_lt.mp hlt; rw [u31_toNat] at this; exact this
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    let v := i + shift
    let idx := if v < (31 : USize) then v else v - (31 : USize)
    have hidx : idx.toNat < arr.size := by
      have hm := usize_mod31_step i shift hi31 hs
      have : (i.toNat + shift.toNat) % 31 < 31 := Nat.mod_lt _ (by decide)
      dsimp only [idx, v]; omega
    let x := arr.uget idx hidx
    let xr := x.re.val; let xi := x.im.val
    let xrr := rev64 xr; let xri := rev64 xi
    let p := U6.fin ⟨bmul64 gre xr, bmul64 gim xi, bmul64 gmix (xr ^^^ xi),
                     bmul64 grre xrr, bmul64 grim xri, bmul64 grmix (xrr ^^^ xri)⟩
    dyadicScaleGo gre gim gmix grre grim grmix arr ha shift hs (i + 1) (by omega) (out.push p)
  else out
termination_by 31 - i.toNat
decreasing_by omega

private theorem dyadicScaleGo_get (g : GatherFactor) (arr : Array FE2) (ha : 31 ≤ arr.size)
    (shift : USize) (hs : shift.toNat < 31) :
    ∀ (rem : Nat) (i : USize) (hi : i.toNat ≤ 31) (out : Array FE2),
      rem = 31 - i.toNat → out.size = i.toNat →
      (∀ j < i.toNat, out.getD j 0 =
        (multiplyGatherFactors g (prepareGatherFactor (arr.getD ((j + shift.toNat) % 31) 0))).fin) →
      ∀ j < 31, (dyadicScaleGo g.re g.im g.mix g.reversedRe g.reversedIm g.reversedMix
        arr ha shift hs i hi out).getD j 0 =
        (multiplyGatherFactors g (prepareGatherFactor (arr.getD ((j + shift.toNat) % 31) 0))).fin := by
  intro rem
  induction rem with
  | zero =>
    intro i hi out hrem _ hinv j hj
    have hge : ¬ i < (31 : USize) := by
      intro h; have := USize.lt_iff_toNat_lt.mp h; rw [u31_toNat] at this; omega
    rw [dyadicScaleGo, dite_eq_right hge]; exact hinv j (by omega)
  | succ rem ih =>
    intro i hi out hrem hsz hinv j hj
    have hi31 : i.toNat < 31 := by omega
    have hlt : i < (31 : USize) := USize.lt_iff_toNat_lt.mpr (by rw [u31_toNat]; omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    rw [dyadicScaleGo, dite_eq_left hlt]
    dsimp only [Array.uget]
    have hidx_eq : (if i + shift < (31 : USize) then i + shift else i + shift - (31 : USize)).toNat = (i.toNat + shift.toNat) % 31 :=
      usize_mod31_step i shift hi31 hs
    have hx_eq : arr[(if i + shift < (31 : USize) then i + shift else i + shift - (31 : USize)).toNat]'(by
        have := Nat.mod_lt (i.toNat + shift.toNat) (by decide : 0 < 31); omega) =
        arr.getD ((i.toNat + shift.toNat) % 31) 0 := by
      have hltm : (i.toNat + shift.toNat) % 31 < arr.size := by
        have := Nat.mod_lt (i.toNat + shift.toNat) (by decide : 0 < 31); omega
      simp only [hidx_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltm, Option.getD_some]
    exact ih (i + 1) (by omega) _ (by omega) (by simp [hsz, hi1]) (fun k hk =>
      array_push_getD_eq out _ i.toNat _ hsz hinv (by rw [hx_eq]; rfl) k (by omega)) j hj

@[noinline] private def dyadicScale (g : @& GatherFactor) (arr : @& Array FE2) (shift : Nat) : Array FE2 :=
  if h : 31 ≤ arr.size ∧ shift < 31 then
    let sh := USize.ofNat shift
    have hsh : sh.toNat < 31 := by rw [usize_toNat_ofNat_lt shift (by omega)]; exact h.2
    dyadicScaleGo g.re g.im g.mix g.reversedRe g.reversedIm g.reversedMix
      arr h.1 sh hsh 0 (by rw [USize.toNat_zero]; decide) (Array.mkEmpty 31)
  else
    Array.ofFn fun t : Fin 31 =>
      let idx := if t.val + shift < 31 then t.val + shift else t.val + shift - 31
      (multiplyGatherFactors g (prepareGatherFactor (arr.getD idx 0))).fin

private theorem dyadicScale_get (g : GatherFactor) (arr : Array FE2) (shift : Nat) (hs : shift < 31)
    (t : Nat) (ht : t < 31) :
    (dyadicScale g arr shift).getD t 0 =
      (multiplyGatherFactors g (prepareGatherFactor (arr.getD ((t + shift) % 31) 0))).fin := by
  unfold dyadicScale
  split_ifs with h
  · have hsh : (USize.ofNat shift).toNat = shift := usize_toNat_ofNat_lt shift (by omega)
    have hgo := dyadicScaleGo_get g arr h.1 (USize.ofNat shift) (by omega) 31 0 (by rw [USize.toNat_zero]; decide)
      (Array.mkEmpty 31) (by rw [USize.toNat_zero]) (by simp) (fun _ hj => by rw [USize.toNat_zero] at hj; omega) t ht
    simpa [hsh] using hgo
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left ht, Option.getD_some]
    dsimp only
    rw [show (if t + shift < 31 then t + shift else t + shift - 31) = (t + shift) % 31 by split_ifs <;> omega]

@[inline] private def idx31 (s off : Nat) : Nat :=
  let v := s + off
  if v < 31 then v else v - 31

private theorem idx31_eq (s off : Nat) (hs : s < 31) (ho : off < 31) :
    idx31 s off = (s + off) % 31 := by
  unfold idx31; dsimp only; split_ifs <;> omega

private def dyadicPrefix (dw : @& DyadicWeights2L) (lsGF : @& Array GatherFactor)
    (b2 b4 b8 tot16 : @& Array FE2) (s : Nat) : FE2 × FE2 :=
  let m1 := (32 - s) / 2
  let t16 := tot16.getD s 0
  if m1 = 16 then (t16, 0)
  else if m1 = 15 then
    let q := mulGF2 dw.w15GF (lsGF.getD (idx31 s 30) gf0); (t16 + q, q)
  else if m1 = 14 then
    let q := mulGFF dw.w14_15GF (b2.getD (idx31 s 28) 0); (t16 + q, q)
  else if m1 = 13 then
    let q := mulGFF dw.w14_15GF (b2.getD (idx31 s 28) 0) + mulGF2 dw.w13GF (lsGF.getD (idx31 s 26) gf0)
    (t16 + q, q)
  else if m1 = 12 then
    let q := mulGFF dw.w12_15GF (b4.getD (idx31 s 24) 0); (t16 + q, q)
  else if m1 = 11 then
    let q := mulGFF dw.w12_15GF (b4.getD (idx31 s 24) 0) + mulGF2 dw.w11GF (lsGF.getD (idx31 s 22) gf0)
    (t16 + q, q)
  else if m1 = 10 then
    let q := mulGFF dw.w12_15GF (b4.getD (idx31 s 24) 0) + mulGFF dw.w10_11GF (b2.getD (idx31 s 20) 0)
    (t16 + q, q)
  else if m1 = 9 then
    let e := mulGFF dw.w0_7GF (b8.getD s 0) + mulGF2 dw.w8GF (lsGF.getD (idx31 s 16) gf0)
    (e, t16 + e)
  else if m1 = 8 then
    let e := mulGFF dw.w0_7GF (b8.getD s 0); (e, t16 + e)
  else if m1 = 7 then
    let e := mulGFF dw.w0_7GF (b8.getD s 0) + mulGF2 dw.w7GF (lsGF.getD (idx31 s 14) gf0)
    (e, t16 + e)
  else if m1 = 6 then
    let e := mulGFF dw.w0_3GF (b4.getD s 0) + mulGFF dw.w4_5GF (b2.getD (idx31 s 8) 0)
    (e, t16 + e)
  else if m1 = 5 then
    let e := mulGFF dw.w0_3GF (b4.getD s 0) + mulGF2 dw.w4GF (lsGF.getD (idx31 s 8) gf0)
    (e, t16 + e)
  else if m1 = 4 then
    let e := mulGFF dw.w0_3GF (b4.getD s 0); (e, t16 + e)
  else if m1 = 3 then
    let e := mulGFF dw.w0_1GF (b2.getD s 0) + mulGF2 dw.w2GF (lsGF.getD (idx31 s 4) gf0)
    (e, t16 + e)
  else if m1 = 2 then
    let e := mulGFF dw.w0_1GF (b2.getD s 0); (e, t16 + e)
  else
    let e := mulGF2 dw.w0GF (lsGF.getD s gf0); (e, t16 + e)

private def dyadicTail4 (dw : @& DyadicWeights2L) (lsGF : @& Array GatherFactor)
    (b2 tot4 : @& Array FE2) (s : Nat) : FE2 × FE2 :=
  let t4 := tot4.getD s 0
  if s ≤ 23 then (t4, 0)
  else if s ≤ 25 then
    let e2 := mulGF2 dw.v3GF (lsGF.getD (idx31 s 7) gf0); (t4 + e2, e2)
  else if s ≤ 27 then
    let e2 := mulGFF dw.v2_3GF (b2.getD (idx31 s 5) 0); (t4 + e2, e2)
  else if s ≤ 29 then
    let q1b := mulGF2 dw.v0GF (lsGF.getD (idx31 s 1) gf0); (q1b, t4 + q1b)
  else (0, t4)

private def dyadicBotGo (dw : @& DyadicWeights2L) (lsGF : @& Array GatherFactor)
    (b2 b4 b8 tot16 tot4 : @& Array FE2) (s : Nat) (e0 q1a e1 e2 : Array FE2) : Mod31Bot2L :=
  if _ : s < 31 then
    let pq := dyadicPrefix dw lsGF b2 b4 b8 tot16 s
    let te := dyadicTail4 dw lsGF b2 tot4 s
    dyadicBotGo dw lsGF b2 b4 b8 tot16 tot4 (s + 1)
      (e0.push pq.1) (q1a.push pq.2) (e1.push (pq.2 + te.1)) (e2.push te.2)
  else ⟨e0, q1a, e1, e2⟩
termination_by 31 - s

private def dyadicTopGo (dw : @& DyadicWeights2L) (lsGF : @& Array GatherFactor)
    (b2 b4 b8 tot16 tot4 : @& Array FE2) (s : Nat) (e0 e1 e2 : Array FE2) : Mod31Top2L :=
  if _ : s < 31 then
    let pq := dyadicPrefix dw lsGF b2 b4 b8 tot16 s
    let te := dyadicTail4 dw lsGF b2 tot4 s
    dyadicTopGo dw lsGF b2 b4 b8 tot16 tot4 (s + 1)
      (e0.push pq.1) (e1.push (pq.2 + te.1)) (e2.push te.2)
  else ⟨e0, e1, e2⟩
termination_by 31 - s

private def mod31DyadicBot (dw : @& DyadicWeights2L) (lsArr : @& Array FE2)
    (lsGF lsDiff2GF : @& Array GatherFactor) : Mod31Bot2L :=
  let b2 := dyadicStepGF dw.u0GF lsArr lsDiff2GF
  let b4 := dyadicStep dw.u1GF b2 4
  let b8 := dyadicStep dw.u2GF b4 8
  let b16 := dyadicStep dw.u3GF b8 16
  let tot16 := dyadicScale dw.c4GF b16 0
  let tot4 := dyadicScale dw.vblkGF b4 1
  dyadicBotGo dw lsGF b2 b4 b8 tot16 tot4 0
    (Array.mkEmpty 31) (Array.mkEmpty 31) (Array.mkEmpty 31) (Array.mkEmpty 31)

private def mod31DyadicTop (dw : @& DyadicWeights2L) (lsArr : @& Array FE2)
    (lsGF lsDiff2GF : @& Array GatherFactor) : Mod31Top2L :=
  let b2 := dyadicStepGF dw.u0GF lsArr lsDiff2GF
  let b4 := dyadicStep dw.u1GF b2 4
  let b8 := dyadicStep dw.u2GF b4 8
  let b16 := dyadicStep dw.u3GF b8 16
  let tot16 := dyadicScale dw.c4GF b16 0
  let tot4 := dyadicScale dw.vblkGF b4 1
  dyadicTopGo dw lsGF b2 b4 b8 tot16 tot4 0
    (Array.mkEmpty 31) (Array.mkEmpty 31) (Array.mkEmpty 31)

/-! Clean algebraic proof of `mod31DyadicBot` and `mod31DyadicTop`. -/

private def dsum (p : List FE2) (ls : Nat → FE2) (s a b : Nat) : FE2 :=
  ∑ i ∈ range (b - a), eqAtFB p (a + i) * ls ((s + 2 * (a + i)) % 31)

private theorem dsum_zero (p : List FE2) (ls : Nat → FE2) (s a : Nat) : dsum p ls s a a = 0 := by
  simp [dsum]

private theorem dsum_single (p : List FE2) (ls : Nat → FE2) (s a : Nat) :
    dsum p ls s a (a + 1) = eqAtFB p a * ls ((s + 2 * a) % 31) := by
  simp [dsum]

private theorem dsum_split (p : List FE2) (ls : Nat → FE2) (s a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    dsum p ls s a b + dsum p ls s b c = dsum p ls s a c := by
  unfold dsum
  rw [show c - a = (b - a) + (c - b) by omega, sum_range_add]
  refine congrArg (_ + ·) ?_
  refine sum_congr rfl fun i _ => by rw [show a + (b - a + i) = b + i by omega]

private theorem dsum_compl_left (p : List FE2) (ls : Nat → FE2) (s a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    dsum p ls s a c + dsum p ls s b c = dsum p ls s a b := by
  rw [← dsum_split p ls s a b c h1 h2, add_assoc, fe2_add_self, add_zero]

private theorem dsum_compl_right (p : List FE2) (ls : Nat → FE2) (s a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    dsum p ls s a c + dsum p ls s a b = dsum p ls s b c := by
  rw [← dsum_split p ls s a b c h1 h2, add_comm (dsum p ls s a b) (dsum p ls s b c),
    add_assoc, fe2_add_self, add_zero]

private theorem eqAtFB_append_split (l1 l2 : List FE2) (q i : Nat) (hi : i < 2 ^ l1.length) :
    eqAtFB (l1 ++ l2) (q * 2 ^ l1.length + i) = eqAtFB l1 i * eqAtFB l2 q := by
  have hpos : 0 < 2 ^ l1.length := by positivity
  rw [eqAtFB_eq, eqAtFB_eq, eqAtFB_eq, eqAtF_append, eqAtF_mod l1,
    Nat.mul_add_mod_of_lt hi, Nat.mul_comm q (2 ^ l1.length),
    Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, Nat.add_zero]

private theorem eqAtFB_take_drop (p : List FE2) (d q i : Nat) (hd : d ≤ p.length) (hi : i < 2 ^ d) :
    eqAtFB p (q * 2 ^ d + i) = eqAtFB (p.take d) i * eqAtFB (p.drop d) q := by
  have hlen : (p.take d).length = d := by simp [hd]
  conv_lhs => rw [← List.take_append_drop d p]
  have hi' : i < 2 ^ (p.take d).length := by rwa [hlen]
  have h := eqAtFB_append_split (p.take d) (p.drop d) q i hi'
  simpa [hlen] using h

private theorem eqAtFB_snoc_lo (l : List FE2) (u : FE2) (r : Nat) (hr : r < 2 ^ l.length) :
    eqAtFB (l ++ [u]) r = (1 + u) * eqAtFB l r := by
  have h := eqAtFB_append_split l [u] 0 r hr
  simp only [Nat.zero_mul, Nat.zero_add] at h
  rw [h, mul_comm]
  refine congrArg (· * eqAtFB l r) ?_
  rw [eqAtFB_eq]
  simp only [eqAtF, Nat.zero_mod, Nat.reduceEqDiff, ↓reduceIte, mul_one]

private theorem eqAtFB_snoc_hi (l : List FE2) (u : FE2) (r : Nat) (hr : r < 2 ^ l.length) :
    eqAtFB (l ++ [u]) (2 ^ l.length + r) = u * eqAtFB l r := by
  have h := eqAtFB_append_split l [u] 1 r hr
  simp only [Nat.one_mul] at h
  rw [h, mul_comm]
  refine congrArg (· * eqAtFB l r) ?_
  rw [eqAtFB_eq]
  simp only [eqAtF, Nat.reduceMod, ↓reduceIte, mul_one]

private theorem dyadic_step_sum (u : FE2) (prev : Nat → FE2) (ls : Nat → FE2)
    (l : List FE2)
    (hprev : ∀ t < 31, prev t = ∑ r ∈ range (2 ^ l.length), eqAtFB l r * ls ((t + 2 * r) % 31)) :
    ∀ t < 31,
      prev t + u * (prev t + prev ((t + 2 ^ (l.length + 1)) % 31)) =
        ∑ r ∈ range (2 ^ (l.length + 1)), eqAtFB (l ++ [u]) r * ls ((t + 2 * r) % 31) := by
  intro t ht
  have hpow : 2 ^ (l.length + 1) = 2 ^ l.length + 2 ^ l.length := by rw [Nat.pow_succ, Nat.mul_two]
  rw [hpow, sum_range_add]
  have hlo : ∑ r ∈ range (2 ^ l.length), eqAtFB (l ++ [u]) r * ls ((t + 2 * r) % 31) =
      (1 + u) * prev t := by
    rw [hprev t ht, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [eqAtFB_snoc_lo l u r (mem_range.mp hr), mul_assoc]
  have hhi : ∑ r ∈ range (2 ^ l.length),
      eqAtFB (l ++ [u]) (2 ^ l.length + r) * ls ((t + 2 * (2 ^ l.length + r)) % 31) =
      u * prev ((t + (2 ^ l.length + 2 ^ l.length)) % 31) := by
    rw [hprev _ (Nat.mod_lt _ (by decide)), mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [eqAtFB_snoc_hi l u r (mem_range.mp hr), mul_assoc]
    have hmod : (t + 2 * (2 ^ l.length + r)) % 31 =
        ((t + (2 ^ l.length + 2 ^ l.length)) % 31 + 2 * r) % 31 := by
      rw [Nat.mod_add_mod, show t + 2 * (2 ^ l.length + r) = t + (2 ^ l.length + 2 ^ l.length) + 2 * r by omega]
    rw [hmod]
  rw [hlo, hhi]; ring

private theorem block_sum_eq (p : List FE2) (ls : Nat → FE2)
    (d q s : Nat) (hd : d ≤ p.length) :
    eqAtFB (p.drop d) q *
      (∑ r ∈ range (2 ^ d), eqAtFB (p.take d) r * ls (((s + 2 * (q * 2 ^ d)) % 31 + 2 * r) % 31)) =
      dsum p ls s (q * 2 ^ d) (q * 2 ^ d + 2 ^ d) := by
  unfold dsum
  rw [Nat.add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [eqAtFB_take_drop p d q r hd (mem_range.mp hr), Nat.mod_add_mod,
    show s + 2 * (q * 2 ^ d) + 2 * r = s + 2 * (q * 2 ^ d + r) by omega]
  ring

private theorem list_eq5 (p : List FE2) (hp : p.length = 5) :
    p = [p.getD 0 0, p.getD 1 0, p.getD 2 0, p.getD 3 0, p.getD 4 0] := by
  match p, hp with
  | [u0, u1, u2, u3, u4], _ => rfl

private structure DyadicEvalSpec (p : List FE2) : Prop where
  hc4 : eqAtFB (p.drop 4) 0 = 1 + p.getD 4 0
  hvblk : eqAtFB (p.drop 2) 4 = p.getD 4 0 * ((1 + p.getD 3 0) * (1 + p.getD 2 0))
  hw0_7 : eqAtFB (p.drop 3) 0 = (1 + p.getD 3 0) * (1 + p.getD 4 0)
  hw0_3 : eqAtFB (p.drop 2) 0 = (1 + p.getD 2 0) * ((1 + p.getD 3 0) * (1 + p.getD 4 0))
  hw0_1 : eqAtFB (p.drop 1) 0 = (1 + p.getD 1 0) * ((1 + p.getD 2 0) * ((1 + p.getD 3 0) * (1 + p.getD 4 0)))
  hw14_15 : eqAtFB (p.drop 1) 7 = p.getD 1 0 * (p.getD 2 0 * (p.getD 3 0 * (1 + p.getD 4 0)))
  hw12_15 : eqAtFB (p.drop 2) 3 = p.getD 2 0 * (p.getD 3 0 * (1 + p.getD 4 0))
  hw10_11 : eqAtFB (p.drop 1) 5 = p.getD 1 0 * ((1 + p.getD 2 0) * (p.getD 3 0 * (1 + p.getD 4 0)))
  hw4_5 : eqAtFB (p.drop 1) 2 = (1 + p.getD 1 0) * (p.getD 2 0 * ((1 + p.getD 3 0) * (1 + p.getD 4 0)))
  hv2_3 : eqAtFB (p.drop 1) 9 = p.getD 1 0 * (p.getD 4 0 * ((1 + p.getD 3 0) * (1 + p.getD 2 0)))
  hw0 : eqAtFB p 0 = (1 + p.getD 0 0) * ((1 + p.getD 1 0) * ((1 + p.getD 2 0) * ((1 + p.getD 3 0) * (1 + p.getD 4 0))))
  hw2 : eqAtFB p 2 = (1 + p.getD 0 0) * (p.getD 1 0 * ((1 + p.getD 2 0) * ((1 + p.getD 3 0) * (1 + p.getD 4 0))))
  hw4 : eqAtFB p 4 = (1 + p.getD 0 0) * ((1 + p.getD 1 0) * (p.getD 2 0 * ((1 + p.getD 3 0) * (1 + p.getD 4 0))))
  hw7 : eqAtFB p 7 = p.getD 0 0 * (p.getD 1 0 * (p.getD 2 0 * ((1 + p.getD 3 0) * (1 + p.getD 4 0))))
  hw8 : eqAtFB p 8 = (1 + p.getD 0 0) * ((1 + p.getD 1 0) * ((1 + p.getD 2 0) * (p.getD 3 0 * (1 + p.getD 4 0))))
  hw11 : eqAtFB p 11 = p.getD 0 0 * (p.getD 1 0 * ((1 + p.getD 2 0) * (p.getD 3 0 * (1 + p.getD 4 0))))
  hw13 : eqAtFB p 13 = p.getD 0 0 * ((1 + p.getD 1 0) * (p.getD 2 0 * (p.getD 3 0 * (1 + p.getD 4 0))))
  hw15 : eqAtFB p 15 = p.getD 0 0 * (p.getD 1 0 * (p.getD 2 0 * (p.getD 3 0 * (1 + p.getD 4 0))))
  hv0 : eqAtFB p 16 = (1 + p.getD 0 0) * ((1 + p.getD 1 0) * (p.getD 4 0 * ((1 + p.getD 3 0) * (1 + p.getD 2 0))))
  hv3 : eqAtFB p 19 = p.getD 0 0 * (p.getD 1 0 * (p.getD 4 0 * ((1 + p.getD 3 0) * (1 + p.getD 2 0))))

private theorem eqAtFB_drop_eval (p : List FE2) (hp : p.length = 5) : DyadicEvalSpec p := by
  have hp5 := list_eq5 p hp
  conv_rhs => rw [hp5]
  set u0 := p.getD 0 0; set u1 := p.getD 1 0; set u2 := p.getD 2 0
  set u3 := p.getD 3 0; set u4 := p.getD 4 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [List.drop, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, eqAtFB_eq, eqAtF, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff,
      ↓reduceIte, mul_one]
  all_goals ring

private theorem dotGFArr_mod31_eq_dsum (p : List FE2) (ls : Nat → FE2) (s off len : Nat)
    (hs : s < 31) (h1 : off + len ≤ 20) :
    dotGFArr (prepareGather 20 (eqTable p).read)
      (if s % 2 = 0 then prepareGather 50 (fun i => ls ((2 * i) % 31))
       else prepareGather 50 (fun i => ls ((2 * i + 1) % 31)))
      off (s / 2 + off) len =
    dsum p ls s off (off + len) := by
  unfold dsum
  rw [show off + len - off = len by omega]
  by_cases hp : s % 2 = 0
  · simp only [hp, ↓reduceIte]
    rw [gather_sum _ _ _ _ _ _ _ h1 (by omega)]
    refine sum_congr rfl fun i _ => ?_
    simp only [eqTable_eq, cacheEq_eq]
    have harg : (2 * (s / 2 + off + i)) % 31 = (s + 2 * (off + i)) % 31 := by omega
    rw [harg]
  · simp only [hp, ↓reduceIte]
    rw [gather_sum _ _ _ _ _ _ _ h1 (by omega)]
    refine sum_congr rfl fun i _ => ?_
    simp only [eqTable_eq, cacheEq_eq]
    have harg : (2 * (s / 2 + off + i) + 1) % 31 = (s + 2 * (off + i)) % 31 := by omega
    rw [harg]

private theorem prepareGather_get_lt (n : Nat) (f : Nat → FE2) (i : Nat) (hi : i < n) :
    (prepareGather n f).getD i gf0 = prepareGatherFactor (f i) := by
  rw [prepareGather_eq_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some]

private theorem dyadic_trees_eq (p : List FE2) (hp : p.length = 5)
    (lsArr : Array FE2) (ls : Nat → FE2) (hls : ∀ t < 31, lsArr.getD t 0 = ls t) :
    let dw := mkDyadicWeights2L p
    let lsDiff2GF := prepareGather 31 fun t => lsArr.getD t 0 + lsArr.getD ((t + 2) % 31) 0
    let b2 := dyadicStepGF dw.u0GF lsArr lsDiff2GF
    let b4 := dyadicStep dw.u1GF b2 4
    let b8 := dyadicStep dw.u2GF b4 8
    let b16 := dyadicStep dw.u3GF b8 16
    let tot16 := dyadicScale dw.c4GF b16 0
    let tot4 := dyadicScale dw.vblkGF b4 1
    (∀ t < 31, b2.getD t 0 = ∑ r ∈ range 2, eqAtFB (p.take 1) r * ls ((t + 2 * r) % 31)) ∧
    (∀ t < 31, b4.getD t 0 = ∑ r ∈ range 4, eqAtFB (p.take 2) r * ls ((t + 2 * r) % 31)) ∧
    (∀ t < 31, b8.getD t 0 = ∑ r ∈ range 8, eqAtFB (p.take 3) r * ls ((t + 2 * r) % 31)) ∧
    (∀ t < 31, tot16.getD t 0 = dsum p ls t 0 16) ∧
    (∀ t < 31, tot4.getD t 0 = dsum p ls t 16 20) := by
  have hp5 := list_eq5 p hp
  set u0 := p.getD 0 0; set u1 := p.getD 1 0; set u2 := p.getD 2 0
  set u3 := p.getD 3 0; set u4 := p.getD 4 0
  have ht1 : p.take 1 = [u0] := by rw [hp5]; rfl
  have ht2 : p.take 2 = [u0, u1] := by rw [hp5]; rfl
  have ht3 : p.take 3 = [u0, u1, u2] := by rw [hp5]; rfl
  have ht4 : p.take 4 = [u0, u1, u2, u3] := by rw [hp5]; rfl
  have hev := eqAtFB_drop_eval p hp
  dsimp only
  set dw := mkDyadicWeights2L p
  set lsDiff2GF := prepareGather 31 fun t => lsArr.getD t 0 + lsArr.getD ((t + 2) % 31) 0
  set b2 := dyadicStepGF dw.u0GF lsArr lsDiff2GF
  set b4 := dyadicStep dw.u1GF b2 4
  set b8 := dyadicStep dw.u2GF b4 8
  set b16 := dyadicStep dw.u3GF b8 16
  set tot16 := dyadicScale dw.c4GF b16 0
  set tot4 := dyadicScale dw.vblkGF b4 1
  have hu0 : dw.u0GF = prepareGatherFactor u0 := rfl
  have hu1 : dw.u1GF = prepareGatherFactor u1 := rfl
  have hu2 : dw.u2GF = prepareGatherFactor u2 := rfl
  have hu3 : dw.u3GF = prepareGatherFactor u3 := rfl
  have hc4 : dw.c4GF = prepareGatherFactor (1 + u4) := rfl
  have hvblk : dw.vblkGF = prepareGatherFactor (u4 * ((1 + u3) * (1 + u2))) := by
    simp only [dw, mkDyadicWeights2L, m2N_eq, u2, u3, u4]
  have hb1 : ∀ t < 31, lsArr.getD t 0 = ∑ r ∈ range (2 ^ ([] : List FE2).length), eqAtFB [] r * ls ((t + 2 * r) % 31) := by
    intro t ht; simp [hls t ht, eqAtFB_eq, eqAtF, Nat.mod_eq_of_lt ht]
  have hb2 : ∀ t < 31, b2.getD t 0 = ∑ r ∈ range 2, eqAtFB (p.take 1) r * ls ((t + 2 * r) % 31) := by
    intro t ht
    change (dyadicStepGF dw.u0GF lsArr lsDiff2GF).getD t 0 = _
    rw [dyadicStepGF_get _ _ _ t ht, hu0,
      show lsDiff2GF.getD t gf0 = prepareGatherFactor (lsArr.getD t 0 + lsArr.getD ((t + 2) % 31) 0) from
        prepareGather_get_lt 31 _ t ht,
      multiplyGatherFactors_eq, fin_m2U_eq]
    have hstep := dyadic_step_sum u0 (fun i => lsArr.getD i 0) ls [] hb1 t ht
    simpa [ht1] using hstep
  have hb4 : ∀ t < 31, b4.getD t 0 = ∑ r ∈ range 4, eqAtFB (p.take 2) r * ls ((t + 2 * r) % 31) := by
    intro t ht
    change (dyadicStep dw.u1GF b2 4).getD t 0 = _
    rw [dyadicStep_get _ _ 4 (by decide) t ht, hu1, multiplyGatherFactors_eq, fin_m2U_eq]
    have hstep := dyadic_step_sum u1 (fun i => b2.getD i 0) ls [u0] (by simpa [ht1] using hb2) t ht
    simpa [ht2] using hstep
  have hb8 : ∀ t < 31, b8.getD t 0 = ∑ r ∈ range 8, eqAtFB (p.take 3) r * ls ((t + 2 * r) % 31) := by
    intro t ht
    change (dyadicStep dw.u2GF b4 8).getD t 0 = _
    rw [dyadicStep_get _ _ 8 (by decide) t ht, hu2, multiplyGatherFactors_eq, fin_m2U_eq]
    have hstep := dyadic_step_sum u2 (fun i => b4.getD i 0) ls [u0, u1] (by simpa [ht2] using hb4) t ht
    simpa [ht3] using hstep
  have hb16 : ∀ t < 31, b16.getD t 0 = ∑ r ∈ range 16, eqAtFB (p.take 4) r * ls ((t + 2 * r) % 31) := by
    intro t ht
    change (dyadicStep dw.u3GF b8 16).getD t 0 = _
    rw [dyadicStep_get _ _ 16 (by decide) t ht, hu3, multiplyGatherFactors_eq, fin_m2U_eq]
    have hstep := dyadic_step_sum u3 (fun i => b8.getD i 0) ls [u0, u1, u2] (by simpa [ht3] using hb8) t ht
    simpa [ht4] using hstep
  have htot16 : ∀ t < 31, tot16.getD t 0 = dsum p ls t 0 16 := by
    intro t ht
    change (dyadicScale dw.c4GF b16 0).getD t 0 = _
    rw [dyadicScale_get _ _ 0 (by decide) t ht, hc4, multiplyGatherFactors_eq, fin_m2U_eq,
      show (t + 0) % 31 = t by omega, hb16 t ht, ← hev.hc4]
    have hblk := block_sum_eq p ls 4 0 t (by omega)
    simpa [Nat.mod_eq_of_lt ht] using hblk
  have htot4 : ∀ t < 31, tot4.getD t 0 = dsum p ls t 16 20 := by
    intro t ht
    change (dyadicScale dw.vblkGF b4 1).getD t 0 = _
    rw [dyadicScale_get _ _ 1 (by decide) t ht, hvblk, multiplyGatherFactors_eq, fin_m2U_eq,
      show (t + 1) % 31 = (t + 32) % 31 by omega, hb4 _ (Nat.mod_lt _ (by decide)), ← hev.hvblk]
    have hblk := block_sum_eq p ls 2 4 t (by omega)
    simpa using hblk
  exact ⟨hb2, hb4, hb8, htot16, htot4⟩

private theorem dyadicPrefix_eq (p : List FE2) (hp : p.length = 5)
    (lsArr : Array FE2) (ls : Nat → FE2) (hls : ∀ t < 31, lsArr.getD t 0 = ls t)
    (b2 b4 b8 tot16 : Array FE2)
    (hb2 : ∀ t < 31, b2.getD t 0 = ∑ r ∈ range 2, eqAtFB (p.take 1) r * ls ((t + 2 * r) % 31))
    (hb4 : ∀ t < 31, b4.getD t 0 = ∑ r ∈ range 4, eqAtFB (p.take 2) r * ls ((t + 2 * r) % 31))
    (hb8 : ∀ t < 31, b8.getD t 0 = ∑ r ∈ range 8, eqAtFB (p.take 3) r * ls ((t + 2 * r) % 31))
    (htot16 : ∀ t < 31, tot16.getD t 0 = dsum p ls t 0 16)
    (s : Nat) (hs : s < 31) :
    let m1 := (32 - s) / 2
    let res := dyadicPrefix (mkDyadicWeights2L p) (prepareGather 31 fun t => lsArr.getD t 0) b2 b4 b8 tot16 s
    res.1 = dsum p ls s 0 m1 ∧ res.2 = dsum p ls s m1 16 := by
  have hev := eqAtFB_drop_eval p hp
  have hlsGF (t : Nat) (ht : t < 31) :
      (prepareGather 31 fun i => lsArr.getD i 0).getD t gf0 = prepareGatherFactor (ls t) := by
    rw [prepareGather_get_lt 31 _ t ht, hls t ht]
  have hB1 (m off : Nat) (hm : off = (2 * m) % 31) :
      eqAtFB p m * ls ((s + off) % 31) = dsum p ls s m (m + 1) := by
    rw [dsum_single, show (s + off) % 31 = (s + 2 * m) % 31 by rw [hm, Nat.add_mod_mod]]
  have hB2 (q off : Nat) (hq : off = (2 * (q * 2)) % 31) :
      eqAtFB (p.drop 1) q * b2.getD ((s + off) % 31) 0 = dsum p ls s (q * 2) (q * 2 + 2) := by
    rw [hb2 _ (Nat.mod_lt _ (by decide)), show (s + off) % 31 = (s + 2 * (q * 2)) % 31 by rw [hq, Nat.add_mod_mod]]
    simpa using block_sum_eq p ls 1 q s (by omega)
  have hB4 (q off : Nat) (hq : off = (2 * (q * 4)) % 31) :
      eqAtFB (p.drop 2) q * b4.getD ((s + off) % 31) 0 = dsum p ls s (q * 4) (q * 4 + 4) := by
    rw [hb4 _ (Nat.mod_lt _ (by decide)), show (s + off) % 31 = (s + 2 * (q * 4)) % 31 by rw [hq, Nat.add_mod_mod]]
    simpa using block_sum_eq p ls 2 q s (by omega)
  have hB8 : eqAtFB (p.drop 3) 0 * b8.getD s 0 = dsum p ls s 0 8 := by
    rw [hb8 s hs]
    simpa [Nat.mod_eq_of_lt hs] using block_sum_eq p ls 3 0 s (by omega)
  dsimp only [dyadicPrefix, mkDyadicWeights2L]
  set m1 := (32 - s) / 2
  rcases (show m1 = 16 ∨ m1 = 15 ∨ m1 = 14 ∨ m1 = 13 ∨ m1 = 12 ∨ m1 = 11 ∨ m1 = 10 ∨ m1 = 9 ∨
               m1 = 8 ∨ m1 = 7 ∨ m1 = 6 ∨ m1 = 5 ∨ m1 = 4 ∨ m1 = 3 ∨ m1 = 2 ∨ m1 = 1 by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simp only [h, ↓reduceIte]; rw [htot16 s hs]; exact ⟨rfl, (dsum_zero p ls s 16).symm⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, idx31_eq s 30 hs (by decide),
      hlsGF _ (Nat.mod_lt _ (by decide)), mulGF2_eq, m2N_eq]
    rw [← hev.hw15, hB1 15 30 (by decide)]
    exact ⟨dsum_compl_left p ls s 0 15 16 (by decide) (by decide), rfl⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, idx31_eq s 28 hs (by decide),
      mulGFF_eq, m2N_eq]
    rw [← hev.hw14_15, hB2 7 28 (by decide)]
    exact ⟨dsum_compl_left p ls s 0 14 16 (by decide) (by decide), rfl⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, idx31_eq s 28 hs (by decide),
      idx31_eq s 26 hs (by decide), hlsGF _ (Nat.mod_lt _ (by decide)), mulGF2_eq, mulGFF_eq, m2N_eq]
    rw [← hev.hw14_15, hB2 7 28 (by decide), ← hev.hw13, hB1 13 26 (by decide),
      add_comm (dsum p ls s 14 16), dsum_split p ls s 13 14 16 (by decide) (by decide)]
    exact ⟨dsum_compl_left p ls s 0 13 16 (by decide) (by decide), rfl⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, idx31_eq s 24 hs (by decide),
      mulGFF_eq, m2N_eq]
    rw [← hev.hw12_15, hB4 3 24 (by decide)]
    exact ⟨dsum_compl_left p ls s 0 12 16 (by decide) (by decide), rfl⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, idx31_eq s 24 hs (by decide),
      idx31_eq s 22 hs (by decide), hlsGF _ (Nat.mod_lt _ (by decide)), mulGF2_eq, mulGFF_eq, m2N_eq]
    rw [← hev.hw12_15, hB4 3 24 (by decide), ← hev.hw11, hB1 11 22 (by decide),
      add_comm (dsum p ls s 12 16), dsum_split p ls s 11 12 16 (by decide) (by decide)]
    exact ⟨dsum_compl_left p ls s 0 11 16 (by decide) (by decide), rfl⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, idx31_eq s 24 hs (by decide),
      idx31_eq s 20 hs (by decide), mulGFF_eq, m2N_eq]
    rw [← hev.hw12_15, hB4 3 24 (by decide), ← hev.hw10_11, hB2 5 20 (by decide),
      add_comm (dsum p ls s 12 16), dsum_split p ls s 10 12 16 (by decide) (by decide)]
    exact ⟨dsum_compl_left p ls s 0 10 16 (by decide) (by decide), rfl⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, idx31_eq s 16 hs (by decide),
      hlsGF _ (Nat.mod_lt _ (by decide)), mulGF2_eq, mulGFF_eq, m2N_eq]
    rw [← hev.hw0_7, hB8, ← hev.hw8, hB1 8 16 (by decide),
      dsum_split p ls s 0 8 9 (by decide) (by decide)]
    exact ⟨rfl, dsum_compl_right p ls s 0 9 16 (by decide) (by decide)⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, mulGFF_eq, m2N_eq]
    rw [← hev.hw0_7, hB8]
    exact ⟨rfl, dsum_compl_right p ls s 0 8 16 (by decide) (by decide)⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, idx31_eq s 14 hs (by decide),
      hlsGF _ (Nat.mod_lt _ (by decide)), mulGF2_eq, mulGFF_eq, m2N_eq]
    rw [← hev.hw7, ← hev.hw0_7, hB8, hB1 7 14 (by decide),
      dsum_compl_left p ls s 0 7 8 (by decide) (by decide)]
    exact ⟨rfl, dsum_compl_right p ls s 0 7 16 (by decide) (by decide)⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, idx31_eq s 8 hs (by decide),
      mulGFF_eq, m2N_eq]
    rw [← hev.hw0_3, show b4.getD s 0 = b4.getD ((s + 0) % 31) 0 by simp [Nat.mod_eq_of_lt hs],
      hB4 0 0 (by decide), ← hev.hw4_5, hB2 2 8 (by decide),
      dsum_split p ls s 0 4 6 (by decide) (by decide)]
    exact ⟨rfl, dsum_compl_right p ls s 0 6 16 (by decide) (by decide)⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, idx31_eq s 8 hs (by decide),
      hlsGF _ (Nat.mod_lt _ (by decide)), mulGF2_eq, mulGFF_eq, m2N_eq]
    rw [← hev.hw0_3, show b4.getD s 0 = b4.getD ((s + 0) % 31) 0 by simp [Nat.mod_eq_of_lt hs],
      hB4 0 0 (by decide), ← hev.hw4, hB1 4 8 (by decide),
      dsum_split p ls s 0 4 5 (by decide) (by decide)]
    exact ⟨rfl, dsum_compl_right p ls s 0 5 16 (by decide) (by decide)⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, mulGFF_eq, m2N_eq]
    rw [← hev.hw0_3, show b4.getD s 0 = b4.getD ((s + 0) % 31) 0 by simp [Nat.mod_eq_of_lt hs],
      hB4 0 0 (by decide)]
    exact ⟨rfl, dsum_compl_right p ls s 0 4 16 (by decide) (by decide)⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, idx31_eq s 4 hs (by decide),
      hlsGF _ (Nat.mod_lt _ (by decide)), mulGF2_eq, mulGFF_eq, m2N_eq]
    rw [← hev.hw0_1, show b2.getD s 0 = b2.getD ((s + 0) % 31) 0 by simp [Nat.mod_eq_of_lt hs],
      hB2 0 0 (by decide), ← hev.hw2, hB1 2 4 (by decide),
      dsum_split p ls s 0 2 3 (by decide) (by decide)]
    exact ⟨rfl, dsum_compl_right p ls s 0 3 16 (by decide) (by decide)⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, mulGFF_eq, m2N_eq]
    rw [← hev.hw0_1, show b2.getD s 0 = b2.getD ((s + 0) % 31) 0 by simp [Nat.mod_eq_of_lt hs],
      hB2 0 0 (by decide)]
    exact ⟨rfl, dsum_compl_right p ls s 0 2 16 (by decide) (by decide)⟩
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, htot16 s hs, hlsGF s hs, mulGF2_eq, m2N_eq]
    rw [← hev.hw0, show ls s = ls ((s + 0) % 31) by simp [Nat.mod_eq_of_lt hs],
      hB1 0 0 (by decide)]
    exact ⟨rfl, dsum_compl_right p ls s 0 1 16 (by decide) (by decide)⟩

private theorem dyadicTail4_eq (p : List FE2) (hp : p.length = 5)
    (lsArr : Array FE2) (ls : Nat → FE2) (hls : ∀ t < 31, lsArr.getD t 0 = ls t)
    (b2 tot4 : Array FE2)
    (hb2 : ∀ t < 31, b2.getD t 0 = ∑ r ∈ range 2, eqAtFB (p.take 1) r * ls ((t + 2 * r) % 31))
    (htot4 : ∀ t < 31, tot4.getD t 0 = dsum p ls t 16 20)
    (s : Nat) (hs : s < 31) :
    let m2 := min 20 ((63 - s) / 2)
    let res := dyadicTail4 (mkDyadicWeights2L p) (prepareGather 31 fun t => lsArr.getD t 0) b2 tot4 s
    res.1 = dsum p ls s 16 m2 ∧ res.2 = dsum p ls s m2 20 := by
  have hev := eqAtFB_drop_eval p hp
  have hlsGF (t : Nat) (ht : t < 31) :
      (prepareGather 31 fun i => lsArr.getD i 0).getD t gf0 = prepareGatherFactor (ls t) := by
    rw [prepareGather_get_lt 31 _ t ht, hls t ht]
  have hB1 (m off : Nat) (hm : off = (2 * m) % 31) :
      eqAtFB p m * ls ((s + off) % 31) = dsum p ls s m (m + 1) := by
    rw [dsum_single, show (s + off) % 31 = (s + 2 * m) % 31 by rw [hm, Nat.add_mod_mod]]
  have hB2 (q off : Nat) (hq : off = (2 * (q * 2)) % 31) :
      eqAtFB (p.drop 1) q * b2.getD ((s + off) % 31) 0 = dsum p ls s (q * 2) (q * 2 + 2) := by
    rw [hb2 _ (Nat.mod_lt _ (by decide)), show (s + off) % 31 = (s + 2 * (q * 2)) % 31 by rw [hq, Nat.add_mod_mod]]
    simpa using block_sum_eq p ls 1 q s (by omega)
  dsimp only [dyadicTail4, mkDyadicWeights2L]
  by_cases h23 : s ≤ 23
  · have hm2 : min 20 ((63 - s) / 2) = 20 := by omega
    simp only [h23, ↓reduceIte, hm2]; rw [htot4 s hs]
    exact ⟨rfl, (dsum_zero p ls s 20).symm⟩
  · by_cases h25 : s ≤ 25
    · have hm2 : min 20 ((63 - s) / 2) = 19 := by omega
      simp only [h23, h25, ↓reduceIte, htot4 s hs, hm2, idx31_eq s 7 hs (by decide),
        hlsGF _ (Nat.mod_lt _ (by decide)), mulGF2_eq, m2N_eq]
      rw [← hev.hv3, hB1 19 7 (by decide)]
      exact ⟨dsum_compl_left p ls s 16 19 20 (by decide) (by decide), rfl⟩
    · by_cases h27 : s ≤ 27
      · have hm2 : min 20 ((63 - s) / 2) = 18 := by omega
        simp only [h23, h25, h27, ↓reduceIte, htot4 s hs, hm2, idx31_eq s 5 hs (by decide),
          mulGFF_eq, m2N_eq]
        rw [← hev.hv2_3, hB2 9 5 (by decide)]
        exact ⟨dsum_compl_left p ls s 16 18 20 (by decide) (by decide), rfl⟩
      · by_cases h29 : s ≤ 29
        · have hm2 : min 20 ((63 - s) / 2) = 17 := by omega
          simp only [h23, h25, h27, h29, ↓reduceIte, htot4 s hs, hm2, idx31_eq s 1 hs (by decide),
            hlsGF _ (Nat.mod_lt _ (by decide)), mulGF2_eq, m2N_eq]
          rw [← hev.hv0, hB1 16 1 (by decide)]
          exact ⟨rfl, dsum_compl_right p ls s 16 17 20 (by decide) (by decide)⟩
        · have hm2 : min 20 ((63 - s) / 2) = 16 := by omega
          simp only [h23, h25, h27, h29, ↓reduceIte, hm2]; rw [htot4 s hs]
          exact ⟨(dsum_zero p ls s 16).symm, rfl⟩

private theorem dyadicBotGo_get (dw : DyadicWeights2L) (lsGF : Array GatherFactor)
    (b2 b4 b8 tot16 tot4 : Array FE2) :
    ∀ (rem s : Nat) (e0 q1a e1 e2 : Array FE2),
      rem = 31 - s → s ≤ 31 →
      e0.size = s → q1a.size = s → e1.size = s → e2.size = s →
      (∀ i < s,
        e0.getD i 0 = (dyadicPrefix dw lsGF b2 b4 b8 tot16 i).1 ∧
        q1a.getD i 0 = (dyadicPrefix dw lsGF b2 b4 b8 tot16 i).2 ∧
        e1.getD i 0 = (dyadicPrefix dw lsGF b2 b4 b8 tot16 i).2 + (dyadicTail4 dw lsGF b2 tot4 i).1 ∧
        e2.getD i 0 = (dyadicTail4 dw lsGF b2 tot4 i).2) →
      (∀ i < 31,
        (dyadicBotGo dw lsGF b2 b4 b8 tot16 tot4 s e0 q1a e1 e2).e0.getD i 0 = (dyadicPrefix dw lsGF b2 b4 b8 tot16 i).1 ∧
        (dyadicBotGo dw lsGF b2 b4 b8 tot16 tot4 s e0 q1a e1 e2).q1a.getD i 0 = (dyadicPrefix dw lsGF b2 b4 b8 tot16 i).2 ∧
        (dyadicBotGo dw lsGF b2 b4 b8 tot16 tot4 s e0 q1a e1 e2).e1.getD i 0 = (dyadicPrefix dw lsGF b2 b4 b8 tot16 i).2 + (dyadicTail4 dw lsGF b2 tot4 i).1 ∧
        (dyadicBotGo dw lsGF b2 b4 b8 tot16 tot4 s e0 q1a e1 e2).e2.getD i 0 = (dyadicTail4 dw lsGF b2 tot4 i).2) := by
  intro rem
  induction rem with
  | zero =>
    intro s e0 q1a e1 e2 hrem hs _ _ _ _ hinv i hi
    have hs31 : s = 31 := by omega
    subst hs31
    rw [dyadicBotGo, dite_eq_right (by decide)]
    exact hinv i hi
  | succ rem ih =>
    intro s e0 q1a e1 e2 hrem hs he0 hq1 he1 he2 hinv i hi
    have hlt : s < 31 := by omega
    rw [dyadicBotGo, dite_eq_left hlt]
    exact ih (s + 1) _ _ _ _ (by omega) (by omega) (by simp [he0]) (by simp [hq1]) (by simp [he1]) (by simp [he2])
      (fun j hj =>
        ⟨array_push_getD_eq e0 _ s _ he0 (fun u hu => (hinv u hu).1) rfl j hj,
         array_push_getD_eq q1a _ s _ hq1 (fun u hu => (hinv u hu).2.1) rfl j hj,
         array_push_getD_eq e1 _ s _ he1 (fun u hu => (hinv u hu).2.2.1) rfl j hj,
         array_push_getD_eq e2 _ s _ he2 (fun u hu => (hinv u hu).2.2.2) rfl j hj⟩) i hi

private theorem dyadicTopGo_get (dw : DyadicWeights2L) (lsGF : Array GatherFactor)
    (b2 b4 b8 tot16 tot4 : Array FE2) :
    ∀ (rem s : Nat) (e0 e1 e2 : Array FE2),
      rem = 31 - s → s ≤ 31 →
      e0.size = s → e1.size = s → e2.size = s →
      (∀ i < s,
        e0.getD i 0 = (dyadicPrefix dw lsGF b2 b4 b8 tot16 i).1 ∧
        e1.getD i 0 = (dyadicPrefix dw lsGF b2 b4 b8 tot16 i).2 + (dyadicTail4 dw lsGF b2 tot4 i).1 ∧
        e2.getD i 0 = (dyadicTail4 dw lsGF b2 tot4 i).2) →
      (∀ i < 31,
        (dyadicTopGo dw lsGF b2 b4 b8 tot16 tot4 s e0 e1 e2).e0.getD i 0 = (dyadicPrefix dw lsGF b2 b4 b8 tot16 i).1 ∧
        (dyadicTopGo dw lsGF b2 b4 b8 tot16 tot4 s e0 e1 e2).e1.getD i 0 = (dyadicPrefix dw lsGF b2 b4 b8 tot16 i).2 + (dyadicTail4 dw lsGF b2 tot4 i).1 ∧
        (dyadicTopGo dw lsGF b2 b4 b8 tot16 tot4 s e0 e1 e2).e2.getD i 0 = (dyadicTail4 dw lsGF b2 tot4 i).2) := by
  intro rem
  induction rem with
  | zero =>
    intro s e0 e1 e2 hrem hs _ _ _ hinv i hi
    have hs31 : s = 31 := by omega
    subst hs31
    rw [dyadicTopGo, dite_eq_right (by decide)]
    exact hinv i hi
  | succ rem ih =>
    intro s e0 e1 e2 hrem hs he0 he1 he2 hinv i hi
    have hlt : s < 31 := by omega
    rw [dyadicTopGo, dite_eq_left hlt]
    exact ih (s + 1) _ _ _ (by omega) (by omega) (by simp [he0]) (by simp [he1]) (by simp [he2])
      (fun j hj =>
        ⟨array_push_getD_eq e0 _ s _ he0 (fun u hu => (hinv u hu).1) rfl j hj,
         array_push_getD_eq e1 _ s _ he1 (fun u hu => (hinv u hu).2.1) rfl j hj,
         array_push_getD_eq e2 _ s _ he2 (fun u hu => (hinv u hu).2.2) rfl j hj⟩) i hi

private theorem mod31DyadicBot_get (p : List FE2) (hp : p.length = 5)
    (lsArr : Array FE2) (ls : Nat → FE2) (hls : ∀ t < 31, lsArr.getD t 0 = ls t)
    (s : Nat) (hs : s < 31) :
    let dw := mkDyadicWeights2L p
    let lsGF := prepareGather 31 fun t => lsArr.getD t 0
    let lsDiff2GF := prepareGather 31 fun t => lsArr.getD t 0 + lsArr.getD ((t + 2) % 31) 0
    let mb := mod31DyadicBot dw lsArr lsGF lsDiff2GF
    let ref := mod31Table16 (prepareGather 20 (eqTable p).read)
      (prepareGather 50 fun j => ls ((2 * j) % 31))
      (prepareGather 50 fun j => ls ((2 * j + 1) % 31))
    mb.e0.getD s 0 = (ref.1.getD s (0, 0, 0)).1 ∧
    mb.q1a.getD s 0 = (ref.2.getD s (0, 0)).2 ∧
    mb.e1.getD s 0 = (ref.1.getD s (0, 0, 0)).2.1 ∧
    mb.e2.getD s 0 = (ref.1.getD s (0, 0, 0)).2.2 ∧
    mb.e0.getD s 0 = (ref.2.getD s (0, 0)).1 := by
  dsimp only [mod31DyadicBot]
  have htr := dyadic_trees_eq p hp lsArr ls hls
  set dw := mkDyadicWeights2L p
  set lsGF := prepareGather 31 fun t => lsArr.getD t 0
  set lsDiff2GF := prepareGather 31 fun t => lsArr.getD t 0 + lsArr.getD ((t + 2) % 31) 0
  set b2 := dyadicStepGF dw.u0GF lsArr lsDiff2GF
  set b4 := dyadicStep dw.u1GF b2 4
  set b8 := dyadicStep dw.u2GF b4 8
  set b16 := dyadicStep dw.u3GF b8 16
  set tot16 := dyadicScale dw.c4GF b16 0
  set tot4 := dyadicScale dw.vblkGF b4 1
  have hgo := dyadicBotGo_get dw lsGF b2 b4 b8 tot16 tot4
    31 0 (Array.mkEmpty 31) (Array.mkEmpty 31) (Array.mkEmpty 31) (Array.mkEmpty 31)
    rfl (by decide) rfl rfl rfl rfl (fun _ hi => by omega) s hs
  rw [hgo.1, hgo.2.1, hgo.2.2.1, hgo.2.2.2]
  have hpre := dyadicPrefix_eq p hp lsArr ls hls b2 b4 b8 tot16 htr.1 htr.2.1 htr.2.2.1 htr.2.2.2.1 s hs
  have ht4 := dyadicTail4_eq p hp lsArr ls hls b2 tot4 htr.1 htr.2.2.2.2 s hs
  dsimp only [mod31Table16, mod31Entry16]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn,
    dite_eq_left hs, Option.map_some, Option.getD_some]
  set m1 := (32 - s) / 2
  set m2 := min 20 ((63 - s) / 2)
  have hd0 : dotGFArr (prepareGather 20 (eqTable p).read)
      (if s % 2 = 0 then prepareGather 50 fun j => ls ((2 * j) % 31)
       else prepareGather 50 fun j => ls ((2 * j + 1) % 31)) 0 (s / 2) m1 = dsum p ls s 0 m1 := by
    simpa [Nat.add_zero, Nat.zero_add] using dotGFArr_mod31_eq_dsum p ls s 0 m1 hs (by omega)
  have hd1a : dotGFArr (prepareGather 20 (eqTable p).read)
      (if s % 2 = 0 then prepareGather 50 fun j => ls ((2 * j) % 31)
       else prepareGather 50 fun j => ls ((2 * j + 1) % 31)) m1 (s / 2 + m1) (16 - m1) = dsum p ls s m1 16 := by
    simpa [show m1 + (16 - m1) = 16 by omega] using dotGFArr_mod31_eq_dsum p ls s m1 (16 - m1) hs (by omega)
  have hd1b : (if 16 < m2 then dotGFArr (prepareGather 20 (eqTable p).read)
      (if s % 2 = 0 then prepareGather 50 fun j => ls ((2 * j) % 31)
       else prepareGather 50 fun j => ls ((2 * j + 1) % 31)) 16 (s / 2 + 16) (m2 - 16) else 0) = dsum p ls s 16 m2 := by
    by_cases h : 16 < m2
    · rw [ite_eq_left h]
      simpa [show 16 + (m2 - 16) = m2 by omega] using dotGFArr_mod31_eq_dsum p ls s 16 (m2 - 16) hs (by omega)
    · have he : m2 = 16 := by omega
      rw [ite_eq_right h, he, dsum_zero]
  have hd2 : (if m2 < 20 then dotGFArr (prepareGather 20 (eqTable p).read)
      (if s % 2 = 0 then prepareGather 50 fun j => ls ((2 * j) % 31)
       else prepareGather 50 fun j => ls ((2 * j + 1) % 31)) m2 (s / 2 + m2) (20 - m2) else 0) = dsum p ls s m2 20 := by
    by_cases h : m2 < 20
    · rw [ite_eq_left h]
      simpa [show m2 + (20 - m2) = 20 by omega] using dotGFArr_mod31_eq_dsum p ls s m2 (20 - m2) hs (by omega)
    · have he : m2 = 20 := by omega
      rw [ite_eq_right h, he, dsum_zero]
  rw [hd0, hd1a, hd1b, hd2, hpre.1, hpre.2, ht4.1, ht4.2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem mod31DyadicTop_get (p : List FE2) (hp : p.length = 5)
    (lsArr : Array FE2) (ls : Nat → FE2) (hls : ∀ t < 31, lsArr.getD t 0 = ls t)
    (s : Nat) (hs : s < 31) :
    let dw := mkDyadicWeights2L p
    let lsGF := prepareGather 31 fun t => lsArr.getD t 0
    let lsDiff2GF := prepareGather 31 fun t => lsArr.getD t 0 + lsArr.getD ((t + 2) % 31) 0
    let mt := mod31DyadicTop dw lsArr lsGF lsDiff2GF
    let ref := mod31Table (prepareGather 20 (eqTable p).read)
      (prepareGather 50 fun j => ls ((2 * j) % 31))
      (prepareGather 50 fun j => ls ((2 * j + 1) % 31))
    mt.e0.getD s 0 = (ref.getD s (0, 0, 0)).1 ∧
    mt.e1.getD s 0 = (ref.getD s (0, 0, 0)).2.1 ∧
    mt.e2.getD s 0 = (ref.getD s (0, 0, 0)).2.2 := by
  dsimp only [mod31DyadicTop]
  have htr := dyadic_trees_eq p hp lsArr ls hls
  set dw := mkDyadicWeights2L p
  set lsGF := prepareGather 31 fun t => lsArr.getD t 0
  set lsDiff2GF := prepareGather 31 fun t => lsArr.getD t 0 + lsArr.getD ((t + 2) % 31) 0
  set b2 := dyadicStepGF dw.u0GF lsArr lsDiff2GF
  set b4 := dyadicStep dw.u1GF b2 4
  set b8 := dyadicStep dw.u2GF b4 8
  set b16 := dyadicStep dw.u3GF b8 16
  set tot16 := dyadicScale dw.c4GF b16 0
  set tot4 := dyadicScale dw.vblkGF b4 1
  have hgo := dyadicTopGo_get dw lsGF b2 b4 b8 tot16 tot4
    31 0 (Array.mkEmpty 31) (Array.mkEmpty 31) (Array.mkEmpty 31)
    rfl (by decide) rfl rfl rfl (fun _ hi => by omega) s hs
  rw [hgo.1, hgo.2.1, hgo.2.2]
  have hpre := dyadicPrefix_eq p hp lsArr ls hls b2 b4 b8 tot16 htr.1 htr.2.1 htr.2.2.1 htr.2.2.2.1 s hs
  have ht4 := dyadicTail4_eq p hp lsArr ls hls b2 tot4 htr.1 htr.2.2.2.2 s hs
  dsimp only [mod31Table, mod31Entry]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hs, Option.getD_some]
  set m1 := (32 - s) / 2
  set m2 := min 20 ((63 - s) / 2)
  have hd0 : dotGFArr (prepareGather 20 (eqTable p).read)
      (if s % 2 = 0 then prepareGather 50 fun j => ls ((2 * j) % 31)
       else prepareGather 50 fun j => ls ((2 * j + 1) % 31)) 0 (s / 2) m1 = dsum p ls s 0 m1 := by
    simpa [Nat.add_zero, Nat.zero_add] using dotGFArr_mod31_eq_dsum p ls s 0 m1 hs (by omega)
  have hd1 : dotGFArr (prepareGather 20 (eqTable p).read)
      (if s % 2 = 0 then prepareGather 50 fun j => ls ((2 * j) % 31)
       else prepareGather 50 fun j => ls ((2 * j + 1) % 31)) m1 (s / 2 + m1) (m2 - m1) = dsum p ls s m1 m2 := by
    simpa [show m1 + (m2 - m1) = m2 by omega] using dotGFArr_mod31_eq_dsum p ls s m1 (m2 - m1) hs (by omega)
  have hd2 : (if m2 < 20 then dotGFArr (prepareGather 20 (eqTable p).read)
      (if s % 2 = 0 then prepareGather 50 fun j => ls ((2 * j) % 31)
       else prepareGather 50 fun j => ls ((2 * j + 1) % 31)) m2 (s / 2 + m2) (20 - m2) else 0) = dsum p ls s m2 20 := by
    by_cases h : m2 < 20
    · rw [ite_eq_left h]
      simpa [show m2 + (20 - m2) = 20 by omega] using dotGFArr_mod31_eq_dsum p ls s m2 (20 - m2) hs (by omega)
    · have he : m2 = 20 := by omega
      rw [ite_eq_right h, he, dsum_zero]
  rw [hd0, hd1, hd2, hpre.1, hpre.2, ht4.1, ht4.2, dsum_split p ls s m1 16 m2 (by omega) (by omega)]
  exact ⟨rfl, rfl, rfl⟩

attribute [local irreducible] mkDyadicWeights2L mod31DyadicBot mod31DyadicTop dyadicStepGF dyadicStep dyadicScale dyadicPrefix dyadicTail4

private theorem digitPair_snoc (n : Nat) (r base : List FE2) (x : FE2)
    (hr : n + 1 ≤ r.length) (hb : base.length = n) :
    digitPair (n + 1) r (base ++ [x]) = digitPair n r base * (1 + r.getD n 0 + x) := by
  induction n generalizing r base with
  | zero =>
    cases base with
    | nil =>
      cases r with
      | nil => simp at hr
      | cons a rs => simp [digitPair, m2B_mul]
    | cons _ _ => simp at hb
  | succ m ih =>
    cases base with
    | nil => simp at hb
    | cons b bs =>
      cases r with
      | nil => simp at hr
      | cons a rs =>
        simp only [List.cons_append, digitPair, m2B_mul]
        rw [ih rs bs (by simpa using hr) (by simpa using hb), mul_assoc]
        rfl

private def dTriples2L (cTab : Array (FE2 × FE2 × FE2)) (r6 : FE2) : Array Triple2L :=
  Array.ofFn fun s : Fin 31 =>
    let e0 := cTab.getD s.val (0, 0, 0)
    if s.val < 30 then
      let e1 := cTab.getD (s.val + 1) (0, 0, 0)
      let x0 := e0.1 + m2B r6 (e0.1 + e1.1)
      let x1 := e0.2.1 + m2B r6 (e0.2.1 + e1.2.1)
      let c := if s.val < 23 then gf0 else prepareGatherFactor (e0.2.2 + m2B r6 (e0.2.2 + e1.2.2))
      mkTriple2L (prepareGatherFactor x0) (prepareGatherFactor x1) c
    else
      let e1 := cTab.getD 0 (0, 0, 0)
      let x0 := e0.1 + m2B r6 e0.1
      let x1 := e0.2.1 + m2B r6 (e0.2.1 + e1.1)
      let x2 := e0.2.2 + m2B r6 (e0.2.2 + e1.2.1)
      mkTriple2L (prepareGatherFactor x0) (prepareGatherFactor x1) (prepareGatherFactor x2)



private def dTriplesLoop (e0 e1 e2 : @& Array FE2) (h0 : 31 ≤ e0.size) (h1 : 31 ≤ e1.size) (h2 : 31 ≤ e2.size)
    (r6GF : @& GatherFactor) (s : USize) (hs : s.toNat ≤ 31) (out : Array Triple2L) : Array Triple2L :=
  if hlt : s < (31 : USize) then
    have hs31 : s.toNat < 31 := by
      have := USize.lt_iff_toNat_lt.mp hlt; rw [u31_toNat] at this; exact this
    have hs1 : (s + 1).toNat = s.toNat + 1 := usize_toNat_add_one s (by omega)
    let a0 := e0.uget s (by omega)
    let b0 := e1.uget s (by omega)
    let a1 := if h30 : s < (30 : USize) then
      have : s.toNat < 30 := by
        have := USize.lt_iff_toNat_lt.mp h30; rw [u30_toNat] at this; exact this
      e0.uget (s + 1) (by omega)
    else 0
    let b1 := if h30 : s < (30 : USize) then
      have : s.toNat < 30 := by
        have := USize.lt_iff_toNat_lt.mp h30; rw [u30_toNat] at this; exact this
      e1.uget (s + 1) (by omega)
    else e0.uget 0 (by rw [USize.toNat_zero]; omega)
    let x0 := a0 + mulGFF r6GF (a0 + a1)
    let x1 := b0 + mulGFF r6GF (b0 + b1)
    let c := if s < (23 : USize) then gf0 else
      let c0 := e2.uget s (by omega)
      let c1 := if h30 : s < (30 : USize) then
        have : s.toNat < 30 := by
          have := USize.lt_iff_toNat_lt.mp h30; rw [u30_toNat] at this; exact this
        e2.uget (s + 1) (by omega)
      else e1.uget 0 (by rw [USize.toNat_zero]; omega)
      prepareGatherFactor (c0 + mulGFF r6GF (c0 + c1))
    dTriplesLoop e0 e1 e2 h0 h1 h2 r6GF (s + 1) (by omega)
      (out.push (mkTriple2L (prepareGatherFactor x0) (prepareGatherFactor x1) c))
  else out
termination_by 31 - s.toNat
decreasing_by omega

private theorem dTriplesLoop_spec (e0 e1 e2 : Array FE2) (cTab : Array (FE2 × FE2 × FE2)) (r6 : FE2)
    (h0 : 31 ≤ e0.size) (h1 : 31 ≤ e1.size) (h2 : 31 ≤ e2.size)
    (he : ∀ s < 31, e0.getD s 0 = (cTab.getD s (0, 0, 0)).1 ∧
                    e1.getD s 0 = (cTab.getD s (0, 0, 0)).2.1 ∧
                    e2.getD s 0 = (cTab.getD s (0, 0, 0)).2.2) :
    ∀ (rem : Nat) (s : USize) (hs : s.toNat ≤ 31) (out : Array Triple2L),
      rem = 31 - s.toNat → (hsz : out.size = s.toNat) →
      (∀ j (hj : j < s.toNat), out[j]'(by omega) = (dTriples2L cTab r6)[j]'(by simp [dTriples2L]; omega)) →
      let res := dTriplesLoop e0 e1 e2 h0 h1 h2 (prepareGatherFactor r6) s hs out
      res.size = 31 ∧
      ∀ j (hj : j < 31) (hr : j < res.size), res[j]'hr = (dTriples2L cTab r6)[j]'(by simp [dTriples2L]; exact hj) := by
  intro rem
  induction rem with
  | zero =>
    intro s hs out hrem hsz hinv
    have hge : ¬ s < (31 : USize) := by
      intro h; have := USize.lt_iff_toNat_lt.mp h; rw [u31_toNat] at this; omega
    dsimp only
    rw [dTriplesLoop, dite_eq_right hge]
    exact ⟨by omega, fun j hj _ => hinv j (by omega)⟩
  | succ rem ih =>
    intro s hs out hrem hsz hinv
    have hs31 : s.toNat < 31 := by omega
    have hlt : s < (31 : USize) := USize.lt_iff_toNat_lt.mpr (by rw [u31_toNat]; omega)
    have hs1 : (s + 1).toNat = s.toNat + 1 := usize_toNat_add_one s (by omega)
    dsimp only
    rw [dTriplesLoop, dite_eq_left hlt]
    apply ih (s + 1) (by omega) _ (by omega) (by simp [hsz, hs1])
    intro j hj
    by_cases hjs : j < s.toNat
    · rw [Array.getElem_push_lt (by omega)]; exact hinv j hjs
    · have hje : j = s.toNat := by omega
      subst hje
      rw [Array.getElem_push, dite_eq_right (by omega)]
      have hdt : (dTriples2L cTab r6)[s.toNat]'(by simp [dTriples2L]; exact hs31) =
          (let p0 := cTab.getD s.toNat (0, 0, 0)
           if s.toNat < 30 then
             let p1 := cTab.getD (s.toNat + 1) (0, 0, 0)
             let x0 := p0.1 + m2B r6 (p0.1 + p1.1)
             let x1 := p0.2.1 + m2B r6 (p0.2.1 + p1.2.1)
             let c := if s.toNat < 23 then gf0 else prepareGatherFactor (p0.2.2 + m2B r6 (p0.2.2 + p1.2.2))
             mkTriple2L (prepareGatherFactor x0) (prepareGatherFactor x1) c
           else
             let p1 := cTab.getD 0 (0, 0, 0)
             let x0 := p0.1 + m2B r6 p0.1
             let x1 := p0.2.1 + m2B r6 (p0.2.1 + p1.1)
             let x2 := p0.2.2 + m2B r6 (p0.2.2 + p1.2.1)
             mkTriple2L (prepareGatherFactor x0) (prepareGatherFactor x1) (prepareGatherFactor x2)) :=
        Array.getElem_ofFn ..
      rw [hdt]
      dsimp only [Array.uget]
      have hget (a : Array FE2) (ha : 31 ≤ a.size) (k : Nat) (hk : k < 31) :
          a[k]'(by omega) = a.getD k 0 := by simp [Array.getD_eq_getD_getElem?, show k < a.size by omega]
      have hc0 := he s.toNat hs31
      have hlt30 : (s < (30 : USize)) ↔ s.toNat < 30 := by
        rw [USize.lt_iff_toNat_lt, u30_toNat]
      have hlt23 : (s < (23 : USize)) ↔ s.toNat < 23 := by
        rw [USize.lt_iff_toNat_lt, u23_toNat]
      by_cases h30 : s.toNat < 30
      · have h30u : s < (30 : USize) := hlt30.mpr h30
        have hc1 := he (s.toNat + 1) (by omega)
        simp only [h30u, h30, ↓reduceDIte, ↓reduceIte, hs1, hget e0 h0 s.toNat hs31, hget e1 h1 s.toNat hs31,
          hget e2 h2 s.toNat hs31, hget e0 h0 (s.toNat + 1) (by omega), hget e1 h1 (s.toNat + 1) (by omega),
          hget e2 h2 (s.toNat + 1) (by omega), hc0.1, hc0.2.1, hc0.2.2, hc1.1, hc1.2.1, hc1.2.2, mulGFF_m2B]
        by_cases h23 : s.toNat < 23
        · simp only [hlt23.mpr h23, h23, ↓reduceIte]
        · simp only [show ¬ s < (23 : USize) from fun h => h23 (hlt23.mp h), h23, ↓reduceIte]
      · have h30u : ¬ s < (30 : USize) := fun h => h30 (hlt30.mp h)
        have h23u : ¬ s < (23 : USize) := fun h => by have := hlt23.mp h; omega
        have hc1 := he 0 (by decide)
        simp only [h30u, h30, h23u, ↓reduceDIte, ↓reduceIte, USize.toNat_zero,
          hget e0 h0 s.toNat hs31, hget e1 h1 s.toNat hs31, hget e2 h2 s.toNat hs31,
          hget e0 h0 0 (by decide), hget e1 h1 0 (by decide),
          hc0.1, hc0.2.1, hc0.2.2, hc1.1, hc1.2.1, add_zero, mulGFF_m2B]

@[noinline] private def dTriplesFlat2L (e0 e1 e2 : @& Array FE2) (r6 : FE2) : Array Triple2L :=
  let r6GF := prepareGatherFactor r6
  if h : 31 ≤ e0.size ∧ 31 ≤ e1.size ∧ 31 ≤ e2.size then
    dTriplesLoop e0 e1 e2 h.1 h.2.1 h.2.2 r6GF 0 (by rw [USize.toNat_zero]; decide) (Array.mkEmpty 31)
  else
    Array.ofFn fun s : Fin 31 =>
      let sv := s.val
      let a0 := e0.getD sv 0
      let b0 := e1.getD sv 0
      if sv < 30 then
        let a1 := e0.getD (sv + 1) 0
        let b1 := e1.getD (sv + 1) 0
        let x0 := a0 + mulGFF r6GF (a0 + a1)
        let x1 := b0 + mulGFF r6GF (b0 + b1)
        let c := if sv < 23 then gf0 else
          let c0 := e2.getD sv 0
          let c1 := e2.getD (sv + 1) 0
          prepareGatherFactor (c0 + mulGFF r6GF (c0 + c1))
        mkTriple2L (prepareGatherFactor x0) (prepareGatherFactor x1) c
      else
        let a1 := e0.getD 0 0
        let b1 := e1.getD 0 0
        let c0 := e2.getD sv 0
        let x0 := a0 + mulGFF r6GF a0
        let x1 := b0 + mulGFF r6GF (b0 + a1)
        let x2 := c0 + mulGFF r6GF (c0 + b1)
        mkTriple2L (prepareGatherFactor x0) (prepareGatherFactor x1) (prepareGatherFactor x2)

private theorem dTriplesFlat2L_eq (e0 e1 e2 : Array FE2) (cTab : Array (FE2 × FE2 × FE2)) (r6 : FE2)
    (he : ∀ s < 31, e0.getD s 0 = (cTab.getD s (0, 0, 0)).1 ∧
                    e1.getD s 0 = (cTab.getD s (0, 0, 0)).2.1 ∧
                    e2.getD s 0 = (cTab.getD s (0, 0, 0)).2.2) :
    dTriplesFlat2L e0 e1 e2 r6 = dTriples2L cTab r6 := by
  unfold dTriplesFlat2L
  dsimp only
  split_ifs with h
  · have hsp := dTriplesLoop_spec e0 e1 e2 cTab r6 h.1 h.2.1 h.2.2 he 31 0
      (by rw [USize.toNat_zero]; decide) (Array.mkEmpty 31) (by rw [USize.toNat_zero]) (by simp)
      (fun _ hj => by rw [USize.toNat_zero] at hj; omega)
    dsimp only at hsp
    apply Array.ext (by rw [hsp.1]; simp [dTriples2L])
    intro j hj1 _
    exact hsp.2 j (by omega) hj1
  · unfold dTriples2L
    refine congrArg Array.ofFn (funext fun s => ?_)
    have h0 := he s.val s.isLt
    dsimp only
    rw [h0.1, h0.2.1, h0.2.2]
    by_cases h30 : s.val < 30
    · have h1 := he (s.val + 1) (by omega)
      simp only [h30, ↓reduceIte, h1.1, h1.2.1, h1.2.2, mulGFF_eq, m2B_mul]
    · have h1 := he 0 (by decide)
      simp only [h30, ↓reduceIte, h1.1, h1.2.1, mulGFF_eq, m2B_mul]

private def dotGFArr4 (A B : @& Array GatherFactor) (offA offB n4 : Nat) : FE2 :=
  dotGFArr A B offA offB (4 * n4)

private theorem dotGFArr4_eq (A B : Array GatherFactor) (offA offB n4 : Nat) :
    dotGFArr4 A B offA offB n4 = dotGFArr A B offA offB (4 * n4) := rfl

private def valsTriples2L (vals : Array FE2) : Array Triple2L :=
  let vgf := prepareGather 196 fun b => vals.getD b 0
  Array.ofFn fun l : Fin 150 =>
    let b := (40 * l.val) / 31
    mkTriple2L (vgf.getD b gf0) (vgf.getD (b + 1) gf0) (vgf.getD (b + 2) gf0)



private theorem dTriples2L_dot (cTab : Array (FE2 × FE2 × FE2)) (r6 common6 v0 v1 v2 : FE2)
    (s : Nat) (hs : s < 31)
    (hz0 : s < 23 → (cTab.getD s (0, 0, 0)).2.2 = 0 ∧ (cTab.getD (s + 1) (0, 0, 0)).2.2 = 0)
    (hz30 : s = 30 → (cTab.getD 0 (0, 0, 0)).2.2 = 0) :
    let d := (dTriples2L cTab r6)[s]'(by simp [dTriples2L]; omega)
    let t := mkTriple2L (prepareGatherFactor v0) (prepareGatherFactor v1) (prepareGatherFactor v2)
    common6 * (if s < 23 then pairDot2L_ok d t else tripleDot2L d t) =
      let e0 := cTab.getD s (0, 0, 0)
      if s < 30 then
        let e1 := cTab.getD (s + 1) (0, 0, 0)
        (common6 * (1 + r6)) * (e0.1 * v0 + e0.2.1 * v1 + e0.2.2 * v2) +
        (common6 * r6) * (e1.1 * v0 + e1.2.1 * v1 + e1.2.2 * v2)
      else
        let e1 := cTab.getD 0 (0, 0, 0)
        (common6 * (1 + r6)) * (e0.1 * v0 + e0.2.1 * v1 + e0.2.2 * v2) +
        (common6 * r6) * (e1.1 * v1 + e1.2.1 * v2) := by
  dsimp only
  have hds_el : (dTriples2L cTab r6)[s]'(by simp [dTriples2L]; omega) =
      (let e0 := cTab.getD s (0, 0, 0)
       if s < 30 then
         let e1 := cTab.getD (s + 1) (0, 0, 0)
         let x0 := e0.1 + m2B r6 (e0.1 + e1.1)
         let x1 := e0.2.1 + m2B r6 (e0.2.1 + e1.2.1)
         let c := if s < 23 then gf0 else prepareGatherFactor (e0.2.2 + m2B r6 (e0.2.2 + e1.2.2))
         mkTriple2L (prepareGatherFactor x0) (prepareGatherFactor x1) c
       else
         let e1 := cTab.getD 0 (0, 0, 0)
         let x0 := e0.1 + m2B r6 e0.1
         let x1 := e0.2.1 + m2B r6 (e0.2.1 + e1.1)
         let x2 := e0.2.2 + m2B r6 (e0.2.2 + e1.2.1)
         mkTriple2L (prepareGatherFactor x0) (prepareGatherFactor x1) (prepareGatherFactor x2)) :=
    Array.getElem_ofFn ..
  rw [hds_el]
  by_cases hs23 : s < 23
  · have hs30 : s < 30 := by omega
    obtain ⟨h0, h1⟩ := hz0 hs23
    simp only [hs23, hs30, ↓reduceIte, pairDot2L_eq, h0, h1, m2B_mul]
    ring
  · by_cases hs30 : s < 30
    · simp only [hs23, hs30, ↓reduceIte, tripleDot2L_eq, m2B_mul]
      ring
    · have hs_eq : s = 30 := by omega
      have _ := hz30 hs_eq
      simp only [hs23, hs30, ↓reduceIte, tripleDot2L_eq, m2B_mul]
      ring

private theorem dTriples2L_eval (u ls : Pages) (vals : Array FE2) (r6 common6 : FE2) (l : Nat) (hl : l < 150) :
    let lsEven := prepareGather 50 fun i => ls ((2 * i) % 31)
    let lsOdd := prepareGather 50 fun i => ls ((2 * i + 1) % 31)
    let ds := dTriples2L (mod31Table (prepareGather 20 u) lsEven lsOdd) r6
    let ts := valsTriples2L vals
    let s := (40 * l) % 31
    let d := ds[s]'(by simp [ds, dTriples2L]; omega)
    let t := ts[l]'(by simp [ts, valsTriples2L]; exact hl)
    common6 * (if s < 23 then pairDot2L_ok d t else tripleDot2L d t) =
      (common6 * (1 + r6)) *
        (∑ m ∈ range 20, u m * (ls ((40 * l + 2 * m) % 31) * vals.getD ((40 * l + 2 * m) / 31) 0)) +
      (common6 * r6) *
        (∑ m ∈ range 20, u m * (ls ((40 * l + 1 + 2 * m) % 31) * vals.getD ((40 * l + 1 + 2 * m) / 31) 0)) := by
  dsimp only
  set lsEven := prepareGather 50 fun i => ls ((2 * i) % 31)
  set lsOdd := prepareGather 50 fun i => ls ((2 * i + 1) % 31)
  set cTab := mod31Table (prepareGather 20 u) lsEven lsOdd
  set s := (40 * l) % 31
  set b := (40 * l) / 31
  have hs : s < 31 := Nat.mod_lt _ (by decide)
  have h40 : 31 * b + s = 40 * l := by omega
  have hgetV (j : Nat) (hj : j < 196) :
      (prepareGather 196 fun i => vals.getD i 0).getD j gf0 = prepareGatherFactor (vals.getD j 0) := by
    rw [prepareGather_eq_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
  have hgetC (t : Nat) (ht : t < 31) :
      cTab.getD t (0, 0, 0) = mod31Entry (prepareGather 20 u) lsEven lsOdd t := by
    dsimp only [cTab]
    rw [mod31Table, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left ht, Option.getD_some]
  have hts_el : (valsTriples2L vals)[l]'(by simp [valsTriples2L]; exact hl) =
      mkTriple2L (prepareGatherFactor (vals.getD b 0)) (prepareGatherFactor (vals.getD (b + 1) 0))
        (prepareGatherFactor (vals.getD (b + 2) 0)) := by
    simp only [valsTriples2L, Array.getElem_ofFn]
    dsimp only [b]
    rw [hgetV (40 * l / 31) (by omega), hgetV (40 * l / 31 + 1) (by omega),
      hgetV (40 * l / 31 + 2) (by omega)]
  rw [hts_el]
  rw [dTriples2L_dot cTab r6 common6 (vals.getD b 0) (vals.getD (b + 1) 0) (vals.getD (b + 2) 0) s hs
    (fun hs23 => ⟨by rw [hgetC s hs]; exact mod31Entry_third_zero _ _ _ (by omega),
                  by rw [hgetC (s + 1) (by omega)]; exact mod31Entry_third_zero _ _ _ (by omega)⟩)
    (fun _ => by rw [hgetC 0 (by decide)]; exact mod31Entry_third_zero _ _ _ (by decide))]
  have he0 := mod31Entry_eq u ls vals b s hs
  simp only [h40] at he0
  by_cases hs30 : s < 30
  · simp only [hs30, ↓reduceIte, hgetC s hs, hgetC (s + 1) (by omega)]
    have he1 := mod31Entry_eq u ls vals b (s + 1) (by omega)
    have h41 : 31 * b + (s + 1) = 40 * l + 1 := by omega
    simp only [h41] at he1
    dsimp only [lsEven, lsOdd]
    rw [he0, he1]
  · have hs_eq : s = 30 := by omega
    simp only [hs30, ↓reduceIte, hgetC s hs, hgetC 0 (by decide)]
    have he1 := mod31Entry_eq u ls vals (b + 1) 0 (by decide)
    have h41 : 31 * (b + 1) + 0 = 40 * l + 1 := by omega
    have hz0 := mod31Entry_third_zero (prepareGather 20 u) lsEven lsOdd (s := 0) (by decide)
    dsimp only [lsEven, lsOdd] at hz0 ⊢
    simp only [h41, hz0, zero_mul, add_zero, show b + 1 + 1 = b + 2 by omega] at he1
    rw [he0, he1]

@[inline] private def finRe6 (l0 l1 h0 h1 : UInt64) : UInt64 :=
  FK.reduce (l0 ^^^ l1) (rev64 (h0 ^^^ h1) >>> 1)

@[inline] private def finIm6 (l0 l1 lm h0 h1 hm : UInt64) : UInt64 :=
  FK.reduce (lm ^^^ (l0 ^^^ l1) ^^^ (l1 <<< 1))
    ((rev64 (hm ^^^ h0 ^^^ h1) >>> 1) ^^^ (((rev64 h1 >>> 1) <<< 1) ^^^ (l1 >>> 63)))

private theorem rowStep_pair_eq (a : GatherFactor) (d t : Triple2L) :
    let zl0 := grpMul2 d.are t.are d.bre t.bre
    let zl1 := grpMul2 d.aim t.aim d.bim t.bim
    let zlm := grpMul2 d.amix t.amix d.bmix t.bmix
    let zh0 := grpMul2 d.areversedRe t.areversedRe d.breversedRe t.breversedRe
    let zh1 := grpMul2 d.areversedIm t.areversedIm d.breversedIm t.breversedIm
    let zhm := grpMul2 d.areversedMix t.areversedMix d.breversedMix t.breversedMix
    let zr := finRe6 zl0 zl1 zh0 zh1
    let zi := finIm6 zl0 zl1 zlm zh0 zh1 zhm
    let zrr := rev64 zr
    let zri := rev64 zi
    U6.mk (bmul64 a.re zr) (bmul64 a.im zi) (bmul64 a.mix (zr ^^^ zi))
      (bmul64 a.reversedRe zrr) (bmul64 a.reversedIm zri) (bmul64 a.reversedMix (zrr ^^^ zri)) =
    multiplyGatherFactors a (prepareGatherFactor (pairDot2L_ok d t)) := rfl

private theorem rowStep_triple_eq (a : GatherFactor) (d t : Triple2L) :
    let zl0 := grpMul3 d.are t.are d.bre t.bre d.cre t.cre
    let zl1 := grpMul3 d.aim t.aim d.bim t.bim d.cim t.cim
    let zlm := grpMul3 d.amix t.amix d.bmix t.bmix d.cmix t.cmix
    let zh0 := grpMul3 d.areversedRe t.areversedRe d.breversedRe t.breversedRe d.creversedRe t.creversedRe
    let zh1 := grpMul3 d.areversedIm t.areversedIm d.breversedIm t.breversedIm d.creversedIm t.creversedIm
    let zhm := grpMul3 d.areversedMix t.areversedMix d.breversedMix t.breversedMix d.creversedMix t.creversedMix
    let zr := finRe6 zl0 zl1 zh0 zh1
    let zi := finIm6 zl0 zl1 zlm zh0 zh1 zhm
    let zrr := rev64 zr
    let zri := rev64 zi
    U6.mk (bmul64 a.re zr) (bmul64 a.im zi) (bmul64 a.mix (zr ^^^ zi))
      (bmul64 a.reversedRe zrr) (bmul64 a.reversedIm zri) (bmul64 a.reversedMix (zrr ^^^ zri)) =
    multiplyGatherFactors a (prepareGatherFactor (tripleDot2L d t)) := rfl

attribute [local irreducible] pairDot2L_ok tripleDot2L mkTriple2L dotGFArr

private theorem usize_step9_mod31 (s : USize) (hs : s.toNat < 31) :
    (if s < (22 : USize) then s + (9 : USize) else s - (22 : USize)).toNat = (s.toNat + 9) % 31 := by
  by_cases hlt : s < (22 : USize)
  · rw [ite_eq_left hlt]
    have hlt' : s.toNat < 22 := by have := USize.lt_iff_toNat_lt.mp hlt; rw [u22_toNat] at this; exact this
    rw [usize_toNat_add_lt_2l s 9 (by rw [u9_toNat]; omega), u9_toNat, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hlt]
    have hge : 22 ≤ s.toNat := by
      have : ¬ s.toNat < (22 : USize).toNat := fun h => hlt (USize.lt_iff_toNat_lt.mpr h)
      rw [u22_toNat] at this; omega
    rw [usize_toNat_sub_le_2l s 22 (by rw [u22_toNat]; omega), u22_toNat]; omega

/-- Shared-addin register-stepped `rowLoop2L`: 18..24 `bmul64` (down from 42 duplicated),
    zero `sTab` pointer chase, delayed `w.uget i` load after `zl0..zhm` to slash stack spills. -/
private def rowLoop2L (w : @& Array GatherFactor) (ts : @& Array Triple2L)
    (ds : @& Array Triple2L)
    (i j n s : USize)
    (hw : i.toNat + n.toNat ≤ w.size) (ht : j.toNat + n.toNat ≤ ts.size)
    (hs : s.toNat < 31) (hd : 31 ≤ ds.size)
    (lw : w.size < 1073741824) (lt : ts.size < 1073741824)
    (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if hz : n == 0 then U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
  else
    have hn : 1 ≤ n.toNat := by
      by_contra hn; exact hz (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hj : (j + 1).toNat = j.toNat + 1 := usize_toNat_add_one j (by omega)
    have hr : (n - 1).toNat = n.toNat - 1 := usize_toNat_sub_one n hn
    let sNext : USize := if s < (22 : USize) then s + (9 : USize) else s - (22 : USize)
    have hsNext : sNext.toNat < 31 := by
      dsimp only [sNext]; rw [usize_step9_mod31 s hs]; exact Nat.mod_lt _ (by decide)
    let t := ts.uget j (by omega)
    let d := ds.uget s (by omega)
    let zl0 := grpMul2 d.are t.are d.bre t.bre
    let zl1 := grpMul2 d.aim t.aim d.bim t.bim
    let zlm := grpMul2 d.amix t.amix d.bmix t.bmix
    let zh0 := grpMul2 d.areversedRe t.areversedRe d.breversedRe t.breversedRe
    let zh1 := grpMul2 d.areversedIm t.areversedIm d.breversedIm t.breversedIm
    let zhm := grpMul2 d.areversedMix t.areversedMix d.breversedMix t.breversedMix
    let finish (al0 al1 alm ah0 ah1 ahm : UInt64) : FE2 :=
      let zr := finRe6 al0 al1 ah0 ah1
      let zi := finIm6 al0 al1 alm ah0 ah1 ahm
      let zrr := rev64 zr
      let zri := rev64 zi
      let a := w.uget i (by omega)
      rowLoop2L w ts ds (i + 1) (j + 1) (n - 1) sNext (by omega) (by omega) hsNext hd lw lt
        (l0 ^^^ bmul64 a.re zr) (l1 ^^^ bmul64 a.im zi) (lm ^^^ bmul64 a.mix (zr ^^^ zi))
        (h0 ^^^ bmul64 a.reversedRe zrr) (h1 ^^^ bmul64 a.reversedIm zri) (hm ^^^ bmul64 a.reversedMix (zrr ^^^ zri))
    if s < (23 : USize) then
      finish zl0 zl1 zlm zh0 zh1 zhm
    else
      finish (zl0 ^^^ bmul64 d.cre t.cre) (zl1 ^^^ bmul64 d.cim t.cim) (zlm ^^^ bmul64 d.cmix t.cmix)
        (zh0 ^^^ bmul64 d.creversedRe t.creversedRe) (zh1 ^^^ bmul64 d.creversedIm t.creversedIm)
        (zhm ^^^ bmul64 d.creversedMix t.creversedMix)
termination_by n.toNat

private theorem rowLoop2L_eq (w : Array GatherFactor) (ts ds : Array Triple2L)
    (hd : 31 ≤ ds.size) (lw : w.size < 1073741824) (lt : ts.size < 1073741824)
    (f : Nat → U6) (stop : Nat) :
    ∀ (d : Nat) (i j n s : USize)
      (hw : i.toNat + n.toNat ≤ w.size) (ht : j.toNat + n.toNat ≤ ts.size)
      (hs : s.toNat < 31) (_hstop : i.toNat + n.toNat = stop)
      (_hsinv : s.toNat = (40 * j.toNat) % 31)
      (_valid : ∀ e (_he : e < n.toNat),
        let sv := (40 * (j.toNat + e)) % 31
        have hsv : sv < 31 := Nat.mod_lt _ (by decide)
        f (i.toNat + e) = multiplyGatherFactors (w[i.toNat + e]'(by omega))
          (prepareGatherFactor (if sv < 23 then
            pairDot2L_ok (ds[sv]'(by omega)) (ts[j.toNat + e]'(by omega))
          else tripleDot2L (ds[sv]'(by omega)) (ts[j.toNat + e]'(by omega)))))
      (l0 l1 lm h0 h1 hm : UInt64), n.toNat = d →
      rowLoop2L w ts ds i j n s hw ht hs hd lw lt l0 l1 lm h0 h1 hm =
        (goSumU f i.toNat stop l0 l1 lm h0 h1 hm).fin := by
  intro d
  induction d with
  | zero =>
    intro i j n s hw ht hs _hstop _hsinv _valid l0 l1 lm h0 h1 hm hn
    have hz : (n == 0) = true := beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; exact hn))
    rw [rowLoop2L, dite_eq_left hz, goSumU, ite_eq_right (by omega)]
  | succ d ih =>
    intro i j n s hw ht hs hstop hsinv valid l0 l1 lm h0 h1 hm hn
    have hz : ¬ (n == 0) = true := by
      intro h
      have h0 := USize.toNat_inj.mpr (beq_iff_eq.mp h)
      rw [USize.toNat_zero] at h0; omega
    have hi : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hj : (j + 1).toNat = j.toNat + 1 := usize_toNat_add_one j (by omega)
    have hr : (n - 1).toNat = n.toNat - 1 := usize_toNat_sub_one n (by omega)
    have hsNext_eq : (if s < (22 : USize) then s + (9 : USize) else s - (22 : USize)).toNat =
        (40 * (j + 1).toNat) % 31 := by
      rw [usize_step9_mod31 s hs, hsinv, hj]; omega
    have hlt23 (x : USize) : (x < (23 : USize)) ↔ x.toNat < 23 := by
      rw [USize.lt_iff_toNat_lt, u23_toNat]
    have now := valid 0 (by omega)
    simp only [Nat.add_zero, ← hsinv] at now
    rw [rowLoop2L, dite_eq_right hz, goSumU, ite_eq_left (show i.toNat < stop by omega)]
    dsimp only [Array.uget]
    by_cases hs23 : s.toNat < 23
    · have h1 : s < (23 : USize) := (hlt23 s).mpr hs23
      simp only [h1, ↓reduceIte]
      have hstep := rowStep_pair_eq (w[i.toNat]'(by omega)) (ds[s.toNat]'(by omega)) (ts[j.toNat]'(by omega))
      dsimp only at hstep
      have hnow' : f i.toNat = multiplyGatherFactors (w[i.toNat]'(by omega))
          (prepareGatherFactor (pairDot2L_ok (ds[s.toNat]'(by omega)) (ts[j.toNat]'(by omega)))) := by
        simpa [hs23] using now
      rw [hnow', ← hstep]
      dsimp only
      rw [ih (i + 1) (j + 1) (n - 1) (if s < (22 : USize) then s + (9 : USize) else s - (22 : USize))
        (by omega) (by omega) (by rw [hsNext_eq]; exact Nat.mod_lt _ (by decide)) (by omega) hsNext_eq
        (by intro e he; simpa only [hi, hj, Nat.add_assoc] using valid (1 + e) (by omega))
        _ _ _ _ _ _ (by omega), hi]
    · have h1 : ¬ (s < (23 : USize)) := fun h => hs23 ((hlt23 s).mp h)
      simp only [h1, ↓reduceIte]
      have hstep := rowStep_triple_eq (w[i.toNat]'(by omega)) (ds[s.toNat]'(by omega)) (ts[j.toNat]'(by omega))
      dsimp only at hstep
      have hnow' : f i.toNat = multiplyGatherFactors (w[i.toNat]'(by omega))
          (prepareGatherFactor (tripleDot2L (ds[s.toNat]'(by omega)) (ts[j.toNat]'(by omega)))) := by
        simpa [hs23] using now
      rw [hnow', ← hstep]
      have hgm3 (a b c d e f : UInt64) : grpMul2 a b c d ^^^ bmul64 e f = grpMul3 a b c d e f := by
        rw [grpMul2_eq, grpMul3_eq]
      simp only [hgm3]
      rw [ih (i + 1) (j + 1) (n - 1) (if s < (22 : USize) then s + (9 : USize) else s - (22 : USize))
        (by omega) (by omega) (by rw [hsNext_eq]; exact Nat.mod_lt _ (by decide)) (by omega) hsNext_eq
        (by intro e he; simpa only [hi, hj, Nat.add_assoc] using valid (1 + e) (by omega))
        _ _ _ _ _ _ (by omega), hi]

private def dotGFFE2Loop (w : @& Array GatherFactor) (v : @& Array FE2)
    (i n : USize) (hw : i.toNat + n.toNat ≤ w.size) (hv : i.toNat + n.toNat ≤ v.size)
    (lw : w.size < 1073741824) (lv : v.size < 1073741824)
    (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if hz : n == 0 then U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
  else
    have hn : 1 ≤ n.toNat := by
      by_contra hn; exact hz (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hr : (n - 1).toNat = n.toNat - 1 := usize_toNat_sub_one n hn
    let a := w.uget i (by omega)
    let z := v.uget i (by omega)
    let zr := z.re.val
    let zi := z.im.val
    let zrr := rev64 zr
    let zri := rev64 zi
    dotGFFE2Loop w v (i + 1) (n - 1) (by omega) (by omega) lw lv
      (l0 ^^^ bmul64 a.re zr) (l1 ^^^ bmul64 a.im zi) (lm ^^^ bmul64 a.mix (zr ^^^ zi))
      (h0 ^^^ bmul64 a.reversedRe zrr) (h1 ^^^ bmul64 a.reversedIm zri) (hm ^^^ bmul64 a.reversedMix (zrr ^^^ zri))
termination_by n.toNat

private theorem dotGFFE2Loop_eq (w : Array GatherFactor) (v : Array FE2)
    (lw : w.size < 1073741824) (lv : v.size < 1073741824) (stop : Nat) :
    ∀ (d : Nat) (i n : USize) (hw : i.toNat + n.toNat ≤ w.size) (hv : i.toNat + n.toNat ≤ v.size)
      (_hstop : i.toNat + n.toNat = stop) (l0 l1 lm h0 h1 hm : UInt64), n.toNat = d →
      dotGFFE2Loop w v i n hw hv lw lv l0 l1 lm h0 h1 hm =
        (goSumU (fun j => multiplyGatherFactors (w.getD j gf0) (prepareGatherFactor (v.getD j 0)))
          i.toNat stop l0 l1 lm h0 h1 hm).fin := by
  intro d
  induction d with
  | zero =>
    intro i n hw hv _hstop l0 l1 lm h0 h1 hm hn
    have hz : (n == 0) = true := beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; exact hn))
    rw [dotGFFE2Loop, dite_eq_left hz, goSumU, ite_eq_right (by omega)]
  | succ d ih =>
    intro i n hw hv hstop l0 l1 lm h0 h1 hm hn
    have hz : ¬ (n == 0) = true := by
      intro h; have h0 := USize.toNat_inj.mpr (beq_iff_eq.mp h); rw [USize.toNat_zero] at h0; omega
    have hi : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hr : (n - 1).toNat = n.toNat - 1 := usize_toNat_sub_one n (by omega)
    have hwi : w.getD i.toNat gf0 = w[i.toNat]'(by omega) := by simp [Array.getD_eq_getD_getElem?, show i.toNat < w.size by omega]
    have hvi : v.getD i.toNat 0 = v[i.toNat]'(by omega) := by simp [Array.getD_eq_getD_getElem?, show i.toNat < v.size by omega]
    rw [dotGFFE2Loop, dite_eq_right hz, goSumU, ite_eq_left (show i.toNat < stop by omega)]
    dsimp only [Array.uget]
    rw [ih (i + 1) (n - 1) (by omega) (by omega) (by omega) _ _ _ _ _ _ (by omega), hi, hwi, hvi]
    rfl

private def dotGFFE2 (w : @& Array GatherFactor) (v : @& Array FE2) : FE2 :=
  if h : 25 ≤ w.size ∧ 25 ≤ v.size ∧ w.size < 1073741824 ∧ v.size < 1073741824 then
    have hn : (USize.ofNat 25).toNat = 25 := usize_toNat_ofNat_lt 25 (by decide)
    dotGFFE2Loop w v 0 (USize.ofNat 25)
      (by rw [USize.toNat_zero, hn]; omega) (by rw [USize.toNat_zero, hn]; omega) h.2.2.1 h.2.2.2 0 0 0 0 0 0
  else sumU (fun j => multiplyGatherFactors (w.getD j gf0) (prepareGatherFactor (v.getD j 0))) 0 25

private theorem dotGFFE2_eq (w : Array GatherFactor) (v : Array FE2) :
    dotGFFE2 w v = sumU (fun j => multiplyGatherFactors (w.getD j gf0) (prepareGatherFactor (v.getD j 0))) 0 25 := by
  unfold dotGFFE2
  split_ifs with h
  · have hn : (USize.ofNat 25).toNat = 25 := usize_toNat_ofNat_lt 25 (by decide)
    rw [dotGFFE2Loop_eq w v h.2.2.1 h.2.2.2 25 25 0 (USize.ofNat 25)
      (by rw [USize.toNat_zero, hn]; omega) (by rw [USize.toNat_zero, hn]; omega)
      (by rw [USize.toNat_zero, hn]) 0 0 0 0 0 0 hn, USize.toNat_zero]
    rfl
  · rfl

private def rowStart2L (w : @& Array GatherFactor) (ts ds : @& Array Triple2L)
    (off : Nat) (hw : 25 ≤ w.size) (ht : off + 25 ≤ ts.size) (ho : off + 25 ≤ 150)
    (hd : 31 ≤ ds.size) (lw : w.size < 1073741824) (lt : ts.size < 1073741824) : FE2 :=
  let j := USize.ofNat off
  let n := USize.ofNat 25
  let s0 := USize.ofNat ((40 * off) % 31)
  have hj : j.toNat = off := usize_toNat_ofNat_lt off (by omega)
  have hn : n.toNat = 25 := usize_toNat_ofNat_lt 25 (by decide)
  have hs0 : s0.toNat < 31 := by
    have hlt := Nat.mod_lt (40 * off) (by decide : 0 < 31)
    rw [usize_toNat_ofNat_lt _ (by omega)]; exact hlt
  rowLoop2L w ts ds 0 j n s0
    (by rw [USize.toNat_zero]; omega) (by omega) hs0 hd lw lt 0 0 0 0 0 0

private theorem rowStart2L_eq (w : Array GatherFactor) (ts ds : Array Triple2L)
    (off : Nat) (hw : 25 ≤ w.size) (ht : off + 25 ≤ ts.size) (ho : off + 25 ≤ 150)
    (hd : 31 ≤ ds.size) (lw : w.size < 1073741824) (lt : ts.size < 1073741824) :
    rowStart2L w ts ds off hw ht ho hd lw lt =
      sumU (fun e =>
        let sv := (40 * (off + e)) % 31
        multiplyGatherFactors (w.getD e gf0) (prepareGatherFactor
          (if sv < 23 then pairDot2L_ok (ds.getD sv triple0) (ts.getD (off + e) triple0)
           else tripleDot2L (ds.getD sv triple0) (ts.getD (off + e) triple0)))) 0 25 := by
  have hj : (USize.ofNat off).toNat = off := usize_toNat_ofNat_lt off (by omega)
  have hn : (USize.ofNat 25).toNat = 25 := usize_toNat_ofNat_lt 25 (by decide)
  have hs0_eq : (USize.ofNat ((40 * off) % 31)).toNat = (40 * off) % 31 :=
    usize_toNat_ofNat_lt _ (by have := Nat.mod_lt (40 * off) (by decide : 0 < 31); omega)
  let f : Nat → U6 := fun e =>
    let sv := (40 * (off + e)) % 31
    multiplyGatherFactors (w.getD e gf0) (prepareGatherFactor
      (if sv < 23 then pairDot2L_ok (ds.getD sv triple0) (ts.getD (off + e) triple0)
       else tripleDot2L (ds.getD sv triple0) (ts.getD (off + e) triple0)))
  unfold rowStart2L sumU
  dsimp only
  rw [rowLoop2L_eq w ts ds hd lw lt f 25 25
    0 (USize.ofNat off) (USize.ofNat 25) (USize.ofNat ((40 * off) % 31))
    (by rw [USize.toNat_zero, hn]; omega) (by omega)
    (by rw [hs0_eq]; exact Nat.mod_lt _ (by decide))
    (by rw [USize.toNat_zero, hn]) (by rw [hs0_eq, hj])
    (by
      intro e he
      have he25 : e < 25 := by omega
      have hwe : e < w.size := by omega
      have hte : off + e < ts.size := by omega
      have hsv : (40 * (off + e)) % 31 < ds.size := by have := Nat.mod_lt (40 * (off + e)) (by decide : 0 < 31); omega
      have hread : w.getD e gf0 = w[e] := by simp [Array.getD_eq_getD_getElem?, hwe]
      have hdread : ds.getD ((40 * (off + e)) % 31) triple0 = ds[(40 * (off + e)) % 31] := by
        simp [Array.getD_eq_getD_getElem?, hsv]
      have htread : ts.getD (off + e) triple0 = ts[off + e] := by
        simp [Array.getD_eq_getD_getElem?, hte]
      simp only [f, USize.toNat_zero, Nat.zero_add, hj, hread, hdread, htread])
    0 0 0 0 0 0 hn, USize.toNat_zero]

private def lanesNoTail2L (col : LaneRow) (a b : FE2) (common6 : FE2)
    (ds ts : Array Triple2L) (first : Option (Array FE2)) : FE2 :=
  let complement := decide (a = 1 + b)
  let w := prepareGather 25 fun l =>
    Packed674.Unified.Terminal.Grid.Tables.blend complement a b (col.left.getD l 0) (col.right.getD l 0)
  if h : 25 ≤ w.size ∧ 150 ≤ ts.size ∧ 31 ≤ ds.size ∧ w.size < 1073741824 ∧ ts.size < 1073741824 then
    match first with
    | none =>
      let baseSum := sumRangeFE2 6 fun seg =>
        if hseg : seg < 6 then
          m2B (col.seg.getD seg 0) (rowStart2L w ts ds (25 * seg) h.1 (by omega) (by omega) h.2.2.1 h.2.2.2.1 h.2.2.2.2)
        else 0
      m2B common6 baseSum
    | some bottom =>
      let carrySeg := m2B (col.seg.getD 0 0) (dotGFFE2 w bottom)
      let baseSum := sumRangeFE2 5 fun q =>
        if hq : q < 5 then
          m2B (col.seg.getD (q + 1) 0) (rowStart2L w ts ds (25 * q) h.1 (by omega) (by omega) h.2.2.1 h.2.2.2.1 h.2.2.2.2)
        else 0
      carrySeg + m2B common6 baseSum
  else 0

private theorem sumU_list_eq (f : Nat → U6) (n : Nat) :
    sumU f 0 n = ∑ i ∈ range n, (f i).fin := by
  have help (g : Nat → FE2) (m : Nat) : ((List.range m).map g).sum = ∑ i ∈ range m, g i := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [sumU_eq, Nat.sub_zero, ← List.range_eq_range', help]

private theorem blend_ab_eq (a b x y : FE2) :
    Packed674.Unified.Terminal.Grid.Tables.blend (decide (a = 1 + b)) a b x y = a * x + b * y := by
  unfold Packed674.Unified.Terminal.Grid.Tables.blend
  split_ifs with h
  · rw [of_decide_eq_true h, m2B_mul]; ring
  · simp only [m2B_mul]; ring

private theorem lanesNoTail2L_eq (ws : List FE2) (poly : Array FE2) (k : Nat)
    (col : LaneRow) (r base6 : List FE2) (d0 : FE2) (ctx0 ctx1 : DotContext)
    (hr : 7 ≤ r.length) (hb : base6.length = 6)
    (hl0 : ctx0.low = eqAtFB (base6 ++ [0])) (_hl1 : ctx1.low = eqAtFB (base6 ++ [1]))
    (hp0 : ctx0.page = fun j => (routedPages2L false ws poly k).getD (j % 8192) 0)
    (hp1 : ctx1.page = fun j => (routedPages2L true ws poly k).getD (j % 8192) 0)
    (first : Option (Array FE2)) :
    let l0 := d0 :: (base6 ++ [0])
    let l1 := d0 :: (base6 ++ [1])
    let ls := (eqTable ((ws.take 5).map (twist k))).read
    let vals := poly.map (twist k)
    let lsEven := prepareGather 50 fun i => ls ((2 * i) % 31)
    let lsOdd := prepareGather 50 fun i => ls ((2 * i + 1) % 31)
    let ds := dTriples2L (mod31Table (prepareGather 20 (eqTable (r.drop 7)).read) lsEven lsOdd) (r.getD 6 0)
    let ts := valsTriples2L vals
    let common6 := digitPair 6 r base6
    let tail1 := m2B (repeated r) (ctx1.low 127)
    let a := eqAtFB (l0.take 1) 0
    let b := eqAtFB (l0.take 1) 1
    let tailTerm := match first with
      | none => tail1 * ∑ l ∈ range 150,
          col.seg.getD (l / 25) 0 * (a * col.left.getD (l % 25) 0 + b * col.right.getD (l % 25) 0) *
            ctx1.page (20 * l + 19)
      | some _ => tail1 * ∑ l ∈ range 125,
          col.seg.getD (l / 25 + 1) 0 * (a * col.left.getD (l % 25) 0 + b * col.right.getD (l % 25) 0) *
            ctx1.page (20 * l + 19)
    lanesNoTail2L col a b common6 ds ts first + tailTerm =
      Tables.lanes col l0
        (fun l => stateGather r l0.tail ctx0 (prepPages ctx0).rows l +
                  stateGather r l1.tail ctx1 (prepPages ctx1).rows l)
        (first.map fun arr l => arr.getD l 0) := by
  dsimp only
  set l0 := d0 :: (base6 ++ [0])
  set l1 := d0 :: (base6 ++ [1])
  set ls := (eqTable ((ws.take 5).map (twist k))).read
  set vals := poly.map (twist k)
  set lsEven := prepareGather 50 fun i => ls ((2 * i) % 31)
  set lsOdd := prepareGather 50 fun i => ls ((2 * i + 1) % 31)
  set ds := dTriples2L (mod31Table (prepareGather 20 (eqTable (r.drop 7)).read) lsEven lsOdd) (r.getD 6 0)
  set ts := valsTriples2L vals
  set common6 := digitPair 6 r base6
  set tail1 := m2B (repeated r) (ctx1.low 127)
  set a := eqAtFB (l0.take 1) 0
  set b := eqAtFB (l0.take 1) 1
  set w := prepareGather 25 fun l =>
    Packed674.Unified.Terminal.Grid.Tables.blend (decide (a = 1 + b)) a b (col.left.getD l 0) (col.right.getD l 0)
  have hw_sz : w.size = 25 := by simp [w, prepareGather_eq_ofFn]
  have hts_sz : ts.size = 150 := by simp [ts, valsTriples2L]
  have hds_sz : ds.size = 31 := by simp [ds, dTriples2L]
  have hcond : 25 ≤ w.size ∧ 150 ≤ ts.size ∧ 31 ≤ ds.size ∧ w.size < 1073741824 ∧ ts.size < 1073741824 := by
    omega
  have hlow0_127 : ctx0.low 127 = 0 := by
    rw [hl0, eqAtFB_eq, eqAtF_append, hb]
    have : 127 / 2 ^ 6 = 1 := by decide
    rw [this]; simp [eqAtF]
  have hlow0 : lowPair id 7 r (base6 ++ [0]) = common6 * (1 + r.getD 6 0) := by
    rw [← digitPair_eq, digitPair_snoc 6 r base6 0 hr hb, add_zero]
  have hlow1 : lowPair id 7 r (base6 ++ [1]) = common6 * r.getD 6 0 := by
    rw [← digitPair_eq, digitPair_snoc 6 r base6 1 hr hb]
    have h1 : (1 : FE2) + r.getD 6 0 + 1 = r.getD 6 0 := by
      calc (1 : FE2) + r.getD 6 0 + 1 = (1 + 1) + r.getD 6 0 := by ring
        _ = 0 + r.getD 6 0 := by rw [fe2_add_self]
        _ = r.getD 6 0 := zero_add _
    rw [h1]
  have hstate (l : Nat) (hl : l < 150) :
      stateGather r l0.tail ctx0 (prepPages ctx0).rows l +
        stateGather r l1.tail ctx1 (prepPages ctx1).rows l =
      common6 * (let sv := (40 * l) % 31
        if sv < 23 then pairDot2L_ok (ds[sv]'(by omega)) (ts[l]'(by omega))
        else tripleDot2L (ds[sv]'(by omega)) (ts[l]'(by omega))) +
      tail1 * ctx1.page (20 * l + 19) := by
    simp only [stateGather, hl, ↓reduceIte, l0, l1, List.tail_cons, hlow0_127, hlow0, hlow1,
      m2B_mul, mul_zero, zero_mul, add_zero, tail1]
    have hdot (ctx : DotContext) (odd : Bool)
        (hp : ctx.page = fun j => (routedPages2L odd ws poly k).getD (j % 8192) 0) :
        dotGFArr (prepareGather 20 (cacheEq (r.drop 7))) (prepPages ctx).rows 0 (20 * l) 20 =
        ∑ m ∈ range 20, (eqTable (r.drop 7)).read m *
          (ls ((40 * l + (if odd then 1 else 0) + 2 * m) % 31) *
            vals.getD ((40 * l + (if odd then 1 else 0) + 2 * m) / 31) 0) := by
      rw [prepPages, gather_sum _ _ _ _ _ _ _ (by decide) (by omega)]
      refine sum_congr rfl fun m hm => ?_
      have hm' := mem_range.mp hm
      rw [Nat.zero_add, hp]
      dsimp only
      rw [routedPages2L_lt_3000 odd ws poly k (20 * l + m) (by omega)]
      simp only [eqTable_eq, ls, vals]
      have harg : 2 * (20 * l + m) + (if odd then 1 else 0) =
          40 * l + (if odd then 1 else 0) + 2 * m := by omega
      rw [harg]
    rw [hdot ctx0 false hp0, hdot ctx1 true hp1]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hd := dTriples2L_eval (eqTable (r.drop 7)).read ls vals (r.getD 6 0) common6 l hl
    dsimp only at hd
    rw [hd]
    ring
  have hseg (off : Nat) (ho : off + 25 ≤ 150) :
      sumU (fun j => multiplyGatherFactors (w.getD j gf0) (prepareGatherFactor
        (stateGather r l0.tail ctx0 (prepPages ctx0).rows (j + off) +
         stateGather r l1.tail ctx1 (prepPages ctx1).rows (j + off)))) 0 25 =
      common6 * rowStart2L w ts ds off hcond.1 (by omega) ho hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2 +
      tail1 * ∑ j ∈ range 25, (a * col.left.getD j 0 + b * col.right.getD j 0) * ctx1.page (20 * (off + j) + 19) := by
    rw [rowStart2L_eq, sumU_list_eq, sumU_list_eq, mul_sum, mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have hwg : w.getD j gf0 = prepareGatherFactor (a * col.left.getD j 0 + b * col.right.getD j 0) := by
      dsimp only [w]
      rw [prepareGather_eq_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
        dite_eq_left hj', Option.getD_some, blend_ab_eq]
    have hds_g : ds.getD ((40 * (off + j)) % 31) triple0 = ds[(40 * (off + j)) % 31]'(by
        have := Nat.mod_lt (40 * (off + j)) (by decide : 0 < 31); omega) := by
      have hlt := Nat.mod_lt (40 * (off + j)) (by decide : 0 < 31)
      simp [Array.getD_eq_getD_getElem?, show (40 * (off + j)) % 31 < ds.size by omega]
    have hts_g : ts.getD (off + j) triple0 = ts[off + j]'(by omega) := by
      simp [Array.getD_eq_getD_getElem?, show off + j < ts.size by omega]
    dsimp only
    rw [hwg, hds_g, hts_g, multiplyGatherFactors_eq, multiplyGatherFactors_eq, fin_m2U_eq, fin_m2U_eq,
      show j + off = off + j by omega, hstate (off + j) (by omega)]
    ring
  have hsum25 (m : Nat) (f : Nat → FE2) :
      ∑ l ∈ range (25 * m), f l = ∑ seg ∈ range m, ∑ j ∈ range 25, f (25 * seg + j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 25 * (m + 1) = 25 * m + 25 by omega, sum_range_add, ih]
      conv_rhs => rw [sum_range_succ]
  unfold lanesNoTail2L Tables.lanes
  dsimp only
  rw [dite_eq_left hcond]
  cases first with
  | none =>
    simp only [Option.map_none, Packed674.Unified.Terminal.Grid.Tables.laneContract, sumRangeFE2_eq, m2B_mul]
    rw [show (150 : Nat) = 25 * 6 by decide, hsum25 6, mul_sum, mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun seg hsg => ?_
    have hsg' := mem_range.mp hsg
    rw [dite_eq_left hsg', hseg (25 * seg) (by omega)]
    have hinner : ∑ j ∈ range 25, col.seg.getD ((25 * seg + j) / 25) 0 *
        (a * col.left.getD ((25 * seg + j) % 25) 0 + b * col.right.getD ((25 * seg + j) % 25) 0) *
        ctx1.page (20 * (25 * seg + j) + 19) =
        col.seg.getD seg 0 * ∑ j ∈ range 25,
          (a * col.left.getD j 0 + b * col.right.getD j 0) * ctx1.page (20 * (25 * seg + j) + 19) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [show (25 * seg + j) / 25 = seg by omega, show (25 * seg + j) % 25 = j by omega]
      ring
    rw [hinner]; ring
  | some bottom =>
    simp only [Option.map_some, Packed674.Unified.Terminal.Grid.Tables.laneContract, sumRangeFE2_eq, m2B_mul, dotGFFE2_eq]
    rw [show (6 : Nat) = 1 + 5 by decide, sum_range_add, sum_range_one]
    simp only [Nat.mul_zero, Nat.add_zero]
    have hcar : sumU (fun j => multiplyGatherFactors (w.getD j gf0)
        (prepareGatherFactor (if j < 25 then bottom.getD j 0 else
          stateGather r l0.tail ctx0 (prepPages ctx0).rows (j - 25) +
          stateGather r l1.tail ctx1 (prepPages ctx1).rows (j - 25)))) 0 25 =
        sumU (fun j => multiplyGatherFactors (w.getD j gf0) (prepareGatherFactor (bottom.getD j 0))) 0 25 := by
      rw [sumU_list_eq, sumU_list_eq]
      refine sum_congr rfl fun j hj => ?_
      simp [mem_range.mp hj]
    rw [hcar, add_assoc]
    refine congrArg₂ (· + ·) rfl ?_
    rw [show (125 : Nat) = 25 * 5 by decide, hsum25 5, mul_sum, mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    have hq' := mem_range.mp hq
    have hsub : sumU (fun j => multiplyGatherFactors (w.getD j gf0)
        (prepareGatherFactor (if j + 25 * (1 + q) < 25 then bottom.getD (j + 25 * (1 + q)) 0 else
          stateGather r l0.tail ctx0 (prepPages ctx0).rows (j + 25 * (1 + q) - 25) +
          stateGather r l1.tail ctx1 (prepPages ctx1).rows (j + 25 * (1 + q) - 25)))) 0 25 =
        sumU (fun j => multiplyGatherFactors (w.getD j gf0) (prepareGatherFactor
          (stateGather r l0.tail ctx0 (prepPages ctx0).rows (j + 25 * q) +
           stateGather r l1.tail ctx1 (prepPages ctx1).rows (j + 25 * q)))) 0 25 := by
      rw [sumU_list_eq, sumU_list_eq]
      refine sum_congr rfl fun j _ => ?_
      simp only [show ¬ j + 25 * (1 + q) < 25 by omega, ↓reduceIte,
        show j + 25 * (1 + q) - 25 = j + 25 * q by omega]
    rw [dite_eq_left hq', hsub, hseg (25 * q) (by omega), show 1 + q = q + 1 by omega]
    have hinner : ∑ j ∈ range 25, col.seg.getD ((25 * q + j) / 25 + 1) 0 *
        (a * col.left.getD ((25 * q + j) % 25) 0 + b * col.right.getD ((25 * q + j) % 25) 0) *
        ctx1.page (20 * (25 * q + j) + 19) =
        col.seg.getD (q + 1) 0 * ∑ j ∈ range 25,
          (a * col.left.getD j 0 + b * col.right.getD j 0) * ctx1.page (20 * (25 * q + j) + 19) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [show (25 * q + j) / 25 = q by omega, show (25 * q + j) % 25 = j by omega]
      ring
    rw [hinner]; ring

private theorem lanes_some_congr (col : LaneRow) (l0 : List FE2) (st f g : Pages)
    (h : ∀ l < 25, f l = g l) :
    Tables.lanes col l0 st (some f) = Tables.lanes col l0 st (some g) := by
  simp only [Packed674.Unified.Terminal.Grid.Tables.lanes_eq, sumRangeFE2_eq, m2B_mul]
  refine sum_congr rfl fun l _ => ?_
  split
  · rename_i hl; rw [h l hl]
  · rfl

private theorem lanes_add_none (col : LaneRow) (l0 l1 : List FE2) (ht : l0.take 1 = l1.take 1)
    (st0 st1 : Pages) :
    Tables.lanes col l0 st0 none + Tables.lanes col l1 st1 none =
      Tables.lanes col l0 (fun l => st0 l + st1 l) none := by
  simp only [Packed674.Unified.Terminal.Grid.Tables.lanes_eq, sumRangeFE2_eq, m2B_mul,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  have hs : scaleRuns col.read l1 l = scaleRuns col.read l0 l := by simp [scaleRuns, ht]
  rw [hs, mul_add]

private theorem lanes_add_some (col : LaneRow) (l0 l1 : List FE2) (ht : l0.take 1 = l1.take 1)
    (st0 st1 in0 in1 : Pages) :
    Tables.lanes col l0 st0 (some in0) + Tables.lanes col l1 st1 (some in1) =
      Tables.lanes col l0 (fun l => st0 l + st1 l) (some fun l => in0 l + in1 l) := by
  simp only [Packed674.Unified.Terminal.Grid.Tables.lanes_eq, sumRangeFE2_eq, m2B_mul,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  have hs : scaleRuns col.read l1 l = scaleRuns col.read l0 l := by simp [scaleRuns, ht]
  rw [hs]
  split <;> ring

/-! ### 3. Fused `messagePair2L` (`dotGFArr4`) + `Carry.pair 6` + Split `carryVar2L` / `carryConst` -/

private structure CarryRow2L where
  point : List FE2
  r6List : List FE2
  r6 : FE2
  digit : Pages
  page : Pages
  msg : Array GatherFactor
  firstArr : Array FE2
  restArr : Array FE2
  sig0Val : FE2
  sig1GF : Array GatherFactor
  sig9GF : Array GatherFactor
  suffixGF : Array GatherFactor
  d0 : FE2
  d64 : FE2
  d0_3 : Array FE2
  d69_71 : Array FE2
  p16 : FE2
  p17 : FE2
  p18 : FE2
  p19 : FE2
  pad : Pages

private def fromEndpoint2L (e : Tables.Endpoint) : CarryRow2L :=
  let t := e.point.take 7
  let ft := (eqTable (t.take 4)).read
  let rt := (eqTable (t.drop 4)).read
  let sg := (eqTable (t.drop 3)).read
  ⟨e.point, e.point.take 6, e.point.getD 6 0, e.digit, e.page,
   prepareGather 16 e.page,
   Array.ofFn (fun i : Fin 16 => ft i.val),
   Array.ofFn (fun i : Fin 8 => rt i.val),
   sg 0,
   prepareGather 8 (fun i => sg (1 + i)),
   prepareGather 8 (fun i => if i < 7 then sg (9 + i) else 0),
   prepareGather 32 (fun i => if i < 31 then e.digit (2452 + i) else 0),
   e.digit 0, e.digit 64,
   Array.ofFn (fun i : Fin 4 => e.digit i.val),
   Array.ofFn (fun i : Fin 3 => e.digit (69 + i.val)),
   e.page 16, e.page 17, e.page 18, e.page 19,
   (padWords (fun i => m2B (e.digit i) (e.page (i / 128)))).read⟩

private theorem fromEndpoint2L_r6 (e : Tables.Endpoint) : (fromEndpoint2L e).r6 = e.point.getD 6 0 := rfl
private theorem fromEndpoint2L_r6List (e : Tables.Endpoint) : (fromEndpoint2L e).r6List = e.point.take 6 := rfl
private theorem fromEndpoint2L_digit (e : Tables.Endpoint) : (fromEndpoint2L e).digit = e.digit := rfl
private theorem fromEndpoint2L_page (e : Tables.Endpoint) : (fromEndpoint2L e).page = e.page := rfl
private theorem fromEndpoint2L_pad (e : Tables.Endpoint) :
    (fromEndpoint2L e).pad = (padWords (fun i => m2B (e.digit i) (e.page (i / 128)))).read := rfl
private theorem endpoint_point (top : Bool) (p : List FE2) : (Tables.endpoint top p).point = p := rfl
private theorem endpoint_page (top : Bool) (p : List FE2) : (Tables.endpoint top p).page = (eqTable (p.drop 7)).read := rfl

private def preparedWindow4_2L (u : Array FE2) (p : Array FE2)
    (d : Array GatherFactor) : Array FE2 :=
  let w := prepareGather 32 fun i =>
    m2B (u.getD (i % 16) 0) (p.getD ((i % 16) + (1 - i / 16)) 0)
  Array.ofFn fun l : Fin 17 => dotGFArr4 w d (16 - l.val) 0 4

private theorem refetch17 (x : Array FE2) (h : x.size = 17) :
    (Array.ofFn fun i : Fin 17 => x.getD i.val 0) = x := by
  ext i hi hj
  · simp [h]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]

private def messagePair2L (d0 d1 : Carry.Shared) (digit4 w4 : Array GatherFactor)
    (b : CarryRow2L) (base6 : List FE2) (ctx0 ctx1 : DotContext) : Array FE2 :=
  let r := b.point.take 7
  if 4 ≤ r.length ∧ base6.length = 6 then
    let p0 := Array.ofFn fun q : Fin 17 => dotGFArr4 b.msg d0.stream 0 (16 * q.val) 4
    let p1 := Array.ofFn fun q : Fin 17 => dotGFArr4 b.msg d1.stream 0 (16 * q.val) 4
    let w01 := prepareGather 20 fun k =>
      let j1 := k + 4
      m2B (b.restArr.getD (k % 8) 0) (p0.getD (2 * (k % 8) + (2 - k / 8)) 0) +
      m2B (b.restArr.getD (j1 % 8) 0) (p1.getD (2 * (j1 % 8) + (2 - j1 / 8)) 0)
    let tSum := Array.ofFn fun l : Fin 17 => dotGFArr4 w01 w4 (16 - l.val) 0 1
    preparedWindow4_2L b.firstArr tSum digit4
  else
    Array.ofFn fun l : Fin 17 =>
      (Carry.fastMessage r (base6 ++ [0]) b.page ctx0 d0).read l.val +
      (Carry.fastMessage r (base6 ++ [1]) b.page ctx1 d1).read l.val

private theorem messagePair2L_eq (d0 d1 : Carry.Shared) (r base6 : List FE2)
    (ctx0 ctx1 : DotContext) (hb : base6.length = 6) (l : Nat) (hl : l < 17) :
    let digit4 := prepareGather 16 (eqTable (base6.take 4)).read
    let w4 := prepareGather 4 (eqTable (base6.drop 4)).read
    (messagePair2L d0 d1 digit4 w4 (fromEndpoint2L (Tables.endpoint false r)) base6 ctx0 ctx1).getD l 0 =
      (Carry.fastMessage (r.take 7) (base6 ++ [0]) (eqTable (r.drop 7)).read ctx0 d0).read l +
      (Carry.fastMessage (r.take 7) (base6 ++ [1]) (eqTable (r.drop 7)).read ctx1 d1).read l := by
  dsimp only
  unfold messagePair2L Carry.fastMessage fromEndpoint2L Tables.endpoint
  dsimp only
  have hlen0 : 4 ≤ (base6 ++ [0]).length := by simp [hb]
  have hlen1 : 4 ≤ (base6 ++ [1]).length := by simp [hb]
  by_cases hr4 : 4 ≤ (r.take 7).length
  · simp only [hr4, hb, and_self, ↓reduceIte, hlen0, hlen1, hl, dotGFArr4_eq,
      show (4 : Nat) * 4 = 16 by decide, show (4 : Nat) * 1 = 4 by decide]
    have ht0 : (base6 ++ [0]).take 4 = base6.take 4 := by rw [List.take_append_of_le_length (by omega)]
    have ht1 : (base6 ++ [1]).take 4 = base6.take 4 := by rw [List.take_append_of_le_length (by omega)]
    have hd0 : (base6 ++ [0]).drop 4 = base6.drop 4 ++ [0] := by rw [List.drop_append_of_le_length (by omega)]
    have hd1 : (base6 ++ [1]).drop 4 = base6.drop 4 ++ [1] := by rw [List.drop_append_of_le_length (by omega)]
    have hbd : (base6.drop 4).length = 2 := by simp [hb]
    have hrest_get (m : Nat) :
        (Array.ofFn fun i : Fin 8 => (eqTable ((r.take 7).drop 4)).read i.val).getD (m % 8) 0 =
          (eqTable ((r.take 7).drop 4)).read (m % 8) := by
      simp [Array.getD_eq_getD_getElem?, Nat.mod_lt m (by decide : 0 < 8)]
    have hfirst_get (m : Nat) :
        (Array.ofFn fun i : Fin 16 => (eqTable ((r.take 7).take 4)).read i.val).getD (m % 16) 0 =
          (eqTable ((r.take 7).take 4)).read (m % 16) := by
      simp [Array.getD_eq_getD_getElem?, Nat.mod_lt m (by decide : 0 < 16)]
    have heq0 (j : Nat) (hj : j < 8) :
        (eqTable ((base6 ++ [0]).drop 4)).read j =
          if j < 4 then (eqTable (base6.drop 4)).read j else 0 := by
      rw [hd0, eqTable_eq, eqTable_eq, cacheEq_eq, cacheEq_eq, eqAtFB_eq, eqAtFB_eq,
        eqAtF_append, hbd, show (2 : Nat) ^ 2 = 4 by decide]
      by_cases hj4 : j < 4
      · simp only [hj4, ↓reduceIte, Nat.div_eq_of_lt hj4, eqAtF, show (0 : Nat) % 2 ≠ 1 by decide,
          mul_one, add_zero]
      · have hdiv : j / 4 = 1 := by omega
        simp only [hj4, ↓reduceIte, hdiv, eqAtF, show (1 : Nat) % 2 = 1 by decide, zero_mul, mul_zero]
    have heq1 (j : Nat) (hj : j < 8) :
        (eqTable ((base6 ++ [1]).drop 4)).read j =
          if j < 4 then 0 else (eqTable (base6.drop 4)).read (j - 4) := by
      rw [hd1, eqTable_eq, eqTable_eq, cacheEq_eq, cacheEq_eq, eqAtFB_eq, eqAtFB_eq,
        eqAtF_append, hbd, show (2 : Nat) ^ 2 = 4 by decide]
      by_cases hj4 : j < 4
      · simp only [hj4, ↓reduceIte, Nat.div_eq_of_lt hj4, eqAtF, show (0 : Nat) % 2 ≠ 1 by decide,
          ↓reduceIte, fe2_add_self, zero_mul, mul_zero]
      · have hdiv : j / 4 = 1 := by omega
        have hmod : j % 4 = j - 4 := by omega
        simp only [hj4, ↓reduceIte, hdiv, eqAtF, show (1 : Nat) % 2 = 1 by decide, ↓reduceIte, mul_one]
        rw [eqAtF_mod (base6.drop 4) j, hbd, show (2 : Nat) ^ 2 = 4 by decide, hmod]
    have hinner (u v : Pages) (p : Array FE2) : Carry.inner u v p = Carry.windows 8 2 u v p :=
      refetch17 _ (by simp [Carry.windows])
    rw [hinner, hinner, ht0, ht1]
    set t0 := Carry.windows 8 2 (eqTable ((r.take 7).drop 4)).read (eqTable ((base6 ++ [0]).drop 4)).read
      (Carry.messageDots d0 (eqTable (r.drop 7)).read)
    set t1 := Carry.windows 8 2 (eqTable ((r.take 7).drop 4)).read (eqTable ((base6 ++ [1]).drop 4)).read
      (Carry.messageDots d1 (eqTable (r.drop 7)).read)
    set p0 := Array.ofFn fun q : Fin 17 =>
      dotGFArr (prepareGather 16 (eqTable (r.drop 7)).read) d0.stream 0 (16 * q.val) 16
    set p1 := Array.ofFn fun q : Fin 17 =>
      dotGFArr (prepareGather 16 (eqTable (r.drop 7)).read) d1.stream 0 (16 * q.val) 16
    have hp0_eq (q : Nat) (hq : q < 17) :
        p0.getD q 0 = (Carry.messageDots d0 (eqTable (r.drop 7)).read).getD q 0 := by
      simp only [p0, Carry.messageDots, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
        dite_eq_left hq, dite_eq_left (show q < 18 by omega), Option.getD_some]
    have hp1_eq (q : Nat) (hq : q < 17) :
        p1.getD q 0 = (Carry.messageDots d1 (eqTable (r.drop 7)).read).getD q 0 := by
      simp only [p1, Carry.messageDots, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
        dite_eq_left hq, dite_eq_left (show q < 18 by omega), Option.getD_some]
    have htSum_eq (m : Nat) (hm : m < 17) :
        (Array.ofFn fun l : Fin 17 => dotGFArr
          (prepareGather 20 fun k =>
            m2B ((Array.ofFn fun i : Fin 8 => (eqTable ((r.take 7).drop 4)).read i.val).getD (k % 8) 0)
              (p0.getD (2 * (k % 8) + (2 - k / 8)) 0) +
            m2B ((Array.ofFn fun i : Fin 8 => (eqTable ((r.take 7).drop 4)).read i.val).getD ((k + 4) % 8) 0)
              (p1.getD (2 * ((k + 4) % 8) + (2 - (k + 4) / 8)) 0))
          (prepareGather 4 (eqTable (base6.drop 4)).read) (16 - l.val) 0 4).getD m 0 =
        t0.getD m 0 + t1.getD m 0 := by
      conv_lhs => rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hm, Option.getD_some]
      dsimp only
      conv_rhs =>
        rw [show t0.getD m 0 = dotGFArr (prepareGather (16 + 8) fun i =>
          m2B ((eqTable ((r.take 7).drop 4)).read (i % 8))
            ((Carry.messageDots d0 (eqTable (r.drop 7)).read).getD (2 * (i % 8) + (16 / 8 - i / 8)) 0))
          (prepareGather 8 (eqTable ((base6 ++ [0]).drop 4)).read) (16 - m) 0 8 by
            simp only [t0, Carry.windows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hm, Option.getD_some]]
        rw [show t1.getD m 0 = dotGFArr (prepareGather (16 + 8) fun i =>
          m2B ((eqTable ((r.take 7).drop 4)).read (i % 8))
            ((Carry.messageDots d1 (eqTable (r.drop 7)).read).getD (2 * (i % 8) + (16 / 8 - i / 8)) 0))
          (prepareGather 8 (eqTable ((base6 ++ [1]).drop 4)).read) (16 - m) 0 8 by
            simp only [t1, Carry.windows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hm, Option.getD_some]]
      rw [gather_sum _ _ _ _ _ _ _ (by omega) (by decide),
        gather_sum _ _ _ _ _ _ _ (by omega) (by decide),
        gather_sum _ _ _ _ _ _ _ (by omega) (by decide)]
      rw [show range 8 = range (4 + 4) by rfl, sum_range_add, sum_range_add]
      have hz_t0 : ∑ x ∈ range 4,
          m2B ((eqTable ((r.take 7).drop 4)).read ((16 - m + (4 + x)) % 8))
            ((Carry.messageDots d0 (eqTable (r.drop 7)).read).getD
              (2 * ((16 - m + (4 + x)) % 8) + (16 / 8 - (16 - m + (4 + x)) / 8)) 0) *
          (eqTable ((base6 ++ [0]).drop 4)).read (0 + (4 + x)) = 0 :=
        sum_eq_zero fun x hx => by
          have hx' := mem_range.mp hx
          rw [Nat.zero_add, heq0 (4 + x) (by omega), ite_eq_right (by omega), mul_zero]
      have hz_t1 : ∑ x ∈ range 4,
          m2B ((eqTable ((r.take 7).drop 4)).read ((16 - m + x) % 8))
            ((Carry.messageDots d1 (eqTable (r.drop 7)).read).getD
              (2 * ((16 - m + x) % 8) + (16 / 8 - (16 - m + x) / 8)) 0) *
          (eqTable ((base6 ++ [1]).drop 4)).read (0 + x) = 0 :=
        sum_eq_zero fun x hx => by
          have hx' := mem_range.mp hx
          rw [Nat.zero_add, heq1 x (by omega), ite_eq_left hx', mul_zero]
      rw [hz_t0, hz_t1, add_zero, zero_add, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_range.mp hx
      simp only [Nat.zero_add, hrest_get]
      rw [heq0 x (by omega), ite_eq_left hx', heq1 (4 + x) (by omega),
        ite_eq_right (by omega), show 4 + x - 4 = x by omega, show (16 : Nat) / 8 = 2 by decide,
        show 16 - m + (4 + x) = 16 - m + x + 4 by omega,
        hp0_eq _ (by omega), hp1_eq _ (by omega), add_mul]
    set tSum := Array.ofFn fun l : Fin 17 => dotGFArr
      (prepareGather 20 fun k =>
        m2B ((Array.ofFn fun i : Fin 8 => (eqTable ((r.take 7).drop 4)).read i.val).getD (k % 8) 0)
          (p0.getD (2 * (k % 8) + (2 - k / 8)) 0) +
        m2B ((Array.ofFn fun i : Fin 8 => (eqTable ((r.take 7).drop 4)).read i.val).getD ((k + 4) % 8) 0)
          (p1.getD (2 * ((k + 4) % 8) + (2 - (k + 4) / 8)) 0))
      (prepareGather 4 (eqTable (base6.drop 4)).read) (16 - l.val) 0 4
    conv_lhs =>
      rw [show (preparedWindow4_2L (Array.ofFn fun i : Fin 16 => (eqTable ((r.take 7).take 4)).read i.val) tSum
        (prepareGather 16 (eqTable (base6.take 4)).read)).getD l 0 =
        dotGFArr (prepareGather (16 + 16) fun i =>
          m2B ((Array.ofFn fun j : Fin 16 => (eqTable ((r.take 7).take 4)).read j.val).getD (i % 16) 0)
            (tSum.getD (1 * (i % 16) + (16 / 16 - i / 16)) 0))
          (prepareGather 16 (eqTable (base6.take 4)).read) (16 - l) 0 16 by
            simp only [preparedWindow4_2L, dotGFArr4_eq, show (4 : Nat) * 4 = 16 by decide,
              show (16 : Nat) + 16 = 32 by decide, show (16 : Nat) / 16 = 1 by decide, Nat.one_mul,
              Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hl, Option.getD_some]]
    conv_rhs =>
      rw [show (Carry.windows 16 1 (eqTable ((r.take 7).take 4)).read (eqTable (base6.take 4)).read t0).getD l 0 =
        dotGFArr (prepareGather (16 + 16) fun i =>
          m2B ((eqTable ((r.take 7).take 4)).read (i % 16))
            (t0.getD (1 * (i % 16) + (16 / 16 - i / 16)) 0))
          (prepareGather 16 (eqTable (base6.take 4)).read) (16 - l) 0 16 by
            simp only [Carry.windows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hl, Option.getD_some]]
      rw [show (Carry.windows 16 1 (eqTable ((r.take 7).take 4)).read (eqTable (base6.take 4)).read t1).getD l 0 =
        dotGFArr (prepareGather (16 + 16) fun i =>
          m2B ((eqTable ((r.take 7).take 4)).read (i % 16))
            (t1.getD (1 * (i % 16) + (16 / 16 - i / 16)) 0))
          (prepareGather 16 (eqTable (base6.take 4)).read) (16 - l) 0 16 by
            simp only [Carry.windows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hl, Option.getD_some]]
    rw [gather_sum _ _ _ _ _ _ _ (by omega) (by decide),
      gather_sum _ _ _ _ _ _ _ (by omega) (by decide),
      gather_sum _ _ _ _ _ _ _ (by omega) (by decide), ← Finset.sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_range.mp hx
    have hidx : 1 * ((16 - l + x) % 16) + (16 / 16 - (16 - l + x) / 16) < 17 := by omega
    rw [hfirst_get, htSum_eq _ hidx]
    simp only [m2B_mul]
    have hdist3 (a b c d : FE2) : a * (b + c) * d = a * b * d + a * c * d := by ring
    exact hdist3 _ _ _ _
  · simp only [hr4, false_and, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      dite_eq_left hl, Option.getD_some]

private theorem eqAtFB_base6_0_hi {base6 : List FE2} (hb : base6.length = 6) {j : Nat}
    (hlo : 64 ≤ j) (hhi : j < 128) : eqAtFB (base6 ++ [0]) j = 0 := by
  rw [eqAtFB_eq, eqAtF_append, hb, show (2 : Nat) ^ 6 = 64 by decide, show j / 64 = 1 by omega]
  simp [eqAtF]

private theorem eqAtFB_base6_1_lo {base6 : List FE2} (hb : base6.length = 6) {j : Nat}
    (hhi : j < 64) : eqAtFB (base6 ++ [1]) j = 0 := by
  rw [eqAtFB_eq, eqAtF_append, hb, show (2 : Nat) ^ 6 = 64 by decide, Nat.div_eq_of_lt hhi]
  simp [eqAtF, fe2_add_self]

private theorem eqAtF_base6_0_lt64 {base6 : List FE2} (hb : base6.length = 6) {i : Nat} (hi : i < 64) :
    eqAtF (base6 ++ [0]) i = eqAtF base6 i := by
  rw [eqAtF_append, hb, show (2 : Nat) ^ 6 = 64 by decide, Nat.div_eq_of_lt hi]
  simp [eqAtF]

private theorem eqAtF_base6_1_ge64 {base6 : List FE2} (hb : base6.length = 6) {j : Nat} (hj : j < 64) :
    eqAtF (base6 ++ [1]) (64 + j) = eqAtF base6 j := by
  rw [eqAtF_append, hb, show (2 : Nat) ^ 6 = 64 by decide, show (64 + j) / 64 = 1 by omega,
    eqAtF_mod base6 (64 + j), hb, show (2 : Nat) ^ 6 = 64 by decide, show (64 + j) % 64 = j by omega]
  simp [eqAtF]

private theorem eqAtF_r7_split (r : List FE2) (hr : 7 ≤ r.length) (k : Nat) :
    eqAtF (r.take 7) k = eqAtF (r.take 6) (k % 64) * eqAtF [r.getD 6 0] (k / 64) := by
  have htake : r.take 7 = r.take 6 ++ [r.getD 6 0] := by
    have h6 : 6 < r.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem h6, Option.toList_some,
      List.getD_eq_getElem _ _ h6]
  rw [htake, eqAtF_append, show (r.take 6).length = 6 by simp; omega,
    show (2 : Nat) ^ 6 = 64 by decide, eqAtF_mod (r.take 6) k,
    show (r.take 6).length = 6 by simp; omega, show (2 : Nat) ^ 6 = 64 by decide]

private theorem carry_pair_fst_eq (n : Nat) (r p : List FE2)
    (hr : n ≤ r.length) (hp : p.length = n) :
    (Carry.pair n (r.take n) p).1 = digitPair n r p := by
  induction n generalizing r p with
  | zero =>
    cases p with
    | nil => simp [Carry.pair, digitPair, eqAtFB_eq, eqAtF, m2B_mul]
    | cons _ _ => simp at hp
  | succ m ih =>
    cases p with
    | nil => simp at hp
    | cons b bs =>
      cases r with
      | nil => simp at hr
      | cons a rs =>
        simp only [List.take_succ_cons, digitPair]
        change m2B (m2B (1 + a) (1 + b) + m2B a b) (Carry.pair m (rs.take m) bs).1 =
          m2B (1 + a + b) (digitPair m rs bs)
        rw [ih rs bs (by simpa using hr) (by simpa using hp), m2B_mul, m2B_mul, m2B_mul, m2B_mul]
        have halg (u v t : FE2) : ((1 + u) * (1 + v) + u * v) * t = (1 + u + v) * t := by
          have h2 : u * v + u * v = 0 := fe2_add_self _
          calc ((1 + u) * (1 + v) + u * v) * t = ((1 + u + v) + (u * v + u * v)) * t := by ring
            _ = (1 + u + v + 0) * t := by rw [h2]
            _ = (1 + u + v) * t := by rw [add_zero]
        exact halg a b _

private theorem carry_pair7_0_eq (r base6 : List FE2) (hr : 7 ≤ r.length) (hb : base6.length = 6) :
    (Carry.pair 7 (r.take 7) (base6 ++ [0])).2 =
      m2B (1 + r.getD 6 0) (Carry.pair 6 (r.take 6) base6).2 +
      m2B ((eqTable (r.take 7)).read 64) (eqAtFB (base6 ++ [0]) 63) := by
  rw [Carry.pair_eq, Carry.pair_eq]
  dsimp only
  rw [show (2 : Nat) ^ 7 - 1 = 64 + 63 by decide, sum_range_add]
  have hz : ∑ j ∈ range 63, eqAtF (r.take 7) (64 + j + 1) * eqAtF (base6 ++ [0]) (64 + j) = 0 :=
    sum_eq_zero fun j hj => by
      have hj' := mem_range.mp hj
      have h0 := eqAtFB_base6_0_hi hb (show 64 ≤ 64 + j by omega) (show 64 + j < 128 by omega)
      rw [eqAtFB_eq] at h0; rw [h0, mul_zero]
  rw [hz, add_zero, show (64 : Nat) = 63 + 1 by decide, sum_range_succ]
  rw [show (2 : Nat) ^ 6 - 1 = 63 by decide, m2B_mul, m2B_mul, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
  · have hi' := mem_range.mp hi
    rw [eqAtF_r7_split r hr (i + 1), Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega),
      eqAtF_base6_0_lt64 hb (by omega)]
    simp only [eqAtF, show (0 : Nat) % 2 ≠ 1 by decide, ↓reduceIte, mul_one]; ring
  · rw [eqTable_eq, cacheEq_eq, eqAtFB_eq, eqAtFB_eq]

private theorem carry_pair7_1_eq (r base6 : List FE2) (hr : 7 ≤ r.length) (hb : base6.length = 6) :
    (Carry.pair 7 (r.take 7) (base6 ++ [1])).2 =
      m2B (r.getD 6 0) (Carry.pair 6 (r.take 6) base6).2 := by
  rw [Carry.pair_eq, Carry.pair_eq]
  dsimp only
  rw [show (2 : Nat) ^ 7 - 1 = 64 + 63 by decide, sum_range_add]
  have hz : ∑ i ∈ range 64, eqAtF (r.take 7) (i + 1) * eqAtF (base6 ++ [1]) i = 0 :=
    sum_eq_zero fun i hi => by
      have hi' := mem_range.mp hi
      have h0 := eqAtFB_base6_1_lo hb hi'
      rw [eqAtFB_eq] at h0; rw [h0, mul_zero]
  rw [hz, zero_add, show (2 : Nat) ^ 6 - 1 = 63 by decide, m2B_mul, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [eqAtF_r7_split r hr (64 + j + 1), show (64 + j + 1) % 64 = j + 1 by omega,
    show (64 + j + 1) / 64 = 1 by omega, eqAtF_base6_1_ge64 hb (by omega)]
  simp only [eqAtF, show (1 : Nat) % 2 = 1 by decide, ↓reduceIte, mul_one]; ring

private theorem digitPair_take_append (n : Nat) (r base : List FE2) (x : FE2)
    (hn6 : n ≤ 6) (hb : n ≤ base.length) :
    digitPair n (r.take 7) (base ++ [x]) = digitPair n (r.take 6) base := by
  have h1 : ∀ m a b, digitPair m a b = digitPair m (a.take m) (b.take m) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro a b
      cases a with
      | nil =>
        cases b with
        | nil => rfl
        | cons bh bt => simp only [digitPair, List.take_nil, List.take_succ_cons]; simpa using ih [] bt
      | cons ah at_ =>
        cases b with
        | nil => simp only [digitPair, List.take_nil, List.take_succ_cons]; simpa using ih at_ []
        | cons bh bt =>
          simp only [digitPair, List.take_succ_cons]
          exact congrArg (m2B _) (ih at_ bt)
  rw [h1 n (r.take 7), h1 n (r.take 6), List.take_take, List.take_take,
    min_eq_left (by omega), min_eq_left (by omega), List.take_append_of_le_length hb]

private theorem sigA0_eq (base6 : List FE2) (hb : base6.length = 6) (j : Nat) (hj : j < 16) :
    (eqTable ((base6 ++ [0]).drop 3)).read j =
      if j < 8 then (eqTable (base6.drop 3)).read j else 0 := by
  have hd : (base6 ++ [0]).drop 3 = base6.drop 3 ++ [0] := by rw [List.drop_append_of_le_length (by omega)]
  have hbd : (base6.drop 3).length = 3 := by simp [hb]
  rw [hd, eqTable_eq, eqTable_eq, cacheEq_eq, cacheEq_eq, eqAtFB_eq, eqAtFB_eq,
    eqAtF_append, hbd, show (2 : Nat) ^ 3 = 8 by decide]
  by_cases hj8 : j < 8
  · simp only [hj8, ↓reduceIte, Nat.div_eq_of_lt hj8, eqAtF, show (0 : Nat) % 2 ≠ 1 by decide,
      mul_one, add_zero]
  · simp only [hj8, ↓reduceIte, show j / 8 = 1 by omega, eqAtF, show (1 : Nat) % 2 = 1 by decide,
      zero_mul, mul_zero]

private theorem sigA1_eq (base6 : List FE2) (hb : base6.length = 6) (j : Nat) (hj : j < 16) :
    (eqTable ((base6 ++ [1]).drop 3)).read j =
      if j < 8 then 0 else (eqTable (base6.drop 3)).read (j - 8) := by
  have hd : (base6 ++ [1]).drop 3 = base6.drop 3 ++ [1] := by rw [List.drop_append_of_le_length (by omega)]
  have hbd : (base6.drop 3).length = 3 := by simp [hb]
  rw [hd, eqTable_eq, eqTable_eq, cacheEq_eq, cacheEq_eq, eqAtFB_eq, eqAtFB_eq,
    eqAtF_append, hbd, show (2 : Nat) ^ 3 = 8 by decide]
  by_cases hj8 : j < 8
  · simp only [hj8, ↓reduceIte, Nat.div_eq_of_lt hj8, eqAtF, show (0 : Nat) % 2 ≠ 1 by decide,
      ↓reduceIte, fe2_add_self, zero_mul, mul_zero]
  · simp only [hj8, ↓reduceIte, show j / 8 = 1 by omega, eqAtF, show (1 : Nat) % 2 = 1 by decide,
      ↓reduceIte, mul_one]
    rw [eqAtF_mod (base6.drop 3) j, hbd, show (2 : Nat) ^ 3 = 8 by decide, show j % 8 = j - 8 by omega]

private def carrySigPages2L (ctx0 ctx1 : DotContext) : Array GatherFactor :=
  prepareGather 136 fun idx =>
    let l := idx / 8
    let q := idx % 8
    if q < 4 then ctx0.page (7936 + 4 * l + q)
    else ctx1.page (7936 + 4 * l + (q - 4))

private def carryS0 : Array Nat := Array.ofFn fun l : Fin 25 => (5000 + 40 * l.val) % 31
private def carryB0 : Array Nat := Array.ofFn fun l : Fin 25 => (5000 + 40 * l.val) / 31

private theorem carryS0_get (l : Nat) (hl : l < 25) : carryS0.getD l 0 = (5000 + 40 * l) % 31 := by
  simp [carryS0, Array.getD_eq_getD_getElem?, hl]

private theorem carryB0_get (l : Nat) (hl : l < 25) : carryB0.getD l 0 = (5000 + 40 * l) / 31 := by
  simp [carryB0, Array.getD_eq_getD_getElem?, hl]

private theorem carry_h0_mod_ne_zero (l : Nat) (hl : l < 25) : (5000 + 40 * l) % 31 ≠ 0 := by omega
private theorem carry_h0_mod_30_iff (l : Nat) (hl : l < 25) : (5000 + 40 * l) % 31 = 30 ↔ l = 23 := by omega

private def carryConstPgFn2L (ctx0 ctx1 : DotContext) (pads0 pads1 : Nat → Nat → FE2) (idx : Nat) : FE2 :=
  if idx < 25 then
    let a := yAddr 0 idx - 1
    m2B (ctx1.low a) (ctx1.page (a / 128))
  else if idx < 50 then
    let l := idx - 25
    let a := yAddr 0 l - 1
    m2B (ctx1.low 127) (ctx1.page (a / 128 + 16))
  else if idx < 75 then
    let l := idx - 50
    let a := yAddr 0 l - 1
    m2B (ctx0.low 0) (ctx0.page (a / 128 + 17))
  else if idx < 100 then
    let l := idx - 75
    let a := yAddr 0 l - 1
    m2B (ctx0.low 1) (ctx0.page (a / 128 + 17))
  else if idx < 125 then
    let l := idx - 100
    let a := yAddr 0 l - 1
    m2B (ctx0.low 2) (ctx0.page (a / 128 + 17))
  else if idx < 193 then
    let t := idx - 125
    let p := t / 17
    let l := t % 17
    pads0 l p + pads1 l p
  else 0

private def carryConstPages2L (ctx0 ctx1 : DotContext) (pads0 pads1 : Nat → Nat → FE2) : Array GatherFactor :=
  prepareGather 196 (carryConstPgFn2L ctx0 ctx1 pads0 pads1)

private def carryConstAt2L (b : CarryRow2L) (ctx0 ctx1 : DotContext)
    (pads0 pads1 : Nat → Nat → FE2) (l : Nat) : FE2 :=
  let w := fun i => m2B (b.digit i) (b.page (i / 128))
  let a := yAddr 0 l - 1
  (-(w 0)) * (ctx1.low a * ctx1.page (a / 128)) +
  w 2048 * (ctx1.low 127 * ctx1.page (a / 128 + 16)) +
  w 2049 * (ctx0.low 0 * ctx0.page (a / 128 + 17)) +
  w 2050 * (ctx0.low 1 * ctx0.page (a / 128 + 17)) +
  w 2051 * (ctx0.low 2 * ctx0.page (a / 128 + 17)) +
  (if l < 17 then sumRangeFE2 4 (fun p => b.pad p * (pads0 l p + pads1 l p)) else 0)

private def makeWSig2L (b : CarryRow2L) (x0 y0 z0 z1 t1 : FE2) : Array GatherFactor :=
  prepareGather 8 fun i =>
    if i = 0 then m2B b.p16 x0
    else if i = 1 then m2B b.p16 y0 + m2B b.p17 z0
    else if i = 2 then m2B b.p17 y0 + m2B b.p18 z0
    else if i = 3 then m2B b.p18 y0 + m2B b.p19 z0
    else if i = 4 then m2B b.p16 z1
    else if i = 5 then m2B b.p17 z1
    else if i = 6 then m2B b.p18 z1
    else m2B b.p19 t1

private def carryVarStep2L (sigPages wSig : @& Array GatherFactor)
    (v20Pages e0Arr q1aArr vals msgSum : @& Array FE2)
    (d0GF c1GF d1GF v2GF : @& GatherFactor) (lv : Nat) : FE2 :=
  let sv := carryS0.getD lv 0
  let bv := carryB0.getD lv 0
  let vb0 := vals.getD bv 0
  let vb1 := vals.getD (bv + 1) 0
  let cont01 :=
    if lv = 23 then
      let c0 := mulGFF d0GF (e0Arr.getD sv 0) + mulGFF c1GF (e0Arr.getD (sv - 1) 0)
      let c1b := mulGFF d0GF (q1aArr.getD sv 0) + mulGFF c1GF (q1aArr.getD (sv - 1) 0) + mulGFF d1GF (e0Arr.getD 0 0)
      m2B c0 vb0 + m2B c1b vb1 + m2B (mulGFF d1GF (q1aArr.getD 0 0)) (vals.getD (bv + 2) 0)
    else
      let c0 := mulGFF d0GF (e0Arr.getD sv 0) + mulGFF c1GF (e0Arr.getD (sv - 1) 0) + mulGFF d1GF (e0Arr.getD (sv + 1) 0)
      let c1b := mulGFF d0GF (q1aArr.getD sv 0) + mulGFF c1GF (q1aArr.getD (sv - 1) 0) + mulGFF d1GF (q1aArr.getD (sv + 1) 0)
      m2B c0 vb0 + m2B c1b vb1
  let v2Term := mulGFF v2GF (v20Pages.getD lv 0)
  if lv < 17 then
    cont01 + v2Term + dotGFArr4 wSig sigPages 0 (8 * lv) 2 + msgSum.getD lv 0
  else
    cont01 + v2Term

private def buildWSig2L (ctx0 ctx1 : DotContext) (sigB3GF : Array GatherFactor) (sigB3_7 : FE2)
    (base6 : List FE2) (b : CarryRow2L) : Array GatherFactor :=
  let common3 := digitPair 3 b.r6List base6
  let z0 := m2B common3 (m2B b.sig0Val sigB3_7)
  let y0 := m2B common3 (dotGFArr4 b.sig9GF sigB3GF 0 0 2)
  let x0 := z0 + (m2B (b.d0_3.getD 0 0) (ctx0.low 56) + m2B (b.d0_3.getD 1 0) (ctx0.low 57) +
                  m2B (b.d0_3.getD 2 0) (ctx0.low 58) + m2B (b.d0_3.getD 3 0) (ctx0.low 59))
  let z1 := m2B common3 (dotGFArr4 b.sig1GF sigB3GF 0 0 2)
  let t1 := z1 + (m2B (b.d69_71.getD 0 0) (ctx1.low 125) + m2B (b.d69_71.getD 1 0) (ctx1.low 126) +
                  m2B (b.d69_71.getD 2 0) (ctx1.low 127))
  makeWSig2L b x0 y0 z0 z1 t1

private def carryVarLoop (sigPages wSig : @& Array GatherFactor)
    (v20Pages e0Arr q1aArr vals msgSum : @& Array FE2)
    (hv20 : 25 ≤ v20Pages.size) (he0 : 31 ≤ e0Arr.size) (hq1 : 31 ≤ q1aArr.size)
    (hvals : 196 ≤ vals.size) (hmsg : 17 ≤ msgSum.size)
    (d0GF c1GF d1GF v2GF : @& GatherFactor)
    (l sv bv : USize) (hl : l.toNat ≤ 25)
    (hinv : l.toNat < 25 → sv.toNat = (5000 + 40 * l.toNat) % 31 ∧ bv.toNat = (5000 + 40 * l.toNat) / 31)
    (out : Array FE2) : Array FE2 :=
  if hlt : l < (25 : USize) then
    have hl25 : l.toNat < 25 := by
      have := USize.lt_iff_toNat_lt.mp hlt; rw [u25_toNat] at this; exact this
    have hsb := hinv hl25
    have hsv_ne0 : 1 ≤ sv.toNat := by have := carry_h0_mod_ne_zero l.toNat hl25; omega
    have hsv_lt31 : sv.toNat < 31 := by omega
    have hbv_lt : bv.toNat + 2 < 196 := by omega
    have hsm1 : (sv - 1).toNat = sv.toNat - 1 := usize_toNat_sub_one sv hsv_ne0
    have hbv1 : (bv + 1).toNat = bv.toNat + 1 := usize_toNat_add_one bv (by omega)
    have hl1 : (l + 1).toNat = l.toNat + 1 := usize_toNat_add_one l (by omega)
    let vb0 := vals.uget bv (by omega)
    let vb1 := vals.uget (bv + 1) (by omega)
    let e0s := e0Arr.uget sv (by omega)
    let e0m := e0Arr.uget (sv - 1) (by omega)
    let q1s := q1aArr.uget sv (by omega)
    let q1m := q1aArr.uget (sv - 1) (by omega)
    let cont01 :=
      if hl23 : l == (23 : USize) then
        have hbv2 : ((bv + 1) + 1).toNat = bv.toNat + 2 := by
          have := usize_toNat_add_one (bv + 1) (by omega); omega
        let c0 := lin3GF d0GF c1GF d1GF e0s e0m 0
        let c1b := lin3GF d0GF c1GF d1GF q1s q1m (e0Arr.uget 0 (by rw [USize.toNat_zero]; omega))
        m2B c0 vb0 + m2B c1b vb1 + m2B (mulGFF d1GF (q1aArr.uget 0 (by rw [USize.toNat_zero]; omega))) (vals.uget ((bv + 1) + 1) (by omega))
      else
        have hne23 : l.toNat ≠ 23 := fun he => hl23 (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [u23_toNat]; exact he)))
        have hsv_lt30 : sv.toNat < 30 := by
          have := (carry_h0_mod_30_iff l.toNat hl25).not.mpr hne23; omega
        have hsp1 : (sv + 1).toNat = sv.toNat + 1 := usize_toNat_add_one sv (by omega)
        let c0 := lin3GF d0GF c1GF d1GF e0s e0m (e0Arr.uget (sv + 1) (by omega))
        let c1b := lin3GF d0GF c1GF d1GF q1s q1m (q1aArr.uget (sv + 1) (by omega))
        m2B c0 vb0 + m2B c1b vb1
    let v2Term := mulGFF v2GF (v20Pages.uget l (by omega))
    let val :=
      if hl17 : l < (17 : USize) then
        have hl17' : l.toNat < 17 := by
          have := USize.lt_iff_toNat_lt.mp hl17; rw [u17_toNat] at this; exact this
        cont01 + v2Term + dotGFArr4 wSig sigPages 0 (8 * l.toNat) 2 + msgSum.uget l (by omega)
      else cont01 + v2Term
    let svNext : USize := if sv < (22 : USize) then sv + (9 : USize) else sv - (22 : USize)
    let bvNext : USize := if sv < (22 : USize) then bv + (1 : USize) else bv + (2 : USize)
    have hinvNext : (l + 1).toNat < 25 →
        svNext.toNat = (5000 + 40 * (l + 1).toNat) % 31 ∧ bvNext.toNat = (5000 + 40 * (l + 1).toNat) / 31 := by
      intro _
      dsimp only [svNext, bvNext]
      by_cases h22s : sv < (22 : USize)
      · have hlt22 : sv.toNat < 22 := by have := USize.lt_iff_toNat_lt.mp h22s; rw [u22_toNat] at this; exact this
        rw [ite_eq_left h22s, ite_eq_left h22s]
        rw [usize_toNat_add_lt_2l sv 9 (by rw [u9_toNat]; omega), u9_toNat, hbv1, hl1]
        exact ⟨by omega, by omega⟩
      · have hge22 : 22 ≤ sv.toNat := by
          have : ¬ sv.toNat < (22 : USize).toNat := fun h => h22s (USize.lt_iff_toNat_lt.mpr h)
          rw [u22_toNat] at this; omega
        rw [ite_eq_right h22s, ite_eq_right h22s]
        rw [usize_toNat_sub_le_2l sv 22 (by rw [u22_toNat]; omega), u22_toNat,
            usize_toNat_add_lt_2l bv 2 (by rw [u2_toNat]; omega), u2_toNat, hl1]
        exact ⟨by omega, by omega⟩
    carryVarLoop sigPages wSig v20Pages e0Arr q1aArr vals msgSum hv20 he0 hq1 hvals hmsg
      d0GF c1GF d1GF v2GF (l + 1) svNext bvNext (by omega) hinvNext (out.push val)
  else out
termination_by 25 - l.toNat
decreasing_by omega

private theorem carryVarLoop_eq (sigPages wSig : Array GatherFactor)
    (v20Pages e0Arr q1aArr vals msgSum : Array FE2)
    (hv20 : 25 ≤ v20Pages.size) (he0 : 31 ≤ e0Arr.size) (hq1 : 31 ≤ q1aArr.size)
    (hvals : 196 ≤ vals.size) (hmsg : 17 ≤ msgSum.size)
    (d0 c1 d1 v2_0 : FE2) :
    ∀ (rem : Nat) (l sv bv : USize) (hl : l.toNat ≤ 25)
      (hinv : l.toNat < 25 → sv.toNat = (5000 + 40 * l.toNat) % 31 ∧ bv.toNat = (5000 + 40 * l.toNat) / 31)
      (out : Array FE2),
      rem = 25 - l.toNat → out.size = l.toNat →
      (∀ j < l.toNat, out.getD j 0 = carryVarStep2L sigPages wSig v20Pages e0Arr q1aArr vals msgSum
        (prepareGatherFactor d0) (prepareGatherFactor c1) (prepareGatherFactor d1) (prepareGatherFactor v2_0) j) →
      ∀ j < 25, (carryVarLoop sigPages wSig v20Pages e0Arr q1aArr vals msgSum hv20 he0 hq1 hvals hmsg
        (prepareGatherFactor d0) (prepareGatherFactor c1) (prepareGatherFactor d1) (prepareGatherFactor v2_0)
        l sv bv hl hinv out).getD j 0 =
        carryVarStep2L sigPages wSig v20Pages e0Arr q1aArr vals msgSum
          (prepareGatherFactor d0) (prepareGatherFactor c1) (prepareGatherFactor d1) (prepareGatherFactor v2_0) j := by
  intro rem
  induction rem with
  | zero =>
    intro l sv bv hl hinv out hrem _ hprev j hj
    have hge : ¬ l < (25 : USize) := by
      intro h; have := USize.lt_iff_toNat_lt.mp h; rw [u25_toNat] at this; omega
    rw [carryVarLoop, dite_eq_right hge]; exact hprev j (by omega)
  | succ rem ih =>
    intro l sv bv hl hinv out hrem hsz hprev j hj
    have hl25 : l.toNat < 25 := by omega
    have hlt : l < (25 : USize) := USize.lt_iff_toNat_lt.mpr (by rw [u25_toNat]; omega)
    have hl1 : (l + 1).toNat = l.toNat + 1 := usize_toNat_add_one l (by omega)
    rw [carryVarLoop, dite_eq_left hlt]
    apply ih (l + 1) _ _ (by omega) _ _ (by omega) (by simp [hsz, hl1])
    · intro k hk
      apply array_push_getD_eq out _ l.toNat _ hsz hprev _ k (by omega)
      have hsb := hinv hl25
      have hsv_ne0 : 1 ≤ sv.toNat := by have := carry_h0_mod_ne_zero l.toNat hl25; omega
      have hsv_lt31 : sv.toNat < 31 := by omega
      have hbv_lt : bv.toNat + 2 < 196 := by omega
      have hsm1 : (sv - 1).toNat = sv.toNat - 1 := usize_toNat_sub_one sv hsv_ne0
      have hbv1 : (bv + 1).toNat = bv.toNat + 1 := usize_toNat_add_one bv (by omega)
      have hget (a : Array FE2) (k : Nat) (hk : k < a.size) : a[k]'hk = a.getD k 0 := by
        simp [Array.getD_eq_getD_getElem?, hk]
      have h23iff : ((l == (23 : USize)) = true) ↔ l.toNat = 23 := by
        rw [beq_iff_eq]
        constructor
        · intro h; rw [h, u23_toNat]
        · intro h; exact USize.toNat_inj.mp (by rw [u23_toNat]; exact h)
      have h17iff : (l < (17 : USize)) ↔ l.toNat < 17 := by
        rw [USize.lt_iff_toNat_lt, u17_toNat]
      unfold carryVarStep2L
      dsimp only [Array.uget]
      rw [carryS0_get l.toNat hl25, carryB0_get l.toNat hl25, ← hsb.1, ← hsb.2]
      have hv20_g : v20Pages[l.toNat]'(by omega) = v20Pages.getD l.toNat 0 := hget v20Pages l.toNat (by omega)
      have hvb0_g : vals[bv.toNat]'(by omega) = vals.getD bv.toNat 0 := hget vals bv.toNat (by omega)
      have hvb1_g : vals[(bv + 1).toNat]'(by omega) = vals.getD (bv.toNat + 1) 0 := by
        rw [hget vals _ (by omega), hbv1]
      have he0s_g : e0Arr[sv.toNat]'(by omega) = e0Arr.getD sv.toNat 0 := hget e0Arr sv.toNat (by omega)
      have he0m_g : e0Arr[(sv - 1).toNat]'(by omega) = e0Arr.getD (sv.toNat - 1) 0 := by
        rw [hget e0Arr _ (by omega), hsm1]
      have hq1s_g : q1aArr[sv.toNat]'(by omega) = q1aArr.getD sv.toNat 0 := hget q1aArr sv.toNat (by omega)
      have hq1m_g : q1aArr[(sv - 1).toNat]'(by omega) = q1aArr.getD (sv.toNat - 1) 0 := by
        rw [hget q1aArr _ (by omega), hsm1]
      have hcont :
          (if hl23 : (l == (23 : USize)) = true then
            let c0 := lin3GF (prepareGatherFactor d0) (prepareGatherFactor c1) (prepareGatherFactor d1)
              (e0Arr[sv.toNat]'(by omega)) (e0Arr[(sv - 1).toNat]'(by omega)) 0
            let c1b := lin3GF (prepareGatherFactor d0) (prepareGatherFactor c1) (prepareGatherFactor d1)
              (q1aArr[sv.toNat]'(by omega)) (q1aArr[(sv - 1).toNat]'(by omega)) (e0Arr[(0 : USize).toNat]'(by rw [USize.toNat_zero]; omega))
            m2B c0 (vals[bv.toNat]'(by omega)) + m2B c1b (vals[(bv + 1).toNat]'(by omega)) +
              m2B (mulGFF (prepareGatherFactor d1) (q1aArr[(0 : USize).toNat]'(by rw [USize.toNat_zero]; omega)))
                  (vals[((bv + 1) + 1).toNat]'(by have := usize_toNat_add_one (bv + 1) (by omega); omega))
          else
            let c0 := lin3GF (prepareGatherFactor d0) (prepareGatherFactor c1) (prepareGatherFactor d1)
              (e0Arr[sv.toNat]'(by omega)) (e0Arr[(sv - 1).toNat]'(by omega))
              (e0Arr[(sv + 1).toNat]'(by
                have hne : l.toNat ≠ 23 := fun he => hl23 (h23iff.mpr he)
                have hlt30 : sv.toNat < 30 := by have := (carry_h0_mod_30_iff l.toNat hl25).not.mpr hne; omega
                have := usize_toNat_add_one sv (by omega); omega))
            let c1b := lin3GF (prepareGatherFactor d0) (prepareGatherFactor c1) (prepareGatherFactor d1)
              (q1aArr[sv.toNat]'(by omega)) (q1aArr[(sv - 1).toNat]'(by omega))
              (q1aArr[(sv + 1).toNat]'(by
                have hne : l.toNat ≠ 23 := fun he => hl23 (h23iff.mpr he)
                have hlt30 : sv.toNat < 30 := by have := (carry_h0_mod_30_iff l.toNat hl25).not.mpr hne; omega
                have := usize_toNat_add_one sv (by omega); omega))
            m2B c0 (vals[bv.toNat]'(by omega)) + m2B c1b (vals[(bv + 1).toNat]'(by omega))) =
          (if l.toNat = 23 then
            let c0 := mulGFF (prepareGatherFactor d0) (e0Arr.getD sv.toNat 0) + mulGFF (prepareGatherFactor c1) (e0Arr.getD (sv.toNat - 1) 0)
            let c1b := mulGFF (prepareGatherFactor d0) (q1aArr.getD sv.toNat 0) + mulGFF (prepareGatherFactor c1) (q1aArr.getD (sv.toNat - 1) 0) + mulGFF (prepareGatherFactor d1) (e0Arr.getD 0 0)
            m2B c0 (vals.getD bv.toNat 0) + m2B c1b (vals.getD (bv.toNat + 1) 0) + m2B (mulGFF (prepareGatherFactor d1) (q1aArr.getD 0 0)) (vals.getD (bv.toNat + 2) 0)
          else
            let c0 := mulGFF (prepareGatherFactor d0) (e0Arr.getD sv.toNat 0) + mulGFF (prepareGatherFactor c1) (e0Arr.getD (sv.toNat - 1) 0) + mulGFF (prepareGatherFactor d1) (e0Arr.getD (sv.toNat + 1) 0)
            let c1b := mulGFF (prepareGatherFactor d0) (q1aArr.getD sv.toNat 0) + mulGFF (prepareGatherFactor c1) (q1aArr.getD (sv.toNat - 1) 0) + mulGFF (prepareGatherFactor d1) (q1aArr.getD (sv.toNat + 1) 0)
            m2B c0 (vals.getD bv.toNat 0) + m2B c1b (vals.getD (bv.toNat + 1) 0)) := by
        by_cases h23 : l.toNat = 23
        · have h23u := h23iff.mpr h23
          have hbv2 : ((bv + 1) + 1).toNat = bv.toNat + 2 := by
            have := usize_toNat_add_one (bv + 1) (by omega); omega
          have he0_0 : e0Arr[(0 : USize).toNat]'(by rw [USize.toNat_zero]; omega) = e0Arr.getD 0 0 := by
            rw [hget e0Arr (0 : USize).toNat (by rw [USize.toNat_zero]; omega), USize.toNat_zero]
          have hq1_0 : q1aArr[(0 : USize).toNat]'(by rw [USize.toNat_zero]; omega) = q1aArr.getD 0 0 := by
            rw [hget q1aArr (0 : USize).toNat (by rw [USize.toNat_zero]; omega), USize.toNat_zero]
          have hvb2_g : vals[((bv + 1) + 1).toNat]'(by omega) = vals.getD (bv.toNat + 2) 0 := by
            rw [hget vals ((bv + 1) + 1).toNat (by omega), hbv2]
          simp only [h23u, h23, ↓reduceDIte, ↓reduceIte, lin3GF_eq, mulGFF_m2B,
            hvb0_g, hvb1_g, he0s_g, he0m_g, hq1s_g, hq1m_g,
            he0_0, hq1_0, hvb2_g, m2B_mul, mul_zero, add_zero]
        · have h23u : ¬ (l == (23 : USize)) = true := fun h => h23 (h23iff.mp h)
          have hlt30 : sv.toNat < 30 := by have := (carry_h0_mod_30_iff l.toNat hl25).not.mpr h23; omega
          have hsp1 : (sv + 1).toNat = sv.toNat + 1 := usize_toNat_add_one sv (by omega)
          have he0_p1 : e0Arr[(sv + 1).toNat]'(by omega) = e0Arr.getD (sv.toNat + 1) 0 := by
            rw [hget e0Arr (sv + 1).toNat (by omega), hsp1]
          have hq1_p1 : q1aArr[(sv + 1).toNat]'(by omega) = q1aArr.getD (sv.toNat + 1) 0 := by
            rw [hget q1aArr (sv + 1).toNat (by omega), hsp1]
          simp only [h23u, h23, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, lin3GF_eq, mulGFF_m2B,
            hvb0_g, hvb1_g, he0s_g, he0m_g, hq1s_g, hq1m_g, he0_p1, hq1_p1]
      by_cases h17 : l.toNat < 17
      · have h17u := h17iff.mpr h17
        simp only [h17u, h17, ↓reduceDIte, ↓reduceIte, hv20_g, hget msgSum l.toNat (by omega)]
        rw [hcont]
      · have h17u : ¬ l < (17 : USize) := fun h => h17 (h17iff.mp h)
        simp only [h17u, h17, ↓reduceDIte, ↓reduceIte, hv20_g]
        rw [hcont]
    · exact hj

private def carryVar2L (ctx0 ctx1 : DotContext) (sigPages : Array GatherFactor)
    (v20Pages : Array FE2) (ctx0Low19GF sigB3GF : Array GatherFactor) (sigB3_7 : FE2)
    (d0s d1s : Carry.Shared) (digit4 w4 : Array GatherFactor)
    (base6 : List FE2) (b : CarryRow2L) (c6 : FE2) (e0Arr q1aArr vals : Array FE2) : Array FE2 :=
  let d0 := m2B (1 + b.r6) c6 + m2B b.d64 (ctx0.low 63)
  let c1 := m2B b.d0 (ctx1.low 127)
  let d1 := m2B b.r6 c6
  let v2_0 := m2B b.p19 (dotGFArr4 b.suffixGF ctx0Low19GF 0 0 8)
  let wSig := buildWSig2L ctx0 ctx1 sigB3GF sigB3_7 base6 b
  let msgSum := messagePair2L d0s d1s digit4 w4 b base6 ctx0 ctx1
  let d0GF := prepareGatherFactor d0
  let c1GF := prepareGatherFactor c1
  let d1GF := prepareGatherFactor d1
  let v2GF := prepareGatherFactor v2_0
  if h : 25 ≤ v20Pages.size ∧ 31 ≤ e0Arr.size ∧ 31 ≤ q1aArr.size ∧ 196 ≤ vals.size ∧ 17 ≤ msgSum.size then
    carryVarLoop sigPages wSig v20Pages e0Arr q1aArr vals msgSum h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      d0GF c1GF d1GF v2GF 0 (9 : USize) (161 : USize) (by rw [USize.toNat_zero]; decide)
      (fun _ => ⟨by rw [USize.toNat_zero, u9_toNat],
                 by rw [USize.toNat_zero, u161_toNat]⟩)
      (Array.mkEmpty 25)
  else
    Array.ofFn fun l : Fin 25 => carryVarStep2L sigPages wSig v20Pages e0Arr q1aArr vals msgSum d0GF c1GF d1GF v2GF l.val

private theorem carryVar2L_get (ctx0 ctx1 : DotContext) (sigPages : Array GatherFactor)
    (v20Pages : Array FE2) (ctx0Low19GF sigB3GF : Array GatherFactor) (sigB3_7 : FE2)
    (d0s d1s : Carry.Shared) (digit4 w4 : Array GatherFactor)
    (base6 : List FE2) (b : CarryRow2L) (c6 : FE2) (e0Arr q1aArr vals : Array FE2)
    (l : Nat) (hl : l < 25) :
    (carryVar2L ctx0 ctx1 sigPages v20Pages ctx0Low19GF sigB3GF sigB3_7
      d0s d1s digit4 w4 base6 b c6 e0Arr q1aArr vals).getD l 0 =
    let d0 := m2B (1 + b.r6) c6 + m2B b.d64 (ctx0.low 63)
    let c1 := m2B b.d0 (ctx1.low 127)
    let d1 := m2B b.r6 c6
    let v2_0 := m2B b.p19 (dotGFArr4 b.suffixGF ctx0Low19GF 0 0 8)
    let wSig := buildWSig2L ctx0 ctx1 sigB3GF sigB3_7 base6 b
    let msgSum := messagePair2L d0s d1s digit4 w4 b base6 ctx0 ctx1
    carryVarStep2L sigPages wSig v20Pages e0Arr q1aArr vals msgSum
      (prepareGatherFactor d0) (prepareGatherFactor c1) (prepareGatherFactor d1) (prepareGatherFactor v2_0) l := by
  unfold carryVar2L
  dsimp only
  split_ifs with h
  · exact carryVarLoop_eq sigPages _ v20Pages e0Arr q1aArr vals _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      _ _ _ _ 25 0 (9 : USize) (161 : USize) (by rw [USize.toNat_zero]; decide)
      (fun _ => ⟨by rw [USize.toNat_zero, u9_toNat],
                 by rw [USize.toNat_zero, u161_toNat]⟩)
      (Array.mkEmpty 25) (by rw [USize.toNat_zero]) (by simp)
      (fun _ hj => by rw [USize.toNat_zero] at hj; omega) l hl
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hl, Option.getD_some]

private theorem yAddr_div128 (l : Nat) : (yAddr 0 l - 1) / 128 = 2499 + 20 * l := by
  unfold yAddr Placement.rows Placement.states; omega

private theorem yAddr_mod128 (l : Nat) : (yAddr 0 l - 1) % 128 = 127 := by
  unfold yAddr Placement.rows Placement.states; omega

private theorem eqAtFB_mod128 (lo : List FE2) (h : lo.length = 7) (n : Nat) :
    eqAtFB lo n = eqAtFB lo (n % 128) := by
  rw [eqAtFB_eq, eqAtFB_eq, eqAtF_mod lo n, h, show (2 : Nat) ^ 7 = 128 by decide]

private theorem carryVar2L_eq (ws : List FE2) (poly : Array FE2) (k : Nat)
    (ctx0 ctx1 : DotContext) (pads0 pads1 : Nat → Nat → FE2)
    (r base6 : List FE2) (hr : 7 ≤ r.length) (hb : base6.length = 6)
    (hl0 : ctx0.low = eqAtFB (base6 ++ [0])) (hl1 : ctx1.low = eqAtFB (base6 ++ [1]))
    (hp0 : ctx0.page = fun j => (routedPages2L false ws poly k).getD (j % 8192) 0)
    (hp1 : ctx1.page = fun j => (routedPages2L true ws poly k).getD (j % 8192) 0)
    (e0Arr q1aArr : Array FE2)
    (he16 : ∀ s < 31,
      let ref := (mod31Table16 (prepareGather 20 (eqTable (r.drop 7)).read)
        (prepareGather 50 fun i => (eqTable ((ws.take 5).map (twist k))).read ((2 * i) % 31))
        (prepareGather 50 fun i => (eqTable ((ws.take 5).map (twist k))).read ((2 * i + 1) % 31))).2
      e0Arr.getD s 0 = (ref.getD s (0, 0)).1 ∧ q1aArr.getD s 0 = (ref.getD s (0, 0)).2)
    (l : Nat) (hl : l < 25) :
    let lo0 := base6 ++ [0]
    let lo1 := base6 ++ [1]
    let d0s := Carry.shared ctx0
    let d1s := Carry.shared ctx1
    let digit4 := prepareGather 16 (eqTable (base6.take 4)).read
    let w4 := prepareGather 4 (eqTable (base6.drop 4)).read
    let sigB3 := (eqTable (base6.drop 3)).read
    let sigB3GF := prepareGather 8 sigB3
    let ctx0Low19GF := prepareGather 32 (fun i => if i < 31 then ctx0.low (19 + i) else 0)
    let v20Pages := Array.ofFn fun idx : Fin 25 => ctx0.page (2519 + 20 * idx.val)
    let vals := poly.map (twist k)
    let b := fromEndpoint2L (Tables.endpoint false r)
    let c6 := (Carry.pair 6 b.r6List base6).2
    (carryVar2L ctx0 ctx1 (carrySigPages2L ctx0 ctx1) v20Pages ctx0Low19GF sigB3GF (sigB3 7)
      d0s d1s digit4 w4 base6 b c6 e0Arr q1aArr vals).getD l 0 +
    carryConstAt2L b ctx0 ctx1 pads0 pads1 l =
      (Carry.build d0s r lo0 ctx0 (Tables.compact ctx0).digits).get (Tables.compact ctx0) pads0 l +
      (Carry.build d1s r lo1 ctx1 (Tables.compact ctx1).digits).get (Tables.compact ctx1) pads1 l := by
  dsimp only
  set lo0 := base6 ++ [0]
  set lo1 := base6 ++ [1]
  set vals := poly.map (twist k)
  set ls := (eqTable ((ws.take 5).map (twist k))).read
  set e16 := (mod31Table16 (prepareGather 20 (eqTable (r.drop 7)).read)
    (prepareGather 50 fun i => ls ((2 * i) % 31))
    (prepareGather 50 fun i => ls ((2 * i + 1) % 31))).2
  have hr7 : (r.take 7).length = 7 := by simp [hr]
  have hlen0 : lo0.length = 7 := by simp [lo0, hb]
  have hc0 : ctx0.low 127 = 0 := by rw [hl0]; exact eqAtFB_base6_0_hi hb (by decide) (by decide)
  have ha0 : ctx0.low (yAddr 0 l - 1) = 0 := by
    rw [hl0, eqAtFB_mod128 _ hlen0, yAddr_mod128]; exact eqAtFB_base6_0_hi hb (by decide) (by decide)
  have hv1_1 : sumRangeFE2 3 (fun i =>
      m2B (m2B ((eqTable (r.take 7)).read (2049 + i)) ((eqTable (r.drop 7)).read ((2049 + i) / 128)))
        (ctx1.low i)) = 0 := by
    rw [sumRangeFE2_eq]
    exact sum_eq_zero fun i hi => by
      have hi' := mem_range.mp hi
      rw [hl1, eqAtFB_base6_1_lo hb (by omega), m2B_mul, mul_zero]
  have hv2_1 : Carry.suffix (eqTable (r.take 7)).read (eqTable (r.drop 7)).read ctx1.low = 0 := by
    unfold Carry.suffix
    rw [sumRangeFE2_eq, sum_eq_zero fun i hi => by
      have hi' := mem_range.mp hi
      rw [hl1, eqAtFB_base6_1_lo hb (by omega), m2B_mul, mul_zero]]
    simp [m2B_mul]
  have hd0_eq : m2B (1 + r.getD 6 0) (Carry.pair 6 (r.take 6) base6).2 +
      m2B ((eqTable (r.take 7)).read 64) (ctx0.low 63) =
      (Carry.pair 7 (r.take 7) lo0).2 := by
    rw [hl0, ← carry_pair7_0_eq r base6 hr hb]
  have hd1_eq : m2B (r.getD 6 0) (Carry.pair 6 (r.take 6) base6).2 =
      (Carry.pair 7 (r.take 7) lo1).2 := (carry_pair7_1_eq r base6 hr hb).symm
  have hv2_0_eq :
      m2B ((eqTable (r.drop 7)).read 19)
        (dotGFArr4 (prepareGather 32 fun i => if i < 31 then (eqTable (r.take 7)).read (2452 + i) else 0)
          (prepareGather 32 fun i => if i < 31 then ctx0.low (19 + i) else 0) 0 0 8) =
      Carry.suffix (eqTable (r.take 7)).read (eqTable (r.drop 7)).read ctx0.low := by
    rw [dotGFArr4_eq, show (4 : Nat) * 8 = 32 by decide,
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide), show (32 : Nat) = 31 + 1 by decide,
      sum_range_succ, Nat.zero_add, ite_eq_right (show ¬ (31 : Nat) < 31 by decide), zero_mul, add_zero]
    unfold Carry.suffix
    rw [sumRangeFE2_eq]
    refine congrArg (m2B _) (sum_congr rfl fun i hi => ?_)
    have hi' := mem_range.mp hi
    simp only [Nat.zero_add, hi', ↓reduceIte, m2B_mul]
  have he16_at (h : Nat) :
      e16Eval e16 vals h =
        e0Arr.getD (h % 31) 0 * vals.getD (h / 31) 0 +
        q1aArr.getD (h % 31) 0 * vals.getD (h / 31 + 1) 0 := by
    have hs := he16 (h % 31) (Nat.mod_lt h (by decide))
    unfold e16Eval
    simp only [m2B_mul, ← hs.1, ← hs.2]
  have hcont01 :
      (let d0 := (Carry.pair 7 (r.take 7) lo0).2
       let c1 := m2B ((eqTable (r.take 7)).read 0) (ctx1.low 127)
       let d1 := (Carry.pair 7 (r.take 7) lo1).2
       let sv := carryS0.getD l 0
       let bv := carryB0.getD l 0
       let vb0 := vals.getD bv 0
       let vb1 := vals.getD (bv + 1) 0
       if l = 23 then
         let c0 := m2B d0 (e0Arr.getD sv 0) + m2B c1 (e0Arr.getD (sv - 1) 0)
         let c1b := m2B d0 (q1aArr.getD sv 0) + m2B c1 (q1aArr.getD (sv - 1) 0) + m2B d1 (e0Arr.getD 0 0)
         m2B c0 vb0 + m2B c1b vb1 + m2B (m2B d1 (q1aArr.getD 0 0)) (vals.getD (bv + 2) 0)
       else
         let c0 := m2B d0 (e0Arr.getD sv 0) + m2B c1 (e0Arr.getD (sv - 1) 0) + m2B d1 (e0Arr.getD (sv + 1) 0)
         let c1b := m2B d0 (q1aArr.getD sv 0) + m2B c1 (q1aArr.getD (sv - 1) 0) + m2B d1 (q1aArr.getD (sv + 1) 0)
         m2B c0 vb0 + m2B c1b vb1) =
      Strides.cont (Strides.weights (eqTable (r.drop 7)).read
          (m2B ((eqTable (r.take 7)).read 0) (ctx0.low 127)) (Carry.pair 7 (r.take 7) lo0).2)
        (Strides.band ctx0) (eqTable (r.drop 7)).read ctx0
        (m2B ((eqTable (r.take 7)).read 0) (ctx0.low 127)) (Carry.pair 7 (r.take 7) lo0).2 ((yAddr 0 l - 1) / 128) +
      Strides.cont (Strides.weights (eqTable (r.drop 7)).read
          (m2B ((eqTable (r.take 7)).read 0) (ctx1.low 127)) (Carry.pair 7 (r.take 7) lo1).2)
        (Strides.band ctx1) (eqTable (r.drop 7)).read ctx1
        (m2B ((eqTable (r.take 7)).read 0) (ctx1.low 127)) (Carry.pair 7 (r.take 7) lo1).2 ((yAddr 0 l - 1) / 128) := by
    dsimp only
    have hst0 : Strides.cont (Strides.weights (eqTable (r.drop 7)).read
          (m2B ((eqTable (r.take 7)).read 0) (ctx0.low 127)) (Carry.pair 7 (r.take 7) lo0).2)
        (Strides.band ctx0) (eqTable (r.drop 7)).read ctx0
        (m2B ((eqTable (r.take 7)).read 0) (ctx0.low 127)) (Carry.pair 7 (r.take 7) lo0).2 ((yAddr 0 l - 1) / 128) =
        (Carry.pair 7 (r.take 7) lo0).2 * e16Eval e16 vals (5000 + 40 * l) := by
      rw [Strides.cont_eq, hc0]
      simp only [m2B_mul, mul_zero, zero_mul, zero_add]
      rw [show 5000 + 40 * l = 2 * (2500 + 20 * l) + if false then 1 else 0 by simp; omega,
        e16Eval_eq false ws poly k (eqTable (r.drop 7)).read (2500 + 20 * l) (by omega),
        sumRangeFE2_eq, yAddr_div128]
      refine congrArg₂ (· * ·) rfl (sum_congr rfl fun i _ => ?_)
      rw [hp0, show 2499 + 20 * l + 1 + i = 2500 + 20 * l + i by omega]
    have hst1 : Strides.cont (Strides.weights (eqTable (r.drop 7)).read
          (m2B ((eqTable (r.take 7)).read 0) (ctx1.low 127)) (Carry.pair 7 (r.take 7) lo1).2)
        (Strides.band ctx1) (eqTable (r.drop 7)).read ctx1
        (m2B ((eqTable (r.take 7)).read 0) (ctx1.low 127)) (Carry.pair 7 (r.take 7) lo1).2 ((yAddr 0 l - 1) / 128) =
        m2B ((eqTable (r.take 7)).read 0) (ctx1.low 127) * e16Eval e16 vals (5000 + 40 * l - 1) +
        (Carry.pair 7 (r.take 7) lo1).2 * e16Eval e16 vals (5000 + 40 * l + 1) := by
      rw [Strides.cont_eq, sumRangeFE2_eq, sumRangeFE2_eq, yAddr_div128]
      rw [show 5000 + 40 * l - 1 = 2 * (2499 + 20 * l) + if true then 1 else 0 by simp; omega,
        e16Eval_eq true ws poly k (eqTable (r.drop 7)).read (2499 + 20 * l) (by omega),
        show 5000 + 40 * l + 1 = 2 * (2500 + 20 * l) + if true then 1 else 0 by simp; omega,
        e16Eval_eq true ws poly k (eqTable (r.drop 7)).read (2500 + 20 * l) (by omega)]
      simp only [m2B_mul]
      refine congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl ?_) (congrArg₂ (· * ·) rfl ?_)
      · refine sum_congr rfl fun i _ => ?_; rw [hp1, show 2499 + 20 * l + 0 + i = 2499 + 20 * l + i by omega]
      · refine sum_congr rfl fun i _ => ?_; rw [hp1, show 2499 + 20 * l + 1 + i = 2500 + 20 * l + i by omega]
    rw [hst0, hst1, he16_at, he16_at, he16_at, carryS0_get l hl, carryB0_get l hl]
    have hne0 := carry_h0_mod_ne_zero l hl
    have hm1 : (5000 + 40 * l - 1) % 31 = (5000 + 40 * l) % 31 - 1 := by omega
    have hd1_div : (5000 + 40 * l - 1) / 31 = (5000 + 40 * l) / 31 := by omega
    rw [hm1, hd1_div]
    by_cases hl23 : l = 23
    · have h30 : (5000 + 40 * l) % 31 = 30 := (carry_h0_mod_30_iff l hl).mpr hl23
      have hp1m : (5000 + 40 * l + 1) % 31 = 0 := by omega
      have hp1d : (5000 + 40 * l + 1) / 31 = (5000 + 40 * l) / 31 + 1 := by omega
      rw [ite_eq_left hl23, hp1m, hp1d, show (5000 + 40 * l) / 31 + 1 + 1 = (5000 + 40 * l) / 31 + 2 by omega]
      simp only [m2B_mul]; ring
    · have hne30 : (5000 + 40 * l) % 31 ≠ 30 := fun h => hl23 ((carry_h0_mod_30_iff l hl).mp h)
      have hlt30 : (5000 + 40 * l) % 31 < 30 := by omega
      have hp1m : (5000 + 40 * l + 1) % 31 = (5000 + 40 * l) % 31 + 1 := by omega
      have hp1d : (5000 + 40 * l + 1) / 31 = (5000 + 40 * l) / 31 := by omega
      rw [ite_eq_right hl23, hp1m, hp1d]
      simp only [m2B_mul]; ring
  have hsig_eq (hl17 : l < 17) :
      let common3 := digitPair 3 (r.take 6) base6
      let sigB3 := (eqTable (base6.drop 3)).read
      let sigB3GF := prepareGather 8 sigB3
      let sg := (eqTable ((r.take 7).drop 3)).read
      let z0 := m2B common3 (m2B (sg 0) (sigB3 7))
      let y0 := m2B common3 (dotGFArr4 (prepareGather 8 fun i => if i < 7 then sg (9 + i) else 0) sigB3GF 0 0 2)
      let x0 := z0 + (m2B ((Array.ofFn fun i : Fin 4 => (eqTable (r.take 7)).read i.val).getD 0 0) (ctx0.low 56) +
                      m2B ((Array.ofFn fun i : Fin 4 => (eqTable (r.take 7)).read i.val).getD 1 0) (ctx0.low 57) +
                      m2B ((Array.ofFn fun i : Fin 4 => (eqTable (r.take 7)).read i.val).getD 2 0) (ctx0.low 58) +
                      m2B ((Array.ofFn fun i : Fin 4 => (eqTable (r.take 7)).read i.val).getD 3 0) (ctx0.low 59))
      let z1 := m2B common3 (dotGFArr4 (prepareGather 8 fun i => sg (1 + i)) sigB3GF 0 0 2)
      let t1 := z1 + (m2B ((Array.ofFn fun i : Fin 3 => (eqTable (r.take 7)).read (69 + i.val)).getD 0 0) (ctx1.low 125) +
                      m2B ((Array.ofFn fun i : Fin 3 => (eqTable (r.take 7)).read (69 + i.val)).getD 1 0) (ctx1.low 126) +
                      m2B ((Array.ofFn fun i : Fin 3 => (eqTable (r.take 7)).read (69 + i.val)).getD 2 0) (ctx1.low 127))
      let p16 := (eqTable (r.drop 7)).read 16
      let p17 := (eqTable (r.drop 7)).read 17
      let p18 := (eqTable (r.drop 7)).read 18
      let p19 := (eqTable (r.drop 7)).read 19
      let wSig := prepareGather 8 fun i =>
        if i = 0 then m2B p16 x0
        else if i = 1 then m2B p16 y0 + m2B p17 z0
        else if i = 2 then m2B p17 y0 + m2B p18 z0
        else if i = 3 then m2B p18 y0 + m2B p19 z0
        else if i = 4 then m2B p16 z1
        else if i = 5 then m2B p17 z1
        else if i = 6 then m2B p18 z1
        else m2B p19 t1
      dotGFArr4 wSig (carrySigPages2L ctx0 ctx1) 0 (8 * l) 2 =
        fourTerms (fun q => m2B ((Carry.sig (r.take 7) lo0 (eqTable (r.take 7)).read (eqTable (r.drop 7)).read ctx0.low).getD q 0)
          (ctx0.page (7936 + (4 * l + q)))) +
        fourTerms (fun q => m2B ((Carry.sig (r.take 7) lo1 (eqTable (r.take 7)).read (eqTable (r.drop 7)).read ctx1.low).getD q 0)
          (ctx1.page (7936 + (4 * l + q)))) := by
    dsimp only
    have hc3_0 : digitPair 3 (r.take 7) lo0 = digitPair 3 (r.take 6) base6 :=
      digitPair_take_append 3 r base6 0 (by decide) (by omega)
    have hc3_1 : digitPair 3 (r.take 7) lo1 = digitPair 3 (r.take 6) base6 :=
      digitPair_take_append 3 r base6 1 (by decide) (by omega)
    have hz0_eq : m2B ((eqTable ((r.take 7).drop 3)).read 0) ((eqTable (base6.drop 3)).read 7) =
        sumRangeFE2 9 fun i => m2B ((eqTable ((r.take 7).drop 3)).read i) ((eqTable (lo0.drop 3)).read (7 + i)) := by
      rw [sumRangeFE2_eq, show (9 : Nat) = 1 + 8 by decide, sum_range_add, sum_range_one]
      have hrest : ∑ x ∈ range 8,
          m2B ((eqTable ((r.take 7).drop 3)).read (1 + x)) ((eqTable (lo0.drop 3)).read (7 + (1 + x))) = 0 :=
        sum_eq_zero fun x hx => by
          have hx' := mem_range.mp hx
          rw [sigA0_eq base6 hb (7 + (1 + x)) (by omega), ite_eq_right (by omega), m2B_mul, mul_zero]
      rw [hrest, add_zero, Nat.add_zero, sigA0_eq base6 hb 7 (by decide), ite_eq_left (by decide)]
    have hy0_eq :
        dotGFArr4 (prepareGather 8 fun i => if i < 7 then (eqTable ((r.take 7).drop 3)).read (9 + i) else 0)
          (prepareGather 8 (eqTable (base6.drop 3)).read) 0 0 2 =
        sumRangeFE2 7 fun i => m2B ((eqTable ((r.take 7).drop 3)).read (9 + i)) ((eqTable (lo0.drop 3)).read i) := by
      rw [dotGFArr4_eq, show (4 : Nat) * 2 = 8 by decide,
        gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
        show (8 : Nat) = 7 + 1 by decide, sum_range_succ, sumRangeFE2_eq]
      simp only [Nat.zero_add, show ¬ (7 : Nat) < 7 by decide, ↓reduceIte, zero_mul, add_zero]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [ite_eq_left hi', sigA0_eq base6 hb i (by omega), ite_eq_left (by omega), m2B_mul]
    have hz1_eq :
        dotGFArr4 (prepareGather 8 fun i => (eqTable ((r.take 7).drop 3)).read (1 + i))
          (prepareGather 8 (eqTable (base6.drop 3)).read) 0 0 2 =
        sumRangeFE2 9 fun i => m2B ((eqTable ((r.take 7).drop 3)).read i) ((eqTable (lo1.drop 3)).read (7 + i)) := by
      rw [dotGFArr4_eq, show (4 : Nat) * 2 = 8 by decide,
        gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
        sumRangeFE2_eq, show (9 : Nat) = 1 + 8 by decide, sum_range_add, sum_range_one]
      rw [Nat.add_zero, sigA1_eq base6 hb 7 (by decide), ite_eq_left (by decide), m2B_mul, mul_zero, zero_add]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [Nat.zero_add, sigA1_eq base6 hb (7 + (1 + i)) (by omega),
        ite_eq_right (by omega), show 7 + (1 + i) - 8 = i by omega, m2B_mul]
    have hy1_eq :
        sumRangeFE2 7 (fun i => m2B ((eqTable ((r.take 7).drop 3)).read (9 + i)) ((eqTable (lo1.drop 3)).read i)) = 0 := by
      rw [sumRangeFE2_eq]
      exact sum_eq_zero fun i hi => by
        have hi' := mem_range.mp hi
        rw [sigA1_eq base6 hb i (by omega), ite_eq_left (by omega), m2B_mul, mul_zero]
    have h0sub : sumRangeFE2 3 (fun i => m2B ((eqTable (r.take 7)).read (69 + i)) (ctx0.low (125 + i))) = 0 := by
      rw [sumRangeFE2_eq]
      exact sum_eq_zero fun i hi => by
        have hi' := mem_range.mp hi
        rw [hl0, eqAtFB_base6_0_hi hb (by omega) (by omega), m2B_mul, mul_zero]
    have h1sub : sumRangeFE2 4 (fun i => m2B ((eqTable (r.take 7)).read i) (ctx1.low (56 + i))) = 0 := by
      rw [sumRangeFE2_eq]
      exact sum_eq_zero fun i hi => by
        have hi' := mem_range.mp hi
        rw [hl1, eqAtFB_base6_1_lo hb (by omega), m2B_mul, mul_zero]
    have hd0_4 :
        m2B ((Array.ofFn fun i : Fin 4 => (eqTable (r.take 7)).read i.val).getD 0 0) (ctx0.low 56) +
        m2B ((Array.ofFn fun i : Fin 4 => (eqTable (r.take 7)).read i.val).getD 1 0) (ctx0.low 57) +
        m2B ((Array.ofFn fun i : Fin 4 => (eqTable (r.take 7)).read i.val).getD 2 0) (ctx0.low 58) +
        m2B ((Array.ofFn fun i : Fin 4 => (eqTable (r.take 7)).read i.val).getD 3 0) (ctx0.low 59) =
        sumRangeFE2 4 (fun i => m2B ((eqTable (r.take 7)).read i) (ctx0.low (56 + i))) := by
      rw [sumRangeFE2_eq]
      simp [sum_range_succ, Array.getD_eq_getD_getElem?]
    have hd69_3 :
        m2B ((Array.ofFn fun i : Fin 3 => (eqTable (r.take 7)).read (69 + i.val)).getD 0 0) (ctx1.low 125) +
        m2B ((Array.ofFn fun i : Fin 3 => (eqTable (r.take 7)).read (69 + i.val)).getD 1 0) (ctx1.low 126) +
        m2B ((Array.ofFn fun i : Fin 3 => (eqTable (r.take 7)).read (69 + i.val)).getD 2 0) (ctx1.low 127) =
        sumRangeFE2 3 (fun i => m2B ((eqTable (r.take 7)).read (69 + i)) (ctx1.low (125 + i))) := by
      rw [sumRangeFE2_eq]
      simp [sum_range_succ, Array.getD_eq_getD_getElem?]
    rw [dotGFArr4_eq, show (4 : Nat) * 2 = 8 by decide, carrySigPages2L,
      gather_sum _ _ _ _ _ _ _ (by decide) (by omega)]
    rw [hz0_eq, hy0_eq, hz1_eq, hd0_4, hd69_3]
    unfold Carry.sig Carry.aligned fourTerms
    simp only [m2B_mul, Nat.zero_add, CharTwo.sub_eq_add] at h0sub h1sub hy1_eq ⊢
    rw [hc3_0, hc3_1, h0sub, h1sub, hy1_eq]
    have hqdiv : ∀ q < 8, (8 * l + q) / 8 = l := fun q hq => by omega
    have hqmod : ∀ q < 8, (8 * l + q) % 8 = q := fun q hq => by omega
    have hqdiv0 : (8 * l) / 8 = l := by omega
    have hqmod0 : (8 * l) % 8 = 0 := by omega
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, add_zero, mul_zero,
      Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, Option.getD_some,
      hqdiv0, hqmod0,
      hqdiv 1 (by decide), hqdiv 2 (by decide), hqdiv 3 (by decide),
      hqdiv 4 (by decide), hqdiv 5 (by decide), hqdiv 6 (by decide), hqdiv 7 (by decide),
      hqmod 1 (by decide), hqmod 2 (by decide), hqmod 3 (by decide),
      hqmod 4 (by decide), hqmod 5 (by decide), hqmod 6 (by decide), hqmod 7 (by decide),
      ↓reduceDIte, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd]
    ring
  rw [carryVar2L_get (l := l) (hl := hl)]
  unfold carryVarStep2L buildWSig2L makeWSig2L carryConstAt2L Carry.build Carry.buildRows
  dsimp only [fromEndpoint2L, Tables.endpoint, Input.get, Tables.compact]
  simp only [hr7, ↓reduceIte, mulGFF_m2B]
  rw [hd0_eq, hd1_eq, hv2_0_eq, hcont01]
  have hv20_get : (Array.ofFn fun idx : Fin 25 => ctx0.page (2519 + 20 * idx.val)).getD l 0 =
      ctx0.page ((yAddr 0 l - 1) / 128 + 20) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hl, Option.getD_some,
      yAddr_div128, show 2499 + 20 * l + 20 = 2519 + 20 * l by omega]
  rw [hv20_get]
  have hz0w : m2B (m2B ((eqTable (r.take 7)).read 0) ((eqTable (r.drop 7)).read (0 / 128)))
      (m2B (ctx0.low (yAddr 0 l - 1)) (ctx0.page ((yAddr 0 l - 1) / 128))) = 0 := by
    simp only [ha0, m2B_mul, zero_mul, mul_zero]
  have hz0v0 : m2B (m2B (m2B ((eqTable (r.take 7)).read 2048) ((eqTable (r.drop 7)).read (2048 / 128)))
      (ctx0.low 127)) (ctx0.page ((yAddr 0 l - 1) / 128 + 16)) = 0 := by
    simp only [hc0, m2B_mul, mul_zero, zero_mul]
  have hz1v1 : m2B (sumRangeFE2 3 fun i =>
      m2B (m2B ((eqTable (r.take 7)).read (2049 + i)) ((eqTable (r.drop 7)).read ((2049 + i) / 128)))
        (ctx1.low i)) (ctx1.page ((yAddr 0 l - 1) / 128 + 17)) = 0 := by
    rw [hv1_1, m2B_mul, zero_mul]
  have hz1v2 : m2B (Carry.suffix (eqTable (r.take 7)).read (eqTable (r.drop 7)).read ctx1.low)
      (ctx1.page ((yAddr 0 l - 1) / 128 + 20)) = 0 := by
    rw [hv2_1, m2B_mul, zero_mul]
  have hv1_0_exp :
      m2B (sumRangeFE2 3 fun i =>
        m2B (m2B ((eqTable (r.take 7)).read (2049 + i)) ((eqTable (r.drop 7)).read ((2049 + i) / 128)))
          (ctx0.low i)) (ctx0.page ((yAddr 0 l - 1) / 128 + 17)) =
      m2B ((eqTable (r.take 7)).read 2049) ((eqTable (r.drop 7)).read (2049 / 128)) *
        (ctx0.low 0 * ctx0.page ((yAddr 0 l - 1) / 128 + 17)) +
      m2B ((eqTable (r.take 7)).read 2050) ((eqTable (r.drop 7)).read (2050 / 128)) *
        (ctx0.low 1 * ctx0.page ((yAddr 0 l - 1) / 128 + 17)) +
      m2B ((eqTable (r.take 7)).read 2051) ((eqTable (r.drop 7)).read (2051 / 128)) *
        (ctx0.low 2 * ctx0.page ((yAddr 0 l - 1) / 128 + 17)) := by
    rw [sumRangeFE2_eq]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.add_zero, m2B_mul]
    ring
  rw [hz0w, hz0v0, hz1v1, hz1v2, hv1_0_exp]
  by_cases hl17 : l < 17
  · have hmsg := messagePair2L_eq (Carry.shared ctx0) (Carry.shared ctx1) r base6 ctx0 ctx1 hb l hl17
    dsimp only [fromEndpoint2L, Tables.endpoint] at hmsg
    have hpads : sumRangeFE2 4 (fun p =>
        (padWords fun i => m2B ((eqTable (r.take 7)).read i) ((eqTable (r.drop 7)).read (i / 128))).read p *
          (pads0 l p + pads1 l p)) =
        sumRangeFE2 4 (fun p => m2B ((padWords fun i => m2B ((eqTable (r.take 7)).read i) ((eqTable (r.drop 7)).read (i / 128))).read p) (pads0 l p)) +
        sumRangeFE2 4 (fun p => m2B ((padWords fun i => m2B ((eqTable (r.take 7)).read i) ((eqTable (r.drop 7)).read (i / 128))).read p) (pads1 l p)) := by
      rw [sumRangeFE2_eq, sumRangeFE2_eq, sumRangeFE2_eq, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun p _ => by simp only [m2B_mul, mul_add]
    simp only [hl17, ↓reduceIte]
    rw [hmsg, hsig_eq hl17, hpads]
    simp only [m2B_mul, sub_eq_add_neg, lo0, lo1]
    ring
  · simp only [hl17, ↓reduceIte, m2B_mul, sub_eq_add_neg]
    ring

/-! ### 4. Fused `l0 + l1` `fastScalarPair2L` Skipping Dead `SparsePages` (`5024..7423`) -/

private structure ScalarCache2L where
  w0 : Array GatherFactor   -- 0 .. 1952 (3072..5023; 5024..5247 dead!)
  w2 : Array GatherFactor   -- trY/128 .. + 272 (streamBase)

private def makeScalarCache2L (v t : Pages) (m : Nat) : ScalarCache2L :=
  let upper := fun i => m2B (v i) (t (i / m))
  ⟨prepareGather 1952 upper,
   prepareGather (34875 / 128) (fun i => upper (trY / 128 + i))⟩

private def scalarRun0Loop (w0 : @& Array GatherFactor) (ls01 : @& Array FE2)
    (ls0_30 ls1_0 : FE2) (vals : @& Array FE2) (i n r q : USize)
    (hw : i.toNat + n.toNat ≤ w0.size) (hr : r.toNat < 31)
    (hq : q.toNat + (2 * n.toNat + r.toNat) / 31 + 1 ≤ vals.size)
    (hl : 30 ≤ ls01.size) (lw : w0.size < 1073741824) (lv : vals.size < 1073741824)
    (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if hz : n == 0 then U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
  else
    have hn : 1 ≤ n.toNat := by
      by_contra hn; exact hz (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrn : (n - 1).toNat = n.toNat - 1 := usize_toNat_sub_one n hn
    let a := w0.uget i (by omega)
    let p01 :=
      if hlt30 : r < USize.ofNat 30 then
        have hr30 : r.toNat < 30 := by
          rw [USize.lt_iff_toNat_lt, usize_toNat_ofNat_lt 30 (by decide)] at hlt30; exact hlt30
        m2B (ls01.uget r (by omega)) (vals.uget q (by omega))
      else
        have hr30 : r.toNat = 30 := by
          rw [USize.lt_iff_toNat_lt, usize_toNat_ofNat_lt 30 (by decide)] at hlt30; omega
        have hq1 : (q + 1).toNat = q.toNat + 1 := usize_toNat_add_one q (by omega)
        m2B ls0_30 (vals.uget q (by omega)) + m2B ls1_0 (vals.uget (q + 1) (by omega))
    let zr := p01.re.val
    let zi := p01.im.val
    let zrr := rev64 zr
    let zri := rev64 zi
    have hr1 : (r + 1).toNat = r.toNat + 1 := usize_toNat_add_one r (by omega)
    have hr2 : ((r + 1) + 1).toNat = r.toNat + 2 := by
      have h := usize_toNat_add_one (r + 1) (by omega); omega
    let step (r' q' : USize) (hr' : r'.toNat < 31)
        (hq' : q'.toNat + (2 * (n - 1).toNat + r'.toNat) / 31 + 1 ≤ vals.size) : FE2 :=
      scalarRun0Loop w0 ls01 ls0_30 ls1_0 vals (i + 1) (n - 1) r' q'
        (by omega) hr' hq' hl lw lv
        (l0 ^^^ bmul64 a.re zr) (l1 ^^^ bmul64 a.im zi) (lm ^^^ bmul64 a.mix (zr ^^^ zi))
        (h0 ^^^ bmul64 a.reversedRe zrr) (h1 ^^^ bmul64 a.reversedIm zri) (hm ^^^ bmul64 a.reversedMix (zrr ^^^ zri))
    if hwrap : r < USize.ofNat 29 then
      have hlt29 : r.toNat < 29 := by
        rw [USize.lt_iff_toNat_lt, usize_toNat_ofNat_lt 29 (by decide)] at hwrap; exact hwrap
      step ((r + 1) + 1) q (by omega) (by omega)
    else
      have hge29 : 29 ≤ r.toNat := by
        rw [USize.lt_iff_toNat_lt, usize_toNat_ofNat_lt 29 (by decide)] at hwrap; omega
      have hq' : (q + 1).toNat = q.toNat + 1 := usize_toNat_add_one q (by omega)
      if h29 : r == USize.ofNat 29 then
        have hr29 : r.toNat = 29 := by
          have := congrArg USize.toNat (beq_iff_eq.mp h29)
          rw [usize_toNat_ofNat_lt 29 (by decide)] at this; exact this
        step 0 (q + 1) (by rw [USize.toNat_zero]; decide) (by rw [USize.toNat_zero]; omega)
      else
        have hr30 : r.toNat = 30 := by
          have hne : r.toNat ≠ 29 := fun he => h29 (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [usize_toNat_ofNat_lt 29 (by decide)]; exact he)))
          omega
        step 1 (q + 1) (by rw [USize.toNat_one]; decide) (by rw [USize.toNat_one]; omega)
termination_by n.toNat

private theorem scalarRun0Loop_eq (ls01 ls0 ls1 vals : Array FE2) (w0g : Array GatherFactor)
    (hl : 30 ≤ ls01.size) (hls : ∀ t (ht : t < 30), ls01[t]'(by omega) = ls0.getD t 0 + ls1.getD (t + 1) 0)
    (lw : w0g.size < 1073741824) (lv : vals.size < 1073741824) (stop : Nat) :
    ∀ (d : Nat) (i n r q : USize)
      (hw : i.toNat + n.toNat ≤ w0g.size) (hr : r.toNat < 31)
      (hq : q.toNat + (2 * n.toNat + r.toNat) / 31 + 1 ≤ vals.size)
      (_hstop : i.toNat + n.toNat = stop)
      (_hinv : 31 * q.toNat + r.toNat = 2 * (3072 + i.toNat))
      (l0 l1 lm h0 h1 hm : UInt64), n.toNat = d →
      scalarRun0Loop w0g ls01 (ls0.getD 30 0) (ls1.getD 0 0) vals i n r q hw hr hq hl lw lv l0 l1 lm h0 h1 hm =
        (goSumU (fun j =>
          let h0 := 2 * (3072 + j)
          let p01 := m2B (ls0.getD (h0 % 31) 0) (vals.getD (h0 / 31) 0) +
                     m2B (ls1.getD ((h0 + 1) % 31) 0) (vals.getD ((h0 + 1) / 31) 0)
          multiplyGatherFactors (w0g.getD j gf0) (prepareGatherFactor p01))
          i.toNat stop l0 l1 lm h0 h1 hm).fin := by
  intro d
  induction d with
  | zero =>
    intro i n r q hw hr hq _hstop _hinv l0 l1 lm h0 h1 hm hn
    have hz : (n == 0) = true := beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; exact hn))
    rw [scalarRun0Loop, dite_eq_left hz, goSumU, ite_eq_right (by omega)]
  | succ d ih =>
    intro i n r q hw hr hq hstop hinv l0 l1 lm h0 h1 hm hn
    have hz : ¬ (n == 0) = true := by
      intro h; have h0 := congrArg USize.toNat (beq_iff_eq.mp h); rw [USize.toNat_zero] at h0; omega
    have hi : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrn : (n - 1).toNat = n.toNat - 1 := usize_toNat_sub_one n (by omega)
    have hmod : (2 * (3072 + i.toNat)) % 31 = r.toNat := by omega
    have hdiv : (2 * (3072 + i.toNat)) / 31 = q.toNat := by omega
    have hp01 : (if hlt30 : r < USize.ofNat 30 then
          have hr30 : r.toNat < 30 := by
            rw [USize.lt_iff_toNat_lt, usize_toNat_ofNat_lt 30 (by decide)] at hlt30; exact hlt30
          m2B (ls01.uget r (by omega)) (vals.uget q (by omega))
        else
          have hr30 : r.toNat = 30 := by
            rw [USize.lt_iff_toNat_lt, usize_toNat_ofNat_lt 30 (by decide)] at hlt30; omega
          have hq1 : (q + 1).toNat = q.toNat + 1 := usize_toNat_add_one q (by omega)
          m2B (ls0.getD 30 0) (vals.uget q (by omega)) + m2B (ls1.getD 0 0) (vals.uget (q + 1) (by omega))) =
        m2B (ls0.getD (2 * (3072 + i.toNat) % 31) 0) (vals.getD (2 * (3072 + i.toNat) / 31) 0) +
        m2B (ls1.getD ((2 * (3072 + i.toNat) + 1) % 31) 0) (vals.getD ((2 * (3072 + i.toNat) + 1) / 31) 0) := by
      by_cases hlt30 : r < USize.ofNat 30
      · have hr30 : r.toNat < 30 := by
          rw [USize.lt_iff_toNat_lt, usize_toNat_ofNat_lt 30 (by decide)] at hlt30; exact hlt30
        rw [dite_eq_left hlt30]
        simp only [Array.uget, hls r.toNat hr30, hmod, hdiv,
          show (2 * (3072 + i.toNat) + 1) % 31 = r.toNat + 1 by omega,
          show (2 * (3072 + i.toNat) + 1) / 31 = q.toNat by omega,
          show vals.getD q.toNat 0 = vals[q.toNat]'(by omega) by
            simp [Array.getD_eq_getD_getElem?, show q.toNat < vals.size by omega], m2B_mul]
        ring
      · have hr30 : r.toNat = 30 := by
          rw [USize.lt_iff_toNat_lt, usize_toNat_ofNat_lt 30 (by decide)] at hlt30; omega
        have hq1 : (q + 1).toNat = q.toNat + 1 := usize_toNat_add_one q (by omega)
        rw [dite_eq_right hlt30]
        simp only [Array.uget, hmod, hdiv, hr30,
          show (2 * (3072 + i.toNat) + 1) % 31 = 0 by omega,
          show (2 * (3072 + i.toNat) + 1) / 31 = q.toNat + 1 by omega,
          show vals.getD q.toNat 0 = vals[q.toNat]'(by omega) by
            simp [Array.getD_eq_getD_getElem?, show q.toNat < vals.size by omega],
          show vals.getD (q.toNat + 1) 0 = vals[(q + 1).toNat]'(by omega) by
            simp [Array.getD_eq_getD_getElem?, hq1, show q.toNat + 1 < vals.size by omega]]
    rw [scalarRun0Loop, dite_eq_right hz, goSumU, ite_eq_left (show i.toNat < stop by omega)]
    dsimp only
    rw [hp01, show w0g.uget i (by omega) = w0g.getD i.toNat gf0 by
          simp [Array.uget, Array.getD_eq_getD_getElem?, show i.toNat < w0g.size by omega]]
    have hr1 : (r + 1).toNat = r.toNat + 1 := usize_toNat_add_one r (by omega)
    have hr2 : ((r + 1) + 1).toNat = r.toNat + 2 := by
      have h := usize_toNat_add_one (r + 1) (by omega); omega
    by_cases hwrap : r < USize.ofNat 29
    · rw [dite_eq_left hwrap]
      have hlt29 : r.toNat < 29 := by
        rw [USize.lt_iff_toNat_lt, usize_toNat_ofNat_lt 29 (by decide)] at hwrap; exact hwrap
      exact (ih (i + 1) (n - 1) ((r + 1) + 1) q (by omega) (by omega) (by omega) (by omega)
        (by omega) _ _ _ _ _ _ (by omega)).trans (by rw [hi]; rfl)
    · rw [dite_eq_right hwrap]
      have hge29 : 29 ≤ r.toNat := by
        rw [USize.lt_iff_toNat_lt, usize_toNat_ofNat_lt 29 (by decide)] at hwrap; omega
      have hq' : (q + 1).toNat = q.toNat + 1 := usize_toNat_add_one q (by omega)
      by_cases h29 : r == USize.ofNat 29
      · rw [dite_eq_left h29]
        have hr29 : r.toNat = 29 := by
          have := congrArg USize.toNat (beq_iff_eq.mp h29)
          rw [usize_toNat_ofNat_lt 29 (by decide)] at this; exact this
        exact (ih (i + 1) (n - 1) 0 (q + 1) (by omega) (by rw [USize.toNat_zero]; decide)
          (by rw [USize.toNat_zero]; omega) (by omega) (by rw [USize.toNat_zero]; omega)
          _ _ _ _ _ _ (by omega)).trans (by rw [hi]; rfl)
      · rw [dite_eq_right h29]
        have hr30 : r.toNat = 30 := by
          have hne : r.toNat ≠ 29 := fun he => h29 (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [usize_toNat_ofNat_lt 29 (by decide)]; exact he)))
          omega
        exact (ih (i + 1) (n - 1) 1 (q + 1) (by omega) (by rw [USize.toNat_one]; decide)
          (by rw [USize.toNat_one]; omega) (by omega) (by rw [USize.toNat_one]; omega)
          _ _ _ _ _ _ (by omega)).trans (by rw [hi]; rfl)

private def fastScalarPair2L (cache : ScalarCache2L) (o : Wire.FastResult) (u v t : Pages)
    (ctx0 ctx1 : DotContext) (l0 l1 : List FE2) (lsArr : Array FE2) (vals : Array FE2) : FE2 :=
  if o.coeff = 0 then 0 else
    let r := o.ry
    let lo0 := l0.tail
    let lo1 := l1.tail
    let n := 2 ^ (r.take 7).length
    let m := 2 ^ ((r.drop 7).take 7).length
    let upper := fun i => m2B (v i) (t (i / m))
    let w := fun i => m2B (u i) (upper (i / n))
    let low0 := digitPair 7 r lo0
    let low1 := digitPair 7 r lo1
    let ls0 := Array.ofFn fun s : Fin 31 => m2B low0 (lsArr.getD s.val 0)
    let ls1 := Array.ofFn fun s : Fin 31 => m2B low1 (lsArr.getD s.val 0)
    let ls01 := Array.ofFn fun s : Fin 30 => ls0.getD s.val 0 + ls1.getD (s.val + 1) 0
    let run0 :=
      if hc : 1952 ≤ cache.w0.size ∧ 326 ≤ vals.size ∧
          cache.w0.size < 1073741824 ∧ vals.size < 1073741824 then
        scalarRun0Loop cache.w0 ls01 (ls0.getD 30 0) (ls1.getD 0 0) vals
          0 (USize.ofNat 1952) (USize.ofNat 6) (USize.ofNat 198)
          (by rw [USize.toNat_zero, usize_toNat_ofNat_lt 1952 (by decide)]; omega)
          (by rw [usize_toNat_ofNat_lt 6 (by decide)]; decide)
          (by rw [usize_toNat_ofNat_lt 198 (by decide), usize_toNat_ofNat_lt 1952 (by decide),
            usize_toNat_ofNat_lt 6 (by decide)]; omega)
          (by simp [ls01]) hc.2.2.1 hc.2.2.2 0 0 0 0 0 0
      else
        sumU (fun i =>
          let h0 := 2 * (3072 + i)
          let p01 := m2B (ls0.getD (h0 % 31) 0) (vals.getD (h0 / 31) 0) +
                     m2B (ls1.getD ((h0 + 1) % 31) 0) (vals.getD ((h0 + 1) / 31) 0)
          multiplyGatherFactors (cache.w0.getD i gf0) (prepareGatherFactor p01)) 0 1952
    let run2A := sumU (fun i =>
      let p01 := m2B low0 (ctx0.page (streamBase / 128 + i)) +
                 m2B low1 (ctx1.page (streamBase / 128 + i))
      multiplyGatherFactors (cache.w2.getD i gf0) (prepareGatherFactor p01)) 0 (34875 / 128)
    let run2B := sumRangeFE2 (34875 % 128) fun j =>
      let a := trY + (128 * (34875 / 128) + j)
      let b := streamBase + (128 * (34875 / 128) + j)
      m2B (w a) (m2B (ctx0.low b) (ctx0.page (b / 128)) + m2B (ctx1.low b) (ctx1.page (b / 128)))
    let run3 := sumRangeFE2 597 fun i =>
      let a := sigY + i
      let b := sigBase + i
      m2B (w a) (m2B (ctx0.low b) (ctx0.page (b / 128)) + m2B (ctx1.low b) (ctx1.page (b / 128)))
    let slot0 := fun i => eqAtFB r i * (Placement.address i).elim 0 (fun j => ctx0.low j * ctx0.page (j / 128))
    let slot1 := fun i => eqAtFB r i * (Placement.address i).elim 0 (fun j => ctx1.low j * ctx1.page (j / 128))
    let st0 := Stripes.reads u ctx0.low upper ctx0.page n lo0.length (sumRangeFE2 4 fun i => slot0 (mdY + i))
    let st1 := Stripes.reads u ctx1.low upper ctx1.page n lo1.length (sumRangeFE2 4 fun i => slot1 (mdY + i))
    (1 + betaFE2 + l0.headD 0) * (run0 + (run2A + run2B) + run3 + (st0 + st1))

private theorem fastScalarPair2L_eq (ws : List FE2) (poly : Array FE2) (k : Nat)
    (o : Wire.FastResult) (ctx0 ctx1 : DotContext) (l0 l1 : List FE2)
    (lsArr : Array FE2) (hhd : l0.headD 0 = l1.headD 0)
    (hls : ∀ t < 31, lsArr.getD t 0 = (eqTable ((ws.take 5).map (twist k))).read t)
    (hp0 : ctx0.page = fun j => (routedPages2L false ws poly k).getD (j % 8192) 0)
    (hp1 : ctx1.page = fun j => (routedPages2L true ws poly k).getD (j % 8192) 0) :
    let u := (eqTable (o.ry.take 7)).read
    let v := (eqTable ((o.ry.drop 7).take 7)).read
    let t := (eqTable ((o.ry.drop 7).drop 7)).read
    let m := 2 ^ ((o.ry.drop 7).take 7).length
    let vals := poly.map (twist k)
    fastScalarPair2L (makeScalarCache2L v t m) o u v t ctx0 ctx1 l0 l1 lsArr vals =
      Tables.scalar o ctx0 l0 + Tables.scalar o ctx1 l1 := by
  dsimp only
  unfold fastScalarPair2L Tables.scalar Tables.typed makeScalarCache2L
  dsimp only
  by_cases ho : o.coeff = 0
  · simp [ho]
  · simp only [ho, ↓reduceIte, ← hhd]
    have hrun0_eq :
        (let low0 := digitPair 7 o.ry l0.tail
         let low1 := digitPair 7 o.ry l1.tail
         let ls0 := Array.ofFn fun s : Fin 31 => m2B low0 (lsArr.getD s.val 0)
         let ls1 := Array.ofFn fun s : Fin 31 => m2B low1 (lsArr.getD s.val 0)
         let ls01 := Array.ofFn fun s : Fin 30 => ls0.getD s.val 0 + ls1.getD (s.val + 1) 0
         let w0 := prepareGather 1952 fun i =>
           m2B ((eqTable ((o.ry.drop 7).take 7)).read i)
             ((eqTable ((o.ry.drop 7).drop 7)).read (i / 2 ^ ((o.ry.drop 7).take 7).length))
         let vals := poly.map (twist k)
         if hc : 1952 ≤ w0.size ∧ 326 ≤ vals.size ∧ w0.size < 1073741824 ∧ vals.size < 1073741824 then
           scalarRun0Loop w0 ls01 (ls0.getD 30 0) (ls1.getD 0 0) vals
             0 (USize.ofNat 1952) (USize.ofNat 6) (USize.ofNat 198)
             (by rw [USize.toNat_zero, usize_toNat_ofNat_lt 1952 (by decide)]; omega)
             (by rw [usize_toNat_ofNat_lt 6 (by decide)]; decide)
             (by rw [usize_toNat_ofNat_lt 198 (by decide), usize_toNat_ofNat_lt 1952 (by decide),
               usize_toNat_ofNat_lt 6 (by decide)]; omega)
             (by simp [ls01]) hc.2.2.1 hc.2.2.2 0 0 0 0 0 0
         else
           sumU (fun i =>
             let h0 := 2 * (3072 + i)
             let p01 := m2B (ls0.getD (h0 % 31) 0) (vals.getD (h0 / 31) 0) +
                        m2B (ls1.getD ((h0 + 1) % 31) 0) (vals.getD ((h0 + 1) / 31) 0)
             multiplyGatherFactors (w0.getD i gf0) (prepareGatherFactor p01)) 0 1952) =
        sumU (fun i =>
          let ls0 := Array.ofFn fun s : Fin 31 =>
            m2B (digitPair 7 o.ry l0.tail) ((eqTable ((ws.take 5).map (twist k))).read s.val)
          let ls1 := Array.ofFn fun s : Fin 31 =>
            m2B (digitPair 7 o.ry l1.tail) ((eqTable ((ws.take 5).map (twist k))).read s.val)
          let h0 := 2 * (3072 + i)
          let p01 := m2B (ls0.getD (h0 % 31) 0) ((poly.map (twist k)).getD (h0 / 31) 0) +
                     m2B (ls1.getD ((h0 + 1) % 31) 0) ((poly.map (twist k)).getD ((h0 + 1) / 31) 0)
          multiplyGatherFactors
            ((prepareGather 1952 fun j =>
              m2B ((eqTable ((o.ry.drop 7).take 7)).read j)
                ((eqTable ((o.ry.drop 7).drop 7)).read (j / 2 ^ ((o.ry.drop 7).take 7).length))).getD i gf0)
            (prepareGatherFactor p01)) 0 1952 := by
      dsimp only
      have hls0 : (Array.ofFn fun s : Fin 31 => m2B (digitPair 7 o.ry l0.tail) (lsArr.getD s.val 0)) =
          Array.ofFn fun s : Fin 31 =>
            m2B (digitPair 7 o.ry l0.tail) ((eqTable ((ws.take 5).map (twist k))).read s.val) :=
        congrArg Array.ofFn (funext fun s => by rw [hls s.val s.isLt])
      have hls1 : (Array.ofFn fun s : Fin 31 => m2B (digitPair 7 o.ry l1.tail) (lsArr.getD s.val 0)) =
          Array.ofFn fun s : Fin 31 =>
            m2B (digitPair 7 o.ry l1.tail) ((eqTable ((ws.take 5).map (twist k))).read s.val) :=
        congrArg Array.ofFn (funext fun s => by rw [hls s.val s.isLt])
      split_ifs with hc
      · rw [scalarRun0Loop_eq _ _ _ _ _ (by simp) (fun t ht => by simp) hc.2.2.1 hc.2.2.2 1952
          1952 0 (USize.ofNat 1952) (USize.ofNat 6) (USize.ofNat 198) _ _ _
          (by rw [USize.toNat_zero, usize_toNat_ofNat_lt 1952 (by decide)])
          (by rw [USize.toNat_zero, usize_toNat_ofNat_lt 198 (by decide), usize_toNat_ofNat_lt 6 (by decide)])
          0 0 0 0 0 0 (usize_toNat_ofNat_lt 1952 (by decide))]
        rw [USize.toNat_zero, hls0, hls1]; rfl
      · rw [hls0, hls1]
    rw [hrun0_eq]
    have hmod0 : (0 : Nat) % 128 = 0 ∧ (24 * page) % 128 = 0 := by unfold page; decide
    have hmod1 : (48 * page) % 128 = 0 ∧ (41 * page) % 128 = 0 := by unfold page; decide
    have hmod2 : trY % 128 = 0 ∧ streamBase % 128 = 0 := by unfold trY streamBase; decide
    have hmod3 : ¬ (sigY % 128 = 0 ∧ sigBase % 128 = 0) := by unfold sigY sigBase; decide
    simp only [hmod0, hmod1, hmod2, hmod3, ↓reduceIte, and_self]
    have hlen0 : (17 * page) % 128 = 0 := by unfold page; decide
    have hlen1 : (5 * page) % 128 = 0 := by unfold page; decide
    simp only [hlen0, hlen1, sumRangeFE2_eq, range_zero, sum_empty, add_zero]
    have hwin1 (ctx : DotContext) (odd : Bool)
        (hp : ctx.page = fun j => (routedPages2L odd ws poly k).getD (j % 8192) 0) :
        ∑ i ∈ range (5 * page / 128),
          m2B (m2B ((eqTable ((o.ry.drop 7).take 7)).read (48 * page / 128 + i))
            ((eqTable ((o.ry.drop 7).drop 7)).read ((48 * page / 128 + i) / 2 ^ ((o.ry.drop 7).take 7).length)))
            (ctx.page (41 * page / 128 + i)) = 0 :=
      sum_eq_zero fun i hi => by
        have hi' := mem_range.mp hi
        unfold page at hi'
        rw [hp]
        dsimp only
        rw [routedPages2L_dead odd ws poly k (41 * page / 128 + i) (by unfold page; omega) (by unfold page; omega),
          m2B_mul, mul_zero]
    have hwin0 :
        sumU (fun i =>
          let h0 := 2 * (3072 + i)
          let p01 :=
            m2B ((Array.ofFn fun s : Fin 31 => m2B (digitPair 7 o.ry l0.tail)
                  ((eqTable ((ws.take 5).map (twist k))).read s.val)).getD (h0 % 31) 0)
                ((poly.map (twist k)).getD (h0 / 31) 0) +
            m2B ((Array.ofFn fun s : Fin 31 => m2B (digitPair 7 o.ry l1.tail)
                  ((eqTable ((ws.take 5).map (twist k))).read s.val)).getD ((h0 + 1) % 31) 0)
                ((poly.map (twist k)).getD ((h0 + 1) / 31) 0)
          multiplyGatherFactors
            ((prepareGather 1952 fun j =>
              m2B ((eqTable ((o.ry.drop 7).take 7)).read j)
                ((eqTable ((o.ry.drop 7).drop 7)).read (j / 2 ^ ((o.ry.drop 7).take 7).length))).getD i gf0)
            (prepareGatherFactor p01)) 0 1952 =
        m2B (digitPair 7 o.ry l0.tail) (∑ i ∈ range (17 * page / 128),
          m2B (m2B ((eqTable ((o.ry.drop 7).take 7)).read (0 / 128 + i))
            ((eqTable ((o.ry.drop 7).drop 7)).read ((0 / 128 + i) / 2 ^ ((o.ry.drop 7).take 7).length)))
            (ctx0.page (24 * page / 128 + i))) +
        m2B (digitPair 7 o.ry l1.tail) (∑ i ∈ range (17 * page / 128),
          m2B (m2B ((eqTable ((o.ry.drop 7).take 7)).read (0 / 128 + i))
            ((eqTable ((o.ry.drop 7).drop 7)).read ((0 / 128 + i) / 2 ^ ((o.ry.drop 7).take 7).length)))
            (ctx1.page (24 * page / 128 + i))) := by
      rw [show 17 * page / 128 = 1952 + 224 by unfold page; decide, sum_range_add, sum_range_add]
      have hdead (ctx : DotContext) (odd : Bool)
          (hp : ctx.page = fun j => (routedPages2L odd ws poly k).getD (j % 8192) 0) :
          ∑ i ∈ range 224,
            m2B (m2B ((eqTable ((o.ry.drop 7).take 7)).read (0 / 128 + (1952 + i)))
              ((eqTable ((o.ry.drop 7).drop 7)).read ((0 / 128 + (1952 + i)) / 2 ^ ((o.ry.drop 7).take 7).length)))
              (ctx.page (24 * page / 128 + (1952 + i))) = 0 :=
        sum_eq_zero fun i hi => by
          have hi' := mem_range.mp hi
          rw [hp]
          dsimp only
          rw [routedPages2L_dead odd ws poly k (24 * page / 128 + (1952 + i))
            (by unfold page; omega) (by unfold page; omega), m2B_mul, mul_zero]
      rw [hdead ctx0 false hp0, hdead ctx1 true hp1, add_zero, add_zero, sumU_list_eq,
        m2B_mul, m2B_mul, mul_sum, mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [prepareGather_eq_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi',
        Option.getD_some, multiplyGatherFactors_eq, fin_m2U_eq]
      have hls0 : (Array.ofFn fun s : Fin 31 => m2B (digitPair 7 o.ry l0.tail)
            ((eqTable ((ws.take 5).map (twist k))).read s.val)).getD (2 * (3072 + i) % 31) 0 =
          digitPair 7 o.ry l0.tail * (eqTable ((ws.take 5).map (twist k))).read (2 * (3072 + i) % 31) := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (Nat.mod_lt _ (by decide)),
          Option.getD_some, m2B_mul]
      have hls1 : (Array.ofFn fun s : Fin 31 => m2B (digitPair 7 o.ry l1.tail)
            ((eqTable ((ws.take 5).map (twist k))).read s.val)).getD ((2 * (3072 + i) + 1) % 31) 0 =
          digitPair 7 o.ry l1.tail * (eqTable ((ws.take 5).map (twist k))).read ((2 * (3072 + i) + 1) % 31) := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (Nat.mod_lt _ (by decide)),
          Option.getD_some, m2B_mul]
      rw [hls0, hls1, hp0, hp1]
      dsimp only
      have h24 : 24 * page / 128 + i = 3072 + i := by unfold page; omega
      rw [h24, routedPages2L_3072_5024 false ws poly k (3072 + i) (by omega) (by omega),
        routedPages2L_3072_5024 true ws poly k (3072 + i) (by omega) (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_div, Nat.zero_add, m2B_mul]
      ring
    have hwin2A :
        sumU (fun i =>
          multiplyGatherFactors
            ((prepareGather (34875 / 128) fun j =>
              m2B ((eqTable ((o.ry.drop 7).take 7)).read (trY / 128 + j))
                ((eqTable ((o.ry.drop 7).drop 7)).read ((trY / 128 + j) / 2 ^ ((o.ry.drop 7).take 7).length))).getD i gf0)
            (prepareGatherFactor
              (m2B (digitPair 7 o.ry l0.tail) (ctx0.page (streamBase / 128 + i)) +
               m2B (digitPair 7 o.ry l1.tail) (ctx1.page (streamBase / 128 + i))))) 0 (34875 / 128) =
        m2B (digitPair 7 o.ry l0.tail) (∑ i ∈ range (34875 / 128),
          m2B (m2B ((eqTable ((o.ry.drop 7).take 7)).read (trY / 128 + i))
            ((eqTable ((o.ry.drop 7).drop 7)).read ((trY / 128 + i) / 2 ^ ((o.ry.drop 7).take 7).length)))
            (ctx0.page (streamBase / 128 + i))) +
        m2B (digitPair 7 o.ry l1.tail) (∑ i ∈ range (34875 / 128),
          m2B (m2B ((eqTable ((o.ry.drop 7).take 7)).read (trY / 128 + i))
            ((eqTable ((o.ry.drop 7).drop 7)).read ((trY / 128 + i) / 2 ^ ((o.ry.drop 7).take 7).length)))
            (ctx1.page (streamBase / 128 + i))) := by
      rw [sumU_list_eq, m2B_mul, m2B_mul, mul_sum, mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [prepareGather_eq_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi',
        Option.getD_some, multiplyGatherFactors_eq, fin_m2U_eq]
      simp only [m2B_mul]
      ring
    have hsum_fuse (n : Nat) (f g0 g1 : Nat → FE2) :
        ∑ i ∈ range n, f i * (g0 i + g1 i) =
          (∑ i ∈ range n, f i * g0 i) + ∑ i ∈ range n, f i * g1 i := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => mul_add _ _ _
    rw [hwin1 ctx0 false hp0, hwin1 ctx1 true hp1]
    have hwin0' := hwin0
    have hwin2A' := hwin2A
    simp only [m2B_mul, mul_zero, zero_add] at hwin0' hwin2A' ⊢
    rw [hwin0', hwin2A', hsum_fuse, hsum_fuse]
    have hre (s a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 : FE2) :
        s * ((a0 + a1) + ((b0 + b1) + (c0 + c1)) + (d0 + d1) + (e0 + e1)) =
        s * (a0 + (b0 + c0 + (d0 + e0))) + s * (a1 + (b1 + c1 + (d1 + e1))) := by ring
    exact hre _ _ _ _ _ _ _ _ _ _ _

/-! ### 5. Precomputed `TurboBank2L` (`Mod31Factor2L`, Collapsed `tail` & `carryConst`) + `runPair2L` -/

private def tailCoeff2L (t : Tables.Ready) (isRight : Bool) (l : Nat) : FE2 :=
  if l < 150 then
    let seg := l / 25
    let j := l % 25
    sumRangeFE2 32 fun k =>
      if hk : k < 32 then
        let term := t.rows[k]'(by rw [t.size]; exact hk)
        let x := term.2
        let cTop := m2B term.1 (m2B x.a (m2B (repeated x.top.point) (x.cols.2.seg.getD seg 0)))
        let vTop := m2B cTop (if isRight then x.cols.2.right.getD j 0 else x.cols.2.left.getD j 0)
        let vBot := if seg < 5 then
          let cBot := m2B term.1 (m2B (repeated x.bottom.point) (x.cols.1.seg.getD (seg + 1) 0))
          m2B cBot (if isRight then x.cols.1.right.getD j 0 else x.cols.1.left.getD j 0)
        else 0
        vTop + vBot
      else 0
  else 0

private def carryConstCoeff2L (t : Tables.Ready) (isRight : Bool) (idx : Nat) : FE2 :=
  if idx < 193 then
    sumRangeFE2 32 fun k =>
      if hk : k < 32 then
        let term := t.rows[k]'(by rw [t.size]; exact hk)
        let x := term.2
        let e := x.bottom
        let s0 := m2B term.1 (x.cols.1.seg.getD 0 0)
        let w := fun i => m2B (e.digit i) (e.page (i / 128))
        let colAt := fun l => if isRight then x.cols.1.right.getD l 0 else x.cols.1.left.getD l 0
        if idx < 25 then m2B s0 (m2B (-(w 0)) (colAt idx))
        else if idx < 50 then m2B s0 (m2B (w 2048) (colAt (idx - 25)))
        else if idx < 75 then m2B s0 (m2B (w 2049) (colAt (idx - 50)))
        else if idx < 100 then m2B s0 (m2B (w 2050) (colAt (idx - 75)))
        else if idx < 125 then m2B s0 (m2B (w 2051) (colAt (idx - 100)))
        else
          let u := idx - 125
          let p := u / 17
          let l := u % 17
          m2B s0 (m2B ((padWords w).read p) (colAt l))
      else 0
  else 0

private def col1TransGF (t : Tables.Ready) (isRight : Bool) : Array GatherFactor :=
  prepareGather 800 fun idx =>
    let j := idx / 32
    let k := idx % 32
    if hk : k < 32 then
      let x := (t.rows[k]'(by rw [t.size]; exact hk)).2
      if isRight then x.cols.1.right.getD j 0 else x.cols.1.left.getD j 0
    else 0

private def col2TransGF (t : Tables.Ready) (isRight : Bool) : Array GatherFactor :=
  prepareGather 800 fun idx =>
    let j := idx / 32
    let k := idx % 32
    if hk : k < 32 then
      let x := (t.rows[k]'(by rw [t.size]; exact hk)).2
      if isRight then x.cols.2.right.getD j 0 else x.cols.2.left.getD j 0
    else 0

private def fastTailPair2L (t : Tables.Ready) (col1L col1R : Array GatherFactor) :
    Array GatherFactor × Array GatherFactor :=
  let repTop := Array.ofFn fun k : Fin 32 =>
    let term := t.rows[k.val]'(by rw [t.size]; exact k.isLt)
    m2B term.1 (m2B term.2.a (repeated term.2.top.point))
  let repBot := Array.ofFn fun k : Fin 32 =>
    let term := t.rows[k.val]'(by rw [t.size]; exact k.isLt)
    m2B term.1 (repeated term.2.bottom.point)
  let cTopGF := prepareGather 192 fun idx =>
    let seg := idx / 32
    let k := idx % 32
    if hk : k < 32 then
      m2B (repTop.getD k 0) ((t.rows[k]'(by rw [t.size]; exact hk)).2.cols.2.seg.getD seg 0)
    else 0
  let cBotGF := prepareGather 160 fun idx =>
    let seg := idx / 32
    let k := idx % 32
    if hk : k < 32 then
      m2B (repBot.getD k 0) ((t.rows[k]'(by rw [t.size]; exact hk)).2.cols.1.seg.getD (seg + 1) 0)
    else 0
  let col2L := col2TransGF t false
  let col2R := col2TransGF t true
  let build := fun (col2 col1 : Array GatherFactor) =>
    prepareGather 152 fun l =>
      if l < 150 then
        let seg := l / 25
        let j := l % 25
        let vTop := dotGFArr cTopGF col2 (32 * seg) (32 * j) 32
        let vBot := if seg < 5 then dotGFArr cBotGF col1 (32 * seg) (32 * j) 32 else 0
        vTop + vBot
      else 0
  (build col2L col1L, build col2R col1R)

private theorem fastTailPair2L_eq (t : Tables.Ready) :
    fastTailPair2L t (col1TransGF t false) (col1TransGF t true) =
      (prepareGather 152 (tailCoeff2L t false), prepareGather 152 (tailCoeff2L t true)) := by
  unfold fastTailPair2L col1TransGF col2TransGF
  dsimp only
  have hbuild (isRight : Bool) :
      prepareGather 152 (fun l =>
        if l < 150 then
          let seg := l / 25
          let j := l % 25
          let vTop := dotGFArr
            (prepareGather 192 fun idx =>
              let seg' := idx / 32; let k := idx % 32
              if hk : k < 32 then
                m2B ((Array.ofFn fun m : Fin 32 =>
                  let term := t.rows[m.val]'(by rw [t.size]; exact m.isLt)
                  m2B term.1 (m2B term.2.a (repeated term.2.top.point))).getD k 0)
                  ((t.rows[k]'(by rw [t.size]; exact hk)).2.cols.2.seg.getD seg' 0)
              else 0)
            (prepareGather 800 fun idx =>
              let j' := idx / 32; let k := idx % 32
              if hk : k < 32 then
                let x := (t.rows[k]'(by rw [t.size]; exact hk)).2
                if isRight then x.cols.2.right.getD j' 0 else x.cols.2.left.getD j' 0
              else 0)
            (32 * seg) (32 * j) 32
          let vBot := if seg < 5 then dotGFArr
            (prepareGather 160 fun idx =>
              let seg' := idx / 32; let k := idx % 32
              if hk : k < 32 then
                m2B ((Array.ofFn fun m : Fin 32 =>
                  let term := t.rows[m.val]'(by rw [t.size]; exact m.isLt)
                  m2B term.1 (repeated term.2.bottom.point)).getD k 0)
                  ((t.rows[k]'(by rw [t.size]; exact hk)).2.cols.1.seg.getD (seg' + 1) 0)
              else 0)
            (prepareGather 800 fun idx =>
              let j' := idx / 32; let k := idx % 32
              if hk : k < 32 then
                let x := (t.rows[k]'(by rw [t.size]; exact hk)).2
                if isRight then x.cols.1.right.getD j' 0 else x.cols.1.left.getD j' 0
              else 0)
            (32 * seg) (32 * j) 32 else 0
          vTop + vBot
        else 0) =
      prepareGather 152 (tailCoeff2L t isRight) := by
    refine congrArg (prepareGather 152) (funext fun l => ?_)
    unfold tailCoeff2L
    by_cases hl : l < 150
    · have hseg6 : l / 25 < 6 := by omega
      have hj25 : l % 25 < 25 := Nat.mod_lt _ (by decide)
      simp only [hl, ↓reduceIte, sumRangeFE2_eq]
      rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
      by_cases hseg5 : l / 25 < 5
      · rw [ite_eq_left hseg5, gather_sum _ _ _ _ _ _ _ (by omega) (by omega), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk32 : k < 32 := mem_range.mp hk
        have hd1 : (32 * (l / 25) + k) / 32 = l / 25 := by omega
        have hm1 : (32 * (l / 25) + k) % 32 = k := by omega
        have hd2 : (32 * (l % 25) + k) / 32 = l % 25 := by omega
        have hm2 : (32 * (l % 25) + k) % 32 = k := by omega
        simp only [hseg5, ↓reduceIte, hd1, hm1, hd2, hm2, hk32, ↓reduceDIte,
          Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, Option.getD_some, m2B_mul, mul_assoc]
      · rw [ite_eq_right hseg5, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk32 : k < 32 := mem_range.mp hk
        have hd1 : (32 * (l / 25) + k) / 32 = l / 25 := by omega
        have hm1 : (32 * (l / 25) + k) % 32 = k := by omega
        have hd2 : (32 * (l % 25) + k) / 32 = l % 25 := by omega
        have hm2 : (32 * (l % 25) + k) % 32 = k := by omega
        simp only [hseg5, ↓reduceIte, hd1, hm1, hd2, hm2, hk32, ↓reduceDIte,
          Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, Option.getD_some, m2B_mul, mul_assoc, add_zero]
    · simp only [hl, ↓reduceIte]
  exact Prod.ext (hbuild false) (hbuild true)

private def fastCarryConstPair2L (t : Tables.Ready) (col1L col1R : Array GatherFactor) :
    Array GatherFactor × Array GatherFactor :=
  let w0GF := prepareGather 32 fun k =>
    if hk : k < 32 then
      let term := t.rows[k]'(by rw [t.size]; exact hk)
      let e := term.2.bottom
      m2B (m2B term.1 (term.2.cols.1.seg.getD 0 0)) (-(m2B (e.digit 0) (e.page 0)))
    else 0
  let w4GF := prepareGather 128 fun idx =>
    let p := idx / 32
    let k := idx % 32
    if hk : k < 32 then
      let term := t.rows[k]'(by rw [t.size]; exact hk)
      let e := term.2.bottom
      m2B (m2B term.1 (term.2.cols.1.seg.getD 0 0)) (m2B (e.digit (2048 + p)) (e.page 16))
    else 0
  let build := fun (col1 : Array GatherFactor) =>
    let base125 := Array.ofFn fun idx : Fin 125 =>
      let b := idx.val / 25
      let l := idx.val % 25
      if b = 0 then
        dotGFArr w0GF col1 0 (32 * l) 32
      else
        dotGFArr w4GF col1 (32 * (b - 1)) (32 * l) 32
    prepareGather 196 fun idx =>
      if idx < 125 then base125.getD idx 0
      else if idx < 193 then
        let u := idx - 125
        base125.getD (25 * (u / 17 + 1) + u % 17) 0
      else 0
  (build col1L, build col1R)

private theorem fastCarryConstPair2L_eq (t : Tables.Ready) :
    fastCarryConstPair2L t (col1TransGF t false) (col1TransGF t true) =
      (prepareGather 196 (carryConstCoeff2L t false), prepareGather 196 (carryConstCoeff2L t true)) := by
  unfold fastCarryConstPair2L col1TransGF
  dsimp only
  have hbuild (isRight : Bool) :
      (let w0GF := prepareGather 32 fun k =>
        if hk : k < 32 then
          let term := t.rows[k]'(by rw [t.size]; exact hk)
          let e := term.2.bottom
          m2B (m2B term.1 (term.2.cols.1.seg.getD 0 0)) (-(m2B (e.digit 0) (e.page 0)))
        else 0
      let w4GF := prepareGather 128 fun idx =>
        let p := idx / 32; let k := idx % 32
        if hk : k < 32 then
          let term := t.rows[k]'(by rw [t.size]; exact hk)
          let e := term.2.bottom
          m2B (m2B term.1 (term.2.cols.1.seg.getD 0 0)) (m2B (e.digit (2048 + p)) (e.page 16))
        else 0
      let col1 := prepareGather 800 fun idx =>
        let j := idx / 32; let k := idx % 32
        if hk : k < 32 then
          let x := (t.rows[k]'(by rw [t.size]; exact hk)).2
          if isRight then x.cols.1.right.getD j 0 else x.cols.1.left.getD j 0
        else 0
      let base125 := Array.ofFn fun idx : Fin 125 =>
        let b := idx.val / 25; let l := idx.val % 25
        if b = 0 then dotGFArr w0GF col1 0 (32 * l) 32
        else dotGFArr w4GF col1 (32 * (b - 1)) (32 * l) 32
      prepareGather 196 fun idx =>
        if idx < 125 then base125.getD idx 0
        else if idx < 193 then
          let u := idx - 125
          base125.getD (25 * (u / 17 + 1) + u % 17) 0
        else 0) =
      prepareGather 196 (carryConstCoeff2L t isRight) := by
    dsimp only
    refine congrArg (prepareGather 196) (funext fun idx => ?_)
    unfold carryConstCoeff2L
    by_cases h125 : idx < 125
    · have h193 : idx < 193 := by omega
      simp only [h125, h193, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
        ↓reduceDIte, Option.getD_some]
      by_cases h25 : idx < 25
      · have hdiv : idx / 25 = 0 := by omega
        have hmod : idx % 25 = idx := by omega
        simp only [h25, hdiv, hmod, ↓reduceIte, sumRangeFE2_eq]
        rw [gather_sum _ _ _ _ _ _ _ (by decide) (by omega)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk32 : k < 32 := mem_range.mp hk
        have hd : (32 * idx + k) / 32 = idx := by omega
        have hm : (32 * idx + k) % 32 = k := by omega
        simp only [Nat.zero_add, hd, hm, hk32, ↓reduceDIte, show (0 : Nat) / 128 = 0 by decide,
          m2B_mul, mul_assoc]
      · have hdiv_ne : idx / 25 ≠ 0 := by omega
        have hp4 : idx / 25 - 1 < 4 := by omega
        have hl25 : idx % 25 < 25 := Nat.mod_lt _ (by decide)
        simp only [h25, hdiv_ne, ↓reduceIte, sumRangeFE2_eq]
        rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk32 : k < 32 := mem_range.mp hk
        have hd1 : (32 * (idx / 25 - 1) + k) / 32 = idx / 25 - 1 := by omega
        have hm1 : (32 * (idx / 25 - 1) + k) % 32 = k := by omega
        have hd2 : (32 * (idx % 25) + k) / 32 = idx % 25 := by omega
        have hm2 : (32 * (idx % 25) + k) % 32 = k := by omega
        simp only [hd1, hm1, hd2, hm2, hk32, ↓reduceDIte]
        by_cases h50 : idx < 50
        · have hb : idx / 25 - 1 = 0 := by omega
          have hl : idx % 25 = idx - 25 := by omega
          simp only [h50, hb, hl, ↓reduceIte, show (2048 : Nat) / 128 = 16 by decide, Nat.add_zero, m2B_mul, mul_assoc]
        · by_cases h75 : idx < 75
          · have hb : idx / 25 - 1 = 1 := by omega
            have hl : idx % 25 = idx - 50 := by omega
            simp only [h50, h75, hb, hl, ↓reduceIte, show (2049 : Nat) / 128 = 16 by decide,
              show 2048 + 1 = 2049 by decide, m2B_mul, mul_assoc]
          · by_cases h100 : idx < 100
            · have hb : idx / 25 - 1 = 2 := by omega
              have hl : idx % 25 = idx - 75 := by omega
              simp only [h50, h75, h100, hb, hl, ↓reduceIte, show (2050 : Nat) / 128 = 16 by decide,
                show 2048 + 2 = 2050 by decide, m2B_mul, mul_assoc]
            · have hb : idx / 25 - 1 = 3 := by omega
              have hl : idx % 25 = idx - 100 := by omega
              simp only [h50, h75, h100, hb, hl, ↓reduceIte, show (2051 : Nat) / 128 = 16 by decide,
                show 2048 + 3 = 2051 by decide, m2B_mul, mul_assoc]
    · by_cases h193 : idx < 193
      · have hp4 : (idx - 125) / 17 < 4 := by omega
        have hl17 : (idx - 125) % 17 < 17 := by omega
        have hpos : 25 * ((idx - 125) / 17 + 1) + (idx - 125) % 17 < 125 := by omega
        have hdiv : (25 * ((idx - 125) / 17 + 1) + (idx - 125) % 17) / 25 = (idx - 125) / 17 + 1 := by omega
        have hmod : (25 * ((idx - 125) / 17 + 1) + (idx - 125) % 17) % 25 = (idx - 125) % 17 := by omega
        have hne0 : (idx - 125) / 17 + 1 ≠ 0 := by omega
        have hsub1 : (idx - 125) / 17 + 1 - 1 = (idx - 125) / 17 := by omega
        have hdiv128 : (2048 + (idx - 125) / 17) / 128 = 16 := by omega
        simp only [h125, h193, show ¬ idx < 25 by omega, show ¬ idx < 50 by omega,
          show ¬ idx < 75 by omega, show ¬ idx < 100 by omega, ↓reduceIte,
          Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hpos, Option.getD_some,
          hdiv, hmod, hne0, hsub1, sumRangeFE2_eq]
        rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk32 : k < 32 := mem_range.mp hk
        have hd1 : (32 * ((idx - 125) / 17) + k) / 32 = (idx - 125) / 17 := by omega
        have hm1 : (32 * ((idx - 125) / 17) + k) % 32 = k := by omega
        have hd2 : (32 * ((idx - 125) % 17) + k) / 32 = (idx - 125) % 17 := by omega
        have hm2 : (32 * ((idx - 125) % 17) + k) % 32 = k := by omega
        simp only [hd1, hm1, hd2, hm2, hk32, ↓reduceDIte, padWords_eq, hdiv128,
          m2B_mul, mul_assoc]
      · simp only [h125, h193, ↓reduceIte]
  exact Prod.ext (hbuild false) (hbuild true)

private structure TurboBank2L where
  botW : Array DyadicWeights2L
  topW : Array DyadicWeights2L
  carry : Array CarryRow2L
  tailL : Array GatherFactor
  tailR : Array GatherFactor
  carryConstL : Array GatherFactor
  carryConstR : Array GatherFactor
  hbot : botW.size = 32
  htop : topW.size = 32
  hcar : carry.size = 32

private def makeTurboBank2L (t : Tables.Ready) : TurboBank2L :=
  let col1L := col1TransGF t false
  let col1R := col1TransGF t true
  let tp := fastTailPair2L t col1L col1R
  let cp := fastCarryConstPair2L t col1L col1R
  ⟨Array.ofFn fun k : Fin 32 =>
      mkDyadicWeights2L ((t.rows[k.val]'(by rw [t.size]; exact k.isLt)).2.bottom.point.drop 7),
    Array.ofFn fun k : Fin 32 =>
      mkDyadicWeights2L ((t.rows[k.val]'(by rw [t.size]; exact k.isLt)).2.top.point.drop 7),
    Array.ofFn fun k : Fin 32 =>
      fromEndpoint2L (t.rows[k.val]'(by rw [t.size]; exact k.isLt)).2.bottom,
    tp.1, tp.2, cp.1, cp.2,
    Array.size_ofFn .., Array.size_ofFn .., Array.size_ofFn ..⟩

private def runPair2L (r : Packed674.Compact.Result) (t : Tables.Ready) (tb : TurboBank2L)
    (scCache : ScalarCache2L) (ry0 ry1 ry2 : Pages)
    (d0 : FE2) (base6 : List FE2) (p0 p1 : Pages) (lsArr : Array FE2) (vals : Array FE2) : FE2 :=
  let l0 := d0 :: (base6 ++ [0])
  let l1 := d0 :: (base6 ++ [1])
  let ctx0 : DotContext := ⟨(eqTable l0.tail).read, p0⟩
  let ctx1 : DotContext := ⟨(eqTable l1.tail).read, p1⟩
  let pads0 := (padRows ctx0).read
  let pads1 := (padRows ctx1).read
  let d0s := Carry.shared ctx0
  let d1s := Carry.shared ctx1
  let sigPages := carrySigPages2L ctx0 ctx1
  let v20Pages := Array.ofFn fun idx : Fin 25 => ctx0.page (2519 + 20 * idx.val)
  let ctx0Low19GF := prepareGather 32 fun i => if i < 31 then ctx0.low (19 + i) else 0
  let sigB3 := (eqTable (base6.drop 3)).read
  let sigB3GF := prepareGather 8 sigB3
  let sigB3_7 := sigB3 7
  let digit4 := prepareGather 16 (eqTable (base6.take 4)).read
  let w4 := prepareGather 4 (eqTable (base6.drop 4)).read
  let lsGF := prepareGather 31 fun i => lsArr.getD i 0
  let lsDiff2GF := prepareGather 31 fun i => lsArr.getD i 0 + lsArr.getD ((i + 2) % 31) 0
  let valsT := valsTriples2L vals
  let p1TailGF := prepareGather 152 fun l => if l < 150 then p1 (20 * l + 19) else 0
  let carryConstPages := carryConstPages2L ctx0 ctx1 pads0 pads1
  let a := eqAtFB (l0.take 1) 0
  let b := eqAtFB (l0.take 1) 1
  let c1_127 := ctx1.low 127
  let tailTotal := if c1_127 == 0 then 0 else
    m2B c1_127 (m2B a (dotGFArr4 tb.tailL p1TailGF 0 0 38) + m2B b (dotGFArr4 tb.tailR p1TailGF 0 0 38))
  let carryConstTotal :=
    m2B a (dotGFArr4 tb.carryConstL carryConstPages 0 0 49) +
    m2B b (dotGFArr4 tb.carryConstR carryConstPages 0 0 49)
  (sumRangeFE2 32 fun k =>
    if hk : k < 32 then
      let term := t.rows[k]'(by rw [t.size]; exact hk)
      let x := term.2
      let wb := tb.botW[k]'(by rw [tb.hbot]; exact hk)
      let wt := tb.topW[k]'(by rw [tb.htop]; exact hk)
      let cr := tb.carry[k]'(by rw [tb.hcar]; exact hk)
      let plane0 := m2B (m2B (digitPair 8 x.planePoint l0) x.fixed) (dotGFArr4 x.weights d0s.plane 0 0 16)
      let plane1 := m2B (m2B (digitPair 8 x.planePoint l1) x.fixed) (dotGFArr4 x.weights d1s.plane 0 0 16)
      let mb := mod31DyadicBot wb lsArr lsGF lsDiff2GF
      let mt := mod31DyadicTop wt lsArr lsGF lsDiff2GF
      let dsBot := dTriplesFlat2L mb.e0 mb.e1 mb.e2 cr.r6
      let dsTop := dTriplesFlat2L mt.e0 mt.e1 mt.e2 (x.top.point.getD 6 0)
      let p6 := Carry.pair 6 cr.r6List base6
      let inVar := carryVar2L ctx0 ctx1 sigPages v20Pages ctx0Low19GF sigB3GF sigB3_7
        d0s d1s digit4 w4 base6 cr p6.2 mb.e0 mb.q1a vals
      let bot := lanesNoTail2L x.cols.1 a b p6.1 dsBot valsT (some inVar)
      let top := lanesNoTail2L x.cols.2 a b (digitPair 6 x.top.point base6) dsTop valsT none
      term.1 * (bot + m2B x.a top + m2B x.c (plane0 + plane1))
    else 0) +
    tailTotal + carryConstTotal +
    fastScalarPair2L scCache r.wire ry0 ry1 ry2 ctx0 ctx1 l0 l1 lsArr vals

private def refPages2L (r : Packed674.Compact.Result) (cols : LaneColumns)
    (lo : List FE2) (p : Array FE2) : FE2 :=
  let ctx : DotContext := ⟨(eqTable lo.tail).read, fun j => p.getD (j % 8192) 0⟩
  let rows := (prepPages ctx).rows
  let pads := (padRows ctx).read
  let d := Carry.shared ctx
  let g := Tables.compact ctx
  (∑ k : Fin 32,
    r.state.weights k * (
      Tables.lanes (cols k).1 lo (stateGather (coeffRow r.sp.1 k) lo.tail ctx rows)
        (some ((Carry.build d (coeffRow r.sp.1 k) lo.tail ctx g.digits).get g pads)) +
      invFrobFE2 k.val r.μ * Tables.lanes (cols k).2 lo (stateGather (coeffRow r.sp.2 k) lo.tail ctx rows) none +
      invFrobFE2 k.val (r.μ * r.μ) * planePages r.wire.ry k ctx.page lo)) +
    Tables.scalar r.wire ctx lo

private theorem refPages2L_eq (r : Packed674.Compact.Result) (cols : LaneColumns)
    (hc : laneView cols = bank r.sp) (lo : List FE2) (p : Array FE2) :
    refPages2L r cols lo p = applyPages2L r lo p := by
  let ctx : DotContext := ⟨(eqTable lo.tail).read, fun j => p.getD (j % 8192) 0⟩
  have hl : ctx.low = eqAtFB lo.tail := by simp [ctx, eqTable_eq, cacheEq_eq]
  have he (col : LaneRow) (top : Bool) (c : KClaimF) (k : Fin 32) :
      Tables.lanes col lo (stateGather (coeffRow c k) lo.tail ctx (prepPages ctx).rows)
        (if top then none else some ((Carry.build (Carry.shared ctx) (coeffRow c k) lo.tail ctx (Tables.compact ctx).digits).get (Tables.compact ctx) (padRows ctx).read)) =
      physicalPages col.read top c k (prepPages ctx) lo := by
    have hi : inputPages (coeffRow c k) (Tables.compact ctx) = inputPages (coeffRow c k) (prepPages ctx) := rfl
    cases top <;> simp only [Tables.input_eq _ _ _ hl, hi,
      Packed674.Unified.Terminal.Grid.Tables.lanes_eq, physicalPages, scaleRuns] <;> rfl
  unfold refPages2L
  dsimp only
  rw [Tables.scalar_eq _ ctx lo hl]
  simp only [applyPages2L, Packed674.Compact.weighted, Array.getElem_ofFn, ← hc, partPages, laneView]
  simp only [ctx, eqTable_eq] at he ⊢
  have hbot (k : Fin 32) := he (cols k).1 false r.sp.1 k
  have htop (k : Fin 32) := he (cols k).2 true r.sp.2 k
  simp only [Bool.false_eq_true, ↓reduceIte] at hbot htop
  simp only [hbot, htop]
  rfl

private theorem coeffRow_len (c : KClaimF) (k : Fin 32) :
    (coeffRow c k).length = min 12 c.point.length := by
  simp [coeffRow]

private theorem lowPoint2L_map_eq (odd : Bool) (ws : List FE2) (k : Nat) :
    (lowPoint2L odd ws).map (twist k) =
      twist k dualCoordinates.1 :: ((dualCoordinates.2.1 :: ws.drop 5).map (twist k) ++ [if odd then 1 else 0]) := by
  unfold lowPoint2L
  cases odd <;> simp [twist_zero, twist_one]

private theorem turbo_bot_get (t : Tables.Ready) (i : Fin 32) :
    (makeTurboBank2L t).botW[i.val]'(by rw [(makeTurboBank2L t).hbot]; exact i.isLt) =
      mkDyadicWeights2L ((t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.bottom.point.drop 7) := Array.getElem_ofFn ..

private theorem turbo_top_get (t : Tables.Ready) (i : Fin 32) :
    (makeTurboBank2L t).topW[i.val]'(by rw [(makeTurboBank2L t).htop]; exact i.isLt) =
      mkDyadicWeights2L ((t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.top.point.drop 7) := Array.getElem_ofFn ..

private theorem turbo_tailL (t : Tables.Ready) :
    (makeTurboBank2L t).tailL = prepareGather 152 (tailCoeff2L t false) := by
  dsimp only [makeTurboBank2L]; rw [fastTailPair2L_eq]

private theorem turbo_tailR (t : Tables.Ready) :
    (makeTurboBank2L t).tailR = prepareGather 152 (tailCoeff2L t true) := by
  dsimp only [makeTurboBank2L]; rw [fastTailPair2L_eq]

private theorem turbo_carryConstL (t : Tables.Ready) :
    (makeTurboBank2L t).carryConstL = prepareGather 196 (carryConstCoeff2L t false) := by
  dsimp only [makeTurboBank2L]; rw [fastCarryConstPair2L_eq]

private theorem turbo_carryConstR (t : Tables.Ready) :
    (makeTurboBank2L t).carryConstR = prepareGather 196 (carryConstCoeff2L t true) := by
  dsimp only [makeTurboBank2L]; rw [fastCarryConstPair2L_eq]

private theorem turbo_car_get (t : Tables.Ready) (i : Fin 32) :
    (makeTurboBank2L t).carry[i.val]'(by rw [(makeTurboBank2L t).hcar]; exact i.isLt) =
      fromEndpoint2L (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.bottom := Array.getElem_ofFn ..

private theorem ready_build_get (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (w : Fin 32 → FE2) (cols : LaneColumns) (i : Fin 32) :
    (Tables.build sp o μ w cols).rows[i.val]'(by rw [(Tables.build sp o μ w cols).size]; exact i.isLt) =
      (w i, Tables.makePart cols sp o μ i) := Array.getElem_ofFn ..

private theorem tailTotal_eq (t : Tables.Ready) (a b c1_127 : FE2) (p1 : Pages) :
    let p1TailGF := prepareGather 152 fun l => if l < 150 then p1 (20 * l + 19) else 0
    (if c1_127 == 0 then 0 else
      m2B c1_127 (m2B a (dotGFArr4 (prepareGather 152 (tailCoeff2L t false)) p1TailGF 0 0 38) +
                  m2B b (dotGFArr4 (prepareGather 152 (tailCoeff2L t true)) p1TailGF 0 0 38))) =
    ∑ i : Fin 32,
      let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
      let x := term.2
      term.1 * (
        m2B (repeated x.bottom.point) c1_127 * ∑ l ∈ range 125,
          x.cols.1.seg.getD (l / 25 + 1) 0 * (a * x.cols.1.left.getD (l % 25) 0 + b * x.cols.1.right.getD (l % 25) 0) *
            p1 (20 * l + 19) +
        x.a * (m2B (repeated x.top.point) c1_127 * ∑ l ∈ range 150,
          x.cols.2.seg.getD (l / 25) 0 * (a * x.cols.2.left.getD (l % 25) 0 + b * x.cols.2.right.getD (l % 25) 0) *
            p1 (20 * l + 19))) := by
  dsimp only
  by_cases hc : c1_127 = 0
  · simp only [hc, beq_self_eq_true, ↓reduceIte, m2B_mul, mul_zero, zero_mul, add_zero]
    symm; exact sum_eq_zero fun _ _ => rfl
  · have hbne : (c1_127 == 0) = false := beq_false_of_ne hc
    simp only [hbne, Bool.false_eq_true, ↓reduceIte]
    rw [dotGFArr4_eq, dotGFArr4_eq, show (4 : Nat) * 38 = 152 by decide,
      gather_sum _ _ _ _ _ _ _ (by decide) (by decide), gather_sum _ _ _ _ _ _ _ (by decide) (by decide)]
    simp only [Nat.zero_add, m2B_mul]
    rw [show (152 : Nat) = 150 + 2 by decide, sum_range_add, sum_range_add]
    have hz (isR : Bool) : ∑ x ∈ range 2, tailCoeff2L t isR (150 + x) *
        (if 150 + x < 150 then p1 (20 * (150 + x) + 19) else 0) = 0 :=
      sum_eq_zero fun x _ => by simp [show ¬ 150 + x < 150 by omega]
    rw [hz false, hz true, add_zero, add_zero, mul_sum, mul_sum, ← Finset.sum_add_distrib, mul_sum]
    have hsplit : ∀ l ∈ range 150,
        c1_127 * (a * (tailCoeff2L t false l * (if l < 150 then p1 (20 * l + 19) else 0)) +
                  b * (tailCoeff2L t true l * (if l < 150 then p1 (20 * l + 19) else 0))) =
        ∑ i : Fin 32,
          let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
          let x := term.2
          (if l < 125 then term.1 * ((repeated x.bottom.point * c1_127) *
            (x.cols.1.seg.getD (l / 25 + 1) 0 * (a * x.cols.1.left.getD (l % 25) 0 + b * x.cols.1.right.getD (l % 25) 0) *
              p1 (20 * l + 19))) else 0) +
          term.1 * (x.a * ((repeated x.top.point * c1_127) *
            (x.cols.2.seg.getD (l / 25) 0 * (a * x.cols.2.left.getD (l % 25) 0 + b * x.cols.2.right.getD (l % 25) 0) *
              p1 (20 * l + 19)))) := by
      intro l hl
      have hl' := mem_range.mp hl
      simp only [tailCoeff2L, hl', ↓reduceIte, Bool.false_eq_true, sumRangeFE2_eq,
        ← Fin.sum_univ_eq_sum_range, Fin.is_lt, dite_true, sum_mul, mul_sum, ← Finset.sum_add_distrib, m2B_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases h125 : l < 125
      · have h5 : l / 25 < 5 := by omega
        simp only [h125, h5, ↓reduceIte]; ring
      · have h5 : ¬ l / 25 < 5 := by omega
        simp only [h125, h5, ↓reduceIte]; ring
    rw [sum_congr rfl hsplit, Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib, show (150 : Nat) = 125 + 25 by decide, sum_range_add]
    have hdead : ∑ x ∈ range 25,
        (if 125 + x < 125 then
          (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).1 *
          ((repeated (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.bottom.point * c1_127) *
          ((t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.seg.getD ((125 + x) / 25 + 1) 0 *
          (a * (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.left.getD ((125 + x) % 25) 0 +
           b * (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.right.getD ((125 + x) % 25) 0) *
          p1 (20 * (125 + x) + 19)))
        else 0) = 0 := sum_eq_zero fun x _ => by simp [show ¬ 125 + x < 125 by omega]
    rw [hdead, add_zero, ← show (150 : Nat) = 125 + 25 by decide]
    have hbot : ∑ l ∈ range 125,
        (if l < 125 then
          (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).1 *
          ((repeated (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.bottom.point * c1_127) *
          ((t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.seg.getD (l / 25 + 1) 0 *
          (a * (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.left.getD (l % 25) 0 +
           b * (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.right.getD (l % 25) 0) *
          p1 (20 * l + 19)))
        else 0) =
        (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).1 *
        ((repeated (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.bottom.point * c1_127) *
        ∑ l ∈ range 125,
          (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.seg.getD (l / 25 + 1) 0 *
          (a * (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.left.getD (l % 25) 0 +
           b * (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.right.getD (l % 25) 0) *
          p1 (20 * l + 19)) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun l hl => by simp [mem_range.mp hl]
    rw [hbot, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_add]

private theorem carryConst_alg (cA cB s0 w0 cL cR pg : FE2) :
    cA * (s0 * (w0 * cL) * pg) + cB * (s0 * (w0 * cR) * pg) =
    s0 * ((cA * cL + cB * cR) * (w0 * pg)) := by ring

private theorem carryConst_piece (t : Tables.Ready) (a b : FE2)
    (off : Nat) (wF : Tables.Endpoint → FE2) (pgF : Nat → FE2)
    (hspec : ∀ l < 25,
      a * (carryConstCoeff2L t false (off + l) * pgF l) +
      b * (carryConstCoeff2L t true (off + l) * pgF l) =
      ∑ i : Fin 32,
        let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
        let x := term.2
        (term.1 * x.cols.1.seg.getD 0 0) *
          ((a * x.cols.1.left.getD l 0 + b * x.cols.1.right.getD l 0) * (wF x.bottom * pgF l))) :
    ∑ l ∈ range 25,
      (a * (carryConstCoeff2L t false (off + l) * pgF l) +
       b * (carryConstCoeff2L t true (off + l) * pgF l)) =
    ∑ i : Fin 32,
      let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
      let x := term.2
      term.1 * (x.cols.1.seg.getD 0 0 *
        ∑ l ∈ range 25, (a * x.cols.1.left.getD l 0 + b * x.cols.1.right.getD l 0) * (wF x.bottom * pgF l)) := by
  rw [sum_congr rfl (fun l hl => hspec l (mem_range.mp hl)), Finset.sum_comm]
  refine sum_congr rfl fun i _ => by dsimp only; rw [← mul_sum, mul_assoc]

private theorem carryConst_s0 (t : Tables.Ready) (a b : FE2)
    (ctx0 ctx1 : DotContext) (pads0 pads1 : Nat → Nat → FE2) :
    ∑ l ∈ range 25,
      (a * (carryConstCoeff2L t false l * carryConstPgFn2L ctx0 ctx1 pads0 pads1 l) +
       b * (carryConstCoeff2L t true l * carryConstPgFn2L ctx0 ctx1 pads0 pads1 l)) =
    ∑ i : Fin 32,
      let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
      let x := term.2
      term.1 * (x.cols.1.seg.getD 0 0 *
        ∑ l ∈ range 25, (a * x.cols.1.left.getD l 0 + b * x.cols.1.right.getD l 0) *
          ((-(x.bottom.digit 0 * x.bottom.page (0 / 128))) * (ctx1.low (yAddr 0 l - 1) * ctx1.page ((yAddr 0 l - 1) / 128)))) := by
  have h1 := carryConst_piece t a b 0 (fun e => -(e.digit 0 * e.page (0 / 128)))
    (fun l => ctx1.low (yAddr 0 l - 1) * ctx1.page ((yAddr 0 l - 1) / 128)) fun l hl => by
      simp only [Nat.zero_add, carryConstCoeff2L, show l < 193 by omega, hl, ↓reduceIte, Bool.false_eq_true,
        sumRangeFE2_eq, ← Fin.sum_univ_eq_sum_range, Fin.is_lt, dite_true, sum_mul, mul_sum,
        ← Finset.sum_add_distrib, m2B_mul]
      exact sum_congr rfl fun i _ => carryConst_alg _ _ _ _ _ _ _
  refine (sum_congr rfl fun l hl => ?_).trans h1
  simp only [carryConstPgFn2L, mem_range.mp hl, ↓reduceIte, Nat.zero_add, m2B_mul]

private theorem carryConst_s1 (t : Tables.Ready) (a b : FE2)
    (ctx0 ctx1 : DotContext) (pads0 pads1 : Nat → Nat → FE2) :
    ∑ l ∈ range 25,
      (a * (carryConstCoeff2L t false (25 + l) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + l)) +
       b * (carryConstCoeff2L t true (25 + l) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + l))) =
    ∑ i : Fin 32,
      let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
      let x := term.2
      term.1 * (x.cols.1.seg.getD 0 0 *
        ∑ l ∈ range 25, (a * x.cols.1.left.getD l 0 + b * x.cols.1.right.getD l 0) *
          ((x.bottom.digit 2048 * x.bottom.page (2048 / 128)) * (ctx1.low 127 * ctx1.page ((yAddr 0 l - 1) / 128 + 16)))) := by
  have h1 := carryConst_piece t a b 25 (fun e => e.digit 2048 * e.page (2048 / 128))
    (fun l => ctx1.low 127 * ctx1.page ((yAddr 0 l - 1) / 128 + 16)) fun l hl => by
      simp only [carryConstCoeff2L, show 25 + l < 193 by omega, show ¬ 25 + l < 25 by omega,
        show 25 + l < 50 by omega, show 25 + l - 25 = l by omega, ↓reduceIte, Bool.false_eq_true,
        sumRangeFE2_eq, ← Fin.sum_univ_eq_sum_range, Fin.is_lt, dite_true, sum_mul, mul_sum,
        ← Finset.sum_add_distrib, m2B_mul]
      exact sum_congr rfl fun i _ => carryConst_alg _ _ _ _ _ _ _
  refine (sum_congr rfl fun l hl => ?_).trans h1
  have hl' := mem_range.mp hl
  simp only [carryConstPgFn2L, show ¬ 25 + l < 25 by omega, show 25 + l < 50 by omega,
    show 25 + l - 25 = l by omega, ↓reduceIte, m2B_mul]

private theorem carryConst_s2 (t : Tables.Ready) (a b : FE2)
    (ctx0 ctx1 : DotContext) (pads0 pads1 : Nat → Nat → FE2) :
    ∑ l ∈ range 25,
      (a * (carryConstCoeff2L t false (25 + 25 + l) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + l)) +
       b * (carryConstCoeff2L t true (25 + 25 + l) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + l))) =
    ∑ i : Fin 32,
      let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
      let x := term.2
      term.1 * (x.cols.1.seg.getD 0 0 *
        ∑ l ∈ range 25, (a * x.cols.1.left.getD l 0 + b * x.cols.1.right.getD l 0) *
          ((x.bottom.digit 2049 * x.bottom.page (2049 / 128)) * (ctx0.low 0 * ctx0.page ((yAddr 0 l - 1) / 128 + 17)))) := by
  have h1 := carryConst_piece t a b 50 (fun e => e.digit 2049 * e.page (2049 / 128))
    (fun l => ctx0.low 0 * ctx0.page ((yAddr 0 l - 1) / 128 + 17)) fun l hl => by
      simp only [carryConstCoeff2L, show 50 + l < 193 by omega, show ¬ 50 + l < 25 by omega,
        show ¬ 50 + l < 50 by omega, show 50 + l < 75 by omega, show 50 + l - 50 = l by omega,
        ↓reduceIte, Bool.false_eq_true, sumRangeFE2_eq, ← Fin.sum_univ_eq_sum_range, Fin.is_lt,
        dite_true, sum_mul, mul_sum, ← Finset.sum_add_distrib, m2B_mul]
      exact sum_congr rfl fun i _ => carryConst_alg _ _ _ _ _ _ _
  refine (sum_congr rfl fun l hl => ?_).trans h1
  have hl' := mem_range.mp hl
  simp only [carryConstPgFn2L, show ¬ 25 + 25 + l < 25 by omega, show ¬ 25 + 25 + l < 50 by omega,
    show 25 + 25 + l < 75 by omega, show 25 + 25 + l - 50 = l by omega,
    show 25 + 25 + l = 50 + l by omega, ↓reduceIte, m2B_mul]

private theorem carryConst_s3 (t : Tables.Ready) (a b : FE2)
    (ctx0 ctx1 : DotContext) (pads0 pads1 : Nat → Nat → FE2) :
    ∑ l ∈ range 25,
      (a * (carryConstCoeff2L t false (25 + 25 + 25 + l) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + 25 + l)) +
       b * (carryConstCoeff2L t true (25 + 25 + 25 + l) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + 25 + l))) =
    ∑ i : Fin 32,
      let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
      let x := term.2
      term.1 * (x.cols.1.seg.getD 0 0 *
        ∑ l ∈ range 25, (a * x.cols.1.left.getD l 0 + b * x.cols.1.right.getD l 0) *
          ((x.bottom.digit 2050 * x.bottom.page (2050 / 128)) * (ctx0.low 1 * ctx0.page ((yAddr 0 l - 1) / 128 + 17)))) := by
  have h1 := carryConst_piece t a b 75 (fun e => e.digit 2050 * e.page (2050 / 128))
    (fun l => ctx0.low 1 * ctx0.page ((yAddr 0 l - 1) / 128 + 17)) fun l hl => by
      simp only [carryConstCoeff2L, show 75 + l < 193 by omega, show ¬ 75 + l < 25 by omega,
        show ¬ 75 + l < 50 by omega, show ¬ 75 + l < 75 by omega, show 75 + l < 100 by omega,
        show 75 + l - 75 = l by omega, ↓reduceIte, Bool.false_eq_true, sumRangeFE2_eq,
        ← Fin.sum_univ_eq_sum_range, Fin.is_lt, dite_true, sum_mul, mul_sum,
        ← Finset.sum_add_distrib, m2B_mul]
      exact sum_congr rfl fun i _ => carryConst_alg _ _ _ _ _ _ _
  refine (sum_congr rfl fun l hl => ?_).trans h1
  have hl' := mem_range.mp hl
  simp only [carryConstPgFn2L, show ¬ 25 + 25 + 25 + l < 25 by omega, show ¬ 25 + 25 + 25 + l < 50 by omega,
    show ¬ 25 + 25 + 25 + l < 75 by omega, show 25 + 25 + 25 + l < 100 by omega,
    show 25 + 25 + 25 + l - 75 = l by omega, show 25 + 25 + 25 + l = 75 + l by omega, ↓reduceIte, m2B_mul]

private theorem carryConst_s4 (t : Tables.Ready) (a b : FE2)
    (ctx0 ctx1 : DotContext) (pads0 pads1 : Nat → Nat → FE2) :
    ∑ l ∈ range 25,
      (a * (carryConstCoeff2L t false (25 + 25 + 25 + 25 + l) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + 25 + 25 + l)) +
       b * (carryConstCoeff2L t true (25 + 25 + 25 + 25 + l) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + 25 + 25 + l))) =
    ∑ i : Fin 32,
      let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
      let x := term.2
      term.1 * (x.cols.1.seg.getD 0 0 *
        ∑ l ∈ range 25, (a * x.cols.1.left.getD l 0 + b * x.cols.1.right.getD l 0) *
          ((x.bottom.digit 2051 * x.bottom.page (2051 / 128)) * (ctx0.low 2 * ctx0.page ((yAddr 0 l - 1) / 128 + 17)))) := by
  have h1 := carryConst_piece t a b 100 (fun e => e.digit 2051 * e.page (2051 / 128))
    (fun l => ctx0.low 2 * ctx0.page ((yAddr 0 l - 1) / 128 + 17)) fun l hl => by
      simp only [carryConstCoeff2L, show 100 + l < 193 by omega, show ¬ 100 + l < 25 by omega,
        show ¬ 100 + l < 50 by omega, show ¬ 100 + l < 75 by omega, show ¬ 100 + l < 100 by omega,
        show 100 + l < 125 by omega, show 100 + l - 100 = l by omega, ↓reduceIte, Bool.false_eq_true,
        sumRangeFE2_eq, ← Fin.sum_univ_eq_sum_range, Fin.is_lt, dite_true, sum_mul, mul_sum,
        ← Finset.sum_add_distrib, m2B_mul]
      exact sum_congr rfl fun i _ => carryConst_alg _ _ _ _ _ _ _
  refine (sum_congr rfl fun l hl => ?_).trans h1
  have hl' := mem_range.mp hl
  simp only [carryConstPgFn2L, show ¬ 25 + 25 + 25 + 25 + l < 25 by omega, show ¬ 25 + 25 + 25 + 25 + l < 50 by omega,
    show ¬ 25 + 25 + 25 + 25 + l < 75 by omega, show ¬ 25 + 25 + 25 + 25 + l < 100 by omega,
    show 25 + 25 + 25 + 25 + l < 125 by omega, show 25 + 25 + 25 + 25 + l - 100 = l by omega,
    show 25 + 25 + 25 + 25 + l = 100 + l by omega, ↓reduceIte, m2B_mul]

private theorem carryConst_s5 (t : Tables.Ready) (a b : FE2)
    (ctx0 ctx1 : DotContext) (pads0 pads1 : Nat → Nat → FE2) :
    ∑ u ∈ range 68,
      (a * (carryConstCoeff2L t false (25 + 25 + 25 + 25 + 25 + u) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + 25 + 25 + 25 + u)) +
       b * (carryConstCoeff2L t true (25 + 25 + 25 + 25 + 25 + u) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + 25 + 25 + 25 + u))) =
    ∑ i : Fin 32,
      let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
      let x := term.2
      term.1 * (x.cols.1.seg.getD 0 0 *
        ∑ l ∈ range 25, (a * x.cols.1.left.getD l 0 + b * x.cols.1.right.getD l 0) *
          (if l < 17 then ∑ p ∈ range 4,
            (x.bottom.digit (2048 + p) * x.bottom.page ((2048 + p) / 128)) * (pads0 l p + pads1 l p) else 0)) := by
  have h68_split (f : Nat → Nat → FE2) :
      ∑ u ∈ range 68, f (u / 17) (u % 17) = ∑ l ∈ range 17, ∑ p ∈ range 4, f p l := by
    rw [show (68 : Nat) = ((17 + 17) + 17) + 17 by decide, sum_range_add, sum_range_add, sum_range_add,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.mp hl
    simp only [sum_range_succ, range_zero, sum_empty, zero_add,
      Nat.div_eq_of_lt hl', Nat.mod_eq_of_lt hl',
      show (17 + l) / 17 = 1 by omega, show (17 + l) % 17 = l by omega,
      show (17 + 17 + l) / 17 = 2 by omega, show (17 + 17 + l) % 17 = l by omega,
      show (17 + 17 + 17 + l) / 17 = 3 by omega, show (17 + 17 + 17 + l) % 17 = l by omega]
  have hstep (u : Nat) (hu : u < 68) :
      a * (carryConstCoeff2L t false (25 + 25 + 25 + 25 + 25 + u) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + 25 + 25 + 25 + u)) +
      b * (carryConstCoeff2L t true (25 + 25 + 25 + 25 + 25 + u) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + 25 + 25 + 25 + u)) =
      ∑ i : Fin 32,
        let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
        let x := term.2
        (term.1 * x.cols.1.seg.getD 0 0) *
          ((a * x.cols.1.left.getD (u % 17) 0 + b * x.cols.1.right.getD (u % 17) 0) *
            ((x.bottom.digit (2048 + u / 17) * x.bottom.page ((2048 + u / 17) / 128)) *
              (pads0 (u % 17) (u / 17) + pads1 (u % 17) (u / 17)))) := by
    simp only [carryConstPgFn2L, carryConstCoeff2L, padWords_eq,
      show ¬ 25 + 25 + 25 + 25 + 25 + u < 25 by omega, show ¬ 25 + 25 + 25 + 25 + 25 + u < 50 by omega,
      show ¬ 25 + 25 + 25 + 25 + 25 + u < 75 by omega, show ¬ 25 + 25 + 25 + 25 + 25 + u < 100 by omega,
      show ¬ 25 + 25 + 25 + 25 + 25 + u < 125 by omega, show 25 + 25 + 25 + 25 + 25 + u < 193 by omega,
      show 25 + 25 + 25 + 25 + 25 + u - 125 = u by omega, ↓reduceIte, Bool.false_eq_true,
      sumRangeFE2_eq, ← Fin.sum_univ_eq_sum_range, Fin.is_lt, dite_true, sum_mul, mul_sum,
      ← Finset.sum_add_distrib, m2B_mul]
    exact sum_congr rfl fun i _ => carryConst_alg _ _ _ _ _ _ _
  rw [sum_congr rfl (fun u hu => hstep u (mem_range.mp hu)), Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← mul_sum, mul_assoc]
  refine congrArg ((t.rows[i.val]'(by rw [t.size]; exact i.isLt)).1 * ·)
    (congrArg ((t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.seg.getD 0 0 * ·) ?_)
  rw [h68_split (fun p l => (a * (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.left.getD l 0 +
        b * (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.right.getD l 0) *
      (((t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.bottom.digit (2048 + p) *
        (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.bottom.page ((2048 + p) / 128)) *
        (pads0 l p + pads1 l p)))]
  rw [show (25 : Nat) = 17 + 8 by decide, sum_range_add]
  have hdead8 : ∑ u ∈ range 8,
      (a * (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.left.getD (17 + u) 0 +
       b * (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.cols.1.right.getD (17 + u) 0) *
      (if 17 + u < 17 then ∑ p ∈ range 4,
        ((t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.bottom.digit (2048 + p) *
         (t.rows[i.val]'(by rw [t.size]; exact i.isLt)).2.bottom.page ((2048 + p) / 128)) *
        (pads0 (17 + u) p + pads1 (17 + u) p) else 0) = 0 :=
    sum_eq_zero fun u _ => by simp [show ¬ 17 + u < 17 by omega]
  rw [hdead8, add_zero]
  refine sum_congr rfl fun l hl => by simp only [mem_range.mp hl, ↓reduceIte, mul_sum]

private theorem carryConstTotal_eq (t : Tables.Ready) (a b : FE2)
    (ctx0 ctx1 : DotContext) (pads0 pads1 : Nat → Nat → FE2) :
    m2B a (dotGFArr4 (prepareGather 196 (carryConstCoeff2L t false)) (carryConstPages2L ctx0 ctx1 pads0 pads1) 0 0 49) +
    m2B b (dotGFArr4 (prepareGather 196 (carryConstCoeff2L t true)) (carryConstPages2L ctx0 ctx1 pads0 pads1) 0 0 49) =
    ∑ i : Fin 32,
      let term := t.rows[i.val]'(by rw [t.size]; exact i.isLt)
      let x := term.2
      term.1 * (x.cols.1.seg.getD 0 0 *
        ∑ l ∈ range 25, (a * x.cols.1.left.getD l 0 + b * x.cols.1.right.getD l 0) *
          carryConstAt2L (fromEndpoint2L x.bottom) ctx0 ctx1 pads0 pads1 l) := by
  rw [dotGFArr4_eq, dotGFArr4_eq, show (4 : Nat) * 49 = 196 by decide, carryConstPages2L,
    gather_sum _ _ _ _ _ _ _ (by decide) (by decide), gather_sum _ _ _ _ _ _ _ (by decide) (by decide)]
  conv_lhs => simp only [Nat.zero_add, m2B_mul, mul_sum, ← Finset.sum_add_distrib]
  rw [show (196 : Nat) = ((((((25 + 25) + 25) + 25) + 25) + 68) + 3) by decide,
    sum_range_add, sum_range_add, sum_range_add, sum_range_add, sum_range_add, sum_range_add]
  have hdead3 : ∑ u ∈ range 3,
      (a * (carryConstCoeff2L t false (25 + 25 + 25 + 25 + 25 + 68 + u) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + 25 + 25 + 25 + 68 + u)) +
       b * (carryConstCoeff2L t true (25 + 25 + 25 + 25 + 25 + 68 + u) * carryConstPgFn2L ctx0 ctx1 pads0 pads1 (25 + 25 + 25 + 25 + 25 + 68 + u))) = 0 :=
    sum_eq_zero fun u _ => by
      simp only [carryConstPgFn2L, show ¬ 25 + 25 + 25 + 25 + 25 + 68 + u < 25 by omega,
        show ¬ 25 + 25 + 25 + 25 + 25 + 68 + u < 50 by omega,
        show ¬ 25 + 25 + 25 + 25 + 25 + 68 + u < 75 by omega,
        show ¬ 25 + 25 + 25 + 25 + 25 + 68 + u < 100 by omega,
        show ¬ 25 + 25 + 25 + 25 + 25 + 68 + u < 125 by omega,
        show ¬ 25 + 25 + 25 + 25 + 25 + 68 + u < 193 by omega, ↓reduceIte, mul_zero, add_zero]
  rw [hdead3, add_zero, carryConst_s0, carryConst_s1, carryConst_s2, carryConst_s3, carryConst_s4, carryConst_s5,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  have h6 (A B u0 u1 u2 u3 u4 u5 v : FE2) (h : u0 + u1 + u2 + u3 + u4 + u5 = v) :
      A * (B * u0) + A * (B * u1) + A * (B * u2) + A * (B * u3) + A * (B * u4) + A * (B * u5) =
      A * (B * v) := by rw [← h]; ring
  apply h6
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [carryConstAt2L, fromEndpoint2L_digit, fromEndpoint2L_page, fromEndpoint2L_pad,
    padWords_eq, sumRangeFE2_eq, m2B_mul]
  have hm6 (C x0 x1 x2 x3 x4 x5 : FE2) :
      C * x0 + C * x1 + C * x2 + C * x3 + C * x4 + C * x5 =
      C * (x0 + x1 + x2 + x3 + x4 + x5) := by ring
  exact hm6 _ _ _ _ _ _ _

private theorem lanes_some_add_const (col : LaneRow) (l0 : List FE2) (st f c : Pages) :
    Tables.lanes col l0 st (some f) +
      col.seg.getD 0 0 * ∑ l ∈ range 25,
        (eqAtFB (l0.take 1) 0 * col.left.getD l 0 + eqAtFB (l0.take 1) 1 * col.right.getD l 0) * c l =
    Tables.lanes col l0 st (some fun l => f l + c l) := by
  unfold Tables.lanes Packed674.Unified.Terminal.Grid.Tables.laneContract
  simp only [sumRangeFE2_eq, m2B_mul]
  rw [show (6 : Nat) = 1 + 5 by decide, sum_range_add, sum_range_add, sum_range_one, sum_range_one]
  simp only [Nat.mul_zero, Nat.add_zero]
  have hrest : ∑ x ∈ range 5, col.seg.getD (1 + x) 0 *
      sumU (fun j => multiplyGatherFactors
        ((prepareGather 25 fun l => Packed674.Unified.Terminal.Grid.Tables.blend
          (decide (eqAtFB (l0.take 1) 0 = 1 + eqAtFB (l0.take 1) 1))
          (eqAtFB (l0.take 1) 0) (eqAtFB (l0.take 1) 1) (col.left.getD l 0) (col.right.getD l 0)).getD j gf0)
        (prepareGatherFactor (if j + 25 * (1 + x) < 25 then f (j + 25 * (1 + x)) else st (j + 25 * (1 + x) - 25)))) 0 25 =
      ∑ x ∈ range 5, col.seg.getD (1 + x) 0 *
      sumU (fun j => multiplyGatherFactors
        ((prepareGather 25 fun l => Packed674.Unified.Terminal.Grid.Tables.blend
          (decide (eqAtFB (l0.take 1) 0 = 1 + eqAtFB (l0.take 1) 1))
          (eqAtFB (l0.take 1) 0) (eqAtFB (l0.take 1) 1) (col.left.getD l 0) (col.right.getD l 0)).getD j gf0)
        (prepareGatherFactor (if j + 25 * (1 + x) < 25 then f (j + 25 * (1 + x)) + c (j + 25 * (1 + x)) else st (j + 25 * (1 + x) - 25)))) 0 25 := by
    refine sum_congr rfl fun x _ => congrArg (col.seg.getD (1 + x) 0 * ·) ?_
    rw [sumU_list_eq, sumU_list_eq]
    refine sum_congr rfl fun j _ => by simp [show ¬ j + 25 * (1 + x) < 25 by omega]
  rw [hrest]
  have hseg0 :
      col.seg.getD 0 0 * sumU (fun j => multiplyGatherFactors
        ((prepareGather 25 fun l => Packed674.Unified.Terminal.Grid.Tables.blend
          (decide (eqAtFB (l0.take 1) 0 = 1 + eqAtFB (l0.take 1) 1))
          (eqAtFB (l0.take 1) 0) (eqAtFB (l0.take 1) 1) (col.left.getD l 0) (col.right.getD l 0)).getD j gf0)
        (prepareGatherFactor (if j < 25 then f j else st (j - 25)))) 0 25 +
      col.seg.getD 0 0 * ∑ l ∈ range 25,
        (eqAtFB (l0.take 1) 0 * col.left.getD l 0 + eqAtFB (l0.take 1) 1 * col.right.getD l 0) * c l =
      col.seg.getD 0 0 * sumU (fun j => multiplyGatherFactors
        ((prepareGather 25 fun l => Packed674.Unified.Terminal.Grid.Tables.blend
          (decide (eqAtFB (l0.take 1) 0 = 1 + eqAtFB (l0.take 1) 1))
          (eqAtFB (l0.take 1) 0) (eqAtFB (l0.take 1) 1) (col.left.getD l 0) (col.right.getD l 0)).getD j gf0)
        (prepareGatherFactor (if j < 25 then f j + c j else st (j - 25)))) 0 25 := by
    rw [← mul_add, sumU_list_eq, sumU_list_eq, ← Finset.sum_add_distrib]
    refine congrArg (col.seg.getD 0 0 * ·) (sum_congr rfl fun j hj => ?_)
    have hj' := mem_range.mp hj
    rw [prepareGather_eq_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj',
      Option.getD_some, blend_ab_eq, multiplyGatherFactors_eq, multiplyGatherFactors_eq,
      fin_m2U_eq, fin_m2U_eq]
    simp only [hj', ↓reduceIte]; ring
  rw [← hseg0]; ring

private theorem runPair2L_build_eq (r : Packed674.Compact.Result) (cols : LaneColumns)
    (ws : List FE2) (poly : Array FE2) (k : Nat) (lsArr : Array FE2)
    (hb1 : r.sp.1.point.length = 15) (hb2 : r.sp.2.point.length = 15) (hws : ws.length = 10)
    (hls : ∀ s < 31, lsArr.getD s 0 = (eqTable ((ws.take 5).map (twist k))).read s) :
    let t := Tables.build r.sp r.wire r.μ r.state.weights cols
    let ry0 := (eqTable (r.wire.ry.take 7)).read
    let ry1 := (eqTable ((r.wire.ry.drop 7).take 7)).read
    let ry2 := (eqTable ((r.wire.ry.drop 7).drop 7)).read
    let scCache := makeScalarCache2L ry1 ry2 (2 ^ ((r.wire.ry.drop 7).take 7).length)
    let d0 := twist k dualCoordinates.1
    let base6 := (dualCoordinates.2.1 :: ws.drop 5).map (twist k)
    let p0 := fun j => (routedPages2L false ws poly k).getD (j % 8192) 0
    let p1 := fun j => (routedPages2L true ws poly k).getD (j % 8192) 0
    let vals := poly.map (twist k)
    runPair2L r t (makeTurboBank2L t) scCache ry0 ry1 ry2 d0 base6 p0 p1 lsArr vals =
      refPages2L r cols ((lowPoint2L false ws).map (twist k)) (routedPages2L false ws poly k) +
      refPages2L r cols ((lowPoint2L true ws).map (twist k)) (routedPages2L true ws poly k) := by
  dsimp only
  set d0 := twist k dualCoordinates.1
  set base6 := (dualCoordinates.2.1 :: ws.drop 5).map (twist k)
  have hbase6 : base6.length = 6 := by simp [base6, hws]
  have hl0_eq : (lowPoint2L false ws).map (twist k) = d0 :: (base6 ++ [0]) := by
    simpa [d0, base6] using lowPoint2L_map_eq false ws k
  have hl1_eq : (lowPoint2L true ws).map (twist k) = d0 :: (base6 ++ [1]) := by
    simpa [d0, base6] using lowPoint2L_map_eq true ws k
  rw [hl0_eq, hl1_eq]
  set l0 := d0 :: (base6 ++ [0])
  set l1 := d0 :: (base6 ++ [1])
  set p0a := routedPages2L false ws poly k
  set p1a := routedPages2L true ws poly k
  let ctx0 : DotContext := ⟨(eqTable l0.tail).read, fun j => p0a.getD (j % 8192) 0⟩
  let ctx1 : DotContext := ⟨(eqTable l1.tail).read, fun j => p1a.getD (j % 8192) 0⟩
  have hcl0 : ctx0.low = eqAtFB (base6 ++ [0]) := by simp [ctx0, l0, eqTable_eq, cacheEq_eq]
  have hcl1 : ctx1.low = eqAtFB (base6 ++ [1]) := by simp [ctx1, l1, eqTable_eq, cacheEq_eq]
  have hsc := fastScalarPair2L_eq ws poly k r.wire ctx0 ctx1 l0 l1 lsArr rfl hls
    (by simp [ctx0, p0a]) (by simp [ctx1, p1a])
  set t := Tables.build r.sp r.wire r.μ r.state.weights cols
  set a := eqAtFB (l0.take 1) 0
  set b := eqAtFB (l0.take 1) 1
  have htail := tailTotal_eq t a b (ctx1.low 127) ctx1.page
  have hcconst := carryConstTotal_eq t a b ctx0 ctx1 (padRows ctx0).read (padRows ctx1).read
  unfold runPair2L refPages2L
  rw [turbo_tailL, turbo_tailR, turbo_carryConstL, turbo_carryConstR]
  dsimp only
  rw [hsc, htail, hcconst]
  have hre3 (s1 s2 s3 c1 c2 d1 d2 : FE2) :
      s1 + s2 + s3 + (c1 + c2) = (d1 + c1) + (d2 + c2) ↔ s1 + s2 + s3 = d1 + d2 := by
    constructor <;> intro h
    · have h0 := congrArg (· + (c1 + c2)) h
      have hself := fe2_add_self (c1 + c2)
      calc s1 + s2 + s3 = (s1 + s2 + s3) + ((c1 + c2) + (c1 + c2)) := by rw [hself, add_zero]
        _ = (s1 + s2 + s3 + (c1 + c2)) + (c1 + c2) := by ring
        _ = ((d1 + c1) + (d2 + c2)) + (c1 + c2) := h0
        _ = (d1 + d2) + ((c1 + c2) + (c1 + c2)) := by ring
        _ = d1 + d2 := by rw [hself, add_zero]
    · rw [h]; ring
  rw [hre3, sumRangeFE2_eq, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [dite_eq_left i.isLt]
  have hr1 : 9 ≤ (coeffRow r.sp.1 i).length := by rw [coeffRow_len, hb1]; decide
  have hr2 : 9 ≤ (coeffRow r.sp.2 i).length := by rw [coeffRow_len, hb2]; decide
  have hp1_5 : ((coeffRow r.sp.1 i).drop 7).length = 5 := by simp [coeffRow_len, hb1]
  have hp2_5 : ((coeffRow r.sp.2 i).drop 7).length = 5 := by simp [coeffRow_len, hb2]
  let lsEvenRef := prepareGather 50 fun j => (eqTable ((ws.take 5).map (twist k))).read ((2 * j) % 31)
  let lsOddRef := prepareGather 50 fun j => (eqTable ((ws.take 5).map (twist k))).read ((2 * j + 1) % 31)
  let lsGFRef := prepareGather 31 fun j => lsArr.getD j 0
  let lsDiff2GFRef := prepareGather 31 fun j => lsArr.getD j 0 + lsArr.getD ((j + 2) % 31) 0
  have hmb (s : Nat) (hs : s < 31) := mod31DyadicBot_get ((coeffRow r.sp.1 i).drop 7) hp1_5
    lsArr (eqTable ((ws.take 5).map (twist k))).read hls s hs
  have hmt (s : Nat) (hs : s < 31) := mod31DyadicTop_get ((coeffRow r.sp.2 i).drop 7) hp2_5
    lsArr (eqTable ((ws.take 5).map (twist k))).read hls s hs
  have hdsBot : dTriplesFlat2L
      (mod31DyadicBot (mkDyadicWeights2L ((coeffRow r.sp.1 i).drop 7)) lsArr lsGFRef lsDiff2GFRef).e0
      (mod31DyadicBot (mkDyadicWeights2L ((coeffRow r.sp.1 i).drop 7)) lsArr lsGFRef lsDiff2GFRef).e1
      (mod31DyadicBot (mkDyadicWeights2L ((coeffRow r.sp.1 i).drop 7)) lsArr lsGFRef lsDiff2GFRef).e2
      ((coeffRow r.sp.1 i).getD 6 0) =
      dTriples2L (mod31Table (prepareGather 20 (eqTable ((coeffRow r.sp.1 i).drop 7)).read) lsEvenRef lsOddRef)
        ((coeffRow r.sp.1 i).getD 6 0) :=
    dTriplesFlat2L_eq _ _ _ _ _ fun s hs => by
      have h := hmb s hs; dsimp only [lsEvenRef, lsOddRef, lsGFRef, lsDiff2GFRef] at h ⊢
      rw [mod31Table16_fst] at h; exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  have hdsTop : dTriplesFlat2L
      (mod31DyadicTop (mkDyadicWeights2L ((coeffRow r.sp.2 i).drop 7)) lsArr lsGFRef lsDiff2GFRef).e0
      (mod31DyadicTop (mkDyadicWeights2L ((coeffRow r.sp.2 i).drop 7)) lsArr lsGFRef lsDiff2GFRef).e1
      (mod31DyadicTop (mkDyadicWeights2L ((coeffRow r.sp.2 i).drop 7)) lsArr lsGFRef lsDiff2GFRef).e2
      ((coeffRow r.sp.2 i).getD 6 0) =
      dTriples2L (mod31Table (prepareGather 20 (eqTable ((coeffRow r.sp.2 i).drop 7)).read) lsEvenRef lsOddRef)
        ((coeffRow r.sp.2 i).getD 6 0) :=
    dTriplesFlat2L_eq _ _ _ _ _ fun s hs => by
      have h := hmt s hs; dsimp only [lsEvenRef, lsOddRef, lsGFRef, lsDiff2GFRef] at h ⊢; exact h
  have hp6_fst : (Carry.pair 6 ((coeffRow r.sp.1 i).take 6) base6).1 = digitPair 6 (coeffRow r.sp.1 i) base6 :=
    carry_pair_fst_eq 6 (coeffRow r.sp.1 i) base6 (by omega) hbase6
  let inVar := carryVar2L ctx0 ctx1 (carrySigPages2L ctx0 ctx1)
    (Array.ofFn fun idx : Fin 25 => ctx0.page (2519 + 20 * idx.val))
    (prepareGather 32 fun j => if j < 31 then ctx0.low (19 + j) else 0)
    (prepareGather 8 (eqTable (base6.drop 3)).read) ((eqTable (base6.drop 3)).read 7)
    (Carry.shared ctx0) (Carry.shared ctx1)
    (prepareGather 16 (eqTable (base6.take 4)).read)
    (prepareGather 4 (eqTable (base6.drop 4)).read)
    base6 (fromEndpoint2L (Tables.endpoint false (coeffRow r.sp.1 i)))
    (Carry.pair 6 ((coeffRow r.sp.1 i).take 6) base6).2
    (mod31DyadicBot (mkDyadicWeights2L ((coeffRow r.sp.1 i).drop 7)) lsArr lsGFRef lsDiff2GFRef).e0
    (mod31DyadicBot (mkDyadicWeights2L ((coeffRow r.sp.1 i).drop 7)) lsArr lsGFRef lsDiff2GFRef).q1a
    (poly.map (twist k))
  have hcar (l : Nat) (hl : l < 25) := carryVar2L_eq ws poly k ctx0 ctx1
    (padRows ctx0).read (padRows ctx1).read (coeffRow r.sp.1 i) base6 (by omega) hbase6
    hcl0 hcl1 (by simp [ctx0, p0a]) (by simp [ctx1, p1a])
    (mod31DyadicBot (mkDyadicWeights2L ((coeffRow r.sp.1 i).drop 7)) lsArr lsGFRef lsDiff2GFRef).e0
    (mod31DyadicBot (mkDyadicWeights2L ((coeffRow r.sp.1 i).drop 7)) lsArr lsGFRef lsDiff2GFRef).q1a
    (fun s hs => by have h := hmb s hs; dsimp only [lsEvenRef, lsOddRef, lsGFRef, lsDiff2GFRef] at h ⊢; exact ⟨h.2.2.2.2, h.2.1⟩) l hl
  have hbot := lanesNoTail2L_eq ws poly k (cols i).1 (coeffRow r.sp.1 i) base6 d0 ctx0 ctx1
    (by omega) hbase6 hcl0 hcl1 (by simp [ctx0, p0a]) (by simp [ctx1, p1a]) (some inVar)
  have htop := lanesNoTail2L_eq ws poly k (cols i).2 (coeffRow r.sp.2 i) base6 d0 ctx0 ctx1
    (by omega) hbase6 hcl0 hcl1 (by simp [ctx0, p0a]) (by simp [ctx1, p1a]) none
  have hht : (d0 :: (base6 ++ [0])).take 1 = (d0 :: (base6 ++ [1])).take 1 := rfl
  have hbot_add :
      lanesNoTail2L (cols i).1 (eqAtFB ((d0 :: (base6 ++ [0])).take 1) 0) (eqAtFB ((d0 :: (base6 ++ [0])).take 1) 1)
        (digitPair 6 (coeffRow r.sp.1 i) base6)
        (dTriples2L (mod31Table (prepareGather 20 (eqTable ((coeffRow r.sp.1 i).drop 7)).read)
          (prepareGather 50 fun j => (eqTable ((ws.take 5).map (twist k))).read ((2 * j) % 31))
          (prepareGather 50 fun j => (eqTable ((ws.take 5).map (twist k))).read ((2 * j + 1) % 31)))
          ((coeffRow r.sp.1 i).getD 6 0))
        (valsTriples2L (poly.map (twist k))) (some inVar) +
      m2B (repeated (coeffRow r.sp.1 i)) (ctx1.low 127) * ∑ l ∈ range 125,
        (cols i).1.seg.getD (l / 25 + 1) 0 *
          (eqAtFB ((d0 :: (base6 ++ [0])).take 1) 0 * (cols i).1.left.getD (l % 25) 0 +
           eqAtFB ((d0 :: (base6 ++ [0])).take 1) 1 * (cols i).1.right.getD (l % 25) 0) *
          ctx1.page (20 * l + 19) +
      (cols i).1.seg.getD 0 0 * ∑ l ∈ range 25,
        (eqAtFB ((d0 :: (base6 ++ [0])).take 1) 0 * (cols i).1.left.getD l 0 +
         eqAtFB ((d0 :: (base6 ++ [0])).take 1) 1 * (cols i).1.right.getD l 0) *
        carryConstAt2L (fromEndpoint2L (Tables.endpoint false (coeffRow r.sp.1 i))) ctx0 ctx1
          (padRows ctx0).read (padRows ctx1).read l =
      Tables.lanes (cols i).1 (d0 :: (base6 ++ [0]))
        (fun l => stateGather (coeffRow r.sp.1 i) (base6 ++ [0]) ctx0 (prepPages ctx0).rows l +
                  stateGather (coeffRow r.sp.1 i) (base6 ++ [1]) ctx1 (prepPages ctx1).rows l)
        (some fun l =>
          (Carry.build (Carry.shared ctx0) (coeffRow r.sp.1 i) (base6 ++ [0]) ctx0 (Tables.compact ctx0).digits).get (Tables.compact ctx0) (padRows ctx0).read l +
          (Carry.build (Carry.shared ctx1) (coeffRow r.sp.1 i) (base6 ++ [1]) ctx1 (Tables.compact ctx1).digits).get (Tables.compact ctx1) (padRows ctx1).read l) := by
    dsimp only [Option.map_some] at hbot
    rw [hbot, lanes_some_add_const]
    apply lanes_some_congr
    intro l hl
    exact hcar l hl
  have hbot_split := hbot_add.trans
    (lanes_add_some (cols i).1 (d0 :: (base6 ++ [0])) (d0 :: (base6 ++ [1])) hht
      (stateGather (coeffRow r.sp.1 i) (base6 ++ [0]) ctx0 (prepPages ctx0).rows)
      (stateGather (coeffRow r.sp.1 i) (base6 ++ [1]) ctx1 (prepPages ctx1).rows)
      ((Carry.build (Carry.shared ctx0) (coeffRow r.sp.1 i) (base6 ++ [0]) ctx0 (Tables.compact ctx0).digits).get (Tables.compact ctx0) (padRows ctx0).read)
      ((Carry.build (Carry.shared ctx1) (coeffRow r.sp.1 i) (base6 ++ [1]) ctx1 (Tables.compact ctx1).digits).get (Tables.compact ctx1) (padRows ctx1).read)).symm
  have htop_split := htop.trans
    (lanes_add_none (cols i).2 (d0 :: (base6 ++ [0])) (d0 :: (base6 ++ [1])) hht
      (stateGather (coeffRow r.sp.2 i) (base6 ++ [0]) ctx0 (prepPages ctx0).rows)
      (stateGather (coeffRow r.sp.2 i) (base6 ++ [1]) ctx1 (prepPages ctx1).rows)).symm
  rw [turbo_bot_get, turbo_top_get, turbo_car_get]
  dsimp only [inVar, lsEvenRef, lsOddRef, lsGFRef, lsDiff2GFRef] at hbot_split
  dsimp only [lsEvenRef, lsOddRef, lsGFRef, lsDiff2GFRef] at hdsBot hdsTop
  simp only [ready_build_get, Tables.makePart,
    t, ctx0, ctx1, l0, l1, List.tail_cons,
    dotGFArr4_eq, show (4 : Nat) * 16 = 64 by decide, a, b] at hbot_split htop_split ⊢
  simp only [fromEndpoint2L_r6, fromEndpoint2L_r6List, endpoint_point] at hbot_split htop_split ⊢
  rw [hdsBot, hdsTop, hp6_fst]
  have hpl0 : m2B (m2B (digitPair 8 ((r.wire.ry.take 14).map (invFrobFE2 i.val)) (d0 :: (base6 ++ [0])))
        (sumRangeFE2 128 (planePage i (r.wire.ry.drop 14))))
        (dotGFArr (Packed674.Unified.Terminal.Grid.Tables.Carry.planeWeights (Array.ofFn fun j : Fin 64 => invFrobFE2 i.val (eqAtFB ((r.wire.ry.take 14).drop 8) j.val)))
          (Carry.shared ctx0).plane 0 0 64) =
      planePages r.wire.ry i ctx0.page (d0 :: (base6 ++ [0])) := by
    simp only [Packed674.Unified.Terminal.Grid.Tables.Carry.planeDot_eq, digitPair_eq,
      Packed674.Unified.Terminal.Grid.Tables.orbitPair, planePages, m2B_mul]
  have hpl1 : m2B (m2B (digitPair 8 ((r.wire.ry.take 14).map (invFrobFE2 i.val)) (d0 :: (base6 ++ [1])))
        (sumRangeFE2 128 (planePage i (r.wire.ry.drop 14))))
        (dotGFArr (Packed674.Unified.Terminal.Grid.Tables.Carry.planeWeights (Array.ofFn fun j : Fin 64 => invFrobFE2 i.val (eqAtFB ((r.wire.ry.take 14).drop 8) j.val)))
          (Carry.shared ctx1).plane 0 0 64) =
      planePages r.wire.ry i ctx1.page (d0 :: (base6 ++ [1])) := by
    simp only [Packed674.Unified.Terminal.Grid.Tables.Carry.planeDot_eq, digitPair_eq,
      Packed674.Unified.Terminal.Grid.Tables.orbitPair, planePages, m2B_mul]
  simp only [ctx0, ctx1, l0, l1, List.tail_cons] at hpl0 hpl1
  rw [hpl0, hpl1]
  have hcomb (W M M2 b0 b1 b2 tb cc t0 t1 t2 tt p0 p1 : FE2)
      (hb : b0 + tb + cc = b1 + b2) (ht : t0 + tt = t1 + t2) :
      W * (b0 + m2B M t0 + m2B M2 (p0 + p1)) + W * (tb + M * tt) + W * cc =
      W * (b1 + M * t1 + M2 * p0) + W * (b2 + M * t2 + M2 * p1) := by
    simp only [m2B_mul]
    calc W * (b0 + M * t0 + M2 * (p0 + p1)) + W * (tb + M * tt) + W * cc
        = W * ((b0 + tb + cc) + M * (t0 + tt) + M2 * (p0 + p1)) := by ring
      _ = W * ((b1 + b2) + M * (t1 + t2) + M2 * (p0 + p1)) := by rw [hb, ht]
      _ = W * (b1 + M * t1 + M2 * p0) + W * (b2 + M * t2 + M2 * p1) := by ring
  exact hcomb _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbot_split htop_split

private theorem runPair2L_eq (r : Packed674.Compact.Result) (ws : List FE2) (poly : Array FE2) (k : Nat)
    (hb1 : r.sp.1.point.length = 15) (hb2 : r.sp.2.point.length = 15) (hws : ws.length = 10) :
    let cols := lookupBank (fastRows r.sp)
    let t := fastBuild r.sp r.wire r.μ r.state.weights cols
    let ry0 := (eqTable (r.wire.ry.take 7)).read
    let ry1 := (eqTable ((r.wire.ry.drop 7).take 7)).read
    let ry2 := (eqTable ((r.wire.ry.drop 7).drop 7)).read
    let scCache := makeScalarCache2L ry1 ry2 (2 ^ ((r.wire.ry.drop 7).take 7).length)
    let d0 := FaceTwist.applyTwist k dualCoordinates.1
    let base6 := (dualCoordinates.2.1 :: ws.drop 5).map (FaceTwist.applyTwist k)
    let ls := (eqTable ((ws.take 5).map (FaceTwist.applyTwist k))).read
    let lsArr := Array.ofFn fun s : Fin 31 => ls s.val
    let vals := poly.map (FaceTwist.applyTwist k)
    let p0 := (routedMemo2L false lsArr vals).read
    let p1 := (routedMemo2L true lsArr vals).read
    runPair2L r t (makeTurboBank2L t) scCache ry0 ry1 ry2 d0 base6 p0 p1 lsArr vals =
      applyPages2L r ((lowPoint2L false ws).map (twist k)) (routedPages2L false ws poly k) +
      applyPages2L r ((lowPoint2L true ws).map (twist k)) (routedPages2L true ws poly k) := by
  dsimp only
  have hls : ∀ s < 31, (Array.ofFn fun t : Fin 31 => (eqTable ((ws.take 5).map (FaceTwist.applyTwist k))).read t.val).getD s 0 =
      (eqTable ((ws.take 5).map (twist k))).read s := by
    intro s hs
    simp [Array.getD_eq_getD_getElem?, hs, FaceTwist.applyTwist_eq]
  rw [routedMemo2L_eq false ws poly k _ hls, routedMemo2L_eq true ws poly k _ hls,
    FaceTwist.applyTwist_eq, fastRows_eq, fastBuild_eq, Tables.cachedBuild_eq]
  have hls' : ∀ s < 31, (Array.ofFn fun t : Fin 31 => (eqTable ((ws.take 5).map (twist k))).read t.val).getD s 0 =
      (eqTable ((ws.take 5).map (twist k))).read s := by
    intro s hs; simp [Array.getD_eq_getD_getElem?, hs]
  rw [runPair2L_build_eq r (lookupBank (materializeBank r.sp)) ws poly k _ hb1 hb2 hws hls']
  rw [refPages2L_eq r _ (lookupBank_eq r.sp), refPages2L_eq r _ (lookupBank_eq r.sp)]

/-! ### 6. Fast `Extra` Evaluation + Top-Level `fastEvaluate2L` / `fastDispatch2L` -/

private theorem eqKernelAFB_read (l : List FE2) (i : Nat) :
    (eqKernelAFB l).getD (i % 2 ^ l.length) 0 = eqAtFB l i := by
  rw [eqKernelAFB_eq, eqKernelAF_getD, ite_eq_left (Nat.mod_lt _ (by positivity)),
    eqAtFB_eq, ← eqAtF_mod]

private def faceWeight2L (a : Array FE2) (r : Nat) : FE2 :=
  let i := 2 * r
  let w0 := a.getD i 0 + m2B (FE2.ofK FK.x) (a.getD (i + 1) 0)
  let w1 := a.getD (i + 2) 0 + m2B (FE2.ofK FK.x) (a.getD (i + 3) 0)
  w0 + m2B yUnit w1

private def fastExtra2L (e : Extra) (l0 l1 : List FE2) (p0 p1 : Pages) : FE2 :=
  let a0 := eqKernelAFB l0
  let a1 := eqKernelAFB l1
  let n0 := 2 ^ l0.length
  let n1 := 2 ^ l1.length
  let limb := fun i =>
    let pg := i / 256
    if pg < 8192 then
      m2B (a0.getD (i % n0) 0) (p0 pg) +
      m2B (a1.getD (i % n1) 0) (p1 pg)
    else 0
  if l0.length = 8 ∧ l1.length = 8 then
    let b0 := Array.ofFn fun r : Fin 63 => faceWeight2L a0 r.val
    let b1 := Array.ofFn fun r : Fin 63 => faceWeight2L a1 (64 + r.val)
    let acc := e.terms.foldl (fun z t =>
      let a := t.1
      let r := a % 128
      let val :=
        if r < 63 then
          let pg := 3072 + a / 128
          if pg < 8192 then m2B (b0.getD r 0) (p0 pg) else 0
        else if 64 ≤ r ∧ r < 127 then
          let pg := 3072 + a / 128
          if pg < 8192 then m2B (b1.getD (r - 64) 0) (p1 pg) else 0
        else Extra.pairAt limb a
      z + m2B t.2 val) 0
    e.raw.foldl (fun z t => z + m2B t.2 (limb t.1)) acc
  else
    let acc := e.terms.foldl (fun z t => z + m2B t.2 (Extra.pairAt limb t.1)) 0
    e.raw.foldl (fun z t => z + m2B t.2 (limb t.1)) acc

private theorem eqAtFB_len8_0_hi {d0 : FE2} {base6 : List FE2} (hb : base6.length = 6)
    {j : Nat} (hlo : 128 ≤ j) (hhi : j < 256) :
    eqAtFB (d0 :: (base6 ++ [0])) j = 0 := by
  rw [show d0 :: (base6 ++ [0]) = (d0 :: base6) ++ [0] by rfl, eqAtFB_eq, eqAtF_append,
    show (d0 :: base6).length = 7 by simp [hb], show (2 : Nat) ^ 7 = 128 by decide,
    show j / 128 = 1 by omega]
  simp [eqAtF]

private theorem eqAtFB_len8_1_lo {d0 : FE2} {base6 : List FE2} (hb : base6.length = 6)
    {j : Nat} (hhi : j < 128) :
    eqAtFB (d0 :: (base6 ++ [1])) j = 0 := by
  rw [show d0 :: (base6 ++ [1]) = (d0 :: base6) ++ [1] by rfl, eqAtFB_eq, eqAtF_append,
    show (d0 :: base6).length = 7 by simp [hb], show (2 : Nat) ^ 7 = 128 by decide,
    show j / 128 = 0 by omega]
  simp [eqAtF, fe2_add_self]

private theorem fastExtra2L_eq (e : Extra) (ws : List FE2) (poly : Array FE2) (k : Nat)
    (hws : ws.length = 10) :
    let ls := (eqTable ((ws.take 5).map (FaceTwist.applyTwist k))).read
    let lsArr := Array.ofFn fun s : Fin 31 => ls s.val
    let vals := poly.map (FaceTwist.applyTwist k)
    let l0 := (lowPoint2L false ws).map (FaceTwist.applyTwist k)
    let l1 := (lowPoint2L true ws).map (FaceTwist.applyTwist k)
    fastExtra2L e l0 l1 (routedMemo2L false lsArr vals).read (routedMemo2L true lsArr vals).read =
      e.run (fun i =>
        eqAtFB l0 i * (routedPages2L false ws poly k).getD (i / 256) 0 +
        eqAtFB l1 i * (routedPages2L true ws poly k).getD (i / 256) 0) := by
  dsimp only
  have hls : ∀ s < 31, (Array.ofFn fun t : Fin 31 => (eqTable ((ws.take 5).map (FaceTwist.applyTwist k))).read t.val).getD s 0 =
      (eqTable ((ws.take 5).map (twist k))).read s := by
    intro s hs; simp [Array.getD_eq_getD_getElem?, hs, FaceTwist.applyTwist_eq]
  rw [routedMemo2L_eq false ws poly k _ hls, routedMemo2L_eq true ws poly k _ hls, FaceTwist.applyTwist_eq]
  set d0 := twist k dualCoordinates.1
  set base6 := (dualCoordinates.2.1 :: ws.drop 5).map (twist k)
  have hbase6 : base6.length = 6 := by simp [base6, hws]
  have hl0_eq : (lowPoint2L false ws).map (twist k) = d0 :: (base6 ++ [0]) := by
    simpa [d0, base6] using lowPoint2L_map_eq false ws k
  have hl1_eq : (lowPoint2L true ws).map (twist k) = d0 :: (base6 ++ [1]) := by
    simpa [d0, base6] using lowPoint2L_map_eq true ws k
  rw [hl0_eq, hl1_eq]
  set l0 := d0 :: (base6 ++ [0])
  set l1 := d0 :: (base6 ++ [1])
  have hlen0 : l0.length = 8 := by simp [l0, hbase6]
  have hlen1 : l1.length = 8 := by simp [l1, hbase6]
  have hlimb : (fun i =>
      if i / 256 < 8192 then
        m2B ((eqKernelAFB l0).getD (i % 2 ^ l0.length) 0) ((routedPages2L false ws poly k).getD (i / 256 % 8192) 0) +
        m2B ((eqKernelAFB l1).getD (i % 2 ^ l1.length) 0) ((routedPages2L true ws poly k).getD (i / 256 % 8192) 0)
      else 0) =
      (fun i =>
        eqAtFB l0 i * (routedPages2L false ws poly k).getD (i / 256) 0 +
        eqAtFB l1 i * (routedPages2L true ws poly k).getD (i / 256) 0) := by
    funext i
    simp only [m2B_mul, eqKernelAFB_read]
    by_cases h : i / 256 < 8192
    · simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h]
    · simp only [h, ↓reduceIte]
      have hge (odd : Bool) : (routedPages2L odd ws poly k).getD (i / 256) 0 = 0 := by
        rw [routedPages2L, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_right h, Option.getD_none]
      rw [hge false, hge true, mul_zero, mul_zero, add_zero]
  have hval (a : Nat) :
      (let r := a % 128
       if r < 63 then
         let pg := 3072 + a / 128
         if pg < 8192 then
           m2B ((Array.ofFn fun r : Fin 63 => faceWeight2L (eqKernelAFB l0) r.val).getD r 0)
             ((routedPages2L false ws poly k).getD (pg % 8192) 0)
         else 0
       else if 64 ≤ r ∧ r < 127 then
         let pg := 3072 + a / 128
         if pg < 8192 then
           m2B ((Array.ofFn fun r : Fin 63 => faceWeight2L (eqKernelAFB l1) (64 + r.val)).getD (r - 64) 0)
             ((routedPages2L true ws poly k).getD (pg % 8192) 0)
         else 0
       else Extra.pairAt (fun i =>
         if i / 256 < 8192 then
           m2B ((eqKernelAFB l0).getD (i % 2 ^ l0.length) 0) ((routedPages2L false ws poly k).getD (i / 256 % 8192) 0) +
           m2B ((eqKernelAFB l1).getD (i % 2 ^ l1.length) 0) ((routedPages2L true ws poly k).getD (i / 256 % 8192) 0)
         else 0) a) =
      Extra.pairAt (fun i =>
        eqAtFB l0 i * (routedPages2L false ws poly k).getD (i / 256) 0 +
        eqAtFB l1 i * (routedPages2L true ws poly k).getD (i / 256) 0) a := by
    dsimp only
    rw [hlimb]
    set r := a % 128
    set pg := 3072 + a / 128
    have hget0 (idx : Nat) (hidx : idx < 256) : (eqKernelAFB l0).getD idx 0 = eqAtFB l0 idx := by
      have := eqKernelAFB_read l0 idx
      rw [hlen0, show (2 : Nat) ^ 8 = 256 by decide, Nat.mod_eq_of_lt hidx] at this
      exact this
    have hget1 (idx : Nat) (hidx : idx < 256) : (eqKernelAFB l1).getD idx 0 = eqAtFB l1 idx := by
      have := eqKernelAFB_read l1 idx
      rw [hlen1, show (2 : Nat) ^ 8 = 256 by decide, Nat.mod_eq_of_lt hidx] at this
      exact this
    have hmod_eq (l : List FE2) (hl : l.length = 8) (n : Nat) : eqAtFB l n = eqAtFB l (n % 256) := by
      rw [eqAtFB_eq, eqAtFB_eq, eqAtF_mod l n, hl, show (2 : Nat) ^ 8 = 256 by decide]
    have hface_alg (w0 w1 w2 w3 x y p : FE2) :
        ((w0 + x * w1) + y * (w2 + x * w3)) * p = (w0 * p + x * (w1 * p)) + y * (w2 * p + x * (w3 * p)) := by ring
    by_cases hr1 : r < 63
    · simp only [hr1, ↓reduceIte]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hr1, Option.getD_some]
      unfold faceWeight2L Extra.pairAt
      dsimp only
      have hd0 : (2 * (393216 + a)) / 256 = pg := by omega
      have hd1 : (2 * (393216 + a) + 1) / 256 = pg := by omega
      have hd2 : (2 * (393216 + (a + 1))) / 256 = pg := by omega
      have hd3 : (2 * (393216 + (a + 1)) + 1) / 256 = pg := by omega
      have hm0 : (2 * (393216 + a)) % 256 = 2 * r := by omega
      have hm1 : (2 * (393216 + a) + 1) % 256 = 2 * r + 1 := by omega
      have hm2 : (2 * (393216 + (a + 1))) % 256 = 2 * r + 2 := by omega
      have hm3 : (2 * (393216 + (a + 1)) + 1) % 256 = 2 * r + 3 := by omega
      rw [hd0, hd1, hd2, hd3, hget0 (2 * r) (by omega), hget0 (2 * r + 1) (by omega),
        hget0 (2 * r + 2) (by omega), hget0 (2 * r + 3) (by omega)]
      rw [hmod_eq l0 hlen0 (2 * (393216 + a)), hm0,
        hmod_eq l0 hlen0 (2 * (393216 + a) + 1), hm1,
        hmod_eq l0 hlen0 (2 * (393216 + (a + 1))), hm2,
        hmod_eq l0 hlen0 (2 * (393216 + (a + 1)) + 1), hm3,
        hmod_eq l1 hlen1 (2 * (393216 + a)), hm0,
        hmod_eq l1 hlen1 (2 * (393216 + a) + 1), hm1,
        hmod_eq l1 hlen1 (2 * (393216 + (a + 1))), hm2,
        hmod_eq l1 hlen1 (2 * (393216 + (a + 1)) + 1), hm3,
        eqAtFB_len8_1_lo hbase6 (by omega), eqAtFB_len8_1_lo hbase6 (by omega),
        eqAtFB_len8_1_lo hbase6 (by omega), eqAtFB_len8_1_lo hbase6 (by omega)]
      by_cases hpg : pg < 8192
      · simp only [hpg, ↓reduceIte, Nat.mod_eq_of_lt hpg, m2B_mul, zero_mul, add_zero]
        exact hface_alg _ _ _ _ _ _ _
      · have hge : (routedPages2L false ws poly k).getD pg 0 = 0 := by
          rw [routedPages2L, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_right hpg, Option.getD_none]
        simp only [hpg, ↓reduceIte, hge, mul_zero, zero_mul, add_zero]
    · simp only [hr1, ↓reduceIte]
      by_cases hr2 : 64 ≤ r ∧ r < 127
      · simp only [hr2, and_self, ↓reduceIte]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some,
          show 64 + (r - 64) = r by omega]
        unfold faceWeight2L Extra.pairAt
        dsimp only
        have hd0 : (2 * (393216 + a)) / 256 = pg := by omega
        have hd1 : (2 * (393216 + a) + 1) / 256 = pg := by omega
        have hd2 : (2 * (393216 + (a + 1))) / 256 = pg := by omega
        have hd3 : (2 * (393216 + (a + 1)) + 1) / 256 = pg := by omega
        have hm0 : (2 * (393216 + a)) % 256 = 2 * r := by omega
        have hm1 : (2 * (393216 + a) + 1) % 256 = 2 * r + 1 := by omega
        have hm2 : (2 * (393216 + (a + 1))) % 256 = 2 * r + 2 := by omega
        have hm3 : (2 * (393216 + (a + 1)) + 1) % 256 = 2 * r + 3 := by omega
        rw [hd0, hd1, hd2, hd3, hget1 (2 * r) (by omega), hget1 (2 * r + 1) (by omega),
          hget1 (2 * r + 2) (by omega), hget1 (2 * r + 3) (by omega)]
        rw [hmod_eq l0 hlen0 (2 * (393216 + a)), hm0,
          hmod_eq l0 hlen0 (2 * (393216 + a) + 1), hm1,
          hmod_eq l0 hlen0 (2 * (393216 + (a + 1))), hm2,
          hmod_eq l0 hlen0 (2 * (393216 + (a + 1)) + 1), hm3,
          hmod_eq l1 hlen1 (2 * (393216 + a)), hm0,
          hmod_eq l1 hlen1 (2 * (393216 + a) + 1), hm1,
          hmod_eq l1 hlen1 (2 * (393216 + (a + 1))), hm2,
          hmod_eq l1 hlen1 (2 * (393216 + (a + 1)) + 1), hm3,
          eqAtFB_len8_0_hi hbase6 (by omega) (by omega), eqAtFB_len8_0_hi hbase6 (by omega) (by omega),
          eqAtFB_len8_0_hi hbase6 (by omega) (by omega), eqAtFB_len8_0_hi hbase6 (by omega) (by omega)]
        by_cases hpg : pg < 8192
        · simp only [hpg, ↓reduceIte, Nat.mod_eq_of_lt hpg, m2B_mul, zero_mul, zero_add]
          exact hface_alg _ _ _ _ _ _ _
        · have hge : (routedPages2L true ws poly k).getD pg 0 = 0 := by
            rw [routedPages2L, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_right hpg, Option.getD_none]
          simp only [hpg, ↓reduceIte, hge, mul_zero, zero_mul, add_zero]
      · simp only [hr2, ↓reduceIte]
  unfold fastExtra2L Extra.run
  simp only [hlen0, hlen1, and_self, ↓reduceIte, ← Array.foldl_toList]
  have hlimb_pt (i : Nat) :
      (if i / 256 < 8192 then
        m2B ((eqKernelAFB l0).getD (i % 2 ^ l0.length) 0) ((routedPages2L false ws poly k).getD (i / 256 % 8192) 0) +
        m2B ((eqKernelAFB l1).getD (i % 2 ^ l1.length) 0) ((routedPages2L true ws poly k).getD (i / 256 % 8192) 0)
      else 0) =
      eqAtFB l0 i * (routedPages2L false ws poly k).getD (i / 256) 0 +
      eqAtFB l1 i * (routedPages2L true ws poly k).getD (i / 256) 0 := congrFun hlimb i
  have hfold_both {α β : Type} (f g : α → β → α) (h : ∀ a b, f a b = g a b)
      (ls : List β) (a₁ a₂ : α) (ha : a₁ = a₂) : ls.foldl f a₁ = ls.foldl g a₂ := by
    subst ha
    induction ls generalizing a₁ with
    | nil => rfl
    | cons x xs ih => simp only [List.foldl_cons, h]; exact ih _
  simp only [hlen0, hlen1] at hval hlimb_pt
  refine hfold_both _ _ (fun z t => by rw [hlimb_pt t.1, m2B_mul]) _ _ _ ?_
  exact hfold_both _ _ (fun z t => by rw [hval t.1, m2B_mul]) _ _ _ rfl

private theorem sumFour_add (f g : Nat → FE2) (lam d : FE2) :
    BEEP.sumFour (fun k => f k + g k) lam d =
      BEEP.sumFour f lam d + BEEP.sumFour g lam d := by
  apply FE2.toE2_injective
  simp only [toE2_add', BEEP.sumFour_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem twist_add_fe2 (k : Nat) (x y : FE2) :
    twist (k % 4) (x + y) = twist (k % 4) x + twist (k % 4) y := by
  apply FE2.toE2_injective
  have hk : k % 4 < 4 := Nat.mod_lt k (by decide)
  have h1 := BEEP.twist_spec ⟨k % 4, hk⟩ (x + y)
  have h2 := BEEP.twist_spec ⟨k % 4, hk⟩ x
  have h3 := BEEP.twist_spec ⟨k % 4, hk⟩ y
  simp only [toE2_add', h1, h2, h3, map_add]

def fastEvaluate2L (r : Packed674.Compact.Result) (e : Extra) (eq : Equation) : FE2 :=
  if r.sp.1.point.length = 15 ∧ r.sp.2.point.length = 15 ∧ eq.alphas.size = 10 then
    let ws := eq.alphas.toList
    let lo0 := lowPoint2L false ws
    let lo1 := lowPoint2L true ws
    let cols := lookupBank (fastRows r.sp)
    let t := fastBuild r.sp r.wire r.μ r.state.weights cols
    let tb := makeTurboBank2L t
    let ry0 := (eqTable (r.wire.ry.take 7)).read
    let ry1 := (eqTable ((r.wire.ry.drop 7).take 7)).read
    let ry2 := (eqTable ((r.wire.ry.drop 7).drop 7)).read
    let scCache := makeScalarCache2L ry1 ry2 (2 ^ ((r.wire.ry.drop 7).take 7).length)
    BEEP.sumFour (fun k =>
      let d0 := FaceTwist.applyTwist k dualCoordinates.1
      let base6 := (dualCoordinates.2.1 :: ws.drop 5).map (FaceTwist.applyTwist k)
      let l0 := lo0.map (FaceTwist.applyTwist k)
      let l1 := lo1.map (FaceTwist.applyTwist k)
      let ls := (eqTable ((ws.take 5).map (FaceTwist.applyTwist k))).read
      let lsArr := Array.ofFn fun s : Fin 31 => ls s.val
      let vals := eq.poly.map (FaceTwist.applyTwist k)
      let p0 := (routedMemo2L false lsArr vals).read
      let p1 := (routedMemo2L true lsArr vals).read
      FaceTwist.applyTwist ((4 - k) % 4) (
        runPair2L r t tb scCache ry0 ry1 ry2 d0 base6 p0 p1 lsArr vals +
        fastExtra2L e l0 l1 p0 p1))
      eq.lambda dualCoordinates.2.2
  else fastProject2L r eq + extraProject2L e eq

theorem fastEvaluate2L_eq (r : Packed674.Compact.Result) (e : Extra) (eq : Equation) :
    fastEvaluate2L r e eq = fastProject2L r eq + extraProject2L e eq := by
  unfold fastEvaluate2L
  split
  · rename_i hcond
    obtain ⟨hb1, hb2, hws⟩ := hcond
    have hws' : eq.alphas.toList.length = 10 := by simpa using hws
    unfold fastProject2L extraProject2L
    dsimp only
    have hterm (k : Nat) :
        let lsArr := Array.ofFn fun s : Fin 31 =>
          (eqTable ((eq.alphas.toList.take 5).map (FaceTwist.applyTwist k))).read s.val
        FaceTwist.applyTwist ((4 - k) % 4)
          (runPair2L r
              (fastBuild r.sp r.wire r.μ r.state.weights (lookupBank (fastRows r.sp)))
              (makeTurboBank2L (fastBuild r.sp r.wire r.μ r.state.weights (lookupBank (fastRows r.sp))))
              (makeScalarCache2L (eqTable ((r.wire.ry.drop 7).take 7)).read
                (eqTable ((r.wire.ry.drop 7).drop 7)).read
                (2 ^ ((r.wire.ry.drop 7).take 7).length))
              (eqTable (r.wire.ry.take 7)).read
              (eqTable ((r.wire.ry.drop 7).take 7)).read
              (eqTable ((r.wire.ry.drop 7).drop 7)).read
              (FaceTwist.applyTwist k dualCoordinates.1)
              ((dualCoordinates.2.1 :: eq.alphas.toList.drop 5).map (FaceTwist.applyTwist k))
              (routedMemo2L false lsArr (eq.poly.map (FaceTwist.applyTwist k))).read
              (routedMemo2L true lsArr (eq.poly.map (FaceTwist.applyTwist k))).read
              lsArr
              (eq.poly.map (FaceTwist.applyTwist k)) +
            fastExtra2L e
              ((lowPoint2L false eq.alphas.toList).map (FaceTwist.applyTwist k))
              ((lowPoint2L true eq.alphas.toList).map (FaceTwist.applyTwist k))
              (routedMemo2L false lsArr (eq.poly.map (FaceTwist.applyTwist k))).read
              (routedMemo2L true lsArr (eq.poly.map (FaceTwist.applyTwist k))).read) =
        twist ((4 - k) % 4)
          (applyPages2L r ((lowPoint2L false eq.alphas.toList).map (twist k)) (routedPages2L false eq.alphas.toList eq.poly k) +
           applyPages2L r ((lowPoint2L true eq.alphas.toList).map (twist k)) (routedPages2L true eq.alphas.toList eq.poly k)) +
        twist ((4 - k) % 4)
          (e.run fun i =>
            eqAtFB ((lowPoint2L false eq.alphas.toList).map (twist k)) i * (routedPages2L false eq.alphas.toList eq.poly k).getD (i / 256) 0 +
            eqAtFB ((lowPoint2L true eq.alphas.toList).map (twist k)) i * (routedPages2L true eq.alphas.toList eq.poly k).getD (i / 256) 0) := by
      dsimp only
      rw [runPair2L_eq r eq.alphas.toList eq.poly k hb1 hb2 hws',
        fastExtra2L_eq e eq.alphas.toList eq.poly k hws',
        FaceTwist.applyTwist_eq, twist_add_fe2]
    rw [show (fun k => _) = (fun k =>
        twist ((4 - k) % 4)
          (applyPages2L r ((lowPoint2L false eq.alphas.toList).map (twist k)) (routedPages2L false eq.alphas.toList eq.poly k) +
           applyPages2L r ((lowPoint2L true eq.alphas.toList).map (twist k)) (routedPages2L true eq.alphas.toList eq.poly k)) +
        twist ((4 - k) % 4)
          (e.run fun i =>
            eqAtFB ((lowPoint2L false eq.alphas.toList).map (twist k)) i * (routedPages2L false eq.alphas.toList eq.poly k).getD (i / 256) 0 +
            eqAtFB ((lowPoint2L true eq.alphas.toList).map (twist k)) i * (routedPages2L true eq.alphas.toList eq.poly k).getD (i / 256) 0))
      from funext hterm]
    exact sumFour_add _ _ _ _
  · rfl

def fastAfter2L (stmt : Digest) (front : ByteArray) (c : Cursor)
    (initial : Digest × Array Sample) : OProg Bool :=
  afterWith2L (Unified.Terminal.liveOk && checkedData.1 && V.flagB) (fastCapture fastMatrix stmt)
    (fun r e => r.state.target + (scalarOpt (headerView front) r.wire).v + e.target)
    (fun r e eq => r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
      eq.alphas.size == 10 && decide (numBands ≤ eq.poly.size) &&
      fastEvaluate2L r e eq == eq.required)
    front c initial

def fastTrial2L (vk stmt : Digest) (packed : ByteArray) : OProg Bool :=
  if packed.size < pathStart2L then .ret false else
  if packed[packedSize - 1]! != 0 then .ret false else
  match expand packed with
  | some front =>
    let hdr := front.extract 0 120
    if Lvm.digestAt hdr 24 == stmt && Lvm.digestAt hdr 56 == Lvm.zeroDigest &&
        Lvm.digestAt hdr 88 == vk then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr.extract 0 56) fun st =>
      let cursor : Cursor :=
        { pi := packed, st := st, k := frontPackedSize, path := pathStart2L }
      ((trialSeed2L .first).run.run cursor).bind fun r =>
        match r.1 with
        | some initial => fastAfter2L stmt front r.2 initial
        | none => .ret false
    else .ret false
  | none => .ret false

def fastVerify2L (vk stmt : Digest) (pi : Proof) : OProg Bool :=
  let packed := unpackHeader vk stmt pi
  if packed.size < pathStart2L then .ret false
  else limit qVlvm (fastTrial2L vk stmt packed)

theorem fastAfter2L_eq : fastAfter2L = afterSeed2L := by
  funext stmt front c initial
  have hm : fastMatrix = checkedMatrix := funext fun g => funext (fastMatrix_eq g)
  have hev : (fun r e eq => r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
      eq.alphas.size == 10 && decide (numBands ≤ eq.poly.size) &&
      fastEvaluate2L r e eq == eq.required) =
      (fun r e eq => r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
      eq.alphas.size == 10 && decide (numBands ≤ eq.poly.size) &&
      fastProject2L r eq + extraProject2L e eq == eq.required) := by
    funext r e eq
    rw [fastEvaluate2L_eq]
  simp only [fastAfter2L, afterSeed2L, hm, fastCapture_eq, hev, Packed674.Compact.Result.outputs]

theorem fastTrial2L_eq : fastTrial2L = trialVerify2L := by
  funext vk stmt packed
  simp only [fastTrial2L, trialVerify2L, fastAfter2L_eq]
  rfl

theorem fastVerify2L_eq : fastVerify2L = verify2L := by
  funext vk stmt pi
  simp only [fastVerify2L, verify2L, fastTrial2L_eq]

def fastDispatch2L : SProg := fun vk c pi =>
  if Cert.isB pi then
    if V.flagB = true ∧ 0 < pi.size ∧ layout2L vk c pi = true then fastVerify2L vk c pi
    else .ret false
  else Unified.dispatch vk c pi

theorem fastDispatch2L_eq : fastDispatch2L = dispatch2L := by
  unfold fastDispatch2L dispatch2L
  rw [fastVerify2L_eq]

end Packed674.S2.Verifier2L
