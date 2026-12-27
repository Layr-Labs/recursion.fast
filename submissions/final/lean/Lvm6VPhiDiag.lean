import Lvm6VPhiE8
import PackedBundle0178Part1

section BroadLvm6VPhiPair
namespace Lvm6.V
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- A gather evaluates the same sparse sum with any word weights that factor
through its two word coordinates. -/
theorem GK.valW_factored_eq (g : GK) (hok : g.okB = true) (fa : ℕ → FE2)
    (m : List FE2) (hm : m.length = 20) (xlo xhi ylo yhi fy : ℕ → FE2)
    (hlo : ∀ j, xlo j = eqAtF (m.take g.l) j)
    (hhi : ∀ v, xhi v = eqAtF (m.drop g.l) v)
    (hy : ∀ c h, g.cw.getD c 0 < 2 ^ 11 →
      ylo (g.cw.getD c 0) * yhi (g.gh.getD h 0) = fy (g.cw.getD c 0 + 2 ^ 11 * g.gh.getD h 0)) :
    g.valW fa xlo xhi ylo yhi = (g.ents.map (qv fa (eqAtF m) fy)).sum := by
  simp only [GK.okB, rg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨hl, hrows⟩ := hok
  unfold GK.valW GK.ents rg
  rw [← Array.foldl_toList, foldl_add_eq, zero_add, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  obtain ⟨hx, hhs⟩ := hrows r hr
  rw [goSum_eq _ _ _ _ _ rfl, zero_add, sum_map_flatMap, mulE_eq, mulE_eq, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
  rw [goSum_eq _ _ _ _ _ rfl, zero_add, sum_map_flatMap, mulE_eq, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  obtain ⟨hw, hcs⟩ := hhs h hh c hc
  rw [goSum_eq _ _ _ _ _ rfl, zero_add, mulE_eq, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have hj := hcs t ht
  have h1 : (r.1 + g.lj.getD t 0) % 2 ^ g.l = g.lj.getD t 0 := by
    rw [Nat.add_mod, hx, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  have h2 : (r.1 + g.lj.getD t 0) / 2 ^ g.l = r.1 / 2 ^ g.l := by
    obtain ⟨q, hq⟩ : 2 ^ g.l ∣ r.1 := Nat.dvd_of_mod_eq_zero hx
    rw [hq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hj, add_zero, Nat.mul_div_cancel_left _ (by positivity)]
  have hx' : eqAtF m (r.1 + g.lj.getD t 0) =
      eqAtF (m.take g.l) (g.lj.getD t 0) * eqAtF (m.drop g.l) (r.1 / 2 ^ g.l) := by
    rw [← eq_ysplit m g.l (r.1 + g.lj.getD t 0) (by omega), h1, h2]
  have hy' := hy c h hw
  simp only [Function.comp_apply, GK.cmul_eq, qv, hlo, hhi, hx', ← hy']
  ring



/-- Both terms use the same selector and row. The first word index may
be even or odd, with the second word always immediately after it. -/
def expandTwins (odd : Bool) (q : Q4) : List Q4 :=
  let y := 2 * q.2.2.2 + odd.toNat
  [(q.1, q.2.1, q.2.2.1, y), (q.1 * xF, q.2.1, q.2.2.1, y + 1)]

def twinWeight (odd : Bool) (b : List FE2) (y : ℕ) : FE2 :=
  let n := 2 * y + odd.toNat
  eqAtF b n + xF * eqAtF b (n + 1)

theorem expandTwins_val (odd : Bool) (b : List FE2) (fa fx : ℕ → FE2) (q : Q4) :
    ((expandTwins odd q).map (qv fa fx (eqAtF b))).sum = qv fa fx (twinWeight odd b) q := by
  simp only [expandTwins, twinWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, qv]
  ring

/-- The low eleven word coordinates of a twin. For odd twins the adjacent
cell is in this group because its first cell is below the last column. -/
def twinLow (odd : Bool) (b₀ : FE2) (low : ℕ → FE2) (w : ℕ) : FE2 :=
  if odd then mulE b₀ (low w) + KT.mX (mulE (1 + b₀) (low (w + 1)))
  else mulE ((1 + b₀) + KT.mX b₀) (low w)

theorem twinWeight_split (odd : Bool) (b₀ : FE2) (bs : List FE2) (hbs : 11 ≤ bs.length)
    (w h : ℕ) (hw : w < 2 ^ 11) (ho : odd = true → w + 1 < 2 ^ 11) :
    twinLow odd b₀ (eqAtF (bs.take 11)) w * eqAtF (bs.drop 11) h =
      twinWeight odd (b₀ :: bs) (w + 2 ^ 11 * h) := by
  have first := eq_split bs 11 w h hbs hw
  cases odd
  · rw [show twinWeight false (b₀ :: bs) (w + 2 ^ 11 * h) =
        twT (b₀ :: bs) * eqAtF bs (w + 2 ^ 11 * h) by
      simpa only [twinWeight, Bool.toNat_false, add_zero, List.tail_cons] using twin_al (b₀ :: bs)
        (List.cons_ne_nil _ _) (w + 2 ^ 11 * h)]
    simp only [twinLow, Bool.false_eq_true, if_false, mulE_eq, mX_xF, twT, List.headD_cons, first]
    ring
  · have next := eq_split bs 11 (w + 1) h hbs (ho rfl)
    unfold twinWeight
    simp only [Bool.toNat_true, twinLow, if_true, mulE_eq, mX_xF]
    have h1 := eqAtF_cons_bit b₀ bs (w + 2 ^ 11 * h) true
    have h2 := eqAtF_cons_bit b₀ bs (w + 1 + 2 ^ 11 * h) false
    simp only [Bool.toNat_true, Bool.toNat_false, add_zero] at h1 h2
    rw [h1, show 2 * (w + 2 ^ 11 * h) + 1 + 1 = 2 * (w + 1 + 2 ^ 11 * h) by omega,
      h2, first, next]
    simp [E2V.eqBitF]
    ring

/-- Use a table for the cube kernel, with the same value at an out-of-range
index. -/
@[inline] def cubeAt (p : List FE2) (a : Array FE2) (i : ℕ) : FE2 :=
  klF a a.size p i

theorem cubeAt_ker (p : List FE2) (i : ℕ) : cubeAt p (kerF p) i = eqAtF p i := by
  unfold cubeAt
  rw [kerF_size]
  exact klF_eq _ _ _ (Or.inl ⟨kerF_eq _, rfl⟩) _

/-- Sum field elements by accumulating the two coordinate words. -/
@[specialize] def sumXor (f : ℕ → FE2) (a b : ℕ) (r i : UInt64) : FE2 :=
  if a < b then
    let v := f a
    sumXor f (a + 1) b (r ^^^ v.re.val) (i ^^^ v.im.val)
  else ⟨⟨r⟩, ⟨i⟩⟩
termination_by b - a

theorem sumXor_eq (f : ℕ → FE2) (b : ℕ) :
    ∀ (d a : ℕ) (r i : UInt64), b - a = d →
      sumXor f a b r i = goSum f a b ⟨⟨r⟩, ⟨i⟩⟩
  | 0, a, r, i, h => by rw [sumXor, goSum, if_neg (by omega), if_neg (by omega)]
  | d+1, a, r, i, h => by
    rw [sumXor, goSum, if_pos (by omega), if_pos (by omega)]
    rw [sumXor_eq f b d _ _ _ (by omega)]
    rfl

def GK.unitCoefficients (g : GK) : Bool :=
  g.lk.all (· == 0)

theorem GK.mul_of_unit (g : GK) (h : g.unitCoefficients = true) (t : ℕ) (x : FE2) :
    g.cmul t x = x := by
  have hall := List.all_eq_true.mp (by simpa only [GK.unitCoefficients, Array.all_toList] using h :
    g.lk.toList.all (· == 0) = true)
  have hk : g.lk.getD t 0 = 0 := by
    rw [Array.getD_eq_getD_getElem?]
    by_cases hi : t < g.lk.size
    · rw [Array.getElem?_eq_getElem hi, Option.getD_some]
      simpa using hall g.lk[t] (by simp)
    · rw [Array.getElem?_eq_none (Nat.le_of_not_gt hi)]
      rfl
  simp [GK.cmul, hk]

@[inline] def GK.unitColumn (g : GK) (xlo ylo : ℕ → FE2) (xp yp : Array GatherFactor) (c : ℕ) : U6 :=
  let s := g.co.getD c 0
  let e := g.co.getD (c + 1) 0
  let y := gatherFactorAt ylo yp (g.cw.getD c 0)
  let x := if s + 1 = e then gatherFactorAt xlo xp (g.lj.getD s 0)
    else prepareGatherFactor (sumXor (fun t => xlo (g.lj.getD t 0)) s e 0 0)
  multiplyGatherFactors y x

theorem GK.unitColumn_fin (g : GK) (h : g.unitCoefficients = true) (xlo ylo : ℕ → FE2) (nx ny c : ℕ) :
    (g.unitColumn xlo ylo (prepareGather nx xlo) (prepareGather ny ylo) c).fin =
      ylo (g.cw.getD c 0) *
        goSum (fun t => g.cmul t (xlo (g.lj.getD t 0))) (g.co.getD c 0) (g.co.getD (c + 1) 0) 0 := by
  unfold GK.unitColumn
  dsimp only
  simp only [g.mul_of_unit h, gatherFactorAt_eq]
  split
  · rename_i hend
    rw [multiplyGatherFactors_eq, fin_m2U_eq, ← hend, goSum_zero, Nat.add_sub_cancel_left,
      List.range'_one, List.map_singleton, List.sum_singleton]
  · rw [multiplyGatherFactors_eq, fin_m2U_eq]
    congr 1
    exact sumXor_eq _ _ _ _ _ _ rfl

@[specialize] private def unitSumXorGo (lj : Array ℕ) (xlo : ℕ → FE2) (t e : ℕ) (r im : UInt64) : FE2 :=
  if ht : t < e then
    let j := if h : t < lj.size then lj[t] else 0
    let v := xlo j
    unitSumXorGo lj xlo (t + 1) e (r ^^^ v.re.val) (im ^^^ v.im.val)
  else ⟨⟨r⟩, ⟨im⟩⟩
termination_by e - t

private theorem unitSumXorGo_eq (lj : Array ℕ) (xlo : ℕ → FE2) (e : ℕ) :
    ∀ (d t : ℕ) (r im : UInt64), e - t = d →
      unitSumXorGo lj xlo t e r im = sumXor (fun i => xlo (lj.getD i 0)) t e r im
  | 0, t, r, im, hd => by
    rw [unitSumXorGo, sumXor, dite_eq_right (by omega), if_neg (by omega)]
  | d + 1, t, r, im, hd => by
    have ht : t < e := by omega
    rw [unitSumXorGo, sumXor, dite_eq_left ht, if_pos ht]; dsimp only
    have hj : (if h : t < lj.size then lj[t] else 0) = lj.getD t 0 := by
      by_cases h : t < lj.size
      · simp [h, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
      · simp [h, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt h)]
    rw [hj, unitSumXorGo_eq lj xlo e d (t + 1) _ _ (by omega)]

private theorem prepareGatherFactor_xor (a b : FE2) :
    prepareGatherFactor (a + b) =
      ⟨(prepareGatherFactor a).re ^^^ (prepareGatherFactor b).re,
       (prepareGatherFactor a).im ^^^ (prepareGatherFactor b).im,
       ((prepareGatherFactor a).re ^^^ (prepareGatherFactor b).re) ^^^
         ((prepareGatherFactor a).im ^^^ (prepareGatherFactor b).im),
       (prepareGatherFactor a).reversedRe ^^^ (prepareGatherFactor b).reversedRe,
       (prepareGatherFactor a).reversedIm ^^^ (prepareGatherFactor b).reversedIm,
       ((prepareGatherFactor a).reversedRe ^^^ (prepareGatherFactor b).reversedRe) ^^^
         ((prepareGatherFactor a).reversedIm ^^^ (prepareGatherFactor b).reversedIm)⟩ := by
  unfold prepareGatherFactor
  dsimp only
  have hr : (a + b).re.val = a.re.val ^^^ b.re.val := rfl
  have him : (a + b).im.val = a.im.val ^^^ b.im.val := rfl
  rw [hr, him, rev64_xor, rev64_xor]

private theorem prepareGatherFactor_gf (g : GatherFactor) (x : FE2)
    (h1 : g.re = (prepareGatherFactor x).re) (h2 : g.im = (prepareGatherFactor x).im)
    (h3 : g.reversedRe = (prepareGatherFactor x).reversedRe) (h4 : g.reversedIm = (prepareGatherFactor x).reversedIm) :
    (⟨g.re, g.im, g.re ^^^ g.im, g.reversedRe, g.reversedIm, g.reversedRe ^^^ g.reversedIm⟩ : GatherFactor) =
      prepareGatherFactor x := by
  rw [h1, h2, h3, h4]
  rfl

@[specialize] private def unitSumGFGo (lj : Array ℕ) (xp : Array GatherFactor) (xlo : ℕ → FE2)
    (s0 t e : ℕ) (re im rre rim : UInt64) : GatherFactor :=
  if ht : t < e then
    if hlj : t < lj.size then
      let j := lj[t]
      if hxp : j < xp.size then
        let x := xp[j]
        unitSumGFGo lj xp xlo s0 (t + 1) e
          (re ^^^ x.re) (im ^^^ x.im) (rre ^^^ x.reversedRe) (rim ^^^ x.reversedIm)
      else prepareGatherFactor (unitSumXorGo lj xlo s0 e 0 0)
    else prepareGatherFactor (unitSumXorGo lj xlo s0 e 0 0)
  else ⟨re, im, re ^^^ im, rre, rim, rre ^^^ rim⟩
termination_by e - t

private theorem sumXor_eq_list (f : ℕ → FE2) (a b : ℕ) :
    sumXor f a b 0 0 = ((List.range' a (b - a)).map f).sum := by
  rw [sumXor_eq f b _ a 0 0 rfl, goSum_eq f b _ a _ rfl, show (⟨⟨0⟩, ⟨0⟩⟩ : FE2) = 0 from rfl, zero_add]

private theorem unitSumGFGo_eq (lj : Array ℕ) (xp : Array GatherFactor) (xlo : ℕ → FE2)
    (hxp_eq : ∀ j (hj : j < xp.size), xp[j] = prepareGatherFactor (xlo j)) (s0 e : ℕ) :
    ∀ (d t : ℕ) (acc : FE2), e - t = d → s0 ≤ t → t ≤ e →
      acc + sumXor (fun i => xlo (lj.getD i 0)) t e 0 0 =
        sumXor (fun i => xlo (lj.getD i 0)) s0 e 0 0 →
      unitSumGFGo lj xp xlo s0 t e
          (prepareGatherFactor acc).re (prepareGatherFactor acc).im
          (prepareGatherFactor acc).reversedRe (prepareGatherFactor acc).reversedIm =
        prepareGatherFactor (sumXor (fun i => xlo (lj.getD i 0)) s0 e 0 0)
  | 0, t, acc, hd, hle1, hle2, hacc => by
    have hte : t = e := by omega
    subst hte
    rw [unitSumGFGo, dite_eq_right (by omega)]
    have hsum0 : sumXor (fun i => xlo (lj.getD i 0)) t t 0 0 = 0 := by rw [sumXor, if_neg (by omega)]; rfl
    rw [hsum0, add_zero] at hacc
    rw [hacc]
    exact prepareGatherFactor_gf _ _ rfl rfl rfl rfl
  | d + 1, t, acc, hd, hle1, hle2, hacc => by
    have ht : t < e := by omega
    rw [unitSumGFGo, dite_eq_left ht]
    by_cases hlj : t < lj.size
    · rw [dite_eq_left hlj]; dsimp only
      by_cases hxp : lj[t] < xp.size
      · rw [dite_eq_left hxp]
        have hgf := hxp_eq lj[t] hxp
        have hnext := prepareGatherFactor_xor acc (xlo lj[t])
        have hr : (prepareGatherFactor acc).re ^^^ (xp[lj[t]]).re =
            (prepareGatherFactor (acc + xlo lj[t])).re := by rw [hgf, hnext]
        have hi : (prepareGatherFactor acc).im ^^^ (xp[lj[t]]).im =
            (prepareGatherFactor (acc + xlo lj[t])).im := by rw [hgf, hnext]
        have hrr : (prepareGatherFactor acc).reversedRe ^^^ (xp[lj[t]]).reversedRe =
            (prepareGatherFactor (acc + xlo lj[t])).reversedRe := by rw [hgf, hnext]
        have hri : (prepareGatherFactor acc).reversedIm ^^^ (xp[lj[t]]).reversedIm =
            (prepareGatherFactor (acc + xlo lj[t])).reversedIm := by rw [hgf, hnext]
        rw [hr, hi, hrr, hri]
        have hlj_get : lj.getD t 0 = lj[t] := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlj]
        have hacc' : (acc + xlo lj[t]) + sumXor (fun i => xlo (lj.getD i 0)) (t + 1) e 0 0 =
            sumXor (fun i => xlo (lj.getD i 0)) s0 e 0 0 := by
          rw [← hacc, add_assoc]
          congr 1
          rw [sumXor_eq_list, sumXor_eq_list, show e - t = (e - (t + 1)) + 1 by omega,
            List.range'_succ, List.map_cons, List.sum_cons, hlj_get]
        exact unitSumGFGo_eq lj xp xlo hxp_eq s0 e d (t + 1) (acc + xlo lj[t]) (by omega) (by omega) (by omega) hacc'
      · rw [dite_eq_right hxp, unitSumXorGo_eq lj xlo e (e - s0) s0 0 0 rfl]
    · rw [dite_eq_right hlj, unitSumXorGo_eq lj xlo e (e - s0) s0 0 0 rfl]

@[noinline] private def unitColSlow (g : GK) (xlo ylo : ℕ → FE2) (xp yp : Array GatherFactor) (c : ℕ) : U6 :=
  let s := g.co.getD c 0
  let e := g.co.getD (c + 1) 0
  let y := gatherFactorAt ylo yp (g.cw.getD c 0)
  let x := if s + 1 = e then gatherFactorAt xlo xp (g.lj.getD s 0)
    else prepareGatherFactor (unitSumXorGo g.lj xlo s e 0 0)
  multiplyGatherFactors y x

private theorem unitColSlow_eq (g : GK) (xlo ylo : ℕ → FE2) (xp yp : Array GatherFactor) (c : ℕ) :
    unitColSlow g xlo ylo xp yp c = g.unitColumn xlo ylo xp yp c := by
  unfold unitColSlow GK.unitColumn
  dsimp only
  rw [unitSumXorGo_eq g.lj xlo (g.co.getD (c + 1) 0) _ (g.co.getD c 0) 0 0 rfl]

@[specialize] private def unitColsGo (g : GK) (xlo ylo : ℕ → FE2) (xp yp : Array GatherFactor)
    (c e : ℕ) (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if hc : c < e then
    if hco1 : c + 1 < g.co.size then
      if hcw : c < g.cw.size then
        let w := g.cw[c]
        let s := g.co[c]'(by omega)
        let e1 := g.co[c + 1]
        if hyp : w < yp.size then
          if hs1 : s + 1 = e1 then
            if hlj : s < g.lj.size then
              let j := g.lj[s]
              if hxp : j < xp.size then
                let y := yp[w]
                let x := xp[j]
                unitColsGo g xlo ylo xp yp (c + 1) e
                  (l0 ^^^ bmul64 y.re x.re) (l1 ^^^ bmul64 y.im x.im) (lm ^^^ bmul64 y.mix x.mix)
                  (h0 ^^^ bmul64 y.reversedRe x.reversedRe) (h1 ^^^ bmul64 y.reversedIm x.reversedIm)
                  (hm ^^^ bmul64 y.reversedMix x.reversedMix)
              else
                let u := unitColSlow g xlo ylo xp yp c
                unitColsGo g xlo ylo xp yp (c + 1) e (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm)
                  (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
            else
              let u := unitColSlow g xlo ylo xp yp c
              unitColsGo g xlo ylo xp yp (c + 1) e (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm)
                (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
          else if hs2 : s + 2 = e1 then
            if hlj : s + 1 < g.lj.size then
              let j0 := g.lj[s]'(by omega)
              let j1 := g.lj[s + 1]
              if hxp0 : j0 < xp.size then
                if hxp1 : j1 < xp.size then
                  let y := yp[w]
                  let x0 := xp[j0]
                  let x1 := xp[j1]
                  let xr := x0.re ^^^ x1.re
                  let xi := x0.im ^^^ x1.im
                  let xrr := x0.reversedRe ^^^ x1.reversedRe
                  let xri := x0.reversedIm ^^^ x1.reversedIm
                  unitColsGo g xlo ylo xp yp (c + 1) e
                    (l0 ^^^ bmul64 y.re xr) (l1 ^^^ bmul64 y.im xi) (lm ^^^ bmul64 y.mix (xr ^^^ xi))
                    (h0 ^^^ bmul64 y.reversedRe xrr) (h1 ^^^ bmul64 y.reversedIm xri)
                    (hm ^^^ bmul64 y.reversedMix (xrr ^^^ xri))
                else
                  let u := unitColSlow g xlo ylo xp yp c
                  unitColsGo g xlo ylo xp yp (c + 1) e (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm)
                    (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
              else
                let u := unitColSlow g xlo ylo xp yp c
                unitColsGo g xlo ylo xp yp (c + 1) e (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm)
                  (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
            else
              let u := unitColSlow g xlo ylo xp yp c
              unitColsGo g xlo ylo xp yp (c + 1) e (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm)
                (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
          else if hsgt : s + 2 < e1 then
            let y := yp[w]
            let x := unitSumGFGo g.lj xp xlo s s e1 0 0 0 0
            unitColsGo g xlo ylo xp yp (c + 1) e
              (l0 ^^^ bmul64 y.re x.re) (l1 ^^^ bmul64 y.im x.im) (lm ^^^ bmul64 y.mix x.mix)
              (h0 ^^^ bmul64 y.reversedRe x.reversedRe) (h1 ^^^ bmul64 y.reversedIm x.reversedIm)
              (hm ^^^ bmul64 y.reversedMix x.reversedMix)
          else
            let u := unitColSlow g xlo ylo xp yp c
            unitColsGo g xlo ylo xp yp (c + 1) e (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm)
              (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
        else
          let u := unitColSlow g xlo ylo xp yp c
          unitColsGo g xlo ylo xp yp (c + 1) e (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm)
            (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
      else
        let u := unitColSlow g xlo ylo xp yp c
        unitColsGo g xlo ylo xp yp (c + 1) e (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm)
          (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
    else
      let u := unitColSlow g xlo ylo xp yp c
      unitColsGo g xlo ylo xp yp (c + 1) e (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm)
        (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
  else U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
termination_by e - c

private theorem unitColsGo_eq (g : GK) (xlo ylo : ℕ → FE2) (xp yp : Array GatherFactor)
    (hxp_eq : ∀ j (hj : j < xp.size), xp[j] = prepareGatherFactor (xlo j)) (e : ℕ) :
    ∀ (d c : ℕ) (l0 l1 lm h0 h1 hm : UInt64), e - c = d →
      unitColsGo g xlo ylo xp yp c e l0 l1 lm h0 h1 hm =
        (goSumU (g.unitColumn xlo ylo xp yp) c e l0 l1 lm h0 h1 hm).fin
  | 0, c, l0, l1, lm, h0, h1, hm, hd => by
    rw [unitColsGo, goSumU, dite_eq_right (by omega), if_neg (by omega)]
  | d + 1, c, l0, l1, lm, h0, h1, hm, hd => by
    have hc : c < e := by omega
    rw [unitColsGo, goSumU, dite_eq_left hc, if_pos hc]; dsimp only
    have hslow : ∀ u : U6, u = g.unitColumn xlo ylo xp yp c →
        unitColsGo g xlo ylo xp yp (c + 1) e (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm)
          (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm) =
        (goSumU (g.unitColumn xlo ylo xp yp) (c + 1) e
          (l0 ^^^ (g.unitColumn xlo ylo xp yp c).l0) (l1 ^^^ (g.unitColumn xlo ylo xp yp c).l1)
          (lm ^^^ (g.unitColumn xlo ylo xp yp c).lm) (h0 ^^^ (g.unitColumn xlo ylo xp yp c).h0)
          (h1 ^^^ (g.unitColumn xlo ylo xp yp c).h1) (hm ^^^ (g.unitColumn xlo ylo xp yp c).hm)).fin := by
      intro u hu; rw [hu]; exact unitColsGo_eq g xlo ylo xp yp hxp_eq e d (c + 1) _ _ _ _ _ _ (by omega)
    by_cases hco1 : c + 1 < g.co.size
    · rw [dite_eq_left hco1]
      by_cases hcw : c < g.cw.size
      · rw [dite_eq_left hcw]
        by_cases hyp : g.cw[c] < yp.size
        · rw [dite_eq_left hyp]
          have hco_c : g.co.getD c 0 = g.co[c]'(by omega) := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : c < g.co.size)]
          have hco_c1 : g.co.getD (c + 1) 0 = g.co[c + 1] := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hco1]
          have hcw_c : g.cw.getD c 0 = g.cw[c] := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hcw]
          by_cases hs1 : g.co[c]'(by omega) + 1 = g.co[c + 1]
          · rw [dite_eq_left hs1]
            by_cases hlj : g.co[c]'(by omega) < g.lj.size
            · rw [dite_eq_left hlj]
              by_cases hxp : g.lj[g.co[c]'(by omega)] < xp.size
              · rw [dite_eq_left hxp, unitColsGo_eq g xlo ylo xp yp hxp_eq e d (c + 1) _ _ _ _ _ _ (by omega)]
                have hcol : multiplyGatherFactors yp[g.cw[c]] xp[g.lj[g.co[c]'(by omega)]] =
                    g.unitColumn xlo ylo xp yp c := by
                  unfold GK.unitColumn gatherFactorAt
                  dsimp only
                  have hlj_s : g.lj.getD (g.co[c]'(by omega)) 0 = g.lj[g.co[c]'(by omega)] := by
                    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlj]
                  rw [hcw_c, dite_eq_left hyp, hco_c, hco_c1, ite_eq_left hs1, hlj_s, dite_eq_left hxp]
                rw [← hcol]; rfl
              · rw [dite_eq_right hxp]; exact hslow _ (unitColSlow_eq g xlo ylo xp yp c)
            · rw [dite_eq_right hlj]; exact hslow _ (unitColSlow_eq g xlo ylo xp yp c)
          · rw [dite_eq_right hs1]
            by_cases hs2 : g.co[c]'(by omega) + 2 = g.co[c + 1]
            · rw [dite_eq_left hs2]
              by_cases hlj : g.co[c]'(by omega) + 1 < g.lj.size
              · rw [dite_eq_left hlj]
                by_cases hxp0 : g.lj[g.co[c]'(by omega)]'(by omega) < xp.size
                · rw [dite_eq_left hxp0]
                  by_cases hxp1 : g.lj[g.co[c]'(by omega) + 1] < xp.size
                  · rw [dite_eq_left hxp1, unitColsGo_eq g xlo ylo xp yp hxp_eq e d (c + 1) _ _ _ _ _ _ (by omega)]
                    set s := g.co[c]'(by omega)
                    have hlj0 : g.lj.getD s 0 = g.lj[s]'(by omega) := by
                      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : s < g.lj.size)]
                    have hlj1 : g.lj.getD (s + 1) 0 = g.lj[s + 1] := by
                      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlj]
                    have hsum2 : sumXor (fun t => xlo (g.lj.getD t 0)) s (s + 2) 0 0 =
                        xlo (g.lj[s]'(by omega)) + xlo g.lj[s + 1] := by
                      rw [sumXor, if_pos (by omega), sumXor, if_pos (by omega), sumXor, if_neg (by omega)]
                      simp only [hlj0, hlj1, UInt64.zero_xor]
                      rfl
                    have hgf2 : prepareGatherFactor (xlo (g.lj[s]'(by omega)) + xlo g.lj[s + 1]) =
                        ⟨xp[g.lj[s]'(by omega)].re ^^^ xp[g.lj[s + 1]].re,
                         xp[g.lj[s]'(by omega)].im ^^^ xp[g.lj[s + 1]].im,
                         (xp[g.lj[s]'(by omega)].re ^^^ xp[g.lj[s + 1]].re) ^^^
                           (xp[g.lj[s]'(by omega)].im ^^^ xp[g.lj[s + 1]].im),
                         xp[g.lj[s]'(by omega)].reversedRe ^^^ xp[g.lj[s + 1]].reversedRe,
                         xp[g.lj[s]'(by omega)].reversedIm ^^^ xp[g.lj[s + 1]].reversedIm,
                         (xp[g.lj[s]'(by omega)].reversedRe ^^^ xp[g.lj[s + 1]].reversedRe) ^^^
                           (xp[g.lj[s]'(by omega)].reversedIm ^^^ xp[g.lj[s + 1]].reversedIm)⟩ := by
                      rw [prepareGatherFactor_xor, hxp_eq _ hxp0, hxp_eq _ hxp1]
                    have hcol : multiplyGatherFactors yp[g.cw[c]]
                        ⟨xp[g.lj[s]'(by omega)].re ^^^ xp[g.lj[s + 1]].re,
                         xp[g.lj[s]'(by omega)].im ^^^ xp[g.lj[s + 1]].im,
                         (xp[g.lj[s]'(by omega)].re ^^^ xp[g.lj[s + 1]].re) ^^^
                           (xp[g.lj[s]'(by omega)].im ^^^ xp[g.lj[s + 1]].im),
                         xp[g.lj[s]'(by omega)].reversedRe ^^^ xp[g.lj[s + 1]].reversedRe,
                         xp[g.lj[s]'(by omega)].reversedIm ^^^ xp[g.lj[s + 1]].reversedIm,
                         (xp[g.lj[s]'(by omega)].reversedRe ^^^ xp[g.lj[s + 1]].reversedRe) ^^^
                           (xp[g.lj[s]'(by omega)].reversedIm ^^^ xp[g.lj[s + 1]].reversedIm)⟩ =
                        g.unitColumn xlo ylo xp yp c := by
                      unfold GK.unitColumn gatherFactorAt
                      dsimp only
                      rw [hcw_c, dite_eq_left hyp, hco_c, hco_c1, ite_eq_right hs1, ← hs2, hsum2, hgf2]
                    rw [← hcol]; rfl
                  · rw [dite_eq_right hxp1]; exact hslow _ (unitColSlow_eq g xlo ylo xp yp c)
                · rw [dite_eq_right hxp0]; exact hslow _ (unitColSlow_eq g xlo ylo xp yp c)
              · rw [dite_eq_right hlj]; exact hslow _ (unitColSlow_eq g xlo ylo xp yp c)
            · rw [dite_eq_right hs2]
              by_cases hsgt : g.co[c]'(by omega) + 2 < g.co[c + 1]
              · rw [dite_eq_left hsgt, unitColsGo_eq g xlo ylo xp yp hxp_eq e d (c + 1) _ _ _ _ _ _ (by omega)]
                set s := g.co[c]'(by omega)
                set e1 := g.co[c + 1]
                have hgf : unitSumGFGo g.lj xp xlo s s e1 0 0 0 0 =
                    prepareGatherFactor (sumXor (fun t => xlo (g.lj.getD t 0)) s e1 0 0) := by
                  have h0 : (0 : UInt64) = (prepareGatherFactor 0).re := rfl
                  have h1 : (0 : UInt64) = (prepareGatherFactor 0).im := rfl
                  have h2 : (0 : UInt64) = (prepareGatherFactor 0).reversedRe := rfl
                  have h3 : (0 : UInt64) = (prepareGatherFactor 0).reversedIm := rfl
                  have he := unitSumGFGo_eq g.lj xp xlo hxp_eq s e1 (e1 - s) s 0 rfl (le_refl _) (by omega)
                    (zero_add _)
                  simpa only [← h0, ← h1, ← h2, ← h3] using he
                have hcol : multiplyGatherFactors yp[g.cw[c]] (unitSumGFGo g.lj xp xlo s s e1 0 0 0 0) =
                    g.unitColumn xlo ylo xp yp c := by
                  unfold GK.unitColumn gatherFactorAt
                  dsimp only
                  rw [hcw_c, dite_eq_left hyp, hco_c, hco_c1, ite_eq_right hs1, hgf]
                rw [← hcol]; rfl
              · rw [dite_eq_right hsgt]; exact hslow _ (unitColSlow_eq g xlo ylo xp yp c)
        · rw [dite_eq_right hyp]; exact hslow _ (unitColSlow_eq g xlo ylo xp yp c)
      · rw [dite_eq_right hcw]; exact hslow _ (unitColSlow_eq g xlo ylo xp yp c)
    · rw [dite_eq_right hco1]; exact hslow _ (unitColSlow_eq g xlo ylo xp yp c)

private def unitColsUGo (g : @& GK) (xlo ylo : ℕ → FE2) (xp yp : @& Array GatherFactor)
    (ljSz xpSz ypSz : USize)
    (hljSz : ljSz = USize.ofNat g.lj.size) (hxpSz : xpSz = USize.ofNat xp.size)
    (hypSz : ypSz = USize.ofNat yp.size)
    (hco32 : g.co.size < 1073741824) (hcw32 : g.cw.size < 1073741824)
    (hlj32 : g.lj.size < 1073741824) (hxp32 : xp.size < 1073741824) (hyp32 : yp.size < 1073741824)
    (e : ℕ) (he_co : e + 1 ≤ g.co.size) (he_cw : e ≤ g.cw.size)
    (c rem : USize) (hrem : c.toNat + rem.toNat = e)
    (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if h0r : rem == 0 then
    U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hc1 : (c + 1).toNat = c.toNat + 1 := usize_toNat_add_one c (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    let w := g.cw.uget c (by omega)
    let s := g.co.uget c (by omega)
    let e1 := g.co.uget (c + 1) (by omega)
    if hw32 : w < 1073741824 then
      let wU := USize.ofNat w
      if hyp : wU < ypSz then
        have hypN : w < yp.size := by
          have h1 := USize.lt_iff_toNat_lt.mp hyp
          rw [usize_toNat_ofNat_lt w (by omega), hypSz, usize_toNat_ofNat_lt yp.size (by omega)] at h1
          exact h1
        have hwU_lt : wU.toNat < yp.size := by
          rw [usize_toNat_ofNat_lt w (by omega)]; exact hypN
        if hs32 : s < 1073741824 then
          let sU := USize.ofNat s
          if hs1 : s + 1 = e1 then
            if hlj : sU < ljSz then
              have hljN : s < g.lj.size := by
                have h1 := USize.lt_iff_toNat_lt.mp hlj
                rw [usize_toNat_ofNat_lt s (by omega), hljSz, usize_toNat_ofNat_lt g.lj.size (by omega)] at h1
                exact h1
              have hsU_lt : sU.toNat < g.lj.size := by
                rw [usize_toNat_ofNat_lt s (by omega)]; exact hljN
              let j := g.lj.uget sU hsU_lt
              if hj32 : j < 1073741824 then
                let jU := USize.ofNat j
                if hxp : jU < xpSz then
                  have hxpN : j < xp.size := by
                    have h1 := USize.lt_iff_toNat_lt.mp hxp
                    rw [usize_toNat_ofNat_lt j (by omega), hxpSz, usize_toNat_ofNat_lt xp.size (by omega)] at h1
                    exact h1
                  have hjU_lt : jU.toNat < xp.size := by
                    rw [usize_toNat_ofNat_lt j (by omega)]; exact hxpN
                  let y := yp.uget wU hwU_lt
                  let x := xp.uget jU hjU_lt
                  unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                    hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
                    (l0 ^^^ bmul64 y.re x.re) (l1 ^^^ bmul64 y.im x.im) (lm ^^^ bmul64 y.mix x.mix)
                    (h0 ^^^ bmul64 y.reversedRe x.reversedRe) (h1 ^^^ bmul64 y.reversedIm x.reversedIm)
                    (hm ^^^ bmul64 y.reversedMix x.reversedMix)
                else
                  let u := unitColSlow g xlo ylo xp yp c.toNat
                  unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                    hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
                    (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
              else
                let u := unitColSlow g xlo ylo xp yp c.toNat
                unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                  hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
                  (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
            else
              let u := unitColSlow g xlo ylo xp yp c.toNat
              unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
                (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
          else if hs2 : s + 2 = e1 then
            let s1U := sU + 1
            have hs1U : s1U.toNat = s + 1 := by
              rw [usize_toNat_add_one sU (by rw [usize_toNat_ofNat_lt s (by omega)]; omega),
                usize_toNat_ofNat_lt s (by omega)]
            if hlj : s1U < ljSz then
              have hljN : s + 1 < g.lj.size := by
                have h1 := USize.lt_iff_toNat_lt.mp hlj
                rw [hs1U, hljSz, usize_toNat_ofNat_lt g.lj.size (by omega)] at h1
                exact h1
              have hsU_lt : sU.toNat < g.lj.size := by
                rw [usize_toNat_ofNat_lt s (by omega)]; omega
              have hs1U_lt : s1U.toNat < g.lj.size := by rw [hs1U]; exact hljN
              let j0 := g.lj.uget sU hsU_lt
              let j1 := g.lj.uget s1U hs1U_lt
              if hj01 : j0 < 1073741824 ∧ j1 < 1073741824 then
                let j0U := USize.ofNat j0
                let j1U := USize.ofNat j1
                if hxp0 : j0U < xpSz then
                  if hxp1 : j1U < xpSz then
                    have hxp0N : j0 < xp.size := by
                      have h1 := USize.lt_iff_toNat_lt.mp hxp0
                      rw [usize_toNat_ofNat_lt j0 (by omega), hxpSz, usize_toNat_ofNat_lt xp.size (by omega)] at h1
                      exact h1
                    have hxp1N : j1 < xp.size := by
                      have h1 := USize.lt_iff_toNat_lt.mp hxp1
                      rw [usize_toNat_ofNat_lt j1 (by omega), hxpSz, usize_toNat_ofNat_lt xp.size (by omega)] at h1
                      exact h1
                    have hj0U_lt : j0U.toNat < xp.size := by rw [usize_toNat_ofNat_lt j0 (by omega)]; exact hxp0N
                    have hj1U_lt : j1U.toNat < xp.size := by rw [usize_toNat_ofNat_lt j1 (by omega)]; exact hxp1N
                    let y := yp.uget wU hwU_lt
                    let x0 := xp.uget j0U hj0U_lt
                    let x1 := xp.uget j1U hj1U_lt
                    let xr := x0.re ^^^ x1.re
                    let xi := x0.im ^^^ x1.im
                    let xrr := x0.reversedRe ^^^ x1.reversedRe
                    let xri := x0.reversedIm ^^^ x1.reversedIm
                    unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                      hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
                      (l0 ^^^ bmul64 y.re xr) (l1 ^^^ bmul64 y.im xi) (lm ^^^ bmul64 y.mix (xr ^^^ xi))
                      (h0 ^^^ bmul64 y.reversedRe xrr) (h1 ^^^ bmul64 y.reversedIm xri)
                      (hm ^^^ bmul64 y.reversedMix (xrr ^^^ xri))
                  else
                    let u := unitColSlow g xlo ylo xp yp c.toNat
                    unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                      hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
                      (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
                else
                  let u := unitColSlow g xlo ylo xp yp c.toNat
                  unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                    hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
                    (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
              else
                let u := unitColSlow g xlo ylo xp yp c.toNat
                unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                  hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
                  (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
            else
              let u := unitColSlow g xlo ylo xp yp c.toNat
              unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
                (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
          else if hsgt : s + 2 < e1 then
            let y := yp.uget wU hwU_lt
            let x := unitSumGFGo g.lj xp xlo s s e1 0 0 0 0
            unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
              hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
              (l0 ^^^ bmul64 y.re x.re) (l1 ^^^ bmul64 y.im x.im) (lm ^^^ bmul64 y.mix x.mix)
              (h0 ^^^ bmul64 y.reversedRe x.reversedRe) (h1 ^^^ bmul64 y.reversedIm x.reversedIm)
              (hm ^^^ bmul64 y.reversedMix x.reversedMix)
          else
            let u := unitColSlow g xlo ylo xp yp c.toNat
            unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
              hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
              (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
        else
          unitColsGo g xlo ylo xp yp c.toNat e l0 l1 lm h0 h1 hm
      else
        let u := unitColSlow g xlo ylo xp yp c.toNat
        unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
          hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw (c + 1) (rem - 1) (by omega)
          (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
    else
      unitColsGo g xlo ylo xp yp c.toNat e l0 l1 lm h0 h1 hm
termination_by rem.toNat

private theorem unitColsUGo_eq (g : GK) (xlo ylo : ℕ → FE2) (xp yp : Array GatherFactor)
    (ljSz xpSz ypSz : USize)
    (hljSz : ljSz = USize.ofNat g.lj.size) (hxpSz : xpSz = USize.ofNat xp.size)
    (hypSz : ypSz = USize.ofNat yp.size)
    (hco32 : g.co.size < 1073741824) (hcw32 : g.cw.size < 1073741824)
    (hlj32 : g.lj.size < 1073741824) (hxp32 : xp.size < 1073741824) (hyp32 : yp.size < 1073741824)
    (e : ℕ) (he_co : e + 1 ≤ g.co.size) (he_cw : e ≤ g.cw.size) :
    ∀ (d : ℕ) (c rem : USize) (hrem : c.toNat + rem.toNat = e) (l0 l1 lm h0 h1 hm : UInt64),
      rem.toNat = d →
      unitColsUGo g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz hco32 hcw32 hlj32 hxp32 hyp32
          e he_co he_cw c rem hrem l0 l1 lm h0 h1 hm =
        unitColsGo g xlo ylo xp yp c.toNat e l0 l1 lm h0 h1 hm
  | 0, c, rem, hrem, l0, l1, lm, h0, h1, hm, hd => by
    have h0r : (rem == 0) = true := beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [hd, USize.toNat_zero]))
    rw [unitColsUGo, unitColsGo, dite_eq_left h0r, dite_eq_right (by omega)]
  | d + 1, c, rem, hrem, l0, l1, lm, h0, h1, hm, hd => by
    have hrem1 : 1 ≤ rem.toNat := by omega
    have h0r : (rem == 0) = false := beq_false_of_ne (fun h => by
      have := congrArg USize.toNat h; rw [USize.toNat_zero] at this; omega)
    have hc1 : (c + 1).toNat = c.toNat + 1 := usize_toNat_add_one c (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    have hlt : c.toNat < e := by omega
    have hco1 : c.toNat + 1 < g.co.size := by omega
    have hcw : c.toNat < g.cw.size := by omega
    rw [unitColsUGo, dite_eq_right (by simp [h0r])]
    dsimp only [Array.uget]
    set w := g.cw[c.toNat]
    set s := g.co[c.toNat]'(by omega)
    set e1 := g.co[(c + 1).toNat]'(by omega)
    by_cases hw32 : w < 1073741824
    · rw [dite_eq_left hw32]
      have hwU : (USize.ofNat w).toNat = w := usize_toNat_ofNat_lt w (by omega)
      have hyp_iff : (USize.ofNat w < ypSz) ↔ (w < yp.size) := by
        rw [USize.lt_iff_toNat_lt, hwU, hypSz, usize_toNat_ofNat_lt yp.size (by omega)]
      by_cases hyp : w < yp.size
      · have hypU : USize.ofNat w < ypSz := hyp_iff.mpr hyp
        rw [dite_eq_left hypU]
        by_cases hs32 : s < 1073741824
        · rw [dite_eq_left hs32]
          have hsU : (USize.ofNat s).toNat = s := usize_toNat_ofNat_lt s (by omega)
          have hs1U : (USize.ofNat s + 1).toNat = s + 1 := by
            rw [usize_toNat_add_one (USize.ofNat s) (by rw [hsU]; omega), hsU]
          rw [unitColsGo, dite_eq_left hlt, dite_eq_left hco1, dite_eq_left hcw, dite_eq_left hyp]
          dsimp only
          have he1' : e1 = g.co[c.toNat + 1] := by simp only [e1, hc1]
          by_cases hs1 : s + 1 = e1
          · have hs1' : s + 1 = g.co[c.toNat + 1] := by rw [← he1']; exact hs1
            rw [dite_eq_left hs1, dite_eq_left hs1']
            have hlj_iff : (USize.ofNat s < ljSz) ↔ (s < g.lj.size) := by
              rw [USize.lt_iff_toNat_lt, hsU, hljSz, usize_toNat_ofNat_lt g.lj.size (by omega)]
            by_cases hlj : s < g.lj.size
            · rw [dite_eq_left (hlj_iff.mpr hlj), dite_eq_left hlj]
              have hlj_eq : g.lj[(USize.ofNat s).toNat]'(by rw [hsU]; exact hlj) = g.lj[s] := by simp [hsU]
              set j := g.lj[(USize.ofNat s).toNat]'(by rw [hsU]; exact hlj)
              by_cases hj32 : j < 1073741824
              · rw [dite_eq_left hj32]
                have hjU : (USize.ofNat j).toNat = j := usize_toNat_ofNat_lt j (by omega)
                have hxp_iff : (USize.ofNat j < xpSz) ↔ (j < xp.size) := by
                  rw [USize.lt_iff_toNat_lt, hjU, hxpSz, usize_toNat_ofNat_lt xp.size (by omega)]
                by_cases hxp : j < xp.size
                · dsimp only [w, s, j] at hwU hsU hjU
                  simp only [hsU] at hjU
                  rw [dite_eq_left (hxp_iff.mpr hxp), dite_eq_left (by simpa [hlj_eq] using hxp)]
                  rw [unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                    hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
                  simp only [hwU, hsU, hjU, hc1]
                · rw [dite_eq_right (fun h => hxp (hxp_iff.mp h)),
                    dite_eq_right (by simpa [hlj_eq] using hxp),
                    unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                      hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
                  simp only [hc1]
              · rw [dite_eq_right hj32]
                by_cases hxp : g.lj[s] < xp.size
                · have hj_def : j = g.lj[s] := hlj_eq
                  exfalso; apply hj32; rw [hj_def]; omega
                · rw [dite_eq_right hxp,
                    unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                      hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
                  simp only [hc1]
            · rw [dite_eq_right (fun h => hlj (hlj_iff.mp h)), dite_eq_right hlj,
                unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                  hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
              simp only [hc1]
          · have hs1' : ¬ (s + 1 = g.co[c.toNat + 1]) := by rw [← he1']; exact hs1
            rw [dite_eq_right hs1, dite_eq_right hs1']
            by_cases hs2 : s + 2 = e1
            · have hs2' : s + 2 = g.co[c.toNat + 1] := by rw [← he1']; exact hs2
              rw [dite_eq_left hs2, dite_eq_left hs2']
              have hlj_iff : (USize.ofNat s + 1 < ljSz) ↔ (s + 1 < g.lj.size) := by
                rw [USize.lt_iff_toNat_lt, hs1U, hljSz, usize_toNat_ofNat_lt g.lj.size (by omega)]
              by_cases hlj : s + 1 < g.lj.size
              · rw [dite_eq_left (hlj_iff.mpr hlj), dite_eq_left hlj]
                have hj0_eq : g.lj[(USize.ofNat s).toNat]'(by rw [hsU]; omega) = g.lj[s]'(by omega) := by simp [hsU]
                have hj1_eq : g.lj[(USize.ofNat s + 1).toNat]'(by rw [hs1U]; exact hlj) = g.lj[s + 1] := by simp [hs1U]
                set j0 := g.lj[(USize.ofNat s).toNat]'(by rw [hsU]; omega)
                set j1 := g.lj[(USize.ofNat s + 1).toNat]'(by rw [hs1U]; exact hlj)
                by_cases hj01 : j0 < 1073741824 ∧ j1 < 1073741824
                · rw [dite_eq_left hj01]
                  have hj0U : (USize.ofNat j0).toNat = j0 := usize_toNat_ofNat_lt j0 (by omega)
                  have hj1U : (USize.ofNat j1).toNat = j1 := usize_toNat_ofNat_lt j1 (by omega)
                  have hxp0_iff : (USize.ofNat j0 < xpSz) ↔ (j0 < xp.size) := by
                    rw [USize.lt_iff_toNat_lt, hj0U, hxpSz, usize_toNat_ofNat_lt xp.size (by omega)]
                  have hxp1_iff : (USize.ofNat j1 < xpSz) ↔ (j1 < xp.size) := by
                    rw [USize.lt_iff_toNat_lt, hj1U, hxpSz, usize_toNat_ofNat_lt xp.size (by omega)]
                  by_cases hxp0 : j0 < xp.size
                  · conv_lhs => rw [dite_eq_left (hxp0_iff.mpr hxp0)]
                    conv_rhs => rw [dite_eq_left (by simpa [hj0_eq] using hxp0)]
                    by_cases hxp1 : j1 < xp.size
                    · dsimp only [w, s, j0, j1] at hwU hsU hs1U hj0U hj1U
                      simp only [hsU, hs1U] at hj0U hj1U
                      conv_lhs => rw [dite_eq_left (hxp1_iff.mpr hxp1)]
                      conv_rhs => rw [dite_eq_left (by simpa [hj1_eq] using hxp1)]
                      rw [unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                        hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
                      simp only [hwU, hsU, hs1U, hj0U, hj1U, hc1]
                    · conv_lhs => rw [dite_eq_right (fun h => hxp1 (hxp1_iff.mp h))]
                      conv_rhs => rw [dite_eq_right (by simpa [hj1_eq] using hxp1)]
                      rw [unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                          hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
                      simp only [hc1]
                  · conv_lhs => rw [dite_eq_right (fun h => hxp0 (hxp0_iff.mp h))]
                    conv_rhs => rw [dite_eq_right (by simpa [hj0_eq] using hxp0)]
                    rw [unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                        hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
                    simp only [hc1]
                · rw [dite_eq_right hj01]
                  by_cases hxp0 : g.lj[s]'(by omega) < xp.size
                  · by_cases hxp1 : g.lj[s + 1] < xp.size
                    · have hj0_def : j0 = g.lj[s]'(by omega) := hj0_eq
                      have hj1_def : j1 = g.lj[s + 1] := hj1_eq
                      exfalso; apply hj01; rw [hj0_def, hj1_def]; constructor <;> omega
                    · rw [dite_eq_left hxp0, dite_eq_right hxp1,
                        unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                          hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
                      simp only [hc1]
                  · rw [dite_eq_right hxp0,
                      unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                        hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
                    simp only [hc1]
              · rw [dite_eq_right (fun h => hlj (hlj_iff.mp h)), dite_eq_right hlj,
                  unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                    hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
                simp only [hc1]
            · have hs2' : ¬ (s + 2 = g.co[c.toNat + 1]) := by rw [← he1']; exact hs2
              rw [dite_eq_right hs2, dite_eq_right hs2']
              by_cases hsgt : s + 2 < e1
              · dsimp only [w] at hwU
                have hsgt' : s + 2 < g.co[c.toNat + 1] := by rw [← he1']; exact hsgt
                rw [dite_eq_left hsgt, dite_eq_left hsgt']
                rw [unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                  hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
                simp only [hwU, hc1]
              · have hsgt' : ¬ (s + 2 < g.co[c.toNat + 1]) := by rw [← he1']; exact hsgt
                rw [dite_eq_right hsgt, dite_eq_right hsgt',
                  unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
                    hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
                simp only [hc1]
        · rw [dite_eq_right hs32]
      · rw [dite_eq_right (fun h => hyp (hyp_iff.mp h)),
          unitColsGo, dite_eq_left hlt, dite_eq_left hco1, dite_eq_left hcw, dite_eq_right hyp,
          unitColsUGo_eq g xlo ylo xp yp ljSz xpSz ypSz hljSz hxpSz hypSz
            hco32 hcw32 hlj32 hxp32 hyp32 e he_co he_cw d (c + 1) (rem - 1) (by omega) _ _ _ _ _ _ (by omega)]
        simp only [hc1]
    · rw [dite_eq_right hw32]

@[specialize] def GK.valWUnitWithXY (g : GK) (fa xlo xhi ylo yhi : ℕ → FE2)
    (xp yp : Array GatherFactor) : FE2 :=
  sumArrU g.rows fun r => m2U (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l)))
    (sumU (fun h => m2U (yhi (g.gh.getD h 0))
      (let c := g.go.getD h 0
       let e := g.go.getD (h + 1) 0
       if hU : e < 1073741824 ∧ c ≤ e ∧ e + 1 ≤ g.co.size ∧ e ≤ g.cw.size ∧
           g.co.size < 1073741824 ∧ g.cw.size < 1073741824 ∧ g.lj.size < 1073741824 ∧
           xp.size < 1073741824 ∧ yp.size < 1073741824 then
         have hrem : (USize.ofNat c).toNat + (USize.ofNat (e - c)).toNat = e := by
           rw [usize_toNat_ofNat_lt c (by omega), usize_toNat_ofNat_lt (e - c) (by omega)]; omega
         unitColsUGo g xlo ylo xp yp (USize.ofNat g.lj.size) (USize.ofNat xp.size) (USize.ofNat yp.size)
           rfl rfl rfl hU.2.2.2.2.1 hU.2.2.2.2.2.1 hU.2.2.2.2.2.2.1 hU.2.2.2.2.2.2.2.1 hU.2.2.2.2.2.2.2.2
           e hU.2.2.1 hU.2.2.2.1 (USize.ofNat c) (USize.ofNat (e - c)) hrem 0 0 0 0 0 0
       else
         unitColsGo g xlo ylo xp yp c e 0 0 0 0 0 0))
      r.2.2.1 r.2.2.2)

theorem GK.valWUnitWithXY_eq (g : GK) (h : g.unitCoefficients = true) (fa xlo xhi ylo yhi : ℕ → FE2)
    (nx ny : ℕ) :
    g.valWUnitWithXY fa xlo xhi ylo yhi (prepareGather nx xlo) (prepareGather ny ylo) =
      g.valW fa xlo xhi ylo yhi := by
  unfold GK.valWUnitWithXY GK.valW
  rw [sumArrU_eq, ← Array.foldl_toList, foldl_add_eq, zero_add]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  have hxp_eq : ∀ j (hj : j < (prepareGather nx xlo).size),
      (prepareGather nx xlo)[j] = prepareGatherFactor (xlo j) := fun j hj => by
    have hj' := hj
    rw [prepareGather_eq_ofFn, Array.size_ofFn] at hj'
    simp only [prepareGather_eq_ofFn, Array.getElem_ofFn]
  have hcol : ∀ (s e : ℕ),
      (if hU : e < 1073741824 ∧ s ≤ e ∧ e + 1 ≤ g.co.size ∧ e ≤ g.cw.size ∧
          g.co.size < 1073741824 ∧ g.cw.size < 1073741824 ∧ g.lj.size < 1073741824 ∧
          (prepareGather nx xlo).size < 1073741824 ∧ (prepareGather ny ylo).size < 1073741824 then
        unitColsUGo g xlo ylo (prepareGather nx xlo) (prepareGather ny ylo)
          (USize.ofNat g.lj.size) (USize.ofNat (prepareGather nx xlo).size) (USize.ofNat (prepareGather ny ylo).size)
          rfl rfl rfl hU.2.2.2.2.1 hU.2.2.2.2.2.1 hU.2.2.2.2.2.2.1 hU.2.2.2.2.2.2.2.1 hU.2.2.2.2.2.2.2.2
          e hU.2.2.1 hU.2.2.2.1 (USize.ofNat s) (USize.ofNat (e - s)) (by
            rw [usize_toNat_ofNat_lt s (by omega), usize_toNat_ofNat_lt (e - s) (by omega)]; omega) 0 0 0 0 0 0
      else
        unitColsGo g xlo ylo (prepareGather nx xlo) (prepareGather ny ylo) s e 0 0 0 0 0 0) =
        sumU (g.unitColumn xlo ylo (prepareGather nx xlo) (prepareGather ny ylo)) s e := by
    intro s e
    split
    · rename_i hU
      rw [unitColsUGo_eq g xlo ylo (prepareGather nx xlo) (prepareGather ny ylo)
        (USize.ofNat g.lj.size) (USize.ofNat (prepareGather nx xlo).size) (USize.ofNat (prepareGather ny ylo).size)
        rfl rfl rfl hU.2.2.2.2.1 hU.2.2.2.2.2.1 hU.2.2.2.2.2.2.1 hU.2.2.2.2.2.2.2.1 hU.2.2.2.2.2.2.2.2
        e hU.2.2.1 hU.2.2.2.1 (e - s) (USize.ofNat s) (USize.ofNat (e - s)) _ 0 0 0 0 0 0
        (usize_toNat_ofNat_lt (e - s) (by omega)),
        usize_toNat_ofNat_lt s (by omega)]
      exact unitColsGo_eq g xlo ylo (prepareGather nx xlo) (prepareGather ny ylo) hxp_eq e _ s _ _ _ _ _ _ rfl
    · exact unitColsGo_eq g xlo ylo (prepareGather nx xlo) (prepareGather ny ylo) hxp_eq e _ s _ _ _ _ _ _ rfl
  simp only [hcol, fin_m2U_eq, sumU_eq, goSum_zero, GK.unitColumn_fin _ h, mulE_eq]

@[specialize] def GK.valWUnit (g : GK) (fa xlo xhi ylo yhi : ℕ → FE2) : FE2 :=
  g.valWUnitWithXY fa xlo xhi ylo yhi (prepareGather 2048 xlo) (prepareGather 2048 ylo)

theorem GK.valWUnit_eq (g : GK) (h : g.unitCoefficients = true) (fa xlo xhi ylo yhi : ℕ → FE2) :
    g.valWUnit fa xlo xhi ylo yhi = g.valW fa xlo xhi ylo yhi :=
  g.valWUnitWithXY_eq h fa xlo xhi ylo yhi 2048 2048

def twinOK (odd : Bool) (g : GK) : Bool :=
  g.okB && (g.l == 11) && (!odd || g.cw.all (fun w => decide (w + 1 < 2048))) && g.unitCoefficients

def evalTwin (odd : Bool) (g : GK) (fa : ℕ → FE2) (m b : List FE2) : FE2 :=
  let lx := kerF (m.take 11)
  let hx := kerF (m.drop 11)
  let ly := kerF (b.tail.take 11)
  let hy := kerF (b.tail.drop 11)
  let low := Array.ofFn (fun i : Fin 2048 => twinLow odd (b.headD 0) (fun j => ly.getD j 0) i)
  g.valWUnit fa (cubeAt (m.take 11) lx) (cubeAt (m.drop 11) hx)
    (fun w => low.getD w 0) (cubeAt (b.tail.drop 11) hy)

theorem evalTwin_eq (odd : Bool) (g : GK) (h : twinOK odd g = true)
    (fa : ℕ → FE2) (m b : List FE2) (hm : m.length = 20) (hb : b.length = 21) :
    evalTwin odd g fa m b =
      (((g.ents.flatMap (expandTwins odd)).map (qv fa (eqAtF m) (eqAtF b)))).sum := by
  unfold twinOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold evalTwin
  rw [GK.valWUnit_eq _ h.2]
  refine (GK.valW_factored_eq g h.1.1.1 fa m hm _ _ _ _ (twinWeight odd b)
    (fun i => by rw [h.1.1.2, cubeAt_ker])
    (fun i => by rw [h.1.1.2, cubeAt_ker]) ?_).trans ?_
  · intro c j hw
    let w := g.cw.getD c 0
    have hw' : w < 2048 := by simpa [w] using hw
    have hcarry (ho : odd = true) : w + 1 < 2048 := by
      have hall : g.cw.all (fun v => decide (v + 1 < 2048)) = true := by simpa [ho] using h.1.2
      by_cases hc : c < g.cw.size
      · have hmem : g.cw[c] ∈ g.cw.toList := by simp
        have hcheck := List.all_eq_true.mp (by simpa only [Array.all_toList] using hall) g.cw[c] hmem
        change g.cw.getD c 0 + 1 < 2048
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc, Option.getD_some]
        exact of_decide_eq_true hcheck
      · dsimp only [w]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_gt hc)]
        decide
    have hbs : 11 ≤ b.tail.length := by simp [hb]
    have hlen : (b.tail.take 11).length = 11 := by simp [hb]
    have lowFirst : (kerF (b.tail.take 11)).getD w 0 = eqAtF (b.tail.take 11) w := by
      apply kerF_getD
      rw [hlen]; exact hw'
    have lowNext (ho : odd = true) :
        (kerF (b.tail.take 11)).getD (w + 1) 0 = eqAtF (b.tail.take 11) (w + 1) := by
      apply kerF_getD
      rw [hlen]; exact hcarry ho
    let lo := Array.ofFn (fun i : Fin 2048 =>
      twinLow odd (b.headD 0) (fun j => (kerF (b.tail.take 11)).getD j 0) i)
    have hlower : lo.getD w 0 = twinLow odd (b.headD 0) (eqAtF (b.tail.take 11)) w := by
      have hsize : w < lo.size := by simpa [lo] using hw'
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsize, Option.getD_some]
      simp only [lo, Array.getElem_ofFn]
      cases odd <;> simp [twinLow, lowFirst, lowNext]
    change lo.getD w 0 * _ = _
    rw [hlower, cubeAt_ker]
    cases b with
    | nil => simp at hb
    | cons b₀ bs => exact twinWeight_split odd b₀ bs hbs w _ hw' hcarry
  · rw [sum_map_flatMap]
    exact congrArg List.sum (List.map_congr_left fun q _ => (expandTwins_val odd b fa (eqAtF m) q).symm)


/-- Attach a list of exact monomials to the table that the existing circuit
guard checks. The packed evaluator below uses the corresponding gathered twins. -/
def addPhiEntries (p : PT) (qs : List Q4) : PT :=
  { p with rk := ⟨p.rk.runs ++ (rkOf qs).runs⟩ }

private theorem rk_add_val (k k' : RK) (fa fs fw fcv : ℕ → FE2) (T : FE2) :
    (⟨k.runs ++ k'.runs⟩ : RK).valW fa fs fw fcv T =
      k.valW fa fs fw fcv T + k'.valW fa fs fw fcv T := by
  unfold RK.valW
  simp only [← Array.foldl_toList, Array.toList_append, List.foldl_append]
  rw [foldl_add_eq]
  simp only [foldl_add_eq, zero_add]

private theorem evalW8_addPhi (p : PT) (qs : List Q4) (m b : List FE2)
    (fa fs fcv fw : ℕ → FE2) (K11 B12 B11 MH BH : Array FE2) :
    (addPhiEntries p qs).evalW8 m b fa fs fcv fw K11 B12 B11 MH BH =
      p.evalW8 m b fa fs fcv fw K11 B12 B11 MH BH +
        (rkOf qs).valW fa fs fw fcv (twT b) := by
  simp only [PT.evalW8, addPhiEntries, PT.kval8, rk_add_val, add_assoc]

theorem eval8_addPhi (p : PT) (qs : List Q4) (pt : List FE2) (hlen : pt.length = 43) :
    (addPhiEntries p qs).eval8 pt =
      p.eval8 pt +
        (qs.map (qv (eqAtF (pt.take 2)) (eqAtF ((pt.drop 2).take 20)) (eqAtF (pt.drop 22)))).sum := by
  unfold PT.eval8
  rw [if_pos hlen, if_pos hlen]
  dsimp only
  rw [evalW8_addPhi]
  congr 1
  have hb : (pt.drop 22) ≠ [] := by
    intro he
    have h := congrArg List.length he
    simp [hlen] at h
  simp only [SEq.atI_eq, mkSEqF_eq, mkSEq_at]
  rw [RK.valW_eq _ _ _ _ _ _ (twin_al _ hb), rkOf_ents]
  have hfa : (fun o => if h : o < ((List.range 4).map fun o => eqAtF (pt.take 2) o).toArray.size then
      ((List.range 4).map fun o => eqAtF (pt.take 2) o).toArray[o] else eqAtF (pt.take 2) o) =
        eqAtF (pt.take 2) := by
    funext o
    split <;> simp
  rw [hfa]

def twinEntries (even odd : GK) : List Q4 :=
  even.ents.flatMap (expandTwins false) ++ odd.ents.flatMap (expandTwins true)

def pairedTable (p : PT) (even odd : GK) : PT :=
  addPhiEntries p (twinEntries even odd)

def evalPaired (p : PT) (even odd : GK) (pt : List FE2) : FE2 :=
  if pt.length = 43 then
    let a := pt.take 2
    let m := (pt.drop 2).take 20
    let b := pt.drop 22
    let fa := cubeAt a (kerF a)
    p.eval8 pt + evalTwin false even fa m b + evalTwin true odd fa m b
  else (pairedTable p even odd).eval8 pt

theorem evalPaired_eq (p : PT) (even odd : GK)
    (he : twinOK false even = true) (ho : twinOK true odd = true) (pt : List FE2) :
    evalPaired p even odd pt = (pairedTable p even odd).eval pt := by
  rw [← PT.eval8_eq]
  unfold evalPaired
  split
  · rename_i hlen
    dsimp only
    have hm : ((pt.drop 2).take 20).length = 20 := by simp [hlen]
    have hb : (pt.drop 22).length = 21 := by simp [hlen]
    rw [evalTwin_eq false even he _ _ _ hm hb, evalTwin_eq true odd ho _ _ _ hm hb]
    rw [pairedTable, eval8_addPhi p _ pt hlen]
    simp only [twinEntries, List.map_append, List.sum_append, add_assoc,
      show cubeAt (pt.take 2) (kerF (pt.take 2)) = eqAtF (pt.take 2) from funext (cubeAt_ker _)]
  · rfl

end Lvm6.V
end BroadLvm6VPhiPair

section BroadLvm6VPhiDiag
set_option autoImplicit false

namespace Lvm6.V

open Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- An aligned diagonal in the coefficient matrix. The stored indices
give the suffixes of its row and column blocks. -/
structure DiagGroup where
  log : Nat
  positions : Array (Nat × Nat)

def diagEntries (k : Nat) (x y : Nat) : List Q4 :=
  (List.range (2 ^ k)).flatMap fun j =>
    [⟨1, 0, j + 2 ^ k * x, j + 2 ^ k * y⟩,
     ⟨1, 1, j + 2 ^ k * x, j + 2 ^ k * y⟩,
     ⟨1, 2, j + 2 ^ k * x, j + 2 ^ k * y⟩]

def DiagGroup.ents (g : DiagGroup) : List Q4 :=
  g.positions.toList.flatMap fun xy => diagEntries g.log xy.1 xy.2

private theorem diagEntries_eval (k x y : Nat) (m b : List FE2) (fa : Nat → FE2)
    (hm : k ≤ m.length) (hb : k ≤ b.length) :
    ((diagEntries k x y).map (qv fa (eqAtF m) (eqAtF b))).sum =
      (fa 0 + fa 1 + fa 2) * (wPreH (hzip (m.take k) (b.take k)) (2 ^ k)).1 *
        (eqAtF (m.drop k) x * eqAtF (b.drop k) y) := by
  have mt : (m.take k).length = k := by simp [Nat.min_eq_left hm]
  have bt : (b.take k).length = k := by simp [Nat.min_eq_left hb]
  have h := congrArg Prod.fst (wPre_eq (m.take k) (b.take k) (2 ^ k) (mt.trans bt.symm) (by rw [mt]))
  rw [wPreH_eq, h]
  unfold diagEntries
  rw [sum_map_flatMap]
  simp only [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' : j < 2 ^ k := List.mem_range.mp hj
  simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qv, one_mul, add_zero]
  rw [eq_split m k j x hm hj', eq_split b k j y hb hj']
  ring

@[specialize] def DiagGroup.val (g : DiagGroup) (fa : Nat → FE2) (m b : List FE2)
    (mh bh : Array FE2) : FE2 :=
  let k := g.log
  let ms := segTab (sfSeg m) [k]
  let bs := segTab (sfSeg b) [k]
  let mx := kpair (m.drop 11) mh
  let bx := kpair (b.drop 11) bh
  let a := m2B (fa 0 + fa 1 + fa 2) (wPreH (hzip (m.take k) (b.take k)) (2 ^ k)).1
  let v := sumArrU g.positions fun xy =>
    m2U (sufT m ms mx k xy.1) (sufT b bs bx k xy.2)
  m2B a v

theorem DiagGroup.val_eq (g : DiagGroup) (fa : Nat → FE2) (m b : List FE2)
    (hm : 11 ≤ m.length) (hb : 11 ≤ b.length) (hgm : g.log ≤ m.length) (hgb : g.log ≤ b.length) :
    g.val fa m b (kerF (m.drop 11)) (kerF (b.drop 11)) =
      (g.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  unfold DiagGroup.val DiagGroup.ents
  rw [sum_map_flatMap]
  simp only [m2B_eq, Lvm.Typed.KT.m2_eq, sumArrU_eq, fin_m2U_eq, sufT_eq _ _ _ hm rfl, sufT_eq _ _ _ hb rfl]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro xy _
  exact (diagEntries_eval _ _ _ _ _ _ hgm hgb).symm

end Lvm6.V
end BroadLvm6VPhiDiag
