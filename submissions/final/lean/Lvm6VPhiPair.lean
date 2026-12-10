import Lvm6VPhiE8
import LvmE2VWireKer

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

@[specialize] def GK.valWUnit (g : GK) (fa xlo xhi ylo yhi : ℕ → FE2) : FE2 :=
  let xp := prepareGather 2048 xlo
  let yp := prepareGather 2048 ylo
  sumArrU g.rows fun r => m2U (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l)))
    (sumU (fun h => m2U (yhi (g.gh.getD h 0)) (sumU (g.unitColumn xlo ylo xp yp) (g.go.getD h 0) (g.go.getD (h + 1) 0)))
      r.2.2.1 r.2.2.2)

theorem GK.valWUnit_eq (g : GK) (h : g.unitCoefficients = true) (fa xlo xhi ylo yhi : ℕ → FE2) :
    g.valWUnit fa xlo xhi ylo yhi = g.valW fa xlo xhi ylo yhi := by
  unfold GK.valWUnit GK.valW
  rw [sumArrU_eq, ← Array.foldl_toList, foldl_add_eq, zero_add]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  simp only [fin_m2U_eq, sumU_eq, goSum_zero, GK.unitColumn_fin _ h, mulE_eq]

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
