import SixCheckpointFastClaims
import Subfield32TwinVTwBFast

set_option autoImplicit false

namespace Lvm6.KBB.Six.Fast
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3 Lvm6.V Lvm6.Ty Lvm6.PhB Lvm6.VBMulti Lvm6.Subfield32.Fast Finset

/-- The eight Boolean coordinates select one entry of the terminal evaluation table. -/
def cellDot (lo hi : List FE2) (sA : Array FE2) (a : ℕ) : FE2 :=
  m2B (m2B (eqAtFB lo a) (eqAtFB hi (a / 65536))) (sA.getD ((a / 256) % 256) 0)

theorem cellDot_eq (lo hi s : List FE2) (hl : lo.length = 8) (a : ℕ) :
    cellDot lo hi s.toArray a = dot8 (fun x => eqAtF x a) lo hi s := by
  let k := (a / 256) % 256
  have hk : k < 256 := Nat.mod_lt _ (by decide)
  have he (j : ℕ) (hj : j < 256) :
      eqAtF (lo ++ cubePtF 8 j ++ hi) a = if k = j then eqAtF lo a * eqAtF hi (a / 65536) else 0 := by
    rw [List.append_assoc, eqAtF_append,hl,eqAtF_append,cubePtF_length]
    norm_num only at *
    rw [Nat.div_div_eq_div_mul, show 256 * 256 = 65536 by decide, eqAtF_mod (cubePtF 8 j),
      cubePtF_length, cubePtF_eq_bitsF]
    change eqAtF lo a * (eqAtF (bitsF j 8 : List FE2) k * eqAtF hi (a / 65536)) = _
    rw [eqAtF_bitsF_lt (m := 8) (F := FE2) hj hk]
    by_cases h : k = j <;> simp only [← show k = a / 256 % 256 from rfl, h, ↓reduceIte,
      one_mul,zero_mul,mul_zero]
  unfold dot8
  rw [sumR_eq_sum']
  have hs := Finset.sum_congr (s₁ := Finset.range 256) rfl (fun j hj =>
    congrArg (· * s.getD j 0) (he j (Finset.mem_range.mp hj)))
  rw [hs]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_range,hk,ite_true,cellDot,m2B_mul,
    eqAtFB_eq,List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,k]

/-- A stored successor has zero weight on the reconstructed output and its message rows. -/
def middlePart (r sl lo hi : List FE2) (hiTab : Array FE2) (sP : List FE2) (sA sPA : Array FE2) : FE2 :=
  if r.length = 13 ∧ eqAtFB (sl.take 3) 7 = 0 then
    split53Dot8 (fun u => eqPtFB r u)
      (fun v => midWt9FB (sl.take 3) (sl.drop 3) (v.take 9)) lo hi sPA
  else cOutDot8D r sl lo hi hiTab sP sA sPA

theorem middlePart_eq (r sl lo hi : List FE2) (hiTab : Array FE2) (sP : List FE2) (sA sPA : Array FE2) :
    middlePart r sl lo hi hiTab sP sA sPA = cOutDot8D r sl lo hi hiTab sP sA sPA := by
  unfold middlePart
  split
  · rename_i h
    simp only [cOutDot8D, cOutPDot8, cOutMDot8, h.1, ite_true, h.2, m2B_mul, zero_mul, add_zero]
  · rfl

/-- For a fixed stored segment and a Boolean three-bit prefix only matching lanes contribute. -/
def selectedLanes (m j : ℕ) (rx ry high : Array FE2) : FE2 :=
  sumRangeFE2 25 fun l =>
    let cell := 25 * (m + 1) + l
    if cell % 8 = j then
      m2B (high.getD (cell / 8) 0) (m2B (rx.getD (l % 5) 0) (ry.getD (l / 5) 0))
    else 0

private theorem selectedLanes_eq (m j : ℕ) (hm : m < 8) (hj : j < 8) (xy hi : List FE2) :
    selectedLanes m j (eqArrB 3 (xy.take 3)) (eqArrB 3 (xy.drop 3)) (eqArrB 6 (hi.take 6)) =
      midWt9FB (bitsF m 3) xy ((cubePtF 3 j ++ hi).take 9) := by
  rw [midWt9FB_eq]
  unfold VBMulti.midWtMultiF
  have select (k : ℕ) (hk : k ∈ range 8) :
      eqAtF (bitsF m 3 : List FE2) k = if k = m then 1 else 0 :=
    eqAtF_bitsF_lt hm (mem_range.mp hk)
  rw [Finset.sum_eq_single m]
  rotate_left
  · intro k hk hkm
    rw [select k hk, if_neg hkm, zero_mul]
  · intro h
    exact (h (mem_range.mpr hm)).elim
  rw [select m (mem_range.mpr hm), if_pos rfl, one_mul]
  unfold selectedLanes
  rw [sumRangeFE2_eq]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' := mem_range.mp hl
  let c := 25 * (m + 1) + l
  have hv : (cubePtF 3 j ++ hi).take 9 = cubePtF 3 j ++ hi.take 6 := by
    rw [List.take_append]; simp [cubePtF_length, List.take_of_length_le]
  rw [hv,eqAtF_append,eqAtF_mod (cubePtF 3 j), cubePtF_length,cubePtF_eq_bitsF,
      eqAtF_bitsF_lt (F := FE2) hj (Nat.mod_lt _ (by decide))]
  change (if c % 8 = j then _ else _) = (if c % 8 = j then 1 else 0) * _ * _
  by_cases hc : c % 8 = j
  · simp only [hc, ite_true, m2B_mul, one_mul]
    rw [eqArrB_getD (n := 6) (hi.take 6) (i := c / 8) (by dsimp [c]; omega),
      eqArrB_getD (n := 3) (xy.take 3) (i := l % 5) (by omega),
      eqArrB_getD (n := 3) (xy.drop 3) (i := l / 5) (by omega)]
    rfl
  · simp only [hc, ite_false, zero_mul]

def middleIndex (m : ℕ) (r sl lo hi : List FE2) (hiTab : Array FE2)
    (sP : List FE2) (sA sPA : Array FE2) : FE2 :=
  if m < 7 ∧ r.length = 13 then
    let xy := sl.drop 3
    let rx := eqArrB 3 (xy.take 3)
    let ry := eqArrB 3 (xy.drop 3)
    let high := eqArrB 6 (hi.take 6)
    let a := Array.ofFn (n := 32) fun j => eqPtFB r (lo ++ cubePtF 5 j.val)
    sumRangeFE2 8 fun j => m2B (selectedLanes m j rx ry high)
      (sumRangeFE2 32 fun k => m2B (a.getD k 0) (sPA.getD (32 * j + k) 0))
  else middlePart r (segmentSelector m sl) lo hi hiTab sP sA sPA

private theorem middleIndex_eq (m : ℕ) (r sl lo hi : List FE2) (hiTab : Array FE2)
    (sP : List FE2) (sA sPA : Array FE2) :
    middleIndex m r sl lo hi hiTab sP sA sPA =
      middlePart r (segmentSelector m sl) lo hi hiTab sP sA sPA := by
  unfold middleIndex
  split
  · rename_i h
    have ht : (segmentSelector m sl).take 3 = bitsF m 3 := by
      unfold segmentSelector; rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
    have hd : (segmentSelector m sl).drop 3 = sl.drop 3 := by simp [segmentSelector,List.drop_append]
    have hz : eqAtFB (bitsF m 3) 7 = 0 := by
      rw [eqAtFB_eq,eqAtF_bitsF_lt (m := 3) (by omega) (by decide), if_neg (by omega)]
    simp only [middlePart, ht, hd, h.2, hz, and_self, ite_true,split53Dot8,sumRangeFE2_eq,m2B_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [selectedLanes_eq m j (by omega) (mem_range.mp hj)]
  · rfl

def middleDot (r sl lo hi : List FE2) (hiTab : Array FE2) (sP : List FE2) (sA sPA : Array FE2) : FE2 :=
  let wt := fun m => middleIndex m r sl lo hi hiTab sP sA sPA
  sumRangeFE2 4 (fun m => m2B (eqAtFB (sl.take 3) m) (wt m)) +
    m2B (segmentWeightF (sl.take 3) 4) (wt 4) + m2B (segmentWeightF (sl.take 3) 5) (wt 7)

theorem middleDot_eq (r sl lo hi s : List FE2) (v : FE2) (hl : lo.length = 8) (hh : hi.length = 6) :
    middleDot r sl lo hi (eqKernelAFB hi) (pushSA s.toArray).toList s.toArray (pushSA s.toArray) =
      dot8 (fastMiddle r sl v).f lo hi s := by
  simp only [middleDot,middleIndex_eq,middlePart_eq,fastMiddle,dot8_add,dot8_finsum,dot8_mul_left,sumRangeFE2_eq,m2B_mul,eqAtFB_eq,
    cOutDot8D_eq _ _ _ _ _ s 0 hl hh rfl]

/-- For each high cube index, the same polynomial intermediate sum serves all six middle terms. -/
private theorem sumRangeFE2_congr (n : Nat) (f g : Nat → FE2) (h : ∀ i < n, f i = g i) :
    sumRangeFE2 n f = sumRangeFE2 n g := by
  simp only [sumRangeFE2_eq]
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

private def middleSums (r lo : List FE2) (sPA : Array FE2) : Array FE2 :=
  let a := Array.ofFn (n := 32) fun j => eqPtFB r (lo ++ cubePtF 5 j.val)
  Array.ofFn (n := 8) fun j =>
    sumRangeFE2 32 fun k => m2B (a.getD k 0) (sPA.getD (32*j.val+k) 0)

private def storedDot (m : Nat) (rx ry high sums : Array FE2) : FE2 :=
  sumRangeFE2 8 fun j => m2B (selectedLanes m j rx ry high) (sums.getD j 0)

private theorem storedDot_eq (m : Nat) (hm : m < 8) (r xy lo hi : List FE2) (sPA : Array FE2) :
    storedDot m (eqArrB 3 (xy.take 3)) (eqArrB 3 (xy.drop 3)) (eqArrB 6 (hi.take 6))
        (middleSums r lo sPA) =
      split53Dot8 (fun u => eqPtFB r u)
        (fun v => midWt9FB (bitsF m 3) xy (v.take 9)) lo hi sPA := by
  simp only [storedDot, split53Dot8, sumRangeFE2_eq, middleSums]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [selectedLanes_eq m j hm hj', Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by simpa using hj'), Option.getD_some, Array.getElem_ofFn]

private def outputTail (r xy lo hi : List FE2) (hiTab lwTab : Array FE2) (s : List FE2)
    (sPA : Array FE2) : FE2 :=
  let wt : Nat → FE2 := fun l => lwTab.getD l 0
  let t2 := laneWDot8 wt r 200 25 9 lo hi hiTab s sPA +
    (m2B (eqAtFB (r.drop 6) 47) (laneWDot8 wt (blkPtF r 47 6) 200 25 9 lo hi hiTab s sPA) +
      m2B (eqAtFB (r.drop 10) 3) (laneWDot8 wt (blkPtF r 3 10) 200 25 9 lo hi hiTab s sPA) +
     (m2B (eqAtFB (r.drop 6) 111) (laneWDot8 wt (blkPtF r 111 6) 200 25 9 lo hi hiTab s sPA) +
      m2B (eqAtFB (r.drop 10) 7) (laneWDot8 wt (blkPtF r 7 10) 200 25 9 lo hi hiTab s sPA)))
  t2 + contShiftDot53R yVirtIvs r (fun v => laneXYFB xy [] 0 25 9 v) lo hi sPA

def sharedMiddle (r sl lo hi : List FE2) (hiTab : Array FE2) (sP : List FE2) (sA sPA : Array FE2) : FE2 :=
  if r.length = 13 then
    let xy := sl.drop 3
    let rx := eqArrB 3 (xy.take 3)
    let ry := eqArrB 3 (xy.drop 3)
    let high := eqArrB 6 (hi.take 6)
    let sums := middleSums r lo sPA
    let stored := fun m => storedDot m rx ry high sums
    let lw := Array.ofFn (n := 25) fun l => lwFB xy l.val
    let out := stored 7 + outputTail r xy lo hi hiTab lw sP sPA +
      cOutMDot8 r (segmentSelector 7 sl) lo hi lw sA
    sumRangeFE2 4 (fun m => m2B (eqAtFB (sl.take 3) m) (stored m)) +
      m2B (segmentWeightF (sl.take 3) 4) (stored 4) +
      m2B (segmentWeightF (sl.take 3) 5) out
  else middleDot r sl lo hi hiTab sP sA sPA

theorem sharedMiddle_eq (r sl lo hi : List FE2) (hiTab : Array FE2) (sP : List FE2) (sA sPA : Array FE2) :
    sharedMiddle r sl lo hi hiTab sP sA sPA = middleDot r sl lo hi hiTab sP sA sPA := by
  unfold sharedMiddle
  split
  · rename_i h
    have ht (m : Nat) : (segmentSelector m sl).take 3 = bitsF m 3 := by
      unfold segmentSelector; rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
    have hd (m : Nat) : (segmentSelector m sl).drop 3 = sl.drop 3 := by simp [segmentSelector,List.drop_append]
    have stored (m : Nat) (hm : m < 7) :
        storedDot m (eqArrB 3 ((sl.drop 3).take 3)) (eqArrB 3 ((sl.drop 3).drop 3))
          (eqArrB 6 (hi.take 6)) (middleSums r lo sPA) =
          middleIndex m r sl lo hi hiTab sP sA sPA := by
      unfold middleIndex
      simp only [hm,h,and_self,ite_true,storedDot,middleSums,sumRangeFE2_eq]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using Finset.mem_range.mp hj),
        Option.getD_some,Array.getElem_ofFn]
    have he7 : eqAtFB (bitsF 7 3) 7 = 1 := by
      rw [eqAtFB_eq,eqAtF_bitsF_lt (m:=3) (by decide) (by decide),if_pos rfl]
    dsimp only
    unfold middleDot
    rw [sumRangeFE2_congr 4 _ _ (fun j hj => congrArg (m2B _) (stored j (by omega))), stored 4 (by decide)]
    congr 2
    rw [storedDot_eq 7 (by decide)]
    simp only [middleIndex, middlePart, cOutDot8D, cOutPDot8, ht, hd, he7, h, outputTail,
      lt_irrefl, false_and, ite_false, one_ne_zero, and_false, ite_true, m2B_mul, one_mul, add_assoc]
  · rfl

def leafDot (a : AccOutF) (lo hi : List FE2) (sA : Array FE2) :=
  sumRangeFE2 86 fun l => m2B (leafCoefficient a l) (cellDot lo hi sA (leafAddress l 0) +
    m2B (FE2.ofE2 e2Y) (cellDot lo hi sA (leafAddress l 1)))

theorem leafDot_eq (a : AccOutF) (lo hi s : List FE2) (hl : lo.length = 8) :
    leafDot a lo hi s.toArray = dot8 (fastLeaf a).f lo hi s := by
  simp only [leafDot,fastLeaf,dot8_finsum,dot8_mul_left,dot8_add,sumRangeFE2_eq,m2B_mul,cellDot_eq _ _ _ hl]

/-- Prefix products give every nonzero denominator its inverse with one field inversion. -/
private def inverseBatch : List FE2 → FE2 → List FE2 × FE2
  | [], p => ([], p⁻¹)
  | x :: xs, p =>
    let factor := if x = 0 then 1 else x
    let (rest, inv) := inverseBatch xs (m2B p factor)
    ((if x = 0 then 0 else m2B p inv) :: rest, m2B factor inv)

private theorem inverseBatch_eq (xs : List FE2) (p : FE2) (hp : p ≠ 0) :
    inverseBatch xs p = (xs.map (·⁻¹), p⁻¹) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · simp [inverseBatch,hx,m2B_mul,ih p hp]
    · simp only [inverseBatch, hx, ite_false, m2B_mul, ih (p*x) (mul_ne_zero hp hx), List.map_cons]
      simp [mul_comm,mul_assoc,hp,hx]
      rw [mul_left_comm, mul_inv_cancel₀ hp, mul_one]

private def denom (a : AccOutF) (i : Nat) : FE2 :=
  match modeAt a (i/2) with
  | none => 1
  | some t => if i % 2 = 0 then 1+t else t

def accCoefficients (a : AccOutF) : Array (FE2 × FE2) :=
  let invs := (inverseBatch ((List.range 86).map (denom a)) 1).1.toArray
  Array.ofFn (n := 43) fun j =>
    let c := a.pt.getD j.val 0
    match modeAt a j.val with
    | none => (1+c,1)
    | some _ =>
      let u := m2B (1+c) (invs.getD (2*j.val) 0)
      (u,u + m2B c (invs.getD (2*j.val+1) 0))

private theorem accCoefficients_get (a : AccOutF) (j : Nat) (hj : j < 43) :
    (accCoefficients a).getD j (0,0) =
      (accCoeffU (modeAt a j) (a.pt.getD j 0), accCoeffV (modeAt a j) (a.pt.getD j 0)) := by
  unfold accCoefficients
  rw [inverseBatch_eq _ _ one_ne_zero]
  dsimp only
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hj), Option.getD_some,
    Array.getElem_ofFn]
  have atIdx (i : Nat) (hi : i < 86) :
      (((List.range 86).map (denom a)).map (·⁻¹)).toArray.getD i 0 = (denom a i)⁻¹ := by
    simp [Array.getD_eq_getD_getElem?, hi]
  cases h : modeAt a j with
  | none => rfl
  | some t =>
    rw [atIdx _ (by omega), atIdx _ (by omega)]
    simp [denom, Nat.add_div, h, m2B_mul, accCoeffU, accCoeffV]

def leafValue (a : AccOutF) (cs : Array (FE2 × FE2)) (eqs : Array FE2) :=
  a.leafV + sumRangeFE2 128 fun l =>
    m2B (eqs.getD l 0) (if l/2 < 43 then (cs.getD (l/2) (0,0)).1 else 1)

theorem leafValue_eq (a : AccOutF) :
    leafValue a (accCoefficients a) (eqArrB 7 a.zs) = (fastLeaf a).v := by
  unfold leafValue fastLeaf
  rw [sumRangeFE2_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have he := eqArrB_getD (n:=7) a.zs (i:=l) (by exact Finset.mem_range.mp hl)
  rw [m2B_mul,he]
  by_cases hj : l/2 < 43
  · simp [hj, accCoefficients_get a _ hj]
  · simp [hj]

def leafDotTab (cs : Array (FE2 × FE2)) (eqs : Array FE2) (lo hi : List FE2) (sA : Array FE2) :=
  sumRangeFE2 86 fun l => m2B (m2B (eqs.getD l 0) (cs.getD (l/2) (0,0)).2)
    (cellDot lo hi sA (leafAddress l 0) + m2B (FE2.ofE2 e2Y) (cellDot lo hi sA (leafAddress l 1)))

theorem leafDotTab_eq (a : AccOutF) (lo hi : List FE2) (sA : Array FE2) :
    leafDotTab (accCoefficients a) (eqArrB 7 a.zs) lo hi sA = leafDot a lo hi sA := by
  simp only [leafDotTab,leafDot,sumRangeFE2_eq]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' := Finset.mem_range.mp hl
  rw [accCoefficients_get _ _ (by omega), eqArrB_getD a.zs (by omega)]
  simp [leafCoefficient,m2B_mul]

def lanesDot (t : ℕ) (ry lo hi : List FE2) (sA : Array FE2) :=
  ∑ l ∈ Ico 15 101, m2B (eqAtFB ry (QD.pubBase base6.Ti + l)) (cellDot lo hi sA (accCell t l))

theorem lanesDot_eq (t : ℕ) (ry lo hi s : List FE2) (hl : lo.length = 8) :
    lanesDot t ry lo hi s.toArray = dot8 (fastLanes base6.Ti t ry) lo hi s := by
  have hd (I : Finset ℕ) (F : ℕ → List FE2 → FE2) :
      dot8 (fun x => ∑ i ∈ I, F i x) lo hi s = ∑ i ∈ I, dot8 (F i) lo hi s := by
    simp only [dot8,sumR_eq_sum',Finset.sum_mul]
    rw [Finset.sum_comm]
  change _ = dot8 (fun x => ∑ l ∈ Ico 15 101, eqAtF ry (QD.pubBase base6.Ti + l) * eqAtF x (accCell t l)) lo hi s
  simp only [lanesDot,hd,dot8_mul_left,m2B_mul,eqAtFB_eq,cellDot_eq _ _ _ hl]

def regionDot (o : OutBF) (lo hi : List FE2) (hiTab : Array FE2) (s : List FE2) (sA : Array FE2) :=
  let tx := [o.ry2.getD yVars 0]
  let ry := o.ry2.take yVars
  regTotalDot8 o.ry2 lo hi hiTab s sA + m2B (eqAtFB tx 0) (lanesDot 0 ry lo hi sA) +
    m2B (eqAtFB tx 1) (lanesDot 1 ry lo hi sA)

theorem regionDot_eq (o : OutBF) (lo hi s : List FE2) (hl : lo.length = 8) (hh : hi.length = 6) :
    regionDot o lo hi (eqKernelAFB hi) s s.toArray = dot8 (fastRegion base6.Ti o).f lo hi s := by
  simp only [regionDot,fastRegion,dot8_add,dot8_mul_left,m2B_mul,eqAtFB_eq,
    regTotalDot8_eq _ _ _ _ s 0 hl hh rfl,lanesDot_eq _ _ _ _ _ hl]

end Lvm6.KBB.Six.Fast
