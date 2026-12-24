import UnifiedGridSpec
import SparsePack001
import Lvm6VTwBTy
import Lvm6VTwBSp
import Lvm6VM2K

section ScopeUnifiedWireFast
namespace Packed674.Unified.Terminal.Wire
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Parameters LeanVM.Protocol.Compile
set_option autoImplicit false
set_option maxHeartbeats 650000

structure FastResult where
  ry : List FE2
  wEval : FE2
  coeff : FE2
  value : FE2

def FastResult.decode (r : FastResult) : Result :=
  ⟨⟨r.ry.map FE2.toE2, r.wEval.toE2⟩, r.coeff.toE2, r.value.toE2⟩

def fast (ev : List FE2 → FE2) : VF FastResult :=
  VF.bind fZero fun z =>
  VF.bind (fWireSumQ2B z.2) fun w =>
  VF.pure ⟨w.2.1.1, w.2.2, phiG4F ev w.1 (z.1 ++ w.2.1.1), w.2.1.2⟩

theorem twin {ly : Lay} {ev : List FE2 → FE2} (ok : PhiOk ev program ly) :
    TwinF FastResult.decode (phase ly) (fast ev) := by
  unfold phase fast
  refine tw_bind tw_zero fun z => ?_
  refine twP_bind (tw_wireSumQ2B z.2 _ rfl) fun w _ => ?_
  refine tw_pure ?_
  simp only [FastResult.decode, woD, scD, l2D, toE2_phiG4F ok, List.map_append]
  rw [← PhB.wireMES_single_eq_phiG4E]
  rfl

end Packed674.Unified.Terminal.Wire
end ScopeUnifiedWireFast

section ScopeUnifiedScalarFast
namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Placement
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def typedF (r p : List FE2) : FE2 :=
  ∑ y ∈ range (2^21), eqAtF r y * (address y).elim 0 (fun i => eqAtF p i)

theorem typedF_dec (r : List FE2) (p : List E2) :
    FE2.toE2 (typedF r (p.map FE2.ofE2)) = typedWeight (2^21) (r.map FE2.toE2) p := by
  rw [typedF, ← coe_tE, map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [coe_tE, toE2_mul', toE2_eqAtF, tapWeight]
  cases address y <;> simp only [Option.elim, toE2_zero', toE2_eqAtF, map_toE2_ofE2]

def knownF (x : Hdr) (r : List FE2) : FE2 :=
  ∑ y ∈ range (2^21), eqAtF r y * algebraMap K FE2 (known (publicWords x) y)

theorem knownF_dec (x : Hdr) (r : List FE2) :
    FE2.toE2 (knownF x r) = atPoint (2^21) (r.map FE2.toE2) (known (publicWords x)) := by
  rw [knownF, ← coe_tE, map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [coe_tE, toE2_mul', toE2_eqAtF, toE2_algebraMap]

def scalarF (x : Hdr) (o : Wire.FastResult) : FClaim :=
  if o.coeff = 0 then ⟨fun _ => 0, o.value⟩
  else liftTowerF ⟨typedF o.ry, o.value / o.coeff - knownF x o.ry - o.wEval⟩

theorem scalarF_dec (x : Hdr) (o : Wire.FastResult) :
    (scalarF x o).dec = scalar x o.decode := by
  unfold scalarF scalar Wire.FastResult.decode
  have hz : o.coeff.toE2 = 0 ↔ o.coeff = 0 := by rw [← toE2_zero', FE2.toE2_injective.eq_iff]
  simp only [hz]
  split
  · exact Prod.ext (funext fun _ => toE2_zero') rfl
  · rw [liftTowerF_dec]
    unfold Batch.scalar typedClaim
    apply congrArg liftTower
    simp only [FClaim.dec, typedF_dec, toE2_sub', FE2.toE2_div, knownF_dec]

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedScalarFast

section ScopeUnifiedWeightFast
namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Lvm6.KBB Lvm6.Ring32 Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
open LeanVM.Protocol.KeccakGkr (inState)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def Read.weightF (c : Nat) (p : List FE2) : Read → FE2
  | .tap i => eqPtF (bitsF (2*i+c) 21) p
  | .const _ => 0
  | .add a b => a.weightF c p + b.weightF c p

theorem Read.weightF_dec (r : Read) (c : Nat) (p : List E2) :
    (r.weightF c (p.map FE2.ofE2)).toE2 = r.weight c p := by
  induction r with
  | tap i =>
    rw [weightF, weight, toE2_eqPtF, map_toE2_ofE2]
    simpa only [← coe_tE] using congrArg (fun a => eqPt a p) (map_bitsF tE (2*i+c) 21)
  | const _ => exact toE2_zero'
  | add a b ha hb => rw [weightF, weight, toE2_add', ha, hb]

def physicalF (top : Bool) (claim : KClaimF) (k : Fin 32) (p : List FE2) :=
  ∑ i : Fin (2^21), spFrobWtBF 0 claim k (bitsF i.val 21) *
    (readAt top (i.val/2)).weightF (i.val%2) p

theorem physicalF_dec (top : Bool) (claim : KClaimF) (k : Fin 32) (p : List E2) :
    (physicalF top claim k (p.map FE2.ofE2)).toE2 = physicalWeight top claim.dec k p := by
  rw [physicalF, ← coe_tE, map_sum]
  unfold physicalWeight transpose
  refine sum_congr rfl fun i _ => ?_
  have h : (boolPt 21 i).map FE2.ofE2 = bitsF i.val 21 := by
    rw [Ty.boolPt_eq_bitsF, ← show (bitsF i.val 21 : List FE2).map FE2.toE2 = bitsF i.val 21 from by
      simpa only [← coe_tE] using map_bitsF tE i.val 21]
    simp [List.map_map, Function.comp_def, FE2.ofE2_toE2]
  rw [coe_tE, toE2_mul', Read.weightF_dec, ← h, toE2_spFrobWtBF]
  rfl

def planeTermF (y : Nat) (r : List FE2) (k : Fin 32) (p : List FE2) : FE2 :=
  if h : isBit y then
    let j : Fin 32 := ⟨y/page-32, by have := (bit_range h).1; omega⟩
    invFrobFE2 k.val (eqAtF r y) * tau32FE2 j * eqAtF p (2*bitBase+y%page)
  else 0

def planeF (r : List FE2) (k : Fin 32) (p : List FE2) :=
  ∑ y ∈ range (2^21), planeTermF y r k p

theorem planeF_dec (r : List FE2) (k : Fin 32) (p : List E2) :
    (planeF r k (p.map FE2.ofE2)).toE2 = planeWeight (2^21) (r.map FE2.toE2) k p := by
  rw [planeF, ← coe_tE, map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [coe_tE, planeTermF, planeTerm]
  split <;> simp only [toE2_mul', toE2_invFrobFE2, toE2_eqAtF, toE2_tau32FE2,
    map_toE2_ofE2, toE2_zero']

def paddingF (top : Bool) (claim : KClaimF) : FE2 :=
  claimSumB (if top then topStateOf 12 (column (fun _ => 0)) (output (fun _ => 0))
    else statesOfB (inState 12 (column (fun _ => 0))) 4) 12 claim.point claim.weights.toList

theorem paddingF_dec (top : Bool) (claim : KClaimF) :
    (paddingF top claim).toE2 = spongeValue top claim.dec (fun _ => 0) := by
  unfold paddingF spongeValue claimSumB
  rw [← coe_tE, map_sum]
  refine sum_congr rfl fun z _ => ?_
  split
  · rw [map_mul, map_sum, coe_tE, toE2_eqAtF]
    refine congrArg (_ * ·) (sum_congr rfl fun j _ => ?_)
    rw [toE2_mul', toE2_getD]
    simp only [KClaimF.dec, bitF, apply_ite FE2.toE2, toE2_one', toE2_zero']
  · exact map_zero tE

end Packed674.Unified.Terminal.Placement
end ScopeUnifiedWeightFast

section ScopeUnifiedCoefficient
namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Lvm6.KBB Lvm6.Ring32 Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def coeffRow (claim : KClaimF) (k : Fin 32) : List FE2 :=
  (claim.point.map (invFrobFE2 k.val)).take 12

private def laneTable (w : Array FE2) (c : Nat) : Array FE2 :=
  Array.ofFn (n := 25) fun l =>
    sumRangeFE2 64 fun z => FE2.mulK (w.getD (64*l.val+z) 0) (sigma32FK c z)

private theorem laneTable_eq (w : Array FE2) (c l : Nat) (hc : c < 2) (hl : l < 25) :
    (laneTable w c).getD l 0 = encKF w.toList l c := by
  rw [laneTable,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem
      (by simpa only [Array.size_ofFn] using hl),Option.getD_some,Array.getElem_ofFn,
      sumRangeFE2_eq,encKF,sum_tau32_encodeTW_FE2 _ c hc]
  simp only [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,Array.getElem?_toList]

/-- Partial application builds two 25-lane tables shared by all six segments. -/
def coeffCol (claim : KClaimF) (k : Fin 32) : Nat → Nat → FE2 :=
  let w := claim.weights.map (invFrobFE2 k.val)
  let a := laneTable w 0
  let b := laneTable w 1
  let seg := (claim.point.map (invFrobFE2 k.val)).drop 12
  fun c o => if o < 150 then eqAtFB seg (o/25) *
    (if c = 0 then a else b).getD (o%25) 0 else 0

theorem coeffCol_zero (claim : KClaimF) (k : Fin 32) (c o : Nat) (ho : 150 ≤ o) :
    coeffCol claim k c o = 0 := by
  simp only [coeffCol,ite_eq_right (not_lt.mpr ho)]

private theorem col_dec (claim : KClaimF) (k : Fin 32) (c o : Nat) (hc : c < 2) :
    (coeffCol claim k c o).toE2 = if o < 150 then
      eqAtF ((claim.dec.point.map (invFrobE2 k.val)).drop 12) (o/25) *
        SPB.encK (claim.dec.weights.map (invFrobE2 k.val)) (o%25) c
      else 0 := by
  have hp : (claim.point.map (invFrobFE2 k.val)).map FE2.toE2 =
      claim.dec.point.map (invFrobE2 k.val) := by
    simp only [KClaimF.dec,List.map_map]
    exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.val x
  have hw : (claim.weights.map (invFrobFE2 k.val)).toList.map FE2.toE2 =
      claim.dec.weights.map (invFrobE2 k.val) := by
    simp only [KClaimF.dec,Array.toList_map,List.map_map]
    exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.val x
  have hd (w : Array FE2) : (if c = 0 then laneTable w 0 else laneTable w 1) = laneTable w c := by
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl
  simp only [coeffCol,hd,laneTable_eq _ _ _ hc (Nat.mod_lt o (by decide : 0 < 25)),
    eqAtFB_eq,apply_ite FE2.toE2,toE2_zero',toE2_mul',toE2_eqAtF,List.map_drop,hp,toE2_encKF,hw]

private theorem collapse (f : Nat → Nat → Nat → Nat → E2)
    (x : E2) (c u o : Nat) (hc : c < 2) :
    (∑ a ∈ range 2, ∑ b ∈ range 29, ∑ m ∈ range 6, ∑ l ∈ range 25,
      f a b m l * (if c = a ∧ u = b ∧ o = 0+25*m+l then x else 0)) =
    if u < 29 ∧ o < 150 then f c u (o/25) (o%25) * x else 0 := by
  split_ifs with h
  · rw [sum_eq_single c]
    · rw [sum_eq_single u]
      · rw [sum_eq_single (o/25)]
        · rw [sum_eq_single (o%25)]
          · rw [ite_eq_left ⟨rfl,rfl,by omega⟩]
          · intro l hl hn
            rw [ite_eq_right (fun he => hn (by have := mem_range.mp hl; omega)),mul_zero]
          · exact fun hn => absurd (mem_range.mpr (Nat.mod_lt o (by decide : 0 < 25))) hn
        · intro m hm hn
          refine sum_eq_zero fun l hl => ?_
          rw [ite_eq_right (fun he => hn (by have := mem_range.mp hl; omega)),mul_zero]
        · exact fun hn => absurd (mem_range.mpr (by omega)) hn
      · intro b _ hn
        refine sum_eq_zero fun m _ => sum_eq_zero fun l _ => ?_
        rw [ite_eq_right (fun he => hn he.2.1.symm),mul_zero]
      · exact fun hn => absurd (mem_range.mpr h.1) hn
    · intro a _ hn
      refine sum_eq_zero fun b _ => sum_eq_zero fun m _ => sum_eq_zero fun l _ => ?_
      rw [ite_eq_right (fun he => hn he.1.symm),mul_zero]
    · exact fun hn => absurd (mem_range.mpr hc) hn
  · refine sum_eq_zero fun a _ => sum_eq_zero fun b hb => sum_eq_zero fun m hm =>
      sum_eq_zero fun l hl => ?_
    have := mem_range.mp hb
    have := mem_range.mp hm
    have := mem_range.mp hl
    rw [ite_eq_right (fun he => h (by omega)),mul_zero]

private theorem at_boolean (claim : KClaim E2) (k : Fin 32) (hc : claim.point.length = 15)
    (i : Fin (2^21)) :
    spFrobWtB 0 12 claim k (boolPt 21 i) =
      let pt := claim.point.map (invFrobE2 k.val)
      if i.val / 2 % 4096 < 3712 then
        eqAtF (pt.take 12) (i.val / 2 % 4096) *
          (if i.val / 2 / 4096 < 150 then
            eqAtF (pt.drop 12) (i.val / 2 / 4096 / 25) *
              SPB.encK (claim.weights.map (invFrobE2 k.val)) (i.val / 2 / 4096 % 25) (i.val%2)
          else 0)
      else 0 := by
  let pt := claim.point.map (invFrobE2 k.val)
  let w := claim.weights.map (invFrobE2 k.val)
  let x := i.val / 2 % 4096
  let o := i.val / 2 / 4096
  let f := fun c u m l => eqAtF ((pt.take 12).drop 7) u * eqAtF (pt.drop 12) m * SPB.encK w l c
  have hp : (pt.take 7).length = 7 := by simp [pt,hc]
  have sp (c : Nat) (hc : c ∈ range 2) (u : Nat) (hu : u ∈ range 29)
      (m : Nat) (hm : m ∈ range 6) (l : Nat) (hl : l ∈ range 25) :
      eqPt (bitsF c 1 ++ pt.take 7 ++ bitsF u 5 ++ bitsF (0+25*m+l) 8) (boolPt 21 i) =
        if i.val%2 = c ∧ x / 128 = u ∧ o = 0+25*m+l then eqAtF (pt.take 7) (x%128) else 0 :=
    eqPt_spFrob29_boolPt 12 (by decide) _ hp _ _ _ (mem_range.mp hc)
      (by have := mem_range.mp hu; omega)
      (by have := mem_range.mp hm; have := mem_range.mp hl; omega) i.val i.isLt
  have row : eqAtF (pt.take 12) x =
      eqAtF (pt.take 7) (x%128) * eqAtF ((pt.take 12).drop 7) (x/128) := by
    conv_lhs => rw [← List.take_append_drop 7 (pt.take 12), List.take_take,
      Nat.min_eq_left (by decide : 7 ≤ 12)]
    rw [eqAtF_append,hp,eqAtF_mod (pt.take 7),hp,show 2^7 = 128 by decide]
  change (∑ c ∈ range 2, ∑ u ∈ range 29, ∑ m ∈ range 6, ∑ l ∈ range 25,
      f c u m l * eqPt (bitsF c 1 ++ pt.take 7 ++ bitsF u 5 ++ bitsF (0+25*m+l) 8)
        (boolPt 21 i)) =
    if x < 3712 then eqAtF (pt.take 12) x *
      (if o < 150 then eqAtF (pt.drop 12) (o/25) * SPB.encK w (o%25) (i.val%2) else 0)
    else 0
  rw [sum_congr rfl fun c hc => sum_congr rfl fun u hu => sum_congr rfl fun m hm =>
      sum_congr rfl fun l hl => by rw [sp c hc u hu m hm l hl],
    collapse f _ _ _ _ (Nat.mod_lt i.val (by decide)),row]
  dsimp only [f]
  split_ifs <;> first | exfalso; omega | ring

theorem coefficient_eq (claim : KClaimF) (k : Fin 32) (hc : claim.point.length = 15)
    (i : Fin (2^21)) :
    spFrobWtBF 0 claim k (bitsF i.val 21) =
      if i.val / 2 % 4096 < 3712 then
        eqAtF (coeffRow claim k) (i.val / 2 % 4096) *
          coeffCol claim k (i.val % 2) (i.val / 2 / 4096)
      else 0 := by
  have h : (boolPt 21 i).map FE2.ofE2 = bitsF i.val 21 := by
    rw [Ty.boolPt_eq_bitsF, ← show (bitsF i.val 21 : List FE2).map FE2.toE2 = bitsF i.val 21 from by
      simpa only [← coe_tE] using map_bitsF tE i.val 21]
    simp [List.map_map, Function.comp_def, FE2.ofE2_toE2]
  have hp : (claim.point.map (invFrobFE2 k.val)).map FE2.toE2 =
      claim.dec.point.map (invFrobE2 k.val) := by
    simp only [KClaimF.dec,List.map_map]
    exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.val x
  apply FE2.toE2_injective
  rw [← h, toE2_spFrobWtBF, at_boolean _ _ (by simp [KClaimF.dec,hc])]
  simp only [coeffRow,apply_ite FE2.toE2,toE2_zero',toE2_mul',toE2_eqAtF,List.map_take,hp,
    col_dec _ _ _ _ (Nat.mod_lt i.val (by decide : 0 < 2))]

theorem coeffRow_length (claim : KClaimF) (k : Fin 32) (hc : claim.point.length = 15) :
    (coeffRow claim k).length = 12 := by simp [coeffRow,hc]

/-- The factorization requires exactly 12 row digits and three segment
    digits. Preserve the reference behavior on every other shape. -/
def coefficientOpt (claim : KClaimF) (k : Fin 32) : Fin (2^21) → FE2 :=
  if claim.point.length = 15 then
    let row := coeffRow claim k
    let col := coeffCol claim k
    fun i => if i.val / 2 % 4096 < 3712 then
      eqAtFB row (i.val / 2 % 4096) * col (i.val % 2) (i.val / 2 / 4096)
    else 0
  else fun i => spFrobWtBF 0 claim k (bitsF i.val 21)

theorem coefficientOpt_eq (claim : KClaimF) (k : Fin 32) (i : Fin (2^21)) :
    coefficientOpt claim k i = spFrobWtBF 0 claim k (bitsF i.val 21) := by
  rw [coefficientOpt]
  split
  next h => simp only [eqAtFB_eq,coefficient_eq _ _ h]
  · rfl

end Packed674.Unified.Terminal.Placement
end ScopeUnifiedCoefficient
