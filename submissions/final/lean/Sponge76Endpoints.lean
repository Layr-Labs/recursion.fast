import Sponge76Route
import PrivateLoops
import Batteries.Tactic.OpenPrivate
open private Packed674.Unified.Terminal.Placement.col_dec from SparsePack016
open private Packed674.Unified.Terminal.Grid.sum64 from SparseBank
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement
open Packed674.Shared.PrivateGrid (laneCoeff laneCoeff_eq limbCoeff)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
def choose (r : Result) (top : Bool) :=
  if top then r.core.sp.2 else r.core.sp.1
def side (e : EndpointPair) (top : Bool) := if top then e.top else e.bottom
theorem point_eq (r : Result) (top : Bool) (k : Fin 32)
    (len : (choose r top).point.length = 15) (i : Nat) :
    src (side ((endpoints r).read k.val) top) i =
      eqAtFB (coeffRow (choose r top) k) i := by
  have h : (coeffRow (choose r top) k).length = 12 := by simp [coeffRow,len]
  cases top <;>
    simp only [side,endpoints,endpointsWith,Array.getElem_ofFn,choose,↓reduceIte,Bool.false_eq_true,
      Nat.mod_eq_of_lt k.isLt,powerRows_eq,Array.toList_map,
      coeffRow,List.map_take] at * <;> exact src_eq _ _ h _
theorem scalars (r : Result) (k : Fin 32) :
    ((endpoints r).read k.val).mu = invFrobFE2 k.val r.core.μ ∧
    ((endpoints r).read k.val).scale = r.core.state.weights k := by
  simp only [endpoints,endpointsWith,Array.getElem_ofFn,Nat.mod_eq_of_lt k.isLt,powerRows_eq]
  simp [Array.getD_eq_getD_getElem?]
theorem columns (r : Result) (top : Bool) (k : Fin 32) :
    (side ((endpoints r).read k.val) top).col.read = coeffCol (choose r top) k := by
  have h := congrFun (lookupBank_eq r.core.sp) k
  rw [Grid.bank_eq] at h
  simp only [laneView] at h
  cases top <;>
    simp only [side,endpoints,endpointsWith,Array.getElem_ofFn,choose,↓reduceIte,Bool.false_eq_true,
      Nat.mod_eq_of_lt k.isLt,row,fastRows_eq]
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
theorem columns_dec (r : Result) (top : Bool) (k : Fin 32)
    (m l b : Nat) (hm : m < 6) (hl : l < 25) (hb : b < 2) :
    let c := (choose r top).dec
    let a := (side ((endpoints r).read k.val) top).col
    (a.seg.getD m 0 * (if b = 0 then a.left else a.right).getD l 0).toE2 =
      eqAtF ((c.point.map (invFrobE2 k.val)).drop 12) m *
      SPB.encK (c.weights.map (invFrobE2 k.val)) l b := by
  have h := Packed674.Unified.Terminal.Placement.col_dec (choose r top) k b (25*m+l) hb
  rw [← columns,LaneRow.read,ite_eq_left (by omega : 25*m+l < 150),
    ite_eq_left (by omega : 25*m+l < 150),m2B_mul,
    show (25*m+l)/25 = m by omega,show (25*m+l)%25=l by omega] at h
  exact h
theorem parent_lane (r : Result) (k : Fin 32) (j : Nat) (hj : j < 8) :
    ((endpoints r).read k.val).parentWeights.getD j (0,0) =
      (laneCoeff r.core.sp.1 j 0 k.val,laneCoeff r.core.sp.1 j 1 k.val) := by
  have eq (s : FK) (x : FE2) : (m2UK s.val x).fin = FE2.mulK x s := by
    rw [fin_m2UK_eq,fe2MulK_eq,mul_comm]
    rfl
  simp only [endpoints,endpointsWith,Array.getElem_ofFn,Nat.mod_eq_of_lt k.isLt,
    Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hj,
    Option.getD_some,RowSpeed.lane_eq,Packed674.Unified.Terminal.Grid.sum64,eq,sumRangeFE2_eq,laneCoeff,
    Packed674.Shared.PrivateGrid.fold_add]
theorem parent_dec (r : Result) (k : Fin 32) (j b : Nat) (hj : j < 8) (hb : b < 2) :
    let pair := ((endpoints r).read k.val).parentWeights.getD j (0,0)
    (if b = 0 then pair.1 else pair.2).toE2 = limbCoeff r.core.sp.1.dec j b k := by
  dsimp only
  rw [parent_lane _ _ _ hj,← laneCoeff_eq _ _ _ hj hb]
  interval_cases b <;> rfl
end
end Trial.Entry.Capture.Sponge
