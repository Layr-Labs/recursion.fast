import FourCheckpointColumns
import LvmE2VGkrBase

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Protocol.KeccakGkr
open Lvm.E2V Finset

/-- Flat bit numbering used by the round and its transposed weight vector. -/
def gridPos (x : ZMod 5) (y : Fin 5) (z : ZMod 64) : ℕ := 64 * (x.val + 5*y.val) + z.val

def asGrid {F : Type} (w : ℕ → F) : LaneGrid F := fun x y z ↦ w (gridPos x y z)

def flatGrid {F : Type} (v : LaneGrid F) (p : ℕ) : F :=
  v (p / 64 : ℕ) ⟨p/320 % 5, Nat.mod_lt _ (by decide)⟩ (p : ℕ)

private theorem flat_gridPos {F : Type} (v : LaneGrid F) (x : ZMod 5) (y : Fin 5) (z : ZMod 64) :
    flatGrid v (gridPos x y z) = v x y z := by
  have hx := ZMod.val_lt x
  have hz := ZMod.val_lt z
  have hy := y.isLt
  unfold flatGrid gridPos
  congr 1
  · apply (ZMod.val_injective 5)
    rw [ZMod.val_natCast]
    omega
  · apply Fin.ext
    dsimp
    omega
  · apply (ZMod.val_injective 64)
    rw [ZMod.val_natCast]
    omega

private theorem gridPos_lt (x : ZMod 5) (y : Fin 5) (z : ZMod 64) : gridPos x y z < 1600 := by
  have hx := ZMod.val_lt x
  have hz := ZMod.val_lt z
  have hy := y.isLt
  unfold gridPos
  omega

private theorem flat_asGrid {F : Type} (w : ℕ → F) {p : ℕ} (hp : p < 1600) :
    flatGrid (asGrid w) p = w p := by
  unfold flatGrid asGrid gridPos
  simp only [ZMod.val_natCast]
  congr 1
  omega

variable {F : Type} [Field F] [CharP F 2]

private theorem col_asGrid (w : ℕ → F) (x : ZMod 5) (z : ZMod 64) :
    colParities (asGrid w) x z = colLF w x.val z.val := by
  simp only [colParities, asGrid, gridPos, colLF]
  exact Fin.sum_univ_eq_sum_range (fun y ↦ w (64 * (x.val + 5*y) + z.val)) 5

/-- At each flat position the certified theta transpose uses the two negative strides. -/
theorem grid_thetaT (w : ℕ → F) :
    asGrid (thetaTF w) = mixPass (-1) (-1) (asGrid w) := by
  funext x y z
  have hx := ZMod.val_lt x
  have hz := ZMod.val_lt z
  let p := gridPos x y z
  have hpx : p/64%5 = x.val := by dsimp [p, gridPos]; omega
  have hpz : p%64 = z.val := by dsimp [p, gridPos]; omega
  have h4 : (-1 : ZMod 5) = 4 := by decide
  have hm : x - 4 = x + 1 := by rw [sub_eq_add_neg, show -(4:ZMod 5) = 1 by decide]
  change thetaTF w p = _
  simp only [thetaTF, hpx, hpz, mixPass, mixColumns, parityPass, Pi.add_apply,
    sub_neg_eq_add, col_asGrid, h4, hm, ZMod.val_add, show (4:ZMod 5).val = 4 by decide,
    show (1:ZMod 5).val = 1 by decide, show (1:ZMod 64).val = 1 by decide]
  change w p + _ + _ = w p + (_ + _ + _ + _)
  have hc := CharTwo.add_self_eq_zero (colLF w x.val z.val)
  linear_combination -hc

/-- Public weights for a claim that crosses the linear part of a backward round. -/
def inverseRoundWeights (w : ℕ → F) : List F :=
  let v := unmixPass recoverWeights (asGrid w)
  (List.range 1600).map fun j ↦ flatGrid v (rhoPiSrc j)

private theorem g_inverseGrid (w : ℕ → F) :
    asGrid (gOfF (inverseRoundWeights w)) = unmixPass recoverWeights (asGrid w) := by
  funext x y z
  have hp := gridPos_lt x y z
  have hd := rhoPiDst_lt hp
  simp only [asGrid, gOfF, inverseRoundWeights, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hd, Option.map_some, Option.getD_some,
    rhoPiSrc_dst hp, flat_gridPos]

theorem transpose_inverse_weights [Finite F] (w : ℕ → F) {p : ℕ} (hp : p < 1600) :
    (linearTransposeF (inverseRoundWeights w)).getD p 0 = w p := by
  let inv := unmixPass (recoverWeights (F := F))
  let fw := mixPass (F := F) (-1) (-1)
  have left : Function.LeftInverse inv fw :=
    unmix_mix (-1) (-1) _ recover_weights
  obtain ⟨v, hv⟩ := Finite.surjective_of_injective left.injective (asGrid w)
  have right : fw (inv (asGrid w)) = asGrid w := by rw [← hv, left]
  rw [linearTransposeF_getD _ hp, ← flat_asGrid (thetaTF (gOfF (inverseRoundWeights w))) hp, grid_thetaT, g_inverseGrid]
  exact (congrArg (fun a ↦ flatGrid a p) right).trans (flat_asGrid _ hp)

theorem weighted_linear [Finite F] (w v : ℕ → F) :
    ∑ j ∈ range 1600, (inverseRoundWeights w).getD j 0 * LlinF v j =
    ∑ j ∈ range 1600, w j * v j := by
  rw [transposeF]
  exact sum_congr rfl fun j hj ↦ by rw [transpose_inverse_weights w (mem_range.mp hj)]

theorem weighted_bits [Finite F] (w : ℕ → F) (v : ℕ → Bool) :
    ∑ j ∈ range 1600, (inverseRoundWeights w).getD j 0 * bitF (Lb v j) =
    ∑ j ∈ range 1600, w j * bitF (v j) := by
  simpa only [bitF_Lb] using weighted_linear w (fun p ↦ bitF (v p))

end Lvm6.KBB.Four

namespace Lvm6.KBB.Four
open LeanVM.Protocol.KeccakGkr
open Finset

section
variable {F : Type} [Field F]

abbrev ColumnTable (K : Type) := Array (Array K)

/-- Materialize a whole pass before the next pass reads any column. -/
def columnTable (v : Columns F) : ColumnTable F :=
  Array.ofFn (n := 5) fun x => Array.ofFn (n := 64) fun z =>
    v (x.val : ZMod 5) (z.val : ZMod 64)

def columnAt (t : ColumnTable F) : Columns F := fun x z => (t.getD x.val #[]).getD z.val 0

theorem columnAt_table (v : Columns F) : columnAt (columnTable v) = v := by
  funext x z
  simp [columnAt,columnTable,Array.getD_eq_getD_getElem?,ZMod.val_lt]

def passTable (a : ZMod 5) (b : ZMod 64) (t : ColumnTable F) : ColumnTable F :=
  columnTable (parityPass a b (columnAt t))

def recoveredTable (t : ColumnTable F) : ColumnTable F :=
  let p := columnTable (reflectColumns (columnAt t))
  let q := passTable 128 128 (passTable 32 32 (passTable 16 16 (passTable 8 8
    (passTable 4 4 (passTable 2 2 (passTable 1 1 p))))))
  columnTable (reflectColumns (columnAt q))

theorem recoveredTable_eq (t : ColumnTable F) :
    columnAt (recoveredTable t) = recoverWeights (columnAt t) := by
  simp only [recoveredTable, passTable, columnAt_table, recoverWeights, recoverColumns]

def inverseWeightsArray (w : Array F) : Array F :=
  let g := asGrid (fun j => w.getD j 0)
  let c := columnTable (colParities g)
  let recovered := recoveredTable c
  let d := columnTable (columnAt recovered + columnAt c)
  ((List.range 1600).map fun j => flatGrid (mixColumns g (columnAt d)) (rhoPiSrc j)).toArray

theorem inverseWeightsArray_eq (w : Array F) :
    (inverseWeightsArray w).toList = inverseRoundWeights (fun j => w.getD j 0) := by
  simp only [inverseWeightsArray, columnAt_table, recoveredTable_eq, List.toList_toArray,
    inverseRoundWeights, unmixPass]

variable {G : Type} [Field G] (f : F →+* G)

private theorem parityMap (a : ZMod 5) (b : ZMod 64) (v : Columns F) :
    (fun x z => f (parityPass a b v x z)) = parityPass a b (fun x z => f (v x z)) := by
  funext x z
  simp only [parityPass, map_add]

private theorem recoverMap (v : Columns F) :
    (fun x z => f (recoverWeights v x z)) = recoverWeights (fun x z => f (v x z)) := by
  have hc : ∀ a : Columns F, (fun x z => f (recoverColumns a x z)) =
      recoverColumns (fun x z => f (a x z)) := by
    intro a
    unfold recoverColumns
    simp only [parityMap]
  exact congrArg reflectColumns (hc (reflectColumns v))

theorem inverseWeightsArray_map (w : Array F) :
    (inverseWeightsArray w).toList.map f = inverseRoundWeights (fun j => f (w.getD j 0)) := by
  rw [inverseWeightsArray_eq]
  unfold inverseRoundWeights
  simp only [List.map_map]
  apply List.map_congr_left
  intro j _
  let g := asGrid (fun j => w.getD j 0)
  let v := colParities g
  have hc : (fun x z => f (v x z)) = colParities (asGrid (fun j => f (w.getD j 0))) := by
    funext x z
    simp only [v,g,colParities,asGrid,map_sum]
  have hr := recoverMap f v
  rw [hc] at hr
  simp only [Function.comp_apply,flatGrid,unmixPass,mixColumns,Pi.add_apply,map_add]
  rw [← hr, ← hc]
  rfl
end
end Lvm6.KBB.Four
