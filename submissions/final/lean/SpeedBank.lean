import PrivateVerifier

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

/-- Tabulate the six plane bits together. The modular read also handles
short wire points, where multiple plane slots share the same weight. -/
private def planes (p : List FE2) :=
  let c := chunk p
  Array.ofFn fun i : Fin 64 => c.weights.getD (i.val%c.radix) 0

private theorem planes_eq (p : List FE2) :
    planes p = Array.ofFn (fun i : Fin 64 => eqAtFB p i.val) := by
  simp only [planes,chunk_ok,eqAtFB_eq]

/-- Share the conjugate chain of the two scalar multipliers across all rows.
The projection only consumes the first twelve bits of each endpoint. -/
def fastBuild (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (weights : Fin 32 → FE2) (cols : LaneColumns) : Ready :=
  let bottom := powerRows (sp.1.point.take 12).toArray
  let top := powerRows (sp.2.point.take 12).toArray
  let points := powerRows (o.ry.take 14).toArray
  let planeRows := powerRows (planes ((o.ry.take 14).drop 8))
  let plane := powerRows (Array.ofFn fun i : Fin 13 => eqAtFB (o.ry.drop 14) (32+i.val))
  let scalars := powerRows #[μ,mulE μ μ]
  let cache := Array.ofFn fun k : Fin 32 =>
    let s := scalars.getD k.val #[]
    let row : Part := ⟨cols k, endpoint false (bottom.getD k.val #[]).toList,
      endpoint true (top.getD k.val #[]).toList, s.getD 0 0, s.getD 1 0,
      planeWeight (plane.getD k.val #[]), (points.getD k.val #[]).toList,
      Carry.planeWeights (planeRows.getD k.val #[])⟩
    (weights k, row)
  ⟨cache,Array.size_ofFn ..⟩

theorem fastBuild_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (weights : Fin 32 → FE2) (cols : LaneColumns) :
    fastBuild sp o μ weights cols = Tables.cachedBuild sp o μ weights cols := by
  have getA (f : FE2 → FE2) (a b : FE2) : (#[a,b].map f).getD 0 0 = f a := by
    simp [Array.getD_eq_getD_getElem?]
  have getB (f : FE2 → FE2) (a b : FE2) : (#[a,b].map f).getD 1 0 = f b := by
    simp [Array.getD_eq_getD_getElem?]
  simp only [fastBuild,Tables.cachedBuild,planes_eq,powerRows_eq,getA,getB,Array.toList_map,
    List.map_take,mulE_eq]

end Packed674.Columns14.Internal
