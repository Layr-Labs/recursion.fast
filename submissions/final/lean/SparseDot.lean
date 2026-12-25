import SparseProjection

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def dotBasis (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : Columns) : Dot7 :=
  let dot := dotPrepared x sp o μ ts ds cols
  fun lo hi _ vs => sumRangeFE2 64 fun q =>
    let row := sparseRow hi vs q
    dot lo (bitsF q 6) row.toList row

theorem dotBasis_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (_hhi : hi.length = 6) :
    dotBasis x sp o μ ts ds (bank sp) lo hi vs.toList vs =
      dot7 (reindex (claimOfBHF (bundleBank sp o μ ts (bank sp)) [scalarOpt x o] (ringOutB1F ds)).f)
        lo hi vs.toList := by
  rw [sparse_projection _ _ _ _ hlo,dotBasis]
  dsimp only
  rw [sumRangeFE2_eq]
  exact sum_congr rfl fun q _ => dotPrepared_eq x sp o μ ts ds lo _ _ hlo (bitsF_length q 6)

def dotSparse := dotBasis

theorem dotSparse_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (_hhi : hi.length = 6) :
    dotSparse x sp o μ ts ds (bank sp) lo hi vs.toList vs =
      dot7 (reindex (claimOfBHF (bundleBank sp o μ ts (bank sp)) [scalarOpt x o] (ringOutB1F ds)).f)
        lo hi vs.toList :=
  dotBasis_eq x sp o μ ts ds lo hi vs hlo _hhi

end Packed674.Unified.Terminal.Grid
