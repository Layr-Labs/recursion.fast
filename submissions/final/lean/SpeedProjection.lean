import SpeedReuse
import SpeedTwist
import SpeedRows
import SpeedBank
import SpeedFaces
import PrivateVerifier
import SpeedStride

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

/-- Use the eight low-coordinate bits as a lookup instead of repeating
    their multilinear product on every limb. -/
def extraPart (extra : Extra) (k : Nat) (low : Chunk) (pages : Array FE2) : FE2 := Id.run do
  let bank := faceBank low
  let limb := fun i => m2B (low.weights.getD (i%low.radix) 0) (pages.getD (i/256) 0)
  let mut v : FE2 := 0
  for (a,c) in extra.terms do
    v := v + m2B c (readFace low pages bank a)
  for (i,c) in extra.raw do
    v := v + m2B c (limb i)
  return twist ((4-k)%4) v

def part (extra : Extra) (eq : Equation) (k : Nat) :=
  let ws := eq.alphas.toList
  extraPart extra k (chunk ((lowPoint ws).map (twist k))) (routedPages ws eq.poly k)

theorem part_eq (extra : Extra) (eq : Equation) :
    BEEP.sumFour (part extra eq) eq.lambda dualCoordinates.2.2 = project extra eq := by
  unfold project
  congr 1
  funext k
  simp only [part, extraPart, readFace_eq, m2B_mul, chunk_ok, eqAtFB_eq]

theorem sumFour_add (f g : Nat → FE2) (r s : FE2) :
    BEEP.sumFour (fun k => f k + g k) r s =
      BEEP.sumFour f r s + BEEP.sumFour g r s := by
  apply FE2.toE2_injective
  simp only [BEEP.sumFour_eq, FE2.toE2_add, mul_add, Finset.sum_add_distrib]

/-- Build each routed array once for the base and private projections. -/
def together (r : Packed674.Compact.Result) (extra : Extra) (eq : Equation) : FE2 :=
  let ws := eq.alphas.toList
  let cols := lookupBank (fastRows r.sp)
  let ready := fastBuild r.sp r.wire r.μ r.state.weights cols
  let cache := (reuse ready).read
  let sc := (ScalarRank.plan r.wire).read
  BEEP.sumFour (fun k =>
    let lo := (lowPoint ws).map (FaceTwist.applyTwist k)
    let ls := (eqTable ((ws.take 4).map (FaceTwist.applyTwist k))).read
    let top := (eqTable ((ws.drop 10).map (FaceTwist.applyTwist k))).read
    let vals := eq.poly.map (FaceTwist.applyTwist k)
    let pages := routedProducts routes ls top vals
    FaceTwist.applyTwist ((4-k)%4) (strideFactor sc cache r ready lo ls top vals pages) +
      extraPart extra k (chunk lo) pages)
    eq.lambda dualCoordinates.2.2

theorem together_eq (r : Packed674.Compact.Result) (extra : Extra) (eq : Equation) :
    together r extra eq = cachedProject r eq + project extra eq := by
  have h : part extra eq = fun k => extraPart extra k
      (chunk ((lowPoint eq.alphas.toList).map (twist k)))
      (routedPages eq.alphas.toList eq.poly k) := rfl
  unfold together
  simp only [reuse_eq]
  simp only [FaceTwist.applyTwist_eq, fastRows_eq, fastBuild_eq, strideFactor_eq, sumFour_add, cachedProject, factorTables, ← part_eq, h,
    routedProducts_eq, ← fastRoutes_eq, fastRoutes_def, routeArray]

end Packed674.Columns14.Internal
