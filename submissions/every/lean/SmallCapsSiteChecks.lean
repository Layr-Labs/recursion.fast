import SmallCapsLayerStatic
import MultiproofCircuitLink
import Lvm6QltF

namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

def openWidths (o : Open6Q) : Nat := (1 + o.path) * o.t

/-- A shape check over two linear lists. The physical offsets are computed by
one pass over the signed plan before inspecting each opening's slice. -/
def checkLanes (P : List PE6) (o : Open6Q) : Bool :=
  let offsets := (offsL P 1).map (· / 8)
  let base := offsets.getD o.i0 0
  let actual := (offsets.drop o.i0).take (openWidths o)
  let expected := (List.range (openWidths o)).map fun i => entryStart base o (i % o.t) (i / o.t)
  actual == expected

def checkKinds (P : List PE6) (o : Open6Q) : Bool :=
  ((P.drop o.i0).take (openWidths o)) == openingLayerEntries o

theorem lanesChecked : (Plan2.opensTab2.all (checkLanes signedPlan)) = true := by
  decide +kernel

theorem kindsChecked : (Plan2.opensTab2.all (checkKinds signedPlan)) = true := by
  decide +kernel

theorem coverageChecked :
    signedPlan.zipIdx.all (fun (e, i) => !e.k.isOpen ||
      Plan2.opensTab2.any (fun o => o.i0 ≤ i && i < o.i0 + openWidths o)) = true := by
  decide +kernel

end Multiproof.SmallCaps
