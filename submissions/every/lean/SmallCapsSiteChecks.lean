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

-- M-hr: lanesChecked, kindsChecked, coverageChecked in one kernel evaluation (shared tables evaluated once); each is a projection.
private def checkLanesOffs (offsets : List Nat) (o : Open6Q) : Bool :=
  let base := offsets.getD o.i0 0
  let actual := (offsets.drop o.i0).take (openWidths o)
  let expected := (List.range (openWidths o)).map fun i => entryStart base o (i % o.t) (i / o.t)
  actual == expected

private theorem checkLanes_eq_offs (P : List PE6) (o : Open6Q) :
    checkLanes P o = checkLanesOffs ((offsL P 1).map (· / 8)) o := rfl

private theorem siteChecks_fast :
    (let offsets := (offsL signedPlan 1).map (· / 8)
     Plan2.opensTab2.all (checkLanesOffs offsets) = true) ∧
    ((Plan2.opensTab2.all (checkKinds signedPlan)) = true) ∧
    (signedPlan.zipIdx.all (fun (e, i) => !e.k.isOpen || Plan2.opensTab2.any (fun o => o.i0 ≤ i && i < o.i0 + openWidths o)) = true) := by
  decide +kernel

theorem siteChecks_all :
    ((Plan2.opensTab2.all (checkLanes signedPlan)) = true) ∧
    ((Plan2.opensTab2.all (checkKinds signedPlan)) = true) ∧
    (signedPlan.zipIdx.all (fun (e, i) => !e.k.isOpen || Plan2.opensTab2.any (fun o => o.i0 ≤ i && i < o.i0 + openWidths o)) = true) := by
  refine ⟨?_, siteChecks_fast.2.1, siteChecks_fast.2.2⟩
  simpa [checkLanes_eq_offs] using siteChecks_fast.1

theorem lanesChecked : (Plan2.opensTab2.all (checkLanes signedPlan)) = true :=
  siteChecks_all.1

theorem kindsChecked : (Plan2.opensTab2.all (checkKinds signedPlan)) = true :=
  siteChecks_all.2.1

theorem coverageChecked :
    signedPlan.zipIdx.all (fun (e, i) => !e.k.isOpen ||
      Plan2.opensTab2.any (fun o => o.i0 ≤ i && i < o.i0 + openWidths o)) = true :=
  siteChecks_all.2.2

end Multiproof.SmallCaps
