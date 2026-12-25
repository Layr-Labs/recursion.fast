import PackedBEEPExpand

namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def kStep (st : Array FK × FK) (r : FK) : Array FK × FK :=
  (stretch st.1 (st.2*r⁻¹) (min st.1.size (132-st.1.size)),st.2*st.2+r*st.2)

def kBasis (rs : List FK) (x : FK) := (rs.foldl kStep (#[1],x)).1

def kRun (rs : Array FK) (x : FK) (poly : Array FE2) : FE2 := Id.run do
  let mut basis : Array FK := #[1]
  let mut w := x
  for (r,ir) in rs.map (fun r => (r,r⁻¹)) do
    let f := w * ir
    for j in [:min basis.size (132 - basis.size)] do
      basis := basis.push (basis[j]! * f)
    w := w*w + r*w
  let mut y : FE2 := 0
  for a in poly, v in basis do y := y + a.mulK v
  return y

private def zipFK (x : FE2) (st : FE2 × Subarray FK) : Id (ForInStep (FE2 × Subarray FK)) :=
  match Std.Stream.next? st.2 with
  | none => pure (.done st)
  | some (c,s') => pure (.yield (st.1 + x.mulK c,s'))

private theorem zipFK_eq : zipFK = zipStep FE2.mulK := by
  funext x st
  unfold zipFK zipStep
  cases h : Std.Stream.next? st.2 with
  | none => rfl
  | some a => cases a; rfl

theorem kRun_eq (rs : Array FK) (x : FK) (poly : Array FE2) :
    kRun rs x poly = (Id.run (forIn poly.toList
      ((0 : FE2),stream (kBasis rs.toList x) 0 (Nat.zero_le _)) (zipStep FE2.mulK))).1 := by
  have initialFact (v : Array FK) : (Std.toStream v : Subarray FK) = stream v 0 (Nat.zero_le _) := by
    change v.toSubarray 0 v.size = _
    simp [Array.toSubarray,stream]
  rw [← zipFK_eq]
  simp only [kRun,initialFact,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,← Array.forIn_toList,← List.range_eq_range',
    Array.toList_map,List.foldl_map,Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  rfl

end Packed674.BEEP
