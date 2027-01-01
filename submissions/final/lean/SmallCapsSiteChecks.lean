-- Modified by the submitting authors to reuse checked SmallCaps static plan facts.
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem signedSiteChecks :
    ((opensTabP17.all (checkLanes signedPlan)) = true) ∧
    (signedPlan.zipIdx.all (fun p => !p.1.k.isOpen ||
      opensTabP17.any (fun o => o.i0 ≤ p.2 && p.2 < o.i0 + openWidths o)) = true) := by
  decide +kernel

theorem lanesChecked : (opensTabP17.all (checkLanes signedPlan)) = true := signedSiteChecks.1

/-- `kfix_sf_window`: behind a prefix `A` that ends at or before the opening `o`, the signed plan's window
at `o` is `o`'s layer entries (generic, so the kernel compares no concrete lists). -/
theorem kfix_sf_window (A R : List PE6) (o : Open6Q) (rest : List Open6Q) (hA : A.length ≤ o.i0)
    (hR : o.i0 ≤ A.length + R.length) :
    ((A ++ signedFrom A.length R (o :: rest)).drop o.i0).take ((1 + o.path) * o.t) =
      openingLayerEntries o := by
  have hl : (A ++ R.take (o.i0 - A.length)).length = o.i0 := by simp; omega
  simp only [signedFrom]
  rw [← List.append_assoc, ← List.append_assoc, List.append_assoc _ (openingLayerEntries o), List.drop_append,
    List.drop_of_length_le (by omega), hl, Nat.sub_self, List.drop_zero, List.nil_append, List.take_append,
    openingLayerEntries_length, List.take_of_length_le (by simp), Nat.sub_self, List.take_zero,
    List.append_nil]

/-- `kfix_sf_step`: one opening of the signed plan moves into the prefix. -/
theorem kfix_sf_step (A R : List PE6) (o : Open6Q) (rest : List Open6Q) (hA : A.length ≤ o.i0)
    (hR : o.i0 + (1 + o.path) * o.t ≤ A.length + R.length) :
    ∃ A' R' : List PE6, A'.length = o.i0 + (1 + o.path) * o.t ∧ A'.length + R'.length = A.length + R.length ∧
      A ++ signedFrom A.length R (o :: rest) = A' ++ signedFrom A'.length R' rest := by
  refine ⟨A ++ R.take (o.i0 - A.length) ++ openingLayerEntries o,
    R.drop (o.i0 - A.length + (1 + o.path) * o.t), ?_, ?_, ?_⟩
  · simp; omega
  · simp; omega
  · have e : (A ++ R.take (o.i0 - A.length) ++ openingLayerEntries o).length = o.i0 + (1 + o.path) * o.t := by
      simp; omega
    rw [e]; simp only [signedFrom, List.append_assoc]

/-- `kfix_kinds3`: for three disjoint ordered openings inside `P`, each window of the signed plan is its
layer entries, so `checkKinds` holds for each (generic, so the kernel compares no concrete lists). -/
theorem kfix_kinds3 (P : List PE6) (a b c : Open6Q) (hab : a.i0 + (1 + a.path) * a.t ≤ b.i0)
    (hbc : b.i0 + (1 + b.path) * b.t ≤ c.i0) (hc : c.i0 + (1 + c.path) * c.t ≤ P.length) :
    [a, b, c].all (checkKinds (signedFrom 0 P [a, b, c])) = true := by
  have k (o : Open6Q) (A : List PE6) (hw : (A.drop o.i0).take ((1 + o.path) * o.t) = openingLayerEntries o) :
      checkKinds A o = true := by
    unfold checkKinds openWidths; rw [hw]; exact beq_self_eq_true _
  have w0 := kfix_sf_window [] P a [b, c] (by simp) (by simp; omega)
  obtain ⟨A1, R1, l1, s1, e1⟩ := kfix_sf_step [] P a [b, c] (by simp) (by simp; omega)
  have w1 := kfix_sf_window A1 R1 b [c] (by omega) (by simp at s1; omega)
  obtain ⟨A2, R2, l2, s2, e2⟩ := kfix_sf_step A1 R1 b [c] (by omega) (by simp at s1; omega)
  have w2 := kfix_sf_window A2 R2 c [] (by omega) (by simp at s1; omega)
  have hs : signedFrom 0 P [a, b, c] = [] ++ signedFrom ([] : List PE6).length P [a, b, c] :=
    (List.nil_append _).symm
  rw [List.all_cons, List.all_cons, List.all_cons, List.all_nil, hs, k a _ w0, e1, k b _ w1, e2, k c _ w2]
  rfl

theorem kindsChecked : (opensTabP17.all (checkKinds signedPlan)) = true :=
  kfix_kinds3 planP17 _ _ _ (by decide) (by decide) (by decide +kernel)

theorem coverageChecked :
    signedPlan.zipIdx.all (fun (e, i) => !e.k.isOpen ||
      opensTabP17.any (fun o => o.i0 ≤ i && i < o.i0 + openWidths o)) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨e, i⟩ h
  exact List.all_eq_true.mp signedSiteChecks.2 (e, i) h

end Multiproof.SmallCaps
