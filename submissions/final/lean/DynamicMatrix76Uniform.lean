import DynamicMatrix76Dense
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
theorem Equivalent.row {es fs : List EntT} (h : Equivalent es fs)
    (z : Sparse.Memory) (i : Nat) :
    Sparse.row (formRows es) i z = Sparse.row (formRows fs) i z := by
  rw [form_delta,form_delta,h.table]
theorem dense_wiring (q : Program) (ly : Lay) (ok : ly.Ok q)
    (f : Forms) (z : Sparse.Memory)
    (sat : ∀ i, Sparse.row (formRows (distribute f (denseRows q ly))) i z = 0) :
    WiringRelE q ly (words (Sparse.lift (inverse f) z)) := by
  apply wiring q ly ok
  intro i
  have eq := (denseRows_equiv q ly).row (Sparse.lift (inverse f) z) i
  rw [form_delta,form_delta] at eq
  have same : Shared.table (generated q ly) (Sparse.lift (inverse f) z) =
      Shared.table (Ty.entsE q ly) (Sparse.lift (inverse f) z) := by
    funext k j
    exact ((generated_perm q ly ok).map _).sum_eq
  have h := sat i
  rw [distribute_ok,Sparse.row_pass,form_delta] at h
  rw [form_delta,same,← eq,h]
def RepresentsDense (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay) : Prop :=
  Equivalent (s.terms.map (Raw.apply (values a b)))
    (distribute (columns ly a b (move small)) (denseRows (child a b) ly))
theorem recover_dense (s : Inputs) (t : Template) (ok : s.accepts t = true)
    (small : Bool) (a b : Array Nat) (ly : {l : Lay // l.Ok (child a b)})
    (rep : RepresentsDense s small a b ly.val) (z : Sparse.Memory)
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val (words (Sparse.lift (inverse (columns ly.val a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  simp only [Inputs.accepts,Bool.and_eq_true] at ok
  obtain ⟨eq,products⟩ :=
    recover_compared t ok.1.1 (raw s.terms) s.release s.first s.second ok.2 a b z sat
  rw [raw_ok (values a b) s.terms ok.1.2] at eq
  refine ⟨dense_wiring _ _ ly.property _ _ ?_,products⟩
  intro i
  rw [← Equivalent.row rep]
  exact eq i
end Trial.Entry.DynamicMatrix.Child
