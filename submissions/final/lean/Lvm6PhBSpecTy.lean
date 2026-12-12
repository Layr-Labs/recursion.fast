-- Shape B typed phase at the stack level: from doom of `TStackB` to doom of `claimsOnStackB` (the four region
-- claims and the lookup's read-sum and seed claims) and of the pointer slice claim on 23 variables. C12 H+: the typed
-- relation's second part is `PtrB`; the schedule and multiaffinity are in `Lvm6PhBSpecTyF`.
import Lvm6PhBClaims
import Lvm6TyFollows
import Lvm6KBridge
import Lvm6FormatP17B

/-!
# The typed phase of shape B on the stack

* `toPairBS q`, `holds_sOfB_toPairBS`, `holds_slice_sOfB_toPairBS`.
* `errsB_at : TErrsBH 1 εI 0`.
* `StaticB Ti tabs acc`, **`TStackB`**.
* `typedSpecOneB`, **`typedDoomB`** (doom of "every typed stack claim and the pointer slice claim hold ∧ R").
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 phiVarsE L6 colOf colOf_getD)
open Lvm.M3 (Tab)
open scoped ENNReal

/-! ## The pair of a stack -/

/-- **The candidate pair of a B stack** (`C_main` = the stack's `2^23` words; `C_rec` is not read: zero). -/
def toPairBS (q : Lvm6.Stack) : Column 23 × Column 18 := (colOf 23 q, colOf 18 fun _ ↦ 0)

/-- The B stack of a stack's candidate pair is the stack on its `2^23` words. -/
theorem sOfB_toPairBS (q : Lvm6.Stack) (x : Fin (2 ^ 23)) : sOfB (toPairBS q) x = q x :=
  colOf_getD q x.isLt

theorem holds_sOfB_toPairBS (c : Lvm6.StackClaim6) (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 23 c (sOfB (toPairBS q)) ↔ Lvm6.StackClaim6.Holds 23 c q := by
  unfold Lvm6.StackClaim6.Holds
  simp only [sOfB_toPairBS]

/-- A slice claim holds on the B stack of a stack's candidate pair iff it holds on the stack. -/
theorem holds_slice_sOfB_toPairBS (c : Lvm6.SliceClaim) (q : Lvm6.Stack) :
    c.Holds 23 (sOfB (toPairBS q)) ↔ c.Holds 23 q := by
  unfold Lvm6.SliceClaim.Holds
  simp only [sOfB_toPairBS]

/-! ## The typed claims give `OutTrueB` (the direction doom needs) -/

/-- **The typed stack claims give `OutTrueB`** (converse of `claimsB_of_outTrue`). -/
theorem outTrue_of_claimsB (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (hTi : Ti.Ok) (pB : List E2)
    (out : OutB) (q : Column 23 × Column 18)
    (h : ∀ c ∈ claimsOnStackB Ti out, Lvm6.StackClaim6.Holds 23 c (sOfB q)) (hp : out.ptr.Holds 23 (sOfB q)) :
    OutTrueB Ti pwA pwB pB out q := by
  simp only [claimsOnStackB, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨hsf, hsig, hcom, hks, hcl⟩ := h
  refine ⟨?_, ?_, ?_, ?_, hcl, hp⟩
  · rw [regB_eq Ti pwA pwB hTi pB q .sflat (by simp)]
    exact ((holds_regClaimB Ti .sflat out.ry2 _ _).mp hsf).symm
  · rw [regB_eq Ti pwA pwB hTi pB q .com (by simp)]
    exact ((holds_regClaimB Ti .com out.ry2 _ _).mp hcom).symm
  · rw [regB_eq Ti pwA pwB hTi pB q .sigma (by simp)]
    exact ((holds_regClaimB Ti .sigma out.ry2 _ _).mp hsig).symm
  · rw [regB_eq Ti pwA pwB hTi pB q .ks (by simp)]
    exact ((holds_regClaimB Ti .ks out.ry2 _ _).mp hks).symm

/-! ## The errors -/

/-- **Every group of the typed phase is admitted at one candidate**: `TErrsBH` at `L₀ = 1`, `εI`, `T = 0`. -/
theorem errsB_at : TErrsBH 1 Lvm6.Ty.εI 0 := by
  have hg0 : ∀ {c g : ℕ}, Lvm6.Params.admits c g = true → ((1 : ℕ) : ℝ≥0∞) * errG g c + 0 ≤ Lvm6.Ty.εI :=
    fun h ↦ by rw [add_zero, Nat.cast_one, one_mul]; exact Lvm6.Ty.errG_le_εI h
  exact ⟨hg0 (by decide), hg0 (by decide), hg0 (by decide), hg0 (by decide), hg0 (by decide),
    Lvm6.Ty.errG_le_εI (by decide), Lvm6.Ty.errG_le_εI (by decide), hg0 (by decide), hg0 (by decide)⟩

/-! ## The relation on a stack -/

/-- The static facts of a shape-B typed instance (`typedSpecInB`'s hypotheses). -/
structure StaticB (Ti : TInst6) (tabs : List Tab) (acc : List E2 × E2) : Prop where
  hτ : ∀ t ∈ tabs, t.τ ≤ LB.μ
  ok : Ti.Ok
  maps : Ti.MapsFit L6
  accLen : acc.1.length = phiVarsE

/-- **The typed relation of shape B on a stack**: both copies' wiring relations and the pointer relation `PtrB` on
its pair, and `acc_A` true. -/
def TStackB (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (tabs : List Tab) (acc : List E2 × E2)
    (pB : List E2) (q : Lvm6.Stack) : Prop :=
  (∃ hτ : ∀ t ∈ tabs, t.τ ≤ LB.μ, TGoodB Ti pwA pwB tabs hτ pB (toPairBS q)) ∧ AccOkA Ti acc

section Spec

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (tabs : List Tab) (acc : List E2 × E2)
  (pB : List E2)

open Classical in
/-- The typed phase on one subsingleton candidate set of stacks. -/
noncomputable def typedSpecOneB (hs : StaticB Ti tabs acc) (hpB : pB.length = phiVarsE) (R : Lvm6.Stack → Prop)
    (S : Set Lvm6.Stack) (hS : S.Subsingleton) :
    Spec (typedProgB Ti pwA pwB tabs acc pB)
      (fun h ↦ (∃ W, firstWord h = some W) ∧ Doomed (fun _ ↦ S) (fun q ↦ TStackB Ti pwA pwB tabs acc pB q ∧ R q) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out (toPairBS q) ∧ R q) h) Lvm6.εI 0 0 := by
  let S' : Set (Column 23 × Column 18) := toPairBS '' S
  let R' : Column 23 × Column 18 → Prop := fun p ↦ ∃ q ∈ S, toPairBS q = p ∧ R q
  have hfin : S'.Finite := (hS.image toPairBS).finite
  have hcard : S'.ncard ≤ 1 := by
    have := hfin.to_subtype
    exact (Set.ncard_le_one_iff_subsingleton).mpr (hS.image toPairBS)
  refine (typedSpecInB Ti pwA pwB tabs hs.hτ acc pB R' S' hcard hfin hs.ok hs.maps hs.accLen hpB Lvm6.εI_lt_one
    errsB_at).mono (fun h hp ↦ ⟨hp.1, fun p hp' hA ↦ ?_⟩)
    (fun out h hD q hqS hq ↦ hD (toPairBS q) ⟨q, hqS, rfl⟩ ⟨hq.1, q, hqS, rfl, hq.2⟩) le_rfl le_rfl le_rfl
  obtain ⟨q', hq'S, hq'p, hRq'⟩ := hA.2.1
  exact hp.2 q' hq'S ⟨⟨⟨hs.hτ, by rw [hq'p]; exact hA.1⟩, hA.2.2⟩, hRq'⟩

open Classical in
/-- **The typed phase of shape B at the stack level**: on candidate sets fixed and subsingleton along `G`,
on histories with a commitment, doom of `TStackB ∧ R` becomes doom of "every typed stack claim and the pointer slice
claim hold ∧ R". -/
noncomputable def typedDoomB (hs : StaticB Ti tabs acc) (hpB : pB.length = phiVarsE)
    (C : List Ev → Set Lvm6.Stack) (R : Lvm6.Stack → Prop) (G : List Ev → Prop)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hsub : ∀ h, G h → (C h).Subsingleton)
    (hW : ∀ h, G h → ∃ W, firstWord h = some W) :
    Spec (typedProgB Ti pwA pwB tabs acc pB)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ TStackB Ti pwA pwB tabs acc pB q ∧ R q) h)
      (fun out h ↦ Doomed C (fun q ↦ ((∀ c ∈ claimsOnStackB Ti out, Lvm6.StackClaim6.Holds 23 c q) ∧
        out.ptr.Holds 23 q) ∧ R q) h)
      Lvm6.εI 0 0 := by
  let F : ∀ S : Set Lvm6.Stack, Spec (typedProgB Ti pwA pwB tabs acc pB)
      (fun h ↦ S.Subsingleton ∧ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ TStackB Ti pwA pwB tabs acc pB q ∧ R q) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out (toPairBS q) ∧ R q) h) Lvm6.εI 0 0 :=
    fun S ↦ if hS : S.Subsingleton then (typedSpecOneB Ti pwA pwB tabs acc pB hs hpB R S hS).mono
      (fun _ hp ↦ hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
    else Lvm6.Mb.specOfFalseG fun _ hp ↦ hS hp.1
  exact (Lvm.M3.Spec.glue C G hCG F).mono (fun h hp ↦ ⟨hp.1, hsub h hp.1, hW h hp.1, hp.2⟩)
    (fun out h hp q hq hA ↦ hp q hq ⟨outTrue_of_claimsB Ti pwA pwB hs.ok pB out (toPairBS q)
      (fun c hc ↦ (holds_sOfB_toPairBS c q).mpr (hA.1.1 c hc)) ((holds_slice_sOfB_toPairBS _ q).mpr hA.1.2), hA.2⟩)
    le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB
