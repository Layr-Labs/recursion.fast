-- Shape B typed phase at the stack level (`M = 22`, zero Hotwire, zero mini-bus):
-- from doom of `TStackB` to doom of `claimsOnStackB` (`[regionTotalB]`) on 22 variables.
import Lvm6PhBClaims
import Lvm6TyFollows
import Lvm6KBridge
import Lvm6FormatP17B

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 phiVarsE colOf colOf_getD)
open scoped ENNReal

/-! ## The pair of a stack (`M = 22`) -/

/-- **The candidate pair of a B stack** (`C_main` = the stack's `2^22` words; `C_rec` unused: zero). -/
def toPairBS (q : Lvm6.Stack) : Column 22 × Column 16 := (colOf 22 q, colOf 16 fun _ ↦ 0)

/-- The B stack of a stack's candidate pair is the stack on its `2^22` words. -/
theorem sOfB_toPairBS (q : Lvm6.Stack) (x : Fin (2 ^ 22)) : sOfB (toPairBS q) x = q x :=
  colOf_getD q x.isLt

theorem holds_sOfB_toPairBS (c : Lvm6.StackClaim6) (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 22 c (sOfB (toPairBS q)) ↔ Lvm6.StackClaim6.Holds 22 c q := by
  unfold Lvm6.StackClaim6.Holds
  simp only [sOfB_toPairBS]

theorem sWOf_holds_toPairBS (c : Lvm6.SliceClaim) (q : Lvm6.Stack) :
    c.Holds 22 (sOfB (toPairBS q)) ↔ c.Holds 22 q := by
  unfold Lvm6.SliceClaim.Holds
  simp only [sOfB_toPairBS]

/-! ## The typed claims + `W = h42` slice claim give `OutTrueB` -/

theorem outTrue_of_claimsB (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (hTi : Ti.Ok) (hC : ComRegOk Ti)
    (pB : List E2) (out : OutB) (hry : out.ry2.length = yVars + 1) (q : Column 22 × Column 16)
    (hsW : (sWOf out).Holds 22 (sOfB q))
    (h : ∀ c ∈ claimsOnStackB Ti out, Lvm6.StackClaim6.Holds 22 c (sOfB q)) :
    OutTrueB Ti pwA pwB pB out q :=
  holds_regionTotalB_and_sW Ti pwA pwB hTi hC pB out hry q (h _ List.mem_cons_self) hsW

/-! ## The errors -/

/-- **Every group of the typed phase is admitted at one candidate**: `TErrsB` at `L₀ = 1`, `εI`, `T = 0`. -/
theorem errsB_at : TErrsB 1 Lvm6.Ty.εI 0 := by
  have hg0 : ∀ {c g : ℕ}, Lvm6.Params.admits c g = true → ((1 : ℕ) : ℝ≥0∞) * errG g c + 0 ≤ Lvm6.Ty.εI :=
    fun h ↦ by rw [add_zero, Nat.cast_one, one_mul]; exact Lvm6.Ty.errG_le_εI h
  exact ⟨hg0 (by decide), hg0 (by decide), hg0 (by decide), hg0 (by decide),
    Lvm6.Ty.errG_le_εI (by decide), zero_le⟩

/-! ## The relation on a stack -/

/-- The static facts of a shape-B typed instance (`typedSpecInB` + `W = h42` `ComRegOk` hypotheses). -/
structure StaticB (Ti : TInst6) (acc : List E2 × E2) : Prop where
  ok : Ti.Ok
  accLen : acc.1.length = phiVarsE
  comReg : ComRegOk Ti

/-- **The typed relation of shape B on a stack**: both copies' wiring relations and `acc_A` true. -/
def TStackB (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (acc : List E2 × E2)
    (pB : List E2) (q : Lvm6.Stack) : Prop :=
  TGoodB Ti pwA pwB pB (toPairBS q) ∧ AccOkA Ti acc

section Spec

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (acc : List E2 × E2) (pB : List E2)

open Classical in
/-- The typed phase on one subsingleton candidate set of stacks. -/
noncomputable def typedSpecOneB (hs : StaticB Ti acc) (hpB : pB.length = phiVarsE) (R : Lvm6.Stack → Prop)
    (S : Set Lvm6.Stack) (hS : S.Subsingleton) :
    Spec (typedProgB Ti pwA pwB acc pB)
      (fun h ↦ (∃ W, firstWord h = some W) ∧ Doomed (fun _ ↦ S) (fun q ↦ TStackB Ti pwA pwB acc pB q ∧ R q) h)
      (fun out h ↦ out.ry2.length = yVars + 1 ∧
        Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out (toPairBS q) ∧ R q) h) Lvm6.εI 0 0 := by
  let S' : Set (Column 22 × Column 16) := toPairBS '' S
  let R' : Column 22 × Column 16 → Prop := fun p ↦ ∃ q ∈ S, toPairBS q = p ∧ R q
  have hfin : S'.Finite := (hS.image toPairBS).finite
  have hcard : S'.ncard ≤ 1 := by
    have := hfin.to_subtype
    exact (Set.ncard_le_one_iff_subsingleton).mpr (hS.image toPairBS)
  refine (typedSpecInB Ti pwA pwB acc pB R' S' hcard hs.ok hs.accLen hpB errsB_at).mono
    (fun h hp ↦ ⟨hp.1, fun p hp' hA ↦ ?_⟩)
    (fun out h hD ↦ ⟨hD.1, fun q hqS hq ↦ hD.2 (toPairBS q) ⟨q, hqS, rfl⟩ ⟨hq.1, q, hqS, rfl, hq.2⟩⟩)
    le_rfl le_rfl le_rfl
  obtain ⟨q', hq'S, hq'p, hRq'⟩ := hA.2.1
  exact hp.2 q' hq'S ⟨⟨by rw [hq'p]; exact hA.1, hA.2.2⟩, hRq'⟩

open Classical in
/-- **The typed phase of shape B at the stack level**: on candidate sets fixed and subsingleton along `G`,
doom of `TStackB ∧ R` becomes doom of "`sWOf` holds ∧ every typed stack claim holds ∧ R". -/
noncomputable def typedDoomB (hs : StaticB Ti acc) (hpB : pB.length = phiVarsE)
    (C : List Ev → Set Lvm6.Stack) (R : Lvm6.Stack → Prop) (G : List Ev → Prop)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hsub : ∀ h, G h → (C h).Subsingleton)
    (hW : ∀ h, G h → ∃ W, firstWord h = some W) :
    Spec (typedProgB Ti pwA pwB acc pB)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ TStackB Ti pwA pwB acc pB q ∧ R q) h)
      (fun out h ↦ Doomed C (fun q ↦ (sWOf out).Holds 22 q ∧
        (∀ c ∈ claimsOnStackB Ti out, Lvm6.StackClaim6.Holds 22 c q) ∧ R q) h)
      Lvm6.εI 0 0 := by
  let F : ∀ S : Set Lvm6.Stack, Spec (typedProgB Ti pwA pwB acc pB)
      (fun h ↦ S.Subsingleton ∧ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ TStackB Ti pwA pwB acc pB q ∧ R q) h)
      (fun out h ↦ out.ry2.length = yVars + 1 ∧
        Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out (toPairBS q) ∧ R q) h) Lvm6.εI 0 0 :=
    fun S ↦ if hS : S.Subsingleton then (typedSpecOneB Ti pwA pwB acc pB hs hpB R S hS).mono
      (fun _ hp ↦ hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hS hp.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  exact (Lvm.M3.Spec.glue C G hCG F).mono (fun h hp ↦ ⟨hp.1, hsub h hp.1, hW h hp.1, hp.2⟩)
    (fun out h hp q hq hA ↦ hp.2 q hq ⟨outTrue_of_claimsB Ti pwA pwB hs.ok hs.comReg pB out hp.1 (toPairBS q)
      ((sWOf_holds_toPairBS (sWOf out) q).mpr hA.1)
      (fun c hc ↦ (holds_sOfB_toPairBS c q).mpr (hA.2.1 c hc)), hA.2.2⟩)
    le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB
