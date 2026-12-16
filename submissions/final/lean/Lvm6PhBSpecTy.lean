-- Shape B typed phase at the stack level (`A3b`: `M_32 = 22` `GF(2^32)`-words, `Phi_two`, zero `p_B`, `W = h31` `E(13)`):
-- from doom of `TStackB` on `q32` (with `hlow`) to doom of `(sWOf out).Holds 22 q32 ∧ claimsOnStackB.Holds 22 q32`.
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
open Lvm6.Tower32 (unpackStack32 SliceClaim32)
open scoped ENNReal

/-! ## The candidate pair of a `GF(2^32)` stack `q32` (`M_32 = 22` -> `M = 21` `K`-words) -/

/-- **The candidate pair of a `GF(2^32)` stack `q32`**: `C_main = unpackStack32 q32` (`2^21` `K`-words). -/
def toPairBS (q32 : Lvm6.Stack) : Column 21 × Column 16 := toPairBK (unpackStack32 q32)

theorem outTrue_of_claimsB (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok)
    (hC0 : ComRegOk Ti0) (hC1 : ComRegOk Ti1) (out : OutB) (hry : out.ry.length = yVars)
    (q32 : Lvm6.Stack)
    (hw : wBitTrue q32 out.ry out.c0 out.c1 = out.wEval)
    (h : ∀ c ∈ claimsOnStackB Ti0 Ti1 out, Lvm6.StackClaim6.Holds 22 c q32) :
    OutTrueB Ti0 Ti1 pwA pwB out (toPairBS q32) :=
  holds_regionTotalB_and_wBit Ti0 Ti1 pwA pwB hTi0 hTi1 hC0 hC1 out hry q32 (h _ List.mem_cons_self) hw

/-! ## The errors -/

/-- **Every group of the typed phase is admitted at one candidate**: `TErrsB` at `L₀ = 1`, `εI`, `T = 0`. -/
theorem errsB_at : TErrsB 1 Lvm6.Ty.εI 0 := by
  have hg0 : ∀ {c g : ℕ}, Lvm6.Params.admits c g = true → ((1 : ℕ) : ℝ≥0∞) * errG g c + 0 ≤ Lvm6.Ty.εI :=
    fun h ↦ by rw [add_zero, Nat.cast_one, one_mul]; exact Lvm6.Ty.errG_le_εI h
  exact ⟨hg0 (by decide), hg0 (by decide), hg0 (by decide), hg0 (by decide), zero_le⟩

/-! ## The relation on a `GF(2^32)` stack `q32` -/

/-- The static facts of a shape-B two-circuit typed instance (`Ti0` Copy 0 + `Ti1` Copy 1). -/
structure StaticB (Ti0 Ti1 : TInst6) (acc : List E2 × E2) : Prop where
  ok0 : Ti0.Ok
  ok1 : Ti1.Ok
  accLen : acc.1.length = phiVarsE
  comReg0 : ComRegOk Ti0
  comReg1 : ComRegOk Ti1

/-- **The typed relation of shape B on a `GF(2^32)` stack `q32`**: both copies' wiring relations and `acc_A` true. -/
def TStackB (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2) (q32 : Lvm6.Stack) : Prop :=
  TGoodB Ti0 Ti1 pwA pwB (toPairBS q32) ∧ AccOkA Ti0 acc

section Spec

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2)

open Classical in
/-- The typed phase on one subsingleton candidate set of `GF(2^32)` stacks. -/
noncomputable def typedSpecOneB (hs : StaticB Ti0 Ti1 acc) (R : Lvm6.Stack → Prop)
    (S : Set Lvm6.Stack) (hS : S.Subsingleton) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ (∃ W, firstWord h = some W) ∧ Doomed (fun _ ↦ S) (fun q32 ↦ TStackB Ti0 Ti1 pwA pwB acc q32 ∧ R q32) h)
      (fun out h ↦ out.ry.length = yVars ∧
        Doomed (fun _ ↦ S) (fun q32 ↦ OutTrueB Ti0 Ti1 pwA pwB out (toPairBS q32) ∧ R q32) h) Lvm6.εI 0 0 := by
  let S' : Set (Column 21 × Column 16) := toPairBS '' S
  let R' : Column 21 × Column 16 → Prop := fun p ↦ ∃ q32 ∈ S, toPairBS q32 = p ∧ R q32
  have hfin : S'.Finite := (hS.image toPairBS).finite
  have hcard : S'.ncard ≤ 1 := by
    have := hfin.to_subtype
    exact (Set.ncard_le_one_iff_subsingleton).mpr (hS.image toPairBS)
  refine (typedSpecInB Ti0 Ti1 pwA pwB acc R' S' hcard hs.ok0 hs.ok1 hs.accLen errsB_at).mono
    (fun h hp ↦ ⟨hp.1, fun p hp' hA ↦ ?_⟩)
    (fun out h hD ↦ ⟨hD.1, fun q32 hqS hq ↦ hD.2 (toPairBS q32) ⟨q32, hqS, rfl⟩ ⟨hq.1, q32, hqS, rfl, hq.2⟩⟩)
    le_rfl le_rfl le_rfl
  obtain ⟨q', hq'S, hq'p, hRq'⟩ := hA.2.1
  exact hp.2 q' hq'S ⟨⟨by rw [hq'p]; exact hA.1, hA.2.2⟩, hRq'⟩

open Classical in
/-- **The typed phase of shape B at the `GF(2^32)` stack level**: on candidate sets fixed and subsingleton along `G`,
doom of `TStackB ∧ R` becomes doom of "`wBitTrue = out.wEval` ∧ `claimsOnStackB` hold ∧ R" with `out.ry.length = yVars`. -/
noncomputable def typedDoomB (hs : StaticB Ti0 Ti1 acc)
    (C : List Ev → Set Lvm6.Stack) (R : Lvm6.Stack → Prop)
    (G : List Ev → Prop)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hsub : ∀ h, G h → (C h).Subsingleton)
    (hW : ∀ h, G h → ∃ W, firstWord h = some W) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ G h ∧ Doomed C (fun q32 ↦ TStackB Ti0 Ti1 pwA pwB acc q32 ∧ R q32) h)
      (fun out h ↦ out.ry.length = yVars ∧ Doomed C (fun q32 ↦ wBitTrue q32 out.ry out.c0 out.c1 = out.wEval ∧
        (∀ c ∈ claimsOnStackB Ti0 Ti1 out, Lvm6.StackClaim6.Holds 22 c q32) ∧ R q32) h)
      Lvm6.εI 0 0 := by
  let F : ∀ S : Set Lvm6.Stack, Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ S.Subsingleton ∧ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q32 ↦ TStackB Ti0 Ti1 pwA pwB acc q32 ∧ R q32) h)
      (fun out h ↦ out.ry.length = yVars ∧
        Doomed (fun _ ↦ S) (fun q32 ↦ OutTrueB Ti0 Ti1 pwA pwB out (toPairBS q32) ∧ R q32) h) Lvm6.εI 0 0 :=
    fun S ↦ if hS : S.Subsingleton then (typedSpecOneB Ti0 Ti1 pwA pwB acc hs R S hS).mono
      (fun _ hp ↦ hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hS hp.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  exact (Lvm.M3.Spec.glue C G hCG F).mono (fun h hp ↦ ⟨hp.1, hsub h hp.1, hW h hp.1, hp.2⟩)
    (fun out h hp ↦ ⟨hp.1, fun q32 hq hA ↦ hp.2 q32 hq
      ⟨outTrue_of_claimsB Ti0 Ti1 pwA pwB hs.ok0 hs.ok1 hs.comReg0 hs.comReg1 out hp.1 q32
        hA.1 hA.2.1, hA.2.2⟩⟩)
    le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB
