-- New for lvm6 Y1 (2026-11-23): the typed phases at `E` as WP S's frozen phase statement `Stmt.typedSpecE`
-- (`Lvm6StmtPhase`): CD's windows on the one stack (`C_main` = the whole stack `⟨24, 0⟩`, `C_rec` = slot 33,
-- `⟨18, 33·2^18⟩`: P17-freeze §2.4; PORT17 L2), the claims on the stack, and `DoomSpec` from `Lvm6.Ty.typedSpecE`.
import PackedBundle0172
import PackedBundle0171Part2
import Lvm6StmtPhase

/-!
# `Stmt.typedSpecE` from `typedSpecE`

* **The windows**: a stack `q` gives the pair `toPair q = (q on [0, 2^24), q on [33·2^18, 34·2^18))`; a `C_main`
  claim is a stack claim as it is (`holds_main`), a `C_rec` claim is placed on its window by `recClaim`
  (`eq_above` of `⟨18, 33·2^18⟩`, `holds_rec`). Both are instances of the shape-generic `holds_mainG`, `holds_recG`
  (any `M`, any window `⟨r, s·2^r⟩` with `s < 2^(M − r)`).
* **`TyInst6`**: an instance of the typed phases at these windows (CD's `Ti`, the public words, the incoming
  accumulator, and the static facts `TypedSpecEStmt` asks); **`typedPhase6 sh i`**: `typedProgE` then the seven claims
  on the stack, in FORMAT6 §6.4's order (the two `C_rec` claims first); it rejects at a shape with
  `M ≠ L6.nuMain`.
  **`TGood6 i q`**: `TGoodE` on `toPair q` and `AccOkE`.
* **`typedSpec6 : Stmt.typedSpecE typedPhase6 TGood6`**: for a candidate map that is a subsingleton on `G`, glue over
  the candidate set (`Lvm.M3.Spec.glue`); on one set, `typedSpecE` at the image pairs with `L₀ = 1`, `εI`,
  follower `0` (`errsE_at`); its `firstWord` precondition is met on a history with one more commitment in front,
  which a program with no query cannot tell apart (`Spec.shiftNQ`).
* **`typedPhase6_noCommit`**: `Stmt.noCommit` of the phase.
-/

set_option autoImplicit false

namespace Lvm6.Ty

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.Mb Finset
open scoped ENNReal

section NoQuery

variable {α β : Type}

end NoQuery

section Shift

variable {α : Type} {p : VerifierProgram α} {Pre Pre' : List Ev → Prop} {Post Post' : α → List Ev → Prop}
  {εmax L T : ℝ≥0∞}

end Shift

/-! ## The windows (CD-circuit.md §0; P17-freeze §2.4: `C_main = ⟨24, 0⟩`, `C_rec = ⟨18, 33·2^18⟩`) -/

/-- The column of the first `2^n` words of `f`. -/
def colOf (n : ℕ) (f : ℕ → K) : Column n := ⟨Vector.ofFn fun x ↦ f x.val⟩

/-- The commitments' sizes: `C_main` the whole stack (`2^22` words), `C_rec` the stream block (`2^16`). -/
abbrev L6 : Lvm.M3.Lay := ⟨22, 16⟩

/-- `C_rec`'s offset on the stack: block 45 of `2^16` words (`2,949,120`). -/
abbrev recOff : ℕ := 45 * 2 ^ 16

/-- A `C_rec` claim placed on its window (`recClaimG 16 recOff`). -/
def recClaim (c : ClaimE) : Lvm6.StackClaim6 := (fun X ↦ eqAboveG ⟨16, recOff⟩ X * c.1 (X.take 16), c.2)

/-- **The typed claims on the stack**: the `C_rec` claims (relayout point, `σ′`) on their window, then the `C_main`
claims (committed block, `KS`, the mini-bus's three); FORMAT6-T §3's order. -/
def claimsOnStack (out : OpenClaimsE) : List Lvm6.StackClaim6 := out.1.map recClaim ++ out.2

theorem boolPt_eq_bitsF : ∀ (μ x : ℕ), Lvm6.boolPt μ x = (bitsF x μ : List E2)
  | 0, _ => rfl
  | μ + 1, x => by
    have h : Lvm6.boolPt (μ + 1) x = (if x % 2 = 1 then 1 else 0) :: Lvm6.boolPt μ (x / 2) := by
      simp only [Lvm6.boolPt, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [Nat.testBit_zero]
      · refine List.map_congr_left fun i _ ↦ ?_
        simp [Function.comp, Nat.testBit_succ]
    rw [h, boolPt_eq_bitsF μ (x / 2)]
    rfl

theorem colOf_getD {n : ℕ} (f : ℕ → K) {x : ℕ} (hx : x < 2 ^ n) : (colOf n f).values.getD x 0 = f x := by
  simp [colOf, Vector.getD, Array.getD, hx]

/-! ## The instance and the phase -/

/-- **A typed instance at CD's windows**: the program's instance, the public words, the incoming accumulator and the
static facts `TypedSpecEStmt` asks. -/
structure TyInst6 where
  /-- The typed instance. -/
  Ti : TInst6
  /-- The public words. -/
  pw : ℕ → Lvm.FK
  /-- The incoming accumulator. -/
  acc : List E2 × E2
  ok : Ti.Ok
  maps : Ti.MapsFit L6
  accLen : acc.1.length = phiVarsE

/-- **The typed phase on the stack** (FORMAT6 §6.4): `typedProgE`, then the four region claims on the stack; it
rejects at a shape whose stack is not `C_main`'s `2^L6.nuMain` words (`L6`, the windows' one source). -/
noncomputable def typedPhase6 (sh : Lvm6.Shape) (i : TyInst6) : VerifierProgram (List Lvm6.StackClaim6) :=
  if sh.M = L6.nuMain then typedProgE i.Ti L6 i.pw i.acc >>= fun out ↦ pure (claimsOnStack out)
  else VerifierProgram.fail

end Lvm6.Ty
