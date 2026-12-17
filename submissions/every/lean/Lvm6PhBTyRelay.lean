-- New for H6 (shape B): the relayout over `Q2` (SPEC-B §3.3 rows 8–9): one 18-round product sumcheck on
-- `K(w)·((1 − t_y)·S_A(w) + t_y·S_B(w))` (the two children's `C_rec` windows batched by the copy bit `t_y`, no
-- draw), then `E(2)` = `S_A(r), S_B(r)`, the check `K(r)·((1 − t_y) S_A(r) + t_y S_B(r))`.
import Lvm6PhBTyWire

/-!
# The relayout over `Q2`

* `relayGQ2 Ti ry ty c₀ c₁`: `eq([t_y], 0)·relayGE c₀ + eq([t_y], 1)·relayGE c₁` (the Q-level summand per copy);
  `relayGQ2_cube` (its cube sum is the two copies' cube sums combined), `polyLEF_relayGQ2`.
* **`relayProgQ2`**, **`relaySpecQ2`**: from doom of "`v_S` is the two copies' `S_flat` sums combined by `t_y`" to
  doom of "`S_A(r)`, `S_B(r)` are the two `C_rec` columns' extensions at `r`" (lead 0, `errG gWire 2`).
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 gWire relayRounds relayKernE relayGE polyLEF_relayGE)
open Finset
open scoped ENNReal

/-- The two copies' relayout summands, batched by the copy bit. -/
def relayGQ2 (Ti : TInst6) (ry : List E2) (ty : E2) (c₀ c₁ : ℕ → E2) (pt : List E2) : E2 :=
  eqAtF [ty] 0 * relayGE Ti ry relayRounds c₀ pt + eqAtF [ty] 1 * relayGE Ti ry relayRounds c₁ pt

theorem polyLEF_relayGQ2 (Ti : TInst6) (ry : List E2) (ty : E2) (c₀ c₁ : ℕ → E2) (pre post : List E2) :
    PolyLEF 2 fun x ↦ relayGQ2 Ti ry ty c₀ c₁ (pre ++ x :: post) :=
  PolyLEF.add (PolyLEF.const_mul (polyLEF_relayGE Ti ry relayRounds c₀ pre post) _)
    (PolyLEF.const_mul (polyLEF_relayGE Ti ry relayRounds c₁ pre post) _)

theorem relayGQ2_cube (Ti : TInst6) (ry : List E2) (ty : E2) (c₀ c₁ : ℕ → E2) :
    tCubeSumF relayRounds (relayGQ2 Ti ry ty c₀ c₁) [] =
      eqAtF [ty] 0 * tCubeSumF relayRounds (relayGE Ti ry relayRounds c₀) [] +
        eqAtF [ty] 1 * tCubeSumF relayRounds (relayGE Ti ry relayRounds c₁) [] := by
  simp only [tCubeSumF_nil, relayGQ2, Finset.sum_add_distrib, Finset.mul_sum]

/-- **The relayout over `Q2`**: 18 plain rounds, `S_A(r)`, `S_B(r)`, the check. -/
def relayProgQ2 (Ti : TInst6) (ry : List E2) (ty vS : E2) : VerifierProgram (List E2 × List E2) :=
  sumcheckE2 gWire vS 3 (List.replicate relayRounds none) >>= fun rf ↦ e2Reads 2 >>= fun s ↦
    VerifierProgram.require (rf.2 = relayKernE Ti ry rf.1 * (eqAtF [ty] 0 * s.getD 0 0 + eqAtF [ty] 1 * s.getD 1 0))
      >>= fun _ ↦ pure (rf.1, s)

section Phase

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- The extension of a column at `r` (`2^relayRounds` words). -/
def mleR (r : List E2) (c : ℕ → E2) : E2 := ∑ w ∈ range (2 ^ relayRounds), eqAtF r w * c w

/-- **The relayout over `Q2`**: from doom of "`v_S = eq([t_y],0)·S₀ + eq([t_y],1)·S₁`" (`S_t` copy `t`'s
`S_flat` region sum, given as the cube sum of its relayout summand by `hS`) to doom of the two `C_rec` claims at
`r`, `A` carried; lead `0`, follower `Tf`. -/
noncomputable def relaySpecQ2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (Ti : TInst6) (ry : List E2)
    (ty vS : E2) (col : β → ℕ → ℕ → E2) (S : β → ℕ → E2)
    (hS : ∀ q t, tCubeSumF relayRounds (relayGE Ti ry relayRounds (col q t)) [] = S q t)
    (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) {Tf : ℝ≥0∞} (hTf : Tf ≤ εmax) (A : β → Prop) :
    Spec (relayProgQ2 Ti ry ty vS)
      (Doomed C (fun q ↦ vS = eqAtF [ty] 0 * S q 0 + eqAtF [ty] 1 * S q 1 ∧ A q))
      (fun r h ↦ r.1.length = relayRounds ∧ r.2.length = 2 ∧ Doomed C (fun q ↦
        r.2.getD 0 0 = mleR r.1 (col q 0) ∧ r.2.getD 1 0 = mleR r.1 (col q 1) ∧ A q) h)
      εmax 0 Tf := by
  unfold relayProgQ2
  refine ((sumcheckGSpec (T := 0) hst hcard A
    (Fm := fun q acc ↦ tCubeSumF relayRounds (relayGQ2 Ti ry ty (col q 0) (col q 1)) acc)
    (tCubeSumF_plainFamily relayRounds 2 _ fun q pre post ↦ polyLEF_relayGQ2 Ti ry ty _ _ pre post)
    (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw relayRounds [] _
    (by simp)).mono
    (fun _ hp ↦ Doomed.mono hp fun q hq ↦ ⟨by rw [hq.1, relayGQ2_cube, hS, hS], hq.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rf ↦ ?_
  exact if hrr : rf.1.length = relayRounds then
    ((e2ReadsSpec hst (fun q ↦ rf.2 = tCubeSumF relayRounds (relayGQ2 Ti ry ty (col q 0) (col q 1))
        ([] ++ rf.1) ∧ A q) hTf 1).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
      (Spec.require (Pre := fun h ↦ s.length = 1 + 1 ∧ Doomed C (fun q ↦
            rf.2 = tCubeSumF relayRounds (relayGQ2 Ti ry ty (col q 0) (col q 1)) ([] ++ rf.1) ∧ A q) h)
          (Post := fun _ h ↦ s.length = 2 ∧ Doomed C (fun q ↦
            s.getD 0 0 = mleR rf.1 (col q 0) ∧ s.getD 1 0 = mleR rf.1 (col q 1) ∧ A q) h)
          fun _ hp hc ↦ ⟨hp.1, Doomed.mono hp.2 fun q hq ↦ ⟨by
            rw [List.nil_append, tCubeSumF_full _ _ hrr, relayGQ2, relayGE, relayGE, hc, hq.1, hq.2.1]
            simp only [mleR]; ring, hq.2.2⟩⟩).bind' fun _ ↦
        (Spec.ret (Post := fun r h ↦ r.1.length = relayRounds ∧ r.2.length = 2 ∧ Doomed C (fun q ↦
            r.2.getD 0 0 = mleR r.1 (col q 0) ∧ r.2.getD 1 0 = mleR r.1 (col q 1) ∧ A q) h)
          (rf.1, s)).mono (fun _ hp ↦ ⟨hrr, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hrr hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Phase

end Lvm6.PhB
