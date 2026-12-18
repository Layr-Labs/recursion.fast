-- New for every H(0) (Δ6): the negative controls of S3 (`TreeEndHHarStmt`) and S4 (`TreeHarStmtH`).
import Lvm6ControlsHeadH
import Lvm6WhirCommit

/-!
# Negatives of S3 and S4 (Δ6 entry gate)

S1's negative (`layerHHar_pure_false`, `Lvm6ControlsHeadH`) shows a gadget that asserts nothing fails S1. Here the
narrower fact for S3 and S4, about **the empty-output gadget**: a gadget that asserts nothing and returns empty
output lists fails, because whenever the program returns, its output has `64` slices (S3) or `4` `δ` words (S4),
which the empty lists do not represent. The negatives also show that the hypotheses of S3 and S4 can be met together.

Limit (RA-r1): they test output length only. A gadget that asserts nothing but returns right-length lists of
unconstrained or constant cells is not shown to fail (at `mNegH`, constant zero cells would match every read). A
value-level negative, over a memory whose stream lanes are not that constant, is on the Δ6 checklist as required
before the S3/S4 proofs are relied on.

The memory of both is `mNegH`: every `K` lane `0` (so every grind passes and every slot matches the zero event
`evNeg`), every `E` cell `1` (so the gate `ec 0` is on).
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)

/-! ### What a program's returns satisfy -/

/-- **Every return of `p` has `Q`**. -/
def RetP {α : Type} (p : VerifierProgram α) (Q : α → Prop) : Prop :=
  ∀ evs out, p.after evs = some (.ret out) → Q out

theorem retP_true {α : Type} (p : VerifierProgram α) : RetP p fun _ ↦ True := fun _ _ _ ↦ trivial

theorem retP_pure {α : Type} {b : α} {Q : α → Prop} (h : Q b) : RetP (pure b : VerifierProgram α) Q := by
  intro evs out he
  obtain ⟨-, hq⟩ := Lvm6.Whir.after_ret_eq he
  cases hq
  exact h

theorem retP_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {P : α → Prop}
    {Q : β → Prop} (hp : RetP p P) (hf : ∀ a, P a → RetP (f a) Q) : RetP (p >>= f) Q := by
  intro evs out he
  obtain ⟨a, l₁, l₂, -, h1, h2⟩ := Lvm6.Whir.after_bind_ret he
  exact hf a (hp _ _ h1) _ _ h2

theorem retP_e2Reads : ∀ n, RetP (e2Reads n) fun xs ↦ xs.length = n
  | 0 => retP_pure rfl
  | n + 1 => retP_bind (retP_true _) fun _ _ ↦ retP_bind (retP_e2Reads n) fun xs hxs ↦
      retP_pure (by simp [hxs])

theorem retP_kReads : ∀ n, RetP (kReads n) fun xs ↦ xs.length = n
  | 0 => retP_pure rfl
  | n + 1 => retP_bind (retP_true _) fun _ _ ↦ retP_bind (retP_kReads n) fun xs hxs ↦
      retP_pure (by simp [hxs])

/-- Every return of `treeEnd6` has `64` slices. -/
theorem retP_treeEnd6 (κ : ℕ) (cl : KClaim E2) : RetP (treeEnd6 κ cl) fun en ↦ en.s.length = 64 := by
  unfold treeEnd6
  exact retP_bind (retP_true _) fun _ _ ↦ retP_bind (retP_e2Reads 64) fun _ hs ↦
    retP_bind (retP_true _) fun _ _ ↦ retP_pure hs

/-- Every return of `treeProgH` has `4` `δ` words. -/
theorem retP_treeProgH (κ : ℕ) : RetP (treeProgH κ) fun out ↦ out.δ.length = 4 := by
  unfold treeProgH
  refine retP_bind (retP_kReads 4) fun δ hδ ↦ ?_
  refine retP_bind (retP_true _) fun _ _ ↦ retP_bind (retP_true _) fun _ _ ↦ retP_bind (retP_true _) fun _ _ ↦
    retP_bind (retP_true _) fun _ _ ↦ retP_bind (retP_true _) fun _ _ ↦ retP_bind (retP_true _) fun _ _ ↦ ?_
  exact retP_pure hδ

/-! ### The memory: `K` lanes `0`, `E` cells `1` -/

/-- The memory of the negatives: every `K` lane `0`, every `E` cell `1`. -/
def mNegH : Mem := ⟨fun _ ↦ 0, fun _ ↦ 1⟩

theorem gate_mNegH : (ec 0).val mNegH = 1 := rfl

theorem evM_negH (x : LEv) : EvM mNegH x (evNeg x) := by
  cases x with
  | e a => rfl
  | k a => rfl
  | d a g => exact ⟨rfl, rfl, rfl⟩

theorem evMatch_negH (lay : List LEv) : EvMatch mNegH lay (lay.map evNeg) :=
  List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun x _ ↦ evM_negH x)

theorem powLay_negH (lay : List LEv) : PowLay mNegH lay := fun a g _ ↦ by
  have h0 : kToNat (lk mNegH (a + 2)) < 1 := by
    show kToNat (lk mNegH 0) < 1
    decide
  exact Nat.lt_of_lt_of_le h0 Nat.one_le_two_pow

/-! ### The negatives -/

/-- **Negative (S3), the empty-output gadget**: the gadget that asserts nothing and returns three empty lists does
not meet `TreeEndHHarStmt`. At a memory whose `K` lanes are `0` (the grinds pass, the zero events match) and gate
`1`, with S1's H(0) claim `claimNeg`, any return of `treeEnd6` has `64` slices, which the empty list does not
represent. -/
theorem treeEndHHar_pure_false : ¬ TreeEndHHarStmt fun _ _ _ _ ↦ pure ([], [], []) := by
  intro h
  let cl : KClaim E2 := ⟨ev2 mNegH claimNeg.value, [], [ev2 mNegH (ld2 0)], wOfH mNegH claimNeg⟩
  have hrun := h 5 le_rfl 0 claimNeg (ec 0) ⟨fun _ ↦ 0, fun _ ↦ 0⟩ mNegH gate_mNegH rfl
    ⟨by simp [claimNeg], by simp [claimNeg]⟩ cl ⟨rfl, rfl, rfl, rfl⟩ ⟨0, 0⟩ trivial trivial
  obtain ⟨out, hafter, -, -, hs⟩ := hrun (powLay_negH _) _ (evMatch_negH _)
  have hlen : out.s.length = 64 := retP_treeEnd6 5 cl _ _ hafter
  have hs' : ([] : List E2) = out.s := hs
  rw [← hs'] at hlen
  simp at hlen

/-- **Negative (S4), the empty-output gadget**: the gadget that asserts nothing and returns empty cells does not
meet `TreeHarStmtH`. At a memory whose `K` lanes are `0` (the grinds pass, the zero events match) and gate `1`, any
return of `treeProgH 5` has `4` `δ` words, which the empty list does not represent. -/
theorem treeHarH_pure_false : ¬ TreeHarStmtH fun _ _ _ ↦ pure ⟨[], [], [], ld2 0, [], []⟩ := by
  intro h
  obtain ⟨out, hafter, hδ, -⟩ := h 5 le_rfl 0 (ec 0) ⟨fun _ ↦ 0, fun _ ↦ 0⟩ mNegH gate_mNegH ⟨0, 0⟩ trivial
    trivial (powLay_negH _) _ (evMatch_negH _)
  have hlen : out.δ.length = 4 := retP_treeProgH 5 _ _ hafter
  have hδ' : ([] : List K) = out.δ := hδ
  rw [← hδ'] at hlen
  simp at hlen

end Lvm6.QK
