-- New for H6 (L2, shape B): the extractor's facts of shape B's opening and its operations: `GWB cl h` (the history
-- splits after one commitment, the rest is an accepting run of `whirPB cl`, and `OpenSem` holds on it from the start
-- agreement `1,060,195 − 5`), `openGood_B` (the opening carries them, each group's escape at most `εI`), and
-- `whirPB_follows` (the opening follows §6.6 of `sched6B P17B`'s operations at `levsB P17B`). Twins of `Lvm6FWGW` /
-- `Lvm6FWFollow` at `ladB`.
import Lvm6WOBOpen
import Lvm6FWFollow
import Lvm6FWGW

/-!
# The opening's facts at shape B

* **`GWB cl h`**, **`openGood_B`**.
* `opsDB` (the opening's operations: level 0's five rounds and tail, levels 1–3 `P17H`'s), **`whirPB_follows_opsDB`**,
  **`opsDB_eq`** (`opsOf (levsB P17B) P17B.openPart = opsDB`), **`whirPB_follows`**.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal

/-- **The extractor's facts at shape B, at a given claim.** -/
def GWB (cl : StackClaim6) (h : List Ev) : Prop :=
  ∃ N₀, (commits (h.take N₀)).length = 1 ∧ (whirPB cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSem WtE chalE2 Lvm6.ladB (w₀B cl) cl.2 (1507529 - 5) (commits h) (h.drop N₀)

/-- **Shape B's opening carries its facts**: from one commitment, `whirPB cl` accepts only on histories with
`GWB cl`, each group's escape at most `εI`. -/
theorem openGood_B (cl : StackClaim6) : Nonempty (Spec (whirPB cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWB cl h) Lvm6.εI 0 0) := by
  refine ⟨Spec.atLen fun N ↦ ?_⟩
  have hR : ∀ h₀ l b, ((commits h₀).length = Lvm6.ladB.i + 1 ∧ h₀.length = N) →
      (whirPB cl).Reach h₀ l → (whirPB cl).after l = some (.ret b) →
      (whirPB cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ l b hp _ ha ↦ by
      refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
      have hi : Lvm6.ladB.i + 1 = 1 := rfl
      rw [← hp.2]; simpa [hi] using hp.1
  exact (((ladSpecU Lvm6.ladB (1507529 - 5) ladB_ok' (w₀B cl) cl.2 N).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
    le_rfl le_rfl le_rfl).traceAnd (fun b h ↦ (whirPB cl).after (h.drop N) = some (.ret b) ∧
      (commits (h.take N)).length = 1) hR).mono (fun _ hp ↦ hp)
        (fun b h hp hb ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl

/-- **The opening's operations at shape B**. -/
def opsDB : List Op :=
  (List.replicate 5 roundOps).flatten ++ (tailOps 5 22 32 17 8 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOps 4 21 32 13 5 1 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOps 4 20 32 9 3 2 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate 68 .rd ++
    ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 3] ++ sumOps 6)))))))))

theorem follows_ladP_finB (w : WtE.Wt (0 + 4)) (σ : E2) :
    Follows (ladP chalE2 (.fin Lvm6.finB) w σ) ((List.replicate 4 roundOps).flatten ++
      (List.replicate 68 .rd ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 3] ++ sumOps 6)))) := by
  rw [Lvm6.finB_eq]
  exact follows_ladP_finEI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w σ

/-- `whirPB cl` follows `opsDB`. -/
theorem whirPB_follows_opsDB (cl : (List E2 → E2) × E2) : Follows (whirPB cl) opsDB :=
  follows_ladP_mid Lvm6.midB0L _ _ (fun _ _ ↦ follows_ladP_mid Lvm6.midB1 _ _ (fun _ _ ↦
    follows_ladP_mid Lvm6.midB2 _ _ (fun _ _ ↦ follows_ladP_finB _ _) _ _) _ _) _ _

/-- The schedule's opening part at shape B is `opsDB`. -/
theorem opsDB_eq : opsOf (levsB P17B) P17B.openPart = opsDB := by decide +kernel

/-- **Shape B's opening follows §6.6 of the schedule.** -/
theorem whirPB_follows (cl : (List E2 → E2) × E2) :
    Follows (whirPB cl) (opsOf (levsB P17B) P17B.openPart) := by
  rw [opsDB_eq]
  exact whirPB_follows_opsDB cl

end Lvm6.Whir
