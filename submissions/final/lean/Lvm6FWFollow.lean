-- New for P17F (LEAN stream, W): the final shape's opening follows its part of the schedule, the `P17H`
-- twin of `Lvm6WhirFollow` (`whirP_follows`).
import Lvm6WhirFollow
import Lvm6WhirProgG

/-!
# The opening at `P17H` follows §6.6

* `opsDG`: the opening's operations at `P17H`, level by level.
* **`whirPG_follows`**: `Follows (whirPG cl) (opsOf P17H.levs P17H.openPart)`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm.E2V

/-- The final level at commitment index `i` follows its rounds, the final polynomial (`2^κ + ℓ` scalars), the
positions, its openings `i` and the tail (`follows_ladP_finE` at `finEOfI`). -/
theorem follows_ladP_finEI (pl : PLv) (i κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt (0 + ℓ))
    (σ : E2) :
    Follows (ladP chalE2 (.fin (finEOfI pl i κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht)) w σ)
      ((List.replicate ℓ roundOps).flatten ++ (List.replicate (2 ^ κ + ℓ) .rd ++
        ((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ sumOps κ)))) :=
  Follows.bind' (follows_roundsP 10 ℓ) fun _ ↦ Follows.bind' (follows_readFs (2 ^ κ + ℓ)) fun _ ↦
    Follows.bind' (follows_grp gq kq) fun _ ↦ Follows.bind' (o₁ := [Op.opn i])
      (show Follows (VerifierProgram.queryOpenings i _) [Op.opn i] from ⟨rfl, fun _ ↦ rfl⟩)
      fun _ ↦ follows_ite (fun _ ↦ follows_sumP 2 _ _ κ [] _)
        (fun _ ↦ (trivial : Follows (VerifierProgram.fail : VerifierProgram Bool) _))

/-- The opening's operations, level by level (`P17H`: levels 0–2, then the final level 3). -/
def opsDG : List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailOps 6 21 32 17 10 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOps 4 20 32 13 5 1 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOps 4 19 32 9 3 2 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate 68 .rd ++
    ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 3] ++ sumOps 6)))))))))

/-- The final level at `P17H` follows its operations. -/
theorem follows_ladP_finG (w : WtE.Wt (0 + 4)) (σ : E2) :
    Follows (ladP chalE2 (.fin finG) w σ) ((List.replicate 4 roundOps).flatten ++
      (List.replicate 68 .rd ++ ((.rd :: List.replicate (2 + 1) .smp) ++ ([.opn 3] ++ sumOps 6)))) := by
  rw [finG_eq]
  exact follows_ladP_finEI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w σ

/-- `whirPG cl` follows `opsDG`. -/
theorem whirPG_follows_opsDG (cl : (List E2 → E2) × E2) : Follows (whirPG cl) opsDG :=
  follows_ladP_mid midG0 _ _ (fun _ _ ↦ follows_ladP_mid midG1 _ _ (fun _ _ ↦
    follows_ladP_mid midG2 _ _ (fun _ _ ↦ follows_ladP_finG _ _) _ _) _ _) _ _

/-- The schedule's opening part at `P17H` is `opsDG`. -/
theorem opsDG_eq : opsOf P17H.levs P17H.openPart = opsDG := by decide +kernel

/-- **The final shape's opening follows §6.6 of the schedule** (ASM's `PhasesFollow.whir` at `P17H`). -/
theorem whirPG_follows (cl : (List E2 → E2) × E2) :
    Follows (whirPG cl) (opsOf P17H.levs P17H.openPart) := by
  rw [opsDG_eq]
  exact whirPG_follows_opsDG cl

end Lvm6.Whir
