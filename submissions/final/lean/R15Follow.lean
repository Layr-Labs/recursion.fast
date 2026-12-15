-- R15 H19 port of ArthurOstapenko #229 Lvm6WhirFollow, its leanVM and recursion.fast predecessors.
import R15Ladder
import Lvm6WhirFollow
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

namespace Lvm6.Whir.H19
open Lvm6.Node.R14
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm.E2V
theorem follows_ladP_fin65 (pl : PLv) (κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt (0 + ℓ))
    (σ : E2) :
    Follows (ladP chalE2 (.fin (Four19.finEOf pl κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht)) w σ)
      ((List.replicate ℓ roundOps).flatten ++ (List.replicate (2 ^ κ + ℓ) .rd ++
        ((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn 3] ++ sumOps κ)))) :=
  Follows.bind' (follows_roundsP 10 ℓ) fun _ ↦ Follows.bind' (follows_readFs (2 ^ κ + ℓ)) fun _ ↦
    Follows.bind' (follows_grp gq kq) fun _ ↦ Follows.bind' (o₁ := [Op.opn 3])
      (show Follows (VerifierProgram.queryOpenings 3 _) [Op.opn 3] from ⟨rfl, fun _ ↦ rfl⟩)
      fun _ ↦ follows_ite (fun _ ↦ follows_sumP 2 _ _ κ [] _)
        (fun _ ↦ (trivial : Follows (VerifierProgram.fail : VerifierProgram Bool) _))

theorem follows_ladP_fin (w : WtE.Wt (0 + 4)) (σ : E2) :
    Follows (ladP chalE2 (.fin finD) w σ) ((List.replicate 4 roundOps).flatten ++
      (List.replicate 36 .rd ++ ((.rd :: List.replicate (3 + 1) .smp) ++ ([.opn 3] ++ sumOps 5)))) :=
  follows_ladP_fin65 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w σ

def opsD : List Op :=
  (List.replicate 7 roundOps).flatten ++ (tailOps 7 16 32 16 18 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOps 4 15 32 12 9 1 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOps 4 13 32 8 4 2 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate 36 .rd ++
    ((.rd :: List.replicate (3 + 1) .smp) ++ ([.opn 3] ++ sumOps 5)))))))))

theorem whirP_follows_opsD (cl : (List E2 → E2) × E2) : Follows (whirP cl) opsD :=
  follows_ladP_mid mid0 _ _ (fun _ _ ↦ follows_ladP_mid mid1 _ _ (fun _ _ ↦
    follows_ladP_mid mid2 _ _ (fun _ _ ↦
      follows_ladP_fin _ _) _ _) _ _) _ _

theorem opsD_eq : opsOf P17T24.levs P17T24.openPart = opsD := by decide +kernel

theorem whirP_follows (cl : (List E2 → E2) × E2) :
    Follows (whirP cl) (opsOf P17T24.levs P17T24.openPart) := by
  rw [opsD_eq]
  exact whirP_follows_opsD cl

end Lvm6.Whir.H19

#print axioms Lvm6.Whir.H19.opsD_eq
#print axioms Lvm6.Whir.H19.whirP_follows
