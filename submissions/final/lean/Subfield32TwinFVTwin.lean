import Subfield32Spec
import Subfield32TwinVTwO2
import Subfield32Good
import Lvm6FVTwin
set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Whir (bitsToNat)

theorem fpolyEvalG_eq (κ ℓ : ℕ) (hκ : κ < 20) (hℓ : ℓ ≤ 8) (s : List FE2) (a : FK) :
    (Lvm6.Subfield32.Deployed.fpolyE κ ℓ (s.map FE2.toE2) Lvm6.Whir.lane0).eval (FE2.toE2 (FE2.ofK a)) =
      FE2.toE2 (fpolyEvalG κ ℓ s (nwF a)) := by
  show (Lvm6.Subfield32.Deployed.msgPolyF κ (fun u => (s.map FE2.toE2).getD (bitsToNat u) 0) +
    Lvm6.Subfield32.Deployed.highF κ ℓ ((s.map FE2.toE2).drop (2 ^ κ))).eval _ = _
  rw [Polynomial.eval_add, ← List.map_drop, highEval_eq κ ℓ (by omega) hℓ, fpolyEvalG_def, toE2_add',
    toE2_sumR]
  congr 1
  have hre : ∀ F : ℕ → E2, ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j ∈ Finset.range (2 ^ κ), F j := by
    intro F
    calc ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j : Fin (2 ^ κ), F j :=
          Fintype.sum_equiv (Lvm6.Subfield32.Whir.bitsEquiv κ) _ _
            (fun u => by rw [Lvm6.Subfield32.Whir.bitsEquiv_val])
      _ = _ := Fin.sum_univ_eq_sum_range F _
  show (∑ u : Fin κ → Bool, (s.map FE2.toE2).getD (bitsToNat u) 0 • Lvm6.Subfield32.Deployed.novelF (F := E2) (bitsToNat u)).eval _ = _
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul]
  rw [hre (fun j => (s.map FE2.toE2).getD j 0 * (Lvm6.Subfield32.Deployed.novelF (F := E2) j).eval (FE2.toE2 (FE2.ofK a)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < 2 ^ κ := Finset.mem_range.mp hj
  rw [toE2_mul', toE2_ofK', ← toE2_getD, toE2_ofK', eval_mapK, Lvm6.Subfield32.Whir.eval_novel,
    novN_eq a j κ hκ.le hjk]

end Lvm6.Subfield32.Fast
