import FourCheckpointFirst

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.K Lvm6.SPB Finset

section Halves
variable {F : Type} [Field F]

def half {n : ℕ} (a : ℕ → F) (i : Fin n) (j : ℕ) := a (512*i.val+j)

theorem half_dot (n : ℕ) (a b : ℕ → F) :
    ∑ i : Fin n, ∑ j ∈ range 512, half a i j * half b i j =
      ∑ j ∈ range (n*512), a j * b j := by
  rw [sum_range_mulB]
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ ∑ j ∈ range 512, a (512*i+j) * b (512*i+j)) n

def crossAs (t y : ℕ → F) : Fin 6 → ℕ → F :=
  Fin.addCases (m := 2) (n := 4) (half (aTabA t)) (half (crossA y))

def crossBs (w : List F) (v t y z : ℕ → F) : Fin 6 → ℕ → F :=
  Fin.addCases (m := 2) (n := 4) (half (cycleB w (fun _ ↦ 0) t)) (half (crossB v y z))

theorem halves_cross_start (w : List F) (v t y z : ℕ → F) :
    (∑ i, ∑ j ∈ range 512, crossAs t y i j * crossBs w v t y z i j) =
    weightedProduct (fun j ↦ w.getD j 0) t t + weightedProduct v y z := by
  rw [Fin.sum_univ_add (a := 2) (b := 4)
    (fun i ↦ ∑ j ∈ range 512, crossAs t y i j * crossBs w v t y z i j)]
  simp only [crossAs, crossBs, Fin.addCases_left, Fin.addCases_right]
  exact (congrArg₂ (· + ·) (half_dot 2 _ _) (half_dot 4 _ _)).trans (cross_exit w v t y z).symm

end Halves

noncomputable def firstAs (q : Stack) (p : List E2) : Fin 6 → ℕ → E2 :=
  let c := logicalStack q
  crossAs (column 16 (forwardBits c) p) (column 16 (fun u j ↦ bitF (backwardRow c u j)) p)

noncomputable def firstBs (s : Start) (q : Stack) (p : List E2) : Fin 6 → ℕ → E2 :=
  let c := logicalStack q
  let v := inverseRoundWeights (fun j ↦ s.weights.getD j 0)
  crossBs s.weights (fun j ↦ v.getD j 0) (column 16 (forwardBits c) p)
    (column 16 (fun u j ↦ bitF (backwardRow c u j)) p)
    (column 16 (fun u j ↦ bitF (chiB (backwardRow c u) j)) p)

noncomputable def firstPositions (s : Start) (q : Stack) (p acc : List E2) : E2 :=
  eqCubeSumF s.mask 9 (positionTerms (maskedPositions (firstAs q p) s.mask) (firstBs s q p)) acc

theorem firstPositions_family {β : Type} (s : Start) (hs : s.mask.length = 9)
    (stk : β → Stack) (p : List E2) :
    EqFamilyF (fun q acc ↦ firstPositions s (stk q) p acc) s.mask 2 :=
  position_eq_family _ hs _ _

theorem firstPositions_input (s : Start) (hs : s.Shape) (q : Stack) (p : List E2) (hp : p.length = 16) :
    firstPositions s q p [] = firstCube s q p := by
  rw [firstPositions, position_eq_nil _ _ _ hs.2.2.2.2.2.2, firstCube,
    eqCubeSumF_full _ 16 _ hp hs.2.2.2.1]
  dsimp only [instanceValue, firstAs, firstBs]
  rw [halves_cross_start]
  simp only [weightedDirect, zero_mul, sum_const_zero, add_zero]

theorem firstPositions_output (s : Start) (hs : s.mask.length = 9) (q : Stack)
    (p z : List E2) (hz : z.length = 9) :
    firstPositions s q p z = ∑ i,
      aMle (maskedPositions (firstAs q p) s.mask i) 0 z * aMle (firstBs s q p i) 0 z :=
  eqCubeSumF_full _ 9 _ hz hs

end Lvm6.KBB.Four
