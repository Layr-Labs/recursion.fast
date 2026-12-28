import SparseProjection

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev Pages := Nat → FE2

def Fuses (f : Pages → FE2) : Prop :=
  ∀ rows : Nat → Pages, f (fun i => ∑ q ∈ range 64, rows q i) = ∑ q ∈ range 64, f (rows q)

namespace Fuses

theorem cell (i : Nat) : Fuses (fun p => p i) := fun _ => rfl

theorem zero : Fuses (fun _ => 0) := by intro; simp

theorem add {f g : Pages → FE2} (hf : Fuses f) (hg : Fuses g) :
    Fuses (fun p => f p + g p) := by intro r; dsimp only; rw [hf,hg,sum_add_distrib]

theorem sub {f g : Pages → FE2} (hf : Fuses f) (hg : Fuses g) :
    Fuses (fun p => f p - g p) := by intro r; dsimp only; rw [hf,hg,sum_sub_distrib]

theorem scale (a : FE2) {f : Pages → FE2} (hf : Fuses f) :
    Fuses (fun p => a * f p) := by intro r; dsimp only; rw [hf,mul_sum]

theorem total {ι : Type} (s : Finset ι) (f : ι → Pages → FE2) (hf : ∀ i, Fuses (f i)) :
    Fuses (fun p => ∑ i ∈ s, f i p) := by
  intro r
  rw [sum_comm (s := range 64)]
  exact sum_congr rfl fun i _ => hf i r

theorem run (n : Nat) (f : Nat → Pages → FE2) (hf : ∀ i, Fuses (f i)) :
    Fuses (fun p => sumRangeFE2 n fun i => f i p) := by
  simp only [sumRangeFE2_eq]
  exact total _ f hf

theorem state (r lo : List FE2) (low : Pages) (l : Nat) :
    Fuses (fun p => stateRuns r lo ⟨low,p⟩ l) := by
  simp only [stateRuns,m2B_mul]
  exact add (scale _ (run _ (fun j p => cacheEq (r.drop 7) j * p (20*l+j))
    (fun _ => scale _ (cell _)))) (scale _ (cell _))

theorem sig (w low : Pages) (l : Nat) :
    Fuses (fun p => sigCache w ⟨low,p⟩ l) := by
  intro rows
  simp only [sigCache,mul_sum]
  exact sum_comm

theorem stride (u v low : Pages) (step base a : Nat) :
    Fuses (fun p => strideCache u v ⟨low,p⟩ step base a) := by
  intro rows
  simp only [strideCache,sumRangeFE2_eq]
  rw [sum_comm (s := range 64)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  split
  · simp only [Option.getD_some,mul_sum]
    exact sum_comm
  · simp

theorem pair (r lo : List FE2) (low : Pages) (a b n : Nat) :
    Fuses (fun p => pairCache r lo ⟨low,p⟩ a b n) := by
  intro rows
  by_cases h : a%128 = 0 ∧ b%128 = 0
  · simp only [pairCache,ite_eq_left h,sumRangeFE2_eq,mul_sum,sum_add_distrib]
    exact congrArg₂ (· + ·) sum_comm sum_comm
  · simp only [pairCache,h,↓reduceIte,sumRangeFE2_eq,mul_sum]
    exact sum_comm

theorem typed (r lo : List FE2) (low : Pages) :
    Fuses (fun p => typedCache r lo ⟨low,p⟩) := by
  have slot (i : Nat) :
      Fuses (fun p => eqAtFB r i * (address i).elim 0 (fun j => low j * p (j/128))) := by
    cases address i with
    | none => exact scale _ zero
    | some j => exact scale _ (scale _ (cell _))
  simp only [typedCache]
  refine add (pair _ _ _ _ _ _) (add (pair _ _ _ _ _ _) (add (pair _ _ _ _ _ _)
    (add (pair _ _ _ _ _ _) (add ?_ (add ?_ ?_)))))
  · exact run _ (fun l p => pairCache r lo ⟨low,p⟩ (xsY+512*l+60) (xAddr 0 l) 449)
      (fun _ => pair _ _ _ _ _ _)
  · exact run _ (fun l p => pairCache r lo ⟨low,p⟩ (ysY+512*l+60) (yAddr 2052 l) 449)
      (fun _ => pair _ _ _ _ _ _)
  · exact run _ (fun i p => eqAtFB r (mdY+i) *
      (address (mdY+i)).elim 0 (fun j => low j * p (j/128))) (fun _ => slot _)

theorem scalar (o : Wire.FastResult) (lo : List FE2) (low : Pages) :
    Fuses (fun p => scalarCache o ⟨low,p⟩ lo) := by
  by_cases h : o.coeff = 0
  · simp only [scalarCache,h,↓reduceIte]; exact zero
  · simp only [scalarCache,h,↓reduceIte]; exact scale _ (typed _ _ _)

end Fuses
end Packed674.Unified.Terminal.Grid
