import ShortFrontRecoverFold
import ShortFrontDenseShape

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace ShortFrontAligned
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

attribute [local irreducible] layout expandFront
def resetDense : XIR :=
  .blk [.const rDensePos 0, .const rDenseTmp 0, .const rDenseAux 0]

theorem noLoop_recover (slots : List ((Nat × Nat) × Nat)) : NoLoopT (recoverList slots) := by
  induction slots with
  | nil => trivial
  | cons x xs ih => exact ⟨recoverSlot_noLoop .., ih⟩

theorem recover_noOut (slots : List ((Nat × Nat) × Nat)) : hasOut (recoverList slots) = false := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
    have noOne : hasOut (recoverSlot x.2 x.1) = false := by
      unfold recoverSlot recoverWord joinedWord
      split <;> (first | split | skip) <;>
        simp [hasOut, alignPair, maskWord, readAt]
    change (hasOut (recoverSlot x.2 x.1) || hasOut (recoverList xs)) = false
    rw [noOne, ih]
    rfl


theorem wf_reset : WF resetDense := by
  simp +decide [resetDense, WF, Prim.dst, rDensePos, rDenseTmp, rDenseAux]

theorem resetScratch (I : Array Word) (s : St) (inv : Inv s.M) :
    DenseScratchZero (semXIR I resetDense s) := by
  have fit : regs ≤ s.M.size := inv.1
  change DenseScratchZero ⟨setScratch s.M 0 0 0,s.o⟩
  refine ⟨read_scratch_pos _ 0 0 0 (by change 212 < s.M.size; change 256 ≤ s.M.size at fit; omega),
    read_scratch_tmp _ 0 0 0 (by change 213 < s.M.size; change 256 ≤ s.M.size at fit; omega), ?_⟩
  change rd (setScratch s.M 0 0 0) rDenseAux = 0
  unfold setScratch
  apply rd_set_self
  simp only [size_set, rDenseAux]
  change 256 ≤ s.M.size at fit
  omega

theorem resetHeap (I : Array Word) (s : St) (j : Nat) (hj : regs ≤ j) :
    rd (semXIR I resetDense s).M j = rd s.M j := by
  change rd (setScratch s.M 0 0 0) j = rd s.M j
  apply rd_setScratch_other
  simp only [separate, regs, rDensePos, rDenseTmp, rDenseAux] at *
  omega

def recoveryCount (item : Nat × Nat) : Nat :=
  (if item.1 % 8 = 0 then 12 else 26) + (if item.2 = 8 then 0 else 4)

theorem size_recoverSlot (j : Nat) (item : Nat × Nat) :
    sizeIR (recoverSlot j item)+1 = recoveryCount item := by
  unfold recoverSlot recoverWord joinedWord recoveryCount
  dsimp only
  by_cases h : item.2 = 8 <;> by_cases z : item.1 % 8 = 0 <;>
    simp [h, z, alignPair, maskWord, readAt, sizeIR, blkSteps]

theorem size_recover (xs : List ((Nat × Nat) × Nat)) :
    sizeIR (recoverList xs) = (xs.map (fun x => recoveryCount x.1)).sum+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := size_recoverSlot x.2 x.1
    change sizeIR (recoverSlot x.2 x.1) + sizeIR (recoverList xs) + 1 =
      recoveryCount x.1 + (xs.map (fun x => recoveryCount x.1)).sum + 1
    omega

theorem sum_recovery_le (xs : List ((Nat × Nat) × Nat)) (n : Nat)
    (h : ∀ x ∈ xs, recoveryCount x.1 ≤ n) :
    (xs.map fun x => recoveryCount x.1).sum ≤ n*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have b := h x (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega


def setup : XIR := .seq recoverPrefix resetDense

private theorem setup_facts (xs : List ((Nat × Nat) × Nat)) (len : xs.length = 11819) :
    WF (.seq (recoverList xs) resetDense) ∧
    NoLoopT (.seq (recoverList xs) resetDense) ∧
    hasOut (.seq (recoverList xs) resetDense) = false ∧
    (∀ t, cost (.seq (recoverList xs) resetDense) t ≤ 500000) ∧
    sizeIR (.seq (recoverList xs) resetDense) ≤ 500000 := by
  refine ⟨⟨prefix_fold_wf xs, wf_reset⟩, ⟨noLoop_recover xs, trivial⟩, ?_, ?_, ?_⟩
  · change (hasOut (recoverList xs) || false) = false
    rw [recover_noOut]
    rfl
  · intro t
    have hc : cost (recoverList xs) t ≤ 41 * xs.length + 1 := prefix_fold_cost xs t
    have he : cost resetDense t ≤ 10 := by simp [resetDense, cost, blkSteps]
    change cost (recoverList xs) t + cost resetDense t + 1 ≤ _
    omega
  · have hc := sum_recovery_le xs 30 (fun x _ => by unfold recoveryCount; split_ifs <;> decide)
    have he : sizeIR resetDense ≤ 10 := by simp [resetDense, sizeIR, blkSteps]
    change sizeIR (recoverList xs) + sizeIR resetDense + 1 ≤ _
    rw [size_recover]
    omega

private theorem setup_spec : WF setup ∧ NoLoopT setup ∧ hasOut setup = false ∧
    (∀ t, cost setup t ≤ 500000) ∧ sizeIR setup ≤ 500000 :=
  setup_facts layout.zipIdx (by rw [List.length_zipIdx, layout_length]; rfl)

theorem wf_setup : WF setup := setup_spec.1
theorem noLoop_setup : NoLoopT setup := setup_spec.2.1
theorem hasOut_setup : hasOut setup = false := setup_spec.2.2.1
theorem cost_setup (t : Nat) : cost setup t ≤ 500000 := setup_spec.2.2.2.1 t
theorem size_setup : sizeIR setup ≤ 500000 := setup_spec.2.2.2.2

end ShortFrontAligned
