import SmallCapsMachineFacts
import SmallCapsExtractChain
import Lvm6XIndOk18

set_option autoImplicit false
set_option maxRecDepth 30000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList recoverSlot denseChain)

def descentBody : XIR := descX6 (LvD FDep) finX

theorem descent_ok : DescOk6 descentBody := descOk6 FDep

def recoveryCount (item : Nat × Nat) : Nat :=
  (if item.1 % 8 = 0 then 12 else 26) + (if item.2 = 8 then 0 else 4)

theorem size_recoverSlot (j : Nat) (item : Nat × Nat) :
    sizeIR (recoverSlot j item)+1 = recoveryCount item := by
  unfold recoverSlot ShortFrontAligned.recoverWord ShortFrontAligned.joinedWord recoveryCount
  dsimp only
  by_cases h : item.2 = 8 <;> by_cases z : item.1 % 8 = 0 <;>
    simp [h, z, ShortFrontAligned.alignPair, ShortFrontAligned.maskWord, readAt, sizeIR, blkSteps]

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

theorem size_recoverPacked : sizeIR recoverPacked ≤ 261000 := by
  have h := sum_recovery_le staticSlots 12 (fun x hx => by
    obtain ⟨slot, w⟩ := mem_staticSlots hx
    obtain ⟨-, kind⟩ := slot_kind slot
    have al : x.1.1 % 8 = 0 := by rcases kind with k | k <;> omega
    unfold recoveryCount
    simp [al, w])
  have l := staticSlots_length
  have d := NonceCode.decodeFront_size streamBase codedSlots
  rw [codedSlots_length] at d
  have s := size_recover staticSlots
  change sizeIR (recoverList staticSlots) + sizeIR (NonceCode.decodeFront streamBase codedSlots) + 1 ≤ _
  omega

theorem sum_fallback_recovery : (fallbackSlots.map fun x => recoveryCount x.1).sum ≤ 110000 := by
  have h := sum_recovery_le fallbackSlots 12 (fun x hx => by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    simp [recoveryCount])
  rw [show fallbackSlots.length = 6670 by simp [fallbackSlots]] at h
  exact h.trans (by decide)

theorem size_layeredFront (pos : Nat) (caps : Nat → Nat) (R : XIR) :
    sizeIR (layeredFront pos R caps) ≤ sizeIR R+63499 := by
  have hchain := ShortFrontAligned.size_denseChain_le pos (nCh6 P17) chainTable
  rw [chainTable_length] at hchain
  have hmax := chainOK6_P17.nCh
  have bound : nCh6 P17 ≤ 1020 := by rw [nCh6, msgs6, sched6_P17_eq]; decide +kernel
  have index : sizeIR (idxIR4 bX6 pos) = 294 := by
    rw [show sizeIR (idxIR4 bX6 pos) = sizeIR (idxIR4 bX6 pL6) from rfl]
    exact sizeIR_idxIR6
  simp only [layeredFront, layeredReads, sizeIR_seq, sizeIR_read6IR, readSize6, index]
  have reset : sizeIR resetDense = 5 := rfl
  rw [reset]
  omega

end Multiproof.SmallCaps
