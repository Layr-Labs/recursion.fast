import EVRegisters

set_option autoImplicit false
set_option maxRecDepth 200000
namespace EVFullFill.Recovery

open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X
open Multiproof Multiproof.SmallCaps Multiproof.SmallCaps2
open ShortFrontAligned (recoverList recoverSlot denseChainK denseBase)
open EvChain (chainCut2)
open EVFillWire (layeredFillEV copiesEV)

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


theorem stored_units :
    (staticSlots2.map (fun x => recoveryCount x.1)).sum = 71892 := by
  unfold staticSlots2
  rw [frontSlots2_eq]
  decide +kernel

theorem size_recoverPacked2 : sizeIR recoverPacked2 ≤ 147445 := by
  have d := NonceCode.decodeFront_size streamBase2 codedSlots2
  rw [codedSlots2_length] at d
  have s := size_recover staticSlots2
  rw [stored_units] at s
  rw [recoverPacked2, sizeIR_seq]
  omega

theorem size_scan (pos : Nat) : sizeIR (compactChain2At pos) ≤ 44868 := by
  have a := ShortFrontAligned.size_denseChainK_le pos chainCut2 compactTable2 sdCk2 (ckChain2+1) ckTl2 ckOff2
  rw [compactTable_words] at a
  have := sizeIR_sdCk2
  unfold compactChain2At
  omega

theorem size_rows (pos : Nat) : sizeIR (layeredReads pos compactCapBase2) = 12905 := by
  simp only [layeredReads, sizeIR_seq, sizeIR_read6IR]
  rfl

theorem size_idx (pos : Nat) : sizeIR (idxIR4 bX6 pos) = 294 := by
  rw [show sizeIR (idxIR4 bX6 pos) = sizeIR (idxIR4 bX6 pL6) from rfl]
  exact sizeIR_idxIR6

attribute [local irreducible] compactChain2At recoverPacked2 sizeIR

private theorem layeredSizeFromParts (idx packed reset chain rows : XIR)
    (hi : sizeIR idx = 294) (hp : sizeIR packed ≤ 147445)
    (hz : sizeIR reset = 5) (hc : sizeIR chain ≤ 44868) (hr : sizeIR rows = 12905) :
    sizeIR (.seq idx (.seq packed (.seq reset (.seq chain rows)))) ≤ 205521 := by
  simp only [sizeIR_seq]
  omega

theorem size_front (pos : Nat) : sizeIR (compactFront2At pos) ≤ 205521 := by
  have z : sizeIR resetDense = 5 := by unfold sizeIR resetDense; rfl
  exact layeredSizeFromParts _ _ _ _ _ (size_idx pos) size_recoverPacked2 z
    (size_scan pos) (size_rows pos)

theorem size_front_reg : sizeIR compactFront2 ≤ 205521 := by
  rw [(subst_compactFront2 (posL packedBytes2)).sizeIR_eq]
  exact size_front _

theorem size_fill : sizeIR layeredFillEV ≤ 1138 := by
  have a := sizeIR_cpsIR copiesEV
  rw [EVFillWire.relocated_ok.2.1] at a
  exact a

theorem size_pair : sizeIR (.seq compactFront2 layeredFillEV) ≤ 206660 := by
  rw [sizeIR_seq]
  have := size_front_reg
  have := size_fill
  omega

theorem size_branch (r : Nat) (p q : XIR) : sizeIR (.ite r p q) = sizeIR p + sizeIR q + 1 := by
  rw [sizeIR]

theorem guard_both_branches (q d o w parse check : XIR) (a b r : Nat)
    (hq : sizeIR q ≤ 177600) (hd : sizeIR d ≤ 340000) (ho : sizeIR o ≤ 145000)
    (hw : sizeIR w ≤ 40) (hparse : sizeIR parse ≤ 40) (hc : sizeIR check ≤ 40) :
    7 + sizeIR (.seq parse (.ite a
      (.seq check (.ite b (.seq (.ite r compactFront2 q)
        (.seq layeredFillEV (.seq d o))) (.blk []))) w)) + 1 ≤ progCap := by
  have hp := size_front_reg
  have hf := size_fill
  have emp : sizeIR (.blk []) = 1 := by unfold sizeIR; rfl
  simp only [sizeIR_seq,size_branch,emp,progCap]
  omega

end EVFullFill.Recovery
