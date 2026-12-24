-- New for M-c3x (C7 stage 2, item 3): the fuel lemma and the program-size bound of the stage-2 extractor program
-- `layeredIR2 descentBody`, in the form `SmallCapsRunClock.costLayered` / `SmallCapsResourceSize.layeredIR_size`
-- use today (`fuel6 t = 2^47 + 8192·t`, `progCap`; `claim.json` unchanged).
import SmallCapsExtract2
import SmallCapsRunClock

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
open Multiproof.SmallCaps
open Multiproof.SmallCaps2 (packedBytes2 staticSlots2 codedSlots2 codedSlots2_length frontSlots2
  frontSlots2_length streamBase2)
open ShortFrontAligned (recoverList denseChainK)

/-! ## The pieces -/

theorem staticSlots2_length : staticSlots2.length ≤ 7776 := by
  have := (List.filter_sublist (p := fun x : (Nat × Nat) × Nat => x.1.2 == 8)
    (l := frontSlots2.zipIdx)).length_le
  rw [List.length_zipIdx, frontSlots2_length.1] at this
  exact this

theorem cost_recoverPacked2 (t : Nat) : cost recoverPacked2 t ≤ 457000 := by
  have a : cost (recoverList staticSlots2) t ≤ 41 * staticSlots2.length + 1 :=
    ShortFrontAligned.prefix_fold_cost staticSlots2 t
  have b := NonceCode.decodeFront_cost streamBase2 t codedSlots2
  have l := staticSlots2_length
  rw [codedSlots2_length] at b
  -- M-hr: an equation instead of `change` (the `change` made the kernel evaluate `cost` on the program).
  have sq : ∀ p q : XIR, cost (.seq p q) t = cost p t + cost q t + 1 := fun _ _ => rfl
  rw [show cost recoverPacked2 t = cost (recoverList staticSlots2) t +
      cost (NonceCode.decodeFront streamBase2 codedSlots2) t + 1 by rw [recoverPacked2, sq]]
  omega

theorem chainTable_length_le : chainTable.length = 4484 := by
  rw [chainTable_length, nCh6_P17] <;> rfl

theorem compactTable2_le : compactTable2.length ≤ chainTable.length := by
  rw [compactTable2_length, chainTable_length_le]
  decide

theorem compact_chain2At (pL : Nat) : FrontChain (compactChain2At pL) where
  wf := ShortFrontAligned.wf_denseChainK _ _ _ _ _ _ (wf_cpsIR _)
  noOut := ShortFrontAligned.hasOut_denseChainK _ _ _ _ _ _ (hasOut_cpsIR _)
  cost := fun t => (ShortFrontAligned.cost_denseChainK_le _ _ _ _ _ _ _ t).trans (by
    have := cost_cpsIR t ckCopies2
    have h4 : ckCopies2.length = 4 := rfl
    have := compactTable2_le
    unfold sdCk2
    omega)
  size := (ShortFrontAligned.size_denseChainK_le ..).trans (by
    have := sizeIR_cpsIR ckCopies2
    have h4 : ckCopies2.length = 4 := rfl
    have := compactTable2_le
    unfold sdCk2
    omega)

/-- The stage-2 chain scan has today's chain facts (its table is shorter than today's full table). -/
theorem compact_chain2 : FrontChain compactChain2 where
  wf := (subst_compactChain2 (posL packedBytes2)).wf_iff.mpr (compact_chain2At (posL packedBytes2)).wf
  noOut := ((subst_compactChain2 (posL packedBytes2)).hasOut_eq).trans (compact_chain2At (posL packedBytes2)).noOut
  cost := fun t => by
    rw [(subst_compactChain2 (posL packedBytes2)).cost_eq t]
    exact (compact_chain2At (posL packedBytes2)).cost t
  size := by
    rw [(subst_compactChain2 (posL packedBytes2)).sizeIR_eq]
    exact (compact_chain2At (posL packedBytes2)).size

attribute [local irreducible] layeredFillTab2 fillTab2 recoverPacked2 compactChain2 compactChain2At fallbackChain recoverFallback

theorem compactFront2_cost (t : Nat) : cost compactFront2 t ≤ 450000000000+2700*t := by
  rw [(subst_compactFront2 (posL packedBytes2)).cost_eq t]
  have c := (compact_chain2At (posL packedBytes2)).cost t
  rw [chainTable_length_le] at c
  have r : cost (layeredReads (posL packedBytes2) compactCapBase2) t = 149359296556 := by
    simp only [layeredReads,cost,cost_read6IR]
    norm_num [readCost6]
  have recCost := cost_recoverPacked2 t
  have reset : cost resetDense t = 5 := rfl
  unfold compactFront2At
  simp only [layeredFront,cost,reset,r,cost_idxIR4]
  omega

theorem reqs2_length : reqs2.length = reqs.length := List.length_map ..

theorem cpOf_length_le (s : Src) (d : Nat) : (cpOf s d).length ≤ 2 := by
  cases s <;> simp [cpOf]

theorem flatMap_cpOf_le (f : Nat × Nat → Src) :
    ∀ rs : List (Nat × Nat), (rs.flatMap fun r => cpOf (f r) r.2).length ≤ 2 * rs.length
  | [] => by simp
  | r :: rs => by
    have h := flatMap_cpOf_le f rs
    have h1 := cpOf_length_le (f r) r.2
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem reqs_length : reqs.length = 551 := by decide +kernel

theorem layeredFillTab2_length : layeredFillTab2.length ≤ 1102 := by
  have h := flatMap_cpOf_le (fun r => srcsD2.getD r.1 default) reqs2
  rw [reqs2_length, reqs_length] at h
  rw [layeredFillTab2, List.length_map, fillTab2]
  exact le_trans h (by norm_num)

/-! ## The fallback branch at stage 2 (M-c7e) -/

theorem fallbackSlots2_fits (size : Nat) (h : ShortFrontAligned.denseBase+ShortFrontAligned.denseWords ≤ size) :
    ∀ e ∈ fallbackSlots2, ShortFrontAligned.SlotFits size e := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  have hJ := List.mem_range.mp hj
  have hL : layoutWord2 j < 20676 := by
    unfold layoutWord2
    split_ifs <;> omega
  simp only [ShortFrontAligned.SlotFits]
  change 33488896+9553 ≤ size at h
  change 5+8*layoutWord2 j/8+1 < 2^64 ∧ 33488896+j < 2^64 ∧ 33488896+j < size
  exact ⟨by omega, by omega, by omega⟩

theorem fallback_front2 : FrontRecover recoverFallback2 :=
  recoverList_front fallbackSlots2 (by simp [fallbackSlots2])
    (fun e he => by
      obtain ⟨j, h, rfl⟩ := List.mem_map.mp he
      have := List.mem_range.mp h
      change j < 9384
      omega)
    fallbackSlots2_fits

theorem chainTable2_le : chainTable2.length ≤ chainTable.length := by
  have a := chainTable2_prefix_length (Multiproof.SmallCaps2.nCh2+1)
  have b := chainTable_length_le
  have c := nCh2_eq
  change ((List.range (Multiproof.SmallCaps2.nCh2+1)).flatMap chainEntry2).length ≤ _
  omega

/-- The stage-2 fallback chain scan has today's chain facts. -/
theorem fallback_chain2 : FrontChain fallbackChain2 where
  wf := ShortFrontAligned.wf_denseChain ..
  noOut := ShortFrontAligned.hasOut_denseChain ..
  cost := fun t => (ShortFrontAligned.cost_denseChain_le _ _ _ t).trans (by have := chainTable2_le; omega)
  size := (ShortFrontAligned.size_denseChain_le ..).trans (by have := chainTable2_le; omega)

attribute [local irreducible] fallbackChain2 recoverFallback2

theorem layeredFill2_cost (t : Nat) : cost layeredFill2 t ≤ 23146 := by
  have f := cost_cpsIR t layeredFillTab2
  have n := layeredFillTab2_length
  unfold layeredFill2
  omega

theorem layeredIR2_eq (D : XIR) : layeredIR2 D =
    .seq (parseIR packedBytes2) (.ite rIsK
      (.seq checkFallbackSize2 (.ite rB0
        (.seq (.ite rIsSz compactFront2 fallbackFront2) (.seq layeredFill2 (.seq D layeredOut)))
        (.blk []))) wIR) := rfl

attribute [local irreducible] cost layeredIR2 layeredDec2 compactFront2 layeredFill2

/-! ## The fuel lemma -/

private theorem boundedAssembly2 (p q f d o parse check w : XIR) (t : Nat)
    (hp : cost p t ≤ 450000000000+2700*t) (hq : cost q t ≤ 450000000000+2700*t)
    (hf : cost f t ≤ 23146) (hd : cost d t ≤ 43980465111040) (ho : cost o t ≤ 25000000)
    (hparse : cost parse t ≤ 40) (hc : cost check t ≤ 40) (hw : cost w t ≤ 30+8*t) :
    mem6+mpwX*t+cost (.seq parse (.ite rIsK (.seq check (.ite rB0
      (.seq (.ite rIsSz p q) (.seq f (.seq d o))) (.blk []))) w)) t+8 ≤ fuel6 t := by
  have front : max (cost p t) (cost q t) ≤ 450000000000+2700*t := max_le hp hq
  have emp : cost (.blk []) t = 1 := by unfold cost; rfl
  simp only [cost_seq_eq,cost_ite_eq,emp]
  have next : max ((max (cost p t) (cost q t)+1)+
            (cost f t+(cost d t+cost o t+1)+1)+1)
            (1) ≤ 50000000000000+2700*t := by
    apply max_le <;> omega
  have total : max (cost check t+
      (max ((max (cost p t) (cost q t)+1)+
        (cost f t+(cost d t+cost o t+1)+1)+1)
        (1)+1)+1) (cost w t) ≤ 50000000000050+2700*t := by
    apply max_le <;> omega
  simp only [mem6,mpwX,fuel6]
  norm_num
  omega

/-- **The fuel lemma at stage 2**: the stage-2 extractor program runs within today's fuel `fuel6 t`
(`2^47 + 8192·t`) on an input tape of `t` words, in the form of `costLayered`. -/
theorem costLayered2 (t : Nat) : mem6+mpwX*t+cost (layeredIR2 descentBody) t+8 ≤ fuel6 t := by
  have hp := compactFront2_cost t
  have hf := front_cost_le (posL answerFallbackBytes2) recoverFallback2 fallback_front2 fallbackChain2
    fallback_chain2 capW2 t
  have ff := layeredFill2_cost t
  have hd : cost descentBody t ≤ descCost6+8796093022208 := descent_ok.cost t
  have dc : descCost6 ≤ 35184372088832 := descCost6_le
  have out := (layered_out_bounds t).1
  have hp' : cost (parseIR packedBytes2) t ≤ 40 := by simp [parseIR,readAt,kindPs,cost,blkSteps]
  have hc : cost checkFallbackSize2 t ≤ 40 := by simp [checkFallbackSize2,wCntPs,cost,blkSteps]
  have hw : cost wIR t ≤ 30 + 8*t := by simp [wIR,wPre,wBody,wCntPs,readAt,cost,blkSteps,Aff.eval]; omega
  have d : cost descentBody t ≤ 43980465111040 :=
    hd.trans (Nat.add_le_add_right dc 8796093022208)
  rw [layeredIR2_eq]
  exact boundedAssembly2 compactFront2 fallbackFront2 layeredFill2 descentBody layeredOut
    (parseIR packedBytes2) checkFallbackSize2 wIR t hp hf ff d out hp' hc hw

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.costLayered2
#print axioms Multiproof.SmallCapsX2.msgs2_kept
#print axioms Multiproof.SmallCapsX2.layoutWord2_local
