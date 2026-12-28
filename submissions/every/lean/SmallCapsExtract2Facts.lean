-- New for M-c3x (C7 stage 2, item 2): static facts of the stage-2 extractor program, by evaluation: the caps it
-- reads are stored words of the compact front, every fill request's source is a chain draw or an aligned 16-byte
-- read of the raw proof, and the program fits in `progCap`.
import SmallCapsFuel2
import SmallCapsFill2Memo

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
open Multiproof.SmallCaps
open Multiproof.SmallCaps2 (packedBytes2 staticSlots2 codedSlots2 codedSlots2_length frontSlots2 nCh2
  streamBase2)
open ShortFrontAligned (recoverList)

/-! ## The caps -/

/-- Level `i`'s cap (`4·2^lv` words) lies, word by word, in stored slots of the stage-2 front at consecutive
packed offsets from `compactCapBase2 i` (`SmallCapsExtractProgram.capsKept` at stage 2). -/
def capsKept2 (i : Nat) : Bool :=
  let j := localOffset2 (8*(capW2 i-5))/8
  (List.range (4 * 2 ^ lv6 i)).all fun k =>
    let f := frontSlots2.getD (j+k) (0,0)
    f.2 == 8 && f.1 == 8*(compactCapBase2 i-5+k)

-- M-c8: `caps_kept2` through a drop/take run check, as stage 1's `SmallCapsExtractProgram.caps_kept` (the direct
-- `decide +kernel` over `frontSlots2.getD` peaked at 11.4 GB).
private def checkRun8S2 : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | off, f :: fs => f.2 == 8 && f.1 == off && checkRun8S2 (off + 8) fs

private theorem checkRun8S2_getD : ∀ (off : Nat) (xs : List (Nat × Nat)),
    checkRun8S2 off xs = true → ∀ k < xs.length,
      (xs.getD k (0, 0)).2 = 8 ∧ (xs.getD k (0, 0)).1 = off + 8 * k
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | off, f :: fs, h, 0, _ => by
    simp only [checkRun8S2, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, by simpa using h.1.2⟩
  | off, f :: fs, h, k + 1, hk => by
    simp only [checkRun8S2, Bool.and_eq_true, beq_iff_eq] at h
    have ih := checkRun8S2_getD (off + 8) fs h.2 k (by simpa using hk)
    exact ⟨ih.1, by simp only [List.getD_cons_succ]; rw [ih.2]; omega⟩

private def capsKeptFast2 (i : Nat) : Bool :=
  let j := localOffset2 (8*(capW2 i-5))/8
  let n := 4 * 2 ^ lv6 i
  let sl := (frontSlots2.drop j).take n
  sl.length == n && checkRun8S2 (8*(compactCapBase2 i-5)) sl

private theorem capsKept2_of_fast (i : Nat) (h : capsKeptFast2 i = true) : capsKept2 i = true := by
  simp only [capsKeptFast2, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hrun⟩ := h
  unfold capsKept2
  rw [List.all_eq_true]
  intro k hk
  have hk' : k < 4 * 2 ^ lv6 i := List.mem_range.mp hk
  have h1 := checkRun8S2_getD _ _ hrun k (by rw [hlen]; exact hk')
  have hget : ((frontSlots2.drop (localOffset2 (8*(capW2 i-5))/8)).take (4 * 2 ^ lv6 i)).getD k (0, 0) =
      frontSlots2.getD (localOffset2 (8*(capW2 i-5))/8 + k) (0, 0) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
      if_pos hk', List.getElem?_drop]
  rw [hget] at h1
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨h1.1, by rw [h1.2, Nat.mul_add]⟩

/-- The caps' raw tape words at stage 2 (today `capW6`: 108, 8127, 14539). -/
theorem capW2_eq : capW2 0 = 108 ∧ capW2 1 = 6519 ∧ capW2 2 = 12931 := by decide +kernel

-- M-c11: the caps' packed bases as values, through the slot literal (each evaluation of `compactCapBase2` evaluated
-- the slot table, about 4 s; `capGeometry2`, `frontOfRaw2` and `caps_kept_fast2` read these instead).
theorem compactCapBase2_eq : compactCapBase2 0 = 108 ∧ compactCapBase2 1 = 5686 ∧ compactCapBase2 2 = 5792 := by
  -- M-hr: by an equation instead of `unfold` (the `unfold` step alone cost the kernel about 4 s).
  have e : ∀ i, compactCapBase2 i = 5+(frontSlots2.getD (localOffset2 (8*(capW2 i-5))/8) (0,0)).1/8 := fun _ => rfl
  rw [e 0, e 1, e 2, Multiproof.SmallCaps2.frontSlots2_eq, capW2_eq.1, capW2_eq.2.1, capW2_eq.2.2]
  decide +kernel

private theorem caps_kept_fast2 : (List.range 3).all capsKeptFast2 = true := by
  -- M-c11: the three caps one by one, through the values above and the slot literal.
  rw [show (List.range 3).all capsKeptFast2 = (capsKeptFast2 0 && (capsKeptFast2 1 && (capsKeptFast2 2 && true)))
    from rfl]
  unfold capsKeptFast2
  rw [capW2_eq.1, capW2_eq.2.1, capW2_eq.2.2, compactCapBase2_eq.1, compactCapBase2_eq.2.1, compactCapBase2_eq.2.2,
    Multiproof.SmallCaps2.frontSlots2_eq]
  decide +kernel

theorem caps_kept2 : (List.range 3).all capsKept2 = true := by
  rw [List.all_eq_true]
  intro i hi
  exact capsKept2_of_fast i (List.all_eq_true.mp caps_kept_fast2 i hi)

/-! ## The fill sources -/

/-- **Every stage-2 fill request reads a draw of the stage-2 chain or an aligned 16-byte word pair of the raw
165,408-byte proof** (`Lvm6XFill18.reqOK` at stage 2). -/
theorem reqs2_ok : reqs2.all (fun r => srcOKAt 165408 nCh2 (srcsD2.getD r.1 default)) = true := by
  -- M-c8: through the fill-sources literal, as stage 1's `Lvm6XFill18.fillTab_facts` (the direct evaluation
  -- re-evaluated `srcsD2` per request and peaked at 30 GB).
  rw [all_getD_drop srcsD2 default ND2 (srcOKAt 165408 nCh2) reqs2 reqs2_ge, fillSources2_eq, ND2_val, nCh2_eq]
  -- M-c11: the requests as their literal, and the 551 lookups by one walk (`Multiproof.Walk.all_getD_walk`).
  rw [reqs2_lit, Multiproof.Walk.all_getD_walk fillSources2 default (fun r : Nat × Nat => r.1 - 4266)
    (fun s _ => srcOKAt 165408 892 s) reqs2L]
  decide +kernel

/-! ## The program's size -/

theorem size_recoverPacked2 : sizeIR recoverPacked2 ≤ 268200 := by
  have h : (staticSlots2.map fun x => recoveryCount x.1).sum ≤ 98100 := by
    unfold Multiproof.SmallCaps2.staticSlots2; rw [Multiproof.SmallCaps2.frontSlots2_eq]; decide +kernel
  have d := NonceCode.decodeFront_size streamBase2 codedSlots2
  rw [codedSlots2_length] at d
  have s := size_recover staticSlots2
  -- M-c10: the unfolding as an equation (the `change` made the kernel evaluate both sizes).
  have e : sizeIR recoverPacked2 =
      sizeIR (recoverList staticSlots2) + sizeIR (NonceCode.decodeFront streamBase2 codedSlots2) + 1 := by
    rw [recoverPacked2, sizeIR]
  omega

theorem parse2_size_bound : sizeIR (parseIR packedBytes2) ≤ 40 := by decide

theorem sum_fallback_recovery2 : (fallbackSlots2.map fun x => recoveryCount x.1).sum ≤ 107300 := by
  have h := sum_recovery_le fallbackSlots2 12 (fun x hx => by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    simp [recoveryCount])
  rw [show fallbackSlots2.length = 7776 by simp [fallbackSlots2]] at h
  exact h.trans (by decide)

private theorem assembly_size2 (p q f d o w parse check : XIR)
    (hp : sizeIR p ≤ 331800) (hq : sizeIR q ≤ 176300)
    (hf : sizeIR f ≤ 23146) (hd : sizeIR d ≤ 340000) (ho : sizeIR o ≤ 145000)
    (hw : sizeIR w ≤ 40) (hparse : sizeIR parse ≤ 40) (hc : sizeIR check ≤ 40) :
    7 + sizeIR (.seq parse (.ite rIsK
      (.seq check (.ite rB0 (.seq (.ite rIsSz p q) (.seq f (.seq d o))) (.blk []))) w)) + 1 ≤ progCap := by
  have emp : sizeIR (.blk []) = 1 := rfl
  simp only [sizeIR_seq,sizeIR_ite,emp,progCap]
  omega

attribute [local irreducible] toProg layeredFillTab2 fillTab2 recoverPacked2 recoverFallback layeredFront
  compactChain2 compactChain2At fallbackChain recoverFallback2 fallbackChain2
attribute [local irreducible] sizeIR

theorem compactFront2_bound : sizeIR compactFront2 ≤ 331800 := by
  rw [(subst_compactFront2 (posL packedBytes2)).sizeIR_eq]
  have a := size_layeredFront (posL packedBytes2) compactCapBase2 recoverPacked2
    (compactChain2At (posL packedBytes2)) (compact_chain2At (posL packedBytes2))
  have b := size_recoverPacked2
  unfold compactFront2At
  omega

/-- The stage-2 fallback front's size (M-c7e; today's `fallbackFront_bound`). -/
theorem fallbackFront2_bound : sizeIR fallbackFront2 ≤ 170900 := by
  have a := size_layeredFront (posL answerFallbackBytes2) capW2 recoverFallback2 fallbackChain2 fallback_chain2
  have s := size_recover fallbackSlots2
  have b := sum_fallback_recovery2
  -- M-c11: the unfoldings as equations (`unfold` made the kernel compare the unfolded sizes, 5.3 s).
  have e1 : fallbackFront2 = layeredFront (posL answerFallbackBytes2) recoverFallback2 fallbackChain2 capW2 := by
    rw [fallbackFront2]
  have e2 : recoverFallback2 = recoverList fallbackSlots2 := by rw [recoverFallback2]
  rw [e1]; rw [e2] at a ⊢
  omega

theorem layeredFill2_bound : sizeIR layeredFill2 ≤ 23146 := by
  have f := sizeIR_cpsIR layeredFillTab2
  have n := layeredFillTab2_length
  unfold layeredFill2
  omega

attribute [local irreducible] layeredIR2 layeredDec2

theorem layeredIR2_size : 7 + sizeIR (layeredIR2 descentBody) + 1 ≤ progCap := by
  rw [layeredIR2_eq]
  exact assembly_size2 compactFront2 fallbackFront2 layeredFill2 descentBody layeredOut wIR (parseIR packedBytes2)
    checkFallbackSize2 compactFront2_bound (fallbackFront2_bound.trans (by norm_num)) layeredFill2_bound descentBody_bound
    size_layeredOut witness_size_bound parse2_size_bound (by rw [sizeIR_check2]; decide)

theorem layeredExt2_size : (layeredExt2 descentBody).body.size ≤ progCap :=
  toProg_size_bound (layeredIR2 descentBody) layeredIR2_size

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.caps_kept2
#print axioms Multiproof.SmallCapsX2.capW2_eq
#print axioms Multiproof.SmallCapsX2.reqs2_ok
#print axioms Multiproof.SmallCapsX2.layeredExt2_size
