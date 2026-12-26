import SmallCapsMachineFacts
import SmallCapsVirtualTape
import ShortFrontChainModel
import Lvm6XTop
import Lvm6XIndOk18

section
-- SmallCapsResourceSegSize
section
-- SmallCapsResourceFrontSize
section
-- SmallCapsExtractChain
set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (DenseState DenseTape denseChain denseBase denseWords logicalFront)

theorem chainEntry_length (p : Nat) : (chainEntry p).length = 4 := by
  unfold chainEntry
  split <;> rfl

theorem chainTable_length : chainTable.length = 4*(nCh6 P17+1) := by
  rw [chainTable, List.length_flatMap]
  simp only [chainEntry_length,List.map_const',List.length_range,List.sum_replicate,smul_eq_mul]
  ring

theorem chainEntry_getD {p k : Nat} (hp : p ≤ nCh6 P17) (hk : k < 4) :
    chainTable.getD (4*p+k) 0 = (chainEntry p).getD k 0 :=
  getD_flatMap4 chainEntry chainEntry_length _ p k (by omega) hk

theorem msgKept {p : Nat} (hp0 : 0 < p) (hpN : p < nCh6 P17) : allowedMsg (msg6 P17 p) := by
  apply of_decide_eq_true (List.all_eq_true.mp msgs_kept _ _)
  have h : p-1 < (msgs6 P17).length := by simp only [nCh6] at hpN; omega
  rw [msg6, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem compactMsg_small {p : Nat} (hp0 : 0 < p) (hp : p ≤ nCh6 P17) :
    (compactMsg p).1 ≤ 71496 := by
  unfold compactMsg
  dsimp only
  split
  · decide
  · rename_i nonzero
    have hp' : p < nCh6 P17 := by
      by_contra! h
      have out : (msgs6 P17).length ≤ p-1 := by simp only [nCh6] at h; omega
      exact nonzero (by rw [msg6, List.getD_eq_default _ _ out])
    obtain ⟨_, _, h⟩ := (msgKept hp0 hp').resolve_left nonzero
    unfold localOffset
    split_ifs <;> omega

theorem table_matches (c : Digest) (p raw : Proof) (L : Log) (hsize : raw.size = piLenOf P17)
    (read : ∀ j < 8937, (packBytes p.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (layoutWord j) 0)
    (enough : 71496 ≤ p.size) :
    TabW (extractorInput c p L).toArray (fsQ6 P17 raw) (nCh6 P17) chainTable := by
  refine ⟨chainTable_length, fun i hi0 hiN => ⟨?_, fun hiN' d => ?_⟩⟩
  · rw [chainEntry_getD hiN (by norm_num), chainEntry, if_neg (by omega)]
    show (toWord (5+(compactMsg i).1/8)).toNat < 2^62
    have h := compactMsg_small hi0 hiN
    rw [toNat_toWord (by omega)]
    omega
  · have h := compactMsg_small hi0 hiN
    obtain ⟨ho, hl, hol, _⟩ := msg6_ok P17 chainOK6_P17 hi0 hiN'
    have e0 := chainEntry_getD hiN (k := 0) (by norm_num)
    have e1 := chainEntry_getD hiN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0,e1,chainEntry,if_neg (by omega)]
    have hz : (fsQ6 P17 raw i d).size = 32+(msg6 P17 i).2 := by
      rw [fsQ6, if_neg (by omega), ByteArray.size_append, extract_size raw (by omega), digestBytes_size]
    refine ⟨by rw [hz]; rfl, by rw [hz]; have h := chainOK6_P17.pz; omega, fun j hj => ?_⟩
    rw [hz] at hj
    rw [fsQ6_data P17 i hi0, packBytes_appendK _ _ (k := 4) (by simp)]
    show _ = if j < 4 then _ else (extractorInput c p L).toArray.getD
      ((toWord (5+(compactMsg i).1/8)).toNat + (j-4)) 0
    split_ifs with h4
    · rfl
    · have nonzero : (msg6 P17 i).2 ≠ 0 := by omega
      have j' : j-4 < (msg6 P17 i).2/8 := by omega
      obtain ⟨_, bound, addr⟩ :=
        layoutWord_local (msgKept hi0 hiN') nonzero j'
      have off : (compactMsg i).1 = localOffset (msg6 P17 i).1 := by simp [compactMsg, nonzero]
      rw [toNat_toWord (by omega), Nat.add_assoc, off, getD_toArray,
        tape_getD_proof c p L (by omega), ← List.getD_eq_getElem _ 0, read _ bound, addr]
      generalize msg6 P17 i = m at ho hl hol j' ⊢
      obtain ⟨a, ha⟩ : ∃ a, m.1 = 8*a := ⟨m.1/8,by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, m.2 = 8*n := ⟨m.2/8,by omega⟩
      rw [ha,hn] at hol ⊢
      rw [hn] at j'
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
      exact extract_words raw (by omega) (by omega)

end Multiproof.SmallCaps

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (DenseState DenseTape denseChain denseBase denseWords logicalFront)

theorem chain_recovered (c : Digest) (p raw : Proof) (L : Log) (s : St)
    (hraw : raw.size = piLenOf P17) (enough : logicalFront ≤ p.size)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hSt : ¬ StateHit L) (inv : Inv s.M) (scratch : ShortFrontAligned.DenseScratchZero s)
    (size : chEnd ≤ s.M.size)
    (dense : ∀ j < 8937, rd s.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord j) 0) :
    let I := (extractorInput c p L).toArray
    let final := semXIR I (denseChain (posL p.size) (nCh6 P17) chainTable sd6) s
    (∀ i < nCh6 P17, ∀ a,
      fmAns (fsQ6 P17 raw) zeroDL L i = some a → ∀ m < 4,
      rd final.M (ansB+4*i+m) = (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd final.M y = rd s.M y) := by
  dsimp only
  let v := virtualOf p s
  have sz : v.size = p.size := virtualOf_size s enough
  have read : ∀ j < 8937, (packBytes v.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (layoutWord j) 0 := by
    intro j hj
    rw [virtualOf_word enough (by change j < 9553; omega), dense j hj]
  have table := table_matches c v raw L hraw read (by rw [sz]; exact le_trans (by decide) enough)
  have hV : (extractorInput c v L).length ≤ 2^64 := (tape_length_eq c p v L sz).trans_le ht
  have model := virtualOf_model c p L s enough inv scratch
  have len : chainTable.length ≤ 8192 := by
    rw [chainTable_length]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt chainOK6_P17.nCh)) (by decide)
  rw [ShortFrontAligned.denseChain_exact _ _ s _ _ _ chainOK6_P17.nCh len model size]
  have eqPos : 5+(v.size+7)/8 = posL p.size := by rw [sz]; rfl
  obtain ⟨-, hans, hheap⟩ := chainIR_sem c v L eqPos hq hV
    chainOK6_P17.nCh table (seedOK_sd6 _) (st₀ := zeroDL) (by rw [fsQ6, if_pos rfl]; rfl) s inv size
  refine ⟨fun i hi a ha m hm => ?_, hheap⟩
  have hs : ∀ i d, 0 < i → stateIn (fsQ6 P17 raw i d) = some d :=
    fun i d hi => stateIn_fsQ6 P17 chainOK6_P17 raw hi d
  have hsc := scanC_answers (N := nCh6 P17) (st₀ := zeroDL) hs hSt hi
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nCh6 P17) (st₀ := zeroDL) (L := L) (T := fsQ6 P17 raw) hs hSt).1
  have good : i < (scanC (fsQ6 P17 raw) (nCh6 P17) zeroDL L).1 := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hsc).1
  have answer : (scanC (fsQ6 P17 raw) (nCh6 P17) zeroDL L).2.2.getD i default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [hans i good m hm, answer]

end Multiproof.SmallCaps

end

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

theorem sum_packed_recovery : (frontSlots.zipIdx.map fun x => recoveryCount x.1).sum ≤ 268200 := by
  have h := sum_recovery_le frontSlots.zipIdx 30 (fun x _ => by
    unfold recoveryCount
    split_ifs <;> decide)
  rw [List.length_zipIdx,frontSlots_length] at h
  exact h.trans (by decide)

theorem sum_fallback_recovery : (fallbackSlots.map fun x => recoveryCount x.1).sum ≤ 107300 := by
  have h := sum_recovery_le fallbackSlots 12 (fun x hx => by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    simp [recoveryCount])
  rw [show fallbackSlots.length = 8937 by simp [fallbackSlots]] at h
  exact h.trans (by decide)

theorem size_layeredFront (pos : Nat) (caps : Nat → Nat) (slots : List ((Nat × Nat) × Nat)) :
    sizeIR (layeredFront pos (recoverList slots) caps) ≤ (slots.map fun x => recoveryCount x.1).sum+63500 := by
  have hchain := ShortFrontAligned.size_denseChain_le pos (nCh6 P17) chainTable
  rw [chainTable_length] at hchain
  have hmax := chainOK6_P17.nCh
  have bound : nCh6 P17 ≤ 1120 := by rw [nCh6, msgs6, sched6_P17_eq]; decide +kernel
  have index : sizeIR (idxIR4 bX6 pos) = 294 := by
    rw [show sizeIR (idxIR4 bX6 pos) = sizeIR (idxIR4 bX6 pL6) from rfl]
    exact sizeIR_idxIR6
  simp only [layeredFront, layeredReads, sizeIR_seq, sizeIR_read6IR, readSize6, size_recover, index]
  have reset : sizeIR resetDense = 5 := rfl
  rw [reset]
  omega

end Multiproof.SmallCaps

end

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

theorem size_emitLeft : sizeIR emitLeftChild ≤ 120000 := by
  have h := reorderChild_size
  have x : segSize proofSegment + segSize traceSegment ≤ 25000 := by decide +kernel
  simp only [emitLeftChild, emitSegment, sizeIR_seq, sizeIR_segIR, sizeIR_outCpIR]
  have eq (b : Nat) : sizeIR (leftPre b) = 5 := rfl
  simp only [eq]
  omega

end Multiproof.SmallCaps

end

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverList denseChain)

theorem size_layeredOut : sizeIR layeredOut ≤ 145000 := by
  have h := size_emitLeft
  simp only [layeredOut, layeredNodeOut, sizeIR_seq]
  change sizeIR (readAt rB6 6) +
    (sizeIR (emit6IR (toWord 1)) + (sizeIR (tcp6IR 12 4) + (sizeIR (leafStmtIR 8 7) +
      (sizeIR emitLeftChild + sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6) + 1) + 1) + 1) + 1 +
      sizeIR (leafOutIR nD treeColB6 treeStride6) + 1) + 1 ≤ 145000
  have h₀ : sizeIR (readAt rB6 6) = 3 := rfl
  have h₁ : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h₂ : sizeIR (tcp6IR 12 4) ≤ 100 := by decide
  have h₃ : sizeIR (leafStmtIR 8 7) ≤ 12000 := by rw [sizeIR_leafStmtIR]; decide
  have h₄ : sizeIR (rightOutIR nD treeColB6 treeStride6 sLB6) ≤ 1000 := by decide
  have h₅ : sizeIR (leafOutIR nD treeColB6 treeStride6) ≤ 1000 := by decide
  omega

theorem sizeIR_ite (r : Nat) (p q : XIR) : sizeIR (.ite r p q) = sizeIR p+sizeIR q+1 := rfl

theorem sizeIR_check : sizeIR checkFallbackSize = 5 := rfl

attribute [local irreducible] sizeIR descentBody compactFront fallbackFront layeredOut

end Multiproof.SmallCaps
