import EVMidFront
import SmallCapsCheckpointSeed
import SmallCapsMachineFacts
import ProjectedReadNoOut
import SmallCapsHeaderTape
import ShortFrontChainModel
import SmallCapsExtractChain

set_option autoImplicit false
set_option maxRecDepth 200000

namespace EVFullFill.Recovery

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Multiproof Multiproof.SmallCaps Multiproof.SmallCaps2
open EvChain (layoutWord2 localOffset2 layoutWord2_local chainCut2 allowedMsg2)
open ShortFrontAligned (DenseState denseChainK denseBase denseWords logicalFront noTape rDensePos rDenseTmp rDenseAux)
open Multiproof.TruncatedMerkle
open EVFillWire (layeredFillEV)

def compactMsg2 (p : Nat) : Nat × Nat :=
  let m := msg2 p
  (if m.2 = 0 then 0 else localOffset2 m.1, m.2)

def chainEntry2 (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0]
  else [toWord (32+(compactMsg2 p).2), toWord (5+(compactMsg2 p).1/8), 0, 0]

def compactTable2 : List Word := (List.range (chainCut2+1)).flatMap chainEntry2

theorem chainTable2_prefix_length (n : Nat) : ((List.range n).flatMap chainEntry2).length = 4*n := by
  have each : ∀ p, (chainEntry2 p).length = 4 := fun p => by unfold chainEntry2; split <;> rfl
  rw [List.length_flatMap]
  simp only [each, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

theorem compactTable2_length : compactTable2.length = 4*(chainCut2+1) :=
  chainTable2_prefix_length _

def ckTl2 : Nat := 32+(compactMsg2 (ckChain2+1)).2

def ckOff2 : Nat := 5+(compactMsg2 (ckChain2+1)).1/8

/-- The checkpoint's four tape words at stage 2. -/
def ckCopies2 : List (Bool × Nat × Nat) :=
  [(false, 5 + ckByte2/8, hB), (false, 5 + ckByte2/8 + 1, hB + 1), (false, 5 + ckByte2/8 + 2, hB + 2),
    (false, 5 + ckByte2/8 + 3, hB + 3)]

def sdCk2 : XIR := cpsIR ckCopies2

def compactChain2At (pL : Nat) : XIR :=
  denseChainK pL chainCut2 compactTable2 sdCk2 (ckChain2+1) ckTl2 ckOff2

theorem ckCopies2_tape : ∀ e ∈ ckCopies2, e.1 = false ∧ e.2.1 < 2^64 := by decide

theorem wf_sdCk2 : WF sdCk2 := wf_cpsIR _

theorem noLoopT_sdCk2 : NoLoopT sdCk2 := noLoopT_cpsIR _

theorem hasOut_sdCk2 : hasOut sdCk2 = false := hasOut_cpsIR _

theorem outs_sdCk2 (t : Nat) : outs sdCk2 t = 0 := outs_cpsIR t _

theorem cost_sdCk2 (t : Nat) : cost sdCk2 t ≤ 88 := cost_cpsIR t ckCopies2

theorem sizeIR_sdCk2 : sizeIR sdCk2 ≤ 88 := sizeIR_cpsIR ckCopies2


theorem seedOKK_ckConst2 (I J : Array Word) (st : Digest)
    (words : ∀ m < 4, I.getD (5 + ckByte2/8 + m) 0 = (packBytes st.toList).getD m 0) :
    SeedOKK (cpsConst I ckCopies2) J st := by
  refine ⟨wf_cpsConst I _, not_writes_cpsConst I (by decide) (by decide) (by decide) _,
    fun s inv size => ?_⟩
  have same : semXIR J (cpsConst I ckCopies2) s = semXIR I (cpsIR ckCopies2) s := by
    rw [cpsConst_eq I ckCopies2 s inv.1 ckCopies2_tape]
    exact congrFun (ShortFrontAligned.sem_other_tape J I _ (noTape_cpsConst I _)) s
  rw [same]
  obtain ⟨reads, keep, -, -, -⟩ := cpsIR_sem I hB (hB+4) ckCopies2 s inv
    (by unfold hB chEnd at *; omega) (by decide) (by decide)
  refine ⟨fun m hm => ?_, ?_, fun y hy out => keep y hy ?_⟩
  · have hit := reads (false, 5 + ckByte2/8 + m, hB + m) (by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> simp [ckCopies2])
    rw [hit]
    exact words m hm
  · exact frame I (cpsIR ckCopies2) s (wf_cpsIR _) inv rCn5 (by decide)
      (not_writes_cpsIR (by decide) (by decide) (by decide) _)
  · simp only [ckCopies2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- The twin is a seed block of the dense scan. -/
theorem denseSeed_ckConst2 (I physical virtual : Array Word) (st : Digest)
    (words : ∀ m < 4, I.getD (5 + ckByte2/8 + m) 0 = (packBytes st.toList).getD m 0) :
    ShortFrontAligned.DenseSeed physical virtual (cpsConst I ckCopies2) :=
  .of_seedOKK (seedOKK_ckConst2 I virtual st words) (noTape_cpsConst I _)
    (not_writes_cpsConst I (by decide) (by decide) (by decide) _)
    (not_writes_cpsConst I (by decide) (by decide) (by decide) _)
    (not_writes_cpsConst I (by decide) (by decide) (by decide) _)

/-- **The scan with the seed block is the scan with its twin**, on the tape the twin is taken
from. -/
theorem denseChainK_seed_eq2 (I : Array Word) (s : St) (hs : regs ≤ s.M.size) (pL N : Nat)
    (tab : List Word) (P0 tl off : Nat) :
    semXIR I (denseChainK pL N tab sdCk2 P0 tl off) s =
      semXIR I (denseChainK pL N tab (cpsConst I ckCopies2) P0 tl off) s := by
  simp only [denseChainK, sdCk2, semXIR_seq]
  rw [cpsConst_eq I ckCopies2 _ (by simp only [size_sem]; exact hs) ckCopies2_tape]

/-- The loop bounds of the scan with the seed block, from those of the scan with its twin. -/
theorem boundsOk_denseChainK_seed2 (I : Array Word) (t : Nat) (s : St) (hs : regs ≤ s.M.size)
    (pL N : Nat) (tab : List Word) (P0 tl off : Nat)
    (h : BoundsOk I t (denseChainK pL N tab (cpsConst I ckCopies2) P0 tl off) s) :
    BoundsOk I t (denseChainK pL N tab sdCk2 P0 tl off) s := by
  have pre : semXIR I (.seq (ShortFrontAligned.denseCnt pL)
        (.seq (storesIR chB tab) (.seq sdCk2 (.blk (startPsK pL P0 tl off))))) s =
      semXIR I (.seq (ShortFrontAligned.denseCnt pL)
        (.seq (storesIR chB tab) (.seq (cpsConst I ckCopies2) (.blk (startPsK pL P0 tl off))))) s := by
    simp only [sdCk2, semXIR_seq]
    rw [cpsConst_eq I ckCopies2 _ (by simp only [size_sem]; exact hs) ckCopies2_tape]
  obtain ⟨⟨count, table, -, -⟩, loop⟩ := h
  refine ⟨⟨count, table, ShortFrontAligned.boundsOkK_of_noLoopT noLoopT_sdCk2 _, trivial⟩, ?_⟩
  rw [pre]
  exact loop

theorem ck_tape2 (c : Digest) (p : Proof) (L : Log) (size : isCompactSize2 p.size) :
    ∀ m < 4, (extractorInput c p L).toArray.getD (5 + ckByte2/8 + m) 0 =
      (packBytes (ckOf2 p).toList).getD m 0 := by
  intro m hm
  have hmin : 76424 ≤ p.size := size.1
  have cut : (p.extract ckByte2 (ckByte2 + 32)).size = 32 := by
    rw [ByteArray.size_extract]
    change min (47912 + 32) p.size - 47912 = 32
    omega
  have bytes : (ckOf2 p).toList = (p.data.toList.drop ckByte2).take 32 := by
    rw [ckOf2, wordDigest_toList _ cut, ByteArray.data_extract, Array.toList_extract,
      List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  have idx : ckByte2/8 + m < (p.size + 7)/8 := by
    change 47912/8 + m < (p.size + 7)/8
    omega
  have len : (packBytes (ckOf2 p).toList).length = 4 := by
    rw [packBytes_length, Vector.length_toList]
  have phys := ShortFrontAligned.physical_word_bits c p L (ckByte2/8 + m) idx
  rw [Nat.add_assoc, phys, List.getD_eq_getElem _ _ (by rw [len]; exact hm)]
  have off : 8 * (ckByte2/8 + m) = ckByte2 + 8*m := by
    change 8*(47912/8 + m) = 47912 + 8*m
    omega
  simp only [packBytes, List.getElem_map, List.getElem_range, ShortFrontAligned.eight, bytes, off]
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem bounds_compactChain2At (c : Digest) (p : Proof) (L : Log) (size : isCompactSize2 p.size)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (s : St) (inv : Inv s.M) (scratch : ShortFrontAligned.DenseScratchZero s)
    (room : chEnd ≤ s.M.size) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length (compactChain2At (posL p.size)) s := by
  have enough : logicalFront ≤ p.size := size.1
  let I := (extractorInput c p L).toArray
  let v := virtualOf p s
  let J := (extractorInput c v L).toArray
  have sz : v.size = p.size := virtualOf_size s enough
  have vt : (extractorInput c v L).length = (extractorInput c p L).length := tape_length_eq c p v L sz
  have loc : 5+(v.size+7)/8 = posL p.size := by rw [sz]; rfl
  have top : (extractorInput c v L).length ≤ 2^64 := vt.trans_le ht
  have model := virtualOf_model c p L s enough inv scratch
  have words := ck_tape2 c p L size
  have seed := seedOKK_ckConst2 I J (ckOf2 p) words
  have len : compactTable2.length ≤ 8192 := by
    rw [compactTable2_length]
    decide
  have safe := safe_chainIRK c v L loc hq top chainCut2 compactTable2 (sd := cpsConst I ckCopies2)
    (ckChain2+1) ckTl2 ckOff2 (noLoopT_cpsConst I _) (wf_cpsConst I _)
    (not_writes_cpsConst I (by decide) (by decide) (by decide) _)
  rw [vt] at safe
  have ref := boundsOk_of_safe safe (wf_chainIRK _ _ _ _ _ _ seed.1 seed.2.1) s inv
  exact boundsOk_denseChainK_seed2 I _ s inv.1 _ _ _ _ _ _
    (ShortFrontAligned.boundsOk_denseChainK I J _ s _ _ _ _ _ _ _ len model room
      ((denseSeed_ckConst2 I I J (ckOf2 p) words).at room) (noLoopT_cpsConst I _) ref)


theorem wf_chainEV (pL : Nat) : WF (compactChain2At pL) :=
  ShortFrontAligned.wf_denseChainK _ _ _ _ _ _ wf_sdCk2

theorem chainSchedule :
    nCh2 = chainCut2 ∧ ckTl2 = 104 ∧ ckOff2 = 6133 ∧
      ckChain2 + 1 = 770 ∧ chainCut2 = 1106 := by
  exact ⟨scan_targets, EvChain.counts.2.1, EvChain.counts.2.2, rfl, rfl⟩

theorem msgs2_kept : msgs2.all (fun m => decide (allowedMsg2 m)) = true :=
  EvChain.msgs2_kept

def msgOk2 (m : ℕ × ℕ) : Bool := m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ 156920 && 32 + m.2 ≤ queryCap

/-- **The static facts of the chain** at stage 2. -/
structure ChainOK2 : Prop where
  msgs : msgs2.all msgOk2 = true
  nCh : nCh2 < 2 ^ 11
  pz : 156920 < 2 ^ 32

private theorem checkedChainFacts :
    (msgs2.all msgOk2 = true) ∧ ((((msgs2).drop ckChain2).take (chainCut2-1-ckChain2)).all
      (fun m => decide (m.2 = 0 ∨ (fillHi2 ≤ m.1 ∧ m.1+m.2 ≤ 143864))) = true) := by decide +kernel

theorem chainOK2 : ChainOK2 :=
  ⟨checkedChainFacts.1, by rw [chainSchedule.1]; decide, by decide⟩

theorem fsQM2_def {π : Proof} {p : ℕ} {d : Digest} : fsQM msgs2 π p d =
    if p = 0 then Lvm.FS.toQ V.q06 else digestBytes d ++ π.extract (msg2 p).1 ((msg2 p).1 + (msg2 p).2) := rfl

private theorem prevInside {p n : ℕ} (h0 : 0 < p) (hn : p < n+1) : p-1 < n := by omega

private theorem prevOutside {p n : ℕ} (hn : n+1 ≤ p) : n ≤ p-1 := by omega

private theorem windowAvail {n p k t : ℕ} (hk : k < p) (ht : p < t) (hn : p < n+1) :
    p-1-k < min (t-1-k) (n-k) := by omega

theorem msg2_ok {p : ℕ} (hp0 : 0 < p) (hpN : p < nCh2) :
    (msg2 p).1 % 8 = 0 ∧ (msg2 p).2 % 8 = 0 ∧ (msg2 p).1 + (msg2 p).2 ≤ 156920 ∧
      32 + (msg2 p).2 ≤ queryCap := by
  have hl : p - 1 < msgs2.length := prevInside (n := msgs2.length) hp0 hpN
  have h := List.all_eq_true.mp chainOK2.msgs _ (List.getElem_mem hl)
  rw [msg2, List.getD_eq_getElem _ _ hl]
  simp only [msgOk2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem msg2_cap (p : ℕ) : 32 + (msg2 p).2 ≤ queryCap := by
  rw [msg2]
  by_cases h : p - 1 < msgs2.length
  · rw [List.getD_eq_getElem _ _ h]
    have h' := List.all_eq_true.mp chainOK2.msgs _ (List.getElem_mem h)
    simp only [msgOk2, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.2
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem fsQ2_data {π : Proof} (p : ℕ) (hp0 : 0 < p) (d : Digest) :
    (fsQM msgs2 π p d).data.toList =
      d.toList ++ (π.extract (msg2 p).1 ((msg2 p).1 + (msg2 p).2)).data.toList := by
  rw [fsQM2_def, ite_eq_right (by omega), ByteArray.data_append, Array.toList_append]
  rfl

theorem stateIn_fsQ2 (π : Proof) {p : ℕ} (hp0 : 0 < p) (d : Digest) :
    stateIn (fsQM msgs2 π p d) = some d := by
  have hc := msg2_cap p
  have hd := fsQ2_data (π := π) p hp0 d
  have hz : (fsQM msgs2 π p d).size = 32 + (π.extract (msg2 p).1 ((msg2 p).1 + (msg2 p).2)).size := by
    rw [fsQM2_def, ite_eq_right (by omega), ByteArray.size_append, digestBytes_size]
  generalize msg2 p = m at hc hd hz
  have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by
    rw [ByteArray.size_extract]; omega
  generalize fsQM msgs2 π p d = q at hd hz ⊢
  generalize π.extract m.1 (m.1 + m.2) = x at hd hz he
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [stateIn, ite_eq_left ⟨by omega, by omega⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]

theorem chainEntry_length2 (p : Nat) : (chainEntry2 p).length = 4 := by
  unfold chainEntry2
  split <;> rfl

theorem msgKept2 {p : Nat} (hp0 : 0 < p) (hpN : p < nCh2) : allowedMsg2 (msg2 p) := by
  apply of_decide_eq_true (List.all_eq_true.mp msgs2_kept _ _)
  have h : p-1 < (msgs2).length := prevInside (n := msgs2.length) hp0 hpN
  rw [msg2, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem compactMsg_small2 {p : Nat} (hp0 : 0 < p) (_hp : p ≤ nCh2) :
    (compactMsg2 p).1 ≤ 54808 := by
  unfold compactMsg2
  dsimp only
  split
  · decide
  · rename_i nonzero
    have hp' : p < nCh2 := by
      by_contra! h
      have out : (msgs2).length ≤ p-1 := prevOutside (n := msgs2.length) h
      exact nonzero (by rw [msg2, List.getD_eq_default _ _ out])
    obtain ⟨_, _, h⟩ := (msgKept2 hp0 hp').resolve_left nonzero
    unfold localOffset2
    split_ifs <;> omega

/-- Every chain message after the checkpoint and in front of `chainCut2` lies from `fillHi2` on in
the raw proof and ends in front of the tail (raw byte 143864, front byte `tailLo2`). -/
theorem msgs_late2 :
    (((msgs2).drop ckChain2).take (chainCut2-1-ckChain2)).all
      (fun m => decide (m.2 = 0 ∨ (fillHi2 ≤ m.1 ∧ m.1+m.2 ≤ 143864))) = true := checkedChainFacts.2

theorem msgLate2 {p : Nat} (hp : ckChain2 < p) (hpN : p < chainCut2) :
    (msg2 p).2 = 0 ∨
      (fillHi2 ≤ (msg2 p).1 ∧ (msg2 p).1+(msg2 p).2 ≤ 143864) := by
  have hpN' := scan_limited hpN
  have h : p-1 < (msgs2).length := prevInside (n := msgs2.length) (Nat.zero_lt_of_lt hp) hpN'
  apply of_decide_eq_true (List.all_eq_true.mp msgs_late2 _ _)
  rw [msg2, List.getD_eq_getElem _ _ h]
  have e : (msgs2)[p-1] =
      (((msgs2).drop ckChain2).take (chainCut2-1-ckChain2))[p-1-ckChain2]'(by
        rw [List.length_take, List.length_drop]; exact windowAvail (n := msgs2.length) hp hpN hpN') := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [e]
  exact List.getElem_mem _

/-- The derived words end inside the first restored region of the front, where a front offset is
the raw offset. -/
theorem fillHi_front2 : fillHi2 ≤ 49752 := by decide

/-- A message from `fillHi2` on is carried by front words from `fillHi2` on. -/
theorem localOffset_late2 {m : Nat × Nat} (kept : allowedMsg2 m) (nonzero : m.2 ≠ 0)
    (late : fillHi2 ≤ m.1) : fillHi2 ≤ 8*(localOffset2 m.1/8) := by
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  have front := fillHi_front2
  unfold localOffset2
  split_ifs <;> omega

/-- A message that ends in front of the tail of the raw proof is carried by front words below
`tailLo2`. -/
theorem localOffset_below2 {m : Nat × Nat} (kept : allowedMsg2 m) (nonzero : m.2 ≠ 0)
    (below : m.1+m.2 ≤ 143864) : 8*(localOffset2 m.1/8)+m.2 ≤ tailLo2 := by
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  unfold localOffset2 tailLo2
  split_ifs <;> omega

/-- The message words of a position after the checkpoint and in front of `chainCut2`, from the front
words from `fillHi2` on and below `tailLo2`. -/
theorem late_read2 {p raw : Proof}
    (read : ∀ j, fillHi2 ≤ 8*j → 8*j+8 ≤ tailLo2 → j < 6851 → (packBytes p.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (layoutWord2 j) 0)
    {i : Nat} (hi : ckChain2 < i) (hiN : i < chainCut2) :
    ∀ j < (msg2 i).2/8, (packBytes p.data.toList).getD (localOffset2 (msg2 i).1/8+j) 0 =
      (packBytes raw.data.toList).getD (layoutWord2 (localOffset2 (msg2 i).1/8+j)) 0 := by
  intro j hj
  have nonzero : (msg2 i).2 ≠ 0 := by omega
  have kept := msgKept2 (Nat.zero_lt_of_lt hi) (scan_limited hiN)
  obtain ⟨_, bound, _⟩ := layoutWord2_local kept nonzero hj
  obtain ⟨from_, to_⟩ := (msgLate2 hi hiN).resolve_left nonzero
  have late := localOffset_late2 kept nonzero from_
  have below := localOffset_below2 kept nonzero to_
  exact read _ (by omega) (by omega) bound

/-- **The words of the chain query at a position** `0 < i`: the state's four words, then the
message's words on the tape of a proof `p` that carries them at their front offsets. -/
theorem target_words2 (c : Digest) (p raw : Proof) (L : Log) (hsize : raw.size = 156920)
    (enough : 54808 ≤ p.size) {i : Nat} (hi0 : 0 < i) (hiN : i < nCh2)
    (read : ∀ j < (msg2 i).2/8,
      (packBytes p.data.toList).getD (localOffset2 (msg2 i).1/8+j) 0 =
        (packBytes raw.data.toList).getD (layoutWord2 (localOffset2 (msg2 i).1/8+j)) 0)
    (d : Digest) :
    (fsQM msgs2 raw i d).size = 32+(compactMsg2 i).2 ∧ (fsQM msgs2 raw i d).size < 2^64 ∧
    ∀ j < ((fsQM msgs2 raw i d).size+7)/8, (packBytes (fsQM msgs2 raw i d).data.toList).getD j 0 =
      if j < 4 then (packBytes d.toList).getD j 0
      else (extractorInput c p L).toArray.getD (5+(compactMsg2 i).1/8+(j-4)) 0 := by
  have h := compactMsg_small2 hi0 hiN.le
  obtain ⟨ho, hl, hol, _⟩ := msg2_ok hi0 hiN
  have hz : (fsQM msgs2 raw i d).size = 32+(msg2 i).2 := by
    rw [fsQM2_def, ite_eq_right (by omega), ByteArray.size_append, extract_size raw (by omega), Lvm.X.digestBytes_size]
  refine ⟨hz, by rw [hz]; have h := chainOK2.pz; omega, fun j hj => ?_⟩
  rw [hz] at hj
  rw [fsQ2_data i hi0, packBytes_appendK _ _ (k := 4) (by simp)]
  split_ifs with h4
  · rfl
  · have nonzero : (msg2 i).2 ≠ 0 := by omega
    have j' : j-4 < (msg2 i).2/8 := by omega
    obtain ⟨_, bound, addr⟩ := layoutWord2_local (msgKept2 hi0 hiN) nonzero j'
    have off : (compactMsg2 i).1 = localOffset2 (msg2 i).1 := by simp [compactMsg2, nonzero]
    rw [Nat.add_assoc, off, getD_toArray,
      tape_getD_proof c p L (by omega), ← List.getD_eq_getElem _ 0, read _ j', addr]
    generalize msg2 i = m at ho hl hol j' ⊢
    obtain ⟨a, ha⟩ : ∃ a, m.1 = 8*a := ⟨m.1/8,by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, m.2 = 8*n := ⟨m.2/8,by omega⟩
    rw [ha,hn] at hol ⊢
    rw [hn] at j'
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    exact extract_words raw (by omega) (by omega)

theorem compactEntry_getD2 {p k : Nat} (hp : p ≤ chainCut2) (hk : k < 4) :
    compactTable2.getD (4*p+k) 0 = (chainEntry2 p).getD k 0 :=
  getD_flatMap4 chainEntry2 chainEntry_length2 _ p k (by omega) hk

/-- **The table from the checkpoint to the cut** (`table_matches2` for the positions after
`ckChain2+1` and in front of `chainCut2`, from the front words from `fillHi2` on and below `tailLo2`). -/
theorem table_matches_late2 (c : Digest) (p raw : Proof) (L : Log) (hsize : raw.size = 156920)
    (read : ∀ j, fillHi2 ≤ 8*j → 8*j+8 ≤ tailLo2 → j < 6851 → (packBytes p.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (layoutWord2 j) 0)
    (enough : 54808 ≤ p.size) :
    TabWK (extractorInput c p L).toArray (fsQM msgs2 raw) chainCut2 (ckChain2+1) compactTable2 := by
  refine ⟨compactTable2_length, fun i hi0 hiN => ⟨?_, fun hiN' d => ?_⟩⟩
  · rw [compactEntry_getD2 hiN (by norm_num), chainEntry2, ite_eq_right (by omega)]
    show (toWord (5+(compactMsg2 i).1/8)).toNat < 2^62
    have h := compactMsg_small2 (Nat.zero_lt_of_lt hi0) (show i ≤ nCh2 by rw [scan_targets]; exact hiN)
    rw [toNat_toWord (by omega)]
    omega
  · have h := compactMsg_small2 (Nat.zero_lt_of_lt hi0) (show i ≤ nCh2 by rw [scan_targets]; exact hiN)
    obtain ⟨sz, lt, words⟩ := target_words2 c p raw L hsize enough (Nat.zero_lt_of_lt hi0)
      (scan_limited hiN') (late_read2 read (Nat.lt_of_succ_lt hi0) hiN') d
    have e0 := compactEntry_getD2 hiN (k := 0) (by norm_num)
    have e1 := compactEntry_getD2 hiN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0,e1,chainEntry2,ite_eq_right (by omega)]
    refine ⟨by rw [sz]; rfl, lt, fun j hj => ?_⟩
    rw [words j hj]
    show _ = if j < 4 then _ else (extractorInput c p L).toArray.getD
      ((toWord (5+(compactMsg2 i).1/8)).toNat + (j-4)) 0
    rw [toNat_toWord (by omega)]

theorem ckChain_lt2 : ckChain2+1 < chainCut2 := by decide

/-- **The chain of a compact proof, recovered from its checkpoint**: when the checkpoint is the
chain's answer at `ckChain2`, the scan leaves the answer of every later position in front of
`chainCut2` at `ansB + 4i`, from the dense words from `fillHi2` on and below `tailLo2`; the heap
outside `[chB, chEnd)` is kept. -/
theorem chain_from_checkpoint2At (c : Digest) (p raw : Proof) (L : Log) (s : St)
    (hraw : raw.size = 156920) (size : isCompactSize2 p.size)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hSt : ¬ StateHit L) (inv : Inv s.M) (scratch : ShortFrontAligned.DenseScratchZero s)
    (room : chEnd ≤ s.M.size)
    (dense : ∀ j, fillHi2 ≤ 8*j → 8*j+8 ≤ tailLo2 → j < 6851 →
      rd s.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord2 j) 0)
    (ck : fmAns (fsQM msgs2 raw) zeroDL L ckChain2 = some (ckOf2 p)) :
    let I := (extractorInput c p L).toArray
    let final := semXIR I (compactChain2At (posL p.size)) s
    (∀ i, ckChain2 < i → i < chainCut2 → ∀ a,
      fmAns (fsQM msgs2 raw) zeroDL L i = some a → ∀ m < 4,
      rd final.M (ansB+4*i+m) = (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd final.M y = rd s.M y) := by
  dsimp only
  have enough : logicalFront ≤ p.size := size.1
  let I := (extractorInput c p L).toArray
  let v := virtualOf p s
  have sz : v.size = p.size := virtualOf_size s enough
  have read : ∀ j, fillHi2 ≤ 8*j → 8*j+8 ≤ tailLo2 → j < 6851 → (packBytes v.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (layoutWord2 j) 0 := by
    intro j lo hi hj
    rw [virtualOf_word enough (by change j < 9553; omega), dense j lo hi hj]
  have big : 54808 ≤ v.size := by rw [sz]; exact le_trans (by decide) enough
  have table := table_matches_late2 c v raw L hraw read big
  have hV : (extractorInput c v L).length ≤ 2^64 := (tape_length_eq c p v L sz).trans_le ht
  have model := virtualOf_model c p L s enough inv scratch
  have eqPos : 5+(v.size+7)/8 = posL p.size := by rw [sz]; rfl
  have words := ck_tape2 c p L size
  have hN := ckChain_lt2
  obtain ⟨tsz, tlt, twords⟩ := target_words2 c v raw L hraw big (i := ckChain2+1) (Nat.succ_pos _)
    (scan_limited hN) (late_read2 read (Nat.lt_succ_self _) hN) (ckOf2 p)
  have small := compactMsg_small2 (p := ckChain2+1) (Nat.succ_pos _) (scan_limited hN).le
  rw [compactChain2At, denseChainK_seed_eq2 I s inv.1]
  obtain ⟨answers, -, heap⟩ := ShortFrontAligned.denseChainK_answers I c v L eqPos hq hV
    (by decide : chainCut2 < 2^11) hN table s model room
    ((seedOKK_ckConst2 I _ (ckOf2 p) words).at room)
    ((denseSeed_ckConst2 I I _ (ckOf2 p) words).at room)
    (tl := ckTl2) (off := ckOff2) (by rw [tsz]; rfl) tlt (by rw [chainSchedule.2.2.1]; decide) twords
    (fun i d hi => stateIn_fsQ2 raw (Nat.zero_lt_of_lt hi) d) hSt
  refine ⟨fun i hi hiN a ha m hm => answers i hi hiN a ?_ m hm, heap⟩
  exact (fmFrom_eq_fmAns (P0 := ckChain2+1) (Nat.succ_pos _) ck i hi).trans ha

theorem from_checkpoint_to_fill (c : Digest) (p front0 front raw : Proof) (L : Log) (s : St)
    (hs : isCompactSize2 p.size) (expanded : expandFront2 p = some front0)
    (filled : Filled2 front0 front) {op : List ByteArray} (rest : SmallCapsS2.Restored front raw op)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M) (room : bX6+L.length+L.length ≤ s.M.size)
    (hSt : ¬ StateHit L) (ck : fmAns (fsQM msgs2 raw) zeroDL L ckChain2 = some (ckOf2 p)) :
    let C := compactChain2At (posL p.size)
    let I := (extractorInput c p L).toArray
    let prep := semXIR I (layeredFront (posL p.size) recoverPacked2 C compactCapBase2) s
    let after := semXIR I layeredFillEV prep
    FrontReady2 prep.M raw L ∧
    (∀ e ∈ actualCopies, rd after.M e.2.2 = cpV (extractorInput c raw L).toArray prep.M e) ∧
    (∀ y, regs ≤ y → y ∉ actualCopies.map (fun e => e.2.2) → rd after.M y = rd prep.M y) ∧
    Inv after.M ∧ after.o = prep.o ∧ after.M.size = prep.M.size := by
  have hraw : raw.size = 156920 := SmallCapsS2.restored_size rest
  exact recover_and_fill c p front0 front raw L s hs expanded filled rest hq ht hlabels inv room
    (compactChain2At (posL p.size)) (wf_chainEV _)
    (fun t hi z h w => chain_from_checkpoint2At c p raw L t hraw hs hq ht hSt hi z h w ck)

end EVFullFill.Recovery
