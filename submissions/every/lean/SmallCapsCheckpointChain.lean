import SmallCapsExtractChain
import SmallCapsExtractProgram

/-!
# The chain scan of a compact proof, from its checkpoint

`compactChain` starts at position `ckChain+1` with the checkpoint as the state and stops in front
of position `chainCut`. When the checkpoint is the chain's answer at `ckChain` (`ck`, which the
verifier checks), it leaves the answers of the positions after `ckChain` and below `chainCut` in
memory (`chain_from_checkpoint`), reading only front words from `fillHi` on and below `tailLo`:
`msgs_late`. Its loop bounds: `bounds_compactChain`.
-/

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (DenseState denseChainK denseBase denseWords logicalFront)

/-- Every chain message after the checkpoint and in front of `chainCut` lies from `fillHi` on in
the raw proof and ends in front of the tail (raw byte 176136, front byte `tailLo`). -/
theorem msgs_late :
    (((msgs6 P17).drop ckChain).take (chainCut-1-ckChain)).all
      (fun m => decide (m.2 = 0 ∨ (fillHi ≤ m.1 ∧ m.1+m.2 ≤ 176136))) = true := by
  unfold msgs6
  rw [sched6_P17_eq]
  decide +kernel

theorem msgLate {p : Nat} (hp : ckChain < p) (hpN : p < chainCut) :
    (msg6 P17 p).2 = 0 ∨
      (fillHi ≤ (msg6 P17 p).1 ∧ (msg6 P17 p).1+(msg6 P17 p).2 ≤ 176136) := by
  have hpN' := hpN.trans chainCut_lt
  have h : p-1 < (msgs6 P17).length := by simp only [nCh6] at hpN'; omega
  apply of_decide_eq_true (List.all_eq_true.mp msgs_late _ _)
  rw [msg6, List.getD_eq_getElem _ _ h]
  have e : (msgs6 P17)[p-1] =
      (((msgs6 P17).drop ckChain).take (chainCut-1-ckChain))[p-1-ckChain]'(by
        rw [List.length_take, List.length_drop]; omega) := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [e]
  exact List.getElem_mem _

/-- The derived words end inside the first restored region of the front, where a front offset is
the raw offset. -/
theorem fillHi_front : fillHi ≤ 61944 := by decide

/-- A message from `fillHi` on is carried by front words from `fillHi` on. -/
theorem localOffset_late {m : Nat × Nat} (kept : allowedMsg m) (nonzero : m.2 ≠ 0)
    (late : fillHi ≤ m.1) : fillHi ≤ 8*(localOffset m.1/8) := by
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  have front := fillHi_front
  unfold localOffset
  split_ifs <;> omega

/-- A message that ends in front of the tail of the raw proof is carried by front words below
`tailLo`. -/
theorem localOffset_below {m : Nat × Nat} (kept : allowedMsg m) (nonzero : m.2 ≠ 0)
    (below : m.1+m.2 ≤ 176136) : 8*(localOffset m.1/8)+m.2 ≤ tailLo := by
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  unfold localOffset tailLo
  split_ifs <;> omega

/-- The message words of a position after the checkpoint and in front of `chainCut`, from the front
words from `fillHi` on and below `tailLo`. -/
theorem late_read {p raw : Proof}
    (read : ∀ j, fillHi ≤ 8*j → 8*j+8 ≤ tailLo → j < 8937 → (packBytes p.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (layoutWord j) 0)
    {i : Nat} (hi : ckChain < i) (hiN : i < chainCut) :
    ∀ j < (msg6 P17 i).2/8, (packBytes p.data.toList).getD (localOffset (msg6 P17 i).1/8+j) 0 =
      (packBytes raw.data.toList).getD (layoutWord (localOffset (msg6 P17 i).1/8+j)) 0 := by
  intro j hj
  have nonzero : (msg6 P17 i).2 ≠ 0 := by omega
  have kept := msgKept (Nat.zero_lt_of_lt hi) (hiN.trans chainCut_lt)
  obtain ⟨_, bound, _⟩ := layoutWord_local kept nonzero hj
  obtain ⟨from_, to_⟩ := (msgLate hi hiN).resolve_left nonzero
  have late := localOffset_late kept nonzero from_
  have below := localOffset_below kept nonzero to_
  exact read _ (by omega) (by omega) bound

/-- **The words of the chain query at a position** `0 < i`: the state's four words, then the
message's words on the tape of a proof `p` that carries them at their front offsets. -/
theorem target_words (c : Digest) (p raw : Proof) (L : Log) (hsize : raw.size = piLenOf P17)
    (enough : 71496 ≤ p.size) {i : Nat} (hi0 : 0 < i) (hiN : i < nCh6 P17)
    (read : ∀ j < (msg6 P17 i).2/8,
      (packBytes p.data.toList).getD (localOffset (msg6 P17 i).1/8+j) 0 =
        (packBytes raw.data.toList).getD (layoutWord (localOffset (msg6 P17 i).1/8+j)) 0)
    (d : Digest) :
    (fsQ6 P17 raw i d).size = 32+(compactMsg i).2 ∧ (fsQ6 P17 raw i d).size < 2^64 ∧
    ∀ j < ((fsQ6 P17 raw i d).size+7)/8, (packBytes (fsQ6 P17 raw i d).data.toList).getD j 0 =
      if j < 4 then (packBytes d.toList).getD j 0
      else (extractorInput c p L).toArray.getD (5+(compactMsg i).1/8+(j-4)) 0 := by
  have h := compactMsg_small hi0 hiN.le
  obtain ⟨ho, hl, hol, _⟩ := msg6_ok P17 chainOK6_P17 hi0 hiN
  have hz : (fsQ6 P17 raw i d).size = 32+(msg6 P17 i).2 := by
    rw [fsQ6, if_neg (by omega), ByteArray.size_append, extract_size raw (by omega), digestBytes_size]
  refine ⟨hz, by rw [hz]; have h := chainOK6_P17.pz; omega, fun j hj => ?_⟩
  rw [hz] at hj
  rw [fsQ6_data P17 i hi0, packBytes_appendK _ _ (k := 4) (by simp)]
  split_ifs with h4
  · rfl
  · have nonzero : (msg6 P17 i).2 ≠ 0 := by omega
    have j' : j-4 < (msg6 P17 i).2/8 := by omega
    obtain ⟨_, bound, addr⟩ := layoutWord_local (msgKept hi0 hiN) nonzero j'
    have off : (compactMsg i).1 = localOffset (msg6 P17 i).1 := by simp [compactMsg, nonzero]
    rw [Nat.add_assoc, off, getD_toArray,
      tape_getD_proof c p L (by omega), ← List.getD_eq_getElem _ 0, read _ j', addr]
    generalize msg6 P17 i = m at ho hl hol j' ⊢
    obtain ⟨a, ha⟩ : ∃ a, m.1 = 8*a := ⟨m.1/8,by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, m.2 = 8*n := ⟨m.2/8,by omega⟩
    rw [ha,hn] at hol ⊢
    rw [hn] at j'
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    exact extract_words raw (by omega) (by omega)

theorem compactEntry_getD {p k : Nat} (hp : p ≤ chainCut) (hk : k < 4) :
    compactTable.getD (4*p+k) 0 = (chainEntry p).getD k 0 :=
  getD_flatMap4 chainEntry chainEntry_length _ p k (by omega) hk

/-- **The table from the checkpoint to the cut** (`table_matches` for the positions after
`ckChain+1` and in front of `chainCut`, from the front words from `fillHi` on and below `tailLo`). -/
theorem table_matches_late (c : Digest) (p raw : Proof) (L : Log) (hsize : raw.size = piLenOf P17)
    (read : ∀ j, fillHi ≤ 8*j → 8*j+8 ≤ tailLo → j < 8937 → (packBytes p.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (layoutWord j) 0)
    (enough : 71496 ≤ p.size) :
    TabWK (extractorInput c p L).toArray (fsQ6 P17 raw) chainCut (ckChain+1) compactTable := by
  refine ⟨compactTable_length, fun i hi0 hiN => ⟨?_, fun hiN' d => ?_⟩⟩
  · rw [compactEntry_getD hiN (by norm_num), chainEntry, if_neg (by omega)]
    show (toWord (5+(compactMsg i).1/8)).toNat < 2^62
    have h := compactMsg_small (Nat.zero_lt_of_lt hi0) (hiN.trans chainCut_lt.le)
    rw [toNat_toWord (by omega)]
    omega
  · have h := compactMsg_small (Nat.zero_lt_of_lt hi0) (hiN.trans chainCut_lt.le)
    obtain ⟨sz, lt, words⟩ := target_words c p raw L hsize enough (Nat.zero_lt_of_lt hi0)
      (hiN'.trans chainCut_lt) (late_read read (Nat.lt_of_succ_lt hi0) hiN') d
    have e0 := compactEntry_getD hiN (k := 0) (by norm_num)
    have e1 := compactEntry_getD hiN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0,e1,chainEntry,if_neg (by omega)]
    refine ⟨by rw [sz]; rfl, lt, fun j hj => ?_⟩
    rw [words j hj]
    show _ = if j < 4 then _ else (extractorInput c p L).toArray.getD
      ((toWord (5+(compactMsg i).1/8)).toNat + (j-4)) 0
    rw [toNat_toWord (by omega)]

theorem ckChain_lt : ckChain+1 < chainCut := by decide

/-- **The chain of a compact proof, recovered from its checkpoint**: when the checkpoint is the
chain's answer at `ckChain`, the scan leaves the answer of every later position in front of
`chainCut` at `ansB + 4i`, from the dense words from `fillHi` on and below `tailLo`; the heap
outside `[chB, chEnd)` is kept. -/
theorem chain_from_checkpoint (c : Digest) (p raw : Proof) (L : Log) (s : St)
    (hraw : raw.size = piLenOf P17) (size : p.size = packedBytes)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hSt : ¬ StateHit L) (inv : Inv s.M) (scratch : ShortFrontAligned.DenseScratchZero s)
    (room : chEnd ≤ s.M.size)
    (dense : ∀ j, fillHi ≤ 8*j → 8*j+8 ≤ tailLo → j < 8937 →
      rd s.M (denseBase+j) = (packBytes raw.data.toList).getD (layoutWord j) 0)
    (ck : fmAns (fsQ6 P17 raw) zeroDL L ckChain = some (ckOf p)) :
    let I := (extractorInput c p L).toArray
    let final := semXIR I compactChain s
    (∀ i, ckChain < i → i < chainCut → ∀ a,
      fmAns (fsQ6 P17 raw) zeroDL L i = some a → ∀ m < 4,
      rd final.M (ansB+4*i+m) = (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd final.M y = rd s.M y) := by
  dsimp only
  have enough : logicalFront ≤ p.size := by rw [size]; decide
  let I := (extractorInput c p L).toArray
  let v := virtualOf p s
  have sz : v.size = p.size := virtualOf_size s enough
  have read : ∀ j, fillHi ≤ 8*j → 8*j+8 ≤ tailLo → j < 8937 → (packBytes v.data.toList).getD j 0 =
      (packBytes raw.data.toList).getD (layoutWord j) 0 := by
    intro j lo hi hj
    rw [virtualOf_word enough (by change j < 9553; omega), dense j lo hi hj]
  have big : 71496 ≤ v.size := by rw [sz]; exact le_trans (by decide) enough
  have table := table_matches_late c v raw L hraw read big
  have hV : (extractorInput c v L).length ≤ 2^64 := (tape_length_eq c p v L sz).trans_le ht
  have model := virtualOf_model c p L s enough inv scratch
  have eqPos : 5+(v.size+7)/8 = posL packedBytes := by rw [sz, size]; rfl
  have words := ck_tape c p L size
  have hN := ckChain_lt
  obtain ⟨tsz, tlt, twords⟩ := target_words c v raw L hraw big (i := ckChain+1) (Nat.succ_pos _)
    (hN.trans chainCut_lt) (late_read read (Nat.lt_succ_self _) hN) (ckOf p)
  have small := compactMsg_small (p := ckChain+1) (Nat.succ_pos _) (hN.trans chainCut_lt).le
  rw [compactChain, denseChainK_seed_eq I s inv.1]
  obtain ⟨answers, -, heap⟩ := ShortFrontAligned.denseChainK_answers I c v L eqPos hq hV
    (by decide : chainCut < 2^11) hN table s model room
    ((seedOKK_ckConst I _ (ckOf p) words).at room)
    ((denseSeed_ckConst I I _ (ckOf p) words).at room)
    (tl := ckTl) (off := ckOff) (by rw [tsz]; rfl) tlt (by unfold ckOff; omega) twords
    (fun i d hi => stateIn_fsQ6 P17 chainOK6_P17 raw (Nat.zero_lt_of_lt hi) d) hSt
  refine ⟨fun i hi hiN a ha m hm => answers i hi hiN a ?_ m hm, heap⟩
  exact (fmFrom_eq_fmAns (P0 := ckChain+1) (Nat.succ_pos _) ck i hi).trans ha

/-- **The loop bounds of the compact proof's chain scan.** -/
theorem bounds_compactChain (c : Digest) (p : Proof) (L : Log) (size : p.size = packedBytes)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (s : St) (inv : Inv s.M) (scratch : ShortFrontAligned.DenseScratchZero s)
    (room : chEnd ≤ s.M.size) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length compactChain s := by
  have enough : logicalFront ≤ p.size := by rw [size]; decide
  let I := (extractorInput c p L).toArray
  let v := virtualOf p s
  let J := (extractorInput c v L).toArray
  have sz : v.size = p.size := virtualOf_size s enough
  have vt : (extractorInput c v L).length = (extractorInput c p L).length := tape_length_eq c p v L sz
  have loc : 5+(v.size+7)/8 = posL packedBytes := by rw [sz, size]; rfl
  have top : (extractorInput c v L).length ≤ 2^64 := vt.trans_le ht
  have model := virtualOf_model c p L s enough inv scratch
  have words := ck_tape c p L size
  have seed := seedOKK_ckConst I J (ckOf p) words
  have len : compactTable.length ≤ 8192 := by
    rw [compactTable_length]
    decide
  have safe := safe_chainIRK c v L loc hq top chainCut compactTable (sd := cpsConst I ckCopies)
    (ckChain+1) ckTl ckOff (noLoopT_cpsConst I _) (wf_cpsConst I _)
    (not_writes_cpsConst I (by decide) (by decide) (by decide) _)
  rw [vt] at safe
  have ref := boundsOk_of_safe safe (wf_chainIRK _ _ _ _ _ _ seed.1 seed.2.1) s inv
  exact boundsOk_denseChainK_seed I _ s inv.1 _ _ _ _ _ _
    (ShortFrontAligned.boundsOk_denseChainK I J _ s _ _ _ _ _ _ _ len model room
      ((denseSeed_ckConst I I J (ckOf p) words).at room) (noLoopT_cpsConst I _) ref)

end Multiproof.SmallCaps
