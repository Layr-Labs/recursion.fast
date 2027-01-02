import S2PathSplit
import S2IndexFrame
import PrivatePacket

/-! ## S2Run: End-to-end 2-layer `S2` extractor execution (`stage2L_sem`, `readers2L`,
`TrialInit2L_scan`, `TrialRead2L`, `TrialLast2L`, `TrialEarly2L`, `TrialFacts2L.run`),
structural `prefix_quiet2L` (zero `decide +kernel`), and `checked_rel2L` / `finish2L_run`. -/

/-! ### 1. `Prefix2L` virtual replay prefix & `stage2L_sem` -/

namespace Packed674.S2.Prefix2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Packed674.Machine Packed674.Machine.Chain
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

theorem statement_copy2L (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : denseBase + 1632 ≤ s.M.size) :
    let t := semXIR I (cpsIR statementCopies2L) s
    X.Inv t.M ∧ (∀ i < 4, rd t.M (denseBase + 3 + i) = I.getD i 0) ∧
      ∀ z, regs ≤ z → (z < denseBase + 3 ∨ denseBase + 7 ≤ z) → rd t.M z = rd s.M z := by
  have ok : statementCopies2L.all (cpOK (denseBase + 3) (denseBase + 7)) = true := by decide
  have nd : (statementCopies2L.map fun e => e.2.2).Nodup := by decide
  obtain ⟨out, frame, inv, _⟩ := cpsIR_sem I (denseBase + 3) (denseBase + 7) statementCopies2L s hs
    (by omega) ok nd
  refine ⟨inv, fun i hi => out (false, i, denseBase + 3 + i) ?_, fun z hz' h => frame z hz' ?_⟩
  · exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  · rw [statementCopies2L, List.map_map]
    intro mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
    rw [List.mem_range] at hi
    simp only [Function.comp_apply] at h
    omega

private theorem statement_select2L (I : Array Word) (u : St) (hu : Inv u.M)
    (hz : denseBase + 1632 ≤ u.M.size) (j : Nat) (x y : Word)
    (hx : 3 ≤ j ∧ j < 7 → I.getD (j - 3) 0 = x)
    (hy : rd u.M (denseBase + j) = y) :
    rd (semXIR I (cpsIR statementCopies2L) u).M (denseBase + j) =
      if 3 ≤ j ∧ j < 7 then x else y := by
  obtain ⟨_, get, frame⟩ := statement_copy2L I u hu hz
  split
  · rename_i h
    rw [show denseBase + j = denseBase + 3 + (j - 3) by omega, get _ (by omega), hx h]
  · exact (frame _ (denseRegion_high _) (by omega)).trans hy

theorem code2L_read (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ π.size) (hs : Inv s.M) (hz : denseBase + 1632 ≤ s.M.size)
    {j : Nat} (hj : j < 1632) :
    let v := semXIR (extractorInput c π L).toArray code2L s
    rd v.M (denseBase + j) =
      if 3 ≤ j ∧ j < 7 then (packBytes c.toList).getD (j - 3) 0
      else toWord (ofLE (plan2L.read π (fields2L[j]'(by rw [fields2L_length]; exact hj))).data.toList) := by
  dsimp only
  rw [code2L, semXIR_seq]
  refine statement_select2L (extractorInput c π L).toArray
    (semXIR (extractorInput c π L).toArray plan2L.code s)
    (inv_sem _ plan2L.resources.1 hs) (by rw [size_sem]; exact hz)
    j _ _ ?_ (plan2L.read_word c π L s hp hs hz hj)
  intro h
  have len : (packBytes c.toList).length = 4 := by
    rw [packBytes_length, Vector.length_toList]
  simp only [extractorInput, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left (show j - 3 <
      (packBytes c.toList).length by omega)]

def tape2L (p : Proof) : Proof := concatBytes (fields2L.map (plan2L.read p))

def replayPrefix2L (c : Digest) (p : Proof) : Proof :=
  let raw := tape2L p
  raw.extract 0 24 ++ digestBytes c ++ raw.extract 56 raw.size

theorem read2L_size (p : Proof) (s : Slot) : (plan2L.read p s).size = 8 := by
  unfold SharedPlan2L.read
  split
  · rfl
  · apply inflateWord_size

theorem tape2L_size (p : Proof) : (tape2L p).size = 13056 := by
  have n (xs : List Slot) : (concatBytes (xs.map (plan2L.read p))).size = 8 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (plan2L.read p x ++ concatBytes (xs.map (plan2L.read p))).size = _
      rw [ByteArray.size_append, read2L_size, ih, List.length_cons]; omega
  rw [tape2L, n, fields2L_length]

theorem replay2L_size (c : Digest) (p : Proof) : (replayPrefix2L c p).size = 13056 := by
  have hc : (digestBytes c).size = 32 := c.size_toArray
  simp only [replayPrefix2L, ByteArray.size_append, ByteArray.size_extract, tape2L_size, hc]
  decide

private theorem splice2L_word (a : Proof) (c : Digest) (n : a.size = 13056)
    {j : Nat} (hj : j < 1632) :
    let b := a.extract 0 24 ++ digestBytes c ++ a.extract 56 a.size
    (packBytes b.data.toList).getD j 0 =
      if 3 ≤ j ∧ j < 7 then (packBytes c.toList).getD (j - 3) 0
      else (packBytes a.data.toList).getD j 0 := by
  let x := a.extract 0 24
  let y := digestBytes c
  have hx : x.size = 24 := by simp [x, ByteArray.size_extract, n]
  have hy : y.size = 32 := c.size_toArray
  have hxy : (x ++ y).size = 56 := by rw [ByteArray.size_append, hx, hy]
  have nb : (x ++ y ++ a.extract 56 a.size).size = 13056 := by
    rw [ByteArray.size_append, hxy, ByteArray.size_extract, n]; decide
  dsimp only
  rw [alignedWord _ (by change 8 * j + 8 ≤ (x ++ y ++ a.extract 56 a.size).size; omega)]
  split
  · rename_i h
    change _ = (packBytes y.data.toList).getD (j - 3) 0
    rw [alignedWord y (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (show 8 * j + 8 ≤ (x ++ y).size by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (show x.size ≤ 8 * j by omega), hx,
      show 8 * j - 24 = 8 * (j - 3) by omega, show 8 * j + 8 - 24 = 8 * (j - 3) + 8 by omega]
  · rename_i h
    rw [alignedWord a (by omega)]
    by_cases small : j < 3
    · rw [ByteArray.extract_append_left_exact _ _ _ _ (show 8 * j + 8 ≤ (x ++ y).size by omega),
        ByteArray.extract_append_left_exact _ _ _ _ (show 8 * j + 8 ≤ x.size by omega),
        ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_eq_left (by omega)]
    · rw [ByteArray.extract_append_right_exact _ _ _ _ (show (x ++ y).size ≤ 8 * j by omega),
        hxy, ByteArray.extract_extract, Nat.min_eq_left (by omega),
        show 56 + (8 * j - 56) = 8 * j by omega, show 56 + (8 * j + 8 - 56) = 8 * j + 8 by omega]

private theorem tape2L_word (p : Proof) {j : Nat} (hj : j < 1632) :
    (tape2L p).extract (8 * j) (8 * j + 8) =
      plan2L.read p (fields2L[j]'(by rw [fields2L_length]; exact hj)) :=
  extract_slots _ (read2L_size p) fields2L (j := j) (by rw [fields2L_length]; exact hj)

private theorem plan2L_count : plan2L.count = 1632 := rfl

attribute [local irreducible] fields2L plan2L tape2L code2L semXIR

theorem prefix_words2L (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 1632 ≤ s.M.size) :
    let v := semXIR (extractorInput c p L).toArray code2L s
    (Dense.prefixWords v).take 1632 = packBytes (replayPrefix2L c p).data.toList := by
  apply List.ext_getElem
  · rw [List.length_take, Dense.prefixWords_length, packBytes_length, Array.length_toList,
      ByteArray.size_data, replay2L_size]; rfl
  intro j hj hk
  rw [List.length_take, Dense.prefixWords_length] at hj
  have hj' : j < 1632 := by omega
  rw [List.getElem_take, ← List.getD_eq_getElem _ 0 hk, replayPrefix2L,
    splice2L_word _ _ (tape2L_size p) hj', alignedWord _ (by rw [tape2L_size]; omega), tape2L_word p hj']
  simp only [Dense.prefixWords, List.getElem_map, List.getElem_range]
  exact code2L_read c p L s hp hs hz hj'

theorem virtual_prefix2L (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 1632 ≤ s.M.size) :
    let v := semXIR (crTape c p L) code2L s
    ∃ b : ByteArray, Dense.virtualOf p v = replayPrefix2L c p ++ b := by
  let v := semXIR (crTape c p L) code2L s
  let r := replayPrefix2L c p
  have he : (Dense.prefixWords v).take 1632 = packBytes r.data.toList :=
    prefix_words2L c p L s hp hs hz
  have pad : VTw.pad8 r.data.toList.length - r.data.toList.length = 0 := by
    rw [Array.length_toList, ByteArray.size_data, replay2L_size]; decide
  refine ⟨bArr (wordsBytes ((Dense.prefixWords v).drop 1632) ++ p.data.toList.drop Dense.logicalFrontB), ?_⟩
  change Dense.virtualOf p v = r ++ _
  apply ByteArray.ext
  apply Array.toList_inj.mp
  conv_lhs =>
    rw [Dense.virtualOf, ← List.take_append_drop 1632 (Dense.prefixWords v), he,
      VTw.wordsBytes_append, VTw.wordsBytes_packBytes, VTw.eB, pad]
  simp only [List.replicate_zero, List.append_nil, bArr, List.toList_toArray,
    ByteArray.data_append, Array.toList_append, List.append_assoc]

theorem code2L_frame (I : Array Word) (s : St)
    (hs : Inv s.M) (hz : denseBase + 1632 ≤ s.M.size)
    (z : Nat) (hr : regs ≤ z) (hn : z < denseBase ∨ denseBase + 1632 ≤ z) :
    rd (semXIR I code2L s).M z = rd s.M z := by
  let u := semXIR I plan2L.code s
  have hu : Inv u.M := inv_sem I plan2L.resources.1 hs
  obtain ⟨_, _, frame⟩ := statement_copy2L I u hu (by unfold u; rw [size_sem]; exact hz)
  have hplan : rd u.M z = rd s.M z := by
    unfold u SharedPlan2L.code
    rw [semXIR_seq]
    let t := semXIR I (recoverList plan2L.fields.zipIdx) s
    have ht : Inv t.M := inv_sem I (prefix_fold_wf _) hs
    have fit : sharedAddr < t.M.size := by unfold t; rw [size_sem]; unfold sharedAddr; omega
    have bound : plan2L.word + 6 < 2^64 := by
      have h := plan2L.bound; unfold shortFrontBytes at h; omega
    refine ((patchShared_sem plan2L.word bound I t ht fit).2 z hr (by unfold sharedAddr; omega)).trans ?_
    apply recoverList_other I plan2L.fields.zipIdx s hs (plan2L.fits _ (by rw [plan2L_count]; exact hz)) z hr
    intro e he
    rw [List.mem_zipIdx_iff_getElem?] at he
    have hi := (List.getElem?_eq_some_iff.mp he).1
    rw [plan2L.len, plan2L_count] at hi
    omega
  unfold code2L
  rw [semXIR_seq]
  exact (frame z hr (by omega)).trans hplan

end Packed674.S2.Prefix2L

namespace Packed674.S2.SharedChain2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Packed674.Machine Packed674.S2.RowFold2L Packed674.S2.Input2L Packed674.S2.Prefix2L
open Packed674.Machine.Chain (guardedScan digest_field)
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

theorem live_span2L (p : Nat) : (span2L p).1 + (span2L p).2 ≤ 13056 := by
  unfold span2L
  by_cases h : p < schedule2L.length
  · rw [List.getD_eq_getElem _ _ h]
    exact of_decide_eq_true (List.all_eq_true.mp live2L _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

theorem target2L_prefix (c : Digest) (p b : Proof) :
    target2L (replayPrefix2L c p ++ b) = target2L (replayPrefix2L c p) := by
  funext i d
  have bound : (span2L i).1 + (span2L i).2 ≤ (replayPrefix2L c p).size := by
    rw [replay2L_size]; exact live_span2L i
  unfold target2L
  split
  · rfl
  · rw [Machine.Chain.piece, Machine.Chain.piece, ByteArray.extract_append_left_exact _ _ _ _ bound]

def Outside2L (z : Nat) : Prop :=
  ∀ k : Fin 2, z < challenge2L k 0 ∨ challenge2L k 0 + 20 ≤ z

theorem outside_copy2L {z : Nat} (h : Outside2L z) : z ∉ copies2L.map (fun e => e.2.2) := by
  intro m
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp he
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hk
  rw [List.mem_range] at hj
  specialize h k
  simp only [pairCopies2L, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp only [challenge2L] at h <;> omega

def Queried2L (L : Log) (v : Proof) (p : Nat) (ab : FE2 × FE2) : Prop :=
  ∃ a b, fmAns (target2L v) zeroDL L p = some a ∧ fmAns (target2L v) zeroDL L (p + 1) = some b ∧
    Packed674.Wire.fieldOf a = ab.1.toE2 ∧ Packed674.Wire.fieldOf b = ab.2.toE2

def Captured2L (L : Log) (v : Proof) (p : Nat) (cs : Array (FE2 × FE2)) : Prop :=
  cs.size = 5 ∧ ∀ j : Fin 5, Queried2L L v (p + delta2L j.val) cs[j.val]!

private theorem copies2L_member (k : Fin 2) (j : Nat) (hj : j < 5) (e : Bool × Nat × Nat)
    (he : e ∈ pairCopies2L k j) : e ∈ copies2L :=
  List.mem_flatMap.mpr ⟨k, by fin_cases k <;> simp,
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, he⟩⟩

theorem copied_level2L {L : Log} {v : Proof} {s : St} {I : Array Word} {k : Fin 2}
    {cs : Array (FE2 × FE2)}
    (answers : Answers2L L v s.M) (h : Captured2L L v (startAt2L k) cs)
    (put : ∀ e ∈ copies2L, rd (semXIR I (cpsIR copies2L) s).M e.2.2 = cpV I s.M e) :
    Challenges2L k cs (semXIR I (cpsIR copies2L) s).M := by
  refine ⟨h.1, ?_⟩
  intro j hj
  obtain ⟨a, b, ha, hb, ea, eb⟩ := h.2 ⟨j, hj⟩
  let p := atPair2L k j
  have bound : p + 1 < 326 := by
    have d : delta2L j ≤ 22 := by unfold delta2L; split <;> decide
    have top : startAt2L k ≤ 224 := by fin_cases k <;> decide
    unfold p atPair2L; omega
  have ra := answers p (by omega) a ha
  have rb := answers (p + 1) (by omega) b hb
  have each (e : Bool × Nat × Nat) (he : e ∈ pairCopies2L k j) := put e (copies2L_member k j hj e he)
  have x := each (true, ansB + 4 * p, challenge2L k j) (by simp [pairCopies2L, p])
  have y := each (true, ansB + 4 * p + 1, challenge2L k j + 1) (by simp [pairCopies2L, p])
  have z := each (true, ansB + 4 * (p + 1), challenge2L k j + 2) (by simp [pairCopies2L, p])
  have w := each (true, ansB + 4 * (p + 1) + 1, challenge2L k j + 2 + 1) (by simp [pairCopies2L, p])
  simp only [cpV, ite_true] at x y z w
  exact ⟨(digest_field (x.trans (ra 0 (by decide))) (y.trans (ra 1 (by decide)))).trans ea,
    (digest_field (z.trans (rb 0 (by decide))) (w.trans (rb 1 (by decide)))).trans eb⟩

attribute [local irreducible] copies2L replayTab2L semXIR

theorem stage2L_sem (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (slot : rd s.M pLSlot = toWord (posL π.size)) (len : Verifier2L.minPhysicalSize ≤ π.size)
    (clean : ¬ FullBad L) (cs : Fin 2 → Array (FE2 × FE2))
    (history : ∀ k, Captured2L L (replayPrefix2L c π) (startAt2L k) (cs k)) :
    let t := semXIR (crTape c π L) stage2L s
    X.Inv t.M ∧ (∀ k, Challenges2L k (cs k) t.M) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 1632 ≤ z) →
      Outside2L z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  have hlen17 : 17888 ≤ π.size := by unfold Verifier2L.minPhysicalSize Verifier2L.pathStart2L at len; omega
  have hlenShort : shortFrontBytes + 16 ≤ π.size := by
    unfold Verifier2L.minPhysicalSize Verifier2L.pathStart2L at len
    have hsfb : shortFrontBytes ≤ 22000 := by decide
    omega
  have hu : X.Inv (semXIR I code2L s).M := inv_sem I code2L_static.1 hs
  have zu : XB.mem6B ≤ (semXIR I code2L s).M.size := by rw [size_sem]; exact hz
  have fu := code2L_frame I s hs (le_trans (by decide) hz)
  have hvirt := virtual_prefix2L c π L s hlenShort hs (le_trans (by decide) hz)
  generalize hu_eq : semXIR I code2L s = u at hu zu fu hvirt
  obtain ⟨b, eq⟩ := hvirt
  have pl : rd u.M pLSlot = toWord (posL π.size) :=
    (fu _ (by decide) (.inl (by decide))).trans slot
  have hgv := guarded_sem2L c π L u hp hlen17 hq ht (BipBridge.notStateHit_of_notFullBad clean) hu zu pl
  have hv : X.Inv (semXIR I (guardedScan replayTab2L) u).M :=
    inv_sem I (Machine.Chain.guarded_safe _ replayTab2L_length).wf hu
  have zv : XB.mem6B ≤ (semXIR I (guardedScan replayTab2L) u).M.size := by rw [size_sem]; exact zu
  generalize hv_eq : semXIR I (guardedScan replayTab2L) u = v at hgv hv zv
  obtain ⟨ans, fv⟩ := hgv
  rw [Answers2L, eq, target2L_prefix] at ans
  obtain ⟨put, fr, inv, _⟩ := cpsIR_sem I (challenge2L 0 0) XB.mem6B copies2L v hv zv
    copies2L_static.2.1 copies2L_static.2.2
  dsimp only
  rw [stage2L, semXIR_seq, hu_eq, semXIR_seq, hv_eq]
  exact ⟨inv, fun k => copied_level2L ans (history k) put,
    fun z hr hc hd ho => (fr z hr (outside_copy2L ho)).trans ((fv z hr hc).trans (fu z hr hd))⟩

theorem across_chain2L {M N : Mem} (fr : ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) →
    (z < denseBase ∨ denseBase + 1632 ≤ z) → Outside2L z → rd N z = rd M z)
    (z : Nat) (hz : z = pLSlot ∨ (2^32 ≤ z ∧ z < challenge2L 0 0) ∨ XB.mem6B ≤ z) :
    rd N z = rd M z := by
  have p : regs ≤ pLSlot ∧ pLSlot < denseBase ∧ chEnd ≤ pLSlot ∧
      denseBase + 1632 ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^32 ≤ XB.mem6B := by decide
  refine fr z (by omega) (.inr (by omega)) (by omega) ?_
  intro k
  rcases hz with h | h | h
  · rw [h]; fin_cases k <;> decide
  · exact .inl (lt_of_lt_of_le h.2 (by fin_cases k <;> decide))
  · exact .inr (le_trans (by fin_cases k <;> decide) h)

end Packed674.S2.SharedChain2L

/-! ### 2. 2-layer `logIndex2L` frame & `readers2L` -/

namespace Packed674.S2.Run2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Packed674.Machine Packed674.S2 Packed674.S2.Replay2L Packed674.S2.RowFold2L
open Packed674.S2.JointScan2L Packed674.S2.JointInput2L Packed674.S2.Path2L
open Packed674.S2.Pipeline2L Packed674.S2.Root2L Packed674.S2.Input2L Packed674.S2.Install2L
open Packed674.S2.Decoder2L Packed674.S2.Terminal2L Packed674.S2.TerminalXIR2L
open Packed674.S2.Cascade2L Packed674.S2.Prefix2L Packed674.S2.SharedChain2L
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

theorem index_run2L (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : X.Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size) :
    let t := semXIR (crTape c π L) logIndex2L s
    X.Inv t.M ∧ Bip2L.SortedT4 (posL π.size) (crTape c π L) L (fun a => rd t.M (XB.mem6B + a)) := by
  let I := (extractorInput c π L).toArray
  have hπ7 : π.size + 7 < 2 ^ 64 := by unfold outCap at hp; omega
  have hpL60 : posL π.size ≤ 2^60 := by unfold posL; unfold outCap at hp; omega
  have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hpB : pLSlot < XB.mem6B := by decide
  obtain ⟨hM0, hz0, _, hPL0⟩ := dynPLIR_sem I s hInv (by omega) hπ7 hI4
  let s0 := semXIR I dynPLIR s
  have hPL : rd s0.M pLSlot = toWord (posL π.size) := by simpa [s0] using hPL0 pLSlot (by decide)
  have hlog := log_le_input c π L
  have hsz : XB.mem6B + L.length + L.length ≤ s0.M.size := by
    unfold s0; rw [hz0]; unfold mpwX at hMem; omega
  obtain ⟨he, _⟩ := Bip2L.idxIR4TDyn_eq_and_bounds (bX := XB.mem6B) (pLAddr := pLSlot)
    (pL := posL π.size) (by decide) hpB (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz hPL
  dsimp only [logIndex2L, crTape]
  rw [semXIR_seq]
  change X.Inv (semXIR I (Bip2L.idxIR4TDyn XB.mem6B pLSlot) s0).M ∧ _
  rw [he]
  exact ⟨inv_sem I (Bip2L.wf_idxIR4T XB.mem6B (posL π.size)) hM0,
    Bip2L.idxIR4T_sorted (by decide) (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz⟩

theorem index_below2L (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : X.Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (z : Nat) (hr : regs ≤ z) (hz : z < XB.mem6B) (ne : z ≠ pLSlot) :
    rd (semXIR (crTape c π L) logIndex2L s).M z = rd s.M z := by
  let I := (extractorInput c π L).toArray
  have hπ7 : π.size + 7 < 2 ^ 64 := by unfold outCap at hp; omega
  have hpL60 : posL π.size ≤ 2^60 := by unfold posL; unfold outCap at hp; omega
  have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hpB : pLSlot < XB.mem6B := by decide
  obtain ⟨hM0, hz0, _, hPL0⟩ := dynPLIR_sem I s hInv (by omega) hπ7 hI4
  let s0 := semXIR I dynPLIR s
  have hPL : rd s0.M pLSlot = toWord (posL π.size) := by simpa [s0] using hPL0 pLSlot (by decide)
  have hlog := log_le_input c π L
  have hsz : XB.mem6B + L.length + L.length ≤ s0.M.size := by
    unfold s0; rw [hz0]; unfold mpwX at hMem; omega
  obtain ⟨he, _⟩ := Bip2L.idxIR4TDyn_eq_and_bounds (bX := XB.mem6B) (pLAddr := pLSlot)
    (pL := posL π.size) (by decide) hpB (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz hPL
  dsimp only [logIndex2L, crTape]
  rw [semXIR_seq]
  change rd (semXIR I (Bip2L.idxIR4TDyn XB.mem6B pLSlot) s0).M z = _
  rw [he, Bip2L.idxIR4T_below hr hz (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz]
  exact (hPL0 z hr).trans (ite_eq_right ne)

theorem readers2L {c : Digest} {π : Proof} {L : Log} {s : St}
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : X.Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (nonempty : 0 < L.length) (uniq : (L.map Prod.fst).Nodup) :
    let t := semXIR (crTape c π L) Machine.setLimits (semXIR (crTape c π L) logIndex2L s)
    ∃ r : Reader2L c π L, r.cutoff = L.length - 1 ∧ ∀ k, BeforeRoot2L k r t.M := by
  dsimp only [crTape]
  have hpL60 : posL π.size ≤ 2^60 := by unfold posL; unfold outCap at hp; omega
  have hrun := index_run2L c π L s hp hq ht hInv hMem
  dsimp only [crTape] at hrun
  have hsz_u : XB.mem6B ≤ (semXIR (extractorInput c π L).toArray logIndex2L s).M.size := by rw [size_sem]; omega
  generalize hu_eq : semXIR (extractorInput c π L).toArray logIndex2L s = u at hrun hsz_u ⊢
  obtain ⟨hu, sorted⟩ := hrun
  have zst : XB.mem6B ≤ (semXIR (extractorInput c π L).toArray Machine.setLimits u).M.size := by rw [size_sem]; exact hsz_u
  obtain ⟨_, _, pl, sep, fr⟩ := setLimits_run c π L u hp hq ht hu hsz_u
  let r : Reader2L c π L := ⟨XB.mem6B, pLSlot, posL π.size, L.length - 1,
    fun i => rd u.M (XB.mem6B + i), by decide, by decide, by decide, by decide, hpL60, by omega,
    ⟨rfl, hq, ht⟩, sorted, uniq⟩
  refine ⟨r, rfl, fun k => ⟨zst, rfl, rfl, pl, ?_, ?_⟩⟩
  · intro i _
    have g : regs ≤ XB.mem6B := by decide
    have p : pLSlot < XB.mem6B := by decide
    exact fr (XB.mem6B + i) (by omega) (by omega) fun j => by
      have low : headerAddr j < XB.mem6B := by fin_cases j <;> decide
      omega
  · have haddr : headerAddr2L k = headerAddr ⟨k.val, by omega⟩ := by fin_cases k <;> rfl
    rw [haddr]
    exact sep nonempty ⟨k.val, by omega⟩

/-! ### 3. 2-layer `TrialInit2L`, `TrialRead2L`, `TrialLast2L`, `TrialEarly2L`, `TrialFacts2L.run` -/

def TrialInit2L : XIR := XIR.seq logIndex2L (.seq Machine.setLimits stage2L)

def TrialCaptured2L (c : Digest) (π : Proof) (L : Log) (cs : Fin 2 → Array (FE2 × FE2)) : Prop :=
  ∀ k, Captured2L L (replayPrefix2L c π) (startAt2L k) (cs k)

attribute [local irreducible] stage2L semXIR

theorem TrialInit2L_sem (c : Digest) (π : Proof) (L : Log) (s : St) {cs : Fin 2 → Array (FE2 × FE2)}
    (hp : π.size ≤ 8 * outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M)
    (hz : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (len : Verifier2L.minPhysicalSize ≤ π.size) (clean : ¬ FullBad L) (pos : 0 < L.length)
    (hist : TrialCaptured2L c π L cs) :
    let t := semXIR (crTape c π L) TrialInit2L s
    X.Inv t.M ∧ (∃ r : Reader2L c π L, r.cutoff = L.length - 1 ∧ ∀ k, BeforeRoot2L k r t.M) ∧
    (∀ k, Challenges2L k (cs k) t.M) ∧ InitFrame2L s.M t.M := by
  dsimp only [crTape]
  rw [TrialInit2L, semXIR_seq, semXIR_seq]
  have hu : X.Inv (semXIR (extractorInput c π L).toArray logIndex2L s).M := inv_sem _ index2L_safe.wf hs
  have zu : XB.mem6B ≤ (semXIR (extractorInput c π L).toArray logIndex2L s).M.size := by rw [size_sem]; omega
  have hrds := readers2L hp hq ht hs hz pos (of_not_not fun h => clean (.inl h))
  dsimp only [crTape] at hrds
  have hbelow := index_below2L c π L s hp hq ht hs hz
  dsimp only [crTape] at hbelow
  generalize hu_eq : semXIR (extractorInput c π L).toArray logIndex2L s = u at hu zu hrds hbelow ⊢
  have hlim := setLimits_run c π L u hp hq ht hu zu
  dsimp only at hlim
  have zv : XB.mem6B ≤ (semXIR (extractorInput c π L).toArray Machine.setLimits u).M.size := by rw [size_sem]; exact zu
  generalize hv_eq : semXIR (extractorInput c π L).toArray Machine.setLimits u = v at hlim zv hrds ⊢
  obtain ⟨_, hv, pl, _, fv⟩ := hlim
  have result := stage2L_sem c π L v hp hq ht hv zv pl len clean cs hist
  dsimp only [crTape] at result
  have room : XB.mem6B ≤ (semXIR (extractorInput c π L).toArray stage2L v).M.size := by rw [size_sem]; exact zv
  generalize semXIR (extractorInput c π L).toArray stage2L v = finalState at room result ⊢
  obtain ⟨hi, ch, fr⟩ := result
  have keep := across_chain2L fr
  obtain ⟨r, cut, roots⟩ := hrds
  refine ⟨hi, ⟨r, cut, fun k => ?_⟩, ch, ?_⟩
  · have pre : BeforeRoot2L k r v.M := roots k
    refine ⟨room, pre.base, pre.slot, (keep r.slot (.inl pre.slot)).trans pre.ptr, ?_, ?_⟩
    · intro a ha
      exact (keep (r.base + a) (.inr (.inr (by rw [pre.base]; omega)))).trans (pre.index a ha)
    · exact (keep (headerAddr2L k) (.inr (.inl (by fin_cases k <;> decide)))).trans pre.sep
  · intro z hlo hhi
    have low : regs ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^33 ≤ XB.mem6B ∧ 2^33 ≤ challenge2L 0 0 := by decide
    have sep (k : Fin 3) : z ≠ headerAddr k := by
      have hk : 2^33 ≤ headerAddr k := by fin_cases k <;> decide
      omega
    exact (keep z (.inr (.inl ⟨hlo, by omega⟩))).trans
      ((fv z (by omega) (by omega) sep).trans (hbelow z (by omega) (by omega) (by omega)))

theorem TrialInit2L_scan (c : Digest) (π : Proof) (L : Log) {cs : Fin 2 → Array (FE2 × FE2)}
    (hp : π.size ≤ 8 * outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (len : Verifier2L.minPhysicalSize ≤ π.size) (clean : ¬ FullBad L) (pos : 0 < L.length)
    (hist : TrialCaptured2L c π L cs) :
    let s := semXIR (crTape c π L) (JointScan2L.scan 1) (initStFinal (extractorInput c π L))
    let t := semXIR (crTape c π L) TrialInit2L s
    X.Inv t.M ∧ (∃ r : Reader2L c π L, r.cutoff = L.length - 1 ∧ ∀ k, BeforeRoot2L k r t.M) ∧
    (∀ k, Challenges2L k (cs k) t.M) ∧
    Points2L 1 L t.M ∧ Clear2L 0 t.M := by
  let I := crTape c π L
  let x := extractorInput c π L
  let initialState := initStFinal x
  let s := semXIR I (JointScan2L.scan 1) initialState
  obtain ⟨hi, hz, h0⟩ := JointScan2L.initial_spec x
  have inv : X.Inv s.M := inv_sem I (JointScan2L.scan_static 1).1 hi
  have sz : XB.mem6B + mpwX * x.length ≤ s.M.size := by
    unfold s; rw [size_sem]; exact (initStFinal_size x).ge
  obtain ⟨ok, ⟨r, cut, roots⟩, ch, f⟩ := TrialInit2L_sem c π L s hp hq ht inv sz len clean pos hist
  refine ⟨ok, ⟨r, cut, roots⟩, ch, fun j => (f.points 1 j).trans ?_, ?_⟩
  · refine scan_exact2L (k := 1) r (by unfold outCap at hp; omega) (of_not_not fun h => clean (.inl h))
      initialState hi hz ?_ j
    intro g _
    exact h0 _ (by unfold JointScan2L.slot JointScan2L.base regs; omega)
  · intro g hg
    have hg' := lt_of_lt_of_le hg (groups_le _)
    have h : 2^32 ≤ JointScan2L.slot 0 g + 4 ∧ JointScan2L.slot 0 g + 4 < JointScan2L.base 1 := by
      unfold JointScan2L.slot JointScan2L.base; omega
    have hr : regs ≤ JointScan2L.slot 0 g + 4 := le_trans (by decide) h.1
    exact (f _ h.1 (lt_trans h.2 (by decide))).trans
      ((scan_frame2L I initialState hi hz (by decide : 1 < 2) ⟨hr, .inl h.2⟩).trans (h0 _ hr))

variable {c : Digest} {π : Proof} {L : Log} {r u : Reader2L c π L} {cs : Fin 2 → Array (FE2 × FE2)}
  {k : Fin 2}

attribute [local irreducible] Machine.setLimits logIndex2L decodeLayer2L
  bitInputs2L rebuild2L JointScan2L.scan columns2L load2L

structure TrialLoaded2L (k : Fin 2) (r : Reader2L c π L) (cs : Fin 2 → Array (FE2 × FE2))
    (u : Reader2L c π L) (root : Digest) (p : Array FE2) (M : Mem) : Prop where
  carry : Carry2L k.val k.val r cs M
  points : Points2L k L M
  staged : Staged2L k u root M
  high : ∀ i < highCount2L k, rdE2 M (highBase2L k + 2 * i) = highE p i

theorem TrialRead2L {j : Fin L.length} {p : Array FE2} {root : Digest}
    (bytes : RootBytes2L k π root) (high : PolyLog2L.Source k π L p)
    (entry : TrialRoot2L (Replay2L.tree2L k) L root j)
    (bound : j.val < r.cutoff) (s : St) (inv : X.Inv s.M) (a : Start2L k r cs s.M) :
    let t := semXIR (crTape c π L) (bitInputs2L k) s
    X.Inv t.M ∧
      TrialLoaded2L k r cs { r with cutoff := j.val + 1, hc := entry.successor } root p t.M ∧
      OutputFrame2L s.M t.M := by
  obtain ⟨hi, st, hp, f⟩ := bitInputs2L_sem bytes high entry bound s inv (a.carry.roots k (by omega))
  have b : pLSlot < 2^32 ∧ JointScan2L.base k.val ≤ 2^33 ∧
      2^33 ≤ headerAddr2L k ∧ headerAddr2L k + 5 ≤ challenge2L 0 0 ∧
      challenge2L 0 0 < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Decoder.outputBase ∧
      Decoder.outputBase < 2^33 + 2^30 ∧ 2^33 + 2^30 ≤ highBase2L k ∧
      highBase2L k + 2 * highCount2L k ≤ XB.mem6B ∧ regs ≤ 2^32 := by fin_cases k <;> decide
  have df : InitFrame2L s.M (semXIR (crTape c π L) (bitInputs2L k) s).M :=
    fun z lo up => f z (by omega) (.inl (by omega)) (.inl (by omega))
  refine ⟨hi, ⟨a.carry.keep (by omega) le_rfl (size_sem ..) ?_,
    fun i => (df.points k i).trans (a.points i), st, hp⟩, ?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt.le k.isLt.le).1
    have eq : headerAddr2L 0 + 8 * k.val = headerAddr2L k := by unfold headerAddr2L; simp
    unfold Held2L at hz
    exact f z hr (by omega) (by omega)
  · intro z hl hu
    exact f z (by omega) (.inr (by omega)) (.inl (by omega))

def TrialBeforeEmit2L : XIR :=
  let loadRows := indexedIngest2L (ingest2L (stagedSetup2L (bitPrepare2L (.seq Machine.setLimits stage2L))))
  .seq (level2L 1 (loadRows 1)) (level2L 0 (loadRows 0))

def TrialBody2L (k : Fin 2) : XIR := XIR.seq (bitInputs2L k) (.seq (rebuild2L k) (decodeLayer2L k))
def TrialNext2L (k : Fin 2) : XIR := XIR.seq (JointScan2L.scan k.val) (TrialBody2L k)
def TrialLayers2L : XIR := XIR.seq (TrialBody2L 1) (TrialNext2L 0)

def TrialLayerFacts2L (π : Proof) (L : Log) (k : Fin 2) (cs : Array (FE2 × FE2)) (p : Array FE2)
    (P : E2[X]) (T : Tup E2 5) : Prop :=
  ∃ j : Fin L.length, ∃ root x, RootBytes2L k π root ∧ PolyLog2L.Source k π L p ∧
    TrialRoot2L (Replay2L.tree2L k) L root j ∧ TrialMatches2L k L (L.take (j.val + 1)) root cs P T x

theorem TrialLayerFacts2L.degree {cs' : Array (FE2 × FE2)} {p : Array FE2} {P : E2[X]} {T : Tup E2 5}
    (h : TrialLayerFacts2L π L k cs' p P T) : DegLE (degree2L k) T := by
  obtain ⟨_, _, _, _, _, _, m⟩ := h
  exact m.degree

theorem TrialMatches2L.after {s t : St} {root : Digest} {p : Array FE2} {P : E2[X]}
    {T : Tup E2 5} {x : Fin (JointPrice2L.points k) → Word}
    (h : TrialMatches2L k L (L.take u.cutoff) root (cs k) P T x)
    (a : TrialLoaded2L k r cs u root p s.M)
    (inv : X.Inv t.M) (sz : t.M.size = s.M.size) (tb : Tables2L k (cs k) P t.M)
    (fr : ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33 + 2^30 ≤ z) → rd t.M z = rd s.M z) :
    let w := semXIR (crTape c π L) (decodeLayer2L k) t
    X.Inv w.M ∧ DecodedAt2L k T w.M ∧ Carry2L k.val k.val r cs w.M := by
  have far : 2^33 + 2^30 ≤ XB.mem6B := by decide
  have st := a.staged.keep sz.ge fun z hr ha => fr z hr (by omega)
  have f : InitFrame2L s.M t.M := fun z hl hu =>
    fr z (le_trans (by decide) hl) (.inl (lt_of_lt_of_le hu (by decide)))
  have carry : Carry2L k.val k.val r cs t.M := a.carry.keep le_rfl le_rfl sz fun z hz => by
    obtain ⟨hr, ha, _⟩ := hz.bounds k.isLt.le k.isLt.le
    exact fr z hr (by omega)
  obtain ⟨ok, frame, atMem⟩ := h.decode t inv st (fun j => (f.points k j).trans (a.points j)) tb
  exact ⟨ok, atMem, carry.retain (size_sem ..) frame⟩

theorem TrialLast2L {poly : Array FE2} {T : Tup E2 5} (cut : r.cutoff = L.length - 1)
    (h : TrialLayerFacts2L π L 1 (cs 1) poly (Basis.message 354 (highE poly)) T)
    (s : St) (inv : X.Inv s.M) (a : Start2L 1 r cs s.M) :
    let t := semXIR (crTape c π L) (TrialBody2L 1) s
    X.Inv t.M ∧ DecodedAt2L 1 T t.M ∧ Carry2L 1 1 r cs t.M := by
  obtain ⟨j, root, x, bytes, high, entry, matched⟩ := h
  have bound : j.val < r.cutoff := by have := entry.successor; omega
  let I := crTape c π L
  have h1 := TrialRead2L bytes high entry bound s inv a
  generalize hv_eq : semXIR I (bitInputs2L 1) s = v at h1
  obtain ⟨ix, loaded, _⟩ := h1
  have h2 := rebuild_last2L (cs 1) poly I v ix loaded.carry.mem (loaded.carry.ch 1) loaded.high
  have h2sz : (semXIR I (rebuild2L 1) v).M.size = v.M.size := size_sem ..
  generalize hy_eq : semXIR I (rebuild2L 1) v = y at h2 h2sz
  obtain ⟨iy, tb, fr⟩ := h2
  dsimp only [TrialBody2L]
  rw [semXIR_seq, hv_eq, semXIR_seq, hy_eq]
  exact TrialMatches2L.after (s := v) (t := y) matched loaded iy h2sz tb
    (fun z hz h => fr z hz (by omega))

theorem TrialEarly2L {tail : Array FE2} {prev T : Tup E2 5} (cut : r.cutoff = L.length - 1)
    (h : TrialLayerFacts2L π L 0 (cs 0) tail (full2L (interleaved2L bits1 prev) tail) T)
    (s : St) (inv : X.Inv s.M) (a : Carry2L 1 1 r cs s.M)
    (deg : DegLE (degree2L 1) prev) (atMem : DecodedAt2L 1 prev s.M) (hp : π.size < 2^64) :
    let t := semXIR (crTape c π L) (TrialNext2L 0) s
    X.Inv t.M ∧ DecodedAt2L 0 T t.M ∧ Carry2L 0 0 r cs t.M := by
  obtain ⟨j, root, coords, bytes, high, entry, matched⟩ := h
  have bound : j.val < r.cutoff := by have := entry.successor; omega
  let I := crTape c π L
  have h1 := scan_layer2L 0 s inv hp a
  generalize hx_eq : semXIR I (JointScan2L.scan (0 : Fin 2).val) s = x at h1
  obtain ⟨ix, st, fx⟩ := h1
  have h2 := TrialRead2L bytes high entry bound x ix st
  generalize hy_eq : semXIR I (bitInputs2L 0) x = y at h2
  obtain ⟨iy, loaded, fy⟩ := h2
  have h3 := rebuild_after_lower2L (cs 0) tail prev I y iy loaded.carry.mem deg
    (fy.decoded 1 (fx.decoded 1 atMem)) (loaded.carry.ch 0) loaded.high
  have h3sz : (semXIR I (rebuild2L 0) y).M.size = y.M.size := size_sem ..
  generalize hz_eq : semXIR I (rebuild2L 0) y = z at h3 h3sz
  obtain ⟨iz, tb, fr⟩ := h3
  dsimp only [TrialNext2L, TrialBody2L]
  rw [semXIR_seq, hx_eq, semXIR_seq, hy_eq, semXIR_seq, hz_eq]
  exact TrialMatches2L.after (s := y) (t := z) matched loaded iz h3sz tb fr

structure TrialFacts2L (c : Digest) (π : Proof) (L : Log)
    (cs : Fin 2 → Array (FE2 × FE2)) (tail0 poly1 : Array FE2) (T₀ T₁ : Tup E2 5) : Prop where
  history : TrialCaptured2L c π L cs
  last : TrialLayerFacts2L π L 1 (cs 1) poly1 (Basis.message 354 (highE poly1)) T₁
  first : TrialLayerFacts2L π L 0 (cs 0) tail0 (full2L (interleaved2L bits1 T₁) tail0) T₀

theorem TrialBeforeEmit2L_layers_of_seq (run : XIR → St → St)
    (seq : ∀ a b s, run (.seq a b) s = run b (run a s)) (s : St) :
    run TrialBeforeEmit2L s = run TrialLayers2L (run TrialInit2L (run (JointScan2L.scan 1) s)) := by
  simp only [TrialBeforeEmit2L, TrialLayers2L, TrialNext2L, TrialBody2L, TrialInit2L,
    level2L, indexedIngest2L, ingest2L, stagedSetup2L, bitPrepare2L, decodeLayer2L, seq,
    show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
  rfl

theorem TrialBeforeEmit2L_layers (I : Array Word) (s : St) :
    semXIR I TrialBeforeEmit2L s = semXIR I TrialLayers2L
      (semXIR I TrialInit2L (semXIR I (JointScan2L.scan 1) s)) :=
  TrialBeforeEmit2L_layers_of_seq (semXIR I) (semXIR_seq I) s

theorem TrialFacts2L.run {tail0 poly1 : Array FE2} {T₀ T₁ : Tup E2 5}
    (h : TrialFacts2L c π L cs tail0 poly1 T₀ T₁)
    (len : Verifier2L.minPhysicalSize ≤ π.size) (pos : 0 < L.length) (clean : ¬ FullBad L) (dom : InDomFinal c π L) :
    let inp := extractorInput c π L
    let s := semXIR inp.toArray TrialBeforeEmit2L (initStFinal inp)
    X.Inv s.M ∧ DecodedAt2L 0 T₀ s.M := by
  obtain ⟨hp, hq, ht⟩ := dom
  have prep := TrialInit2L_scan c π L hp hq ht len clean pos h.history
  change X.Inv (semXIR (crTape c π L) TrialBeforeEmit2L (initStFinal (extractorInput c π L))).M ∧
    DecodedAt2L 0 T₀ (semXIR (crTape c π L) TrialBeforeEmit2L (initStFinal (extractorInput c π L))).M
  rw [TrialBeforeEmit2L_layers, TrialLayers2L, semXIR_seq]
  dsimp only at prep
  generalize semXIR (crTape c π L) TrialInit2L
    (semXIR (crTape c π L) (JointScan2L.scan 1) (initStFinal (extractorInput c π L))) = s at prep ⊢
  obtain ⟨inv, ⟨r, cut, roots⟩, ch, points, clear0⟩ := prep
  have ready : Start2L 1 r cs s.M :=
    ⟨⟨(roots 0).mem, fun i _ => roots i,
      fun i hi => by have h0 : i = 0 := Fin.ext (by omega); subst h0; exact clear0, ch⟩, points⟩
  have cap : π.size < 2^64 := by unfold outCap at hp; omega
  obtain ⟨iv₁, d₁, c₁⟩ := TrialLast2L cut h.last s inv ready
  obtain ⟨iv₀, d₀, _⟩ := TrialEarly2L cut h.first _ iv₁ c₁ h.last.degree d₁ cap
  exact ⟨iv₀, d₀⟩

/-! ### 4. Structural `prefix_quiet2L` (ZERO `decide +kernel`), `terminal_eq2L`, `checked_rel2L` -/

theorem terminal_eq2L (I : Array Word) (s : St) :
    semXIR I trial_terminal2L s = semXIR I finishLoop2L (semXIR I TrialBeforeEmit2L s) := by
  simp only [trial_terminal2L, indexed2L, pipeline2L, TrialBeforeEmit2L, semXIR_seq]

theorem prefix_quiet2L : hasOut TrialBeforeEmit2L = false := by
  have hpre (i : Fin 2) : hasOut (bitPrepare2L (.seq Machine.setLimits stage2L) i) = false := by
    unfold bitPrepare2L
    split
    · simp only [hasOut, (Machine.setLimits_static 0).2.1, stage2L_static.2.1,
        (bitInputs2L_static i 0).2.1, Bool.or_self]
    · exact (bitInputs2L_static i 0).2.1
  have hset (i : Fin 2) : hasOut (stagedSetup2L (bitPrepare2L (.seq Machine.setLimits stage2L)) i) = false := by
    simp only [stagedSetup2L, hasOut, hpre i, (rebuild2L_static i 0).2.1, Bool.or_self]
  have hing (i : Fin 2) :
      hasOut (ingest2L (stagedSetup2L (bitPrepare2L (.seq Machine.setLimits stage2L))) i) = false := by
    have hst (k : Fin 2) : SafeStage (bitPrepare2L (.seq Machine.setLimits stage2L) k) := by
      unfold bitPrepare2L; split
      · exact ((Machine.setLimits_static 0).1.seq stage2L_static.1).seq (bitInputs2L_static k 0).1
      · exact (bitInputs2L_static k 0).1
    exact (ingest2L_static _ i ((hst i).seq (rebuild2L_static i 0).1) (hset i)).2.1
  have hix (i : Fin 2) :
      hasOut (indexedIngest2L (ingest2L (stagedSetup2L (bitPrepare2L (.seq Machine.setLimits stage2L)))) i) = false := by
    unfold indexedIngest2L
    split <;> simp only [hasOut, (index2L_static 0).2.1, hing i, Bool.or_self]
  simp only [TrialBeforeEmit2L, level2L, hasOut, hix, (JointScan2L.scan_static _).2.1,
    (columns2L_static _).2.2.1, Bool.or_self]

theorem child_route2L (pi : Proof) (h : Unified.Header) (read : Unified.parse pi = some h)
    (c : Digest) : Vwith Verifier2L.dispatch2L h.vk c pi = Unified.verifier h.vk c pi := by
  unfold Unified.parse at read
  split_ifs at read with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at bad
  have byte (i : Nat) (hi : i < 8) : pi.data.getD i 0 = "SUniWH02".toUTF8.get! i := by
    rw [← bad.2, extract_getBang_lt hi (by omega)]
  have hs : isS pi = true := by rw [isS, byte 0 (by decide)]; decide
  have ht : Unified.tag pi = true := by rw [Unified.tag, byte 7 (by decide)]; decide
  have hb : Cert.isB pi = false := by rw [Cert.isB, byte 7 (by decide)]; decide
  rw [V_S Verifier2L.dispatch2L _ _ _ hs, Verifier2L.unchanged2L _ _ _ hb,
    Unified.dispatch, ite_eq_left ht]

theorem checked_rel2L (outside : Digest → Proof → Log → Option Wit)
    {vk c : Digest} {q : Stack} {h : Unified.Header} (ok : Unified.Emit.Checked vk c q h) :
    Rel (accV Verifier2L.dispatch2L vk) c (Unified.Emit.output q h) := by
  let S := XB.submissionOfB Verifier2L.dispatch2L (Unified.Machine.E trial_terminal2L outside)
    (Unified.Machine.machine trial_terminal2L)
  have eq : S.acc = accV Verifier2L.dispatch2L := acc_eq Verifier2L.dispatch2L _ rfl rfl
  rw [← eq, ok.statement, ← ok.key]
  exact (Unified.outer S _ h _ ok.read (child_route2L _ h ok.read)).mpr
    ⟨ok.size, ok.count, ok.cap, by rw [ok.key]; exact ok.signed, ok.replayed⟩

theorem finish_prefix2L (inp : List Word) (T₀ : Tup E2 5) (hd : DegLE (degree2L 0) T₀)
    {vk c : Digest} {h : Unified.Header} (ok : Unified.Emit.Checked vk c (recover2L T₀) h)
    (run : let s := semXIR inp.toArray TrialBeforeEmit2L (initStFinal inp)
           X.Inv s.M ∧ DecodedAt2L 0 T₀ s.M) :
    decodeWit (semXIR inp.toArray trial_terminal2L (initStFinal inp)).o.toList =
      some (Unified.Emit.output (recover2L T₀) h) := by
  rw [terminal_eq2L]
  have hz : XB.mem6B ≤ (semXIR inp.toArray TrialBeforeEmit2L (initStFinal inp)).M.size := by
    rw [size_sem]; exact (JointScan2L.initial_spec inp).2.1
  have ho : (semXIR inp.toArray TrialBeforeEmit2L (initStFinal inp)).o = #[] := by
    rw [sem_o _ _ _ prefix_quiet2L]
    exact initStFinal_o inp
  exact finishLoop2L_sem inp.toArray _ run.1 hz ho T₀ hd run.2 ok

end Packed674.S2.Run2L
