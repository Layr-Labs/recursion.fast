import PackedIndexKeys
import BipartiteIndex
import Batteries.Tactic.OpenPrivate
import LvmXKeccak
import BipartiteRead

section ScopePackedTapeKeys

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS

/-- Match the generic index machine's first three sort tags. -/
theorem _root_.Packed674.IsMerkleSize.index_sizes {n : Nat} (h : IsMerkleSize n) :
    n = 69 ∨ n = 229 ∨ n = 261 := h

theorem tape_answer {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : Nat} (hk : k < L.length)
    (l : Layer) (i : Nat)
    (hHdr : mchgHdrKey (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      hdr5Word (l.nodeTag i) (l.idx * 2^29 + i)) :
    ansWMchg (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      lanes (trimMchg (l.width i) L[k].2) := by
  have hw : l.width i = 29 ∨ l.width i = 30 ∨ l.width i = 31 ∨ l.width i = 32 := by
    unfold width; dsimp only; split_ifs <;> simp
  have hbwV : mchgWidthValid (l.width i) := by
    unfold mchgWidthValid; rw [ite_eq_right (by decide)]; omega
  have hbwR : 23 ≤ l.width i ∧ l.width i ≤ 32 := by omega
  have htagLow : (l.nodeTag i).toNat % 16 = mchgWidthCode (l.width i) := by
    unfold nodeTag; split <;> rcases hw with h | h | h | h <;> rw [h] <;> decide
  have hmod16 : (hdr5Word (l.nodeTag i) (l.idx * 2^29 + i)).toNat % 16 =
      mchgWidthCode (l.width i) := by
    unfold hdr5Word
    have hlt : (l.nodeTag i).toNat + 256 * ((l.idx * 2^29+i) % 2^32) < 2^64 := by
      have := UInt8.toNat_lt (l.nodeTag i); omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have low : (hdr5Word (l.nodeTag i) (l.idx * 2^29 + i)).toNat % 256 = (l.nodeTag i).toNat := by
    unfold hdr5Word
    have := UInt8.toNat_lt (l.nodeTag i)
    have hlt : (l.nodeTag i).toNat + 256 * ((l.idx * 2^29+i) % 2^32) < 2^64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have mask : mchgMask64Byte ((l.nodeTag i).toNat) = mchgMask64 (mchgWidthCode (l.width i)) := by
    unfold nodeTag
    split <;> rcases hw with h | h | h | h <;> rw [h] <;> decide
  unfold ansWMchg
  rw [hHdr, ansW_entry4 c π L hs hq ht hk, ← lanesLabelMchg_digest hbwR.1 hbwR.2]
  unfold lanesLabelMchg mchgMask2Word mchgMaskWord
  rw [low, mask, hmod16, wordLabelMchg2_eq_mask hbwV, wordLabelMchg_eq_mask hbwV]
  rfl

-- The old metadata parser fixes the leaf depth. Establish the key
-- directly from the packed suffix at either depth instead.
theorem tape_keys {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : Nat} (hk : k < L.length)
    (l : Layer) (i : Nat) (hi : i < 2*l.count) (q : ByteArray)
    (he : L[k].1 = q ++ l.header i) (hlen : q.size = if i < l.count then 64 else l.payloadSize) :
    sortTagW ((extractorInput c π L).toArray.getD (toWord (posE4 pL L k)).toNat 0) =
      toWord (if i < l.count then 0 else l.sortLeaf) ∧
    mchgHdrKey (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      hdr5Word (l.nodeTag i) (l.idx * 2^29 + i) ∧
    ansWMchg (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      lanes (trimMchg (l.width i) L[k].2) := by
  have sz : (l.header i).size = 5 := by simp [header,ByteArray.size]
  have hsz : L[k].1.size = (if i < l.count then 64 else l.payloadSize) + 5 := by
    rw [he,ByteArray.size_append,hlen,sz]
  have hlen' : IsMerkleSize L[k].1.size := by
    rw [hsz]; exact l.merkleSize i
  have hHdr := mchgHdrKey_entry4 c π L hs hq ht hk
  rw [ite_eq_left hlen'.index_sizes,he,(index_keys l i hi q).1] at hHdr
  refine ⟨?_,hHdr,?_⟩
  · rw [tagW_entry4 c π L hs hq ht hk,hsz]; split <;> cases l <;> rfl
  exact tape_answer c π L hs hq ht hk l i hHdr
end Packed674.Layer

end ScopePackedTapeKeys

section ScopePackedSearch

-- Adapted from #674 BipartiteIndex.lookMchgDyn_spec. The binary
-- search needs the sorted tape keys, independent of the tree height.
open private Lvm.Bip.mchgMaskRegPs_sem from BipartiteIndex
open private Lvm.Bip.lookPre4Dyn_eq from BipartiteIndex
open private Lvm.Bip.bsLoopMchg from BipartiteIndex
open private Lvm.Bip.foundMchgIR_sem from BipartiteIndex

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 340000

namespace Lvm.Bip

open RecursionFast Lvm.X Multiproof.TruncatedMerkle
open Lvm6.Params17BS (mchgBytes mchgWidthCode mchgWidthValid logCapBits)
theorem packed_lookup_cases {bX pL pLAddr : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (st : Nat) (hst : st ≤ 2) (hdr : Word) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hSep : Lvm.X.rd s.M crSep = toWord (posE4 pL L jSep))
    (hHdr : Lvm.X.rd s.M rHdr = hdr)
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (t : Digest)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes t.toList) :
    let s' := semXIR (crTape c π L) (lookMchgDyn st bX pLAddr) s
    ((∀ k < jSep, keyPrefixT (crTape c π L) (toWord (posE4 pL L k)) ≠
      toWord st :: hdr :: packBytes t.toList) → Lvm.X.rd s'.M rFd = 0) ∧
    ∀ k, k < jSep →
    keyPrefixT (crTape c π L) (toWord (posE4 pL L k)) = toWord st :: hdr :: packBytes t.toList →
    (∀ k' < k, keyPrefixT (crTape c π L) (toWord (posE4 pL L k')) ≠
      toWord st :: hdr :: packBytes t.toList) →
    ∃ b < L.length, Lvm.X.rd s'.M rLo = toWord b ∧ Lvm.X.rd s'.M rFd = 1 ∧
      Xi b = toWord (posE4 pL L k) := by
  set I := crTape c π L
  set sep := toWord (posE4 pL L jSep)
  set T := packBytes t.toList
  have hn : I.getD pL 0 = toWord L.length := by
    show (extractorInput c π L).toArray.getD pL 0 = _; rw [getD_toArray]; exact tape_getD_posL4 c π L hD.hs
  have hn2 : L.length < 2 ^ 62 := by
    have := tape_entries_end4 c π L hD.hs
    have h5 : 5 * L.length ≤ entryOff L L.length := by
      have := length_logEntries L; rwa [entries_length, ← entryOff_length] at this
    have := hD.ht; omega
  -- Run `lookPre4Dyn` (= `lookPre4`) + `bsLoopMchg` + `foundMchgIR`
  have hwf0 : WF (lookPre4 pL) := by simp +decide [lookPre4, readAt, WF, Prim.dst, rN, rA, rLo, rLn, rNB]
  have hlo0 : Lo (lookPre4 pL) := by simp +decide [lookPre4, readAt, Lo, Prim.dst, regs, rN, rA, rLo, rLn, rNB]
  have hR0 : SRegs (semXIR I (lookPre4 pL) s).M L.length 0 L.length T ∧
      Lvm.X.rd (semXIR I (lookPre4 pL) s).M rNB = 64 ∧
      Lvm.X.rd (semXIR I (lookPre4 pL) s).M rHdr = hdr ∧
      Lvm.X.rd (semXIR I (lookPre4 pL) s).M crSep = sep := by
    have hN := rd_readAt I s hM (d := rN) (pos := pL) (by decide) (by omega)
    have hwfr : WF (readAt rN pL) := by simp +decide [readAt, WF, Prim.dst, rN, rA]
    have hM' := inv_sem I hwfr hM
    have hfr' : ∀ r ∈ [rHdr, crSep, rQ0, rQ1, rQ2, rQ3], Lvm.X.rd (semXIR I (readAt rN pL) s).M r = Lvm.X.rd s.M r := fun r hr =>
      frame I _ s hwfr hM r ((by decide : ∀ z ∈ [rHdr, crSep, rQ0, rQ1, rQ2, rQ3], z < regs) r hr) (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp +decide [readAt, Writes, Prim.dst, rN, rA, rHdr, crSep, rQ0, rQ1, rQ2, rQ3])
    rw [hn] at hN; rw [lookPre4, semXIR_seq]
    generalize semXIR I (readAt rN pL) s = s' at hN hM' hfr'
    have hs' := hM'.1; simp only [regs] at hs'
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLo, rLn, rNB, rHdr, crSep]; omega)) only [rd_set_self, rd_set_ne]
    · rfl
    · rw [hN, or_self_eval]
    · exact hN
    · rw [hfr' rQ0 (by simp), hfr' rQ1 (by simp), hfr' rQ2 (by simp), hfr' rQ3 (by simp)]; exact hT
    · rw [hfr' rHdr (by simp), hHdr]
    · rw [hfr' crSep (by simp), hSep]
  have hM0 := inv_sem I hwf0 hM
  have hH0 := hframe I (lookPre4 pL) s hlo0
  have heq : semXIR I (lookMchgDyn st bX pLAddr) s =
      semXIR I (foundMchgIR st bX)
        (semXIR I (.loopK rCB rNB 64 (bsBodyMchg st bX))
          (semXIR I (.blk (mchgMaskRegPs rHdr)) (semXIR I (lookPre4 pL) s))) := by
    unfold lookMchgDyn; simp only [semXIR_seq, Lvm.Bip.lookPre4Dyn_eq I s hM hpR hp64 hPL]
  generalize semXIR I (lookPre4 pL) s = s0a at hR0 hM0 hH0 heq
  obtain ⟨hR0a, hB0a, hHdr0a, hSep0a⟩ := hR0
  have hwfMk0 : WF (.blk (mchgMaskRegPs rHdr)) := by
    simp +decide [WF]
  have hloMk0 : Lo (.blk (mchgMaskRegPs rHdr)) := by
    simp +decide [Lo]
  have hfrMk0 : ∀ q ∈ [rNB, rHdr, crSep] ++ srL,
      Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M q = Lvm.X.rd s0a.M q := fun q hq =>
    frame I _ s0a hwfMk0 hM0 q ((by decide : ∀ r ∈ [rNB, rHdr, crSep] ++ srL, r < regs) q hq) (by
      simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [Writes])
  have hMkV0 := Lvm.Bip.mchgMaskRegPs_sem I s0a hM0
  rw [hHdr0a] at hMkV0
  obtain ⟨hMk0, hV0⟩ := hMkV0
  have hM0' := inv_sem I hwfMk0 hM0
  have hH0' : ∀ x, regs ≤ x → Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M x = Lvm.X.rd s.M x :=
    fun x hx => (hframe I _ s0a hloMk0 x hx).trans (hH0 x hx)
  have hR0 : SRegs (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M L.length 0 L.length T :=
    ⟨(hfrMk0 rLo (by simp [srL])).trans hR0a.lo, (hfrMk0 rLn (by simp [srL])).trans hR0a.len,
     (hfrMk0 rN (by simp [srL])).trans hR0a.n, by
       rw [hfrMk0 rQ0 (by simp [srL]), hfrMk0 rQ1 (by simp [srL]),
           hfrMk0 rQ2 (by simp [srL]), hfrMk0 rQ3 (by simp [srL])]; exact hR0a.q⟩
  have hB0 : Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M rNB = 64 := (hfrMk0 rNB (by simp)).trans hB0a
  have hHdr0 : Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M rHdr = hdr := (hfrMk0 rHdr (by simp)).trans hHdr0a
  have hSep0 : Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M crSep = sep := (hfrMk0 crSep (by simp)).trans hSep0a
  generalize semXIR I (.blk (mchgMaskRegPs rHdr)) s0a = s0 at hR0 hB0 hHdr0 hSep0 hMk0 hV0 hM0' hH0' heq
  have eLoop : semXIR I (.loopK rCB rNB 64 (bsBodyMchg st bX)) s0 =
      iterL (semXIR I (bsBodyMchg st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ := by
    simp only [semXIR, entryKB hM0' hB0]; rfl
  have hE : ∀ i, i ≠ rCB → i ≠ cTmp → Lvm.X.rd (entryK rCB rNB 64 s0.M) i = Lvm.X.rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME : Inv (entryK rCB rNB 64 s0.M) := inv_of_frame hM0' (size_entryK ..)
    fun i hi => hE i (by simp only [rCB]; omega) (by simp only [cTmp]; omega)
  have hRE : SRegs (entryK rCB rNB 64 s0.M) L.length 0 L.length T :=
    ⟨(hE _ (by decide) (by decide)).trans hR0.lo, (hE _ (by decide) (by decide)).trans hR0.len,
      (hE _ (by decide) (by decide)).trans hR0.n, by
        rw [hE rQ0 (by decide) (by decide), hE rQ1 (by decide) (by decide),
          hE rQ2 (by decide) (by decide), hE rQ3 (by decide) (by decide)]; exact hR0.q⟩
  have hHE : ∀ x, regs ≤ x → Lvm.X.rd (entryK rCB rNB 64 s0.M) x = Lvm.X.rd s.M x := fun x hx => by
    rw [hE x (by simp only [rCB, regs] at hx ⊢; omega) (by simp only [cTmp, regs] at hx ⊢; omega), hH0' x hx]
  obtain ⟨l1, l2, lHdr, lSep, lHeap⟩ := Lvm.Bip.bsLoopMchg hbX hbX2 I hst (X := Xi) hn2 64
    ⟨entryK rCB rNB 64 s0.M, s0.o⟩ 0 L.length (by exact hME) (by exact hRE)
    ((hE _ (by decide) (by decide)).trans hHdr0) ((hE _ (by decide) (by decide)).trans hSep0)
    ((hE _ (by decide) (by decide)).trans hMk0) ((hE _ (by decide) (by decide)).trans hV0) (by omega)
    (fun a ha => by rw [hHE (bX + a) (by simp only [regs] at hbX ⊢; omega), hXs a ha])
  have hS' : semXIR I (lookMchgDyn st bX pLAddr) s =
      semXIR I (foundMchgIR st bX) (iterL (semXIR I (bsBodyMchg st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩) := by
    rw [heq, eLoop]
  generalize iterL (semXIR I (bsBodyMchg st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ = s1 at l1 l2 lHdr lSep lHeap hS'
  have hle := bsRun_le (p := ltTMchg I Xi st hdr T) (n := L.length) 64 0 L.length (by omega)
  have hbl : (bsRun (ltTMchg I Xi st hdr T) 64 (0, L.length)).1 ≤ L.length := le_trans (Nat.le_add_right _ _) hle
  obtain ⟨hf1, hf2, _⟩ := Lvm.Bip.foundMchgIR_sem hbX hbX2 I s1 l1 hst l2 lHdr lSep hbl hn2
  -- Monotonicity & lower-bound boundary of `ltTMchg` on `SortedT4`
  have hKeySplit : ∀ a1 a2, a1 < a2 → a2 < L.length →
      lexW (keyPrefixT I (Xi a1)) (keyPrefixT I (Xi a2)) = true ∨
      (keyPrefixT I (Xi a1) = keyPrefixT I (Xi a2) ∧ Xi a1 < Xi a2) := fun a1 a2 hab hb2 => by
    have := hX.srt a1 a2 hab hb2
    rw [keyLtT, keyWT, keyWT, lexW_append (keyPrefixT I (Xi a1)) (keyPrefixT I (Xi a2)) (by simp)] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hmono : ∀ a1 a2, a1 < a2 → a2 < L.length →
      ltTMchg I Xi st hdr T a2 = true → ltTMchg I Xi st hdr T a1 = true := fun a1 a2 hab hb2 h => by
    rcases hKeySplit a1 a2 hab hb2 with h' | ⟨h', -⟩
    · exact lexW_trans _ _ _ h' h
    · simpa [ltTMchg, h'] using h
  obtain ⟨_, hlo, hhi⟩ := bsRun_spec (show L.length < 2 ^ 64 by omega) hmono
  generalize (bsRun (ltTMchg I Xi st hdr T) 64 (0, L.length)).1 = b at hbl hf1 hf2 hlo hhi
  clear hle l2 eLoop heq
  have hMemEq : Lvm.X.rd s1.M (bX + b) = Lvm.X.rd s.M (bX + b) :=
    (lHeap _ (by simp only [regs] at hbX ⊢; omega)).trans (hHE _ (by simp only [regs] at hbX ⊢; omega))
  constructor
  · intro absent
    rw [hS',hf1]
    by_cases inRange : b < L.length
    · obtain ⟨k,hk,hpos⟩ := hX.cov b inRange
      rw [hMemEq,hXs b inRange,hpos]
      by_cases early : k < jSep
      · simp only [bW,decide_eq_false (absent k early),Bool.and_false,Bool.false_and]
        rfl
      · have ge : ¬ toWord (posE4 pL L k) < sep := by
          rw [BitVec.lt_def,toNat_toWord (posE_lt4 c π L hD.hs hD.ht hk),
            toNat_toWord (posE_lt4 c π L hD.hs hD.ht hjSep)]
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt early) with rfl|lt
          · exact lt_irrefl _
          have := entryOff_lt L lt hk.le
          unfold posE4; omega
        simp [bW,ge]
    · simp [bW,inRange]
  intro k hkj hpred hfirst
  have hkl := lt_trans hkj hjSep
  have found : b < L.length ∧ Xi b = toWord (posE4 pL L k) := by
    obtain ⟨a0, ha0, e0⟩ := hX.all k hkl
    have hP0 : keyPrefixT I (Xi a0) = toWord st :: hdr :: T := by rw [e0]; exact hpred
    have hf0 : ltTMchg I Xi st hdr T a0 = false := by simp [ltTMchg, hP0, lexW_irrefl]
    have ht0 : ∀ a < a0, ltTMchg I Xi st hdr T a = true := fun a ha => by
      rcases hKeySplit a a0 ha ha0 with h' | ⟨h', hlt⟩
      · simpa [ltTMchg, hP0] using h'
      · exfalso
        obtain ⟨k', hk', e'⟩ := hX.cov a (by omega)
        rw [e', e0, BitVec.lt_def, toNat_toWord (posE_lt4 c π L hD.hs hD.ht hk'),
          toNat_toWord (posE_lt4 c π L hD.hs hD.ht hkl)] at hlt
        have hkk : k' < k := by
          by_contra hge
          rcases Nat.lt_or_ge k k' with h2 | h2
          · have := entryOff_lt L h2 hk'.le; simp only [posE4] at hlt; omega
          · have : k = k' := by omega
            subst this; omega
        exact hfirst k' hkk (by rw [← e', h', hP0])
    have hb1 : b ≤ a0 := by by_contra h; exact absurd (hlo a0 (by omega)) (by rw [hf0]; decide)
    have hb2 : a0 ≤ b := by by_contra h; exact absurd (ht0 b (by omega)) (by rw [hhi b le_rfl (by omega)]; decide)
    have hba : b = a0 := by omega
    subst hba; exact ⟨ha0, e0⟩
  · obtain ⟨hblt,hXb⟩ := found
    have hXeq : Lvm.X.rd s1.M (bX + b) = Xi b := by rw [hMemEq, hXs b hblt]
    have hltSep : Xi b < sep := by
      rw [hXb, BitVec.lt_def, toNat_toWord (posE_lt4 c π L hD.hs hD.ht hkl),
        toNat_toWord (posE_lt4 c π L hD.hs hD.ht hjSep)]
      have := entryOff_lt L hkj hjSep.le
      simp only [posE4]; omega
    refine ⟨b, hblt, ?_, ?_, hXb⟩
    · rw [hS', hf2]
    · rw [hS', hf1, hXeq, hXb, hpred, ← hXb]
      simp [hblt, hltSep, bW]

theorem packed_lookup_first {bX pL pLAddr : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (st : Nat) (hst : st ≤ 2) (hdr : Word) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hSep : Lvm.X.rd s.M crSep = toWord (posE4 pL L jSep))
    (hHdr : Lvm.X.rd s.M rHdr = hdr)
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (t : Digest)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes t.toList)
    (k : Nat) (hkj : k < jSep)
    (hpred : keyPrefixT (crTape c π L) (toWord (posE4 pL L k)) = toWord st :: hdr :: packBytes t.toList)
    (hfirst : ∀ k' < k, keyPrefixT (crTape c π L) (toWord (posE4 pL L k')) ≠
      toWord st :: hdr :: packBytes t.toList) :
    let s' := semXIR (crTape c π L) (lookMchgDyn st bX pLAddr) s
    (∃ b < L.length,
      Lvm.X.rd s'.M rLo = toWord b ∧ Lvm.X.rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (∀ x, regs ≤ x → Lvm.X.rd s'.M x = Lvm.X.rd s.M x) ∧
    Inv s'.M ∧
    (∀ r, 117 ≤ r → r < regs → r ≠ rHa → r ≠ rMkM → Lvm.X.rd s'.M r = Lvm.X.rd s.M r) := by
  let I := crTape c π L
  refine ⟨?_,
    fun x hx => hframeK I (lookMchgDyn st bX pLAddr) s (loK_lookMchgDyn st bX pLAddr) x hx,
    inv_sem I (wf_lookMchgDyn st bX pLAddr) hM,
    fun r hr1 hr2 hne1 hne2 =>
      frame I (lookMchgDyn st bX pLAddr) s (wf_lookMchgDyn st bX pLAddr) hM r hr2 (nw_lookMchgDyn st bX pLAddr hr1 hne1 hne2)⟩
  exact (packed_lookup_cases hbX hbX2 hpL hpR hp64 hD hX st hst hdr jSep hjSep s hM hPL
    hSep hHdr hXs t hT).2 k hkj hpred hfirst

end Lvm.Bip

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle

-- A matching query before the commitment cutoff guarantees a hit at
-- an address no later than its occurrence, even with repeated keys.
theorem lookup_present {bX pL pLAddr : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (l : Layer) (i : Nat) (hi : i < 2*l.count) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : rd s.M pLAddr = toWord pL)
    (hSep : rd s.M crSep = toWord (posE4 pL L jSep))
    (hHdr : rd s.M rHdr = hdr5Word (l.nodeTag i) (l.idx * 2^29+i))
    (hXs : ∀ a < L.length, rd s.M (bX+a) = Xi a)
    (k : Nat) (hkj : k < jSep) (q : ByteArray)
    (he : (L[k]'(lt_trans hkj hjSep)).1 = q ++ l.header i)
    (hlen : q.size = if i < l.count then 64 else l.payloadSize)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] =
      lanes (trimMchg (l.width i) (L[k]'(lt_trans hkj hjSep)).2)) :
    let st := if i < l.count then 0 else l.sortLeaf
    let s' := semXIR (crTape c π L) (lookMchgDyn st bX pLAddr) s
    ∃ j ≤ k, ∃ b < L.length,
      rd s'.M rLo = toWord b ∧ rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L j) ∧
      keyPrefixT (crTape c π L) (toWord (posE4 pL L j)) =
        keyPrefixT (crTape c π L) (toWord (posE4 pL L k)) := by
  classical
  have hk := lt_trans hkj hjSep
  let st := if i < l.count then 0 else l.sortLeaf
  let hdr := hdr5Word (l.nodeTag i) (l.idx * 2^29+i)
  let t := trimMchg (l.width i) L[k].2
  let key := fun j => keyPrefixT (crTape c π L) (toWord (posE4 pL L j))
  obtain ⟨ht,hh,ha⟩ := tape_keys c π L hD.hs hD.hq hD.ht hk l i hi q he hlen
  have target : key k = toWord st :: hdr :: packBytes t.toList := by
    unfold key keyPrefixT crTape
    rw [ht,hh,ha]
    rfl
  have existsKey : ∃ j, key j = key k := ⟨k,rfl⟩
  let j := Nat.find existsKey
  have hj : j ≤ k := Nat.find_min' existsKey rfl
  have matchKey : key j = key k := Nat.find_spec existsKey
  have first : ∀ j' < j, key j' ≠ toWord st :: hdr :: packBytes t.toList := by
    intro j' hlt
    rw [← target]
    exact Nat.find_min existsKey hlt
  obtain ⟨⟨b,hb,hlo,hfd,hpos⟩,_⟩ := packed_lookup_first hbX hbX2 hpL hpR hp64 hD hX
    st (by unfold st; split <;> cases l <;> decide) hdr jSep hjSep s hM hPL hSep hHdr hXs t hT
    j (lt_of_le_of_lt hj hkj) (matchKey.trans target) first
  exact ⟨j,hj,b,hb,hlo,hfd,hpos,matchKey⟩

end Packed674.Layer

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle

-- The earliest entry may be a different query, but it always has
-- the same length, node header and truncated answer as the opening.
theorem key_match {pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hD : RdDom pL c π L) (l : Layer) (i : Nat) (hi : i < 2*l.count)
    {j k : Nat} (hj : j < L.length) (hk : k < L.length) (q : ByteArray)
    (he : L[k].1 = q ++ l.header i)
    (hlen : q.size = if i < l.count then 64 else l.payloadSize)
    (hm : keyPrefixT (crTape c π L) (toWord (posE4 pL L j)) =
        keyPrefixT (crTape c π L) (toWord (posE4 pL L k))) :
    L[j].1.size = L[k].1.size ∧ mchgHdr5OfQuery L[j].1 = mchgHdr5OfQuery L[k].1 ∧
      trimMchg (l.width i) L[j].2 = trimMchg (l.width i) L[k].2 := by
  obtain ⟨ht,hh,ha⟩ := tape_keys c π L hD.hs hD.hq hD.ht hk l i hi q he hlen
  simp only [keyPrefixT,crTape,List.cons.injEq] at hm
  obtain ⟨st,hdr,ans⟩ := hm
  rw [tagW_entry4 c π L hD.hs hD.hq hD.ht hj,ht] at st
  have htj := congrArg BitVec.toNat st
  rw [toNat_toWord (by have := sortTagLen_lt L[j].1.size; omega),
      toNat_toWord (by split <;> cases l <;> decide)] at htj
  have sz : (l.header i).size = 5 := by simp [header,ByteArray.size]
  have len : L[j].1.size = L[k].1.size := by
    rw [he,ByteArray.size_append,hlen,sz]
    split at htj
    · simpa [targetLenMchg, *] using (sortTagLen_eq_mchg (st := 0) (by decide) _).mp htj
    · have h := (sortTagLen_eq_mchg (st := l.sortLeaf) (by cases l <;> decide) _).mp htj
      cases l <;> simpa [targetLenMchg, sortLeaf, payloadSize, *] using h
  have hs : IsMerkleSize L[k].1.size := by
    rw [he,ByteArray.size_append,hlen,sz]; exact l.merkleSize i
  refine ⟨len,?_,?_⟩
  · rw [mchgHdrKey_entry4 c π L hD.hs hD.hq hD.ht hj,
        mchgHdrKey_entry4 c π L hD.hs hD.hq hD.ht hk,len,ite_eq_left hs.index_sizes,ite_eq_left hs.index_sizes] at hdr
    exact hdr
  · rw [tape_answer c π L hD.hs hD.hq hD.ht hj l i (hdr.trans hh),ha] at ans
    exact packBytes_digest_inj ans

end Packed674.Layer

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle

-- Include every competing raw query, even malformed child encodings.
-- This event is local to the node used by this lookup.
def Competing (l : Layer) (i : Nat) (L : Log) (q : ByteArray) (a : Digest) : Prop :=
  ∃ q' b, (q',b) ∈ L ∧ q' ≠ q ∧ q'.size = q.size ∧
    mchgHdr5OfQuery q' = mchgHdr5OfQuery q ∧
    trimMchg (l.width i) b = trimMchg (l.width i) a

theorem lookup_exact {bX pL pLAddr : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (l : Layer) (i : Nat) (hi : i < 2*l.count) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : rd s.M pLAddr = toWord pL)
    (hSep : rd s.M crSep = toWord (posE4 pL L jSep))
    (hHdr : rd s.M rHdr = hdr5Word (l.nodeTag i) (l.idx * 2^29+i))
    (hXs : ∀ a < L.length, rd s.M (bX+a) = Xi a)
    (k : Nat) (hkj : k < jSep) (q : ByteArray)
    (he : (L[k]'(lt_trans hkj hjSep)).1 = q ++ l.header i)
    (hlen : q.size = if i < l.count then 64 else l.payloadSize)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] =
      lanes (trimMchg (l.width i) (L[k]'(lt_trans hkj hjSep)).2))
    (hd : (L.map Prod.fst).Nodup)
    (hu : ¬ l.Competing i (L.take k) (q ++ l.header i) (L[k]'(lt_trans hkj hjSep)).2) :
    let st := if i < l.count then 0 else l.sortLeaf
    let s' := semXIR (crTape c π L) (lookMchgDyn st bX pLAddr) s
    ∃ b < L.length,
      rd s'.M rLo = toWord b ∧ rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k) := by
  obtain ⟨j,hj,b,hb,hlo,hfd,hpos,hm⟩ := lookup_present hbX hbX2 hpL hpR hp64 hD hX
    l i hi jSep hjSep s hM hPL hSep hHdr hXs k hkj q he hlen hT
  have hk := lt_trans hkj hjSep
  have hjl := lt_of_le_of_lt hj hk
  obtain ⟨hs,hh,ha⟩ := key_match hD l i hi hjl hk q he hlen hm
  have eq : L[j].1 = L[k].1 := by
    by_contra ne
    apply hu
    rw [← he]
    have lt : j < k := lt_of_le_of_ne hj (by intro h; subst j; exact ne rfl)
    have mem : L[j] ∈ L.take k := by
      have hh' : j < (L.take k).length := by simp; omega
      simpa only [List.getElem_take] using List.getElem_mem hh'
    exact ⟨_,_,mem,ne,hs,hh,ha⟩
  have jk : j = k := by
    have mapped : (L.map Prod.fst)[j]'(by simpa using hjl) = (L.map Prod.fst)[k]'(by simpa using hk) := by simpa using eq
    exact hd.getElem_inj_iff.mp mapped
  exact ⟨b,hb,hlo,hfd,jk ▸ hpos⟩
end Packed674.Layer

end ScopePackedSearch

section ScopePackedHeapAddress

set_option maxRecDepth 5000
namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip

-- crP holds the physical heap index. Shifting removes the low path
-- bits at either of the two leaf depths.
def address (l : Layer) (shift : Nat) (tag : UInt8) : XIR := .blk [
  .const crK (toWord shift), .op .shr rHdr crP crK,
  .const crK (toWord 8), .op .shl rHdr rHdr crK,
  .const crK (toWord (tag.toNat + 256*(l.idx*2^29))), .op .add rHdr rHdr crK]

theorem address_static (l : Layer) (shift : Nat) (tag : UInt8) (t : Nat) :
    WF (l.address shift tag) ∧ NoLoopT (l.address shift tag) ∧
    sizeIR (l.address shift tag) = 11 ∧ cost (l.address shift tag) t = 11 ∧
    hasOut (l.address shift tag) = false ∧
    ∀ z, z ≠ crK → z ≠ rHdr → ¬ Writes (l.address shift tag) z := by
  simp [address,WF,NoLoopT,Prim.dst,crK,rHdr,hasOut,Writes,sizeIR,cost,blkSteps]
  grind

theorem address_sem (l : Layer) (I : Array Word) (s : St) (hs : Inv s.M)
    (p shift : Nat) (hp : p < l.count) (hshift : shift < 64)
    (hreg : rd s.M crP = toWord (l.leaf p)) :
    let i := l.leaf p / 2^shift
    rd (semXIR I (l.address shift (l.nodeTag i)) s).M rHdr =
      hdr5Word (l.nodeTag i) (l.idx * 2^29+i) := by
  have hb := (l.leaf_range p hp).2
  have hc : l.count ≤ 8388608 := by cases l <;> decide
  have hdiv := Nat.div_le_self (l.leaf p) (2^shift)
  have hn := node_range l (l.leaf p / 2^shift) (by omega)
  have h64 : l.leaf p < 2 ^ 64 := by omega
  have h8 : l.leaf p / 2^shift * 2^8 < 2^64 := by omega
  dsimp only
  rw [address,kc_blk_rd (by simp [Prim.dst,crK,rHdr]) I s hs.1]
  change XOp.add.eval (XOp.shl.eval (XOp.shr.eval (rd s.M crP) (toWord shift)) (toWord 8)) (toWord ((l.nodeTag (l.leaf p / 2^shift)).toNat + 256*(l.idx*2^29))) = _
  rw [hreg,shr_toWord h64 hshift,shl_toWord (by decide : 8 < 64) h8,add_toWord]
  unfold hdr5Word toWord
  rw [Nat.mod_eq_of_lt hn]
  apply congrArg (BitVec.ofNat 64)
  omega

end Packed674.Layer

end ScopePackedHeapAddress

section ScopePackedSeek

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle

-- Only the heap position and the sought digest vary between rows
-- of the same depth. The layer, shift, tag and sort class are static.
def seek (l : Layer) (shift : Nat) (tag : UInt8) (st bX pLAddr : Nat) : XIR :=
  .seq (l.address shift tag) (lookMchgDyn st bX pLAddr)

theorem seek_static (l : Layer) (shift : Nat) (tag : UInt8) (st bX pLAddr t : Nat) :
    let a := l.seek shift tag st bX pLAddr
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a = 12 + lookMchgDynSize st ∧ cost a t = 12 + lookMchgDynCost st := by
  obtain ⟨wf,nl,sz,ct,out,_⟩ := address_static l shift tag t
  refine ⟨⟨wf,wf_lookMchgDyn ..⟩,⟨nl,noLoopT_lookMchgDyn ..⟩,?_⟩
  simp only [seek,hasOut,out,hasOut_lookMchgDyn,Bool.or_self,sizeIR,sz,sizeIR_lookMchgDyn,
    cost,ct,cost_lookMchgDyn]
  refine ⟨trivial,?_,?_⟩ <;> omega

theorem seek_exact {bX pL pLAddr : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (l : Layer) (i : Nat) (hi : i < 2*l.count) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : rd s.M pLAddr = toWord pL)
    (hSep : rd s.M crSep = toWord (posE4 pL L jSep))
    (p shift : Nat) (hp : p < l.count) (hshift : shift < 64)
    (hreg : rd s.M crP = toWord (l.leaf p)) (hid : l.leaf p / 2^shift = i)
    (tag : UInt8) (htag : tag = l.nodeTag i)
    (st : Nat) (hst : st = if i < l.count then 0 else l.sortLeaf)
    (hXs : ∀ a < L.length, rd s.M (bX+a) = Xi a)
    (k : Nat) (hkj : k < jSep) (q : ByteArray)
    (he : (L[k]'(lt_trans hkj hjSep)).1 = q ++ l.header i)
    (hlen : q.size = if i < l.count then 64 else l.payloadSize)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] =
      lanes (trimMchg (l.width i) (L[k]'(lt_trans hkj hjSep)).2))
    (hd : (L.map Prod.fst).Nodup)
    (hu : ¬ l.Competing i (L.take k) (q ++ l.header i) (L[k]'(lt_trans hkj hjSep)).2) :
    let s' := semXIR (crTape c π L) (l.seek shift tag st bX pLAddr) s
    ∃ b < L.length,
      rd s'.M rLo = toWord b ∧ rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k) := by
  subst st tag
  let I := crTape c π L
  let a := l.address shift (l.nodeTag i)
  have wf := (address_static l shift (l.nodeTag i) 0).1
  have lo : Lo a := by simp +decide [a,address,Lo,Prim.dst,crK,rHdr,regs]
  have high := hframe I a s lo
  have fr : ∀ r ∈ [crSep,rQ0,rQ1,rQ2,rQ3], rd (semXIR I a s).M r = rd s.M r := by
    intro r hr
    apply frame I a s wf hM
    · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z < regs) r hr
    · apply (address_static l shift (l.nodeTag i) 0).2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ crK) r hr
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ rHdr) r hr
  have hh := address_sem l I s hM p shift hp hshift hreg
  dsimp only at hh
  rw [hid] at hh
  simp only [seek,semXIR_seq]
  apply lookup_exact hbX hbX2 hpL hpR hp64 hD hX l i hi jSep hjSep
    (semXIR I a s) (inv_sem I wf hM) ((high pLAddr hpR).trans hPL)
    ((fr crSep (by simp)).trans hSep) hh (fun x hx =>
      (high (bX+x) (by omega)).trans (hXs x hx)) k hkj q he hlen _ hd hu
  rw [fr rQ0 (by simp),fr rQ1 (by simp),fr rQ2 (by simp),fr rQ3 (by simp)]
  exact hT
end Packed674.Layer

end ScopePackedSeek

section ScopePackedFetch

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 4000

-- A walk uses the same sorted log and cutoff at every depth.
structure Reader (c : Digest) (π : Proof) (L : Log) where
  base : Nat
  slot : Nat
  start : Nat
  cutoff : Nat
  index : Nat → Word
  hb : regs ≤ base
  hb' : base ≤ 2^60
  hs : regs ≤ slot
  hs' : slot < 2^64
  hp : start ≤ 2^60
  hc : cutoff < L.length
  dom : RdDom start c π L
  sorted : SortedT4 start (crTape c π L) L index
  unique : (L.map Prod.fst).Nodup

variable {c : Digest} {π : Proof} {L : Log}

structure Ready (r : Reader c π L) (pos : Nat) (s : St) : Prop where
  inv : Inv s.M
  ptr : rd s.M r.slot = toWord r.start
  sep : rd s.M crSep = toWord (posE4 r.start L r.cutoff)
  ix : ∀ a < L.length, rd s.M (r.base+a) = r.index a
  position : rd s.M crP = toWord pos
  ok : rd s.M crOk = 1

def target (s : St) : List Word := [rd s.M rQ0,rd s.M rQ1,rd s.M rQ2,rd s.M rQ3]

def fetch (l : Layer) (shift : Nat) (tag : UInt8) (st b slot : Nat) : XIR :=
  .seq (l.seek shift tag st b slot) (.ite rFd (crGet b) (.blk [.const crOk 0]))

theorem fetch_static (l : Layer) (shift : Nat) (tag : UInt8) (st b slot t : Nat) :
    let a := l.fetch shift tag st b slot
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a = 22 + lookMchgDynSize st ∧ cost a t = 21 + lookMchgDynCost st := by
  obtain ⟨wf,nl,out,sz,ct⟩ := seek_static l shift tag st b slot t
  have lo : LoK (l.seek shift tag st b slot) :=
    ⟨by simp +decide [address,LoK,Prim.dst,crK,rHdr,regs],loK_lookMchgDyn ..⟩
  refine ⟨⟨wf,cr_wf_get,by simp +decide [WF]⟩,⟨lo,?_⟩,⟨nl,?_⟩,?_⟩
  · simp +decide [crGet,LoK,Prim.dst,regs,crK,crAd,crX,crQn]
  · simp [crGet,NoLoopT]
  · simp [fetch,hasOut,out,sizeIR,cost,sz,ct,crGet,blkSteps]
    omega

theorem fetch_exact (l : Layer) (r : Reader c π L) (s : St) (p shift i : Nat)
    (hp : p < l.count) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (h : Ready r (l.leaf p) s) (tag : UInt8) (htag : tag = l.nodeTag i)
    (st : Nat) (hst : st = if i < l.count then 0 else l.sortLeaf)
    (k : Nat) (hk : k < r.cutoff) (q : ByteArray)
    (he : (L[k]'(lt_trans hk r.hc)).1 = q ++ l.header i)
    (hlen : q.size = if i < l.count then 64 else l.payloadSize)
    (ht : target s = lanes (trimMchg (l.width i) (L[k]'(lt_trans hk r.hc)).2))
    (hu : ¬ l.Competing i (L.take k) (q ++ l.header i) (L[k]'(lt_trans hk r.hc)).2) :
    let t := semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s
    Ready r (l.leaf p) t ∧ rd t.M crX = toWord (posE4 r.start L k) ∧
      rd t.M crQn = toWord (L[k]'(lt_trans hk r.hc)).1.size := by
  have hi := lt_of_le_of_lt (hid ▸ Nat.div_le_self (l.leaf p) (2^shift) : i ≤ l.leaf p)
    (l.leaf_range p hp).2
  obtain ⟨b,hb,hlo,hfd,hix⟩ := seek_exact r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted
    l i hi r.cutoff r.hc s h.inv h.ptr h.sep p shift hp hshift h.position hid tag htag st hst
    h.ix k hk q he hlen ht r.unique hu
  let I := crTape c π L
  let a := l.seek shift tag st r.base r.slot
  let u := semXIR I a s
  have wf := (seek_static l shift tag st r.base r.slot 0).1
  have lo : LoK a := ⟨by simp +decide [address,LoK,Prim.dst,crK,rHdr,regs],loK_lookMchgDyn ..⟩
  have hm := inv_sem I wf h.inv
  have high := hframeK I a s lo
  have low : ∀ x ∈ [crP,crOk,crSep], rd u.M x = rd s.M x := by
    intro x hx
    apply frame I a s wf h.inv
    · exact (by decide : ∀ x ∈ [crP,crOk,crSep], x < regs) x hx
    · simp only [a,seek,Writes,not_or]
      refine ⟨(address_static l shift tag 0).2.2.2.2.2 x ?_ ?_,nw_lookMchgDyn _ _ _ ?_ ?_ ?_⟩ <;>
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx <;>
        rcases hx with rfl|rfl|rfl <;> decide
  have hk' := lt_trans hk r.hc
  have small := r.dom.small
  have pos := r.dom.posE_lt hk'
  obtain ⟨hx,hn⟩ := cr_get_sem r.hb r.hb' r.hp I u hm (b := b) (x := posE4 r.start L k)
    (by omega) (by omega) hlo (by rw [high _ (r.hb.trans (Nat.le_add_right _ _)),h.ix b hb,hix])
  have hg : LoK (crGet r.base) := by simp +decide [crGet,LoK,Prim.dst,regs,crK,crAd,crX,crQn]
  have high' := hframeK I _ u hg
  have low' : ∀ x ∈ [crP,crOk,crSep], rd (semXIR I (crGet r.base) u).M x = rd s.M x := by
    intro x hx'
    refine Eq.trans (frame I _ u cr_wf_get hm x ?_ ?_) (low x hx')
    · exact (by decide : ∀ x ∈ [crP,crOk,crSep], x < regs) x hx'
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx'
      rcases hx' with rfl|rfl|rfl <;> simp +decide [crGet,Writes,Prim.dst]
  dsimp only
  rw [fetch,semXIR_seq,semXIR_ite,hfd,ite_eq_right (by decide)]
  refine ⟨⟨inv_sem I cr_wf_get hm,?_,(low' crSep (by simp)).trans h.sep,?_,
    (low' crP (by simp)).trans h.position,(low' crOk (by simp)).trans h.ok⟩,hx,hn.trans (cr_tp_len r.dom hk')⟩
  · exact (high' _ r.hs).trans ((high _ r.hs).trans h.ptr)
  · intro j hj
    have hj' := r.hb.trans (Nat.le_add_right r.base j)
    exact (high' _ hj').trans ((high _ hj').trans (h.ix j hj))

end Packed674.Layer

end ScopePackedFetch
