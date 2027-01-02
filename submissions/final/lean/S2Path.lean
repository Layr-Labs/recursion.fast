import S2Index
import S2Replay
import S2RowFold
import S2Decoder
import PackedBundle0318
import PackedBundle0331
import PackedIndexKeys
import Batteries.Tactic.OpenPrivate

open private Packed674.S2.Bip2L.mchgMaskRegPs_sem from S2Index
open private Packed674.S2.Bip2L.lookPre4Dyn_eq from S2Index
open private Packed674.S2.Bip2L.bsLoopMchg from S2Index
open private Packed674.S2.Bip2L.foundMchgIR_sem from S2Index
open private Packed674.Layer.mchgHdr5Parts_toQ_append from PackedIndexKeys

/-! ## S2Path: 2-layer `Layer2L` dyadic Merkle lookup, path walk, row copy (`64` words), and batch read.
Uses `S2Index` (`Packed674.S2.Bip2L`: tags `0 -> 69`, `1 -> 501`, `2 -> 517`) with zero `trial_route` branching
since `l.sites = 2 ^ l.depth` (`2^25` for L0, `2^23` for L1). -/

namespace Packed674.S2.Bip2L
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
open Lvm6.Params17BS (mchgBytes mchgWidthCode mchgWidthValid logCapBits)
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 450000

theorem packed_lookup_cases2L {bX pL pLAddr : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Bip2L.SortedT4 pL (crTape c π L) L Xi)
    (st : Nat) (hst : st ≤ 2) (hdr : Word) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hSep : Lvm.X.rd s.M crSep = toWord (posE4 pL L jSep))
    (hHdr : Lvm.X.rd s.M rHdr = hdr)
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (t : Digest)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes t.toList) :
    let I := crTape c π L
    let s' := semXIR I (Bip2L.lookMchgDyn st bX pLAddr) s
    ((∀ k < jSep, Bip2L.keyPrefixT I (toWord (posE4 pL L k)) ≠ toWord st :: hdr :: packBytes t.toList) →
      Lvm.X.rd s'.M rFd = 0) ∧
    (∀ k < jSep,
      Bip2L.keyPrefixT I (toWord (posE4 pL L k)) = toWord st :: hdr :: packBytes t.toList →
      (∀ k' < k, Bip2L.keyPrefixT I (toWord (posE4 pL L k')) ≠ toWord st :: hdr :: packBytes t.toList) →
      ∃ b < L.length, Lvm.X.rd s'.M rLo = toWord b ∧ Lvm.X.rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) := by
  set I := crTape c π L
  set T := packBytes t.toList
  set sep := toWord (posE4 pL L jSep)
  have hend := tape_entries_end4 c π L hD.hs
  have h5 : 5 * L.length ≤ entryOff L L.length := by
    have := length_logEntries L
    rwa [entries_length, ← entryOff_length] at this
  have hn : I.getD pL 0 = toWord L.length := by rw [show I = (extractorInput c π L).toArray from rfl, getD_toArray]; exact tape_getD_posL4 c π L hD.hs
  have hn2 : L.length < 2 ^ 62 := by have := hD.ht; omega
  have hwf0 : WF (lookPre4 pL) := by simp +decide [lookPre4, readAt, WF, Prim.dst, rN, rA, rLo, rLn, rNB]
  have hlo0 : Lo (lookPre4 pL) := by simp +decide [lookPre4, readAt, Lo, Prim.dst, rN, rA, rLo, rLn, rNB, regs]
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
  have heq : semXIR I (Bip2L.lookMchgDyn st bX pLAddr) s =
      semXIR I (Bip2L.foundMchgIR st bX)
        (semXIR I (.loopK rCB rNB 64 (Bip2L.bsBodyMchg st bX))
          (semXIR I (.blk (Bip2L.mchgMaskRegPs rHdr)) (semXIR I (lookPre4 pL) s))) := by
    unfold Bip2L.lookMchgDyn; simp only [semXIR_seq, Packed674.S2.Bip2L.lookPre4Dyn_eq I s hM hpR hp64 hPL]
  generalize semXIR I (lookPre4 pL) s = s0a at hR0 hM0 hH0 heq
  obtain ⟨hR0a, hB0a, hHdr0a, hSep0a⟩ := hR0
  have hwfMk0 : WF (.blk (Bip2L.mchgMaskRegPs rHdr)) := by simp +decide [WF]
  have hloMk0 : Lo (.blk (Bip2L.mchgMaskRegPs rHdr)) := by simp +decide [Lo]
  have hfrMk0 : ∀ q ∈ [rNB, rHdr, crSep] ++ srL,
      Lvm.X.rd (semXIR I (.blk (Bip2L.mchgMaskRegPs rHdr)) s0a).M q = Lvm.X.rd s0a.M q := fun q hq =>
    frame I _ s0a hwfMk0 hM0 q ((by decide : ∀ r ∈ [rNB, rHdr, crSep] ++ srL, r < regs) q hq) (by
      simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [Writes])
  have hMkV0 := Packed674.S2.Bip2L.mchgMaskRegPs_sem I s0a hM0
  rw [hHdr0a] at hMkV0
  obtain ⟨hMk0, hV0⟩ := hMkV0
  have hM0' := inv_sem I hwfMk0 hM0
  have hH0' : ∀ x, regs ≤ x → Lvm.X.rd (semXIR I (.blk (Bip2L.mchgMaskRegPs rHdr)) s0a).M x = Lvm.X.rd s.M x :=
    fun x hx => (hframe I _ s0a hloMk0 x hx).trans (hH0 x hx)
  have hR0 : SRegs (semXIR I (.blk (Bip2L.mchgMaskRegPs rHdr)) s0a).M L.length 0 L.length T :=
    ⟨(hfrMk0 rLo (by simp [srL])).trans hR0a.lo, (hfrMk0 rLn (by simp [srL])).trans hR0a.len,
     (hfrMk0 rN (by simp [srL])).trans hR0a.n, by
       rw [hfrMk0 rQ0 (by simp [srL]), hfrMk0 rQ1 (by simp [srL]),
           hfrMk0 rQ2 (by simp [srL]), hfrMk0 rQ3 (by simp [srL])]; exact hR0a.q⟩
  have hB0 : Lvm.X.rd (semXIR I (.blk (Bip2L.mchgMaskRegPs rHdr)) s0a).M rNB = 64 := (hfrMk0 rNB (by simp)).trans hB0a
  have hHdr0 : Lvm.X.rd (semXIR I (.blk (Bip2L.mchgMaskRegPs rHdr)) s0a).M rHdr = hdr := (hfrMk0 rHdr (by simp)).trans hHdr0a
  have hSep0 : Lvm.X.rd (semXIR I (.blk (Bip2L.mchgMaskRegPs rHdr)) s0a).M crSep = sep := (hfrMk0 crSep (by simp)).trans hSep0a
  generalize semXIR I (.blk (Bip2L.mchgMaskRegPs rHdr)) s0a = s0 at hR0 hB0 hHdr0 hSep0 hMk0 hV0 hM0' hH0' heq
  have eLoop : semXIR I (.loopK rCB rNB 64 (Bip2L.bsBodyMchg st bX)) s0 =
      iterL (semXIR I (Bip2L.bsBodyMchg st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ := by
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
  obtain ⟨l1, l2, lHdr, lSep, lHeap⟩ := Packed674.S2.Bip2L.bsLoopMchg hbX hbX2 I hst (X := Xi) hn2 64
    ⟨entryK rCB rNB 64 s0.M, s0.o⟩ 0 L.length (by exact hME) (by exact hRE)
    ((hE _ (by decide) (by decide)).trans hHdr0) ((hE _ (by decide) (by decide)).trans hSep0)
    ((hE _ (by decide) (by decide)).trans hMk0) ((hE _ (by decide) (by decide)).trans hV0) (by omega)
    (fun a ha => by rw [hHE (bX + a) (by simp only [regs] at hbX ⊢; omega), hXs a ha])
  have hS' : semXIR I (Bip2L.lookMchgDyn st bX pLAddr) s =
      semXIR I (Bip2L.foundMchgIR st bX) (iterL (semXIR I (Bip2L.bsBodyMchg st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩) := by
    rw [heq, eLoop]
  generalize iterL (semXIR I (Bip2L.bsBodyMchg st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ = s1 at l1 l2 lHdr lSep lHeap hS'
  have hle := bsRun_le (p := Bip2L.ltTMchg I Xi st hdr T) (n := L.length) 64 0 L.length (by omega)
  have hbl : (bsRun (Bip2L.ltTMchg I Xi st hdr T) 64 (0, L.length)).1 ≤ L.length := le_trans (Nat.le_add_right _ _) hle
  obtain ⟨hf1, hf2, _⟩ := Packed674.S2.Bip2L.foundMchgIR_sem hbX hbX2 I s1 l1 hst l2 lHdr lSep hbl hn2
  have hKeySplit : ∀ a1 a2, a1 < a2 → a2 < L.length →
      lexW (Bip2L.keyPrefixT I (Xi a1)) (Bip2L.keyPrefixT I (Xi a2)) = true ∨
      (Bip2L.keyPrefixT I (Xi a1) = Bip2L.keyPrefixT I (Xi a2) ∧ Xi a1 < Xi a2) := fun a1 a2 hab hb2 => by
    have := hX.srt a1 a2 hab hb2
    rw [Bip2L.keyLtT, Bip2L.keyWT, Bip2L.keyWT,
      lexW_append (Bip2L.keyPrefixT I (Xi a1)) (Bip2L.keyPrefixT I (Xi a2)) (by simp)] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hmono : ∀ a1 a2, a1 < a2 → a2 < L.length →
      Bip2L.ltTMchg I Xi st hdr T a2 = true → Bip2L.ltTMchg I Xi st hdr T a1 = true := fun a1 a2 hab hb2 h => by
    rcases hKeySplit a1 a2 hab hb2 with h' | ⟨h', -⟩
    · exact lexW_trans _ _ _ h' h
    · simpa [Bip2L.ltTMchg, h'] using h
  obtain ⟨_, hlo, hhi⟩ := bsRun_spec (show L.length < 2 ^ 64 by omega) hmono
  generalize (bsRun (Bip2L.ltTMchg I Xi st hdr T) 64 (0, L.length)).1 = b at hbl hf1 hf2 hlo hhi
  clear hle l2 eLoop heq
  have hMemEq : Lvm.X.rd s1.M (bX + b) = Lvm.X.rd s.M (bX + b) :=
    (lHeap _ (by simp only [regs] at hbX ⊢; omega)).trans (hHE _ (by simp only [regs] at hbX ⊢; omega))
  constructor
  · intro absent
    rw [hS', hf1]
    by_cases inRange : b < L.length
    · obtain ⟨k, hk, hpos⟩ := hX.cov b inRange
      rw [hMemEq, hXs b inRange, hpos]
      by_cases early : k < jSep
      · simp only [bW, decide_eq_false (absent k early), Bool.and_false, Bool.false_and]
        rfl
      · have ge : ¬ toWord (posE4 pL L k) < sep := by
          rw [BitVec.lt_def, toNat_toWord (posE_lt4 c π L hD.hs hD.ht hk),
            toNat_toWord (posE_lt4 c π L hD.hs hD.ht hjSep)]
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt early) with rfl | lt
          · exact lt_irrefl _
          have := entryOff_lt L lt hk.le
          unfold posE4; omega
        simp [bW, ge]
    · simp [bW, inRange]
  intro k hkj hpred hfirst
  have hkl := lt_trans hkj hjSep
  have found : b < L.length ∧ Xi b = toWord (posE4 pL L k) := by
    obtain ⟨a0, ha0, e0⟩ := hX.all k hkl
    have hP0 : Bip2L.keyPrefixT I (Xi a0) = toWord st :: hdr :: T := by rw [e0]; exact hpred
    have hf0 : Bip2L.ltTMchg I Xi st hdr T a0 = false := by simp [Bip2L.ltTMchg, hP0, lexW_irrefl]
    have ht0 : ∀ a < a0, Bip2L.ltTMchg I Xi st hdr T a = true := fun a ha => by
      rcases hKeySplit a a0 ha ha0 with h' | ⟨h', hlt⟩
      · simpa [Bip2L.ltTMchg, hP0] using h'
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
  obtain ⟨hblt, hXb⟩ := found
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

theorem packed_lookup_first2L {bX pL pLAddr : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Bip2L.SortedT4 pL (crTape c π L) L Xi)
    (st : Nat) (hst : st ≤ 2) (hdr : Word) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hSep : Lvm.X.rd s.M crSep = toWord (posE4 pL L jSep))
    (hHdr : Lvm.X.rd s.M rHdr = hdr)
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (t : Digest)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes t.toList)
    (k : Nat) (hkj : k < jSep)
    (hpred : Bip2L.keyPrefixT (crTape c π L) (toWord (posE4 pL L k)) = toWord st :: hdr :: packBytes t.toList)
    (hfirst : ∀ k' < k, Bip2L.keyPrefixT (crTape c π L) (toWord (posE4 pL L k')) ≠
      toWord st :: hdr :: packBytes t.toList) :
    let s' := semXIR (crTape c π L) (Bip2L.lookMchgDyn st bX pLAddr) s
    (∃ b < L.length,
      Lvm.X.rd s'.M rLo = toWord b ∧ Lvm.X.rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (∀ x, regs ≤ x → Lvm.X.rd s'.M x = Lvm.X.rd s.M x) ∧
    Inv s'.M ∧
    (∀ r, 117 ≤ r → r < regs → r ≠ rHa → r ≠ rMkM → Lvm.X.rd s'.M r = Lvm.X.rd s.M r) := by
  let I := crTape c π L
  refine ⟨?_,
    fun x hx => hframeK I (Bip2L.lookMchgDyn st bX pLAddr) s (Bip2L.loK_lookMchgDyn st bX pLAddr) x hx,
    inv_sem I (Bip2L.wf_lookMchgDyn st bX pLAddr) hM,
    fun r hr1 hr2 hne1 hne2 =>
      frame I (Bip2L.lookMchgDyn st bX pLAddr) s (Bip2L.wf_lookMchgDyn st bX pLAddr) hM r hr2
        (Bip2L.nw_lookMchgDyn st bX pLAddr hr1 hne1 hne2)⟩
  exact (packed_lookup_cases2L hbX hbX2 hpL hpR hp64 hD hX st hst hdr jSep hjSep s hM hPL
    hSep hHdr hXs t hT).2 k hkj hpred hfirst

end Packed674.S2.Bip2L

namespace Packed674.S2.Path2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
open Lvm6 Lvm6.Balanced
open Lvm6.Balanced.Rows (cursor)
open Lvm.FS (Bytes toQ)
open Packed674.S2 Packed674.S2.RowFold2L Packed674.S2.Decoder2L Packed674.S2.Replay2L
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000

def sortLeaf2L : Layer2L → Nat | .first => 1 | .last => 2

def trialTag2L (l : Layer2L) (i : Nat) : UInt8 :=
  ((if i ≥ l.sites then 160 else 128) + mchgDropBits (l.width i)).toUInt8

def address2L (l : Layer2L) (shift : Nat) (tag : UInt8) : XIR :=
  .blk [
    .const crK (toWord shift),
    .op .shr rHdr crP crK,
    .const crK (toWord 8),
    .op .shl rHdr rHdr crK,
    .const crK (toWord (tag.toNat + 256 * (l.idx * 2^29))),
    .op .add rHdr rHdr crK]

def seek2L (l : Layer2L) (shift : Nat) (tag : UInt8) (st b slot : Nat) : XIR :=
  .seq (address2L l shift tag) (Bip2L.lookMchgDyn st b slot)

def fetch2L (l : Layer2L) (shift : Nat) (tag : UInt8) (st b slot : Nat) : XIR :=
  .seq (seek2L l shift tag st b slot) (.ite rFd (crGet b) (.blk [.const crOk 0]))

def walk2L (l : Layer2L) (b slot : Nat) : Nat → Nat → XIR
  | _, 0 => .blk []
  | shift, d + 1 => .seq (walk2L l b slot (shift + 1) d)
      (.seq (fetch2L l (shift + 1) (trialTag2L l (2 ^ d)) 0 b slot) (Layer.half shift))

def path2L (l : Layer2L) (b slot depth : Nat) : XIR :=
  .seq (walk2L l b slot 0 depth)
    (fetch2L l 0 (trialTag2L l (max l.sites (2 ^ depth))) (sortLeaf2L l) b slot)

def copyRow2L (l : Layer2L) : XIR :=
  .seq (.blk [.const crQe (toWord l.payloadSize)]) (crCopyG 0 64)

def readRow2L (l : Layer2L) (b slot depth : Nat) : XIR :=
  .seq (path2L l b slot depth) (.ite crOk (copyRow2L l) (.blk []))

def leafOffset2L (k : Nat) : XIR :=
  .blk [.const crK (toWord k), .op .add crP crK cursor]

/-- Heap-tree preparation matching 3ee65a79 `PrivatePipeline.trial_prepare`. -/
def prepare2L (l : Layer2L) : XIR :=
  .seq (.blk [.const crOk 1, .const crK (toWord l.deep), .op .ltu crB cursor crK])
    (.ite crB (leafOffset2L (2 ^ l.depth)) (leafOffset2L (l.sites - l.deep)))

def leafRoute2L (l : Layer2L) (body : Nat → XIR) : XIR :=
  .seq (prepare2L l) (.ite crB (body l.depth) (body (l.depth - 1)))

def routedRead2L (l : Layer2L) (b slot : Nat) : XIR :=
  leafRoute2L l (readRow2L l b slot)

def batchStart2L (k : Fin 2) : XIR := .blk [
  .const crWA (toWord sampleBase2L),
  .const 197 (toWord Rows.positions),
  .const 198 (toWord (quota2L k))]

def batch2L (k : Fin 2) (b slot : Nat) : XIR :=
  .seq (batchStart2L k) (.loopK 196 198 (toWord (quota2L k))
    (.seq Layer.loadCursor (routedRead2L (tree2L k) b slot)))

/-! ### Static bounds -/

theorem address2L_static (l : Layer2L) (shift : Nat) (tag : UInt8) (t : Nat) :
    WF (address2L l shift tag) ∧ LoK (address2L l shift tag) ∧ NoLoopT (address2L l shift tag) ∧
    hasOut (address2L l shift tag) = false ∧ sizeIR (address2L l shift tag) = 11 ∧
    cost (address2L l shift tag) t = 11 ∧
    ∀ x, x ≠ crK → x ≠ rHdr → ¬ Writes (address2L l shift tag) x := by
  refine ⟨by simp +decide [address2L, WF, Prim.dst, crK, rHdr],
    by simp +decide [address2L, LoK, Prim.dst, crK, rHdr, regs],
    by simp [address2L, NoLoopT], by simp [address2L, hasOut],
    by simp [address2L, sizeIR, blkSteps], by simp [address2L, cost, blkSteps], ?_⟩
  intro x h1 h2
  simp [address2L, Writes, Prim.dst, h1.symm, h2.symm]

theorem seek2L_static (l : Layer2L) (shift : Nat) (tag : UInt8) (st b slot t : Nat) :
    WF (seek2L l shift tag st b slot) ∧ LoK (seek2L l shift tag st b slot) ∧
    NoLoopT (seek2L l shift tag st b slot) ∧ hasOut (seek2L l shift tag st b slot) = false ∧
    sizeIR (seek2L l shift tag st b slot) = 12 + Bip2L.lookMchgDynSize st ∧
    cost (seek2L l shift tag st b slot) t = 12 + Bip2L.lookMchgDynCost st := by
  obtain ⟨wf, lo, nl, ho, sz, ct, _⟩ := address2L_static l shift tag t
  refine ⟨⟨wf, Bip2L.wf_lookMchgDyn ..⟩, ⟨lo, Bip2L.loK_lookMchgDyn ..⟩,
    ⟨nl, Bip2L.noLoopT_lookMchgDyn ..⟩, ?_, ?_, ?_⟩
  · simp [seek2L, hasOut, ho, Bip2L.hasOut_lookMchgDyn]
  · simp [seek2L, sizeIR, sz, Bip2L.sizeIR_lookMchgDyn]; omega
  · simp [seek2L, cost, ct, Bip2L.cost_lookMchgDyn]; omega

theorem fetch2L_static (l : Layer2L) (shift : Nat) (tag : UInt8) (st b slot t : Nat) :
    let a := fetch2L l shift tag st b slot
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a = 22 + Bip2L.lookMchgDynSize st ∧ cost a t = 21 + Bip2L.lookMchgDynCost st := by
  obtain ⟨wf, lo, nl, ho, sz, ct⟩ := seek2L_static l shift tag st b slot t
  refine ⟨⟨wf, cr_wf_get, by simp +decide [WF]⟩, ⟨lo, ?_⟩, ⟨nl, ?_⟩, ?_⟩
  · simp +decide [crGet, LoK, Prim.dst, regs, crK, crAd, crX, crQn]
  · simp [crGet, NoLoopT]
  · simp [fetch2L, hasOut, ho, sizeIR, cost, sz, ct, crGet, blkSteps]
    omega

theorem fetch2L_nw (l : Layer2L) (shift : Nat) (tag : UInt8) (st b slot z : Nat)
    (hz : 186 ≤ z) : ¬ Writes (fetch2L l shift tag st b slot) z := by
  have h1 := (address2L_static l shift tag 0).2.2.2.2.2.2 z (by unfold crK; omega) (by unfold rHdr; omega)
  have h2 := Bip2L.nw_lookMchgDyn st b slot (r := z) (by omega) (by unfold Bip2L.rHa; omega) (by unfold Bip2L.rMkM; omega)
  simp [fetch2L, seek2L, crGet, Writes, Prim.dst, h1, h2, crK, crAd, crX, crQn, crOk]
  omega

theorem fetch2L_wa (l : Layer2L) (shift : Nat) (tag : UInt8) (st b slot : Nat) :
    ¬ Writes (fetch2L l shift tag st b slot) crWA := by
  have h1 := (address2L_static l shift tag 0).2.2.2.2.2.2 crWA (by decide) (by decide)
  have h2 := Bip2L.nw_lookMchgDyn st b slot (r := crWA) (by decide) (by decide) (by decide)
  simp only [fetch2L, seek2L, Writes, not_or]
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩ <;> simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crOk, crWA]

theorem walk2L_static (l : Layer2L) (b slot shift d t : Nat) :
    let a := walk2L l b slot shift d
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧ ¬ Writes a crWA ∧
    (∀ z, 186 ≤ z → ¬ Writes a z) ∧
    sizeIR a ≤ 1 + d * 434 ∧ cost a t ≤ 1 + d * 7675 := by
  induction d generalizing shift with
  | zero => simp [walk2L, WF, LoK, NoLoopT, hasOut, Writes, sizeIR, cost, blkSteps]
  | succ d ih =>
    obtain ⟨w1, l1, n1, o1, f1, z1, s1, c1⟩ := ih (shift + 1)
    obtain ⟨w2, l2, n2, o2, s2, c2⟩ := fetch2L_static l (shift + 1) (trialTag2L l (2 ^ d)) 0 b slot t
    obtain ⟨w3, l3, n3, o3, s3, c3, f3⟩ := Layer.half_static shift t
    have hz3 : ∀ z, 186 ≤ z → ¬ Writes (Layer.half shift) z := by
      intro z hz
      simp [Layer.half, crChildPs, crLd4, Writes, Prim.dst, crHc, crK, crB, crAd, crTA, rQ0, rQ1, rQ2, rQ3]
      omega
    dsimp only
    rw [walk2L]
    refine ⟨⟨w1, w2, w3⟩, ⟨l1, l2, l3⟩, ⟨n1, n2, n3⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hasOut, o1, o2, o3, Bool.or_self]
    · exact not_or.mpr ⟨f1, not_or.mpr ⟨fetch2L_wa _ _ _ _ _ _, f3 _ (by simp)⟩⟩
    · intro z hz
      exact not_or.mpr ⟨z1 z hz, not_or.mpr ⟨fetch2L_nw _ _ _ _ _ _ z hz, hz3 z hz⟩⟩
    · rw [sizeIR, sizeIR, s2, show Bip2L.lookMchgDynSize 0 = 368 by decide]
      omega
    · rw [cost, cost, c2, show Bip2L.lookMchgDynCost 0 = 7610 by decide]
      omega

theorem path2L_static (l : Layer2L) (b slot d t : Nat) :
    let a := path2L l b slot d
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧ ¬ Writes a crWA ∧
    (∀ z, 186 ≤ z → ¬ Writes a z) ∧
    sizeIR a ≤ 402 + d * 434 ∧ cost a t ≤ 7635 + d * 7675 := by
  obtain ⟨w1, l1, n1, o1, f1, z1, s1, c1⟩ := walk2L_static l b slot 0 d t
  obtain ⟨w2, l2, n2, o2, s2, c2⟩ := fetch2L_static l 0 (trialTag2L l (max l.sites (2 ^ d))) (sortLeaf2L l) b slot t
  refine ⟨⟨w1, w2⟩, ⟨l1, l2⟩, ⟨n1, n2⟩, ?_, not_or.mpr ⟨f1, fetch2L_wa _ _ _ _ _ _⟩, ?_, ?_, ?_⟩
  · simp only [path2L, hasOut, o1, o2, Bool.or_self]
  · intro z hz; exact not_or.mpr ⟨z1 z hz, fetch2L_nw _ _ _ _ _ _ z hz⟩
  · rw [path2L, sizeIR, s2]
    have : Bip2L.lookMchgDynSize (sortLeaf2L l) ≤ 378 := by cases l <;> decide
    omega
  · rw [path2L, cost, c2, show Bip2L.lookMchgDynCost (sortLeaf2L l) = 7610 by cases l <;> decide]
    omega

theorem copyRow2L_static (l : Layer2L) (t : Nat) :
    WF (copyRow2L l) ∧ NoLoopT (copyRow2L l) ∧ hasOut (copyRow2L l) = false ∧
    sizeIR (copyRow2L l) ≤ 80 ∧ cost (copyRow2L l) t ≤ 2048 ∧
    ∀ z, 186 ≤ z → ¬ Writes (copyRow2L l) z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases l <;> simp +decide [Layer2L.payloadSize, copyRow2L, crCopyG, crZeroG, crZeroBody, crCopyBody,
      WF, Writes, Prim.dst, crQe, crCw, crNw, crWA, crV, crK, crMk, cr8, crTA, cTmp, regs]
  · cases l <;> simp [copyRow2L, crCopyG, crZeroG, crZeroBody, crCopyBody, NoLoopT]
  · cases l <;> simp [copyRow2L, crCopyG, crZeroG, crZeroBody, crCopyBody, hasOut]
  · cases l <;> simp +decide [Layer2L.payloadSize, copyRow2L, crCopyG, crZeroG, crZeroBody, crCopyBody, sizeIR, blkSteps]
  · cases l <;> simp +decide [Layer2L.payloadSize, copyRow2L, crCopyG, crZeroG, crZeroBody, crCopyBody, cost, blkSteps]
  · intro z hz
    simp [copyRow2L, crCopyG, crZeroG, crZeroBody, crCopyBody, Writes, Prim.dst,
      crQe, crCw, crNw, crV, crK, crMk, cr8, crWA, crTA, cTmp]
    omega

theorem readRow2L_static (l : Layer2L) (b slot d t : Nat) :
    let a := readRow2L l b slot d
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a ≤ 485 + d * 434 ∧ cost a t ≤ 9685 + d * 7675 ∧
    ∀ z, 186 ≤ z → ¬ Writes a z := by
  obtain ⟨w1, _, n1, o1, _, z1, s1, c1⟩ := path2L_static l b slot d t
  obtain ⟨w2, n2, o2, s2, c2, z2⟩ := copyRow2L_static l t
  refine ⟨⟨w1, w2, by simp [WF]⟩, ⟨n1, n2, trivial⟩, ?_, ?_, ?_, ?_⟩
  · simp [readRow2L, hasOut, o1, o2]
  · simp only [readRow2L, sizeIR, blkSteps, List.length_nil, ite_true]; omega
  · simp only [readRow2L, cost, blkSteps, List.length_nil, ite_true]; omega
  · intro z hz; simp [readRow2L, Writes, z1 z hz, z2 z hz]

theorem prepare2L_static (l : Layer2L) (t : Nat) :
    WF (prepare2L l) ∧ LoK (prepare2L l) ∧ NoLoopT (prepare2L l) ∧ hasOut (prepare2L l) = false ∧
    sizeIR (prepare2L l) = 13 ∧ cost (prepare2L l) t = 10 ∧
    ∀ x, x ≠ crP → x ≠ crOk → x ≠ crK → x ≠ crB → ¬ Writes (prepare2L l) x := by
  refine ⟨by simp +decide [prepare2L, leafOffset2L, WF, Prim.dst, crOk, crK, crB, crP],
    by simp +decide [prepare2L, leafOffset2L, LoK, Prim.dst, crOk, crK, crB, crP, regs],
    by simp [prepare2L, leafOffset2L, NoLoopT], by simp [prepare2L, leafOffset2L, hasOut],
    by simp [prepare2L, leafOffset2L, sizeIR, blkSteps], by simp [prepare2L, leafOffset2L, cost, blkSteps], ?_⟩
  intro x h1 h2 h3 h4
  simp [prepare2L, leafOffset2L, Writes, Prim.dst, h1.symm, h2.symm, h3.symm, h4.symm]

theorem routedRead2L_static (l : Layer2L) (b slot t : Nat) :
    let a := routedRead2L l b slot
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a ≤ 22300 ∧ cost a t ≤ 201600 ∧
    ∀ z, 186 ≤ z → ¬ Writes a z := by
  obtain ⟨wp, _, np, op, sp, cp, fp⟩ := prepare2L_static l t
  obtain ⟨wr1, nr1, or1, sr1, cr1, fr1⟩ := readRow2L_static l b slot l.depth t
  obtain ⟨wr2, nr2, or2, sr2, cr2, fr2⟩ := readRow2L_static l b slot (l.depth - 1) t
  have hd : l.depth ≤ 25 := by cases l <;> decide
  refine ⟨⟨wp, wr1, wr2⟩, ⟨np, nr1, nr2⟩, ?_, ?_, ?_, ?_⟩
  · simp [routedRead2L, leafRoute2L, hasOut, op, or1, or2]
  · simp only [routedRead2L, leafRoute2L, sizeIR, sp]; omega
  · simp only [routedRead2L, leafRoute2L, cost, cp]; omega
  · intro z hz
    have h0 := fp z (by unfold crP; omega) (by unfold crOk; omega) (by unfold crK; omega) (by unfold crB; omega)
    simp [routedRead2L, leafRoute2L, Writes, h0, fr1 z hz, fr2 z hz]

theorem batch2L_static (k : Fin 2) (b slot t : Nat) :
    let a := batch2L k b slot
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧ sizeIR a ≤ 22330 ∧
      cost a t ≤ 14 + quota2L k * 201625 := by
  obtain ⟨wf, nl, ho, sz, ct, nw⟩ := routedRead2L_static (tree2L k) b slot t
  obtain ⟨wr, _, nr, hr, fr⟩ := Layer.recall_static
  have hn := nw 196 (by decide)
  have hc := fr 196 (.inr (by decide))
  have hk : quota2L k < 2^64 := by have := (quota2L_bound k).1; omega
  simp [batch2L, batchStart2L, WF, NoLoopT, hasOut, Writes, wf, nl, ho, wr, nr, hr, hn, hc, crWA,
    Prim.dst, regs, sizeIR, cost, blkSteps, toNat_toWord hk]
  have hs : sizeIR Layer.loadCursor = 11 := by decide
  have ht : cost Layer.loadCursor t = 11 := by simp [Layer.loadCursor, cost, blkSteps]
  refine ⟨?_, ?_, ?_⟩
  · decide
  · omega
  · rw [← Nat.add_assoc]
    exact Nat.add_lt_add_of_lt_of_le (by decide : 13 < 14) (Nat.mul_le_mul_left _ (by omega))

/-! ### Semantic structures & lookup / walk / path / copy / batch proofs -/

structure Reader2L (c : Digest) (π : Proof) (L : Log) where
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
  sorted : Bip2L.SortedT4 start (crTape c π L) L index
  unique : (L.map Prod.fst).Nodup

variable {c : Digest} {π : Proof} {L : Log}

structure Ready2L (r : Reader2L c π L) (pos : Nat) (s : St) : Prop where
  inv : Inv s.M
  ptr : rd s.M r.slot = toWord r.start
  sep : rd s.M crSep = toWord (posE4 r.start L r.cutoff)
  ix : ∀ a < L.length, rd s.M (r.base + a) = r.index a
  position : rd s.M crP = toWord pos
  ok : rd s.M crOk = 1

structure Primed2L (r : Reader2L c π L) (root : Digest) (p : Nat) (s : St) : Prop where
  inv : Inv s.M
  ptr : rd s.M r.slot = toWord r.start
  sep : rd s.M crSep = toWord (posE4 r.start L r.cutoff)
  ix : ∀ a < L.length, rd s.M (r.base + a) = r.index a
  position : rd s.M cursor = toWord p
  rootWords : Layer.target s = lanes root

theorem node_range2L (l : Layer2L) (i : Nat) (hi : i < 2 * l.sites) :
    l.idx * 2^29 + i < 2^32 := by
  cases l <;> simp [Layer2L.idx, Layer2L.sites] at * <;> omega

theorem index_parts2L (l : Layer2L) (i : Nat) (hi : i < 2 * l.sites) (prefixBytes : ByteArray) :
    mchgHdr5Parts (prefixBytes ++ l.header i) = some (trialTag2L l i, l.idx * 2^29 + i) := by
  have eq : prefixBytes ++ l.header i =
      toQ (prefixBytes.data.toList ++ hdr5Bytes (trialTag2L l i) (l.idx * 2^29 + i)) := by
    apply ByteArray.ext
    simp [Layer2L.header, trialTag2L, toQ]
  rw [eq]
  exact Packed674.Layer.mchgHdr5Parts_toQ_append _ _ _ (node_range2L l i hi)

theorem index_keys2L (l : Layer2L) (i : Nat) (hi : i < 2 * l.sites) (q : ByteArray) :
    mchgHdr5OfQuery (q ++ l.header i) = hdr5Word (trialTag2L l i) (l.idx * 2^29 + i) ∧
    mchgWidthOfQuery (q ++ l.header i) = l.width i := by
  delta mchgWidthOfQuery
  rw [mchgHdr5OfQuery, index_parts2L l i hi]
  refine ⟨rfl, ?_⟩
  have hw := l.width_ok i
  dsimp only
  unfold trialTag2L
  generalize l.width i = w at hw ⊢
  rcases hw with ⟨lo, hi⟩ | rfl | rfl
  · interval_cases w <;> split <;> decide
  · split <;> decide
  · split <;> decide

theorem leaf_depth2L (l : Layer2L) (p : Nat) (hp : p < l.sites) :
    (l.leaf p).log2 = if p < l.deep then l.depth else l.depth - 1 := by
  have hpos := (l.leaf_range p hp).1
  apply (Nat.log2_eq_iff (by cases l <;> simp [Layer2L.sites] at hpos <;> omega)).mpr
  unfold Layer2L.leaf
  split <;> cases l <;> simp [Layer2L.deep, Layer2L.sites, Layer2L.depth] at * <;> omega

theorem tape_answer2L {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : Nat} (hk : k < L.length)
    (l : Layer2L) (i : Nat)
    (hHdr : Bip2L.mchgHdrKey (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      hdr5Word (trialTag2L l i) (l.idx * 2^29 + i)) :
    Bip2L.ansWMchg (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      lanes (trimMchg (l.width i) L[k].2) := by
  have hw := l.width_ok i
  have good : l.width i < 23 ∨ l.width i = 31 ∨ l.width i = 32 := by omega
  have low : (hdr5Word (trialTag2L l i) (l.idx * 2^29 + i)).toNat % 256 = (trialTag2L l i).toNat := by
    unfold hdr5Word
    have := UInt8.toNat_lt (trialTag2L l i)
    have hlt : (trialTag2L l i).toNat + 256 * ((l.idx * 2^29 + i) % 2^32) < 2^64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have mask : Bip2L.mchgMask64Byte ((trialTag2L l i).toNat) =
      (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) <<< mchgDropBits (l.width i) := by
    unfold trialTag2L
    generalize l.width i = w at hw ⊢
    rcases hw with ⟨lo, hi⟩ | rfl | rfl
    · interval_cases w <;> split <;> decide
    · split <;> decide
    · split <;> decide
  have early (b : Nat) (v : Word) :
      wordLabelMchg2 (l.width i) v = v &&& Bip2L.mchgMask2_64 b := by
    rw [wordLabelMchg2, ite_eq_right (by omega)]
    have same : Bip2L.mchgMask2_64 b = BitVec.allOnes 64 := by
      unfold Bip2L.mchgMask2_64
      split <;> decide
    rw [same, BitVec.and_allOnes]
  unfold Bip2L.ansWMchg
  rw [hHdr, ansW_entry4 c π L hs hq ht hk, ← lanesLabelMchg_1bit_digest good]
  unfold lanesLabelMchg Bip2L.mchgMask2Word Bip2L.mchgMaskWord
  rw [low, mask, wordLabelMchg_1bit_eq_mask good, ← early]
  rfl

theorem tape_keys2L {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : Nat} (hk : k < L.length)
    (l : Layer2L) (i : Nat) (hi : i < 2 * l.sites) (q : ByteArray)
    (he : L[k].1 = q ++ l.header i) (hlen : q.size = if i < l.sites then 64 else l.payloadSize) :
    Bip2L.sortTagW ((extractorInput c π L).toArray.getD (toWord (posE4 pL L k)).toNat 0) =
      toWord (if i < l.sites then 0 else sortLeaf2L l) ∧
    Bip2L.mchgHdrKey (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      hdr5Word (trialTag2L l i) (l.idx * 2^29 + i) ∧
    Bip2L.ansWMchg (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      lanes (trimMchg (l.width i) L[k].2) := by
  have sz : (l.header i).size = 5 := by simp [Layer2L.header, ByteArray.size]
  have hsz : L[k].1.size = (if i < l.sites then 64 else l.payloadSize) + 5 := by
    rw [he, ByteArray.size_append, hlen, sz]
  have hlen' : L[k].1.size = 69 ∨ L[k].1.size = 501 ∨ L[k].1.size = 517 := by
    rw [hsz]; split <;> cases l <;> decide
  have hHdr := Bip2L.mchgHdrKey_entry4 c π L hs hq ht hk
  rw [ite_eq_left hlen', he, (index_keys2L l i hi q).1] at hHdr
  refine ⟨?_, hHdr, ?_⟩
  · rw [Bip2L.tagW_entry4 c π L hs hq ht hk, hsz]; split <;> cases l <;> rfl
  exact tape_answer2L c π L hs hq ht hk l i hHdr

theorem lookup_present2L {bX pL pLAddr : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : Bip2L.SortedT4 pL (crTape c π L) L Xi)
    (l : Layer2L) (i : Nat) (hi : i < 2 * l.sites) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : rd s.M pLAddr = toWord pL)
    (hSep : rd s.M crSep = toWord (posE4 pL L jSep))
    (hHdr : rd s.M rHdr = hdr5Word (trialTag2L l i) (l.idx * 2^29 + i))
    (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a)
    (k : Nat) (hkj : k < jSep) (q : ByteArray)
    (he : (L[k]'(lt_trans hkj hjSep)).1 = q ++ l.header i)
    (hlen : q.size = if i < l.sites then 64 else l.payloadSize)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] =
      lanes (trimMchg (l.width i) (L[k]'(lt_trans hkj hjSep)).2)) :
    let st := if i < l.sites then 0 else sortLeaf2L l
    let s' := semXIR (crTape c π L) (Bip2L.lookMchgDyn st bX pLAddr) s
    ∃ j ≤ k, ∃ b < L.length,
      rd s'.M rLo = toWord b ∧ rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L j) ∧
      Bip2L.keyPrefixT (crTape c π L) (toWord (posE4 pL L j)) =
        Bip2L.keyPrefixT (crTape c π L) (toWord (posE4 pL L k)) := by
  classical
  have hk := lt_trans hkj hjSep
  let st := if i < l.sites then 0 else sortLeaf2L l
  let hdr := hdr5Word (trialTag2L l i) (l.idx * 2^29 + i)
  let t := trimMchg (l.width i) L[k].2
  let key := fun j => Bip2L.keyPrefixT (crTape c π L) (toWord (posE4 pL L j))
  obtain ⟨ht, hh, ha⟩ := tape_keys2L c π L hD.hs hD.hq hD.ht hk l i hi q he hlen
  have target : key k = toWord st :: hdr :: packBytes t.toList := by
    unfold key Bip2L.keyPrefixT crTape
    rw [ht, hh, ha]
    rfl
  have existsKey : ∃ j, key j = key k := ⟨k, rfl⟩
  let j := Nat.find existsKey
  have hj : j ≤ k := Nat.find_min' existsKey rfl
  have matchKey : key j = key k := Nat.find_spec existsKey
  have first : ∀ j' < j, key j' ≠ toWord st :: hdr :: packBytes t.toList := by
    intro j' hlt
    rw [← target]
    exact Nat.find_min existsKey hlt
  obtain ⟨⟨b, hb, hlo, hfd, hpos⟩, _⟩ := Bip2L.packed_lookup_first2L hbX hbX2 hpL hpR hp64 hD hX
    st (by unfold st; split <;> cases l <;> decide) hdr jSep hjSep s hM hPL hSep hHdr hXs t hT
    j (lt_of_le_of_lt hj hkj) (matchKey.trans target) first
  exact ⟨j, hj, b, hb, hlo, hfd, hpos, matchKey⟩

theorem key_match2L {pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hD : RdDom pL c π L) (l : Layer2L) (i : Nat) (hi : i < 2 * l.sites)
    {j k : Nat} (hj : j < L.length) (hk : k < L.length) (q : ByteArray)
    (he : L[k].1 = q ++ l.header i)
    (hlen : q.size = if i < l.sites then 64 else l.payloadSize)
    (hm : Bip2L.keyPrefixT (crTape c π L) (toWord (posE4 pL L j)) =
        Bip2L.keyPrefixT (crTape c π L) (toWord (posE4 pL L k))) :
    L[j].1.size = L[k].1.size ∧ mchgHdr5OfQuery L[j].1 = mchgHdr5OfQuery L[k].1 ∧
      trimMchg (l.width i) L[j].2 = trimMchg (l.width i) L[k].2 := by
  obtain ⟨ht, hh, ha⟩ := tape_keys2L c π L hD.hs hD.hq hD.ht hk l i hi q he hlen
  simp only [Bip2L.keyPrefixT, crTape, List.cons.injEq] at hm
  obtain ⟨st, hdr, ans⟩ := hm
  rw [Bip2L.tagW_entry4 c π L hD.hs hD.hq hD.ht hj, ht] at st
  have htj := congrArg BitVec.toNat st
  rw [toNat_toWord (by have := Bip2L.sortTagLen_lt L[j].1.size; omega),
      toNat_toWord (by split <;> cases l <;> decide)] at htj
  have sz : (l.header i).size = 5 := by simp [Layer2L.header, ByteArray.size]
  have len : L[j].1.size = L[k].1.size := by
    rw [he, ByteArray.size_append, hlen, sz]
    split at htj
    · simpa [Bip2L.targetLenMchg, *] using (Bip2L.sortTagLen_eq_mchg (st := 0) (by decide) _).mp htj
    · have h := (Bip2L.sortTagLen_eq_mchg (st := sortLeaf2L l) (by cases l <;> decide) _).mp htj
      cases l <;> simp [Bip2L.targetLenMchg, sortLeaf2L, Layer2L.payloadSize, *]
  have hsz3 : L[k].1.size = 69 ∨ L[k].1.size = 501 ∨ L[k].1.size = 517 := by
    rw [he, ByteArray.size_append, hlen, sz]; split <;> cases l <;> decide
  have hHdrJ := Bip2L.mchgHdrKey_entry4 c π L hD.hs hD.hq hD.ht hj
  rw [len, ite_eq_left hsz3] at hHdrJ
  refine ⟨len, ?_, ?_⟩
  · rw [← hHdrJ, hdr, hh, he, (index_keys2L l i hi q).1]
  · rw [tape_answer2L c π L hD.hs hD.hq hD.ht hj l i (hdr.trans hh), ha] at ans
    exact packBytes_digest_inj ans

def Competing2L (l : Layer2L) (i : Nat) (L : Log) (q : ByteArray) (a : Digest) : Prop :=
  ∃ q' b, (q', b) ∈ L ∧ q' ≠ q ∧ q'.size = q.size ∧
    mchgHdr5OfQuery q' = mchgHdr5OfQuery q ∧
    trimMchg (l.width i) b = trimMchg (l.width i) a

theorem lookup_exact2L {bX pL pLAddr : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : Bip2L.SortedT4 pL (crTape c π L) L Xi)
    (l : Layer2L) (i : Nat) (hi : i < 2 * l.sites) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : rd s.M pLAddr = toWord pL)
    (hSep : rd s.M crSep = toWord (posE4 pL L jSep))
    (hHdr : rd s.M rHdr = hdr5Word (trialTag2L l i) (l.idx * 2^29 + i))
    (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a)
    (k : Nat) (hkj : k < jSep) (q : ByteArray)
    (he : (L[k]'(lt_trans hkj hjSep)).1 = q ++ l.header i)
    (hlen : q.size = if i < l.sites then 64 else l.payloadSize)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] =
      lanes (trimMchg (l.width i) (L[k]'(lt_trans hkj hjSep)).2))
    (hd : (L.map Prod.fst).Nodup)
    (hu : ¬ Competing2L l i (L.take k) (q ++ l.header i) (L[k]'(lt_trans hkj hjSep)).2) :
    let st := if i < l.sites then 0 else sortLeaf2L l
    let s' := semXIR (crTape c π L) (Bip2L.lookMchgDyn st bX pLAddr) s
    ∃ b < L.length,
      rd s'.M rLo = toWord b ∧ rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k) := by
  obtain ⟨j, hj, b, hb, hlo, hfd, hpos, hm⟩ := lookup_present2L hbX hbX2 hpL hpR hp64 hD hX
    l i hi jSep hjSep s hM hPL hSep hHdr hXs k hkj q he hlen hT
  have hk := lt_trans hkj hjSep
  have hjl := lt_of_le_of_lt hj hk
  obtain ⟨hs, hh, ha⟩ := key_match2L hD l i hi hjl hk q he hlen hm
  have eq : L[j].1 = L[k].1 := by
    by_contra ne
    apply hu
    rw [← he]
    have lt : j < k := lt_of_le_of_ne hj (by intro h; subst j; exact ne rfl)
    have mem : L[j] ∈ L.take k := by
      have hh' : j < (L.take k).length := by simp; omega
      simpa only [List.getElem_take] using List.getElem_mem hh'
    exact ⟨_, _, mem, ne, hs, hh, ha⟩
  have jk : j = k := by
    have mapped : (L.map Prod.fst)[j]'(by simpa using hjl) = (L.map Prod.fst)[k]'(by simpa using hk) := by simpa using eq
    exact hd.getElem_inj_iff.mp mapped
  exact ⟨b, hb, hlo, hfd, jk ▸ hpos⟩

theorem address2L_sem (l : Layer2L) (I : Array Word) (s : St) (hs : Inv s.M)
    (p shift : Nat) (hp : p < l.sites) (hshift : shift < 64)
    (hreg : rd s.M crP = toWord (l.leaf p)) :
    let i := l.leaf p / 2^shift
    rd (semXIR I (address2L l shift (trialTag2L l i)) s).M rHdr =
      hdr5Word (trialTag2L l i) (l.idx * 2^29 + i) := by
  have hb := (l.leaf_range p hp).2
  have hc : l.sites ≤ 33554432 := by cases l <;> decide
  have hdiv := Nat.div_le_self (l.leaf p) (2^shift)
  have hn := node_range2L l (l.leaf p / 2^shift) (by omega)
  have h64 : l.leaf p < 2 ^ 64 := by omega
  have h8 : l.leaf p / 2^shift * 2^8 < 2^64 := by omega
  dsimp only
  rw [address2L, kc_blk_rd (by simp [Prim.dst, crK, rHdr]) I s hs.1]
  change XOp.add.eval (XOp.shl.eval (XOp.shr.eval (rd s.M crP) (toWord shift)) (toWord 8))
    (toWord ((trialTag2L l (l.leaf p / 2^shift)).toNat + 256 * (l.idx * 2^29))) = _
  rw [hreg, shr_toWord h64 hshift, shl_toWord (by decide : 8 < 64) h8, add_toWord]
  unfold hdr5Word toWord
  rw [Nat.mod_eq_of_lt hn]
  apply congrArg (BitVec.ofNat 64)
  omega

theorem seek2L_exact {bX pL pLAddr : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : Bip2L.SortedT4 pL (crTape c π L) L Xi)
    (l : Layer2L) (i : Nat) (hi : i < 2 * l.sites) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : rd s.M pLAddr = toWord pL)
    (hSep : rd s.M crSep = toWord (posE4 pL L jSep))
    (p shift : Nat) (hp : p < l.sites) (hshift : shift < 64)
    (hreg : rd s.M crP = toWord (l.leaf p)) (hid : l.leaf p / 2^shift = i)
    (tag : UInt8) (htag : tag = trialTag2L l i) (st : Nat) (hst : st = if i < l.sites then 0 else sortLeaf2L l)
    (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a)
    (k : Nat) (hkj : k < jSep) (q : ByteArray)
    (he : (L[k]'(lt_trans hkj hjSep)).1 = q ++ l.header i)
    (hlen : q.size = if i < l.sites then 64 else l.payloadSize)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] =
      lanes (trimMchg (l.width i) (L[k]'(lt_trans hkj hjSep)).2))
    (hd : (L.map Prod.fst).Nodup)
    (hu : ¬ Competing2L l i (L.take k) (q ++ l.header i) (L[k]'(lt_trans hkj hjSep)).2) :
    let s' := semXIR (crTape c π L) (seek2L l shift tag st bX pLAddr) s
    ∃ b < L.length,
      rd s'.M rLo = toWord b ∧ rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k) := by
  subst tag hst
  let I := crTape c π L
  let a := address2L l shift (trialTag2L l i)
  obtain ⟨wf, lo, _, _, _, _, nw⟩ := address2L_static l shift (trialTag2L l i) 0
  have high := hframeK I a s lo
  have fr : ∀ x ∈ [crSep, rQ0, rQ1, rQ2, rQ3], rd (semXIR I a s).M x = rd s.M x := by
    intro x hx
    apply frame I a s wf hM
    · exact (by decide : ∀ x ∈ [crSep, rQ0, rQ1, rQ2, rQ3], x < regs) x hx
    · exact nw x (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide)
        (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide)
  have hh := address2L_sem l I s hM p shift hp hshift hreg
  dsimp only at hh
  rw [hid] at hh
  simp only [seek2L, semXIR_seq]
  apply lookup_exact2L hbX hbX2 hpL hpR hp64 hD hX l i hi jSep hjSep
    (semXIR I a s) (inv_sem I wf hM) ((high pLAddr hpR).trans hPL)
    ((fr crSep (by simp)).trans hSep) hh (fun x hx =>
      (high (bX + x) (by omega)).trans (hXs x hx)) k hkj q he hlen _ hd hu
  rw [fr rQ0 (by simp), fr rQ1 (by simp), fr rQ2 (by simp), fr rQ3 (by simp)]
  exact hT

theorem fetch2L_exact (l : Layer2L) (r : Reader2L c π L) (s : St) (p shift i : Nat)
    (hp : p < l.sites) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (h : Ready2L r (l.leaf p) s) (tag : UInt8) (htag : tag = trialTag2L l i)
    (st : Nat) (hst : st = if i < l.sites then 0 else sortLeaf2L l)
    (k : Nat) (hk : k < r.cutoff) (q : ByteArray)
    (he : (L[k]'(lt_trans hk r.hc)).1 = q ++ l.header i)
    (hlen : q.size = if i < l.sites then 64 else l.payloadSize)
    (ht : Layer.target s = lanes (trimMchg (l.width i) (L[k]'(lt_trans hk r.hc)).2))
    (hu : ¬ Competing2L l i (L.take k) (q ++ l.header i) (L[k]'(lt_trans hk r.hc)).2) :
    let t := semXIR (crTape c π L) (fetch2L l shift tag st r.base r.slot) s
    Ready2L r (l.leaf p) t ∧ rd t.M crX = toWord (posE4 r.start L k) ∧
      rd t.M crQn = toWord (L[k]'(lt_trans hk r.hc)).1.size := by
  have hi := lt_of_le_of_lt (hid ▸ Nat.div_le_self (l.leaf p) (2^shift) : i ≤ l.leaf p)
    (l.leaf_range p hp).2
  obtain ⟨b, hb, hlo, hfd, hix⟩ := seek2L_exact r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted
    l i hi r.cutoff r.hc s h.inv h.ptr h.sep p shift hp hshift h.position hid tag htag st hst
    h.ix k hk q he hlen ht r.unique hu
  let I := crTape c π L
  let a := seek2L l shift tag st r.base r.slot
  let u := semXIR I a s
  have wf := (seek2L_static l shift tag st r.base r.slot 0).1
  have lo := (seek2L_static l shift tag st r.base r.slot 0).2.1
  have hm := inv_sem I wf h.inv
  have high := hframeK I a s lo
  have low : ∀ x ∈ [crP, crOk, crSep], rd u.M x = rd s.M x := by
    intro x hx
    apply frame I a s wf h.inv
    · exact (by decide : ∀ x ∈ [crP, crOk, crSep], x < regs) x hx
    · simp only [a, seek2L, Writes, not_or]
      refine ⟨(address2L_static l shift tag 0).2.2.2.2.2.2 x ?_ ?_,
        Bip2L.nw_lookMchgDyn _ _ _ ?_ ?_ ?_⟩ <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx <;>
        rcases hx with rfl | rfl | rfl <;> decide
  have hk' := lt_trans hk r.hc
  have small := r.dom.small
  have pos := r.dom.posE_lt hk'
  obtain ⟨hx, hn⟩ := cr_get_sem r.hb r.hb' r.hp I u hm (b := b) (x := posE4 r.start L k)
    (by omega) (by omega) hlo (by rw [high _ (r.hb.trans (Nat.le_add_right _ _)), h.ix b hb, hix])
  have hg : LoK (crGet r.base) := by simp +decide [crGet, LoK, Prim.dst, regs, crK, crAd, crX, crQn]
  have high' := hframeK I _ u hg
  have low' : ∀ x ∈ [crP, crOk, crSep], rd (semXIR I (crGet r.base) u).M x = rd u.M x := by
    intro x hx
    apply frame I _ u cr_wf_get hm
    · exact (by decide : ∀ x ∈ [crP, crOk, crSep], x < regs) x hx
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn]
  dsimp only
  rw [fetch2L, semXIR_seq, semXIR_ite, hfd, ite_eq_right (by decide)]
  refine ⟨⟨inv_sem I cr_wf_get hm, (high' _ r.hs).trans ((high _ r.hs).trans h.ptr),
      (low' crSep (by simp)).trans ((low crSep (by simp)).trans h.sep),
      fun j hj => (high' _ (r.hb.trans (Nat.le_add_right _ _))).trans
        ((high _ (r.hb.trans (Nat.le_add_right _ _))).trans (h.ix j hj)),
      (low' crP (by simp)).trans ((low crP (by simp)).trans h.position),
      (low' crOk (by simp)).trans ((low crOk (by simp)).trans h.ok)⟩,
    hx, hn.trans (cr_tp_len r.dom hk')⟩

theorem Ready2L.half_frame {r : Reader2L c π L} {pos : Nat} {s : St} (h : Ready2L r pos s)
    (I : Array Word) (bit : Nat) : Ready2L r pos (semXIR I (Layer.half bit) s) := by
  obtain ⟨wf, lo, _, _, _, _, nw⟩ := Layer.half_static bit 0
  have high := hframeK I _ s lo
  have low (x : Nat) (hx : x ∈ [crP, crOk, crSep, crWA]) :=
    frame I _ s wf h.inv x ((by decide : ∀ i ∈ [crP, crOk, crSep, crWA], i < regs) x hx) (nw x hx)
  exact ⟨inv_sem I wf h.inv, (high _ r.hs).trans h.ptr, (low crSep (by simp)).trans h.sep,
    fun j hj => (high _ (r.hb.trans (Nat.le_add_right _ _))).trans (h.ix j hj),
    (low crP (by simp)).trans h.position, (low crOk (by simp)).trans h.ok⟩

theorem half_sem2L (r : Reader2L c π L) (s : St) (pos bit k : Nat) (h : Ready2L r pos s)
    (hp : pos < 2^64) (hb : bit + 1 < 64) (hk : k < L.length)
    (hx : rd s.M crX = toWord (posE4 r.start L k))
    (x y : Digest) (b : ByteArray)
    (he : L[k].1 = ByteArray.mk x.toArray ++ ByteArray.mk y.toArray ++ b) :
    Layer.target (semXIR (crTape c π L) (Layer.half bit) s) =
      lanes (if pos / 2^bit % 2 = 0 then x else y) := by
  let I := crTape c π L
  let a := XIR.blk [.const crHc (toWord (bit + 1))]
  let u := semXIR I a s
  have hm := inv_sem I (show WF a by simp +decide [a, WF, Prim.dst, crHc]) h.inv
  have rf (z : Nat) (hn : z ≠ crHc) : rd u.M z = rd s.M z := by
    simp [u, a, semXIR, runPrims, Prim.run, rd_set_ne, Ne.symm hn]
  have hc : rd u.M crHc = toWord (bit + 1) := by
    have := h.inv.1
    simp only [u, a, semXIR, runPrims, List.foldl, Prim.run, rd_set_self
      (show crHc < s.M.size by unfold crHc regs at *; omega)]
  have addr := cr_child_sem I u hm hp hb ((rf crX (by decide)).trans hx)
    ((rf crP (by decide)).trans h.position) hc
  have hs : 64 ≤ L[k].1.size := by
    rw [he, ByteArray.size_append, ByteArray.size_append]
    change 64 ≤ x.toArray.size + y.toArray.size + b.size
    rw [x.size_toArray, y.size_toArray]; omega
  have ht := r.dom.posE_lt hk
  unfold Layer.half Layer.target
  rw [semXIR_seq, semXIR_seq, cr_ld4_sem I _ (inv_sem I cr_wf_child hm) (by omega) addr,
    cr_child_words_ge64 r.dom hk hs (by omega), he]
  exact Layer.halves x y b _

def Clear2L (l : Layer2L) (r : Reader2L c π L) (root : Digest) (p : Nat) : Prop :=
  ∀ shift i, l.leaf p / 2^shift = i → i < 2 * l.sites →
    ∀ q d, Linked2L l root (L.take r.cutoff) i d →
      ∀ k, (hk : k < r.cutoff) → L[k]'(lt_trans hk r.hc) = (q ++ l.header i, d) →
        q.size = (if i < l.sites then 64 else l.payloadSize) →
        ¬ Competing2L l i (L.take k) (q ++ l.header i) d

theorem child_log2L (i bit : Nat) (hi : 0 < i) (hb : bit < 2) : (2 * i + bit).log2 = i.log2 + 1 := by
  have h := (Nat.log2_eq_iff (by omega : i ≠ 0)).mp rfl
  apply (Nat.log2_eq_iff (by omega)).mpr
  rw [pow_succ] at h
  rw [pow_succ, pow_succ]
  omega

theorem parent_index2L {p shift i bit : Nat} (hb : bit < 2)
    (h : p / 2^shift = 2 * i + bit) : p / 2^(shift + 1) = i := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, h]
  omega

theorem node_tag_pow2L (l : Layer2L) {i : Nat} (hi : 0 < i) (hl : i < l.sites) :
    trialTag2L l (2 ^ i.log2) = trialTag2L l i := by
  have hb := (Nat.log2_eq_iff (by omega : i ≠ 0)).mp rfl
  have hpow : (2 ^ i.log2).log2 = i.log2 := by
    apply (Nat.log2_eq_iff (by positivity)).mpr
    exact ⟨le_rfl, by rw [pow_succ]; omega⟩
  have hlt1 : ¬ 2 ^ i.log2 ≥ l.sites := by omega
  have hlt2 : ¬ i ≥ l.sites := by omega
  simp only [trialTag2L, Layer2L.width, hpow, ite_eq_right hlt1, ite_eq_right hlt2]

theorem node_raw2L (l : Layer2L) (r : Reader2L c π L) (p shift i : Nat)
    (hp : p < l.sites) (hi : 0 < i) (hl : i < l.sites) (hshift : shift + 1 < 64)
    (hid : l.leaf p / 2^(shift + 1) = i) {root : Digest} (hc : Clear2L l r root p)
    (x y d : Digest) (he : (ByteArray.mk x.toArray ++ ByteArray.mk y.toArray ++ l.header i, d) ∈ L.take r.cutoff)
    (link : Linked2L l root (L.take r.cutoff) i d)
    (s : St) (h : Ready2L r (l.leaf p) s)
    (ht : Layer.target s = lanes (trimMchg (l.width i) d)) :
    let t := semXIR (crTape c π L)
      (.seq (fetch2L l (shift + 1) (trialTag2L l (2 ^ i.log2)) 0 r.base r.slot) (Layer.half shift)) s
    Ready2L r (l.leaf p) t ∧ Layer.target t =
      lanes (if l.leaf p / 2^shift % 2 = 0 then x else y) := by
  obtain ⟨k, hk', hek⟩ := List.mem_iff_getElem.mp he
  have hk : k < r.cutoff := by rw [List.length_take] at hk'; omega
  rw [List.getElem_take] at hek
  let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
  have hq : q.size = if i < l.sites then 64 else l.payloadSize := by
    rw [ite_eq_left hl]
    change (ByteArray.mk x.toArray ++ ByteArray.mk y.toArray).size = 64
    rw [ByteArray.size_append]
    change x.toArray.size + y.toArray.size = 64
    rw [x.size_toArray, y.size_toArray]
  have hp64 : l.leaf p < 2^64 := by
    have := (l.leaf_range p hp).2
    have : l.sites ≤ 33554432 := by cases l <;> decide
    omega
  obtain ⟨hr, hx, _⟩ := fetch2L_exact l r s p (shift + 1) i hp hshift hid h
    (trialTag2L l (2 ^ i.log2)) (node_tag_pow2L l hi hl) 0 (by rw [ite_eq_left hl])
    k hk q (congrArg Prod.fst hek) hq
    (by rw [hek]; exact ht)
    (by rw [hek]; exact hc (shift + 1) i hid (by omega) q d link k hk hek hq)
  dsimp only
  rw [semXIR_seq]
  refine ⟨hr.half_frame _ _, ?_⟩
  rw [half_sem2L r _ _ _ k hr hp64 hshift (lt_trans hk r.hc) hx x y (l.header i) (congrArg Prod.fst hek)]

theorem node_step2L (l : Layer2L) (r : Reader2L c π L) (p shift i : Nat)
    (hp : p < l.sites) (hi : 0 < i) (hl : i < l.sites) (hshift : shift + 1 < 64)
    (hid : l.leaf p / 2^(shift + 1) = i) {root : Digest} (hc : Clear2L l r root p)
    (a b d : Digest) (he : (l.pair i a b, d) ∈ L.take r.cutoff)
    (link : Linked2L l root (L.take r.cutoff) i d)
    (s : St) (h : Ready2L r (l.leaf p) s)
    (ht : Layer.target s = lanes (trimMchg (l.width i) d)) :
    let t := semXIR (crTape c π L)
      (.seq (fetch2L l (shift + 1) (trialTag2L l (2 ^ i.log2)) 0 r.base r.slot) (Layer.half shift)) s
    Ready2L r (l.leaf p) t ∧ Layer.target t =
      lanes (trimMchg (l.width (2 * i)) (if l.leaf p / 2^shift % 2 = 0 then a else b)) := by
  unfold Layer2L.pair at he
  dsimp only at he ⊢
  rw [apply_ite (trimMchg (l.width (2 * i)))]
  exact node_raw2L l r p shift i hp hi hl hshift hid hc _ _ d he link s h ht

theorem linked2L_pos {l : Layer2L} {root : Digest} {L : Log} {i : Nat} {d : Digest}
    (h : Linked2L l root L i d) : 0 < i := by
  induction h with
  | top => omega
  | left _ _ ih => omega
  | right _ _ ih => omega

theorem walk2L_sem (l : Layer2L) (r : Reader2L c π L)
    (p : Nat) (hp : p < l.sites) (root : Digest) (hc : Clear2L l r root p)
    (s : St) (h : Ready2L r (l.leaf p) s) (ht : Layer.target s = lanes root)
    {i : Nat} {d : Digest} (link : Linked2L l root (L.take r.cutoff) i d)
    (shift : Nat) (hid : l.leaf p / 2^shift = i) (hs : shift + i.log2 < 64)
    (hi : i < 2 * l.sites) :
    let t := semXIR (crTape c π L) (walk2L l r.base r.slot shift i.log2) s
    Ready2L r (l.leaf p) t ∧ Layer.target t = lanes (trimMchg (l.width i) d) := by
  induction link generalizing shift with
  | top =>
    rw [show (1 : Nat).log2 = 0 by decide, walk2L, show l.width 1 = 32 from rfl, trimMchg_32]
    exact ⟨h, ht⟩
  | @left i a b d he par ih =>
    have pos := linked2L_pos par
    have dep : (2 * i).log2 = i.log2 + 1 := child_log2L i 0 pos (by decide)
    rw [dep] at hs ⊢
    have eq := parent_index2L (p := l.leaf p) (shift := shift) (i := i) (bit := 0) (by decide) hid
    obtain ⟨hu, hv⟩ := ih (shift + 1) eq (by omega) (by omega)
    dsimp only
    rw [walk2L, semXIR_seq]
    have step := node_step2L l r p shift i hp pos (by omega) (by omega) eq hc a b d he par _ hu hv
    rw [ite_eq_left (show l.leaf p / 2^shift % 2 = 0 by omega)] at step
    exact step
  | @right i a b d he par ih =>
    have pos := linked2L_pos par
    have dep : (2 * i + 1).log2 = i.log2 + 1 := child_log2L i 1 pos (by decide)
    rw [dep] at hs ⊢
    have eq := parent_index2L (p := l.leaf p) (shift := shift) (i := i) (bit := 1) (by decide) hid
    obtain ⟨hu, hv⟩ := ih (shift + 1) eq (by omega) (by omega)
    dsimp only
    rw [walk2L, semXIR_seq, l.sibling_width pos]
    have step := node_step2L l r p shift i hp pos (by omega) (by omega) eq hc a b d he par _ hu hv
    rw [ite_eq_right (show ¬ l.leaf p / 2^shift % 2 = 0 by omega)] at step
    exact step

theorem leaf_tag2L (l : Layer2L) (p : Nat) (hp : p < l.sites) :
    trialTag2L l (max l.sites (2 ^ (l.leaf p).log2)) = trialTag2L l (l.leaf p) := by
  have hd := leaf_depth2L l p hp
  have hl := (l.leaf_range p hp).1
  have hm : (max l.sites (2 ^ (l.leaf p).log2)).log2 = (l.leaf p).log2 := by
    rw [hd]
    split_ifs with h <;> cases l <;> simp [Layer2L.deep, Layer2L.sites, Layer2L.depth] at h ⊢ <;> decide
  have hge : l.sites ≤ max l.sites (2 ^ (l.leaf p).log2) := le_max_left _ _
  simp only [trialTag2L, Layer2L.width, hm, ite_eq_left hge, ite_eq_left hl]

theorem path2L_sem (l : Layer2L) (r : Reader2L c π L) (p : Nat) (root : Digest)
    (hc : Clear2L l r root p) (row : ByteArray) (op : Opened2L l root (L.take r.cutoff) p row)
    (s : St) (h : Ready2L r (l.leaf p) s) (ht : Layer.target s = lanes root) :
    let u := semXIR (crTape c π L) (path2L l r.base r.slot (l.leaf p).log2) s
    Ready2L r (l.leaf p) u ∧ ∃ k, ∃ hk : k < L.length,
      L[k].1 = l.payload row ++ l.header (l.leaf p) ∧
      rd u.M crX = toWord (posE4 r.start L k) ∧ rd u.M crQn = toWord L[k].1.size := by
  obtain ⟨hp, hs, d, he, link⟩ := op
  have hdep := leaf_depth2L l p hp
  have hd : (l.leaf p).log2 < 64 := by rw [hdep]; split_ifs <;> cases l <;> decide
  obtain ⟨hu, htg⟩ := walk2L_sem l r p hp root hc s h ht link 0 (by simp) (by omega) (l.leaf_range p hp).2
  obtain ⟨k, hk', hek⟩ := List.mem_iff_getElem.mp he
  have hk : k < r.cutoff := by rw [List.length_take] at hk'; omega
  have hkl : k < L.length := lt_trans hk r.hc
  rw [List.getElem_take] at hek
  have hnotlt : ¬ l.leaf p < l.sites := Nat.not_lt.mpr (l.leaf_range p hp).1
  have hlen : (l.payload row).size = if l.leaf p < l.sites then 64 else l.payloadSize := by
    rw [ite_eq_right hnotlt, l.payload_size hs.1]
  have hleafq : L[k].1 = l.payload row ++ l.header (l.leaf p) := congrArg Prod.fst hek
  obtain ⟨hv, hx, hqn⟩ := fetch2L_exact l r _ p 0 (l.leaf p) hp (by decide) (by simp) hu
    (trialTag2L l (max l.sites (2 ^ (l.leaf p).log2))) (leaf_tag2L l p hp) (sortLeaf2L l) (by rw [ite_eq_right hnotlt])
    k hk (l.payload row) hleafq hlen (by rw [hek]; exact htg)
    (by rw [hek]; exact hc 0 (l.leaf p) (by simp) (l.leaf_range p hp).2 (l.payload row) d link k hk hek hlen)
  dsimp only
  rw [path2L, semXIR_seq]
  exact ⟨hv, k, hkl, hleafq, hx, hqn⟩

/-! ### 64-word row masking & copy semantics -/

theorem payload_word2L (row hdr : ByteArray) (hs : row.size = 512) (j : Nat) (hj : j < 64) :
    (packBytes (row ++ hdr).data.toList).getD j 0 =
      (Layer.little row (8 * j) 8).toUInt64.toBitVec := by
  have ht : (row ++ hdr).data.toList.take (8 * 64) = row.data.toList := by
    rw [ByteArray.data_append, Array.toList_append]
    have hlen : row.data.toList.length = 8 * 64 := by rw [Array.length_toList]; exact hs
    exact hlen ▸ List.take_left
  rw [← cr_pk_take8 _ hj, ht, cr_pk_getD', Layer.row_le _ _ (by omega), DomainLog.le8 _ _ (by omega)]
  rfl

theorem masked_word2L (l : Layer2L) (row hdr : ByteArray) (hs : l.ValidRow row)
    (j : Nat) (hj : j < 64) :
    (if 8 * j < l.payloadSize then (packBytes (l.payload row ++ hdr).data.toList).getD j 0 else 0) =
      (Layer.little row (8 * j) 8).toUInt64.toBitVec := by
  rw [← payload_word2L row .empty hs.1 j hj, ByteArray.append_empty]
  conv => rhs; rw [← hs.2]
  have sz : (l.payload row).data.toList.length = l.payloadSize := by
    rw [Array.length_toList]; exact l.payload_size hs.1
  have bound : l.payloadSize = 496 ∨ l.payloadSize = 512 := by cases l <;> decide
  simp only [cr_pk_getD', Layer2L.expandPayload, ByteArray.data_append, Array.toList_append, Array.toList_replicate]
  split
  · rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_replicate,
        List.take_replicate, Nat.min_eq_left (by omega)]
    rfl

theorem masked_tape2L (l : Layer2L) (r : Reader2L c π L)
    (k : Nat) (hk : k < L.length) (row hdr : ByteArray)
    (he : L[k].1 = l.payload row ++ hdr) (hs : l.ValidRow row) (j : Nat) (hj : j < 64) :
    crCpW (crTape c π L) (toWord (posE4 r.start L k)) l.payloadSize j =
      (Layer.little row (8 * j) 8).toUInt64.toBitVec := by
  rw [← masked_word2L l row hdr hs j hj, crCpW]
  split
  · have cp := cr_cpW_entry r.dom hk j
    rw [crCpW, ite_eq_left (by rw [he, ByteArray.size_append, l.payload_size hs.1]; omega),
        crLeafW, Option.getD_some, xQb, he] at cp
    exact cp
  · rfl

theorem copyRow2L_sem (l : Layer2L) (r : Reader2L c π L)
    (s : St) (hm : Inv s.M) (dst : Nat) (ha : regs ≤ dst)
    (ha' : dst + 66 < 2^64) (hsz : dst + 64 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) (k : Nat) (hk : k < L.length)
    (hx : rd s.M crX = toWord (posE4 r.start L k))
    (row hdr : ByteArray) (he : L[k].1 = l.payload row ++ hdr) (hs : l.ValidRow row) :
    let t := semXIR (crTape c π L) (copyRow2L l) s
    Inv t.M ∧ rd t.M crWA = toWord (dst + 64) ∧
      (∀ j < 64, rd t.M (dst + j) = (Layer.little row (8 * j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst + 64 ≤ y) → rd t.M y = rd s.M y) := by
  let I := crTape c π L
  let a := XIR.blk [.const crQe (toWord l.payloadSize)]
  have wf : WF a := by simp +decide [a, WF, Prim.dst]
  have fr (x : Nat) (hne : x ≠ crQe) : rd (semXIR I a s).M x = rd s.M x := by
    simp [a, semXIR, runPrims, Prim.run, rd_set_ne, Ne.symm hne]
  have hq : rd (semXIR I a s).M crQe = toWord l.payloadSize := by
    have := hm.1
    simp only [a, semXIR, runPrims, List.foldl, Prim.run, rd_set_self
      (show crQe < s.M.size by unfold crQe regs at *; omega)]
  obtain ⟨words, other, inv, next, _⟩ := crCopyG_sem I (semXIR I a s) (inv_sem I wf hm)
    (z := 0) (occ := 64) (a := dst) (show l.payloadSize < 2^64 by cases l <;> decide) (by decide)
    ha ha' (by rw [size_sem]; exact hsz) ((fr crX (by decide)).trans hx) hq
    ((fr crWA (by decide)).trans hw)
  dsimp only [copyRow2L, semXIR_seq]
  refine ⟨inv, next, ?_, ?_⟩
  · intro j hj
    have h := words j hj
    simp only [crCpRowG, Nat.not_lt_zero, ite_false, Nat.sub_zero] at h
    exact h.trans (masked_tape2L l r k hk row hdr he hs j hj)
  · intro y hy ho
    exact (other y hy ho).trans (fr y (by unfold regs at hy; unfold crQe; omega))

structure Reads2L (l : Layer2L) (r : Reader2L c π L) (root : Digest) (p : Nat) (row : ByteArray) : Prop where
  range : p < l.sites
  size : l.ValidRow row
  run : ∀ s : St, Ready2L r (l.leaf p) s → Layer.target s = lanes root →
    let u := semXIR (crTape c π L) (path2L l r.base r.slot (l.leaf p).log2) s
    Ready2L r (l.leaf p) u ∧ ∃ k, ∃ hk : k < L.length, ∃ suffix : ByteArray,
      L[k].1 = l.payload row ++ suffix ∧
      rd u.M crX = toWord (posE4 r.start L k) ∧ rd u.M crQn = toWord L[k].1.size

theorem Reads2L.of_opened {l : Layer2L} {r : Reader2L c π L} {root : Digest} {p : Nat} {row : ByteArray}
    (hc : Clear2L l r root p) (op : Opened2L l root (L.take r.cutoff) p row) :
    Reads2L l r root p row :=
  ⟨op.1, op.2.1, fun s h ht => by
    obtain ⟨hu, k, hk, he, hx, hqn⟩ := path2L_sem l r p root hc row op s h ht
    exact ⟨hu, k, hk, l.header (l.leaf p), he, hx, hqn⟩⟩

theorem readRow2L_sem (l : Layer2L) (r : Reader2L c π L) (p : Nat) (root : Digest) (row : ByteArray)
    (op : Reads2L l r root p row) (s : St) (h : Ready2L r (l.leaf p) s) (ht : Layer.target s = lanes root)
    (dst : Nat) (ha : regs ≤ dst) (ha' : dst + 66 < 2^64) (hsz : dst + 64 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) :
    let t := semXIR (crTape c π L) (readRow2L l r.base r.slot (l.leaf p).log2) s
    Inv t.M ∧ rd t.M crWA = toWord (dst + 64) ∧
      (∀ j < 64, rd t.M (dst + j) = (Layer.little row (8 * j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst + 64 ≤ y) → rd t.M y = rd s.M y) := by
  let I := crTape c π L
  let u := semXIR I (path2L l r.base r.slot (l.leaf p).log2) s
  obtain ⟨hu, k, hk, suffix, he, hx, _⟩ := op.run s h ht
  obtain ⟨wp, lp, _, _, nwa, _, _, _⟩ := path2L_static l r.base r.slot (l.leaf p).log2 0
  have hwa : rd u.M crWA = toWord dst :=
    (frame I _ s wp h.inv crWA (by decide) nwa).trans hw
  obtain ⟨inv, next, words, fr⟩ := copyRow2L_sem l r u hu.inv dst ha ha'
    (by unfold u; rw [size_sem]; exact hsz) hwa k hk hx row suffix he op.size
  dsimp only
  rw [readRow2L, semXIR_seq, semXIR_ite, hu.ok, ite_eq_right (by decide)]
  exact ⟨inv, next, words, fun y hy ho => (fr y hy ho).trans (hframeK I _ s lp y hy)⟩

theorem prepared2L (l : Layer2L) (r : Reader2L c π L) (root : Digest) (p : Nat)
    (s : St) (h : Primed2L r root p s) (hp : p < l.sites) :
    let u := semXIR (crTape c π L) (prepare2L l) s
    Ready2L r (l.leaf p) u ∧ Layer.target u = lanes root ∧ rd u.M crWA = rd s.M crWA ∧
      rd u.M crB = if p < l.deep then 1 else 0 := by
  let I := crTape c π L
  obtain ⟨wf, lo, _, _, _, _, nw⟩ := prepare2L_static l 0
  have high := hframeK I (prepare2L l) s lo
  have fr (x : Nat) (hx : x < regs) (h1 : x ≠ crP) (h2 : x ≠ crOk) (h3 : x ≠ crK) (h4 : x ≠ crB) :
      rd (semXIR I (prepare2L l) s).M x = rd s.M x :=
    frame I (prepare2L l) s wf h.inv x hx (nw x h1 h2 h3 h4)
  let pre := XIR.blk [.const crOk 1, .const crK (toWord l.deep), .op .ltu crB cursor crK]
  let v := semXIR I pre s
  have hv : Inv v.M := inv_sem I (by simp +decide [pre, WF, Prim.dst, crOk, crK, crB]) h.inv
  have hvrd : rd v.M = kcEval [.const crOk 1, .const crK (toWord l.deep), .op .ltu crB cursor crK] (rd s.M) :=
    kc_blk_rd (by simp [Prim.dst, crOk, crK, crB]) I s h.inv.1
  have hp64 : p < 2^64 := by cases l <;> simp [Layer2L.sites] at hp <;> omega
  have hd64 : l.deep < 2^64 := by cases l <;> decide
  have hvOk : rd v.M crOk = 1 := by rw [hvrd]; simp [kcEval, kcStep, upd, crOk, crK, crB]
  have hvCur : rd v.M cursor = toWord p := by
    rw [hvrd]; simp [kcEval, kcStep, upd, crOk, crK, crB, cursor]; exact h.position
  have hvB : rd v.M crB = if p < l.deep then 1 else 0 := by
    rw [hvrd]; simp [kcEval, kcStep, upd, XOp.eval, crOk, crK, crB, cursor]
    rw [show rd s.M 195 = toWord p from h.position]
    simp only [BitVec.lt_def, toNat_toWord hp64, toNat_toWord hd64]
  have hval : rd (semXIR I (prepare2L l) s).M crOk = 1 ∧
      rd (semXIR I (prepare2L l) s).M crP = toWord (l.leaf p) ∧
      rd (semXIR I (prepare2L l) s).M crB = if p < l.deep then 1 else 0 := by
    have hdef : semXIR I (.blk [.const crOk 1, .const crK (toWord l.deep), .op .ltu crB cursor crK]) s = v := rfl
    rw [prepare2L, semXIR_seq, semXIR_ite, hdef]
    by_cases hpd : p < l.deep
    · rw [hvB, ite_eq_left hpd, ite_eq_right (by decide : (1 : Word) ≠ 0)]
      rw [leafOffset2L, kc_blk_rd (by simp [Prim.dst, crK, crP]) I v hv.1]
      have h1 : rd v.M 118 = 1 := hvOk
      have h2 : rd v.M 123 = 1 := by rw [← show crB = 123 from rfl, hvB, ite_eq_left hpd]
      have h3 : rd v.M 195 = toWord p := hvCur
      simp [kcEval, kcStep, upd, XOp.eval, crOk, crK, crB, crP, cursor, h1, h2, h3, hpd, Layer2L.leaf]
      exact (BitVec.ofNat_add _ _).symm
    · rw [hvB, ite_eq_right hpd, ite_eq_left rfl]
      rw [leafOffset2L, kc_blk_rd (by simp [Prim.dst, crK, crP]) I v hv.1]
      have h1 : rd v.M 118 = 1 := hvOk
      have h2 : rd v.M 123 = 0 := by rw [← show crB = 123 from rfl, hvB, ite_eq_right hpd]
      have h3 : rd v.M 195 = toWord p := hvCur
      have hsub : l.sites - l.deep + p = l.sites + p - l.deep := by
        have : l.deep ≤ l.sites := by cases l <;> decide
        omega
      simp [kcEval, kcStep, upd, XOp.eval, crOk, crK, crB, crP, cursor, h1, h2, h3, hpd, Layer2L.leaf]
      rw [← hsub]; exact (BitVec.ofNat_add _ _).symm
  refine ⟨⟨inv_sem I wf h.inv, (high _ r.hs).trans h.ptr,
      (fr crSep (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sep,
      fun a ha => (high _ (r.hb.trans (Nat.le_add_right _ _))).trans (h.ix a ha),
      hval.2.1, hval.1⟩, ?_, fr crWA (by decide) (by decide) (by decide) (by decide) (by decide), hval.2.2⟩
  unfold Layer.target
  rw [fr rQ0 (by decide) (by decide) (by decide) (by decide) (by decide),
      fr rQ1 (by decide) (by decide) (by decide) (by decide) (by decide),
      fr rQ2 (by decide) (by decide) (by decide) (by decide) (by decide),
      fr rQ3 (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact h.rootWords

theorem routedRead2L_sem (l : Layer2L) (r : Reader2L c π L) (p : Nat) (root : Digest) (row : ByteArray)
    (op : Reads2L l r root p row) (s : St) (h : Primed2L r root p s)
    (dst : Nat) (ha : regs ≤ dst) (ha' : dst + 66 < 2^64) (hsz : dst + 64 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) :
    let t := semXIR (crTape c π L) (routedRead2L l r.base r.slot) s
    Inv t.M ∧ rd t.M crWA = toWord (dst + 64) ∧
      (∀ j < 64, rd t.M (dst + j) = (Layer.little row (8 * j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst + 64 ≤ y) → rd t.M y = rd s.M y) := by
  obtain ⟨hr, ht, hw', hb⟩ := prepared2L l r root p s h op.range
  have hdep := leaf_depth2L l p op.range
  obtain ⟨hu, hn, hv, hf⟩ := readRow2L_sem l r p root row op _ hr ht dst ha ha'
    (by rw [size_sem]; exact hsz) (hw'.trans hw)
  dsimp only
  rw [routedRead2L, leafRoute2L, semXIR_seq, semXIR_ite, hb]
  by_cases hpd : p < l.deep
  · rw [ite_eq_left hpd, ite_eq_right (by decide : (1 : Word) ≠ 0)]
    rw [ite_eq_left hpd] at hdep
    rw [← hdep]
    exact ⟨hu, hn, hv, fun y hy ho => (hf y hy ho).trans (hframeK _ _ s (prepare2L_static l 0).2.1 y hy)⟩
  · rw [ite_eq_right hpd, ite_eq_left rfl]
    rw [ite_eq_right hpd] at hdep
    rw [← hdep]
    exact ⟨hu, hn, hv, fun y hy ho => (hf y hy ho).trans (hframeK _ _ s (prepare2L_static l 0).2.1 y hy)⟩

/-! ### Batch read semantics (`quota2L k` rows × `64` words) -/

structure BatchInput2L (k : Fin 2) (r : Reader2L c π L) (root : Digest)
    (pos : Fin (quota2L k) → Nat) (rows : Fin (quota2L k) → ByteArray) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  ptr : rd M r.slot = toWord r.start
  slot : r.slot < sampleBase2L
  base : XB.mem6B ≤ r.base
  index : ∀ a < L.length, rd M (r.base + a) = r.index a
  sep : rd M crSep = toWord (posE4 r.start L r.cutoff)
  rootWords : Layer.savedRoot M = lanes root
  positions : ∀ j, rd M (Rows.positions + j.val) = toWord (pos j)
  reads : ∀ j, Reads2L (tree2L k) r root (pos j) (rows j)

structure BatchState2L (k : Fin 2) (rows : Fin (quota2L k) → ByteArray)
    (M : Mem) (n : Nat) (v : St) : Prop where
  inv : Inv v.M
  size : v.M.size = M.size
  regsEq : ∀ z ∈ [crSep, 212, 213, 214, 215], rd v.M z = rd M z
  pos : rd v.M 197 = toWord (Rows.positions + n)
  dst : rd v.M crWA = toWord (sampleStart2L k n)
  outside : ∀ z, regs ≤ z → (z < sampleBase2L ∨ sampleStart2L k n ≤ z) → rd v.M z = rd M z
  data : ∀ j : Fin (quota2L k), j.val < n → ∀ i < 64,
    rd v.M (sampleStart2L k j.val + i) = (Layer.little (rows j) (8 * i) 8).toUInt64.toBitVec

theorem batch2L_initial (k : Fin 2) (rows : Fin (quota2L k) → ByteArray)
    (I : Array Word) (s : St) (hs : Inv s.M) :
    let u := semXIR I (batchStart2L k) s
    rd u.M 198 = toWord (quota2L k) ∧
    BatchState2L k rows s.M 0 ⟨entryK 196 198 (toWord (quota2L k)) u.M, u.o⟩ := by
  let u := semXIR I (batchStart2L k) s
  have hw : WF (batchStart2L k) := by simp [batchStart2L, WF, Prim.dst, crWA]
  have hm : Inv u.M := inv_sem I hw hs
  have he := fun {i : Nat} => entryK_frame (i := i) (c := 196) (n := 198) (K := toWord (quota2L k)) u.M
  have hr : rd u.M 198 = toWord (quota2L k) ∧ rd u.M 197 = toWord Rows.positions ∧
      rd u.M crWA = toWord sampleBase2L := by
    unfold u batchStart2L
    rw [kc_blk_rd (by simp [Prim.dst, crWA]) I s hs.1]
    simp [kcEval, kcStep, upd, crWA]
  dsimp only
  have hsize : u.M.size = s.M.size := size_sem ..
  refine And.intro hr.1 ?_
  constructor <;> dsimp only
  · exact inv_entryK (c := 196) (n := 198) (K := toWord (quota2L k)) hm (by decide)
  · exact (size_entryK ..).trans hsize
  · intro z hz
    refine (he (i := z) ?_ ?_).trans (frame I _ s hw hs z ?_ ?_) <;>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz <;>
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp +decide [batchStart2L, Writes, Prim.dst]
  · rw [Nat.add_zero]
    exact (he (i := 197) (by decide) (by decide)).trans hr.2.1
  · refine (he (i := crWA) (by decide) (by decide)).trans ?_
    simpa [sampleStart2L] using hr.2.2
  · intro z hz _
    refine (he (i := z) ?_ ?_).trans
      (hframe I (batchStart2L k) s (by simp [batchStart2L, Lo, Prim.dst, regs, crWA]) z hz) <;>
      unfold regs at hz <;> simp [cTmp] <;> omega
  · intro j hj; exact False.elim (Nat.not_lt_zero _ hj)

theorem batch2L_step {k : Fin 2} {r : Reader2L c π L} {root : Digest}
    {pos : Fin (quota2L k) → Nat} {rows : Fin (quota2L k) → ByteArray} {M : Mem}
    (h : BatchInput2L k r root pos rows M)
    (j : Nat) (s : St) (hj : j < quota2L k) (v : BatchState2L k rows M j s) :
    BatchState2L k rows M (j + 1) (decS 196 (semXIR (crTape c π L)
      (.seq Layer.loadCursor (routedRead2L (tree2L k) r.base r.slot)) s)) := by
  let I := crTape c π L
  let u := semXIR I Layer.loadCursor s
  let a := routedRead2L (tree2L k) r.base r.slot
  let t := semXIR I a u
  rw [semXIR_seq]
  change BatchState2L k rows M (j + 1) (decS 196 t)
  obtain ⟨wf, lo, _, _, nw⟩ := Layer.recall_static
  have high := hframeK I Layer.loadCursor s lo
  have low := frame I Layer.loadCursor s wf v.inv
  have hq := (quota2L_bound k).1
  obtain ⟨hb, _, _, hpos, hstop, h1, h2, _⟩ := limits2L k
  have he : sampleStart2L k (quota2L k) < XB.mem6B := by
    unfold sampleStop2L at hstop; omega
  have hstep : sampleStart2L k (j + 1) = sampleStart2L k j + 64 := start2L_step k j
  have last : sampleStart2L k j + 64 < XB.mem6B := by
    rw [← hstep]
    exact lt_of_le_of_lt (start2L_mono k hj) he
  have first : sampleBase2L ≤ sampleStart2L k j := Nat.le_add_right ..
  have addr : regs ≤ Rows.positions + j ∧ Rows.positions + j < sampleBase2L := by
    have : regs ≤ Rows.positions := by decide
    omega
  have small : XB.mem6B + 66 < 2^64 := by decide
  have ux : u.M.size = M.size := (size_sem ..).trans v.size
  obtain ⟨cur, inc, dig⟩ := Layer.recall_sem I s v.inv (Rows.positions + j) (by omega) v.pos
  have hu : Primed2L r root (pos ⟨j, hj⟩) u := by
    refine ⟨inv_sem I wf v.inv, ?_, ?_, ?_, ?_, ?_⟩
    · exact (high _ r.hs).trans ((v.outside _ r.hs (.inl h.slot)).trans h.ptr)
    · exact (low crSep (by decide) (nw _ (.inr (by decide)))).trans
        ((v.regsEq crSep (by simp)).trans h.sep)
    · intro i hi
      have hbi := r.hb.trans (Nat.le_add_right r.base i)
      exact (high _ hbi).trans ((v.outside _ hbi (.inr (by have := h.base; omega))).trans (h.index i hi))
    · exact cur.trans ((v.outside _ addr.1 (.inl addr.2)).trans (h.positions ⟨j, hj⟩))
    · refine dig.trans (Eq.trans ?_ h.rootWords)
      simp only [Layer.savedRoot, v.regsEq 212 (by simp), v.regsEq 213 (by simp),
        v.regsEq 214 (by simp), v.regsEq 215 (by simp)]
  obtain ⟨ht, hd, words, fr⟩ := routedRead2L_sem (tree2L k) r _ root _ (h.reads ⟨j, hj⟩) u hu
    (sampleStart2L k j) (hb.trans first) (by omega) (by have := h.mem; omega)
    ((low crWA (by decide) (nw _ (.inl rfl))).trans v.dst)
  obtain ⟨wa, _, _, _, _, fa⟩ := routedRead2L_static (tree2L k) r.base r.slot 0
  have keep (z : Nat) (hz : 186 ≤ z) (hz' : z < regs) (hne : 196 ≠ z) :
      rd (decS 196 t).M z = rd u.M z :=
    (rd_decS hne t).trans (frame I a u wa hu.inv z hz' (fa z hz))
  have outside (z : Nat) (hz : regs ≤ z) (ho : z < sampleStart2L k j ∨ sampleStart2L k j + 64 ≤ z) :
      rd (decS 196 t).M z = rd s.M z :=
    (rd_decS (by unfold regs at hz; omega : 196 ≠ z) t).trans ((fr z hz ho).trans (high z hz))
  constructor
  · exact inv_decS (s := t) ht (by decide)
  · simp only [size_decS, t, size_sem, ux]
  · intro z hz
    refine (keep z ?_ ?_ ?_).trans ((low z ?_ (nw z (.inr ?_))).trans (v.regsEq z hz)) <;>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz <;>
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [← Nat.add_assoc]
    exact (keep 197 (by decide) (by decide) (by decide)).trans inc
  · rw [hstep]
    exact (rd_decS (by decide : 196 ≠ crWA) t).trans hd
  · intro z hz ho
    exact (outside z hz (by omega)).trans (v.outside _ hz (by omega))
  · intro i hi n hn
    by_cases eq : i.val = j
    · have eq' : i = ⟨j, hj⟩ := Fin.ext eq
      subst i
      exact (rd_decS (i := sampleStart2L k j + n) (c := 196)
        (by unfold regs at hb; omega) t).trans (words n hn)
    · have hi' : i.val < j := by omega
      have hi'' := start2L_mono k (show i.val + 1 ≤ j from hi')
      rw [start2L_step] at hi''
      dsimp only [width2L] at hi''
      have hlo : regs ≤ sampleStart2L k i.val + n := (hb.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
      exact (outside _ hlo (.inl (by omega))).trans (v.data i hi' n hn)

theorem batch2L_sem {k : Fin 2} {r : Reader2L c π L} {root : Digest}
    {pos : Fin (quota2L k) → Nat} {rows : Fin (quota2L k) → ByteArray} {M : Mem}
    (h : BatchInput2L k r root pos rows M) (s : St) (hs : Inv s.M) (hm : s.M = M) :
    BatchState2L k rows M (quota2L k) (semXIR (crTape c π L) (batch2L k r.base r.slot) s) := by
  subst hm
  let I := crTape c π L
  obtain ⟨hr, hinit⟩ := batch2L_initial k rows I s hs
  rw [batch2L, semXIR_seq]
  exact loopK_run I _ (BatchState2L k rows s.M) _
    (inv_sem I (by simp [batchStart2L, WF, Prim.dst, crWA]) hs)
    (by decide) (by decide) (by decide) hr (by have := (quota2L_bound k).1; omega) hinit (batch2L_step h)

end Packed674.S2.Path2L
