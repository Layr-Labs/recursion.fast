import ProjectedTapeWords

section
-- ProjectedLookup
set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

/-- The log's first projected preimage. Under the soundness invariant there
is at most one, regardless of the entry order in the full-width index. -/
def projectedIdx (L : Log) (d : Digest) : Option Nat :=
  L.findIdx? fun entry => decide (logicalAnswer entry = d)

theorem projected_lookup_pure {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size+7)/8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    {X : Nat → Word} (ordered : Sorted4 pL (extractorInput c π L).toArray L X)
    (hn : (L.map logicalAnswer).Nodup) (t : Digest) (trimmed : trimDigest t = t) :
    let I := (extractorInput c π L).toArray
    let search := ltT I X (lanes t)
    ∀ b ≤ L.length, (∀ a < b, search a = true) →
      (∀ a, b ≤ a → a < L.length → search a = false) →
      (∀ k, projectedIdx L t = some k → b < L.length ∧ X b = toWord (posE4 pL L k)) ∧
      (projectedIdx L t = none → ∀ a < L.length, ∃ k, ∃ hk : k < L.length,
        X a = toWord (posE4 pL L k) ∧ logicalAnswer L[k] ≠ t) := by
  dsimp only
  let I := (extractorInput c π L).toArray
  have answers (a : Nat) (ha : a < L.length) :
      ∃ k, ∃ hk : k < L.length, X a = toWord (posE4 pL L k) ∧ ansW I (X a) = lanes L[k].2 := by
    obtain ⟨k,hk,e⟩ := ordered.cov a ha
    exact ⟨k,hk,e,by rw [e]; exact ansW_entry4 c π L hs hq ht hk⟩
  intro b hb lo hi
  constructor
  · intro k found
    obtain ⟨hk,label,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    simp only [decide_eq_true_eq] at label
    obtain ⟨a,ha,entry⟩ := ordered.all k hk
    have aAns : ansW I (X a) = lanes L[k].2 := by rw [entry]; exact ansW_entry4 c π L hs hq ht hk
    have haFalse : ltT I X (lanes t) a = false := by
      rw [ltT,aAns,trimmed_lex_compare _ _ trimmed, show trimDigest L[k].2 = t from label,lexW_irrefl]
    have before (j : Nat) (hj : j < a) : ltT I X (lanes t) j = true := by
      obtain ⟨l,hl,key,ans⟩ := answers j (hj.trans ha)
      have lex := ordered.srt j a hj ha
      rw [keyLt,keyW_eq,keyW_eq,lexW_append _ _ (by rw [ansW_length,ansW_length]), ans,aAns] at lex
      have diffIndex : l ≠ k := by
        intro e
        subst l
        have bad := ordered.srt j a hj ha
        rw [key,entry,keyLt,lexW_irrefl] at bad
        exact Bool.noConfusion bad
      have diff : logicalAnswer L[l] ≠ logicalAnswer L[k] := by
        intro e
        apply diffIndex
        exact (List.Nodup.getElem_inj_iff hn (hi := by simpa using hl) (hj := by simpa using hk)).mp
          (by simpa using e)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at lex
      rcases lex with less | ⟨same,_⟩
      · rw [ltT,ans,← label]
        exact projected_before less diff
      · exact (diff (congrArg trimDigest (packBytes_digest_inj same))).elim
    have ordered₁ : b ≤ a := by
      by_contra h
      have bad := lo a (by omega)
      rw [haFalse] at bad
      contradiction
    have ordered₂ : a ≤ b := by
      by_contra h
      have bad := before b (by omega)
      rw [hi b le_rfl (by omega)] at bad
      contradiction
    rw [Nat.le_antisymm ordered₁ ordered₂]
    exact ⟨ha,entry⟩
  · intro none a ha
    obtain ⟨k,hk,e,_⟩ := answers a ha
    refine ⟨k,hk,e,?_⟩
    have miss := List.findIdx?_eq_none_iff.mp none L[k] (List.getElem_mem hk)
    simpa only [decide_eq_false_iff_not] using miss

end Multiproof.TruncatedMerkle

end

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

/-- Compare the fourth word using its projected value. The target register
already holds the projected child label, so the search itself stays unchanged. -/
def eqProjectedWord : XIR :=
  .seq (.blk [.const rKc 3, .op .add rAd rPa rKc]) (.seq (.input rKa rAd)
    (.blk [.const rKc trimBits, .op .shr rKa rKa rKc, .op .shl rKa rKa rKc,
      .op .eq rH rKa rQ3, .op .and rFd rFd rH]))

theorem eqProjectedWord_sem (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I eqProjectedWord s).M rFd = XOp.and.eval (rd s.M rFd)
      (XOp.eq.eval (wordLabel (I.getD (rd s.M rPa + 3).toNat 0)) (rd s.M rQ3)) := by
  have size := hM.1
  simp only [regs] at size
  simp only [eqProjectedWord, semXIR, runPrims, List.foldl, Prim.run,
    rKc, rAd, rPa, rKa, rH, rFd, rQ3]
  simp (disch := first | decide | omega | (simp only [size_set]; omega)) only [rd_set_self,rd_set_ne]
  rfl

theorem wf_eqProjectedWord : WF eqProjectedWord := by
  simp +decide [eqProjectedWord, WF, Prim.dst, rKc, rAd, rKa, rH, rFd]

theorem eqProjectedWord_frame (I : Array Word) (s : St) (hM : Inv s.M) {q : Nat}
    (hq : q ∈ [rPa] ++ srL) :
    rd (semXIR I eqProjectedWord s).M q = rd s.M q :=
  frame I _ s wf_eqProjectedWord hM q
    ((by decide : ∀ i ∈ [rPa] ++ srL, i < regs) q hq)
    (by
      simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [eqProjectedWord,Writes,Prim.dst,rKc,rAd,rKa,rH,rFd,rPa,rLo,rLn,rN,rQ0,rQ1,rQ2,rQ3])

def lanesLabel (a : List Word) : List Word := a.take 3 ++ [wordLabel (a.getD 3 0)]

theorem lanesLabel_digest (d : Digest) : lanesLabel (lanes d) = lanes (trimDigest d) := by
  unfold lanesLabel lanes
  conv_lhs => arg 1; arg 2; rw [cr_pk_digest_eq4 d]
  rw [cr_pk_digest_eq4 (trimDigest d), packed_trim_early _ (by decide : 0 < 3),
    packed_trim_early _ (by decide : 1 < 3), packed_trim_early _ (by decide : 2 < 3), packed_trim_last]
  rfl

theorem decide_lanesLabel (A : List Word) (hA : A.length = 4) (t0 t1 t2 t3 : Word) (p : Bool) :
    (p && decide (A.getD 0 0 = t0) && decide (A.getD 1 0 = t1) && decide (A.getD 2 0 = t2) &&
      decide (wordLabel (A.getD 3 0) = t3)) = (p && decide (lanesLabel A = [t0,t1,t2,t3])) := by
  match A, hA with
  | [a0,a1,a2,a3], _ => simp [lanesLabel,Bool.and_assoc]

def foundProjectedIR (bX : Nat) : XIR :=
  .seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.seq (.load rX rAd)
    (.seq (aposIR rPa rX) (.seq (.blk [.op .ltu rFd rLo rN]) (.seq (eqTWord 0 rQ0)
      (.seq (eqTWord 1 rQ1) (.seq (eqTWord 2 rQ2) eqProjectedWord))))))

def lookProjectedIR (bX pL : Nat) : XIR :=
  .seq (lookPre4 pL) (.seq (.loopK rCB rNB 64 (bsBody4 bX)) (foundProjectedIR bX))

theorem foundProjectedIR_sem {bX : Nat} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (I : Array Word) (s : St) (hM : Inv s.M) {n lo len : ℕ} {T : List Word}
    (hR : SRegs s.M n lo len T) (hlo : lo ≤ n) (hn : n < 2 ^ 62) :
    rd (semXIR I (foundProjectedIR bX) s).M rFd =
      bW (decide (lo < n) && decide (lanesLabel (ansW I (rd s.M (bX + lo))) = T)) ∧
    rd (semXIR I (foundProjectedIR bX) s).M rLo = toWord lo := by
  have hs := hM.1
  simp only [regs] at hs
  set x := rd s.M (bX + lo)
  -- the address and the load
  have hwf1 : WF (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc])
      (.load rX rAd)) := by simp +decide [WF, Prim.dst, rKc, rAd, rX, and_true]
  have hx1 : rd (semXIR I (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc])
      (.load rX rAd)) s).M rX = x := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, rX]; (clear * - hs; omega))]
    simp (disch := first | decide | (simp only [size_set, rKc, rAd]; (clear * - s bX n lo hs; omega))) only [rd_set_self,
      rd_set_ne]
    rw [hR.lo, show XOp.add.eval (toWord lo) (BitVec.ofNat 64 bX) = toWord (lo + bX) from
      add_toWord _ _, toNat_toWord (by (clear * - hbX2 hlo hn; omega)), rd_set_ne (by simp only [rAd, regs] at hbX ⊢; (clear * - hbX hbX2; omega)),
      rd_set_ne (by simp only [rKc, regs] at hbX ⊢; (clear * - hbX hbX2; omega)), show lo + bX = bX + lo by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  have hR1 := hR.sem (I := I) hM hwf1 (by
    simp +decide [srL, Writes, Prim.dst, rKc, rAd, rX, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp, forall_eq,
      exists_eq_left, or_false, and_true])
  have hM1 := inv_sem I hwf1 hM
  have e : semXIR I (foundProjectedIR bX) s = semXIR I (.seq (aposIR rPa rX) (.seq (.blk [.op .ltu rFd rLo rN])
      (.seq (eqTWord 0 rQ0) (.seq (eqTWord 1 rQ1) (.seq (eqTWord 2 rQ2) eqProjectedWord)))))
      (semXIR I (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc])
        (.load rX rAd)) s) := rfl
  rw [e]
  generalize semXIR I (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc])
      (.load rX rAd)) s = s1 at hx1 hR1 hM1
  -- the answer position
  rw [semXIR_seq]
  have ha2 := aposIR_sem I s1 hM1 (.inl ⟨rfl, rfl⟩)
  rw [hx1] at ha2
  have hR2 := hR1.sem (I := I) (P := aposIR rPa rX) hM1 wf_aposIR' (by
    simp only [srL, aposIR, ceil8Ps, Writes, List.cons_append, List.nil_append]; decide)
  have hM2 := inv_sem I wf_aposIR' hM1
  generalize semXIR I (aposIR rPa rX) s1 = s2 at ha2 hR2 hM2
  -- `lo < n`
  rw [semXIR_seq]
  have hs2 := hM2.1
  simp only [regs] at hs2
  have hwf3 : WF (.blk [.op .ltu rFd rLo rN]) := by simp +decide [WF, Prim.dst, rFd]
  have hf3 : rd (semXIR I (.blk [.op .ltu rFd rLo rN]) s2).M rFd = bW (decide (lo < n)) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rFd]; (clear * - hs2; omega)), hR2.lo, hR2.n, ltW_toWord (by (clear * - hlo hn; omega)) (by (clear * - hn; omega))]
  have hfr3 : ∀ q ∈ [rPa] ++ srL, rd (semXIR I (.blk [.op .ltu rFd rLo rN]) s2).M q =
      rd s2.M q := fun q hq => by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_ne ((by decide : ∀ r ∈ [rPa] ++ srL, rFd ≠ r) q hq)
  have hM3 := inv_sem I hwf3 hM2
  generalize semXIR I (.blk [.op .ltu rFd rLo rN]) s2 = s3 at hf3 hfr3 hM3
  have step : ∀ (s' : St), Inv s'.M → (∀ q ∈ [rPa] ++ srL, rd s'.M q = rd s2.M q) →
      ∀ (w r : ℕ) (p : Bool), w < 4 → (r = rQ0 ∨ r = rQ1 ∨ r = rQ2 ∨ r = rQ3) →
      rd s'.M rFd = bW p →
      rd (semXIR I (eqTWord w r) s').M rFd = bW (p && decide ((ansW I x).getD w 0 = rd s2.M r)) ∧
      Inv (semXIR I (eqTWord w r) s').M ∧
      (∀ q ∈ [rPa] ++ srL, rd (semXIR I (eqTWord w r) s').M q = rd s2.M q) :=
    fun s' hM' hq w r p hw hr hf => by
      have hrq : rd s'.M r = rd s2.M r := hq r (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
      refine ⟨?_, inv_sem I (wf_eqTWord w r) hM', fun q hqm => by
        rw [eqTWord_frame I s' hM' w r hqm, hq q hqm]⟩
      rw [eqTWord_sem I s' hM' hr, hf, hrq, hq rPa (by decide), ha2, ansW_getD I x hw, eq_bW,
        bW_and]
  rw [semXIR_seq]
  obtain ⟨f0, m0, q0⟩ := step s3 hM3 hfr3 0 rQ0 _ (by decide) (.inl rfl) hf3
  generalize semXIR I (eqTWord 0 rQ0) s3 = s4 at f0 m0 q0
  rw [semXIR_seq]
  obtain ⟨f1, m1, q1⟩ := step s4 m0 q0 1 rQ1 _ (by decide) (.inr (.inl rfl)) f0
  generalize semXIR I (eqTWord 1 rQ1) s4 = s5 at f1 m1 q1
  rw [semXIR_seq]
  obtain ⟨f2, m2, q2⟩ := step s5 m1 q1 2 rQ2 _ (by decide) (.inr (.inr (.inl rfl))) f1
  generalize semXIR I (eqTWord 2 rQ2) s5 = s6 at f2 m2 q2
  have f3 : rd (semXIR I eqProjectedWord s6).M rFd =
      bW (decide (lo < n) && decide ((ansW I x).getD 0 0 = rd s2.M rQ0) &&
        decide ((ansW I x).getD 1 0 = rd s2.M rQ1) && decide ((ansW I x).getD 2 0 = rd s2.M rQ2) &&
        decide (wordLabel ((ansW I x).getD 3 0) = rd s2.M rQ3)) := by
    rw [eqProjectedWord_sem I s6 m2, f2, q2 rPa (by decide), ha2,
      q2 rQ3 (by decide), eq_bW, bW_and]
    have answer := ansW_getD I x (by decide : 3 < 4)
    change (ansW I x).getD 3 0 = I.getD (aposW I x + 3).toNat 0 at answer
    rw [answer]
  refine ⟨?_, by rw [eqProjectedWord_frame I s6 m2 (by decide),q2 rLo (by decide),hR2.lo]⟩
  rw [f3, ← hR2.q, decide_lanesLabel _ (ansW_length I x)]

theorem lookProjectedIR_sem {bX pL : Nat} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60) (I : Array Word) (s : St) (hM : Inv s.M) {n : ℕ} {T : List Word}
    {X : ℕ → Word} (hn : I.getD pL 0 = toWord n) (hn2 : n < 2 ^ 62)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = T)
    (hX : ∀ a < n, rd s.M (bX + a) = X a) :
    rd (semXIR I (lookProjectedIR bX pL) s).M rLo = toWord (bsRun (ltT I X T) 64 (0, n)).1 ∧
    rd (semXIR I (lookProjectedIR bX pL) s).M rFd = bW (decide ((bsRun (ltT I X T) 64 (0, n)).1 < n) &&
      decide (lanesLabel (ansW I (rd s.M (bX + (bsRun (ltT I X T) 64 (0, n)).1))) = T)) ∧
    ∀ x, regs ≤ x → rd (semXIR I (lookProjectedIR bX pL) s).M x = rd s.M x := by
  have hs := hM.1
  simp only [regs] at hs
  have hwf0 : WF (lookPre4 pL) := by simp +decide [lookPre4, readAt, WF, Prim.dst, rN, rA, rLo, rLn,
    rNB, and_true]
  have hlo0 : Lo (lookPre4 pL) := by simp +decide [lookPre4, readAt, Lo, Prim.dst, regs, rN, rA, rLo,
    rLn, rNB, and_true]
  have hR0 : SRegs (semXIR I (lookPre4 pL) s).M n 0 n T ∧ rd (semXIR I (lookPre4 pL) s).M rNB = 64 := by
    have hN := rd_readAt I s hM (d := rN) (pos := pL) (by decide) (by (clear * - hpL; omega))
    have hwfr : WF (readAt rN pL) := by simp +decide [readAt, WF, Prim.dst, rN, rA, and_true]
    have hM' := inv_sem I hwfr hM
    have hq' : [rd (semXIR I (readAt rN pL) s).M rQ0, rd (semXIR I (readAt rN pL) s).M rQ1,
        rd (semXIR I (readAt rN pL) s).M rQ2, rd (semXIR I (readAt rN pL) s).M rQ3] = T := by
      have hf := fun r (hr : r ∈ [rQ0, rQ1, rQ2, rQ3]) => Lvm.X.frame I _ s hwfr hM r
        ((by decide : ∀ r ∈ [rQ0, rQ1, rQ2, rQ3], r < regs) r hr) (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> simp +decide [readAt, Writes, Prim.dst, rN,
            rA, rQ0, rQ1, rQ2, rQ3, or_false])
      rw [hf rQ0 (by simp), hf rQ1 (by simp), hf rQ2 (by simp), hf rQ3 (by simp)]
      exact hT
    rw [hn] at hN
    rw [lookPre4, semXIR_seq]
    generalize semXIR I (readAt rN pL) s = s' at hN hM' hq'
    have hs' := hM'.1
    simp only [regs] at hs'
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLo, rLn, rNB]; (clear * - s' bX pL s n hs'; omega))) only
      [rd_set_self, rd_set_ne]
    · rfl
    · rw [hN, or_self_eval]
    · exact hN
    · exact hq'
  have hM0 := inv_sem I hwf0 hM
  have hH0 := hframe I (lookPre4 pL) s hlo0
  rw [lookProjectedIR, semXIR_seq, semXIR_seq]
  generalize semXIR I (lookPre4 pL) s = s0 at hR0 hM0 hH0
  obtain ⟨hR0, hB0⟩ := hR0
  have e : semXIR I (.loopK rCB rNB 64 (bsBody4 bX)) s0 =
      iterL (semXIR I (bsBody4 bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ := by
    simp only [semXIR, entryKB hM0 hB0]
    rfl
  rw [e]
  have hE : ∀ i, i ≠ rCB → i ≠ cTmp → rd (entryK rCB rNB 64 s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME : Inv (entryK rCB rNB 64 s0.M) := inv_of_frame hM0 (size_entryK ..)
    fun i hi => hE i (by simp only [rCB]; (clear * - hi; omega)) (by simp only [cTmp]; (clear * - hi; omega))
  have hRE : SRegs (entryK rCB rNB 64 s0.M) n 0 n T :=
    ⟨(hE _ (by decide) (by decide)).trans hR0.lo, (hE _ (by decide) (by decide)).trans hR0.len,
      (hE _ (by decide) (by decide)).trans hR0.n, by
        rw [hE rQ0 (by decide) (by decide), hE rQ1 (by decide) (by decide),
          hE rQ2 (by decide) (by decide), hE rQ3 (by decide) (by decide)]; exact hR0.q⟩
  have hHE : ∀ x, regs ≤ x → rd (entryK rCB rNB 64 s0.M) x = rd s.M x := fun x hx => by
    rw [hE x (by (clear * - hx; (try simp only [rCB, regs] at *); omega)) (by (clear * - hx; (try simp only [cTmp, regs] at *); omega)),
      hH0 x hx]
  obtain ⟨l1, l2, l3⟩ := bsLoop4 hbX hbX2 hpL I (X := X) hn2 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ 0 n (by dsimp only; exact hME) (by dsimp only; exact hRE)
    (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - n; omega))) (fun a ha => by rw [hHE (bX + a) (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hX a ha])
  generalize iterL (semXIR I (bsBody4 bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ = s1 at l1 l2 l3
  have hle := bsRun_le (p := ltT I X T) (n := n) 64 0 n (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - n; omega)))
  obtain ⟨f1, f2⟩ := foundProjectedIR_sem hbX hbX2 I s1 l1 l2 (le_trans (Nat.le_add_right _ _) hle) hn2
  have hH1 : ∀ x, regs ≤ x → rd s1.M x = rd s.M x := fun x hx => (l3 x hx).trans (hHE x hx)
  refine ⟨f2, ?_, fun x hx => (hframe I (foundProjectedIR bX) s1 (by
    simp +decide [foundProjectedIR, aposIR, ceil8Ps, eqTWord, eqProjectedWord, Lo, Prim.dst, regs, rKc, rAd, rX, rQL,
      rT2, rPa, rFd, rKa, rH, and_true, List.cons_append, List.nil_append]) x hx).trans (hH1 x hx)⟩
  rw [f1, hH1 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega))]


theorem wf_lookProjectedIR (bX pL : Nat) : WF (lookProjectedIR bX pL) := by
  have old := cr_wf_look bX pL
  rw [lookIR4_eq] at old
  refine ⟨old.1,old.2.1,?_⟩
  simp +decide [foundProjectedIR,eqProjectedWord,eqTWord,aposIR,ceil8Ps,WF,Prim.dst,
    rKc,rAd,rX,rPa,rFd,rKa,rH,rQL,rT2]

theorem nw_lookProjectedIR (bX pL : Nat) {r : Nat} (hr : 117 ≤ r) :
    ¬ Writes (lookProjectedIR bX pL) r := by
  simp [lookProjectedIR,lookPre4,bsBody4,ansLtIR,cmpTWord,foundProjectedIR,
    eqProjectedWord,eqTWord,aposIR,ceil8Ps,readAt,Writes,Prim.dst,rN,rA,rLo,rLn,rNB,rKc,rHf,rMd,
    rAd,rX,rPa,rKa,rF,rG,rH,rFd,rQL,rT2,rQ0,rQ1,rQ2,rQ3,cTmp,rCB]
  omega

theorem projected_cr_look_spec {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) (t : Digest)
    (fixed : trimDigest t = t) (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes t.toList) :
    (∀ k, projectedIdx L t = some k → ∃ b < L.length,
      rd (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M rLo = toWord b ∧
      rd (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (projectedIdx L t = none → rd (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M rFd = 0) ∧
    (∀ x, regs ≤ x → rd (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M x = rd s.M x) ∧
    Inv (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M ∧
    (∀ r, 117 ≤ r → r < regs → rd (semXIR (crTape c π L) (lookProjectedIR bX pL) s).M r = rd s.M r) := by
  set I := crTape c π L with hI
  obtain ⟨l1, l2, l3⟩ := lookProjectedIR_sem hbX hbX2 hpL I s hM (n := L.length) (X := Xi) (cr_tp_posL hD)
    hD.small hT hXs
  have hmono := (lookup_pure4 c π L hD.hs hD.hq hD.ht hX t).1
  have hpure := projected_lookup_pure c π L hD.hs hD.hq hD.ht hX hlabels t fixed
  obtain ⟨b1, b2, b3⟩ := bsRun_spec (p := ltT I Xi (packBytes t.toList)) (n := L.length)
    (by have := hD.small; (clear * - this; omega)) hmono
  obtain ⟨hsome, hnone⟩ := hpure _ b1 b2 b3
  refine ⟨fun k hk => ?_, fun hk => ?_, l3, inv_sem I (wf_lookProjectedIR bX pL) hM,
    fun r hr hr2 => frame I _ s (wf_lookProjectedIR bX pL) hM r hr2 (nw_lookProjectedIR bX pL hr)⟩
  · obtain ⟨hb, e⟩ := hsome k hk
    obtain ⟨hkl, hkc, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    simp only [decide_eq_true_eq] at hkc
    change trimDigest L[k].2 = t at hkc
    refine ⟨_, hb, l1, ?_, e⟩
    rw [l2, hXs _ hb, e, ansW_entry4 c π L hD.hs hD.hq hD.ht hkl]
    change bW (decide (_ < L.length) && decide (lanesLabel (lanes L[k].2) = lanes t)) = 1
    rw [lanesLabel_digest, hkc]
    simp [hb, bW]
  · rw [l2]
    by_cases hb : (bsRun (ltT I Xi (packBytes t.toList)) 64 (0, L.length)).1 < L.length
    · rw [hXs _ hb]
      obtain ⟨k,hkl,e,miss⟩ := hnone hk _ hb
      rw [e,ansW_entry4 c π L hD.hs hD.hq hD.ht hkl]
      change bW (decide (_ < L.length) && decide (lanesLabel (lanes L[k].2) = lanes t)) = 0
      rw [lanesLabel_digest]
      have neq : lanes (trimDigest L[k].2) ≠ lanes t := fun eq => miss (packBytes_digest_inj eq)
      simp [hb, bW, neq]
    · simp [hb, bW]


end Multiproof.TruncatedMerkle
