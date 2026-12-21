import ShortFrontDenseIO

namespace ShortFrontAligned
open RecursionFast Lvm.X

/-- The logical tape and the physical overlay agree in the current state. -/
structure DenseState (physical virtual : Array Word) (s : St) : Prop where
  inv : Inv s.M
  tape : DenseTape physical virtual s
  scratch : DenseScratchZero s

theorem denseRegion_high (i : Nat) : regs ≤ denseBase + i := by
  change 256 ≤ 33488896 + i
  omega

theorem DenseState.frame {physical virtual : Array Word} {s : St} {p : XIR}
    (h : DenseState physical virtual s) (wf : WF p) (lo : Lo p)
    (hPos : ¬ Writes p rDensePos) (hTmp : ¬ Writes p rDenseTmp) (hAux : ¬ Writes p rDenseAux) :
    DenseState physical virtual (semXIR virtual p s) := by
  refine ⟨inv_sem _ wf h.inv, h.tape.transfer (fun i _ => hframe virtual p s lo _ (denseRegion_high i)), ?_⟩
  obtain ⟨a,b,c⟩ := h.scratch
  refine ⟨?_, ?_, ?_⟩
  · exact (Lvm.X.frame virtual p s wf h.inv rDensePos (by decide) hPos).trans a
  · exact (Lvm.X.frame virtual p s wf h.inv rDenseTmp (by decide) hTmp).trans b
  · exact (Lvm.X.frame virtual p s wf h.inv rDenseAux (by decide) hAux).trans c

theorem DenseState.input {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (d a : Nat) (hd : separate d) (ha : separate a)
    (lo : d < regs) (hw : 4 ≤ d) :
    DenseState physical virtual (semXIR physical (denseInput d a) s) := by
  rw [denseInput_exact physical virtual s d a h.inv h.tape h.scratch hd ha]
  rcases hd with ⟨hp, ht, hA⟩
  exact h.frame hw lo (Ne.symm hp) (Ne.symm ht) (Ne.symm hA)

def noTape : XIR → Prop
  | .input .. => False
  | .seq a b | .ite _ a b => noTape a ∧ noTape b
  | .loopK _ _ _ a | .loopT _ _ _ a => noTape a
  | _ => True

theorem sem_other_tape (I J : Array Word) (prog : XIR) (h : noTape prog) :
    semXIR I prog = semXIR J prog := by
  induction prog with
  | blk ps => rfl
  | store a s => rfl
  | load d a => rfl
  | out s => rfl
  | input d a => exact h.elim
  | seq f g hf hg =>
    funext s
    simp only [semXIR_seq, hf h.1, hg h.2]
  | ite c f g hf hg =>
    funext s
    simp only [semXIR_ite, hf h.1, hg h.2]
  | loopK c n cap f ih =>
    funext s
    simp only [semXIR, ih h]
  | loopT c n cap f ih =>
    funext s
    simp only [semXIR, ih h]

theorem DenseState.block {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (ps : List Prim)
    (regsOnly : ∀ p ∈ ps, 4 ≤ p.dst ∧ p.dst < regs ∧ separate p.dst) :
    DenseState physical virtual (semXIR virtual (.blk ps) s) := by
  apply h.frame
  · intro p mem
    exact (regsOnly p mem).1
  · intro p mem
    exact (regsOnly p mem).2.1
  · rintro ⟨p, mem, eq⟩
    exact (regsOnly p mem).2.2.1 eq
  · rintro ⟨p, mem, eq⟩
    exact (regsOnly p mem).2.2.2.1 eq
  · rintro ⟨p, mem, eq⟩
    exact (regsOnly p mem).2.2.2.2 eq

theorem denseQuery_exact (physical virtual : Array Word) (s : St) (h : DenseState physical virtual s) :
    semXIR physical denseQuery s = semXIR virtual qryIR s := by
  let pred : List Prim := [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh]
  let qPos : List Prim := [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]
  let header : XIR := .seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) (.load rE rAd4)
  let tail : List Prim := [.op .eq rZ rWd rE, .op .and rMt rMt rZ, .op .add rEo rEo cOne]
  let entry := semXIR virtual (.blk pred) s
  have hs : DenseState physical virtual entry := h.block pred (by
    simp +decide [pred, Prim.dst, separate, rKj, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have hr : DenseState physical virtual (semXIR virtual (.blk qPos) entry) := hs.block qPos (by
    simp +decide [qPos, Prim.dst, separate, rAd4, regs, rDensePos, rDenseTmp, rDenseAux])
  change semXIR physical (.seq (.blk pred)
      (.seq (.ite rZ header (.seq (.blk qPos) (denseInput rE rAd4))) (.blk tail))) s =
    semXIR virtual (.seq (.blk pred)
      (.seq (.ite rZ header (.seq (.blk qPos) (.input rE rAd4))) (.blk tail))) s
  simp only [semXIR_seq, sem_other_tape physical virtual (.blk pred) trivial,
    sem_other_tape physical virtual (.blk tail) trivial, semXIR_ite]
  change semXIR virtual (.blk tail) (if Lvm.X.rd entry.M rZ = 0 then
    semXIR physical (denseInput rE rAd4) (semXIR physical (.blk qPos) entry)
    else semXIR physical header entry) =
    semXIR virtual (.blk tail) (if Lvm.X.rd entry.M rZ = 0 then
    semXIR virtual (.input rE rAd4) (semXIR virtual (.blk qPos) entry)
    else semXIR virtual header entry)
  rw [sem_other_tape physical virtual (.blk qPos) trivial,
    denseInput_exact physical virtual _ _ _ hr.inv hr.tape hr.scratch (by unfold separate; decide) (by unfold separate; decide),
    sem_other_tape physical virtual header (by exact ⟨trivial, trivial⟩)]

theorem noTape_ans (n : Nat) : noTape (ansIR n) := by
  simp [noTape, ansIR, lastIR, recIR, recPre, st4IR, stNext, nextIR, nextPre]

theorem denseWord_exact (physical virtual : Array Word) (s : St) (n : Nat)
    (h : DenseState physical virtual s) :
    semXIR physical (denseWord n) s = semXIR virtual (wordIR n) s := by
  let flag : List Prim := [.const rKd 0, .op .eq rZ rEo rKd]
  let lt : List Prim := [.op .ltu rZ rQw rEo]
  let inc : List Prim := [.op .add rWp rWp cOne]
  let s0 := semXIR virtual (.input rWd rWp) s
  let entry := semXIR virtual (.blk flag) s0
  let body := semXIR virtual (.blk lt) entry
  have d : separate rWd := by unfold separate; decide
  have a : separate rWp := by unfold separate; decide
  have h0 : DenseState physical virtual s0 := by
    unfold s0
    rw [← denseInput_exact physical virtual s rWd rWp h.inv h.tape h.scratch d a]
    exact h.input rWd rWp d a (by decide) (by decide)
  have hEntry : DenseState physical virtual entry := h0.block flag (by
    simp +decide [flag, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have hBody : DenseState physical virtual body := hEntry.block lt (by
    simp +decide [lt, Prim.dst, separate, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  change semXIR physical (.seq (denseInput rWd rWp) (.seq (.blk flag)
    (.seq (.ite rZ lenIR (.seq (.blk lt) (.ite rZ (ansIR n) denseQuery))) (.blk inc)))) s =
    semXIR virtual (.seq (.input rWd rWp) (.seq (.blk flag)
      (.seq (.ite rZ lenIR (.seq (.blk lt) (.ite rZ (ansIR n) qryIR))) (.blk inc)))) s
  simp only [semXIR_seq, semXIR_ite, denseInput_exact physical virtual s rWd rWp h.inv h.tape h.scratch d a,
    sem_other_tape physical virtual (.blk flag) trivial, sem_other_tape physical virtual (.blk lt) trivial,
    sem_other_tape physical virtual (.blk inc) trivial, sem_other_tape physical virtual lenIR trivial,
    sem_other_tape physical virtual (ansIR n) (noTape_ans n)]
  rw [denseQuery_exact physical virtual body hBody]

theorem DenseState.record {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size) (p : Nat)
    (hp : p + 1 < 2^11) (hIndex : Lvm.X.rd s.M rPi = toWord p) :
    DenseState physical virtual (semXIR virtual recIR s) := by
  obtain ⟨_, _, _, _, heap, regsStable, inv⟩ := recIR_sem virtual s h.inv hp hIndex size
  refine ⟨inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    rw [heap _ (denseRegion_high j)]
    have absent : ¬ (ansB + 4 * p ≤ denseBase + j ∧ denseBase + j < ansB + 4 * p + 4) := by
      unfold ansB denseBase
      omega
    have absent' : ¬ (hB ≤ denseBase + j ∧ denseBase + j < hB + 4) := by
      unfold hB denseBase
      omega
    rw [if_neg absent, if_neg absent']
  · refine ⟨?_, ?_, ?_⟩
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.1
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.2.1
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.2.2

theorem last_pred_zero {I : Array Word} {s : St} (h : Inv s.M) (N : Nat)
    (hN : N < 2^64) (hP : N ≤ (Lvm.X.rd s.M rPi).toNat) :
    Lvm.X.rd (semXIR I (.blk (lastPs N)) s).M rZ = 0 := by
  simp only [semXIR, lastPs, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  have hS := h.1
  change 256 ≤ s.M.size at hS
  simp (disch := first | decide | omega |
    (simp only [size_set, rZ, rKd]; omega)) only [rd_set_self, rd_set_ne, size_set]
  simp only [XOp.eval, BitVec.lt_def, toNat_toWord hN, if_neg (Nat.not_lt_of_ge hP)]
  apply BitVec.eq_of_toNat_eq
  simp

theorem DenseState.last {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2^11) :
    DenseState physical virtual (semXIR virtual (lastIR n) s) := by
  let initial := semXIR virtual (.blk (lastPs n)) s
  have initialGood : DenseState physical virtual initial := h.block _ (by
    simp +decide [lastPs, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have initialSz : chEnd ≤ initial.M.size := by
    rw [show initial.M.size = s.M.size from size_sem ..]
    exact hs
  have index : Lvm.X.rd initial.M rPi = Lvm.X.rd s.M rPi := by
    unfold initial
    apply Lvm.X.frame virtual _ s
    · simp +decide [lastPs, WF, Prim.dst, rKd, rZ]
    · exact h.inv
    · decide
    · simp +decide [lastPs, Writes, Prim.dst, rKd, rZ, rPi]
  rw [lastIR_eq, semXIR_seq, semXIR_seq, semXIR_ite]
  change DenseState physical virtual (semXIR virtual (.blk [.const rEo 0])
    (if Lvm.X.rd initial.M rZ = 0 then semXIR virtual (.blk []) initial else semXIR virtual recIR initial))
  split
  · exact initialGood.block _ (by simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])
  · rename_i hz
    let p := (Lvm.X.rd s.M rPi).toNat
    have hp : p < n := by
      by_contra no
      exact hz (last_pred_zero h.inv n (by omega) (by omega))
    have hIdx : Lvm.X.rd initial.M rPi = toWord p := by
      rw [index]
      simp [p, toWord]
    exact (initialGood.record initialSz p (by omega) hIdx).block _ (by
      simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])

theorem DenseState.answers {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2^11) :
    DenseState physical virtual (semXIR virtual (ansIR n) s) := by
  let start := semXIR virtual (.blk ansPs) s
  have state : DenseState physical virtual start := h.block _ (by
    simp +decide [ansPs, setSPs, Prim.dst, separate, rKd, rZ, rKj, rMk5, rS0, rS1, rS2, rS3,
      regs, rDensePos, rDenseTmp, rDenseAux])
  have size : chEnd ≤ start.M.size := by
    rw [show start.M.size = s.M.size from size_sem ..]
    exact hs
  rw [ansIR, semXIR_seq, semXIR_ite]
  split
  · exact state.block _ (by simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])
  · exact state.last size n hn

theorem DenseState.word {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2^11) :
    DenseState physical virtual (semXIR virtual (wordIR n) s) := by
  let initialLoad := semXIR virtual (.input rWd rWp) s
  let w2 : List Prim := [.const rKd 0, .op .eq rZ rEo rKd]
  let check : List Prim := [.op .ltu rZ rQw rEo]
  let upd : List Prim := [.op .add rWp rWp cOne]
  have good : DenseState physical virtual initialLoad := h.frame
    (by simp +decide [WF, rWd]) (by simp +decide [Lo, rWd, regs])
    (by simp +decide [Writes, rWd, rDensePos]) (by simp +decide [Writes, rWd, rDenseTmp])
    (by simp +decide [Writes, rWd, rDenseAux])
  let before := semXIR virtual (.blk w2) initialLoad
  let after := semXIR virtual (.blk check) before
  have next : DenseState physical virtual before := good.block _ (by
    simp +decide [w2, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have checked : DenseState physical virtual after := next.block _ (by
    simp +decide [check, Prim.dst, separate, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have afterSize : chEnd ≤ after.M.size := by
    dsimp only [after, before, initialLoad]
    simp only [size_sem]
    exact hs
  change DenseState physical virtual
    (semXIR virtual (.seq (.input rWd rWp) (.seq (.blk w2)
      (.seq (.ite rZ lenIR (.seq (.blk check) (.ite rZ (ansIR n) qryIR))) (.blk upd)))) s)
  simp only [semXIR_seq, semXIR_ite]
  apply DenseState.block
  · split
    · split
      · exact checked.frame wf_qryIR lo_qryIR
          (by simp +decide [qryIR, Writes, Prim.dst, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDensePos])
          (by simp +decide [qryIR, Writes, Prim.dst, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDenseTmp])
          (by simp +decide [qryIR, Writes, Prim.dst, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDenseAux])
      · exact checked.answers afterSize n hn
    · exact next.frame wf_lenIR lo_lenIR
        (by simp +decide [lenIR, ceil8Ps, Writes, Prim.dst, rQw, rT1, rT2, rMt, rEo, rDensePos])
        (by simp +decide [lenIR, ceil8Ps, Writes, Prim.dst, rQw, rT1, rT2, rMt, rEo, rDenseTmp])
        (by simp +decide [lenIR, ceil8Ps, Writes, Prim.dst, rQw, rT1, rT2, rMt, rEo, rDenseAux])
  · simp +decide [upd, Prim.dst, separate, rWp, regs, rDensePos, rDenseTmp, rDenseAux]

theorem DenseState.keepRegister {physical virtual : Array Word} {s s' : St}
    (h : DenseState physical virtual s) (c : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) (size : s'.M.size = s.M.size)
    (same : ∀ i, c ≠ i → Lvm.X.rd s'.M i = Lvm.X.rd s.M i) : DenseState physical virtual s' := by
  refine ⟨⟨by rw [size]; exact h.inv.1, ?_⟩, h.tape.transfer ?_, ?_⟩
  · intro i hi'
    rw [same i (by omega)]
    exact h.inv.2 i hi'
  · intro j _
    exact same _ (by have hh := denseRegion_high j; omega)
  · exact ⟨(same _ sep.1).trans h.scratch.1, (same _ sep.2.1).trans h.scratch.2.1,
      (same _ sep.2.2).trans h.scratch.2.2⟩

theorem DenseState.dec {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (c : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) : DenseState physical virtual (decS c s) :=
  h.keepRegister c lo hi sep (size_decS c s) (fun _ h => rd_decS h s)

theorem DenseState.enter {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (c n : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) : DenseState physical virtual ⟨entryT c n s.M, s.o⟩ :=
  h.keepRegister c lo hi sep (size_entryT c n s.M) (fun _ h => entryT_frame s.M h)

theorem denseLoop_exact (physical virtual : Array Word) (dense plain : XIR) (c : Nat)
    (lo : 4 ≤ c) (hi : c < regs) (sep : separate c) (bound : Nat)
    (eq : ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      semXIR physical dense s = semXIR virtual plain s)
    (keep : ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      DenseState physical virtual (semXIR virtual plain s)) :
    ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      iterL (semXIR physical dense) c bound s = iterL (semXIR virtual plain) c bound s := by
  induction bound with
  | zero => intros; rfl
  | succ bound ih =>
    intro s good size
    simp only [iterL, eq s good size]
    apply ih
    · exact (keep s good size).dec c lo hi sep
    · simpa only [size_decS, size_sem] using size

theorem denseWords_exact (physical virtual : Array Word) (s : St) (n : Nat)
    (hn : n < 2^11) (good : DenseState physical virtual s) (size : chEnd ≤ s.M.size) :
    semXIR physical (.loopT rCC rCn5 ⟨0, 1, 1⟩ (denseWord n)) s =
      semXIR virtual (.loopT rCC rCn5 ⟨0, 1, 1⟩ (wordIR n)) s := by
  have sep : separate rCC := by unfold separate; decide
  simp only [semXIR]
  apply denseLoop_exact physical virtual _ _ rCC (by decide) (by decide) sep
  · exact fun s h _ => denseWord_exact physical virtual s n h
  · exact fun s h hs => h.word hs n hn
  · exact good.enter rCC rCn5 (by decide) (by decide) sep
  · simpa only [size_entryT] using size

theorem keepLoop {physical virtual : Array Word} (plain : XIR) (c : Nat)
    (lo : 4 ≤ c) (hi : c < regs) (sep : separate c) (bound : Nat)
    (keep : ∀ s : St, DenseState physical virtual s → DenseState physical virtual (semXIR virtual plain s)) :
    ∀ s : St, DenseState physical virtual s →
      DenseState physical virtual (iterL (semXIR virtual plain) c bound s) := by
  induction bound with
  | zero => intro s h; exact h
  | succ n ih =>
    intro s h
    exact ih _ ((keep s h).dec c lo hi sep)

theorem denseReadAt_exact (physical virtual : Array Word) (s : St)
    (d pos : Nat) (h : DenseState physical virtual s) (hd : separate d) :
    semXIR physical (denseReadAt d pos) s = semXIR virtual (readAt d pos) s := by
  let setAddress : XIR := .blk [.const rA (toWord pos)]
  let after := semXIR virtual setAddress s
  have hGood : DenseState physical virtual after := h.block _ (by
    simp +decide [Prim.dst, separate, rA, regs, rDensePos, rDenseTmp, rDenseAux])
  change semXIR physical (.seq setAddress (denseInput d rA)) s =
    semXIR virtual (.seq setAddress (.input d rA)) s
  rw [semXIR_seq, semXIR_seq, sem_other_tape physical virtual setAddress trivial]
  exact denseInput_exact physical virtual after d rA hGood.inv hGood.tape hGood.scratch hd (by unfold separate; decide)

theorem DenseState.readAt {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (d pos : Nat) (hd : separate d)
    (lo : 4 ≤ d) (hi : d < regs) :
    DenseState physical virtual (semXIR virtual (Lvm.X.readAt d pos) s) := by
  unfold Lvm.X.readAt
  rw [semXIR_seq]
  have next := h.block [.const rA (toWord pos)] (by
    simp +decide [Prim.dst, separate, rA, regs, rDensePos, rDenseTmp, rDenseAux])
  exact next.frame lo hi (Ne.symm hd.1) (Ne.symm hd.2.1) (Ne.symm hd.2.2)

theorem denseCntBody_exact (physical virtual : Array Word) (s : St) (h : DenseState physical virtual s) :
    semXIR physical denseCntBody s = semXIR virtual cntBody s := by
  rw [denseCntBody, cntBody, semXIR_seq, semXIR_seq,
    denseInput_exact physical virtual s rQL rP h.inv h.tape h.scratch
      (by unfold separate; decide) (by unfold separate; decide)]
  let b : XIR := .blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5,
    .op .add rP rP rKc])
  exact congrFun (sem_other_tape physical virtual b trivial) _

theorem DenseState.cntBody {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) : DenseState physical virtual (semXIR virtual Lvm.X.cntBody s) := by
  unfold Lvm.X.cntBody
  rw [semXIR_seq]
  have next : DenseState physical virtual (semXIR virtual (.input rQL rP) s) := h.frame
    (by simp +decide [WF, rQL]) (by simp +decide [Lo, rQL, regs])
    (by simp +decide [Writes, rQL, rDensePos]) (by simp +decide [Writes, rQL, rDenseTmp])
    (by simp +decide [Writes, rQL, rDenseAux])
  apply next.block
  simp +decide [ceil8Ps, Prim.dst, separate, rT1, rT2, rP, rKc, regs, rDensePos, rDenseTmp, rDenseAux]

set_option maxHeartbeats 1500000 in
theorem denseCnt_model (physical virtual : Array Word) (s : St) (pL : Nat)
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size) :
    semXIR physical (denseCnt pL) s = semXIR virtual (cntIR pL) s ∧
      DenseState physical virtual (semXIR virtual (cntIR pL) s) := by
  let start : XIR := .blk [.const rP (toWord (pL + 1))]
  let last : XIR := .blk [.const rKd (toWord (pL + 1)), .op .sub rCn5 rP rKd]
  let s0 := semXIR virtual start s
  have valid0 : DenseState physical virtual s0 := h.block _ (by
    simp +decide [Prim.dst, separate, rP, regs, rDensePos, rDenseTmp, rDenseAux])
  have rNSep : separate rN := by unfold separate; decide
  let s1 := semXIR virtual (readAt rN pL) s0
  have valid1 : DenseState physical virtual s1 := valid0.readAt rN pL rNSep (by decide) (by decide)
  have separateCount : separate rCW := by unfold separate; decide
  let loopStart : St := ⟨entryT rCW rN s1.M, s1.o⟩
  let count := (Lvm.X.rd loopStart.M rCW).toNat
  have validLoop : DenseState physical virtual loopStart :=
    valid1.enter rCW rN (by decide) (by decide) separateCount
  have sizeLoop : chEnd ≤ loopStart.M.size := by
    simpa only [loopStart, s1, s0, size_entryT, size_sem] using size
  have same := denseLoop_exact physical virtual denseCntBody cntBody rCW (by decide) (by decide)
    separateCount count (fun ss hh _ => denseCntBody_exact physical virtual ss hh)
    (fun ss hh _ => hh.cntBody) loopStart validLoop sizeLoop
  have keep := keepLoop cntBody rCW (by decide) (by decide) separateCount count
    (fun ss hh => hh.cntBody) loopStart validLoop
  change semXIR physical (.seq (.seq (.seq start (denseReadAt rN pL))
      (.loopT rCW rN ⟨0,1,5⟩ denseCntBody)) last) s =
    semXIR virtual (.seq (.seq (.seq start (readAt rN pL)) (.loopT rCW rN ⟨0,1,5⟩ cntBody)) last) s ∧
    DenseState physical virtual (semXIR virtual
      (.seq (.seq (.seq start (readAt rN pL)) (.loopT rCW rN ⟨0,1,5⟩ cntBody)) last) s)
  have sameRead := denseReadAt_exact physical virtual (semXIR virtual start s) rN pL valid0 rNSep
  have sameLoop : semXIR physical (.loopT rCW rN ⟨0,1,5⟩ denseCntBody) s1 =
      semXIR virtual (.loopT rCW rN ⟨0,1,5⟩ cntBody) s1 := by
    simpa only [semXIR] using same
  simp only [semXIR_seq, sem_other_tape physical virtual start trivial,
    sem_other_tape physical virtual last trivial]
  rw [sameRead, sameLoop]
  refine ⟨rfl, ?_⟩
  change DenseState physical virtual (semXIR virtual last (iterL (semXIR virtual cntBody) rCW count loopStart))
  exact keep.block _ (by simp +decide [Prim.dst, separate, rKd, rCn5, regs, rDensePos, rDenseTmp, rDenseAux])

end ShortFrontAligned
