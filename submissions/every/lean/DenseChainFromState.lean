import ChainFromState
import ShortFrontDenseShape

/-!
# The dense chain scan started in the middle of the chain

`denseChainK` is `denseChain` (the chain scan that reads the proof's words from the dense region)
with the start of `chainIRK`: position `P0`, the state in `H[0 … 3]`, the first target's length
and offset as constants.

* `denseChainK_exact`: on the physical tape it is `chainIRK` on the virtual tape, for a seed block
  that runs the same on both tapes and keeps `DenseState` (`DenseSeedAt`, `DenseSeed`).
* `denseChainK_answers` (the answers left in memory), `boundsOk_denseChainK` (the loop bounds).
* Shape: `wf_denseChainK`, `hasOut_denseChainK`, `outs_denseChainK`, `cost_denseChainK_le`,
  `size_denseChainK_le`, for any seed block; `hasOut_chainIRK`.
-/

namespace Lvm.X
open RecursionFast

/-- No output statement in the table's stores. -/
theorem hasOut_storesK : ∀ (b : ℕ) (ws : List Word), hasOut (storesIR b ws) = false
  | _, [] => rfl
  | b, _ :: ws => by simp only [storesIR, hasOut, hasOut_storesK (b + 1) ws, Bool.or_false]

theorem hasOut_chainIRK (pL N : ℕ) (tab : List Word) {sd : XIR} (P0 tl off : ℕ)
    (hsd : hasOut sd = false) : hasOut (chainIRK pL N tab sd P0 tl off) = false := by
  simp [chainIRK, cntIR, cntBody, readAt, wordIR, lenIR, qryIR, ansIR, lastIR, recIR, recPre,
    st4IR, nextIR, nextPre, stNext, hasOut, hasOut_storesK, hsd]

end Lvm.X

namespace ShortFrontAligned
open RecursionFast Lvm Lvm.X

/-- **The dense chain scan from position `P0`**: `denseChain` with `startPs pL` replaced by
`startPsK pL P0 tl off`. -/
def denseChainK (pL N : Nat) (tab : List Word) (sd : XIR) (P0 tl off : Nat) : XIR :=
  .seq (.seq (denseCnt pL) (.seq (storesIR chB tab) (.seq sd (.blk (startPsK pL P0 tl off)))))
    (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord N))

/-! ## The seed block on the two tapes -/

/-- **A seed block of the dense scan**: on every state where the two tapes agree (`DenseState`),
it runs the same on the physical and on the virtual tape, and keeps `DenseState`. -/
def DenseSeed (physical virtual : Array Word) (sd : XIR) : Prop :=
  ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
    semXIR physical sd s = semXIR virtual sd s ∧
      DenseState physical virtual (semXIR virtual sd s)

/-- **A seed block of the dense scan, relative to the state `s₀` the scan is run from**: as
`DenseSeed`, on the states the block can be run on, those of `s₀`'s size with `s₀`'s heap outside
the table region `[chB, hB)` (the states of `SeedOKKAt`). -/
def DenseSeedAt (physical virtual : Array Word) (sd : XIR) (s₀ : St) : Prop :=
  ∀ s : St, DenseState physical virtual s → s.M.size = s₀.M.size →
    (∀ y, regs ≤ y → (y < chB ∨ hB ≤ y) → Lvm.X.rd s.M y = Lvm.X.rd s₀.M y) →
    semXIR physical sd s = semXIR virtual sd s ∧
      DenseState physical virtual (semXIR virtual sd s)

theorem DenseSeed.at {physical virtual : Array Word} {sd : XIR} (h : DenseSeed physical virtual sd)
    {s₀ : St} (size : chEnd ≤ s₀.M.size) : DenseSeedAt physical virtual sd s₀ :=
  fun s good hs _ => h s good (hs ▸ size)

/-- `DenseState` survives a well-formed block that keeps the dense region and the three scratch
registers. -/
theorem DenseState.keepDense {physical virtual : Array Word} {s : St} {p : XIR}
    (h : DenseState physical virtual s) (wf : WF p)
    (heap : ∀ j < denseWords,
      Lvm.X.rd (semXIR virtual p s).M (denseBase + j) = Lvm.X.rd s.M (denseBase + j))
    (hPos : ¬ Writes p rDensePos) (hTmp : ¬ Writes p rDenseTmp) (hAux : ¬ Writes p rDenseAux) :
    DenseState physical virtual (semXIR virtual p s) :=
  ⟨inv_sem _ wf h.inv, h.tape.transfer heap,
    (Lvm.X.frame virtual p s wf h.inv rDensePos (by decide) hPos).trans h.scratch.1,
    (Lvm.X.frame virtual p s wf h.inv rDenseTmp (by decide) hTmp).trans h.scratch.2.1,
    (Lvm.X.frame virtual p s wf h.inv rDenseAux (by decide) hAux).trans h.scratch.2.2⟩

/-- A seed block of `SeedOKKAt` that reads no tape word and keeps the three scratch registers is a
seed block of the dense scan. -/
theorem DenseSeedAt.of_seedOKKAt {physical virtual : Array Word} {sd : XIR} {st : Digest}
    {s₀ : St} (h : SeedOKKAt sd virtual st s₀) (nt : noTape sd)
    (hPos : ¬ Writes sd rDensePos) (hTmp : ¬ Writes sd rDenseTmp) (hAux : ¬ Writes sd rDenseAux) :
    DenseSeedAt physical virtual sd s₀ := by
  intro s good hs heap
  refine ⟨congrFun (sem_other_tape physical virtual sd nt) s, good.keepDense h.1 ?_ hPos hTmp hAux⟩
  intro j _
  exact (h.2.2 s good.inv hs heap).2.2 _ (denseRegion_high j) (.inr (by unfold hB denseBase; omega))

/-- A seed block of `SeedOKK` that reads no tape word and keeps the three scratch registers is a
seed block of the dense scan. -/
theorem DenseSeed.of_seedOKK {physical virtual : Array Word} {sd : XIR} {st : Digest}
    (h : SeedOKK sd virtual st) (nt : noTape sd)
    (hPos : ¬ Writes sd rDensePos) (hTmp : ¬ Writes sd rDenseTmp) (hAux : ¬ Writes sd rDenseAux) :
    DenseSeed physical virtual sd := by
  intro s good size
  refine ⟨congrFun (sem_other_tape physical virtual sd nt) s, good.keepDense h.1 ?_ hPos hTmp hAux⟩
  intro j _
  exact (h.2.2 s good.inv size).2.2 _ (denseRegion_high j) (.inr (by unfold hB denseBase; omega))

/-! ## The dense scan is the scan on the virtual tape -/

/-- **Before the loop**: the count, the table, the seed block and the start run on the physical
tape as on the virtual tape, and keep `DenseState`. -/
theorem densePreK_exact (physical virtual : Array Word) (s : St) (pL : Nat) (tab : List Word)
    (sd : XIR) (P0 tl off : Nat) (hTab : tab.length ≤ 8192)
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size)
    (hsd : DenseSeedAt physical virtual sd s) :
    semXIR physical (.seq (denseCnt pL)
        (.seq (storesIR chB tab) (.seq sd (.blk (startPsK pL P0 tl off))))) s =
      semXIR virtual (.seq (cntIR pL)
        (.seq (storesIR chB tab) (.seq sd (.blk (startPsK pL P0 tl off))))) s ∧
    DenseState physical virtual (semXIR virtual (.seq (cntIR pL)
      (.seq (storesIR chB tab) (.seq sd (.blk (startPsK pL P0 tl off))))) s) := by
  obtain ⟨countEq, countState⟩ := denseCnt_model physical virtual s pL h size
  let afterCnt := semXIR virtual (cntIR pL) s
  let afterTable := semXIR virtual (storesIR chB tab) afterCnt
  have hC : chEnd ≤ afterCnt.M.size := by simpa only [afterCnt, size_sem] using size
  have tableState : DenseState physical virtual afterTable := countState.stores tab hTab hC
  have tableSize : afterTable.M.size = s.M.size := by
    simp only [afterTable, afterCnt, size_sem]
  have tableHeap : ∀ y, regs ≤ y → (y < chB ∨ hB ≤ y) →
      Lvm.X.rd afterTable.M y = Lvm.X.rd s.M y := by
    intro y hy hyc
    have keep := (storesIR_sem virtual tab chB afterCnt countState.inv (by decide)
      (by unfold chB chEnd at *; omega) (by unfold chB; omega)).2.1
    have hy' : 256 ≤ y := hy
    rw [show Lvm.X.rd afterTable.M y = Lvm.X.rd afterCnt.M y from
      keep y (by unfold cTmp; omega) (by unfold rAd4; omega) (by unfold rKd; omega)
        (by unfold chB hB at *; omega)]
    exact cnt_heap pL virtual s h.inv hy
  obtain ⟨seedEq, seedState⟩ := hsd afterTable tableState tableSize tableHeap
  have good : DenseState physical virtual
      (semXIR virtual (.blk (startPsK pL P0 tl off)) (semXIR virtual sd afterTable)) :=
    seedState.block _ (by
      simp +decide [startPsK, Prim.dst, separate, rWp, rEo, rPi, rTl, rTh, rTo, rMt, regs,
        rDensePos, rDenseTmp, rDenseAux])
  simp only [semXIR_seq, countEq,
    sem_other_tape physical virtual (storesIR chB tab) (noTape_stores chB tab),
    sem_other_tape physical virtual (.blk (startPsK pL P0 tl off)) trivial]
  rw [show semXIR physical sd (semXIR virtual (storesIR chB tab) (semXIR virtual (cntIR pL) s)) =
    semXIR virtual sd afterTable from seedEq]
  exact ⟨rfl, good⟩

/-- **`denseChainK` on the physical tape is `chainIRK` on the virtual tape.** -/
theorem denseChainK_exact (physical virtual : Array Word) (s : St) (pL n : Nat) (tab : List Word)
    (sd : XIR) (P0 tl off : Nat) (hn : n < 2^11) (hTab : tab.length ≤ 8192)
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size)
    (hsd : DenseSeedAt physical virtual sd s) :
    semXIR physical (denseChainK pL n tab sd P0 tl off) s =
      semXIR virtual (chainIRK pL n tab sd P0 tl off) s := by
  obtain ⟨preEq, good⟩ := densePreK_exact physical virtual s pL tab sd P0 tl off hTab h size hsd
  have e1 : semXIR physical (denseChainK pL n tab sd P0 tl off) s =
      semXIR physical (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord n))
        (semXIR physical (.seq (denseCnt pL)
          (.seq (storesIR chB tab) (.seq sd (.blk (startPsK pL P0 tl off))))) s) := rfl
  have e2 : semXIR virtual (chainIRK pL n tab sd P0 tl off) s =
      semXIR virtual (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (wordIR n))
        (semXIR virtual (.seq (cntIR pL)
          (.seq (storesIR chB tab) (.seq sd (.blk (startPsK pL P0 tl off))))) s) := rfl
  rw [e1, e2, preEq]
  exact denseWords_exact physical virtual _ n hn good (by simpa only [size_sem] using size)

/-- **The dense scan from the middle, recovered** (`chainIRK_answers` through
`denseChainK_exact`; `π` is the proof of the virtual tape): an answer `a` of the first-match chain
from `(P0, st₀)` at a position `P0 ≤ i < N` is at `ansB + 4i`; the answer cells below
`ansB + 4 P0` and the heap outside `[chB, chEnd)` are kept. -/
theorem denseChainK_answers (physical : Array Word) {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    {T : ℕ → Digest → ByteArray} {N : ℕ} (hN : N < 2 ^ 11) {tab : List Word} {sd : XIR}
    {P0 tl off : ℕ} (hP0 : P0 < N) {st₀ : Digest}
    (hT : TabWK (extractorInput c π L).toArray T N P0 tab)
    (s : St) (good : DenseState physical (extractorInput c π L).toArray s)
    (hsz : chEnd ≤ s.M.size)
    (hsd : SeedOKKAt sd (extractorInput c π L).toArray st₀ s)
    (hds : DenseSeedAt physical (extractorInput c π L).toArray sd s)
    (htl : toWord tl = toWord (T P0 st₀).size) (hsz0 : (T P0 st₀).size < 2 ^ 64)
    (hto : off < 2 ^ 62)
    (htg : ∀ j < ((T P0 st₀).size + 7) / 8, (packBytes (T P0 st₀).data.toList).getD j 0 =
      if j < 4 then (packBytes st₀.toList).getD j 0
      else (extractorInput c π L).toArray.getD (off + (j - 4)) 0)
    (hTs : ∀ i d, P0 < i → stateIn (T i d) = some d) (hS : ¬ StateHit L) :
    (∀ i, P0 ≤ i → i < N → ∀ a, fmFrom T P0 st₀ L i = some a → ∀ m < 4,
      Lvm.X.rd (semXIR physical (denseChainK pL N tab sd P0 tl off) s).M (ansB + 4 * i + m) =
        (packBytes a.toList).getD m 0) ∧
    (∀ q < P0, ∀ m < 4,
      Lvm.X.rd (semXIR physical (denseChainK pL N tab sd P0 tl off) s).M (ansB + 4 * q + m) =
        Lvm.X.rd s.M (ansB + 4 * q + m)) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      Lvm.X.rd (semXIR physical (denseChainK pL N tab sd P0 tl off) s).M y = Lvm.X.rd s.M y) := by
  rw [denseChainK_exact physical _ s pL N tab sd P0 tl off hN (by rw [hT.1]; omega) good hsz hds]
  exact chainIRK_answers c π L hs hq ht hN hP0 hT s good.inv hsz hsd htl hsz0 hto htg hTs hS

/-! ## The loop bounds -/

theorem noLoopK_denseWord (n : Nat) : NoLoopT (denseWord n) := by
  simp [denseWord, denseQuery, lenIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR,
    nextPre, stNext, NoLoopT, noLoop_denseInput]

/-- A program without `loopT` has no cap to keep. -/
theorem boundsOkK_of_noLoopT {I : Array Word} {t : Nat} :
    ∀ {P : XIR}, NoLoopT P → ∀ s : St, BoundsOk I t P s
  | .blk _, _, _ => trivial
  | .load .., _, _ => trivial
  | .store .., _, _ => trivial
  | .input .., _, _ => trivial
  | .out _, _, _ => trivial
  | .seq _ _, h, s => ⟨boundsOkK_of_noLoopT h.1 s, boundsOkK_of_noLoopT h.2 _⟩
  | .ite _ _ _, h, s => by
    rw [boundsOk_ite]
    split
    · exact boundsOkK_of_noLoopT h.2 s
    · exact boundsOkK_of_noLoopT h.1 s
  | .loopK _ _ _ b, h, _ => fun _ _ => boundsOkK_of_noLoopT (P := b) h _
  | .loopT .., h, _ => h.elim

/-- **The loop bounds of the dense scan from the middle** on the physical tape, from those of
`chainIRK` on the virtual tape (which `safe_chainIRK` gives, by `boundsOk_of_safe`). -/
theorem boundsOk_denseChainK (physical virtual : Array Word) (t : Nat) (s : St) (pL n : Nat)
    (tab : List Word) (sd : XIR) (P0 tl off : Nat) (hTab : tab.length ≤ 8192)
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size)
    (hsd : DenseSeedAt physical virtual sd s) (noLoop : NoLoopT sd)
    (ref : BoundsOk virtual t (chainIRK pL n tab sd P0 tl off) s) :
    BoundsOk physical t (denseChainK pL n tab sd P0 tl off) s := by
  let start : XIR := .blk [.const rP (toWord (pL + 1))]
  let last : XIR := .blk [.const rKd (toWord (pL + 1)), .op .sub rCn5 rP rKd]
  let tail : XIR := .seq (storesIR chB tab) (.seq sd (.blk (startPsK pL P0 tl off)))
  have startState : DenseState physical virtual (semXIR virtual start s) := h.block _ (by
    simp +decide [Prim.dst, separate, rP, regs, rDensePos, rDenseTmp, rDenseAux])
  have eqStart : semXIR physical (.seq start (denseReadAt rN pL)) s =
      semXIR virtual (.seq start (readAt rN pL)) s := by
    rw [semXIR_seq, semXIR_seq, sem_other_tape physical virtual start trivial]
    exact denseReadAt_exact physical virtual _ _ _ startState (by unfold separate; decide)
  have eqPre : semXIR physical (.seq (denseCnt pL) tail) s =
      semXIR virtual (.seq (cntIR pL) tail) s :=
    (densePreK_exact physical virtual s pL tab sd P0 tl off hTab h size hsd).1
  change BoundsOk virtual t (.seq (.seq (cntIR pL) tail)
    (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (wordIR n))) s at ref
  change BoundsOk physical t (.seq (.seq (denseCnt pL) tail)
    (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord n))) s
  rw [boundsOk_seq, eqPre]
  refine ⟨?_, ref.2.1, fun j _ => boundsOkK_of_noLoopT (noLoopK_denseWord n) _⟩
  rw [boundsOk_seq]
  refine ⟨?_, boundsOkK_of_noLoopT
    (show NoLoopT tail from ⟨noLoopT_storesIR .., noLoop, trivial⟩) _⟩
  change BoundsOk physical t (.seq (.seq (.seq start (denseReadAt rN pL))
    (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)) last) s
  rw [boundsOk_seq, boundsOk_seq, eqStart]
  have ct : BoundsOk virtual t (cntIR pL) s := ref.1.1
  exact ⟨⟨boundsOkK_of_noLoopT (show NoLoopT (.seq start (denseReadAt rN pL)) from
    ⟨trivial, trivial, noLoop_denseInput ..⟩) _, ct.1.2.1,
      fun j _ => boundsOkK_of_noLoopT (show NoLoopT denseCntBody from
        ⟨noLoop_denseInput .., trivial⟩) _⟩, trivial⟩

/-! ## Well formed, output, cost, size -/

theorem wf_denseChainK (p n : Nat) (table : List Word) {sd : XIR} (P0 tl off : Nat)
    (hsd : WF sd) : WF (denseChainK p n table sd P0 tl off) :=
  ⟨⟨wf_denseCnt p, wf_storesIR _ _, hsd, wf_startPsK p P0 tl off⟩,
    ⟨by decide, by decide, by decide⟩, by decide, not_writes_denseWord_rCC n, wf_denseWord n⟩

theorem hasOut_denseChainK (p n : Nat) (table : List Word) {sd : XIR} (P0 tl off : Nat)
    (hsd : hasOut sd = false) : hasOut (denseChainK p n table sd P0 tl off) = false := by
  simp [denseChainK, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    hasOut, hasOut_storesK, lenIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR, nextPre,
    stNext, hsd]

theorem outs_denseChainK (p n : Nat) (table : List Word) {sd : XIR} (P0 tl off : Nat) (t : Nat)
    (hsd : outs sd t = 0) : outs (denseChainK p n table sd P0 tl off) t = 0 := by
  simp [denseChainK, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    outs, outs_storesIR, lenIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR, nextPre, stNext, hsd]

/-- The dense scan from the middle costs what the dense scan from the seed costs. -/
theorem cost_denseChainK_eq (p n : Nat) (table : List Word) (sd : XIR) (P0 tl off : Nat)
    (t : Nat) : cost (denseChainK p n table sd P0 tl off) t = cost (denseChain p n table sd) t := by
  simp only [denseChainK, denseChain, cost, startPsK, startPs, blkSteps, List.length_cons,
    List.length_nil]

theorem cost_denseChainK (p n : Nat) (table : List Word) (sd : XIR) (P0 tl off : Nat) (t : Nat) :
    cost (denseChainK p n table sd P0 tl off) t =
      53 + 9 * table.length + cost sd t + t / 5 * 43 + t * 187 := by
  simp only [denseChainK, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext,
    ceil8Ps, startPsK, cost, cost_storesIR, blkSteps, List.length_cons, List.length_nil,
    List.length_append, Aff.eval, Nat.one_mul, Nat.div_one]
  norm_num; omega

theorem cost_denseChainK_le (p n : Nat) (table : List Word) (sd : XIR) (P0 tl off : Nat)
    (t : Nat) :
    cost (denseChainK p n table sd P0 tl off) t ≤ 120 + 9 * table.length + 240 * t + cost sd t := by
  rw [cost_denseChainK]; omega

/-- The dense scan from the middle has the size of the dense scan from the seed. -/
theorem size_denseChainK_eq (p n : Nat) (table : List Word) (sd : XIR) (P0 tl off : Nat) :
    sizeIR (denseChainK p n table sd P0 tl off) = sizeIR (denseChain p n table sd) := by
  simp only [denseChainK, denseChain, sizeIR, startPsK, startPs, blkSteps, List.length_cons,
    List.length_nil]

theorem size_denseChainK (p n : Nat) (table : List Word) (sd : XIR) (P0 tl off : Nat) :
    sizeIR (denseChainK p n table sd P0 tl off) = 352 + 10 * table.length + sizeIR sd := by
  simp only [denseChainK, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext,
    ceil8Ps, startPsK, sizeIR, size_storesIR, blkSteps, List.length_cons, List.length_nil,
    List.length_append]
  norm_num; omega

theorem size_denseChainK_le (p n : Nat) (table : List Word) (sd : XIR) (P0 tl off : Nat) :
    sizeIR (denseChainK p n table sd P0 tl off) ≤ 500 + 10 * table.length + sizeIR sd := by
  rw [size_denseChainK]; omega

end ShortFrontAligned
