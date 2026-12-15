-- Tag-aware Merkle column readers over `idxIR4T` + `lookTIR`:
--   * `read6IRT` (tape cap, tag `0`, 228-bit) for the legacy `P17` fallback path,
--   * `projectedReadMIRBip` (RAM cap, alternating tags `1`/`2`, 224-bit) for the `P17B` Shape-B path.
-- Both preserve the exact `wordOfBip` first-preimage semantics under `¬ BadBip L`.
import BipartiteIndex
import BipartitePotential
import ProjectedReadMem
import Lvm6XRead

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

namespace Lvm.Bip

open RecursionFast Lvm.X Multiproof.TruncatedMerkle Lvm6.X
open Lvm.FS Lvm.FS.Scheme

/-! ## Generalized node length check (`64 / 65 / 66`) and 224-bit register trim -/

/-- Check `crQn = sz` into `crB`. -/
def crChkPsN (sz : ℕ) : List Prim :=
  [.const crK (toWord sz), .op .eq crB crQn crK]

theorem cr_wf_chkN (sz : ℕ) : WF (.blk (crChkPsN sz)) := by
  simp +decide only [crChkPsN, WF, Prim.dst, crK, crB, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false, and_true]

theorem cr_lo_chkN (sz : ℕ) : Lo (.blk (crChkPsN sz)) := by
  simp +decide only [crChkPsN, Lo, Prim.dst, regs, crK, crB, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false, and_true]

theorem cr_chkN_sem (sz : ℕ) (I : Array Word) (s : St) (hM : Inv s.M) :
    Lvm.X.rd (semXIR I (.blk (crChkPsN sz)) s).M crB = bW (decide (Lvm.X.rd s.M crQn = toWord sz)) := by
  have hs := hM.1; simp only [regs] at hs
  simp only [crChkPsN, semXIR, runPrims, List.foldl, Prim.run]
  simp (disch := first | decide | (simp only [size_set, crK, crB]; omega)) only [rd_set_self, rd_set_ne]
  exact eq_bW _ _

theorem cr_nodeFlagN {pL : ℕ} {c : Digest} {π : Proof} {L : Log} (hD : RdDom pL c π L)
    {k : ℕ} (hk : k < L.length) {sz : ℕ} (hsz : sz < 2 ^ 64) :
    decide ((crTape c π L).getD (posE4 pL L k) 0 = toWord sz) = decide (L[k].1.size = sz) := by
  have hq := hD.hq _ (List.getElem_mem hk)
  rw [cr_tp_len hD hk]
  exact decide_eq_decide.mpr ⟨fun e => by
    have := congrArg BitVec.toNat e
    rwa [toNat_toWord hq, toNat_toWord hsz] at this, fun e => by rw [e]⟩

/-- Generalized `cr_child_words`: valid for any query of size `≥ 64` (`64`, `65`, or `66`). -/
theorem cr_child_words_ge64 {pL : ℕ} {c : Digest} {π : Proof} {L : Log} (hD : RdDom pL c π L)
    {k : ℕ} (hk : k < L.length) (h64 : 64 ≤ L[k].1.size) {b : ℕ} (hb : b ≤ 1) :
    [(crTape c π L).getD (posE4 pL L k + 1 + 4 * b) 0,
      (crTape c π L).getD (posE4 pL L k + 1 + 4 * b + 1) 0,
      (crTape c π L).getD (posE4 pL L k + 1 + 4 * b + 2) 0,
      (crTape c π L).getD (posE4 pL L k + 1 + 4 * b + 3) 0] =
      packBytes (if b = 0 then xWin L[k].1 0 else xWin L[k].1 32).toList := by
  have e : (if b = 0 then xWin L[k].1 0 else xWin L[k].1 32) = xWin L[k].1 (8 * (4 * b)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> rfl
  rw [e, cr_pk_digest_eq4]
  have w : ∀ m < 4, (crTape c π L).getD (posE4 pL L k + 1 + 4 * b + m) 0 =
      (packBytes (xWin L[k].1 (8 * (4 * b))).toList).getD m 0 := fun m hm => by
    rw [cr_win_getD L[k].1 (a := 4 * b) (by omega) hm,
      ← cr_tp_q hD hk (j := 4 * b + m) (by omega)]
    congr 1; omega
  rw [← w 0 (by decide), ← w 1 (by decide), ← w 2 (by decide), ← w 3 (by decide)]
  simp only [Nat.add_zero]

/-- Clear the low 32 bits of `rQ3` (bytes `24..27`, matching `trimDigest224`). -/
def trimRegister224 : XIR :=
  .blk [.const crK 32, .op .shr rQ3 rQ3 crK, .op .shl rQ3 rQ3 crK]

theorem wf_trimRegister224 : WF trimRegister224 := by
  simp +decide [trimRegister224, WF, Prim.dst, crK, rQ3]

theorem lo_trimRegister224 : Lo trimRegister224 := by
  simp +decide [trimRegister224, Lo, Prim.dst, regs, crK, rQ3]

theorem trimRegister224_last (I : Array Word) (s : St) (hM : Inv s.M) :
    Lvm.X.rd (semXIR I trimRegister224 s).M rQ3 = wordLabel224 (Lvm.X.rd s.M rQ3) := by
  have hs := hM.1; simp only [regs] at hs
  simp only [trimRegister224, semXIR, runPrims, List.foldl, Prim.run, crK, rQ3]
  simp (disch := first | decide | omega | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne]
  rfl

theorem trimRegister224_targets (I : Array Word) (s : St) (hM : Inv s.M) (d : Digest)
    (h : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] =
      Multiproof.TruncatedMerkle.lanes d) :
    [Lvm.X.rd (semXIR I trimRegister224 s).M rQ0, Lvm.X.rd (semXIR I trimRegister224 s).M rQ1,
      Lvm.X.rd (semXIR I trimRegister224 s).M rQ2, Lvm.X.rd (semXIR I trimRegister224 s).M rQ3] =
      Multiproof.TruncatedMerkle.lanes (trimDigest224 d) := by
  have preserve (r : ℕ) (hr : r = rQ0 ∨ r = rQ1 ∨ r = rQ2) :
      Lvm.X.rd (semXIR I trimRegister224 s).M r = Lvm.X.rd s.M r :=
    frame I _ s wf_trimRegister224 hM r (by rcases hr with rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl <;>
        simp +decide [trimRegister224, Writes, Prim.dst, crK, rQ3, rQ0, rQ1, rQ2])
  rw [trimRegister224_last I s hM, preserve rQ0 (.inl rfl), preserve rQ1 (.inr (.inl rfl)),
    preserve rQ2 (.inr (.inr rfl)), ← lanesLabel224_digest]
  exact congrArg lanesLabel224 h

def trimRegMode (is224 : Bool) : XIR := if is224 then trimRegister224 else trimRegister

theorem wf_trimRegMode (is224 : Bool) : WF (trimRegMode is224) := by
  cases is224 <;> [exact wf_trimRegister; exact wf_trimRegister224]

theorem trimRegMode_targets (is224 : Bool) (I : Array Word) (s : St) (hM : Inv s.M) (d : Digest)
    (h : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] =
      Multiproof.TruncatedMerkle.lanes d) :
    [Lvm.X.rd (semXIR I (trimRegMode is224) s).M rQ0, Lvm.X.rd (semXIR I (trimRegMode is224) s).M rQ1,
      Lvm.X.rd (semXIR I (trimRegMode is224) s).M rQ2, Lvm.X.rd (semXIR I (trimRegMode is224) s).M rQ3] =
      Multiproof.TruncatedMerkle.lanes (if is224 then trimDigest224 d else trimDigest d) := by
  cases is224
  · exact trimRegister_targets I s hM d h
  · exact trimRegister224_targets I s hM d h

/-! ## Tagged lookup, node step, and leaf read -/

def readFindT (full : Bool) (qt : Fin 4) (L : Log) (d : Digest) : Option (ByteArray × Digest) :=
  if full then L.find? (fun e => decide (qTag e.1 = qt ∧ e.2 = d))
  else findProjectedT L qt d

def readIdxT (full : Bool) (qt : Fin 4) (L : Log) (d : Digest) : Option ℕ :=
  if full then fullTagIdx L qt d else projTagIdx L qt d

def readLookT (full : Bool) (qt : Fin 4) (bX pL : ℕ) : XIR :=
  lookTIR (if full then 0 else if qt = 0 then 1 else 2) (sortTagOfQTag qt) bX pL

theorem readFindT_eq_idx (full : Bool) (qt : Fin 4) (L : Log) (d : Digest) :
    readFindT full qt L d = (readIdxT full qt L d).bind fun k => L[k]? := by
  cases full
  · simp only [readFindT, readIdxT, projTagIdx, findProjectedT, Bool.false_eq_true, ↓reduceIte]
    induction L with
    | nil => rfl
    | cons e L ih =>
      simp only [List.find?_cons, List.findIdx?_cons] at ih ⊢
      by_cases h : logicalAnswerBip e = (qt, d)
      · simp [h]
      · simp only [h, decide_false]
        rw [ih]
        cases L.findIdx? (fun e => decide (logicalAnswerBip e = (qt, d))) <;> simp
  · simp only [readFindT, readIdxT, fullTagIdx, ↓reduceIte]
    induction L with
    | nil => rfl
    | cons e L ih =>
      simp only [List.find?_cons, List.findIdx?_cons] at ih ⊢
      by_cases h : qTag e.1 = qt ∧ e.2 = d
      · simp [h]
      · simp only [h, decide_false]
        rw [ih]
        cases L.findIdx? (fun e => decide (qTag e.1 = qt ∧ e.2 = d)) <;> simp

theorem readFindT_some {full : Bool} {qt : Fin 4} {L : Log} {d : Digest} {k : ℕ}
    (h : readIdxT full qt L d = some k) : ∃ hk : k < L.length, readFindT full qt L d = some L[k] := by
  have hk : k < L.length := by
    cases full
    · simp only [readIdxT, projTagIdx, Bool.false_eq_true, ↓reduceIte] at h
      exact (List.findIdx?_eq_some_iff_getElem.mp h).1
    · simp only [readIdxT, fullTagIdx, ↓reduceIte] at h
      exact (List.findIdx?_eq_some_iff_getElem.mp h).1
  exact ⟨hk, by rw [readFindT_eq_idx, h, Option.bind_some, List.getElem?_eq_getElem hk]⟩

theorem readFindT_none {full : Bool} {qt : Fin 4} {L : Log} {d : Digest}
    (h : readIdxT full qt L d = none) : readFindT full qt L d = none := by
  rw [readFindT_eq_idx, h, Option.bind_none]

theorem readLookT_spec {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (full : Bool) (qt : Fin 4) (hqt : sortTagOfQTag qt ≤ 2)
    (hlabels : (L.map logicalAnswerBip).Nodup)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (t : Digest)
    (fix : full = false → trimForTag qt t = t)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes t.toList) :
    (∀ k, readIdxT full qt L t = some k → ∃ b < L.length,
      Lvm.X.rd (semXIR (crTape c π L) (readLookT full qt bX pL) s).M rLo = toWord b ∧
      Lvm.X.rd (semXIR (crTape c π L) (readLookT full qt bX pL) s).M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (readIdxT full qt L t = none → Lvm.X.rd (semXIR (crTape c π L) (readLookT full qt bX pL) s).M rFd = 0) ∧
    (∀ x, regs ≤ x → Lvm.X.rd (semXIR (crTape c π L) (readLookT full qt bX pL) s).M x = Lvm.X.rd s.M x) ∧
    Inv (semXIR (crTape c π L) (readLookT full qt bX pL) s).M ∧
    (∀ r, 117 ≤ r → r < regs → Lvm.X.rd (semXIR (crTape c π L) (readLookT full qt bX pL) s).M r = Lvm.X.rd s.M r) := by
  cases full
  · simp only [readLookT, readIdxT, Bool.false_eq_true, ↓reduceIte]
    exact lookTIR_spec_proj hbX hbX2 hpL qt hqt hlabels hD hX s hM hXs t (fix rfl) hT
  · simp only [readLookT, readIdxT, ↓reduceIte]
    exact lookTIR_spec_full hbX hbX2 hpL qt hqt hD hX s hM hXs t hT

/-- Pure node step under tag `qt`, expected query size `sz`, and trim mode `is224`. -/
def readStepT (full : Bool) (qt : Fin 4) (sz : ℕ) (is224 : Bool) (L : Log) (p h : ℕ) (d : Digest) :
    Option Digest :=
  (readFindT full qt L d).bind fun e =>
    if e.1.size = sz then
      some ((if is224 then trimDigest224 else trimDigest)
        (if p / 2 ^ h % 2 = 0 then xWin e.1 0 else xWin e.1 32))
    else none

/-- Machine node step under tag `qt`, expected query size `sz`, and trim mode `is224`. -/
def readNodeT (full : Bool) (qt : Fin 4) (sz : ℕ) (is224 : Bool) (bX pL : ℕ) : XIR :=
  .ite crOk (.seq (readLookT full qt bX pL) (.ite rFd (.seq (crGet bX) (.seq (.blk (crChkPsN sz))
    (.ite crB (.seq (.blk crChildPs) (.seq crLd4 (trimRegMode is224))) (.blk [.const crOk 0]))))
    (.blk [.const crOk 0]))) (.blk [])

/-- Machine leaf read under tag `qt`. -/
def readLeafT (full : Bool) (qt : Fin 4) (bX pL : ℕ) : XIR :=
  .seq (.blk [.const crQe 0]) (.ite crOk (.seq (readLookT full qt bX pL) (.ite rFd (.seq (crGet bX)
    (.blk [.op .or crQe crQn crQn])) (.blk []))) (.blk []))

theorem wf_readLookT (full : Bool) (qt : Fin 4) (bX pL : ℕ) : WF (readLookT full qt bX pL) :=
  wf_lookTIR ..

theorem loK_readLookT (full : Bool) (qt : Fin 4) (bX pL : ℕ) : LoK (readLookT full qt bX pL) :=
  loK_lookTIR ..

theorem nw_readLookT (full : Bool) (qt : Fin 4) (bX pL : ℕ) {r : ℕ} (hr : 117 ≤ r) :
    ¬ Writes (readLookT full qt bX pL) r :=
  nw_lookTIR _ _ _ _ hr

theorem noLoop_readLookT (full : Bool) (qt : Fin 4) (bX pL : ℕ) : NoLoopT (readLookT full qt bX pL) :=
  noLoopT_lookTIR ..

theorem outs_readLookT (full : Bool) (qt : Fin 4) (bX pL t : ℕ) : outs (readLookT full qt bX pL) t = 0 :=
  outs_lookTIR ..

theorem hasOut_readLookT (full : Bool) (qt : Fin 4) (bX pL : ℕ) : hasOut (readLookT full qt bX pL) = false :=
  hasOut_lookTIR ..

theorem wf_readNodeT (full : Bool) (qt : Fin 4) (sz : ℕ) (is224 : Bool) (bX pL : ℕ) :
    WF (readNodeT full qt sz is224 bX pL) := by
  simp +decide [readNodeT, WF, wf_readLookT, cr_wf_get, crChkPsN, cr_wf_child,
    cr_wf_ld4, wf_trimRegMode, Prim.dst, crOk, crK, crB]

theorem loK_readNodeT (full : Bool) (qt : Fin 4) (sz : ℕ) (is224 : Bool) (bX pL : ℕ) :
    LoK (readNodeT full qt sz is224 bX pL) := by
  cases is224 <;>
  simp +decide [readNodeT, trimRegMode, trimRegister, trimRegister224, LoK, loK_readLookT,
    crGet, crChkPsN, crChildPs, crLd4, Prim.dst, regs, crK, crAd, crX, crQn, crTA, crB, crOk, rQ0, rQ1, rQ2, rQ3]

theorem nw_readNodeT (full : Bool) (qt : Fin 4) (sz : ℕ) (is224 : Bool) (bX pL : ℕ) {r : ℕ}
    (hr : r = crP ∨ r = crWA ∨ r = crHc ∨ r = crCp) :
    ¬ Writes (readNodeT full qt sz is224 bX pL) r := by
  have keep := nw_readLookT full qt bX pL (show 117 ≤ r by rcases hr with rfl | rfl | rfl | rfl <;> decide)
  cases is224 <;> rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [crP, crWA, crHc, crCp] at keep <;>
    simp +decide [readNodeT, trimRegMode, trimRegister, trimRegister224, Writes, keep,
      crGet, crChkPsN, crChildPs, crLd4, Prim.dst, crK, crAd, crX, crQn, crTA, crB, crOk,
      rQ0, rQ1, rQ2, rQ3, crP, crWA, crHc, crCp]

theorem noLoop_readNodeT (full : Bool) (qt : Fin 4) (sz : ℕ) (is224 : Bool) (bX pL : ℕ) :
    NoLoopT (readNodeT full qt sz is224 bX pL) := by
  cases is224 <;>
    simp [readNodeT, trimRegMode, trimRegister, trimRegister224, crLd4, crGet, NoLoopT, noLoop_readLookT]

theorem outs_readNodeT (full : Bool) (qt : Fin 4) (sz : ℕ) (is224 : Bool) (bX pL t : ℕ) :
    outs (readNodeT full qt sz is224 bX pL) t = 0 := by
  cases is224 <;>
    simp [readNodeT, trimRegMode, trimRegister, trimRegister224, crLd4, crGet, outs, outs_readLookT]

theorem hasOut_readNodeT (full : Bool) (qt : Fin 4) (sz : ℕ) (is224 : Bool) (bX pL : ℕ) :
    hasOut (readNodeT full qt sz is224 bX pL) = false := by
  cases is224 <;>
    simp [readNodeT, trimRegMode, trimRegister, trimRegister224, crLd4, crGet, hasOut, hasOut_readLookT]

theorem wf_readLeafT (full : Bool) (qt : Fin 4) (bX pL : ℕ) : WF (readLeafT full qt bX pL) := by
  simp +decide [readLeafT, crGet, WF, Prim.dst, crK, crAd, crX, crQn, crQe, wf_readLookT]

theorem loK_readLeafT (full : Bool) (qt : Fin 4) (bX pL : ℕ) : LoK (readLeafT full qt bX pL) := by
  simp +decide [readLeafT, crGet, LoK, Prim.dst, regs, crK, crAd, crX, crQn, crQe, loK_readLookT]

theorem nw_readLeafT (full : Bool) (qt : Fin 4) (bX pL : ℕ) {r : ℕ}
    (hr : r = crP ∨ r = crWA ∨ r = crCp) : ¬ Writes (readLeafT full qt bX pL) r := by
  have hl := nw_readLookT full qt bX pL (show 117 ≤ r by rcases hr with rfl | rfl | rfl <;> decide)
  rcases hr with rfl | rfl | rfl <;>
    simp only [crP, crWA, crCp] at hl <;>
    simp +decide [readLeafT, crGet, Writes, hl, Prim.dst, crK, crAd, crX, crQn, crQe, crP, crWA, crCp]

theorem noLoop_readLeafT (full : Bool) (qt : Fin 4) (bX pL : ℕ) : NoLoopT (readLeafT full qt bX pL) := by
  simp [readLeafT, crGet, NoLoopT, noLoop_readLookT]

theorem outs_readLeafT (full : Bool) (qt : Fin 4) (bX pL t : ℕ) : outs (readLeafT full qt bX pL) t = 0 := by
  simp [readLeafT, crGet, outs, outs_readLookT]

theorem hasOut_readLeafT (full : Bool) (qt : Fin 4) (bX pL : ℕ) : hasOut (readLeafT full qt bX pL) = false := by
  simp [readLeafT, crGet, hasOut, hasOut_readLookT]

theorem size_readNodeT (full : Bool) (qt : Fin 4) (sz : ℕ) (is224 : Bool) (bX pL : ℕ) :
    sizeIR (readNodeT full qt sz is224 bX pL) =
      lookTIRSize (if full then 0 else if qt = 0 then 1 else 2) (sortTagOfQTag qt) + 52 := by
  cases is224 <;>
  · simp only [readNodeT, readLookT, trimRegMode, Bool.false_eq_true, ↓reduceIte,
      trimRegister, trimRegister224, crGet, crChkPsN, crChildPs, crLd4]
    simp only [sizeIR, size_lookTIR, blkSteps, List.length_cons, List.length_nil]
    norm_num

theorem cost_readNodeT (full : Bool) (qt : Fin 4) (sz : ℕ) (is224 : Bool) (bX pL t : ℕ) :
    cost (readNodeT full qt sz is224 bX pL) t =
      lookTIRCost (if full then 0 else if qt = 0 then 1 else 2) (sortTagOfQTag qt) + 49 := by
  cases is224 <;>
  · simp only [readNodeT, readLookT, trimRegMode, Bool.false_eq_true, ↓reduceIte,
      trimRegister, trimRegister224, crGet, crChkPsN, crChildPs, crLd4]
    simp only [cost, cost_lookTIR, blkSteps, List.length_cons, List.length_nil]
    norm_num

theorem size_readLeafT (full : Bool) (qt : Fin 4) (bX pL : ℕ) :
    sizeIR (readLeafT full qt bX pL) =
      lookTIRSize (if full then 0 else if qt = 0 then 1 else 2) (sortTagOfQTag qt) + 16 := by
  simp only [readLeafT, readLookT, sizeIR, size_lookTIR, crGet, blkSteps, List.length_cons, List.length_nil]
  norm_num
  omega

theorem cost_readLeafT (full : Bool) (qt : Fin 4) (bX pL t : ℕ) :
    cost (readLeafT full qt bX pL) t =
      lookTIRCost (if full then 0 else if qt = 0 then 1 else 2) (sortTagOfQTag qt) + 14 := by
  simp only [readLeafT, readLookT, cost, cost_lookTIR, crGet, blkSteps, List.length_cons, List.length_nil]
  norm_num
  omega

/-! ## Semantics of `readNodeT` and `readLeafT` -/

theorem readNodeT_sem {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (full : Bool) (qt : Fin 4) (hqt : sortTagOfQTag qt ≤ 2)
    (sz : ℕ) (hsz64 : 64 ≤ sz) (hszlt : sz < 2 ^ 64) (is224 : Bool)
    (hlabels : (L.map logicalAnswerBip).Nodup)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) {p h : ℕ}
    (hp : p < 2 ^ 62) (hh : h + 1 < 64) (hP : Lvm.X.rd s.M crP = toWord p)
    (hH : Lvm.X.rd s.M crHc = toWord (h + 1)) (hOk : Lvm.X.rd s.M crOk = 1) {d : Digest}
    (fix : full = false → trimForTag qt d = d)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes d.toList) :
    (∀ d', readStepT full qt sz is224 L p h d = some d' →
      Lvm.X.rd (semXIR (crTape c π L) (readNodeT full qt sz is224 bX pL) s).M crOk = 1 ∧
      [Lvm.X.rd (semXIR (crTape c π L) (readNodeT full qt sz is224 bX pL) s).M rQ0,
        Lvm.X.rd (semXIR (crTape c π L) (readNodeT full qt sz is224 bX pL) s).M rQ1,
        Lvm.X.rd (semXIR (crTape c π L) (readNodeT full qt sz is224 bX pL) s).M rQ2,
        Lvm.X.rd (semXIR (crTape c π L) (readNodeT full qt sz is224 bX pL) s).M rQ3] = packBytes d'.toList) ∧
    (readStepT full qt sz is224 L p h d = none →
      Lvm.X.rd (semXIR (crTape c π L) (readNodeT full qt sz is224 bX pL) s).M crOk = 0) := by
  set I := crTape c π L with hI
  have hs := hM.1; simp only [regs] at hs
  rw [readNodeT, semXIR_ite, hOk, if_neg (by decide), semXIR_seq]
  obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ := readLookT_spec hbX hbX2 hpL full qt hqt hlabels hD hX s hM hXs d fix hT
  have hP1 := (lk5 crP (by decide) (by decide)).trans hP
  have hH1 := (lk5 crHc (by decide) (by decide)).trans hH
  have hO1 := (lk5 crOk (by decide) (by decide)).trans hOk
  generalize semXIR I (readLookT full qt bX pL) s = s1 at lk1 lk2 lk3 lk4 hP1 hH1 hO1
  have hs1 := lk4.1; simp only [regs] at hs1
  rw [semXIR_ite]
  cases hk : readIdxT full qt L d with
  | none =>
    have hn : readStepT full qt sz is224 L p h d = none := by simp [readStepT, readFindT_none hk]
    rw [lk2 hk, if_pos rfl]
    refine ⟨fun d' h' => (by rw [hn] at h'; cases h'), fun _ => ?_⟩
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [crOk]; omega)
  | some k =>
    obtain ⟨b, hb, hlo, hfd, hxb⟩ := lk1 k hk
    obtain ⟨hkL, hpre⟩ := readFindT_some hk
    rw [hfd, if_neg (by decide)]
    have hxl := hD.posE_lt hkL
    have hsm := hD.small
    obtain ⟨g1, g2⟩ := cr_get_sem hbX hbX2 hpL I s1 lk4 (b := b) (x := posE4 pL L k) (by omega)
      (by omega) hlo (by rw [lk3 _ (by simp only [regs] at hbX ⊢; omega), hXs b hb, hxb])
    have fG : ∀ r, r = crOk ∨ r = crP ∨ r = crHc → Lvm.X.rd (semXIR I (crGet bX) s1).M r = Lvm.X.rd s1.M r :=
      fun r hr => frame I _ s1 (cr_wf_get (bX := bX)) lk4 r
        (by rcases hr with rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl <;>
          simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crOk, crP, crHc, or_false])
    have hM2 := inv_sem I (cr_wf_get (bX := bX)) lk4
    rw [semXIR_seq]
    generalize semXIR I (crGet bX) s1 = s2 at g1 g2 fG hM2
    have hB := cr_chkN_sem sz I s2 hM2
    rw [g2, cr_nodeFlagN hD hkL hszlt] at hB
    have fC : ∀ r, r = crOk ∨ r = crP ∨ r = crHc ∨ r = crX →
        Lvm.X.rd (semXIR I (.blk (crChkPsN sz)) s2).M r = Lvm.X.rd s2.M r :=
      fun r hr => frame I _ s2 (cr_wf_chkN sz) hM2 r
        (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl <;>
          simp +decide only [crChkPsN, Writes, Prim.dst, crK, crB, crOk, crP, crHc, crX,
            List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
    have hM3 := inv_sem I (cr_wf_chkN sz) hM2
    rw [semXIR_seq]
    generalize semXIR I (.blk (crChkPsN sz)) s2 = s3 at hB fC hM3
    have hs3 := hM3.1; simp only [regs] at hs3
    rw [semXIR_ite, hB]
    by_cases hC : L[k].1.size = sz
    · rw [decide_eq_true hC, if_neg bW_ne_zero]
      have hsome : readStepT full qt sz is224 L p h d =
          some ((if is224 then trimDigest224 else trimDigest)
            (if p / 2 ^ h % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32)) := by
        simp only [readStepT, hpre, Option.bind_some, if_pos hC]
      refine ⟨fun d' h' => ?_, fun h' => by rw [hsome] at h'; cases h'⟩
      rw [hsome] at h'
      have target := Option.some.inj h'; subst d'
      rw [semXIR_seq]
      have hA := cr_child_sem I s3 hM3 (x := posE4 pL L k) (p := p) (h := h) (by omega) hh
        (by rw [fC _ (.inr (.inr (.inr rfl))), g1])
        (by rw [fC _ (.inr (.inl rfl)), fG _ (.inr (.inl rfl)), hP1])
        (by rw [fC _ (.inr (.inr (.inl rfl))), fG _ (.inr (.inr rfl)), hH1])
      have hM4 := inv_sem I cr_wf_child hM3
      have hO4 : Lvm.X.rd (semXIR I (.blk crChildPs) s3).M crOk = 1 := by
        rw [frame I _ s3 cr_wf_child hM3 crOk (by decide) (by
          simp +decide only [crChildPs, Writes, Prim.dst, crK, crB, crTA, crOk]), fC _ (.inl rfl),
          fG _ (.inl rfl), hO1]
      generalize semXIR I (.blk crChildPs) s3 = s4 at hA hM4 hO4
      have hbt : p / 2 ^ h % 2 ≤ 1 := by omega
      rw [semXIR_seq]
      let picked := if p / 2 ^ h % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32
      let loaded := semXIR I crLd4 s4
      have valid := inv_sem I cr_wf_ld4 hM4
      have output : [Lvm.X.rd loaded.M rQ0, Lvm.X.rd loaded.M rQ1, Lvm.X.rd loaded.M rQ2, Lvm.X.rd loaded.M rQ3] =
          Multiproof.TruncatedMerkle.lanes picked := by
        rw [show loaded = semXIR I crLd4 s4 from rfl,
          cr_ld4_sem I s4 hM4 (by omega) hA]
        exact cr_child_words_ge64 hD hkL (by omega) hbt
      refine ⟨?_, by cases is224 <;> exact trimRegMode_targets _ I loaded valid picked output⟩
      rw [frame I _ loaded (wf_trimRegMode is224) valid crOk (by decide) (by
        cases is224 <;> simp +decide [trimRegMode, trimRegister, trimRegister224, Writes, Prim.dst, crK, rQ3, crOk])]
      unfold loaded
      rw [frame I _ s4 cr_wf_ld4 hM4 crOk (by decide) (by
        simp +decide only [crLd4, Writes, Prim.dst, rQ0, rQ1, rQ2, rQ3, crTA, crOk, or_false])]
      exact hO4
    · rw [decide_eq_false hC, if_pos bW_false]
      have hnone : readStepT full qt sz is224 L p h d = none := by
        simp only [readStepT, hpre, Option.bind_some, if_neg hC]
      refine ⟨fun d' h' => (by rw [hnone] at h'; cases h'), fun _ => ?_⟩
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_self (by simp only [crOk]; omega)

theorem readNodeT_walk {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (full : Bool) (qt : Fin 4) (hqt : sortTagOfQTag qt ≤ 2)
    (sz : ℕ) (hsz64 : 64 ≤ sz) (hszlt : sz < 2 ^ 64) (is224 : Bool)
    (hlabels : (L.map logicalAnswerBip).Nodup)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a)
    {p h : ℕ} (hp : p < 2 ^ 62) (hh : h + 1 < 64) (hP : Lvm.X.rd s.M crP = toWord p)
    (hH : Lvm.X.rd s.M crHc = toWord (h + 1)) {target : Option Digest}
    (prev : ReadWalk target s.M)
    (fix : ∀ d, target = some d → full = false → trimForTag qt d = d) :
    ReadWalk (target.bind (readStepT full qt sz is224 L p h))
      (semXIR (crTape c π L) (readNodeT full qt sz is224 bX pL) s).M := by
  rcases prev with ⟨ok, d, words, found⟩ | ⟨miss, absent⟩
  · rw [found, Option.bind_some]
    have step := readNodeT_sem hbX hbX2 hpL full qt hqt sz hsz64 hszlt is224 hlabels hD hX
      s hM hXs hp hh hP hH ok (fix d found) words
    cases next : readStepT full qt sz is224 L p h d with
    | none => exact Or.inr ⟨step.2 next, rfl⟩
    | some a => exact Or.inl ⟨(step.1 a next).1, a, (step.1 a next).2, rfl⟩
  · rw [absent, Option.bind_none]
    right
    rw [readNodeT, semXIR_ite, miss, ite_eq_left rfl]
    exact ⟨by simpa [semXIR, runPrims] using miss, rfl⟩

theorem readLeafT_sem {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (full : Bool) (qt : Fin 4) (hqt : sortTagOfQTag qt ≤ 2)
    (hlabels : (L.map logicalAnswerBip).Nodup)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (target : Option Digest)
    (hW : ReadWalk target s.M)
    (fixed : ∀ d, target = some d → full = false → trimForTag qt d = d) :
    ∃ ql < 2 ^ 64, Lvm.X.rd (semXIR (crTape c π L) (readLeafT full qt bX pL) s).M crQe = toWord ql ∧
      ∀ t, crCpW (crTape c π L) (Lvm.X.rd (semXIR (crTape c π L) (readLeafT full qt bX pL) s).M crX) ql t =
        crLeafW ((target.bind (readFindT full qt L)).map fun e => xQb e.1) t := by
  set I := crTape c π L with hI
  have hs := hM.1; simp only [regs] at hs
  rw [readLeafT, semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const crQe 0]) (by simp +decide only [WF, Prim.dst, crQe]) hM
  have hQ0 : Lvm.X.rd (semXIR I (.blk [.const crQe 0]) s).M crQe = toWord 0 := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [crQe]; omega)
  have fr0 : ∀ r, r ≠ crQe → Lvm.X.rd (semXIR I (.blk [.const crQe 0]) s).M r = Lvm.X.rd s.M r :=
    fun r hr => by simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
  have hXs0 : ∀ a < L.length, Lvm.X.rd (semXIR I (.blk [.const crQe 0]) s).M (bX + a) = Xi a :=
    fun a ha => by rw [fr0 _ (by simp only [crQe, regs] at hbX ⊢; omega), hXs a ha]
  have hW0 : ReadWalk target (semXIR I (.blk [.const crQe 0]) s).M := by
    unfold ReadWalk at hW ⊢
    rw [fr0 crOk (by decide), fr0 rQ0 (by decide), fr0 rQ1 (by decide), fr0 rQ2 (by decide),
      fr0 rQ3 (by decide)]
    exact hW
  generalize semXIR I (.blk [.const crQe 0]) s = s0 at hM0 hQ0 hXs0 hW0
  have hs0 := hM0.1; simp only [regs] at hs0
  rw [semXIR_ite]
  rcases hW0 with ⟨hOk, d, hT, hc⟩ | ⟨hOk, hc⟩
  · rw [hOk, if_neg (by decide), semXIR_seq, hc, Option.bind_some]
    obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ :=
      readLookT_spec hbX hbX2 hpL full qt hqt hlabels hD hX s0 hM0 hXs0 d (fixed d hc) hT
    have hQ1 := (lk5 crQe (by decide) (by decide)).trans hQ0
    generalize semXIR I (readLookT full qt bX pL) s0 = s1 at lk1 lk2 lk3 lk4 hQ1
    have hs1 := lk4.1; simp only [regs] at hs1
    rw [semXIR_ite]
    cases hk : readIdxT full qt L d with
    | none =>
      rw [lk2 hk, if_pos rfl, readFindT_none hk]
      refine ⟨0, by norm_num, hQ1, fun t => ?_⟩
      simp [crCpW_zero, crLeafW_none]
    | some k =>
      obtain ⟨b, hb, hlo, hfd, hxb⟩ := lk1 k hk
      obtain ⟨hkL, hpre⟩ := readFindT_some hk
      rw [hfd, if_neg (by decide), hpre, Option.map_some]
      have hxl := hD.posE_lt hkL
      have hsm := hD.small
      have hq := hD.hq _ (List.getElem_mem hkL)
      obtain ⟨g1, g2⟩ := cr_get_sem hbX hbX2 hpL I s1 lk4 (b := b) (x := posE4 pL L k) (by omega)
        (by omega) hlo (by rw [lk3 _ (by simp only [regs] at hbX ⊢; omega), hXs0 b hb, hxb])
      have hM2 := inv_sem I (cr_wf_get (bX := bX)) lk4
      rw [semXIR_seq]
      generalize semXIR I (crGet bX) s1 = s2 at g1 g2 hM2
      have hs2 := hM2.1; simp only [regs] at hs2
      refine ⟨L[k].1.size, hq, ?_, fun t => ?_⟩
      · simp only [semXIR, runPrims, List.foldl, Prim.run]
        rw [rd_set_self (by simp only [crQe]; omega), g2, cr_tp_len hD hkL, or_self_eval]
      · have e : Lvm.X.rd (semXIR I (.blk [.op .or crQe crQn crQn]) s2).M crX = toWord (posE4 pL L k) := by
          simp only [semXIR, runPrims, List.foldl, Prim.run]
          rw [rd_set_ne (by decide), g1]
        rw [e, cr_cpW_entry hD hkL t]
  · rw [hOk, if_pos rfl, hc, Option.bind_none, Option.map_none]
    refine ⟨0, by norm_num, by show Lvm.X.rd (runPrims [] s0.M) crQe = _; rw [runPrims_nil, hQ0], fun t => ?_⟩
    rw [crCpW_zero, crLeafW_none]

/-! ## Equivalence between `readFindT true qt` and `findA` under `(L.map Prod.snd).Nodup` -/

theorem findFullT_step_eq_findA {α : Type} {L : Log} (hnd : (L.map Prod.snd).Nodup)
    {qt : Fin 4} {sz : ℕ} (hq : qTagLen sz = qt) (v : Digest) (f : ByteArray × Digest → Option α) :
    ((readFindT true qt L v).bind fun e => if e.1.size = sz then f e else none) =
      ((findA L v).bind fun e => if e.1.size = sz then f e else none) := by
  simp only [readFindT, ↓reduceIte, findA]
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotmem, hndL⟩ := hnd
    simp only [List.find?_cons]
    by_cases hv : e.2 = v
    · subst hv
      have hnone1 : L.find? (fun x => decide (qTag x.1 = qt ∧ x.2 = e.2)) = none := by
        rw [List.find?_eq_none]
        intro x hx; simp only [decide_eq_true_eq, not_and]
        intro _ hxv; exact hnotmem (hxv ▸ List.mem_map_of_mem hx)
      by_cases hsz : e.1.size = sz
      · have hqt : qTag e.1 = qt := by rw [qTag, hsz, hq]
        simp [hqt, hsz]
      · by_cases hqt : qTag e.1 = qt
        · simp [hqt, hsz]
        · simp only [hqt, false_and, decide_false, hsz, ↓reduceIte, hnone1, Option.bind_none,
            decide_true, Option.bind_some]
    · simp only [hv, and_false, decide_false, beq_iff_eq]
      exact ih hndL

/-! ## Walk 1: P17 tag-0 228-bit (`walkPathT`, `read6IRT`) -/

def followPathT (L : Log) : Bool → ℕ → ℕ → Digest → Option Digest
  | _, 0, _, d => some d
  | full, n + 1, p, d => (readStepT full 0 64 false L p n d).bind (followPathT L false n p)

def walkPathT (bX pL : ℕ) : Bool → ℕ → XIR
  | _, 0 => .blk []
  | full, n + 1 =>
    .seq (.blk [.const crHc (toWord (n + 1))])
      (.seq (readNodeT full 0 64 false bX pL) (walkPathT bX pL false n))

theorem readStepT_fixed_0 (full : Bool) (L : Log) (p n : ℕ) (d a : Digest)
    (h : readStepT full 0 64 false L p n d = some a) : trimDigest a = a := by
  unfold readStepT at h
  cases hf : readFindT full 0 L d with
  | none => simp [hf] at h
  | some e =>
    by_cases he : e.1.size = 64
    · simp only [hf, Option.bind_some, if_pos he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      rw [← h, trimDigest_idempotent]
    · simp [hf, he] at h

theorem followPathT_fixed (L : Log) (full : Bool) (n p : ℕ) (d a : Digest)
    (h : followPathT L full (n + 1) p d = some a) : trimDigest a = a := by
  induction n generalizing full d with
  | zero =>
    cases step : readStepT full 0 64 false L p 0 d with
    | none => simp [followPathT, step] at h
    | some b =>
      have eq : b = a := by simpa only [followPathT, step, Option.bind_some, Option.some.injEq] using h
      rw [← eq]; exact readStepT_fixed_0 full L p 0 d b step
  | succ n ih =>
    obtain ⟨b, _, tail⟩ := Option.bind_eq_some_iff.mp h
    exact ih false b tail

private theorem xWin_eq_win' (q : ByteArray) (k : ℕ) : xWin q k = win q k := rfl

theorem followPathT_false_eq_descendInnerT (L : Log) (n p : ℕ) (d : Digest) :
    followPathT L false n p d = descendInnerT L n d p := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [followPathT, descendInnerT, readStepT, readFindT, Bool.false_eq_true, ↓reduceIte,
      Option.bind_assoc]
    congr 1; funext e
    by_cases h : e.1.size = 64
    · simp only [h, ↓reduceIte, Option.bind_some, ih]
      congr 1
    · simp only [h, ↓reduceIte, Option.bind_none]

theorem followPathT_true_eq_descendT {L : Log} (hnd : (L.map Prod.snd).Nodup)
    (n p : ℕ) (d : Digest) :
    followPathT L true n p d = descendT L n d p := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [followPathT, descendT, readStepT, Option.bind_assoc]
    have hstep : ∀ e : ByteArray × Digest,
        (if e.1.size = 64 then some (trimDigest (if p / 2 ^ n % 2 = 0 then xWin e.1 0 else xWin e.1 32)) else none).bind
          (followPathT L false n p) =
        if e.1.size = 64 then descendInnerT L n (Scheme.child e.1 (p / 2 ^ n % 2)) p else none := fun e => by
      by_cases h : e.1.size = 64
      · simp only [h, ↓reduceIte, Option.bind_some, followPathT_false_eq_descendInnerT]
        congr 1
      · simp only [h, ↓reduceIte, Option.bind_none]
    simp only [Bool.false_eq_true, ↓reduceIte, hstep]
    exact findFullT_step_eq_findA hnd qTagLen_64 d
      (fun e => descendInnerT L n (Scheme.child e.1 (p / 2 ^ n % 2)) p)

theorem wf_walkPathT (bX pL : ℕ) (full : Bool) (D : ℕ) : WF (walkPathT bX pL full D) := by
  induction D generalizing full with
  | zero => simp [walkPathT, WF]
  | succ n ih => simp +decide [walkPathT, WF, Prim.dst, crHc, wf_readNodeT, ih]

theorem nw_walkPathT_counter (bX pL : ℕ) (full : Bool) (D : ℕ) :
    ¬ Writes (walkPathT bX pL full D) crCp := by
  induction D generalizing full with
  | zero => simp [walkPathT, Writes]
  | succ n ih =>
    have hn := nw_readNodeT full 0 64 false bX pL (.inr (.inr (.inr rfl)))
    simp only [walkPathT, Writes, not_or]
    exact ⟨by simp +decide [Prim.dst, crHc, crCp], hn, ih false⟩

theorem noLoop_walkPathT (bX pL : ℕ) (full : Bool) (D : ℕ) : NoLoopT (walkPathT bX pL full D) := by
  induction D generalizing full with
  | zero => simp [walkPathT, NoLoopT]
  | succ n ih => simp [walkPathT, NoLoopT, noLoop_readNodeT, ih]

theorem outs_walkPathT (bX pL : ℕ) (full : Bool) (D t : ℕ) : outs (walkPathT bX pL full D) t = 0 := by
  induction D generalizing full with
  | zero => simp [walkPathT, outs]
  | succ n ih => simp [walkPathT, outs, outs_readNodeT, ih]

theorem hasOut_walkPathT (bX pL : ℕ) (full : Bool) (D : ℕ) : hasOut (walkPathT bX pL full D) = false := by
  induction D generalizing full with
  | zero => simp [walkPathT, hasOut]
  | succ n ih => simp [walkPathT, hasOut, hasOut_readNodeT, ih]

theorem size_walkPathT (bX pL D : ℕ) (full : Bool) :
    sizeIR (walkPathT bX pL full D) = 1 + 331 * D - (if D = 0 ∨ full = false then 0 else 6) := by
  induction D generalizing full with
  | zero => simp [walkPathT, sizeIR, blkSteps]
  | succ n ih =>
    simp only [walkPathT, sizeIR, size_readNodeT, ih, List.length_cons, List.length_nil, blkSteps]
    cases full <;> simp [sortTagOfQTag, lookTIRSize] <;> omega

theorem cost_walkPathT (bX pL D t : ℕ) (full : Bool) :
    cost (walkPathT bX pL full D) t = 1 + 10532 * D - (if D = 0 ∨ full = false then 0 else 6) := by
  induction D generalizing full with
  | zero => simp [walkPathT, cost, blkSteps]
  | succ n ih =>
    simp only [walkPathT, cost, cost_readNodeT, ih, List.length_cons, List.length_nil, blkSteps]
    cases full <;> simp [sortTagOfQTag, lookTIRCost] <;> omega

theorem walkPathT_sem {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hlabels : (L.map logicalAnswerBip).Nodup)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    {p : ℕ} (hp : p < 2 ^ 62) :
    ∀ (n : ℕ), n < 64 → ∀ (full : Bool) (target : Option Digest) (s : St),
      Inv s.M → (∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) → Lvm.X.rd s.M crP = toWord p →
      ReadWalk target s.M → (∀ d, target = some d → full = false → trimDigest d = d) →
      let after := semXIR (crTape c π L) (walkPathT bX pL full n) s
      Inv after.M ∧ ReadWalk (target.bind (followPathT L full n p)) after.M ∧
      (∀ x, regs ≤ x → Lvm.X.rd after.M x = Lvm.X.rd s.M x) ∧
      Lvm.X.rd after.M crP = Lvm.X.rd s.M crP ∧ Lvm.X.rd after.M crWA = Lvm.X.rd s.M crWA := by
  intro n
  induction n with
  | zero =>
    intro hn full target s inv indexed hp0 state fix
    simpa [walkPathT, followPathT, semXIR, runPrims] using
      (show Inv s.M ∧ ReadWalk target s.M ∧ (∀ x, regs ≤ x → Lvm.X.rd s.M x = Lvm.X.rd s.M x) ∧
        Lvm.X.rd s.M crP = Lvm.X.rd s.M crP ∧ Lvm.X.rd s.M crWA = Lvm.X.rd s.M crWA from
        ⟨inv, state, fun _ _ => rfl, rfl, rfl⟩)
  | succ n ih =>
    intro hn full target s inv indexed hp0 state fix
    let I := crTape c π L
    let setHeight : XIR := .blk [.const crHc (toWord (n + 1))]
    let head := semXIR I setHeight s
    let mid := semXIR I (readNodeT full 0 64 false bX pL) head
    have wfHeight : WF setHeight := by simp +decide [setHeight, WF, Prim.dst, crHc]
    have invHead : Inv head.M := inv_sem I wfHeight inv
    have keeps (r : ℕ) (ne : crHc ≠ r) : Lvm.X.rd head.M r = Lvm.X.rd s.M r := rd_set_ne ne
    have hHead : Lvm.X.rd head.M crHc = toWord (n + 1) := by
      have size := inv.1
      exact rd_set_self (by change 119 < s.M.size; change 256 ≤ s.M.size at size; omega)
    have stateHead : ReadWalk target head.M := by
      unfold ReadWalk at state ⊢
      rwa [keeps crOk (by decide), keeps rQ0 (by decide), keeps rQ1 (by decide),
        keeps rQ2 (by decide), keeps rQ3 (by decide)]
    have dataHead : ∀ a < L.length, Lvm.X.rd head.M (bX + a) = Xi a := fun a ha => by
      rw [keeps _ (by change 119 ≠ bX + a; change 256 ≤ bX at hbX; omega), indexed _ ha]
    have proofHead := readNodeT_walk hbX hbX2 hpL full 0 (by decide) 64 (by decide) (by decide) false
      hlabels hD hX head invHead dataHead hp hn ((keeps _ (by decide)).trans hp0) hHead stateHead
      (fun d hd hf => by simpa [trimForTag] using fix d hd hf)
    have invMid : Inv mid.M := inv_sem I (wf_readNodeT ..) invHead
    have keepHeap (r : ℕ) (hr : regs ≤ r) : Lvm.X.rd mid.M r = Lvm.X.rd s.M r := by
      rw [hframeK I _ head (loK_readNodeT ..) r hr]
      exact keeps _ (by change 119 ≠ r; change 256 ≤ r at hr; omega)
    have keepRegs (r : ℕ) (hr : r = crP ∨ r = crWA) : Lvm.X.rd mid.M r = Lvm.X.rd s.M r := by
      rw [frame I _ head (wf_readNodeT ..) invHead _ (by rcases hr with rfl | rfl <;> decide)
        (nw_readNodeT full 0 64 false bX pL (hr.elim Or.inl (fun t => Or.inr (Or.inl t))))]
      exact keeps r (by rcases hr with rfl | rfl <;> decide)
    have nextIndex : ∀ j < L.length, Lvm.X.rd mid.M (bX + j) = Xi j :=
      fun j hj => (keepHeap _ (by omega)).trans (indexed _ hj)
    have nextFix : ∀ d, target.bind (readStepT full 0 64 false L p n) = some d →
        false = false → trimDigest d = d := by
      intro d ok _
      obtain ⟨a, _, done⟩ := Option.bind_eq_some_iff.mp ok
      exact readStepT_fixed_0 full L p n a d done
    obtain ⟨valid, found, heap, regP, regWA⟩ := ih (by omega) false _
      mid invMid nextIndex ((keepRegs _ (.inl rfl)).trans hp0) proofHead nextFix
    simp only [walkPathT, semXIR_seq]
    refine ⟨valid, ?_, fun x hx => (heap x hx).trans (keepHeap x hx),
      regP.trans (keepRegs _ (.inl rfl)), regWA.trans (keepRegs _ (.inr rfl))⟩
    have hbind : target.bind (followPathT L full (n + 1) p) =
        (target.bind (readStepT full 0 64 false L p n)).bind (followPathT L false n p) := by
      rw [Option.bind_assoc]; rfl
    rw [hbind]; exact found

def projectedPosT (bX pL capW D z occ : ℕ) : XIR :=
  .seq (.seq (.blk (crCapGPs capW D)) crLd4) (.seq (.blk [.const crOk 1])
    (.seq (walkPathT bX pL true D) (.seq (readLeafT (decide (D = 0)) 0 bX pL) (.seq (crCopyG z occ)
      (.blk [.op .add crP crP cOne])))))

def projectedReadT (D : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : Option (List UInt8) :=
  (cap[p / 2 ^ D]?).bind fun v =>
    ((followPathT L true D p v).bind (readFindT (decide (D = 0)) 0 L)).map fun e => xQb e.1

def projectedReadIRT (bX pL capW wB nPos D z occ : ℕ) : XIR :=
  .seq (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)])
    (.loopK crCp crNp (toWord nPos) (projectedPosT bX pL capW D z occ))

def projectedRowT (ht lv z occ : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List BF64 :=
  List.replicate z 0 ++ xRowOf decLE occ ((projectedReadT (ht - lv) L cap (p % 2 ^ ht)).getD [])

theorem projectedRowT_word {ht lv z occ : ℕ} (L : Log) (cap : List Digest) {p : ℕ}
    (hp : p < 2 ^ ht) {t : ℕ} (ht' : t < z + occ) :
    wK (crGRowW z (projectedReadT (ht - lv) L cap p) t) = (projectedRowT ht lv z occ L cap p).getD t 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [projectedRowT, xRowOf] using ht')]
  simp only [projectedRowT, Nat.mod_eq_of_lt hp, xRowOf, crGRowW]
  rw [List.getElem_append]
  split_ifs with h1 h2 h2
  · simp; rfl
  · simp only [List.length_replicate] at h2; omega
  · simp only [List.length_replicate] at h2; omega
  · simp [wK_crLeafW]

theorem projectedRowT_eq_wordOfBip (S : Scheme) {L : Log} (hnd : (L.map Prod.snd).Nodup)
    (hdec : ∀ b : List UInt8, S.decK (b.take 8) = decLE (b.take 8))
    {ht lv z occ : ℕ} (hlt : lv < ht) (hO : S.occ ht (z + occ) = occ)
    (cap : List Digest) (p : ℕ) :
    projectedRowT ht lv z occ L cap p = wordOfBip S .tag228 L ⟨ht, z + occ, lv, cap⟩ p := by
  have hD : ht - lv ≠ 0 := by omega
  have hread : projectedReadT (ht - lv) L cap (p % 2 ^ ht) =
      leafBytesBip .tag228 L ⟨ht, z + occ, lv, cap⟩ p := by
    simp only [projectedReadT, leafBytesBip, hD, decide_false, if_neg hD]
    congr 1; funext v
    rw [followPathT_true_eq_descendT hnd]
    cases descendT L (ht - lv) v (p % 2 ^ ht) with
    | none => rfl
    | some d =>
      simp only [Option.bind_some, readFindT, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [projectedRowT, wordOfBip, Scheme.padRow, hread]
  show List.replicate z 0 ++ xRowOf decLE occ _ = padRowOf S.decK (z + occ) (S.occ ht (z + occ)) _
  rw [hO, padRowOf, Nat.min_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]
  congr 1
  unfold xRowOf rowOf
  refine List.map_congr_left fun i _ => (hdec _).symm

section PosT
variable {nPos D z occ : ℕ}
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL

theorem projectedPosT_sem (hlabels : (L.map logicalAnswerBip).Nodup) (hD : RdDom pL c π L)
    {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) {capW : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    {p a : ℕ} (hp : p < nPos) (hP : Lvm.X.rd s.M crP = toWord p) (hA : Lvm.X.rd s.M crWA = toWord a)
    (ha : regs ≤ a) (ha2 : a + (z + occ) + 2 < 2 ^ 64) (hsz : a + (z + occ) ≤ s.M.size) :
    (∀ t < z + occ, Lvm.X.rd (semXIR (crTape c π L) (projectedPosT bX pL capW D z occ) s).M (a + t) =
      crGRowW z (projectedReadT D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z + occ) ≤ y) →
      Lvm.X.rd (semXIR (crTape c π L) (projectedPosT bX pL capW D z occ) s).M y = Lvm.X.rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedPosT bX pL capW D z occ) s).M ∧
    Lvm.X.rd (semXIR (crTape c π L) (projectedPosT bX pL capW D z occ) s).M crWA = toWord (a + (z + occ)) ∧
    Lvm.X.rd (semXIR (crTape c π L) (projectedPosT bX pL capW D z occ) s).M crP = toWord (p + 1) := by
  set I := crTape c π L with hI
  have hpc : p / 2 ^ D < cap.length := hcl p hp
  have hs := hM.1; simp only [regs] at hs
  have wf1 : WF (.seq (.blk (crCapGPs capW D)) crLd4) := ⟨by simp +decide only [crCapGPs, WF,
    Prim.dst, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], cr_wf_ld4⟩
  have lo1 : Lo (.seq (.blk (crCapGPs capW D)) crLd4) := ⟨by simp +decide only [crCapGPs, Lo,
    Prim.dst, regs, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], cr_lo_ld4⟩
  have q1 := crG_capLd_sem I s hM hD64 hcw hcap (by omega) hpc hP
  have hH1 := hframe I _ s lo1
  have f1 : ∀ r, r = crP ∨ r = crWA → Lvm.X.rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s).M r =
      Lvm.X.rd s.M r := fun r hr => frame I _ s wf1 hM r (by rcases hr with rfl | rfl <;> decide)
    (by rcases hr with rfl | rfl <;>
      simp +decide only [crCapGPs, crLd4, Writes, Prim.dst, crK, crB, crTA, rQ0, rQ1, rQ2, rQ3,
        crP, crWA, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
  have hM1 := inv_sem I wf1 hM
  have hsz1 := size_sem I (.seq (.blk (crCapGPs capW D)) crLd4) s
  rw [projectedPosT, semXIR_seq]
  generalize semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s = s1 at q1 hH1 f1 hM1 hsz1
  have wf2 : WF (.blk [.const crOk 1]) := by simp +decide [WF, Prim.dst, crOk]
  have hs1 := hM1.1; simp only [regs] at hs1
  have r2 : ∀ r, r ≠ crOk → Lvm.X.rd (semXIR I (.blk [.const crOk 1]) s1).M r = Lvm.X.rd s1.M r :=
    fun r hr => rd_set_ne (Ne.symm hr)
  have o2 : Lvm.X.rd (semXIR I (.blk [.const crOk 1]) s1).M crOk = 1 :=
    rd_set_self (by simp only [crOk]; omega)
  have hM2 := inv_sem I wf2 hM1
  have hsz2 := size_sem I (.blk [.const crOk 1]) s1
  rw [semXIR_seq]
  generalize semXIR I (.blk [.const crOk 1]) s1 = s2 at r2 o2 hM2 hsz2
  have hW2 : ReadWalk (some cap[p / 2 ^ D]) s2.M := by
    refine .inl ⟨o2, cap[p / 2 ^ D], ?_, rfl⟩
    rw [r2 rQ0 (by decide), r2 rQ1 (by decide), r2 rQ2 (by decide), r2 rQ3 (by decide)]
    exact q1
  have hH2 : ∀ y, regs ≤ y → Lvm.X.rd s2.M y = Lvm.X.rd s.M y := fun y hy => by
    rw [r2 y (by simp only [crOk, regs] at *; omega), hH1 y hy]
  have hP2 : Lvm.X.rd s2.M crP = toWord p := by rw [r2 _ (by decide), f1 _ (.inl rfl), hP]
  have hA2 : Lvm.X.rd s2.M crWA = toWord a := by rw [r2 _ (by decide), f1 _ (.inr rfl), hA]
  let target := followPathT L true D p cap[p / 2 ^ D]
  obtain ⟨n2, n1, hHeap, hPos, hAddr⟩ := walkPathT_sem hbX hbX2 hpL hlabels hD hX
    (by omega) D hD64 true (some cap[p / 2 ^ D]) s2 hM2
    (fun j hj => by rw [hH2 _ (by omega), hXs j hj]) hP2 hW2 (by simp)
  change ReadWalk target _ at n1
  have fixTarget : ∀ d, target = some d → decide (D = 0) = false → trimForTag 0 d = d := by
    intro d hd hD0
    cases D with
    | zero => simp at hD0
    | succ n => simpa [trimForTag] using followPathT_fixed L true n p _ d hd
  have hH3 y hy := (hHeap y hy).trans (hH2 y hy)
  have hP3 := hPos.trans hP2
  have hA3 := hAddr.trans hA2
  have hsz3 := size_sem I (walkPathT bX pL true D) s2
  rw [semXIR_seq]
  generalize semXIR I (walkPathT bX pL true D) s2 = s3 at n1 n2 hH3 hP3 hA3 hsz3
  obtain ⟨ql, hql, c1, c2⟩ := readLeafT_sem hbX hbX2 hpL (decide (D = 0)) 0 (by decide) hlabels hD hX s3 n2
    (fun a' ha' => by rw [hH3 _ (by simp only [regs] at hbX ⊢; omega), hXs a' ha']) target n1 fixTarget
  have hH4 := hframeK I (readLeafT (decide (D = 0)) 0 bX pL) s3 (loK_readLeafT ..)
  have hP4 : Lvm.X.rd (semXIR I (readLeafT (decide (D = 0)) 0 bX pL) s3).M crP = toWord p := by
    rw [frame I _ s3 (wf_readLeafT ..) n2 crP (by decide) (nw_readLeafT _ _ _ _ (.inl rfl)), hP3]
  have hA4 : Lvm.X.rd (semXIR I (readLeafT (decide (D = 0)) 0 bX pL) s3).M crWA = toWord a := by
    rw [frame I _ s3 (wf_readLeafT ..) n2 crWA (by decide) (nw_readLeafT _ _ _ _ (.inr (.inl rfl))), hA3]
  have hM4 := inv_sem I (wf_readLeafT (decide (D = 0)) 0 bX pL) n2
  have hsz4 := size_sem I (readLeafT (decide (D = 0)) 0 bX pL) s3
  rw [semXIR_seq]
  generalize semXIR I (readLeafT (decide (D = 0)) 0 bX pL) s3 = s4 at c1 c2 hH4 hP4 hA4 hM4 hsz4
  obtain ⟨k1, k2, k3, k4, k5⟩ := crCopyG_sem I s4 hM4 hql ho ha ha2 (by omega) rfl c1 hA4
  rw [semXIR_seq]
  generalize semXIR I (crCopyG z occ) s4 = s5 at k1 k2 k3 k4 k5
  have hs5 := k3.1; simp only [regs] at hs5
  have hc5 : Lvm.X.rd s5.M cOne = 1 := k3.2 0 (by decide)
  have wf6 : WF (.blk [.op .add crP crP cOne]) := by simp +decide only [WF, Prim.dst, crP]
  have r6 : ∀ r, r ≠ crP → Lvm.X.rd (semXIR I (.blk [.op .add crP crP cOne]) s5).M r = Lvm.X.rd s5.M r :=
    fun r hr => by simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
  refine ⟨fun t ht => ?_, fun y hy1 hy2 => ?_, inv_sem I wf6 k3, ?_, ?_⟩
  · rw [r6 _ (by simp only [crP, regs] at *; omega), k1 t ht, crCpRowG, crGRowW]
    split_ifs
    · rfl
    · rw [c2, projectedReadT, List.getElem?_eq_getElem hpc]; rfl
  · rw [r6 _ (by simp only [crP, regs] at *; omega), k2 y hy1 hy2, hH4 y hy1, hH3 y hy1]
  · rw [r6 _ (by decide), k4]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [crP]; omega), k5, hP4, hc5, add_one_toWord]

theorem projectedPosT_loop (hlabels : (L.map logicalAnswerBip).Nodup) (hD : RdDom pL c π L)
    {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    {capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) :
    ∀ (m j : ℕ) (s : St), j + m ≤ nPos → Inv s.M → bX ≤ s.M.size →
      (∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) → Lvm.X.rd s.M crP = toWord j →
      Lvm.X.rd s.M crWA = toWord (wB + (z + occ) * j) →
      (∀ q, j ≤ q → q < j + m → ∀ t < z + occ,
        Lvm.X.rd (iterL (semXIR (crTape c π L) (projectedPosT bX pL capW D z occ)) crCp m s).M (wB + (z + occ) * q + t) =
          crGRowW z (projectedReadT D L cap q) t) ∧
      (∀ y, regs ≤ y → (y < wB + (z + occ) * j ∨ wB + (z + occ) * (j + m) ≤ y) →
        Lvm.X.rd (iterL (semXIR (crTape c π L) (projectedPosT bX pL capW D z occ)) crCp m s).M y = Lvm.X.rd s.M y) ∧
      Inv (iterL (semXIR (crTape c π L) (projectedPosT bX pL capW D z occ)) crCp m s).M
  | 0, j, s, _, hM, _, _, _, _ => ⟨fun _ h1 h2 => by omega, fun _ _ _ => rfl, hM⟩
  | m + 1, j, s, hjm, hM, hsz, hXs, hP, hA => by
    set I := crTape c π L
    have e1 : (z + occ) * (j + 1) = (z + occ) * j + (z + occ) := Nat.mul_succ (z + occ) j
    have hmj : (z + occ) * (j + 1) ≤ (z + occ) * nPos := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨b1, b2, b3, b4, b5⟩ := projectedPosT_sem (z := z) (occ := occ) hbX hbX2 hpL hlabels hD hX
      s hM hXs hcl hcw hn hD64 ho hcap (p := j) (a := wB + (z + occ) * j) (by omega) hP hA
      (by omega) (by omega) (by omega)
    have hM' : Inv (decS crCp (semXIR I (projectedPosT bX pL capW D z occ) s)).M := inv_decS b3 (by decide)
    have dk : ∀ r, r ≠ crCp → Lvm.X.rd (decS crCp (semXIR I (projectedPosT bX pL capW D z occ) s)).M r =
        Lvm.X.rd (semXIR I (projectedPosT bX pL capW D z occ) s).M r := fun r hr => rd_decS (Ne.symm hr) _
    have hy : ∀ y, regs ≤ y → y ≠ crCp := fun y hy => by simp only [crCp, regs] at *; omega
    have hsz' : bX ≤ (decS crCp (semXIR I (projectedPosT bX pL capW D z occ) s)).M.size := by
      rw [size_decS, size_sem]; exact hsz
    obtain ⟨d1, d2, d3⟩ := projectedPosT_loop hlabels hD hX hcl hcw hn hD64 ho hcap hwB hwB2 m (j + 1) _
      (by omega) hM' hsz'
      (fun a ha => by
        rw [dk _ (hy _ (by simp only [regs] at hbX ⊢; omega)),
          b2 _ (by simp only [regs] at hbX ⊢; omega) (.inr (by omega)), hXs a ha])
      (by rw [dk _ (by decide), b5])
      (by rw [dk _ (by decide), b4, e1, Nat.add_assoc])
    have e3 : (z + occ) * (j + 1 + m) = (z + occ) * (j + (m + 1)) := by
      rw [show j + 1 + m = j + (m + 1) by omega]
    rw [e3] at d2
    simp only [iterL]
    refine ⟨fun q h1 h2 t ht => ?_, fun y hy1 hy2 => ?_, d3⟩
    · by_cases hq : q = j
      · subst hq
        rw [d2 _ (by simp only [regs] at hwB ⊢; omega) (.inl (by omega)),
          dk _ (hy _ (by simp only [regs] at hwB ⊢; omega)), b1 t ht]
      · exact d1 q (by omega) (by omega) t ht
    · have h2 : y < wB + (z + occ) * (j + 1) ∨ wB + (z + occ) * (j + (m + 1)) ≤ y := by
        rcases hy2 with h | h
        · exact .inl (by rw [e1]; omega)
        · exact .inr h
      have h3 : y < wB + (z + occ) * j ∨ wB + (z + occ) * j + (z + occ) ≤ y := by
        rcases hy2 with h | h
        · exact .inl h
        · refine .inr (le_trans ?_ h)
          rw [Nat.add_assoc, ← e1]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      rw [d2 _ hy1 h2, dk _ (hy _ hy1), b2 _ hy1 h3]

theorem projectedReadIRT_sem4 (hlabels : (L.map logicalAnswerBip).Nodup) (hD : RdDom pL c π L)
    {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) {capW wB : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) (hsz : bX ≤ s.M.size) :
    (∀ p < nPos, ∀ t < z + occ,
      Lvm.X.rd (semXIR (crTape c π L) (projectedReadIRT bX pL capW wB nPos D z occ) s).M (wB + (z + occ) * p + t) =
        crGRowW z (projectedReadT D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * nPos ≤ y) →
      Lvm.X.rd (semXIR (crTape c π L) (projectedReadIRT bX pL capW wB nPos D z occ) s).M y = Lvm.X.rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedReadIRT bX pL capW wB nPos D z occ) s).M := by
  set I := crTape c π L
  have hs := hM.1; simp only [regs] at hs
  have wf0 : WF (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) := by
    simp +decide only [WF, Prim.dst, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have r0 : Lvm.X.rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s).M crP = toWord 0 ∧
      Lvm.X.rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s).M crWA = toWord (wB + (z + occ) * 0) ∧
      Lvm.X.rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s).M crNp = toWord nPos := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crP, crWA, crNp]; omega)) only [rd_set_self, rd_set_ne]
    all_goals rfl
  have hH0 := hframe I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s
    (by simp +decide only [Lo, Prim.dst, regs, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true])
  have hM0 := inv_sem I wf0 hM
  have hsz0 := size_sem I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s
  rw [projectedReadIRT, semXIR_seq]
  generalize semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s = s0 at r0 hH0 hM0 hsz0
  obtain ⟨p0, a0, n0⟩ := r0
  have hE : ∀ i, i ≠ crCp → i ≠ cTmp → Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) i = Lvm.X.rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hcnt : Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) crCp = toWord nPos :=
    entryK_count hM0 (by decide) (by decide) (by decide) n0
  have hME := inv_entryK (c := crCp) (n := crNp) (K := toWord nPos) hM0 (by decide)
  have e : semXIR I (.loopK crCp crNp (toWord nPos) (projectedPosT bX pL capW D z occ)) s0 =
      iterL (semXIR I (projectedPosT bX pL capW D z occ)) crCp nPos
        ⟨entryK crCp crNp (toWord nPos) s0.M, s0.o⟩ := by
    simp only [semXIR, hcnt, toNat_toWord (show nPos < 2 ^ 64 by omega)]
  rw [e]
  have hy : ∀ y, regs ≤ y → y ≠ crCp ∧ y ≠ cTmp := fun y hy => by simp only [crCp, cTmp, regs] at *; omega
  have hHE : ∀ y, regs ≤ y → Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) y = Lvm.X.rd s.M y :=
    fun y hy' => by rw [hE y (hy y hy').1 (hy y hy').2, hH0 y hy']
  have e0 : (z + occ) * (0 + nPos) = (z + occ) * nPos := by rw [Nat.zero_add]
  obtain ⟨d1, d2, d3⟩ := projectedPosT_loop hbX hbX2 hpL hlabels hD hX hcl hcw hn hD64 ho hcap hwB hwB2 nPos 0
    ⟨entryK crCp crNp (toWord nPos) s0.M, s0.o⟩ (by omega) hME (by simp only [size_entryK]; omega)
    (fun a ha => by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) (bX + a) = _; rw [hHE _ (by simp only [regs] at hbX ⊢; omega), hXs a ha])
    (by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) crP = _; rw [hE _ (by decide) (by decide), p0])
    (by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) crWA = _; rw [hE _ (by decide) (by decide), a0])
  rw [e0] at d2
  refine ⟨fun q hq t ht => d1 q (by omega) (by omega) t ht, fun y hy1 hy2 => ?_, d3⟩
  rw [d2 y hy1 (by omega)]
  show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) y = _; rw [hHE y hy1]

end PosT

theorem wf_projectedReadIRT (bX pL capW wB nPos D z occ : ℕ) :
    WF (projectedReadIRT bX pL capW wB nPos D z occ) := by
  have hl := nw_readLeafT (decide (D = 0)) 0 bX pL (.inr (.inr rfl))
  simp +decide [projectedReadIRT, projectedPosT, crLd4, crCapGPs, crCopyBody, crCopyG, crZeroG,
    crZeroBody, WF, Writes, Prim.dst, crP, crOk, crX, crQn, crB, crTA, crWA, cr8, crMk, crCw, crNw,
    crCp, crNp, crV, crK, crQe, crAd, rQ0, rQ1, rQ2, rQ3, wf_readLeafT, wf_walkPathT]
  exact ⟨nw_walkPathT_counter bX pL true D, hl⟩

theorem noLoop_projectedReadIRT (bX pL capW wB nPos D z occ : ℕ) :
    NoLoopT (projectedReadIRT bX pL capW wB nPos D z occ) := by
  simp [projectedReadIRT, projectedPosT, crLd4, crCopyBody, crCopyG, crZeroG, crZeroBody,
    NoLoopT, noLoop_walkPathT, noLoop_readLeafT]

theorem outs_projectedReadIRT (bX pL capW wB nPos D z occ t : ℕ) :
    outs (projectedReadIRT bX pL capW wB nPos D z occ) t = 0 := by
  simp [projectedReadIRT, projectedPosT, crLd4, crCopyBody, crCopyG, crZeroG, crZeroBody,
    outs, outs_walkPathT, outs_readLeafT]

theorem hasOut_projectedReadIRT (bX pL capW wB nPos D z occ : ℕ) :
    hasOut (projectedReadIRT bX pL capW wB nPos D z occ) = false := by
  simp [projectedReadIRT, projectedPosT, crLd4, crCopyBody, crCopyG, crZeroG, crZeroBody,
    hasOut, hasOut_walkPathT, hasOut_readLeafT]

theorem size_projectedReadIRT (bX pL capW wB nPos D z occ : ℕ) :
    sizeIR (projectedReadIRT bX pL capW wB nPos D z occ) = 399 + 331 * D := by
  simp only [projectedReadIRT, projectedPosT, sizeIR, size_walkPathT, size_readLeafT, crCapGPs,
    crLd4, crCopyG, crZeroG, crZeroBody, crCopyBody, blkSteps, List.length_cons, List.length_nil]
  cases D <;> simp [sortTagOfQTag, lookTIRSize] <;> omega

theorem cost_projectedReadIRT (bX pL capW wB nPos D z occ t : ℕ)
    (hn : nPos < 2 ^ 64) (hz : z < 2 ^ 64) (ho : occ < 2 ^ 64) :
    cost (projectedReadIRT bX pL capW wB nPos D z occ) t =
      14 + nPos * (10551 + 10532 * D + 9 * z + 25 * occ) := by
  simp only [projectedReadIRT, projectedPosT, cost, cost_walkPathT, cost_readLeafT, crCapGPs,
    crLd4, crCopyG, crZeroG, crZeroBody, crCopyBody, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hn, toNat_toWord hz, toNat_toWord ho]
  cases D with
  | zero => simp [sortTagOfQTag, lookTIRCost]; norm_num; ring
  | succ n =>
    simp only [sortTagOfQTag, lookTIRCost, Nat.succ_ne_zero, decide_false, Bool.false_eq_true,
      ↓reduceIte, false_or]
    norm_num
    have hsub : 1 + 10532 * (n + 1) - 6 = 10527 + 10532 * n := by omega
    rw [hsub]; ring

/-- Tag-0 228-bit `P17` level-`i` reader (`read6IR` upgraded to `idxIR4T` + `lookTIR`). -/
def read6IRT (i bX pL capW wB : ℕ) : XIR :=
  projectedReadIRT bX pL capW wB (2 ^ ht6 i) (ht6 i - lv6 i) 0 (occ6 i)

def rows6T (i : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List BF64 :=
  projectedRowT (ht6 i) (lv6 i) 0 (occ6 i) L cap p

theorem wf_read6IRT (i bX pL capW wB : ℕ) : WF (read6IRT i bX pL capW wB) := wf_projectedReadIRT ..
theorem noLoopT_read6IRT (i bX pL capW wB : ℕ) : NoLoopT (read6IRT i bX pL capW wB) := noLoop_projectedReadIRT ..
theorem outs_read6IRT (i bX pL capW wB t : ℕ) : outs (read6IRT i bX pL capW wB) t = 0 := outs_projectedReadIRT ..
theorem hasOut_read6IRT (i bX pL capW wB : ℕ) : hasOut (read6IRT i bX pL capW wB) = false := hasOut_projectedReadIRT ..

def readSize6T : ℕ → ℕ
  | 0 => 6688
  | 1 => 6026
  | 2 => 5364
  | 3 => 4371
  | _ => 4040

theorem sizeIR_read6IRT (i bX pL capW wB : ℕ) : sizeIR (read6IRT i bX pL capW wB) = readSize6T i := by
  rw [read6IRT, size_projectedReadIRT]
  rcases i with _ | _ | _ | _ | i <;> simp [ht6, lv6, readSize6T]

def readCost6T : ℕ → ℕ
  | 0 => 443461664782
  | 1 => 99821813774
  | 2 => 22299410446
  | 3 => 18053201934
  | _ => 8336375822

theorem cost_read6IRT (i bX pL capW wB t : ℕ) : cost (read6IRT i bX pL capW wB) t = readCost6T i := by
  have h1 : 2 ^ ht6 i ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) (ht6_le i)
  have h2 := occ6_le i
  rw [read6IRT, cost_projectedReadIRT _ _ _ _ _ _ _ _ _ (by omega) (by decide) (by omega)]
  rcases i with _ | _ | _ | _ | i <;> simp [ht6, lv6, occ6, readCost6T]

theorem cost6_readsT (bX pL : ℕ) (capW wB : ℕ → ℕ) (t : ℕ) :
    (List.range 3).foldr (fun i a => cost (read6IRT i bX pL (capW i) (wB i)) t + a) 0 = 565582889002 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldr_cons,
    List.foldr_nil, cost_read6IRT]
  decide

theorem read6IRT_sem {i bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hlabels : (L.map logicalAnswerBip).Nodup)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : bX ≤ s₂.M.size)
    (hX₂ : ∀ a < L.length, Lvm.X.rd s₂.M (bX + a) =
      Lvm.X.rd (semXIR (extractorInput c π L).toArray (idxIR4T bX pL) s).M (bX + a))
    {capW wB : ℕ} {cap : List Digest} (hcl : cap.length = 2 ^ lv6 i)
    (hcw : capW + 4 * 2 ^ lv6 i < 2 ^ 62)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + occ6 i * 2 ^ ht6 i ≤ bX) :
    (∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK (semXIR (extractorInput c π L).toArray (read6IRT i bX pL capW wB) s₂).M (wB + occ6 i * p + t) =
        (rows6T i L cap p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + occ6 i * 2 ^ ht6 i ≤ y) →
      Lvm.X.rd (semXIR (extractorInput c π L).toArray (read6IRT i bX pL capW wB) s₂).M y = Lvm.X.rd s₂.M y) ∧
    (∀ a < L.length,
      Lvm.X.rd (semXIR (extractorInput c π L).toArray (read6IRT i bX pL capW wB) s₂).M (bX + a) = Lvm.X.rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (read6IRT i bX pL capW wB) s₂).M := by
  have hlh := lv6_le_ht6 i
  have hh := ht6_le i
  have hh2 : 2 ^ ht6 i ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) hh
  have hcl' : ∀ q < 2 ^ ht6 i, q / 2 ^ (ht6 i - lv6 i) < cap.length := fun q hq => by
    rw [hcl, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' hlh]
    exact hq
  have hSX := idxIR4T_sorted hbX hbX2 hpL c π L hs hq ht s hM hsz
  obtain ⟨w1, w2, w3⟩ := projectedReadIRT_sem4 (z := 0) (occ := occ6 i) hbX hbX2 hpL hlabels ⟨hs, hq, ht⟩ hSX s₂ hM₂ hX₂
    hcl' (by rw [hcl]; exact hcw) (by omega) (by omega) (by have := occ6_le i; omega) hcap hwB
    (by simpa using hwB2) hsz₂
  simp only [Nat.zero_add] at w1 w2
  refine ⟨fun p hp t ht'' => ?_, w2, fun a _ => w2 _ (by simp only [regs] at hbX ⊢; omega) (.inr (by omega)), w3⟩
  rw [rdK, read6IRT, w1 p hp t ht'']
  simpa [rows6T] using projectedRowT_word (ht := ht6 i) (lv := lv6 i) (z := 0) (occ := occ6 i) L cap hp (by omega)

/-! ## Walk 2: P17B bipartite 224-bit (`walkPathBip`, `projectedReadMIRBip`) -/

def followPathBip (L : Log) : Bool → ℕ → ℕ → Digest → Option Digest
  | _, 0, _, d => some d
  | full, n + 1, p, d =>
    (readStepT full (bipTag (n + 1)) (bipNodeSize (n + 1)) true L p n d).bind (followPathBip L false n p)

def walkPathBip (bX pL : ℕ) : Bool → ℕ → XIR
  | _, 0 => .blk []
  | full, n + 1 =>
    .seq (.blk [.const crHc (toWord (n + 1))])
      (.seq (readNodeT full (bipTag (n + 1)) (bipNodeSize (n + 1)) true bX pL) (walkPathBip bX pL false n))

theorem sortTagOfQTag_bipTag_le (n : ℕ) : sortTagOfQTag (bipTag n) ≤ 2 := by
  unfold bipTag; split_ifs <;> decide

theorem bipNodeSize_ge64 (n : ℕ) : 64 ≤ bipNodeSize n := by
  unfold bipNodeSize; split_ifs <;> omega

theorem bipNodeSize_lt (n : ℕ) : bipNodeSize n < 2 ^ 64 := by
  unfold bipNodeSize; split_ifs <;> decide

theorem trimForTag_bip_id (qt : Fin 4) (hqt : qt = 1 ∨ qt = 2) (d : Digest) :
    trimForTag qt (trimDigest224 d) = trimDigest224 d := by
  rcases hqt with rfl | rfl <;> simp [trimForTag, trimDigest224_idempotent]

theorem readStepT_fixed_224 (full : Bool) (qt : Fin 4) (sz : ℕ) (L : Log) (p n : ℕ) (d a : Digest)
    (h : readStepT full qt sz true L p n d = some a) : trimDigest224 a = a := by
  unfold readStepT at h
  cases hf : readFindT full qt L d with
  | none => simp [hf] at h
  | some e =>
    by_cases he : e.1.size = sz
    · simp only [hf, Option.bind_some, if_pos he, ↓reduceIte, Option.some.injEq] at h
      rw [← h, trimDigest224_idempotent]
    · simp [hf, he] at h

theorem followPathBip_fixed (L : Log) (full : Bool) (n p : ℕ) (d a : Digest)
    (h : followPathBip L full (n + 1) p d = some a) : trimDigest224 a = a := by
  induction n generalizing full d with
  | zero =>
    cases step : readStepT full (bipTag 1) (bipNodeSize 1) true L p 0 d with
    | none => simp [followPathBip, step] at h
    | some b =>
      have eq : b = a := by simpa only [followPathBip, step, Option.bind_some, Option.some.injEq] using h
      rw [← eq]; exact readStepT_fixed_224 full _ _ L p 0 d b step
  | succ n ih =>
    obtain ⟨b, _, tail⟩ := Option.bind_eq_some_iff.mp h
    exact ih false b tail

theorem followPathBip_false_eq_descendInnerBip (L : Log) (n p : ℕ) (d : Digest) :
    followPathBip L false n p d = descendInnerBip L 0 n d p := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [followPathBip, descendInnerBip, Nat.zero_add, readStepT, readFindT,
      Bool.false_eq_true, ↓reduceIte, Option.bind_assoc]
    congr 1; funext e
    by_cases h : e.1.size = bipNodeSize (n + 1)
    · simp only [h, ↓reduceIte, Option.bind_some, ih]
      congr 1
    · simp only [h, ↓reduceIte, Option.bind_none]

theorem followPathBip_true_eq_descendBip {L : Log} (hnd : (L.map Prod.snd).Nodup)
    (n p : ℕ) (d : Digest) :
    followPathBip L true n p d = descendBip L 0 n d p := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [followPathBip, descendBip, Nat.zero_add, readStepT, Option.bind_assoc]
    have hstep : ∀ e : ByteArray × Digest,
        (if e.1.size = bipNodeSize (n + 1) then
            some (trimDigest224 (if p / 2 ^ n % 2 = 0 then xWin e.1 0 else xWin e.1 32))
          else none).bind (followPathBip L false n p) =
        if e.1.size = bipNodeSize (n + 1) then descendInnerBip L 0 n (child224 e.1 (p / 2 ^ n % 2)) p
        else none := fun e => by
      by_cases h : e.1.size = bipNodeSize (n + 1)
      · simp only [h, ↓reduceIte, Option.bind_some, followPathBip_false_eq_descendInnerBip]
        congr 1
      · simp only [h, ↓reduceIte, Option.bind_none]
    simp only [↓reduceIte, hstep]
    exact findFullT_step_eq_findA hnd (qTagLen_bipNodeSize n) d
      (fun e => descendInnerBip L 0 n (child224 e.1 (p / 2 ^ n % 2)) p)

theorem wf_walkPathBip (bX pL : ℕ) (full : Bool) (D : ℕ) : WF (walkPathBip bX pL full D) := by
  induction D generalizing full with
  | zero => simp [walkPathBip, WF]
  | succ n ih => simp +decide [walkPathBip, WF, Prim.dst, crHc, wf_readNodeT, ih]

theorem nw_walkPathBip_counter (bX pL : ℕ) (full : Bool) (D : ℕ) :
    ¬ Writes (walkPathBip bX pL full D) crCp := by
  induction D generalizing full with
  | zero => simp [walkPathBip, Writes]
  | succ n ih =>
    have hn := nw_readNodeT full (bipTag (n + 1)) (bipNodeSize (n + 1)) true bX pL (.inr (.inr (.inr rfl)))
    simp only [walkPathBip, Writes, not_or]
    exact ⟨by simp +decide [Prim.dst, crHc, crCp], hn, ih false⟩

theorem noLoop_walkPathBip (bX pL : ℕ) (full : Bool) (D : ℕ) : NoLoopT (walkPathBip bX pL full D) := by
  induction D generalizing full with
  | zero => simp [walkPathBip, NoLoopT]
  | succ n ih => simp [walkPathBip, NoLoopT, noLoop_readNodeT, ih]

theorem outs_walkPathBip (bX pL : ℕ) (full : Bool) (D t : ℕ) : outs (walkPathBip bX pL full D) t = 0 := by
  induction D generalizing full with
  | zero => simp [walkPathBip, outs]
  | succ n ih => simp [walkPathBip, outs, outs_readNodeT, ih]

theorem hasOut_walkPathBip (bX pL : ℕ) (full : Bool) (D : ℕ) : hasOut (walkPathBip bX pL full D) = false := by
  induction D generalizing full with
  | zero => simp [walkPathBip, hasOut]
  | succ n ih => simp [walkPathBip, hasOut, hasOut_readNodeT, ih]

def walkBipSize : Bool → ℕ → ℕ
  | _, 0 => 1
  | full, n + 1 =>
    3 + (lookTIRSize (if full then 0 else if bipTag (n + 1) = 0 then 1 else 2)
      (sortTagOfQTag (bipTag (n + 1))) + 52) + walkBipSize false n

def walkBipCost : Bool → ℕ → ℕ
  | _, 0 => 1
  | full, n + 1 =>
    3 + (lookTIRCost (if full then 0 else if bipTag (n + 1) = 0 then 1 else 2)
      (sortTagOfQTag (bipTag (n + 1))) + 49) + walkBipCost false n

theorem size_walkPathBip (bX pL D : ℕ) (full : Bool) :
    sizeIR (walkPathBip bX pL full D) = walkBipSize full D := by
  induction D generalizing full with
  | zero => simp [walkPathBip, walkBipSize, sizeIR, blkSteps]
  | succ n ih =>
    simp only [walkPathBip, walkBipSize, sizeIR, size_readNodeT, ih, blkSteps, List.length_cons, List.length_nil]
    norm_num
    omega

theorem cost_walkPathBip (bX pL D t : ℕ) (full : Bool) :
    cost (walkPathBip bX pL full D) t = walkBipCost full D := by
  induction D generalizing full with
  | zero => simp [walkPathBip, walkBipCost, cost, blkSteps]
  | succ n ih =>
    simp only [walkPathBip, walkBipCost, cost, cost_readNodeT, ih, blkSteps, List.length_cons, List.length_nil]
    norm_num
    omega

theorem walkPathBip_sem {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hlabels : (L.map logicalAnswerBip).Nodup)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    {p : ℕ} (hp : p < 2 ^ 62) :
    ∀ (n : ℕ), n < 64 → ∀ (full : Bool) (target : Option Digest) (s : St),
      Inv s.M → (∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) → Lvm.X.rd s.M crP = toWord p →
      ReadWalk target s.M → (∀ d, target = some d → full = false → trimDigest224 d = d) →
      let after := semXIR (crTape c π L) (walkPathBip bX pL full n) s
      Inv after.M ∧ ReadWalk (target.bind (followPathBip L full n p)) after.M ∧
      (∀ x, regs ≤ x → Lvm.X.rd after.M x = Lvm.X.rd s.M x) ∧
      Lvm.X.rd after.M crP = Lvm.X.rd s.M crP ∧ Lvm.X.rd after.M crWA = Lvm.X.rd s.M crWA := by
  intro n
  induction n with
  | zero =>
    intro hn full target s inv indexed hp0 state fix
    simpa [walkPathBip, followPathBip, semXIR, runPrims] using
      (show Inv s.M ∧ ReadWalk target s.M ∧ (∀ x, regs ≤ x → Lvm.X.rd s.M x = Lvm.X.rd s.M x) ∧
        Lvm.X.rd s.M crP = Lvm.X.rd s.M crP ∧ Lvm.X.rd s.M crWA = Lvm.X.rd s.M crWA from
        ⟨inv, state, fun _ _ => rfl, rfl, rfl⟩)
  | succ n ih =>
    intro hn full target s inv indexed hp0 state fix
    let I := crTape c π L
    let setHeight : XIR := .blk [.const crHc (toWord (n + 1))]
    let head := semXIR I setHeight s
    let mid := semXIR I (readNodeT full (bipTag (n + 1)) (bipNodeSize (n + 1)) true bX pL) head
    have wfHeight : WF setHeight := by simp +decide [setHeight, WF, Prim.dst, crHc]
    have invHead : Inv head.M := inv_sem I wfHeight inv
    have keeps (r : ℕ) (ne : crHc ≠ r) : Lvm.X.rd head.M r = Lvm.X.rd s.M r := rd_set_ne ne
    have hHead : Lvm.X.rd head.M crHc = toWord (n + 1) := by
      have size := inv.1
      exact rd_set_self (by change 119 < s.M.size; change 256 ≤ s.M.size at size; omega)
    have stateHead : ReadWalk target head.M := by
      unfold ReadWalk at state ⊢
      rwa [keeps crOk (by decide), keeps rQ0 (by decide), keeps rQ1 (by decide),
        keeps rQ2 (by decide), keeps rQ3 (by decide)]
    have dataHead : ∀ a < L.length, Lvm.X.rd head.M (bX + a) = Xi a := fun a ha => by
      rw [keeps _ (by change 119 ≠ bX + a; change 256 ≤ bX at hbX; omega), indexed _ ha]
    have hbt12 : bipTag (n + 1) = 1 ∨ bipTag (n + 1) = 2 := by
      unfold bipTag; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have proofHead := readNodeT_walk hbX hbX2 hpL full (bipTag (n + 1)) (sortTagOfQTag_bipTag_le _)
      (bipNodeSize (n + 1)) (bipNodeSize_ge64 _) (bipNodeSize_lt _) true
      hlabels hD hX head invHead dataHead hp hn ((keeps _ (by decide)).trans hp0) hHead stateHead
      (fun d hd hf => by
        have ht := fix d hd hf
        rcases hbt12 with h1 | h2
        · simp [h1, trimForTag, ht]
        · simp [h2, trimForTag, ht])
    have invMid : Inv mid.M := inv_sem I (wf_readNodeT ..) invHead
    have keepHeap (r : ℕ) (hr : regs ≤ r) : Lvm.X.rd mid.M r = Lvm.X.rd s.M r := by
      rw [hframeK I _ head (loK_readNodeT ..) r hr]
      exact keeps _ (by change 119 ≠ r; change 256 ≤ r at hr; omega)
    have keepRegs (r : ℕ) (hr : r = crP ∨ r = crWA) : Lvm.X.rd mid.M r = Lvm.X.rd s.M r := by
      rw [frame I _ head (wf_readNodeT ..) invHead _ (by rcases hr with rfl | rfl <;> decide)
        (nw_readNodeT full _ _ true bX pL (hr.elim Or.inl (fun t => Or.inr (Or.inl t))))]
      exact keeps r (by rcases hr with rfl | rfl <;> decide)
    have nextIndex : ∀ j < L.length, Lvm.X.rd mid.M (bX + j) = Xi j :=
      fun j hj => (keepHeap _ (by omega)).trans (indexed _ hj)
    have nextFix : ∀ d, target.bind (readStepT full (bipTag (n + 1)) (bipNodeSize (n + 1)) true L p n) = some d →
        false = false → trimDigest224 d = d := by
      intro d ok _
      obtain ⟨a, _, done⟩ := Option.bind_eq_some_iff.mp ok
      exact readStepT_fixed_224 full _ _ L p n a d done
    obtain ⟨valid, found, heap, regP, regWA⟩ := ih (by omega) false _
      mid invMid nextIndex ((keepRegs _ (.inl rfl)).trans hp0) proofHead nextFix
    simp only [walkPathBip, semXIR_seq]
    refine ⟨valid, ?_, fun x hx => (heap x hx).trans (keepHeap x hx),
      regP.trans (keepRegs _ (.inl rfl)), regWA.trans (keepRegs _ (.inr rfl))⟩
    have hbind : target.bind (followPathBip L full (n + 1) p) =
        (target.bind (readStepT full (bipTag (n + 1)) (bipNodeSize (n + 1)) true L p n)).bind
          (followPathBip L false n p) := by
      rw [Option.bind_assoc]; rfl
    rw [hbind]; exact found

def projectedPosMBip (bX pL capW D z occ : ℕ) : XIR :=
  .seq (.seq (.blk (crCapGPs capW D)) crLd4M) (.seq (.blk [.const crOk 1])
    (.seq (walkPathBip bX pL true D) (.seq (readLeafT (decide (D = 0)) 1 bX pL) (.seq (crCopyG z occ)
      (.blk [.op .add crP crP cOne])))))

def projectedReadBip (D : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : Option (List UInt8) :=
  (cap[p / 2 ^ D]?).bind fun v =>
    ((followPathBip L true D p v).bind (readFindT (decide (D = 0)) 1 L)).map fun e => xQb e.1

/-- Bipartite 224-bit column reader with RAM cap (`projectedReadMIR` upgraded to `idxIR4T` + `lookTIR`). -/
def projectedReadMIRBip (bX pL capW wB nPos D z occ : ℕ) : XIR :=
  .seq (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)])
    (.loopK crCp crNp (toWord nPos) (projectedPosMBip bX pL capW D z occ))

def projectedRowBip (ht lv z occ : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List BF64 :=
  List.replicate z 0 ++ xRowOf decLE occ ((projectedReadBip (ht - lv) L cap (p % 2 ^ ht)).getD [])

theorem projectedRowBip_word {ht lv z occ : ℕ} (L : Log) (cap : List Digest) {p : ℕ}
    (hp : p < 2 ^ ht) {t : ℕ} (ht' : t < z + occ) :
    wK (crGRowW z (projectedReadBip (ht - lv) L cap p) t) = (projectedRowBip ht lv z occ L cap p).getD t 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [projectedRowBip, xRowOf] using ht')]
  simp only [projectedRowBip, Nat.mod_eq_of_lt hp, xRowOf, crGRowW]
  rw [List.getElem_append]
  split_ifs with h1 h2 h2
  · simp; rfl
  · simp only [List.length_replicate] at h2; omega
  · simp only [List.length_replicate] at h2; omega
  · simp [wK_crLeafW]

theorem projectedRowBip_eq_wordOfBip (S : Scheme) {L : Log} (hnd : (L.map Prod.snd).Nodup)
    (hdec : ∀ b : List UInt8, S.decK (b.take 8) = decLE (b.take 8))
    {ht lv z occ : ℕ} (hlt : lv < ht) (hO : S.occ ht (z + occ) = occ)
    (cap : List Digest) (p : ℕ) :
    projectedRowBip ht lv z occ L cap p = wordOfBip S .bip224 L ⟨ht, z + occ, lv, cap⟩ p := by
  have hD : ht - lv ≠ 0 := by omega
  have hread : projectedReadBip (ht - lv) L cap (p % 2 ^ ht) =
      leafBytesBip .bip224 L ⟨ht, z + occ, lv, cap⟩ p := by
    simp only [projectedReadBip, leafBytesBip, hD, decide_false, if_neg hD]
    congr 1; funext v
    rw [followPathBip_true_eq_descendBip hnd]
    cases descendBip L 0 (ht - lv) v (p % 2 ^ ht) with
    | none => rfl
    | some d =>
      simp only [Option.bind_some, readFindT, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [projectedRowBip, wordOfBip, Scheme.padRow, hread]
  show List.replicate z 0 ++ xRowOf decLE occ _ = padRowOf S.decK (z + occ) (S.occ ht (z + occ)) _
  rw [hO, padRowOf, Nat.min_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]
  congr 1
  unfold xRowOf rowOf
  refine List.map_congr_left fun i _ => (hdec _).symm

section PosMBip
variable {nPos D z occ : ℕ}
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL

theorem projectedPosMBip_sem (hlabels : (L.map logicalAnswerBip).Nodup) (hD : RdDom pL c π L)
    {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) {capW : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcR : regs ≤ capW)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      Lvm.X.rd s.M (capW + 4 * e + m) = (packBytes cap[e].toList).getD m 0)
    {p a : ℕ} (hp : p < nPos) (hP : Lvm.X.rd s.M crP = toWord p) (hA : Lvm.X.rd s.M crWA = toWord a)
    (ha : regs ≤ a) (ha2 : a + (z + occ) + 2 < 2 ^ 64) (hsz : a + (z + occ) ≤ s.M.size) :
    (∀ t < z + occ, Lvm.X.rd (semXIR (crTape c π L) (projectedPosMBip bX pL capW D z occ) s).M (a + t) =
      crGRowW z (projectedReadBip D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z + occ) ≤ y) →
      Lvm.X.rd (semXIR (crTape c π L) (projectedPosMBip bX pL capW D z occ) s).M y = Lvm.X.rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedPosMBip bX pL capW D z occ) s).M ∧
    Lvm.X.rd (semXIR (crTape c π L) (projectedPosMBip bX pL capW D z occ) s).M crWA = toWord (a + (z + occ)) ∧
    Lvm.X.rd (semXIR (crTape c π L) (projectedPosMBip bX pL capW D z occ) s).M crP = toWord (p + 1) := by
  set I := crTape c π L with hI
  have hpc : p / 2 ^ D < cap.length := hcl p hp
  have hs := hM.1; simp only [regs] at hs
  have wf1 : WF (.seq (.blk (crCapGPs capW D)) crLd4M) := ⟨by simp +decide only [crCapGPs, WF,
    Prim.dst, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], crM_wf_ld4⟩
  have lo1 : Lo (.seq (.blk (crCapGPs capW D)) crLd4M) := ⟨by simp +decide only [crCapGPs, Lo,
    Prim.dst, regs, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], crM_lo_ld4⟩
  have q1 := crG_capLdM_sem I s hM hD64 hcw hcR hcap (by omega) hpc hP
  have hH1 := hframe I _ s lo1
  have f1 : ∀ r, r = crP ∨ r = crWA → Lvm.X.rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4M) s).M r =
      Lvm.X.rd s.M r := fun r hr => frame I _ s wf1 hM r (by rcases hr with rfl | rfl <;> decide)
    (by rcases hr with rfl | rfl <;>
      simp +decide only [crCapGPs, crLd4M, Writes, Prim.dst, crK, crB, crTA, rQ0, rQ1, rQ2, rQ3,
        crP, crWA, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
  have hM1 := inv_sem I wf1 hM
  have hsz1 := size_sem I (.seq (.blk (crCapGPs capW D)) crLd4M) s
  rw [projectedPosMBip, semXIR_seq]
  generalize semXIR I (.seq (.blk (crCapGPs capW D)) crLd4M) s = s1 at q1 hH1 f1 hM1 hsz1
  have wf2 : WF (.blk [.const crOk 1]) := by simp +decide [WF]
  have hs1 := hM1.1; simp only [regs] at hs1
  have r2 : ∀ r, r ≠ crOk → Lvm.X.rd (semXIR I (.blk [.const crOk 1]) s1).M r = Lvm.X.rd s1.M r :=
    fun r hr => rd_set_ne (Ne.symm hr)
  have o2 : Lvm.X.rd (semXIR I (.blk [.const crOk 1]) s1).M crOk = 1 :=
    rd_set_self (by simp only [crOk]; omega)
  have hM2 := inv_sem I wf2 hM1
  have hsz2 := size_sem I (.blk [.const crOk 1]) s1
  rw [semXIR_seq]
  generalize semXIR I (.blk [.const crOk 1]) s1 = s2 at r2 o2 hM2 hsz2
  have hW2 : ReadWalk (some cap[p / 2 ^ D]) s2.M := by
    refine .inl ⟨o2, cap[p / 2 ^ D], ?_, rfl⟩
    rw [r2 rQ0 (by decide), r2 rQ1 (by decide), r2 rQ2 (by decide), r2 rQ3 (by decide)]
    exact q1
  have hH2 : ∀ y, regs ≤ y → Lvm.X.rd s2.M y = Lvm.X.rd s.M y := fun y hy => by
    rw [r2 y (by simp only [crOk, regs] at *; omega), hH1 y hy]
  have hP2 : Lvm.X.rd s2.M crP = toWord p := by rw [r2 _ (by decide), f1 _ (.inl rfl), hP]
  have hA2 : Lvm.X.rd s2.M crWA = toWord a := by rw [r2 _ (by decide), f1 _ (.inr rfl), hA]
  let target := followPathBip L true D p cap[p / 2 ^ D]
  obtain ⟨n2, n1, hHeap, hPos, hAddr⟩ := walkPathBip_sem hbX hbX2 hpL hlabels hD hX
    (by omega) D hD64 true (some cap[p / 2 ^ D]) s2 hM2
    (fun j hj => by rw [hH2 _ (by omega), hXs j hj]) hP2 hW2 (by simp)
  change ReadWalk target _ at n1
  have fixTarget : ∀ d, target = some d → decide (D = 0) = false → trimForTag 1 d = d := by
    intro d hd hD0
    cases D with
    | zero => simp at hD0
    | succ n => simpa [trimForTag] using followPathBip_fixed L true n p _ d hd
  have hH3 y hy := (hHeap y hy).trans (hH2 y hy)
  have hP3 := hPos.trans hP2
  have hA3 := hAddr.trans hA2
  have hsz3 := size_sem I (walkPathBip bX pL true D) s2
  rw [semXIR_seq]
  generalize semXIR I (walkPathBip bX pL true D) s2 = s3 at n1 n2 hH3 hP3 hA3 hsz3
  obtain ⟨ql, hql, c1, c2⟩ := readLeafT_sem hbX hbX2 hpL (decide (D = 0)) 1 (by decide) hlabels hD hX s3 n2
    (fun a' ha' => by rw [hH3 _ (by simp only [regs] at hbX ⊢; omega), hXs a' ha']) target n1 fixTarget
  have hH4 := hframeK I (readLeafT (decide (D = 0)) 1 bX pL) s3 (loK_readLeafT ..)
  have hP4 : Lvm.X.rd (semXIR I (readLeafT (decide (D = 0)) 1 bX pL) s3).M crP = toWord p := by
    rw [frame I _ s3 (wf_readLeafT ..) n2 crP (by decide) (nw_readLeafT _ _ _ _ (.inl rfl)), hP3]
  have hA4 : Lvm.X.rd (semXIR I (readLeafT (decide (D = 0)) 1 bX pL) s3).M crWA = toWord a := by
    rw [frame I _ s3 (wf_readLeafT ..) n2 crWA (by decide) (nw_readLeafT _ _ _ _ (.inr (.inl rfl))), hA3]
  have hM4 := inv_sem I (wf_readLeafT (decide (D = 0)) 1 bX pL) n2
  have hsz4 := size_sem I (readLeafT (decide (D = 0)) 1 bX pL) s3
  rw [semXIR_seq]
  generalize semXIR I (readLeafT (decide (D = 0)) 1 bX pL) s3 = s4 at c1 c2 hH4 hP4 hA4 hM4 hsz4
  obtain ⟨k1, k2, k3, k4, k5⟩ := crCopyG_sem I s4 hM4 hql ho ha ha2 (by omega) rfl c1 hA4
  rw [semXIR_seq]
  generalize semXIR I (crCopyG z occ) s4 = s5 at k1 k2 k3 k4 k5
  have hs5 := k3.1; simp only [regs] at hs5
  have hc5 : Lvm.X.rd s5.M cOne = 1 := k3.2 0 (by decide)
  have wf6 : WF (.blk [.op .add crP crP cOne]) := by simp +decide only [WF, Prim.dst, crP]
  have r6 : ∀ r, r ≠ crP → Lvm.X.rd (semXIR I (.blk [.op .add crP crP cOne]) s5).M r = Lvm.X.rd s5.M r :=
    fun r hr => by simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
  refine ⟨fun t ht => ?_, fun y hy1 hy2 => ?_, inv_sem I wf6 k3, ?_, ?_⟩
  · rw [r6 _ (by simp only [crP, regs] at *; omega), k1 t ht, crCpRowG, crGRowW]
    split_ifs
    · rfl
    · rw [c2, projectedReadBip, List.getElem?_eq_getElem hpc]; rfl
  · rw [r6 _ (by simp only [crP, regs] at *; omega), k2 y hy1 hy2, hH4 y hy1, hH3 y hy1]
  · rw [r6 _ (by decide), k4]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [crP]; omega), k5, hP4, hc5, add_one_toWord]

theorem projectedPosMBip_loop (hlabels : (L.map logicalAnswerBip).Nodup) (hD : RdDom pL c π L)
    {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    {capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcR : regs ≤ capW) (hcwB : capW + 4 * cap.length ≤ wB)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) :
    ∀ (m j : ℕ) (s : St), j + m ≤ nPos → Inv s.M → bX ≤ s.M.size →
      (∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) →
      (∀ e (he : e < cap.length), ∀ m' < 4, Lvm.X.rd s.M (capW + 4 * e + m') = (packBytes cap[e].toList).getD m' 0) →
      Lvm.X.rd s.M crP = toWord j → Lvm.X.rd s.M crWA = toWord (wB + (z + occ) * j) →
      (∀ q, j ≤ q → q < j + m → ∀ t < z + occ,
        Lvm.X.rd (iterL (semXIR (crTape c π L) (projectedPosMBip bX pL capW D z occ)) crCp m s).M (wB + (z + occ) * q + t) =
          crGRowW z (projectedReadBip D L cap q) t) ∧
      (∀ y, regs ≤ y → (y < wB + (z + occ) * j ∨ wB + (z + occ) * (j + m) ≤ y) →
        Lvm.X.rd (iterL (semXIR (crTape c π L) (projectedPosMBip bX pL capW D z occ)) crCp m s).M y = Lvm.X.rd s.M y) ∧
      Inv (iterL (semXIR (crTape c π L) (projectedPosMBip bX pL capW D z occ)) crCp m s).M
  | 0, j, s, _, hM, _, _, _, _, _ => ⟨fun _ h1 h2 => by omega, fun _ _ _ => rfl, hM⟩
  | m + 1, j, s, hjm, hM, hsz, hXs, hcap, hP, hA => by
    set I := crTape c π L
    have e1 : (z + occ) * (j + 1) = (z + occ) * j + (z + occ) := Nat.mul_succ (z + occ) j
    have hmj : (z + occ) * (j + 1) ≤ (z + occ) * nPos := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨b1, b2, b3, b4, b5⟩ := projectedPosMBip_sem (z := z) (occ := occ) hbX hbX2 hpL hlabels hD hX
      s hM hXs hcl hcw hn hD64 ho hcR hcap (p := j) (a := wB + (z + occ) * j) (by omega) hP hA
      (by omega) (by omega) (by omega)
    have hM' : Inv (decS crCp (semXIR I (projectedPosMBip bX pL capW D z occ) s)).M := inv_decS b3 (by decide)
    have dk : ∀ r, r ≠ crCp → Lvm.X.rd (decS crCp (semXIR I (projectedPosMBip bX pL capW D z occ) s)).M r =
        Lvm.X.rd (semXIR I (projectedPosMBip bX pL capW D z occ) s).M r := fun r hr => rd_decS (Ne.symm hr) _
    have hy : ∀ y, regs ≤ y → y ≠ crCp := fun y hy => by simp only [crCp, regs] at *; omega
    have hsz' : bX ≤ (decS crCp (semXIR I (projectedPosMBip bX pL capW D z occ) s)).M.size := by
      rw [size_decS, size_sem]; exact hsz
    obtain ⟨d1, d2, d3⟩ := projectedPosMBip_loop hlabels hD hX hcl hcw hn hD64 ho hcR hcwB hwB hwB2 m (j + 1) _
      (by omega) hM' hsz'
      (fun a ha => by
        rw [dk _ (hy _ (by simp only [regs] at hbX ⊢; omega)),
          b2 _ (by simp only [regs] at hbX ⊢; omega) (.inr (by omega)), hXs a ha])
      (fun e he m' hm' => by
        have hlt : capW + 4 * e + m' < wB + (z + occ) * j := by
          have := Nat.zero_le ((z + occ) * j); omega
        rw [dk _ (hy _ (by omega)), b2 _ (by omega) (.inl hlt), hcap e he m' hm'])
      (by rw [dk _ (by decide), b5])
      (by rw [dk _ (by decide), b4, e1, Nat.add_assoc])
    have e3 : (z + occ) * (j + 1 + m) = (z + occ) * (j + (m + 1)) := by
      rw [show j + 1 + m = j + (m + 1) by omega]
    rw [e3] at d2
    simp only [iterL]
    refine ⟨fun q h1 h2 t ht => ?_, fun y hy1 hy2 => ?_, d3⟩
    · by_cases hq : q = j
      · subst hq
        rw [d2 _ (by simp only [regs] at hwB ⊢; omega) (.inl (by omega)),
          dk _ (hy _ (by simp only [regs] at hwB ⊢; omega)), b1 t ht]
      · exact d1 q (by omega) (by omega) t ht
    · have h2 : y < wB + (z + occ) * (j + 1) ∨ wB + (z + occ) * (j + (m + 1)) ≤ y := by
        rcases hy2 with h | h
        · exact .inl (by rw [e1]; omega)
        · exact .inr h
      have h3 : y < wB + (z + occ) * j ∨ wB + (z + occ) * j + (z + occ) ≤ y := by
        rcases hy2 with h | h
        · exact .inl h
        · refine .inr (le_trans ?_ h)
          rw [Nat.add_assoc, ← e1]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      rw [d2 _ hy1 h2, dk _ (hy _ hy1), b2 _ hy1 h3]

theorem projectedReadMIRBip_sem4 (hlabels : (L.map logicalAnswerBip).Nodup) (hD : RdDom pL c π L)
    {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) {capW wB : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcR : regs ≤ capW)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      Lvm.X.rd s.M (capW + 4 * e + m) = (packBytes cap[e].toList).getD m 0)
    (hcwB : capW + 4 * cap.length ≤ wB)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) (hsz : bX ≤ s.M.size) :
    (∀ p < nPos, ∀ t < z + occ,
      Lvm.X.rd (semXIR (crTape c π L) (projectedReadMIRBip bX pL capW wB nPos D z occ) s).M (wB + (z + occ) * p + t) =
        crGRowW z (projectedReadBip D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * nPos ≤ y) →
      Lvm.X.rd (semXIR (crTape c π L) (projectedReadMIRBip bX pL capW wB nPos D z occ) s).M y = Lvm.X.rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedReadMIRBip bX pL capW wB nPos D z occ) s).M := by
  set I := crTape c π L
  have hs := hM.1; simp only [regs] at hs
  have wf0 : WF (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) := by
    simp +decide only [WF, Prim.dst, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have r0 : Lvm.X.rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s).M crP = toWord 0 ∧
      Lvm.X.rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s).M crWA = toWord (wB + (z + occ) * 0) ∧
      Lvm.X.rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s).M crNp = toWord nPos := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crP, crWA, crNp]; omega)) only [rd_set_self, rd_set_ne]
    all_goals rfl
  have hH0 := hframe I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s
    (by simp +decide only [Lo, Prim.dst, regs, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true])
  have hM0 := inv_sem I wf0 hM
  have hsz0 := size_sem I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s
  rw [projectedReadMIRBip, semXIR_seq]
  generalize semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) s = s0 at r0 hH0 hM0 hsz0
  obtain ⟨p0, a0, n0⟩ := r0
  have hE : ∀ i, i ≠ crCp → i ≠ cTmp → Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) i = Lvm.X.rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hcnt : Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) crCp = toWord nPos :=
    entryK_count hM0 (by decide) (by decide) (by decide) n0
  have hME := inv_entryK (c := crCp) (n := crNp) (K := toWord nPos) hM0 (by decide)
  have e : semXIR I (.loopK crCp crNp (toWord nPos) (projectedPosMBip bX pL capW D z occ)) s0 =
      iterL (semXIR I (projectedPosMBip bX pL capW D z occ)) crCp nPos
        ⟨entryK crCp crNp (toWord nPos) s0.M, s0.o⟩ := by
    simp only [semXIR, hcnt, toNat_toWord (show nPos < 2 ^ 64 by omega)]
  rw [e]
  have hy : ∀ y, regs ≤ y → y ≠ crCp ∧ y ≠ cTmp := fun y hy => by simp only [crCp, cTmp, regs] at *; omega
  have hHE : ∀ y, regs ≤ y → Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) y = Lvm.X.rd s.M y :=
    fun y hy' => by rw [hE y (hy y hy').1 (hy y hy').2, hH0 y hy']
  have e0 : (z + occ) * (0 + nPos) = (z + occ) * nPos := by rw [Nat.zero_add]
  obtain ⟨d1, d2, d3⟩ := projectedPosMBip_loop hbX hbX2 hpL hlabels hD hX hcl hcw hn hD64 ho hcR hcwB hwB hwB2 nPos 0
    ⟨entryK crCp crNp (toWord nPos) s0.M, s0.o⟩ (by omega) hME (by simp only [size_entryK]; omega)
    (fun a ha => by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) (bX + a) = _; rw [hHE _ (by simp only [regs] at hbX ⊢; omega), hXs a ha])
    (fun e he m' hm' => by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) _ = _; rw [hHE _ (by omega), hcap e he m' hm'])
    (by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) crP = _; rw [hE _ (by decide) (by decide), p0])
    (by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) crWA = _; rw [hE _ (by decide) (by decide), a0])
  rw [e0] at d2
  refine ⟨fun q hq t ht => d1 q (by omega) (by omega) t ht, fun y hy1 hy2 => ?_, d3⟩
  rw [d2 y hy1 (by omega)]
  show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) y = _; rw [hHE y hy1]

end PosMBip

theorem projectedReadMIRBip_sem {bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hlabels : (L.map logicalAnswerBip).Nodup)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : bX ≤ s₂.M.size)
    (hX₂ : ∀ a < L.length, Lvm.X.rd s₂.M (bX + a) =
      Lvm.X.rd (semXIR (extractorInput c π L).toArray (idxIR4T bX pL) s).M (bX + a))
    {ht' lv z occ capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < 2 ^ ht', q / 2 ^ (ht' - lv) < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : 2 ^ ht' < 2 ^ 62) (hD64 : ht' - lv < 64)
    (ho : occ < 2 ^ 60) (hcR : regs ≤ capW)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      Lvm.X.rd s₂.M (capW + 4 * e + m) = (packBytes cap[e].toList).getD m 0)
    (hcwB : capW + 4 * cap.length ≤ wB)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * 2 ^ ht' ≤ bX) :
    (∀ p < 2 ^ ht', ∀ t < z + occ,
      rdK (semXIR (extractorInput c π L).toArray (projectedReadMIRBip bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M
        (wB + (z + occ) * p + t) = (projectedRowBip ht' lv z occ L cap p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * 2 ^ ht' ≤ y) →
      Lvm.X.rd (semXIR (extractorInput c π L).toArray (projectedReadMIRBip bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M y =
        Lvm.X.rd s₂.M y) ∧
    (∀ a < L.length,
      Lvm.X.rd (semXIR (extractorInput c π L).toArray (projectedReadMIRBip bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M
        (bX + a) = Lvm.X.rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (projectedReadMIRBip bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M := by
  have hSX := idxIR4T_sorted hbX hbX2 hpL c π L hs hq ht s hM hsz
  obtain ⟨w1, w2, w3⟩ := projectedReadMIRBip_sem4 hbX hbX2 hpL hlabels ⟨hs, hq, ht⟩ hSX s₂ hM₂ hX₂
    hcl hcw hn hD64 ho hcR hcap hcwB hwB hwB2 hsz₂
  refine ⟨fun p hp t ht'' => ?_, w2, fun a _ => w2 _ (by simp only [regs] at hbX ⊢; omega) (.inr (by omega)), w3⟩
  rw [rdK, w1 p hp t ht'', projectedRowBip_word L cap hp ht'']

theorem wf_projectedReadMIRBip (bX pL capW wB nPos D z occ : ℕ) :
    WF (projectedReadMIRBip bX pL capW wB nPos D z occ) := by
  have hl := nw_readLeafT (decide (D = 0)) 1 bX pL (.inr (.inr rfl))
  simp +decide [projectedReadMIRBip, projectedPosMBip, crLd4M, crCapGPs, crCopyBody, crCopyG, crZeroG,
    crZeroBody, WF, Writes, Prim.dst, crP, crOk, crX, crQn, crB, crTA, crWA, cr8, crMk, crCw, crNw,
    crCp, crNp, crV, crK, crQe, crAd, rQ0, rQ1, rQ2, rQ3, wf_readLeafT, wf_walkPathBip]
  exact ⟨nw_walkPathBip_counter bX pL true D, hl⟩

theorem noLoop_projectedReadMIRBip (bX pL capW wB nPos D z occ : ℕ) :
    NoLoopT (projectedReadMIRBip bX pL capW wB nPos D z occ) := by
  simp [projectedReadMIRBip, projectedPosMBip, crLd4M, crCopyBody, crCopyG, crZeroG, crZeroBody,
    NoLoopT, noLoop_walkPathBip, noLoop_readLeafT]

theorem outs_projectedReadMIRBip (bX pL capW wB nPos D z occ t : ℕ) :
    outs (projectedReadMIRBip bX pL capW wB nPos D z occ) t = 0 := by
  simp [projectedReadMIRBip, projectedPosMBip, crLd4M, crCopyBody, crCopyG, crZeroG, crZeroBody,
    outs, outs_walkPathBip, outs_readLeafT]

theorem hasOut_projectedReadMIRBip (bX pL capW wB nPos D z occ : ℕ) :
    hasOut (projectedReadMIRBip bX pL capW wB nPos D z occ) = false := by
  simp [projectedReadMIRBip, projectedPosMBip, crLd4M, crCopyBody, crCopyG, crZeroG, crZeroBody,
    hasOut, hasOut_walkPathBip, hasOut_readLeafT]

theorem size_projectedReadMIRBip (bX pL capW wB nPos D z occ : ℕ) :
    sizeIR (projectedReadMIRBip bX pL capW wB nPos D z occ) =
      112 + walkBipSize true D +
        (lookTIRSize (if decide (D = 0) then 0 else 2) 1 + 16) := by
  simp only [projectedReadMIRBip, projectedPosMBip, sizeIR, size_walkPathBip, size_readLeafT,
    crCapGPs, crLd4M, crCopyG, crZeroG, crZeroBody, crCopyBody, blkSteps,
    List.length_cons, List.length_nil]
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  have hs1 : sortTagOfQTag 1 = 1 := rfl
  simp only [h10, hs1, ↓reduceIte]
  norm_num
  omega

theorem cost_projectedReadMIRBip (bX pL capW wB nPos D z occ t : ℕ)
    (hn : nPos < 2 ^ 64) (hz : z < 2 ^ 64) (ho : occ < 2 ^ 64) :
    cost (projectedReadMIRBip bX pL capW wB nPos D z occ) t =
      14 + nPos * (62 + walkBipCost true D +
        (lookTIRCost (if decide (D = 0) then 0 else 2) 1 + 14) + 9 * z + 25 * occ) := by
  simp only [projectedReadMIRBip, projectedPosMBip, cost, cost_walkPathBip, cost_readLeafT,
    crCapGPs, crLd4M, crCopyG, crZeroG, crZeroBody, crCopyBody, blkSteps,
    List.length_cons, List.length_nil, toNat_toWord hn, toNat_toWord hz, toNat_toWord ho]
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  have hs1 : sortTagOfQTag 1 = 1 := rfl
  simp only [h10, hs1, ↓reduceIte]
  norm_num
  ring

end Lvm.Bip
