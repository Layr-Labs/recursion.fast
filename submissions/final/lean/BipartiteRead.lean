-- Tag-aware Merkle column readers over `idxIR4T` / `idxIR4TDyn` + `lookTIR` / `lookMchgDyn`:
--   * Part 1: `read6IRT` (tape cap, tag `0`, 228-bit) for the legacy `P17` fallback path (`wordOfP17`),
--   * Part 2: `projectedReadMIRMchgDyn` (RAM cap, dynamic `pL`, MCHG-Merkle `hdr5` + byte-aligned
--     `28/26/25/24 B` depth truncation, commit-freeze cutoff `crSep`) for the `P17B` Shape-B path (`wordOfMchg`,
--     exact syntactic equivalence to `canonEntry` with ZERO `Nodup` requirement).
import BipartiteIndex
import BipartitePotential
import ProjectedReadMem
import Lvm6XRead

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

namespace Lvm.Bip

open RecursionFast Lvm.X Multiproof.TruncatedMerkle Lvm6.X
open Lvm.FS Lvm.FS.Scheme
open Lvm6.Params17BS (mchgBytes)

private theorem semXIR_blk_nil (I : Array Word) (s : St) : semXIR I (.blk []) s = s := rfl

private theorem lo_to_loK : ∀ {P : XIR}, Lo P → LoK P
  | .blk _, h => h
  | .load _ _, h => h
  | .store _ _, h => False.elim h
  | .input _ _, h => h
  | .out _, h => h
  | .seq _ _, h => ⟨lo_to_loK h.1, lo_to_loK h.2⟩
  | .ite _ _ _, h => ⟨lo_to_loK h.1, lo_to_loK h.2⟩
  | .loopK _ _ _ _, h => False.elim h
  | .loopT _ _ _ _, h => False.elim h

/-! ## Shared helpers: node length check and `≥ 64`-byte child words -/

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

/-- Generalized `cr_child_words`: valid for any query of size `≥ 64` (`64` or `69`). -/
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

/-! ## Part 1: Legacy P17 tag-0 228-bit reader (`read6IRT`, `rows6T`) -/

/-- Tag-0 (`P17`) 228-bit projected injectivity on a log `L` (implied directly by `¬ BadP17 L`). -/
def P17ProjInj (L : Log) : Prop :=
  ∀ k1 (hk1 : k1 < L.length) k2 (hk2 : k2 < L.length),
    qTag L[k1].1 = 0 → qTag L[k2].1 = 0 → trimDigest L[k1].2 = trimDigest L[k2].2 → L[k1].2 = L[k2].2

theorem p17ProjInj_of_not_badP17 {L : Log} (h : ¬ BadP17 L) : P17ProjInj L := by
  intro k1 hk1 k2 hk2 h1 h2 htr
  rcases Nat.lt_trichotomy k1 k2 with hlt | rfl | hgt
  · exact absurd (Or.inl ⟨k1, k2, hlt, hk2, h1, h2, htr⟩) h
  · rfl
  · exact absurd (Or.inl ⟨k2, k1, hgt, hk1, h2, h1, htr.symm⟩) h

def readFindT (full : Bool) (L : Log) (d : Digest) : Option (ByteArray × Digest) :=
  if full then L.find? (fun e => decide (qTag e.1 = 0 ∧ e.2 = d))
  else findProjected0 L d

def readIdxT (full : Bool) (L : Log) (d : Digest) : Option ℕ :=
  if full then L.findIdx? (fun e => decide (qTag e.1 = 0 ∧ e.2 = d))
  else L.findIdx? (fun e => decide (qTag e.1 = 0 ∧ trimDigest e.2 = d))

def readLookT (full : Bool) (bX pL : ℕ) : XIR :=
  lookTIR (if full then 0 else 1) bX pL

theorem readFindT_eq_idx (full : Bool) (L : Log) (d : Digest) :
    readFindT full L d = (readIdxT full L d).bind fun k => L[k]? := by
  cases full
  · simp only [readFindT, readIdxT, findProjected0, Bool.false_eq_true, ↓reduceIte]
    induction L with
    | nil => rfl
    | cons e L ih =>
      simp only [List.find?_cons, List.findIdx?_cons] at ih ⊢
      by_cases h : qTag e.1 = 0 ∧ trimDigest e.2 = d
      · simp [h]
      · simp only [h, decide_false]
        rw [ih]
        cases L.findIdx? (fun e => decide (qTag e.1 = 0 ∧ trimDigest e.2 = d)) <;> simp
  · simp only [readFindT, readIdxT, ↓reduceIte]
    induction L with
    | nil => rfl
    | cons e L ih =>
      simp only [List.find?_cons, List.findIdx?_cons] at ih ⊢
      by_cases h : qTag e.1 = 0 ∧ e.2 = d
      · simp [h]
      · simp only [h, decide_false]
        rw [ih]
        cases L.findIdx? (fun e => decide (qTag e.1 = 0 ∧ e.2 = d)) <;> simp

theorem readFindT_some {full : Bool} {L : Log} {d : Digest} {k : ℕ}
    (h : readIdxT full L d = some k) : ∃ hk : k < L.length, readFindT full L d = some L[k] := by
  have hk : k < L.length := by
    cases full
    · simp only [readIdxT, Bool.false_eq_true, ↓reduceIte] at h
      exact (List.findIdx?_eq_some_iff_getElem.mp h).1
    · simp only [readIdxT, ↓reduceIte] at h
      exact (List.findIdx?_eq_some_iff_getElem.mp h).1
  exact ⟨hk, by rw [readFindT_eq_idx, h, Option.bind_some, List.getElem?_eq_getElem hk]⟩

theorem readFindT_none {full : Bool} {L : Log} {d : Digest}
    (h : readIdxT full L d = none) : readFindT full L d = none := by
  rw [readFindT_eq_idx, h, Option.bind_none]

theorem readLookT_spec {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (full : Bool) (hlabels : P17ProjInj L)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (t : Digest)
    (fix : full = false → trimDigest t = t)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes t.toList) :
    (∀ k, readIdxT full L t = some k → ∃ b < L.length,
      Lvm.X.rd (semXIR (crTape c π L) (readLookT full bX pL) s).M rLo = toWord b ∧
      Lvm.X.rd (semXIR (crTape c π L) (readLookT full bX pL) s).M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (readIdxT full L t = none → Lvm.X.rd (semXIR (crTape c π L) (readLookT full bX pL) s).M rFd = 0) ∧
    (∀ x, regs ≤ x → Lvm.X.rd (semXIR (crTape c π L) (readLookT full bX pL) s).M x = Lvm.X.rd s.M x) ∧
    Inv (semXIR (crTape c π L) (readLookT full bX pL) s).M ∧
    (∀ r, 117 ≤ r → r < regs → Lvm.X.rd (semXIR (crTape c π L) (readLookT full bX pL) s).M r = Lvm.X.rd s.M r) := by
  cases full
  · simp only [readLookT, readIdxT, Bool.false_eq_true, ↓reduceIte]
    exact lookTIR_spec_proj hbX hbX2 hpL hlabels hD hX s hM hXs t (fix rfl) hT
  · simp only [readLookT, readIdxT, ↓reduceIte]
    exact lookTIR_spec_full hbX hbX2 hpL hD hX s hM hXs t hT

/-- Pure P17 tag-0 node step. -/
def readStepT (full : Bool) (L : Log) (p h : ℕ) (d : Digest) : Option Digest :=
  (readFindT full L d).bind fun e =>
    if e.1.size = 64 then
      some (trimDigest (if p / 2 ^ h % 2 = 0 then xWin e.1 0 else xWin e.1 32))
    else none

/-- Machine P17 tag-0 node step. -/
def readNodeT (full : Bool) (bX pL : ℕ) : XIR :=
  .ite crOk (.seq (readLookT full bX pL) (.ite rFd (.seq (crGet bX) (.seq (.blk (crChkPsN 64))
    (.ite crB (.seq (.blk crChildPs) (.seq crLd4 trimRegister)) (.blk [.const crOk 0]))))
    (.blk [.const crOk 0]))) (.blk [])

/-- Machine P17 tag-0 leaf read. -/
def readLeafT (full : Bool) (bX pL : ℕ) : XIR :=
  .seq (.blk [.const crQe 0]) (.ite crOk (.seq (readLookT full bX pL) (.ite rFd (.seq (crGet bX)
    (.blk [.op .or crQe crQn crQn])) (.blk []))) (.blk []))

theorem wf_readLookT (full : Bool) (bX pL : ℕ) : WF (readLookT full bX pL) := wf_lookTIR ..
theorem loK_readLookT (full : Bool) (bX pL : ℕ) : LoK (readLookT full bX pL) := loK_lookTIR ..
theorem nw_readLookT (full : Bool) (bX pL : ℕ) {r : ℕ} (hr : 117 ≤ r) : ¬ Writes (readLookT full bX pL) r :=
  nw_lookTIR _ _ _ hr
theorem noLoop_readLookT (full : Bool) (bX pL : ℕ) : NoLoopT (readLookT full bX pL) := noLoopT_lookTIR ..
theorem outs_readLookT (full : Bool) (bX pL t : ℕ) : outs (readLookT full bX pL) t = 0 := outs_lookTIR ..
theorem hasOut_readLookT (full : Bool) (bX pL : ℕ) : hasOut (readLookT full bX pL) = false := hasOut_lookTIR ..

theorem wf_readNodeT (full : Bool) (bX pL : ℕ) : WF (readNodeT full bX pL) := by
  simp +decide [readNodeT, WF, wf_readLookT, cr_wf_get, crChkPsN, cr_wf_child,
    cr_wf_ld4, wf_trimRegister, Prim.dst, crOk, crK, crB]

theorem loK_readNodeT (full : Bool) (bX pL : ℕ) : LoK (readNodeT full bX pL) := by
  simp +decide [readNodeT, trimRegister, LoK, loK_readLookT,
    crGet, crChkPsN, crChildPs, crLd4, Prim.dst, regs, crK, crAd, crX, crQn, crTA, crB, crOk, rQ0, rQ1, rQ2, rQ3]

theorem nw_readNodeT (full : Bool) (bX pL : ℕ) {r : ℕ}
    (hr : r = crP ∨ r = crWA ∨ r = crHc ∨ r = crCp) : ¬ Writes (readNodeT full bX pL) r := by
  have keep := nw_readLookT full bX pL (show 117 ≤ r by rcases hr with rfl | rfl | rfl | rfl <;> decide)
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [crP, crWA, crHc, crCp] at keep <;>
    simp +decide [readNodeT, trimRegister, Writes, keep,
      crGet, crChkPsN, crChildPs, crLd4, Prim.dst, crK, crAd, crX, crQn, crTA, crB, crOk,
      rQ0, rQ1, rQ2, rQ3, crP, crWA, crHc, crCp]

theorem noLoop_readNodeT (full : Bool) (bX pL : ℕ) : NoLoopT (readNodeT full bX pL) := by
  simp [readNodeT, trimRegister, crLd4, crGet, NoLoopT, noLoop_readLookT]

theorem outs_readNodeT (full : Bool) (bX pL t : ℕ) : outs (readNodeT full bX pL) t = 0 := by
  simp [readNodeT, trimRegister, crLd4, crGet, outs, outs_readLookT]

theorem hasOut_readNodeT (full : Bool) (bX pL : ℕ) : hasOut (readNodeT full bX pL) = false := by
  simp [readNodeT, trimRegister, crLd4, crGet, hasOut, hasOut_readLookT]

theorem wf_readLeafT (full : Bool) (bX pL : ℕ) : WF (readLeafT full bX pL) := by
  simp +decide [readLeafT, crGet, WF, Prim.dst, crK, crAd, crX, crQn, crQe, wf_readLookT]

theorem loK_readLeafT (full : Bool) (bX pL : ℕ) : LoK (readLeafT full bX pL) := by
  simp +decide [readLeafT, crGet, LoK, Prim.dst, regs, crK, crAd, crX, crQn, crQe, loK_readLookT]

theorem nw_readLeafT (full : Bool) (bX pL : ℕ) {r : ℕ}
    (hr : r = crP ∨ r = crWA ∨ r = crCp) : ¬ Writes (readLeafT full bX pL) r := by
  have hl := nw_readLookT full bX pL (show 117 ≤ r by rcases hr with rfl | rfl | rfl <;> decide)
  rcases hr with rfl | rfl | rfl <;>
    simp only [crP, crWA, crCp] at hl <;>
    simp +decide [readLeafT, crGet, Writes, hl, Prim.dst, crK, crAd, crX, crQn, crQe, crP, crWA, crCp]

theorem noLoop_readLeafT (full : Bool) (bX pL : ℕ) : NoLoopT (readLeafT full bX pL) := by
  simp [readLeafT, crGet, NoLoopT, noLoop_readLookT]

theorem outs_readLeafT (full : Bool) (bX pL t : ℕ) : outs (readLeafT full bX pL) t = 0 := by
  simp [readLeafT, crGet, outs, outs_readLookT]

theorem hasOut_readLeafT (full : Bool) (bX pL : ℕ) : hasOut (readLeafT full bX pL) = false := by
  simp [readLeafT, crGet, hasOut, hasOut_readLookT]

theorem size_readNodeT (full : Bool) (bX pL : ℕ) :
    sizeIR (readNodeT full bX pL) = lookTIRSize (if full then 0 else 1) + 52 := by
  simp only [readNodeT, readLookT, trimRegister, crGet, crChkPsN, crChildPs, crLd4,
    sizeIR, sizeIR_lookTIR, blkSteps, List.length_cons, List.length_nil]
  norm_num

theorem cost_readNodeT (full : Bool) (bX pL t : ℕ) :
    cost (readNodeT full bX pL) t = lookTIRCost (if full then 0 else 1) + 49 := by
  simp only [readNodeT, readLookT, trimRegister, crGet, crChkPsN, crChildPs, crLd4,
    cost, cost_lookTIR, blkSteps, List.length_cons, List.length_nil]
  norm_num

theorem size_readLeafT (full : Bool) (bX pL : ℕ) :
    sizeIR (readLeafT full bX pL) = lookTIRSize (if full then 0 else 1) + 16 := by
  simp only [readLeafT, readLookT, sizeIR, sizeIR_lookTIR, crGet, blkSteps, List.length_cons, List.length_nil]
  norm_num; omega

theorem cost_readLeafT (full : Bool) (bX pL t : ℕ) :
    cost (readLeafT full bX pL) t = lookTIRCost (if full then 0 else 1) + 14 := by
  simp only [readLeafT, readLookT, cost, cost_lookTIR, crGet, blkSteps, List.length_cons, List.length_nil]
  norm_num; omega

theorem readNodeT_sem {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (full : Bool) (hlabels : P17ProjInj L)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) {p h : ℕ}
    (hp : p < 2 ^ 62) (hh : h + 1 < 64) (hP : Lvm.X.rd s.M crP = toWord p)
    (hH : Lvm.X.rd s.M crHc = toWord (h + 1)) (hOk : Lvm.X.rd s.M crOk = 1) {d : Digest}
    (fix : full = false → trimDigest d = d)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes d.toList) :
    (∀ d', readStepT full L p h d = some d' →
      Lvm.X.rd (semXIR (crTape c π L) (readNodeT full bX pL) s).M crOk = 1 ∧
      [Lvm.X.rd (semXIR (crTape c π L) (readNodeT full bX pL) s).M rQ0,
        Lvm.X.rd (semXIR (crTape c π L) (readNodeT full bX pL) s).M rQ1,
        Lvm.X.rd (semXIR (crTape c π L) (readNodeT full bX pL) s).M rQ2,
        Lvm.X.rd (semXIR (crTape c π L) (readNodeT full bX pL) s).M rQ3] = packBytes d'.toList) ∧
    (readStepT full L p h d = none →
      Lvm.X.rd (semXIR (crTape c π L) (readNodeT full bX pL) s).M crOk = 0) := by
  set I := crTape c π L with hI
  have hs := hM.1; simp only [regs] at hs
  rw [readNodeT, semXIR_ite, hOk, if_neg (by decide), semXIR_seq]
  obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ := readLookT_spec hbX hbX2 hpL full hlabels hD hX s hM hXs d fix hT
  have hP1 := (lk5 crP (by decide) (by decide)).trans hP
  have hH1 := (lk5 crHc (by decide) (by decide)).trans hH
  have hO1 := (lk5 crOk (by decide) (by decide)).trans hOk
  generalize semXIR I (readLookT full bX pL) s = s1 at lk1 lk2 lk3 lk4 hP1 hH1 hO1
  have hs1 := lk4.1; simp only [regs] at hs1
  rw [semXIR_ite]
  cases hk : readIdxT full L d with
  | none =>
    have hn : readStepT full L p h d = none := by simp [readStepT, readFindT_none hk]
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
    have hB := cr_chkN_sem 64 I s2 hM2
    rw [g2, cr_nodeFlagN hD hkL (by decide)] at hB
    have fC : ∀ r, r = crOk ∨ r = crP ∨ r = crHc ∨ r = crX →
        Lvm.X.rd (semXIR I (.blk (crChkPsN 64)) s2).M r = Lvm.X.rd s2.M r :=
      fun r hr => frame I _ s2 (cr_wf_chkN 64) hM2 r
        (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl <;>
          simp +decide only [crChkPsN, Writes, Prim.dst, crK, crB, crOk, crP, crHc, crX,
            List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
    have hM3 := inv_sem I (cr_wf_chkN 64) hM2
    rw [semXIR_seq]
    generalize semXIR I (.blk (crChkPsN 64)) s2 = s3 at hB fC hM3
    have hs3 := hM3.1; simp only [regs] at hs3
    rw [semXIR_ite, hB]
    by_cases hC : L[k].1.size = 64
    · rw [decide_eq_true hC, if_neg bW_ne_zero]
      have hsome : readStepT full L p h d =
          some (trimDigest (if p / 2 ^ h % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32)) := by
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
        rw [show loaded = semXIR I crLd4 s4 from rfl, cr_ld4_sem I s4 hM4 (by omega) hA]
        exact cr_child_words_ge64 hD hkL (by omega) hbt
      refine ⟨?_, trimRegister_targets I loaded valid picked output⟩
      rw [frame I _ loaded wf_trimRegister valid crOk (by decide) (by
        simp +decide [trimRegister, Writes, Prim.dst, crK, rQ3, crOk])]
      unfold loaded
      rw [frame I _ s4 cr_wf_ld4 hM4 crOk (by decide) (by
        simp +decide only [crLd4, Writes, Prim.dst, rQ0, rQ1, rQ2, rQ3, crTA, crOk, or_false])]
      exact hO4
    · rw [decide_eq_false hC, if_pos bW_false]
      have hnone : readStepT full L p h d = none := by
        simp only [readStepT, hpre, Option.bind_some, if_neg hC]
      refine ⟨fun d' h' => (by rw [hnone] at h'; cases h'), fun _ => ?_⟩
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_self (by simp only [crOk]; omega)

theorem readNodeT_walk {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (full : Bool) (hlabels : P17ProjInj L)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a)
    {p h : ℕ} (hp : p < 2 ^ 62) (hh : h + 1 < 64) (hP : Lvm.X.rd s.M crP = toWord p)
    (hH : Lvm.X.rd s.M crHc = toWord (h + 1)) {target : Option Digest}
    (prev : ReadWalk target s.M)
    (fix : ∀ d, target = some d → full = false → trimDigest d = d) :
    ReadWalk (target.bind (readStepT full L p h))
      (semXIR (crTape c π L) (readNodeT full bX pL) s).M := by
  rcases prev with ⟨ok, d, words, found⟩ | ⟨miss, absent⟩
  · rw [found, Option.bind_some]
    have step := readNodeT_sem hbX hbX2 hpL full hlabels hD hX s hM hXs hp hh hP hH ok (fix d found) words
    cases next : readStepT full L p h d with
    | none => exact Or.inr ⟨step.2 next, rfl⟩
    | some a => exact Or.inl ⟨(step.1 a next).1, a, (step.1 a next).2, rfl⟩
  · rw [absent, Option.bind_none]
    right
    rw [readNodeT, semXIR_ite, miss, ite_eq_left rfl]
    exact ⟨by simpa [semXIR, runPrims] using miss, rfl⟩

theorem readLeafT_sem {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (full : Bool) (hlabels : P17ProjInj L)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (target : Option Digest)
    (hW : ReadWalk target s.M)
    (fixed : ∀ d, target = some d → full = false → trimDigest d = d) :
    ∃ ql < 2 ^ 64, Lvm.X.rd (semXIR (crTape c π L) (readLeafT full bX pL) s).M crQe = toWord ql ∧
      ∀ t, crCpW (crTape c π L) (Lvm.X.rd (semXIR (crTape c π L) (readLeafT full bX pL) s).M crX) ql t =
        crLeafW ((target.bind (readFindT full L)).map fun e => xQb e.1) t := by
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
      readLookT_spec hbX hbX2 hpL full hlabels hD hX s0 hM0 hXs0 d (fixed d hc) hT
    have hQ1 := (lk5 crQe (by decide) (by decide)).trans hQ0
    generalize semXIR I (readLookT full bX pL) s0 = s1 at lk1 lk2 lk3 lk4 hQ1
    have hs1 := lk4.1; simp only [regs] at hs1
    rw [semXIR_ite]
    cases hk : readIdxT full L d with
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

theorem findFullT_step_eq_findA {α : Type} {L : Log} (hnd : (L.map Prod.snd).Nodup)
    (v : Digest) (f : ByteArray × Digest → Option α) :
    ((readFindT true L v).bind fun e => if e.1.size = 64 then f e else none) =
      ((findA L v).bind fun e => if e.1.size = 64 then f e else none) := by
  simp only [readFindT, ↓reduceIte, findA]
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotmem, hndL⟩ := hnd
    simp only [List.find?_cons]
    by_cases hv : e.2 = v
    · subst hv
      have hnone1 : L.find? (fun x => decide (qTag x.1 = 0 ∧ x.2 = e.2)) = none := by
        rw [List.find?_eq_none]
        intro x hx; simp only [decide_eq_true_eq, not_and]
        intro _ hxv; exact hnotmem (hxv ▸ List.mem_map_of_mem hx)
      by_cases hsz : e.1.size = 64
      · have hqt : qTag e.1 = 0 := by rw [qTag, hsz]; decide
        simp [hqt, hsz]
      · by_cases hqt : qTag e.1 = 0
        · simp [hqt, hsz]
        · simp only [hqt, false_and, decide_false, hsz, ↓reduceIte, hnone1, Option.bind_none,
            decide_true, Option.bind_some]
    · simp only [hv, and_false, decide_false, beq_iff_eq]
      exact ih hndL

def followPathT (L : Log) : Bool → ℕ → ℕ → Digest → Option Digest
  | _, 0, _, d => some d
  | full, n + 1, p, d => (readStepT full L p n d).bind (followPathT L false n p)

def walkPathT (bX pL : ℕ) : Bool → ℕ → XIR
  | _, 0 => .blk []
  | full, n + 1 =>
    .seq (.blk [.const crHc (toWord (n + 1))])
      (.seq (readNodeT full bX pL) (walkPathT bX pL false n))

theorem readStepT_fixed_0 (full : Bool) (L : Log) (p n : ℕ) (d a : Digest)
    (h : readStepT full L p n d = some a) : trimDigest a = a := by
  unfold readStepT at h
  cases hf : readFindT full L d with
  | none => simp [hf] at h
  | some e =>
    by_cases he : e.1.size = 64
    · simp only [hf, Option.bind_some, if_pos he, Option.some.injEq] at h
      rw [← h, trimDigest_idempotent]
    · simp [hf, he] at h

theorem followPathT_fixed (L : Log) (full : Bool) (n p : ℕ) (d a : Digest)
    (h : followPathT L full (n + 1) p d = some a) : trimDigest a = a := by
  induction n generalizing full d with
  | zero =>
    cases step : readStepT full L p 0 d with
    | none => simp [followPathT, step] at h
    | some b =>
      have eq : b = a := by simpa only [followPathT, step, Option.bind_some, Option.some.injEq] using h
      rw [← eq]; exact readStepT_fixed_0 full L p 0 d b step
  | succ n ih =>
    obtain ⟨b, _, tail⟩ := Option.bind_eq_some_iff.mp h
    exact ih false b tail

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
    simp only [hstep]
    exact findFullT_step_eq_findA hnd d (fun e => descendInnerT L n (Scheme.child e.1 (p / 2 ^ n % 2)) p)

theorem wf_walkPathT (bX pL : ℕ) (full : Bool) (D : ℕ) : WF (walkPathT bX pL full D) := by
  induction D generalizing full with
  | zero => simp [walkPathT, WF]
  | succ n ih => simp +decide [walkPathT, WF, Prim.dst, crHc, wf_readNodeT, ih]

theorem nw_walkPathT_counter (bX pL : ℕ) (full : Bool) (D : ℕ) :
    ¬ Writes (walkPathT bX pL full D) crCp := by
  induction D generalizing full with
  | zero => simp [walkPathT, Writes]
  | succ n ih =>
    have hn := nw_readNodeT full bX pL (.inr (.inr (.inr rfl)))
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

def walkTSize : Bool → ℕ → ℕ
  | _, 0 => 1
  | full, n + 1 => 3 + (lookTIRSize (if full then 0 else 1) + 52) + walkTSize false n

def walkTCost : Bool → ℕ → ℕ
  | _, 0 => 1
  | full, n + 1 => 3 + (lookTIRCost (if full then 0 else 1) + 49) + walkTCost false n

theorem size_walkPathT (bX pL D : ℕ) (full : Bool) :
    sizeIR (walkPathT bX pL full D) = walkTSize full D := by
  induction D generalizing full with
  | zero => simp [walkPathT, walkTSize, sizeIR, blkSteps]
  | succ n ih =>
    simp only [walkPathT, walkTSize, sizeIR, size_readNodeT, ih, List.length_cons, List.length_nil, blkSteps]
    norm_num; omega

theorem cost_walkPathT (bX pL D t : ℕ) (full : Bool) :
    cost (walkPathT bX pL full D) t = walkTCost full D := by
  induction D generalizing full with
  | zero => simp [walkPathT, walkTCost, cost, blkSteps]
  | succ n ih =>
    simp only [walkPathT, walkTCost, cost, cost_readNodeT, ih, List.length_cons, List.length_nil, blkSteps]
    norm_num; omega

theorem walkPathT_sem {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hlabels : P17ProjInj L)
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
    let mid := semXIR I (readNodeT full bX pL) head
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
    have proofHead := readNodeT_walk hbX hbX2 hpL full hlabels hD hX head invHead dataHead hp hn
      ((keeps _ (by decide)).trans hp0) hHead stateHead fix
    have invMid : Inv mid.M := inv_sem I (wf_readNodeT ..) invHead
    have keepHeap (r : ℕ) (hr : regs ≤ r) : Lvm.X.rd mid.M r = Lvm.X.rd s.M r := by
      rw [hframeK I _ head (loK_readNodeT ..) r hr]
      exact keeps _ (by change 119 ≠ r; change 256 ≤ r at hr; omega)
    have keepRegs (r : ℕ) (hr : r = crP ∨ r = crWA) : Lvm.X.rd mid.M r = Lvm.X.rd s.M r := by
      rw [frame I _ head (wf_readNodeT ..) invHead _ (by rcases hr with rfl | rfl <;> decide)
        (nw_readNodeT full bX pL (hr.elim Or.inl (fun t => Or.inr (Or.inl t))))]
      exact keeps r (by rcases hr with rfl | rfl <;> decide)
    have nextIndex : ∀ j < L.length, Lvm.X.rd mid.M (bX + j) = Xi j :=
      fun j hj => (keepHeap _ (by omega)).trans (indexed _ hj)
    have nextFix : ∀ d, target.bind (readStepT full L p n) = some d → false = false → trimDigest d = d := by
      intro d ok _
      obtain ⟨a, _, done⟩ := Option.bind_eq_some_iff.mp ok
      exact readStepT_fixed_0 full L p n a d done
    obtain ⟨valid, found, heap, regP, regWA⟩ := ih (by omega) false _
      mid invMid nextIndex ((keepRegs _ (.inl rfl)).trans hp0) proofHead nextFix
    simp only [walkPathT, semXIR_seq]
    refine ⟨valid, ?_, fun x hx => (heap x hx).trans (keepHeap x hx),
      regP.trans (keepRegs _ (.inl rfl)), regWA.trans (keepRegs _ (.inr rfl))⟩
    have hbind : target.bind (followPathT L full (n + 1) p) =
        (target.bind (readStepT full L p n)).bind (followPathT L false n p) := by
      rw [Option.bind_assoc]; rfl
    rw [hbind]; exact found

def projectedPosT (bX pL capW D z occ : ℕ) : XIR :=
  .seq (.seq (.blk (crCapGPs capW D)) crLd4) (.seq (.blk [.const crOk 1])
    (.seq (walkPathT bX pL true D) (.seq (readLeafT (decide (D = 0)) bX pL) (.seq (crCopyG z occ)
      (.blk [.op .add crP crP cOne])))))

def projectedReadT (D : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : Option (List UInt8) :=
  (cap[p / 2 ^ D]?).bind fun v =>
    ((followPathT L true D p v).bind (readFindT (decide (D = 0)) L)).map fun e => xQb e.1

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

theorem projectedRowT_eq_wordOfP17 (S : Scheme) {L : Log} (hnd : (L.map Prod.snd).Nodup)
    (hdec : ∀ b : List UInt8, S.decK (b.take 8) = decLE (b.take 8))
    {ht lv z occ : ℕ} (hlt : lv < ht) (hO : S.occ ht (z + occ) = occ)
    (cap : List Digest) (p : ℕ) :
    projectedRowT ht lv z occ L cap p = wordOfP17 S L ⟨ht, z + occ, lv, cap⟩ p := by
  have hD : ht - lv ≠ 0 := by omega
  have hread : projectedReadT (ht - lv) L cap (p % 2 ^ ht) =
      leafBytesP17 L ⟨ht, z + occ, lv, cap⟩ p := by
    simp only [projectedReadT, leafBytesP17, hD, decide_false, if_neg hD]
    congr 1; funext v
    rw [followPathT_true_eq_descendT hnd]
    cases descendT L (ht - lv) v (p % 2 ^ ht) with
    | none => rfl
    | some d =>
      simp only [Option.bind_some, readFindT, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [projectedRowT, wordOfP17, Scheme.padRow, hread]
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

theorem projectedPosT_sem (hlabels : P17ProjInj L) (hD : RdDom pL c π L)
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
  have fixTarget : ∀ d, target = some d → decide (D = 0) = false → trimDigest d = d := by
    intro d hd hD0
    cases D with
    | zero => simp at hD0
    | succ n => exact followPathT_fixed L true n p _ d hd
  have hH3 y hy := (hHeap y hy).trans (hH2 y hy)
  have hP3 := hPos.trans hP2
  have hA3 := hAddr.trans hA2
  have hsz3 := size_sem I (walkPathT bX pL true D) s2
  rw [semXIR_seq]
  generalize semXIR I (walkPathT bX pL true D) s2 = s3 at n1 n2 hH3 hP3 hA3 hsz3
  obtain ⟨ql, hql, c1, c2⟩ := readLeafT_sem hbX hbX2 hpL (decide (D = 0)) hlabels hD hX s3 n2
    (fun a' ha' => by rw [hH3 _ (by simp only [regs] at hbX ⊢; omega), hXs a' ha']) target n1 fixTarget
  have hH4 := hframeK I (readLeafT (decide (D = 0)) bX pL) s3 (loK_readLeafT ..)
  have hP4 : Lvm.X.rd (semXIR I (readLeafT (decide (D = 0)) bX pL) s3).M crP = toWord p := by
    rw [frame I _ s3 (wf_readLeafT ..) n2 crP (by decide) (nw_readLeafT _ _ _ (.inl rfl)), hP3]
  have hA4 : Lvm.X.rd (semXIR I (readLeafT (decide (D = 0)) bX pL) s3).M crWA = toWord a := by
    rw [frame I _ s3 (wf_readLeafT ..) n2 crWA (by decide) (nw_readLeafT _ _ _ (.inr (.inl rfl))), hA3]
  have hM4 := inv_sem I (wf_readLeafT (decide (D = 0)) bX pL) n2
  have hsz4 := size_sem I (readLeafT (decide (D = 0)) bX pL) s3
  rw [semXIR_seq]
  generalize semXIR I (readLeafT (decide (D = 0)) bX pL) s3 = s4 at c1 c2 hH4 hP4 hA4 hM4 hsz4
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

theorem projectedPosT_loop (hlabels : P17ProjInj L) (hD : RdDom pL c π L)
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

theorem projectedReadIRT_sem4 (hlabels : P17ProjInj L) (hD : RdDom pL c π L)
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
  have hl := nw_readLeafT (decide (D = 0)) bX pL (.inr (.inr rfl))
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
    sizeIR (projectedReadIRT bX pL capW wB nPos D z occ) =
      112 + walkTSize true D + (lookTIRSize (if decide (D = 0) then 0 else 1) + 16) := by
  simp only [projectedReadIRT, projectedPosT, sizeIR, size_walkPathT, size_readLeafT, crCapGPs,
    crLd4, crCopyG, crZeroG, crZeroBody, crCopyBody, blkSteps, List.length_cons, List.length_nil]
  norm_num; omega

theorem cost_projectedReadIRT (bX pL capW wB nPos D z occ t : ℕ)
    (hn : nPos < 2 ^ 64) (hz : z < 2 ^ 64) (ho : occ < 2 ^ 64) :
    cost (projectedReadIRT bX pL capW wB nPos D z occ) t =
      14 + nPos * (62 + walkTCost true D +
        (lookTIRCost (if decide (D = 0) then 0 else 1) + 14) + 9 * z + 25 * occ) := by
  simp only [projectedReadIRT, projectedPosT, cost, cost_walkPathT, cost_readLeafT, crCapGPs,
    crLd4, crCopyG, crZeroG, crZeroBody, crCopyBody, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hn, toNat_toWord hz, toNat_toWord ho]
  norm_num; ring

/-- Tag-0 228-bit `P17` level-`i` reader (`read6IR` upgraded to `idxIR4T` + `lookTIR`). -/
def read6IRT (i bX pL capW wB : ℕ) : XIR :=
  projectedReadIRT bX pL capW wB (2 ^ ht6 i) (ht6 i - lv6 i) 0 (occ6 i)

def rows6T (i : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List BF64 :=
  projectedRowT (ht6 i) (lv6 i) 0 (occ6 i) L cap p

theorem wf_read6IRT (i bX pL capW wB : ℕ) : WF (read6IRT i bX pL capW wB) := wf_projectedReadIRT ..
theorem noLoopT_read6IRT (i bX pL capW wB : ℕ) : NoLoopT (read6IRT i bX pL capW wB) := noLoop_projectedReadIRT ..
theorem outs_read6IRT (i bX pL capW wB t : ℕ) : outs (read6IRT i bX pL capW wB) t = 0 := outs_projectedReadIRT ..
theorem hasOut_read6IRT (i bX pL capW wB : ℕ) : hasOut (read6IRT i bX pL capW wB) = false := hasOut_projectedReadIRT ..

def readSize6T (i : ℕ) : ℕ :=
  112 + walkTSize true (ht6 i - lv6 i) + (lookTIRSize (if decide (ht6 i - lv6 i = 0) then 0 else 1) + 16)

theorem sizeIR_read6IRT (i bX pL capW wB : ℕ) : sizeIR (read6IRT i bX pL capW wB) = readSize6T i :=
  size_projectedReadIRT ..

def readCost6T (i : ℕ) : ℕ :=
  14 + 2 ^ ht6 i * (62 + walkTCost true (ht6 i - lv6 i) +
    (lookTIRCost (if decide (ht6 i - lv6 i = 0) then 0 else 1) + 14) + 25 * occ6 i)

theorem cost_read6IRT (i bX pL capW wB t : ℕ) : cost (read6IRT i bX pL capW wB) t = readCost6T i := by
  have h1 : 2 ^ ht6 i ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) (ht6_le i)
  have h2 := occ6_le i
  rw [read6IRT, cost_projectedReadIRT _ _ _ _ _ _ _ _ _ (by omega) (by decide) (by omega), readCost6T]
  ring

theorem read6IRT_sem {i bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hlabels : P17ProjInj L)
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

/-! ## Part 2: MCHG-Merkle Dynamic-`pL` Reader (`projectedReadMIRMchgDyn`, `projectedRowMchg`) -/

/-- Trim register `rQ3` to keep the top `bw - 24` bytes (`24 ≤ bw ≤ 32`), matching `wordLabelMchg bw`. -/
def trimRegisterMchg (bw : ℕ) : XIR :=
  if bw ≤ 24 then .blk [.const rQ3 0]
  else if 32 ≤ bw then .blk []
  else .blk [.const crK (toWord (8 * (32 - bw))), .op .shr rQ3 rQ3 crK, .op .shl rQ3 rQ3 crK]

theorem wf_trimRegisterMchg (bw : ℕ) : WF (trimRegisterMchg bw) := by
  unfold trimRegisterMchg
  split_ifs <;> simp +decide [WF, Prim.dst, crK, rQ3]

theorem lo_trimRegisterMchg (bw : ℕ) : Lo (trimRegisterMchg bw) := by
  unfold trimRegisterMchg
  split_ifs <;> simp +decide [Lo, Prim.dst, regs, crK, rQ3]

theorem nw_trimRegisterMchg (bw : ℕ) {r : ℕ} (h1 : r ≠ crK) (h2 : r ≠ rQ3) :
    ¬ Writes (trimRegisterMchg bw) r := by
  unfold trimRegisterMchg
  split_ifs
  · intro hw; simp only [Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left] at hw
    exact h2 hw.symm
  · simp [Writes]
  · intro hw
    simp only [Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, or_false, and_false, false_and,
      or_and_right, exists_or, exists_eq_left, exists_false] at hw
    rcases hw with h | h | h
    · exact h1 h.symm
    · exact h2 h.symm
    · exact h2 h.symm

theorem noLoop_trimRegisterMchg (bw : ℕ) : NoLoopT (trimRegisterMchg bw) := by
  unfold trimRegisterMchg; split_ifs <;> simp [NoLoopT]

theorem outs_trimRegisterMchg (bw t : ℕ) : outs (trimRegisterMchg bw) t = 0 := by
  unfold trimRegisterMchg; split_ifs <;> simp [outs]

theorem hasOut_trimRegisterMchg (bw : ℕ) : hasOut (trimRegisterMchg bw) = false := by
  unfold trimRegisterMchg; split_ifs <;> simp [hasOut]

theorem trimRegisterMchg_last {bw : ℕ} (hbw : 24 ≤ bw) (hbw32 : bw ≤ 32)
    (I : Array Word) (s : St) (hM : Inv s.M) :
    Lvm.X.rd (semXIR I (trimRegisterMchg bw) s).M rQ3 = wordLabelMchg bw (Lvm.X.rd s.M rQ3) := by
  have hs := hM.1; simp only [regs] at hs
  unfold trimRegisterMchg wordLabelMchg
  by_cases h24 : bw ≤ 24
  · rw [if_pos h24, if_pos h24]
    simp only [semXIR, runPrims, List.foldl, Prim.run, rd_set_self (show rQ3 < s.M.size by unfold rQ3; omega)]
  · rw [if_neg h24, if_neg h24]
    by_cases h32 : 32 ≤ bw
    · rw [if_pos h32]
      have hbwEq : bw = 32 := by omega
      subst hbwEq
      simp only [semXIR, runPrims, List.foldl_nil, Nat.sub_self, Nat.mul_zero, BitVec.ushiftRight_zero,
        BitVec.shiftLeft_zero]
    · rw [if_neg h32]
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, crK, rQ3]; omega)) only [rd_set_self, rd_set_ne]
      simp only [XOp.eval, toNat_toWord (show 8 * (32 - bw) < 2 ^ 64 by omega)]
      rw [Nat.mod_eq_of_lt (show 8 * (32 - bw) < 64 by omega)]

theorem trimRegisterMchg_targets {bw : ℕ} (hbw : 24 ≤ bw) (hbw32 : bw ≤ 32)
    (I : Array Word) (s : St) (hM : Inv s.M) (d : Digest)
    (h : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] =
      Multiproof.TruncatedMerkle.lanes d) :
    [Lvm.X.rd (semXIR I (trimRegisterMchg bw) s).M rQ0, Lvm.X.rd (semXIR I (trimRegisterMchg bw) s).M rQ1,
      Lvm.X.rd (semXIR I (trimRegisterMchg bw) s).M rQ2, Lvm.X.rd (semXIR I (trimRegisterMchg bw) s).M rQ3] =
      Multiproof.TruncatedMerkle.lanes (trimMchg bw d) := by
  have preserve (r : ℕ) (hr : r = rQ0 ∨ r = rQ1 ∨ r = rQ2) :
      Lvm.X.rd (semXIR I (trimRegisterMchg bw) s).M r = Lvm.X.rd s.M r :=
    frame I _ s (wf_trimRegisterMchg bw) hM r (by rcases hr with rfl | rfl | rfl <;> decide)
      (nw_trimRegisterMchg bw (by rcases hr with rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl <;> decide))
  rw [trimRegisterMchg_last hbw hbw32 I s hM, preserve rQ0 (.inl rfl), preserve rQ1 (.inr (.inl rfl)),
    preserve rQ2 (.inr (.inr rfl)), ← lanesLabelMchg_digest hbw hbw32]
  exact congrArg (lanesLabelMchg bw) h

/-- Base constant for `hdr5Word` at `(tag, tree, d, j = 0)`. -/
def hdr5BaseConst (tag : UInt8) (tree d : ℕ) : ℕ :=
  tag.toNat + 256 * (tree * 2 ^ 29 + 2 ^ d)

/-- Compute `rHdr := hdr5Word (hdr5InternalTag tree d) (mchgNodeId tree d (crP >>> (H - d)))`. -/
def setHdrNodePs (tree d H : ℕ) : List Prim :=
  [.const crK (toWord (H - d)), .op .shr rHdr crP crK,
   .const crK 8, .op .shl rHdr rHdr crK,
   .const crK (toWord (hdr5BaseConst (hdr5InternalTag tree d) tree d)), .op .add rHdr rHdr crK]

/-- Compute `rHdr := hdr5Word (hdr5LeafTag tree) (mchgNodeId tree H crP)`. -/
def setHdrLeafPs (tree H : ℕ) : List Prim :=
  [.const crK 8, .op .shl rHdr crP crK,
   .const crK (toWord (hdr5BaseConst (hdr5LeafTag tree) tree H)), .op .add rHdr rHdr crK]

theorem wf_setHdrNodePs (tree d H : ℕ) : WF (.blk (setHdrNodePs tree d H)) := by
  simp +decide [setHdrNodePs, WF, Prim.dst, crK, rHdr]

theorem lo_setHdrNodePs (tree d H : ℕ) : Lo (.blk (setHdrNodePs tree d H)) := by
  simp +decide [setHdrNodePs, Lo, Prim.dst, regs, crK, rHdr]

theorem wf_setHdrLeafPs (tree H : ℕ) : WF (.blk (setHdrLeafPs tree H)) := by
  simp +decide [setHdrLeafPs, WF, Prim.dst, crK, rHdr]

theorem lo_setHdrLeafPs (tree H : ℕ) : Lo (.blk (setHdrLeafPs tree H)) := by
  simp +decide [setHdrLeafPs, Lo, Prim.dst, regs, crK, rHdr]

theorem setHdrNodePs_sem (I : Array Word) (s : St) (hM : Inv s.M) {tree d H p : ℕ}
    (ht : tree < 3) (hH : H = mchgTreeHt tree) (hd : d < H) (hp : p < 2 ^ H)
    (hP : Lvm.X.rd s.M crP = toWord p) :
    Lvm.X.rd (semXIR I (.blk (setHdrNodePs tree d H)) s).M rHdr =
      hdr5Word (hdr5InternalTag tree d) (mchgNodeId tree d (p / 2 ^ (H - d))) := by
  have hs := hM.1; simp only [regs] at hs
  have hHle : H ≤ 26 := by rw [hH]; rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
  have hp64 : p < 2 ^ 64 := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hj : p / 2 ^ (H - d) < 2 ^ d := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' hd.le]; exact hp
  have h2d : 2 ^ d ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnid : tree * 2 ^ 29 + (2 ^ d + p / 2 ^ (H - d)) < 2 ^ 32 := by omega
  have hstep : ∀ (M : Mem) (r : ℕ) (v : Word), regs ≤ M.size → r < regs →
      (M.setIfInBounds r v).size = M.size ∧ Lvm.X.rd (M.setIfInBounds r v) r = v ∧
      ∀ q, q ≠ r → Lvm.X.rd (M.setIfInBounds r v) q = Lvm.X.rd M q := fun M r v hsz hr =>
    ⟨size_set .., rd_set_self (by omega), fun q hq => rd_set_ne (Ne.symm hq)⟩
  have hcons : ∀ (pr : Prim) (ps : List Prim) (M : Mem), runPrims (pr :: ps) M = runPrims ps (pr.run M) :=
    fun _ _ _ => rfl
  have hEval : Lvm.X.rd (semXIR I (.blk (setHdrNodePs tree d H)) s).M rHdr =
      toWord (p / 2 ^ (H - d) * 2 ^ 8 + hdr5BaseConst (hdr5InternalTag tree d) tree d) := by
    dsimp only [setHdrNodePs, semXIR]
    generalize s.M = M0 at hs hP ⊢
    rw [hcons]; dsimp only [Prim.run]
    obtain ⟨z1, k1, f1⟩ := hstep M0 crK (toWord (H - d)) (by simp only [regs]; omega) (by decide)
    generalize M0.setIfInBounds crK (toWord (H - d)) = M1 at z1 k1 f1 ⊢
    rw [hcons]; dsimp only [Prim.run]
    rw [f1 crP (by decide), hP, k1, shr_toWord hp64 (show H - d < 64 by omega)]
    obtain ⟨z2, h2, f2⟩ := hstep M1 rHdr (toWord (p / 2 ^ (H - d))) (by simp only [regs]; omega) (by decide)
    generalize M1.setIfInBounds rHdr (toWord (p / 2 ^ (H - d))) = M2 at z2 h2 f2 ⊢
    rw [hcons]; dsimp only [Prim.run]
    obtain ⟨z3, k3, f3⟩ := hstep M2 crK 8 (by simp only [regs]; omega) (by decide)
    generalize M2.setIfInBounds crK 8 = M3 at z3 k3 f3 ⊢
    rw [hcons]; dsimp only [Prim.run]
    rw [f3 rHdr (by decide), h2, k3, show (8 : Word) = toWord 8 from rfl,
      shl_toWord (by decide : 8 < 64) (by omega : p / 2 ^ (H - d) * 2 ^ 8 < 2 ^ 64)]
    obtain ⟨z4, h4, f4⟩ := hstep M3 rHdr (toWord (p / 2 ^ (H - d) * 2 ^ 8)) (by simp only [regs]; omega) (by decide)
    generalize M3.setIfInBounds rHdr (toWord (p / 2 ^ (H - d) * 2 ^ 8)) = M4 at z4 h4 f4 ⊢
    rw [hcons]; dsimp only [Prim.run]
    obtain ⟨z5, k5, f5⟩ := hstep M4 crK (toWord (hdr5BaseConst (hdr5InternalTag tree d) tree d))
      (by simp only [regs]; omega) (by decide)
    generalize M4.setIfInBounds crK (toWord (hdr5BaseConst (hdr5InternalTag tree d) tree d)) = M5 at z5 k5 f5 ⊢
    rw [hcons]; dsimp only [Prim.run, runPrims, List.foldl_nil]
    rw [f5 rHdr (by decide), h4, k5, add_toWord]
    exact (hstep M5 rHdr _ (by simp only [regs]; omega) (by decide)).2.1
  rw [hEval]
  unfold hdr5Word hdr5BaseConst mchgNodeId toWord
  rw [Nat.mod_eq_of_lt hnid, show (2 : ℕ) ^ 8 = 256 from rfl]
  refine congrArg (BitVec.ofNat 64) ?_
  generalize (hdr5InternalTag tree d).toNat = tg
  generalize tree * 2 ^ 29 = t29
  generalize 2 ^ d = p2d
  generalize p / 2 ^ (H - d) = q
  clear * -
  omega

theorem setHdrLeafPs_sem (I : Array Word) (s : St) (hM : Inv s.M) {tree H p : ℕ}
    (ht : tree < 3) (hH : H = mchgTreeHt tree) (hp : p < 2 ^ H)
    (hP : Lvm.X.rd s.M crP = toWord p) :
    Lvm.X.rd (semXIR I (.blk (setHdrLeafPs tree H)) s).M rHdr =
      hdr5Word (hdr5LeafTag tree) (mchgNodeId tree H p) := by
  have hs := hM.1; simp only [regs] at hs
  have hHle : H ≤ 26 := by rw [hH]; rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
  have h2H : 2 ^ H ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hHle
  have hp64 : p < 2 ^ 64 := by omega
  have hnid : tree * 2 ^ 29 + (2 ^ H + p) < 2 ^ 32 := by omega
  have hstep : ∀ (M : Mem) (r : ℕ) (v : Word), regs ≤ M.size → r < regs →
      (M.setIfInBounds r v).size = M.size ∧ Lvm.X.rd (M.setIfInBounds r v) r = v ∧
      ∀ q, q ≠ r → Lvm.X.rd (M.setIfInBounds r v) q = Lvm.X.rd M q := fun M r v hsz hr =>
    ⟨size_set .., rd_set_self (by omega), fun q hq => rd_set_ne (Ne.symm hq)⟩
  have hcons : ∀ (pr : Prim) (ps : List Prim) (M : Mem), runPrims (pr :: ps) M = runPrims ps (pr.run M) :=
    fun _ _ _ => rfl
  have hEval : Lvm.X.rd (semXIR I (.blk (setHdrLeafPs tree H)) s).M rHdr =
      toWord (p * 2 ^ 8 + hdr5BaseConst (hdr5LeafTag tree) tree H) := by
    dsimp only [setHdrLeafPs, semXIR]
    generalize s.M = M0 at hs hP ⊢
    rw [hcons]; dsimp only [Prim.run]
    obtain ⟨z1, k1, f1⟩ := hstep M0 crK 8 (by simp only [regs]; omega) (by decide)
    generalize M0.setIfInBounds crK 8 = M1 at z1 k1 f1 ⊢
    rw [hcons]; dsimp only [Prim.run]
    rw [f1 crP (by decide), hP, k1, show (8 : Word) = toWord 8 from rfl,
      shl_toWord (by decide : 8 < 64) (by omega : p * 2 ^ 8 < 2 ^ 64)]
    obtain ⟨z2, h2, f2⟩ := hstep M1 rHdr (toWord (p * 2 ^ 8)) (by simp only [regs]; omega) (by decide)
    generalize M1.setIfInBounds rHdr (toWord (p * 2 ^ 8)) = M2 at z2 h2 f2 ⊢
    rw [hcons]; dsimp only [Prim.run]
    obtain ⟨z3, k3, f3⟩ := hstep M2 crK (toWord (hdr5BaseConst (hdr5LeafTag tree) tree H))
      (by simp only [regs]; omega) (by decide)
    generalize M2.setIfInBounds crK (toWord (hdr5BaseConst (hdr5LeafTag tree) tree H)) = M3 at z3 k3 f3 ⊢
    rw [hcons]; dsimp only [Prim.run, runPrims, List.foldl_nil]
    rw [f3 rHdr (by decide), h2, k3, add_toWord]
    exact (hstep M3 rHdr _ (by simp only [regs]; omega) (by decide)).2.1
  rw [hEval]
  unfold hdr5Word hdr5BaseConst mchgNodeId toWord
  rw [Nat.mod_eq_of_lt hnid, show (2 : ℕ) ^ 8 = 256 from rfl]
  refine congrArg (BitVec.ofNat 64) ?_
  generalize (hdr5LeafTag tree).toNat = tg
  generalize tree * 2 ^ 29 = t29
  generalize 2 ^ H = p2H
  clear * -
  omega

/-- Lookup first entry in frozen log `Lc` matching `mchgEntryPred isInt tree d j t`. -/
def mchgFindEntry (Lc : Log) (isInt : Bool) (tree d j : ℕ) (t : Digest) : Option (ByteArray × Digest) :=
  Lc.find? (mchgEntryPred isInt tree d j t)

theorem mchgFindEntry_eq_idx (Lc : Log) (isInt : Bool) (tree d j : ℕ) (t : Digest) :
    mchgFindEntry Lc isInt tree d j t = (Lc.findIdx? (mchgEntryPred isInt tree d j t)).bind fun k => Lc[k]? := by
  unfold mchgFindEntry
  induction Lc with
  | nil => rfl
  | cons e Lc ih =>
    simp only [List.find?_cons, List.findIdx?_cons] at ih ⊢
    cases h : mchgEntryPred isInt tree d j t e
    · rw [ih]; cases Lc.findIdx? (mchgEntryPred isInt tree d j t) <;> simp
    · simp

theorem mchgFindEntry_some {L : Log} {jSep : ℕ} (hjSep : jSep < L.length)
    {isInt : Bool} {tree d j : ℕ} {t : Digest} {k : ℕ}
    (h : (L.take jSep).findIdx? (mchgEntryPred isInt tree d j t) = some k) :
    ∃ hk : k < L.length, k < jSep ∧ mchgFindEntry (L.take jSep) isInt tree d j t = some L[k] ∧
      mchgEntryPred isInt tree d j t L[k] = true := by
  obtain ⟨hkt, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  have hkj : k < jSep := by simp only [List.length_take] at hkt; omega
  have hkl : k < L.length := lt_trans hkj hjSep
  rw [List.getElem_take] at hp
  refine ⟨hkl, hkj, ?_, hp⟩
  rw [mchgFindEntry_eq_idx, h, Option.bind_some, List.getElem?_eq_getElem hkt, List.getElem_take]

theorem mchgFindEntry_none {Lc : Log} {isInt : Bool} {tree d j : ℕ} {t : Digest}
    (h : Lc.findIdx? (mchgEntryPred isInt tree d j t) = none) :
    mchgFindEntry Lc isInt tree d j t = none := by
  rw [mchgFindEntry_eq_idx, h, Option.bind_none]

/-- Pure MCHG internal-node descent step at depth `d < H` in frozen log `Lc`. -/
def readStepMchg (tree d H : ℕ) (Lc : Log) (p : ℕ) (t : Digest) : Option Digest :=
  (mchgFindEntry Lc true tree d (p / 2 ^ (H - d)) t).map fun e =>
    childMchg (mchgBytes tree (d + 1)) e.1 (p / 2 ^ (H - 1 - d) % 2)

/-- Machine MCHG internal-node descent step at depth `d < H` (dynamic `pL`, commit-freeze `crSep`). -/
def readNodeMchgDyn (tree d H bX pLAddr : ℕ) : XIR :=
  .ite crOk (.seq (.blk (setHdrNodePs tree d H))
    (.seq (lookMchgDyn 0 bX pLAddr)
      (.ite rFd (.seq (crGet bX) (.seq (.blk crChildPs) (.seq crLd4 (trimRegisterMchg (mchgBytes tree (d + 1))))))
        (.blk [.const crOk 0])))) (.blk [])

/-- `crQe := crQn - mchgLeafPad tree`, `crX := crX + mchgLeafPad tree / 8`: skip the leaf query's constant
zero prefix (`24 B = 3` words for tree 0, `104 B = 13` words for trees 1/2), so the copied words are the row's. -/
def leafPadPs (tree : ℕ) : List Prim :=
  [.op .or crQe crQn crQn, .const crK (toWord (mchgLeafPad tree)), .op .sub crQe crQe crK,
   .const crK (toWord (mchgLeafPad tree / 8)), .op .add crX crX crK]

/-- Machine MCHG leaf read at depth `H = mchgTreeHt tree` (dynamic `pL`, commit-freeze `crSep`). -/
def readLeafMchgDyn (tree H bX pLAddr : ℕ) : XIR :=
  .seq (.blk [.const crQe 0])
    (.ite crOk (.seq (.blk (setHdrLeafPs tree H))
      (.seq (lookMchgDyn (mchgSortTag false tree) bX pLAddr)
        (.ite rFd (.seq (crGet bX) (.blk (leafPadPs tree))) (.blk []))))
      (.blk []))

theorem wf_readNodeMchgDyn (tree d H bX pLAddr : ℕ) : WF (readNodeMchgDyn tree d H bX pLAddr) := by
  refine ⟨⟨wf_setHdrNodePs tree d H, wf_lookMchgDyn 0 bX pLAddr,
    ⟨⟨cr_wf_get, cr_wf_child, cr_wf_ld4, wf_trimRegisterMchg _⟩,
      by simp +decide [WF, Prim.dst, crOk]⟩⟩, by simp [WF]⟩

theorem loK_readNodeMchgDyn (tree d H bX pLAddr : ℕ) : LoK (readNodeMchgDyn tree d H bX pLAddr) := by
  refine ⟨⟨lo_to_loK (lo_setHdrNodePs tree d H), loK_lookMchgDyn .., ⟨?_, by simp +decide [LoK, Prim.dst, regs, crOk]⟩⟩,
    by simp [LoK]⟩
  refine ⟨by simp +decide [crGet, LoK, Prim.dst, regs, crK, crAd, crX, crQn],
    by simp +decide [crChildPs, LoK, Prim.dst, regs, crK, crB, crTA],
    by simp +decide [crLd4, LoK, Prim.dst, regs, rQ0, rQ1, rQ2, rQ3, crTA],
    lo_to_loK (lo_trimRegisterMchg _)⟩

theorem nw_readNodeMchgDyn (tree d H bX pLAddr : ℕ) {r : ℕ}
    (hr : r = crP ∨ r = crWA ∨ r = crHc ∨ r = crCp ∨ r = crSep) :
    ¬ Writes (readNodeMchgDyn tree d H bX pLAddr) r := by
  have h117 : 117 ≤ r := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have hne1 : r ≠ rHa := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have hne2 : r ≠ rMkM := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have hlk := nw_lookMchgDyn 0 bX pLAddr h117 hne1 hne2
  have htr := nw_trimRegisterMchg (mchgBytes tree (d + 1)) (r := r)
    (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
    (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    simp only [readNodeMchgDyn, Writes, not_or] <;>
    exact ⟨⟨by simp +decide [setHdrNodePs, Prim.dst, crK, rHdr, crP, crWA, crHc, crCp, crSep], hlk,
      ⟨⟨by simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crP, crWA, crHc, crCp, crSep],
        by simp +decide [crChildPs, Writes, Prim.dst, crK, crB, crTA, crP, crWA, crHc, crCp, crSep],
        by simp +decide [crLd4, Writes, Prim.dst, rQ0, rQ1, rQ2, rQ3, crTA, crP, crWA, crHc, crCp, crSep], htr⟩,
       by simp +decide [Prim.dst, crOk, crP, crWA, crHc, crCp, crSep]⟩⟩, by simp⟩

theorem noLoop_readNodeMchgDyn (tree d H bX pLAddr : ℕ) : NoLoopT (readNodeMchgDyn tree d H bX pLAddr) := by
  simp [readNodeMchgDyn, crGet, crLd4, NoLoopT, noLoopT_lookMchgDyn, noLoop_trimRegisterMchg]

theorem outs_readNodeMchgDyn (tree d H bX pLAddr t : ℕ) : outs (readNodeMchgDyn tree d H bX pLAddr) t = 0 := by
  simp [readNodeMchgDyn, crGet, crLd4, outs, outs_lookMchgDyn, outs_trimRegisterMchg]

theorem hasOut_readNodeMchgDyn (tree d H bX pLAddr : ℕ) : hasOut (readNodeMchgDyn tree d H bX pLAddr) = false := by
  simp [readNodeMchgDyn, crGet, crLd4, hasOut, hasOut_lookMchgDyn, hasOut_trimRegisterMchg]

def trimMchgSize (bw : ℕ) : ℕ :=
  if bw ≤ 24 then 1 else if 32 ≤ bw then 1 else 5

def readNodeMchgSize (tree d : ℕ) : ℕ :=
  lookMchgDynSize 0 + 53 + trimMchgSize (mchgBytes tree (d + 1))

def readNodeMchgCost (tree d : ℕ) : ℕ :=
  lookMchgDynCost 0 + 51 + trimMchgSize (mchgBytes tree (d + 1))

theorem size_readNodeMchgDyn (tree d H bX pLAddr : ℕ) :
    sizeIR (readNodeMchgDyn tree d H bX pLAddr) = readNodeMchgSize tree d := by
  unfold readNodeMchgSize readNodeMchgDyn trimMchgSize trimRegisterMchg
  split_ifs <;>
  · simp only [sizeIR, sizeIR_lookMchgDyn, setHdrNodePs, crGet, crChildPs, crLd4, blkSteps,
      List.length_cons, List.length_nil]
    norm_num; omega

theorem cost_readNodeMchgDyn (tree d H bX pLAddr t : ℕ) :
    cost (readNodeMchgDyn tree d H bX pLAddr) t = readNodeMchgCost tree d := by
  unfold readNodeMchgCost readNodeMchgDyn trimMchgSize trimRegisterMchg
  split_ifs <;>
  · simp only [cost, cost_lookMchgDyn, setHdrNodePs, crGet, crChildPs, crLd4, blkSteps,
      List.length_cons, List.length_nil]
    norm_num; omega

theorem wf_readLeafMchgDyn (tree H bX pLAddr : ℕ) : WF (readLeafMchgDyn tree H bX pLAddr) := by
  refine ⟨by simp +decide [WF, Prim.dst, crQe],
    ⟨wf_setHdrLeafPs tree H, wf_lookMchgDyn (mchgSortTag false tree) bX pLAddr,
      ⟨⟨cr_wf_get, by simp +decide [leafPadPs, WF, Prim.dst, crQe, crK, crX]⟩, by simp [WF]⟩⟩, by simp [WF]⟩

theorem loK_readLeafMchgDyn (tree H bX pLAddr : ℕ) : LoK (readLeafMchgDyn tree H bX pLAddr) := by
  refine ⟨by simp +decide [LoK, Prim.dst, regs, crQe],
    ⟨lo_to_loK (lo_setHdrLeafPs tree H), loK_lookMchgDyn ..,
      ⟨⟨by simp +decide [crGet, LoK, Prim.dst, regs, crK, crAd, crX, crQn],
        by simp +decide [leafPadPs, LoK, Prim.dst, regs, crQe, crK, crX]⟩, by simp [LoK]⟩⟩,
    by simp [LoK]⟩

theorem nw_readLeafMchgDyn (tree H bX pLAddr : ℕ) {r : ℕ}
    (hr : r = crP ∨ r = crWA ∨ r = crCp ∨ r = crSep) :
    ¬ Writes (readLeafMchgDyn tree H bX pLAddr) r := by
  have h117 : 117 ≤ r := by rcases hr with rfl | rfl | rfl | rfl <;> decide
  have hne1 : r ≠ rHa := by rcases hr with rfl | rfl | rfl | rfl <;> decide
  have hne2 : r ≠ rMkM := by rcases hr with rfl | rfl | rfl | rfl <;> decide
  have hlk := nw_lookMchgDyn (mchgSortTag false tree) bX pLAddr h117 hne1 hne2
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [readLeafMchgDyn, Writes, not_or] <;>
    refine ⟨by simp +decide [Prim.dst, crQe, crP, crWA, crCp, crSep],
      ⟨by simp +decide [setHdrLeafPs, Prim.dst, crK, rHdr, crP, crWA, crCp, crSep],
        hlk, ⟨⟨by simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crP, crWA, crCp, crSep],
          by simp +decide [leafPadPs, Prim.dst, crQe, crK, crX, crP, crWA, crCp, crSep]⟩, by simp⟩⟩, by simp⟩

theorem noLoop_readLeafMchgDyn (tree H bX pLAddr : ℕ) : NoLoopT (readLeafMchgDyn tree H bX pLAddr) := by
  simp [readLeafMchgDyn, crGet, NoLoopT, noLoopT_lookMchgDyn]

theorem outs_readLeafMchgDyn (tree H bX pLAddr t : ℕ) : outs (readLeafMchgDyn tree H bX pLAddr) t = 0 := by
  simp [readLeafMchgDyn, crGet, outs, outs_lookMchgDyn]

theorem hasOut_readLeafMchgDyn (tree H bX pLAddr : ℕ) : hasOut (readLeafMchgDyn tree H bX pLAddr) = false := by
  simp [readLeafMchgDyn, crGet, hasOut, hasOut_lookMchgDyn]

def readLeafMchgSize (tree : ℕ) : ℕ :=
  lookMchgDynSize (mchgSortTag false tree) + 32

def readLeafMchgCost (tree : ℕ) : ℕ :=
  lookMchgDynCost (mchgSortTag false tree) + 30

theorem size_readLeafMchgDyn (tree H bX pLAddr : ℕ) :
    sizeIR (readLeafMchgDyn tree H bX pLAddr) = readLeafMchgSize tree := by
  unfold readLeafMchgSize readLeafMchgDyn
  simp only [sizeIR, sizeIR_lookMchgDyn, setHdrLeafPs, leafPadPs, crGet, blkSteps, List.length_cons, List.length_nil]
  norm_num; omega

theorem cost_readLeafMchgDyn (tree H bX pLAddr t : ℕ) :
    cost (readLeafMchgDyn tree H bX pLAddr) t = readLeafMchgCost tree := by
  unfold readLeafMchgCost readLeafMchgDyn
  simp only [cost, cost_lookMchgDyn, setHdrLeafPs, leafPadPs, crGet, blkSteps, List.length_cons, List.length_nil]
  norm_num; omega

theorem readNodeMchgDyn_sem {bX pL pLAddr : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    {tree d H jSep p : ℕ} (ht : tree < 3) (hH : H = mchgTreeHt tree) (hd : d < H)
    (hjSep : jSep < L.length) (hp : p < 2 ^ H)
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hSep : Lvm.X.rd s.M crSep = toWord (posE4 pL L jSep))
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a)
    (hP : Lvm.X.rd s.M crP = toWord p) (hHc : Lvm.X.rd s.M crHc = toWord (H - d))
    (hOk : Lvm.X.rd s.M crOk = 1) {t : Digest}
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes t.toList) :
    (∀ t', readStepMchg tree d H (L.take jSep) p t = some t' →
      Lvm.X.rd (semXIR (crTape c π L) (readNodeMchgDyn tree d H bX pLAddr) s).M crOk = 1 ∧
      [Lvm.X.rd (semXIR (crTape c π L) (readNodeMchgDyn tree d H bX pLAddr) s).M rQ0,
        Lvm.X.rd (semXIR (crTape c π L) (readNodeMchgDyn tree d H bX pLAddr) s).M rQ1,
        Lvm.X.rd (semXIR (crTape c π L) (readNodeMchgDyn tree d H bX pLAddr) s).M rQ2,
        Lvm.X.rd (semXIR (crTape c π L) (readNodeMchgDyn tree d H bX pLAddr) s).M rQ3] = packBytes t'.toList) ∧
    (readStepMchg tree d H (L.take jSep) p t = none →
      Lvm.X.rd (semXIR (crTape c π L) (readNodeMchgDyn tree d H bX pLAddr) s).M crOk = 0) := by
  set I := crTape c π L
  have hHle : H ≤ 26 := by rw [hH]; rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
  have hjLt : p / 2 ^ (H - d) < 2 ^ d := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' hd.le]; exact hp
  rw [readNodeMchgDyn, semXIR_ite, hOk, if_neg (by decide), semXIR_seq]
  have hHdr0 := setHdrNodePs_sem I s hM ht hH hd hp hP
  have hM0 := inv_sem I (wf_setHdrNodePs tree d H) hM
  have hH0 := hframe I _ s (lo_setHdrNodePs tree d H)
  have hfr0 : ∀ r ∈ [crP, crHc, crOk, crSep, rQ0, rQ1, rQ2, rQ3],
      Lvm.X.rd (semXIR I (.blk (setHdrNodePs tree d H)) s).M r = Lvm.X.rd s.M r := fun r hr =>
    frame I _ s (wf_setHdrNodePs tree d H) hM r ((by decide : ∀ q ∈ [crP, crHc, crOk, crSep, rQ0, rQ1, rQ2, rQ3], q < regs) r hr) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [setHdrNodePs, Writes, Prim.dst, crK, rHdr, crP, crHc, crOk, crSep, rQ0, rQ1, rQ2, rQ3])
  generalize semXIR I (.blk (setHdrNodePs tree d H)) s = s0 at hHdr0 hM0 hH0 hfr0
  have hT0 : [Lvm.X.rd s0.M rQ0, Lvm.X.rd s0.M rQ1, Lvm.X.rd s0.M rQ2, Lvm.X.rd s0.M rQ3] = packBytes t.toList := by
    rw [hfr0 rQ0 (by simp), hfr0 rQ1 (by simp), hfr0 rQ2 (by simp), hfr0 rQ3 (by simp)]; exact hT
  have hP0 : Lvm.X.rd s0.M crP = toWord p := (hfr0 crP (by simp)).trans hP
  have hHc0 : Lvm.X.rd s0.M crHc = toWord (H - d) := (hfr0 crHc (by simp)).trans hHc
  have hOk0 : Lvm.X.rd s0.M crOk = 1 := (hfr0 crOk (by simp)).trans hOk
  have hSep0 : Lvm.X.rd s0.M crSep = toWord (posE4 pL L jSep) := (hfr0 crSep (by simp)).trans hSep
  have hPL0 : Lvm.X.rd s0.M pLAddr = toWord pL := (hH0 pLAddr hpR).trans hPL
  have hXs0 : ∀ a < L.length, Lvm.X.rd s0.M (bX + a) = Xi a :=
    fun a ha => (hH0 _ (by simp only [regs] at hbX ⊢; omega)).trans (hXs a ha)
  rw [semXIR_seq]
  obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ := lookMchgDyn_spec hbX hbX2 hpL hpR hp64 hD hX true tree d
    (p / 2 ^ (H - d)) jSep ht (by rw [← hH]; exact hd) hjLt hjSep s0 hM0 hPL0 hSep0 hHdr0 hXs0 t hT0
  change (∀ k, (L.take jSep).findIdx? (mchgEntryPred true tree d (p / 2 ^ (H - d)) t) = some k →
      k < jSep ∧ ∃ b < L.length, Lvm.X.rd (semXIR I (lookMchgDyn 0 bX pLAddr) s0).M rLo = toWord b ∧
        Lvm.X.rd (semXIR I (lookMchgDyn 0 bX pLAddr) s0).M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) at lk1
  change ((L.take jSep).findIdx? (mchgEntryPred true tree d (p / 2 ^ (H - d)) t) = none →
      Lvm.X.rd (semXIR I (lookMchgDyn 0 bX pLAddr) s0).M rFd = 0) at lk2
  change (∀ x, regs ≤ x → Lvm.X.rd (semXIR I (lookMchgDyn 0 bX pLAddr) s0).M x = Lvm.X.rd s0.M x) at lk3
  change Inv (semXIR I (lookMchgDyn 0 bX pLAddr) s0).M at lk4
  have hP1 : Lvm.X.rd (semXIR I (lookMchgDyn 0 bX pLAddr) s0).M crP = toWord p :=
    (lk5 crP (by decide) (by decide) (by decide) (by decide)).trans hP0
  have hHc1 : Lvm.X.rd (semXIR I (lookMchgDyn 0 bX pLAddr) s0).M crHc = toWord (H - d) :=
    (lk5 crHc (by decide) (by decide) (by decide) (by decide)).trans hHc0
  have hO1 : Lvm.X.rd (semXIR I (lookMchgDyn 0 bX pLAddr) s0).M crOk = 1 :=
    (lk5 crOk (by decide) (by decide) (by decide) (by decide)).trans hOk0
  generalize semXIR I (lookMchgDyn 0 bX pLAddr) s0 = s1 at lk1 lk2 lk3 lk4 hP1 hHc1 hO1
  have hs1 := lk4.1; simp only [regs] at hs1
  rw [semXIR_ite]
  cases hk : (L.take jSep).findIdx? (mchgEntryPred true tree d (p / 2 ^ (H - d)) t) with
  | none =>
    have hn : readStepMchg tree d H (L.take jSep) p t = none := by
      simp [readStepMchg, mchgFindEntry_none hk]
    rw [lk2 hk, ite_eq_left rfl]
    refine ⟨fun t' h' => (by rw [hn] at h'; cases h'), fun _ => ?_⟩
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [crOk]; omega)
  | some k =>
    obtain ⟨_, b, hb, hlo, hfd, hxb⟩ := lk1 k hk
    obtain ⟨hkL, _, hpre, hpred⟩ := mchgFindEntry_some hjSep hk
    have hmeta : mchgMeta L[k].1 = some (true, tree, d, p / 2 ^ (H - d), mchgBytes tree d) :=
      (of_decide_eq_true hpred).1
    have hsz69 : L[k].1.size = 69 := (mchgMeta_bounds hmeta).2.2.2.2.2.1 rfl
    rw [hfd, ite_eq_right (by decide)]
    have hsome : readStepMchg tree d H (L.take jSep) p t =
        some (childMchg (mchgBytes tree (d + 1)) L[k].1 (p / 2 ^ (H - 1 - d) % 2)) := by
      simp only [readStepMchg, hpre, Option.map_some]
    refine ⟨fun t' h' => ?_, fun h' => by rw [hsome] at h'; cases h'⟩
    rw [hsome] at h'; obtain rfl := Option.some.inj h'
    have hxl := hD.posE_lt hkL
    have hsm := hD.small
    obtain ⟨g1, g2⟩ := cr_get_sem hbX hbX2 hpL I s1 lk4 (b := b) (x := posE4 pL L k) (by omega)
      (by omega) hlo (by rw [lk3 _ (by simp only [regs] at hbX ⊢; omega), hXs0 b hb, hxb])
    have fG : ∀ r, r = crOk ∨ r = crP ∨ r = crHc → Lvm.X.rd (semXIR I (crGet bX) s1).M r = Lvm.X.rd s1.M r :=
      fun r hr => frame I _ s1 (cr_wf_get (bX := bX)) lk4 r
        (by rcases hr with rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl <;>
          simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crOk, crP, crHc, or_false])
    have hM2 := inv_sem I (cr_wf_get (bX := bX)) lk4
    rw [semXIR_seq]
    generalize semXIR I (crGet bX) s1 = s2 at g1 g2 fG hM2
    have hA := cr_child_sem I s2 hM2 (x := posE4 pL L k) (p := p) (h := H - 1 - d)
      (by have : 2 ^ H ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hHle; omega)
      (by omega) g1 (by rw [fG _ (.inr (.inl rfl)), hP1])
      (by rw [fG _ (.inr (.inr rfl)), hHc1, show H - 1 - d + 1 = H - d by omega])
    have hM3 := inv_sem I cr_wf_child hM2
    have hO3 : Lvm.X.rd (semXIR I (.blk crChildPs) s2).M crOk = 1 := by
      rw [frame I _ s2 cr_wf_child hM2 crOk (by decide) (by
        simp +decide only [crChildPs, Writes, Prim.dst, crK, crB, crTA, crOk]), fG _ (.inl rfl), hO1]
    rw [semXIR_seq]
    generalize semXIR I (.blk crChildPs) s2 = s3 at hA hM3 hO3
    have hbt : p / 2 ^ (H - 1 - d) % 2 ≤ 1 := by omega
    rw [semXIR_seq]
    let picked := if p / 2 ^ (H - 1 - d) % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32
    have hM4 := inv_sem I cr_wf_ld4 hM3
    have output : [Lvm.X.rd (semXIR I crLd4 s3).M rQ0, Lvm.X.rd (semXIR I crLd4 s3).M rQ1,
        Lvm.X.rd (semXIR I crLd4 s3).M rQ2, Lvm.X.rd (semXIR I crLd4 s3).M rQ3] =
        Multiproof.TruncatedMerkle.lanes picked := by
      rw [cr_ld4_sem I s3 hM3 (by omega) hA]
      exact cr_child_words_ge64 hD hkL (by omega) hbt
    have hO4 : Lvm.X.rd (semXIR I crLd4 s3).M crOk = 1 := by
      rw [frame I _ s3 cr_wf_ld4 hM3 crOk (by decide) (by
        simp +decide only [crLd4, Writes, Prim.dst, rQ0, rQ1, rQ2, rQ3, crTA, crOk, or_false]), hO3]
    generalize semXIR I crLd4 s3 = s4 at hM4 output hO4
    obtain ⟨hbw1, hbw2⟩ := mchgBytes_range ht (show d + 1 ≤ mchgTreeHt tree by omega)
    refine ⟨?_, ?_⟩
    · rw [frame I _ s4 (wf_trimRegisterMchg _) hM4 crOk (by decide)
        (nw_trimRegisterMchg _ (by decide) (by decide)), hO4]
    · exact trimRegisterMchg_targets hbw1 hbw2 I s4 hM4 picked output

theorem readNodeMchgDyn_walk {bX pL pLAddr : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    {tree d H jSep p : ℕ} (ht : tree < 3) (hH : H = mchgTreeHt tree) (hd : d < H)
    (hjSep : jSep < L.length) (hp : p < 2 ^ H)
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hSep : Lvm.X.rd s.M crSep = toWord (posE4 pL L jSep))
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a)
    (hP : Lvm.X.rd s.M crP = toWord p) (hHc : Lvm.X.rd s.M crHc = toWord (H - d))
    {target : Option Digest} (prev : ReadWalk target s.M) :
    ReadWalk (target.bind (readStepMchg tree d H (L.take jSep) p))
      (semXIR (crTape c π L) (readNodeMchgDyn tree d H bX pLAddr) s).M := by
  rcases prev with ⟨ok, t, words, found⟩ | ⟨miss, absent⟩
  · rw [found, Option.bind_some]
    have step := readNodeMchgDyn_sem hbX hbX2 hpL hpR hp64 hD hX ht hH hd hjSep hp
      s hM hPL hSep hXs hP hHc ok words
    cases next : readStepMchg tree d H (L.take jSep) p t with
    | none => exact Or.inr ⟨step.2 next, rfl⟩
    | some a => exact Or.inl ⟨(step.1 a next).1, a, (step.1 a next).2, rfl⟩
  · rw [absent, Option.bind_none]
    right
    rw [readNodeMchgDyn, semXIR_ite, miss, ite_eq_left rfl]
    exact ⟨by simpa [semXIR, runPrims] using miss, rfl⟩

theorem crCpW_shift (I : Array Word) (x : Word) (m ql t : ℕ) (hm : 8 * m ≤ ql) :
    crCpW I (x + toWord m) (ql - 8 * m) t = crCpW I x ql (t + m) := by
  unfold crCpW
  by_cases h : 8 * t < ql - 8 * m
  · rw [if_pos h, if_pos (by omega), BitVec.add_assoc, toWord_add, show m + (1 + t) = 1 + (t + m) by omega]
  · rw [if_neg h, if_neg (by omega)]

theorem readLeafMchgDyn_sem {bX pL pLAddr : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    {tree H jSep p : ℕ} (ht : tree < 3) (hH : H = mchgTreeHt tree)
    (hjSep : jSep < L.length) (hp : p < 2 ^ H)
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hSep : Lvm.X.rd s.M crSep = toWord (posE4 pL L jSep))
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a)
    (hP : Lvm.X.rd s.M crP = toWord p) (target : Option Digest) (hW : ReadWalk target s.M) :
    ∃ ql < 2 ^ 64, Lvm.X.rd (semXIR (crTape c π L) (readLeafMchgDyn tree H bX pLAddr) s).M crQe = toWord ql ∧
      ∀ t, crCpW (crTape c π L) (Lvm.X.rd (semXIR (crTape c π L) (readLeafMchgDyn tree H bX pLAddr) s).M crX) ql t =
        crLeafW ((target.bind (mchgFindEntry (L.take jSep) false tree H p)).map fun e => (xQb e.1).drop (mchgLeafPad tree)) t := by
  set I := crTape c π L
  have hs := hM.1; simp only [regs] at hs
  suffices ∀ sOut, sOut = semXIR I (readLeafMchgDyn tree H bX pLAddr) s →
      ∃ ql < 2 ^ 64, Lvm.X.rd sOut.M crQe = toWord ql ∧
        ∀ t, crCpW I (Lvm.X.rd sOut.M crX) ql t =
          crLeafW ((target.bind (mchgFindEntry (L.take jSep) false tree H p)).map fun e => (xQb e.1).drop (mchgLeafPad tree)) t from
    this _ rfl
  intro sOut hsOut
  rw [readLeafMchgDyn, semXIR_seq] at hsOut
  have hM0 := inv_sem I (P := .blk [.const crQe 0]) (by simp +decide only [WF, Prim.dst, crQe]) hM
  have hQ0 : Lvm.X.rd (semXIR I (.blk [.const crQe 0]) s).M crQe = toWord 0 := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [crQe]; omega)
  have fr0 : ∀ r, r ≠ crQe → Lvm.X.rd (semXIR I (.blk [.const crQe 0]) s).M r = Lvm.X.rd s.M r :=
    fun r hr => by simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
  have hXs0 : ∀ a < L.length, Lvm.X.rd (semXIR I (.blk [.const crQe 0]) s).M (bX + a) = Xi a :=
    fun a ha => by rw [fr0 _ (by simp only [crQe, regs] at hbX ⊢; omega), hXs a ha]
  have hPL0 : Lvm.X.rd (semXIR I (.blk [.const crQe 0]) s).M pLAddr = toWord pL := by
    rw [fr0 _ (by simp only [crQe, regs] at hpR ⊢; omega), hPL]
  have hSep0 : Lvm.X.rd (semXIR I (.blk [.const crQe 0]) s).M crSep = toWord (posE4 pL L jSep) := by
    rw [fr0 _ (by decide), hSep]
  have hP0 : Lvm.X.rd (semXIR I (.blk [.const crQe 0]) s).M crP = toWord p := by
    rw [fr0 _ (by decide), hP]
  have hW0 : ReadWalk target (semXIR I (.blk [.const crQe 0]) s).M := by
    unfold ReadWalk at hW ⊢
    rw [fr0 crOk (by decide), fr0 rQ0 (by decide), fr0 rQ1 (by decide), fr0 rQ2 (by decide),
      fr0 rQ3 (by decide)]
    exact hW
  generalize semXIR I (.blk [.const crQe 0]) s = s0 at hsOut hM0 hQ0 hXs0 hPL0 hSep0 hP0 hW0
  have hs0 := hM0.1; simp only [regs] at hs0
  rw [semXIR_ite] at hsOut
  rcases hW0 with ⟨hOk, d, hT, hc⟩ | ⟨hOk, hc⟩
  · rw [hOk, ite_eq_right (by decide), semXIR_seq] at hsOut
    rw [hc, Option.bind_some]
    have hHdr1 := setHdrLeafPs_sem I s0 hM0 ht hH hp hP0
    have hM1 := inv_sem I (wf_setHdrLeafPs tree H) hM0
    have hH1 := hframe I _ s0 (lo_setHdrLeafPs tree H)
    have hfr1 : ∀ r ∈ [crQe, crSep, rQ0, rQ1, rQ2, rQ3],
        Lvm.X.rd (semXIR I (.blk (setHdrLeafPs tree H)) s0).M r = Lvm.X.rd s0.M r := fun r hr =>
      frame I _ s0 (wf_setHdrLeafPs tree H) hM0 r ((by decide : ∀ q ∈ [crQe, crSep, rQ0, rQ1, rQ2, rQ3], q < regs) r hr) (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp +decide [setHdrLeafPs, Writes, Prim.dst, crK, rHdr, crQe, crSep, rQ0, rQ1, rQ2, rQ3])
    generalize semXIR I (.blk (setHdrLeafPs tree H)) s0 = s1 at hsOut hHdr1 hM1 hH1 hfr1
    have hT1 : [Lvm.X.rd s1.M rQ0, Lvm.X.rd s1.M rQ1, Lvm.X.rd s1.M rQ2, Lvm.X.rd s1.M rQ3] = packBytes d.toList := by
      rw [hfr1 rQ0 (by simp), hfr1 rQ1 (by simp), hfr1 rQ2 (by simp), hfr1 rQ3 (by simp)]; exact hT
    have hQ1 : Lvm.X.rd s1.M crQe = toWord 0 := (hfr1 crQe (by simp)).trans hQ0
    have hSep1 : Lvm.X.rd s1.M crSep = toWord (posE4 pL L jSep) := (hfr1 crSep (by simp)).trans hSep0
    have hPL1 : Lvm.X.rd s1.M pLAddr = toWord pL := (hH1 pLAddr hpR).trans hPL0
    have hXs1 : ∀ a < L.length, Lvm.X.rd s1.M (bX + a) = Xi a :=
      fun a ha => (hH1 _ (by simp only [regs] at hbX ⊢; omega)).trans (hXs0 a ha)
    rw [semXIR_seq] at hsOut
    obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ := lookMchgDyn_spec hbX hbX2 hpL hpR hp64 hD hX false tree H p jSep
      ht (by simpa using hH) hp hjSep s1 hM1 hPL1 hSep1 hHdr1 hXs1 d hT1
    have hQ2 : Lvm.X.rd (semXIR I (lookMchgDyn (mchgSortTag false tree) bX pLAddr) s1).M crQe = toWord 0 :=
      (lk5 crQe (by decide) (by decide) (by decide) (by decide)).trans hQ1
    change (∀ k, (L.take jSep).findIdx? (mchgEntryPred false tree H p d) = some k →
        k < jSep ∧ ∃ b < L.length, Lvm.X.rd (semXIR I (lookMchgDyn (mchgSortTag false tree) bX pLAddr) s1).M rLo = toWord b ∧
          Lvm.X.rd (semXIR I (lookMchgDyn (mchgSortTag false tree) bX pLAddr) s1).M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) at lk1
    change ((L.take jSep).findIdx? (mchgEntryPred false tree H p d) = none →
        Lvm.X.rd (semXIR I (lookMchgDyn (mchgSortTag false tree) bX pLAddr) s1).M rFd = 0) at lk2
    change (∀ x, regs ≤ x → Lvm.X.rd (semXIR I (lookMchgDyn (mchgSortTag false tree) bX pLAddr) s1).M x = Lvm.X.rd s1.M x) at lk3
    change Inv (semXIR I (lookMchgDyn (mchgSortTag false tree) bX pLAddr) s1).M at lk4
    generalize semXIR I (lookMchgDyn (mchgSortTag false tree) bX pLAddr) s1 = s2 at hsOut lk1 lk2 lk3 lk4 hQ2
    have hs2 := lk4.1; simp only [regs] at hs2
    rw [semXIR_ite] at hsOut
    cases hk : (L.take jSep).findIdx? (mchgEntryPred false tree H p d) with
    | none =>
      rw [lk2 hk, ite_eq_left rfl] at hsOut
      rw [mchgFindEntry_none hk, Option.map_none]
      rw [semXIR_blk_nil] at hsOut
      rw [hsOut]
      refine ⟨0, Nat.two_pow_pos 64, hQ2, fun t => ?_⟩
      rw [crCpW_zero, crLeafW_none]
    | some k =>
      obtain ⟨_, b, hb, hlo, hfd, hxb⟩ := lk1 k hk
      obtain ⟨hkL, _, hpre, hpr⟩ := mchgFindEntry_some hjSep hk
      rw [hfd, ite_eq_right (by decide), semXIR_seq] at hsOut
      rw [hpre, Option.map_some]
      have hxl := hD.posE_lt hkL
      have hsm := hD.small
      have hq := hD.hq _ (List.getElem_mem hkL)
      obtain ⟨g1, g2⟩ := cr_get_sem hbX hbX2 hpL I s2 lk4 (b := b) (x := posE4 pL L k) (by omega)
        (by omega) hlo (by rw [lk3 _ (by simp only [regs] at hbX ⊢; omega), hXs1 b hb, hxb])
      have hM3 := inv_sem I (cr_wf_get (bX := bX)) lk4
      generalize semXIR I (crGet bX) s2 = s3 at hsOut g1 g2 hM3
      have hs3 := hM3.1; simp only [regs] at hs3
      rw [hsOut]
      have hmeta : mchgMeta L[k].1 = some (false, tree, H, p, mchgBytes tree H) := by
        simp only [mchgEntryPred, decide_eq_true_eq] at hpr; exact hpr.1
      have hsz : L[k].1.size = mchgLeafPad tree + mchgLeafBytes tree + 5 :=
        ((mchgMeta_bounds hmeta).2.2.2.2.2.2 rfl).2
      obtain ⟨m, hm⟩ : ∃ m, mchgLeafPad tree = 8 * m := by
        unfold mchgLeafPad; split
        · exact ⟨3, rfl⟩
        · exact ⟨13, rfl⟩
      have hm8 : mchgLeafPad tree / 8 = m := by omega
      have hle : mchgLeafPad tree ≤ L[k].1.size := by omega
      have hqe : Lvm.X.rd (semXIR I (.blk (leafPadPs tree)) s3).M crQe =
          toWord (L[k].1.size - mchgLeafPad tree) := by
        simp only [leafPadPs, semXIR, runPrims, List.foldl, Prim.run, rd_set, size_set]
        simp only [crQe, crK, crX, crQn] at hs3 g2 ⊢
        simp only [show (134 : ℕ) < s3.M.size by omega, show (133 : ℕ) < s3.M.size by omega,
          show (121 : ℕ) < s3.M.size by omega, and_true, and_self, ↓reduceIte,
          show ((121 : ℕ) = 134) = False by decide, show ((133 : ℕ) = 134) = False by decide,
          false_and, if_false, g2, cr_tp_len hD hkL, or_self_eval]
        have htl : I.getD (posE4 pL L k) 0 = toWord L[k].1.size := cr_tp_len hD hkL
        rw [htl]; exact sub_toWord hq hle
      have hxe : Lvm.X.rd (semXIR I (.blk (leafPadPs tree)) s3).M crX =
          toWord (posE4 pL L k) + toWord m := by
        simp only [leafPadPs, semXIR, runPrims, List.foldl, Prim.run, rd_set, size_set]
        simp only [crQe, crK, crX, crQn] at hs3 g1 ⊢
        simp only [show (134 : ℕ) < s3.M.size by omega, show (133 : ℕ) < s3.M.size by omega,
          show (121 : ℕ) < s3.M.size by omega, and_true, and_self, ↓reduceIte,
          show ((134 : ℕ) = 121) = False by decide, show ((133 : ℕ) = 121) = False by decide,
          false_and, if_false, g1, hm8]
        rfl
      refine ⟨L[k].1.size - mchgLeafPad tree, by omega, hqe, fun t => ?_⟩
      rw [hxe, hm, crCpW_shift _ _ _ _ _ (hm ▸ hle), cr_cpW_entry hD hkL]
      simp only [crLeafW, Option.getD_some]
      rw [cr_pk_drop8, Nat.add_comm]
  · rw [hOk, ite_eq_left rfl] at hsOut
    rw [hc, Option.bind_none, Option.map_none]
    rw [semXIR_blk_nil] at hsOut
    rw [hsOut]
    refine ⟨0, Nat.two_pow_pos 64, hQ0, fun t => ?_⟩
    rw [crCpW_zero, crLeafW_none]

/-- Descend `n` MCHG internal steps from depth `H - n` down to `H` (`n ≤ H`). -/
def followPathMchg (tree H : ℕ) (Lc : Log) : ℕ → ℕ → Digest → Option Digest
  | 0, _, t => some t
  | n + 1, p, t => (readStepMchg tree (H - (n + 1)) H Lc p t).bind (followPathMchg tree H Lc n p)

/-- Machine MCHG path walk descending `n` steps from depth `H - n` down to `H`. -/
def walkPathMchgDyn (tree H bX pLAddr : ℕ) : ℕ → XIR
  | 0 => .blk []
  | n + 1 =>
    .seq (.blk [.const crHc (toWord (n + 1))])
      (.seq (readNodeMchgDyn tree (H - (n + 1)) H bX pLAddr) (walkPathMchgDyn tree H bX pLAddr n))

theorem wf_walkPathMchgDyn (tree H bX pLAddr n : ℕ) : WF (walkPathMchgDyn tree H bX pLAddr n) := by
  induction n with
  | zero => simp [walkPathMchgDyn, WF]
  | succ n ih => simp +decide [walkPathMchgDyn, WF, Prim.dst, crHc, wf_readNodeMchgDyn, ih]

theorem nw_walkPathMchgDyn_counter (tree H bX pLAddr n : ℕ) :
    ¬ Writes (walkPathMchgDyn tree H bX pLAddr n) crCp := by
  induction n with
  | zero => simp [walkPathMchgDyn, Writes]
  | succ n ih =>
    have hn := nw_readNodeMchgDyn tree (H - (n + 1)) H bX pLAddr (.inr (.inr (.inr (.inl rfl))))
    simp only [walkPathMchgDyn, Writes, not_or]
    exact ⟨by simp +decide [Prim.dst, crHc, crCp], hn, ih⟩

theorem noLoop_walkPathMchgDyn (tree H bX pLAddr n : ℕ) : NoLoopT (walkPathMchgDyn tree H bX pLAddr n) := by
  induction n with
  | zero => simp [walkPathMchgDyn, NoLoopT]
  | succ n ih => simp [walkPathMchgDyn, NoLoopT, noLoop_readNodeMchgDyn, ih]

theorem outs_walkPathMchgDyn (tree H bX pLAddr n t : ℕ) : outs (walkPathMchgDyn tree H bX pLAddr n) t = 0 := by
  induction n with
  | zero => simp [walkPathMchgDyn, outs]
  | succ n ih => simp [walkPathMchgDyn, outs, outs_readNodeMchgDyn, ih]

theorem hasOut_walkPathMchgDyn (tree H bX pLAddr n : ℕ) : hasOut (walkPathMchgDyn tree H bX pLAddr n) = false := by
  induction n with
  | zero => simp [walkPathMchgDyn, hasOut]
  | succ n ih => simp [walkPathMchgDyn, hasOut, hasOut_readNodeMchgDyn, ih]

def walkMchgSize (tree H : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 3 + readNodeMchgSize tree (H - (n + 1)) + walkMchgSize tree H n

def walkMchgCost (tree H : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 3 + readNodeMchgCost tree (H - (n + 1)) + walkMchgCost tree H n

theorem size_walkPathMchgDyn (tree H bX pLAddr n : ℕ) :
    sizeIR (walkPathMchgDyn tree H bX pLAddr n) = walkMchgSize tree H n := by
  induction n with
  | zero => simp [walkPathMchgDyn, walkMchgSize, sizeIR, blkSteps]
  | succ n ih =>
    simp only [walkPathMchgDyn, walkMchgSize, sizeIR, size_readNodeMchgDyn, ih, blkSteps,
      List.length_cons, List.length_nil]
    norm_num; omega

theorem cost_walkPathMchgDyn (tree H bX pLAddr n t : ℕ) :
    cost (walkPathMchgDyn tree H bX pLAddr n) t = walkMchgCost tree H n := by
  induction n with
  | zero => simp [walkPathMchgDyn, walkMchgCost, cost, blkSteps]
  | succ n ih =>
    simp only [walkPathMchgDyn, walkMchgCost, cost, cost_readNodeMchgDyn, ih, blkSteps,
      List.length_cons, List.length_nil]
    norm_num; omega

theorem walkPathMchgDyn_sem {bX pL pLAddr : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    {tree H jSep p : ℕ} (ht : tree < 3) (hH : H = mchgTreeHt tree)
    (hjSep : jSep < L.length) (hp : p < 2 ^ H) :
    ∀ (n : ℕ), n ≤ H → ∀ (target : Option Digest) (s : St),
      Inv s.M → Lvm.X.rd s.M pLAddr = toWord pL →
      Lvm.X.rd s.M crSep = toWord (posE4 pL L jSep) →
      (∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) → Lvm.X.rd s.M crP = toWord p →
      ReadWalk target s.M →
      let after := semXIR (crTape c π L) (walkPathMchgDyn tree H bX pLAddr n) s
      Inv after.M ∧ ReadWalk (target.bind (followPathMchg tree H (L.take jSep) n p)) after.M ∧
      (∀ x, regs ≤ x → Lvm.X.rd after.M x = Lvm.X.rd s.M x) ∧
      Lvm.X.rd after.M crP = Lvm.X.rd s.M crP ∧
      Lvm.X.rd after.M crWA = Lvm.X.rd s.M crWA ∧
      Lvm.X.rd after.M crSep = Lvm.X.rd s.M crSep := by
  intro n
  induction n with
  | zero =>
    intro _ target s inv hPL hSep indexed hp0 state
    simpa [walkPathMchgDyn, followPathMchg, semXIR, runPrims] using
      (show Inv s.M ∧ ReadWalk target s.M ∧ (∀ x, regs ≤ x → Lvm.X.rd s.M x = Lvm.X.rd s.M x) ∧
        Lvm.X.rd s.M crP = Lvm.X.rd s.M crP ∧ Lvm.X.rd s.M crWA = Lvm.X.rd s.M crWA ∧
        Lvm.X.rd s.M crSep = Lvm.X.rd s.M crSep from
        ⟨inv, state, fun _ _ => rfl, rfl, rfl, rfl⟩)
  | succ n ih =>
    intro hn target s inv hPL hSep indexed hp0 state
    let I := crTape c π L
    let d := H - (n + 1)
    have hd : d < H := by omega
    have hHd : H - d = n + 1 := by omega
    let setHeight : XIR := .blk [.const crHc (toWord (n + 1))]
    let head := semXIR I setHeight s
    let mid := semXIR I (readNodeMchgDyn tree d H bX pLAddr) head
    have wfHeight : WF setHeight := by simp +decide [setHeight, WF, Prim.dst, crHc]
    have invHead : Inv head.M := inv_sem I wfHeight inv
    have keeps (r : ℕ) (ne : crHc ≠ r) : Lvm.X.rd head.M r = Lvm.X.rd s.M r := rd_set_ne ne
    have hHead : Lvm.X.rd head.M crHc = toWord (H - d) := by
      have size := inv.1
      rw [hHd]
      exact rd_set_self (by change 119 < s.M.size; change 256 ≤ s.M.size at size; omega)
    have stateHead : ReadWalk target head.M := by
      unfold ReadWalk at state ⊢
      rwa [keeps crOk (by decide), keeps rQ0 (by decide), keeps rQ1 (by decide),
        keeps rQ2 (by decide), keeps rQ3 (by decide)]
    have dataHead : ∀ a < L.length, Lvm.X.rd head.M (bX + a) = Xi a := fun a ha => by
      rw [keeps _ (by change 119 ≠ bX + a; change 256 ≤ bX at hbX; omega), indexed _ ha]
    have plHead : Lvm.X.rd head.M pLAddr = toWord pL := by
      rw [keeps _ (by change 119 ≠ pLAddr; change 256 ≤ pLAddr at hpR; omega), hPL]
    have sepHead : Lvm.X.rd head.M crSep = toWord (posE4 pL L jSep) :=
      (keeps _ (by decide)).trans hSep
    have proofHead := readNodeMchgDyn_walk hbX hbX2 hpL hpR hp64 hD hX ht hH hd hjSep hp
      head invHead plHead sepHead dataHead ((keeps _ (by decide)).trans hp0) hHead stateHead
    have invMid : Inv mid.M := inv_sem I (wf_readNodeMchgDyn ..) invHead
    have keepHeap (r : ℕ) (hr : regs ≤ r) : Lvm.X.rd mid.M r = Lvm.X.rd s.M r := by
      rw [hframeK I _ head (loK_readNodeMchgDyn ..) r hr]
      exact keeps _ (by change 119 ≠ r; change 256 ≤ r at hr; omega)
    have keepRegs (r : ℕ) (hr : r = crP ∨ r = crWA ∨ r = crSep) : Lvm.X.rd mid.M r = Lvm.X.rd s.M r := by
      rw [frame I _ head (wf_readNodeMchgDyn ..) invHead _ (by rcases hr with rfl | rfl | rfl <;> decide)
        (nw_readNodeMchgDyn tree d H bX pLAddr (by rcases hr with rfl | rfl | rfl <;> simp))]
      exact keeps r (by rcases hr with rfl | rfl | rfl <;> decide)
    obtain ⟨valid, found, heap, regP, regWA, regSep⟩ := ih (by omega) _ mid invMid
      ((keepHeap pLAddr hpR).trans hPL) ((keepRegs _ (.inr (.inr rfl))).trans hSep)
      (fun j hj => (keepHeap _ (by omega)).trans (indexed _ hj))
      ((keepRegs _ (.inl rfl)).trans hp0) proofHead
    simp only [walkPathMchgDyn, semXIR_seq]
    refine ⟨valid, ?_, fun x hx => (heap x hx).trans (keepHeap x hx),
      regP.trans (keepRegs _ (.inl rfl)), regWA.trans (keepRegs _ (.inr (.inl rfl))),
      regSep.trans (keepRegs _ (.inr (.inr rfl)))⟩
    have hbind : target.bind (followPathMchg tree H (L.take jSep) (n + 1) p) =
        (target.bind (readStepMchg tree d H (L.take jSep) p)).bind (followPathMchg tree H (L.take jSep) n p) := by
      rw [Option.bind_assoc]; rfl
    rw [hbind]; exact found

/-! ### Exact zero-`Nodup` correspondence between `followPathMchg` and `canonEntry` -/

/-- Canonical target digest arriving at depth `k ≤ H` along path `p` from `root`. -/
def canonTarget (Lc : Log) (tree H : ℕ) (root : Digest) (p : ℕ) : ℕ → Option Digest
  | 0 => some root
  | d + 1 =>
    (canonEntry Lc tree root d (p / 2 ^ (H - d))).map fun ep =>
      childMchg (mchgBytes tree (d + 1)) ep.1 (p / 2 ^ (H - 1 - d) % 2)

private theorem mchgEntryPred_iff_canon_root (tree : ℕ) (root : Digest) (e : ByteArray × Digest) :
    mchgEntryPred true tree 0 0 root e =
      decide (e.2 = root ∧ mchgMeta e.1 = some (true, tree, 0, 0, 32)) := by
  have hb0 : mchgBytes tree 0 = 32 := by unfold mchgBytes; rfl
  simp only [mchgEntryPred, hb0, trimMchg_32, decide_eq_decide]
  exact and_comm

private theorem mchgEntryPred_iff_canon_step {tree d H j : ℕ} (ht : tree < 3) (hH : H = mchgTreeHt tree)
    (hd : d + 1 ≤ H) (t : Digest) (e : ByteArray × Digest) :
    mchgEntryPred (decide (d + 1 < H)) tree (d + 1) j t e =
      ((match mchgMeta e.1 with
        | some (_, t', d', j', _) => decide (t' = tree ∧ d' = d + 1 ∧ j' = j)
        | none => false) &&
        decide (trimMchg (mchgBytes tree (d + 1)) e.2 = t)) := by
  unfold mchgEntryPred
  cases hm : mchgMeta e.1 with
  | none => simp
  | some v =>
    rcases v with ⟨isInt', t', d', j', bw'⟩
    have hb := mchgMeta_bounds hm
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, rfl, rfl, rfl, _⟩, htr⟩
      exact ⟨⟨rfl, rfl, rfl⟩, htr⟩
    · rintro ⟨⟨rfl, rfl, rfl⟩, htr⟩
      have hbwEq : bw' = mchgBytes t' (d + 1) := hb.2.2.2.1
      have hIntEq : isInt' = decide (d + 1 < H) := by
        rw [hH]
        cases isInt'
        · have : ¬ (d + 1 < mchgTreeHt t') := by intro hlt; exact Bool.noConfusion (hb.2.2.2.2.1.mpr hlt)
          simp [this]
        · have : d + 1 < mchgTreeHt t' := hb.2.2.2.2.1.mp rfl
          simp [this]
      exact ⟨⟨hIntEq, rfl, rfl, rfl, hbwEq⟩, htr⟩

theorem canonTarget_bind_find {tree H : ℕ} (ht : tree < 3) (hH : H = mchgTreeHt tree) (hHpos : 0 < H)
    (Lc : Log) (root : Digest) {p : ℕ} (hp : p < 2 ^ H) {k : ℕ} (hk : k ≤ H) :
    (canonTarget Lc tree H root p k).bind
        (mchgFindEntry Lc (decide (k < H)) tree k (p / 2 ^ (H - k))) =
      canonEntry Lc tree root k (p / 2 ^ (H - k)) := by
  cases k with
  | zero =>
    have hdiv : p / 2 ^ H = 0 := Nat.div_eq_of_lt hp
    simp only [canonTarget, Option.bind_some, Nat.sub_zero, hdiv, hHpos, decide_true,
      mchgFindEntry, canonEntry, ↓reduceIte]
    exact congrArg (fun f => Lc.find? f) (funext fun e => mchgEntryPred_iff_canon_root tree root e)
  | succ d =>
    have hdiv2 : p / 2 ^ (H - (d + 1)) / 2 = p / 2 ^ (H - d) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (H - (d + 1)).succ = H - d by omega]
    have hmod2 : p / 2 ^ (H - (d + 1)) % 2 = p / 2 ^ (H - 1 - d) % 2 := by
      rw [show H - (d + 1) = H - 1 - d by omega]
    simp only [canonTarget, canonEntry, hdiv2, hmod2, mchgFindEntry]
    cases canonEntry Lc tree root d (p / 2 ^ (H - d)) with
    | none => rfl
    | some ep =>
      simp only [Option.map_some, Option.bind_some]
      exact congrArg (fun f => Lc.find? f) (funext fun e => mchgEntryPred_iff_canon_step ht hH hk _ e)

theorem canonTarget_followPathMchg {tree H : ℕ} (ht : tree < 3) (hH : H = mchgTreeHt tree) (hHpos : 0 < H)
    (Lc : Log) (root : Digest) {p : ℕ} (hp : p < 2 ^ H) :
    ∀ (n : ℕ), n ≤ H →
      (canonTarget Lc tree H root p (H - n)).bind (followPathMchg tree H Lc n p) =
        canonTarget Lc tree H root p H := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [followPathMchg]
  | succ n ih =>
    intro hn
    have hdlt : H - (n + 1) < H := by omega
    have hstep : (canonTarget Lc tree H root p (H - (n + 1))).bind (readStepMchg tree (H - (n + 1)) H Lc p) =
        canonTarget Lc tree H root p (H - n) := by
      have hsub : H - n = (H - (n + 1)) + 1 := by omega
      rw [hsub]
      unfold readStepMchg
      change (canonTarget Lc tree H root p (H - (n + 1))).bind
          (fun t => (mchgFindEntry Lc true tree (H - (n + 1)) (p / 2 ^ (H - (H - (n + 1)))) t).map fun e =>
            childMchg (mchgBytes tree (H - (n + 1) + 1)) e.1 (p / 2 ^ (H - 1 - (H - (n + 1))) % 2)) =
        (canonEntry Lc tree root (H - (n + 1)) (p / 2 ^ (H - (H - (n + 1))))).map fun ep =>
          childMchg (mchgBytes tree (H - (n + 1) + 1)) ep.1 (p / 2 ^ (H - 1 - (H - (n + 1))) % 2)
      have hf := canonTarget_bind_find ht hH hHpos Lc root hp (k := H - (n + 1)) hdlt.le
      simp only [hdlt, decide_true] at hf
      rw [← hf]
      cases canonTarget Lc tree H root p (H - (n + 1)) with
      | none => rfl
      | some t => rfl
    have hbind : (canonTarget Lc tree H root p (H - (n + 1))).bind (followPathMchg tree H Lc (n + 1) p) =
        ((canonTarget Lc tree H root p (H - (n + 1))).bind (readStepMchg tree (H - (n + 1)) H Lc p)).bind
          (followPathMchg tree H Lc n p) := by
      rw [Option.bind_assoc]; rfl
    rw [hbind, hstep, ih (by omega)]

theorem followPathMchg_leaf_eq_canonEntry {tree H : ℕ} (ht : tree < 3) (hH : H = mchgTreeHt tree) (hHpos : 0 < H)
    (Lc : Log) (root : Digest) {p : ℕ} (hp : p < 2 ^ H) :
    (followPathMchg tree H Lc H p root).bind (mchgFindEntry Lc false tree H p) =
      canonEntry Lc tree root H p := by
  have h1 := canonTarget_followPathMchg ht hH hHpos Lc root hp H le_rfl
  simp only [Nat.sub_self, canonTarget, Option.bind_some] at h1
  rw [h1]
  have h2 := canonTarget_bind_find ht hH hHpos Lc root hp (k := H) le_rfl
  rw [Nat.sub_self, Nat.pow_zero, Nat.div_one, show decide (H < H) = false by simp] at h2
  exact h2

/-! ### Commit-freeze `sep` locator (`findSepIR`) and full MCHG column reader (`projectedReadMIRMchgDyn`) -/

/-- Load `a_sep` (4 words at heap address `sepAddr`), locate it in the tag-4 FS section, and store its
tape position `posE4 pL L jSep` into `crSep`. -/
def findSepIR (sepAddr bX pLAddr : ℕ) : XIR :=
  .seq (.blk [.const crTA (toWord sepAddr)])
    (.seq crLd4M (.seq (lookSepDyn bX pLAddr) (.blk [.op .or crSep rX rX])))

theorem wf_findSepIR (sepAddr bX pLAddr : ℕ) : WF (findSepIR sepAddr bX pLAddr) := by
  refine ⟨by simp +decide [WF, Prim.dst, crTA], crM_wf_ld4, wf_lookSepDyn bX pLAddr,
    by simp +decide [WF, Prim.dst, crSep]⟩

theorem loK_findSepIR (sepAddr bX pLAddr : ℕ) : LoK (findSepIR sepAddr bX pLAddr) := by
  refine ⟨by simp +decide [LoK, Prim.dst, regs, crTA], lo_to_loK crM_lo_ld4, loK_lookSepDyn bX pLAddr,
    by simp +decide [LoK, Prim.dst, regs, crSep]⟩

theorem noLoop_findSepIR (sepAddr bX pLAddr : ℕ) : NoLoopT (findSepIR sepAddr bX pLAddr) := by
  simp [findSepIR, crLd4M, NoLoopT, noLoopT_lookSepDyn]

theorem outs_findSepIR (sepAddr bX pLAddr t : ℕ) : outs (findSepIR sepAddr bX pLAddr) t = 0 := by
  simp [findSepIR, crLd4M, outs, outs_lookSepDyn]

theorem hasOut_findSepIR (sepAddr bX pLAddr : ℕ) : hasOut (findSepIR sepAddr bX pLAddr) = false := by
  simp [findSepIR, crLd4M, hasOut, hasOut_lookSepDyn]

theorem size_findSepIR (sepAddr bX pLAddr : ℕ) :
    sizeIR (findSepIR sepAddr bX pLAddr) = lookSepDynSize + 18 := by
  simp only [findSepIR, crLd4M, sizeIR, sizeIR_lookSepDyn, blkSteps, List.length_cons, List.length_nil]
  norm_num; omega

theorem cost_findSepIR (sepAddr bX pLAddr t : ℕ) :
    cost (findSepIR sepAddr bX pLAddr) t = lookSepDynCost + 18 := by
  simp only [findSepIR, crLd4M, cost, cost_lookSepDyn, blkSteps, List.length_cons, List.length_nil]
  norm_num; omega

theorem findSepIR_sem {sepAddr bX pL pLAddr : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hSepR : regs ≤ sepAddr) (hSep64 : sepAddr + 3 < 2 ^ 64)
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a)
    {aSep : Digest} {jSep : ℕ}
    (hSepW : ∀ m < 4, Lvm.X.rd s.M (sepAddr + m) = (packBytes aSep.toList).getD m 0)
    (hIdx : L.findIdx? (fun e => decide (qTag e.1 = 3 ∧ e.2 = aSep)) = some jSep) :
    Lvm.X.rd (semXIR (crTape c π L) (findSepIR sepAddr bX pLAddr) s).M crSep = toWord (posE4 pL L jSep) ∧
    (∀ y, regs ≤ y → Lvm.X.rd (semXIR (crTape c π L) (findSepIR sepAddr bX pLAddr) s).M y = Lvm.X.rd s.M y) ∧
    Inv (semXIR (crTape c π L) (findSepIR sepAddr bX pLAddr) s).M := by
  set I := crTape c π L
  have hs := hM.1; simp only [regs] at hs
  have hH_all : ∀ y, regs ≤ y → Lvm.X.rd (semXIR I (findSepIR sepAddr bX pLAddr) s).M y = Lvm.X.rd s.M y :=
    fun y hy => hframeK I (findSepIR sepAddr bX pLAddr) s (loK_findSepIR sepAddr bX pLAddr) y hy
  have hM_all : Inv (semXIR I (findSepIR sepAddr bX pLAddr) s).M := inv_sem I (wf_findSepIR sepAddr bX pLAddr) hM
  refine ⟨?_, hH_all, hM_all⟩
  rw [findSepIR, semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const crTA (toWord sepAddr)]) (by simp +decide [WF, Prim.dst, crTA]) hM
  have hTA0 : Lvm.X.rd (semXIR I (.blk [.const crTA (toWord sepAddr)]) s).M crTA = toWord sepAddr :=
    rd_set_self (by unfold crTA; omega)
  have hH0 : ∀ y, regs ≤ y → Lvm.X.rd (semXIR I (.blk [.const crTA (toWord sepAddr)]) s).M y = Lvm.X.rd s.M y :=
    fun y hy => rd_set_ne (by simp only [crTA, regs] at hy ⊢; omega)
  generalize semXIR I (.blk [.const crTA (toWord sepAddr)]) s = s0 at hM0 hTA0 hH0
  rw [semXIR_seq]
  have hQ1 : [Lvm.X.rd (semXIR I crLd4M s0).M rQ0, Lvm.X.rd (semXIR I crLd4M s0).M rQ1,
      Lvm.X.rd (semXIR I crLd4M s0).M rQ2, Lvm.X.rd (semXIR I crLd4M s0).M rQ3] = packBytes aSep.toList := by
    rw [crM_ld4_sem I s0 hM0 hSepR hSep64 hTA0,
      hH0 _ (by simp only [regs] at hSepR ⊢; omega),
      hH0 _ (by simp only [regs] at hSepR ⊢; omega),
      hH0 _ (by simp only [regs] at hSepR ⊢; omega),
      hH0 _ (by simp only [regs] at hSepR ⊢; omega),
      show Lvm.X.rd s.M sepAddr = (packBytes aSep.toList).getD 0 0 from by simpa using hSepW 0 (by decide),
      hSepW 1 (by decide), hSepW 2 (by decide), hSepW 3 (by decide)]
    exact (cr_pk_digest_eq4 aSep).symm
  have hM1 := inv_sem I crM_wf_ld4 hM0
  have hH1 : ∀ y, regs ≤ y → Lvm.X.rd (semXIR I crLd4M s0).M y = Lvm.X.rd s.M y :=
    fun y hy => (hframe I crLd4M s0 crM_lo_ld4 y hy).trans (hH0 y hy)
  generalize semXIR I crLd4M s0 = s1 at hQ1 hM1 hH1
  rw [semXIR_seq]
  obtain ⟨lk1, _, _, lk4, _⟩ := lookSepDyn_spec hbX hbX2 hpL hpR hp64 hD hX s1 hM1
    ((hH1 pLAddr hpR).trans hPL) (fun a ha => (hH1 _ (by simp only [regs] at hbX ⊢; omega)).trans (hXs a ha)) aSep hQ1
  obtain ⟨_, _, _, _, hrX, _⟩ := lk1 jSep hIdx
  generalize semXIR I (lookSepDyn bX pLAddr) s1 = s2 at lk4 hrX
  have hs2 := lk4.1; simp only [regs] at hs2
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run,
    rd_set_self (show crSep < s2.M.size by unfold crSep; omega),
    hrX, or_self_eval]

def projectedPosMchgDyn (tree H bX pLAddr capW z occ : ℕ) : XIR :=
  .seq (.seq (.blk (crCapGPs capW H)) crLd4M)
    (.seq (.blk [.const crOk 1])
      (.seq (walkPathMchgDyn tree H bX pLAddr H)
        (.seq (readLeafMchgDyn tree H bX pLAddr)
          (.seq (crCopyG z occ) (.blk [.op .add crP crP cOne])))))

def projectedReadMchg (tree H : ℕ) (Lc : Log) (cap : List Digest) (p : ℕ) : Option (List UInt8) :=
  (cap[p / 2 ^ H]?).bind fun v =>
    ((followPathMchg tree H Lc H p v).bind (mchgFindEntry Lc false tree H p)).map fun e =>
      (xQb e.1).drop (mchgLeafPad tree)

/-- Dynamic-`pL` MCHG-Merkle column reader with commit-freeze `findSepIR` prologue and RAM cap. -/
def projectedReadMIRMchgDyn (tree sepAddr bX pLAddr capW wB nPos H z occ : ℕ) : XIR :=
  .seq (findSepIR sepAddr bX pLAddr)
    (.seq (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)])
      (.loopK crCp crNp (toWord nPos) (projectedPosMchgDyn tree H bX pLAddr capW z occ)))

def projectedRowMchg (tree H z occ : ℕ) (Lc : Log) (cap : List Digest) (p : ℕ) : List BF64 :=
  List.replicate z 0 ++ xRowOf decLE occ ((projectedReadMchg tree H Lc cap (p % 2 ^ H)).getD [])

theorem projectedRowMchg_word {tree H z occ : ℕ} (Lc : Log) (cap : List Digest) {p : ℕ}
    (hp : p < 2 ^ H) {t : ℕ} (ht' : t < z + occ) :
    wK (crGRowW z (projectedReadMchg tree H Lc cap p) t) = (projectedRowMchg tree H z occ Lc cap p).getD t 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [projectedRowMchg, xRowOf] using ht')]
  simp only [projectedRowMchg, Nat.mod_eq_of_lt hp, xRowOf, crGRowW]
  rw [List.getElem_append]
  split_ifs with h1 h2 h2
  · simp; rfl
  · simp only [List.length_replicate] at h2; omega
  · simp only [List.length_replicate] at h2; omega
  · simp [wK_crLeafW]

/-- Exact zero-`Nodup` identity between the machine row `projectedRowMchg` and the canonical committed
word `wordOfMchg S Lc tree ⟨H, z + occ, 0, cap⟩`. -/
theorem projectedRowMchg_eq_wordOfMchg (S : Scheme) {tree H z occ : ℕ}
    (ht : tree < 3) (hH : H = mchgTreeHt tree) (hHpos : 0 < H)
    (hdec : ∀ b : List UInt8, S.decK (b.take 8) = decLE (b.take 8))
    (hO : S.occ H (z + occ) = occ) (Lc : Log) (cap : List Digest) (p : ℕ) :
    projectedRowMchg tree H z occ Lc cap p = wordOfMchg S Lc tree ⟨H, z + occ, 0, cap⟩ p := by
  have hp : p % 2 ^ H < 2 ^ H := Nat.mod_lt p (Nat.two_pow_pos H)
  have hdiv : p % 2 ^ H / 2 ^ H = 0 := Nat.div_eq_of_lt hp
  have hread : projectedReadMchg tree H Lc cap (p % 2 ^ H) =
      leafBytesMchg Lc tree ⟨H, z + occ, 0, cap⟩ p := by
    simp only [projectedReadMchg, leafBytesMchg, hdiv]
    congr 1; funext v
    rw [followPathMchg_leaf_eq_canonEntry ht hH hHpos Lc v hp]
    rfl
  rw [projectedRowMchg, wordOfMchg, Scheme.padRow, hread]
  show List.replicate z 0 ++ xRowOf decLE occ _ = padRowOf S.decK (z + occ) (S.occ H (z + occ)) _
  rw [hO, padRowOf, Nat.min_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]
  congr 1
  unfold xRowOf rowOf
  refine List.map_congr_left fun i _ => (hdec _).symm

section PosMchg
variable {tree H nPos z occ : ℕ}
variable {c : Digest} {π : Proof} {L : Log} {bX pL pLAddr : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
variable (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
include hbX hbX2 hpL hpR hp64

theorem projectedPosMchgDyn_sem (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (ht : tree < 3) (hH : H = mchgTreeHt tree) {jSep : ℕ} (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hSep : Lvm.X.rd s.M crSep = toWord (posE4 pL L jSep))
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) {capW : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ H < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos ≤ 2 ^ H) (ho : occ < 2 ^ 60)
    (hcR : regs ≤ capW)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      Lvm.X.rd s.M (capW + 4 * e + m) = (packBytes cap[e].toList).getD m 0)
    {p a : ℕ} (hp : p < nPos) (hP : Lvm.X.rd s.M crP = toWord p) (hA : Lvm.X.rd s.M crWA = toWord a)
    (ha : regs ≤ a) (ha2 : a + (z + occ) + 2 < 2 ^ 64) (hsz : a + (z + occ) ≤ s.M.size) :
    (∀ t < z + occ, Lvm.X.rd (semXIR (crTape c π L) (projectedPosMchgDyn tree H bX pLAddr capW z occ) s).M (a + t) =
      crGRowW z (projectedReadMchg tree H (L.take jSep) cap p) t) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z + occ) ≤ y) →
      Lvm.X.rd (semXIR (crTape c π L) (projectedPosMchgDyn tree H bX pLAddr capW z occ) s).M y = Lvm.X.rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedPosMchgDyn tree H bX pLAddr capW z occ) s).M ∧
    Lvm.X.rd (semXIR (crTape c π L) (projectedPosMchgDyn tree H bX pLAddr capW z occ) s).M crWA = toWord (a + (z + occ)) ∧
    Lvm.X.rd (semXIR (crTape c π L) (projectedPosMchgDyn tree H bX pLAddr capW z occ) s).M crP = toWord (p + 1) ∧
    Lvm.X.rd (semXIR (crTape c π L) (projectedPosMchgDyn tree H bX pLAddr capW z occ) s).M crSep = toWord (posE4 pL L jSep) := by
  set I := crTape c π L
  have hHle : H ≤ 26 := by rw [hH]; rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
  have h2H : 2 ^ H ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hHle
  have hpc : p / 2 ^ H < cap.length := hcl p hp
  have hs := hM.1; simp only [regs] at hs
  have wf1 : WF (.seq (.blk (crCapGPs capW H)) crLd4M) := ⟨by simp +decide only [crCapGPs, WF,
    Prim.dst, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], crM_wf_ld4⟩
  have lo1 : Lo (.seq (.blk (crCapGPs capW H)) crLd4M) := ⟨by simp +decide only [crCapGPs, Lo,
    Prim.dst, regs, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], crM_lo_ld4⟩
  have q1 := crG_capLdM_sem I s hM (by omega : H < 64) hcw hcR hcap (by omega) hpc hP
  have hH1 := hframe I _ s lo1
  have f1 : ∀ r, r = crP ∨ r = crWA ∨ r = crSep →
      Lvm.X.rd (semXIR I (.seq (.blk (crCapGPs capW H)) crLd4M) s).M r = Lvm.X.rd s.M r :=
    fun r hr => frame I _ s wf1 hM r (by rcases hr with rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl <;>
        simp +decide only [crCapGPs, crLd4M, Writes, Prim.dst, crK, crB, crTA, rQ0, rQ1, rQ2, rQ3,
          crP, crWA, crSep, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
  have hM1 := inv_sem I wf1 hM
  have hsz1 := size_sem I (.seq (.blk (crCapGPs capW H)) crLd4M) s
  rw [projectedPosMchgDyn, semXIR_seq]
  generalize semXIR I (.seq (.blk (crCapGPs capW H)) crLd4M) s = s1 at q1 hH1 f1 hM1 hsz1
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
  have hW2 : ReadWalk (some cap[p / 2 ^ H]) s2.M := by
    refine .inl ⟨o2, cap[p / 2 ^ H], ?_, rfl⟩
    rw [r2 rQ0 (by decide), r2 rQ1 (by decide), r2 rQ2 (by decide), r2 rQ3 (by decide)]
    exact q1
  have hH2 : ∀ y, regs ≤ y → Lvm.X.rd s2.M y = Lvm.X.rd s.M y := fun y hy => by
    rw [r2 y (by simp only [crOk, regs] at *; omega), hH1 y hy]
  have hP2 : Lvm.X.rd s2.M crP = toWord p := by rw [r2 _ (by decide), f1 _ (.inl rfl), hP]
  have hA2 : Lvm.X.rd s2.M crWA = toWord a := by rw [r2 _ (by decide), f1 _ (.inr (.inl rfl)), hA]
  have hSep2 : Lvm.X.rd s2.M crSep = toWord (posE4 pL L jSep) := by rw [r2 _ (by decide), f1 _ (.inr (.inr rfl)), hSep]
  let target := followPathMchg tree H (L.take jSep) H p cap[p / 2 ^ H]
  obtain ⟨n2, n1, hHeap, hPos, hAddr, hSepW⟩ := walkPathMchgDyn_sem hbX hbX2 hpL hpR hp64 hD hX
    ht hH hjSep (by omega) H le_rfl (some cap[p / 2 ^ H]) s2 hM2
    ((hH2 pLAddr hpR).trans hPL) hSep2
    (fun j hj => by rw [hH2 _ (by omega), hXs j hj]) hP2 hW2
  change ReadWalk target _ at n1
  have hH3 y hy := (hHeap y hy).trans (hH2 y hy)
  have hP3 := hPos.trans hP2
  have hA3 := hAddr.trans hA2
  have hSep3 := hSepW.trans hSep2
  have hsz3 := size_sem I (walkPathMchgDyn tree H bX pLAddr H) s2
  rw [semXIR_seq]
  generalize semXIR I (walkPathMchgDyn tree H bX pLAddr H) s2 = s3 at n1 n2 hH3 hP3 hA3 hSep3 hsz3
  obtain ⟨ql, hql, c1, c2⟩ := readLeafMchgDyn_sem hbX hbX2 hpL hpR hp64 hD hX ht hH hjSep (by omega)
    s3 n2 ((hH3 pLAddr hpR).trans hPL) hSep3
    (fun a' ha' => by rw [hH3 _ (by simp only [regs] at hbX ⊢; omega), hXs a' ha']) hP3 target n1
  have hH4 := hframeK I (readLeafMchgDyn tree H bX pLAddr) s3 (loK_readLeafMchgDyn ..)
  have hP4 : Lvm.X.rd (semXIR I (readLeafMchgDyn tree H bX pLAddr) s3).M crP = toWord p := by
    rw [frame I _ s3 (wf_readLeafMchgDyn ..) n2 crP (by decide) (nw_readLeafMchgDyn _ _ _ _ (.inl rfl)), hP3]
  have hA4 : Lvm.X.rd (semXIR I (readLeafMchgDyn tree H bX pLAddr) s3).M crWA = toWord a := by
    rw [frame I _ s3 (wf_readLeafMchgDyn ..) n2 crWA (by decide) (nw_readLeafMchgDyn _ _ _ _ (.inr (.inl rfl))), hA3]
  have hSep4 : Lvm.X.rd (semXIR I (readLeafMchgDyn tree H bX pLAddr) s3).M crSep = toWord (posE4 pL L jSep) := by
    rw [frame I _ s3 (wf_readLeafMchgDyn ..) n2 crSep (by decide) (nw_readLeafMchgDyn _ _ _ _ (.inr (.inr (.inr rfl)))), hSep3]
  have hM4 := inv_sem I (wf_readLeafMchgDyn tree H bX pLAddr) n2
  have hsz4 := size_sem I (readLeafMchgDyn tree H bX pLAddr) s3
  rw [semXIR_seq]
  generalize semXIR I (readLeafMchgDyn tree H bX pLAddr) s3 = s4 at c1 c2 hH4 hP4 hA4 hSep4 hM4 hsz4
  obtain ⟨k1, k2, k3, k4, k5⟩ := crCopyG_sem I s4 hM4 hql ho ha ha2 (by omega) rfl c1 hA4
  have hSep5 : Lvm.X.rd (semXIR I (crCopyG z occ) s4).M crSep = toWord (posE4 pL L jSep) := by
    have hnw : ¬ Writes (crCopyG z occ) crSep := by
      simp +decide [crCopyG, crZeroG, crZeroBody, crCopyBody, Writes, Prim.dst,
        crK, crV, crWA, crAd, crX, crCw, crNw, cr8, crMk, crB, crSep, cTmp]
    have hwfC : WF (crCopyG z occ) := by
      simp +decide [crCopyG, crZeroG, crZeroBody, crCopyBody, WF, Writes, Prim.dst,
        crK, crV, crWA, crAd, crX, crCw, crNw, cr8, crMk, crB, cTmp]
    rw [frame I _ s4 hwfC hM4 crSep (by decide) hnw, hSep4]
  rw [semXIR_seq]
  generalize semXIR I (crCopyG z occ) s4 = s5 at k1 k2 k3 k4 k5 hSep5
  have hs5 := k3.1; simp only [regs] at hs5
  have hc5 : Lvm.X.rd s5.M cOne = 1 := k3.2 0 (by decide)
  have wf6 : WF (.blk [.op .add crP crP cOne]) := by simp +decide only [WF, Prim.dst, crP]
  have r6 : ∀ r, r ≠ crP → Lvm.X.rd (semXIR I (.blk [.op .add crP crP cOne]) s5).M r = Lvm.X.rd s5.M r :=
    fun r hr => by simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
  refine ⟨fun t ht' => ?_, fun y hy1 hy2 => ?_, inv_sem I wf6 k3, ?_, ?_, ?_⟩
  · rw [r6 _ (by simp only [crP, regs] at *; omega), k1 t ht', crCpRowG, crGRowW]
    split_ifs
    · rfl
    · rw [c2, projectedReadMchg, List.getElem?_eq_getElem hpc]; rfl
  · rw [r6 _ (by simp only [crP, regs] at *; omega), k2 y hy1 hy2, hH4 y hy1, hH3 y hy1]
  · rw [r6 _ (by decide), k4]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [crP]; omega), k5, hP4, hc5, add_one_toWord]
  · rw [r6 _ (by decide), hSep5]

theorem projectedPosMchgDyn_loop (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (ht : tree < 3) (hH : H = mchgTreeHt tree) {jSep : ℕ} (hjSep : jSep < L.length)
    {capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ H < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos ≤ 2 ^ H) (ho : occ < 2 ^ 60)
    (hcR : regs ≤ capW) (hcwB : capW + 4 * cap.length ≤ wB)
    (hpLwB : pLAddr < wB) (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) :
    ∀ (m j : ℕ) (s : St), j + m ≤ nPos → Inv s.M → bX ≤ s.M.size →
      Lvm.X.rd s.M pLAddr = toWord pL →
      Lvm.X.rd s.M crSep = toWord (posE4 pL L jSep) →
      (∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) →
      (∀ e (he : e < cap.length), ∀ m' < 4, Lvm.X.rd s.M (capW + 4 * e + m') = (packBytes cap[e].toList).getD m' 0) →
      Lvm.X.rd s.M crP = toWord j → Lvm.X.rd s.M crWA = toWord (wB + (z + occ) * j) →
      (∀ q, j ≤ q → q < j + m → ∀ t < z + occ,
        Lvm.X.rd (iterL (semXIR (crTape c π L) (projectedPosMchgDyn tree H bX pLAddr capW z occ)) crCp m s).M
          (wB + (z + occ) * q + t) = crGRowW z (projectedReadMchg tree H (L.take jSep) cap q) t) ∧
      (∀ y, regs ≤ y → (y < wB + (z + occ) * j ∨ wB + (z + occ) * (j + m) ≤ y) →
        Lvm.X.rd (iterL (semXIR (crTape c π L) (projectedPosMchgDyn tree H bX pLAddr capW z occ)) crCp m s).M y =
          Lvm.X.rd s.M y) ∧
      Inv (iterL (semXIR (crTape c π L) (projectedPosMchgDyn tree H bX pLAddr capW z occ)) crCp m s).M
  | 0, j, s, _, hM, _, _, _, _, _, _, _ => ⟨fun _ h1 h2 => by omega, fun _ _ _ => rfl, hM⟩
  | m + 1, j, s, hjm, hM, hsz, hPL, hSep, hXs, hcap, hP, hA => by
    set I := crTape c π L
    have e1 : (z + occ) * (j + 1) = (z + occ) * j + (z + occ) := Nat.mul_succ (z + occ) j
    have hmj : (z + occ) * (j + 1) ≤ (z + occ) * nPos := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := projectedPosMchgDyn_sem (z := z) (occ := occ) hbX hbX2 hpL hpR hp64 hD hX
      ht hH hjSep s hM hPL hSep hXs hcl hcw hn ho hcR hcap (p := j) (a := wB + (z + occ) * j) (by omega) hP hA
      (by omega) (by omega) (by omega)
    have hM' : Inv (decS crCp (semXIR I (projectedPosMchgDyn tree H bX pLAddr capW z occ) s)).M := inv_decS b3 (by decide)
    have dk : ∀ r, r ≠ crCp → Lvm.X.rd (decS crCp (semXIR I (projectedPosMchgDyn tree H bX pLAddr capW z occ) s)).M r =
        Lvm.X.rd (semXIR I (projectedPosMchgDyn tree H bX pLAddr capW z occ) s).M r := fun r hr => rd_decS (Ne.symm hr) _
    have hy : ∀ y, regs ≤ y → y ≠ crCp := fun y hy => by simp only [crCp, regs] at *; omega
    have hsz' : bX ≤ (decS crCp (semXIR I (projectedPosMchgDyn tree H bX pLAddr capW z occ) s)).M.size := by
      rw [size_decS, size_sem]; exact hsz
    obtain ⟨d1, d2, d3⟩ := projectedPosMchgDyn_loop hD hX ht hH hjSep hcl hcw hn ho hcR hcwB hpLwB hwB hwB2 m (j + 1) _
      (by omega) hM' hsz'
      (by rw [dk _ (hy _ hpR), b2 _ hpR (.inl (by have := Nat.zero_le ((z + occ) * j); omega)), hPL])
      (by rw [dk _ (by decide), b6])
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
    refine ⟨fun q h1 h2 t ht' => ?_, fun y hy1 hy2 => ?_, d3⟩
    · by_cases hq : q = j
      · subst hq
        rw [d2 _ (by simp only [regs] at hwB ⊢; omega) (.inl (by omega)),
          dk _ (hy _ (by simp only [regs] at hwB ⊢; omega)), b1 t ht']
      · exact d1 q (by omega) (by omega) t ht'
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

theorem projectedReadMIRMchgDyn_sem4 {sepAddr : ℕ} (hSepR : regs ≤ sepAddr) (hSep64 : sepAddr + 3 < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (ht : tree < 3) (hH : H = mchgTreeHt tree)
    {aSep : Digest} {jSep : ℕ}
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hSepW : ∀ m < 4, Lvm.X.rd s.M (sepAddr + m) = (packBytes aSep.toList).getD m 0)
    (hIdx : L.findIdx? (fun e => decide (qTag e.1 = 3 ∧ e.2 = aSep)) = some jSep)
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) {capW wB : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ H < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos ≤ 2 ^ H) (ho : occ < 2 ^ 60)
    (hcR : regs ≤ capW)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      Lvm.X.rd s.M (capW + 4 * e + m) = (packBytes cap[e].toList).getD m 0)
    (hcwB : capW + 4 * cap.length ≤ wB)
    (hpLwB : pLAddr < wB) (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) (hsz : bX ≤ s.M.size) :
    (∀ p < nPos, ∀ t < z + occ,
      Lvm.X.rd (semXIR (crTape c π L) (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB nPos H z occ) s).M
        (wB + (z + occ) * p + t) = crGRowW z (projectedReadMchg tree H (L.take jSep) cap p) t) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * nPos ≤ y) →
      Lvm.X.rd (semXIR (crTape c π L) (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB nPos H z occ) s).M y =
        Lvm.X.rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB nPos H z occ) s).M := by
  set I := crTape c π L
  have hjSep : jSep < L.length := (List.findIdx?_eq_some_iff_getElem.mp hIdx).1
  have hHle : H ≤ 26 := by rw [hH]; rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
  have h2H : 2 ^ H ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hHle
  obtain ⟨fSep, fHeap, fInv⟩ := findSepIR_sem hSepR hSep64 hbX hbX2 hpL hpR hp64 hD hX s hM hPL hXs hSepW hIdx
  have fSz : (semXIR I (findSepIR sepAddr bX pLAddr) s).M.size = s.M.size := size_sem ..
  rw [projectedReadMIRMchgDyn, semXIR_seq]
  generalize semXIR I (findSepIR sepAddr bX pLAddr) s = sSep at fSep fHeap fInv fSz
  have hsSep := fInv.1; simp only [regs] at hsSep
  have wf0 : WF (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) := by
    simp +decide only [WF, Prim.dst, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have r0 : Lvm.X.rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) sSep).M crP = toWord 0 ∧
      Lvm.X.rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) sSep).M crWA = toWord (wB + (z + occ) * 0) ∧
      Lvm.X.rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) sSep).M crNp = toWord nPos ∧
      Lvm.X.rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) sSep).M crSep = toWord (posE4 pL L jSep) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crP, crWA, crNp, crSep]; omega)) only [rd_set_self, rd_set_ne]
    · rfl
    · simp
    · exact fSep
  have hH0 := hframe I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) sSep
    (by simp +decide only [Lo, Prim.dst, regs, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true])
  have hM0 := inv_sem I wf0 fInv
  have hsz0 := size_sem I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) sSep
  rw [semXIR_seq]
  generalize semXIR I (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)]) sSep = s0 at r0 hH0 hM0 hsz0
  obtain ⟨p0, a0, n0, sep0⟩ := r0
  have hE : ∀ i, i ≠ crCp → i ≠ cTmp → Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) i = Lvm.X.rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hcnt : Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) crCp = toWord nPos :=
    entryK_count hM0 (by decide) (by decide) (by decide) n0
  have hME := inv_entryK (c := crCp) (n := crNp) (K := toWord nPos) hM0 (by decide)
  have e : semXIR I (.loopK crCp crNp (toWord nPos) (projectedPosMchgDyn tree H bX pLAddr capW z occ)) s0 =
      iterL (semXIR I (projectedPosMchgDyn tree H bX pLAddr capW z occ)) crCp nPos
        ⟨entryK crCp crNp (toWord nPos) s0.M, s0.o⟩ := by
    simp only [semXIR, hcnt, toNat_toWord (show nPos < 2 ^ 64 by omega)]
  rw [e]
  have hy : ∀ y, regs ≤ y → y ≠ crCp ∧ y ≠ cTmp := fun y hy => by simp only [crCp, cTmp, regs] at *; omega
  have hHE : ∀ y, regs ≤ y → Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) y = Lvm.X.rd s.M y :=
    fun y hy' => by rw [hE y (hy y hy').1 (hy y hy').2, hH0 y hy', fHeap y hy']
  have e0 : (z + occ) * (0 + nPos) = (z + occ) * nPos := by rw [Nat.zero_add]
  obtain ⟨d1, d2, d3⟩ := projectedPosMchgDyn_loop hbX hbX2 hpL hpR hp64 hD hX ht hH hjSep
    hcl hcw hn ho hcR hcwB hpLwB hwB hwB2 nPos 0
    ⟨entryK crCp crNp (toWord nPos) s0.M, s0.o⟩ (by omega) hME (by simp only [size_entryK]; omega)
    (by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) pLAddr = _; rw [hHE pLAddr hpR, hPL])
    (by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) crSep = _; rw [hE _ (by decide) (by decide), sep0])
    (fun a ha => by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) (bX + a) = _; rw [hHE _ (by simp only [regs] at hbX ⊢; omega), hXs a ha])
    (fun e he m' hm' => by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) _ = _; rw [hHE _ (by omega), hcap e he m' hm'])
    (by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) crP = _; rw [hE _ (by decide) (by decide), p0])
    (by show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) crWA = _; rw [hE _ (by decide) (by decide), a0])
  rw [e0] at d2
  refine ⟨fun q hq t ht' => d1 q (by omega) (by omega) t ht', fun y hy1 hy2 => ?_, d3⟩
  rw [d2 y hy1 (by omega)]
  show Lvm.X.rd (entryK crCp crNp (toWord nPos) s0.M) y = _; rw [hHE y hy1]

end PosMchg

theorem projectedReadMIRMchgDyn_sem {tree sepAddr bX pL pLAddr : ℕ}
    (hSepR : regs ≤ sepAddr) (hSep64 : sepAddr + 3 < 2 ^ 64)
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : bX ≤ s₂.M.size)
    (hPL₂ : Lvm.X.rd s₂.M pLAddr = toWord pL)
    (hX₂ : ∀ a < L.length, Lvm.X.rd s₂.M (bX + a) =
      Lvm.X.rd (semXIR (extractorInput c π L).toArray (idxIR4T bX pL) s).M (bX + a))
    {H z occ capW wB : ℕ} {cap : List Digest} {aSep : Digest} {jSep : ℕ}
    (htree : tree < 3) (hH : H = mchgTreeHt tree)
    (hSepW : ∀ m < 4, Lvm.X.rd s₂.M (sepAddr + m) = (packBytes aSep.toList).getD m 0)
    (hIdx : L.findIdx? (fun e => decide (qTag e.1 = 3 ∧ e.2 = aSep)) = some jSep)
    (hcl : ∀ q < 2 ^ H, q / 2 ^ H < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (ho : occ < 2 ^ 60) (hcR : regs ≤ capW)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      Lvm.X.rd s₂.M (capW + 4 * e + m) = (packBytes cap[e].toList).getD m 0)
    (hcwB : capW + 4 * cap.length ≤ wB) (hpLwB : pLAddr < wB)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * 2 ^ H ≤ bX) :
    (∀ p < 2 ^ H, ∀ t < z + occ,
      rdK (semXIR (extractorInput c π L).toArray (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB (2 ^ H) H z occ) s₂).M
        (wB + (z + occ) * p + t) = (projectedRowMchg tree H z occ (L.take jSep) cap p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * 2 ^ H ≤ y) →
      Lvm.X.rd (semXIR (extractorInput c π L).toArray (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB (2 ^ H) H z occ) s₂).M y =
        Lvm.X.rd s₂.M y) ∧
    (∀ a < L.length,
      Lvm.X.rd (semXIR (extractorInput c π L).toArray (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB (2 ^ H) H z occ) s₂).M
        (bX + a) = Lvm.X.rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB (2 ^ H) H z occ) s₂).M := by
  have hSX := idxIR4T_sorted hbX hbX2 hpL c π L hs hq ht s hM hsz
  obtain ⟨w1, w2, w3⟩ := projectedReadMIRMchgDyn_sem4 hbX hbX2 hpL hpR hp64 hSepR hSep64
    ⟨hs, hq, ht⟩ hSX htree hH s₂ hM₂ hPL₂ hSepW hIdx hX₂ hcl hcw le_rfl ho hcR hcap hcwB hpLwB hwB hwB2 hsz₂
  refine ⟨fun p hp t ht'' => ?_, w2, fun a _ => w2 _ (by simp only [regs] at hbX ⊢; omega) (.inr (by omega)), w3⟩
  rw [rdK, w1 p hp t ht'', projectedRowMchg_word (L.take jSep) cap hp ht'']

theorem wf_projectedReadMIRMchgDyn (tree sepAddr bX pLAddr capW wB nPos H z occ : ℕ) :
    WF (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB nPos H z occ) := by
  have hl := nw_readLeafMchgDyn tree H bX pLAddr (.inr (.inr (.inl rfl)))
  refine ⟨wf_findSepIR sepAddr bX pLAddr, ?_, ?_⟩
  · simp +decide [WF, Prim.dst, crP, crWA, crNp]
  · simp +decide [projectedPosMchgDyn, crLd4M, crCapGPs, crCopyBody, crCopyG, crZeroG, crZeroBody,
      WF, Writes, Prim.dst, crP, crOk, crX, crQn, crB, crTA, crWA, cr8, crMk, crCw, crNw,
      crCp, crNp, crV, crK, crQe, crAd, rQ0, rQ1, rQ2, rQ3, wf_readLeafMchgDyn, wf_walkPathMchgDyn]
    exact ⟨nw_walkPathMchgDyn_counter tree H bX pLAddr H, hl⟩

theorem noLoop_projectedReadMIRMchgDyn (tree sepAddr bX pLAddr capW wB nPos H z occ : ℕ) :
    NoLoopT (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB nPos H z occ) := by
  simp [projectedReadMIRMchgDyn, projectedPosMchgDyn, crLd4M, crCopyBody, crCopyG, crZeroG, crZeroBody,
    NoLoopT, noLoop_findSepIR, noLoop_walkPathMchgDyn, noLoop_readLeafMchgDyn]

theorem outs_projectedReadMIRMchgDyn (tree sepAddr bX pLAddr capW wB nPos H z occ t : ℕ) :
    outs (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB nPos H z occ) t = 0 := by
  simp [projectedReadMIRMchgDyn, projectedPosMchgDyn, crLd4M, crCopyBody, crCopyG, crZeroG, crZeroBody,
    outs, outs_findSepIR, outs_walkPathMchgDyn, outs_readLeafMchgDyn]

theorem hasOut_projectedReadMIRMchgDyn (tree sepAddr bX pLAddr capW wB nPos H z occ : ℕ) :
    hasOut (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB nPos H z occ) = false := by
  simp [projectedReadMIRMchgDyn, projectedPosMchgDyn, crLd4M, crCopyBody, crCopyG, crZeroG, crZeroBody,
    hasOut, hasOut_findSepIR, hasOut_walkPathMchgDyn, hasOut_readLeafMchgDyn]

theorem size_projectedReadMIRMchgDyn (tree sepAddr bX pLAddr capW wB nPos H z occ : ℕ) :
    sizeIR (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB nPos H z occ) =
      lookSepDynSize + 131 + walkMchgSize tree H H + readLeafMchgSize tree := by
  simp only [projectedReadMIRMchgDyn, projectedPosMchgDyn, sizeIR, size_findSepIR,
    size_walkPathMchgDyn, size_readLeafMchgDyn, crCapGPs, crLd4M, crCopyG, crZeroG, crZeroBody,
    crCopyBody, blkSteps, List.length_cons, List.length_nil]
  norm_num; omega

theorem cost_projectedReadMIRMchgDyn (tree sepAddr bX pLAddr capW wB nPos H z occ t : ℕ)
    (hn : nPos < 2 ^ 64) (hz : z < 2 ^ 64) (ho : occ < 2 ^ 64) :
    cost (projectedReadMIRMchgDyn tree sepAddr bX pLAddr capW wB nPos H z occ) t =
      lookSepDynCost + 33 + nPos * (62 + walkMchgCost tree H H + readLeafMchgCost tree + 9 * z + 25 * occ) := by
  simp only [projectedReadMIRMchgDyn, projectedPosMchgDyn, cost, cost_findSepIR,
    cost_walkPathMchgDyn, cost_readLeafMchgDyn, crCapGPs, crLd4M, crCopyG, crZeroG, crZeroBody,
    crCopyBody, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hn, toNat_toWord hz, toNat_toWord ho]
  norm_num; ring

end Lvm.Bip
