-- New for every H(0) (Δ6 step 6): the extractor IR builder `layeredIRWith` over its data `XData` (the leader's
-- `layeredIR` is its instance at `XLeader`, a control), the chain's schedule-map templates (`msgsAt`, `nChAt`,
-- `fsQAt`), the front's layout templates (`wordAt`, `localOffAt`, `allowedAt`, `wordAt_local`), the H(0) cap words
-- `capWH`, and the front interface `FrontReadyAt` between the front, the fill and the descent.
import SmallCapsExtractProgram
import SmallCapsFrontSem
import SmallCapsLayoutH
import Lvm6P17MemoSH

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (denseChain denseBase)

/-! ## The builder -/

/-- Unused user registers holding `posL π.size` and `posL π.size + 1` for unpadded compact proofs. -/
def rPosL : Nat := 181
def rPosL1 : Nat := 182

/-- **The fallback-size test at `fb` bytes** (`checkFallbackSize` at `fb`): `rB0 := rIsSz ∨ (rLen = fb)`. -/
def checkSizeAt (fb : Nat) : XIR :=
  .blk [.const rK (toWord fb), .op .eq rK rLen rK, .op .or rB0 rIsSz rK]

/-- **The unpadded compact range + fallback size test and dynamic `posL` calculation** (`[minPackedH, pz] ∪ {fb}`). -/
def checkSizeRangeAt (pz fb : Nat) : XIR :=
  .blk ([.const rK (toWord minPackedH), .op .ltu rT rLen rK,
    .const rK (toWord pz), .op .ltu rK rK rLen,
    .op .or rT rT rK, .const rK 0, .op .eq rIsSz rT rK,
    .const rK (toWord fb), .op .eq rK rLen rK,
    .op .or rB0 rIsSz rK] ++ wCntPs ++
    [.op .add rPosL rPos rCnt, .op .add rPosL1 rPosL cOne])

/-- **The front of an extractor IR** (`layeredFront` with its chain's length `nCh` and table `table`): index the
log at the tape position `pos`, recover the dense front (`recover`), reset the dense registers, replay the chain and
read the three levels' rows from their caps at tape words `caps i`. -/
def layeredFrontWith (pos : Nat) (recover : XIR) (nCh : Nat) (table : List Word) (caps : Nat → Nat) : XIR :=
  .seq (idxIR4 bX6 pos) (.seq recover (.seq resetDense (.seq (denseChain pos nCh table sd6) (layeredReads pos caps))))

/-! ## Register-indirect `idxIR4`, `denseChain`, and `layeredReads` for unpadded compact proofs -/

inductive SubstPrim (r1 : Nat) (w1 : Word) (r2 : Nat) (w2 : Word) : Prim → Prim → Prop
  | refl (p : Prim) : SubstPrim r1 w1 r2 w2 p p
  | sub1 (d : Nat) : SubstPrim r1 w1 r2 w2 (.op .or d r1 r1) (.const d w1)
  | sub2 (d : Nat) : SubstPrim r1 w1 r2 w2 (.op .or d r2 r2) (.const d w2)

theorem SubstPrim.dst_eq {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} {p q : Prim}
    (h : SubstPrim r1 w1 r2 w2 p q) : p.dst = q.dst := by
  cases h <;> rfl

theorem SubstPrim.run_eq {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} {p q : Prim}
    (h : SubstPrim r1 w1 r2 w2 p q) (M : Mem) (h1 : rd M r1 = w1) (h2 : rd M r2 = w2) :
    p.run M = q.run M := by
  cases h with
  | refl => rfl
  | sub1 d => simp only [Prim.run, h1, XOp.eval, BitVec.or_self]
  | sub2 d => simp only [Prim.run, h2, XOp.eval, BitVec.or_self]

theorem SubstPrim.runPrims_eq {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} :
    ∀ {ps qs : List Prim}, List.Forall₂ (SubstPrim r1 w1 r2 w2) ps qs →
    (∀ q ∈ qs, q.dst ≠ r1) → (∀ q ∈ qs, q.dst ≠ r2) →
    ∀ (M : Mem), rd M r1 = w1 → rd M r2 = w2 → runPrims ps M = runPrims qs M
  | [], [], .nil, _, _, _, _, _ => rfl
  | _ :: _, q :: _, .cons hp hps, nw1, nw2, M, h1, h2 => by
    have hq1 : q.dst ≠ r1 := nw1 q List.mem_cons_self
    have hq2 : q.dst ≠ r2 := nw2 q List.mem_cons_self
    have heq := hp.run_eq M h1 h2
    have h1' : rd (q.run M) r1 = w1 := by cases q <;> exact (rd_set_ne hq1).trans h1
    have h2' : rd (q.run M) r2 = w2 := by cases q <;> exact (rd_set_ne hq2).trans h2
    rw [runPrims_cons, runPrims_cons, heq]
    exact SubstPrim.runPrims_eq hps (fun x hx => nw1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => nw2 x (List.mem_cons_of_mem _ hx)) (q.run M) h1' h2'

inductive SubstXIR (r1 : Nat) (w1 : Word) (r2 : Nat) (w2 : Word) : XIR → XIR → Prop
  | refl (P : XIR) : SubstXIR r1 w1 r2 w2 P P
  | blk {ps qs : List Prim} (h : List.Forall₂ (SubstPrim r1 w1 r2 w2) ps qs) :
      SubstXIR r1 w1 r2 w2 (.blk ps) (.blk qs)
  | seq {p1 p2 q1 q2 : XIR} (hp : SubstXIR r1 w1 r2 w2 p1 p2) (hq : SubstXIR r1 w1 r2 w2 q1 q2) :
      SubstXIR r1 w1 r2 w2 (.seq p1 q1) (.seq p2 q2)
  | ite (c : Nat) {p1 p2 q1 q2 : XIR} (hp : SubstXIR r1 w1 r2 w2 p1 p2)
      (hq : SubstXIR r1 w1 r2 w2 q1 q2) :
      SubstXIR r1 w1 r2 w2 (.ite c p1 q1) (.ite c p2 q2)
  | loopK (c n : Nat) (K : Word) {b1 b2 : XIR} (hb : SubstXIR r1 w1 r2 w2 b1 b2) :
      SubstXIR r1 w1 r2 w2 (.loopK c n K b1) (.loopK c n K b2)
  | loopT (c n : Nat) (cap : Aff) {b1 b2 : XIR} (hb : SubstXIR r1 w1 r2 w2 b1 b2) :
      SubstXIR r1 w1 r2 w2 (.loopT c n cap b1) (.loopT c n cap b2)

private theorem forall₂_writes_iff {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} {i : Nat} :
    ∀ {ps qs : List Prim}, List.Forall₂ (SubstPrim r1 w1 r2 w2) ps qs →
    ((∃ p ∈ ps, p.dst = i) ↔ (∃ q ∈ qs, q.dst = i))
  | [], [], .nil => by simp
  | p :: ps, q :: qs, .cons hp hps => by
    simp only [List.mem_cons, exists_eq_or_imp, hp.dst_eq, forall₂_writes_iff hps]

private theorem forall₂_wf_iff {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} :
    ∀ {ps qs : List Prim}, List.Forall₂ (SubstPrim r1 w1 r2 w2) ps qs →
    ((∀ p ∈ ps, 4 ≤ p.dst) ↔ (∀ q ∈ qs, 4 ≤ q.dst))
  | [], [], .nil => by simp
  | p :: ps, q :: qs, .cons hp hps => by
    simp only [List.mem_cons, forall_eq_or_imp, hp.dst_eq, forall₂_wf_iff hps]

theorem SubstXIR.writes_iff {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} {P Q : XIR}
    (h : SubstXIR r1 w1 r2 w2 P Q) (i : Nat) : Writes P i ↔ Writes Q i := by
  induction h with
  | refl => exact Iff.rfl
  | blk hb => exact forall₂_writes_iff hb
  | seq _ _ ihp ihq => simp only [Writes, ihp, ihq]
  | ite _ _ _ ihp ihq => simp only [Writes, ihp, ihq]
  | loopK _ _ _ _ ihb => simp only [Writes, ihb]
  | loopT _ _ _ _ ihb => simp only [Writes, ihb]

theorem SubstXIR.wf_iff {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} {P Q : XIR}
    (h : SubstXIR r1 w1 r2 w2 P Q) : WF P ↔ WF Q := by
  induction h with
  | refl => exact Iff.rfl
  | blk hb => exact forall₂_wf_iff hb
  | seq _ _ ihp ihq => simp only [WF, ihp, ihq]
  | ite _ _ _ ihp ihq => simp only [WF, ihp, ihq]
  | loopK c _ _ hb ihb => simp only [WF, ihb, hb.writes_iff c]
  | loopT c _ _ hb ihb => simp only [WF, ihb, hb.writes_iff c]

theorem SubstXIR.sizeIR_eq {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} {P Q : XIR}
    (h : SubstXIR r1 w1 r2 w2 P Q) : sizeIR P = sizeIR Q := by
  induction h with
  | refl => rfl
  | blk hb => simp only [sizeIR, hb.length_eq]
  | seq _ _ ihp ihq => simp only [sizeIR, ihp, ihq]
  | ite _ _ _ ihp ihq => simp only [sizeIR, ihp, ihq]
  | loopK _ _ _ _ ihb => simp only [sizeIR, ihb]
  | loopT _ _ _ _ ihb => simp only [sizeIR, ihb]

theorem SubstXIR.cost_eq {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} {P Q : XIR}
    (h : SubstXIR r1 w1 r2 w2 P Q) (t : Nat) : cost P t = cost Q t := by
  induction h with
  | refl => rfl
  | blk hb => simp only [cost, hb.length_eq]
  | seq _ _ ihp ihq => simp only [cost, ihp, ihq]
  | ite _ _ _ ihp ihq => simp only [cost, ihp, ihq]
  | loopK _ _ _ _ ihb => simp only [cost, ihb]
  | loopT _ _ _ _ ihb => simp only [cost, ihb]

theorem SubstXIR.outs_eq {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} {P Q : XIR}
    (h : SubstXIR r1 w1 r2 w2 P Q) (t : Nat) : outs P t = outs Q t := by
  induction h with
  | refl => rfl
  | blk _ => rfl
  | seq _ _ ihp ihq => simp only [outs, ihp, ihq]
  | ite _ _ _ ihp ihq => simp only [outs, ihp, ihq]
  | loopK _ _ _ _ ihb => simp only [outs, ihb]
  | loopT _ _ _ _ ihb => simp only [outs, ihb]

theorem SubstXIR.hasOut_eq {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} {P Q : XIR}
    (h : SubstXIR r1 w1 r2 w2 P Q) : hasOut P = hasOut Q := by
  induction h with
  | refl => rfl
  | blk _ => rfl
  | seq _ _ ihp ihq => simp only [hasOut, ihp, ihq]
  | ite _ _ _ ihp ihq => simp only [hasOut, ihp, ihq]
  | loopK _ _ _ _ ihb => simp only [hasOut, ihb]
  | loopT _ _ _ _ ihb => simp only [hasOut, ihb]

private theorem iterL_subst_eq {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word}
    (hr1 : r1 < regs) (hr2 : r2 < regs) (I : Array Word) (t : Nat)
    {b1 b2 : XIR} (c : Nat) (hc : 4 ≤ c) (hcr1 : r1 ≠ c) (hcr2 : r2 ≠ c)
    (wfB : WF b2) (nw1b : ¬ Writes b2 r1) (nw2b : ¬ Writes b2 r2)
    (ihb : ∀ (u : St), Inv u.M → rd u.M r1 = w1 → rd u.M r2 = w2 →
      semXIR I b1 u = semXIR I b2 u ∧ (BoundsOk I t b1 u ↔ BoundsOk I t b2 u)) :
    ∀ (m : Nat) (u : St), Inv u.M → rd u.M r1 = w1 → rd u.M r2 = w2 →
      iterL (semXIR I b1) c m u = iterL (semXIR I b2) c m u ∧
      (∀ j < m, BoundsOk I t b1 (iterL (semXIR I b1) c j u) ↔
        BoundsOk I t b2 (iterL (semXIR I b2) c j u))
  | 0, _, _, _, _ => ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | m + 1, u, invU, h1U, h2U => by
    obtain ⟨heb, hbb⟩ := ihb u invU h1U h2U
    let u' := decS c (semXIR I b2 u)
    have invB : Inv (semXIR I b2 u).M := inv_sem I wfB invU
    have invU' : Inv u'.M := inv_of_frame invB (size_decS ..)
      (fun i hi => rd_decS (by omega) _)
    have h1U' : rd u'.M r1 = w1 :=
      (rd_decS (Ne.symm hcr1) _).trans ((frame I b2 u wfB invU r1 hr1 nw1b).trans h1U)
    have h2U' : rd u'.M r2 = w2 :=
      (rd_decS (Ne.symm hcr2) _).trans ((frame I b2 u wfB invU r2 hr2 nw2b).trans h2U)
    obtain ⟨ih1, ih2⟩ := iterL_subst_eq hr1 hr2 I t c hc hcr1 hcr2 wfB nw1b nw2b ihb m u' invU' h1U' h2U'
    refine ⟨by simp only [iterL, heb]; exact ih1, fun j hj => ?_⟩
    cases j with
    | zero => simpa only [iterL] using hbb
    | succ j =>
      simp only [iterL, heb]
      exact ih2 j (Nat.lt_of_succ_lt_succ hj)

theorem SubstXIR.sem_bounds {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word}
    (hr1 : r1 < regs) (hr2 : r2 < regs) (I : Array Word) (t : Nat) :
    ∀ {P Q : XIR}, SubstXIR r1 w1 r2 w2 P Q → WF Q → ¬ Writes Q r1 → ¬ Writes Q r2 →
    ∀ (s : St), Inv s.M → rd s.M r1 = w1 → rd s.M r2 = w2 →
    semXIR I P s = semXIR I Q s ∧ (BoundsOk I t P s ↔ BoundsOk I t Q s)
  | _, _, .refl _, _, _, _, _, _, _, _ => ⟨rfl, Iff.rfl⟩
  | _, _, .blk hb, _, nw1, nw2, s, _, h1, h2 => by
    refine ⟨?_, Iff.rfl⟩
    simp only [semXIR]
    rw [SubstPrim.runPrims_eq hb (fun q hq he => nw1 ⟨q, hq, he⟩)
      (fun q hq he => nw2 ⟨q, hq, he⟩) s.M h1 h2]
  | .seq p1 q1, .seq p2 q2, .seq hp hq, wfQ, nw1, nw2, s, inv, h1, h2 => by
    simp only [Writes, not_or] at nw1 nw2
    obtain ⟨hep, hbp⟩ := hp.sem_bounds hr1 hr2 I t wfQ.1 nw1.1 nw2.1 s inv h1 h2
    have inv' : Inv (semXIR I p2 s).M := inv_sem I wfQ.1 inv
    have h1' : rd (semXIR I p2 s).M r1 = w1 := (frame I p2 s wfQ.1 inv r1 hr1 nw1.1).trans h1
    have h2' : rd (semXIR I p2 s).M r2 = w2 := (frame I p2 s wfQ.1 inv r2 hr2 nw2.1).trans h2
    obtain ⟨heq, hbq⟩ := hq.sem_bounds hr1 hr2 I t wfQ.2 nw1.2 nw2.2 (semXIR I p2 s) inv' h1' h2'
    refine ⟨by simp only [semXIR, hep]; exact heq, ?_⟩
    simp only [BoundsOk, hep, hbp, hbq]
  | _, _, .ite c hp hq, wfQ, nw1, nw2, s, inv, h1, h2 => by
    simp only [Writes, not_or] at nw1 nw2
    simp only [semXIR, BoundsOk]
    split
    · exact hq.sem_bounds hr1 hr2 I t wfQ.2 nw1.2 nw2.2 s inv h1 h2
    · exact hp.sem_bounds hr1 hr2 I t wfQ.1 nw1.1 nw2.1 s inv h1 h2
  | _, _, .loopK c n K hb, wfQ, nw1, nw2, s, inv, h1, h2 => by
    simp only [Writes, not_or] at nw1 nw2
    let s0 : St := ⟨entryK c n K s.M, s.o⟩
    have inv0 : Inv s0.M := inv_of_frame inv (size_entryK ..)
      (fun j hj => entryK_frame _ (Nat.ne_of_gt (Nat.lt_trans hj wfQ.1.1)) (Nat.ne_of_gt hj))
    have h1_0 : rd s0.M r1 = w1 := (entryK_frame s.M (Ne.symm nw1.1) (Ne.symm nw1.2.1)).trans h1
    have h2_0 : rd s0.M r2 = w2 := (entryK_frame s.M (Ne.symm nw2.1) (Ne.symm nw2.2.1)).trans h2
    have ihb := fun u invU h1U h2U => hb.sem_bounds hr1 hr2 I t wfQ.2.2.2 nw1.2.2 nw2.2.2 u invU h1U h2U
    obtain ⟨he, hbo⟩ := iterL_subst_eq hr1 hr2 I t c (Nat.le_of_lt wfQ.1.1) nw1.1 nw2.1
      wfQ.2.2.2 nw1.2.2 nw2.2.2 ihb (rd (entryK c n K s.M) c).toNat s0 inv0 h1_0 h2_0
    exact ⟨he, ⟨fun h j hj => (hbo j hj).mp (h j hj), fun h j hj => (hbo j hj).mpr (h j hj)⟩⟩
  | _, _, .loopT c n cap hb, wfQ, nw1, nw2, s, inv, h1, h2 => by
    simp only [Writes, not_or] at nw1 nw2
    let s0 : St := ⟨entryT c n s.M, s.o⟩
    have inv0 : Inv s0.M := inv_of_frame inv (size_entryT ..)
      (fun j hj => entryT_frame _ (Nat.ne_of_gt (Nat.lt_trans hj wfQ.1.1)))
    have h1_0 : rd s0.M r1 = w1 := (entryT_frame s.M (Ne.symm nw1.1)).trans h1
    have h2_0 : rd s0.M r2 = w2 := (entryT_frame s.M (Ne.symm nw2.1)).trans h2
    have ihb := fun u invU h1U h2U => hb.sem_bounds hr1 hr2 I t wfQ.2.2.2 nw1.2 nw2.2 u invU h1U h2U
    obtain ⟨he, hbo⟩ := iterL_subst_eq hr1 hr2 I t c (Nat.le_of_lt wfQ.1.1) nw1.1 nw2.1
      wfQ.2.2.2 nw1.2 nw2.2 ihb (rd (entryT c n s.M) c).toNat s0 inv0 h1_0 h2_0
    refine ⟨he, ?_⟩
    simp only [BoundsOk]
    exact ⟨fun ⟨hcap, h⟩ => ⟨hcap, fun j hj => (hbo j hj).mp (h j hj)⟩,
      fun ⟨hcap, h⟩ => ⟨hcap, fun j hj => (hbo j hj).mpr (h j hj)⟩⟩

def writesB : XIR → Nat → Bool
  | .blk ps, i => ps.any (fun p => p.dst == i)
  | .load d _, i => i == d
  | .store _ _, i => i == cTmp
  | .input d _, i => i == d
  | .out _, _ => false
  | .seq p q, i => writesB p i || writesB q i
  | .ite _ p q, i => writesB p i || writesB q i
  | .loopK c _ _ b, i => i == c || i == cTmp || writesB b i
  | .loopT c _ _ b, i => i == c || writesB b i

theorem not_writes_of_writesB : ∀ {P : XIR} {i : Nat}, writesB P i = false → ¬ Writes P i
  | .blk ps, i, h, ⟨p, hp, he⟩ => by
    have ha : (ps.any fun q => q.dst == i) = true := List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr he⟩
    rw [writesB, ha] at h; contradiction
  | .load d _, i, h, he => by rcases he with rfl; simp [writesB] at h
  | .store _ _, i, h, he => by rcases he with rfl; simp [writesB] at h
  | .input d _, i, h, he => by rcases he with rfl; simp [writesB] at h
  | .out _, _, _, he => he
  | .seq _ _, _, h, he => by
    simp only [writesB, Bool.or_eq_false_iff] at h
    exact he.elim (not_writes_of_writesB h.1) (not_writes_of_writesB h.2)
  | .ite _ _ _, _, h, he => by
    simp only [writesB, Bool.or_eq_false_iff] at h
    exact he.elim (not_writes_of_writesB h.1) (not_writes_of_writesB h.2)
  | .loopK _ _ _ _, _, h, he => by
    simp only [writesB, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rcases he with rfl | rfl | hb
    · exact h.1.1 rfl
    · exact h.1.2 rfl
    · exact not_writes_of_writesB h.2 hb
  | .loopT _ _ _ _, _, h, he => by
    simp only [writesB, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rcases he with rfl | hb
    · exact h.1 rfl
    · exact not_writes_of_writesB h.2 hb

def readAtReg (d r : Nat) : XIR := .seq (.blk [.op .or rA r r]) (.input d rA)

def denseReadAtReg (d r : Nat) : XIR :=
  .seq (.blk [.op .or rA r r]) (ShortFrontAligned.denseInput d rA)

def walkPre4Reg (bX : Nat) : XIR :=
  .seq (.blk [.op .or rP rPosL1 rPosL1, .const rXA (BitVec.ofNat 64 bX)]) (readAtReg rN rPosL)

def walkIR4Reg (bX : Nat) : XIR := .seq (walkPre4Reg bX) (.loopT rCW rN ⟨0, 1, 5⟩ walkBody)

def passPre4Reg : XIR :=
  .seq (.blk [.const rI 0, .const rIE 0, .const rJ 0, .const rJE 0, .const rKk 0])
    (readAtReg rNS rPosL)

def passIR4Reg : XIR := .seq (.seq passPre4Reg (.loopT rCS rNS ⟨0, 1, 5⟩ stepIR)) (.blk swapPs)

def sortPre4Reg (bX : Nat) : XIR :=
  .seq (readAtReg rN rPosL) (.blk [.const rW2 1, .const rSrc (BitVec.ofNat 64 bX),
    .op .add rDst rSrc rN, .const rNP 64])

def sortIR4Reg (bX : Nat) : XIR := .seq (sortPre4Reg bX) (.loopK Lvm.X.rCP rNP 64 passIR4Reg)

def idxIR4Reg (bX : Nat) : XIR := .seq (walkIR4Reg bX) (sortIR4Reg bX)

def denseCntReg : XIR :=
  .seq (.seq (.seq (.blk [.op .or rP rPosL1 rPosL1]) (denseReadAtReg rN rPosL))
      (.loopT rCW rN ⟨0, 1, 5⟩ ShortFrontAligned.denseCntBody))
    (.blk [.op .or rKd rPosL1 rPosL1, .op .sub rCn5 rP rKd])

def startPsReg : List Prim :=
  [.op .or rWp rPosL1 rPosL1, .const rEo 0, .const rPi 0, .const rTl 7, .const rTh 1,
   .const rTo 0, .const rMt 0]

def denseChainReg (N : Nat) (tab : List Word) (sd : XIR) : XIR :=
  .seq (.seq denseCntReg (.seq (storesIR chB tab) (.seq sd (.blk startPsReg))))
    (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (ShortFrontAligned.denseWord N))

def lookPre4Reg : XIR :=
  .seq (readAtReg rN rPosL) (.blk [.const rLo 0, .op .or Lvm.X.rLn rN rN, .const rNB 64])

def lookIR4Reg (bX : Nat) : XIR :=
  .seq lookPre4Reg (.seq (.loopK rCB rNB 64 (bsBody4 bX)) (foundIR4 bX))

def lookProjectedIRReg (bX : Nat) : XIR :=
  .seq lookPre4Reg (.seq (.loopK rCB rNB 64 (bsBody4 bX)) (Multiproof.TruncatedMerkle.foundProjectedIR bX))

def readLookReg (projected : Bool) (bX : Nat) : XIR :=
  if projected then lookProjectedIRReg bX else lookIR4Reg bX

def readNodeReg (projected : Bool) (bX : Nat) : XIR :=
  .ite crOk (.seq (readLookReg projected bX) (.ite rFd (.seq (crGet bX) (.seq (.blk crChkPs)
    (.ite crB (.seq (.blk crChildPs) (.seq crLd4 Multiproof.TruncatedMerkle.trimRegister))
      (.blk [.const crOk 0])))) (.blk [.const crOk 0])))
    (.blk [])

def walkPathReg (bX : Nat) : Bool → Nat → XIR
  | _, 0 => .blk []
  | projected, n + 1 =>
    .seq (.blk [.const crHc (toWord (n + 1))])
      (.seq (readNodeReg projected bX) (walkPathReg bX true n))

def readLeafReg (mode : Bool) (bX : Nat) : XIR :=
  .seq (.blk [.const crQe 0]) (.ite crOk (.seq (readLookReg mode bX) (.ite rFd (.seq (crGet bX)
    (.blk [.op .or crQe crQn crQn])) (.blk []))) (.blk []))

def projectedPosReg (bX capW D z occ : Nat) : XIR :=
  .seq (.seq (.blk (crCapGPs capW D)) crLd4) (.seq (.blk [.const crOk 1])
    (.seq (walkPathReg bX false D) (.seq (readLeafReg (decide (0 < D)) bX) (.seq (crCopyG z occ)
      (.blk [.op .add crP crP cOne])))))

def projectedReadIRReg (bX capW wB nPos D z occ : Nat) : XIR :=
  .seq (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)])
    (.loopK crCp crNp (toWord nPos) (projectedPosReg bX capW D z occ))

def read6IRReg (i bX capW wB : Nat) : XIR :=
  projectedReadIRReg bX capW wB (2 ^ ht6 i) (ht6 i - lv6 i) 0 (occ6 i)

def layeredReadsReg (cap : Nat → Nat) : XIR :=
  .seq (read6IRReg 0 bX6 (cap 0) (wB6 0))
    (.seq (read6IRReg 1 bX6 (cap 1) (wB6 1)) (read6IRReg 2 bX6 (cap 2) (wB6 2)))

def layeredFrontWithReg (recover : XIR) (nCh : Nat) (table : List Word) (caps : Nat → Nat) : XIR :=
  .seq (idxIR4Reg bX6) (.seq recover (.seq resetDense (.seq (denseChainReg nCh table sd6) (layeredReadsReg caps))))

abbrev SubstPosL (pL : Nat) : XIR → XIR → Prop :=
  SubstXIR rPosL (toWord pL) rPosL1 (toWord (pL + 1))

private theorem subst_readAt (d pL : Nat) : SubstPosL pL (readAtReg d rPosL) (readAt d pL) :=
  .seq (.blk (.cons (.sub1 rA) .nil)) (.refl _)

private theorem subst_denseReadAt (d pL : Nat) :
    SubstPosL pL (denseReadAtReg d rPosL) (ShortFrontAligned.denseReadAt d pL) :=
  .seq (.blk (.cons (.sub1 rA) .nil)) (.refl _)

private theorem subst_idxIR4 (bX pL : Nat) : SubstPosL pL (idxIR4Reg bX) (idxIR4 bX pL) :=
  .seq
    (.seq (.seq (.blk (.cons (.sub2 rP) (.cons (.refl _) .nil))) (subst_readAt rN pL)) (.refl _))
    (.seq (.seq (subst_readAt rN pL) (.refl _))
      (.loopK _ _ _ (.seq (.seq (.seq (.refl _) (subst_readAt rNS pL)) (.refl _)) (.refl _))))

theorem subst_denseChainReg (pL N : Nat) (tab : List Word) (sd : XIR) :
    SubstPosL pL (denseChainReg N tab sd) (denseChain pL N tab sd) :=
  .seq
    (.seq
      (.seq (.seq (.seq (.blk (.cons (.sub2 rP) .nil)) (subst_denseReadAt rN pL)) (.refl _))
        (.blk (.cons (.sub2 rKd) (.cons (.refl _) .nil))))
      (.seq (.refl _) (.seq (.refl _)
        (.blk (.cons (.sub2 rWp) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _)
          (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil)))))))))))
    (.refl _)

private theorem subst_readLook (projected : Bool) (bX pL : Nat) :
    SubstPosL pL (readLookReg projected bX) (Multiproof.TruncatedMerkle.readLook projected bX pL) := by
  cases projected <;> exact .seq (.seq (subst_readAt rN pL) (.refl _)) (.refl _)

private theorem subst_readNode (projected : Bool) (bX pL : Nat) :
    SubstPosL pL (readNodeReg projected bX) (Multiproof.TruncatedMerkle.readNode projected bX pL) :=
  .ite _ (.seq (subst_readLook projected bX pL) (.refl _)) (.refl _)

private theorem subst_walkPath (bX pL : Nat) :
    ∀ (projected : Bool) (n : Nat),
      SubstPosL pL (walkPathReg bX projected n) (Multiproof.TruncatedMerkle.walkPath bX pL projected n)
  | _, 0 => .refl _
  | projected, n + 1 =>
    .seq (.refl _) (.seq (subst_readNode projected bX pL) (subst_walkPath bX pL true n))

private theorem subst_readLeaf (mode : Bool) (bX pL : Nat) :
    SubstPosL pL (readLeafReg mode bX) (Multiproof.TruncatedMerkle.readLeaf mode bX pL) :=
  .seq (.refl _) (.ite _ (.seq (subst_readLook mode bX pL) (.refl _)) (.refl _))

private theorem subst_read6IR (i bX pL capW wB : Nat) :
    SubstPosL pL (read6IRReg i bX capW wB) (read6IR i bX pL capW wB) :=
  .seq (.refl _) (.loopK _ _ _
    (.seq (.refl _) (.seq (.refl _)
      (.seq (subst_walkPath bX pL false _)
        (.seq (subst_readLeaf _ bX pL) (.refl _))))))

theorem subst_layeredReads (pL : Nat) (caps : Nat → Nat) :
    SubstPosL pL (layeredReadsReg caps) (layeredReads pL caps) :=
  .seq (subst_read6IR 0 bX6 pL (caps 0) (wB6 0))
    (.seq (subst_read6IR 1 bX6 pL (caps 1) (wB6 1)) (subst_read6IR 2 bX6 pL (caps 2) (wB6 2)))

theorem subst_layeredFrontWith (pL : Nat) (recover : XIR) (nCh : Nat) (table : List Word) (caps : Nat → Nat) :
    SubstPosL pL (layeredFrontWithReg recover nCh table caps) (layeredFrontWith pL recover nCh table caps) :=
  .seq (subst_idxIR4 bX6 pL)
    (.seq (.refl _) (.seq (.refl _) (.seq (subst_denseChainReg pL nCh table sd6) (subst_layeredReads pL caps))))

/-- **The data of a layered extractor IR**: the compact proof's upper size `packed`, the fallback proof's size
`fallbackBytes`, the compact and fallback fronts, the fill and the output. -/
structure XData where
  /-- The compact proof's upper size bound (`[minPackedH, packed]`). -/
  packed : Nat
  /-- The fallback proof's size. -/
  fallbackBytes : Nat
  /-- The compact proof's front. -/
  compactFront : XIR
  /-- The fallback proof's front. -/
  fallbackFront : XIR
  /-- The fill of the descent's front heap. -/
  fill : XIR
  /-- The witness output. -/
  out : XIR

/-- **The layered extractor IR on the data `d` and the descent `desc`** (`layeredIR` on `d`): parse at `d.packed`;
on a kind byte, test the compact range `[minPackedH, d.packed]` or fallback size `d.fallbackBytes` while computing
`rPosL, rPosL1`, and on a selected size run the front its size selects, the fill, the descent and the output;
otherwise the witness-sending decoder `wIR`. -/
def layeredIRWith (d : XData) (desc : XIR) : XIR :=
  .seq (parseIR d.packed) (.ite rIsK
    (.seq (checkSizeRangeAt d.packed d.fallbackBytes) (.ite rB0
      (.seq (.ite rIsSz d.compactFront d.fallbackFront) (.seq d.fill (.seq desc d.out))) (.blk [])))
    wIR)

/-- **The leader's data**: its sizes, fronts, fill and output. -/
def XLeader : XData :=
  ⟨packedBytes, answerFallbackBytes, compactFront, fallbackFront, layeredFill, layeredOut⟩

/-! ## The chain at a schedule map -/

/-- **The chain's messages** (`msgs6` at the schedule map `schedOf`): the seed, then the schedule's draws. -/
def msgsAt (schedOf : Shape → List V.Item) (sh : Shape) : List (ℕ × ℕ) :=
  seedMsg6 sh :: msgsAux sh.levs (schedOf sh) (hdrLen sh) 0

/-- The message of chain position `p ≥ 1` (`msg6` at `schedOf`). -/
def msgAt (schedOf : Shape → List V.Item) (sh : Shape) (p : ℕ) : ℕ × ℕ := (msgsAt schedOf sh).getD (p - 1) (0, 0)

/-- The chain's length (`nCh6` at `schedOf`): `q₀` and one per message. -/
def nChAt (schedOf : Shape → List V.Item) (sh : Shape) : ℕ := (msgsAt schedOf sh).length + 1

/-- **The query of chain position `p`** (`fsQ6` at `schedOf`), the previous answer being `a`. -/
def fsQAt (schedOf : Shape → List V.Item) (sh : Shape) (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06
  else digestBytes a ++ π.extract (msgAt schedOf sh p).1 ((msgAt schedOf sh p).1 + (msgAt schedOf sh p).2)

/-! ## The front at a layout -/

/-- **The four front regions of a layout**, `(start, stop, dest)` each without region 0's start and dest. -/
structure Regs where
  (e0 s1 e1 d1 s2 e2 d2 s3 e3 d3 : Nat)

/-- **A layout's regions as `Regs`** (zeros unless the layout has four regions). -/
def regsOf (y : Layout) : Regs :=
  match y.regions with
  | [(_, e0, _), (s1, e1, d1), (s2, e2, d2), (s3, e3, d3)] => ⟨e0, s1, e1, d1, s2, e2, d2, s3, e3, d3⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- **The raw word of front word `j`** at the layout `y` (`layoutWord` at `y`). -/
def wordAt (y : Layout) (j : Nat) : Nat :=
  let r := regsOf y
  if j < r.d1 / 8 then j
  else if j < r.d2 / 8 then j + (r.s1 - r.d1) / 8
  else if j < r.d3 / 8 then j + (r.s2 - r.d2) / 8
  else j + (r.s3 - r.d3) / 8

/-- **The front offset of the raw offset `off`** at the layout `y` (`localOffset` at `y`). -/
def localOffAt (y : Layout) (off : Nat) : Nat :=
  let r := regsOf y
  if off < r.e0 then off
  else if off < r.e1 then off - (r.s1 - r.d1)
  else if off < r.e2 then off - (r.s2 - r.d2)
  else off - (r.s3 - r.d3)

/-- **A message the compact chain can read** at the layout `y` (`allowedMsg` at `y`): empty, or lane-aligned
inside one front region. -/
def allowedAt (y : Layout) (m : Nat × Nat) : Prop :=
  let r := regsOf y
  m.2 = 0 ∨ (m.1 % 8 = 0 ∧ m.2 % 8 = 0 ∧
    ((m.1+m.2 ≤ r.e0) ∨ (r.s1 ≤ m.1 ∧ m.1+m.2 ≤ r.e1) ∨ (r.s2 ≤ m.1 ∧ m.1+m.2 ≤ r.e2) ∨
      (r.s3 ≤ m.1 ∧ m.1+m.2 ≤ r.e3)))

instance (y : Layout) (m : Nat × Nat) : Decidable (allowedAt y m) := by unfold allowedAt; infer_instance

/-- **The region facts the front proofs use**: the regions are ordered and lane-aligned, each placed after the
previous in the front, and the front has `fb` bytes. -/
def RegsOk (r : Regs) (fb : Nat) : Prop :=
  r.d1 = r.e0 ∧ r.e0 ≤ r.s1 ∧ r.s1 ≤ r.e1 ∧ r.d2 = r.d1 + (r.e1 - r.s1) ∧ r.e1 ≤ r.s2 ∧ r.s2 ≤ r.e2 ∧
  r.d3 = r.d2 + (r.e2 - r.s2) ∧ r.e2 ≤ r.s3 ∧ r.s3 ≤ r.e3 ∧ fb = r.d3 + (r.e3 - r.s3) ∧
  r.e0 % 8 = 0 ∧ r.s1 % 8 = 0 ∧ r.e1 % 8 = 0 ∧ r.s2 % 8 = 0 ∧ r.e2 % 8 = 0 ∧ r.s3 % 8 = 0 ∧ r.e3 % 8 = 0

instance (r : Regs) (fb : Nat) : Decidable (RegsOk r fb) := by unfold RegsOk; infer_instance

/-- **A readable message's words are the front's** at every layout with ok regions (`layoutWord_local` at `y`):
its front offset is aligned, its words lie in the front and map back to its raw words. -/
theorem wordAt_local (y : Layout) (hy : RegsOk (regsOf y) y.frontBytes) {m : Nat × Nat}
    (kept : allowedAt y m) (nonzero : m.2 ≠ 0) {j : Nat} (hj : j < m.2/8) :
    localOffAt y m.1 % 8 = 0 ∧ localOffAt y m.1/8+j < y.frontBytes/8 ∧
    wordAt y (localOffAt y m.1/8+j) = m.1/8+j := by
  unfold allowedAt at kept
  unfold localOffAt wordAt
  generalize regsOf y = r at *
  generalize y.frontBytes = fb at *
  obtain ⟨e0, s1, e1, d1, s2, e2, d2, s3, e3, d3⟩ := r
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, a0, a1, a2, a3, a4, a5, a6⟩ := hy
  dsimp only at *
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  rcases ranges with h | h | h | h <;> split_ifs <;> omega

/-- The H(0) layout's regions are ok. -/
theorem regsOk_H : RegsOk (regsOf layoutH) layoutH.frontBytes := by decide

/-! ## The H(0) caps and the front interface -/

/-- **The H(0) cap words**: level `i`'s cap at tape word `5 + off/8`, `off` its byte offset in the H(0) raw proof
(`824`, `57352`, `109752`; `capWH_sched` checks them against the H(0) schedule). Levels past `2` are unread. -/
def capWH : ℕ → ℕ
  | 0 => 108
  | 1 => 5234
  | _ => 8830

/-- **The caps' byte offsets in a raw proof** `(level, offset)`, in schedule order, the walk starting at `off`. -/
def capOffs (L : List V.Lev) : List V.Item → Nat → List (Nat × Nat)
  | [], _ => []
  | .cap i :: r, off => (i, off) :: capOffs L r (off + V.bytesI L (.cap i))
  | it :: r, off => capOffs L r (off + V.bytesI L it)

/-- **The H(0) cap words are the H(0) schedule's.** -/
theorem capWH_sched :
    (capOffs P17H.levs (sched6H P17H) (hdrLen P17H)).map (fun e => (e.1, 5 + e.2 / 8)) =
      [(0, capWH 0), (1, capWH 1), (2, capWH 2)] := by
  rw [sched6H_P17H_eq]
  decide +kernel

/-- **The front is ready** at the layout `y`, the schedule map `schedOf` at `sh` and the cap words `capW`
(`FrontReady` at its slots): the three levels' rows the log holds under the raw proof's caps are at `wB6 i`, the
chain's answers at `ansB`, and the raw proof's front words (`wordAt y`) at `denseBase`. -/
def FrontReadyAt (y : Layout) (schedOf : Shape → List V.Item) (sh : Shape) (capW : ℕ → ℕ)
    (M : Mem) (raw : Proof) (L : Log) : Prop :=
  (∀ i < 3, ∀ p < 2^ht6 i, ∀ t < occ6 i,
    rdK M (wB6 i+occ6 i*p+t) = (rows6 i L (capOf6 raw (8 * (capW i - 5)) (lv6 i)) p).getD t 0) ∧
  (∀ p < nChAt schedOf sh, ∀ a, fmAns (fsQAt schedOf sh raw) zeroDL L p = some a → ∀ m < 4,
    rd M (ansB+4*p+m) = (packBytes a.toList).getD m 0) ∧
  (∀ j < y.frontBytes / 8, rd M (denseBase+j) = (packBytes raw.data.toList).getD (wordAt y j) 0)

/-- **The H(0) front is ready** (`FrontReadyAt` at the H(0) layout, schedule map, shape and cap words). -/
abbrev FrontReadyH : Mem → Proof → Log → Prop := FrontReadyAt layoutH sched6H P17H capWH

end Multiproof.SmallCaps
