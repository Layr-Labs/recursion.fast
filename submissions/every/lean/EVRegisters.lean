import EVCheckpoint

set_option autoImplicit false
set_option maxRecDepth 24000
namespace EVFullFill.Recovery

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Multiproof Multiproof.SmallCaps Multiproof.SmallCaps2
open ShortFrontAligned (recoverList denseChainK denseBase)
open EvChain (chainCut2)
open EVFillWire (layeredFillEV)

/-- Unused user registers holding `posL π.size` and `posL π.size + 1` for unpadded compact proofs. -/
def rPosL : Nat := 181
def rPosL1 : Nat := 182

/-- Register-indirect substitution of `toWord pL` (`r1`) and `toWord (pL + 1)` (`r2`). -/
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

theorem forall₂_writes_iff {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} {i : Nat} :
    ∀ {ps qs : List Prim}, List.Forall₂ (SubstPrim r1 w1 r2 w2) ps qs →
    ((∃ p ∈ ps, p.dst = i) ↔ (∃ q ∈ qs, q.dst = i))
  | [], [], .nil => by simp
  | p :: ps, q :: qs, .cons hp hps => by
    simp only [List.mem_cons, exists_eq_or_imp, hp.dst_eq, forall₂_writes_iff hps]

theorem forall₂_wf_iff {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word} :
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

theorem iterL_subst_eq {r1 : Nat} {w1 : Word} {r2 : Nat} {w2 : Word}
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

/-- Computable `Writes` check for fast structural non-interference proofs. -/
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

/-! ## Register-indirect `idxIR4`, `denseChainK`, and `layeredReads` -/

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

def startPsKReg (P0 tl off : Nat) : List Prim :=
  [.op .or rWp rPosL1 rPosL1, .const rEo 0, .const rPi (toWord P0), .const rTl (toWord tl),
   .const rTh 4, .const rTo (toWord off), .const rMt 0]

def denseChainKReg (N : Nat) (tab : List Word) (sd : XIR) (P0 tl off : Nat) : XIR :=
  .seq (.seq denseCntReg (.seq (storesIR chB tab) (.seq sd (.blk (startPsKReg P0 tl off)))))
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


def compactChain2 : XIR :=
  denseChainKReg chainCut2 compactTable2 sdCk2 (ckChain2+1) ckTl2 ckOff2

def compactFront2At (pL : Nat) : XIR :=
  layeredFront pL recoverPacked2 (compactChain2At pL) compactCapBase2

def compactFront2 : XIR :=
  .seq (idxIR4Reg bX6) (.seq recoverPacked2 (.seq resetDense (.seq compactChain2 (layeredReadsReg compactCapBase2))))

/-! ## Structural equivalence of `compactChain2` / `compactFront2` with `compactChain2At pL` / `compactFront2At pL` -/

abbrev SubstPosL (pL : Nat) : XIR → XIR → Prop :=
  SubstXIR rPosL (toWord pL) rPosL1 (toWord (pL + 1))

theorem subst_readAt (d pL : Nat) : SubstPosL pL (readAtReg d rPosL) (readAt d pL) :=
  .seq (.blk (.cons (.sub1 rA) .nil)) (.refl _)

theorem subst_denseReadAt (d pL : Nat) :
    SubstPosL pL (denseReadAtReg d rPosL) (ShortFrontAligned.denseReadAt d pL) :=
  .seq (.blk (.cons (.sub1 rA) .nil)) (.refl _)

theorem subst_idxIR4 (bX pL : Nat) : SubstPosL pL (idxIR4Reg bX) (idxIR4 bX pL) :=
  .seq
    (.seq (.seq (.blk (.cons (.sub2 rP) (.cons (.refl _) .nil))) (subst_readAt rN pL)) (.refl _))
    (.seq (.seq (subst_readAt rN pL) (.refl _))
      (.loopK _ _ _ (.seq (.seq (.seq (.refl _) (subst_readAt rNS pL)) (.refl _)) (.refl _))))

theorem subst_compactChain2 (pL : Nat) : SubstPosL pL compactChain2 (compactChain2At pL) :=
  .seq
    (.seq
      (.seq (.seq (.seq (.blk (.cons (.sub2 rP) .nil)) (subst_denseReadAt rN pL)) (.refl _))
        (.blk (.cons (.sub2 rKd) (.cons (.refl _) .nil))))
      (.seq (.refl _) (.seq (.refl _)
        (.blk (.cons (.sub2 rWp) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _)
          (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil)))))))))))
    (.refl _)

theorem subst_readLook (projected : Bool) (bX pL : Nat) :
    SubstPosL pL (readLookReg projected bX) (Multiproof.TruncatedMerkle.readLook projected bX pL) := by
  cases projected <;> exact .seq (.seq (subst_readAt rN pL) (.refl _)) (.refl _)

theorem subst_readNode (projected : Bool) (bX pL : Nat) :
    SubstPosL pL (readNodeReg projected bX) (Multiproof.TruncatedMerkle.readNode projected bX pL) :=
  .ite _ (.seq (subst_readLook projected bX pL) (.refl _)) (.refl _)

theorem subst_walkPath (bX pL : Nat) :
    ∀ (projected : Bool) (n : Nat),
      SubstPosL pL (walkPathReg bX projected n) (Multiproof.TruncatedMerkle.walkPath bX pL projected n)
  | _, 0 => .refl _
  | projected, n + 1 =>
    .seq (.refl _) (.seq (subst_readNode projected bX pL) (subst_walkPath bX pL true n))

theorem subst_readLeaf (mode : Bool) (bX pL : Nat) :
    SubstPosL pL (readLeafReg mode bX) (Multiproof.TruncatedMerkle.readLeaf mode bX pL) :=
  .seq (.refl _) (.ite _ (.seq (subst_readLook mode bX pL) (.refl _)) (.refl _))

theorem subst_read6IR (i bX pL capW wB : Nat) :
    SubstPosL pL (read6IRReg i bX capW wB) (read6IR i bX pL capW wB) :=
  .seq (.refl _) (.loopK _ _ _
    (.seq (.refl _) (.seq (.refl _)
      (.seq (subst_walkPath bX pL false _)
        (.seq (subst_readLeaf _ bX pL) (.refl _))))))

theorem subst_layeredReads (pL : Nat) (caps : Nat → Nat) :
    SubstPosL pL (layeredReadsReg caps) (layeredReads pL caps) :=
  .seq (subst_read6IR 0 bX6 pL (caps 0) (wB6 0))
    (.seq (subst_read6IR 1 bX6 pL (caps 1) (wB6 1)) (subst_read6IR 2 bX6 pL (caps 2) (wB6 2)))

theorem subst_compactFront2 (pL : Nat) : SubstPosL pL compactFront2 (compactFront2At pL) :=
  .seq (subst_idxIR4 bX6 pL)
    (.seq (.refl _) (.seq (.refl _) (.seq (subst_compactChain2 pL) (subst_layeredReads pL compactCapBase2))))

theorem writesB_recoverList (i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ∀ xs : List ((Nat × Nat) × Nat), writesB (recoverList xs) i = false
  | [] => by rcases hi with rfl | rfl <;> rfl
  | x :: xs => by
    have hslot : writesB (ShortFrontAligned.recoverSlot x.2 x.1) i = false := by
      unfold ShortFrontAligned.recoverSlot ShortFrontAligned.recoverWord ShortFrontAligned.joinedWord
      dsimp only
      rcases hi with rfl | rfl <;> (split <;> split <;> rfl)
    change (writesB (ShortFrontAligned.recoverSlot x.2 x.1) i || writesB (recoverList xs) i) = false
    rw [hslot, writesB_recoverList i hi xs]; rfl

theorem writesB_decodeList (base i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ∀ xs : List (NonceCode.Spec × Nat), writesB (NonceCode.decodeList base xs) i = false
  | [] => by rcases hi with rfl | rfl <;> rfl
  | x :: xs => by
    have hslot : writesB (NonceCode.decodeSlot base x.1 x.2) i = false := by
      rcases hi with rfl | rfl <;> rfl
    change (writesB (NonceCode.decodeSlot base x.1 x.2) i || writesB (NonceCode.decodeList base xs) i) = false
    rw [hslot, writesB_decodeList base i hi xs]; rfl

theorem writesB_storesIR (i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ∀ (b : Nat) (ws : List Word), writesB (storesIR b ws) i = false
  | _, [] => by rcases hi with rfl | rfl <;> rfl
  | b, _ :: ws => by
    have _h1 : writesB (.seq (.blk [.const rAd4 (toWord b), .const rKd 0]) (.store rAd4 rKd)) i = false := by
      rcases hi with rfl | rfl <;> rfl
    change (writesB (.seq (.blk [.const rAd4 (toWord b), .const rKd _]) (.store rAd4 rKd)) i ||
      writesB (storesIR (b + 1) ws) i) = false
    rw [show writesB (.seq (.blk [.const rAd4 (toWord b), .const rKd _]) (.store rAd4 rKd)) i = false by
      rcases hi with rfl | rfl <;> rfl, writesB_storesIR i hi (b + 1) ws]; rfl

theorem not_writes_compactChain2At (pL i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ¬ Writes (compactChain2At pL) i := by
  apply not_writes_of_writesB
  have hs := writesB_storesIR i hi chB compactTable2
  rcases hi with rfl | rfl
  · change (writesB (ShortFrontAligned.denseCnt pL) rPosL ||
      (writesB (storesIR chB compactTable2) rPosL ||
        (writesB sdCk2 rPosL || writesB (.blk (startPsK pL (ckChain2+1) ckTl2 ckOff2)) rPosL)) ||
      writesB (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (ShortFrontAligned.denseWord chainCut2)) rPosL) = false
    rw [hs]; rfl
  · change (writesB (ShortFrontAligned.denseCnt pL) rPosL1 ||
      (writesB (storesIR chB compactTable2) rPosL1 ||
        (writesB sdCk2 rPosL1 || writesB (.blk (startPsK pL (ckChain2+1) ckTl2 ckOff2)) rPosL1)) ||
      writesB (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (ShortFrontAligned.denseWord chainCut2)) rPosL1) = false
    rw [hs]; rfl

theorem not_writes_compactFront2At (pL i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ¬ Writes (compactFront2At pL) i := by
  have hr : writesB recoverPacked2 i = false := by
    have h1 := writesB_recoverList i hi staticSlots2
    have h2 := writesB_decodeList streamBase2 i hi codedSlots2
    rcases hi with rfl | rfl
    · change (writesB (recoverList staticSlots2) rPosL ||
        (writesB (.blk [.const NonceCode.rP 0]) rPosL ||
          writesB (NonceCode.decodeList streamBase2 codedSlots2) rPosL)) = false
      rw [h1, h2]; rfl
    · change (writesB (recoverList staticSlots2) rPosL1 ||
        (writesB (.blk [.const NonceCode.rP 0]) rPosL1 ||
          writesB (NonceCode.decodeList streamBase2 codedSlots2) rPosL1)) = false
      rw [h1, h2]; rfl
  have hc := not_writes_compactChain2At pL i hi
  have hi_idx : ¬ Writes (idxIR4 bX6 pL) i :=
    not_writes_of_writesB (by rcases hi with rfl | rfl <;> rfl)
  have hi_rst : ¬ Writes resetDense i :=
    not_writes_of_writesB (by rcases hi with rfl | rfl <;> rfl)
  have hi_rds : ¬ Writes (layeredReads pL compactCapBase2) i :=
    not_writes_of_writesB (by rcases hi with rfl | rfl <;> rfl)
  simp only [compactFront2At, layeredFront, Writes, not_or]
  exact ⟨hi_idx, not_writes_of_writesB hr, hi_rst, hc, hi_rds⟩

theorem chainTable_length_le : chainTable.length = 4484 := by
  rw [chainTable_length, nCh6_P17]

theorem compactTable2_le : compactTable2.length ≤ chainTable.length := by
  rw [compactTable2_length, chainTable_length_le]
  decide

theorem compact_chain2At (pL : Nat) : FrontChain (compactChain2At pL) where
  wf := ShortFrontAligned.wf_denseChainK _ _ _ _ _ _ (wf_cpsIR _)
  noOut := ShortFrontAligned.hasOut_denseChainK _ _ _ _ _ _ (hasOut_cpsIR _)
  cost := fun t => (ShortFrontAligned.cost_denseChainK_le _ _ _ _ _ _ _ t).trans (by
    have := cost_cpsIR t ckCopies2
    have h4 : ckCopies2.length = 4 := rfl
    have := compactTable2_le
    unfold sdCk2
    omega)
  size := (ShortFrontAligned.size_denseChainK_le ..).trans (by
    have := sizeIR_cpsIR ckCopies2
    have h4 : ckCopies2.length = 4 := rfl
    have := compactTable2_le
    unfold sdCk2
    omega)

/-- The stage-2 chain scan has today's chain facts (its table is shorter than today's full table). -/
theorem compact_chain2 : FrontChain compactChain2 where
  wf := (subst_compactChain2 (posL packedBytes2)).wf_iff.mpr (compact_chain2At (posL packedBytes2)).wf
  noOut := ((subst_compactChain2 (posL packedBytes2)).hasOut_eq).trans (compact_chain2At (posL packedBytes2)).noOut
  cost := fun t => by
    rw [(subst_compactChain2 (posL packedBytes2)).cost_eq t]
    exact (compact_chain2At (posL packedBytes2)).cost t
  size := by
    rw [(subst_compactChain2 (posL packedBytes2)).sizeIR_eq]
    exact (compact_chain2At (posL packedBytes2)).size

theorem wf_layeredReads (pos : Nat) (cap : Nat → Nat) : WF (layeredReads pos cap) :=
  ⟨wf_read6IR ..,wf_read6IR ..,wf_read6IR ..⟩

theorem wf_layeredFront (pos : Nat) (R : XIR) (ok : FrontRecover R) (C : XIR) (chain : FrontChain C)
    (cap : Nat → Nat) : WF (layeredFront pos R C cap) :=
  ⟨wf_idxIR4 ..,ok.wf,wf_reset,chain.wf,wf_layeredReads pos cap⟩

theorem wf_compactFront2At (pL : Nat) : WF (compactFront2At pL) :=
  wf_layeredFront pL recoverPacked2 packed_front2 (compactChain2At pL) (compact_chain2At pL) compactCapBase2

theorem wf_compactFront2 : WF compactFront2 :=
  (subst_compactFront2 (posL packedBytes2)).wf_iff.mpr (wf_compactFront2At (posL packedBytes2))

private theorem noOut_layeredFront (pos : Nat) (R : XIR) (ok : FrontRecover R) (C : XIR)
    (chain : FrontChain C) (cap : Nat → Nat) : hasOut (layeredFront pos R C cap) = false := by
  simp only [layeredFront,layeredReads,hasOut,ok.noOut,chain.noOut, read6IR, Multiproof.TruncatedMerkle.hasOut_projectedReadIR]
  rfl

theorem noOut_compactFront2 : hasOut compactFront2 = false :=
  ((subst_compactFront2 (posL packedBytes2)).hasOut_eq).trans
    (noOut_layeredFront (posL packedBytes2) recoverPacked2 packed_front2
      (compactChain2At (posL packedBytes2)) (compact_chain2At (posL packedBytes2)) compactCapBase2)


theorem semXIR_compactFront2_eq (I : Array Word) (s : St) (pL : Nat) (inv : Inv s.M)
    (h0 : rd s.M rPosL = toWord pL) (h1 : rd s.M rPosL1 = toWord (pL + 1)) :
    semXIR I compactFront2 s = semXIR I (compactFront2At pL) s :=
  ((subst_compactFront2 pL).sem_bounds (by decide : rPosL < regs) (by decide : rPosL1 < regs) I 0
    (wf_compactFront2At pL) (not_writes_compactFront2At pL rPosL (Or.inl rfl))
    (not_writes_compactFront2At pL rPosL1 (Or.inr rfl)) s inv h0 h1).1

theorem boundsOk_compactFront2_iff (I : Array Word) (t : Nat) (s : St) (pL : Nat) (inv : Inv s.M)
    (h0 : rd s.M rPosL = toWord pL) (h1 : rd s.M rPosL1 = toWord (pL + 1)) :
    BoundsOk I t compactFront2 s ↔ BoundsOk I t (compactFront2At pL) s :=
  ((subst_compactFront2 pL).sem_bounds (by decide : rPosL < regs) (by decide : rPosL1 < regs) I t
    (wf_compactFront2At pL) (not_writes_compactFront2At pL rPosL (Or.inl rfl))
    (not_writes_compactFront2At pL rPosL1 (Or.inr rfl)) s inv h0 h1).2

attribute [local irreducible] recoverPacked2 compactChain2 compactChain2At

theorem compactFront2_cost (t : Nat) : cost compactFront2 t ≤ 450000000000+2700*t := by
  rw [(subst_compactFront2 (posL packedBytes2)).cost_eq t]
  have c := (compact_chain2At (posL packedBytes2)).cost t
  rw [chainTable_length_le] at c
  have r : cost (layeredReads (posL packedBytes2) compactCapBase2) t = 166513999916 := by
    simp only [layeredReads,cost,cost_read6IR]
    norm_num [readCost6]
  have recCost := cost_recoverPacked2 t
  have reset : cost resetDense t = 5 := rfl
  unfold compactFront2At
  simp only [layeredFront,cost,reset,r,cost_idxIR4]
  omega


theorem compactTable_words : compactTable2.length = 4428 := by
  rw [compactTable2_length]
  rfl

theorem noOut_outs : ∀ (P : XIR) (t : Nat), hasOut P = false → outs P t = 0
  | .blk _, _, _ => rfl
  | .load .., _, _ => rfl
  | .store .., _, _ => rfl
  | .input .., _, _ => rfl
  | .out _, _, h => by contradiction
  | .seq p q, t, h => by
    have e : hasOut p = false ∧ hasOut q = false := Bool.or_eq_false_iff.mp h
    rw [outs,noOut_outs p t e.1,noOut_outs q t e.2]
  | .ite _ p q, t, h => by
    have e : hasOut p = false ∧ hasOut q = false := Bool.or_eq_false_iff.mp h
    simp only [outs,noOut_outs p t e.1,noOut_outs q t e.2,max_self]
  | .loopK _ _ _ p, t, h => by simp only [outs,noOut_outs p t h,Nat.mul_zero]
  | .loopT _ _ _ p, t, h => by simp only [outs,noOut_outs p t h,Nat.mul_zero]

theorem outs_compactFront2_zero (t : Nat) : outs compactFront2 t = 0 :=
  noOut_outs _ t noOut_compactFront2

open Multiproof.TruncatedMerkle (logicalAnswer)
theorem reg_checkpoint_to_fill (c : Digest) (p front0 front raw : Proof) (L : Log) (s : St)
    (hs : isCompactSize2 p.size) (expanded : expandFront2 p = some front0)
    (filled : Filled2 front0 front) {op : List ByteArray} (rest : SmallCapsS2.Restored front raw op)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (hlabels : (L.map logicalAnswer).Nodup) (inv : Inv s.M) (room : bX6+L.length+L.length ≤ s.M.size)
    (h0 : rd s.M rPosL = toWord (posL p.size)) (h1 : rd s.M rPosL1 = toWord (posL p.size + 1))
    (hSt : ¬ StateHit L) (ck : fmAns (fsQM msgs2 raw) zeroDL L ckChain2 = some (ckOf2 p)) :
    let I := (extractorInput c p L).toArray
    let prep := semXIR I compactFront2 s
    let after := semXIR I layeredFillEV prep
    FrontReady2 prep.M raw L ∧
    (∀ e ∈ actualCopies, rd after.M e.2.2 = cpV (extractorInput c raw L).toArray prep.M e) ∧
    (∀ y, regs ≤ y → y ∉ actualCopies.map (fun e => e.2.2) → rd after.M y = rd prep.M y) ∧
    Inv after.M ∧ after.o = prep.o ∧ after.M.size = prep.M.size := by
  dsimp only
  rw [semXIR_compactFront2_eq _ _ _ inv h0 h1]
  exact from_checkpoint_to_fill c p front0 front raw L s hs expanded filled rest hq ht hlabels inv room hSt ck

end EVFullFill.Recovery
