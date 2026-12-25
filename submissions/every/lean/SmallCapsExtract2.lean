-- New for M-c3x (C7 stage 2, item 2): the extractor's program at the stage-2 layout (140,660-byte compact proofs,
-- 165,408-byte raw proofs, the stage-2 message map `msg2`). Copies of `SmallCapsExtractLayout` and
-- `SmallCapsExtractProgram`'s compact branch and of `Lvm6XFill18`'s table; nothing existing is changed.
import SmallCapsExtractProgram
import SmallCapsResourceFrontSize
import SmallCapsMsg2
import SmallCapsFallback2

/-!
# The extractor at stage 2

Stage 2 moves region 1's end from 61,944 to 52,656; everything behind it lies 6,128 bytes earlier in the raw proof,
and the openings (regions 2, 3 and the tail) keep their sizes. So the compact front keeps the shifts 50,400 /
82,784 / 103,200 of `localOffset`, with the region bounds of the stage-2 layout (`SmallCapsS2V.layout2`'s
`frames`):

| region | raw bytes | front bytes |
|---|---|---|
| 1 | [0, 52656) | same |
| 2 (opening 0's tail part) | [103056, 103696) | [52656, 53296) |
| 3 | [136080, 144632) | [53296, 61848) |
| tail | [165048, 165408) | [61848, 62208) |

* **`localOffset2`**, **`layoutWord2`**, **`allowedMsg2`**, **`msgs2_kept`** (every stage-2 message lies in a kept
  region, `decide +kernel`), **`layoutWord2_local`**.
* **`compactMsg2`**, **`chainEntry2`**, **`chainTable2`**, **`chainCut2`** (= `nCh2 − 9`: the nine tail rounds),
  **`compactTable2`**, **`ckCopies2`**/**`sdCk2`** (the checkpoint at `ckByte2`), **`compactChain2`**.
* **`capW2`** (a level's cap as a raw tape word, from `vS2`'s schedule), **`compactCapBase2`**.
* **`recoverPacked2`** (stored words, then the 739 coded fields at `streamBase2`), **`compactFront2`**.
* The fill: **`ND2`** (the opening's first event at stage 2), **`reqs2`** (today's requests with the event
  index moved from `ND` to `ND2`; the openings are unchanged), **`srcsD2`**, **`fillTab2`**,
  **`relocatedSource2`**, **`layeredFillTab2`**, **`layeredFill2`**.
* **`layeredDec2`**, **`layeredIR2`**, **`layeredExt2`**: today's assembly with the compact branch, the parse size
  and the fill replaced; the fallback branch at stage 2 (M-c7e: `fallbackFront2`, `checkFallbackSize2` at
  268,352 bytes, front words at `layoutWord2`, chain `chainTable2`, caps `capW2`); `descentBody` and `layeredOut`
  are today's (the descent reads the
  fill destinations `FDep` and the caps' rows, whose geometry `vS2.levs = P17.levs` keeps).
-/

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Multiproof.SmallCaps
open Multiproof.SmallCaps2 (vS2 msgs2 msg2 nCh2 packedBytes2 minPackedBytes2 isCompactSize2 ckByte2 ckChain2
  streamBase2 frontSlots2 staticSlots2 codedSlots2)
open ShortFrontAligned (recoverList denseChainK denseBase)

/-! ## The layout -/

def localOffset2 (off : Nat) : Nat :=
  if off < 52656 then off
  else if off < 103696 then off - 50400
  else if off < 144632 then off - 82784
  else off - 103200

/-- The raw word of front word `j` at stage 2. -/
def layoutWord2 (j : Nat) : Nat :=
  if j < 6582 then j
  else if j < 6662 then j + 6300
  else if j < 7731 then j + 10348
  else j + 12900

def allowedMsg2 (m : Nat × Nat) : Prop :=
  m.2 = 0 ∨ (m.1 % 8 = 0 ∧ m.2 % 8 = 0 ∧
    ((m.1+m.2 ≤ 52656) ∨
      (103056 ≤ m.1 ∧ m.1+m.2 ≤ 103696) ∨
      (136080 ≤ m.1 ∧ m.1+m.2 ≤ 144632) ∨
      (165048 ≤ m.1 ∧ m.1+m.2 ≤ 165408)))

instance (m : Nat × Nat) : Decidable (allowedMsg2 m) := by
  unfold allowedMsg2
  infer_instance

-- M-hr: the messages' check and their count in one kernel evaluation of `msgs2` (`nCh2_eq` reads the count).
theorem msgs2_checks : msgs2.all (fun m => decide (allowedMsg2 m)) = true ∧ msgs2.length = 891 := by
  decide +kernel

/-- **Every stage-2 message lies in a region the compact front keeps.** -/
theorem msgs2_kept : msgs2.all (fun m => decide (allowedMsg2 m)) = true :=
  msgs2_checks.1

theorem layoutWord2_local {m : Nat × Nat} (kept : allowedMsg2 m) (nonzero : m.2 ≠ 0)
    {j : Nat} (hj : j < m.2/8) :
    localOffset2 m.1 % 8 = 0 ∧ localOffset2 m.1/8+j < 7776 ∧
    layoutWord2 (localOffset2 m.1/8+j) = m.1/8+j := by
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  rcases ranges with h | h | h | h
  · have h₁ : m.1 < 52656 := by omega
    have h₂ : m.1 / 8+j < 6582 := by omega
    simp [localOffset2, h₁, layoutWord2, h₂, ha]
    omega
  · have a : ¬ m.1 < 52656 := by omega
    have b : m.1 < 103696 := by omega
    have x : ¬ (m.1-50400)/8+j < 6582 := by omega
    have y : (m.1-50400)/8+j < 6662 := by omega
    simp [localOffset2, a, b, layoutWord2, x, y]
    omega
  · have a : ¬ m.1 < 52656 := by omega
    have b : ¬ m.1 < 103696 := by omega
    have c : m.1 < 144632 := by omega
    have x : ¬ (m.1-82784)/8+j < 6582 := by omega
    have y : ¬ (m.1-82784)/8+j < 6662 := by omega
    have z : (m.1-82784)/8+j < 7731 := by omega
    simp [localOffset2, a, b, c, layoutWord2, x, y, z]
    omega
  · have a : ¬ m.1 < 52656 := by omega
    have b : ¬ m.1 < 103696 := by omega
    have c : ¬ m.1 < 144632 := by omega
    have x : ¬ (m.1-103200)/8+j < 6582 := by omega
    have y : ¬ (m.1-103200)/8+j < 6662 := by omega
    have z : ¬ (m.1-103200)/8+j < 7731 := by omega
    simp [localOffset2, a, b, c, layoutWord2, x, y, z]
    omega

/-! ## The chain scan -/

def compactMsg2 (p : Nat) : Nat × Nat :=
  let m := msg2 p
  (if m.2 = 0 then 0 else localOffset2 m.1, m.2)

def chainEntry2 (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0]
  else [toWord (32+(compactMsg2 p).2), toWord (5+(compactMsg2 p).1/8), 0, 0]

def chainTable2 : List Word := (List.range (nCh2+1)).flatMap chainEntry2

theorem nCh2_eq : nCh2 = 892 := by
  rw [show nCh2 = msgs2.length + 1 from rfl, msgs2_checks.2]

/-- The chain positions from `chainCut2` on are the nine tail rounds (derived words only). -/
def chainCut2 : Nat := 883

theorem chainCut2_eq : chainCut2 + 9 = nCh2 := by rw [nCh2_eq] <;> rfl

def compactTable2 : List Word := (List.range (chainCut2+1)).flatMap chainEntry2

theorem chainTable2_prefix_length (n : Nat) : ((List.range n).flatMap chainEntry2).length = 4*n := by
  have each : ∀ p, (chainEntry2 p).length = 4 := fun p => by unfold chainEntry2; split <;> rfl
  rw [List.length_flatMap]
  simp only [each, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

theorem compactTable2_length : compactTable2.length = 4*(chainCut2+1) :=
  chainTable2_prefix_length _

def ckTl2 : Nat := 32+(compactMsg2 (ckChain2+1)).2

def ckOff2 : Nat := 5+(compactMsg2 (ckChain2+1)).1/8

/-- The checkpoint's four tape words at stage 2. -/
def ckCopies2 : List (Bool × Nat × Nat) :=
  [(false, 5 + ckByte2/8, hB), (false, 5 + ckByte2/8 + 1, hB + 1), (false, 5 + ckByte2/8 + 2, hB + 2),
    (false, 5 + ckByte2/8 + 3, hB + 3)]

def sdCk2 : XIR := cpsIR ckCopies2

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

/-- **The chain scan of a compact stage-2 proof** at concrete `pL`, and its register-indirect form. -/
def compactChain2At (pL : Nat) : XIR :=
  denseChainK pL chainCut2 compactTable2 sdCk2 (ckChain2+1) ckTl2 ckOff2

def compactChain2 : XIR :=
  denseChainKReg chainCut2 compactTable2 sdCk2 (ckChain2+1) ckTl2 ckOff2

/-! ## The caps and the front -/

/-- Level `i`'s cap as a raw tape word at stage 2: `5 + off/8`, `off` its byte offset in the raw proof. -/
def capW2 (i : Nat) : Nat :=
  5 + (Lvm6.V.hdrLen vS2 +
    Lvm6.V.bytesOf Lvm6.Ride.L17 (vS2.sched.takeWhile fun it => decide (it ≠ Lvm6.V.Item.cap i))) / 8

def compactCapBase2 (i : Nat) : Nat :=
  let j := localOffset2 (8*(capW2 i-5))/8
  5+(frontSlots2.getD j (0,0)).1/8

/-- Restore the stored words, then decode the coded fields (stage 2). -/
def recoverPacked2 : XIR := .seq (recoverList staticSlots2) (NonceCode.decodeFront streamBase2 codedSlots2)

def compactFront2At (pL : Nat) : XIR :=
  layeredFront pL recoverPacked2 (compactChain2At pL) compactCapBase2

def compactFront2 : XIR :=
  .seq (idxIR4Reg bX6) (.seq recoverPacked2 (.seq resetDense (.seq compactChain2 (layeredReadsReg compactCapBase2))))

/-! ## Structural equivalence of `compactChain2` / `compactFront2` with `compactChain2At pL` / `compactFront2At pL` -/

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

theorem subst_compactChain2 (pL : Nat) : SubstPosL pL compactChain2 (compactChain2At pL) :=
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

theorem subst_compactFront2 (pL : Nat) : SubstPosL pL compactFront2 (compactFront2At pL) :=
  .seq (subst_idxIR4 bX6 pL)
    (.seq (.refl _) (.seq (.refl _) (.seq (subst_compactChain2 pL) (subst_layeredReads pL compactCapBase2))))

private theorem writesB_recoverList (i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ∀ xs : List ((Nat × Nat) × Nat), writesB (recoverList xs) i = false
  | [] => by rcases hi with rfl | rfl <;> rfl
  | x :: xs => by
    have hslot : writesB (ShortFrontAligned.recoverSlot x.2 x.1) i = false := by
      unfold ShortFrontAligned.recoverSlot ShortFrontAligned.recoverWord ShortFrontAligned.joinedWord
      dsimp only
      rcases hi with rfl | rfl <;> (split <;> split <;> rfl)
    change (writesB (ShortFrontAligned.recoverSlot x.2 x.1) i || writesB (recoverList xs) i) = false
    rw [hslot, writesB_recoverList i hi xs]; rfl

private theorem writesB_decodeList (base i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ∀ xs : List (NonceCode.Spec × Nat), writesB (NonceCode.decodeList base xs) i = false
  | [] => by rcases hi with rfl | rfl <;> rfl
  | x :: xs => by
    have hslot : writesB (NonceCode.decodeSlot base x.1 x.2) i = false := by
      rcases hi with rfl | rfl <;> rfl
    change (writesB (NonceCode.decodeSlot base x.1 x.2) i || writesB (NonceCode.decodeList base xs) i) = false
    rw [hslot, writesB_decodeList base i hi xs]; rfl

private theorem writesB_storesIR (i : Nat) (hi : i = rPosL ∨ i = rPosL1) :
    ∀ (b : Nat) (ws : List Word), writesB (storesIR b ws) i = false
  | _, [] => by rcases hi with rfl | rfl <;> rfl
  | b, _ :: ws => by
    have h1 : writesB (.seq (.blk [.const rAd4 (toWord b), .const rKd 0]) (.store rAd4 rKd)) i = false := by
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

/-! ## The fallback branch at stage 2 (M-c7e, item C: the fallback form at 268,352 bytes) -/

/-- The front words of a stage-2 fallback proof: front word `i` is the raw proof's word `layoutWord2 i`. -/
def fallbackSlots2 : List ((Nat × Nat) × Nat) :=
  (List.range 7776).map fun i => ((8*layoutWord2 i, 8), i)

def recoverFallback2 : XIR := recoverList fallbackSlots2

/-- The chain scan of a stage-2 fallback proof: from the seed (the proof carries every word). -/
def fallbackChain2 : XIR := ShortFrontAligned.denseChain (posL answerFallbackBytes2) nCh2 chainTable2 sd6

def fallbackFront2 : XIR := layeredFront (posL answerFallbackBytes2) recoverFallback2 fallbackChain2 capW2

/-- The range + fallback size test and dynamic `posL` calculation at stage 2 (`[76,424, 146,132] ∪ {268,352}`). -/
def checkFallbackSize2 : XIR :=
  .blk ([.const rK (toWord minPackedBytes2), .op .ltu rT rLen rK,
    .const rK (toWord packedBytes2), .op .ltu rK rK rLen,
    .op .or rT rT rK, .const rK 0, .op .eq rIsSz rT rK,
    .const rK (toWord answerFallbackBytes2), .op .eq rK rLen rK,
    .op .or rB0 rIsSz rK] ++ wCntPs ++
    [.op .add rPosL rPos rCnt, .op .add rPosL1 rPosL cOne])

theorem sizeIR_check2 : sizeIR checkFallbackSize2 = 39 := rfl

/-! ## The fill -/

/-- **The sources of the stage-2 replay's events**, from π offset `hdrLen` and chain position 1. -/
def srcsD2 : List Src :=
  srcsOp (V.capOfL vS2.levs) (V.occL vS2.levs) tPD [] (V.widths vS2.sched) (Lvm6.V.hdrLen vS2) 1
    (opsOf vS2.levs vS2.sched)

/-- The opening's first event in the stage-2 history. -/
def ND2 : Nat := (opsOf vS2.levs vS2.sched).length - opsG.length

/-- **The requests at stage 2**: today's, with the opening's first event at `ND2`. -/
def reqs2 : List (Nat × Nat) := reqs.map fun r => (r.1 - ND + ND2, r.2)

def fillTab2 : List (Bool × Nat × Nat) := reqs2.flatMap fun r ↦ cpOf (srcsD2.getD r.1 default) r.2

def relocatedSource2 (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (true,denseBase+localOffset2 (8*(e.2.1-5))/8,e.2.2)

def layeredFillTab2 : List (Bool × Nat × Nat) := fillTab2.map relocatedSource2

def layeredFill2 : XIR := cpsIR layeredFillTab2

/-! ## The program -/

def layeredDec2 (desc : XIR) : XIR :=
  .seq (.ite rIsSz compactFront2 fallbackFront2) (.seq layeredFill2 (.seq desc layeredOut))

def layeredIR2 (desc : XIR) : XIR :=
  .seq (parseIR packedBytes2) (.ite rIsK
    (.seq checkFallbackSize2 (.ite rB0 (layeredDec2 desc) (.blk [])))
    wIR)

def layeredExt2 (desc : XIR) : XProg := toProg mem6 mpwX (layeredIR2 desc)

end Multiproof.SmallCapsX2
