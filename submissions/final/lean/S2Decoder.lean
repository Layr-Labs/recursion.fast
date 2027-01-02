import PackedBundle0318
import S2RowFold

/-! ## S2Decoder: Complete 2-layer (`Fin 2`, `width = 64` words/row, `quota = ![6684, 224]`) rational XIR decoder.
Reuses ALL generic `(p, n, d, e)` kernels from `PackedBundle0315` and `PackedBundle0318`
(`residual`, `fetch`, `compareWeights`, `dispatch`, `updateCell`, `bump`, `body`, `weights`,
`scanDen`, `divide`, `copyCell`, `retreat`) while keeping ZERO 3-layer `ShortLayer*` imports! -/
namespace Packed674.S2.Decoder2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Lvm6.Balanced Lvm6.Balanced.Solver Lvm6.Balanced.Decoder
open Packed674.S2.RowFold2L (degree2L rounds2L quota2L width2L quota2L_bound)
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

def sampleBase2L : Nat := Samples.base
def sampleStart2L (l : Fin 2) (j : Nat) : Nat := sampleBase2L + j * width2L l
def sampleStop2L (l : Fin 2) : Nat := sampleStart2L l (quota2L l)
def sample2L (l : Fin 2) (M : Mem) (k j : Nat) : K := rdK M (sampleStart2L l j + k)

def capacity2L (l : Fin 2) : Nat := quota2L l + 1
def span2L (l : Fin 2) : Nat := 2 * capacity2L l + 2
def unitIndex2L (l : Fin 2) (side : Bool) : Nat := 2 * quota2L l + side.toNat

theorem limits2L (l : Fin 2) :
    regs ≤ sampleBase2L ∧
    regs ≤ bank false ∧
    regs ≤ bank true ∧
    Rows.positions + 65554 ≤ sampleBase2L ∧
    sampleStop2L l ≤ bank false ∧
    bank false + 2 * capacity2L l + 2 ≤ bank true ∧
    bank true + 2 * capacity2L l + 2 < XB.mem6B ∧
    bank true + 2 * capacity2L l + 2 < 2^64 := by
  fin_cases l <;> decide

theorem start2L_step (l : Fin 2) (j : Nat) : sampleStart2L l (j + 1) = sampleStart2L l j + width2L l := by
  unfold sampleStart2L; rw [Nat.succ_mul]; omega

theorem start2L_mono (l : Fin 2) {i j : Nat} (h : i ≤ j) : sampleStart2L l i ≤ sampleStart2L l j := by
  unfold sampleStart2L; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def Banks2L (l : Fin 2) (M : Mem) (r : Solver.Pair K) : Prop :=
  Padded M (bank false) (capacity2L l) r.1 ∧ Padded M (bank true) (capacity2L l) r.2

theorem Banks2L.frame {l : Fin 2} {M N : Mem} {r : Solver.Pair K} (h : Banks2L l M r)
    (hf : ∀ z, regs ≤ z → rd N z = rd M z) : Banks2L l N r := by
  have hl : regs ≤ bank false := by have := limits2L l; omega
  have hr : regs ≤ bank true := by have := limits2L l; omega
  refine ⟨⟨h.1.1.frame hl hf,
      (congrArg wK (hf _ (by omega))).trans h.1.2.1,
      (congrArg wK (hf _ (by omega))).trans h.1.2.2⟩,
    ⟨h.2.1.frame hr hf,
      (congrArg wK (hf _ (by omega))).trans h.2.2.1,
      (congrArg wK (hf _ (by omega))).trans h.2.2.2⟩⟩

def discrepancies2L (l : Fin 2) : XIR :=
  .seq (residual (bank false) (capacity2L l) 192) (residual (bank true) (capacity2L l) 193)

theorem discrepancies2L_static (l : Fin 2) :
    WF (discrepancies2L l) ∧ NoLoopT (discrepancies2L l) ∧ hasOut (discrepancies2L l) = false ∧
    sizeIR (discrepancies2L l) = 157 ∧ (∀ t, cost (discrepancies2L l) t = 69 + 88 * capacity2L l) ∧
    ∀ i, 38 < i → i ≠ 192 → i ≠ 193 → ¬ Writes (discrepancies2L l) i := by
  have hb := limits2L l
  obtain ⟨wa, la, oa, za, ca, fa⟩ := residual_static (bank false) (capacity2L l) 192 (by omega) (.inl rfl)
  obtain ⟨wb, lb, ob, zb, cb, fb⟩ := residual_static (bank true) (capacity2L l) 193 (by omega) (.inr rfl)
  refine ⟨⟨wa, wb⟩, ⟨la, lb⟩, ?_, ?_, ?_, ?_⟩
  · simp [discrepancies2L, hasOut, oa, ob]
  · simp [discrepancies2L, sizeIR, za, zb]
  · intro t; simp [discrepancies2L, cost, ca, cb]; omega
  · intro i hi ha hb'; exact not_or.mpr ⟨fa i hi ha, fb i hi hb'⟩

theorem discrepancies2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    {a b : Row K} (ha : Stored s.M (bank false) (capacity2L l) a)
    (hb : Stored s.M (bank true) (capacity2L l) b) :
    let v := semXIR I (discrepancies2L l) s
    Inv v.M ∧ rdK v.M 192 = Solver.residual a (rdK s.M 186) (rdK s.M 187) ∧
    rdK v.M 193 = Solver.residual b (rdK s.M 186) (rdK s.M 187) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  dsimp only [discrepancies2L, semXIR_seq]
  have hlim := limits2L l
  have hbf : regs ≤ bank false := by omega
  let u := semXIR I (residual (bank false) (capacity2L l) 192) s
  obtain ⟨hu, he, hf⟩ := residual_sem I s hs hbf (by omega) (.inl rfl) ha
  have hb' : Stored u.M (bank true) (capacity2L l) b := hb.frame (by omega) hf
  obtain ⟨hv, hg, hk⟩ := residual_sem I u hu (by omega) (by omega) (.inr rfl) hb'
  obtain ⟨wa, _, _, _, _, fa⟩ := residual_static (bank false) (capacity2L l) 192 (by omega) (.inl rfl)
  obtain ⟨wb, _, _, _, _, fb⟩ := residual_static (bank true) (capacity2L l) 193 (by omega) (.inr rfl)
  refine ⟨hv, ?_, hg.trans ?_, fun i hi => (hk i hi).trans (hf i hi)⟩
  · exact (congrArg wK (frame I _ u wb hu 192 (by decide) (fb 192 (by decide) (by decide)))).trans he
  · exact congrArg₂ (Solver.residual b)
      (congrArg wK (frame I _ s wa hs 186 (by decide) (fa 186 (by decide) (by decide))))
      (congrArg wK (frame I _ s wa hs 187 (by decide) (fa 187 (by decide) (by decide))))

def observe2L (l : Fin 2) : XIR := .seq fetch (discrepancies2L l)

theorem observe2L_static (l : Fin 2) :
    WF (observe2L l) ∧ NoLoopT (observe2L l) ∧ hasOut (observe2L l) = false ∧
    sizeIR (observe2L l) = 161 ∧ (∀ t, cost (observe2L l) t = 73 + 88 * capacity2L l) ∧
    ∀ i, 38 < i → i ≠ 186 → i ≠ 187 → i ≠ 192 → i ≠ 193 → ¬ Writes (observe2L l) i := by
  obtain ⟨hw, hl, ho, hz, hc, hf⟩ := discrepancies2L_static l
  refine ⟨⟨by simp [fetch, WF], hw⟩, ⟨by simp [fetch, NoLoopT], hl⟩, ?_, ?_, ?_, ?_⟩
  · simp [observe2L, fetch, hasOut, ho]
  · simp [observe2L, fetch, sizeIR, hz]
  · intro t; simp [observe2L, fetch, cost, hc]; omega
  · intro i hi h1 h2 h3 h4; simp [observe2L, fetch, Writes, hf i hi h3 h4, h1, h2]

def iteration2L (l : Fin 2) (p : Pivot → XIR) : XIR := .seq (observe2L l) (dispatch p)

def startWalk2L (l : Fin 2) : XIR := .blk [
  .const 47 (toWord (bank false)), .const 48 (toWord (bank true)),
  .const 49 (toWord (bank false + 2)), .const 50 (toWord (bank true + 2)),
  .const 51 (toWord (2 * capacity2L l))]

def walk2L (l : Fin 2) (i : Pivot) : XIR :=
  .seq (startWalk2L l) (.loopK 52 51 (toWord (2 * capacity2L l)) (body i))

def advance2L (l : Fin 2) (i : Pivot) : XIR := .blk (weights i ++ [
  .op .add 190 190 cOne, .const 50 (toWord (width2L l)), .op .add 191 191 50])

def branch2L (l : Fin 2) (i : Pivot) : XIR := .seq (walk2L l i) (advance2L l i)
def transition2L (l : Fin 2) : XIR := iteration2L l (branch2L l)

def startSeed2L (l : Fin 2) : XIR := .blk [
  .const 47 (toWord (bank false)), .const 48 (toWord (bank true)),
  .const 49 (toWord (bank false + 2)), .const 50 (toWord (bank true + 2)),
  .const 51 (toWord (span2L l)), .const 188 (toWord 0), .const 189 (toWord (degree2L l))]

def flags2L (l : Fin 2) : XIR := .blk [
  .const 44 (toWord (bank false + unitIndex2L l false)), .op .eq 44 47 44,
  .const 45 (toWord (bank true + unitIndex2L l true)), .op .eq 45 48 45]

def seedBody2L (l : Fin 2) : XIR := .seq (flags2L l) (.seq writeOps bump)
def seedBanks2L (l : Fin 2) : XIR :=
  .seq (startSeed2L l) (.loopK 52 51 (toWord (span2L l)) (seedBody2L l))

def beginDynamic2L (l : Fin 2) : XIR := .blk [
  .const 190 (toWord Rows.coords), .const 191 (toWord sampleBase2L),
  .op .add 191 191 197, .const 195 (toWord (quota2L l))]

def solveDynamic2L (l : Fin 2) : XIR :=
  .seq (seedBanks2L l) (.seq (beginDynamic2L l)
    (.loopK 196 195 (toWord (quota2L l)) (transition2L l)))

/-- Denominator-degree scan + exact polynomial division reusing `scanDen` & `divide` from `PackedBundle0318`. -/
def chooseDen2L (l : Fin 2) (f : Bool → Nat → XIR) : XIR :=
  .seq compareWeights (.ite 194
    (scanDen (bank true) (capacity2L l) (f true) (rounds2L l))
    (scanDen (bank false) (capacity2L l) (f false) (rounds2L l)))

def divisionBranch2L (l : Fin 2) (side : Bool) (e : Nat) : XIR :=
  divide (bank side) (capacity2L l) (degree2L l) e

def quotient2L (l : Fin 2) : XIR := chooseDen2L l (divisionBranch2L l)

def laneDynamic2L (l : Fin 2) : XIR := .seq (solveDynamic2L l) (quotient2L l)

def startCopy2L (l : Fin 2) : XIR := .blk [.const 199 (toWord (degree2L l + 1))]
def copyResult2L (l : Fin 2) : XIR :=
  .seq (startCopy2L l) (.loopK 200 199 (toWord (degree2L l + 1)) copyCell)

def decodeLane2L (l : Fin 2) : XIR := .seq (laneDynamic2L l) (copyResult2L l)

theorem quotient2L_static (l : Fin 2) :
    WF (quotient2L l) ∧ NoLoopT (quotient2L l) ∧ hasOut (quotient2L l) = false ∧
    sizeIR (quotient2L l) ≤ 16000 ∧
    ∀ t, cost (quotient2L l) t ≤ 3 + (1046 + (degree2L l + 1) * (29 + 28 * rounds2L l)) + 5 * (rounds2L l + 1) := by
  have hd : degree2L l + 1 < 2^64 := by fin_cases l <;> decide
  have branch (side : Bool) (e : Nat) (he : e ≤ rounds2L l) :
      Limits (divisionBranch2L l side e) (1076 + 28 * rounds2L l)
        (1046 + (degree2L l + 1) * (29 + 28 * rounds2L l)) := by
    obtain ⟨hw, hl, ho, hz, hc, hf⟩ := divide_static (bank side) (capacity2L l) (degree2L l) e hd
    exact ⟨hw, hl, ho, hz.trans (by omega),
      fun t => (hc t).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _), hf⟩
  have hsf := scan_static (bank false) (capacity2L l) (divisionBranch2L l false) (rounds2L l)
    (1076 + 28 * rounds2L l) (1046 + (degree2L l + 1) * (29 + 28 * rounds2L l)) (branch false)
  have hst := scan_static (bank true) (capacity2L l) (divisionBranch2L l true) (rounds2L l)
    (1076 + 28 * rounds2L l) (1046 + (degree2L l + 1) * (29 + 28 * rounds2L l)) (branch true)
  refine ⟨⟨by simp [compareWeights, WF, Prim.dst], hst.1, hsf.1⟩,
    ⟨by simp [compareWeights, NoLoopT], hst.2.1, hsf.2.1⟩,
    by simp [quotient2L, chooseDen2L, compareWeights, hasOut, hsf.2.2.1, hst.2.2.1], ?_, ?_⟩
  · have hsz := hsf.2.2.2.1
    have hsz2 := hst.2.2.2.1
    have hr : rounds2L l = 5 := rfl
    simp [quotient2L, chooseDen2L, compareWeights, sizeIR, blkSteps]
    rw [hr] at hsz hsz2 ⊢
    omega
  · intro t
    have hc1 := hsf.2.2.2.2.1 t
    have hc2 := hst.2.2.2.2.1 t
    simp [quotient2L, chooseDen2L, compareWeights, cost, blkSteps]
    have hm := max_le hc1 hc2
    omega

theorem copyResult2L_static (l : Fin 2) :
    WF (copyResult2L l) ∧ NoLoopT (copyResult2L l) ∧ hasOut (copyResult2L l) = false ∧
    sizeIR (copyResult2L l) ≤ 30 ∧
    ∀ t, cost (copyResult2L l) t ≤ 10 + 16 * (degree2L l + 1) := by
  obtain ⟨cw, cl, co, cz, cc, cf⟩ := copyCell_static
  have hb : degree2L l + 1 < 2^64 := by fin_cases l <;> decide
  refine ⟨⟨by simp [startCopy2L, WF, Prim.dst], by simp +decide [WF, cw, cf 200 (by decide)]⟩,
    ⟨by simp [startCopy2L, NoLoopT], cl⟩,
    by simp [copyResult2L, startCopy2L, hasOut, co], ?_, ?_⟩
  · simp [copyResult2L, startCopy2L, sizeIR, blkSteps]; omega
  · intro t
    have hmul := Nat.mul_le_mul_left (degree2L l + 1) (show cost copyCell t + 3 ≤ 16 by have := cc t; omega)
    simp [copyResult2L, startCopy2L, cost, blkSteps, toNat_toWord hb]
    omega

theorem solveDynamic2L_static (l : Fin 2) :
    WF (solveDynamic2L l) ∧ NoLoopT (solveDynamic2L l) ∧ hasOut (solveDynamic2L l) = false ∧
    sizeIR (solveDynamic2L l) ≤ 850 := by
  have hwalk (i : Pivot) : WF (walk2L l i) ∧ NoLoopT (walk2L l i) ∧ hasOut (walk2L l i) = false ∧
      sizeIR (walk2L l i) ≤ 100 ∧ ∀ k, 52 < k → ¬ Writes (walk2L l i) k := by
    obtain ⟨w1, l1, o1, z1, _, f1⟩ := updateCell_static i
    have bw : WF bump := by simp [bump, WF, Prim.dst]
    have bl : NoLoopT bump := by simp [bump, NoLoopT]
    have bo : hasOut bump = false := by simp [bump, hasOut]
    have bf : ∀ k, 50 < k → ¬ Writes bump k := by
      intro k hk; simp [bump, Writes, Prim.dst]; omega
    have hbody_w : WF (body i) := ⟨w1, bw⟩
    have hbody_f : ∀ k, 50 < k → ¬ Writes (body i) k := fun k hk =>
      not_or.mpr ⟨f1 k (by omega), bf k hk⟩
    refine ⟨⟨by simp [startWalk2L, WF, Prim.dst],
        by simp +decide [WF, hbody_w, hbody_f 52 (by decide)]⟩,
      ⟨by simp [startWalk2L, NoLoopT], ⟨l1, bl⟩⟩,
      by simp [walk2L, startWalk2L, body, hasOut, o1, bo], ?_, ?_⟩
    · simp [walk2L, startWalk2L, body, bump, sizeIR, blkSteps]; omega
    · intro k hk
      simp [walk2L, startWalk2L, Writes, Prim.dst, hbody_f k (by omega), cTmp]
      omega
  have hadv (i : Pivot) : WF (advance2L l i) ∧ NoLoopT (advance2L l i) ∧ hasOut (advance2L l i) = false ∧
      sizeIR (advance2L l i) ≤ 11 ∧ ∀ k, 191 < k → ¬ Writes (advance2L l i) k := by
    cases i <;> simp [advance2L, weights, WF, Prim.dst, NoLoopT, hasOut, sizeIR, blkSteps, Writes] <;> omega
  have hbr (i : Pivot) : WF (branch2L l i) ∧ NoLoopT (branch2L l i) ∧ hasOut (branch2L l i) = false ∧
      sizeIR (branch2L l i) ≤ 115 ∧ ∀ k, 191 < k → ¬ Writes (branch2L l i) k := by
    obtain ⟨w1, l1, o1, z1, f1⟩ := hwalk i
    obtain ⟨w2, l2, o2, z2, f2⟩ := hadv i
    refine ⟨⟨w1, w2⟩, ⟨l1, l2⟩, by simp [branch2L, hasOut, o1, o2], by simp [branch2L, sizeIR]; omega,
      fun k hk => not_or.mpr ⟨f1 k (by omega), f2 k hk⟩⟩
  obtain ⟨ow, ol, oo, oz, _, of⟩ := observe2L_static l
  obtain ⟨dw, dl, do_, dz, _, df⟩ := dispatch_static (branch2L l) (fun i => ⟨(hbr i).1, (hbr i).2.1, (hbr i).2.2.1⟩)
  have htr_w : WF (transition2L l) := ⟨ow, dw⟩
  have htr_f : ∀ k, 194 < k → ¬ Writes (transition2L l) k := fun k hk =>
    not_or.mpr ⟨of k (by omega) (by omega) (by omega) (by omega) (by omega),
      df k (by omega) (fun i => (hbr i).2.2.2.2 k (by omega))⟩
  have hseed : WF (seedBanks2L l) ∧ NoLoopT (seedBanks2L l) ∧ hasOut (seedBanks2L l) = false ∧
      sizeIR (seedBanks2L l) ≤ 60 := by
    have hsb_w : WF (seedBody2L l) := by
      simp +decide [seedBody2L, flags2L, writeOps, bump, WF, Prim.dst]
    have hsb_f : ¬ Writes (seedBody2L l) 52 := by
      simp +decide [seedBody2L, flags2L, writeOps, bump, Writes, Prim.dst]
    refine ⟨⟨by simp [startSeed2L, WF, Prim.dst],
        by simp +decide [WF, hsb_w, hsb_f]⟩,
      ⟨by simp [startSeed2L, NoLoopT], by simp [seedBody2L, flags2L, writeOps, bump, NoLoopT]⟩,
      by simp [seedBanks2L, startSeed2L, seedBody2L, flags2L, writeOps, bump, hasOut], ?_⟩
    simp +decide [seedBanks2L, startSeed2L, seedBody2L, flags2L, writeOps, bump, sizeIR, blkSteps]
  refine ⟨⟨hseed.1, by simp [beginDynamic2L, WF, Prim.dst],
      by simp +decide [WF, htr_w, htr_f 196 (by decide)]⟩,
    ⟨hseed.2.1, by simp [beginDynamic2L, NoLoopT], ⟨ol, dl⟩⟩,
    by simp [solveDynamic2L, beginDynamic2L, transition2L, iteration2L, hasOut, hseed.2.2.1, oo, do_], ?_⟩
  have b1 := (hbr .skip).2.2.2.1
  have b2 := (hbr .leftOnly).2.2.2.1
  have b3 := (hbr .rightOnly).2.2.2.1
  have b4 := (hbr .leftMix).2.2.2.1
  have b5 := (hbr .rightMix).2.2.2.1
  simp [solveDynamic2L, beginDynamic2L, transition2L, iteration2L, sizeIR, blkSteps]
  have hs := hseed.2.2.2
  omega

theorem decodeLane2L_static (l : Fin 2) :
    WF (decodeLane2L l) ∧ NoLoopT (decodeLane2L l) ∧ hasOut (decodeLane2L l) = false ∧
    sizeIR (decodeLane2L l) ≤ 17000 := by
  obtain ⟨w1, l1, o1, z1⟩ := solveDynamic2L_static l
  obtain ⟨w2, l2, o2, z2, _⟩ := quotient2L_static l
  obtain ⟨w3, l3, o3, z3, _⟩ := copyResult2L_static l
  exact ⟨⟨⟨w1, w2⟩, w3⟩, ⟨⟨l1, l2⟩, l3⟩, by simp [decodeLane2L, laneDynamic2L, hasOut, o1, o2, o3],
    by simp [decodeLane2L, laneDynamic2L, sizeIR]; omega⟩

end Packed674.S2.Decoder2L
