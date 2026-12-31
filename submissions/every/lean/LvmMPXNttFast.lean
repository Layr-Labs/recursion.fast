import LvmMPXNtt4

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Lvm.X

open RecursionFast Finset Lvm.Nb

/-! # Hoisted-α additive NTTs (`bflyNIRF`, `fwdNIRF`)

Same exact semantics, register footprint (`< 187`, `¬ Writes rA0`), and heap frame (`[A, A + 2^ℓ)`) as
`bflyNIR` and `fwdNIR`, with `alphaNIR N` hoisted out of each block's `2^l` butterflies. -/

/-- One inner inverse butterfly on `(rAL, rAH)` with `α` already in `fAl`, then `rAL += 1`, `rAH += 1`. -/
def fastPairBody : XIR :=
  .seq arithIR (.seq (.store rAL fN) (.seq (.store rAH fH)
    (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne])))

/-- One inner forward butterfly on `(rAL, rAH)` with `α` already in `fAl`, then `rAL += 1`, `rAH += 1`. -/
def fastFPairBody : XIR :=
  .seq farithIR (.seq (.store rAL fN) (.seq (.store rAH fH)
    (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne])))

/-- One block of `2^l` inverse butterflies at `rBs`: compute `α` once, run `2^l` pairs, advance `rBs`. -/
def fastBlkBody (N l : ℕ) : XIR :=
  .seq (alphaNIR N)
    (.seq (.blk [.op .add rAL rA0 rBs, .const uT1 (toWord (2 ^ l)), .op .add rAH rAL uT1,
        .const rN1 (toWord (2 ^ l))])
      (.seq (.loopK rC1 rN1 (toWord (2 ^ l)) fastPairBody)
        (.blk [.const uT1 (toWord (2 ^ (l + 1))), .op .add rBs rBs uT1])))

/-- One block of `2^l` forward butterflies at `rBs`. -/
def fastFBlkBody (N l : ℕ) : XIR :=
  .seq (alphaNIR N)
    (.seq (.blk [.op .add rAL rA0 rBs, .const uT1 (toWord (2 ^ l)), .op .add rAH rAL uT1,
        .const rN1 (toWord (2 ^ l))])
      (.seq (.loopK rC1 rN1 (toWord (2 ^ l)) fastFPairBody)
        (.blk [.const uT1 (toWord (2 ^ (l + 1))), .op .add rBs rBs uT1])))

/-- One inverse NTT level `l` of size `2^ℓ`: `2^(ℓ - 1 - l)` blocks of `2^l` pairs. -/
def fastLevelIR (N ℓ tb l : ℕ) : XIR :=
  .seq (.blk [.const rBs 0, .const rTr (toWord (tb + N * l)), .const rN3 (toWord (2 ^ (ℓ - 1 - l)))])
    (.loopK rC3 rN3 (toWord (2 ^ (ℓ - 1 - l))) (fastBlkBody N l))

/-- One forward NTT level `l` of size `2^ℓ`: `2^(ℓ - 1 - l)` blocks of `2^l` pairs. -/
def fastFLevelIR (N ℓ tb l : ℕ) : XIR :=
  .seq (.blk [.const rBs 0, .const rTr (toWord (tb + N * l)), .const rN3 (toWord (2 ^ (ℓ - 1 - l)))])
    (.loopK rC3 rN3 (toWord (2 ^ (ℓ - 1 - l))) (fastFBlkBody N l))

/-- Levels `0 .. k - 1` of the hoisted-α inverse NTT. -/
def bflyNIRFGo (N ℓ tb : ℕ) : ℕ → XIR
  | 0 => .blk []
  | k + 1 => .seq (bflyNIRFGo N ℓ tb k) (fastLevelIR N ℓ tb k)

/-- Hoisted-α inverse NTT (`ℓ` levels). -/
def bflyNIRF (N ℓ tb : ℕ) : XIR := bflyNIRFGo N ℓ tb ℓ

/-- First `k` levels (`ℓ - 1, ..., ℓ - k`) of the hoisted-α forward NTT. -/
def fwdNIRFGo (N ℓ tb : ℕ) : ℕ → XIR
  | 0 => .blk []
  | k + 1 => .seq (fwdNIRFGo N ℓ tb k) (fastFLevelIR N ℓ tb (ℓ - 1 - k))

/-- Hoisted-α forward NTT (`ℓ` levels). -/
def fwdNIRF (N ℓ tb : ℕ) : XIR := fwdNIRFGo N ℓ tb ℓ

/-! ## Structural facts (`WF`, `NoLoopT`, `outs`, `AllBelow`, `¬ Writes rA0`, `sizeIR`) -/

theorem wf_fastPairBody : WF fastPairBody := by
  simp +decide only [fastPairBody, arithIR, addK, WF, Writes, Prim.dst, rAL, rAH, fU, fW, fH, fT,
    fN, regs, mulK_wf_iff, mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
    exists_eq_or_imp, forall_eq, exists_eq_left, or_false, and_true]

theorem wf_fastFPairBody : WF fastFPairBody := by
  simp +decide only [fastFPairBody, farithIR, addK, WF, Writes, Prim.dst, rAL, rAH, fU, fW, fH, fT,
    fN, regs, mulK_wf_iff, mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
    exists_eq_or_imp, forall_eq, exists_eq_left, or_false, and_true]

theorem wf_fastBlkBody (N l : ℕ) : WF (fastBlkBody N l) := by
  refine ⟨wf_alphaNIR N, ?_, ?_, ?_⟩
  · simp +decide [WF, Prim.dst, rAL, uT1, rAH, rN1, regs]
  · refine ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, wf_fastPairBody⟩
    simp +decide only [fastPairBody, arithIR, addK, Writes, Prim.dst, rAL, rAH, rC1, fU, fW, fH, fT,
      fN, mulK_writes_iff, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false]
  · simp +decide [WF, Prim.dst, uT1, rBs, regs]

theorem wf_fastFBlkBody (N l : ℕ) : WF (fastFBlkBody N l) := by
  refine ⟨wf_alphaNIR N, ?_, ?_, ?_⟩
  · simp +decide [WF, Prim.dst, rAL, uT1, rAH, rN1, regs]
  · refine ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, wf_fastFPairBody⟩
    simp +decide only [fastFPairBody, farithIR, addK, Writes, Prim.dst, rAL, rAH, rC1, fU, fW, fH, fT,
      fN, mulK_writes_iff, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false]
  · simp +decide [WF, Prim.dst, uT1, rBs, regs]

theorem wf_fastLevelIR (N ℓ tb l : ℕ) : WF (fastLevelIR N ℓ tb l) := by
  refine ⟨by simp +decide [WF, Prim.dst, rBs, rTr, rN3], ⟨by decide, by decide, by decide⟩, by decide, ?_,
    wf_fastBlkBody N l⟩
  simp +decide only [fastBlkBody, alphaNIR, alphaBody, fastPairBody, arithIR, addK, Writes, Prim.dst,
    rC3, rBit, uT1, rTa, fG, fAl, uI, rN2, rC2, cTmp, rAL, rAH, rN1, rC1, rBs, fU, fW, fH, fT, fN,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false]

theorem wf_fastFLevelIR (N ℓ tb l : ℕ) : WF (fastFLevelIR N ℓ tb l) := by
  refine ⟨by simp +decide [WF, Prim.dst, rBs, rTr, rN3], ⟨by decide, by decide, by decide⟩, by decide, ?_,
    wf_fastFBlkBody N l⟩
  simp +decide only [fastFBlkBody, alphaNIR, alphaBody, fastFPairBody, farithIR, addK, Writes, Prim.dst,
    rC3, rBit, uT1, rTa, fG, fAl, uI, rN2, rC2, cTmp, rAL, rAH, rN1, rC1, rBs, fU, fW, fH, fT, fN,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false]

theorem wf_bflyNIRFGo (N ℓ tb : ℕ) : ∀ k, WF (bflyNIRFGo N ℓ tb k)
  | 0 => by simp [bflyNIRFGo, WF]
  | k + 1 => ⟨wf_bflyNIRFGo N ℓ tb k, wf_fastLevelIR N ℓ tb k⟩

theorem wf_bflyNIRF (N ℓ tb : ℕ) : WF (bflyNIRF N ℓ tb) := wf_bflyNIRFGo N ℓ tb ℓ

theorem wf_fwdNIRFGo (N ℓ tb : ℕ) : ∀ k, WF (fwdNIRFGo N ℓ tb k)
  | 0 => by simp [fwdNIRFGo, WF]
  | k + 1 => ⟨wf_fwdNIRFGo N ℓ tb k, wf_fastFLevelIR N ℓ tb (ℓ - 1 - k)⟩

theorem wf_fwdNIRF (N ℓ tb : ℕ) : WF (fwdNIRF N ℓ tb) := wf_fwdNIRFGo N ℓ tb ℓ

theorem noLoopT_bflyNIRFGo (N ℓ tb : ℕ) : ∀ k, NoLoopT (bflyNIRFGo N ℓ tb k)
  | 0 => by simp [bflyNIRFGo, NoLoopT]
  | k + 1 => ⟨noLoopT_bflyNIRFGo N ℓ tb k, by
      simp [fastLevelIR, fastBlkBody, alphaNIR, alphaBody, fastPairBody, arithIR, addK, mulK, NoLoopT]⟩

theorem noLoopT_bflyNIRF (N ℓ tb : ℕ) : NoLoopT (bflyNIRF N ℓ tb) := noLoopT_bflyNIRFGo N ℓ tb ℓ

theorem noLoopT_fwdNIRFGo (N ℓ tb : ℕ) : ∀ k, NoLoopT (fwdNIRFGo N ℓ tb k)
  | 0 => by simp [fwdNIRFGo, NoLoopT]
  | k + 1 => ⟨noLoopT_fwdNIRFGo N ℓ tb k, by
      simp [fastFLevelIR, fastFBlkBody, alphaNIR, alphaBody, fastFPairBody, farithIR, addK, mulK, NoLoopT]⟩

theorem noLoopT_fwdNIRF (N ℓ tb : ℕ) : NoLoopT (fwdNIRF N ℓ tb) := noLoopT_fwdNIRFGo N ℓ tb ℓ

theorem outs_bflyNIRFGo (N ℓ tb t : ℕ) : ∀ k, outs (bflyNIRFGo N ℓ tb k) t = 0
  | 0 => by simp [bflyNIRFGo, outs]
  | k + 1 => by
      simp [bflyNIRFGo, outs, outs_bflyNIRFGo N ℓ tb t k, fastLevelIR, fastBlkBody, alphaNIR,
        alphaBody, fastPairBody, arithIR, addK, mulK]

theorem outs_bflyNIRF (N ℓ tb t : ℕ) : outs (bflyNIRF N ℓ tb) t = 0 := outs_bflyNIRFGo N ℓ tb t ℓ

theorem outs_fwdNIRFGo (N ℓ tb t : ℕ) : ∀ k, outs (fwdNIRFGo N ℓ tb k) t = 0
  | 0 => by simp [fwdNIRFGo, outs]
  | k + 1 => by
      simp [fwdNIRFGo, outs, outs_fwdNIRFGo N ℓ tb t k, fastFLevelIR, fastFBlkBody, alphaNIR,
        alphaBody, fastFPairBody, farithIR, addK, mulK]

theorem outs_fwdNIRF (N ℓ tb t : ℕ) : outs (fwdNIRF N ℓ tb) t = 0 := outs_fwdNIRFGo N ℓ tb t ℓ

theorem fastLevelIR_nwAL (N ℓ tb l : ℕ) : ¬ Writes (fastLevelIR N ℓ tb l) rA0 := by
  simp +decide only [fastLevelIR, fastBlkBody, alphaNIR, alphaBody, fastPairBody, arithIR, addK,
    Writes, Prim.dst, rA0, rBs, rTr, rN3, rC3, rBit, uT1, rTa, fG, fAl, uI, rN2, rC2, cTmp, rAL,
    rAH, rN1, rC1, fU, fW, fH, fT, fN, mulK_writes_iff, List.mem_cons, List.mem_nil_iff,
    exists_eq_or_imp, exists_eq_left, or_false]

theorem fastFLevelIR_nwAL (N ℓ tb l : ℕ) : ¬ Writes (fastFLevelIR N ℓ tb l) rA0 := by
  simp +decide only [fastFLevelIR, fastFBlkBody, alphaNIR, alphaBody, fastFPairBody, farithIR, addK,
    Writes, Prim.dst, rA0, rBs, rTr, rN3, rC3, rBit, uT1, rTa, fG, fAl, uI, rN2, rC2, cTmp, rAL,
    rAH, rN1, rC1, fU, fW, fH, fT, fN, mulK_writes_iff, List.mem_cons, List.mem_nil_iff,
    exists_eq_or_imp, exists_eq_left, or_false]

theorem bflyNIRFGo_nwAL (N ℓ tb : ℕ) : ∀ k, ¬ Writes (bflyNIRFGo N ℓ tb k) rA0
  | 0 => by simp [bflyNIRFGo, Writes]
  | k + 1 => by simp [bflyNIRFGo, Writes, bflyNIRFGo_nwAL N ℓ tb k, fastLevelIR_nwAL]

theorem bflyNIRF_nwAL (N ℓ tb : ℕ) : ¬ Writes (bflyNIRF N ℓ tb) rA0 := bflyNIRFGo_nwAL N ℓ tb ℓ

theorem fwdNIRFGo_nwAL (N ℓ tb : ℕ) : ∀ k, ¬ Writes (fwdNIRFGo N ℓ tb k) rA0
  | 0 => by simp [fwdNIRFGo, Writes]
  | k + 1 => by simp [fwdNIRFGo, Writes, fwdNIRFGo_nwAL N ℓ tb k, fastFLevelIR_nwAL]

theorem fwdNIRF_nwAL (N ℓ tb : ℕ) : ¬ Writes (fwdNIRF N ℓ tb) rA0 := fwdNIRFGo_nwAL N ℓ tb ℓ

theorem sizeIR_bflyNIRFGo_free (N ℓ tb : ℕ) :
    ∀ k, sizeIR (bflyNIRFGo N ℓ tb k) = sizeIR (bflyNIRFGo N ℓ 0 k)
  | 0 => rfl
  | k + 1 => by
      simp only [bflyNIRFGo, sizeIR, sizeIR_bflyNIRFGo_free N ℓ tb k, fastLevelIR, fastBlkBody,
        alphaNIR, alphaBody, fastPairBody, arithIR, addK, List.length_cons, List.length_nil]

theorem sizeIR_bflyNIRF_free (N ℓ tb : ℕ) : sizeIR (bflyNIRF N ℓ tb) = sizeIR (bflyNIRF N ℓ 0) :=
  sizeIR_bflyNIRFGo_free N ℓ tb ℓ

theorem sizeIR_fwdNIRFGo_free (N ℓ tb : ℕ) :
    ∀ k, sizeIR (fwdNIRFGo N ℓ tb k) = sizeIR (fwdNIRFGo N ℓ 0 k)
  | 0 => rfl
  | k + 1 => by
      simp only [fwdNIRFGo, sizeIR, sizeIR_fwdNIRFGo_free N ℓ tb k, fastFLevelIR, fastFBlkBody,
        alphaNIR, alphaBody, fastFPairBody, farithIR, addK, List.length_cons, List.length_nil]

theorem sizeIR_fwdNIRF_free (N ℓ tb : ℕ) : sizeIR (fwdNIRF N ℓ tb) = sizeIR (fwdNIRF N ℓ 0) :=
  sizeIR_fwdNIRFGo_free N ℓ tb ℓ

/-! ## Exact cost -/

def fastLvlC (N ℓ l : ℕ) : ℕ :=
  14 + (40 + 20 * N) * 2 ^ (ℓ - 1 - l) + 38 * 2 ^ (ℓ - 1)

def bflyCF (N ℓ : ℕ) : ℕ :=
  if ℓ = 0 then 1 else 1 + 15 * ℓ + (40 + 20 * N) * (2 ^ ℓ - 1) + 38 * ℓ * 2 ^ (ℓ - 1)

def fwdCF (N ℓ : ℕ) : ℕ := bflyCF N ℓ

theorem cost_fastPairBody (t : ℕ) : cost fastPairBody t = 35 := by
  simp only [fastPairBody, arithIR, addK, cost, cost_mulK, blkSteps, List.length_cons, List.length_nil]
  norm_num

theorem cost_fastFPairBody (t : ℕ) : cost fastFPairBody t = 35 := by
  simp only [fastFPairBody, farithIR, addK, cost, cost_mulK, blkSteps, List.length_cons, List.length_nil]
  norm_num

theorem cost_fastLevelIR (N ℓ tb l t : ℕ) (hN : N < 2 ^ 64) (hℓ : ℓ < 64) (hl : l < ℓ) :
    cost (fastLevelIR N ℓ tb l) t = fastLvlC N ℓ l := by
  have h1 : 2 ^ l < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (ℓ - 1 - l) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpow : 2 ^ (ℓ - 1 - l) * 2 ^ l = 2 ^ (ℓ - 1) := by
    rw [← pow_add, show ℓ - 1 - l + l = ℓ - 1 by omega]
  simp only [fastLevelIR, fastBlkBody, cost, cost_alphaNIR N t hN, cost_fastPairBody, blkSteps,
    List.length_cons, List.length_nil, toNat_toWord h1, toNat_toWord h2, fastLvlC]
  calc
    5 + (8 + 2 ^ (ℓ - 1 - l) * (16 + 20 * N + (7 + (8 + 2 ^ l * (35 + 3) + 3 + 1) + 1) + 1 + 3)) + 1
      = 14 + (40 + 20 * N) * 2 ^ (ℓ - 1 - l) + 38 * (2 ^ (ℓ - 1 - l) * 2 ^ l) := by ring
    _ = 14 + (40 + 20 * N) * 2 ^ (ℓ - 1 - l) + 38 * 2 ^ (ℓ - 1) := by rw [hpow]

theorem cost_fastFLevelIR (N ℓ tb l t : ℕ) (hN : N < 2 ^ 64) (hℓ : ℓ < 64) (hl : l < ℓ) :
    cost (fastFLevelIR N ℓ tb l) t = fastLvlC N ℓ l := by
  have h1 : 2 ^ l < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (ℓ - 1 - l) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpow : 2 ^ (ℓ - 1 - l) * 2 ^ l = 2 ^ (ℓ - 1) := by
    rw [← pow_add, show ℓ - 1 - l + l = ℓ - 1 by omega]
  simp only [fastFLevelIR, fastFBlkBody, cost, cost_alphaNIR N t hN, cost_fastFPairBody, blkSteps,
    List.length_cons, List.length_nil, toNat_toWord h1, toNat_toWord h2, fastLvlC]
  calc
    5 + (8 + 2 ^ (ℓ - 1 - l) * (16 + 20 * N + (7 + (8 + 2 ^ l * (35 + 3) + 3 + 1) + 1) + 1 + 3)) + 1
      = 14 + (40 + 20 * N) * 2 ^ (ℓ - 1 - l) + 38 * (2 ^ (ℓ - 1 - l) * 2 ^ l) := by ring
    _ = 14 + (40 + 20 * N) * 2 ^ (ℓ - 1 - l) + 38 * 2 ^ (ℓ - 1) := by rw [hpow]

private theorem sum_pow_down (ℓ : ℕ) : ∀ k ≤ ℓ,
    (List.range k).foldl (fun a l => a + 2 ^ (ℓ - 1 - l)) 0 + 2 ^ (ℓ - k) = 2 ^ ℓ
  | 0, _ => by simp
  | k + 1, hk => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ih := sum_pow_down ℓ k (by omega)
      have h1 : ℓ - 1 - k = ℓ - (k + 1) := by omega
      have h2 : ℓ - k = (ℓ - (k + 1)) + 1 := by omega
      rw [h1]
      have h3 : 2 ^ (ℓ - k) = 2 ^ (ℓ - (k + 1)) + 2 ^ (ℓ - (k + 1)) := by
        rw [h2, pow_succ]; ring
      omega

theorem cost_bflyNIRFGo (N ℓ tb t : ℕ) (hN : N < 2 ^ 64) (hℓ : ℓ < 64) :
    ∀ k ≤ ℓ, cost (bflyNIRFGo N ℓ tb k) t =
      1 + 15 * k + (40 + 20 * N) * (2 ^ ℓ - 2 ^ (ℓ - k)) + 38 * k * 2 ^ (ℓ - 1)
  | 0, _ => by simp [bflyNIRFGo, cost, blkSteps]
  | k + 1, hk => by
      have ih := cost_bflyNIRFGo N ℓ tb t hN hℓ k (by omega)
      have hl := cost_fastLevelIR N ℓ tb k t hN hℓ (by omega)
      simp only [bflyNIRFGo, cost, ih, hl, fastLvlC]
      have hp1 : 2 ^ (ℓ - k) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp2 : 2 ^ (ℓ - (k + 1)) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hd : 2 ^ (ℓ - k) = 2 ^ (ℓ - 1 - k) + 2 ^ (ℓ - (k + 1)) := by
        rw [show ℓ - 1 - k = ℓ - (k + 1) by omega, show ℓ - k = (ℓ - (k + 1)) + 1 by omega, pow_succ]
        ring
      have hsub : 2 ^ ℓ - 2 ^ (ℓ - (k + 1)) = (2 ^ ℓ - 2 ^ (ℓ - k)) + 2 ^ (ℓ - 1 - k) := by omega
      rw [hsub]; ring

theorem cost_bflyNIRF (N ℓ tb t : ℕ) (hN : N < 2 ^ 64) (hℓ : ℓ < 64) :
    cost (bflyNIRF N ℓ tb) t = bflyCF N ℓ := by
  by_cases h0 : ℓ = 0
  · subst h0; simp [bflyNIRF, bflyNIRFGo, bflyCF, cost, blkSteps]
  · simp only [bflyNIRF, bflyCF, if_neg h0, cost_bflyNIRFGo N ℓ tb t hN hℓ ℓ le_rfl, Nat.sub_self, pow_zero]

theorem cost_fwdNIRFGo (N ℓ tb t : ℕ) (hN : N < 2 ^ 64) (hℓ : ℓ < 64) :
    ∀ k ≤ ℓ, cost (fwdNIRFGo N ℓ tb k) t =
      1 + 15 * k + (40 + 20 * N) * (2 ^ k - 1) + 38 * k * 2 ^ (ℓ - 1)
  | 0, _ => by simp [fwdNIRFGo, cost, blkSteps]
  | k + 1, hk => by
      have ih := cost_fwdNIRFGo N ℓ tb t hN hℓ k (by omega)
      have hl := cost_fastFLevelIR N ℓ tb (ℓ - 1 - k) t hN hℓ (by omega)
      simp only [fwdNIRFGo, cost, ih, hl, fastLvlC]
      have hidx : ℓ - 1 - (ℓ - 1 - k) = k := by omega
      rw [hidx]
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hp1 : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by rw [pow_succ]; omega
      rw [hp1]; ring

theorem cost_fwdNIRF (N ℓ tb t : ℕ) (hN : N < 2 ^ 64) (hℓ : ℓ < 64) :
    cost (fwdNIRF N ℓ tb) t = fwdCF N ℓ := by
  by_cases h0 : ℓ = 0
  · subst h0; simp [fwdNIRF, fwdNIRFGo, fwdCF, bflyCF, cost, blkSteps]
  · simp only [fwdNIRF, fwdCF, bflyCF, if_neg h0, cost_fwdNIRFGo N ℓ tb t hN hℓ ℓ le_rfl]

/-! ## Semantics (`bflyNIRF_sem`, `fwdNIRF_sem`) -/

private theorem loP_bx (l b x : ℕ) (hx : x < 2 ^ l) : loP l (b * 2 ^ l + x) = b * 2 ^ (l + 1) + x := by
  unfold loP baseP
  rw [Nat.mul_comm b (2 ^ l), Nat.mul_add_div (Nat.two_pow_pos l), Nat.div_eq_of_lt hx, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

private theorem hiP_bx (l b x : ℕ) (hx : x < 2 ^ l) :
    hiP l (b * 2 ^ l + x) = b * 2 ^ (l + 1) + 2 ^ l + x := by
  unfold hiP; rw [loP_bx l b x hx]; ring

private theorem baseP_bx (l b x : ℕ) (hx : x < 2 ^ l) : baseP l (b * 2 ^ l + x) = b * 2 ^ (l + 1) := by
  unfold baseP
  rw [Nat.mul_comm b (2 ^ l), Nat.mul_add_div (Nat.two_pow_pos l), Nat.div_eq_of_lt hx, Nat.add_zero]

private theorem fastPairBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {a b : ℕ}
    (ha : regs ≤ a) (ha2 : a + 1 < 2 ^ 64) (hb : regs ≤ b) (hb2 : b + 1 < 2 ^ 64)
    (hsz_a : a < s.M.size) (hsz_b : b < s.M.size) (hne : a ≠ b)
    (hAL : rd s.M rAL = toWord a) (hAH : rd s.M rAH = toWord b) :
    rdK (semXIR I fastPairBody s).M a = rdK s.M a + rdK s.M fAl * (rdK s.M b + rdK s.M a) ∧
    rdK (semXIR I fastPairBody s).M b = rdK s.M b + rdK s.M a ∧
    (∀ x, regs ≤ x → x ≠ a → x ≠ b → rd (semXIR I fastPairBody s).M x = rd s.M x) ∧
    rd (semXIR I fastPairBody s).M rAL = toWord (a + 1) ∧
    rd (semXIR I fastPairBody s).M rAH = toWord (b + 1) ∧
    rd (semXIR I fastPairBody s).M fAl = rd s.M fAl ∧
    rd (semXIR I fastPairBody s).M rA0 = rd s.M rA0 ∧
    rd (semXIR I fastPairBody s).M rBs = rd s.M rBs ∧
    rd (semXIR I fastPairBody s).M rTr = rd s.M rTr ∧
    Inv (semXIR I fastPairBody s).M ∧
    (semXIR I fastPairBody s).M.size = s.M.size := by
  have hs := hM.1; simp only [regs] at hs ha hb
  obtain ⟨b1, b2⟩ := arith_sem I s hM (by omega) (by simp only [regs]; omega) (by omega) hAL hAH
  have hM1 := inv_sem I wf_arithIR hM
  have z1 := size_sem I arithIR s
  have hH1 := hframe I arithIR s lo_arithIR
  have nwA : ∀ r, (r = rAL ∨ r = rAH ∨ r = fAl ∨ r = rA0 ∨ r = rBs ∨ r = rTr) →
      rd (semXIR I arithIR s).M r = rd s.M r := fun r hr =>
    frame I _ s wf_arithIR hM _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp +decide [arithIR, addK, Writes, Prim.dst, fU, fW, fH, fT, fN, rAL, rAH, fAl, rA0,
            rBs, rTr, mulK_writes_iff, or_false])
  rw [fastPairBody, semXIR_seq]
  generalize semXIR I arithIR s = s1 at b1 b2 hM1 z1 hH1 nwA
  have l1 : rd s1.M rAL = toWord a := (nwA _ (.inl rfl)).trans hAL
  have h1 : rd s1.M rAH = toWord b := (nwA _ (.inr (.inl rfl))).trans hAH
  have hs1 := hM1.1; simp only [regs] at hs1
  -- store rAL fN
  rw [semXIR_seq]
  obtain ⟨st1_at, st1_ot, hM2⟩ := store_sem I s1 hM1 (p := rAL) (v := fN) (x := a)
    (by decide) (by decide) l1 (by simp only [regs]; omega) (by omega) (by omega)
  have z2 := size_sem I (.store rAL fN) s1
  generalize semXIR I (.store rAL fN) s1 = s2 at st1_at st1_ot hM2 z2
  have h2 : rd s2.M rAH = toWord b := (st1_ot _ (by simp only [rAH]; omega) (by decide)).trans h1
  have fH2 : rd s2.M fH = rd s1.M fH := st1_ot _ (by simp only [fH]; omega) (by decide)
  -- store rAH fH
  rw [semXIR_seq]
  obtain ⟨st2_at, st2_ot, hM3⟩ := store_sem I s2 hM2 (p := rAH) (v := fH) (x := b)
    (by decide) (by decide) h2 (by simp only [regs]; omega) (by omega) (by omega)
  have z3 := size_sem I (.store rAH fH) s2
  generalize semXIR I (.store rAH fH) s2 = s3 at st2_at st2_ot hM3 z3
  -- blk [add rAL, add rAH]
  have w4 : WF (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne]) := by
    simp +decide [WF, Prim.dst, rAL, rAH, regs]
  have hM4 := inv_sem I w4 hM3
  have z4 := size_sem I (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne]) s3
  have hH4 := hframe I (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne]) s3
    (by simp +decide [Lo, Prim.dst, regs, rAL, rAH])
  have nw4 : ∀ r, r ≠ rAL → r ≠ rAH →
      rd (semXIR I (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne]) s3).M r = rd s3.M r :=
    fun r h1' h2' => rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact ⟨Ne.symm h1', Ne.symm h2'⟩)
  have hs3 := hM3.1; simp only [regs] at hs3
  have hAL3 : rd s3.M rAL = toWord a :=
    (st2_ot _ (by simp only [rAL]; omega) (by decide)).trans ((st1_ot _ (by simp only [rAL]; omega) (by decide)).trans l1)
  have hAH3 : rd s3.M rAH = toWord b := (st2_ot _ (by simp only [rAH]; omega) (by decide)).trans h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hM4, by omega⟩
  · rw [rdK_eq (hH4 a (by simp only [regs]; omega)), rdK_eq (st2_ot a hne (by simp only [cTmp]; omega)), rdK_eq st1_at, b1]
  · rw [rdK_eq (hH4 b (by simp only [regs]; omega)), rdK_eq st2_at, rdK_eq fH2, b2]
  · intro x hx hxa hxb
    have hxc : x ≠ cTmp := by simp only [regs, cTmp] at hx ⊢; omega
    rw [hH4 x hx, st2_ot x hxb hxc, st1_ot x hxa hxc, hH1 x hx]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, rAH]; omega)) only [rd_set_self, rd_set_ne]
    rw [hAL3, show rd s3.M cOne = 1 from hM3.2 0 (by decide), add_one_toWord]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, rAH]; omega)) only [rd_set_self, rd_set_ne]
    rw [hAH3, show rd s3.M cOne = 1 from hM3.2 0 (by decide), add_one_toWord]
  · rw [nw4 _ (by decide) (by decide), st2_ot _ (by simp only [fAl]; omega) (by decide),
      st1_ot _ (by simp only [fAl]; omega) (by decide), nwA _ (.inr (.inr (.inl rfl)))]
  · rw [nw4 _ (by decide) (by decide), st2_ot _ (by simp only [rA0]; omega) (by decide),
      st1_ot _ (by simp only [rA0]; omega) (by decide), nwA _ (.inr (.inr (.inr (.inl rfl))))]
  · rw [nw4 _ (by decide) (by decide), st2_ot _ (by simp only [rBs]; omega) (by decide),
      st1_ot _ (by simp only [rBs]; omega) (by decide), nwA _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
  · rw [nw4 _ (by decide) (by decide), st2_ot _ (by simp only [rTr]; omega) (by decide),
      st1_ot _ (by simp only [rTr]; omega) (by decide), nwA _ (.inr (.inr (.inr (.inr (.inr rfl)))))]

private theorem fastFPairBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {a b : ℕ}
    (ha : regs ≤ a) (ha2 : a + 1 < 2 ^ 64) (hb : regs ≤ b) (hb2 : b + 1 < 2 ^ 64)
    (hsz_a : a < s.M.size) (hsz_b : b < s.M.size) (hne : a ≠ b)
    (hAL : rd s.M rAL = toWord a) (hAH : rd s.M rAH = toWord b) :
    rdK (semXIR I fastFPairBody s).M a = rdK s.M a + rdK s.M fAl * rdK s.M b ∧
    rdK (semXIR I fastFPairBody s).M b = rdK s.M a + rdK s.M fAl * rdK s.M b + rdK s.M b ∧
    (∀ x, regs ≤ x → x ≠ a → x ≠ b → rd (semXIR I fastFPairBody s).M x = rd s.M x) ∧
    rd (semXIR I fastFPairBody s).M rAL = toWord (a + 1) ∧
    rd (semXIR I fastFPairBody s).M rAH = toWord (b + 1) ∧
    rd (semXIR I fastFPairBody s).M fAl = rd s.M fAl ∧
    rd (semXIR I fastFPairBody s).M rA0 = rd s.M rA0 ∧
    rd (semXIR I fastFPairBody s).M rBs = rd s.M rBs ∧
    rd (semXIR I fastFPairBody s).M rTr = rd s.M rTr ∧
    Inv (semXIR I fastFPairBody s).M ∧
    (semXIR I fastFPairBody s).M.size = s.M.size := by
  have hs := hM.1; simp only [regs] at hs ha hb
  obtain ⟨b1, b2⟩ := farith_sem I s hM (by omega) (by simp only [regs]; omega) (by omega) hAL hAH
  have hM1 := inv_sem I wf_farithIR hM
  have z1 := size_sem I farithIR s
  have hH1 := hframe I farithIR s lo_farithIR
  have nwA : ∀ r, (r = rAL ∨ r = rAH ∨ r = fAl ∨ r = rA0 ∨ r = rBs ∨ r = rTr) →
      rd (semXIR I farithIR s).M r = rd s.M r := fun r hr =>
    frame I _ s wf_farithIR hM _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp +decide [farithIR, addK, Writes, Prim.dst, fU, fW, fH, fT, fN, rAL, rAH, fAl, rA0,
            rBs, rTr, mulK_writes_iff, or_false])
  rw [fastFPairBody, semXIR_seq]
  generalize semXIR I farithIR s = s1 at b1 b2 hM1 z1 hH1 nwA
  have l1 : rd s1.M rAL = toWord a := (nwA _ (.inl rfl)).trans hAL
  have h1 : rd s1.M rAH = toWord b := (nwA _ (.inr (.inl rfl))).trans hAH
  have hs1 := hM1.1; simp only [regs] at hs1
  rw [semXIR_seq]
  obtain ⟨st1_at, st1_ot, hM2⟩ := store_sem I s1 hM1 (p := rAL) (v := fN) (x := a)
    (by decide) (by decide) l1 (by simp only [regs]; omega) (by omega) (by omega)
  have z2 := size_sem I (.store rAL fN) s1
  generalize semXIR I (.store rAL fN) s1 = s2 at st1_at st1_ot hM2 z2
  have h2 : rd s2.M rAH = toWord b := (st1_ot _ (by simp only [rAH]; omega) (by decide)).trans h1
  have fH2 : rd s2.M fH = rd s1.M fH := st1_ot _ (by simp only [fH]; omega) (by decide)
  rw [semXIR_seq]
  obtain ⟨st2_at, st2_ot, hM3⟩ := store_sem I s2 hM2 (p := rAH) (v := fH) (x := b)
    (by decide) (by decide) h2 (by simp only [regs]; omega) (by omega) (by omega)
  have z3 := size_sem I (.store rAH fH) s2
  generalize semXIR I (.store rAH fH) s2 = s3 at st2_at st2_ot hM3 z3
  have w4 : WF (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne]) := by
    simp +decide [WF, Prim.dst, rAL, rAH, regs]
  have hM4 := inv_sem I w4 hM3
  have z4 := size_sem I (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne]) s3
  have hH4 := hframe I (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne]) s3
    (by simp +decide [Lo, Prim.dst, regs, rAL, rAH])
  have nw4 : ∀ r, r ≠ rAL → r ≠ rAH →
      rd (semXIR I (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne]) s3).M r = rd s3.M r :=
    fun r h1' h2' => rd_blkN_of_not_writes I _ _ (by simp [Prim.dst]; exact ⟨Ne.symm h1', Ne.symm h2'⟩)
  have hs3 := hM3.1; simp only [regs] at hs3
  have hAL3 : rd s3.M rAL = toWord a :=
    (st2_ot _ (by simp only [rAL]; omega) (by decide)).trans ((st1_ot _ (by simp only [rAL]; omega) (by decide)).trans l1)
  have hAH3 : rd s3.M rAH = toWord b := (st2_ot _ (by simp only [rAH]; omega) (by decide)).trans h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hM4, by omega⟩
  · rw [rdK_eq (hH4 a (by simp only [regs]; omega)), rdK_eq (st2_ot a hne (by simp only [cTmp]; omega)), rdK_eq st1_at, b1]
  · rw [rdK_eq (hH4 b (by simp only [regs]; omega)), rdK_eq st2_at, rdK_eq fH2, b2]
  · intro x hx hxa hxb
    have hxc : x ≠ cTmp := by simp only [regs, cTmp] at hx ⊢; omega
    rw [hH4 x hx, st2_ot x hxb hxc, st1_ot x hxa hxc, hH1 x hx]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, rAH]; omega)) only [rd_set_self, rd_set_ne]
    rw [hAL3, show rd s3.M cOne = 1 from hM3.2 0 (by decide), add_one_toWord]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, rAH]; omega)) only [rd_set_self, rd_set_ne]
    rw [hAH3, show rd s3.M cOne = 1 from hM3.2 0 (by decide), add_one_toWord]
  · rw [nw4 _ (by decide) (by decide), st2_ot _ (by simp only [fAl]; omega) (by decide),
      st1_ot _ (by simp only [fAl]; omega) (by decide), nwA _ (.inr (.inr (.inl rfl)))]
  · rw [nw4 _ (by decide) (by decide), st2_ot _ (by simp only [rA0]; omega) (by decide),
      st1_ot _ (by simp only [rA0]; omega) (by decide), nwA _ (.inr (.inr (.inr (.inl rfl))))]
  · rw [nw4 _ (by decide) (by decide), st2_ot _ (by simp only [rBs]; omega) (by decide),
      st1_ot _ (by simp only [rBs]; omega) (by decide), nwA _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
  · rw [nw4 _ (by decide) (by decide), st2_ot _ (by simp only [rTr]; omega) (by decide),
      st1_ot _ (by simp only [rTr]; omega) (by decide), nwA _ (.inr (.inr (.inr (.inr (.inr rfl)))))]

private theorem fastBlkBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ l b A ta : ℕ} {Y : ℕ → BF64}
    (hN : N ≤ 64) (hℓ : ℓ ≤ N) (hl : l < ℓ) (hb : b < 2 ^ (ℓ - 1 - l))
    (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (hta : regs ≤ ta) (hta2 : ta + N < 2 ^ 64)
    (hA0 : rd s.M rA0 = toWord A) (hBs : rd s.M rBs = toWord (b * 2 ^ (l + 1)))
    (hTr : rd s.M rTr = toWord ta)
    (hT : ∀ i < N, rdK s.M (ta + i) = (wRow ptK N l).getD i 0)
    (hY : ∀ k < 2 ^ (l + 1), rdK s.M (A + b * 2 ^ (l + 1) + k) = Y (b * 2 ^ (l + 1) + k)) :
    (∀ k < 2 ^ (l + 1), rdK (semXIR I (fastBlkBody N l) s).M (A + b * 2 ^ (l + 1) + k) =
      bflyLevel ptK N 0 l Y (b * 2 ^ (l + 1) + k)) ∧
    (∀ x, regs ≤ x → (x < A + b * 2 ^ (l + 1) ∨ A + (b + 1) * 2 ^ (l + 1) ≤ x) →
      rd (semXIR I (fastBlkBody N l) s).M x = rd s.M x) ∧
    rd (semXIR I (fastBlkBody N l) s).M rBs = toWord ((b + 1) * 2 ^ (l + 1)) ∧
    rd (semXIR I (fastBlkBody N l) s).M rA0 = toWord A ∧
    rd (semXIR I (fastBlkBody N l) s).M rTr = toWord ta ∧
    Inv (semXIR I (fastBlkBody N l) s).M ∧
    (semXIR I (fastBlkBody N l) s).M.size = s.M.size := by
  have h2l : (b + 1) * 2 ^ (l + 1) ≤ 2 ^ ℓ := by
    have h1 : b + 1 ≤ 2 ^ (ℓ - 1 - l) := hb
    calc (b + 1) * 2 ^ (l + 1) ≤ 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (ℓ - 1 - l + (l + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ ℓ := by congr 1; omega
  have hP2 : 2 ^ l < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hbase : b * 2 ^ (l + 1) < 2 ^ 64 := by
    have : b * 2 ^ (l + 1) ≤ (b + 1) * 2 ^ (l + 1) := Nat.mul_le_mul_right _ (Nat.le_succ b)
    omega
  -- Step 1: alphaNIR N
  rw [fastBlkBody, semXIR_seq]
  have hα := alphaNIR_wAt I s hM hN hbase hta hta2 hBs hTr hT
  have hM1 := inv_sem I (wf_alphaNIR N) hM
  have z1 := size_sem I (alphaNIR N) s
  have hH1 := hframeK I (alphaNIR N) s (loK_alphaNIR (N := N))
  have nw1 : ∀ r, (r = rA0 ∨ r = rBs ∨ r = rTr) → rd (semXIR I (alphaNIR N) s).M r = rd s.M r :=
    fun r hr => frame I _ s (wf_alphaNIR N) hM _ (by rcases hr with rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl <;>
          simp +decide [alphaNIR, alphaBody, Writes, Prim.dst, rBit, uT1, rTa, fG, fAl, uI, rN2,
            rC2, cTmp, rA0, rBs, rTr, or_false])
  generalize semXIR I (alphaNIR N) s = s1 at hα hM1 z1 hH1 nw1
  have a0_1 : rd s1.M rA0 = toWord A := (nw1 _ (.inl rfl)).trans hA0
  have bs_1 : rd s1.M rBs = toWord (b * 2 ^ (l + 1)) := (nw1 _ (.inr (.inl rfl))).trans hBs
  have tr_1 : rd s1.M rTr = toWord ta := (nw1 _ (.inr (.inr rfl))).trans hTr
  -- Step 2: blk setup for inner loop
  rw [semXIR_seq]
  set ps2 : List Prim := [.op .add rAL rA0 rBs, .const uT1 (toWord (2 ^ l)), .op .add rAH rAL uT1,
    .const rN1 (toWord (2 ^ l))]
  have w2 : WF (.blk ps2) := by simp +decide [ps2, WF, Prim.dst, rAL, uT1, rAH, rN1, regs]
  have hM2 := inv_sem I w2 hM1
  have z2 := size_sem I (.blk ps2) s1
  have hH2 := hframe I (.blk ps2) s1 (by simp +decide [ps2, Lo, Prim.dst, regs, rAL, uT1, rAH, rN1])
  have nw2 : ∀ r, (r = fAl ∨ r = rA0 ∨ r = rBs ∨ r = rTr) →
      rd (semXIR I (.blk ps2) s1).M r = rd s1.M r := fun r hr =>
    rd_blkN_of_not_writes I ps2 s1 (by
      rcases hr with rfl|rfl|rfl|rfl <;>
        simp +decide [ps2, Prim.dst, rAL, uT1, rAH, rN1, fAl, rA0, rBs, rTr])
  have hs1 := hM1.1; simp only [regs] at hs1
  have hAL2 : rd (semXIR I (.blk ps2) s1).M rAL = toWord (A + b * 2 ^ (l + 1)) := by
    simp only [ps2, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, uT1, rAH, rN1]; omega)) only [rd_set_self, rd_set_ne]
    rw [a0_1, bs_1, add_toWord]
  have hAH2 : rd (semXIR I (.blk ps2) s1).M rAH = toWord (A + b * 2 ^ (l + 1) + 2 ^ l) := by
    simp only [ps2, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, uT1, rAH, rN1]; omega)) only [rd_set_self, rd_set_ne]
    rw [a0_1, bs_1, add_toWord, add_toWord]
  have hN1_2 : rd (semXIR I (.blk ps2) s1).M rN1 = toWord (2 ^ l) := by
    simp only [ps2, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, uT1, rAH, rN1]; omega)) only [rd_set_self, rd_set_ne]
  generalize semXIR I (.blk ps2) s1 = s2 at hM2 z2 hH2 nw2 hAL2 hAH2 hN1_2
  -- Step 3: inner loopK of 2^l pairs
  rw [semXIR_seq]
  rw [loopK_eq I fastPairBody s2 hM2 (by decide) (by decide) (by decide) hN1_2, toNat_toWord hP2]
  have hME : Inv (entryK rC1 rN1 (toWord (2 ^ l)) s2.M) := inv_entryK hM2 (by decide)
  have hE : ∀ x, x ≠ rC1 → x ≠ cTmp → rd (entryK rC1 rN1 (toWord (2 ^ l)) s2.M) x = rd s2.M x :=
    fun x h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  let P : ℕ → St → Prop := fun j s' =>
    Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rAL = toWord (A + b * 2 ^ (l + 1) + j) ∧
    rd s'.M rAH = toWord (A + b * 2 ^ (l + 1) + 2 ^ l + j) ∧
    rdK s'.M fAl = wAt ptK N l (b * 2 ^ (l + 1)) ∧
    rd s'.M rA0 = toWord A ∧ rd s'.M rBs = toWord (b * 2 ^ (l + 1)) ∧ rd s'.M rTr = toWord ta ∧
    (∀ x, regs ≤ x → (x < A + b * 2 ^ (l + 1) ∨ A + (b + 1) * 2 ^ (l + 1) ≤ x) → rd s'.M x = rd s.M x) ∧
    (∀ k < 2 ^ l,
      rdK s'.M (A + b * 2 ^ (l + 1) + k) =
        (if k < j then bflyLevel ptK N 0 l Y (b * 2 ^ (l + 1) + k) else Y (b * 2 ^ (l + 1) + k)) ∧
      rdK s'.M (A + b * 2 ^ (l + 1) + 2 ^ l + k) =
        (if k < j then bflyLevel ptK N 0 l Y (b * 2 ^ (l + 1) + 2 ^ l + k) else Y (b * 2 ^ (l + 1) + 2 ^ l + k)))
  have hstep : ∀ j s', j < 2 ^ l → P j s' → P (j + 1) (decS rC1 (semXIR I fastPairBody s')) := by
    intro j s' hj ⟨i1, i2, iAL, iAH, iAl, iA0, iBs, iTr, iF, iK⟩
    have h2l1 : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [pow_succ]; ring
    have ha_lt : A + b * 2 ^ (l + 1) + j < A + (b + 1) * 2 ^ (l + 1) := by
      have : (b + 1) * 2 ^ (l + 1) = b * 2 ^ (l + 1) + 2 ^ (l + 1) := by ring
      omega
    have hb_lt : A + b * 2 ^ (l + 1) + 2 ^ l + j < A + (b + 1) * 2 ^ (l + 1) := by
      have : (b + 1) * 2 ^ (l + 1) = b * 2 ^ (l + 1) + 2 ^ (l + 1) := by ring
      omega
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, eM, eZ⟩ :=
      fastPairBody_sem I s' i1 (a := A + b * 2 ^ (l + 1) + j) (b := A + b * 2 ^ (l + 1) + 2 ^ l + j)
        (by simp only [regs] at hA ⊢; omega) (by omega)
        (by simp only [regs] at hA ⊢; omega) (by omega)
        (by omega) (by omega) (by omega) iAL iAH
    have hd : ∀ x, x ≠ rC1 → rd (decS rC1 (semXIR I fastPairBody s')).M x = rd (semXIR I fastPairBody s').M x :=
      fun x hx => rd_decS (Ne.symm hx) _
    have hreg : ∀ x, regs ≤ x → x ≠ rC1 := fun x hx => by simp only [regs, rC1] at hx ⊢; omega
    refine ⟨inv_decS eM (by decide), by rw [size_decS, eZ, i2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd _ (by decide), e4]; congr 1
    · rw [hd _ (by decide), e5]; congr 1
    · rw [rdK_eq (hd _ (by decide)), rdK_eq e6, iAl]
    · rw [hd _ (by decide), e7, iA0]
    · rw [hd _ (by decide), e8, iBs]
    · rw [hd _ (by decide), e9, iTr]
    · intro x hx hxo
      rw [hd x (hreg x hx), e3 x hx (by omega) (by omega), iF x hx hxo]
    · intro k hk
      have ⟨hlo_j, hhi_j⟩ := iK j hj
      rw [if_neg (Nat.lt_irrefl j)] at hlo_j hhi_j
      constructor
      · rw [rdK_eq (hd _ (hreg _ (by simp only [regs] at hA ⊢; omega)))]
        by_cases hkj : k = j
        · subst hkj; rw [if_pos (Nat.lt_succ_self k), e1, hlo_j, hhi_j, iAl]
          have := bflyLevel_lo ptK N l (b * 2 ^ l + k) Y
          rw [loP_bx l b k hk, hiP_bx l b k hk, baseP_bx l b k hk] at this
          rw [this]
        · rw [rdK_eq (e3 _ (by simp only [regs] at hA ⊢; omega) (by omega) (by omega)), (iK k hk).1]
          by_cases hlt : k < j
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      · rw [rdK_eq (hd _ (hreg _ (by simp only [regs] at hA ⊢; omega)))]
        by_cases hkj : k = j
        · subst hkj; rw [if_pos (Nat.lt_succ_self k), e2, hlo_j, hhi_j]
          have := bflyLevel_hi ptK N l (b * 2 ^ l + k) Y
          rw [loP_bx l b k hk, hiP_bx l b k hk] at this
          rw [this]
        · rw [rdK_eq (e3 _ (by simp only [regs] at hA ⊢; omega) (by omega) (by omega)), (iK k hk).2]
          by_cases hlt : k < j
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
  have hP0 : P 0 ⟨entryK rC1 rN1 (toWord (2 ^ l)) s2.M, s2.o⟩ := by
    have hreg : ∀ x, regs ≤ x → x ≠ rC1 ∧ x ≠ cTmp := fun x hx => by
      simp only [regs, rC1, cTmp] at hx ⊢; omega
    refine ⟨hME, by simp only [size_entryK, z2, z1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), hAL2, Nat.add_zero]; rfl
    · dsimp only; rw [hE _ (by decide) (by decide), hAH2, Nat.add_zero]; rfl
    · dsimp only; rw [rdK_eq (hE _ (by decide) (by decide)), rdK_eq (nw2 _ (.inl rfl)), hα]
    · dsimp only; rw [hE _ (by decide) (by decide), nw2 _ (.inr (.inl rfl)), a0_1]
    · dsimp only; rw [hE _ (by decide) (by decide), nw2 _ (.inr (.inr (.inl rfl))), bs_1]
    · dsimp only; rw [hE _ (by decide) (by decide), nw2 _ (.inr (.inr (.inr rfl))), tr_1]
    · intro x hx _
      dsimp only
      rw [hE x (hreg x hx).1 (hreg x hx).2, hH2 x hx, hH1 x hx]
    · intro k hk
      have h2l1 : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [pow_succ]; ring
      dsimp only
      constructor
      · rw [if_neg (Nat.not_lt_zero _), ← hY k (by omega)]
        exact rdK_eq ((hE _ (hreg _ (by simp only [regs] at hA ⊢; omega)).1
          (hreg _ (by simp only [regs] at hA ⊢; omega)).2).trans
          ((hH2 _ (by simp only [regs] at hA ⊢; omega)).trans (hH1 _ (by simp only [regs] at hA ⊢; omega))))
      · rw [if_neg (Nat.not_lt_zero _), show b * 2 ^ (l + 1) + 2 ^ l + k = b * 2 ^ (l + 1) + (2 ^ l + k) by ring, ← hY (2 ^ l + k) (by omega), show A + b * 2 ^ (l + 1) + (2 ^ l + k) = A + b * 2 ^ (l + 1) + 2 ^ l + k by ring]
        exact rdK_eq ((hE _ (hreg _ (by simp only [regs] at hA ⊢; omega)).1
          (hreg _ (by simp only [regs] at hA ⊢; omega)).2).trans
          ((hH2 _ (by simp only [regs] at hA ⊢; omega)).trans (hH1 _ (by simp only [regs] at hA ⊢; omega))))
  have hL := iterL_ind (f := semXIR I fastPairBody) (c := rC1) (m := 2 ^ l) P hstep (2 ^ l) 0 _
    (by omega) hP0
  rw [Nat.zero_add] at hL
  generalize iterL (semXIR I fastPairBody) rC1 (2 ^ l) ⟨entryK rC1 rN1 (toWord (2 ^ l)) s2.M, s2.o⟩ = s3 at hL
  obtain ⟨iM3, iZ3, -, -, -, iA03, iBs3, iTr3, iF3, iK3⟩ := hL
  -- Step 4: advance rBs by 2^(l+1)
  set ps4 : List Prim := [.const uT1 (toWord (2 ^ (l + 1))), .op .add rBs rBs uT1]
  have w4 : WF (.blk ps4) := by simp +decide [ps4, WF, Prim.dst, uT1, rBs, regs]
  have hM4 := inv_sem I w4 iM3
  have z4 := size_sem I (.blk ps4) s3
  have hH4 := hframe I (.blk ps4) s3 (by simp +decide [ps4, Lo, Prim.dst, regs, uT1, rBs])
  have nw4 : ∀ r, (r = rA0 ∨ r = rTr) → rd (semXIR I (.blk ps4) s3).M r = rd s3.M r := fun r hr =>
    rd_blkN_of_not_writes I _ _ (by rcases hr with rfl|rfl <;> simp +decide [ps4, Prim.dst, uT1, rBs, rA0, rTr])
  have hs3 := iM3.1; simp only [regs] at hs3
  refine ⟨?_, ?_, ?_, (nw4 _ (.inl rfl)).trans iA03, (nw4 _ (.inr rfl)).trans iTr3, hM4, by omega⟩
  · intro k hk
    have h2l1 : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [pow_succ]; ring
    rw [rdK_eq (hH4 _ (by simp only [regs] at hA ⊢; omega))]
    by_cases hkl : k < 2 ^ l
    · have := (iK3 k hkl).1; rw [if_pos hkl] at this; exact this
    · have hk' : k - 2 ^ l < 2 ^ l := by omega
      have := (iK3 (k - 2 ^ l) hk').2; rw [if_pos hk'] at this
      have heq1 : A + b * 2 ^ (l + 1) + 2 ^ l + (k - 2 ^ l) = A + b * 2 ^ (l + 1) + k := by omega
      have heq2 : b * 2 ^ (l + 1) + 2 ^ l + (k - 2 ^ l) = b * 2 ^ (l + 1) + k := by omega
      rw [heq1, heq2] at this; exact this
  · intro x hx hxo
    rw [hH4 x hx, iF3 x hx hxo]
  · simp only [ps4, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, uT1, rBs]; omega)) only [rd_set_self, rd_set_ne]
    rw [iBs3, add_toWord]; congr 1; ring

private theorem fastFBlkBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ l b A ta : ℕ} {Y : ℕ → BF64}
    (hN : N ≤ 64) (hℓ : ℓ ≤ N) (hl : l < ℓ) (hb : b < 2 ^ (ℓ - 1 - l))
    (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (hta : regs ≤ ta) (hta2 : ta + N < 2 ^ 64)
    (hA0 : rd s.M rA0 = toWord A) (hBs : rd s.M rBs = toWord (b * 2 ^ (l + 1)))
    (hTr : rd s.M rTr = toWord ta)
    (hT : ∀ i < N, rdK s.M (ta + i) = (wRow ptK N l).getD i 0)
    (hY : ∀ k < 2 ^ (l + 1), rdK s.M (A + b * 2 ^ (l + 1) + k) = Y (b * 2 ^ (l + 1) + k)) :
    (∀ k < 2 ^ (l + 1), rdK (semXIR I (fastFBlkBody N l) s).M (A + b * 2 ^ (l + 1) + k) =
      fwdLevel ptK N l Y (b * 2 ^ (l + 1) + k)) ∧
    (∀ x, regs ≤ x → (x < A + b * 2 ^ (l + 1) ∨ A + (b + 1) * 2 ^ (l + 1) ≤ x) →
      rd (semXIR I (fastFBlkBody N l) s).M x = rd s.M x) ∧
    rd (semXIR I (fastFBlkBody N l) s).M rBs = toWord ((b + 1) * 2 ^ (l + 1)) ∧
    rd (semXIR I (fastFBlkBody N l) s).M rA0 = toWord A ∧
    rd (semXIR I (fastFBlkBody N l) s).M rTr = toWord ta ∧
    Inv (semXIR I (fastFBlkBody N l) s).M ∧
    (semXIR I (fastFBlkBody N l) s).M.size = s.M.size := by
  have h2l : (b + 1) * 2 ^ (l + 1) ≤ 2 ^ ℓ := by
    have h1 : b + 1 ≤ 2 ^ (ℓ - 1 - l) := hb
    calc (b + 1) * 2 ^ (l + 1) ≤ 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (ℓ - 1 - l + (l + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ ℓ := by congr 1; omega
  have hP2 : 2 ^ l < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hbase : b * 2 ^ (l + 1) < 2 ^ 64 := by
    have : b * 2 ^ (l + 1) ≤ (b + 1) * 2 ^ (l + 1) := Nat.mul_le_mul_right _ (Nat.le_succ b)
    omega
  rw [fastFBlkBody, semXIR_seq]
  have hα := alphaNIR_wAt I s hM hN hbase hta hta2 hBs hTr hT
  have hM1 := inv_sem I (wf_alphaNIR N) hM
  have z1 := size_sem I (alphaNIR N) s
  have hH1 := hframeK I (alphaNIR N) s (loK_alphaNIR (N := N))
  have nw1 : ∀ r, (r = rA0 ∨ r = rBs ∨ r = rTr) → rd (semXIR I (alphaNIR N) s).M r = rd s.M r :=
    fun r hr => frame I _ s (wf_alphaNIR N) hM _ (by rcases hr with rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl <;>
          simp +decide [alphaNIR, alphaBody, Writes, Prim.dst, rBit, uT1, rTa, fG, fAl, uI, rN2,
            rC2, cTmp, rA0, rBs, rTr, or_false])
  generalize semXIR I (alphaNIR N) s = s1 at hα hM1 z1 hH1 nw1
  have a0_1 : rd s1.M rA0 = toWord A := (nw1 _ (.inl rfl)).trans hA0
  have bs_1 : rd s1.M rBs = toWord (b * 2 ^ (l + 1)) := (nw1 _ (.inr (.inl rfl))).trans hBs
  have tr_1 : rd s1.M rTr = toWord ta := (nw1 _ (.inr (.inr rfl))).trans hTr
  rw [semXIR_seq]
  set ps2 : List Prim := [.op .add rAL rA0 rBs, .const uT1 (toWord (2 ^ l)), .op .add rAH rAL uT1,
    .const rN1 (toWord (2 ^ l))]
  have w2 : WF (.blk ps2) := by simp +decide [ps2, WF, Prim.dst, rAL, uT1, rAH, rN1, regs]
  have hM2 := inv_sem I w2 hM1
  have z2 := size_sem I (.blk ps2) s1
  have hH2 := hframe I (.blk ps2) s1 (by simp +decide [ps2, Lo, Prim.dst, regs, rAL, uT1, rAH, rN1])
  have nw2 : ∀ r, (r = fAl ∨ r = rA0 ∨ r = rBs ∨ r = rTr) →
      rd (semXIR I (.blk ps2) s1).M r = rd s1.M r := fun r hr =>
    rd_blkN_of_not_writes I ps2 s1 (by
      rcases hr with rfl|rfl|rfl|rfl <;>
        simp +decide [ps2, Prim.dst, rAL, uT1, rAH, rN1, fAl, rA0, rBs, rTr])
  have hs1 := hM1.1; simp only [regs] at hs1
  have hAL2 : rd (semXIR I (.blk ps2) s1).M rAL = toWord (A + b * 2 ^ (l + 1)) := by
    simp only [ps2, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, uT1, rAH, rN1]; omega)) only [rd_set_self, rd_set_ne]
    rw [a0_1, bs_1, add_toWord]
  have hAH2 : rd (semXIR I (.blk ps2) s1).M rAH = toWord (A + b * 2 ^ (l + 1) + 2 ^ l) := by
    simp only [ps2, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, uT1, rAH, rN1]; omega)) only [rd_set_self, rd_set_ne]
    rw [a0_1, bs_1, add_toWord, add_toWord]
  have hN1_2 : rd (semXIR I (.blk ps2) s1).M rN1 = toWord (2 ^ l) := by
    simp only [ps2, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rAL, uT1, rAH, rN1]; omega)) only [rd_set_self, rd_set_ne]
  generalize semXIR I (.blk ps2) s1 = s2 at hM2 z2 hH2 nw2 hAL2 hAH2 hN1_2
  rw [semXIR_seq]
  rw [loopK_eq I fastFPairBody s2 hM2 (by decide) (by decide) (by decide) hN1_2, toNat_toWord hP2]
  have hME : Inv (entryK rC1 rN1 (toWord (2 ^ l)) s2.M) := inv_entryK hM2 (by decide)
  have hE : ∀ x, x ≠ rC1 → x ≠ cTmp → rd (entryK rC1 rN1 (toWord (2 ^ l)) s2.M) x = rd s2.M x :=
    fun x h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  let P : ℕ → St → Prop := fun j s' =>
    Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rAL = toWord (A + b * 2 ^ (l + 1) + j) ∧
    rd s'.M rAH = toWord (A + b * 2 ^ (l + 1) + 2 ^ l + j) ∧
    rdK s'.M fAl = wAt ptK N l (b * 2 ^ (l + 1)) ∧
    rd s'.M rA0 = toWord A ∧ rd s'.M rBs = toWord (b * 2 ^ (l + 1)) ∧ rd s'.M rTr = toWord ta ∧
    (∀ x, regs ≤ x → (x < A + b * 2 ^ (l + 1) ∨ A + (b + 1) * 2 ^ (l + 1) ≤ x) → rd s'.M x = rd s.M x) ∧
    (∀ k < 2 ^ l,
      rdK s'.M (A + b * 2 ^ (l + 1) + k) =
        (if k < j then fwdLevel ptK N l Y (b * 2 ^ (l + 1) + k) else Y (b * 2 ^ (l + 1) + k)) ∧
      rdK s'.M (A + b * 2 ^ (l + 1) + 2 ^ l + k) =
        (if k < j then fwdLevel ptK N l Y (b * 2 ^ (l + 1) + 2 ^ l + k) else Y (b * 2 ^ (l + 1) + 2 ^ l + k)))
  have hstep : ∀ j s', j < 2 ^ l → P j s' → P (j + 1) (decS rC1 (semXIR I fastFPairBody s')) := by
    intro j s' hj ⟨i1, i2, iAL, iAH, iAl, iA0, iBs, iTr, iF, iK⟩
    have h2l1 : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [pow_succ]; ring
    have ha_lt : A + b * 2 ^ (l + 1) + j < A + (b + 1) * 2 ^ (l + 1) := by
      have : (b + 1) * 2 ^ (l + 1) = b * 2 ^ (l + 1) + 2 ^ (l + 1) := by ring
      omega
    have hb_lt : A + b * 2 ^ (l + 1) + 2 ^ l + j < A + (b + 1) * 2 ^ (l + 1) := by
      have : (b + 1) * 2 ^ (l + 1) = b * 2 ^ (l + 1) + 2 ^ (l + 1) := by ring
      omega
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, eM, eZ⟩ :=
      fastFPairBody_sem I s' i1 (a := A + b * 2 ^ (l + 1) + j) (b := A + b * 2 ^ (l + 1) + 2 ^ l + j)
        (by simp only [regs] at hA ⊢; omega) (by omega)
        (by simp only [regs] at hA ⊢; omega) (by omega)
        (by omega) (by omega) (by omega) iAL iAH
    have hd : ∀ x, x ≠ rC1 → rd (decS rC1 (semXIR I fastFPairBody s')).M x = rd (semXIR I fastFPairBody s').M x :=
      fun x hx => rd_decS (Ne.symm hx) _
    have hreg : ∀ x, regs ≤ x → x ≠ rC1 := fun x hx => by simp only [regs, rC1] at hx ⊢; omega
    refine ⟨inv_decS eM (by decide), by rw [size_decS, eZ, i2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd _ (by decide), e4]; congr 1
    · rw [hd _ (by decide), e5]; congr 1
    · rw [rdK_eq (hd _ (by decide)), rdK_eq e6, iAl]
    · rw [hd _ (by decide), e7, iA0]
    · rw [hd _ (by decide), e8, iBs]
    · rw [hd _ (by decide), e9, iTr]
    · intro x hx hxo
      rw [hd x (hreg x hx), e3 x hx (by omega) (by omega), iF x hx hxo]
    · intro k hk
      have ⟨hlo_j, hhi_j⟩ := iK j hj
      rw [if_neg (Nat.lt_irrefl j)] at hlo_j hhi_j
      constructor
      · rw [rdK_eq (hd _ (hreg _ (by simp only [regs] at hA ⊢; omega)))]
        by_cases hkj : k = j
        · subst hkj; rw [if_pos (Nat.lt_succ_self k), e1, hlo_j, hhi_j, iAl]
          have := fwdLevel_lo ptK N l (b * 2 ^ l + k) Y
          rw [loP_bx l b k hk, hiP_bx l b k hk, baseP_bx l b k hk] at this
          rw [this]
        · rw [rdK_eq (e3 _ (by simp only [regs] at hA ⊢; omega) (by omega) (by omega)), (iK k hk).1]
          by_cases hlt : k < j
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      · rw [rdK_eq (hd _ (hreg _ (by simp only [regs] at hA ⊢; omega)))]
        by_cases hkj : k = j
        · subst hkj; rw [if_pos (Nat.lt_succ_self k), e2, hlo_j, hhi_j, iAl]
          have := fwdLevel_hi ptK N l (b * 2 ^ l + k) Y
          rw [loP_bx l b k hk, hiP_bx l b k hk, baseP_bx l b k hk] at this
          rw [this]
        · rw [rdK_eq (e3 _ (by simp only [regs] at hA ⊢; omega) (by omega) (by omega)), (iK k hk).2]
          by_cases hlt : k < j
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
  have hP0 : P 0 ⟨entryK rC1 rN1 (toWord (2 ^ l)) s2.M, s2.o⟩ := by
    have hreg : ∀ x, regs ≤ x → x ≠ rC1 ∧ x ≠ cTmp := fun x hx => by
      simp only [regs, rC1, cTmp] at hx ⊢; omega
    refine ⟨hME, by simp only [size_entryK, z2, z1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), hAL2, Nat.add_zero]; rfl
    · dsimp only; rw [hE _ (by decide) (by decide), hAH2, Nat.add_zero]; rfl
    · dsimp only; rw [rdK_eq (hE _ (by decide) (by decide)), rdK_eq (nw2 _ (.inl rfl)), hα]
    · dsimp only; rw [hE _ (by decide) (by decide), nw2 _ (.inr (.inl rfl)), a0_1]
    · dsimp only; rw [hE _ (by decide) (by decide), nw2 _ (.inr (.inr (.inl rfl))), bs_1]
    · dsimp only; rw [hE _ (by decide) (by decide), nw2 _ (.inr (.inr (.inr rfl))), tr_1]
    · intro x hx _
      dsimp only
      rw [hE x (hreg x hx).1 (hreg x hx).2, hH2 x hx, hH1 x hx]
    · intro k hk
      have h2l1 : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [pow_succ]; ring
      dsimp only
      constructor
      · rw [if_neg (Nat.not_lt_zero _), ← hY k (by omega)]
        exact rdK_eq ((hE _ (hreg _ (by simp only [regs] at hA ⊢; omega)).1
          (hreg _ (by simp only [regs] at hA ⊢; omega)).2).trans
          ((hH2 _ (by simp only [regs] at hA ⊢; omega)).trans (hH1 _ (by simp only [regs] at hA ⊢; omega))))
      · rw [if_neg (Nat.not_lt_zero _), show b * 2 ^ (l + 1) + 2 ^ l + k = b * 2 ^ (l + 1) + (2 ^ l + k) by ring, ← hY (2 ^ l + k) (by omega), show A + b * 2 ^ (l + 1) + (2 ^ l + k) = A + b * 2 ^ (l + 1) + 2 ^ l + k by ring]
        exact rdK_eq ((hE _ (hreg _ (by simp only [regs] at hA ⊢; omega)).1
          (hreg _ (by simp only [regs] at hA ⊢; omega)).2).trans
          ((hH2 _ (by simp only [regs] at hA ⊢; omega)).trans (hH1 _ (by simp only [regs] at hA ⊢; omega))))
  have hL := iterL_ind (f := semXIR I fastFPairBody) (c := rC1) (m := 2 ^ l) P hstep (2 ^ l) 0 _
    (by omega) hP0
  rw [Nat.zero_add] at hL
  generalize iterL (semXIR I fastFPairBody) rC1 (2 ^ l) ⟨entryK rC1 rN1 (toWord (2 ^ l)) s2.M, s2.o⟩ = s3 at hL
  obtain ⟨iM3, iZ3, -, -, -, iA03, iBs3, iTr3, iF3, iK3⟩ := hL
  set ps4 : List Prim := [.const uT1 (toWord (2 ^ (l + 1))), .op .add rBs rBs uT1]
  have w4 : WF (.blk ps4) := by simp +decide [ps4, WF, Prim.dst, uT1, rBs, regs]
  have hM4 := inv_sem I w4 iM3
  have z4 := size_sem I (.blk ps4) s3
  have hH4 := hframe I (.blk ps4) s3 (by simp +decide [ps4, Lo, Prim.dst, regs, uT1, rBs])
  have nw4 : ∀ r, (r = rA0 ∨ r = rTr) → rd (semXIR I (.blk ps4) s3).M r = rd s3.M r := fun r hr =>
    rd_blkN_of_not_writes I _ _ (by rcases hr with rfl|rfl <;> simp +decide [ps4, Prim.dst, uT1, rBs, rA0, rTr])
  have hs3 := iM3.1; simp only [regs] at hs3
  refine ⟨?_, ?_, ?_, (nw4 _ (.inl rfl)).trans iA03, (nw4 _ (.inr rfl)).trans iTr3, hM4, by omega⟩
  · intro k hk
    have h2l1 : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [pow_succ]; ring
    rw [rdK_eq (hH4 _ (by simp only [regs] at hA ⊢; omega))]
    by_cases hkl : k < 2 ^ l
    · have := (iK3 k hkl).1; rw [if_pos hkl] at this; exact this
    · have hk' : k - 2 ^ l < 2 ^ l := by omega
      have := (iK3 (k - 2 ^ l) hk').2; rw [if_pos hk'] at this
      have heq1 : A + b * 2 ^ (l + 1) + 2 ^ l + (k - 2 ^ l) = A + b * 2 ^ (l + 1) + k := by omega
      have heq2 : b * 2 ^ (l + 1) + 2 ^ l + (k - 2 ^ l) = b * 2 ^ (l + 1) + k := by omega
      rw [heq1, heq2] at this; exact this
  · intro x hx hxo
    rw [hH4 x hx, iF3 x hx hxo]
  · simp only [ps4, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, uT1, rBs]; omega)) only [rd_set_self, rd_set_ne]
    rw [iBs3, add_toWord]; congr 1; ring

private theorem fastLevelIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ tb l A : ℕ} {Y : ℕ → BF64}
    (hN : N ≤ 64) (hℓ : ℓ ≤ N) (hl : l < ℓ)
    (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow ptK N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (fastLevelIR N ℓ tb l) s).M (A + i) = bflyLevel ptK N 0 l Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (fastLevelIR N ℓ tb l) s).M x = rd s.M x) ∧
    Inv (semXIR I (fastLevelIR N ℓ tb l) s).M := by
  have hnb : 2 ^ (ℓ - 1 - l) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hbl : 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) = 2 ^ ℓ := by
    rw [← pow_add]; congr 1; omega
  have hta2 : tb + N * l + N < 2 ^ 64 := by
    have : N * l + N = N * (l + 1) := by ring
    have : N * (l + 1) ≤ N * N := Nat.mul_le_mul_left N (by omega)
    omega
  rw [fastLevelIR, semXIR_seq]
  set ps0 : List Prim := [.const rBs 0, .const rTr (toWord (tb + N * l)), .const rN3 (toWord (2 ^ (ℓ - 1 - l)))]
  have w0 : WF (.blk ps0) := by simp +decide [ps0, WF, Prim.dst, rBs, rTr, rN3, regs]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk ps0) s
  have hH0 := hframe I (.blk ps0) s (by simp +decide [ps0, Lo, Prim.dst, regs, rBs, rTr, rN3])
  have hs := hM.1; simp only [regs] at hs
  have hA0_0 : rd (semXIR I (.blk ps0) s).M rA0 = toWord A :=
    (rd_blkN_of_not_writes I _ _ (by simp +decide [ps0, Prim.dst, rBs, rTr, rN3, rA0])).trans hA0
  have hBs0 : rd (semXIR I (.blk ps0) s).M rBs = toWord 0 := by
    simp only [ps0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rBs, rTr, rN3]; omega)) only [rd_set_self, rd_set_ne]
    rfl
  have hTr0 : rd (semXIR I (.blk ps0) s).M rTr = toWord (tb + N * l) := by
    simp only [ps0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rBs, rTr, rN3]; omega)) only [rd_set_self, rd_set_ne]
  have hN3_0 : rd (semXIR I (.blk ps0) s).M rN3 = toWord (2 ^ (ℓ - 1 - l)) := by
    simp only [ps0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rBs, rTr, rN3]; omega)) only [rd_set_self, rd_set_ne]
  generalize semXIR I (.blk ps0) s = s0 at hM0 z0 hH0 hA0_0 hBs0 hTr0 hN3_0
  rw [loopK_eq I (fastBlkBody N l) s0 hM0 (by decide) (by decide) (by decide) hN3_0, toNat_toWord hnb]
  have hME : Inv (entryK rC3 rN3 (toWord (2 ^ (ℓ - 1 - l))) s0.M) := inv_entryK hM0 (by decide)
  have hE : ∀ x, x ≠ rC3 → x ≠ cTmp → rd (entryK rC3 rN3 (toWord (2 ^ (ℓ - 1 - l))) s0.M) x = rd s0.M x :=
    fun x h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  let P : ℕ → St → Prop := fun b s' =>
    Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rBs = toWord (b * 2 ^ (l + 1)) ∧ rd s'.M rA0 = toWord A ∧ rd s'.M rTr = toWord (tb + N * l) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    (∀ i < 2 ^ ℓ, rdK s'.M (A + i) = if i < b * 2 ^ (l + 1) then bflyLevel ptK N 0 l Y i else Y i)
  have hstep : ∀ b s', b < 2 ^ (ℓ - 1 - l) → P b s' → P (b + 1) (decS rC3 (semXIR I (fastBlkBody N l) s')) := by
    intro b s' hb ⟨i1, i2, iBs, iA0, iTr, iF, iI⟩
    have hT : ∀ i < N, rdK s'.M (tb + N * l + i) = (wRow ptK N l).getD i 0 := fun i hi => by
      have : N * l + i < N * N := by
        have : N * l + N = N * (l + 1) := by ring
        have : N * (l + 1) ≤ N * N := Nat.mul_le_mul_left N (by omega)
        omega
      rw [← hW l (by omega) i hi]
      exact rdK_eq (iF _ (by simp only [regs] at htb ⊢; omega) (by omega))
    have hYb : ∀ k < 2 ^ (l + 1), rdK s'.M (A + b * 2 ^ (l + 1) + k) = Y (b * 2 ^ (l + 1) + k) := fun k hk => by
      have hlt : b * 2 ^ (l + 1) + k < 2 ^ ℓ := by
        have h1 : (b + 1) * 2 ^ (l + 1) ≤ 2 ^ ℓ := by
          calc (b + 1) * 2 ^ (l + 1) ≤ 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) := Nat.mul_le_mul_right _ hb
            _ = 2 ^ ℓ := hbl
        have : (b + 1) * 2 ^ (l + 1) = b * 2 ^ (l + 1) + 2 ^ (l + 1) := by ring
        omega
      rw [show A + b * 2 ^ (l + 1) + k = A + (b * 2 ^ (l + 1) + k) by ring, iI _ hlt, if_neg (by omega)]
    obtain ⟨e1, e2, eBs, eA0, eTr, eM, eZ⟩ :=
      fastBlkBody_sem I s' i1 hN hℓ hl hb hA hA2 (by omega) (by simp only [regs] at htb ⊢; omega) hta2
        iA0 iBs iTr hT hYb
    have hd : ∀ x, x ≠ rC3 → rd (decS rC3 (semXIR I (fastBlkBody N l) s')).M x = rd (semXIR I (fastBlkBody N l) s').M x :=
      fun x hx => rd_decS (Ne.symm hx) _
    have hreg : ∀ x, regs ≤ x → x ≠ rC3 := fun x hx => by simp only [regs, rC3] at hx ⊢; omega
    have hbl1 : (b + 1) * 2 ^ (l + 1) ≤ 2 ^ ℓ := by
      calc (b + 1) * 2 ^ (l + 1) ≤ 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) := Nat.mul_le_mul_right _ hb
        _ = 2 ^ ℓ := hbl
    refine ⟨inv_decS eM (by decide), by rw [size_decS, eZ, i2],
      (hd _ (by decide)).trans eBs, (hd _ (by decide)).trans eA0, (hd _ (by decide)).trans eTr, ?_, ?_⟩
    · intro x hx hxo
      rw [hd x (hreg x hx), e2 x hx (by omega), iF x hx hxo]
    · intro i hi
      rw [rdK_eq (hd _ (hreg _ (by simp only [regs] at hA ⊢; omega)))]
      by_cases hlt : i < b * 2 ^ (l + 1)
      · rw [if_pos (by have : b * 2 ^ (l + 1) ≤ (b + 1) * 2 ^ (l + 1) := Nat.mul_le_mul_right _ (Nat.le_succ b); omega),
          rdK_eq (e2 _ (by simp only [regs] at hA ⊢; omega) (by omega)), iI i hi, if_pos hlt]
      · by_cases hlt2 : i < (b + 1) * 2 ^ (l + 1)
        · rw [if_pos hlt2]
          have hk : i - b * 2 ^ (l + 1) < 2 ^ (l + 1) := by
            have : (b + 1) * 2 ^ (l + 1) = b * 2 ^ (l + 1) + 2 ^ (l + 1) := by ring
            omega
          have := e1 (i - b * 2 ^ (l + 1)) hk
          rw [show A + b * 2 ^ (l + 1) + (i - b * 2 ^ (l + 1)) = A + i by omega,
            show b * 2 ^ (l + 1) + (i - b * 2 ^ (l + 1)) = i by omega] at this
          exact this
        · rw [if_neg hlt2, rdK_eq (e2 _ (by simp only [regs] at hA ⊢; omega) (by omega)), iI i hi, if_neg hlt]
  have hP0 : P 0 ⟨entryK rC3 rN3 (toWord (2 ^ (ℓ - 1 - l))) s0.M, s0.o⟩ := by
    have hreg : ∀ x, regs ≤ x → x ≠ rC3 ∧ x ≠ cTmp := fun x hx => by simp only [regs, rC3, cTmp] at hx ⊢; omega
    refine ⟨hME, by simp only [size_entryK, z0], ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), hBs0, Nat.zero_mul]
    · dsimp only; rw [hE _ (by decide) (by decide), hA0_0]
    · dsimp only; rw [hE _ (by decide) (by decide), hTr0]
    · intro x hx _; dsimp only; rw [hE x (hreg x hx).1 (hreg x hx).2, hH0 x hx]
    · intro i hi; dsimp only; rw [Nat.zero_mul, if_neg (Nat.not_lt_zero _), ← hY i hi]
      exact rdK_eq ((hE _ (hreg _ (by simp only [regs] at hA ⊢; omega)).1
        (hreg _ (by simp only [regs] at hA ⊢; omega)).2).trans (hH0 _ (by simp only [regs] at hA ⊢; omega)))
  have hL := iterL_ind (f := semXIR I (fastBlkBody N l)) (c := rC3) (m := 2 ^ (ℓ - 1 - l)) P hstep
    (2 ^ (ℓ - 1 - l)) 0 _ (by omega) hP0
  rw [Nat.zero_add] at hL
  obtain ⟨hM', -, -, -, -, hF', hI'⟩ := hL
  refine ⟨fun i hi => ?_, hF', hM'⟩
  rw [hI' i hi, hbl, if_pos hi]

private theorem fastFLevelIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ tb l A : ℕ} {Y : ℕ → BF64}
    (hN : N ≤ 64) (hℓ : ℓ ≤ N) (hl : l < ℓ)
    (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64) (hsz : A + 2 ^ ℓ ≤ s.M.size)
    (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow ptK N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (fastFLevelIR N ℓ tb l) s).M (A + i) = fwdLevel ptK N l Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (fastFLevelIR N ℓ tb l) s).M x = rd s.M x) ∧
    Inv (semXIR I (fastFLevelIR N ℓ tb l) s).M := by
  have hnb : 2 ^ (ℓ - 1 - l) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hbl : 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) = 2 ^ ℓ := by
    rw [← pow_add]; congr 1; omega
  have hta2 : tb + N * l + N < 2 ^ 64 := by
    have : N * l + N = N * (l + 1) := by ring
    have : N * (l + 1) ≤ N * N := Nat.mul_le_mul_left N (by omega)
    omega
  rw [fastFLevelIR, semXIR_seq]
  set ps0 : List Prim := [.const rBs 0, .const rTr (toWord (tb + N * l)), .const rN3 (toWord (2 ^ (ℓ - 1 - l)))]
  have w0 : WF (.blk ps0) := by simp +decide [ps0, WF, Prim.dst, rBs, rTr, rN3, regs]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk ps0) s
  have hH0 := hframe I (.blk ps0) s (by simp +decide [ps0, Lo, Prim.dst, regs, rBs, rTr, rN3])
  have hs := hM.1; simp only [regs] at hs
  have hA0_0 : rd (semXIR I (.blk ps0) s).M rA0 = toWord A :=
    (rd_blkN_of_not_writes I _ _ (by simp +decide [ps0, Prim.dst, rBs, rTr, rN3, rA0])).trans hA0
  have hBs0 : rd (semXIR I (.blk ps0) s).M rBs = toWord 0 := by
    simp only [ps0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rBs, rTr, rN3]; omega)) only [rd_set_self, rd_set_ne]
    rfl
  have hTr0 : rd (semXIR I (.blk ps0) s).M rTr = toWord (tb + N * l) := by
    simp only [ps0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rBs, rTr, rN3]; omega)) only [rd_set_self, rd_set_ne]
  have hN3_0 : rd (semXIR I (.blk ps0) s).M rN3 = toWord (2 ^ (ℓ - 1 - l)) := by
    simp only [ps0, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rBs, rTr, rN3]; omega)) only [rd_set_self, rd_set_ne]
  generalize semXIR I (.blk ps0) s = s0 at hM0 z0 hH0 hA0_0 hBs0 hTr0 hN3_0
  rw [loopK_eq I (fastFBlkBody N l) s0 hM0 (by decide) (by decide) (by decide) hN3_0, toNat_toWord hnb]
  have hME : Inv (entryK rC3 rN3 (toWord (2 ^ (ℓ - 1 - l))) s0.M) := inv_entryK hM0 (by decide)
  have hE : ∀ x, x ≠ rC3 → x ≠ cTmp → rd (entryK rC3 rN3 (toWord (2 ^ (ℓ - 1 - l))) s0.M) x = rd s0.M x :=
    fun x h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  let P : ℕ → St → Prop := fun b s' =>
    Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M rBs = toWord (b * 2 ^ (l + 1)) ∧ rd s'.M rA0 = toWord A ∧ rd s'.M rTr = toWord (tb + N * l) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
    (∀ i < 2 ^ ℓ, rdK s'.M (A + i) = if i < b * 2 ^ (l + 1) then fwdLevel ptK N l Y i else Y i)
  have hstep : ∀ b s', b < 2 ^ (ℓ - 1 - l) → P b s' → P (b + 1) (decS rC3 (semXIR I (fastFBlkBody N l) s')) := by
    intro b s' hb ⟨i1, i2, iBs, iA0, iTr, iF, iI⟩
    have hT : ∀ i < N, rdK s'.M (tb + N * l + i) = (wRow ptK N l).getD i 0 := fun i hi => by
      have : N * l + i < N * N := by
        have : N * l + N = N * (l + 1) := by ring
        have : N * (l + 1) ≤ N * N := Nat.mul_le_mul_left N (by omega)
        omega
      rw [← hW l (by omega) i hi]
      exact rdK_eq (iF _ (by simp only [regs] at htb ⊢; omega) (by omega))
    have hYb : ∀ k < 2 ^ (l + 1), rdK s'.M (A + b * 2 ^ (l + 1) + k) = Y (b * 2 ^ (l + 1) + k) := fun k hk => by
      have hlt : b * 2 ^ (l + 1) + k < 2 ^ ℓ := by
        have h1 : (b + 1) * 2 ^ (l + 1) ≤ 2 ^ ℓ := by
          calc (b + 1) * 2 ^ (l + 1) ≤ 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) := Nat.mul_le_mul_right _ hb
            _ = 2 ^ ℓ := hbl
        have : (b + 1) * 2 ^ (l + 1) = b * 2 ^ (l + 1) + 2 ^ (l + 1) := by ring
        omega
      rw [show A + b * 2 ^ (l + 1) + k = A + (b * 2 ^ (l + 1) + k) by ring, iI _ hlt, if_neg (by omega)]
    obtain ⟨e1, e2, eBs, eA0, eTr, eM, eZ⟩ :=
      fastFBlkBody_sem I s' i1 hN hℓ hl hb hA hA2 (by omega) (by simp only [regs] at htb ⊢; omega) hta2
        iA0 iBs iTr hT hYb
    have hd : ∀ x, x ≠ rC3 → rd (decS rC3 (semXIR I (fastFBlkBody N l) s')).M x = rd (semXIR I (fastFBlkBody N l) s').M x :=
      fun x hx => rd_decS (Ne.symm hx) _
    have hreg : ∀ x, regs ≤ x → x ≠ rC3 := fun x hx => by simp only [regs, rC3] at hx ⊢; omega
    have hbl1 : (b + 1) * 2 ^ (l + 1) ≤ 2 ^ ℓ := by
      calc (b + 1) * 2 ^ (l + 1) ≤ 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) := Nat.mul_le_mul_right _ hb
        _ = 2 ^ ℓ := hbl
    refine ⟨inv_decS eM (by decide), by rw [size_decS, eZ, i2],
      (hd _ (by decide)).trans eBs, (hd _ (by decide)).trans eA0, (hd _ (by decide)).trans eTr, ?_, ?_⟩
    · intro x hx hxo
      rw [hd x (hreg x hx), e2 x hx (by omega), iF x hx hxo]
    · intro i hi
      rw [rdK_eq (hd _ (hreg _ (by simp only [regs] at hA ⊢; omega)))]
      by_cases hlt : i < b * 2 ^ (l + 1)
      · rw [if_pos (by have : b * 2 ^ (l + 1) ≤ (b + 1) * 2 ^ (l + 1) := Nat.mul_le_mul_right _ (Nat.le_succ b); omega),
          rdK_eq (e2 _ (by simp only [regs] at hA ⊢; omega) (by omega)), iI i hi, if_pos hlt]
      · by_cases hlt2 : i < (b + 1) * 2 ^ (l + 1)
        · rw [if_pos hlt2]
          have hk : i - b * 2 ^ (l + 1) < 2 ^ (l + 1) := by
            have : (b + 1) * 2 ^ (l + 1) = b * 2 ^ (l + 1) + 2 ^ (l + 1) := by ring
            omega
          have := e1 (i - b * 2 ^ (l + 1)) hk
          rw [show A + b * 2 ^ (l + 1) + (i - b * 2 ^ (l + 1)) = A + i by omega,
            show b * 2 ^ (l + 1) + (i - b * 2 ^ (l + 1)) = i by omega] at this
          exact this
        · rw [if_neg hlt2, rdK_eq (e2 _ (by simp only [regs] at hA ⊢; omega) (by omega)), iI i hi, if_neg hlt]
  have hP0 : P 0 ⟨entryK rC3 rN3 (toWord (2 ^ (ℓ - 1 - l))) s0.M, s0.o⟩ := by
    have hreg : ∀ x, regs ≤ x → x ≠ rC3 ∧ x ≠ cTmp := fun x hx => by simp only [regs, rC3, cTmp] at hx ⊢; omega
    refine ⟨hME, by simp only [size_entryK, z0], ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), hBs0, Nat.zero_mul]
    · dsimp only; rw [hE _ (by decide) (by decide), hA0_0]
    · dsimp only; rw [hE _ (by decide) (by decide), hTr0]
    · intro x hx _; dsimp only; rw [hE x (hreg x hx).1 (hreg x hx).2, hH0 x hx]
    · intro i hi; dsimp only; rw [Nat.zero_mul, if_neg (Nat.not_lt_zero _), ← hY i hi]
      exact rdK_eq ((hE _ (hreg _ (by simp only [regs] at hA ⊢; omega)).1
        (hreg _ (by simp only [regs] at hA ⊢; omega)).2).trans (hH0 _ (by simp only [regs] at hA ⊢; omega)))
  have hL := iterL_ind (f := semXIR I (fastFBlkBody N l)) (c := rC3) (m := 2 ^ (ℓ - 1 - l)) P hstep
    (2 ^ (ℓ - 1 - l)) 0 _ (by omega) hP0
  rw [Nat.zero_add] at hL
  obtain ⟨hM', -, -, -, -, hF', hI'⟩ := hL
  refine ⟨fun i hi => ?_, hF', hM'⟩
  rw [hI' i hi, hbl, if_pos hi]

private theorem bflyNIRFGo_sem (I : Array Word) (s : St) (hM : Inv s.M) {N A tb ℓ : ℕ} (hN : N ≤ 64)
    {Y : ℕ → BF64} (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow ptK N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    ∀ k ≤ ℓ,
      (∀ i < 2 ^ ℓ, rdK (semXIR I (bflyNIRFGo N ℓ tb k) s).M (A + i) = bflyRun ptK N 0 k Y i) ∧
      (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (bflyNIRFGo N ℓ tb k) s).M x = rd s.M x) ∧
      Inv (semXIR I (bflyNIRFGo N ℓ tb k) s).M
  | 0, _ => ⟨hY, fun _ _ _ => rfl, hM⟩
  | k + 1, hk => by
      obtain ⟨ihY, ihF, ihM⟩ := bflyNIRFGo_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY k (by omega)
      have z1 := size_sem I (bflyNIRFGo N ℓ tb k) s
      have a1 : rd (semXIR I (bflyNIRFGo N ℓ tb k) s).M rA0 = toWord A :=
        (frame I _ s (wf_bflyNIRFGo N ℓ tb k) hM rA0 (by decide) (bflyNIRFGo_nwAL N ℓ tb k)).trans hA0
      have hW1 : ∀ v < N, ∀ i < N, rdK (semXIR I (bflyNIRFGo N ℓ tb k) s).M (tb + N * v + i) = (wRow ptK N v).getD i 0 :=
        fun v hv i hi => by
          have : N * v + i < N * N := by
            have : N * v + N = N * (v + 1) := by ring
            have : N * (v + 1) ≤ N * N := Nat.mul_le_mul_left N (by omega)
            omega
          rw [← hW v hv i hi]
          exact rdK_eq (ihF _ (by simp only [regs] at htb ⊢; omega) (by omega))
      rw [bflyNIRFGo, semXIR_seq]
      obtain ⟨eY, eF, eM⟩ := fastLevelIR_sem I _ ihM hN hℓ (l := k) (by omega) hA hA2 (by omega) htb htb2 hdisj a1 hW1 ihY
      exact ⟨eY, fun x hx hxo => (eF x hx hxo).trans (ihF x hx hxo), eM⟩

/-- **Hoisted-α inverse NTT semantics** (identical interface to `bflyNIR_sem`). -/
theorem bflyNIRF_sem (I : Array Word) (s : St) (hM : Inv s.M) {N A tb ℓ : ℕ} (hN : N ≤ 64) {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow ptK N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (bflyNIRF N ℓ tb) s).M (A + i) = bflyRun ptK N 0 ℓ Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (bflyNIRF N ℓ tb) s).M x = rd s.M x) ∧
    Inv (semXIR I (bflyNIRF N ℓ tb) s).M :=
  bflyNIRFGo_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY ℓ le_rfl

private theorem fwdNIRFGo_sem (I : Array Word) (s : St) (hM : Inv s.M) {N A tb ℓ : ℕ} (hN : N ≤ 64)
    {Y : ℕ → BF64} (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow ptK N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    ∀ k ≤ ℓ,
      (∀ i < 2 ^ ℓ, rdK (semXIR I (fwdNIRFGo N ℓ tb k) s).M (A + i) = fwdTopN N ℓ k Y i) ∧
      (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (fwdNIRFGo N ℓ tb k) s).M x = rd s.M x) ∧
      Inv (semXIR I (fwdNIRFGo N ℓ tb k) s).M
  | 0, _ => ⟨hY, fun _ _ _ => rfl, hM⟩
  | k + 1, hk => by
      obtain ⟨ihY, ihF, ihM⟩ := fwdNIRFGo_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY k (by omega)
      have z1 := size_sem I (fwdNIRFGo N ℓ tb k) s
      have a1 : rd (semXIR I (fwdNIRFGo N ℓ tb k) s).M rA0 = toWord A :=
        (frame I _ s (wf_fwdNIRFGo N ℓ tb k) hM rA0 (by decide) (fwdNIRFGo_nwAL N ℓ tb k)).trans hA0
      have hW1 : ∀ v < N, ∀ i < N, rdK (semXIR I (fwdNIRFGo N ℓ tb k) s).M (tb + N * v + i) = (wRow ptK N v).getD i 0 :=
        fun v hv i hi => by
          have : N * v + i < N * N := by
            have : N * v + N = N * (v + 1) := by ring
            have : N * (v + 1) ≤ N * N := Nat.mul_le_mul_left N (by omega)
            omega
          rw [← hW v hv i hi]
          exact rdK_eq (ihF _ (by simp only [regs] at htb ⊢; omega) (by omega))
      rw [fwdNIRFGo, semXIR_seq]
      obtain ⟨eY, eF, eM⟩ := fastFLevelIR_sem I _ ihM hN hℓ (l := ℓ - 1 - k) (by omega) hA hA2 (by omega) htb htb2 hdisj a1 hW1 ihY
      exact ⟨eY, fun x hx hxo => (eF x hx hxo).trans (ihF x hx hxo), eM⟩

/-- **Hoisted-α forward NTT semantics** (identical interface to `fwdNIR_sem`). -/
theorem fwdNIRF_sem (I : Array Word) (s : St) (hM : Inv s.M) {N A tb ℓ : ℕ} (hN : N ≤ 64) {Y : ℕ → BF64}
    (hℓ : ℓ ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ ℓ < 2 ^ 64)
    (hsz : A + 2 ^ ℓ ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ ℓ ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow ptK N v).getD i 0)
    (hY : ∀ i < 2 ^ ℓ, rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ ℓ, rdK (semXIR I (fwdNIRF N ℓ tb) s).M (A + i) = fwdRun ptK N ℓ Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ ℓ ≤ x) → rd (semXIR I (fwdNIRF N ℓ tb) s).M x = rd s.M x) ∧
    Inv (semXIR I (fwdNIRF N ℓ tb) s).M := by
  have h := fwdNIRFGo_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY ℓ le_rfl
  refine ⟨fun i hi => (h.1 i hi).trans ?_, h.2⟩
  rw [fwdRun_topN N ℓ Y ℓ le_rfl, Nat.sub_self]; rfl

end Lvm.X
