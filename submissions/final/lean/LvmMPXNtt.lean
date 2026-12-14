import LvmXNtt

/-!
# The additive NTTs at any table dimension `N`

M′ decodes `C_main` with `coeffsAt ptK 19` (`nLogMP`): level 0's codeword has `2^19` positions, so the forward
NTT runs at `ℓ = 19` and needs the basis table `wRow ptK 19 v`, `v < 19` (`19²` words). The programs are
`LvmXNtt`'s with the table's dimension a parameter:

* `wtabNIR N tb`: rows `0 … N − 1` of `N` entries at `tb + N v + i`;
* `alphaNIR N`: `wAt ptK N l base` over the bits `i < N`;
* `bflyNIR N ℓ tb`, `fwdNIR N ℓ tb`: the inverse and forward NTTs, table row stride `N`.

Adjacent butterflies share the scan. For level zero the second base differs
only in bit one. On every other level it is the same base. A single butterfly
costs 64 + 14 N. A pair of consecutive butterflies with loop overhead
costs 122 + 14 N. The singleton case uses the ordinary scan.
-/

namespace Lvm.X

open RecursionFast Finset Lvm.Nb

/-! ## The programs -/

/-- Accumulate one bit of the block, advancing the table pointer while
shifting the argument in uI. Word multiplication by zero or one selects
the summand, so a separate negation and mask are unnecessary. -/
def alphaScanBit : XIR :=
  .seq (.load fG rTa)
    (.blk [.op .and rBit uI cOne, .op .mul fG fG rBit, .op .xor fAl fAl fG,
      .op .add rTa rTa cOne, .op .shr uI uI cOne])

/-- **`α`** over the `N` bits of the block at `rBs`, from the table row at `rTr` (`alphaIR` at `N`). -/
def alphaNIR (N : ℕ) : XIR :=
  .seq (.blk [.const fAl 0, .op .or uI rBs rBs, .op .or rTa rTr rTr, .const rN2 (toWord N)])
    (.loopK rC2 rN2 (toWord N) alphaScanBit)

/-- At level zero toggle the contribution of bit one. At positive levels
the preceding butterfly already computed the required table sum. -/
def alphaReuse : XIR :=
  .ite rLv (.blk []) (.seq (.blk [.op .add rTa rTr cOne])
    (.seq (.load fG rTa) (.blk [.op .xor fAl fAl fG])))

def alphaSelect (N : ℕ) (cached : Bool) : XIR :=
  if cached then alphaReuse else alphaNIR N

def bundleN (ℓ : ℕ) (p : Bool → XIR) : XIR :=
  if 2 ≤ ℓ then .seq (p false) (p true) else p false

def pairFee (N ℓ : ℕ) : ℕ :=
  if 2 ≤ ℓ then 61 + 7 * N else 67 + 14 * N

/-- **One butterfly** (`pairBody` at `N`). -/
def pairNBody (N : ℕ) (cached : Bool) : XIR :=
  .seq (.blk pairPs) (.seq (alphaSelect N cached) (.seq arithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))

/-- **A level** (`levelIR` at `N`). -/
def levelNIR (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 2)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 2))) (bundleN ℓ (pairNBody N)))

/-- A level, then the next level and table row (stride `N`). -/
def lvlNStep (N ℓ : ℕ) : XIR :=
  .seq (levelNIR N ℓ) (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])

/-- **The inverse NTT** at table dimension `N`: levels `0 … ℓ − 1` on the row at `rA0`. -/
def bflyNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (lvlNStep N ℓ))

/-- Row `0` of the table (`N` entries). -/
def row0NIR (N : ℕ) : XIR :=
  .seq (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) (.loopK rC2 rN2 (toWord N) row0Body)

/-- Row `v + 1`, one entry (stored `N` cells on). -/
def rowNBody (N : ℕ) : XIR :=
  .seq (.load fU rTa) (.seq (.blk [.op .xor fW fU cOne])
    (.seq (mulK fH fU fW) (.seq (mulK fN fH fAl) (.seq (.blk [.const uT1 (toWord N), .op .add rAH rTa uT1])
      (.seq (.store rAH fN) (.blk [.op .add rTa rTa cOne]))))))

/-- Row `v + 1` from row `v` (`rowIR` at `N`). -/
def rowNIR (N : ℕ) : XIR :=
  .seq (.blk [.op .add uT1 rLv cOne, .op .add rTa rTr uT1])
    (.seq (.load fU rTa) (.seq (.blk [.op .xor fW fU cOne])
      (.seq (mulK fH fU fW) (.seq (invK fAl fH) (.seq (.blk [.op .or rTa rTr rTr, .const rN2 (toWord N)])
        (.seq (.loopK rC2 rN2 (toWord N) (rowNBody N))
          (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])))))))

/-- **The basis table** of dimension `N` at `tb`: row `0`, then rows `1 … N − 1`. -/
def wtabNIR (N tb : ℕ) : XIR :=
  .seq (.blk [.const rTr (toWord tb)]) (.seq (row0NIR N) (.seq (.blk [.const rLv 0, .const rN3 (toWord (N - 1))])
    (.loopK rC3 rN3 (toWord (N - 1)) (rowNIR N))))

/-- **One forward butterfly** (`fpairBody` at `N`). -/
def fpairNBody (N : ℕ) (cached : Bool) : XIR :=
  .seq (.blk pairPs) (.seq (alphaSelect N cached) (.seq farithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))

/-- **A forward level** (`flevelIR` at `N`). -/
def flevelNIR (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 2)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 2))) (bundleN ℓ (fpairNBody N)))

/-- The level's registers: `rLv := rKf − 1`, `rTr := tb + N rLv`. -/
def fPreN (N : ℕ) : List Prim :=
  [.op .sub rLv rKf cOne, .const uT1 (toWord N), .op .mul rTr rLv uT1, .op .add rTr rTr rTbf]

/-- One forward step. -/
def fStepN (N ℓ : ℕ) : XIR := .seq (.blk (fPreN N)) (.seq (flevelNIR N ℓ) (.blk [.op .sub rKf rKf cOne]))

/-- **The forward NTT** at table dimension `N`: levels `ℓ − 1 … 0` on the row at `rA0`. -/
def fwdNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (fStepN N ℓ))

theorem wtabNIR_15 (tb : ℕ) : wtabNIR 15 tb = wtabIR tb := rfl

/-! ## Costs -/

theorem cost_alphaNIR (N t : ℕ) (hN : N < 2 ^ 64) : cost (alphaNIR N) t = 16 + 14 * N := by
  simp only [alphaNIR, alphaScanBit, cost, blkSteps, List.length_cons, List.length_nil, toNat_toWord hN]
  norm_num; ring

theorem cost_pairNBody (N t : ℕ) (hN : N < 2 ^ 64) : cost (pairNBody N false) t = 64 + 14 * N := by
  simp only [pairNBody, alphaSelect, Bool.false_eq_true, if_false, pairPs, arithIR, cost, cost_alphaNIR N t hN, cost_addK, cost_mulK, blkSteps,
    List.length_cons, List.length_nil]
  norm_num; ring

theorem cost_fpairNBody (N t : ℕ) (hN : N < 2 ^ 64) : cost (fpairNBody N false) t = 64 + 14 * N := by
  simp only [fpairNBody, alphaSelect, Bool.false_eq_true, if_false, pairPs, farithIR, cost, cost_alphaNIR N t hN, cost_addK, cost_mulK, blkSteps,
    List.length_cons, List.length_nil]
  norm_num; ring

theorem cost_pairNBody_cached (N t : ℕ) : cost (pairNBody N true) t = 54 := by
  simp [pairNBody, alphaSelect, alphaReuse, pairPs, arithIR, cost, cost_addK, cost_mulK, blkSteps]

theorem cost_fpairNBody_cached (N t : ℕ) : cost (fpairNBody N true) t = 54 := by
  simp [fpairNBody, alphaSelect, alphaReuse, pairPs, farithIR, cost, cost_addK, cost_mulK, blkSteps]

/-- **The inverse NTT's cost** at table dimension `N`. -/
theorem cost_bflyNIR (N ℓ tb t : ℕ) (hN : N < 2 ^ 64) (hℓ : 2 ^ (ℓ - 1) < 2 ^ 64) (hℓ' : ℓ < 2 ^ 64) :
    cost (bflyNIR N ℓ tb) t = 14 + ℓ * (pairFee N ℓ * 2 ^ (ℓ - 1) + 23) := by
  have hp : 2 ^ (ℓ - 2) < 2 ^ 64 := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega : ℓ - 2 ≤ ℓ - 1)) hℓ
  by_cases h : 2 ≤ ℓ
  · have e : 2 ^ (ℓ - 1) = 2 ^ (ℓ - 2) * 2 := by rw [← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega]
    simp only [bundleN, pairFee, if_pos h, e, toNat_toWord hp, cost_pairNBody_cached, bflyNIR, lvlNStep, levelNIR, cost, cost_pairNBody N t hN, blkSteps, List.length_cons,
    List.length_nil, toNat_toWord hℓ, toNat_toWord hℓ']
    norm_num; ring
  · interval_cases ℓ <;> simp [bflyNIR, lvlNStep, levelNIR, fStepN, fPreN, flevelNIR, bundleN, pairFee, cost, cost_pairNBody N t hN, blkSteps, toWord] <;> ring

/-- **The forward NTT's cost** at table dimension `N`. -/
theorem cost_fwdNIR (N ℓ tb t : ℕ) (hN : N < 2 ^ 64) (hℓ : 2 ^ (ℓ - 1) < 2 ^ 64) (hℓ' : ℓ < 2 ^ 64) :
    cost (fwdNIR N ℓ tb) t = 14 + ℓ * (pairFee N ℓ * 2 ^ (ℓ - 1) + 27) := by
  have hp : 2 ^ (ℓ - 2) < 2 ^ 64 := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega : ℓ - 2 ≤ ℓ - 1)) hℓ
  by_cases h : 2 ≤ ℓ
  · have e : 2 ^ (ℓ - 1) = 2 ^ (ℓ - 2) * 2 := by rw [← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega]
    simp only [bundleN, pairFee, if_pos h, e, toNat_toWord hp, cost_fpairNBody_cached, fwdNIR, fStepN, fPreN, flevelNIR, cost, cost_fpairNBody N t hN, blkSteps, List.length_cons,
    List.length_nil, toNat_toWord hℓ, toNat_toWord hℓ']
    norm_num; ring
  · interval_cases ℓ <;> simp [fwdNIR, lvlNStep, levelNIR, fStepN, fPreN, flevelNIR, bundleN, pairFee, cost, cost_fpairNBody N t hN, blkSteps, toWord] <;> ring

/-- **The basis table's cost** at dimension `N`. -/
theorem cost_wtabNIR (N tb t : ℕ) (hN : N < 2 ^ 64) :
    cost (wtabNIR N tb) t = 29 + 13 * N + (N - 1) * (1077 + 45 * N) := by
  have h1 : N - 1 < 2 ^ 64 := lt_of_le_of_lt (Nat.sub_le N 1) hN
  simp only [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, cost, cost_mulK, cost_invK, blkSteps,
    List.length_cons, List.length_nil, toNat_toWord hN, toNat_toWord h1]
  norm_num; ring

theorem cost_wtabNIR_19 (tb t : ℕ) : cost (wtabNIR 19 tb) t = 35052 := by
  rw [cost_wtabNIR 19 tb t (by norm_num)]

/-! ## Well formed, no tape loop, no output -/

theorem wf_alphaNIR (N : ℕ) : WF (alphaNIR N) := by
  simp +decide [alphaNIR, alphaScanBit, WF, Writes, Prim.dst, rBit, uT1, rTa, fG, fAl, uI, rN2, rC2, cTmp]

theorem wf_bflyNIR (N ℓ tb : ℕ) : WF (bflyNIR N ℓ tb) := by
  by_cases h : 2 ≤ ℓ <;> simp +decide only [bflyNIR, lvlNStep, levelNIR, bundleN, h, alphaSelect, alphaReuse, Bool.false_eq_true, if_false, if_true, pairNBody, pairPs, arithIR, alphaNIR, alphaScanBit,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]

theorem wf_fwdNIR (N ℓ tb : ℕ) : WF (fwdNIR N ℓ tb) := by
  by_cases h : 2 ≤ ℓ <;> simp +decide only [fwdNIR, fStepN, fPreN, flevelNIR, bundleN, h, alphaSelect, alphaReuse, Bool.false_eq_true, if_false, if_true, fpairNBody, pairPs, farithIR, alphaNIR, alphaScanBit,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, rKf, rTbf, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]

theorem wf_rowNIR (N : ℕ) : WF (rowNIR N) := by
  have m3 := wf_invK fAl fH (by decide)
  have n1 : ¬ Writes (mulK fH fU fW) rC2 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n2 : ¬ Writes (mulK fN fH fAl) rC2 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  simp only [rowNIR, rowNBody, WF, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, m3, n1, n2,
    mulK_wf_iff (show 4 ≤ fH by decide), mulK_wf_iff (show 4 ≤ fN by decide)]
  simp [rLv, uT1, rAH, rTa, rTr, rC2, rN2, fU, fW, cTmp, regs]

theorem wf_wtabNIR (N tb : ℕ) : WF (wtabNIR N tb) := by
  have n3 : ¬ Writes (mulK fH fU fW) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n4 : ¬ Writes (invK fAl fH) rC3 := by rw [invK_writes_iff (by decide) (by decide)]; simp
  have n5 : ¬ Writes (mulK fN fH fAl) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, wf_rowNIR N⟩
  · simp [WF, Prim.dst, rTr]
  · simp +decide only [row0NIR, row0Body, WF, Writes, Prim.dst, uI, rTa, rN2, rC2, fG, cTmp, regs,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp, forall_eq,
      exists_eq_left, or_false, and_true]
  · simp [WF, Prim.dst, rLv, rN3]
  · decide
  · decide
  · simp only [rowNIR, rowNBody, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, n3, n4, n5]
    simp [rLv, uT1, rAH, rTa, rTr, rC2, rN2, rC3, fU, fW, cTmp]

theorem noLoopT_bflyNIR (N ℓ tb : ℕ) : NoLoopT (bflyNIR N ℓ tb) := by
  by_cases h : 2 ≤ ℓ <;> simp [bflyNIR, lvlNStep, levelNIR, bundleN, h, alphaSelect, alphaReuse, Bool.false_eq_true, if_false, if_true, pairNBody, arithIR, alphaNIR, alphaScanBit, addK, mulK, NoLoopT]

theorem noLoopT_fwdNIR (N ℓ tb : ℕ) : NoLoopT (fwdNIR N ℓ tb) := by
  by_cases h : 2 ≤ ℓ <;> simp [fwdNIR, fStepN, flevelNIR, bundleN, h, alphaSelect, alphaReuse, Bool.false_eq_true, if_false, if_true, fpairNBody, farithIR, alphaNIR, alphaScanBit, addK, mulK, NoLoopT]

theorem noLoopT_wtabNIR (N tb : ℕ) : NoLoopT (wtabNIR N tb) := by
  simp [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, mulK, invK, NoLoopT]

theorem outs_bflyNIR (N ℓ tb t : ℕ) : outs (bflyNIR N ℓ tb) t = 0 := by
  by_cases h : 2 ≤ ℓ <;> simp [bflyNIR, lvlNStep, levelNIR, bundleN, h, alphaSelect, alphaReuse, Bool.false_eq_true, if_false, if_true, pairNBody, arithIR, alphaNIR, alphaScanBit, addK, mulK, outs]

theorem outs_fwdNIR (N ℓ tb t : ℕ) : outs (fwdNIR N ℓ tb) t = 0 := by
  by_cases h : 2 ≤ ℓ <;> simp [fwdNIR, fStepN, flevelNIR, bundleN, h, alphaSelect, alphaReuse, Bool.false_eq_true, if_false, if_true, fpairNBody, farithIR, alphaNIR, alphaScanBit, addK, mulK, outs]

theorem outs_wtabNIR (N tb t : ℕ) : outs (wtabNIR N tb) t = 0 := by
  simp [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, mulK, invK, outs]


/-! ## Block-16 additive NTTs (`bflyNIR16`, `fwdNIR16`): share `α` across 16 pairs for `l ≥ 4` -/

/-- Inner-block loop counter and count (`< 187`, disjoint from all NTT and FD1 registers). -/
def rC4 : ℕ := 178
def rN4 : ℕ := 179

/-- One inverse butterfly reusing `fAl`, `rAL`, `rAH`, advancing `rAL` and `rAH` by 1. -/
def pairStep16 : XIR :=
  .seq arithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne])))

/-- Sixteen consecutive inverse pairs (`q … q + 15`) at level `l ≥ 4` sharing one `α`. -/
def blk16Body (N : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (alphaNIR N)
    (.seq (.blk [.const rN4 16])
      (.seq (.loopK rC4 rN4 16 pairStep16)
        (.blk [.const uT1 16, .op .add rQ rQ uT1]))))

/-- A level `l ≥ 4` processed in `2^(ℓ − 5)` blocks of 16 pairs. -/
def levelNIR16 (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 5)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 5))) (blk16Body N))

/-- One block-16 inverse level step. -/
def lvlNStep16 (N ℓ : ℕ) : XIR :=
  .seq (levelNIR16 N ℓ) (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])

/-- Uncached single-pair level (`l < 4`) used inside `bflyNIR16`. -/
def levelNIR16Lo (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) (pairNBody N false))

/-- One uncached inverse level step (`l < 4`) used inside `bflyNIR16`. -/
def lvlNStep16Lo (N ℓ : ℕ) : XIR :=
  .seq (levelNIR16Lo N ℓ) (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])

/-- Uncached single-pair forward level (`l < 4`) used inside `fwdNIR16`. -/
def flevelNIR16Lo (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) (fpairNBody N false))

/-- One uncached forward level step (`l < 4`) used inside `fwdNIR16`. -/
def fStepN16Lo (N ℓ : ℕ) : XIR := .seq (.blk (fPreN N)) (.seq (flevelNIR16Lo N ℓ) (.blk [.op .sub rKf rKf cOne]))

/-- Uncached inverse NTT (`ℓ < 5` fallback for `bflyNIR16`). -/
def bflyNIR16Lo (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (lvlNStep16Lo N ℓ))

/-- Uncached forward NTT (`ℓ < 5` fallback for `fwdNIR16`). -/
def fwdNIR16Lo (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (fStepN16Lo N ℓ))

theorem wf_bflyNIR16Lo (N ℓ tb : ℕ) : WF (bflyNIR16Lo N ℓ tb) := by
  simp +decide only [bflyNIR16Lo, lvlNStep16Lo, levelNIR16Lo, pairNBody, alphaSelect, Bool.false_eq_true, if_false, pairPs, arithIR, alphaNIR, alphaScanBit,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]

theorem wf_fwdNIR16Lo (N ℓ tb : ℕ) : WF (fwdNIR16Lo N ℓ tb) := by
  simp +decide only [fwdNIR16Lo, fStepN16Lo, fPreN, flevelNIR16Lo, fpairNBody, alphaSelect, Bool.false_eq_true, if_false, pairPs, farithIR, alphaNIR, alphaScanBit,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, rKf, rTbf, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]

theorem noLoopT_bflyNIR16Lo (N ℓ tb : ℕ) : NoLoopT (bflyNIR16Lo N ℓ tb) := by
  simp [bflyNIR16Lo, lvlNStep16Lo, levelNIR16Lo, pairNBody, alphaSelect, Bool.false_eq_true, if_false, arithIR, alphaNIR, alphaScanBit, addK, mulK, NoLoopT]

theorem noLoopT_fwdNIR16Lo (N ℓ tb : ℕ) : NoLoopT (fwdNIR16Lo N ℓ tb) := by
  simp [fwdNIR16Lo, fStepN16Lo, flevelNIR16Lo, fpairNBody, alphaSelect, Bool.false_eq_true, if_false, farithIR, alphaNIR, alphaScanBit, addK, mulK, NoLoopT]

theorem outs_bflyNIR16Lo (N ℓ tb t : ℕ) : outs (bflyNIR16Lo N ℓ tb) t = 0 := by
  simp [bflyNIR16Lo, lvlNStep16Lo, levelNIR16Lo, pairNBody, alphaSelect, Bool.false_eq_true, if_false, arithIR, alphaNIR, alphaScanBit, addK, mulK, outs]

theorem outs_fwdNIR16Lo (N ℓ tb t : ℕ) : outs (fwdNIR16Lo N ℓ tb) t = 0 := by
  simp [fwdNIR16Lo, fStepN16Lo, flevelNIR16Lo, fpairNBody, alphaSelect, Bool.false_eq_true, if_false, farithIR, alphaNIR, alphaScanBit, addK, mulK, outs]

/-- **Block-16 inverse NTT** (`ℓ ≥ 5`): levels `0..3` via `lvlNStep`, levels `4..ℓ−1` via `lvlNStep16`. -/
def bflyNIR16 (N ℓ tb : ℕ) : XIR :=
  if ℓ < 5 then bflyNIR16Lo N ℓ tb
  else
    .seq (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 4])
      (.seq (.loopK rC3 rN3 4 (lvlNStep16Lo N ℓ))
        (.seq (.blk [.const rN3 (toWord (ℓ - 4))])
          (.loopK rC3 rN3 (toWord (ℓ - 4)) (lvlNStep16 N ℓ))))

/-- One forward butterfly reusing `fAl`, `rAL`, `rAH`, advancing `rAL` and `rAH` by 1. -/
def fpairStep16 : XIR :=
  .seq farithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rAL rAL cOne, .op .add rAH rAH cOne])))

/-- Sixteen consecutive forward pairs (`q … q + 15`) at level `l ≥ 4` sharing one `α`. -/
def fblk16Body (N : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (alphaNIR N)
    (.seq (.blk [.const rN4 16])
      (.seq (.loopK rC4 rN4 16 fpairStep16)
        (.blk [.const uT1 16, .op .add rQ rQ uT1]))))

/-- A forward level `l ≥ 4` processed in `2^(ℓ − 5)` blocks of 16 pairs. -/
def flevelNIR16 (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 5)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 5))) (fblk16Body N))

/-- One block-16 forward level step. -/
def fStepN16 (N ℓ : ℕ) : XIR := .seq (.blk (fPreN N)) (.seq (flevelNIR16 N ℓ) (.blk [.op .sub rKf rKf cOne]))

/-- **Block-16 forward NTT** (`ℓ ≥ 5`): levels `ℓ−1..4` via `fStepN16`, levels `3..0` via `fStepN`. -/
def fwdNIR16 (N ℓ tb : ℕ) : XIR :=
  if ℓ < 5 then fwdNIR16Lo N ℓ tb
  else
    .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb), .const rN3 (toWord (ℓ - 4))])
      (.seq (.loopK rC3 rN3 (toWord (ℓ - 4)) (fStepN16 N ℓ))
        (.seq (.blk [.const rN3 4])
          (.loopK rC3 rN3 4 (fStepN16Lo N ℓ))))

theorem cost_pairStep16 (t : ℕ) : cost pairStep16 t = 35 := by
  simp only [pairStep16, arithIR, cost, cost_addK, cost_mulK, blkSteps, List.length_cons, List.length_nil]
  norm_num

theorem cost_fpairStep16 (t : ℕ) : cost fpairStep16 t = 35 := by
  simp only [fpairStep16, farithIR, cost, cost_addK, cost_mulK, blkSteps, List.length_cons, List.length_nil]
  norm_num

theorem cost_blk16Body (N t : ℕ) (hN : N < 2 ^ 64) : cost (blk16Body N) t = 653 + 14 * N := by
  simp only [blk16Body, pairPs, cost, cost_alphaNIR N t hN, cost_pairStep16, blkSteps,
    List.length_cons, List.length_nil]
  norm_num; ring

theorem cost_fblk16Body (N t : ℕ) (hN : N < 2 ^ 64) : cost (fblk16Body N) t = 653 + 14 * N := by
  simp only [fblk16Body, pairPs, cost, cost_alphaNIR N t hN, cost_fpairStep16, blkSteps,
    List.length_cons, List.length_nil]
  norm_num; ring

theorem cost_bflyNIR16 (N ℓ tb t : ℕ) (h5 : 5 ≤ ℓ) (hN : N < 2 ^ 64)
    (hℓ : 2 ^ (ℓ - 1) < 2 ^ 64) (hℓ' : ℓ < 2 ^ 64) :
    cost (bflyNIR16 N ℓ tb) t =
      25 + 4 * ((67 + 14 * N) * 2 ^ (ℓ - 1) + 23) + (ℓ - 4) * ((656 + 14 * N) * 2 ^ (ℓ - 5) + 23) := by
  have hlt : ¬ ℓ < 5 := by omega
  have h5s : 2 ^ (ℓ - 5) < 2 ^ 64 := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hℓ
  have h4s : ℓ - 4 < 2 ^ 64 := by omega
  simp only [bflyNIR16, ite_eq_right hlt, lvlNStep16Lo, levelNIR16Lo, lvlNStep16, levelNIR16, cost,
    cost_pairNBody N t hN, cost_blk16Body N t hN, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hℓ, toNat_toWord h5s, toNat_toWord h4s]
  norm_num; ring

theorem cost_fwdNIR16 (N ℓ tb t : ℕ) (h5 : 5 ≤ ℓ) (hN : N < 2 ^ 64)
    (hℓ : 2 ^ (ℓ - 1) < 2 ^ 64) (hℓ' : ℓ < 2 ^ 64) :
    cost (fwdNIR16 N ℓ tb) t =
      25 + (ℓ - 4) * ((656 + 14 * N) * 2 ^ (ℓ - 5) + 27) + 4 * ((67 + 14 * N) * 2 ^ (ℓ - 1) + 27) := by
  have hlt : ¬ ℓ < 5 := by omega
  have h5s : 2 ^ (ℓ - 5) < 2 ^ 64 := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hℓ
  have h4s : ℓ - 4 < 2 ^ 64 := by omega
  simp only [fwdNIR16, ite_eq_right hlt, fStepN16Lo, fPreN, flevelNIR16Lo, fStepN16, flevelNIR16, cost,
    cost_fpairNBody N t hN, cost_fblk16Body N t hN, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hℓ, toNat_toWord h5s, toNat_toWord h4s]
  norm_num; ring

theorem wf_bflyNIR16 (N ℓ tb : ℕ) : WF (bflyNIR16 N ℓ tb) := by
  unfold bflyNIR16; split
  · exact wf_bflyNIR16Lo N ℓ tb
  · simp +decide only [lvlNStep16Lo, levelNIR16Lo, pairNBody, alphaSelect, Bool.false_eq_true, if_false, lvlNStep16, levelNIR16, blk16Body, pairStep16,
      pairPs, arithIR, alphaNIR, alphaScanBit, addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1,
      uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1, rN1, rC2, rN2, rC3, rN3, rC4, rN4, fAl, fU, fW, fH, fT,
      fN, fG, mulK_wf_iff, mulK_writes_iff, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, exists_eq_or_imp, forall_eq, exists_eq_left, or_false, and_true]

theorem wf_fwdNIR16 (N ℓ tb : ℕ) : WF (fwdNIR16 N ℓ tb) := by
  unfold fwdNIR16; split
  · exact wf_fwdNIR16Lo N ℓ tb
  · simp +decide only [fStepN16Lo, fPreN, flevelNIR16Lo, fpairNBody, alphaSelect, Bool.false_eq_true, if_false, alphaSelect, Bool.false_eq_true, if_false, fStepN16, flevelNIR16, fblk16Body,
      fpairStep16, pairPs, farithIR, alphaNIR, alphaScanBit, addK, WF, Writes, Prim.dst, rQ, rLv, rP2,
      rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1, rN1, rC2, rN2, rC3, rN3, rC4, rN4, fAl, fU,
      fW, fH, fT, fN, fG, rKf, rTbf, mulK_wf_iff, mulK_writes_iff, List.mem_cons,
      List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp, forall_eq, exists_eq_left, or_false,
      and_true]

theorem noLoopT_bflyNIR16 (N ℓ tb : ℕ) : NoLoopT (bflyNIR16 N ℓ tb) := by
  unfold bflyNIR16; split
  · exact noLoopT_bflyNIR16Lo N ℓ tb
  · simp [lvlNStep16Lo, levelNIR16Lo, pairNBody, alphaSelect, Bool.false_eq_true, if_false, lvlNStep16, levelNIR16, blk16Body, pairStep16, arithIR,
      alphaNIR, alphaScanBit, addK, mulK, NoLoopT]

theorem noLoopT_fwdNIR16 (N ℓ tb : ℕ) : NoLoopT (fwdNIR16 N ℓ tb) := by
  unfold fwdNIR16; split
  · exact noLoopT_fwdNIR16Lo N ℓ tb
  · simp [fStepN16Lo, flevelNIR16Lo, fpairNBody, alphaSelect, Bool.false_eq_true, if_false, alphaSelect, Bool.false_eq_true, if_false, fStepN16, flevelNIR16, fblk16Body, fpairStep16, farithIR,
      alphaNIR, alphaScanBit, addK, mulK, NoLoopT]

theorem outs_bflyNIR16 (N ℓ tb t : ℕ) : outs (bflyNIR16 N ℓ tb) t = 0 := by
  unfold bflyNIR16; split
  · exact outs_bflyNIR16Lo N ℓ tb t
  · simp [lvlNStep16Lo, levelNIR16Lo, pairNBody, alphaSelect, Bool.false_eq_true, if_false, lvlNStep16, levelNIR16, blk16Body, pairStep16, arithIR,
      alphaNIR, alphaScanBit, addK, mulK, outs]

theorem outs_fwdNIR16 (N ℓ tb t : ℕ) : outs (fwdNIR16 N ℓ tb) t = 0 := by
  unfold fwdNIR16; split
  · exact outs_fwdNIR16Lo N ℓ tb t
  · simp [fStepN16Lo, flevelNIR16Lo, fpairNBody, alphaSelect, Bool.false_eq_true, if_false, alphaSelect, Bool.false_eq_true, if_false, fStepN16, flevelNIR16, fblk16Body, fpairStep16, farithIR,
      alphaNIR, alphaScanBit, addK, mulK, outs]

end Lvm.X
