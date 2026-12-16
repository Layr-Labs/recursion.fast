-- Shape B extractor output (`A3b`, `M = 21` / `M_32 = 22`):
-- Copy 0 (`P17`, physical-order `fallback` child via `SmallCaps.emitLeftChild`) unpacked from
-- `q32` lanes `46, 47` (`tBA = colB6 + 46 * 2^16`) into `tB6`, and
-- Copy 1 (`Pure-Leaf_16`, canonical `0x04` child via `leftOutIR leftSegLeaf`) unpacked from
-- `q32` lanes `48, 49` (`tBB = colB6 + 48 * 2^16`) into `tB6`.
import SmallCapsNodeOutput
import SmallCapsResource
import Lvm6LeafQ
import Lvm6TowerBridge

/-!
# The node witness of shape B (`A3b`, `M = 21` / `M_32 = 22`)

* **`lensLeaf`, `leafLsLeaf`, `blocksLeaf`, `leftSegLeaf`**: `Pure-Leaf_16`'s canonical left segment
  (10 blocks, `segSize = 5,144`, `segCost = 2,264,526`, `segOuts = 52,691`, `depth = 2`).
* **`unpackIR src dst`**: unpacks `65,536` `K`-words from `131,072` `GF(2^32)` words (`q0 + g * q1`)
  from `src` into `dst`.
* **`tBA = colB6 + 46 * 2^16`**, **`tBB = colB6 + 48 * 2^16`**, **`sBLeaf = tB6 + 35 * 2^10`**.
* **`childB0 q32`** (`SmallCaps.storedLeft` on Copy 0's unpacked `STREAM_A` at `23 * 2^16`),
  **`childB1 q32`** (`leftOf6` on Copy 1's unpacked `STREAM_B` at `24 * 2^16`),
  **`witOfB x q32`** `= .node x.c' (leafStmt x.h x.n) (childB0 q32) (childB1 q32)`.
* **`HeapHoldsB M q32`**: heap holds lanes `46..49` of `q32` at `colB6 + w`.
* **`nodeOutIRB`**: emits `1`, `c'`, `leafStmt h n`, unpacks `tBA → tB6` + `emitLeftChild`,
  unpacks `tBB → tB6` + `leftOutIR leftSegLeaf tB6 sBLeaf`.
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm6.X Lvm6.Tower32
open Multiproof.SmallCaps

/-! ## Pure-Leaf_16 canonical left segment (`blocksLeaf`, `leftSegLeaf`) -/

/-- Query lengths of trace entries `1 … qS − 1` at `P17L` (`Pure-Leaf_16`). -/
@[irreducible] def lensLeaf : List ℕ := ((Lvm6.Q.PL).drop 1).map Lvm6.Q.PE6.len

/-- Leaf lengths of `P17L`: 64-word rows (`512 B`) at level 0, 128-word rows (`1024 B`) at level 1. -/
def leafLsLeaf : List ℕ := [512, 1024]

/-- `P17L`'s lengths as 10 blocks of runs. -/
def blocksLeaf : List (ℕ × List (ℕ × ℕ)) :=
  [(1, [(1, 160), (1, 40), (20, 32), (1, 88), (16, 32), (1, 168), (1, 376), (4, 32)]),
    (24, [(1, 792), (14, 72), (12, 88)]),
    (1, [(8, 72), (1, 1056), (1, 40), (16, 32)]),
    (6, [(1, 104), (1, 32)]),
    (1, [(1, 128), (1, 160), (1, 40), (14, 32), (1, 56), (7, 32)]),
    (38, [(1, 512), (19, 64)]),
    (6, [(1, 104), (1, 32)]),
    (1, [(1, 8320), (1, 40), (3, 32)]),
    (24, [(1, 1024), (17, 64)]),
    (1, [(9, 72)])]

theorem decide_mem_leafLsLeaf (n : ℕ) : decide (n ∈ leafLsLeaf) = (n == 512 || n == 1024) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, leafLsLeaf, List.mem_cons, List.not_mem_nil, or_false]

/-- Static facts of `P17L`'s plan (kernel-checked). -/
theorem factsLeaf :
    (Lvm6.Q.PL.all (fun e => decide (e.len ∈ leafLsLeaf) == decide (e.k = .leaf)) &&
      lensLeaf.all (fun len => len % 8 == 0 && decide (len < 2 ^ 32)) &&
      lanesOf lensLeaf == 35105 && lensLeaf == 856 :: blkLens blocksLeaf) = true := by
  have hA : (fun e : Lvm6.Q.PE6 => decide (e.len ∈ leafLsLeaf) == decide (e.k = .leaf)) =
      fun e => (e.len == 512 || e.len == 1024) == isLeafB e.k := by
    funext e; rw [decide_eq_leaf, decide_mem_leafLsLeaf]
  rw [hA]; unfold lensLeaf
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> decide +kernel

theorem leafLsLeaf_spec : ∀ e ∈ Lvm6.Q.PL, (e.len ∈ leafLsLeaf ↔ e.k = .leaf) := by
  have h := factsLeaf
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  intro e he
  have := h.1.1.1 e he
  simpa only [decide_eq_decide] using this

theorem lensLeafOK : ∀ len ∈ lensLeaf, len % 8 = 0 ∧ len < 2 ^ 32 := by
  have h := factsLeaf
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h.1.1.2

theorem lanesLeaf : 6 + lanesOf lensLeaf = 35111 := by
  have h := factsLeaf
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.2]

theorem lensLeaf_blocks : lensLeaf = 856 :: blkLens blocksLeaf := by
  have h := factsLeaf
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- Compressed canonical left segment of `Pure-Leaf_16`. -/
def leftSegLeaf : Seg := leftSegB leafLsLeaf 856 blocksLeaf

theorem segOut_leftSegLeaf (W : ℕ → Word) :
    segOut W false 0 leftSegLeaf = segOut W false 0 (leftSeg leafLsLeaf lensLeaf) := by
  rw [leftSegLeaf, segOut_leftSegB, ← lensLeaf_blocks]

theorem factsBLeaf :
    (okX leftSegLeaf && depthSeg leftSegLeaf == 2 && segCost leftSegLeaf == 2264526 &&
      segOuts leftSegLeaf == 52691 && segSize leftSegLeaf == 5144 &&
      segLen false (pSegB leafLsLeaf 856 blocksLeaf) == 17578) = true := by
  decide +kernel

theorem okX_leftLeaf : okX leftSegLeaf = true := by
  have h := factsBLeaf; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1

theorem depth_leftLeaf : depthSeg leftSegLeaf = 2 := by
  have h := factsBLeaf; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2

theorem segCost_leftLeaf : segCost leftSegLeaf = 2264526 := by
  have h := factsBLeaf; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2

theorem segOuts_leftLeaf : segOuts leftSegLeaf = 52691 := by
  have h := factsBLeaf; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2

theorem segSize_leftLeaf : segSize leftSegLeaf = 5144 := by
  have h := factsBLeaf; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2

theorem pLenLeaf : segLen false (pSeg6 leafLsLeaf lensLeaf) = 17578 := by
  have h := factsBLeaf
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2, ← segOut_length (fun _ => 0) false _ 0, ← segOut_length (fun _ => 0) false _ 0, lensLeaf_blocks]
  rw [pSegB, pSeg6, segOut, segOut, segOut_blksF _ (shift_pieceSeg _ leafLsLeaf), pSegs6_eq]

/-! ## The layout (`A3b`, `M = 21` / `M_32 = 22`: `q32` lanes `46..49` hold `STREAM_A` and `STREAM_B`) -/

/-- Half-slot stride `2^16` (`65,536` words). -/
def halfStrideB : ℕ := 65536

/-- `STREAM_A` in `q32` (lanes `46, 47`): `colB6 + 46 * 2^16 = 70,123,520` (`= tB6 + 65,536`). -/
def tBA : ℕ := 70123520

/-- `STREAM_B` in `q32` (lanes `48, 49`): `colB6 + 48 * 2^16 = 70,254,592`. -/
def tBB : ℕ := 70254592

/-- `σ_B` inside unpacked `tB6`: `tB6 + 35 * 2^10 = 70,093,824`. -/
def sBLeaf : ℕ := 70093824

theorem tBA_eq : tBA = colB6 + 46 * halfStrideB := rfl
theorem tBB_eq : tBB = colB6 + 48 * halfStrideB := rfl
theorem sBLeaf_eq : sBLeaf = tB6 + 35 * 2 ^ 10 := rfl

/-! ## `unpackIR`: reconstruct `65,536` `K`-words (`q0 + g * q1`) from `131,072` `GF(2^32)` words -/

/-- Registers for `unpackIR` (`9..16`, disjoint from `cOne = 0`, `cTmp = 4`, `mulKC` scratch `5..8`). -/
def uSr : ℕ := 10
def uDs : ℕ := 11
def uV0 : ℕ := 12
def uV1 : ℕ := 13
def uG  : ℕ := 14
def uC  : ℕ := 15
def uN  : ℕ := 16

/-- One unpacked `K`-word: `q0 := M[uSr]`, `uSr += 1`, `q1 := M[uSr]`, `uSr += 1`,
`M[uDs] := q0 + g * q1`, `uDs += 1`. -/
def unpackBody : XIR :=
  .seq (.load uV0 uSr)
  (.seq (.blk [.op .add uSr uSr cOne])
  (.seq (.load uV1 uSr)
  (.seq (.blk (mulKC uV1 uG uV1 ++ [.op .xor uV0 uV0 uV1, .op .add uSr uSr cOne]))
  (.seq (.store uDs uV0)
        (.blk [.op .add uDs uDs cOne])))))

/-- Unpack `65,536` `K`-words from `131,072` `GF(2^32)` words at `src` into `dst`. -/
def unpackIR (src dst : ℕ) : XIR :=
  .seq (.blk [.const uSr (toWord src), .const uDs (toWord dst), .const uG (toWord 2),
              .const uN (toWord halfStrideB)])
       (.loopK uC uN (toWord halfStrideB) unpackBody)

theorem wf_unpackBody : WF unpackBody := by
  simp +decide [unpackBody, mulKC, redC, WF, uSr, uDs, uV0, uV1, uG, cOne]

theorem wf_unpackIR (src dst : ℕ) : WF (unpackIR src dst) := by
  refine ⟨by simp +decide [WF, Prim.dst, uSr, uDs, uG, uN],
    ⟨by decide, by decide, by decide⟩, by decide, ?_, wf_unpackBody⟩
  simp +decide [unpackBody, mulKC, redC, Writes, uSr, uDs, uV0, uV1, uG, uC, cOne]

theorem noLoopT_unpackIR (src dst : ℕ) : NoLoopT (unpackIR src dst) := by
  simp [unpackIR, unpackBody, NoLoopT]

theorem hasOut_unpackIR (src dst : ℕ) : hasOut (unpackIR src dst) = false := by
  simp [unpackIR, unpackBody, hasOut]

theorem outs_unpackIR (src dst t : ℕ) : outs (unpackIR src dst) t = 0 := by
  simp [unpackIR, unpackBody, outs]

theorem sizeIR_unpackIR (src dst : ℕ) : sizeIR (unpackIR src dst) = 50 := by
  simp only [unpackIR, unpackBody, mulKC, redC, sizeIR, blkSteps, List.length_append, List.length_cons,
    List.length_nil]
  norm_num

theorem cost_unpackIR (src dst t : ℕ) : cost (unpackIR src dst) t = 16 + 33 * halfStrideB := by
  simp only [unpackIR, unpackBody, mulKC, redC, cost, blkSteps, List.length_append, List.length_cons,
    List.length_nil, toNat_toWord (show halfStrideB < 2 ^ 64 by decide)]
  norm_num
  ring

private theorem wK_two_eq_g : wK (toWord 2) = LeanVM.Parameters.g := by
  decide

private theorem unpackWord_spec (w0 w1 : Word) :
    (wK w0 + LeanVM.Parameters.g * wK w1).toBitVec = w0 ^^^ mulKW (toWord 2) w1 := by
  have hm := mulKW_spec (toWord 2) w1
  rw [wK_two_eq_g] at hm
  rw [← BF64.toBitVec_ofBitVec (w0 ^^^ mulKW (toWord 2) w1)]
  congr 1
  show wK w0 + LeanVM.Parameters.g * wK w1 = wK (w0 ^^^ mulKW (toWord 2) w1)
  rw [wK_xor, hm]

private theorem toBitVec_wK_eq (w : Word) : (wK w).toBitVec = w :=
  BF64.toBitVec_ofBitVec w

/-- Semantics of `unpackIR`: `M'[dst + j] = (wK M[src + 2j] + g * wK M[src + 2j + 1]).toBitVec`
for `j < 65,536`, preserving the heap outside `[dst, dst + 65,536)`. -/
theorem unpackIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {src dst : ℕ}
    (hsrcr : regs ≤ src) (hsrc64 : src + 2 * halfStrideB < 2 ^ 64)
    (hdstr : regs ≤ dst) (hdst64 : dst + halfStrideB < 2 ^ 64) (hdsz : dst + halfStrideB ≤ s.M.size)
    (hdis : dst + halfStrideB ≤ src ∨ src + 2 * halfStrideB ≤ dst) :
    let s' := semXIR I (unpackIR src dst) s
    (∀ j < halfStrideB, rd s'.M (dst + j) = (wK (rd s.M (src + 2 * j)) + LeanVM.Parameters.g * wK (rd s.M (src + 2 * j + 1))).toBitVec) ∧
    (∀ x, regs ≤ x → (x < dst ∨ dst + halfStrideB ≤ x) → rd s'.M x = rd s.M x) ∧
    Inv s'.M ∧ s'.o = s.o := by
  intro s'
  have ho : s'.o = s.o := sem_o I _ s (hasOut_unpackIR src dst)
  suffices H :
      (∀ j < halfStrideB, rd s'.M (dst + j) = (wK (rd s.M (src + 2 * j)) + LeanVM.Parameters.g * wK (rd s.M (src + 2 * j + 1))).toBitVec) ∧
      (∀ x, regs ≤ x → (x < dst ∨ dst + halfStrideB ≤ x) → rd s'.M x = rd s.M x) ∧
      Inv s'.M by
    exact ⟨H.1, H.2.1, H.2.2, ho⟩
  have hs := hM.1
  simp only [regs] at hs hsrcr hdstr
  simp only [s', unpackIR, semXIR_seq]
  set pre : XIR := .blk [.const uSr (toWord src), .const uDs (toWord dst), .const uG (toWord 2),
                          .const uN (toWord halfStrideB)]
  have wpre : WF pre := by simp +decide [pre, WF, Prim.dst, uSr, uDs, uG, uN]
  have hM0 : Inv (semXIR I pre s).M := inv_sem I wpre hM
  have z0 : (semXIR I pre s).M.size = s.M.size := size_sem I pre s
  have hpre : rd (semXIR I pre s).M uSr = toWord src ∧ rd (semXIR I pre s).M uDs = toWord dst ∧
      rd (semXIR I pre s).M uG = toWord 2 ∧ rd (semXIR I pre s).M uN = toWord halfStrideB ∧
      ∀ x, regs ≤ x → rd (semXIR I pre s).M x = rd s.M x := by
    simp only [pre, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, uSr, uDs, uG, uN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, uSr, uDs, uG, uN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, uSr, uDs, uG, uN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, uSr, uDs, uG, uN]; omega))
        only [rd_set_self]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [uSr, uDs, uG, uN]; omega)) only [rd_set_ne]
  obtain ⟨rSr0, rDs0, rG0, rN0, hH0⟩ := hpre
  generalize semXIR I pre s = s0 at hM0 z0 rSr0 rDs0 rG0 rN0 hH0
  let P : ℕ → St → Prop := fun j t =>
    Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M uSr = toWord (src + 2 * j) ∧
    rd t.M uDs = toWord (dst + j) ∧ rd t.M uG = toWord 2 ∧
    (∀ k < j, rd t.M (dst + k) =
      (wK (rd s.M (src + 2 * k)) + LeanVM.Parameters.g * wK (rd s.M (src + 2 * k + 1))).toBitVec) ∧
    (∀ x, regs ≤ x → (x < dst ∨ dst + j ≤ x) → rd t.M x = rd s.M x)
  have hE : ∀ i, i ≠ uC → i ≠ cTmp → rd (entryK uC uN (toWord halfStrideB) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK uC uN (toWord halfStrideB) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by rw [size_entryK, z0], ?_, ?_, ?_,
      fun k hk => absurd hk (Nat.not_lt_zero _), fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), rSr0, Nat.mul_zero, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), rDs0, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), rG0]
    · simp only [regs] at hx
      rw [hE _ (by simp only [uC]; omega) (by simp only [cTmp]; omega), hH0 x (by simp only [regs]; omega)]
  have hstep : ∀ j t, j < halfStrideB → P j t → P (j + 1) (decS uC (semXIR I unpackBody t)) := by
    rintro j t hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
    have ht := i1.1
    have h1 : rd t.M cOne = 1 := i1.2 0 (by decide)
    simp only [regs] at ht
    rw [unpackBody, semXIR_seq]
    -- 1. `load uV0 uSr`
    obtain ⟨l0a, l0b, l0i⟩ := load_sem I t i1 (d := uV0) (p := uSr) (x := src + 2 * j) (by decide) (by decide) i3
      (by omega)
    have z1 : (semXIR I (.load uV0 uSr) t).M.size = s.M.size := (size_sem ..).trans i2
    generalize semXIR I (.load uV0 uSr) t = t1 at l0a l0b l0i z1
    -- 2. `uSr += 1`
    rw [semXIR_seq]
    have w2 : WF (.blk [.op .add uSr uSr cOne]) := by simp +decide [WF]
    have i2' : Inv (semXIR I (.blk [.op .add uSr uSr cOne]) t1).M := inv_sem I w2 l0i
    have z2 : (semXIR I (.blk [.op .add uSr uSr cOne]) t1).M.size = s.M.size := (size_sem ..).trans z1
    have h2Sr : rd (semXIR I (.blk [.op .add uSr uSr cOne]) t1).M uSr = toWord (src + 2 * j + 1) := by
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := l0i.1; simp only [uSr, regs] at *; omega),
        l0b uSr (by decide), i3, l0b cOne (by decide), h1, add_one_toWord]
    have h2fr : ∀ y, y ≠ uSr → rd (semXIR I (.blk [.op .add uSr uSr cOne]) t1).M y = rd t1.M y := fun y hy =>
      rd_blk_of_not_dst I _ t1 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact hy.symm)
    generalize semXIR I (.blk [.op .add uSr uSr cOne]) t1 = t2 at i2' z2 h2Sr h2fr
    -- 3. `load uV1 uSr`
    rw [semXIR_seq]
    obtain ⟨l1a, l1b, l1i⟩ := load_sem I t2 i2' (d := uV1) (p := uSr) (x := src + 2 * j + 1) (by decide) (by decide)
      h2Sr (by omega)
    have z3 : (semXIR I (.load uV1 uSr) t2).M.size = s.M.size := (size_sem ..).trans z2
    generalize semXIR I (.load uV1 uSr) t2 = t3 at l1a l1b l1i z3
    have h3V0 : rd t3.M uV0 = rd s.M (src + 2 * j) := by
      rw [l1b uV0 (by decide), h2fr uV0 (by decide), l0a, i7 _ (by simp only [regs]; omega) (by omega)]
    have h3V1 : rd t3.M uV1 = rd s.M (src + 2 * j + 1) := by
      rw [l1a, h2fr _ (by simp only [uSr]; omega), l0b _ (by simp only [uV0]; omega),
        i7 _ (by simp only [regs]; omega) (by omega)]
    have h3G : rd t3.M uG = toWord 2 := by
      rw [l1b uG (by decide), h2fr uG (by decide), l0b uG (by decide), i5]
    have h3Ds : rd t3.M uDs = toWord (dst + j) := by
      rw [l1b uDs (by decide), h2fr uDs (by decide), l0b uDs (by decide), i4]
    have h3Sr : rd t3.M uSr = toWord (src + 2 * j + 1) := by
      rw [l1b uSr (by decide), h2Sr]
    have h3H : ∀ x, regs ≤ x → rd t3.M x = rd t.M x := fun x hx => by
      simp only [regs] at hx
      rw [l1b x (by simp only [uV1]; omega), h2fr x (by simp only [uSr]; omega), l0b x (by simp only [uV0]; omega)]
    -- 4. `mulKC uV1 uG uV1 ++ [xor uV0 uV0 uV1, add uSr uSr cOne]`
    rw [semXIR_seq]
    set blk4 : List Prim := mulKC uV1 uG uV1 ++ [.op .xor uV0 uV0 uV1, .op .add uSr uSr cOne]
    have w4 : WF (.blk blk4) := by
      simp +decide [blk4, mulKC, redC, WF, Prim.dst, uV1, uG, uV0, uSr, cOne]
    have i4' : Inv (semXIR I (.blk blk4) t3).M := inv_sem I w4 l1i
    have z4 : (semXIR I (.blk blk4) t3).M.size = s.M.size := (size_sem ..).trans z3
    have h4step : semXIR I (.blk blk4) t3 =
        ⟨runPrims [.op .xor uV0 uV0 uV1, .op .add uSr uSr cOne] (runPrims (mulKC uV1 uG uV1) t3.M), t3.o⟩ := by
      simp only [blk4, semXIR, runPrims_append]
    have hmInv : Inv (runPrims (mulKC uV1 uG uV1) t3.M) := mulKC_inv uV1 uG uV1 (by decide) l1i
    have hmV1 : rdK (runPrims (mulKC uV1 uG uV1) t3.M) uV1 = LeanVM.Parameters.g * wK (rd s.M (src + 2 * j + 1)) := by
      rw [mulKC_spec l1i (by decide) (by decide) (by decide) (by decide), rdK, rdK, h3G, h3V1, wK_two_eq_g]
    have hmFr : ∀ y, (y < 5 ∨ 9 ≤ y) → y ≠ uV1 → rd (runPrims (mulKC uV1 uG uV1) t3.M) y = rd t3.M y :=
      fun y hy1 hy2 => mulKC_frame uV1 uG uV1 hy1 hy2 t3.M
    generalize semXIR I (.blk blk4) t3 = t4 at i4' z4 h4step
    generalize runPrims (mulKC uV1 uG uV1) t3.M = M1 at h4step hmInv hmV1 hmFr
    have h4V0 : rd t4.M uV0 =
        (wK (rd s.M (src + 2 * j)) + LeanVM.Parameters.g * wK (rd s.M (src + 2 * j + 1))).toBitVec := by
      rw [h4step]; dsimp only [runPrims, List.foldl, Prim.run]
      have hszm : regs ≤ M1.size := hmInv.1
      rw [rd_set_ne (by decide), rd_set_self (by simp only [regs, uV0] at *; omega)]
      simp only [XOp.eval]
      rw [hmFr uV0 (by decide) (by decide), h3V0]
      rw [← BF64.toBitVec_ofBitVec (rd s.M (src + 2 * j) ^^^ rd M1 uV1)]
      exact congrArg BF64.toBitVec (by
        show wK (rd s.M (src + 2 * j) ^^^ rd M1 uV1) = _
        rw [wK_xor]
        exact congrArg (wK (rd s.M (src + 2 * j)) + ·) hmV1)
    have h4Sr : rd t4.M uSr = toWord (src + 2 * (j + 1)) := by
      rw [h4step]; dsimp only [runPrims, List.foldl, Prim.run]
      have hszm : regs ≤ M1.size := hmInv.1
      have h1t3 : rd t3.M cOne = 1 := l1i.2 0 (by decide)
      rw [rd_set_self (by simp only [Array.size_setIfInBounds, regs, uSr] at *; omega),
        rd_set_ne (by decide), rd_set_ne (by decide),
        hmFr uSr (by decide) (by decide), hmFr cOne (by decide) (by decide),
        h3Sr, h1t3, add_one_toWord, show src + 2 * j + 1 + 1 = src + 2 * (j + 1) by omega]
    have h4Ds : rd t4.M uDs = toWord (dst + j) := by
      rw [h4step]; dsimp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), hmFr uDs (by decide) (by decide), h3Ds]
    have h4G : rd t4.M uG = toWord 2 := by
      rw [h4step]; dsimp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), hmFr uG (by decide) (by decide), h3G]
    have h4H : ∀ x, regs ≤ x → rd t4.M x = rd t.M x := fun x hx => by
      rw [h4step]; dsimp only [runPrims, List.foldl, Prim.run]
      simp only [regs] at hx
      rw [rd_set_ne (by simp only [uSr]; omega), rd_set_ne (by simp only [uV0]; omega),
        hmFr x (Or.inr (by omega)) (by simp only [uV1]; omega), h3H x (by simp only [regs]; omega)]
    -- 5. `store uDs uV0`
    rw [semXIR_seq]
    obtain ⟨st1, st2, sti⟩ := store_sem I t4 i4' (p := uDs) (v := uV0) (x := dst + j) (by decide) (by decide) h4Ds
      (by simp only [regs]; omega) (by omega) (by rw [z4]; omega)
    have z5 : (semXIR I (.store uDs uV0) t4).M.size = s.M.size := (size_sem ..).trans z4
    generalize semXIR I (.store uDs uV0) t4 = t5 at st1 st2 sti z5
    -- 6. `uDs += 1`
    have w6 : WF (.blk [.op .add uDs uDs cOne]) := by simp +decide [WF]
    have i6' : Inv (semXIR I (.blk [.op .add uDs uDs cOne]) t5).M := inv_sem I w6 sti
    have z6 : (semXIR I (.blk [.op .add uDs uDs cOne]) t5).M.size = s.M.size := (size_sem ..).trans z5
    have h6Ds : rd (semXIR I (.blk [.op .add uDs uDs cOne]) t5).M uDs = toWord (dst + (j + 1)) := by
      have h1t5 : rd t5.M cOne = 1 := sti.2 0 (by decide)
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := sti.1; simp only [uDs, regs] at *; omega),
        st2 uDs (by simp only [uDs]; omega) (by decide), h4Ds,
        h1t5, add_one_toWord, Nat.add_assoc]
    have h6fr : ∀ y, y ≠ uDs → rd (semXIR I (.blk [.op .add uDs uDs cOne]) t5).M y = rd t5.M y := fun y hy =>
      rd_blk_of_not_dst I _ t5 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact hy.symm)
    generalize semXIR I (.blk [.op .add uDs uDs cOne]) t5 = t6 at i6' z6 h6Ds h6fr
    have hd : ∀ x, x ≠ uC → rd (decS uC t6).M x = rd t6.M x := fun x hx => rd_decS (Ne.symm hx) _
    refine ⟨inv_decS i6' (by decide), by rw [size_decS, z6], ?_, ?_, ?_, fun k hk => ?_, fun x hx hxo => ?_⟩
    · rw [hd _ (by decide), h6fr _ (by decide), st2 uSr (by simp only [uSr]; omega) (by decide), h4Sr]
    · rw [hd _ (by decide), h6Ds]
    · rw [hd _ (by decide), h6fr _ (by decide), st2 uG (by simp only [uG]; omega) (by decide), h4G]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [hd _ (by simp only [uC]; omega), h6fr _ (by simp only [uDs]; omega),
          st2 _ (by omega) (by simp only [cTmp]; omega), h4H _ (by simp only [regs]; omega), i6 k hk]
      · rw [hd _ (by simp only [uC]; omega), h6fr _ (by simp only [uDs]; omega), st1, h4V0]
    · simp only [regs] at hx
      rw [hd _ (by simp only [uC]; omega), h6fr _ (by simp only [uDs]; omega),
        st2 _ (by omega) (by simp only [cTmp]; omega), h4H _ (by simp only [regs]; omega),
        i7 x (by simp only [regs]; omega) (by omega)]
  obtain ⟨f1, -, -, -, -, f6, f7⟩ := loopK_run I unpackBody P s0 hM0 (c := uC) (n := uN) (K := halfStrideB)
    (by decide) (by decide) (by decide) rN0 (by decide) h0 hstep
  exact ⟨f6, f7, f1⟩

/-! ## The two children and the shape-B witness -/

/-- **Copy 0 (`P17` physical-order `fallback` child)** of a `GF(2^32)` shape-B stack `q32`. -/
def childB0 (q32 : Stack) : Signed :=
  let q := unpackStack32 q32
  storedLeft
    (fun j => stW q (23 * halfStrideB + physicalWord j))
    (fun j => stW q (23 * halfStrideB + j))
    (sigOf (stW q) (23 * halfStrideB + 31 * 2 ^ 11))

/-- **Copy 1 (`Pure-Leaf_16` canonical `0x04` child)** of a `GF(2^32)` shape-B stack `q32`. -/
def childB1 (q32 : Stack) : Signed :=
  let q := unpackStack32 q32
  leftOf6 lensLeaf leafLsLeaf (stW q) (24 * halfStrideB) (24 * halfStrideB + 35 * 2 ^ 10)

/-- **The shape-B witness of a `GF(2^32)` stack `q32`**: `c'` (Copy 0, `P17`) and `leafStmt h n` (Copy 1, `Pure-Leaf_16`). -/
def witOfB (x : Hdr) (q32 : Stack) : Wit :=
  .node x.c' (leafStmt x.h x.n.toNat) (childB0 q32) (childB1 q32)

/-- Any `storedLeft` with a `sigOf` signature fits the output format. -/
theorem storedLeft_fits (raw physical : ℕ → Word) (M : ℕ → Word) (b : ℕ) :
    (storedLeft raw physical (sigOf M b)).Fits := by
  let tr := readTrace6 lensD raw
  have hraw : (Lvm6.X.reassemble6 leafLsD tr).size = 170616 := by
    have hb := rawChildProof_bytes raw
    have hc := congrArg List.length hb
    rw [Array.length_toList, wordsBytes_length, segOut_length] at hc
    rw [signed_segments.2.2.2.2.1] at hc
    exact hc
  have hcanon : tr.length = 3263 := by
    change (readTrace6 lensD raw).length = _
    rw [readTrace6, List.length_cons, List.length_map, length_walk, lensD_blocks]
    decide +kernel
  have eqSize := (encodeFallback_shape hraw hcanon).1
  have hplen : (readTrace6 physicalLens physical).length = 3263 := by
    rw [readTrace6, List.length_cons, List.length_map, length_walk]
    decide +kernel
  have hplb : physicalLens.all (fun n => decide (8 * (n / 8) < 2 ^ 64)) = true := by decide +kernel
  have sigEq : (sigOf M b).idx < 2 ^ 64 ∧ (sigOf M b).ots.length = wotsLen ∧
      (sigOf M b).path.length = sigHeight := by
    simp only [sigOf, List.length_map, List.length_range]
    exact ⟨BitVec.isLt _, trivial, trivial⟩
  unfold storedLeft Signed.Fits
  refine ⟨?_, ?_, ?_, sigEq.1, sigEq.2.1, sigEq.2.2⟩
  · change (encodeFallback (Lvm6.X.reassemble6 leafLsD tr) tr).size < _
    rw [eqSize]; decide
  · change (readTrace6 physicalLens physical).length < _
    rw [hplen]; decide
  · intro e he
    simp only [readTrace6, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · simp only [q0Ent, bArr_size, List.length_drop, wordBytes, enc64_length]; norm_num
    · have hmem : x.2 ∈ physicalLens := walk_snd_mem _ _ x hx
      have hlt := of_decide_eq_true (List.all_eq_true.mp hplb x.2 hmem)
      simp only [entAt, bArr_size, wordsBytes_length, length_wsAt]
      exact hlt

/-- Any canonical `Pure-Leaf_16` `leftOf6` fits the output format. -/
theorem childB1_fits (q32 : Stack) : (childB1 q32).Fits := by
  let W := stW (unpackStack32 q32)
  have hsz : (Lvm6.X.reassemble6 leafLsLeaf (readTrace6 lensLeaf fun u => W (24 * halfStrideB + u))).size = 8 * 17578 := by
    change (Lvm6.X.reassemble6 leafLsLeaf (readTrace6 lensLeaf fun u => W (24 * halfStrideB + u))).data.size = 8 * 17578
    rw [← Array.length_toList, reassemble6_words _ _ _ (fun l hl => (lensLeafOK l hl).1),
      wordsBytes_length, segOut_length, pLenLeaf]
  have htrLen : (readTrace6 lensLeaf fun u => W (24 * halfStrideB + u)).length = 1976 := by
    rw [readTrace6, List.length_cons, List.length_map, length_walk, lensLeaf_blocks]
    decide +kernel
  have sigEq : (sigOf W (24 * halfStrideB + 35 * 2 ^ 10)).idx < 2 ^ 64 ∧
      (sigOf W (24 * halfStrideB + 35 * 2 ^ 10)).ots.length = wotsLen ∧
      (sigOf W (24 * halfStrideB + 35 * 2 ^ 10)).path.length = sigHeight := by
    simp only [sigOf, List.length_map, List.length_range]
    exact ⟨BitVec.isLt _, trivial, trivial⟩
  unfold childB1 leftOf6 Signed.Fits
  refine ⟨?_, ?_, ?_, sigEq.1, sigEq.2.1, sigEq.2.2⟩
  · change (Lvm6.X.reassemble6 leafLsLeaf (readTrace6 lensLeaf fun u => W (24 * halfStrideB + u))).size < 2 ^ 64
    rw [hsz]; decide
  · change (readTrace6 lensLeaf fun u => W (24 * halfStrideB + u)).length < 2 ^ 64
    rw [htrLen]; decide
  · intro e he
    simp only [readTrace6, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · simp only [q0Ent, bArr_size, List.length_drop, wordBytes, enc64_length]; norm_num
    · have hmem : x.2 ∈ lensLeaf := walk_snd_mem _ _ x hx
      have ⟨h8, hlt⟩ := lensLeafOK x.2 hmem
      simp only [entAt, bArr_size, wordsBytes_length, length_wsAt]
      omega

theorem childB0_fits (q32 : Stack) : (childB0 q32).Fits := storedLeft_fits _ _ _ _

/-- **The shape-B witness fits the output format.** -/
theorem fits_witOfB (x : Hdr) (q32 : Stack) : (witOfB x q32).Fits := ⟨childB0_fits q32, childB1_fits q32⟩

/-! ## The program (`nodeOutIRB`) -/

/-- **The shape-B node witness's output**: tag `1`, `c'`, `leafStmt h n`,
unpack Copy 0 (`tBA → tB6`) + `emitLeftChild`, unpack Copy 1 (`tBB → tB6`) + `leftOutIR leftSegLeaf tB6 sBLeaf`. -/
def nodeOutIRB : XIR :=
  .seq (emit6IR (toWord 1))
  (.seq (tcp6IR 12 4)
  (.seq (leafStmtIR 8 7)
  (.seq (unpackIR tBA tB6)
  (.seq emitLeftChild
  (.seq (unpackIR tBB tB6)
        (leftOutIR leftSegLeaf tB6 sBLeaf))))))

theorem wf_nodeOutIRB : WF nodeOutIRB :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIR _ _, wf_unpackIR _ _, wf_emitLeft, wf_unpackIR _ _,
    wf_leftOutIR _ _ _ (by rw [depth_leftLeaf]; omega)⟩

theorem noLoopT_nodeOutIRB : NoLoopT nodeOutIRB :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIR _ _,
    noLoopT_unpackIR _ _, noLoop_emitLeft, noLoopT_unpackIR _ _, noLoopT_leftOutIR _ _ _⟩

theorem cost_nodeOutIRB_le (t : ℕ) : cost nodeOutIRB t ≤ 20000000 := by
  have he := cost_emitLeft_le t
  have hu1 := cost_unpackIR tBA tB6 t
  have hu2 := cost_unpackIR tBB tB6 t
  have hl := cost_leftOutIR leftSegLeaf tB6 sBLeaf t okX_leftLeaf
  rw [segCost_leftLeaf] at hl
  have et : cost (tcp6IR 12 4) t ≤ 100 := by
    rw [noLoop_cost _ (by simp [tcp6IR, tcp6Body, NoLoopT]) t]; decide
  have ea : cost (leafStmtIR 8 7) t ≤ 1000000 := by
    rw [noLoop_cost _ (noLoopT_leafStmtIR ..) t]; decide
  have e1 : cost (emit6IR (toWord 1)) t ≤ 10 := by
    rw [noLoop_cost _ (by simp [emit6IR, NoLoopT]) t]; decide
  simp only [nodeOutIRB, cost, hu1, hu2, hl, halfStrideB]
  omega

theorem outs_nodeOutIRB (t : ℕ) : outs nodeOutIRB t ≤ 160000 := by
  have ho := outs_emitLeft_le t
  have hlf := outs_leftOutIR_le leftSegLeaf tB6 sBLeaf t
  rw [segOuts_leftLeaf] at hlf
  have ot : outs (tcp6IR 12 4) t = 4 := by
    rw [noLoop_outs _ (by simp [tcp6IR, tcp6Body, NoLoopT]) t]; decide
  have oh : outs (leafStmtIR 8 7) t = 4 := by
    rw [noLoop_outs _ (noLoopT_leafStmtIR ..) t]; decide
  simp only [nodeOutIRB, outs, emit6IR, outs_unpackIR, ot, oh, Nat.zero_add]
  omega

theorem sizeIR_nodeOutIRB_le : sizeIR nodeOutIRB ≤ 138000 := by
  have hl := size_emitLeft
  have hlf := sizeIR_leftOutIR leftSegLeaf tB6 sBLeaf
  rw [segSize_leftLeaf] at hlf
  have h1 : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h2 : sizeIR (tcp6IR 12 4) ≤ 100 := by decide
  have h3 : sizeIR (leafStmtIR 8 7) ≤ 12000 := by rw [sizeIR_leafStmtIR]; decide
  have hu1 := sizeIR_unpackIR tBA tB6
  have hu2 := sizeIR_unpackIR tBB tB6
  simp only [nodeOutIRB, sizeIR, hu1, hu2, hlf]
  omega

/-! ## Semantics -/

attribute [local irreducible] semXIR

/-- Helper: unpacked word `j` from `rd M` at base `src`. -/
def unpackRd (M : Mem) (src j : ℕ) : Word :=
  (wK (rd M (src + 2 * j)) + LeanVM.Parameters.g * wK (rd M (src + 2 * j + 1))).toBitVec

/-- **`nodeOutIRB_sem`**: on a tape with `n` at word 7, `h` at words 8–11 and `c'` at words 12–15, appends
the node witness's words (`storedLeft` Copy 0 from `tBA` and canonical `Pure-Leaf_16` `leftOf6` Copy 1 from `tBB`). -/
theorem nodeOutIRB_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hroom : canonicalBase + streamWords ≤ s.M.size) (c' h : Digest) (n : ℕ)
    (hc : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2 ^ 64) :
    (semXIR I nodeOutIRB s).o.toList = s.o.toList ++ witWords (.node c' (leafStmt h n)
      (storedLeft
        (fun j => unpackRd s.M tBA (physicalWord j))
        (fun j => unpackRd s.M tBA j)
        (sigOf (unpackRd s.M tBA) (31 * 2 ^ 11)))
      (leftOf6 lensLeaf leafLsLeaf (unpackRd s.M tBB) 0 (35 * 2 ^ 10))) := by
  simp only [nodeOutIRB, semXIR_seq]
  -- 1. Tag `1`
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have z1 := size_sem I (emit6IR (toWord 1)) s
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 z1 g1
  -- 2. `c'`
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 12) (n := 4) (by norm_num)
  have z2 := size_sem I (tcp6IR 12 4) s1
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 12 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢; omega) (by simp only [oP6, regs] at hx ⊢; omega)
      (by simp only [oN6, regs] at hx ⊢; omega) (by simp only [oC6, regs] at hx ⊢; omega)
      (by simp only [cTmp, regs] at hx ⊢; omega)
  generalize semXIR I (tcp6IR 12 4) s1 = s2 at e2 i2 z2 g2
  -- 3. `leafStmt h n`
  obtain ⟨e3, g3⟩ := leafStmtIR_sem I s2 i2 h n hh hn hn64 (by norm_num) (by norm_num)
  have i3 := inv_sem I (wf_leafStmtIR 8 7) i2
  have z3 := size_sem I (leafStmtIR 8 7) s2
  generalize semXIR I (leafStmtIR 8 7) s2 = s3 at e3 i3 z3 g3
  have G3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx => (g3 x hx).trans ((g2 x hx).trans (g1 x hx))
  have hsz3 : canonicalBase + streamWords ≤ s3.M.size := by rw [z3, z2, z1]; exact hroom
  -- 4. Unpack Copy 0 (`tBA → tB6`)
  obtain ⟨u4a, u4b, i4, o4⟩ := unpackIR_sem I s3 i3 (src := tBA) (dst := tB6)
    (by decide) (by decide) (by decide) (by decide)
    (by simp only [tB6, halfStrideB, canonicalBase, streamWords] at hsz3 ⊢; omega) (Or.inl (by decide))
  have z4 := size_sem I (unpackIR tBA tB6) s3
  generalize semXIR I (unpackIR tBA tB6) s3 = s4 at u4a u4b i4 o4 z4
  -- 5. Emit Copy 0 (`SmallCaps.emitLeftChild`)
  obtain ⟨e5, g5, i5⟩ := emitLeftChild_sem I s4 i4 (by rw [z4]; exact hsz3)
  have z5 := size_sem I emitLeftChild s4
  generalize semXIR I emitLeftChild s4 = s5 at e5 g5 i5 z5
  have hAeq : storedLeft (fun j => rd s4.M (tB6 + physicalWord j)) (fun j => rd s4.M (tB6 + j)) (sigOf (rd s4.M) sB6) =
      storedLeft (fun j => unpackRd s.M tBA (physicalWord j)) (fun j => unpackRd s.M tBA j)
        (sigOf (unpackRd s.M tBA) (31 * 2 ^ 11)) := by
    have hrw : ∀ j < halfStrideB, rd s4.M (tB6 + j) = unpackRd s.M tBA j := fun j hj => by
      rw [u4a j hj]; unfold unpackRd
      rw [G3 _ (by simp only [regs, tBA]; omega), G3 _ (by simp only [regs, tBA]; omega)]
    unfold storedLeft
    rw [readTrace6_congr lensD (fun j hj => hrw (physicalWord j)
          (physicalWord_bounds (by decide) (by rw [lanesD] at hj; simp only [halfStrideB]; omega))),
      readTrace6_congr physicalLens (fun j hj => hrw j (by rw [physicalLens_size] at hj; simp only [halfStrideB]; omega)),
      sigOf_congr (b := sB6) (b' := 31 * 2 ^ 11) (fun j hj => by
        rw [show sB6 + j = tB6 + (31 * 2 ^ 11 + j) by simp only [sB6, tB6]; omega]
        exact hrw _ (by simp only [halfStrideB]; omega))]
  -- 6. Unpack Copy 1 (`tBB → tB6`)
  obtain ⟨u6a, -, i6, o6⟩ := unpackIR_sem I s5 i5 (src := tBB) (dst := tB6)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [z5, z4]; simp only [tB6, halfStrideB, canonicalBase, streamWords] at hsz3 ⊢; omega) (Or.inl (by decide))
  have z6 := size_sem I (unpackIR tBB tB6) s5
  generalize semXIR I (unpackIR tBB tB6) s5 = s6 at u6a i6 o6 z6
  -- 7. Emit Copy 1 (`leftOutIR leftSegLeaf tB6 sBLeaf`)
  obtain ⟨e7, -, -⟩ := leftOutIR_sem I s6 i6 (lens := lensLeaf) (leafLs := leafLsLeaf) (tB := tB6) (sB := sBLeaf)
    okX_leftLeaf (by rw [depth_leftLeaf]; omega) segOut_leftSegLeaf lensLeafOK
    (by decide) (by rw [lanesLeaf]; decide) (by decide) (by decide)
  have hBeq : leftOf6 lensLeaf leafLsLeaf (rd s6.M) tB6 sBLeaf =
      leftOf6 lensLeaf leafLsLeaf (unpackRd s.M tBB) 0 (35 * 2 ^ 10) := by
    have G5B : ∀ k < 2 * halfStrideB, rd s5.M (tBB + k) = rd s.M (tBB + k) := fun k hk => by
      rw [g5 _ (by simp only [regs, tBB]; omega) (by simp only [tBB, halfStrideB, canonicalBase] at hk ⊢; omega),
        u4b _ (by simp only [regs, tBB]; omega) (Or.inr (by simp only [tBB, tB6, halfStrideB]; omega)),
        G3 _ (by simp only [regs, tBB]; omega)]
    have hrw : ∀ j < halfStrideB, rd s6.M (tB6 + j) = unpackRd s.M tBB j := fun j hj => by
      rw [u6a j hj]; unfold unpackRd
      rw [G5B (2 * j) (by simp only [halfStrideB] at hj ⊢; omega),
          Nat.add_assoc, G5B (2 * j + 1) (by simp only [halfStrideB] at hj ⊢; omega), ← Nat.add_assoc]
    refine leftOf6_congr (fun u hu => ?_) (fun j hj => ?_)
    · rw [Nat.zero_add]; exact hrw u (by rw [lanesLeaf] at hu; simp only [halfStrideB]; omega)
    · rw [show sBLeaf + j = tB6 + (35 * 2 ^ 10 + j) by simp only [sBLeaf, tB6]; omega]
      exact hrw _ (by simp only [halfStrideB]; omega)
  rw [e7, o6, e5, o4, e3, e2, e1, hc, hAeq, hBeq]
  simp only [witWords, List.append_assoc, List.cons_append, List.nil_append]

/-! ## From the heap to the witness (`A3b`, lanes `46..49` of `q32`) -/

/-- **The heap holds lanes `46..49` of `q32`** (`STREAM_A` and `STREAM_B`) at `colB6 + w`. -/
def HeapHoldsB (M : Mem) (q32 : Stack) : Prop :=
  ∀ w, 46 * halfStrideB ≤ w → w < 50 * halfStrideB → rd M (colB6 + w) = stW q32 w

private theorem unpackRd_eq_stW_unpack {M : Mem} {q32 : Stack} (hH : HeapHoldsB M q32)
    {slot src : ℕ} (hslot : slot = 23 ∨ slot = 24) (hsrc : src = colB6 + 2 * slot * halfStrideB)
    {j : ℕ} (hj : j < halfStrideB) :
    unpackRd M src j = stW (unpackStack32 q32) (slot * halfStrideB + j) := by
  subst hsrc
  unfold unpackRd
  have h0 : rd M (colB6 + 2 * slot * halfStrideB + 2 * j) = stW q32 (2 * (slot * halfStrideB + j)) := by
    rw [Nat.add_assoc, show 2 * slot * halfStrideB + 2 * j = 2 * (slot * halfStrideB + j) by ring]
    exact hH _ (by rcases hslot with rfl | rfl <;> simp only [halfStrideB] at hj ⊢ <;> omega)
      (by rcases hslot with rfl | rfl <;> simp only [halfStrideB] at hj ⊢ <;> omega)
  have h1 : rd M (colB6 + 2 * slot * halfStrideB + 2 * j + 1) = stW q32 (2 * (slot * halfStrideB + j) + 1) := by
    rw [Nat.add_assoc, Nat.add_assoc,
      show 2 * slot * halfStrideB + (2 * j + 1) = 2 * (slot * halfStrideB + j) + 1 by ring]
    exact hH _ (by rcases hslot with rfl | rfl <;> simp only [halfStrideB] at hj ⊢ <;> omega)
      (by rcases hslot with rfl | rfl <;> simp only [halfStrideB] at hj ⊢ <;> omega)
  rw [h0, h1]
  simp only [stW, wK, unpackStack32]
  have hlane : ∀ a : LeanVM.Parameters.K, BF64.ofBitVec a.lane.toBitVec = a := fun a => by
    change BF64.ofBitVec a.toBitVec = a
    exact BF64.ofBitVec_toBitVec a
  rw [hlane, hlane]
  rfl

/-- **The output's witness is the stack's.** -/
theorem out_witOfB {M : Mem} {q32 : Stack} (hH : HeapHoldsB M q32) (x : Hdr) :
    Wit.node x.c' (leafStmt x.h x.n.toNat)
      (storedLeft
        (fun j => unpackRd M tBA (physicalWord j))
        (fun j => unpackRd M tBA j)
        (sigOf (unpackRd M tBA) (31 * 2 ^ 11)))
      (leftOf6 lensLeaf leafLsLeaf (unpackRd M tBB) 0 (35 * 2 ^ 10)) =
    witOfB x q32 := by
  have hA : storedLeft
      (fun j => unpackRd M tBA (physicalWord j))
      (fun j => unpackRd M tBA j)
      (sigOf (unpackRd M tBA) (31 * 2 ^ 11)) = childB0 q32 := by
    unfold childB0 storedLeft
    have hraw : readTrace6 lensD (fun j => unpackRd M tBA (physicalWord j)) =
        readTrace6 lensD (fun j => stW (unpackStack32 q32) (23 * halfStrideB + physicalWord j)) :=
      readTrace6_congr lensD fun j hj =>
        unpackRd_eq_stW_unpack hH (Or.inl rfl) rfl
          (physicalWord_bounds (by decide) (by rw [lanesD] at hj; simp only [halfStrideB]; omega))
    have hphys : readTrace6 physicalLens (fun j => unpackRd M tBA j) =
        readTrace6 physicalLens (fun j => stW (unpackStack32 q32) (23 * halfStrideB + j)) :=
      readTrace6_congr physicalLens fun j hj =>
        unpackRd_eq_stW_unpack hH (Or.inl rfl) rfl (by rw [physicalLens_size] at hj; simp only [halfStrideB]; omega)
    have hsig : sigOf (unpackRd M tBA) (31 * 2 ^ 11) =
        sigOf (stW (unpackStack32 q32)) (23 * halfStrideB + 31 * 2 ^ 11) :=
      sigOf_congr fun j hj => by
        rw [Nat.add_assoc]
        exact unpackRd_eq_stW_unpack hH (Or.inl rfl) rfl (by simp only [halfStrideB]; omega)
    simp only [hraw, hphys, hsig]
  have hB : leftOf6 lensLeaf leafLsLeaf (unpackRd M tBB) 0 (35 * 2 ^ 10) = childB1 q32 := by
    unfold childB1
    refine leftOf6_congr (fun u hu => ?_) (fun j hj => ?_)
    · rw [Nat.zero_add]
      exact unpackRd_eq_stW_unpack hH (Or.inr rfl) rfl (by rw [lanesLeaf] at hu; simp only [halfStrideB]; omega)
    · rw [Nat.add_assoc]
      exact unpackRd_eq_stW_unpack hH (Or.inr rfl) rfl (by simp only [halfStrideB]; omega)
  rw [witOfB, hA, hB]

/-- The shape-B witness's words (`decodeWit` reads it back). -/
theorem decodeWit_witOfB (x : Hdr) (q32 : Stack) : decodeWit (witWords (witOfB x q32)) = some (witOfB x q32) :=
  decodeWit_witWords _ (fits_witOfB x q32)

end Lvm6.XB
