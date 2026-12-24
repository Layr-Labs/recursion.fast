-- lvm6 X5 (at `P17` since PORT17 X1): the trace-entry lengths from CD's plan and their kernel-checked facts (one evaluation), for `nodeOutIR`;
-- X6a (F-X5): the lengths as 15 blocks of runs (`blocksD`) and the compressed left segment `leftSegD`.
import Lvm6XLeft
import Lvm6QFormat
import Lvm6P17Memo
import Lvm6Plan2Memo

/-!
# `lensD`, `leafLsD` and the facts, at `P17` (EV-KING-544: zero-midstate 16:1 RMFE tree + zero-RMFE multi-segment sponge, M = 22, fold = [5, 4, 4], R = [3, 5, 8], lv = [5, 4, 3])

`lensD = ((planOf P17).drop 1).map len` (3339 entries), `leafLsD = [192, 256]`; `factsD` (four `decide +kernel`s
over L1's plan memo `planP17`): the classifier is the plan's, every length is `≡ 0 mod 8` and `< 2^32`,
`6 + lanesOf lensD = 49026`, and `lensD = 856 :: blkLens blocksD`. **`leftSegD = leftSegB leafLsD 856 blocksD`**:
`segOut_leftSegD` (it denotes `leftSeg leafLsD lensD`), and by a kernel evaluation of the 15 blocks only
(`factsB`): `okX`, depth 2, cost 3211063, outputs 69704, size 20309, the proof's 20676 words.
-/

namespace Lvm6.X

open RecursionFast Lvm Lvm.X

/-! ## The lengths (`P17`) -/

/-- **The query lengths of trace entries `1 … qS − 1` at `P17`** (CD's plan; entry 0 is `q₀`). -/
@[irreducible] noncomputable def lensD : List ℕ := (Lvm6.Plan2.planP2.drop 1).map Lvm6.Q.PE6.len

/-- **The leaf lengths** (`P17`, Mask24): level 0 has 24-word rows (192 B); levels 1–2 have 32-word rows (256 B). -/
def leafLsD : List ℕ := [192, 256]

/-- **`P17`'s lengths as blocks**: `(t, rs)` is `t` repetitions of the runs `rs`, a run `(c, len)` is `c` entries of
length `len`. -/
def blocksD : List (ℕ × List (ℕ × ℕ)) :=
  [(1, [(1, 1056), (1, 40), (21, 32), (1, 88), (16, 32), (1, 168), (1, 376), (4, 32), (32, 40), (1, 440), (6, 32), (1, 56), (16, 40), (1, 792), (14, 72), (1, 40), (8, 88), (1, 104), (3, 88), (1, 792), (14, 72), (2, 40), (6, 88), (3, 72), (1, 104), (1, 792), (14, 72), (2, 40), (3, 88), (1, 152), (2, 88)]),
    (2, [(3, 72), (1, 88), (1, 792), (14, 72), (1, 40), (6, 88)]),
    (1, [(3, 72), (1, 88), (1, 792), (14, 72), (1, 40), (2, 88), (1, 40), (5, 88)]),
    (3, [(3, 72), (1, 88), (1, 792), (14, 72), (1, 40), (6, 88)]),
    (1, [(3, 72), (1, 88), (1, 792), (14, 72), (1, 40), (3, 88), (1, 40), (4, 88)]),
    (3, [(3, 72), (1, 88), (1, 792), (14, 72), (1, 40), (6, 88)]),
    (1, [(3, 72), (1, 88), (1, 792), (14, 72), (1, 40), (4, 88), (1, 40), (3, 88)]),
    (3, [(3, 72), (1, 88), (1, 792), (14, 72), (1, 40), (6, 88)]),
    (1, [(3, 72), (1, 88), (1, 792), (14, 72), (1, 40), (5, 88), (1, 40), (6, 88), (1, 792), (14, 72), (1, 40), (10, 88), (1, 792), (14, 72), (2, 40), (9, 88)]),
    (2, [(1, 104), (1, 792), (14, 72), (2, 40), (3, 88), (1, 40), (7, 88)]),
    (1, [(1, 104), (1, 792), (14, 72), (2, 40), (11, 88), (1, 792), (14, 72), (2, 40), (5, 88), (1, 168), (1, 40), (1, 744), (1, 88), (2, 72), (1, 1096), (9, 72), (1, 1056), (1, 40), (32, 32)]),
    (5, [(1, 104), (1, 32)]),
    (1, [(1, 112), (1, 544), (1, 40), (16, 32), (1, 56), (13, 32)]),
    (75, [(1, 192), (15, 64)]),
    (4, [(1, 104), (1, 32)]),
    (1, [(1, 96), (1, 288), (1, 40), (12, 32), (1, 56), (7, 32)]),
    (46, [(1, 256), (14, 64)]),
    (4, [(1, 104), (1, 32)]),
    (1, [(1, 8288), (1, 40), (4, 32)]),
    (29, [(1, 256), (14, 64)]),
    (1, [(9, 72)])]

/-- `EK6.leaf` as a `Bool` match (the kernel evaluates it faster than the derived `DecidableEq`). -/
def isLeafB : Lvm6.Q.EK6 → Bool
  | .leaf => true
  | _ => false

theorem decide_eq_leaf (k : Lvm6.Q.EK6) : decide (k = .leaf) = isLeafB k := by cases k <;> rfl

theorem decide_mem_leafLsD (n : ℕ) : decide (n ∈ leafLsD) = (n == 192 || n == 256) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, leafLsD, List.mem_cons, List.not_mem_nil, or_false]

/-- The `P17` facts, one kernel evaluation over `planP17`: the classifier is the plan's (an entry has a leaf length iff it is a
leaf), every length is a multiple of 8 below `2^32`, the stream's lanes, the blocks. -/
theorem factsD :
    (Lvm6.Plan2.planP2.all (fun e => decide (e.len ∈ leafLsD) == decide (e.k = .leaf)) &&
      lensD.all (fun len => len % 8 == 0 && decide (len < 2 ^ 32)) &&
      lanesOf lensD == 49020 && lensD == 856 :: blkLens blocksD) = true := by
  -- the classifier as `Bool` matches: about half the kernel time of the `decide`s' instances
  have hA : (fun e : Lvm6.Q.PE6 => decide (e.len ∈ leafLsD) == decide (e.k = .leaf)) =
      fun e => (e.len == 192 || e.len == 256) == isLeafB e.k := by
    funext e; rw [decide_eq_leaf, decide_mem_leafLsD]
  rw [hA]; unfold lensD
  -- four kernel evaluations (each under the per-unit budget) instead of one
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> decide +kernel

theorem leafLsD_spec : ∀ e ∈ Lvm6.Plan2.planP2, (e.len ∈ leafLsD ↔ e.k = .leaf) := by
  have h := factsD
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_decide] at h
  exact h.1.1.1

theorem lensOK : ∀ len ∈ lensD, len % 8 = 0 ∧ len < 2 ^ 32 := by
  have h := factsD
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h.1.1.2

theorem lanesD : 6 + lanesOf lensD = 49026 := by
  have h := factsD
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.2]

theorem lensD_blocks : lensD = 856 :: blkLens blocksD := by
  have h := factsD
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-! ## The compressed left segment -/

/-- **The left child's segment at `P17`**, compressed. -/
def leftSegD : Seg := leftSegB leafLsD 856 blocksD

/-- **`leftSegD` denotes the unrolled `leftSeg`.** -/
theorem segOut_leftSegD (W : ℕ → Word) : segOut W false 0 leftSegD = segOut W false 0 (leftSeg leafLsD lensD) := by
  rw [leftSegD, segOut_leftSegB, ← lensD_blocks]

/-- The compressed segment's static facts, one kernel evaluation over the 15 blocks. -/
theorem factsB :
    (okX leftSegD && depthSeg leftSegD == 2 && segCost leftSegD == 3211063 && segOuts leftSegD == 69704 &&
      segSize leftSegD == 20309 && segLen false (pSegB leafLsD 856 blocksD) == 20676) = true := by
  decide +kernel

theorem okX_left : okX leftSegD = true := by
  have h := factsB; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1

theorem depth_left : depthSeg leftSegD = 2 := by
  have h := factsB; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2

theorem segCost_left : segCost leftSegD = 3211063 := by
  have h := factsB; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2

theorem segOuts_left : segOuts leftSegD = 69704 := by
  have h := factsB; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2

theorem segSize_left : segSize leftSegD = 20309 := by
  have h := factsB; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2

/-- The left child's proof at `P17` is 20676 words: `segLen` of the unrolled proof segment. -/
theorem pLen : segLen false (pSeg6 leafLsD lensD) = 20676 := by
  have h := factsB
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2, ← segOut_length (fun _ => 0) false _ 0, ← segOut_length (fun _ => 0) false _ 0, lensD_blocks]
  rw [pSegB, pSeg6, segOut, segOut, segOut_blksF _ (shift_pieceSeg _ leafLsD), pSegs6_eq]

end Lvm6.X
