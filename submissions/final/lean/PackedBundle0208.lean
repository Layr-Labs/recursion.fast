import PackedBundle0204
import LvmXKeccak
import Lvm6WhirST
import PackedBundle0205
import PackedBundle0172
import Lvm6KMultiShapeB
import PackedBundle0149

section ScopeLvm6XNode
-- lvm6 X5 (BLUEPRINT v3 §2.1, §3 step 3; X2 §4 item 1): the node witness's output program (at `P17`): the tag,
-- `c'` from the header, `L = leafStmt h n` (season 1's `LvmXKeccak`), X3's left child over the `STREAM` lanes,
-- X2's right child. The emitters are season 1's `LvmXTop.emitIR`/`tcpIR` (parked), on registers 232–235.



/-!
# `nodeOutIR`: the node witness at `P17` (PORT17 X1; the names keep `18` until C1's rename)

* **`lensD`**: CD's plan of `P17` without `q₀` (`(planOf P17).drop 1`), the query lengths of trace entries
  `1 … qS − 1` (4,105 entries; `6 + lanesOf lensD = 64,866` stream words, FORMAT6 v2.6 §T). **`leafLsD = [368, 256]`**:
  the leaf lengths (`leafLsD_spec`: every leaf entry of the plan has one, no other entry does).
* The layout (`colB6`, `stride6 = 2^18`): the decoded stack, slot `m`'s word at row `r` at `colB6 + m·2^18 + r`; the
  `STREAM` window is slot 33, so CD's bases are `tB6 = colB6 + 33·2^18`, `sB6 = tB6 + 2^17`, `sLB6 = sB6 + 597`.
* **`nodeOutIR`** (tape words: `n` 7, `h` 8–11, `c'` 12–15, the header's `§2` offsets 16, 24, 56):
  `1`, `c'`, `leafStmt h n`, `leftOutIR leftSegD tB6 sB6`, `rightOutIR 2^17 colB6 2^18 sLB6`.
  **`nodeOutIR_sem`**: it appends `witWords (nodeWit6 lensD leafLsD c' (leafStmt h n) 2^17 cols (rd M) tB6 sB6
  sLB6)` and writes registers only. **`cost_nodeOutIR` = 7,481,987** (exact), `outs_nodeOutIR ≤ 619,166`,
  **`sizeIR_nodeOutIR` = 26,849** (X6a, F-X5 fixed: the left segment `leftSegD` is `rep`s over runs and blocks;
  1,536,419 unrolled per entry).
* `leftOf6_congr`, `sigOf_congr`: the children read only the window's words (shifted congruence).
-/

namespace Lvm6.X

open RecursionFast Lvm Lvm.X

/-! ## The layout -/

/-- The stack's half-slot stride `2^17` (`P17`, `M = 22`: 32 half-slots of `2^17` words). -/ def stride6 : ℕ := 131072
/-- The tree column stride `2^18` (`tree_in` has 8 lanes of `2^18` words at `[0, 2^21)`). -/ def treeStride6 : ℕ := 262144
/-- The leaf count `2^17` (`P17`). -/ def nD : ℕ := 131072
/-- The decoded stack's base `2^26`. -/ def colB6 : ℕ := 67108864
/-- The tree columns' base: slot 0 (`colB6`). -/ def treeColB6 : ℕ := 67108864
/-- The trace stream's base: `colB6 + 45 * 2^16` (CD `recOff = 45 * 2^16`). -/ def tB6 : ℕ := 70057984
/-- `σ'`'s base (CD `sB = 31 * 2^11`). -/ def sB6 : ℕ := 70121472
/-- `σ_leaf`'s base (CD `sLB = 31 * 2^11 + 597`). -/ def sLB6 : ℕ := 70122069

theorem treeColB6_eq : treeColB6 = colB6 := rfl
theorem tB6_eq : tB6 = colB6 + 45 * 2 ^ 16 := rfl
theorem sB6_eq : sB6 = tB6 + 31 * 2 ^ 11 := rfl
theorem sLB6_eq : sLB6 = sB6 + 597 := rfl

/-! ## Emitters (season 1's `emitIR`, `tcpIR`) -/

/-- The word emitted. -/ def oW6 : ℕ := 232
/-- The tape position. -/ def oP6 : ℕ := 233
/-- The loop count. -/ def oN6 : ℕ := 234
/-- The loop counter. -/ def oC6 : ℕ := 235

/-- Output the constant `w`. -/
def emit6IR (w : Word) : XIR := .seq (.blk [.const oW6 w]) (.out oW6)

theorem wf_emit6IR (w : Word) : WF (emit6IR w) := by
  simp +decide [emit6IR, WF, Prim.dst, oW6]

theorem emit6IR_sem (I : Array Word) (s : St) (hM : Inv s.M) (w : Word) :
    (semXIR I (emit6IR w) s).o.toList = s.o.toList ++ [w] ∧
    (∀ y, y ≠ oW6 → rd (semXIR I (emit6IR w) s).M y = rd s.M y) := by
  have hs := hM.1
  simp only [regs] at hs
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [emit6IR, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push]
    rw [rd_set_self (by simp only [oW6]; (clear * - s hs; omega))]
  · simp only [emit6IR, semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_ne (Ne.symm hy)

/-- One word: `out I[oP6]`, `oP6 += 1`. -/
def tcp6Body : XIR := .seq (.input oW6 oP6) (.seq (.out oW6) (.blk [.op .add oP6 oP6 cOne]))

/-- **Output tape words `a … a + n − 1`.** -/
def tcp6IR (a n : ℕ) : XIR :=
  .seq (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) (.loopK oC6 oN6 (toWord n) tcp6Body)

theorem wf_tcp6IR (a n : ℕ) : WF (tcp6IR a n) := by
  simp +decide [tcp6IR, tcp6Body, WF, Writes, Prim.dst, oW6, oP6, oN6, oC6, cTmp, regs]

theorem tcp6Body_sem (I : Array Word) (s : St) (hM : Inv s.M) {p : ℕ} (hp : rd s.M oP6 = toWord p)
    (hp2 : p < 2 ^ 64) :
    (semXIR I tcp6Body s).o.toList = s.o.toList ++ [I.getD p 0] ∧
    rd (semXIR I tcp6Body s).M oP6 = toWord (p + 1) ∧
    (∀ y, y ≠ oW6 → y ≠ oP6 → rd (semXIR I tcp6Body s).M y = rd s.M y) ∧
    (semXIR I tcp6Body s).M.size = s.M.size := by
  have hs := hM.1
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [regs] at hs
  simp only [tcp6Body, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push]
  refine ⟨?_, ?_, fun y h1 h2 => ?_, by simp⟩
  · rw [rd_set_self (by simp only [oW6]; (clear * - s p hs; omega)), hp, toNat_toWord hp2]
  · simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
    rw [hp, h1]
    exact add_one_toWord p
  · rw [rd_set_ne (Ne.symm h2), rd_set_ne (Ne.symm h1)]

/-- **The tape copy**: `n` tape words from `a` are output; only `oW6, oP6, oN6, oC6, cTmp` change. -/
theorem tcp6IR_sem (I : Array Word) (s : St) (hM : Inv s.M) {a n : ℕ} (h : a + n < 2 ^ 64) :
    (semXIR I (tcp6IR a n) s).o.toList = s.o.toList ++ (List.range n).map (fun j => I.getD (a + j) 0) ∧
    (∀ y, y ≠ oW6 → y ≠ oP6 → y ≠ oN6 → y ≠ oC6 → y ≠ cTmp → rd (semXIR I (tcp6IR a n) s).M y = rd s.M y) ∧
    Inv (semXIR I (tcp6IR a n) s).M ∧ (semXIR I (tcp6IR a n) s).M.size = s.M.size := by
  have hs := hM.1
  simp only [regs] at hs
  have hwf := wf_tcp6IR a n
  have hM1 : Inv (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M := inv_sem I hwf.1 hM
  have p1 : rd (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M oP6 = toWord a := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
  have n1 : rd (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M oN6 = toWord n := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
  have f1 : ∀ y, y ≠ oP6 → y ≠ oN6 →
      rd (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M y = rd s.M y :=
    fun y a b => rd_runPrims_of_not_writes (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro q (rfl | rfl)
      · exact Ne.symm a
      · exact Ne.symm b) _
  have z1 := size_sem I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s
  have o1 : (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).o = s.o := rfl
  rw [tcp6IR, semXIR_seq]
  generalize semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s = s1 at hM1 p1 n1 f1 z1 o1
  let Q : ℕ → St → Prop := fun j t => Inv t.M ∧ rd t.M oP6 = toWord (a + j) ∧
    (∀ y, y ≠ oW6 → y ≠ oP6 → y ≠ oN6 → y ≠ oC6 → y ≠ cTmp → rd t.M y = rd s.M y) ∧ t.M.size = s.M.size
  have h0 : Q 0 ⟨entryK oC6 oN6 (toWord n) s1.M, s1.o⟩ := by
    dsimp only [Q]
    refine ⟨inv_of_frame hM1 (size_entryK oC6 oN6 (toWord n) s1.M) fun i hi => entryK_frame _ (by simp only [oC6]; (clear * - i s a n s1 hi; omega))
        (by simp only [cTmp]; (clear * - i s a n s1 hi; omega)), ?_, fun y a b c d e => ?_, by rw [size_entryK, z1]⟩
    · rw [entryK_frame _ (by decide) (by decide), p1, Nat.add_zero]
    · rw [entryK_frame _ (Ne.symm d) (Ne.symm e), f1 y b c]
  have hf : ∀ j t, j < n → Q j t → (semXIR I tcp6Body t).o.toList = t.o.toList ++ [I.getD (a + j) 0] ∧
      Q (j + 1) (decS oC6 (semXIR I tcp6Body t)) := by
    intro j t hj ⟨q1, q2, q3, q4⟩
    obtain ⟨b1, b2, b3, b4⟩ := tcp6Body_sem I t q1 q2 (by (clear * - a j s n h s1 t hj; omega))
    refine ⟨b1, inv_of_frame (inv_sem I hwf.2.2.2.2 q1) (size_decS ..) fun i hi =>
      rd_decS (by simp only [oC6]; (clear * - i I s a n s1 j t hi; omega)) _, by rw [rd_decS (by decide), b2, Nat.add_assoc],
      fun y a b c d e => by rw [rd_decS (Ne.symm d), b3 y a b, q3 y a b c d e], by rw [size_decS, b4, q4]⟩
  obtain ⟨l1, l2⟩ := loopK_emit I (b := tcp6Body) Q (fun j => [I.getD (a + j) 0]) s1 hM1 (by decide)
    (by decide) (by decide) (by (clear * - n s a h s1; omega)) n1 h0 hf
  refine ⟨?_, l2.2.2.1, l2.1, l2.2.2.2⟩
  rw [l1, o1, flatMap_single]

/-! ## The children read only the window -/

/-- **`sigOf` reads 597 words** (shifted congruence). -/
theorem sigOf_congr {W W' : ℕ → Word} {b b' : ℕ} (h : ∀ j < 597, W (b + j) = W' (b' + j)) :
    sigOf W b = sigOf W' b' := by
  have hw : ∀ o, o + 4 ≤ 597 → wsAt W (b + o) 4 = wsAt W' (b' + o) 4 := fun o ho => by
    simp only [wsAt]
    exact List.map_congr_left fun j hj => by
      have := List.mem_range.mp hj
      rw [Nat.add_assoc, Nat.add_assoc, h _ (by omega)]
  have h0 : W b = W' b' := by simpa using h 0 (by norm_num)
  have hl : wotsLen = 133 := rfl
  have hp : sigHeight = 16 := rfl
  have e1 : (List.range wotsLen).map (fun e => digW (wsAt W (b + 1 + 4 * e) 4)) =
      (List.range wotsLen).map (fun e => digW (wsAt W' (b' + 1 + 4 * e) 4)) :=
    List.map_congr_left fun e he => by
      have := List.mem_range.mp he
      rw [show b + 1 + 4 * e = b + (1 + 4 * e) by ring, show b' + 1 + 4 * e = b' + (1 + 4 * e) by ring,
        hw _ (by omega)]
  have e2 : (List.range sigHeight).map (fun e => digW (wsAt W (b + 1 + 4 * wotsLen + 4 * e) 4)) =
      (List.range sigHeight).map (fun e => digW (wsAt W' (b' + 1 + 4 * wotsLen + 4 * e) 4)) :=
    List.map_congr_left fun e he => by
      have := List.mem_range.mp he
      rw [show b + 1 + 4 * wotsLen + 4 * e = b + (1 + 4 * wotsLen + 4 * e) by ring,
        show b' + 1 + 4 * wotsLen + 4 * e = b' + (1 + 4 * wotsLen + 4 * e) by ring, hw _ (by omega)]
  unfold sigOf
  rw [h0, e1, e2]

/-- **The left child reads the stream lanes and `σ'`** (shifted congruence). -/
theorem leftOf6_congr {lens leafLs : List ℕ} {W W' : ℕ → Word} {tB tB' sB sB' : ℕ}
    (ht : ∀ u < 6 + lanesOf lens, W (tB + u) = W' (tB' + u)) (hs : ∀ j < 597, W (sB + j) = W' (sB' + j)) :
    leftOf6 lens leafLs W tB sB = leftOf6 lens leafLs W' tB' sB' := by
  have e : readTrace6 lens (fun u => W (tB + u)) = readTrace6 lens (fun u => W' (tB' + u)) :=
    readTrace6_congr lens ht
  simp only [leftOf6, e, sigOf_congr hs]

/-! ## The program -/

/-- **The node witness's output** (at `P17`): the tag `1`, `c'` (tape words 12–15), `leafStmt h n` (`h` at 8–11,
`n` at 7), the left child, the right child. -/
def nodeOutIRL (sg : Seg) : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4) (.seq (leafStmtIR 8 7)
    (.seq (leftOutIR sg tB6 sB6) (rightOutIR nD treeColB6 treeStride6 sLB6))))

/-- **`nodeOutIR`** at `P17`: the compressed left segment `leftSegD`. -/
def nodeOutIR : XIR := nodeOutIRL leftSegD

theorem wf_leftOutIR (sg : Seg) (tB sB : ℕ) (hD : depthSeg sg ≤ 9) : WF (leftOutIR sg tB sB) :=
  ⟨by simp +decide [leftPre, WF, Prim.dst, oR, oBd, oKF], wf_segIR apC _ 0 (by omega), wf_outCpIR sB 597⟩

theorem noLoopT_leftOutIR (sg : Seg) (tB sB : ℕ) : NoLoopT (leftOutIR sg tB sB) :=
  ⟨trivial, noLoopT_segIR apC _ 0, noLoopT_outCpIR sB 597⟩

theorem outs_leftOutIR_le (sg : Seg) (tB sB t : ℕ) : outs (leftOutIR sg tB sB) t ≤ segOuts sg + 597 := by
  have h1 := outs_segIR apC sg 0 t
  simp only [leftOutIR, leftPre, outs, outs_outCpIR sB 597 t (by norm_num)]
  omega

theorem sizeIR_leftOutIR (sg : Seg) (tB sB : ℕ) : sizeIR (leftOutIR sg tB sB) = 27 + segSize sg := by
  simp only [leftOutIR, leftPre, sizeIR, sizeIR_segIR, sizeIR_outCpIR, blkSteps, List.length_cons,
    List.length_nil]
  have h5 : (if 0 + 1 + 1 + 1 = 0 then 1 else 2 * (0 + 1 + 1 + 1) - 1) = 5 := rfl
  omega

theorem wf_nodeOutIR : WF nodeOutIR :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIR _ _, wf_leftOutIR _ _ _ (by rw [depth_left]; omega),
    wf_rightOutIR _ _ _ _⟩

theorem noLoopT_nodeOutIR : NoLoopT nodeOutIR :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIR _ _, noLoopT_leftOutIR _ _ _,
    noLoopT_rightOutIR _ _ _ _⟩

/-- **The exact cost** at `P17`. -/
theorem cost_nodeOutIR (t : ℕ) : cost nodeOutIR t = 6944100 := by
  simp only [nodeOutIR, nodeOutIRL, cost, emit6IR, tcp6IR, tcp6Body, blkSteps, List.length_cons, List.length_nil,
    cost_leafStmtIR, cost_leftOutIR leftSegD tB6 sB6 t okX_left, segCost_left,
    cost_rightOutIR nD treeColB6 treeStride6 sLB6 t (by simp only [nD]; norm_num), toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  simp only [nD]
  norm_num

theorem outs_nodeOutIR (t : ℕ) : outs nodeOutIR t ≤ 597035 := by
  have h := outs_leftOutIR_le leftSegD tB6 sB6 t
  rw [segOuts_left] at h
  simp only [nodeOutIR, nodeOutIRL, outs, emit6IR, tcp6IR, tcp6Body, outs_leafStmtIR,
    outs_rightOutIR nD treeColB6 treeStride6 sLB6 t (by simp only [nD]; norm_num), toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  simp only [nD]
  omega

theorem sizeIR_nodeOutIR : sizeIR nodeOutIR = 20365 := by
  simp only [nodeOutIR, nodeOutIRL, sizeIR, emit6IR, tcp6IR, tcp6Body, blkSteps, List.length_cons, List.length_nil,
    sizeIR_leafStmtIR, sizeIR_leftOutIR, segSize_left, rightOutIR, sizeIR_leafOutIR, sizeIR_outCpIR]
  norm_num

/-- **`nodeOutIR_sem`**: on a tape with `n` at word 7, `h` at words 8–11 and `c'` at words 12–15, the program appends
the node witness's words (the columns and the window read off the heap) and writes registers only. -/
theorem nodeOutIRL_sem {sg : Seg} {lens leafLs : List ℕ} (hX : okX sg = true) (hD : depthSeg sg ≤ 9)
    (hsg : ∀ W, segOut W false 0 sg = segOut W false 0 (leftSeg leafLs lens))
    (hlo : ∀ len ∈ lens, len % 8 = 0 ∧ len < 2 ^ 32)
    (hla : 6 + lanesOf lens ≤ 2 ^ 16) (I : Array Word) (s : St) (hM : Inv s.M) (c' h : Digest) (n : ℕ)
    (hc : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2 ^ 64) :
    (semXIR I (nodeOutIRL sg) s).o.toList = s.o.toList ++ witWords (nodeWit6 lens leafLs c' (leafStmt h n) nD
      (fun m r => rd s.M (treeColB6 + m * treeStride6 + r)) (rd s.M) tB6 sB6 sLB6) ∧
    (∀ x, regs ≤ x → rd (semXIR I (nodeOutIRL sg) s).M x = rd s.M x) ∧ Inv (semXIR I (nodeOutIRL sg) s).M := by
  simp only [nodeOutIRL, semXIR_seq]
  -- the tag
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 g1
  -- `c'`
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 12) (n := 4) (by norm_num)
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 12 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢; omega) (by simp only [oP6, regs] at hx ⊢; omega)
      (by simp only [oN6, regs] at hx ⊢; omega) (by simp only [oC6, regs] at hx ⊢; omega)
      (by simp only [cTmp, regs] at hx ⊢; omega)
  generalize semXIR I (tcp6IR 12 4) s1 = s2 at e2 i2 g2
  -- `L`
  obtain ⟨e3, g3⟩ := leafStmtIR_sem I s2 i2 h n hh hn hn64 (by norm_num) (by norm_num)
  have i3 := inv_sem I (wf_leafStmtIR 8 7) i2
  generalize semXIR I (leafStmtIR 8 7) s2 = s3 at e3 i3 g3
  -- the left child
  obtain ⟨e4, g4, i4⟩ := leftOutIR_sem I s3 i3 (lens := lens) (leafLs := leafLs) (tB := tB6) (sB := sB6) hX hD hsg hlo
    (by simp only [regs, tB6]; omega) (by simp only [tB6]; omega)
    (by simp only [regs, sB6]; omega) (by simp only [sB6]; norm_num)
  generalize semXIR I (leftOutIR sg tB6 sB6) s3 = s4 at e4 i4 g4
  -- the right child
  obtain ⟨e5, g5, i5⟩ := rightOutIR_sem I s4 i4 (n := nD) (colB := treeColB6) (S := treeStride6) (sLB := sLB6)
    (by simp only [regs, treeColB6]; omega) (by simp only [treeColB6, nD, treeStride6]; norm_num)
    (by simp only [regs, sLB6]; omega) (by simp only [sLB6]; norm_num)
  have G : ∀ x, regs ≤ x → rd s4.M x = rd s.M x := fun x hx =>
    (g4 x hx).trans ((g3 x hx).trans ((g2 x hx).trans (g1 x hx)))
  refine ⟨?_, fun x hx => (g5 x hx).trans (G x hx), i5⟩
  have hl : leftOf6 lens leafLs (rd s3.M) tB6 sB6 = leftOf6 lens leafLs (rd s.M) tB6 sB6 :=
    leftOf6_congr (fun u _ => (g3 (tB6 + u) (by simp only [regs, tB6]; omega)).trans
      ((g2 (tB6 + u) (by simp only [regs, tB6]; omega)).trans (g1 (tB6 + u) (by simp only [regs, tB6]; omega))))
      (fun j _ => (g3 (sB6 + j) (by simp only [regs, sB6]; omega)).trans
      ((g2 (sB6 + j) (by simp only [regs, sB6]; omega)).trans (g1 (sB6 + j) (by simp only [regs, sB6]; omega))))
  have hq : (fun m r => rd s4.M (treeColB6 + m * treeStride6 + r)) = (fun m r => rd s.M (treeColB6 + m * treeStride6 + r)) :=
    funext fun m => funext fun r => G (treeColB6 + m * treeStride6 + r) (by simp only [regs, treeColB6]; omega)
  have hσ : sigOf (rd s4.M) sLB6 = sigOf (rd s.M) sLB6 :=
    sigOf_congr fun j _ => G (sLB6 + j) (by simp only [regs, sLB6]; omega)
  rw [e5, e4, e3, e2, e1, hc]
  simp only [hl, hq, hσ, nodeWit6, witWords, List.append_assoc, List.cons_append, List.singleton_append,
    List.nil_append]


theorem nodeOutIR_sem (I : Array Word) (s : St) (hM : Inv s.M) (c' h : Digest) (n : ℕ)
    (hc : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2 ^ 64) :
    (semXIR I nodeOutIR s).o.toList = s.o.toList ++ witWords (nodeWit6 lensD leafLsD c' (leafStmt h n) nD
      (fun m r => rd s.M (treeColB6 + m * treeStride6 + r)) (rd s.M) tB6 sB6 sLB6) ∧
    (∀ x, regs ≤ x → rd (semXIR I nodeOutIR s).M x = rd s.M x) ∧ Inv (semXIR I nodeOutIR s).M := by
  unfold nodeOutIR
  exact nodeOutIRL_sem okX_left (by rw [depth_left]; omega) segOut_leftSegD lensOK (by rw [lanesD]; norm_num) I s
    hM c' h n hc hh hn hn64

end Lvm6.X

end ScopeLvm6XNode

section ScopeLvm6WhirSL
-- New for L14 (the slack package on shape B): the WHIR ladder with threshold groups and two OOD points per level
-- transition (`Lvm6WhirLadder`'s `MidLv`/`FinLv`/`Lad`/`MidOK`/`FinOK`/`LadOK`/`ball`, `Lvm6WhirGW`'s
-- `OpenSem`; the final level binds `I.sep` after the final scalars), with thresholds `Tf`, `TO`, `TQ`, `Tq` in place
-- of the grinds, `tailP2`/`TailOut2`/`glued2`/`gluedC2` in place of `tailP`/`TailOut`/`glued`/`gluedC`, and the escapes
-- `eRoundT`, `eOod2T`, `eQry2T`, `eFinT`.



/-!
# The slack ladder (B_FRAC, B_OOD2)

* `finT_escape_le`: the final position group's escape at a threshold is `eFinT` (`card_posBad_le`).
* `MidLvS`, `FinLvS`, **`LadS`**: a level with a next one (thresholds `Tf, TO, TQ`, the glue `wGlue` on `TailOut2`),
  the final level (thresholds `Tf, Tq`), the ladder.
* `MidOKS`, `FinOKS`, `LadOKS`: the hypotheses (`MidOK`, `FinOK`, `LadOK` with `T ≤ 2^64` for `g ≤ gmax`, the
  threshold escapes, and `den_wGlue` meaning `glued2`).
* `ballS`; `OpenSemS` (the opening's facts for the extractor: rounds `GoodRs`, mid `TailFacts2`, final agreement and
  claim).
* `finPS`, **`ladPS`**; **`finSpecS`**, **`ladSpecS`**, **`openSpecLS`** (doom), **`ladSpecUS`** (unconditional:
  `OpenSemS` on acceptance).
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The final position group's escape at threshold `T`** is at most `eFinT` (`card_posBad_le`). -/
theorem finT_escape_le {n : ℕ} (Fv : FinIface F n) (T A : ℕ) (P : Tup F 0) (f : Wd F n 0) :
    grpTE F T Fv.kq (fun u ↦ ¬ PosOK Fv A P f u) ≤ eFinT Fv T A := by
  classical
  rw [grpTE_eq, eFinT]
  refine mul_le_mul' le_rfl ?_
  have hq : (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) ≠ 0 := pow_ne_zero _ (card_pos_ne F)
  have hqt : (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  calc _ ≤ (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ Fv.t /
        (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) := by
        gcongr
        exact card_posBad_le Fv A P f
    _ = _ := by rw [mul_comm]; exact ENNReal.mul_div_cancel_right hq hqt

/-! ## The levels -/

section Lv

variable {WI : WtIface F}

/-- **A level with a next one** (`n` columns, `ℓ` lane variables; the next `n'`, `ℓ'`). -/
structure MidLvS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F)
    (n ℓ n' ℓ' : ℕ) where
  L : TailIface F n n' (0 + ℓ')
  /-- The thresholds: fold pairs, the next level's pair OOD group, the position group, and post-opening `λ`. -/
  Tf : ℕ
  TO : ℕ
  TQ : ℕ
  TLam : ℕ
  /-- The raw-leaf Fiat-Shamir binding count (`16 * L.t`) and encoder. -/
  nBind : ℕ
  rowBind : List (List K) → List F
  /-- The next commitment's shape, this level's commitment index, the first round's index. -/
  ht : ℕ
  wd : ℕ
  i : ℕ
  t₀ : ℕ
  par : ℕ → RoundPar
  /-- The next level's threshold. -/
  A' : ℕ
  vals : List (Rnd F) → List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F
  /-- The verifier's glued weight. -/
  wGlue : WI.Wt 0 → TailOut2 F L.ko L.t n → WI.Wt (0 + ℓ')
  /-- The level's word, read from the commitments. -/
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  /-- The weights (as the verifier holds them) the level admits. -/
  WOK : WI.Wt (0 + ℓ) → Prop

/-- **The final level** (`n` columns, `ℓ` lane variables). -/
structure FinLvS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) (n ℓ : ℕ) where
  Fv : FinIface F n
  /-- The thresholds: fold pairs, the position group. -/
  Tf : ℕ
  Tq : ℕ
  i : ℕ
  t₀ : ℕ
  par : ℕ → RoundPar
  fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F
  chk : WI.Wt 0 → F → List F → VerifierProgram Bool
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  WOK : WI.Wt (0 + ℓ) → Prop

/-- **The ladder of levels.** -/
inductive LadS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) :
    ℕ → ℕ → Type 1 where
  | fin {n ℓ : ℕ} (V : FinLvS F WI n ℓ) : LadS F WI n ℓ
  | mid {n ℓ n' ℓ' : ℕ} (M : MidLvS F WI n ℓ n' ℓ') (rest : LadS F WI n' ℓ') : LadS F WI n ℓ


namespace LadS

variable {n ℓ : ℕ}

/-- The first level's domain. -/
def dom : LadS F WI n ℓ → (Fin n ↪ F)
  | .fin V => V.Fv.dom
  | .mid M _ => M.L.dom

/-- The first level's degree. -/
def d : LadS F WI n ℓ → ℕ
  | .fin V => V.Fv.d
  | .mid M _ => M.L.d

/-- The first level's commitment index. -/
def i : LadS F WI n ℓ → ℕ
  | .fin V => V.i
  | .mid M _ => M.i

/-- The first level's word. -/
def word : LadS F WI n ℓ → List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  | .fin V => V.word
  | .mid M _ => M.word

/-- The weights the first level admits. -/
def WOK : LadS F WI n ℓ → WI.Wt (0 + ℓ) → Prop
  | .fin V => V.WOK
  | .mid M _ => M.WOK

end LadS


/-- **The first level's ball**: the objects decoded (`dec`, e.g. the stack a tuple's low part
reads) from the tuples of degree `≤ d` that agree with the first level's word (`lad.word`, read
from the history's commitments) on at least `a` columns. -/
def ballS {Stk : Type} {n ℓ : ℕ} (lad : LadS F WI n ℓ) (dec : Tup F (0 + ℓ) → Stk) (a : ℕ)
    (h : List Ev) : Set Stk :=
  dec '' {U | DegLE lad.d U ∧ a ≤ (agree lad.dom U (lad.word (commits h))).card}


end Lv

/-! ## The hypotheses -/

section Hyp

variable {WI : WtIface F} (εmax : ℝ≥0∞)

/-- **A level's hypotheses**, from threshold `a`, the next level's index `i'`, domain `dom'`,
degree `d'`, word `word'` and admitted weights `WOK'`. -/
structure MidOKS {n ℓ n' ℓ' : ℕ} (M : MidLvS F WI n ℓ n' ℓ') (a i' : ℕ) (dom' : Fin n' ↪ F)
    (d' : ℕ) (WOK' : WI.Wt (0 + ℓ') → Prop) : Prop where
  hTf : M.Tf ≤ 2 ^ 64
  hTO : M.TO ≤ 2 ^ 64
  hTQ : M.TQ ≤ 2 ^ 64
  hTLam : M.TLam ≤ 2 ^ 64
  hpar : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → RoundOK (Fintype.card F) n M.L.d (M.par s)
  he : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRoundT F M.Tf (M.par s) < 1
  heT : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRoundT F M.Tf (M.par s) ≤ εmax
  hchain : ∀ s, M.t₀ ≤ s → s + 1 < M.t₀ + ℓ → (M.par s).A ≤ (M.par (s + 1)).A - 1
  ha : 0 < ℓ → a ≤ (M.par M.t₀).A - 1
  /-- The level's word survives the next commitment. -/
  hstab : ∀ cs c, cs.length = M.i + 1 → M.word (cs ++ [c]) = M.word cs
  /-- `vals` reads the folded word minus the high part at the queried columns. -/
  hread : ∀ rs h, (commits h).length = M.i + 2 → ∀ ps rows,
    answer h M.i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
      M.vals rs hi ps rows = fun k ↦ foldsQ M.L.dom ℓ rs (M.word (commits h)) lane0 (ps k) -
        (M.L.hp hi lane0).eval (M.L.dom (ps k))
  hgap : n' * M.L.d' < M.A' * M.A'
  heO : eOod2T M.L M.TO (jl n' M.A' M.L.d') < 1
  heOT : eOod2T M.L M.TO (jl n' M.A' M.L.d') ≤ εmax
  heP : ePosT M.L M.TQ (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) < 1
  hePT : ePosT M.L M.TQ (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) ≤ εmax
  heL : eLamT M.L M.TLam (jl n' M.A' M.L.d') < 1
  heLT : eLamT M.L M.TLam (jl n' M.A' M.L.d') ≤ εmax
  /-- The next level: index, domain, degree, word. -/
  hi' : i' = M.i + 1
  hdom' : dom' = M.L.dom'
  hd' : d' = M.L.d'
  /-- An admitted weight, folded, ignores the high part. -/
  hWH : ∀ w, M.WOK w → ∀ rs hi, WI.den (wFolds WI ℓ rs w) (M.L.hp hi) = 0
  /-- **The cross-level fact**: an admitted weight, folded and glued, is admitted by the next
  level (for the deployed code: it factors through the message, which kills the next high part). -/
  hglue : ∀ w, M.WOK w → ∀ rs (o : TailOut2 F M.L.ko M.L.t n), WOK' (M.wGlue (wFolds WI ℓ rs w) o)
  /-- The verifier's glue means `glued` on admitted weights. -/
  den_wGlue : ∀ w, M.WOK w → ∀ rs (o : TailOut2 F M.L.ko M.L.t n),
    WI.den (M.wGlue (wFolds WI ℓ rs w) o) = glued2 M.L (WI.den (wFolds WI ℓ rs w)) o.z o.z' o.lam o.ps

/-- **The final level's hypotheses**, from threshold `a`. -/
structure FinOKS {n ℓ : ℕ} (V : FinLvS F WI n ℓ) (a : ℕ) : Prop where
  hTf : V.Tf ≤ 2 ^ 64
  hTq : V.Tq ≤ 2 ^ 64
  hpar : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → RoundOK (Fintype.card F) n V.Fv.d (V.par s)
  he : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → eRoundT F V.Tf (V.par s) < 1
  heT : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → eRoundT F V.Tf (V.par s) ≤ εmax
  hchain : ∀ s, V.t₀ ≤ s → s + 1 < V.t₀ + ℓ → (V.par s).A ≤ (V.par (s + 1)).A - 1
  ha : 0 < ℓ → a ≤ (V.par V.t₀).A - 1
  /-- `fv` reads the level's word folded by the rounds. -/
  hread : ∀ h, (commits h).length = V.i + 1 → ∀ rs ps rows,
    answer h V.i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
      V.fv rs ps rows = fun k ↦ foldsQ V.Fv.dom ℓ rs (V.word (commits h)) lane0 (ps k)
  /-- The terminal check rejects a final polynomial that violates the folded claim. -/
  hchk : ∀ w σ, V.WOK w → ∀ rs s, Nonempty (Spec (V.chk (wFolds WI ℓ rs w)
    (foldsC ℓ rs σ) s) (fun _ ↦ WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) ≠ foldsC ℓ rs σ)
    (fun b _ ↦ b = false) εmax 0 0)
  heF : eFinT V.Fv V.Tq (aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ) < 1
  heFT : eFinT V.Fv V.Tq (aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ) ≤ εmax

/-- **The ladder's hypotheses** from threshold `a` at its first level. -/
def LadOKS : {n ℓ : ℕ} → LadS F WI n ℓ → ℕ → Prop
  | _, _, .fin V, a => FinOKS εmax V a
  | _, _, .mid M rest, a => MidOKS εmax M a rest.i rest.dom rest.d rest.WOK ∧ LadOKS rest M.A'


end Hyp

/-! ## The programs and their specifications -/

section Sem

variable (WI : WtIface F) (I : ChalIfaceT F)

/-- **The opening's facts for the extractor** on its local events `l`, the final commitments `cs`, from the
first level's weight `w`, claim `σ` and start agreement `a`: per level, `l` splits into the runs of the level's
pieces with their values, and the facts hold on them (rounds `GoodRs`; mid: `TailFacts`; final: the final
polynomial's agreement with the folded word and, for an admitted weight, its claim). -/
def OpenSemS : {n ℓ : ℕ} → LadS F WI n ℓ → WI.Wt (0 + ℓ) → F → ℕ → List (ℕ × ℕ × Word) → List Ev → Prop
  | _, ℓ, .fin V, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsPT I V.Tf ℓ).after l₁ = some (.ret rs) ∧
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (V.word (cs.take (V.i + 1))) (WI.den w) σ ∧
      ∃ s l₃ l₄, l₂ = l₃ ++ l₄ ∧ (readFs I.toChalIface V.Fv.nf).after l₃ = some (.ret s) ∧
        aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ ≤ (agree V.Fv.dom (V.Fv.fpoly s)
          (foldsQ V.Fv.dom ℓ rs (V.word (cs.take (V.i + 1))))).card ∧
        (V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)
  | _, ℓ, .mid M rest, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsPT I M.Tf ℓ).after l₁ = some (.ret rs) ∧
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ ∧
      ∃ o l₃ l₄, l₂ = l₃ ++ l₄ ∧ (tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)).after l₃ = some (.ret o) ∧
        TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
          (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o ∧
        OpenSemS rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) M.A' cs l₄


/-- Final level program with a Fiat–Shamir bind `I.sep` right after reading the `Fv.nf` final scalars. -/
def finPS {n : ℕ} (Fv : FinIface F n) (Tf Tq i ℓ : ℕ)
    (fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F)
    (chk : WI.Wt 0 → F → List F → VerifierProgram Bool) (w : WI.Wt (0 + ℓ)) (σ : F) :
    VerifierProgram Bool :=
  roundsPT I Tf ℓ >>= fun rs ↦ readFs I.toChalIface Fv.nf >>= fun s ↦ I.sep >>= fun _ ↦ I.grpT Tq Fv.kq >>= fun qv ↦
  queryOpenings i (List.ofFn fun k ↦ (fPos Fv qv k : ℕ)) >>= fun rows ↦
  if ∀ k, fv rs (fPos Fv qv) rows k = (Fv.fpoly s lane0).eval (Fv.dom (fPos Fv qv k)) then
    chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
  else VerifierProgram.fail

/-- Ladder program using `finPS` at the final level. -/
def ladPS : {n ℓ : ℕ} → LadS F WI n ℓ → WI.Wt (0 + ℓ) → F → VerifierProgram Bool
  | _, _, .fin V, w, σ => finPS WI I V.Fv V.Tf V.Tq V.i _ V.fv V.chk w σ
  | _, ℓ, .mid M rest, w, σ =>
    roundsPT I M.Tf ℓ >>= fun rs ↦ tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs) >>= fun o ↦
      ladPS rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)

variable {WI I} {εmax : ℝ≥0∞}

/-- `finSpec` with `I.sep` after `readFs`. -/
noncomputable def finSpecS {n : ℕ} (Fv : FinIface F n) (Tf Tq i ℓ t₀ : ℕ) (hTf : Tf ≤ 2 ^ 64) (hTq : Tq ≤ 2 ^ 64)
    (par : ℕ → RoundPar)
    (hpar : ∀ s, t₀ ≤ s → s < t₀ + ℓ → RoundOK (Fintype.card F) n Fv.d (par s))
    (he : ∀ s, t₀ ≤ s → s < t₀ + ℓ → eRoundT F Tf (par s) < 1)
    (heT : ∀ s, t₀ ≤ s → s < t₀ + ℓ → eRoundT F Tf (par s) ≤ εmax)
    (hchain : ∀ s, t₀ ≤ s → s + 1 < t₀ + ℓ → (par s).A ≤ (par (s + 1)).A - 1)
    (fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F)
    (chk : WI.Wt 0 → F → List F → VerifierProgram Bool)
    (word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ))
    (hread : ∀ h, (commits h).length = i + 1 → ∀ rs ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
        fv rs ps rows = fun k ↦ foldsQ Fv.dom ℓ rs (word (commits h)) lane0 (ps k))
    (w : WI.Wt (0 + ℓ)) (σ : F) (a : ℕ) (ha : 0 < ℓ → a ≤ (par t₀).A - 1)
    (hchk : ∀ rs s, Nonempty (Spec (chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s)
      (fun _ ↦ WI.den (wFolds WI ℓ rs w) (Fv.fpoly s) ≠ foldsC ℓ rs σ) (fun b _ ↦ b = false)
      εmax 0 0))
    (heF : eFinT Fv Tq (aOut (fun s ↦ (par s).A) a t₀ ℓ) < 1)
    (heFT : eFinT Fv Tq (aOut (fun s ↦ (par s).A) a t₀ ℓ) ≤ εmax) :
    Spec (finPS WI I Fv Tf Tq i ℓ fv chk w σ)
      (fun h ↦ (commits h).length = i + 1 ∧
        TViol Fv.dom (word (commits h)) (WI.den w) σ a Fv.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  set A := aOut (fun s ↦ (par s).A) a t₀ ℓ
  let Inv : List (Rnd F) → List (ℕ × ℕ × Word) → Prop := fun rs cs ↦
    cs.length = i + 1 ∧ TViol Fv.dom (foldsQ Fv.dom ℓ rs (word cs)) (WI.den (wFolds WI ℓ rs w))
      (foldsC ℓ rs σ) A Fv.d (fun _ ↦ True)
  unfold finPS
  refine ((roundsSpecJT I Fv.dom (fun cs ↦ cs.length = i + 1) Tf hTf par ℓ t₀ hpar he heT hchain word
    (WI.den w) σ a ha (fun _ _ ↦ True)).mono (fun _ h ↦ h) (fun rs h hp ↦ (⟨hp.1, by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true Fv.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩ :
        Inv rs (commits h))) le_rfl le_rfl le_rfl).bind' fun rs ↦ ?_
  refine ((readFsSpec I.toChalIface (Inv := Inv rs) (T := 0) h0 h0 Fv.nf).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
    le_rfl (by split_ifs <;> simp) le_rfl).bind' fun s ↦ ?_
  refine (I.sepSpec (Inv rs) εmax 0).bind' fun _ ↦ ?_
  let Qf : List (ℕ × ℕ × Word) → Wd F n 0 := fun cs ↦ foldsQ Fv.dom ℓ rs (word cs)
  refine ((I.grpSpecT Tq Fv.kq hTq (Inv rs) (fun u cs ↦ Inv rs cs ∧ PosOK Fv A (Fv.fpoly s) (Qf cs) u)
    (eFinT Fv Tq A) heF fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heFT le_rfl
    le_rfl).bind' fun qv ↦ ?_
  · exact (grpTE_mono F fun u hu h ↦ hu ⟨hI, h⟩).trans (finT_escape_le Fv Tq A _ _)
  set ps := fPos Fv qv
  let Post : List (List K) → List Ev → Prop := fun rows h ↦
    (Inv rs (commits h) ∧ PosOK Fv A (Fv.fpoly s) (Qf (commits h)) (gv qv)) ∧
      fv rs ps rows = fun k ↦ Qf (commits h) lane0 (ps k)
  refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (ps k : ℕ)))
    (Pre := fun h ↦ Inv rs (commits h) ∧ PosOK Fv A (Fv.fpoly s) (Qf (commits h)) (gv qv))
    (Post := Post) (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hread h₀ hP.1.1 rs ps rows hans
      have hpost : Post rows (h₀ ++ [] ++ [Ev.query rows]) := by
        simp only [Post, List.append_nil, commits_append_query]
        exact ⟨hP, hv⟩
      rw [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  refine Spec.ite (fun hc ↦ (Classical.choice (hchk rs s)).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl) (fun _ ↦ Spec.fail)
  obtain ⟨⟨⟨-, hT⟩, hpos⟩, hv⟩ := hp
  have hall : ∀ k, ps k ∈ agree Fv.dom (Fv.fpoly s) (Qf (commits h)) := fun k ↦ by
    rw [mem_agree0, ← hc k, hv]
  have hA : A ≤ (agree Fv.dom (Fv.fpoly s) (Qf (commits h))).card := by
    by_contra hlt
    obtain ⟨k, hk⟩ := hpos (by omega)
    exact hk (hall k)
  exact hT (Fv.fpoly s) (Fv.fdeg s) hA trivial

/-- `ladSpec` for `ladPS`. -/
noncomputable def ladSpecS : {n ℓ : ℕ} → (lad : LadS F WI n ℓ) → (a : ℕ) → LadOKS εmax lad a →
    (w : WI.Wt (0 + ℓ)) → (σ : F) → lad.WOK w →
    Spec (ladPS WI I lad w σ) (fun h ↦ (commits h).length = lad.i + 1 ∧
      TViol lad.dom (lad.word (commits h)) (WI.den w) σ a lad.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax 0 0
  | _, ℓ, .fin V, a, hok, w, σ, hw =>
    finSpecS V.Fv V.Tf V.Tq V.i ℓ V.t₀ hok.hTf hok.hTq V.par hok.hpar hok.he hok.heT hok.hchain
      V.fv V.chk V.word hok.hread w σ a hok.ha (hok.hchk w σ hw) hok.heF hok.heFT
  | _, ℓ, .mid M rest, a, hok, w, σ, hw => by
    obtain ⟨h, hrest⟩ := hok
    refine ((roundsSpecJT I M.L.dom (fun cs ↦ cs.length = M.i + 1) M.Tf h.hTf M.par ℓ M.t₀ h.hpar
      h.he h.heT h.hchain M.word (WI.den w) σ a h.ha (fun _ _ ↦ True)).mono (fun _ hp ↦ hp)
      (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun rs ↦ ?_
    refine ((tailSpecJ2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind h.hTO h.hTQ h.hTLam M.rowBind (M.vals rs) (fun _ ↦ True)
      (fun cs ↦ foldsQ M.L.dom ℓ rs (M.word cs)) rest.word (WI.den (wFolds WI ℓ rs w))
      (h.hWH w hw rs) (foldsC ℓ rs σ)
      (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) M.A' (fun _ _ ↦ True)
      (fun cs c hl _ ↦ ⟨by rw [h.hstab cs c hl], rfl, trivial⟩)
      (fun h' hl _ ps rows hans hi ↦ h.hread rs h' hl ps rows hans hi) h.hgap h.heO h.heOT h.heP h.hePT h.heL
      h.heLT).mono (fun _ hp ↦ ⟨hp.1, trivial, by
        rw [den_wFolds]
        exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true M.L.dom _ _ _ _ _ _ _
          (fun _ ↦ trivial) U⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦ ?_
    refine (ladSpecS rest M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) ?_).mono (fun hh hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl
      le_rfl le_rfl
    · exact h.hglue w hw rs o
    · obtain ⟨⟨hl, -⟩, hT⟩ := hp
      refine ⟨by rw [hl, h.hi'], ?_⟩
      rw [h.den_wGlue w hw rs o, h.hdom', h.hd']
      exact hT.mono le_rfl le_rfl fun _ _ _ ↦ trivial

/-- `openSpecL` for `ladPS`. -/
theorem openSpecLS {Stk : Type} {n ℓ : ℕ} (lad : LadS F WI n ℓ) (a : ℕ) (hok : LadOKS εmax lad a)
    (dec : Tup F (0 + ℓ) → Stk) (Holds : Stk → Prop) (w : WI.Wt (0 + ℓ)) (σ : F)
    (hw : lad.WOK w)
    (hhold : ∀ cs U, DegLE lad.d U → a ≤ (agree lad.dom U (lad.word cs)).card →
      WI.den w U = σ → Holds (dec U)) :
    Nonempty (Spec (ladPS WI I lad w σ)
      (fun h ↦ (commits h).length = lad.i + 1 ∧ Doomed (ballS lad dec a) Holds h)
      (fun b _ ↦ b = false) εmax 0 0) :=
  ⟨(ladSpecS lad a hok w σ hw).mono (fun _ hp ↦ ⟨hp.1, fun U hU hag _ hWU ↦
    hp.2 (dec U) ⟨U, ⟨hU, hag⟩, rfl⟩ (hhold _ U hU hag hWU)⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
    le_rfl⟩

/-- `ladSpecU` for `ladPS`: proves the exact same `OpenSem` because `I.sep` sits inside the opaque suffix `l₄`. -/
noncomputable def ladSpecUS : {n ℓ : ℕ} → (lad : LadS F WI n ℓ) → (a : ℕ) → LadOKS εmax lad a →
    (w : WI.Wt (0 + ℓ)) → (σ : F) → (N : ℕ) →
    Spec (ladPS WI I lad w σ) (fun h ↦ (commits h).length = lad.i + 1 ∧ h.length = N)
      (fun b h ↦ b = true → OpenSemS WI I lad w σ a (commits h) (h.drop N)) εmax 0 0
  | _, ℓ, .fin V, a, hok, w, σ, N => by
    have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
    have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
    let A := aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ V.word (cs.take (V.i + 1))
    let Gd := fun (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (Qf cs) (WI.den w) σ
    refine (((roundsSpecUT I V.Fv.dom (fun cs ↦ cs.length = V.i + 1) false V.Tf hok.hTf V.par ℓ V.t₀ hok.hpar
      hok.he hok.heT hok.hchain Qf (WI.den w) σ a hok.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsPT I V.Tf ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    refine (((((readFsSpec I.toChalIface (Inv := fun cs ↦ cs.length = V.i + 1) (T := 0) h0 h0 V.Fv.nf).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).runRec N₁).frameAll J1
      hJ1).mono (fun h hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun s ↦
      Spec.atLen fun N₂ ↦ ?_
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ V.Fv.dom ℓ rs (Qf cs)
    let J2 : List Ev → Prop := fun h ↦ J1 h ∧ RunAt (readFs I.toChalIface V.Fv.nf) N₁ N₂ s h
    have hJ2 : ∀ h l, J2 h → J2 (h ++ l) := fun h l hj ↦ ⟨hJ1 h l hj.1, hj.2.append l⟩
    let Ag : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧
      A ≤ (agree V.Fv.dom (V.Fv.fpoly s) (cur (commits h))).card
    have hAg : ∀ h l, Ag h → Ag (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [cur, Qf, take_commits_append hj.1 l]; exact hj.2⟩
    have hQ : ∀ cs : List (ℕ × ℕ × Word), cs.length = V.i + 1 → Qf cs = V.word cs := fun cs hl ↦ by
      simp only [Qf, List.take_of_length_le (le_of_eq hl)]
    have Rem : Spec (I.sep >>= fun _ ↦ I.grpT V.Tq V.Fv.kq >>= fun qv ↦
        queryOpenings V.i (List.ofFn fun k ↦ (fPos V.Fv qv k : ℕ)) >>= fun rows ↦
        if ∀ k, V.fv rs (fPos V.Fv qv) rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (fPos V.Fv qv k)) then
          V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
        else VerifierProgram.fail) (fun h ↦ (commits h).length = V.i + 1)
        (fun b h ↦ (b = true → V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ) ∧ Ag h)
        εmax 0 0 := by
      classical
      refine (I.sepSpec (fun cs ↦ cs.length = V.i + 1) εmax 0).bind' fun _ ↦ ?_
      refine ((I.grpSpecT V.Tq V.Fv.kq hok.hTq (fun cs ↦ cs.length = V.i + 1)
        (fun u cs ↦ cs.length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur cs) u)
        (eFinT V.Fv V.Tq A) hok.heF fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heFT le_rfl
        le_rfl).bind' fun qv ↦ ?_
      · exact (grpTE_mono F fun u hu h ↦ hu ⟨hI, h⟩).trans (finT_escape_le V.Fv V.Tq A _ _)
      let ps := fPos V.Fv qv
      let Post : List (List K) → List Ev → Prop := fun rows h ↦
        ((commits h).length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur (commits h)) (gv qv)) ∧
          V.fv rs ps rows = fun k ↦ cur (commits h) lane0 (ps k)
      refine ((Spec.ofNoMove (p := queryOpenings V.i (List.ofFn fun k ↦ (ps k : ℕ)))
        (Pre := fun h ↦ (commits h).length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur (commits h)) (gv qv))
        (Post := Post) (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
      · unfold escRet
        rw [retExp_queryP]
        split
        · rename_i rows hans
          rw [List.append_nil] at hans
          have hv := hok.hread h₀ hP.1 rs ps rows hans
          have hpost : Post rows (h₀ ++ [] ++ [Ev.query rows]) := by
            simp only [Post, List.append_nil, commits_append_query]
            refine ⟨hP, ?_⟩
            rw [hv]
            simp only [cur, hQ _ hP.1]
          rw [List.append_nil] at hpost
          simp [hpost]
        · exact le_rfl
      · refine Spec.ite (c := ∀ k, V.fv rs ps rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (ps k)))
          (fun hc ↦ ((chkU (V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s) (V.WOK w)
            (WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)
            (fun hw ↦ ⟨(Classical.choice (hok.hchk w σ hw rs s)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
              le_rfl le_rfl⟩)).frameAll Ag hAg).mono (fun h hp ↦ ⟨trivial, ?_⟩) (fun _ _ h ↦ h) le_rfl
              le_rfl le_rfl) (fun _ ↦ Spec.fail)
        obtain ⟨⟨hl, hpos⟩, hv⟩ := hp
        refine ⟨le_of_eq hl.symm, ?_⟩
        exact agree_of_posOK hpos fun k ↦ by rw [mem_agree0]; exact (hc k).symm.trans (congrFun hv k)
    refine (Rem.frameAll J2 hJ2).mono (fun h hp ↦ ⟨hp.1.1.1, hp.1.2, by rw [← hp.2]; exact hp.1.1.2⟩)
      (fun b h hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨⟨hcl, -, hag⟩, ⟨-, hg1, hr1⟩, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, s, _, _, e2, a2, hag, hcl hb⟩
  | _, ℓ, .mid M rest, a, hok, w, σ, N => by
    obtain ⟨h, hrest⟩ := hok
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
    let Gd := fun (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI.den w) σ
    refine (((roundsSpecUT I M.L.dom (fun cs ↦ cs.length = M.i + 1) false M.Tf h.hTf M.par ℓ M.t₀ h.hpar
      h.he h.heT h.hchain Qf (WI.den w) σ a h.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ M.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsPT I M.Tf ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
    let nxt := fun cs : List (ℕ × ℕ × Word) ↦ rest.word (cs.take (M.i + 2))
    let A := aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
    have hword : ∀ cs : List (ℕ × ℕ × Word), cs.length = M.i + 2 → M.word cs = Qf cs := fun cs hl ↦ by
      have hd : (cs.drop (M.i + 1)).length = 1 := by simp [hl]
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hd
      have e : cs = cs.take (M.i + 1) ++ [x] := by rw [← hx, List.take_append_drop]
      have hl1 : (cs.take (M.i + 1)).length = M.i + 1 := by rw [List.length_take, hl]; omega
      rw [e, h.hstab _ x hl1]
      simp only [Qf, List.take_append_of_le_length (le_of_eq hl1.symm), List.take_take, min_self]
    refine ((((tailSpecU2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind h.hTO h.hTQ h.hTLam M.rowBind (M.vals rs) cur nxt
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A'
      (fun h' hl ps rows hans hi ↦ by
        rw [h.hread rs h' hl ps rows hans hi, hword _ hl]) h.hgap h.heO h.heOT h.heP h.hePT h.heL h.heLT).runRec N₁).frameAll
      J1 hJ1).mono (fun hh hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦
      Spec.atLen fun N₂ ↦ ?_
    let J2 : List Ev → Prop := fun hh ↦ J1 hh ∧ M.i + 2 ≤ (commits hh).length ∧
      TailFacts2 M.L (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
      RunAt (tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)) N₁ N₂ o hh
    have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj ↦ ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
      simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
        take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1, hj.2.2.2.append l⟩
    refine ((ladSpecUS rest M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) N₂).frameAll J2 hJ2).mono
      (fun hh hp ↦ ⟨⟨by rw [hp.1.1.1.1, h.hi'], hp.2⟩, hp.1.2, le_of_eq hp.1.1.1.1.symm, hp.1.1.1.2, by
        rw [← hp.2]; exact hp.1.1.2⟩) (fun b hh hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨hq, ⟨hl1, hg1, hr1⟩, -, htf, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, o, _, _, e2, a2, htf, hq hb⟩

end Sem

/-! ## Adaptive Multi-Valued Ladder Specifications (`ASpec` for MCHG-Merkle) -/

section MchgAdaptive

open Lvm.E2V Lvm6.Params17BS

/-- **Record the run** for `ASpec`: from start length `N`, the postcondition also gives `RunAt p N |h| a h`. -/
noncomputable def ASpec.runRec {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax : ℝ≥0∞} (S : ASpec p Pre Post εmax) (N : ℕ) :
    ASpec p (fun h ↦ Pre h ∧ h.length = N) (fun a h ↦ Post a h ∧ RunAt p N h.length a h) εmax :=
  (S.mono (fun _ h ↦ h.1) (fun _ _ h ↦ h) le_rfl).traceAnd
    (fun a h ↦ RunAt p N h.length a h) fun h₀ _ l _ a hp _ ha ↦ by
      have e : ((h₀ ++ l).drop N).take ((h₀ ++ l).length - N) = l := by rw [← hp.2]; simp
      refine ⟨by simp [← hp.2], le_rfl, ?_⟩
      rw [e]; exact ha

open Classical in
/-- **Adaptive multi-valued final-level query spec** under MCHG-Merkle:
handles `chalE2T.grpT Tq Fv.kq >>= queryOpenings i >>= if ∀ k, fv ... then chk else fail`
via `grp6T_query_ASpec` at `eFinT Fv Tq (A + deltaA i)`. -/
noncomputable def finQryASpec_core {h : ℕ} (Fv : FinIface E2 (2 ^ h))
    (i Tq c : ℕ) (hTq : Tq ≤ 2 ^ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : Fv.t ≤ (Fv.kq + 1) * c)
    (hc_eq : mchgDrawC i = c) (hpos_eq : Fv.pos = posE2 h c (Fv.kq + 1) Fv.t hc ht)
    (fv : (Fin Fv.t → Fin (2 ^ h)) → List (List K) → Fin Fv.t → E2)
    (P : Tup E2 0) (cur : List (ℕ × ℕ × Word) → Wd E2 (2 ^ h) 0) (A : ℕ) (hA : 1 ≤ A)
    (chk : VerifierProgram Bool) (hchk_ret : ∃ b, chk = VerifierProgram.ret b)
    (Pre : List Ev → Prop)
    (hcom : ∀ h₀, Pre h₀ → ∃ wd Wc, (commits h₀)[i]? = some (h, wd, Wc) ∧
      ∀ ps rows (r : Fin Fv.t), rows.length = Fv.t → rows.getD r.val [] = Wc (ps r).val →
        fv ps rows r = cur (commits h₀) lane0 (ps r))
    (Post : Bool → List Ev → Prop)
    (hPost : ∀ h₀ b l, Pre h₀ → chk = VerifierProgram.ret b → commits l = [] →
      A ≤ (agree Fv.dom P (cur (commits h₀))).card → Post b (h₀ ++ l))
    (εmax : ℝ≥0∞) (heF : eFinT Fv Tq (A + deltaA i) ≤ εmax) :
    ASpec (chalE2T.grpT Tq Fv.kq >>= fun qv ↦
      queryOpenings i (List.ofFn fun k ↦ (fPos Fv qv k : ℕ)) >>= fun rows ↦
      if ∀ k, fv (fPos Fv qv) rows k = (P lane0).eval (Fv.dom (fPos Fv qv k)) then chk
      else VerifierProgram.fail) Pre Post εmax := by
  let aEff : ℕ := A + deltaA i
  let done : ℕ → ℕ := fun m => min Fv.t (m * c)
  let rem : ℕ → ℕ := fun m => Fv.t - done m
  let dm : ℕ → ℕ := fun m => done (m + 1) - done m
  let okPref : List Ev → List E2 → List Snap → Prop := fun h₀ xs σs =>
    ∀ r : Fin (done xs.length),
      drawDig h (xs.getD (r.val / c) 0) (r.val % c) ∈
        agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h (σs.getD (r.val / c) (fun _ => ∅)) i
  let pEff : ℝ≥0∞ := ((aEff - 1 : ℕ) : ℝ≥0∞) / ((2 ^ h : ℕ) : ℝ≥0∞)
  let Φ : List Ev → List E2 → List Snap → ℝ≥0∞ := fun h₀ xs σs =>
    if (agree Fv.dom P (cur (commits h₀))).card < A ∧ okPref h₀ xs σs then pEff ^ rem xs.length else 0
  have hfPos_eq : ∀ (xs : List E2) (r : Fin Fv.t),
      fPos Fv xs r = drawDig h (xs.getD (r.val / c) 0) (r.val % c) := by
    intro xs r
    unfold fPos
    rw [hpos_eq]; rfl
  have hdone_full : done (Fv.kq + 1) = Fv.t := Nat.min_eq_left ht
  have hrem_full : rem (Fv.kq + 1) = 0 := by simp [rem, hdone_full]
  have hΦ0 : ∀ h₀, Pre h₀ → thrP Tq * Φ h₀ [] [] ≤ eFinT Fv Tq aEff := by
    intro h₀ _
    have hdone0 : done 0 = 0 := by simp [done]
    have hrem0 : rem 0 = Fv.t := by simp [rem, hdone0]
    rw [eFinT]
    refine mul_le_mul' le_rfl ?_
    simp only [Φ, List.length_nil, hrem0]
    split_ifs
    · exact le_rfl
    · exact bot_le
  have hΦstep : ∀ h₀ xs σs σ, Pre h₀ → xs.length ≤ Fv.kq → σs.length = xs.length → SnapOK h₀ σ →
      (Fintype.card E2 : ℝ≥0∞)⁻¹ * ∑ y : E2, Φ h₀ (xs ++ [y]) (σs ++ [σ]) ≤ Φ h₀ xs σs := by
    intro h₀ xs σs σ hp _ hlen hσ
    obtain ⟨wd, Wc, hcom_i, -⟩ := hcom h₀ hp
    set m := xs.length
    have hlen_y : ∀ y : E2, (xs ++ [y]).length = m + 1 := fun _ => by simp [m]
    have hdm_le : dm m ≤ c := by
      unfold dm done
      have : (m + 1) * c = m * c + c := by ring
      omega
    have hdone_add : done (m + 1) = done m + dm m := by
      unfold dm done
      have : (m + 1) * c = m * c + c := by ring
      omega
    have hrem_add : rem m = dm m + rem (m + 1) := by
      unfold rem
      have h1 : done (m + 1) ≤ Fv.t := Nat.min_le_left _ _
      omega
    have hdone_eq_mc : ∀ r : ℕ, done m ≤ r → r < done (m + 1) → r / c = m ∧ r % c = r - done m := by
      intro r hr1 hr2
      have hmul1 : (m + 1) * c = m * c + c := by ring
      have hlt_mc : m * c < Fv.t := by
        by_contra hge
        have h1 : done m = Fv.t := Nat.min_eq_left (by omega)
        have h2 : done (m + 1) = Fv.t := Nat.min_eq_left (by omega)
        omega
      have hdm_eq : done m = m * c := Nat.min_eq_right (by omega)
      have hdm1_le : done (m + 1) ≤ (m + 1) * c := Nat.min_le_right _ _
      have hr_lo : m * c ≤ r := by omega
      have hr_hi : r < m * c + c := by omega
      have hdiv : r / c = m := by
        have hr_eq : r = c * m + (r - m * c) := by rw [Nat.mul_comm c m]; omega
        rw [hr_eq, Nat.mul_add_div hc, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : r % c = r - m * c := by
        have hda := Nat.div_add_mod r c
        rw [hdiv, Nat.mul_comm c m] at hda; omega
      exact ⟨hdiv, by omega⟩
    have hget_old : ∀ (y : E2) (r : ℕ), r < done m →
        (xs ++ [y]).getD (r / c) 0 = xs.getD (r / c) 0 ∧
        (σs ++ [σ]).getD (r / c) (fun _ => ∅) = σs.getD (r / c) (fun _ => ∅) := by
      intro y r hr
      have hr_mc : r < m * c := lt_of_lt_of_le hr (Nat.min_le_right _ _)
      have hrc : r / c < m := (Nat.div_lt_iff_lt_mul hc).mpr hr_mc
      have h1 : r / c < xs.length := hrc
      have h2 : r / c < σs.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_append_left h2, and_self]
    have hget_new : ∀ (y : E2),
        (xs ++ [y]).getD m 0 = y ∧ (σs ++ [σ]).getD m (fun _ => ∅) = σ := by
      intro y
      have h1 : (xs ++ [y]).getD m 0 = y := by
        rw [List.getD_eq_getElem?_getD, show m = xs.length from rfl, List.getElem?_concat_length]; rfl
      have h2 : (σs ++ [σ]).getD m (fun _ => ∅) = σ := by
        rw [List.getD_eq_getElem?_getD, show m = σs.length from hlen.symm, List.getElem?_concat_length]; rfl
      exact ⟨h1, h2⟩
    have hok_split : ∀ y : E2, okPref h₀ (xs ++ [y]) (σs ++ [σ]) ↔
        okPref h₀ xs σs ∧ ∀ u : Fin (dm m),
          drawDig h y u.val ∈ agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h σ i := by
      intro y
      have hdone_y : done (xs ++ [y]).length = done (m + 1) := by rw [hlen_y y]
      unfold okPref
      constructor
      · intro hall
        refine ⟨fun r => ?_, fun u => ?_⟩
        · have hrlt : r.val < done m := r.isLt
          have hlt' : r.val < done (xs ++ [y]).length := by rw [hdone_y]; omega
          have h := hall ⟨r.val, hlt'⟩
          have ho := hget_old y r.val hrlt
          simpa only [ho.1, ho.2] using h
        · have hult := u.isLt
          have hlt1 : done m + u.val < done (m + 1) := by omega
          have hlt' : done m + u.val < done (xs ++ [y]).length := by rw [hdone_y]; exact hlt1
          have h := hall ⟨done m + u.val, hlt'⟩
          obtain ⟨hdiv, hmod⟩ := hdone_eq_mc (done m + u.val) (Nat.le_add_right _ _) hlt1
          have hmod' : (done m + u.val) % c = u.val := by omega
          have hn := hget_new y
          simpa only [hdiv, hmod', hn.1, hn.2] using h
      · rintro ⟨hold, hnew⟩ r
        have hrlt : r.val < done (m + 1) := by rw [← hdone_y]; exact r.isLt
        by_cases hr : r.val < done m
        · have ho := hget_old y r.val hr
          simpa only [ho.1, ho.2] using hold ⟨r.val, hr⟩
        · obtain ⟨hdiv, hmod⟩ := hdone_eq_mc r.val (by omega) hrlt
          have hu : r.val - done m < dm m := by omega
          have hn := hget_new y
          simpa only [hdiv, hmod, hn.1, hn.2] using hnew ⟨r.val - done m, hu⟩
    by_cases hcond : (agree Fv.dom P (cur (commits h₀))).card < A ∧ okPref h₀ xs σs
    · simp only [Φ, hcond, ↓reduceIte, hok_split, true_and]
      set S_eff := agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h σ i
      have hSeff_card : S_eff.card ≤ aEff - 1 := by
        have ha := card_ambigPos_le hσ hcom_i
        have hu := Finset.card_union_le (agree Fv.dom P (cur (commits h₀))) (ambigPos h σ i)
        show (agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h σ i).card ≤ A + deltaA i - 1
        have hlt := hcond.1
        omega
      have hite_prod : ∀ y : E2, (if ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff then pEff ^ rem (m + 1) else 0) =
          (∏ u : Fin (dm m), (if drawDig h y u.val ∈ S_eff then (1 : ℝ≥0∞) else 0)) * pEff ^ rem (m + 1) := by
        intro y
        by_cases hall : ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff
        · rw [ite_eq_left hall, Finset.prod_eq_one (fun u _ => ite_eq_left (hall u)), one_mul]
        · rw [ite_eq_right hall]
          push Not at hall; obtain ⟨u0, hu0⟩ := hall
          rw [Finset.prod_eq_zero (Finset.mem_univ u0) (ite_eq_right hu0), zero_mul]
      simp_rw [hlen_y, hite_prod, ← Finset.sum_mul, ← mul_assoc]
      rw [avg_e2_prod_drawDig hc hch hdm_le (fun p => if p ∈ S_eff then (1 : ℝ≥0∞) else 0)]
      have hsum_ind : ∑ p : Fin (2 ^ h), (if p ∈ S_eff then (1 : ℝ≥0∞) else 0) = (S_eff.card : ℝ≥0∞) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp
      rw [hsum_ind, hrem_add, pow_add]
      refine mul_le_mul' (pow_le_pow_left' ?_ _) le_rfl
      exact ENNReal.div_le_div_right (by exact_mod_cast hSeff_card) _
    · have hzero : ∀ y : E2, ¬ ((agree Fv.dom P (cur (commits h₀))).card < A ∧ okPref h₀ (xs ++ [y]) (σs ++ [σ])) := by
        intro y hy
        exact hcond ⟨hy.1, ((hok_split y).mp hy.2).1⟩
      simp only [Φ, hcond, hzero, ↓reduceIte, Finset.sum_const_zero, mul_zero, le_rfl]
  let Good : List Ev → List E2 → List (List K) → Prop := fun h₀ qv rows =>
    (∀ k, fv (fPos Fv qv) rows k = (P lane0).eval (Fv.dom (fPos Fv qv k))) →
      A ≤ (agree Fv.dom P (cur (commits h₀))).card
  have hΦleaf : ∀ h₀ xs σs rows, Pre h₀ → xs.length = Fv.kq + 1 → σs.length = Fv.kq + 1 →
      AnsOK h₀ σs i (List.ofFn fun k => (fPos Fv xs k : ℕ)) rows → ¬ Good h₀ xs rows → 1 ≤ Φ h₀ xs σs := by
    intro h₀ xs σs rows hp hxl hsl hans hng
    obtain ⟨wd, Wc, hcom_i, hfv_c⟩ := hcom h₀ hp
    simp only [Good, not_imp, not_le] at hng
    obtain ⟨hall, hltA⟩ := hng
    obtain ⟨ht', wd', Wc', hc', hrlen, hr_mem⟩ := hans
    rw [hcom_i, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc'
    obtain ⟨rfl, rfl, rfl⟩ := hc'
    have hrlen' : rows.length = Fv.t := by simpa using hrlen
    have hok : okPref h₀ xs σs := by
      intro r
      have hdeq : done xs.length = Fv.t := by rw [hxl, hdone_full]
      have hr_lt : r.val < Fv.t := by have hr := r.isLt; omega
      let r' : Fin Fv.t := ⟨r.val, hr_lt⟩
      have hdig : drawDig h (xs.getD (r.val / c) 0) (r.val % c) = fPos Fv xs r' := (hfPos_eq xs r').symm
      rw [hdig]
      by_cases hamb : (fPos Fv xs r').val ∈ (σs.getD (r'.val / c) (fun _ => ∅)) i
      · refine Finset.mem_union_right _ ?_
        simp only [ambigPos, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hamb
      · refine Finset.mem_union_left _ ?_
        have hr' := hr_mem r'.val (by simp)
        have hrc : r'.val / c < σs.length := by
          rw [hsl]; exact (Nat.div_lt_iff_lt_mul hc).mpr (lt_of_lt_of_le r'.isLt ht)
        rw [hc_eq, List.getElem?_eq_getElem hrc] at hr'
        have hget : (σs.getD (r'.val / c) (fun _ => ∅)) = σs[r'.val / c]'hrc := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrc]; rfl
        have hps_r : (List.ofFn fun k : Fin Fv.t => (fPos Fv xs k : ℕ))[r'.val]'(by simp) % 2 ^ h =
            (fPos Fv xs r').val := by
          rw [List.getElem_ofFn, Nat.mod_eq_of_lt (fPos Fv xs r').isLt]
        rw [hps_r] at hr'
        have hnot_mem : (fPos Fv xs r').val ∉ (σs[r'.val / c]'hrc) i := by rwa [← hget]
        have hcan : rows.getD r'.val [] = Wc (fPos Fv xs r').val := hr' hnot_mem
        rw [mem_agree0]
        exact (hall r').symm.trans (hfv_c (fPos Fv xs) rows r' hrlen' hcan)
    simp only [Φ, hltA, hok, and_self, ↓reduceIte, hxl, hrem_full, pow_zero, le_rfl]
  exact grp6T_query_ASpec Tq Fv.kq i hTq
    (fun qv => List.ofFn fun k => (fPos Fv qv k : ℕ))
    (fun qv rows => if ∀ k, fv (fPos Fv qv) rows k = (P lane0).eval (Fv.dom (fPos Fv qv k)) then chk
      else VerifierProgram.fail)
    (fun qv rows => by
      split_ifs
      · exact Or.inl hchk_ret
      · exact Or.inr rfl)
    Pre Good Post εmax (eFinT Fv Tq aEff) heF Φ hΦ0 hΦstep hΦleaf
    (fun h₀ xs rows b l hp hgd hret hcm => by
      split_ifs at hret with hall
      exact hPost h₀ b l hp hret hcm (hgd hall))

/-- **MCHG-Merkle adaptive hypotheses for a mid level** (`MidLvS E2 WI (2^h) ℓ n' ℓ'`). -/
structure MidOKSMchg {WI : WtIface E2} (εmax : ℝ≥0∞) {h ℓ n' ℓ' : ℕ}
    (M : MidLvS E2 WI (2 ^ h) ℓ n' ℓ') (a i' : ℕ) (dom' : Fin n' ↪ E2) (d' : ℕ)
    (WOK' : WI.Wt (0 + ℓ') → Prop) : Prop where
  base : MidOKS εmax M a i' dom' d' WOK'
  hc : 0 < mchgDrawC M.i
  hch : mchgDrawC M.i * h ≤ 128
  ht : M.L.t ≤ (M.L.kq + 1) * mchgDrawC M.i
  hpos_eq : M.L.pos = posE2 h (mchgDrawC M.i) (M.L.kq + 1) M.L.t hc ht
  hA : 1 ≤ aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ
  hePT_mchg : ePosT M.L M.TQ (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ + deltaA M.i) ≤ εmax
  hcom : ∀ rs cs wd0 Wc, cs.length = M.i + 2 → cs[M.i]? = some (h, wd0, Wc) →
    ∀ hi ps rows (r : Fin M.L.t), rows.length = M.L.t → rows.getD r.val [] = Wc (ps r).val →
      M.vals rs hi ps rows r = qVals M.L (foldsQ M.L.dom ℓ rs (M.word cs)) hi ps r

/-- **MCHG-Merkle adaptive hypotheses for the final level** (`FinLvS E2 WI (2^h) ℓ`). -/
structure FinOKSMchg {WI : WtIface E2} (εmax : ℝ≥0∞) {h ℓ : ℕ}
    (V : FinLvS E2 WI (2 ^ h) ℓ) (a : ℕ) : Prop where
  base : FinOKS εmax V a
  hc : 0 < mchgDrawC V.i
  hch : mchgDrawC V.i * h ≤ 128
  ht : V.Fv.t ≤ (V.Fv.kq + 1) * mchgDrawC V.i
  hpos_eq : V.Fv.pos = posE2 h (mchgDrawC V.i) (V.Fv.kq + 1) V.Fv.t hc ht
  hA : 1 ≤ aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ
  heFT_mchg : eFinT V.Fv V.Tq (aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ + deltaA V.i) ≤ εmax
  hcom : ∀ rs cs wd0 Wc, cs.length = V.i + 1 → cs[V.i]? = some (h, wd0, Wc) →
    ∀ ps rows (r : Fin V.Fv.t), rows.length = V.Fv.t → rows.getD r.val [] = Wc (ps r).val →
      V.fv rs ps rows r = foldsQ V.Fv.dom ℓ rs (V.word cs) lane0 (ps r)
  hchk_ret : ∀ w σ rs s, ∃ b, V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s = VerifierProgram.ret b
  hchk_ok : ∀ w σ, V.WOK w → ∀ rs s,
    V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s = VerifierProgram.ret true →
      WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ

/-- **MCHG-Merkle adaptive ladder hypotheses** from level-0 height `h` and start agreement `a`. -/
def LadOKSMchg {WI : WtIface E2} (εmax : ℝ≥0∞) : {n ℓ : ℕ} → LadS E2 WI n ℓ → ℕ → ℕ → Prop
  | n, _, .fin V, h, a => n = 2 ^ h ∧ ∀ hn : n = 2 ^ h, FinOKSMchg εmax (hn ▸ V) a
  | n, _, .mid M rest, h, a =>
      (n = 2 ^ h ∧ ∀ hn : n = 2 ^ h, MidOKSMchg εmax (hn ▸ M) a rest.i rest.dom rest.d rest.WOK) ∧
        LadOKSMchg εmax rest M.ht M.A'

/-- **Adaptive doom spec of `finPS`** under MCHG-Merkle. -/
noncomputable def finASpecS {WI : WtIface E2} {εmax : ℝ≥0∞} {h ℓ : ℕ}
    (V : FinLvS E2 WI (2 ^ h) ℓ) (a : ℕ) (hok : FinOKSMchg εmax V a)
    (w : WI.Wt (0 + ℓ)) (σ : E2) (hw : V.WOK w) :
    ASpec (finPS WI chalE2T V.Fv V.Tf V.Tq V.i ℓ V.fv V.chk w σ)
      (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc)) ∧
        TViol V.Fv.dom (V.word (commits h₀)) (WI.den w) σ a V.Fv.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax := by
  have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
  set A := aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ
  let Inv : List (Rnd E2) → List (ℕ × ℕ × Word) → Prop := fun rs cs ↦
    cs.length = V.i + 1 ∧ (∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc)) ∧
      TViol V.Fv.dom (foldsQ V.Fv.dom ℓ rs (V.word cs)) (WI.den (wFolds WI ℓ rs w))
        (foldsC ℓ rs σ) A V.Fv.d (fun _ ↦ True)
  unfold finPS
  refine (ASpec.ofNoQuery (noQuery_roundsPT_chalE2T V.Tf ℓ) (reach_noGrind_zero (noGrind_roundsPT_chalE2T V.Tf ℓ))
    ((roundsSpecJT chalE2T V.Fv.dom (fun cs ↦ cs.length = V.i + 1 ∧ ∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc))
      V.Tf hok.base.hTf V.par ℓ V.t₀ hok.base.hpar hok.base.he hok.base.heT hok.base.hchain V.word
      (WI.den w) σ a hok.base.ha (fun _ _ ↦ True)).mono
      (fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
      (fun rs _ hp ↦ (⟨hp.1.1, hp.1.2, by
        rw [den_wFolds]
        exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true V.Fv.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩ :
          Inv rs _)) le_rfl le_rfl le_rfl)).bind' fun rs ↦ ?_
  refine (ASpec.ofNoQuery (noQuery_readFs_chalE2 V.Fv.nf) (reach_noGrind_zero (noGrind_readFs_chalE2 V.Fv.nf))
    ((readFsSpec chalE2 (Inv := Inv rs) (T := 0) h0 h0 V.Fv.nf).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
      le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun s ↦ ?_
  refine (ASpec.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec (Inv rs) εmax 0)).bind' fun _ ↦ ?_
  exact finQryASpec_core V.Fv V.i V.Tq (mchgDrawC V.i) hok.base.hTq hok.hc hok.hch hok.ht rfl hok.hpos_eq
    (V.fv rs) (V.Fv.fpoly s) (fun cs ↦ foldsQ V.Fv.dom ℓ rs (V.word cs)) A hok.hA
    (V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s) (hok.hchk_ret w σ rs s)
    (fun h₀ ↦ Inv rs (commits h₀))
    (fun h₀ hp ↦ by
      obtain ⟨wd0, Wc, hc0⟩ := hp.2.1
      exact ⟨wd0, Wc, hc0, fun ps rows r hr heq ↦ hok.hcom rs (commits h₀) wd0 Wc hp.1 hc0 ps rows r hr heq⟩)
    (fun b _ ↦ b = false)
    (fun h₀ b l hp hret _ hag ↦ by
      cases b with
      | false => rfl
      | true =>
        exact False.elim (hp.2.2 (V.Fv.fpoly s) (V.Fv.fdeg s) hag trivial (hok.hchk_ok w σ hw rs s hret)))
    εmax hok.heFT_mchg

/-- **Adaptive doom spec of `ladPS`** under MCHG-Merkle. -/
noncomputable def ladASpecS {WI : WtIface E2} {εmax : ℝ≥0∞} :
    {n ℓ : ℕ} → (lad : LadS E2 WI n ℓ) → (h a : ℕ) → LadOKSMchg εmax lad h a →
    (w : WI.Wt (0 + ℓ)) → (σ : E2) → lad.WOK w →
    ASpec (ladPS WI chalE2T lad w σ)
      (fun h₀ ↦ (commits h₀).length = lad.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[lad.i]? = some (h, wd0, Wc)) ∧
        TViol lad.dom (lad.word (commits h₀)) (WI.den w) σ a lad.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax
  | n, ℓ, .fin V, h, a, hok, w, σ, hw => by
    have hn : n = 2 ^ h := hok.1
    subst hn
    exact finASpecS V a (hok.2 rfl) w σ hw
  | n, ℓ, .mid M rest, h, a, hok, w, σ, hw => by
    have hn : n = 2 ^ h := hok.1.1
    subst hn
    have hM := hok.1.2 rfl
    have hrest := hok.2
    have hb := hM.base
    refine (ASpec.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ) (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
      ((roundsSpecJT chalE2T M.L.dom (fun cs ↦ cs.length = M.i + 1 ∧ ∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc))
        M.Tf hb.hTf M.par ℓ M.t₀ hb.hpar hb.he hb.heT hb.hchain M.word (WI.den w) σ a hb.ha
        (fun _ _ ↦ True)).mono (fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (fun _ _ hp ↦ hp)
        le_rfl le_rfl le_rfl)).bind' fun rs ↦ ?_
    refine ((tailASpecJ2 M.L M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind (mchgDrawC M.i) hb.hTO hb.hTQ hb.hTLam
      hM.hc hM.hch hM.ht rfl hM.hpos_eq M.rowBind (M.vals rs) (fun _ ↦ True)
      (fun cs ↦ foldsQ M.L.dom ℓ rs (M.word cs)) rest.word (WI.den (wFolds WI ℓ rs w))
      (hb.hWH w hw rs) (foldsC ℓ rs σ) (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) M.A' hM.hA
      (fun _ _ ↦ True)
      (fun cs c hl _ ↦ ⟨by rw [hb.hstab cs c hl], rfl, trivial⟩)
      (fun cs wd0 Wc hl _ hc0 hi ps rows r hr heq ↦ hM.hcom rs cs wd0 Wc hl hc0 hi ps rows r hr heq)
      hb.hgap hb.heO hb.heOT hM.hePT_mchg hb.heL hb.heLT).mono
      (fun _ hp ↦ ⟨⟨hp.1.1, trivial, by
        rw [den_wFolds]
        exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true M.L.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩,
        hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ?_
    refine (ladASpecS rest M.ht M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) (hb.hglue w hw rs o)).mono
      (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl
    obtain ⟨⟨hl, -, hnxt⟩, hT⟩ := hp
    refine ⟨by rw [hl, hb.hi'], by rw [hb.hi']; exact hnxt, ?_⟩
    rw [hb.den_wGlue w hw rs o, hb.hdom', hb.hd']
    exact hT.mono le_rfl le_rfl fun _ _ _ ↦ trivial

/-- **Adaptive `openSpecL`** for `ladPS` under MCHG-Merkle. -/
theorem openASpecLS {WI : WtIface E2} {εmax : ℝ≥0∞} {Stk : Type} {n ℓ : ℕ}
    (lad : LadS E2 WI n ℓ) (h a : ℕ) (hok : LadOKSMchg εmax lad h a)
    (dec : Tup E2 (0 + ℓ) → Stk) (Holds : Stk → Prop) (w : WI.Wt (0 + ℓ)) (σ : E2)
    (hw : lad.WOK w)
    (hhold : ∀ cs U, DegLE lad.d U → a ≤ (agree lad.dom U (lad.word cs)).card →
      WI.den w U = σ → Holds (dec U)) :
    Nonempty (ASpec (ladPS WI chalE2T lad w σ)
      (fun h₀ ↦ (commits h₀).length = lad.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[lad.i]? = some (h, wd0, Wc)) ∧
        Doomed (ballS lad dec a) Holds h₀)
      (fun b _ ↦ b = false) εmax) :=
  ⟨(ladASpecS lad h a hok w σ hw).mono (fun _ hp ↦ ⟨hp.1, hp.2.1, fun U hU hag _ hWU ↦
    hp.2.2 (dec U) ⟨U, ⟨hU, hag⟩, rfl⟩ (hhold _ U hU hag hWU)⟩) (fun _ _ hp ↦ hp) le_rfl⟩

/-- **Adaptive unconditional spec of `ladPS`** under MCHG-Merkle (`OpenSemS` on acceptance). -/
noncomputable def ladASpecUS {WI : WtIface E2} {εmax : ℝ≥0∞} :
    {n ℓ : ℕ} → (lad : LadS E2 WI n ℓ) → (h a : ℕ) → LadOKSMchg εmax lad h a →
    (w : WI.Wt (0 + ℓ)) → (σ : E2) → (N : ℕ) →
    ASpec (ladPS WI chalE2T lad w σ)
      (fun h₀ ↦ (commits h₀).length = lad.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[lad.i]? = some (h, wd0, Wc)) ∧
        h₀.length = N)
      (fun b h₀ ↦ b = true → OpenSemS WI chalE2T lad w σ a (commits h₀) (h₀.drop N)) εmax
  | n, ℓ, .fin V, h, a, hok, w, σ, N => by
    have hn : n = 2 ^ h := hok.1
    subst hn
    have hV := hok.2 rfl
    have hb := hV.base
    have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
    let A := aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ V.word (cs.take (V.i + 1))
    let Gd := fun (rs : List (Rnd E2)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (Qf cs) (WI.den w) σ
    refine ((ASpec.ofNoQuery (noQuery_roundsPT_chalE2T V.Tf ℓ)
      (reach_noGrind_zero (noGrind_roundsPT_chalE2T V.Tf ℓ))
      (roundsSpecUT chalE2T V.Fv.dom (fun cs ↦ cs.length = V.i + 1 ∧ ∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc))
        false V.Tf hb.hTf V.par ℓ V.t₀ hb.hpar hb.he hb.heT hb.hchain Qf (WI.den w) σ a hb.ha
        (fun _ _ ↦ True))).runRec N).mono
      (fun _ hp ↦ ⟨⟨⟨hp.1, hp.2.1⟩, fun hbf ↦ absurd hbf (by decide)⟩, hp.2.2⟩)
      (fun _ _ hp ↦ hp) le_rfl |>.bind' fun rs ↦ ASpec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h₀ ↦ V.i + 1 ≤ (commits h₀).length ∧ Gd rs (commits h₀) ∧
      RunAt (roundsPT chalE2T V.Tf ℓ) N N₁ rs h₀
    have hJ1 : ∀ h₀ l, J1 h₀ → J1 (h₀ ++ l) := fun h₀ l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    refine ((((ASpec.ofNoQuery (noQuery_readFs_chalE2 V.Fv.nf)
      (reach_noGrind_zero (noGrind_readFs_chalE2 V.Fv.nf))
      ((readFsSpec chalE2 (Inv := fun cs ↦ cs.length = V.i + 1 ∧ ∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc))
        (T := 0) h0 h0 V.Fv.nf).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).runRec N₁).frameAll J1 hJ1).mono
      (fun _ hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun s ↦ ASpec.atLen fun N₂ ↦ ?_
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ V.Fv.dom ℓ rs (Qf cs)
    let J2 : List Ev → Prop := fun h₀ ↦ J1 h₀ ∧ RunAt (readFs chalE2 V.Fv.nf) N₁ N₂ s h₀
    have hJ2 : ∀ h₀ l, J2 h₀ → J2 (h₀ ++ l) := fun h₀ l hj ↦ ⟨hJ1 h₀ l hj.1, hj.2.append l⟩
    have hQ : ∀ cs : List (ℕ × ℕ × Word), cs.length = V.i + 1 → Qf cs = V.word cs := fun cs hl ↦ by
      simp only [Qf, List.take_of_length_le (le_of_eq hl)]
    have Rem : ASpec (chalE2T.sep >>= fun _ ↦ chalE2T.grpT V.Tq V.Fv.kq >>= fun qv ↦
        queryOpenings V.i (List.ofFn fun k ↦ (fPos V.Fv qv k : ℕ)) >>= fun rows ↦
        if ∀ k, V.fv rs (fPos V.Fv qv) rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (fPos V.Fv qv k)) then
          V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
        else VerifierProgram.fail)
      (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc))
      (fun b h₀ ↦ b = true → A ≤ (agree V.Fv.dom (V.Fv.fpoly s) (cur (commits h₀))).card ∧
        (V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)) εmax := by
      refine (ASpec.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
        (chalE2T.sepSpec (fun cs ↦ cs.length = V.i + 1 ∧ ∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc))
          εmax 0)).bind' fun _ ↦ ?_
      exact finQryASpec_core V.Fv V.i V.Tq (mchgDrawC V.i) hb.hTq hV.hc hV.hch hV.ht rfl hV.hpos_eq
        (V.fv rs) (V.Fv.fpoly s) cur A hV.hA
        (V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s) (hV.hchk_ret w σ rs s)
        (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc))
        (fun h₀ hp ↦ by
          obtain ⟨wd0, Wc, hc0⟩ := hp.2
          exact ⟨wd0, Wc, hc0, fun ps rows r hr heq ↦ by
            rw [hV.hcom rs (commits h₀) wd0 Wc hp.1 hc0 ps rows r hr heq]
            simp only [cur, hQ _ hp.1]⟩)
        (fun b h₀ ↦ b = true → A ≤ (agree V.Fv.dom (V.Fv.fpoly s) (cur (commits h₀))).card ∧
          (V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ))
        (fun h₀ b l _ hret hcm hag hbt ↦ by
          subst hbt
          have hc_eq' : commits (h₀ ++ l) = commits h₀ := by rw [VerifierProgram.commits_app, hcm, List.append_nil]
          rw [hc_eq']
          exact ⟨hag, fun hw ↦ hV.hchk_ok w σ hw rs s hret⟩)
        εmax hV.heFT_mchg
    refine (Rem.frameAll J2 hJ2).mono (fun _ hp ↦ ⟨hp.1.1.1, hp.1.2, by rw [← hp.2]; exact hp.1.1.2⟩)
      (fun b h₀ hp hbt ↦ ?_) le_rfl
    obtain ⟨hrem, ⟨-, hg1, hr1⟩, hr2⟩ := hp
    obtain ⟨hag, hcl⟩ := hrem hbt
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, s, _, _, e2, a2, hag, hcl⟩
  | n, ℓ, .mid M rest, h, a, hok, w, σ, N => by
    have hn : n = 2 ^ h := hok.1.1
    subst hn
    have hM := hok.1.2 rfl
    have hrest := hok.2
    have hb := hM.base
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
    let Gd := fun (rs : List (Rnd E2)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI.den w) σ
    refine ((ASpec.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ)
      (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
      (roundsSpecUT chalE2T M.L.dom (fun cs ↦ cs.length = M.i + 1 ∧ ∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc))
        false M.Tf hb.hTf M.par ℓ M.t₀ hb.hpar hb.he hb.heT hb.hchain Qf (WI.den w) σ a hb.ha
        (fun _ _ ↦ True))).runRec N).mono
      (fun _ hp ↦ ⟨⟨⟨hp.1, hp.2.1⟩, fun hbf ↦ absurd hbf (by decide)⟩, hp.2.2⟩)
      (fun _ _ hp ↦ hp) le_rfl |>.bind' fun rs ↦ ASpec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h₀ ↦ M.i + 1 ≤ (commits h₀).length ∧ Gd rs (commits h₀) ∧
      RunAt (roundsPT chalE2T M.Tf ℓ) N N₁ rs h₀
    have hJ1 : ∀ h₀ l, J1 h₀ → J1 (h₀ ++ l) := fun h₀ l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
    let nxt := fun cs : List (ℕ × ℕ × Word) ↦ rest.word (cs.take (M.i + 2))
    let A := aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
    have hword : ∀ cs : List (ℕ × ℕ × Word), cs.length = M.i + 2 → M.word cs = Qf cs := fun cs hl ↦ by
      have hd : (cs.drop (M.i + 1)).length = 1 := by simp [hl]
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hd
      have e : cs = cs.take (M.i + 1) ++ [x] := by rw [← hx, List.take_append_drop]
      have hl1 : (cs.take (M.i + 1)).length = M.i + 1 := by rw [List.length_take, hl]; omega
      rw [e, hb.hstab _ x hl1]
      simp only [Qf, List.take_append_of_le_length (le_of_eq hl1.symm), List.take_take, min_self]
    refine ((((tailASpecU2 M.L M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind (mchgDrawC M.i) hb.hTO hb.hTQ hb.hTLam
      hM.hc hM.hch hM.ht rfl hM.hpos_eq M.rowBind (M.vals rs) cur nxt
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' hM.hA
      (fun cs wd0 Wc hl hc0 hi ps rows r hr heq ↦ by
        rw [hM.hcom rs cs wd0 Wc hl hc0 hi ps rows r hr heq, hword _ hl])
      hb.hgap hb.heO hb.heOT hM.hePT_mchg hb.heL hb.heLT).runRec N₁).frameAll J1 hJ1).mono
      (fun _ hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ASpec.atLen fun N₂ ↦ ?_
    let J2 : List Ev → Prop := fun hh ↦ J1 hh ∧ M.i + 2 ≤ (commits hh).length ∧
      TailFacts2 M.L (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
      RunAt (tailP2 M.L chalE2T M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)) N₁ N₂ o hh
    have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj ↦ ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
      simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
        take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1, hj.2.2.2.append l⟩
    refine ((ladASpecUS rest M.ht M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) N₂).frameAll J2 hJ2).mono
      (fun _ hp ↦ ⟨⟨by rw [hp.1.1.1.1.1, hb.hi'], by rw [hb.hi']; exact hp.1.1.1.1.2, hp.2⟩, hp.1.2,
        le_of_eq hp.1.1.1.1.1.symm, hp.1.1.1.2, by rw [← hp.2]; exact hp.1.1.2⟩)
      (fun b hh hp hbt ↦ ?_) le_rfl
    obtain ⟨hq, ⟨hl1, hg1, hr1⟩, -, htf, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, o, _, _, e2, a2, htf, hq hbt⟩

end MchgAdaptive

end Lvm6.Whir

end ScopeLvm6WhirSL

section ScopeLvm6WhirBack
-- lvm6 X8b (W1 F-W2-4 (b), RG's "open for X"): the opening's facts read backwards. From `OpenSem` (the facts an
-- accepting opening leaves, `Lvm6WhirGW`) a level-0 tuple of the ball satisfies the opening's claim: the final
-- polynomial's claim is taken back through every round (`ClaimBack`) and every transition (`TailBackP`). New.


/-!
# The opening, backwards

* `card_le_agree_of_nearT`: a near tuple loses at most one column of the agreement set.
* **`roundsBack`**: `GoodRs` over `j` rounds takes a tuple `P` of degree `≤ d` agreeing with the folded word on
  `aOut` columns and satisfying the folded claim back to a tuple `T` of degree `≤ d` agreeing with the level's
  word on `a` columns with `W T = σ` (one `ClaimBack` per round, one column lost per round, W1's threshold chain).
* **`openBack`**: on a ladder with `LadOK` and an admitted first weight, `OpenSem … w σ a cs l` gives a first-level
  tuple of degree `≤ lad.d`, agreeing with the first level's word on `a` columns, with `den w U = σ` (final level:
  the final polynomial; mid level: `TailBackP` at the next level's tuple, `hWH` drops the high part).
* **`openBackD`**: at `P17` (`ladD`, `w₀ cl`, a multiaffine claim): a level-0 tuple `U` in the list of commitment
  0's word with `den (w₀ cl) U = cl.2`; **`back_holds`**: then `decD U ∈ ballD h` and `cl.Holds 24 (decD U)`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal

section Rounds

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ} (dom : Fin n ↪ F)

omit [Fintype F] [DecidableEq F] in
open Classical in
/-- A near tuple loses at most one column of the agreement set. -/
theorem card_le_agree_of_nearT {Q : Wd F n (m + 1)} {d : ℕ} {S : Finset (Fin n)} {T : Tup F (m + 1)}
    (h : NearT dom Q d S T) : S.card ≤ (agree dom T Q).card + 1 := by
  obtain ⟨-, hb⟩ := h
  refine le_trans ?_ (Nat.add_le_add_left hb _)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  by_cases hx' : ∃ v, (T v).eval (dom x) ≠ Q v x
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hx'⟩)
  · exact Finset.mem_union_left _ ((mem_agree _ _ _ _).mpr fun v ↦ by
      by_contra hne
      exact hx' ⟨v, hne⟩)

omit [DecidableEq F] in
/-- **The rounds, backwards**: from `GoodRs` (one `ClaimBack` per round), a tuple satisfying the claim after
`j` rounds on `aOut` columns of the folded word comes from a tuple satisfying the level's claim on `a` columns
of the level's word. -/
theorem roundsBack {Ar : ℕ → ℕ} {d : ℕ} : ∀ (j t : ℕ) (rs : List (Rnd F)) (Q : Wd F n (m + j))
    (W : Tup F (m + j) →ₗ[F] F) (σ : F) (a : ℕ),
    GoodRs dom Ar d j t rs Q W σ →
    (∀ s, t ≤ s → s + 1 < t + j → Ar s ≤ Ar (s + 1) - 1) →
    (0 < j → a ≤ Ar t - 1) →
    ∀ P : Tup F m, DegLE d P → aOut Ar a t j ≤ (agree dom P (foldsQ dom j rs Q)).card →
      foldsW j rs W P = foldsC j rs σ →
      ∃ T : Tup F (m + j), DegLE d T ∧ a ≤ (agree dom T Q).card ∧ W T = σ
  | 0, _, _, _, _, _, _, _, _, _, P, hP, hA, hW => ⟨P, hP, hA, hW⟩
  | j + 1, t, rs, Q, W, σ, a, hG, hch, ha, P, hP, hA, hW => by
    obtain ⟨⟨-, hcb⟩, hG'⟩ := hG
    obtain ⟨T₁, hT₁, hA₁, hW₁⟩ := roundsBack j (t + 1) rs.tail _ _ _ (Ar t) hG'
      (fun s h1 h2 ↦ hch s (by omega) (by omega)) (fun _ ↦ hch t le_rfl (by omega)) P hP hA hW
    obtain ⟨T, hN, hWT⟩ := hcb T₁ hT₁ hA₁ hW₁
    refine ⟨T, hN.1, ?_, hWT⟩
    have h1 := card_le_agree_of_nearT dom hN
    have h2 := ha (Nat.succ_pos j)
    omega

end Rounds

section Ladder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {WI : WtIface F} {I : ChalIface F} {εmax : ℝ≥0∞}

/-- **The opening, backwards**: on a ladder with its hypotheses and an admitted first weight, the opening's facts
give a first-level tuple of degree `≤ lad.d` agreeing with the first level's word on `a` columns and satisfying
the first claim. -/
theorem openBack : ∀ {n ℓ : ℕ} (lad : Lad F WI n ℓ) (a : ℕ), LadOK I εmax lad a →
    ∀ (w : WI.Wt (0 + ℓ)) (σ : F) (cs : List (ℕ × ℕ × Word)) (l : List Ev), lad.WOK w →
      OpenSem WI I lad w σ a cs l →
      ∃ U : Tup F (0 + ℓ), DegLE lad.d U ∧ a ≤ (agree lad.dom U (lad.word (cs.take (lad.i + 1)))).card ∧
        WI.den w U = σ
  | _, ℓ, .fin V, a, hok, w, σ, cs, l, hw, hs => by
    have hok' : FinOK I εmax V a := hok
    obtain ⟨rs, l₁, l₂, -, -, hG, s, l₃, l₄, -, -, hA, hC⟩ := hs
    have hC' := hC hw
    rw [den_wFolds] at hC'
    exact roundsBack V.Fv.dom ℓ V.t₀ rs _ _ σ a hG hok'.hchain hok'.ha (V.Fv.fpoly s) (V.Fv.fdeg s) hA hC'
  | _, ℓ, .mid M rest, a, hok, w, σ, cs, l, hw, hs => by
    obtain ⟨h, hrest⟩ := hok
    obtain ⟨rs, l₁, l₂, -, -, hG, o, l₃, l₄, -, -, htf, hs'⟩ := hs
    obtain ⟨-, htb, hc⟩ := htf
    obtain ⟨U, hU, hUa, hUw⟩ := openBack rest M.A' hrest _ _ cs l₄ (h.hglue w hw rs o) hs'
    rw [h.den_wGlue w hw rs o, hc] at hUw
    have hi : rest.i + 1 = M.i + 2 := by rw [h.hi']
    rw [hi, h.hdom'] at hUa
    rw [h.hd'] at hU
    obtain ⟨hq, hA⟩ := htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU, hUa⟩) hUw
    have hq0 := congrFun hq 0
    simp only [coefQ, Fin.cons_zero, Pi.zero_apply] at hq0
    have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
      rw [TailIface.cand, map_add, h.hWH w hw rs o.hi, add_zero]
      exact sub_eq_zero.mp hq0
    rw [den_wFolds] at hWc
    exact roundsBack M.L.dom ℓ M.t₀ rs _ _ σ a hG h.hchain h.ha (M.L.cand o.hi U) (M.L.cand_deg U o.hi hU)
      hA hWc

end Ladder

/-! ## At `P17` (the deployed shape; the names are `P18`'s until the port's rename) -/

/-- Level 0's word reads commitment `0` only. -/
theorem ladD_word_take (cs : List (ℕ × ℕ × Word)) :
    ladD.word (cs.take (ladD.i + 1)) = wordE true 0 (0 + 5) 21 cs := by
  funext u p
  show wordE true 0 (0 + 5) 21 (cs.take 1) u p = wordE true 0 (0 + 5) 21 cs u p
  simp only [wordE, List.getElem?_take, Nat.zero_lt_one, ite_true]

/-- **The opening, backwards, at `P17`**: for a multiaffine claim, an accepting opening's facts give a level-0
tuple in the list of commitment 0's word (degree `≤ 2^17 + 4`, agreement `≥ 532,596`) satisfying the claim. -/
theorem openBackD (cl : StackClaim6) (hma : cl.Multiaffine 22) (cs : List (ℕ × ℕ × Word)) (l : List Ev)
    (hs : OpenSem WtE chalE2 ladD (w₀ cl) cl.2 (532601 - 5) cs l) :
    ∃ U : Tup E2 (0 + 5), DegLE (2 ^ 17 - 1 + 5) U ∧
      532601 - 5 ≤ (agree (domE 21 (by norm_num)) U (wordE true 0 (0 + 5) 21 cs)).card ∧
      WtE.den (w₀ cl) U = cl.2 := by
  obtain ⟨U, hU, hA, hW⟩ := openBack ladD _ ladD_ok (w₀ cl) cl.2 cs l ⟨rfl, MA_w₀ cl hma⟩ hs
  rw [ladD_word_take] at hA
  exact ⟨U, hU, hA, hW⟩

/-- **The tuple's stack is in the ball and satisfies the claim.** -/
theorem back_holds (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 5)) (hU : DegLE (2 ^ 17 - 1 + 5) U)
    (hA : 532601 - 5 ≤ (agree (domE 21 (by norm_num)) U (wordE true 0 (0 + 5) 21 (commits h))).card)
    (hW : WtE.den (w₀ cl) U = cl.2) : decD U ∈ ballD h ∧ cl.Holds 22 (decD U) := by
  refine ⟨?_, hholdD cl (commits h) U hU hA hW⟩
  rw [ballD_eq]
  exact ⟨U, (mem_tupleList _ _ _ _ _).mpr ⟨hU, hA⟩, rfl⟩

/-- **A level-0 tuple of the list satisfying the claim `cl`** (the history's commitment 0). -/
def Back (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 5)) : Prop :=
  DegLE (2 ^ 17 - 1 + 5) U ∧
    532601 - 5 ≤ (agree (domE 21 (by norm_num)) U (wordE true 0 (0 + 5) 21 (commits h))).card ∧
    WtE.den (w₀ cl) U = cl.2

/-- **From the opening's facts for a multiaffine claim, a level-0 tuple of the list satisfying it.** -/
theorem back_of_GW (cl : StackClaim6) (h : List Ev) (hma : cl.Multiaffine 22) (hg : GWDc P17 cl h) :
    ∃ U, Back cl h U :=
  let ⟨_, _, _, hs⟩ := hg openKey_P17
  openBackD cl hma (commits h) _ hs

end Lvm6.Whir

end ScopeLvm6WhirBack

section ScopeLvm6QDWire
-- New for lvm6 (WP CD). The child's wiring sumcheck in the node circuit (`wire6`, CD-2): `γ`, the
-- 21 plain rounds (CB's `sc2`), the matrix and region values, and `virt(r_y)` from the child's
-- `PUB` cells (one region of `2^10` words, an `eq` table over 10 coordinates) and the `1` words.





/-!
# The wiring (generator and HAR)

* **`virt_eq`**: under `Ti.Ok` and `TyLayOk Ti`, `virtE Ti pw r_y = eq(r_y^{≥10}, pb / 2^10)·
  Σ_{j<2^10} eq(r_y^{<10}, j)·pw(pb + j) + Σ_{one regions R} eq(r_y^{≥log R}, base R / 2^{log R})`
  (no `QLT` region; a `1` region's inner sum is `1`).
* **`wire6 Ti pubC v a gate`**: `γ` at `a + 1`; the start `A + γB + γ²C`; `sc2` from `a + 10`;
  matrix values at `a + 304`, region values at `a + 312`; `virt` (`pubDot6`, `onesSum6`); the gated
  check `final = (v_A + γv_B + γ²(v_D + v_W))·(Σ rv + virt)`. **`wire6_har : WireHarStmt wire6`**.
-/

set_option autoImplicit false

namespace Lvm6.QD

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Finset
open Lvm6 (Item rep rnd)
open Lvm6.QK
open Lvm6.Ty (TInst6 wireProgE virtE wBatchE wGE regSumW regSumT gGamma gWire)
open Lvm6.Mb (kG)

/-! ## Region helpers and selector gadget -/

theorem regSumW_filter {α : Type} [AddCommMonoid α] (Ti : TInst6) (S : YSrc → Bool) (f : ℕ → α) :
    regSumW Ti S f = ((Ti.lay.yregs.filter fun r ↦ S r.src).map fun reg ↦
      ((List.range (2 ^ reg.log)).map fun i ↦ f (reg.base + i)).sum).sum := by
  unfold regSumW
  induction Ti.lay.yregs with
  | nil => rfl
  | cons r l ih =>
    by_cases h : S r.src = true
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

theorem yregsSorted_aligned : ∀ (l : List YReg), yregsSorted l = true → ∀ r ∈ l, r.base % 2 ^ r.log = 0
  | [], _, r, hr => by simp at hr
  | [x], h, r, hr => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    simp only [List.mem_singleton] at hr
    exact hr ▸ h.1
  | x :: y :: l, h, r, hr => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1.1
    · exact yregsSorted_aligned (y :: l) h.2 r hr

theorem ok_aligned {Ti : TInst6} (hok : Ti.Ok) : ∀ r ∈ Ti.lay.yregs, r.base % 2 ^ r.log = 0 := by
  have h := hok.1
  simp only [Lay.Ok, Lay.okB, Bool.and_eq_true] at h
  exact yregsSorted_aligned _ (by tauto)

theorem find?_of_filter {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α) (t : List α),
    l.filter p = x :: t → l.find? p = some x
  | [], _, _, h => by simp at h
  | y :: l, x, t, h => by
    by_cases hy : p y = true
    · simp only [List.filter_cons, hy, if_true, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [List.find?_cons, hy]
    · simp only [List.filter_cons, hy] at h
      simp only [List.find?_cons, hy]
      exact find?_of_filter p l x t (by simpa using h)

/-- The base of the (first) `S_flat` region. -/
def sflatBase (Ti : TInst6) : ℕ := ((Ti.lay.yregs.find? fun r ↦ r.src == .sflat).map (·.base)).getD 0

/-- `eq(pt, w)` for a constant `w`: per coordinate `r` or `1 + r`. -/
def g2Sel (z o : C2) : List C2 → ℕ → BM C2
  | [], _ => pure o
  | r :: rs, w => g2Sel z o rs (w / 2) >>= fun acc ↦
      if w % 2 = 1 then g2Mul acc r z else g2One r >>= fun r1 ↦ g2Mul acc r1 z

theorem hs_g2Sel {c : Ctx} {M : Mem} {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) :
    ∀ (rs : List C2) (w : ℕ), Hs c M (g2Sel z o rs w) (fun s ↦ ev2 M s = E2V.eqAtF (rs.map (ev2 M)) w)
  | [], w => hs_pure (by simp [ev2, ho])
  | r :: rs, w => by
    refine hs_bind (hs_g2Sel hz ho rs (w / 2)) fun acc hacc ↦ ?_
    by_cases hw : w % 2 = 1
    · simp only [hw, if_true]
      exact hs_mono (hs_g2Mul _ _ _) fun s hs ↦ by
        rw [ev2_mul hs, hacc, ev2_of_zero hz, List.map_cons, E2V.eqAtF]; simp [hw, mul_comm]
    · simp only [hw, if_false]
      exact hs_bind (hs_g2One r) fun r1 hr1 ↦ hs_mono (hs_g2Mul _ _ _) fun s hs ↦ by
        rw [ev2_mul hs, hacc, ev2_of_zero hz, List.map_cons, E2V.eqAtF]
        simp only [hw, if_false, add_zero]
        rw [mul_comm]; congr 1; simp [ev2, hr1]

theorem hs_and {c : Ctx} {M : Mem} {α : Type} {m : BM α} {P Q : α → Prop} (h1 : Hs c M m P)
    (h2 : Hs c M m Q) : Hs c M m fun o ↦ P o ∧ Q o := fun p hp ↦ ⟨h1 p hp, h2 p hp⟩

/-! ## `toE2` as a ring map -/

/-- `toE2` as a ring homomorphism. -/
def toE2Hom : FE2 →+* E2 where
  toFun := FE2.toE2
  map_one' := FE2.toE2_one
  map_mul' := FE2.fe2_mul_eq
  map_zero' := FE2.toE2_zero
  map_add' := FE2.toE2_add

theorem toE2_eqAtF : ∀ (pt : List FE2) (w : ℕ), FE2.toE2 (E2V.eqAtF pt w) = E2V.eqAtF (pt.map FE2.toE2) w
  | [], _ => by simp [E2V.eqAtF]
  | r :: rs, w => by
    rw [List.map_cons, E2V.eqAtF, E2V.eqAtF, FE2.fe2_mul_eq, toE2_eqAtF rs]
    split_ifs <;> simp

/-! ## Blocks of an aligned region -/

theorem eqAtF_block (ry : List E2) {b log i : ℕ} (hal : b % 2 ^ log = 0) (hi : i < 2 ^ log)
    (hlog : log ≤ ry.length) :
    E2V.eqAtF ry (b + i) = E2V.eqAtF (ry.take log) i * E2V.eqAtF (ry.drop log) (b / 2 ^ log) := by
  have htl : (ry.take log).length = log := by simp [hlog]
  conv_lhs => rw [← List.take_append_drop log ry]
  rw [eqAtF_append, htl, eqAtF_mod (ry.take log), htl]
  have h1 : (b + i) % 2 ^ log = i := by rw [Nat.add_mod, hal, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  have h2 : (b + i) / 2 ^ log = b / 2 ^ log := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hal
    rw [hk, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hi, add_zero,
      Nat.mul_div_cancel_left _ (by positivity)]
  rw [h1, h2]

theorem yregsSorted_fits : ∀ (l : List YReg), yregsSorted l = true → ∀ r ∈ l, r.base + 2 ^ r.log ≤ 2 ^ yVars
  | [], _, r, hr => by simp at hr
  | [x], h, r, hr => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    simp only [List.mem_singleton] at hr
    exact hr ▸ h.2
  | x :: y :: l, h, r, hr => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h1⟩, h2⟩ := h
    have hy := yregsSorted_fits (y :: l) h2 y (List.mem_cons_self ..)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_trans h1 (le_trans (Nat.le_add_right _ _) hy)
    · exact yregsSorted_fits (y :: l) h2 r hr

theorem ok_log {Ti : TInst6} (hok : Ti.Ok) : ∀ r ∈ Ti.lay.yregs, r.log ≤ yVars := by
  intro r hr
  have h := hok.1
  simp only [Lay.Ok, Lay.okB, Bool.and_eq_true] at h
  have := yregsSorted_fits _ (by tauto) r hr
  have h2 : 2 ^ r.log ≤ 2 ^ yVars := by omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

/-- A region's `eq` sum against `f`, split at the region's alignment. -/
theorem region_sum (ry : List E2) (hry : ry.length = yVars) (b log : ℕ) (hal : b % 2 ^ log = 0)
    (hlog : log ≤ yVars) (f : ℕ → E2) :
    ((List.range (2 ^ log)).map fun i ↦ E2V.eqAtF ry (b + i) * f (b + i)).sum =
      E2V.eqAtF (ry.drop log) (b / 2 ^ log) *
        ∑ j ∈ range (2 ^ log), E2V.eqAtF (ry.take log) j * f (b + j) := by
  rw [lsum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [eqAtF_block ry hal (Finset.mem_range.mp hj) (by omega)]; ring

/-- The `1` regions. -/
def onesOf (Ti : TInst6) : List YReg := Ti.lay.yregs.filter fun r ↦ r.src == .one

/-- **`virt` under CD's layout.** -/
theorem virt_eq {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (pw : ℕ → FK) (ry : List E2)
    (hry : ry.length = yVars) :
    virtE Ti pw ry = E2V.eqAtF (ry.drop 10) (pubBase Ti / 2 ^ 10) *
        ∑ j ∈ range (2 ^ 10), E2V.eqAtF (ry.take 10) j * kG (pw (pubBase Ti + j)) +
      ((onesOf Ti).map fun R ↦ E2V.eqAtF (ry.drop R.log) (R.base / 2 ^ R.log)).sum := by
  obtain ⟨-, hpub, hnq⟩ := hlay
  have hqlt : Ti.lay.yregs.filter (fun r ↦ r.src == .qlt) = [] := by
    rw [List.filter_eq_nil_iff]; intro r hr; simpa using hnq r hr
  have hmem : (⟨pubBase Ti, 10, .pub⟩ : YReg) ∈ Ti.lay.yregs := by
    have : (⟨pubBase Ti, 10, .pub⟩ : YReg) ∈ Ti.lay.yregs.filter (fun r ↦ r.src == .pub) := by
      rw [hpub]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).1
  unfold virtE regSumT
  rw [regSumW_filter, regSumW_filter, regSumW_filter, hpub, hqlt]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hp := region_sum ry hry (pubBase Ti) 10 (ok_aligned hok _ hmem) (ok_log hok _ hmem)
    (fun y ↦ kG (pw y))
  refine congrArg₂ (· + ·) hp ?_
  rw [onesOf]
  refine congrArg List.sum (List.map_congr_left fun R hR ↦ ?_)
  have hR' := (List.mem_filter.mp hR).1
  have hs := region_sum ry hry R.base R.log (ok_aligned hok _ hR') (ok_log hok _ hR') (fun _ ↦ 1)
  simp only [mul_one] at hs ⊢
  have hl : (ry.take R.log).length = R.log := by simp [hry, ok_log hok _ hR']
  have h1 : ∑ j ∈ range (2 ^ R.log), E2V.eqAtF (ry.take R.log) j = 1 := by
    have := sum_eqAtF (ry.take R.log); rwa [hl] at this
  rw [hs, h1, mul_one]

/-! ## Gadgets -/

/-- `Σ_{j<2^10} eq(lo, j)·pub_j` (the `eq` table, then the dot with the `PUB` cells as `K` values). -/
def pubDot6 (z o : C2) (lo : List C2) (pc : ℕ → Cell) : BM C2 :=
  g2EqTab z [o] lo >>= fun tab ↦
    g2Dot z ((List.range (2 ^ 10)).map fun j ↦ (tab.getD j z, kC2 (pc j) z.re))

/-- `Σ_R eq(r_y^{≥log R}, base R / 2^{log R})` over the `1` regions. -/
def onesSum6 (z o : C2) (ry : List C2) : List YReg → BM C2
  | [] => pure z
  | R :: Rs => g2Sel z o (ry.drop R.log) (R.base / 2 ^ R.log) >>= fun s ↦
      onesSum6 z o ry Rs >>= fun t ↦ g2Add s t

theorem hs_onesSum6 {c : Ctx} {M : Mem} {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) (ry : List C2) :
    ∀ Rs : List YReg, Hs c M (onesSum6 z o ry Rs) (fun s ↦ ev2 M s =
      (Rs.map fun R ↦ E2V.eqAtF ((ry.map (ev2 M)).drop R.log) (R.base / 2 ^ R.log)).sum)
  | [] => hs_pure (by simp [ev2_of_zero hz])
  | R :: Rs => hs_bind (hs_g2Sel hz ho _ _) fun s hs ↦ hs_bind (hs_onesSum6 hz ho ry Rs) fun t ht ↦
      hs_mono (hs_g2Add _ _) fun r hr ↦ by
        rw [ev2_add hr, hs, ht, List.map_cons, List.sum_cons, List.map_drop]

theorem getD_map_val (M : Mem) (l : List C2) (z : C2) (j : ℕ) :
    (l.getD j z).val M = (l.map (C2.val M)).getD j (z.val M) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

theorem hs_pubDot6 {c : Ctx} {M : Mem} {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) (lo : List C2)
    (hlo : lo.length = 10) (pc : ℕ → Cell) :
    Hs c M (pubDot6 z o lo pc) (fun s ↦ ev2 M s =
      ∑ j ∈ range (2 ^ 10), E2V.eqAtF (lo.map (ev2 M)) j * kG ((pc j).val M).c₀) :=
  hs_bind (hs_g2EqTab hz [o] lo) fun tab htab ↦ hs_mono (hs_g2Dot z _) fun s hs ↦ by
    have hz' : (z.re.val M).c₀ = 0 := congrArg FE2.re hz
    have htab' : tab.map (C2.val M) = eqKernelF (lo.map (C2.val M)) := by
      rw [htab]; simp only [List.map_cons, List.map_nil, ho]; rfl
    rw [ev2, hs, hz, zero_add, List.map_map, lsum_range]
    change toE2Hom _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < 2 ^ (lo.map (C2.val M)).length := by simpa [hlo] using Finset.mem_range.mp hj
    simp only [Function.comp_apply, map_mul]
    rw [getD_map_val, htab', hz, eqKernelF_getD, if_pos hj']
    simp only [toE2Hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toE2_eqAtF, List.map_map]
    congr 1
    simp only [kG, kC2, C2.val, hz']; rfl

/-- **The wiring gadget.** -/
def wire6 (Ti : TInst6) (pubC : ℕ → Cell) (v : List C2) (a : ℕ) (gate : Cell) : BM WireOutC :=
  g2Zero (ld2 a) >>= fun z ↦ g2Const 1 (ld2 a) >>= fun o ↦
  g2Mul (ld2 (a + 1)) (ld2 (a + 1)) z >>= fun γ2 ↦
  g2Mul (ld2 (a + 1)) (v.getD 1 z) (v.getD 0 z) >>= fun t1 ↦ g2Mul γ2 (v.getD 2 z) t1 >>= fun st ↦
  sc2 yVars (a + 10) st >>= fun rf ↦
  let vs := (List.range 4).map fun i ↦ ld2 (a + 304 + 2 * i)
  let rv := (List.range 4).map fun i ↦ ld2 (a + 312 + 2 * i)
  g2Add (vs.getD 2 z) (vs.getD 3 z) >>= fun sDW ↦ g2Mul (ld2 (a + 1)) (vs.getD 1 z) (vs.getD 0 z) >>= fun t2 ↦
  g2Mul γ2 sDW t2 >>= fun wg ↦ g2Sum z rv >>= fun srv ↦
  g2Sel z o (rf.1.drop 10) (pubBase Ti / 2 ^ 10) >>= fun sel ↦
  pubDot6 z o (rf.1.take 10) (fun j ↦ pubC (pubBase Ti + j)) >>= fun pd ↦ g2Mul sel pd z >>= fun pv ↦
  onesSum6 z o rf.1 (onesOf Ti) >>= fun ones ↦ g2Add pv ones >>= fun virt ↦ g2Add srv virt >>= fun zt ↦
  g2Mul wg zt z >>= fun m ↦ g2Add rf.2 m >>= fun d ↦ g2Assert d gate >>= fun _ ↦ pure ⟨rf.1, vs, rv⟩

/-- **CD-2**: `wire6` re-executes the wiring. -/
theorem wire6_har : WireHarStmt wire6 := by
  intro Ti hok hlay pubC v hv a gate c M hg
  obtain ⟨A, B, C, rfl⟩ : ∃ A B C, v = [A, B, C] := by
    match v, hv with
    | [A, B, C], _ => exact ⟨A, B, C, rfl⟩
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 _)) fun o ho ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun γ2 hγ2 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t1 ht1 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun st hst ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) gWire (by norm_num) yVars (a + 10) st)
    (hs_sc2 yVars (a + 10) st))) fun rf hrf2 ↦ ?_
  obtain ⟨hrf, hlen, -⟩ := hrf2
  have hrl : rf.1.length = yVars := by rw [hlen]; simp [sc2Ans]
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun sDW hsDW ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t2 ht2 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun wg hwg ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Sum _ _)) fun srv hsrv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Sel hz ho _ _)) fun sel hsel ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_pubDot6 hz ho _ (by simp [hrl, yVars]) _)) fun pd hpd ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun pv hpv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_onesSum6 hz ho _ _)) fun ones hones ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun virt hvirt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun zt hzt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun m hm ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun d hd ↦ ?_
  refine hsA_bind (hsA_g2Assert d gate hg) fun _ h0 ↦ hsA_pure ?_
  show Runs M (layItems wireItems a) _ _
  set γ := ev2 M (ld2 (a + 1))
  have hst' : ev2 M st = wBatchE γ ([A, B, C].map (ev2 M)) := by
    rw [ev2_mul hst, ev2_mul ht1, ev2_mul hγ2, ev2_of_zero hz]
    simp only [wBatchE, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    ring
  have hvirt' : ev2 M virt = virtE Ti (fun y ↦ ((pubC y).val M).c₀) (rf.1.map (ev2 M)) := by
    rw [virt_eq hok hlay _ _ (by simp [hrl]), ev2_add hvirt, ev2_mul hpv, ev2_of_zero hz, add_zero, hsel,
      hpd, hones, ← List.map_drop, ← List.map_take]
  have hfin : ev2 M rf.2 = wGE γ (((List.range 4).map fun i ↦ ld2 (a + 304 + 2 * i)).map (ev2 M)) *
      (sumF (((List.range 4).map fun i ↦ ld2 (a + 312 + 2 * i)).map (ev2 M)) +
        virtE Ti (fun y ↦ ((pubC y).val M).c₀) (rf.1.map (ev2 M))) := by
    rw [ev2_eq_of_add (hd.symm.trans h0), ev2_mul hm, ev2_of_zero hz, add_zero, ev2_add hzt, hvirt',
      ev2_mul hwg, ev2_mul ht2, ev2_add hsDW, ev2_mul hγ2, ev2_of_zero hz]
    congr 1
    · rw [show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [wGE, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      ring
    · congr 1
      simp only [ev2, hsrv, hz, zero_add, sumF, toE2_sum, List.map_map]
      rw [List.sum_eq_foldl]; rfl
  have hl : layItems wireItems a = layItems [.G gGamma] a ++
      (layItems (rep yVars (rnd 2 gWire)) (a + 10) ++
        ((List.range 4).map (fun i ↦ LEv.e (a + 304 + 2 * i)) ++
          ((List.range 4).map (fun i ↦ LEv.e (a + 312 + 2 * i)) ++ []))) := by
    rw [wireItems, layItems_append, layItems_append, layEnd_append, layEnd_repR2]; rfl
  unfold wireProgE
  refine runs_bind' hl (l₁ := [_, _]) (runs_e2Sample M (by norm_num) a) fun g hg' ↦ ?_
  subst hg'
  rw [← hst']
  refine runs_bind' rfl hrf fun res hres ↦ ?_
  refine runs_bind' rfl (runs_e2Reads M 4 (a + 304)) fun vs hvs ↦ ?_
  refine runs_bind' (l₂ := []) rfl (runs_e2Reads M 4 (a + 312)) fun rv hrv ↦ ?_
  refine runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨hres.1, ?_, ?_⟩
  · rw [hres.1, hres.2, hvs, hrv, hfin]; rfl
  · rw [hvs, scal, List.map_map]; rfl
  · rw [hrv, scal, List.map_map]; rfl

end Lvm6.QD

end ScopeLvm6QDWire

section ScopeLvm6QKLink
-- New for lvm6 (WP CB). CB-3: the node circuit re-executes the child's sponge link (season 1's
-- `ksLinkProgE2`) on the v6 stream. Season 1's gadget `ksLinkG2` with a third continuation interval
-- (the second WOTS key leaf, `σ_leaf`'s walk): versioned statement `LinkHarStmt2` over `rowsBK2`.


/-!
# The sponge link (CB-3, generator and HAR)

* **`rowsBK2 B K₁ K₂`**: the continuation rows `[1, B) ∪ [K₁+1, K₁+32) ∪ [K₂+1, K₂+32)` (the trace
  blocks, `σ′`'s key leaf, `σ_leaf`'s key leaf; CB's row map: `K₁ = split + 399`, `K₂ = split + 864`).
  **`LinkHarStmt2`** is `LinkHarStmt` over these rows (versioned: season 1's `rowsBK` has two intervals).
* **`ksLinkG6`**: `ksLinkG2` from the lanes of `layItems (linkItems hk) a` (first answer `a + 1`; season 1's
  spacing is FORMAT6's) with `Sc = pre(B−1) + pre(K₁+31) + pre(K₁) + pre(K₂+31) + pre(K₂)`.
* **`linkHar`**: `LinkHarStmt2 ksLinkG6`.
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)
open Finset

/-- The continuation rows of the v6 sponge block (three intervals). -/
def rowsBK2 (B K₁ K₂ : ℕ) : List ℕ := rowsBK B K₁ ++ (List.range 31).map (K₂ + 1 + ·)

/-- **CB-3, versioned** (statement): `G hk xl B K₁ K₂ a gate` re-executes `ksLinkProgE2` over `rowsBK2`. -/
def LinkHarStmt2 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Cell → BM LinkOutC) : Prop :=
  ∀ (hk xl B K₁ K₂ : ℕ), B - 1 < 2 ^ hk → K₁ + 31 < 2 ^ hk → K₂ + 31 < 2 ^ hk → ∀ (a : ℕ) (gate : Cell),
    Har gate (G hk xl B K₁ K₂ a gate) (ksLinkProgE2 hk xl (rowsBK2 B K₁ K₂)) (layItems (linkItems hk) a)
      LinkRep

section Gen

variable {F : Type} [Field F] [CharP F 2]

theorem contShiftF_pre2 (B K₁ K₂ : ℕ) (rho rho' : List F) :
    contShiftF (rowsBK2 B K₁ K₂) rho rho' = contShiftF (rowsBK B K₁) rho rho' +
      preSumF rho rho' (K₂ + 31) + preSumF rho rho' K₂ := by
  have h2 : preSumF rho rho' (K₂ + 31) = preSumF rho rho' K₂ +
      ∑ i ∈ range 31, (eqAtF rho (K₂ + 1 + i) * eqAtF rho' (K₂ + 1 + i - 1)) := by
    unfold preSumF
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [show K₂ + 1 + k - 1 = K₂ + k by omega, show K₂ + k + 1 = K₂ + 1 + k by omega]; ring
  rw [contShiftF, sumF_eq_sum, rowsBK2, List.map_append, List.sum_append, ← sumF_eq_sum, ← contShiftF,
    List.map_map, lsum_range, h2]
  simp only [Function.comp_apply]
  linear_combination (-preSumF rho rho' K₂) * CharTwo.two_eq_zero (R := F)

end Gen

/-! ## `toE2` through the verifier's forms -/

theorem toE2_foldl_add : ∀ (l : List FE2) (s : FE2),
    FE2.toE2 (l.foldl (· + ·) s) = (l.map FE2.toE2).foldl (· + ·) (FE2.toE2 s)
  | [], _ => rfl
  | x :: l, s => by simp only [List.foldl_cons, List.map_cons, toE2_foldl_add l, FE2.toE2_add]

theorem toE2_foldl_mul : ∀ (l : List FE2) (s : FE2),
    FE2.toE2 (l.foldl (· * ·) s) = (l.map FE2.toE2).foldl (· * ·) (FE2.toE2 s)
  | [], _ => rfl
  | x :: l, s => by simp only [List.foldl_cons, List.map_cons, toE2_foldl_mul l, FE2.fe2_mul_eq]

theorem toE2_eqAtF : ∀ (l : List FE2) (w : ℕ), FE2.toE2 (eqAtF l w) = eqAtF (l.map FE2.toE2) w
  | [], _ => FE2.toE2_one
  | r :: rs, w => by
    simp only [E2V.eqAtF, List.map_cons, FE2.fe2_mul_eq, toE2_eqAtF rs]
    by_cases h : w % 2 = 1 <;> simp [h, FE2.toE2_add, FE2.toE2_one]

theorem toE2_contShiftF (rows : List ℕ) (a b : List FE2) :
    FE2.toE2 (contShiftF rows a b) = contShiftF rows (a.map FE2.toE2) (b.map FE2.toE2) := by
  simp only [contShiftF, sumF, toE2_foldl_add, FE2.toE2_zero, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp [FE2.fe2_mul_eq, toE2_eqAtF]

theorem map_toE2_zipWith : ∀ (a b : List FE2),
    (List.zipWith (fun x z ↦ 1 + x + z) a b).map FE2.toE2 =
      List.zipWith (fun x z ↦ 1 + x + z) (a.map FE2.toE2) (b.map FE2.toE2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: a, z :: b => by simp [map_toE2_zipWith a b, FE2.toE2_add, FE2.toE2_one]

theorem toE2_eqEvalF (a b : List FE2) :
    FE2.toE2 (eqEvalF a b) = eqEvalF (a.map FE2.toE2) (b.map FE2.toE2) := by
  simp only [eqEvalF, toE2_foldl_mul, map_toE2_zipWith, FE2.toE2_one]

theorem toE2_selXF (xl : ℕ) (pt : List FE2) :
    FE2.toE2 (selXF xl pt) = selXF xl (pt.map FE2.toE2) := by
  simp only [selXF, prodF, toE2_foldl_mul, FE2.toE2_one, List.map_drop]

/-! ## Layouts -/

theorem layEnd_repG (g : ℕ) : ∀ (n a : ℕ), layEnd (rep n [.G g]) a = a + 10 * n
  | 0, a => rfl
  | n + 1, a => by
    rw [show rep (n + 1) [V.Item.G g] = [V.Item.G g] ++ rep n [V.Item.G g] from rfl, layEnd_append,
      layEnd_repG g n]
    simp only [layEnd]; ring

theorem layEnd_repR (g : ℕ) : ∀ (n a : ℕ), layEnd (rep n (rnd 2 g)) a = a + 14 * n
  | 0, a => rfl
  | n + 1, a => by
    rw [rep_succ, layEnd_append, layEnd_repR g n]
    simp only [rnd, layEnd]; ring

/-! ## The gadget -/

/-- **The sponge link gadget** (season 1's `ksLinkG2` from lane `a`, three intervals). -/
def ksLinkG6 (hk xl B K₁ K₂ a : ℕ) (gate : Cell) : BM LinkOutC :=
  let qa := a + 1
  let kchal := (List.range (hk + 5)).map fun i ↦ ld2 (qa + 10 * i)
  let rho := kchal.take hk
  let vals := (List.range 4).map fun k ↦ ld2 (ksLinkQV hk qa + 2 * k)
  g2Zero (ld2 qa) >>= fun z ↦ g2One z >>= fun one ↦
  sc2 hk (ksLinkQ1 hk qa) z >>= fun sh ↦
  g2PreRec z rho sh.1 (B - 1) (z, z, one) >>= fun p1 ↦
  g2PreRec z rho sh.1 (K₁ + 31) (z, z, one) >>= fun p2 ↦
  g2PreRec z rho sh.1 K₁ (z, z, one) >>= fun p3 ↦
  g2PreRec z rho sh.1 (K₂ + 31) (z, z, one) >>= fun p4 ↦
  g2PreRec z rho sh.1 K₂ (z, z, one) >>= fun p5 ↦
  g2Add p1.1 p2.1 >>= fun s12 ↦ g2Add s12 p3.1 >>= fun s3 ↦ g2Add s3 p4.1 >>= fun s4 ↦
  g2Add s4 p5.1 >>= fun cs ↦
  g2EqEval z one rho sh.1 >>= fun ee ↦
  g2Prod z one (sh.1.drop xl) >>= fun sel ↦
  g2Add (vals.getD 1 default) (vals.getD 2 default) >>= fun im ↦
  g2Mul sel (vals.getD 3 default) im >>= fun inner ↦
  g2Mul ee inner z >>= fun t1 ↦
  g2Mul cs (vals.getD 0 default) t1 >>= fun rhs ↦
  g2Add sh.2 rhs >>= fun e ↦
  g2Assert e gate >>= fun _ ↦
  pure ⟨kchal, sh.1, sh.2, vals⟩

variable {c : Ctx} {M : Mem}

theorem hs_and' {α : Type} {m : BM α} {P Q : α → Prop} (hP : Hs c M m P) (hQ : Hs c M m Q) :
    Hs c M m fun a ↦ P a ∧ Q a := fun p h ↦ ⟨hP p h, hQ p h⟩

/-- **CB-3: the link gadget re-executes the sponge link.** -/
theorem linkHar : LinkHarStmt2 ksLinkG6 := by
  intro hk xl B K₁ K₂ hB hK₁ hK₂ a gate c M hg
  unfold ksLinkG6
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one ho ↦ ?_
  rw [hz, add_zero] at ho
  refine hsA_bind (hsA_of_hs (hs_and' (sc2_runs (c := c) gC2 (by norm_num) hk (ksLinkQ1 hk (a + 1)) z)
    (hs_sc2 hk (ksLinkQ1 hk (a + 1)) z))) fun sh hsh ↦ ?_
  obtain ⟨hrun, hs1, hs2⟩ := hsh
  have hlr : ((((List.range (hk + 5)).map fun i ↦ ld2 (a + 1 + 10 * i)).take hk).map (C2.val M)).length
      = hk := by simp
  have hl' : (sh.1.map (C2.val M)).length = hk := by rw [hs1]; simp [sc2Ans]
  refine hsA_bind (hsA_of_hs (hs_g2PreRec hz ho _ _ (B - 1))) fun p1 hp1 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2PreRec hz ho _ _ (K₁ + 31))) fun p2 hp2 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2PreRec hz ho _ _ K₁)) fun p3 hp3 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2PreRec hz ho _ _ (K₂ + 31))) fun p4 hp4 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2PreRec hz ho _ _ K₂)) fun p5 hp5 ↦ ?_
  rw [preCFF_eq _ _ _ (by rw [hlr, hl']) (by rw [hlr]; exact hB)] at hp1
  rw [preCFF_eq _ _ _ (by rw [hlr, hl']) (by rw [hlr]; exact hK₁)] at hp2
  rw [preCFF_eq _ _ _ (by rw [hlr, hl']) (by rw [hlr]; omega)] at hp3
  rw [preCFF_eq _ _ _ (by rw [hlr, hl']) (by rw [hlr]; exact hK₂)] at hp4
  rw [preCFF_eq _ _ _ (by rw [hlr, hl']) (by rw [hlr]; omega)] at hp5
  simp only [Prod.mk.injEq] at hp1 hp2 hp3 hp4 hp5
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun s12 h12 ↦ hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun s3 h3 ↦
    hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun s4 h4 ↦ hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun cs hcs ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2EqEval hz one _ _ (by simp [hs1, sc2Ans]))) fun ee hee ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Prod hz one _)) fun sel hsel ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun im him ↦ hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun inner hin ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t1 ht1 ↦ hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun rhs hrhs ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e he ↦ hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦
    hsA_pure ?_
  -- the check in `FE2`
  set rho := ((List.range (hk + 5)).map fun i ↦ ld2 (a + 1 + 10 * i)).take hk with hrho
  set vals := (List.range 4).map fun k ↦ ld2 (ksLinkQV hk (a + 1) + 2 * k) with hvals
  have hfin : sh.2.val M = contShiftF (rowsBK2 B K₁ K₂) (rho.map (C2.val M)) (sh.1.map (C2.val M)) *
      (vals.getD 0 default).val M + eqEvalF (rho.map (C2.val M)) (sh.1.map (C2.val M)) *
        ((vals.getD 1 default).val M + (vals.getD 2 default).val M +
          selXF xl (sh.1.map (C2.val M)) * (vals.getD 3 default).val M) := by
    have hE' : sh.2.val M = rhs.val M := by
      rw [he] at hE
      linear_combination hE - (rhs.val M) * CharTwo.two_eq_zero (R := FE2)
    have hsel' : sel.val M = selXF xl (sh.1.map (C2.val M)) := by
      rw [hsel, ho, one_mul, selXF, prodF_eq, List.map_drop]
    rw [hE', hrhs, ht1, hin, him, hsel', hee, ho, one_mul, hz, add_zero, hcs, h4, h3, h12,
      contShiftF_pre2, contShiftF_pre, ← hp1.1, ← hp2.1, ← hp3.1, ← hp4.1, ← hp5.1]
    ring
  -- the run
  intro hpw evs hev
  have hlay : layItems (linkItems hk) a = layItems (rep (hk + 5) [.G 1]) a ++
      (layItems (rep hk (rnd 2 2)) (ksLinkQ1 hk (a + 1)) ++ layItems [.E 4] (ksLinkQV hk (a + 1))) := by
    rw [linkItems, layItems_append, layItems_append, layEnd_append, layEnd_repG, layEnd_repR]
    simp only [List.append_assoc, ksLinkQ1, ksLinkQV, roundLanes2]
    congr 2 <;> ring_nf
  rw [hlay] at hpw hev
  have hz2 : ev2 M z = 0 := by simp [ev2, hz]
  rw [hz2] at hrun
  refine runs_bind (runs_e2Samples M (by norm_num) (hk + 5) a) (fun kc hkc ↦ runs_bind hrun
    fun ks hks ↦ runs_bind (runs_e2Reads' M 4 _) fun vs hvs ↦
      runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ?_) hpw evs hev
  · rw [hkc, hks.1, hks.2, hvs]
    have hfin' := congrArg FE2.toE2 hfin
    simp only [FE2.toE2_add, FE2.fe2_mul_eq, toE2_contShiftF, toE2_eqEvalF, toE2_selXF,
      List.map_map] at hfin'
    have hk' : (gdraws M a (hk + 5)).take hk = rho.map (ev2 M) := by
      simp [gdraws, hrho, List.map_take, List.map_map]; rfl
    rw [hk']
    convert hfin' using 3 <;> first | rfl | exact Or.inl rfl |
      simp [scal, hvals, ev2, Function.comp_def, List.getD_eq_getElem?_getD]
  · exact ⟨by rw [hkc]; simp [gdraws, List.map_map], hks.1.symm, hks.2.symm,
      by rw [hvs]; simp [scal, hvals, List.map_map]⟩

end Lvm6.QK

end ScopeLvm6QKLink
