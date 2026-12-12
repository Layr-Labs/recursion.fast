-- New for H6 (L2, shape B = the pure-node final proof): the extractor's output stage for shape B. Both children of
-- step 16's proof are signed `P17` SNARKs whose stream windows sit in the decoded stack's slots 14 (`STREAM A`, the
-- previous step's node proof) and 15 (`STREAM B`, the fresh leaf-mode proof of `L_16`). Each window has `P17`'s
-- stream format (FORMAT6 v2 §T: the trace's lanes from the slot's base, `σ` at `+2^17`), so each child is read with
-- `P17`'s `leftOf6 lensD leafLsD`. No leaf data is output.
import Lvm6XFront

/-!
# The node witness of shape B

* **`tBA`, `sBA`, `tBB`, `sBB`**: the two windows' bases in the decoded stack (`colB6 + 15·2^18`, `+ 2^17`;
  `colB6 + 24·2^18`; l34: child B's `σ` at `colB6 + 31·2^17 + 2^16`, the upper half of lane 31, the copy-bit swap).
* **`sigB k`**: the `σ` base of the child in slot `k` (`k·2^18 + 2^17`, and `31·2^17 + 2^16` for slot 24).
* **`childB q k`** `= leftOf6 lensD leafLsD (stW q) (k·2^18) (sigB k)`: the signed child in slot `k`.
* **`witOfB x q`** `= .node x.c' (leafStmt x.h x.n) (childB q 14) (childB q 15)`: the shape-B witness of a stack.
* **`childFitsB`**, **`fits_witOfB`**: every such witness fits the output format.
* **`nodeOutIRB`** `= 1 ; c' ; leafStmt h n ; leftOutIR leftSegD tBA sBA ; leftOutIR leftSegD tBB sBB`;
  **`nodeOutIRB_sem`**, `wf`, `noLoopT`, **`cost_nodeOutIRB` = 9,039,532**, **`outs_nodeOutIRB ≤ 199,762`** (P17S (C4″) children, H7),
  **`sizeIR_nodeOutIRB` = 43,020**.
* **`HeapHoldsB M q`** (slots 0–15 from `colB6`), **`out_witOfB`**: on such a heap the output is `witOfB x q`.
* **`witWords_witOfB_length`**: the witness takes `9 + 2·(the P17 child's words)` output words (well within
  `outCap`).
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X
open Lvm6.X

/-! ## The layout -/

/-- `STREAM A`'s base: slot 15 of the decoded stack. -/ def tBA : ℕ := 71041024
/-- Child A's `σ` base (`tBA + 2^17`). -/ def sBA : ℕ := 71172096
/-- `STREAM B`'s base: slot 24 of the decoded stack. -/ def tBB : ℕ := 73400320
/-- Child B's `σ` base (l34: the upper half of lane 31, `colB6 + 31·2^17 + 2^16`). -/ def sBB : ℕ := 71237632

theorem tBA_eq : tBA = colB6 + 15 * stride6 := rfl
theorem sBA_eq : sBA = tBA + 2 ^ 17 := rfl
theorem tBB_eq : tBB = colB6 + 24 * stride6 := rfl
theorem sBB_eq : sBB = colB6 + (31 * 2 ^ 17 + 2 ^ 16) := rfl

/-! ## The witness of a stack -/

/-- The `σ` base of the child in slot `k`: `+2^17` in its own slot, except (l34, the copy-bit swap) slot 24's, which
shares lane 31 with slot 15's (`31·2^17 + 2^16`). -/
def sigB (k : ℕ) : ℕ := if k = 24 then 31 * 2 ^ 17 + 2 ^ 16 else k * stride6 + 2 ^ 17

/-- **The signed child in slot `k`** of a stack: the proof its stream's trace spells, the trace, `σ` at `sigB k`. -/
def childB (q : Stack) (k : ℕ) : Signed :=
  leftOf6 lensD leafLsD (stW q) (k * stride6) (sigB k)

/-- **The shape-B witness of a stack**: the node of the header's child statement `c'` (child A, slot 15) and the leaf
statement `leafStmt h n` (child B, slot 24). -/
def witOfB (x : Hdr) (q : Stack) : Wit :=
  .node x.c' (leafStmt x.h x.n.toNat) (childB q 15) (childB q 24)

/-- **Every window's child fits the output format** (`childFits6`'s proof at any window). -/
theorem leftOf6_fits (W : ℕ → Word) (tB sB : ℕ) : (leftOf6 lensD leafLsD W tB sB).Fits := by
  unfold leftOf6 Signed.Fits
  refine ⟨?_, ?_, ?_, (W _).isLt, by simp [sigOf], by simp [sigOf]⟩
  · show (reassemble6 leafLsD (readTrace6 lensD fun u => W (tB + u))).data.size < 2 ^ 64
    rw [← Array.length_toList, reassemble6_words _ leafLsD lensD (fun l h => (lensOK l h).1),
      wordsBytes_length, segOut_length, pLen]
    norm_num
  · simp only [readTrace6, List.length_cons, List.length_map, length_walk, length_lensD]
    norm_num
  · intro e he
    simp only [readTrace6, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · simp only [q0Ent, bArr_size, List.length_drop, wordBytes, enc64_length]
      norm_num
    · have := (lensOK _ (walk_snd_mem _ _ x hx)).2
      simp only [entAt, bArr_size, wordsBytes_length, length_wsAt]
      omega

theorem childFitsB (q : Stack) (k : ℕ) : (childB q k).Fits := leftOf6_fits _ _ _

/-- **The shape-B witness fits the output format.** -/
theorem fits_witOfB (x : Hdr) (q : Stack) : (witOfB x q).Fits := ⟨childFitsB q 15, childFitsB q 24⟩

/-! ## The program -/

/-- **The shape-B node witness's output**: the tag `1`, `c'` (tape words 12–15), `leafStmt h n` (`h` at 8–11, `n`
at 7), child A from `STREAM A`, child B from `STREAM B`. -/
def nodeOutIRB : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4) (.seq (leafStmtIR 8 7)
    (.seq (leftOutIR leftSegD tBA sBA) (leftOutIR leftSegD tBB sBB))))

theorem wf_nodeOutIRB : WF nodeOutIRB :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIR _ _, wf_leftOutIR _ _ _ (by rw [depth_left]; omega),
    wf_leftOutIR _ _ _ (by rw [depth_left]; omega)⟩

theorem noLoopT_nodeOutIRB : NoLoopT nodeOutIRB :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIR _ _, noLoopT_leftOutIR _ _ _,
    noLoopT_leftOutIR _ _ _⟩

/-- **The exact cost.** -/
theorem cost_nodeOutIRB (t : ℕ) : cost nodeOutIRB t = 9067352 := by
  simp only [nodeOutIRB, cost, emit6IR, tcp6IR, tcp6Body, blkSteps, List.length_cons, List.length_nil,
    cost_leafStmtIR, cost_leftOutIR leftSegD _ _ t okX_left, segCost_left,
    toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  norm_num

theorem outs_nodeOutIRB (t : ℕ) : outs nodeOutIRB t ≤ 200326 := by
  have h1 := outs_leftOutIR_le leftSegD tBA sBA t
  have h2 := outs_leftOutIR_le leftSegD tBB sBB t
  rw [segOuts_left] at h1 h2
  simp only [nodeOutIRB, outs, emit6IR, tcp6IR, tcp6Body, outs_leafStmtIR,
    toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  omega

theorem sizeIR_nodeOutIRB : sizeIR nodeOutIRB = 43020 := by
  simp only [nodeOutIRB, sizeIR, emit6IR, tcp6IR, tcp6Body, blkSteps, List.length_cons, List.length_nil,
    sizeIR_leafStmtIR, sizeIR_leftOutIR, segSize_left]
  norm_num

set_option maxRecDepth 8000 in
/-- **`nodeOutIRB_sem`**: on a tape with `n` at word 7, `h` at words 8–11 and `c'` at words 12–15, the program appends
the node witness's words (both children read off the heap's windows) and writes registers only. -/
theorem nodeOutIRB_sem (I : Array Word) (s : St) (hM : Inv s.M) (c' h : Digest) (n : ℕ)
    (hc : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2 ^ 64) :
    (semXIR I nodeOutIRB s).o.toList = s.o.toList ++ witWords (.node c' (leafStmt h n)
      (leftOf6 lensD leafLsD (rd s.M) tBA sBA) (leftOf6 lensD leafLsD (rd s.M) tBB sBB)) ∧
    (∀ x, regs ≤ x → rd (semXIR I nodeOutIRB s).M x = rd s.M x) ∧ Inv (semXIR I nodeOutIRB s).M := by
  have hX := okX_left
  have hD : depthSeg leftSegD ≤ 9 := by rw [depth_left]; omega
  have hlo := lensOK
  have hla : 6 + lanesOf lensD ≤ 2 ^ 18 := by rw [lanesD]; norm_num
  simp only [nodeOutIRB, semXIR_seq]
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
  -- child A
  obtain ⟨e4, g4, i4⟩ := leftOutIR_sem I s3 i3 (lens := lensD) (leafLs := leafLsD) (tB := tBA) (sB := sBA) hX hD
    segOut_leftSegD hlo (by simp only [regs, tBA]; omega) (by simp only [tBA]; omega)
    (by simp only [regs, sBA]; omega) (by simp only [sBA]; norm_num)
  generalize semXIR I (leftOutIR leftSegD tBA sBA) s3 = s4 at e4 i4 g4
  -- child B
  obtain ⟨e5, g5, i5⟩ := leftOutIR_sem I s4 i4 (lens := lensD) (leafLs := leafLsD) (tB := tBB) (sB := sBB) hX hD
    segOut_leftSegD hlo (by simp only [regs, tBB]; omega) (by simp only [tBB]; omega)
    (by simp only [regs, sBB]; omega) (by simp only [sBB]; norm_num)
  have G3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx =>
    (g3 x hx).trans ((g2 x hx).trans (g1 x hx))
  have G4 : ∀ x, regs ≤ x → rd s4.M x = rd s.M x := fun x hx => (g4 x hx).trans (G3 x hx)
  refine ⟨?_, fun x hx => (g5 x hx).trans (G4 x hx), i5⟩
  have hA : leftOf6 lensD leafLsD (rd s3.M) tBA sBA = leftOf6 lensD leafLsD (rd s.M) tBA sBA :=
    leftOf6_congr (fun u _ => G3 (tBA + u) (by simp only [regs, tBA]; omega))
      (fun j _ => G3 (sBA + j) (by simp only [regs, sBA]; omega))
  have hB : leftOf6 lensD leafLsD (rd s4.M) tBB sBB = leftOf6 lensD leafLsD (rd s.M) tBB sBB :=
    leftOf6_congr (fun u _ => G4 (tBB + u) (by simp only [regs, tBB]; omega))
      (fun j _ => G4 (sBB + j) (by simp only [regs, sBB]; omega))
  rw [e5, e4, e3, e2, e1, hc]
  simp only [hA, hB, witWords, List.append_assoc, List.cons_append, List.nil_append]

/-! ## From the heap to the witness -/

/-- **The heap holds the stack `q`'s slots 0–24** from `colB6` (the two windows are slots 15 and 24). -/
def HeapHoldsB (M : Mem) (q : Stack) : Prop := ∀ w < 25 * stride6, rd M (colB6 + w) = stW q w

/-- **The output's witness is the stack's**: on a heap holding `q`'s slots 0–24, the node witness of
`nodeOutIRB_sem` for the header `x` is `witOfB x q`. -/
theorem out_witOfB {M : Mem} {q : Stack} (hH : HeapHoldsB M q) (x : Hdr) :
    (Wit.node x.c' (leafStmt x.h x.n.toNat) (leftOf6 lensD leafLsD (rd M) tBA sBA)
      (leftOf6 lensD leafLsD (rd M) tBB sBB)) = witOfB x q := by
  have hw : lanesOf lensD = 68532 := by have := lanesD; omega
  have hl : ∀ k, k < 25 → ∀ tB sB, tB = colB6 + k * stride6 → sB = colB6 + sigB k →
      leftOf6 lensD leafLsD (rd M) tB sB = childB q k := by
    intro k hk tB sB htB hsB
    subst htB hsB
    unfold childB
    refine leftOf6_congr (fun u hu => ?_) (fun j hj => ?_)
    · rw [hw] at hu
      rw [show colB6 + k * stride6 + u = colB6 + (k * stride6 + u) by ring,
        hH _ (by simp only [stride6] at *; omega)]
    · have hs : sigB k + j < 25 * stride6 := by
        unfold sigB; split_ifs <;> simp only [stride6] at * <;> omega
      rw [show colB6 + sigB k + j = colB6 + (sigB k + j) by ring, hH _ hs]
  rw [witOfB, hl 15 (by norm_num) tBA sBA rfl rfl, hl 24 (by norm_num) tBB sBB rfl rfl]

/-- The shape-B witness's words (`decodeWit` reads it back). -/
theorem decodeWit_witOfB (x : Hdr) (q : Stack) : decodeWit (witWords (witOfB x q)) = some (witOfB x q) :=
  decodeWit_witWords _ (fits_witOfB x q)

end Lvm6.XB
