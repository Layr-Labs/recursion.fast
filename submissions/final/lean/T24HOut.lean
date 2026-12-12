/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the shape-B branch of
  the T24 union extractor (PR #78's `XB.nodeOutIRB`, `XB.decBOf`, `CompactB.decOkBC_main`, `sizeIR_decBC` and
  `extEqBC_tape` with the T24 children).

  * `leftSegB24`: the compressed T24 left-child output segment (the block table of G3-C's `G3R24NodeOut.leftBlocks24`;
    `lens24_blocksB` and the static facts reuse the child proofs by definitional equality).
  * **`nodeOutIRB24`** (tag, `c'`, `leafStmt h n`, child A at slot 15, child B at slot 24 with the T24 plan),
    `nodeOutIRB24_sem`, `wf`, `noLoopT`, cost/outs/size; **`out_witOfB24`**, `fits_witOfB24`, `decodeWit_witOfB24`.
  * `decBOf24`, **`decOkBC24`** (`DecOkBC` of the T24 shape-B decoder with PR #78's compact front and descent),
    `sizeIR_decB24`.
  * `parse_parse`: a parse's registers are overwritten by the next parse, so the T24 dispatch (child size `pzC` first)
    reaches PR #78's `preOutBC` state; **`extEqBC_tape24`**: on PR #78's `descendsBC` facts the T24 union's shape-B
    branch outputs `witOfB24 x q`, for any child branch `D` at any child size `pzC ≠ pzBC` (G3-C's
    `extIRWithChild24 tail` is `extIRU24G pz24 dec24 …` by definition).

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24HNode
import T24BChild
import Lvm6UnionBExt
import G3C24Out

set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1000000

namespace Lvm6.XB.T24H

open RecursionFast Lvm Lvm.X Lvm.Nb Lvm.T Lvm.FS
open RecursionFast.WitnessSending (decode)
open Lvm6.X

def leftBlocksB24 : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(1, 4128), (1, 40)]),
  (23, [(1, 32)]),
  (1, [(1, 88)]),
  (16, [(1, 32)]),
  (1, [(1, 168), (1, 376)]),
  (4, [(1, 32)]),
  (24, [(1, 792), (14, 72), (12, 88)]),
  (11, [(1, 72)]),
  (1, [(1, 1064)]),
  (12, [(1, 40)]),
  (1, [(1, 440)]),
  (5, [(1, 32)]),
  (1, [(1, 808)]),
  (11, [(10, 72), (12, 88), (1, 792)]),
  (10, [(1, 72)]),
  (12, [(1, 88)]),
  (6, [(1, 72)]),
  (1, [(1, 88)]),
  (9, [(1, 72)]),
  (1, [(1, 1064)]),
  (17, [(1, 40)]),
  (13, [(1, 72)]),
  (1, [(1, 104)]),
  (19, [(1, 40)]),
  (20, [(1, 72)]),
  (1, [(1, 88)]),
  (21, [(1, 72)]),
  (1, [(1, 200)]),
  (17, [(1, 72)]),
  (1, [(1, 56), (1, 40), (1, 744), (1, 40)]),
  (4, [(1, 32)]),
  (1, [(1, 72), (1, 232), (1, 32), (1, 40), (2, 104), (1, 232), (1, 32), (1, 40)]),
  (4, [(1, 104)]),
  (1, [(1, 232), (1, 32), (1, 40)]),
  (6, [(1, 104)]),
  (1, [(1, 232), (1, 32), (1, 40)]),
  (8, [(1, 104)]),
  (1, [(1, 232), (1, 32), (1, 40)]),
  (10, [(1, 104)]),
  (1, [(1, 232), (2, 32), (1, 40)]),
  (32, [(1, 32)]),
  (6, [(1, 104), (1, 32)]),
  (1, [(1, 2176), (1, 40)]),
  (17, [(1, 32)]),
  (1, [(1, 56)]),
  (20, [(1, 32)]),
  (117, [(1, 144), (13, 64)]),
  (4, [(1, 104), (1, 32)]),
  (1, [(1, 2144), (1, 40)]),
  (13, [(1, 32)]),
  (1, [(1, 56)]),
  (8, [(1, 32)]),
  (56, [(1, 256), (12, 64)]),
  (4, [(1, 104), (1, 32)]),
  (1, [(1, 2144), (1, 40)]),
  (9, [(1, 32)]),
  (1, [(1, 56)]),
  (4, [(1, 32)]),
  (28, [(1, 256), (12, 64)]),
  (4, [(1, 104), (1, 32)]),
  (1, [(1, 2144), (1, 40)]),
  (5, [(1, 32)]),
  (1, [(1, 56)]),
  (4, [(1, 32)]),
  (28, [(1, 256), (9, 64)]),
  (4, [(1, 104), (1, 32)]),
  (1, [(1, 168), (2, 32)]),
  (29, [(1, 256), (6, 64)]),
  (1, [(2, 72)])
]

def seedLengthB24 : ℕ := 856

theorem lens24_blocksB : Cert.lens24 = seedLengthB24 :: blkLens leftBlocksB24 := by
  exact Lvm6.X.lens24_blocks

def leftSegB24 : Seg := leftSegB Cert.leafLs24 seedLengthB24 leftBlocksB24

theorem segOut_leftSegB24 (W : ℕ → Word) :
    segOut W false 0 leftSegB24 = segOut W false 0 (leftSeg Cert.leafLs24 Cert.lens24) := by
  rw [leftSegB24, segOut_leftSegB, ← lens24_blocksB]

theorem leftSegB24_facts : okX leftSegB24 = true ∧ depthSeg leftSegB24 ≤ 9 ∧
    Cert.lens24.all (fun n ↦ decide (n % 8 = 0 ∧ n < 2 ^ 32)) = true := by
  exact Lvm6.X.leftSeg24_facts

theorem leftSegB24_nums : segCost leftSegB24 = 4586247 ∧ segOuts leftSegB24 = 101260 ∧
    segSize leftSegB24 = 15771 := by
  decide +kernel

theorem outputLensB24 : Cert.lens24.length < 2 ^ 32 ∧
    segLen false (pSeg6 Cert.leafLs24 Cert.lens24) < 2 ^ 32 := by
  exact Lvm6.X.outputLens24

attribute [local irreducible] Cert.lens24 leftSegB24

theorem lens24_ok : ∀ len ∈ Cert.lens24, len % 8 = 0 ∧ len < 2 ^ 32 :=
  fun len hl ↦ of_decide_eq_true (List.all_eq_true.mp leftSegB24_facts.2.2 len hl)

theorem lanes24_le : 6 + lanesOf Cert.lens24 ≤ 2 ^ 18 := by
  exact Cert.laneLimit24

/-! ## The T24 children fit the output format -/

theorem childFitsB24 (q : Stack) (k : ℕ) : (NodeB.R11F.childB24 q k).Fits := by
  unfold NodeB.R11F.childB24 leftOf6 Signed.Fits
  refine ⟨?_, ?_, ?_, (stW q _).isLt, by simp [sigOf], by simp [sigOf]⟩
  · show (reassemble6 Cert.leafLs24 (readTrace6 Cert.lens24 fun u => stW q (k * stride6 + u))).data.size < 2 ^ 64
    rw [← Array.length_toList, reassemble6_words _ _ _ Cert.lens24_aligned, wordsBytes_length, segOut_length]
    have := outputLensB24.2
    omega
  · simp only [readTrace6, List.length_cons, List.length_map, length_walk]
    have := outputLensB24.1
    omega
  · intro e he
    simp only [readTrace6, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · simp only [q0Ent, bArr_size, List.length_drop, wordBytes, enc64_length]
      norm_num
    · have hl := List.all_eq_true.mp leftSegB24_facts.2.2 _ (walk_snd_mem _ _ x hx)
      simp only [decide_eq_true_eq] at hl
      simp only [entAt, bArr_size, wordsBytes_length, length_wsAt]
      omega

theorem fits_witOfB24 (x : Hdr) (q : Stack) : (NodeB.R11F.witOfB24 x q).Fits :=
  ⟨childFitsB24 q 15, childFitsB24 q 24⟩

theorem decodeWit_witOfB24 (x : Hdr) (q : Stack) :
    decodeWit (witWords (NodeB.R11F.witOfB24 x q)) = some (NodeB.R11F.witOfB24 x q) :=
  decodeWit_witWords _ (fits_witOfB24 x q)

/-! ## The output stage -/

/-- **The T24 shape-B node witness's output**: the tag `1`, `c'` (tape words 12–15), `leafStmt h n` (`h` at 8–11, `n`
at 7), child A from `STREAM A` (slot 15), child B from `STREAM B` (slot 24), both with the T24 plan. -/
def nodeOutIRB24 : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4) (.seq (leafStmtIR 8 7)
    (.seq (leftOutIR leftSegB24 tBA sBA) (leftOutIR leftSegB24 tBB sBB))))

theorem wf_nodeOutIRB24 : WF nodeOutIRB24 :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIR _ _, wf_leftOutIR _ _ _ leftSegB24_facts.2.1,
    wf_leftOutIR _ _ _ leftSegB24_facts.2.1⟩

theorem noLoopT_nodeOutIRB24 : NoLoopT nodeOutIRB24 :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIR _ _, noLoopT_leftOutIR _ _ _,
    noLoopT_leftOutIR _ _ _⟩

/-- **The exact cost.** -/
theorem cost_nodeOutIRB24 (t : ℕ) : cost nodeOutIRB24 t ≤ 20000000 := by
  simp only [nodeOutIRB24, cost, emit6IR, tcp6IR, tcp6Body, blkSteps, List.length_cons, List.length_nil,
    cost_leafStmtIR, cost_leftOutIR leftSegB24 _ _ t leftSegB24_facts.1, leftSegB24_nums.1,
    toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  norm_num

theorem outs_nodeOutIRB24 (t : ℕ) : outs nodeOutIRB24 t ≤ 210000 := by
  have h1 := outs_leftOutIR_le leftSegB24 tBA sBA t
  have h2 := outs_leftOutIR_le leftSegB24 tBB sBB t
  rw [leftSegB24_nums.2.1] at h1 h2
  simp only [nodeOutIRB24, outs, emit6IR, tcp6IR, tcp6Body, outs_leafStmtIR,
    toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  omega

theorem sizeIR_nodeOutIRB24 : sizeIR nodeOutIRB24 ≤ 60000 := by
  simp only [nodeOutIRB24, sizeIR, emit6IR, tcp6IR, tcp6Body, blkSteps, List.length_cons, List.length_nil,
    sizeIR_leafStmtIR, sizeIR_leftOutIR, leftSegB24_nums.2.2]
  norm_num

set_option maxRecDepth 8000 in
/-- **`nodeOutIRB24_sem`**: on a tape with `n` at word 7, `h` at words 8–11 and `c'` at words 12–15, the program appends
the node witness's words (both children read off the heap's windows) and writes registers only. -/
theorem nodeOutIRB24_sem (I : Array Word) (s : St) (hM : Inv s.M) (c' h : Digest) (n : ℕ)
    (hc : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2 ^ 64) :
    (semXIR I nodeOutIRB24 s).o.toList = s.o.toList ++ witWords (.node c' (leafStmt h n)
      (leftOf6 Cert.lens24 Cert.leafLs24 (rd s.M) tBA sBA) (leftOf6 Cert.lens24 Cert.leafLs24 (rd s.M) tBB sBB)) ∧
    (∀ x, regs ≤ x → rd (semXIR I nodeOutIRB24 s).M x = rd s.M x) ∧ Inv (semXIR I nodeOutIRB24 s).M := by
  have hX := leftSegB24_facts.1
  have hD : depthSeg leftSegB24 ≤ 9 := leftSegB24_facts.2.1
  have hlo := lens24_ok
  have hseg := segOut_leftSegB24
  unfold nodeOutIRB24
  have hla := lanes24_le
  generalize Cert.lens24 = lens at hseg hlo hla ⊢
  generalize leftSegB24 = seg at hseg hX hD ⊢
  simp only [semXIR_seq]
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
  obtain ⟨e4, g4, i4⟩ := leftOutIR_sem I s3 i3 (lens := lens) (leafLs := Cert.leafLs24) (tB := tBA) (sB := sBA) hX hD
    hseg hlo (by simp only [regs, tBA]; omega) (by simp only [tBA]; omega)
    (by simp only [regs, sBA]; omega) (by simp only [sBA]; norm_num)
  generalize semXIR I (leftOutIR seg tBA sBA) s3 = s4 at e4 i4 g4
  -- child B
  obtain ⟨e5, g5, i5⟩ := leftOutIR_sem I s4 i4 (lens := lens) (leafLs := Cert.leafLs24) (tB := tBB) (sB := sBB) hX hD
    hseg hlo (by simp only [regs, tBB]; omega) (by simp only [tBB]; omega)
    (by simp only [regs, sBB]; omega) (by simp only [sBB]; norm_num)
  have G3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx =>
    (g3 x hx).trans ((g2 x hx).trans (g1 x hx))
  have G4 : ∀ x, regs ≤ x → rd s4.M x = rd s.M x := fun x hx => (g4 x hx).trans (G3 x hx)
  refine ⟨?_, fun x hx => (g5 x hx).trans (G4 x hx), i5⟩
  have hA : leftOf6 lens Cert.leafLs24 (rd s3.M) tBA sBA = leftOf6 lens Cert.leafLs24 (rd s.M) tBA sBA :=
    leftOf6_congr (fun u _ => G3 (tBA + u) (by simp only [regs, tBA]; omega))
      (fun j _ => G3 (sBA + j) (by simp only [regs, sBA]; omega))
  have hB : leftOf6 lens Cert.leafLs24 (rd s4.M) tBB sBB = leftOf6 lens Cert.leafLs24 (rd s.M) tBB sBB :=
    leftOf6_congr (fun u _ => G4 (tBB + u) (by simp only [regs, tBB]; omega))
      (fun j _ => G4 (sBB + j) (by simp only [regs, sBB]; omega))
  rw [e5, e4, e3, e2, e1, hc]
  simp only [hA, hB, witWords, List.append_assoc, List.cons_append, List.nil_append]

/-! ## From the heap to the witness -/

/-- **The output's witness is the stack's**: on a heap holding `q`'s slots 0–24, the node witness of
`nodeOutIRB_sem` for the header `x` is `NodeB.R11F.witOfB24 x q`. -/
theorem out_witOfB24 {M : Mem} {q : Stack} (hH : HeapHoldsB M q) (x : Hdr) :
    (Wit.node x.c' (leafStmt x.h x.n.toNat) (leftOf6 Cert.lens24 Cert.leafLs24 (rd M) tBA sBA)
      (leftOf6 Cert.lens24 Cert.leafLs24 (rd M) tBB sBB)) = NodeB.R11F.witOfB24 x q := by
  have hw := lanes24_le
  have hl : ∀ k, k < 25 → ∀ tB sB, tB = colB6 + k * stride6 → sB = tB + 2 ^ 17 →
      leftOf6 Cert.lens24 Cert.leafLs24 (rd M) tB sB = NodeB.R11F.childB24 q k := by
    intro k hk tB sB htB hsB
    subst htB hsB
    unfold NodeB.R11F.childB24
    refine leftOf6_congr (fun u hu => ?_) (fun j hj => ?_)
    · rw [show colB6 + k * stride6 + u = colB6 + (k * stride6 + u) by ring,
        hH _ (by simp only [stride6] at *; omega)]
    · rw [show colB6 + k * stride6 + 2 ^ 17 + j = colB6 + (k * stride6 + 2 ^ 17 + j) by ring,
        hH _ (by simp only [stride6] at *; omega)]
  rw [NodeB.R11F.witOfB24, hl 15 (by norm_num) tBA sBA rfl rfl, hl 24 (by norm_num) tBB sBB rfl rfl]


/-- **The T24 shape-B decoder**: PR #78's front and descent, then the T24 output stage. -/
def decBOf24 (frontB descB : XIR) : XIR := .seq frontB (.seq descB nodeOutIRB24)

/-! ## Consecutive parses -/

theorem mem_ext_rd {M N : Mem} (h : M.size = N.size) (hr : ∀ i, rd M i = rd N i) : M = N := by
  apply Array.ext h
  intro i h1 h2
  have := hr i
  simp only [Lvm.X.rd, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

theorem st_ext' {a b : St} (hM : a.M = b.M) (ho : a.o = b.o) : a = b := by
  cases a; cases b; simp_all

theorem o_parse (p : ℕ) (I : Array Word) (s : St) : (semXIR I (parseIR p) s).o = s.o := by
  simp only [parseIR, readAt, kindPs, semXIR]

theorem size_parse (p : ℕ) (I : Array Word) (s : St) : (semXIR I (parseIR p) s).M.size = s.M.size := by
  simp only [size_sem]

/-- **A parse overwrites the previous parse** (on every cell): the registers a parse writes are all the previous
parse wrote, with values depending only on the tape and the size constant. -/
theorem rd_parse_parse (p p' : ℕ) (I : Array Word) (s : St) (hM : Inv s.M) (i : ℕ) :
    rd (semXIR I (parseIR p) (semXIR I (parseIR p') s)).M i = rd (semXIR I (parseIR p) s).M i := by
  have hs := hM.1
  simp only [regs] at hs
  by_cases hA : i = rA
  · subst hA
    simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
    simp (disch := first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) [rd_set_self, rd_set_ne, XOp.eval]
  by_cases hL : i = rLen
  · subst hL
    simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
    simp (disch := first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) [rd_set_self, rd_set_ne, XOp.eval]
  by_cases hB : i = rB0
  · subst hB
    simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
    simp (disch := first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) [rd_set_self, rd_set_ne, XOp.eval]
  by_cases hK : i = rK
  · subst hK
    simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
    simp (disch := first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) [rd_set_self, rd_set_ne, XOp.eval]
  by_cases hIK : i = rIsK
  · subst hIK
    simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
    simp (disch := first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) [rd_set_self, rd_set_ne, XOp.eval]
  by_cases hIS : i = rIsSz
  · subst hIS
    simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
    simp (disch := first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) [rd_set_self, rd_set_ne, XOp.eval]
  simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run]
  simp only [rd_set_ne (Ne.symm hA), rd_set_ne (Ne.symm hL), rd_set_ne (Ne.symm hB), rd_set_ne (Ne.symm hK),
    rd_set_ne (Ne.symm hIK), rd_set_ne (Ne.symm hIS)]

theorem parse_parse (p p' : ℕ) (I : Array Word) (s : St) (hM : Inv s.M) :
    semXIR I (parseIR p) (semXIR I (parseIR p') s) = semXIR I (parseIR p) s :=
  st_ext' (mem_ext_rd (by rw [size_parse, size_parse, size_parse]) (rd_parse_parse p p' I s hM))
    (by rw [o_parse, o_parse, o_parse])

theorem inv_parse (p : ℕ) (I : Array Word) (s : St) (hM : Inv s.M) : Inv (semXIR I (parseIR p) s).M :=
  inv_sem I (wf_parseIR p) hM

end Lvm6.XB.T24H

namespace Lvm6.CompactB


open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem wf_projectedReadMIR
  noLoop_projectedReadMIR outs_projectedReadMIR hasOut_projectedReadMIR cost_projectedReadMIR
  size_projectedReadMIR logicalAnswer ledger_slack)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB descB descOkGB sizeIR_descB_FDep witOfB
  RowsDB FrontSegB frontHeapB pick6_eq_decDB BackB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 schemeU scheme3 schemeBU ΦU K0 K1 K3 V3_off V3_v2 V3_on Ex3_off Ex3_on
  K3_ext_off K1_B SIU ExtU G6_of_ExtU accA exA Ex_hdrU hdrKey6_of_ExU shOf_take
  isBH isB isBH_take Rel_mono3 DD VScU3_not_isB VScU3_isB VSc6_isF VScU_not_isF refA
  esc_of_forall commitsIn_of_follows)
open Lvm6.VB (P₂ ok₂ SIB followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf K0_εB_eq)
open scoped NNReal ENNReal

/-! ## Offset mapping from raw `P17B` (`pzB`) to logical front (`frontBytes`) -/


theorem decOkBC24 : DecOkBC (XB.T24H.decBOf24 frontIRBC descBcC) where
  wf := ⟨wf_frontIRBC, descOkGBcC.wf, XB.T24H.wf_nodeOutIRB24⟩
  bounds c π L s hs hq ht hInv hMem := by
    let I := (extractorInput c π L).toArray
    let s1 := semXIR I (idxIR4 bXB pLBC) s
    let s2 := semXIR I recoverPrefixB s1
    let s3 := semXIR I resetDenseB s2
    have v1 : Inv s1.M := inv_sem I (wf_idxIR4 ..) hInv
    have v2 : Inv s2.M := inv_sem I wf_recoverPrefixB v1
    have v3 : Inv s3.M := inv_sem I wf_resetDenseB v2
    have hsz3 : chEnd ≤ s3.M.size := by
      simp only [s3, s2, s1, size_sem]
      exact (show chEnd ≤ XB.mem6B by decide).trans hMem
    have henough : logicalFrontB ≤ π.size := by rw [hs]; decide
    have hmodel := virtualOf_model c π L s3 henough v3 (resetScratchB I s2 v2)
    have hcb := bounds_denseChain c π L nChB tabBC henough hq ht s3 hmodel hsz3
    rw [show posL π.size = pLBC by rw [hs]; rfl] at hcb
    rw [XB.T24H.decBOf24, frontIRBC]
    refine ⟨⟨?_, boundsOk_of_noLoopT' noLoop_recoverPrefixB _, boundsOk_of_noLoopT' noLoop_resetDenseB _,
        hcb, boundsOk_of_noLoopT' noLoopT_readsIRBC _⟩,
      boundsOk_of_noLoopT' descOkGBcC.noLoopT _, boundsOk_of_noLoopT' XB.T24H.noLoopT_nodeOutIRB24 _⟩
    exact boundsOk_of_safe
      (safe_idxIR4 _ _ (by simp only [pLBC, posL, pzBC, shortFrontBytes, payloadBytes]; norm_num)
        (tape_count_le4 c π L (by rw [hs]; rfl) ht))
      (wf_idxIR4 ..) s hInv
  cost t := by
    have hr := cost_readsIRBC t
    have hd := descOkGBcC.cost t
    have hrec := cost_recoverPrefixB t
    have hres := cost_resetDenseB t
    have hc : cost chainBC t ≤ 128 + 9 * tabBC.length + 240 * t := cost_denseChain_le ..
    rw [tabBC_length, chainOKB.2.1] at hc
    have hn := XB.T24H.cost_nodeOutIRB24 t
    have e : cost (XB.T24H.decBOf24 frontIRBC descBcC) t =
        cost (idxIR4 bXB pLBC) t +
        (cost recoverPrefixB t + (cost resetDenseB t + (cost chainBC t + cost readsIRBC t + 1) + 1) + 1) +
        1 + (cost descBcC t + cost XB.T24H.nodeOutIRB24 t + 1) + 1 := rfl
    rw [e, cost_idxIR4, hres]
    have h48 : (2 : Nat) ^ 48 - 2 ^ 33 = 281466386776064 := by norm_num
    have h48b : (2 : Nat) ^ 48 - 2 ^ 44 = 263882790666240 := by norm_num
    rw [h48]
    rw [h48b] at hd
    unfold denseWordsB at hrec
    generalize cost readsIRBC t = cr at hr ⊢
    generalize cost recoverPrefixB t = crec at hrec ⊢
    generalize cost chainBC t = cch at hc ⊢
    generalize cost descBcC t = cd at hd ⊢
    generalize cost XB.T24H.nodeOutIRB24 t = cn at hn ⊢
    omega
  outs t := by
    have h1 := XB.T24H.outs_nodeOutIRB24 t
    have hch : outs chainBC t = 0 := outs_denseChain ..
    simp only [XB.T24H.decBOf24, frontIRBC, readsIRBC, readPBC, outs, outs_idxIR4, outs_recoverPrefixB,
      outs_resetDenseB, hch, outs_projectedReadMIR, descOkGBcC.outs, outCap]
    omega

theorem sizeIR_decB24 : sizeIR (XB.T24H.decBOf24 frontIRBC descBcC) ≤ 565000 := by
  have h1 : sizeIR fillIRBC ≤ 12646 := by
    have h := sizeIR_cpsIR fillTabBC
    rw [fillTabBC_facts.2.2] at h
    exact h
  have h2 := sizeIR_descB_FDep
  have hdesc : sizeIR descBcC ≤ 300000 := by
    rw [descBcC, sizeIR_seq]
    generalize sizeIR fillIRBC = a at h1 ⊢
    generalize sizeIR (descB FDep) = b at h2 ⊢
    omega
  have hrec := sizeIR_recoverPrefixB
  unfold denseWordsB at hrec
  have hc : sizeIR chainBC ≤ 27600 := by
    have hn := chainOKB.2.1
    have h := size_denseChain_le pLBC nChB tabBC
    rw [tabBC_length] at h
    change sizeIR (denseChain pLBC nChB tabBC sd6) ≤ 27600
    omega
  have hr : sizeIR readsIRBC = 18134 := by
    simp only [readsIRBC, readPBC, sizeIR, size_projectedReadMIR]
    norm_num [htB, XB.lvB]
  have hi : sizeIR (idxIR4 bXB pLBC) = 294 := by
    simp only [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4, swapPs,
      stepIR, blockIR, cmpIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, sizeIR, blkSteps,
      List.length_cons, List.length_nil, List.length_append]
    norm_num
  rw [XB.T24H.decBOf24, frontIRBC, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq,
    sizeIR_resetDenseB, hr, hi]
  have hno := XB.T24H.sizeIR_nodeOutIRB24
  generalize sizeIR XB.T24H.nodeOutIRB24 = no at hno ⊢
  generalize sizeIR recoverPrefixB = r at hrec ⊢
  generalize sizeIR chainBC = c at hc ⊢
  generalize sizeIR descBcC = d at hdesc ⊢
  omega

/-- **The T24 union's dispatch**: the child size `pzC` first (G3-C's `extIRWithChild24`), then PR #78's tail: the
`pzG` branch and the shape-B branch. -/
def tailU24 (decG decB : XIR) : XIR := .seq (parseIR pzG) (.ite rIsSz decG (elseBC decB))

def extIRU24G (pzC : ℕ) (D decG decB : XIR) : XIR :=
  .seq (parseIR pzC) (.ite rIsK (.ite rIsSz D (tailU24 decG decB)) wIR)

/-- **The T24 dispatch reaches PR #78's pre-output state**: parsing `pzC` instead of `pz6` first changes nothing
after the `pzG` and `pzBC` parses. -/
theorem preOut_parse24 (pzC : ℕ) (frontB descB : XIR) (inp : List Word) :
    semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR pzBC)
      (semXIR inp.toArray (parseIR pzG) (semXIR inp.toArray (parseIR pzC)
        (initSt (XB.mem6B + mpwX * inp.length)))))) = preOutBC frontB descB inp := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  rw [preOutBC, XB.T24H.parse_parse pzG pzC _ _ h0, XB.T24H.parse_parse pzG pz6 _ _ h0]

/-- **The T24 union's shape-B branch outputs the T24 shape-B witness** (PR #78's `extEqBC_tape` at T24): on the
pre-output facts of PR #78's `descendsBC`, for any child branch `D` at a child size `pzC ≠ pzBC`. -/
theorem extEqBC_tape24 (pzC : ℕ) (hC : ¬ BitVec.ofNat 64 pzBC = BitVec.ofNat 64 pzC) (D decG : XIR)
    {frontB descB : XIR} (q : Stack) {c : Digest} {π : Proof} {L : Log} (x : Hdr)
    (hT : HdrTape (extractorInput c π L).toArray x) (hS : isS π = true) (hlen : π.size = pzBC)
    (hI : Inv (preOutBC frontB descB (extractorInput c π L)).M)
    (hO : (preOutBC frontB descB (extractorInput c π L)).o = #[])
    (hH : HeapHoldsB (preOutBC frontB descB (extractorInput c π L)).M q) :
    Eden XB.mem6B mpwX (extIRU24G pzC D decG (XB.T24H.decBOf24 frontB descB)) c π L =
      some (NodeB.R11F.witOfB24 x q) := by
  obtain ⟨-, t7, t8, t12⟩ := hT
  rw [Eden, den]
  set inp := extractorInput c π L
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pzC inp.toArray _ h0
  have hz5 := parse_regs pzC inp.toArray _ h0
  have h1 := inv_sem inp.toArray (wf_parseIR pzC) h0
  have hzG := parse_regs pzG inp.toArray _ h1
  have h2 := inv_sem inp.toArray (wf_parseIR pzG) h1
  have hzB := parse_regs pzBC inp.toArray _ h2
  have hpos : 0 < π.data.size := by
    have : π.size = π.data.size := rfl
    rw [← this, hlen]; decide
  have hb0 : π.data[0]? = some sByte := by
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pzBC := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  have hZC : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pzC := by rw [hZ]; exact hC
  have hZG : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pzG := by rw [hZ]; decide
  rw [if_pos hK5] at hk5
  rw [if_neg hZC] at hz5
  rw [if_neg hZG] at hzG
  rw [if_pos hZ] at hzB
  rw [extIRU24G, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), semXIR_ite, if_pos hz5, tailU24,
    semXIR_seq, semXIR_ite, if_pos hzG, elseBC, semXIR_seq, semXIR_ite, if_neg (by rw [hzB]; decide),
    XB.T24H.decBOf24, semXIR_seq, semXIR_seq, preOut_parse24]
  rw [(XB.T24H.nodeOutIRB24_sem inp.toArray _ hI x.c' x.h x.n.toNat t12 t8 t7 (UInt64.toNat_lt _)).1, hO,
    Array.toList_empty, List.nil_append, XB.T24H.out_witOfB24 hH]
  exact XB.T24H.decodeWit_witOfB24 x q

end Lvm6.CompactB
