-- Shape B extractor output (`M = 22`, half-slots 30 and 31 for STREAM_A/STREAM_B, sharing ONE copy
-- of `SmallCaps.emitLeftChild` inside a 2-iteration `loopK` to save ~120k ops in `progCap`).
import SmallCapsNodeOutput
import SmallCapsResource

/-!
# The node witness of shape B (`M = 22`, physical-order `fallback` children)

* **`tBA`, `sBA`, `tBB`, `sBB`**: trace and signature bases in half-slots `30` and `31` (`2^16` words each,
  disjoint from `tB6 = colB6 + 45·2^16`).
* **`childB q k`**: `SmallCaps.storedLeft` on half-slot `k` (`= childFromPhysical (trOfS (viewB t q)) (σOfS (viewB t q))`).
* **`witOfB x q`**: `.node x.c' (leafStmt x.h x.n) (childB q 30) (childB q 31)`.
* **`nodeOutIRB`**: emits `1`, `c'`, `leafStmt h n`, then runs a 2-iteration `loopK` copying half-slot `30`
  (iter 0) or `31` (iter 1) into `tB6` (`scpIR 65536`) and running `SmallCaps.emitLeftChild` ONCE (`sizeIR ≤ 140,000`!).
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm6.X
open Multiproof.SmallCaps

/-! ## The layout (`M = 22`, half-slots 30 and 31) -/

/-- Half-slot stride `2^16` for Shape B (`M = 22, c = 6`). -/
def halfStrideB : ℕ := 65536

/-- `STREAM A` (half-slot 30): `colB6 + 30·2^16`. -/
def tBA : ℕ := 69074944
/-- `σ_A` at `tBA + 31·2^11`. -/
def sBA : ℕ := 69138432
/-- `STREAM B` (half-slot 31): `colB6 + 31·2^16`. -/
def tBB : ℕ := 69140480
/-- `σ_B` at `tBB + 31·2^11`. -/
def sBB : ℕ := 69203968

theorem tBA_eq : tBA = colB6 + 30 * halfStrideB := rfl
theorem sBA_eq : sBA = tBA + 31 * 2 ^ 11 := rfl
theorem tBB_eq : tBB = colB6 + 31 * halfStrideB := rfl
theorem sBB_eq : sBB = tBB + 31 * 2 ^ 11 := rfl

/-- **The signed child in half-slot `k`** of a shape-B stack (`storedLeft` = `childFromPhysical`). -/
def childB (q : Stack) (k : ℕ) : Signed :=
  storedLeft
    (fun j => stW q (k * halfStrideB + physicalWord j))
    (fun j => stW q (k * halfStrideB + j))
    (sigOf (stW q) (k * halfStrideB + 31 * 2 ^ 11))

/-- **The shape-B witness of a stack**: `c'` (child A, half-slot 30) and `leafStmt h n` (child B, half-slot 31). -/
def witOfB (x : Hdr) (q : Stack) : Wit :=
  .node x.c' (leafStmt x.h x.n.toNat) (childB q 30) (childB q 31)

/-- Any `storedLeft` with a `sigOf` signature fits the output format. -/
theorem storedLeft_fits (raw physical : ℕ → Word) (M : ℕ → Word) (b : ℕ) :
    (storedLeft raw physical (sigOf M b)).Fits := by
  let tr := readTrace6 lensD raw
  have hraw : (Lvm6.X.reassemble6 leafLsD tr).size = 175096 := by
    have hb := rawChildProof_bytes raw
    have hc := congrArg List.length hb
    rw [Array.length_toList, wordsBytes_length, segOut_length] at hc
    rw [signed_segments.2.2.2.2.1] at hc
    exact hc
  have hcanon : tr.length = 3340 := by
    change (readTrace6 lensD raw).length = _
    rw [readTrace6, List.length_cons, List.length_map, length_walk, lensD_blocks]
    decide +kernel
  have eqSize := (encodeFallback_shape hraw hcanon).1
  have hplen : (readTrace6 physicalLens physical).length = 3340 := by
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

theorem childFitsB (q : Stack) (k : ℕ) : (childB q k).Fits := storedLeft_fits _ _ _ _

/-- **The shape-B witness fits the output format.** -/
theorem fits_witOfB (x : Hdr) (q : Stack) : (witOfB x q).Fits := ⟨childFitsB q 30, childFitsB q 31⟩

/-! ## The program (one shared `emitLeftChild` inside a 2-iteration `loopK`) -/

/-- Dedicated loop registers `< 64`, disjoint from `cTmp = 4`, `scpIR` (`64..73`), `segIR` (`200..255`), `outCpIR` (`232..235`). -/
def bOutC : ℕ := 5
def bOutN : ℕ := 6
def bOutSel : ℕ := 7

/-- One child iteration: if `bOutC = 2` (`bOutSel = 1`), copy `tBA` -> `tB6`, else copy `tBB` -> `tB6`; then `emitLeftChild`. -/
def childIterB : XIR :=
  .seq (.blk [.op .sub bOutSel bOutC cOne])
    (.seq (.ite bOutSel (scpIR halfStrideB tBA 1 tB6) (scpIR halfStrideB tBB 1 tB6)) emitLeftChild)

/-- Emit both children using ONE copy of `emitLeftChild`. -/
def bothChildrenB : XIR :=
  .seq (.blk [.const bOutN (toWord 2)]) (.loopK bOutC bOutN (toWord 2) childIterB)

/-- **The shape-B node witness's output**: tag `1`, `c'`, `leafStmt h n`, child A & child B via `bothChildrenB`. -/
def nodeOutIRB : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4) (.seq (leafStmtIR 8 7) bothChildrenB))

/-! ## Disjointness of register `bOutC = 5` from `emitLeftChild` and `scpIR` -/

private theorem not_writes_scpIR_lo (n src str dst : ℕ) {r : ℕ} (h1 : 5 ≤ r) (h2 : r < 64) :
    ¬ Writes (scpIR n src str dst) r := by
  simp only [scpIR, scpLoop, scpBody, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
    ySr, yDs, yStr, yV, yC, yN, cTmp, exists_eq_or_imp, exists_eq_left, not_or]
  omega

private theorem not_writes_copySpans_lo (cs : List CopySpan) {r : ℕ} (h1 : 5 ≤ r) (h2 : r < 64) :
    ¬ Writes (copySpans cs) r := by
  induction cs with
  | nil => simp [copySpans, Writes]
  | cons c cs ih =>
    simp only [copySpans, Writes, not_or]
    exact ⟨not_writes_scpIR_lo c.len c.src 1 c.dst h1 h2, ih⟩

private theorem not_writes_ldw_lo (ap : AP) {r : ℕ} (h1 : 5 ≤ r) (h2 : r < 64) :
    ¬ Writes (ldw ap) r := by
  simp only [ldw, ldPs, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
    oK, oT1, oT2, oT3, oAd, oX, exists_eq_or_imp, exists_eq_left, not_or]
  omega

private theorem not_writes_cpIR_lo (ap : AP) (rb o n : ℕ) {r : ℕ} (h1 : 5 ≤ r) (h2 : r < 64) :
    ¬ Writes (cpIR ap rb o n) r := by
  simp only [cpIR, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
    oK, oU, oNp, oCp, cTmp, exists_eq_or_imp, exists_eq_left, not_or]
  refine ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, not_writes_ldw_lo ap h1 h2, by simp, by omega⟩

private theorem not_writes_cmpW_lo (ap : AP) (rb oa ob : ℕ) (pr : Bool) {r : ℕ} (h1 : 5 ≤ r) (h2 : r < 64) :
    ¬ Writes (cmpW ap rb oa ob pr) r := by
  have hm : ¬ Writes (.blk (cmpMask pr ++ [.op .eq oB2 oX oY, .op .and oFl oFl oB2])) r := by
    cases pr <;> (simp [cmpMask, Writes, Prim.dst, oK, oX, oY, oB2, oFl]; omega)
  simp only [cmpW, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
    oK, oU, oY, exists_eq_or_imp, exists_eq_left, not_or]
  exact ⟨⟨by omega, by omega⟩, not_writes_ldw_lo ap h1 h2, ⟨by omega, by omega, by omega⟩,
    not_writes_ldw_lo ap h1 h2, hm⟩

private theorem not_writes_segIR_lo (ap : AP) : ∀ (d : ℕ) (sg : Seg) {r : ℕ}, 5 ≤ r → r < 64 →
    ¬ Writes (segIR ap d sg) r
  | _, .nil, _, _, _ => by simp [segIR, Writes]
  | d, .cat x y, _, h1, h2 => by
    simp only [segIR, Writes, not_or]
    exact ⟨not_writes_segIR_lo ap d x h1 h2, not_writes_segIR_lo ap d y h1 h2⟩
  | _, .wd _, _, h1, h2 => by
    simp only [segIR, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false, oX,
      exists_eq_left, or_false]
    omega
  | d, .cp o n, _, h1, h2 => not_writes_cpIR_lo ap (oBd d) o n h1 h2
  | d, .rep c s x, _, h1, h2 => by
    simp only [segIR, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
      oBd, oNd, oCd, oK, cTmp, exists_eq_or_imp, exists_eq_left, not_or]
    refine ⟨⟨by omega, by omega⟩, by omega, by omega, not_writes_segIR_lo ap (d + 1) x h1 h2, by omega, by omega⟩
  | d, .shw o, _, h1, h2 => by
    simp only [segIR, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
      oK, oU, oY, oX, exists_eq_or_imp, exists_eq_left, not_or, or_false]
    exact ⟨⟨by omega, by omega⟩, not_writes_ldw_lo ap h1 h2, ⟨by omega, by omega⟩, not_writes_ldw_lo ap h1 h2,
      by omega, by omega, by omega, by omega, by omega⟩
  | d, .sh8 o, _, h1, h2 => by
    simp only [segIR, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
      oK, oU, oX, exists_eq_or_imp, exists_eq_left, not_or, or_false]
    exact ⟨⟨by omega, by omega⟩, not_writes_ldw_lo ap h1 h2, by omega, by omega⟩
  | d, .kite x y, _, h1, h2 => by
    simp only [segIR, Writes, not_or]
    exact ⟨not_writes_segIR_lo ap d x h1 h2, not_writes_segIR_lo ap d y h1 h2⟩
  | d, .sibc o, _, h1, h2 => by
    simp only [segIR, sibcIR, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
      oFl, exists_eq_left, not_or]
    exact ⟨by omega, not_writes_cmpW_lo ap _ _ _ false h1 h2, not_writes_cmpW_lo ap _ _ _ false h1 h2,
      not_writes_cmpW_lo ap _ _ _ false h1 h2, not_writes_cmpW_lo ap _ _ _ true h1 h2,
      not_writes_cpIR_lo ap _ _ _ h1 h2, not_writes_cpIR_lo ap _ _ _ h1 h2⟩

private theorem not_writes_outCpIR_lo (src n : ℕ) {r : ℕ} (h1 : 5 ≤ r) (h2 : r < 64) :
    ¬ Writes (outCpIR src n) r := by
  intro hw
  simp only [outCpIR, cpBody, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
    Lvm6.X.rCP, Lvm6.X.rCN, Lvm6.X.rCC, Lvm6.X.rCV, cTmp, exists_eq_or_imp, exists_eq_left,
    or_false, false_or] at hw
  omega

private theorem not_writes_emitLeft_5 : ¬ Writes emitLeftChild bOutC := by
  simp only [emitLeftChild, emitSegment, leftPre, Writes, Prim.dst,
    List.mem_cons, List.not_mem_nil, or_false, oR, oBd, oKF, cTmp, bOutC,
    exists_eq_or_imp, exists_eq_left, not_or]
  refine ⟨not_writes_copySpans_lo childCopies (by norm_num) (by norm_num),
    ⟨⟨by omega, by omega, by omega⟩, not_writes_segIR_lo apC 0 proofSegment (by norm_num) (by norm_num)⟩,
    ⟨⟨by omega, by omega, by omega⟩, not_writes_segIR_lo apC 0 traceSegment (by norm_num) (by norm_num)⟩,
    not_writes_outCpIR_lo sB6 597 (by norm_num) (by norm_num)⟩

private theorem not_writes_childIterB_5 : ¬ Writes childIterB bOutC := by
  simp only [childIterB, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
    bOutSel, bOutC, exists_eq_left, not_or]
  exact ⟨by omega, ⟨not_writes_scpIR_lo _ _ _ _ (by norm_num) (by norm_num),
    not_writes_scpIR_lo _ _ _ _ (by norm_num) (by norm_num)⟩, not_writes_emitLeft_5⟩

theorem wf_childIterB : WF childIterB :=
  ⟨by simp +decide [WF, Prim.dst, bOutSel],
    ⟨wf_scpIR _ _ _ _, wf_scpIR _ _ _ _⟩, wf_emitLeft⟩

theorem wf_bothChildrenB : WF bothChildrenB :=
  ⟨by simp +decide [WF, Prim.dst, bOutN],
    ⟨by decide, by decide, not_writes_childIterB_5, wf_childIterB⟩⟩

theorem wf_nodeOutIRB : WF nodeOutIRB :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIR _ _, wf_bothChildrenB⟩

theorem noLoopT_bothChildrenB : NoLoopT bothChildrenB :=
  ⟨trivial, ⟨trivial, ⟨noLoopT_scpIR _ _ _ _, noLoopT_scpIR _ _ _ _⟩, noLoop_emitLeft⟩⟩

theorem noLoopT_nodeOutIRB : NoLoopT nodeOutIRB :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIR _ _,
    noLoopT_bothChildrenB⟩

theorem cost_nodeOutIRB_le (t : ℕ) : cost nodeOutIRB t ≤ 27000000 := by
  have he := cost_emitLeft_le t
  have hs1 := cost_scpIR halfStrideB tBA 1 tB6 t (by decide)
  have hs2 := cost_scpIR halfStrideB tBB 1 tB6 t (by decide)
  have et : cost (tcp6IR 12 4) t ≤ 100 := by
    rw [noLoop_cost _ (by simp [tcp6IR, tcp6Body, NoLoopT]) t]; decide
  have ea : cost (leafStmtIR 8 7) t ≤ 1000000 := by
    rw [noLoop_cost _ (noLoopT_leafStmtIR ..) t]; decide
  have e1 : cost (emit6IR (toWord 1)) t ≤ 10 := by
    rw [noLoop_cost _ (by simp [emit6IR, NoLoopT]) t]; decide
  have hIter : cost childIterB t ≤ 12000000 + (16 + 13 * halfStrideB) + 20 := by
    simp only [childIterB, cost, hs1, hs2, max_self, blkSteps, List.length_cons, List.length_nil]
    norm_num; omega
  have hBoth : cost bothChildrenB t ≤ 20 + 2 * (cost childIterB t + 10) := by
    simp only [bothChildrenB, cost, blkSteps, List.length_cons, List.length_nil,
      toNat_toWord (show 2 < 2 ^ 64 by norm_num)]
    norm_num; omega
  simp only [nodeOutIRB, cost]
  simp only [halfStrideB] at hIter
  omega

theorem outs_nodeOutIRB (t : ℕ) : outs nodeOutIRB t ≤ 204240 := by
  have ho := outs_emitLeft_le t
  have ot : outs (tcp6IR 12 4) t = 4 := by
    rw [noLoop_outs _ (by simp [tcp6IR, tcp6Body, NoLoopT]) t]; decide
  have oh : outs (leafStmtIR 8 7) t = 4 := by
    rw [noLoop_outs _ (noLoopT_leafStmtIR ..) t]; decide
  simp only [nodeOutIRB, bothChildrenB, childIterB, outs, emit6IR, outs_scpIR, ot, oh,
    toNat_toWord (show 2 < 2 ^ 64 by norm_num), max_self, Nat.zero_add]
  omega

/-- `kfix_`: `bothChildrenB`'s size with its child program a variable `E` (the kernel evaluates no size). -/
theorem kfix_size_bothChildren_gen (E : XIR) :
    sizeIR (.seq (.blk [.const bOutN (toWord 2)]) (.loopK bOutC bOutN (toWord 2)
      (.seq (.blk [.op .sub bOutSel bOutC cOne]) (.seq (.ite bOutSel (scpIR halfStrideB tBA 1 tB6)
        (scpIR halfStrideB tBB 1 tB6)) E)))) ≤ sizeIR E + 120 := by
  simp only [sizeIR, sizeIR_scpIR, blkSteps, List.length_cons, List.length_nil]
  norm_num
  omega

/-- `kfix_`: `bothChildrenB`'s size from `emitLeftChild`'s. -/
theorem kfix_size_bothChildren : sizeIR bothChildrenB ≤ sizeIR emitLeftChild + 120 :=
  kfix_size_bothChildren_gen emitLeftChild

/-- `kfix_`: the size of a four-part sequence from bounds on its parts. -/
theorem kfix_size_seq4 (a b c d : XIR) {na nb nc nd n : ℕ} (ha : sizeIR a ≤ na) (hb : sizeIR b ≤ nb)
    (hc : sizeIR c ≤ nc) (hd : sizeIR d ≤ nd) (h : na + nb + nc + nd + 3 ≤ n) :
    sizeIR (.seq a (.seq b (.seq c d))) ≤ n := by
  simp only [sizeIR]
  omega

theorem sizeIR_nodeOutIRB_le : sizeIR nodeOutIRB ≤ 133000 :=
  kfix_size_seq4 (emit6IR (toWord 1)) (tcp6IR 12 4) (leafStmtIR 8 7) bothChildrenB (na := 5) (nb := 100) (by decide) (by decide)
    (sizeIR_leafStmtIR 8 7).le (kfix_size_bothChildren.trans (Nat.add_le_add_right size_emitLeft 120))
    (by norm_num)

/-! ## Semantics -/

attribute [local irreducible] semXIR

private theorem hasOut_scpIR (n src str dst : ℕ) : hasOut (scpIR n src str dst) = false := by
  simp [scpIR, scpLoop, scpBody, hasOut]

private theorem childIterB_sem_at (I : Array Word) (s : St) (hM : Inv s.M)
    (hroom : canonicalBase + streamWords ≤ s.M.size)
    (src sB_src : ℕ) (k : ℕ) (hk : k = 2 ∨ k = 1)
    (hsrc : (k = 2 → src = tBA ∧ sB_src = sBA) ∧ (k = 1 → src = tBB ∧ sB_src = sBB))
    (hc : rd s.M bOutC = toWord k) :
    let st := semXIR I childIterB s
    st.o.toList = s.o.toList ++ signedWords (storedLeft
      (fun j => rd s.M (src + physicalWord j))
      (fun j => rd s.M (src + j))
      (sigOf (rd s.M) sB_src)) ∧
    (∀ x, regs ≤ x → (x < tB6 ∨ tB6 + halfStrideB ≤ x) → x < canonicalBase → rd st.M x = rd s.M x) ∧
    rd st.M bOutC = toWord k ∧ Inv st.M := by
  have hs := hM.1
  simp only [childIterB, semXIR_seq]
  -- Step 1: `bOutSel := bOutC - 1`
  have w1 : WF (.blk [.op .sub bOutSel bOutC cOne]) := by simp +decide [WF, Prim.dst, bOutSel]
  have i1 := inv_sem I w1 hM
  have z1 := size_sem I (.blk [.op .sub bOutSel bOutC cOne]) s
  have h1o : (semXIR I (.blk [.op .sub bOutSel bOutC cOne]) s).o = s.o := by
    rw [sem_blk']
  have h1c : rd (semXIR I (.blk [.op .sub bOutSel bOutC cOne]) s).M bOutC = toWord k := by
    rw [rd_blk_of_not_dst I _ s (by simp [Prim.dst, bOutSel, bOutC]), hc]
  have h1s : rd (semXIR I (.blk [.op .sub bOutSel bOutC cOne]) s).M bOutSel = toWord (k - 1) := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    have hOne : rd s.M cOne = 1 := hM.2 0 (by decide)
    rw [rd_set_self (by simp only [bOutSel, regs] at *; omega), hc, hOne,
      show (1 : Word) = toWord 1 from rfl, sub_toWord (by omega) (by omega)]
  have h1m : ∀ x, regs ≤ x → rd (semXIR I (.blk [.op .sub bOutSel bOutC cOne]) s).M x = rd s.M x :=
    fun x hx => rd_blk_of_not_dst I _ s (by simp only [List.mem_singleton, forall_eq, Prim.dst, bOutSel, regs] at hx ⊢; omega)
  generalize semXIR I (.blk [.op .sub bOutSel bOutC cOne]) s = s1 at i1 z1 h1o h1c h1s h1m
  -- Step 2: branch `ite bOutSel (scpIR ... tBA 1 tB6) (scpIR ... tBB 1 tB6)`
  have h2eq : semXIR I (.ite bOutSel (scpIR halfStrideB tBA 1 tB6) (scpIR halfStrideB tBB 1 tB6)) s1 =
      semXIR I (scpIR halfStrideB src 1 tB6) s1 := by
    simp only [semXIR_ite, h1s]
    rcases hk with rfl | rfl
    · rw [if_neg (by decide : toWord (2 - 1) ≠ 0), (hsrc.1 rfl).1]
    · rw [if_pos (by rfl : toWord (1 - 1) = 0), (hsrc.2 rfl).1]
  have hsrcBounds : regs ≤ src ∧ src + halfStrideB ≤ tB6 ∧ sB_src = src + 31 * 2 ^ 11 := by
    rcases hk with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hsrc.1 rfl; decide
    · obtain ⟨rfl, rfl⟩ := hsrc.2 rfl; decide
  obtain ⟨cp1, cp2, i2⟩ := scpIR_sem I s1 i1 (n := halfStrideB) (src := src) (str := 1) (dst := tB6)
    (by norm_num) (by decide) (by simp only [tB6, halfStrideB] at *; omega) hsrcBounds.1 (by decide)
    (by decide) (fun i hi => by rw [z1]; simp only [tB6, halfStrideB, canonicalBase, streamWords] at *; omega)
    (fun i hi i' hi' => by omega)
  have h2o : (semXIR I (scpIR halfStrideB src 1 tB6) s1).o = s1.o := sem_o I _ s1 (hasOut_scpIR _ _ _ _)
  have h2c : rd (semXIR I (scpIR halfStrideB src 1 tB6) s1).M bOutC = toWord k := by
    rw [frame I _ s1 (wf_scpIR _ _ _ _) i1 bOutC (show bOutC < regs by decide)
      (not_writes_scpIR_lo _ _ _ _ (show 5 ≤ bOutC by decide) (show bOutC < 64 by decide)), h1c]
  have z2 := size_sem I (scpIR halfStrideB src 1 tB6) s1
  rw [h2eq]
  generalize semXIR I (scpIR halfStrideB src 1 tB6) s1 = s2 at cp1 cp2 i2 h2o h2c z2
  -- Step 3: `emitLeftChild`
  obtain ⟨e3, g3, i3⟩ := emitLeftChild_sem I s2 i2 (by rw [z2, z1]; exact hroom)
  have h3c : rd (semXIR I emitLeftChild s2).M bOutC = toWord k := by
    rw [frame I _ s2 wf_emitLeft i2 bOutC (show bOutC < regs by decide) not_writes_emitLeft_5, h2c]
  have hraw : ∀ j < 51352, rd s2.M (tB6 + physicalWord j) = rd s.M (src + physicalWord j) := by
    intro j hj
    have hp : physicalWord j < halfStrideB :=
      physicalWord_bounds (show 51352 ≤ halfStrideB by decide) (by simp only [halfStrideB]; omega)
    have e := cp1 (physicalWord j) hp
    rw [one_mul] at e
    rw [e, h1m _ (by omega)]
  have hphys : ∀ j < 51352, rd s2.M (tB6 + j) = rd s.M (src + j) := by
    intro j hj
    have e := cp1 j (by simp only [halfStrideB]; omega)
    rw [one_mul] at e
    rw [e, h1m _ (by omega)]
  have hsig : sigOf (rd s2.M) sB6 = sigOf (rd s.M) sB_src := by
    refine sigOf_congr fun j hj => ?_
    have e := cp1 (31 * 2 ^ 11 + j) (by simp only [halfStrideB]; omega)
    rw [one_mul] at e
    have e1 : sB6 + j = tB6 + (31 * 2 ^ 11 + j) := by simp only [sB6, tB6]; omega
    have e2 : sB_src + j = src + (31 * 2 ^ 11 + j) := by omega
    rw [e1, e2, e, h1m _ (by omega)]
  have hleft : storedLeft (fun j => rd s2.M (tB6 + physicalWord j)) (fun j => rd s2.M (tB6 + j)) (sigOf (rd s2.M) sB6) =
      storedLeft (fun j => rd s.M (src + physicalWord j)) (fun j => rd s.M (src + j)) (sigOf (rd s.M) sB_src) := by
    unfold storedLeft
    rw [hsig, readTrace6_congr lensD (fun j hj => hraw j (by rw [lanesD] at hj; omega)),
      readTrace6_congr physicalLens (fun j hj => hphys j (by rw [physicalLens_size] at hj; omega))]
  refine ⟨?_, fun x hx hnot hcan => ?_, h3c, i3⟩
  · rw [e3, h2o, h1o, hleft]
  · rw [g3 x hx hcan, cp2 x hx (fun i hi => by rw [one_mul]; omega), h1m x hx]

/-- **`bothChildrenB_sem`**: appends `signedWords` of child A (`tBA/sBA`) and child B (`tBB/sBB`). -/
theorem bothChildrenB_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hroom : canonicalBase + streamWords ≤ s.M.size) :
    (semXIR I bothChildrenB s).o.toList = s.o.toList ++
      signedWords (storedLeft (fun j => rd s.M (tBA + physicalWord j)) (fun j => rd s.M (tBA + j)) (sigOf (rd s.M) sBA)) ++
      signedWords (storedLeft (fun j => rd s.M (tBB + physicalWord j)) (fun j => rd s.M (tBB + j)) (sigOf (rd s.M) sBB)) := by
  simp only [bothChildrenB, semXIR_seq]
  have wN : WF (.blk [.const bOutN (toWord 2)]) := by simp +decide [WF, Prim.dst, bOutN]
  have iN := inv_sem I wN hM
  have zN := size_sem I (.blk [.const bOutN (toWord 2)]) s
  have hNo : (semXIR I (.blk [.const bOutN (toWord 2)]) s).o = s.o := by rw [sem_blk']
  have hNn : rd (semXIR I (.blk [.const bOutN (toWord 2)]) s).M bOutN = toWord 2 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    exact rd_set_self (by have := hM.1; simp only [bOutN, regs] at *; omega)
  have gN : ∀ x, regs ≤ x → rd (semXIR I (.blk [.const bOutN (toWord 2)]) s).M x = rd s.M x :=
    fun x hx => rd_blk_of_not_dst I _ s (by simp only [List.mem_singleton, forall_eq, Prim.dst, bOutN, regs] at hx ⊢; omega)
  generalize semXIR I (.blk [.const bOutN (toWord 2)]) s = sN at iN zN hNo hNn gN
  rw [loopK_eq I childIterB sN iN (by decide) (by decide) (by decide) hNn,
    toNat_toWord (show 2 < 2 ^ 64 by norm_num)]
  let sE : St := ⟨entryK bOutC bOutN (toWord 2) sN.M, sN.o⟩
  have iE : Inv sE.M := inv_entryK iN (by decide)
  have zE : sE.M.size = sN.M.size := size_entryK ..
  have hEc : rd sE.M bOutC = toWord 2 := entryK_count iN (by decide) (by decide) (by decide) hNn
  have gE : ∀ x, regs ≤ x → rd sE.M x = rd s.M x := fun x hx =>
    (entryK_frame _ (by simp only [bOutC, regs] at *; omega) (by simp only [cTmp, regs] at *; omega)).trans (gN x hx)
  obtain ⟨eA, gA, cA, iA⟩ := childIterB_sem_at I sE iE (by rw [zE, zN]; exact hroom) tBA sBA 2
    (Or.inl rfl) ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩ hEc
  let sA' := decS bOutC (semXIR I childIterB sE)
  have iA' : Inv sA'.M := inv_decS iA (by decide)
  have zA' : sA'.M.size = s.M.size := by rw [size_decS, size_sem, zE, zN]
  have cA' : rd sA'.M bOutC = toWord 1 := rd_decS_self iA (by decide) cA (by norm_num)
  have gA' : ∀ x, regs ≤ x → (x < tB6 ∨ tB6 + halfStrideB ≤ x) → x < canonicalBase → rd sA'.M x = rd s.M x :=
    fun x hx hn hc' => (rd_decS (by simp only [bOutC, regs] at *; omega) _).trans ((gA x hx hn hc').trans (gE x hx))
  obtain ⟨eB, -, -, -⟩ := childIterB_sem_at I sA' iA' (by rw [zA']; exact hroom) tBB sBB 1
    (Or.inr rfl) ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩⟩ cA'
  have hAeq : storedLeft (fun j => rd sE.M (tBA + physicalWord j)) (fun j => rd sE.M (tBA + j)) (sigOf (rd sE.M) sBA) =
      storedLeft (fun j => rd s.M (tBA + physicalWord j)) (fun j => rd s.M (tBA + j)) (sigOf (rd s.M) sBA) := by
    unfold storedLeft
    rw [sigOf_congr (fun j _ => gE _ (by simp only [regs, sBA]; omega)),
      readTrace6_congr lensD (fun j _ => gE _ (by simp only [regs, tBA]; omega)),
      readTrace6_congr physicalLens (fun j _ => gE _ (by simp only [regs, tBA]; omega))]
  have hBeq : storedLeft (fun j => rd sA'.M (tBB + physicalWord j)) (fun j => rd sA'.M (tBB + j)) (sigOf (rd sA'.M) sBB) =
      storedLeft (fun j => rd s.M (tBB + physicalWord j)) (fun j => rd s.M (tBB + j)) (sigOf (rd s.M) sBB) := by
    unfold storedLeft
    rw [sigOf_congr (fun j hj => gA' _ (by simp only [regs, sBB]; omega) (Or.inl (by simp only [sBB, tB6]; omega))
        (by simp only [sBB, canonicalBase]; omega)),
      readTrace6_congr lensD (fun j hj => gA' _ (by simp only [regs, tBB]; omega)
        (Or.inl (by
          have hp := physicalWord_bounds (size := halfStrideB) (j := j) (by decide) (by rw [lanesD] at hj; simp only [halfStrideB]; omega)
          simp only [tBB, tB6, halfStrideB] at hp ⊢; omega))
        (by
          have hp := physicalWord_bounds (size := halfStrideB) (j := j) (by decide) (by rw [lanesD] at hj; simp only [halfStrideB]; omega)
          simp only [tBB, canonicalBase, halfStrideB] at hp ⊢; omega)),
      readTrace6_congr physicalLens (fun j hj => gA' _ (by simp only [regs, tBB]; omega)
        (Or.inl (by rw [physicalLens_size] at hj; simp only [tBB, tB6]; omega))
        (by rw [physicalLens_size] at hj; simp only [tBB, canonicalBase]; omega))]
  -- The two iterations and the outputs by generic equations, so that each `change` below is syntactic.
  have it2 : ∀ (f : St → St) (c : ℕ) (x : St), iterL f c 2 x = decS c (f (decS c (f x))) := fun _ _ _ => rfl
  have dO : ∀ (c : ℕ) (x : St), (decS c x).o = x.o := fun _ _ => rfl
  rw [it2, dO]
  change (semXIR I childIterB sA').o.toList = _
  rw [eB]
  change (decS bOutC (semXIR I childIterB sE)).o.toList ++ _ = _
  rw [dO, eA]
  change sN.o.toList ++ _ ++ _ = _
  rw [hNo, hAeq, hBeq]

/-- **`nodeOutIRB_sem`**: on a tape with `n` at word 7, `h` at words 8–11 and `c'` at words 12–15, appends
the node witness's words (both `storedLeft` children from `tBA/sBA` and `tBB/sBB`). -/
theorem nodeOutIRB_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hroom : canonicalBase + streamWords ≤ s.M.size) (c' h : Digest) (n : ℕ)
    (hc : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2 ^ 64) :
    (semXIR I nodeOutIRB s).o.toList = s.o.toList ++ witWords (.node c' (leafStmt h n)
      (storedLeft (fun j => rd s.M (tBA + physicalWord j)) (fun j => rd s.M (tBA + j)) (sigOf (rd s.M) sBA))
      (storedLeft (fun j => rd s.M (tBB + physicalWord j)) (fun j => rd s.M (tBB + j)) (sigOf (rd s.M) sBB))) := by
  simp only [nodeOutIRB, semXIR_seq]
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have z1 := size_sem I (emit6IR (toWord 1)) s
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 z1 g1
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 12) (n := 4) (by norm_num)
  have z2 := size_sem I (tcp6IR 12 4) s1
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 12 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢; omega) (by simp only [oP6, regs] at hx ⊢; omega)
      (by simp only [oN6, regs] at hx ⊢; omega) (by simp only [oC6, regs] at hx ⊢; omega)
      (by simp only [cTmp, regs] at hx ⊢; omega)
  generalize semXIR I (tcp6IR 12 4) s1 = s2 at e2 i2 z2 g2
  obtain ⟨e3, g3⟩ := leafStmtIR_sem I s2 i2 h n hh hn hn64 (by norm_num) (by norm_num)
  have i3 := inv_sem I (wf_leafStmtIR 8 7) i2
  have z3 := size_sem I (leafStmtIR 8 7) s2
  generalize semXIR I (leafStmtIR 8 7) s2 = s3 at e3 i3 z3 g3
  have G3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx => (g3 x hx).trans ((g2 x hx).trans (g1 x hx))
  rw [bothChildrenB_sem I s3 i3 (by rw [z3, z2, z1]; exact hroom), e3, e2, e1, hc]
  have hAeq : storedLeft (fun j => rd s3.M (tBA + physicalWord j)) (fun j => rd s3.M (tBA + j)) (sigOf (rd s3.M) sBA) =
      storedLeft (fun j => rd s.M (tBA + physicalWord j)) (fun j => rd s.M (tBA + j)) (sigOf (rd s.M) sBA) := by
    unfold storedLeft
    rw [sigOf_congr (fun j _ => G3 _ (by simp only [regs, sBA]; omega)),
      readTrace6_congr lensD (fun j _ => G3 _ (by simp only [regs, tBA]; omega)),
      readTrace6_congr physicalLens (fun j _ => G3 _ (by simp only [regs, tBA]; omega))]
  have hBeq : storedLeft (fun j => rd s3.M (tBB + physicalWord j)) (fun j => rd s3.M (tBB + j)) (sigOf (rd s3.M) sBB) =
      storedLeft (fun j => rd s.M (tBB + physicalWord j)) (fun j => rd s.M (tBB + j)) (sigOf (rd s.M) sBB) := by
    unfold storedLeft
    rw [sigOf_congr (fun j _ => G3 _ (by simp only [regs, sBB]; omega)),
      readTrace6_congr lensD (fun j _ => G3 _ (by simp only [regs, tBB]; omega)),
      readTrace6_congr physicalLens (fun j _ => G3 _ (by simp only [regs, tBB]; omega))]
  rw [hAeq, hBeq]
  simp only [witWords, List.append_assoc, List.cons_append, List.nil_append]

/-! ## From the heap to the witness (`M = 22`) -/

/-- **The heap holds the stack `q`'s half-slots `0..42`** from `colB6` (in particular half-slots 30 and 31). -/
def HeapHoldsB (M : Mem) (q : Stack) : Prop := ∀ w < 43 * halfStrideB, rd M (colB6 + w) = stW q w

/-- **The output's witness is the stack's.** -/
theorem out_witOfB {M : Mem} {q : Stack} (hH : HeapHoldsB M q) (x : Hdr) :
    Wit.node x.c' (leafStmt x.h x.n.toNat)
      (storedLeft (fun j => rd M (tBA + physicalWord j)) (fun j => rd M (tBA + j)) (sigOf (rd M) sBA))
      (storedLeft (fun j => rd M (tBB + physicalWord j)) (fun j => rd M (tBB + j)) (sigOf (rd M) sBB)) =
    witOfB x q := by
  have hl : ∀ k, k < 43 → ∀ tB sB, tB = colB6 + k * halfStrideB → sB = tB + 31 * 2 ^ 11 →
      storedLeft (fun j => rd M (tB + physicalWord j)) (fun j => rd M (tB + j)) (sigOf (rd M) sB) = childB q k := by
    intro k hk tB sB htB hsB
    subst htB hsB
    unfold childB storedLeft
    have hraw : readTrace6 lensD (fun j => rd M (colB6 + k * halfStrideB + physicalWord j)) =
        readTrace6 lensD (fun j => stW q (k * halfStrideB + physicalWord j)) := by
      refine readTrace6_congr lensD fun j hj => ?_
      have hp := physicalWord_bounds (size := halfStrideB) (j := j) (by decide)
        (by rw [lanesD] at hj; simp only [halfStrideB]; omega)
      rw [Nat.add_assoc, hH _ (by simp only [halfStrideB] at hp ⊢; omega)]
    have hphys : readTrace6 physicalLens (fun j => rd M (colB6 + k * halfStrideB + j)) =
        readTrace6 physicalLens (fun j => stW q (k * halfStrideB + j)) := by
      refine readTrace6_congr physicalLens fun j hj => ?_
      rw [physicalLens_size] at hj
      rw [Nat.add_assoc, hH _ (by simp only [halfStrideB] at *; omega)]
    have hsig : sigOf (rd M) (colB6 + k * halfStrideB + 31 * 2 ^ 11) =
        sigOf (stW q) (k * halfStrideB + 31 * 2 ^ 11) := by
      refine sigOf_congr fun j hj => ?_
      rw [Nat.add_assoc, Nat.add_assoc, hH _ (by simp only [halfStrideB] at *; omega), ← Nat.add_assoc]
    simp only [hraw, hphys, hsig]
  rw [witOfB, hl 30 (by norm_num) tBA sBA rfl rfl, hl 31 (by norm_num) tBB sBB rfl rfl]

/-- The shape-B witness's words (`decodeWit` reads it back). -/
theorem decodeWit_witOfB (x : Hdr) (q : Stack) : decodeWit (witWords (witOfB x q)) = some (witOfB x q) :=
  decodeWit_witWords _ (fits_witOfB x q)

end Lvm6.XB
