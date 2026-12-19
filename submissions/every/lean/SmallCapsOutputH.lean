-- New for every H(0) (Δ6 step 6): the H(0) output law (← `layeredOut_held`, `decoded_descent`): the stack readers
-- of `Lvm6CertRead` (copies, gate-tainted there), the held leaf and right child, the H(0) witness fits
-- (`layeredWitFitsH`), and `outLawH_of`: the leader's output shape with a left-child emitter `emit` meeting
-- `EmitLawH` meets `OutLawH`.
-- Δ6 swap: the leader modules named here as sources (`Lvm6CertRead`) were removed in the swap.
import SmallCapsDescentH
import SmallCapsChildAccH
import SmallCapsAnswerEncoding
import SmallCapsReorder
import Lvm6XNode
import Lvm6XChild
import Lvm6XLeaf
import Lvm6XBridge
import LvmXKeccak
import Lvm6StmtTree
import Lvm6NodeReaders
import Lvm6NodeChild

set_option autoImplicit false
set_option maxRecDepth 25000

/-! ## The stack readers (copies of `Lvm6CertRead`'s) -/

namespace Lvm6.Cert

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.QSig Lvm.Wots
open Lvm6.X (stride6 sigOf sigLeaf6)

/-- The stream lanes as the extractor reads them (`Ws`, a copy): window word `45 · 2^16 + u`. -/
def WsH (q : Stack) (u : ℕ) : Word := Lvm6.X.stW q (45 * 2 ^ 16 + u)

/-- The two stream-word readers agree (`stW_bridge`, a copy). -/
theorem stW_bridgeH (q : Stack) (j : ℕ) : (Lvm6.Node.Asm.stW q j).val.toBitVec = WsH q j := by
  unfold Lvm6.Node.Asm.stW WsH Lvm6.X.stW
  rw [show QD.streamIdx j = 45 * 2 ^ 16 + j by simp only [QD.streamIdx, QD.recSlot]; omega]
  rfl

/-- The stack's stream words (`wsS_eq`, a copy). -/
theorem wsS_eqH (q : Stack) : Lvm6.Node.Asm.wsS q = (List.range (2 ^ 16)).map (WsH q) :=
  List.map_congr_left fun j _ => stW_bridgeH q j

/-- A digest read off cells is the digest of the words (`digAt_eq_digW`, a copy). -/
theorem digAt_eq_digWH {v : ℕ → FK} {W : ℕ → Word} {a b : ℕ} (h : ∀ l < 4, (v (a + l)).val.toBitVec = W (b + l)) :
    digAt v a = Lvm.X.digW (Lvm.X.wsAt W b 4) := by
  refine Vector.ext fun k hk => ?_
  simp only [digAt, Lvm.X.digW, Vector.getElem_ofFn]
  rw [digOfW_get _ hk, byteW_toNat _ (Nat.mod_lt _ (by norm_num)), ← wordByte_eq_getD, wordByte]
  have hj : k / 8 < 4 := by omega
  simp only [Lvm.X.wsAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, ← h _ hj]
  rfl

/-- The two signature readers agree (`sigOf_eq_sigAt'`, a copy). -/
theorem sigOf_eq_sigAtH {v : ℕ → FK} {W : ℕ → Word} {a b : ℕ}
    (h : ∀ t < 597, (v (a + t)).val.toBitVec = W (b + t)) : sigOf W b = sigAt' v a := by
  have hd : ∀ o, o + 4 ≤ 597 → digAt v (a + o) = Lvm.X.digW (Lvm.X.wsAt W (b + o) 4) := fun o ho =>
    digAt_eq_digWH fun l hl => by simpa only [Nat.add_assoc] using h (o + l) (by omega)
  have e1 : (W b).toNat = (v a).val.toNat := by
    have h0 := h 0 (by norm_num)
    simp only [Nat.add_zero] at h0
    rw [← h0]
    rfl
  have e2 : ((List.range wotsLen).map fun e => Lvm.X.digW (Lvm.X.wsAt W (b + 1 + 4 * e) 4)) =
      (List.range wotsLen).map fun i => digAt v (a + 1 + 4 * i) := by
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    rw [Nat.add_assoc a, Nat.add_assoc b, hd (1 + 4 * i) (by simp only [wotsLen] at this; omega)]
  have e3 : ((List.range sigHeight).map fun e => Lvm.X.digW (Lvm.X.wsAt W (b + 1 + 4 * wotsLen + 4 * e) 4)) =
      (List.range sigHeight).map fun t => digAt v (a + 533 + 4 * t) := by
    refine List.map_congr_left fun t ht => ?_
    have := List.mem_range.mp ht
    rw [show b + 1 + 4 * wotsLen + 4 * t = b + (533 + 4 * t) by simp only [wotsLen]; omega, Nat.add_assoc a,
      hd (533 + 4 * t) (by simp only [sigHeight] at this; omega)]
  rw [sigOf, sigAt', e1, e2, e3]

/-- The signature cells are the stream words (`sigV_bridge`, a copy). -/
theorem sigV_bridgeH (q : Stack) (o t : ℕ) :
    (Lvm6.Node.Asm.sigV q (Lvm6.Node.Dep.sgC + o + t)).val.toBitVec = WsH q (QD.sB + o + t) := by
  rw [Lvm6.Node.Asm.sigV, stW_bridgeH, show Lvm6.Node.Dep.sgC + o + t - Lvm6.Node.Dep.sgC = o + t by omega,
    Nat.add_assoc]

/-- **`σ'`**: the extractor's child-signature reader is the node theorem's (`sigOf_child`, a copy). -/
theorem sigOf_childH (q : Stack) :
    sigOf (Lvm6.X.stW q) (45 * 2 ^ 16 + 31 * 2 ^ 11) = Lvm6.Node.Asm.σOfS q := by
  rw [Lvm6.Node.Asm.σOfS]
  refine sigOf_eq_sigAtH fun t _ => ?_
  have := sigV_bridgeH q 0 t
  rw [Nat.add_zero, Nat.add_zero] at this
  rw [this, WsH, QD.sB, show 45 * 2 ^ 16 + (31 * 2 ^ 11 + t) = 45 * 2 ^ 16 + 31 * 2 ^ 11 + t by ring]

/-- **The leaf signature**: the extractor's `sigLeaf6` is the node theorem's `σlOfS` (`sigLeaf6_eq`, a copy). -/
theorem sigLeaf6_eqH (q : Stack) : sigLeaf6 q = Lvm6.Node.Asm.σlOfS q := by
  rw [sigLeaf6, Lvm6.Node.Asm.σlOfS]
  refine sigOf_eq_sigAtH fun t _ => ?_
  rw [sigV_bridgeH q 597 t, WsH, QD.sB,
    show 45 * 2 ^ 16 + (31 * 2 ^ 11 + 597 + t) = 45 * 2 ^ 16 + 31 * 2 ^ 11 + 597 + t by ring]

end Lvm6.Cert

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Cert
open Lvm.Replay

/-! ## The H(0) witness fits -/

/-- A contribution is at most its query's bytes. -/
theorem contrib6_length_le (tr : Trace) (i : ℕ) (e : Lvm6.Q.PE6) :
    (Lvm6.Q.contrib6 tr i e).length ≤ (qOf tr i).size := by
  have hb : (Lvm.Replay.bl (qOf tr i)).length = (qOf tr i).size := by
    simp only [Lvm.Replay.bl, Array.length_toList]; rfl
  unfold Lvm6.Q.contrib6
  split
  · simp
  · simp only [List.length_drop]; omega
  · simp only [List.length_drop]; omega
  · omega
  · split
    · simp only [List.length_drop]; omega
    · simp only [List.length_take]; omega

/-- **A reassembled proof is at most `C` bytes per plan entry** when every query has at most `C` bytes. -/
theorem reassemble6_size_le (P : List Lvm6.Q.PE6) (tr : Trace) (C : ℕ) (h : ∀ i, (qOf tr i).size ≤ C) :
    (Lvm6.Q.reassemble6 P tr).size ≤ P.length * C := by
  rw [Lvm6.Q.reassemble6, Lvm6.Node.size_mk, Lvm6.Q.bodyTo, List.length_flatMap]
  have := List.sum_le_length_nsmul ((List.range P.length).map fun i =>
    (Lvm6.Q.contrib6 tr i (P.getD i default)).length) C (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact (contrib6_length_le tr i _).trans (h i))
  simpa using this

/-- The queries of a canonical reordering are the trace's (or empty). -/
theorem qOf_toCanonical_le {n : ℕ} {f : ℕ → ℕ} {tr : Trace} {C : ℕ} (h : ∀ e ∈ tr, e.1.size ≤ C) (i : ℕ) :
    (qOf (Multiproof.Plan.toCanonical n f tr) i).size ≤ C := by
  unfold qOf Multiproof.Plan.toCanonical
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < n
  · simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    rw [Array.getD_eq_getD_getElem?]
    by_cases hf : f i < tr.length
    · rw [List.getElem?_toArray, List.getElem?_eq_getElem hf, Option.getD_some]
      exact h _ (List.getElem_mem hf)
    · rw [List.getElem?_toArray, List.getElem?_eq_none (by omega), Option.getD_none]
      exact Nat.zero_le _
  · rw [List.getElem?_map, List.getElem?_eq_none (by simp only [List.length_range]; omega)]
    exact Nat.zero_le _

/-- The H(0) child's trace off a stack is its physical trace. -/
theorem trOfSH_eq (q : Stack) : Lvm6.Node.Asm.trOfSH q = physicalTraceH (Lvm6.Node.Asm.wsS q) := by
  rw [Lvm6.Node.Asm.trOfSH, physicalTraceH, physicalPlanH_eq]

/-- **The H(0) child read off a stack fits the output format.** -/
theorem childFitsH (q : Stack) :
    (childFromPhysicalH (Lvm6.Node.Asm.trOfSH q) (Lvm6.Node.Asm.σOfS q)).Fits := by
  have hlen : (Lvm6.Node.Asm.wsS q).length = 2 ^ 16 := by simp [wsS_eqH]
  have capped := cappedPhysicalH (ws := Lvm6.Node.Asm.wsS q) (by rw [hlen, signedGeometryH]; decide)
  have hraw := reassemble6_size_le Lvm6.Node.P6H (canonicalOrderH (Lvm6.Node.Asm.trOfSH q)) queryCap
    (qOf_toCanonical_le (by rw [trOfSH_eq]; exact capped))
  have hP : Lvm6.Node.P6H.length = 3294 := by rw [show Lvm6.Node.P6H = planP17H from planOfH_P17H_eq, rawCountH]
  have hc : (canonicalOrderH (Lvm6.Node.Asm.trOfSH q)).length = 3294 := by
    rw [canonicalOrderH, Multiproof.Plan.toCanonical_length, rawCountH]
  have sig := sigOf_childH q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (encodeFallback _ _).size < _
    rw [encodeFallback, ByteArray.size_append, concat_digest_size, List.length_map, hc]
    rw [hP] at hraw
    have : queryCap = 2 ^ 20 := rfl
    omega
  · change (Lvm6.Node.Asm.trOfSH q).length < _
    rw [trOfSH_eq, physicalSizeH]
    decide
  · intro e he
    change e ∈ Lvm6.Node.Asm.trOfSH q at he
    rw [trOfSH_eq] at he
    exact (capped e he).trans_lt (by decide)
  · change (Lvm6.Node.Asm.σOfS q).idx < _
    rw [← sig]; simp only [sigOf]; exact BitVec.isLt _
  · change (Lvm6.Node.Asm.σOfS q).ots.length = _
    rw [← sig]; simp only [sigOf, List.length_map, List.length_range]
  · change (Lvm6.Node.Asm.σOfS q).path.length = _
    rw [← sig]; simp only [sigOf, List.length_map, List.length_range]

/-- **The H(0) witness fits the output format** (`layeredWitFits` at H(0)). -/
theorem layeredWitFitsH (x : Hdr) (q : Stack) :
    (witOf6 x q (childFromPhysicalH (Lvm6.Node.Asm.trOfSH q) (Lvm6.Node.Asm.σOfS q)) (Lvm6.Node.Asm.σlOfS q)).Fits := by
  have hl : (blocksOf q).length = 2^17 := length_blocksOfAt 17 q
  unfold witOf6
  split_ifs
  · change (blocksOf q).length < _
    rw [hl]
    decide
  · refine ⟨childFitsH q, ?_⟩
    rw [← sigLeaf6_eqH q]
    unfold Signed.Fits
    refine ⟨?_, by change 0 < 2^64; decide, fun _ he => False.elim (List.not_mem_nil he), ?_, ?_, ?_⟩
    · rw [WitnessSending.size_encode_leaf, hl]
      decide
    · simp only [sigLeaf6, sigOf]; exact BitVec.isLt _
    · simp only [sigLeaf6, sigOf, List.length_map, List.length_range]
    · simp only [sigLeaf6, sigOf, List.length_map, List.length_range]

/-! ## The output with a left-child emitter -/

/-- **What a left-child emitter gives the H(0) output**: on a state with `Inv`, `mem6` words and a heap holding the
stack `q`, `emit` appends the H(0) child read off `q` (`childFromPhysicalH (trOfSH q) (σOfS q)`), keeps the heap from
`regs` below `canonicalBase`, and keeps `Inv` (`emitLeftChild_sem` with `storedLeft_stack`, at H(0)). -/
def EmitLawH (emit : XIR) : Prop :=
  ∀ (I : Array Word) (s : St) (q : Stack), Inv s.M → mem6 ≤ s.M.size → HeapHolds s.M q →
    (semXIR I emit s).o.toList = s.o.toList ++
      RecursionFast.signedWords (childFromPhysicalH (Lvm6.Node.Asm.trOfSH q) (Lvm6.Node.Asm.σOfS q)) ∧
    (∀ j, regs ≤ j → j < canonicalBase → rd (semXIR I emit s).M j = rd s.M j) ∧ Inv (semXIR I emit s).M

/-- The held tree columns are the stack's leaf blocks (`heldLeaf`, a copy). -/
theorem heldLeafH {M : Mem} {q : Stack} (held : HeapHolds M q) :
    xs6 nD (fun m r => rd M (treeColB6+m*treeStride6+r)) = blocksOf q := by
  rw [← xs6_blocksOf q, show nD = 2^17 from rfl]
  refine xs6_congr fun m hm i hi => ?_
  rw [show treeColB6+m*treeStride6+(2^17+i) = colB6+(m*treeStride6+(2^17+i))
    by simp only [treeColB6, colB6, treeStride6]; ring,
    held _ (by simp only [stride6, treeStride6]; omega), stW]
  congr 3
  simp only [treeStride6]
  ring

/-- The held right child is the stack's leaf child (`heldRight`, a copy). -/
theorem heldRightH {M : Mem} {q : Stack} (held : HeapHolds M q) :
    rightOf nD (fun m r => rd M (treeColB6+m*treeStride6+r)) (sigOf (rd M) sLB6) =
      ⟨WitnessSending.encode (.leaf (blocksOf q)), [], Lvm6.Node.Asm.σlOfS q⟩ := by
  have sig : sigOf (rd M) sLB6 = Lvm6.Node.Asm.σlOfS q := by
    rw [← sigLeaf6_eqH q]
    apply sigOf_congr
    intro j hj
    rw [show sLB6+j = colB6+(45*2^16+31*2^11+597+j) by simp only [sLB6, colB6]; ring,
      held _ (by simp only [stride6]; omega)]
  rw [rightOf, heldLeafH held, sig]

attribute [local irreducible] semXIR

/-- **The node output with the emitter `emit`** (`layeredNodeOut_sem` with `emit` for `emitLeftChild`): the tag,
`c'`, the leaf statement, the H(0) child off the held stack and the right child. -/
theorem nodeOutWith_sem (emit : XIR) (he : EmitLawH emit) (I : Array Word) (s : St) (hM : Inv s.M)
    (room : mem6 ≤ s.M.size) {q : Stack} (held : HeapHolds s.M q) (c' h : Digest) (n : Nat)
    (hc : (List.range 4).map (fun j => I.getD (12+j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8+i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2^64) :
    (semXIR I (.seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4) (.seq (leafStmtIR 8 7)
      (.seq emit (rightOutIR nD treeColB6 treeStride6 sLB6))))) s).o.toList =
      s.o.toList ++ witWords (.node c' (leafStmt h n)
        (childFromPhysicalH (Lvm6.Node.Asm.trOfSH q) (Lvm6.Node.Asm.σOfS q))
        (rightOf nD (fun m r => rd s.M (treeColB6+m*treeStride6+r)) (sigOf (rd s.M) sLB6))) := by
  simp only [semXIR_seq]
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢; omega)
  generalize h1 : semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 g1
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 12) (n := 4) (by norm_num)
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 12 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢; omega) (by simp only [oP6, regs] at hx ⊢; omega)
      (by simp only [oN6, regs] at hx ⊢; omega) (by simp only [oC6, regs] at hx ⊢; omega)
      (by simp only [cTmp, regs] at hx ⊢; omega)
  generalize h2 : semXIR I (tcp6IR 12 4) s1 = s2 at e2 i2 g2
  obtain ⟨e3, g3⟩ := leafStmtIR_sem I s2 i2 h n hh hn hn64 (by norm_num) (by norm_num)
  have i3 := inv_sem I (wf_leafStmtIR 8 7) i2
  generalize h3 : semXIR I (leafStmtIR 8 7) s2 = s3 at e3 i3 g3
  have room3 : mem6 ≤ s3.M.size := by
    rw [← h3, size_sem, ← h2, size_sem, ← h1, size_sem]
    exact room
  have all3 (j : Nat) (hj : regs ≤ j) : rd s3.M j = rd s.M j :=
    (g3 j hj).trans ((g2 j hj).trans (g1 j hj))
  have held3 : HeapHolds s3.M q := fun j hj => (all3 _ (by simp only [regs, colB6]; omega)).trans (held j hj)
  obtain ⟨e4, g4, i4⟩ := he I s3 q i3 room3 held3
  generalize semXIR I emit s3 = s4 at e4 i4 g4
  obtain ⟨e5, _, _⟩ := rightOutIR_sem I s4 i4 (n := nD) (colB := treeColB6) (S := treeStride6) (sLB := sLB6)
    (by decide) (by decide) (by decide) (by decide)
  have all4 (j : Nat) (hj : regs ≤ j) (hv : j < canonicalBase) : rd s4.M j = rd s.M j :=
    (g4 j hj hv).trans (all3 j hj)
  have rightEq :
      rightOf nD (fun m r => rd s4.M (treeColB6+m*treeStride6+r)) (sigOf (rd s4.M) sLB6) =
      rightOf nD (fun m r => rd s.M (treeColB6+m*treeStride6+r)) (sigOf (rd s.M) sLB6) := by
    have a : xs6 nD (fun m r => rd s4.M (treeColB6+m*treeStride6+r)) =
        xs6 nD (fun m r => rd s.M (treeColB6+m*treeStride6+r)) := by
      apply xs6_congr
      intro m hm r hr
      apply all4
      · simp only [regs, treeColB6]; omega
      · simp only [canonicalBase, treeColB6, nD, treeStride6] at hr ⊢
        omega
    have b := sigOf_congr (fun j hj => all4 (sLB6+j) (by simp only [regs, sLB6]; omega)
      (by simp only [canonicalBase, sLB6]; omega))
    simp only [rightOf, a, b]
  rw [e5, e4, e3, e2, e1, hc, rightEq]
  simp only [witWords, List.append_assoc, List.cons_append, List.nil_append]

/-- **The H(0) output on a held stack** (`layeredOut_held` with `emit` for `emitLeftChild`): the leader's output
shape appends the H(0) witness of the header `x` and the held stack. -/
theorem layeredOutWith_held (emit : XIR) (he : EmitLawH emit) (I : Array Word) (s : St) (inv : Inv s.M)
    (room : mem6 ≤ s.M.size) {q : Stack} (held : HeapHolds s.M q) (x : Hdr) (header : HdrTape I x) :
    (semXIR I (.seq (readAt rB6 6) (.ite rB6 (.seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4) (.seq (leafStmtIR 8 7)
      (.seq emit (rightOutIR nD treeColB6 treeStride6 sLB6))))) (leafOutIR nD treeColB6 treeStride6))) s).o.toList =
      s.o.toList ++ witWords (witOf6 x q (childFromPhysicalH (Lvm6.Node.Asm.trOfSH q) (Lvm6.Node.Asm.σOfS q))
        (Lvm6.Node.Asm.σlOfS q)) := by
  obtain ⟨hb, hn, hh, hc⟩ := header
  obtain ⟨r1, f1, o1⟩ := readAt_sem I s inv rB6 6 (by decide) (by decide) (by decide) (by decide)
  have i1 := inv_sem I (P := readAt rB6 6) (by simp [readAt, WF, Prim.dst, rA, rB6]) inv
  let s1 := semXIR I (readAt rB6 6) s
  have h1 : HeapHolds s1.M q := fun j hj =>
    (f1 _ (by simp only [regs, colB6]; omega)).trans (held j hj)
  have room1 : mem6 ≤ s1.M.size := by
    dsimp only [s1]
    rw [size_sem]
    exact room
  rw [semXIR_seq, semXIR_ite]
  change (if rd s1.M rB6 = 0 then semXIR I (leafOutIR nD treeColB6 treeStride6) s1
    else semXIR I _ s1).o.toList = _
  by_cases b : x.b = 0
  · have zero : rd s1.M rB6 = 0 := by rw [show rd s1.M rB6 = _ from r1, hb, b]; rfl
    rw [if_pos zero, (leafOutIR_sem I s1 i1 (by decide) (by decide)).1, o1, heldLeafH h1, witOf6, if_pos b]
  · have nz : rd s1.M rB6 ≠ 0 := by
      rw [show rd s1.M rB6 = _ from r1, hb]
      intro h
      have z := congrArg BitVec.toNat h
      rw [toNat_toWord (UInt64.toNat_lt x.b)] at z
      exact b (UInt64.toNat_inj.mp z)
    rw [if_neg nz, nodeOutWith_sem emit he I s1 i1 room1 h1 x.c' x.h x.n.toNat hc hh hn (UInt64.toNat_lt _),
      o1, heldRightH h1, witOf6, if_neg b]

/-- **The H(0) output law from an emitter** (`decoded_descent` at H(0)): the leader's output shape with a
left-child emitter meeting `EmitLawH` meets `OutLawH`. -/
theorem outLawH_of (emit : XIR) (he : EmitLawH emit) :
    OutLawH (.seq (readAt rB6 6) (.ite rB6 (.seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4) (.seq (leafStmtIR 8 7)
      (.seq emit (rightOutIR nD treeColB6 treeStride6 sLB6))))) (leafOutIR nD treeColB6 treeStride6))) := by
  intro I s c x h descended header
  have output := layeredOutWith_held emit he I s descended.inv descended.room descended.witness
    (hdrView P17H x) header
  rw [descended.empty, Array.toList_empty, List.nil_append] at output
  rw [output]
  exact decodeWit_witWords _ (layeredWitFitsH _ _)

end Multiproof.SmallCaps
