-- Shared extractor stages, node output and header layout.
import CompactBVerify
import ShortFrontBMachine
import DynamicPL
import BipartiteBridge
import Lvm6XBClose

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Bip (idxIR4TDyn projectedReadMIRMchgDyn)
open Lvm6.BipBridge (sepChainIdx)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Inner4Ary (planPure4_t7 planLeaf4_t8)
open Lvm6.Inner4Ary.Link4 (reassemble4)
open Lvm6.Inner4Ary.Out
open scoped NNReal ENNReal

theorem log_le_input (c : Digest) (π : Proof) (L : Log) : 5 * L.length ≤ (extractorInput c π L).length := by
  have := length_logEntries L
  rw [tape_eq]
  simp only [List.length_append, logWords, List.length_cons]
  omega

/-! ## Offset mapping from raw `P17B` (`pzB`) to logical front (`frontBytes`) -/

/-- Map a raw `P17B` byte offset in one of the 4 non-opening regions to its logical offset in `front`. -/
def mapRawOff (off : Nat) : Nat :=
  match regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off < stop) with
  | some (start, _, dest) => dest + (off - start)
  | none => off

/-- Compact chain table entry: maps every message offset through `mapRawOff` into the virtual dense prefix. -/
def tabEntBC (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgB p).2), toWord (5 + mapRawOff (msgB p).1 / 8), 0, 0]

def tabBC : List Word := (List.range (nChB + 1)).flatMap tabEntBC

/-- Dynamic-`pL` compact chain scan (`= denseChain (posL |π|) nChB tabBC sd6`). -/
def chainBCDyn : XIR := denseChainDyn nChB tabBC sd6

/-- Dynamic-`pL` MCHG column reader at level `i`. -/
def readPBCDyn (i : Nat) : XIR :=
  projectedReadMIRMchgDyn i (ansB + 4 * sepChainIdx i) bXB pLSlot
    (denseBase + capFrontWord i) (wBB i) (2 ^ htB i) (htB i) 0 (occB i)

def readsIRBCDyn : XIR :=
  .seq (readPBCDyn 0) (.seq (readPBCDyn 1) (readPBCDyn 2))

def bodyIRBCDyn : XIR :=
  .seq resetDenseB (.seq chainBCDyn readsIRBCDyn)

/-- Single exact-size Dynamic-`pL` MCHG compact Shape-B front (zero bucket duplication!). -/
def frontAllBCDyn : XIR :=
  .seq dynPLIR (.seq (idxIR4TDyn bXB pLSlot) (.seq recoverPrefixB (.seq dynPLIR bodyIRBCDyn)))

/-- Map a `fillTabB` copy entry: memory copies (`true`) stay unchanged; proof-tape copies (`false`)
read from the restored logical front in RAM at `denseBase + mapRawOff / 8`. -/
def mapFillEnt (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (true, denseBase + mapRawOff (8 * (e.2.1 - 5)) / 8, e.2.2)

def fillTabBC : List (Bool × Nat × Nat) := fillTabB.map mapFillEnt

def fillIRBC : XIR := cpsIR fillTabBC

private theorem mapRawOff_le {off : Nat} (h : off ≤ pzB) : mapRawOff off ≤ pzB := by
  unfold mapRawOff
  cases hf : regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off < stop) with
  | none => exact h
  | some r =>
    rcases r with ⟨start, stop, dest⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> dsimp only <;> unfold pzB <;> omega

private theorem fillTabB_rd_le {e : Bool × Nat × Nat} (he : e ∈ fillTabB) (hb : e.1 = false) :
    8 * (e.2.1 - 5) ≤ pzB := by
  rw [fillTabB, List.mem_flatMap] at he
  obtain ⟨r, hr, hcp⟩ := he
  have hok := List.all_eq_true.mp fill_okB.2.2.1 r hr
  unfold reqOKB at hok
  generalize XB.srcsB.getD r.1 default = s at hok hcp
  cases s with
  | smp p =>
    simp only [cpOf, List.mem_cons, List.not_mem_nil, or_false] at hcp
    rcases hcp with rfl | rfl <;> simp at hb
  | rd off w =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [cpOf, List.mem_cons, List.not_mem_nil, or_false] at hcp
    rcases hcp with rfl | rfl <;> dsimp only <;> omega
  | cap => cases hok
  | opn => cases hok

theorem fillTabBC_facts :
    fillTabBC.all (cpOK 33554432 67108864) = true ∧
    (fillTabBC.map fun e => e.2.2) = (fillTabB.map fun e => e.2.2) ∧
    fillTabBC.length = 340 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fillTabBC, List.all_eq_true]
    intro e he
    rw [List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    have hok := List.all_eq_true.mp fill_okB.1 e₀ he₀
    cases hb : e₀.1 with
    | true => simpa [mapFillEnt, hb] using hok
    | false =>
      have hle := mapRawOff_le (fillTabB_rd_le he₀ hb)
      simp only [mapFillEnt, hb, Bool.false_eq_true, ↓reduceIte, cpOK, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_true, false_or, decide_eq_true_eq] at hok ⊢
      unfold regs denseBase pzB at *
      omega
  · unfold fillTabBC mapFillEnt
    rw [List.map_map]
    apply List.map_congr_left
    intro ⟨b, src, dst⟩ _
    cases b <;> rfl
  · rw [fillTabBC, List.length_map]; exact fill_okB.2.2.2.2.2.2

/-! ## Compact Step-16 `1-SP` node output (`nodeOutIRBC`: `h` at 6..9, `c'` at 10..13, `n = 2^17`, Pure4 + Leaf4) -/

def leafStmtIRConst (hW : Nat) (nVal : Word) : XIR :=
  .seq (readAt 212 hW) (.seq (readAt 213 (hW + 1)) (.seq (readAt 214 (hW + 2))
    (.seq (readAt 215 (hW + 3)) (.seq (.blk [.const 216 nVal]) (.seq (.blk kcInitPs)
      (.seq (kcRoundsIR RecursionFast.Keccak.rc.toList) (.seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131))))))))))

theorem wf_leafStmtIRConst (hW : Nat) (nVal : Word) : WF (leafStmtIRConst hW nVal) := by
  have h0 : WF (leafStmtIR hW 0) := wf_leafStmtIR hW 0
  unfold leafStmtIR at h0
  unfold leafStmtIRConst
  refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, ?_, h0.2.2.2.2.2⟩
  simp +decide [WF, Prim.dst]

theorem noLoopT_leafStmtIRConst (hW : Nat) (nVal : Word) : NoLoopT (leafStmtIRConst hW nVal) := by
  have h0 : NoLoopT (leafStmtIR hW 0) := noLoopT_leafStmtIR hW 0
  unfold leafStmtIR at h0
  unfold leafStmtIRConst
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, trivial, h0.2.2.2.2.2⟩

theorem lo_leafStmtIRConst (hW : Nat) (nVal : Word) : Lo (leafStmtIRConst hW nVal) := by
  have h0 : Lo (leafStmtIR hW 0) := lo_leafStmtIR hW 0
  unfold leafStmtIR at h0
  unfold leafStmtIRConst
  refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, ?_, h0.2.2.2.2.2⟩
  simp +decide [Lo, Prim.dst, regs]

theorem cost_leafStmtIRConst (hW : Nat) (nVal : Word) (t : Nat) :
    cost (leafStmtIRConst hW nVal) t ≤ cost (leafStmtIR hW 0) t := by
  unfold leafStmtIRConst leafStmtIR
  simp only [cost, readAt, blkSteps, List.length_cons, List.length_nil]
  omega

theorem outs_leafStmtIRConst (hW : Nat) (nVal : Word) (t : Nat) :
    outs (leafStmtIRConst hW nVal) t = 4 := by
  have h0 := outs_leafStmtIR hW 0 t
  unfold leafStmtIR at h0
  unfold leafStmtIRConst
  simp only [outs, readAt, Nat.zero_add] at h0 ⊢
  exact h0

theorem sizeIR_leafStmtIRConst (hW : Nat) (nVal : Word) :
    sizeIR (leafStmtIRConst hW nVal) ≤ sizeIR (leafStmtIR hW 0) := by
  unfold leafStmtIRConst leafStmtIR
  simp only [sizeIR, readAt, blkSteps, List.length_cons, List.length_nil]
  omega

set_option maxRecDepth 8000 in
theorem leafStmtIRConst_sem (I : Array Word) (s : St) (hM : Inv s.M) {hW : Nat} (h : Digest) (n : Nat)
    (hh : ∀ i < 4, I.getD (hW + i) 0 = (packBytes h.toList).getD i 0)
    (_hn64 : n < 2 ^ 64) (hb : hW + 4 < 2 ^ 64) :
    (semXIR I (leafStmtIRConst hW (toWord n)) s).o.toList = s.o.toList ++ packBytes (leafStmt h n).toList ∧
    ∀ y, regs ≤ y → rd (semXIR I (leafStmtIRConst hW (toWord n)) s).M y = rd s.M y := by
  refine ⟨?_, hframe I _ s (lo_leafStmtIRConst hW (toWord n))⟩
  have hr : (212 : Nat) < regs ∧ (213 : Nat) < regs ∧ (214 : Nat) < regs ∧ (215 : Nat) < regs ∧
      (216 : Nat) < regs := by decide
  obtain ⟨e1, o1, z1⟩ := kc_readAt I s hM.1 hr.1 (pos := hW) (by omega)
  obtain ⟨e2, o2, z2⟩ := kc_readAt I _ z1 hr.2.1 (pos := hW + 1) (by omega)
  obtain ⟨e3, o3, z3⟩ := kc_readAt I _ z2 hr.2.2.1 (pos := hW + 2) (by omega)
  obtain ⟨e4, o4, z4⟩ := kc_readAt I _ z3 hr.2.2.2.1 (pos := hW + 3) (by omega)
  set s4 := semXIR I (readAt 215 (hW + 3)) (semXIR I (readAt 214 (hW + 2))
    (semXIR I (readAt 213 (hW + 1)) (semXIR I (readAt 212 hW) s)))
  set s5 := semXIR I (.blk [.const 216 (toWord n)]) s4
  have z5 : regs ≤ s5.M.size := by simp [s5, semXIR, size_runPrims]; exact z4
  have o5 : s5.o = s4.o := rfl
  have e5 : ∀ j, rd s5.M j = if j = 216 then toWord n else rd s4.M j := fun j => by
    have h216 : 216 < s4.M.size := lt_of_lt_of_le hr.2.2.2.2 z4
    simp only [s5, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
    by_cases hj : j = 216
    · subst hj; rw [ite_eq_left rfl, rd_set_self h216]
    · rw [ite_eq_right hj, rd_set_ne (Ne.symm hj)]
  have w : ∀ i, i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 ∨ i = 216 →
      rd s5.M i = upd (upd (upd (upd (upd (rd s.M) 212 (I.getD hW 0)) 213 (I.getD (hW + 1) 0)) 214
        (I.getD (hW + 2) 0)) 215 (I.getD (hW + 3) 0)) 216 (toWord n) i := by
    intro i hi
    rw [e5 i]
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · simp only [s4, e4, e3, e2, e1, upd, rA]; simp
    · simp only [s4, e4, e3, e2, e1, upd, rA]; simp
    · simp only [s4, e4, e3, e2, e1, upd, rA]; simp
    · simp only [s4, e4, e3, e2, e1, upd, rA]; simp
    · simp [upd]
  have w0 : rd s5.M 212 = (packBytes h.toList).getD 0 0 := by
    rw [w 212 (by omega), ← hh 0 (by omega)]; simp [upd]
  have w1 : rd s5.M 213 = (packBytes h.toList).getD 1 0 := by
    rw [w 213 (by omega), ← hh 1 (by omega)]; simp [upd]
  have w2 : rd s5.M 214 = (packBytes h.toList).getD 2 0 := by
    rw [w 214 (by omega), ← hh 2 (by omega)]; simp [upd]
  have w3 : rd s5.M 215 = (packBytes h.toList).getD 3 0 := by
    rw [w 215 (by omega), ← hh 3 (by omega)]; simp [upd]
  have wn : rd s5.M 216 = toWord n := by
    rw [w 216 (by omega)]; simp [upd]
  have hi := kc_init_run (rd s5.M)
  rw [← kc_blk_rd (fun p hp => by have := kcInitPs_dst p hp; omega) I s5 z5, w0, w1, w2, w3, wn] at hi
  have z6 : regs ≤ (semXIR I (.blk kcInitPs) s5).M.size := by rw [size_sem]; exact z5
  have hR := kcRoundsIR_sem I RecursionFast.Keccak.rc.toList _ _ z6 hi.1 hi.2
  rw [Vector.foldl_toList, ← RecursionFast.Keccak.keccakFF] at hR
  simp only [leafStmtIRConst, kc_sem_seq]
  change (semXIR I (.seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131))))
    (semXIR I (kcRoundsIR RecursionFast.Keccak.rc.toList) (semXIR I (.blk kcInitPs) s5))).o.toList = _
  simp only [semXIR_seq, kc_sem_out, Array.toList_push, hR.2, kc_blk_o, o5, s4, o4, o3, o2, o1, leafStmt_kc,
    kc_packBytes_outBytes, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨a0, a1, a2, a3, -⟩ := hR.1
  rw [a0, a1, a2, a3]

/-- **DIET-Wire v2 Step-16 `1-SP` node witness output**: tag `1`, `c'` (tape words `10..13`),
`leafStmt h 131072` (`h` at `6..9`, constant `n = 2^17`),
unpack Copy 0 (`tBA → tB6`) + `child4OutIR pure4OutSpec tB6 sBInner4`,
unpack Copy 1 (`tBB → tB6`) + `child4OutIR leaf4OutSpec tB6 sBInner4`. -/
def nodeOutIRBC : XIR :=
  .seq (emit6IR (toWord 1))
  (.seq (tcp6IR 10 4)
  (.seq (leafStmtIRConst 6 (toWord 131072))
  (.seq (XB.unpackIR XB.tBA tB6)
  (.seq (child4OutIR pure4OutSpec tB6 XB.sBInner4)
  (.seq (XB.unpackIR XB.tBB tB6)
        (child4OutIR leaf4OutSpec tB6 XB.sBInner4))))))

def decBOfC (frontB descB : XIR) : XIR := .seq frontB (.seq descB nodeOutIRBC)

theorem wf_nodeOutIRBC : WF nodeOutIRBC :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIRConst _ _, XB.wf_unpackIR _ _,
    wf_child4OutIR plan4OutOk_pure4 tB6 XB.sBInner4, XB.wf_unpackIR _ _,
    wf_child4OutIR plan4OutOk_leaf4 tB6 XB.sBInner4⟩

theorem noLoopT_nodeOutIRBC : NoLoopT nodeOutIRBC :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIRConst _ _,
    XB.noLoopT_unpackIR _ _, noLoopT_child4OutIR _ _ _, XB.noLoopT_unpackIR _ _,
    noLoopT_child4OutIR _ _ _⟩

theorem cost_nodeOutIRBC (t : Nat) : cost nodeOutIRBC t ≤ 20000000 := by
  have hp := (pure4Out_caps tB6 XB.sBInner4 t).2.2
  have hl := (leaf4Out_caps tB6 XB.sBInner4 t).2.2
  have hu1 := XB.cost_unpackIR XB.tBA tB6 t
  have hu2 := XB.cost_unpackIR XB.tBB tB6 t
  have et : cost (tcp6IR 10 4) t ≤ 100 := by
    simp only [tcp6IR, tcp6Body, cost, blkSteps, List.length_cons, List.length_nil]
    decide
  have ea : cost (leafStmtIRConst 6 (toWord 131072)) t ≤ 1000000 := by
    refine (cost_leafStmtIRConst 6 (toWord 131072) t).trans ?_
    rw [cost_leafStmtIR]; decide
  have e1 : cost (emit6IR (toWord 1)) t ≤ 10 := by
    simp only [emit6IR, cost, blkSteps, List.length_cons, List.length_nil]; decide
  simp only [nodeOutIRBC, cost, hu1, hu2, XB.halfStrideB]
  omega

theorem outs_nodeOutIRBC (t : Nat) : outs nodeOutIRBC t ≤ 210000 := by
  have hp := (pure4Out_caps tB6 XB.sBInner4 t).2.1
  have hl := (leaf4Out_caps tB6 XB.sBInner4 t).2.1
  have ot : outs (tcp6IR 10 4) t = 4 := by
    simp only [tcp6IR, tcp6Body, outs]; decide
  have oh := outs_leafStmtIRConst 6 (toWord 131072) t
  simp only [nodeOutIRBC, outs, emit6IR, XB.outs_unpackIR, ot, oh, Nat.zero_add]
  omega

theorem sizeIR_nodeOutIRBC : sizeIR nodeOutIRBC ≤ 55000 := by
  have hp := (pure4Out_caps tB6 XB.sBInner4 0).1
  have hl := (leaf4Out_caps tB6 XB.sBInner4 0).1
  have h1 : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h2 : sizeIR (tcp6IR 10 4) ≤ 100 := by decide
  have h3 : sizeIR (leafStmtIRConst 6 (toWord 131072)) ≤ 12000 := by
    refine (sizeIR_leafStmtIRConst 6 (toWord 131072)).trans ?_
    rw [sizeIR_leafStmtIR]; decide
  have hu1 := XB.sizeIR_unpackIR XB.tBA tB6
  have hu2 := XB.sizeIR_unpackIR XB.tBB tB6
  simp only [nodeOutIRBC, sizeIR, hu1, hu2]
  omega

set_option maxRecDepth 40000 in
theorem nodeOutIRBC_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hroom : tB6 + XB.halfStrideB ≤ s.M.size) (c' h : Digest)
    (hc : (List.range 4).map (fun j => I.getD (10 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (6 + i) 0 = (packBytes h.toList).getD i 0) :
    (semXIR I nodeOutIRBC s).o.toList = s.o.toList ++ witWords (.node c' (leafStmt h 131072)
      (let tr0 := readTrace6 (blkLens pure4OutSpec.trBlks) (XB.unpackRd s.M XB.tBA)
       ⟨reassemble4 planPure4_t7 tr0, tr0, sigOf (XB.unpackRd s.M XB.tBA) (15 * 2 ^ 11)⟩)
      (let tr1 := readTrace6 (blkLens leaf4OutSpec.trBlks) (XB.unpackRd s.M XB.tBB)
       ⟨reassemble4 planLeaf4_t8 tr1, tr1, sigOf (XB.unpackRd s.M XB.tBB) (15 * 2 ^ 11)⟩)) := by
  simp only [nodeOutIRBC, semXIR_seq]
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have z1 := size_sem I (emit6IR (toWord 1)) s
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 z1 g1
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 10) (n := 4) (by norm_num)
  have z2 := size_sem I (tcp6IR 10 4) s1
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 10 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢; omega) (by simp only [oP6, regs] at hx ⊢; omega)
      (by simp only [oN6, regs] at hx ⊢; omega) (by simp only [oC6, regs] at hx ⊢; omega)
      (by simp only [cTmp, regs] at hx ⊢; omega)
  generalize semXIR I (tcp6IR 10 4) s1 = s2 at e2 i2 z2 g2
  obtain ⟨e3, g3⟩ := leafStmtIRConst_sem I s2 i2 h 131072 hh (by decide) (by decide)
  have i3 := inv_sem I (wf_leafStmtIRConst 6 (toWord 131072)) i2
  have z3 := size_sem I (leafStmtIRConst 6 (toWord 131072)) s2
  generalize semXIR I (leafStmtIRConst 6 (toWord 131072)) s2 = s3 at e3 i3 z3 g3
  have G3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx => (g3 x hx).trans ((g2 x hx).trans (g1 x hx))
  have hsz3 : tB6 + XB.halfStrideB ≤ s3.M.size := by rw [z3, z2, z1]; exact hroom
  obtain ⟨u4a, u4b, i4, o4⟩ := XB.unpackIR_sem I s3 i3 (src := XB.tBA) (dst := tB6)
    (by decide) (by decide) (by decide) (by decide) hsz3 (Or.inr (by decide))
  have z4 := size_sem I (XB.unpackIR XB.tBA tB6) s3
  generalize semXIR I (XB.unpackIR XB.tBA tB6) s3 = s4 at u4a u4b i4 o4 z4
  obtain ⟨e5, g5, i5⟩ := child4OutIR_sem I plan4OutOk_pure4 s4 i4 (tB := tB6) (sB := XB.sBInner4)
    (by decide) (by decide) (by decide) (by decide)
  have z5 := size_sem I (child4OutIR pure4OutSpec tB6 XB.sBInner4) s4
  generalize semXIR I (child4OutIR pure4OutSpec tB6 XB.sBInner4) s4 = s5 at e5 g5 i5 z5
  have hAeq :
      let tr4 := readTrace6 (blkLens pure4OutSpec.trBlks) (fun u => rd s4.M (tB6 + u))
      (⟨reassemble4 planPure4_t7 tr4, tr4, sigOf (rd s4.M) XB.sBInner4⟩ : Signed) =
      let tr0 := readTrace6 (blkLens pure4OutSpec.trBlks) (XB.unpackRd s.M XB.tBA)
      ⟨reassemble4 planPure4_t7 tr0, tr0, sigOf (XB.unpackRd s.M XB.tBA) (15 * 2 ^ 11)⟩ := by
    have hrw : ∀ j < XB.halfStrideB, rd s4.M (tB6 + j) = XB.unpackRd s.M XB.tBA j := fun j hj => by
      rw [u4a j hj]; unfold XB.unpackRd
      rw [G3 _ (by simp only [regs, XB.tBA]; omega), G3 _ (by simp only [regs, XB.tBA]; omega)]
    have htrEq : readTrace6 (blkLens pure4OutSpec.trBlks) (fun u => rd s4.M (tB6 + u)) =
        readTrace6 (blkLens pure4OutSpec.trBlks) (XB.unpackRd s.M XB.tBA) :=
      readTrace6_congr _ fun j hj => hrw j (by
        have hTot : 6 + lanesOf (blkLens pure4OutSpec.trBlks) = 19758 :=
          (plan4OutFacts_of_ok plan4OutOk_pure4).hTot
        simp only [XB.halfStrideB] at hj ⊢; omega)
    have hsigEq : sigOf (rd s4.M) XB.sBInner4 = sigOf (XB.unpackRd s.M XB.tBA) (15 * 2 ^ 11) :=
      sigOf_congr fun j hj => by
        rw [show XB.sBInner4 + j = tB6 + (15 * 2 ^ 11 + j) by simp only [XB.sBInner4, tB6]; omega]
        exact hrw _ (by simp only [XB.halfStrideB]; omega)
    dsimp only
    rw [htrEq, hsigEq]
  obtain ⟨u6a, -, i6, o6⟩ := XB.unpackIR_sem I s5 i5 (src := XB.tBB) (dst := tB6)
    (by decide) (by decide) (by decide) (by decide) (by rw [z5, z4]; exact hsz3) (Or.inr (by decide))
  have z6 := size_sem I (XB.unpackIR XB.tBB tB6) s5
  generalize semXIR I (XB.unpackIR XB.tBB tB6) s5 = s6 at u6a i6 o6 z6
  obtain ⟨e7, -, -⟩ := child4OutIR_sem I plan4OutOk_leaf4 s6 i6 (tB := tB6) (sB := XB.sBInner4)
    (by decide) (by decide) (by decide) (by decide)
  have hBeq :
      let tr6 := readTrace6 (blkLens leaf4OutSpec.trBlks) (fun u => rd s6.M (tB6 + u))
      (⟨reassemble4 planLeaf4_t8 tr6, tr6, sigOf (rd s6.M) XB.sBInner4⟩ : Signed) =
      let tr1 := readTrace6 (blkLens leaf4OutSpec.trBlks) (XB.unpackRd s.M XB.tBB)
      ⟨reassemble4 planLeaf4_t8 tr1, tr1, sigOf (XB.unpackRd s.M XB.tBB) (15 * 2 ^ 11)⟩ := by
    have G5B : ∀ k < 2 * XB.halfStrideB, rd s5.M (XB.tBB + k) = rd s.M (XB.tBB + k) := fun k hk => by
      rw [g5 _ (by simp only [regs, XB.tBB]; omega),
        u4b _ (by simp only [regs, XB.tBB]; omega) (Or.inl (by simp only [XB.tBB, tB6, XB.halfStrideB] at hk ⊢; omega)),
        G3 _ (by simp only [regs, XB.tBB]; omega)]
    have hrw : ∀ j < XB.halfStrideB, rd s6.M (tB6 + j) = XB.unpackRd s.M XB.tBB j := fun j hj => by
      rw [u6a j hj]; unfold XB.unpackRd
      rw [G5B (2 * j) (by simp only [XB.halfStrideB] at hj ⊢; omega),
          Nat.add_assoc, G5B (2 * j + 1) (by simp only [XB.halfStrideB] at hj ⊢; omega), ← Nat.add_assoc]
    have htrEq : readTrace6 (blkLens leaf4OutSpec.trBlks) (fun u => rd s6.M (tB6 + u)) =
        readTrace6 (blkLens leaf4OutSpec.trBlks) (XB.unpackRd s.M XB.tBB) :=
      readTrace6_congr _ fun j hj => hrw j (by
        have hTot : 6 + lanesOf (blkLens leaf4OutSpec.trBlks) = 27024 :=
          (plan4OutFacts_of_ok plan4OutOk_leaf4).hTot
        simp only [XB.halfStrideB] at hj ⊢; omega)
    have hsigEq : sigOf (rd s6.M) XB.sBInner4 = sigOf (XB.unpackRd s.M XB.tBB) (15 * 2 ^ 11) :=
      sigOf_congr fun j hj => by
        rw [show XB.sBInner4 + j = tB6 + (15 * 2 ^ 11 + j) by simp only [XB.sBInner4, tB6]; omega]
        exact hrw _ (by simp only [XB.halfStrideB]; omega)
    dsimp only
    rw [htrEq, hsigEq]
  rw [e7, o6, e5, o4, e3, e2, e1, hc, hAeq, hBeq]
  simp only [witWords, List.append_assoc, List.cons_append, List.nil_append]

/-- DIET-Wire v2 tape view of the header: `x.n = 131072`, `h` at tape words `6..9`, `c'` at tape words `10..13`. -/
def HdrTapeC (I : Array Word) (x : Hdr) : Prop :=
  x.n.toNat = 131072 ∧
    (∀ i < 4, I.getD (6 + i) 0 = (packBytes x.h.toList).getD i 0) ∧
    (List.range 4).map (fun j => I.getD (10 + j) 0) = packBytes x.c'.toList

/-- `vk` extracted from a CompactB DIET-Wire v2 proof (`bytes 72..104`). -/
def hdrKey6BC (π : Proof) : Digest :=
  Vector.ofFn fun i => π.data.getD (72 + i.val) 0

end Lvm6.CompactB
