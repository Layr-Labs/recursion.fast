import S2Path
import S2Columns
import S2Rebuild
import S2Scan
import S2Chain
import PackedBundle0333

/-! ## S2Pipeline: 2-layer `S2` probe, collision-free `pull2L` (`120..185`), row-fold check,
`restore2L`, `logIndex2L`, `ingest2L`, `pipeline2L`, `indexed2L`, and full `probe2L_ok` / `batch_decode2L`.
`pull2L` saves `crX` (`121`) into register `184` and uses `185` as tape-address scratch so loading
64 row words into `120..183` (`S2RowFold.rowRegBase = 120`) never collides with `crX`, `crP = 117`,
or `186..255`. -/

namespace Packed674.S2.Pipeline2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
open Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert Lvm6.Balanced
open Lvm6.Balanced.Rows (cursor)
open Lvm6.Balanced.Adaptive.DensePruning
open LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Packed674.Machine Packed674.S2 Packed674.S2.RowFold2L Packed674.S2.Decoder2L Packed674.S2.Replay2L
open Packed674.S2.Path2L Packed674.S2.JointScan2L Packed674.S2.TrialRows2L Packed674.S2.JointInput2L
open Packed674.S2.Input2L
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000

/-! ### 1. Collision-free 64-word `pull2L` (`120..185`, preserves `crP=117` and `≥ 186`) -/

def pullBody2L (bytes : Nat) : Nat → XIR
  | 0 => .blk []
  | n + 1 => .seq (pullBody2L bytes n)
      (if 8 * n < bytes then .seq (.blk [.const 185 (toWord (1 + n)), .op .add 185 184 185])
        (.input (120 + n) 185) else .blk [.const (120 + n) 0])

def pull2L (bytes : Nat) : XIR :=
  .seq (.blk [.op .or 184 crX crX]) (pullBody2L bytes 64)

theorem pullBody2L_static (bytes n : Nat) (hn : n ≤ 64) :
    WF (pullBody2L bytes n) ∧ Lo (pullBody2L bytes n) ∧ NoLoopT (pullBody2L bytes n) ∧
    hasOut (pullBody2L bytes n) = false ∧
    (∀ z, z < 120 ∨ 186 ≤ z ∨ z = 184 → ¬ Writes (pullBody2L bytes n) z) ∧
    sizeIR (pullBody2L bytes n) ≤ 1 + 6 * n ∧ ∀ t, cost (pullBody2L bytes n) t ≤ 1 + 6 * n := by
  induction n with
  | zero =>
    refine ⟨by simp [pullBody2L, WF], by simp [pullBody2L, Lo], by simp [pullBody2L, NoLoopT],
      by simp [pullBody2L, hasOut], by intro z _; simp [pullBody2L, Writes],
      by simp [pullBody2L, sizeIR, blkSteps], by intro t; simp [pullBody2L, cost, blkSteps]⟩
  | succ n ih =>
    obtain ⟨hw, hl, hnl, ho, hnw, hsz, hct⟩ := ih (by omega)
    by_cases live : 8 * n < bytes
    · refine ⟨by simp [pullBody2L, live, WF, Prim.dst, hw]; omega,
        by simp [pullBody2L, live, Lo, Prim.dst, regs, hl]; omega,
        by simp [pullBody2L, live, NoLoopT, hnl],
        by simp [pullBody2L, live, hasOut, ho],
        fun z hz => by simp [pullBody2L, live, Writes, Prim.dst, hnw z hz]; omega,
        by simp [pullBody2L, live, sizeIR, blkSteps]; omega,
        fun t => by have := hct t; simp [pullBody2L, live, cost, blkSteps]; omega⟩
    · refine ⟨by simp [pullBody2L, live, WF, Prim.dst, hw]; omega,
        by simp [pullBody2L, live, Lo, Prim.dst, regs, hl]; omega,
        by simp [pullBody2L, live, NoLoopT, hnl],
        by simp [pullBody2L, live, hasOut, ho],
        fun z hz => by simp [pullBody2L, live, Writes, Prim.dst, hnw z hz]; omega,
        by simp [pullBody2L, live, sizeIR, blkSteps]; omega,
        fun t => by have := hct t; simp [pullBody2L, live, cost, blkSteps]; omega⟩

theorem pull2L_static (bytes : Nat) :
    WF (pull2L bytes) ∧ Lo (pull2L bytes) ∧ NoLoopT (pull2L bytes) ∧
    hasOut (pull2L bytes) = false ∧
    (∀ z, z < 120 ∨ 186 ≤ z → ¬ Writes (pull2L bytes) z) ∧
    sizeIR (pull2L bytes) ≤ 390 ∧ ∀ t, cost (pull2L bytes) t ≤ 390 := by
  obtain ⟨hw, hl, hnl, ho, hnw, hsz, hct⟩ := pullBody2L_static bytes 64 le_rfl
  refine ⟨⟨by simp +decide [WF, Prim.dst], hw⟩,
    ⟨by simp +decide [Lo, Prim.dst, regs], hl⟩,
    ⟨trivial, hnl⟩,
    by simp [pull2L, hasOut, ho],
    fun z hz => by
      have h1 := hnw z (by omega)
      simp [pull2L, Writes, Prim.dst, h1]; omega,
    by simp [pull2L, sizeIR, blkSteps]; omega,
    fun t => by have := hct t; simp [pull2L, cost, blkSteps]; omega⟩

theorem pullBody2L_sem (bytes : Nat) (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    (n : Nat) (hn : n ≤ 64) (i : Nat) (hi : i ≠ 185) :
    rd (semXIR I (pullBody2L bytes n) s).M i =
    if 120 ≤ i ∧ i < 120 + n then (if 8 * (i - 120) < bytes then Rows.tape I (rd s.M 184) (i - 120) else 0)
    else rd s.M i := by
  induction n generalizing i with
  | zero => simp [pullBody2L, semXIR, runPrims]
  | succ n ih =>
    let t := semXIR I (pullBody2L bytes n) s
    let a : List Prim := [.const 185 (toWord (1 + n)), .op .add 185 184 185]
    let u := semXIR I (.blk a) t
    have ht : regs ≤ t.M.size := by unfold t; rw [size_sem]; exact hs
    have hx : rd t.M 184 = rd s.M 184 := by
      have := ih (by omega) 184 (by decide)
      rw [ite_eq_right (by omega)] at this
      exact this
    have hu : rd u.M = upd (rd t.M) 185 (rd s.M 184 + toWord (1 + n)) := by
      unfold u
      rw [kc_blk_rd (by simp [a, Prim.dst]) I t ht]
      funext j
      by_cases hj : j = 185 <;> simp [kcEval, a, kcStep, upd, XOp.eval, hx, hj]
    rw [pullBody2L, semXIR_seq]
    by_cases live : 8 * n < bytes
    · rw [ite_eq_left live]
      change rd (Prim.run u.M (.const (120 + n) (I.getD (rd u.M 185).toNat 0))) i = _
      rw [rd_run_kcStep _ _ (by simp [Prim.dst, u, size_sem]; unfold regs at ht; omega), hu]
      have hu' : upd (rd t.M) 185 (rd s.M 184 + toWord (1 + n)) 185 = rd s.M 184 + toWord (1 + n) := by
        simp [upd]
      rw [hu']
      simp only [kcStep, upd, ite_eq_right hi, t, ih (by omega) i hi]
      split_ifs <;> first | rfl | omega | (unfold Rows.tape; congr 4; omega)
    · rw [ite_eq_right live]
      change rd (Prim.run t.M (.const (120 + n) 0)) i = _
      rw [rd_run_kcStep _ _ (by simp [Prim.dst]; unfold regs at ht; omega)]
      simp only [kcStep, upd, t, ih (by omega) i hi]
      split_ifs <;> first | rfl | omega

theorem pull2L_sem (bytes : Nat) (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    (j : Nat) (hj : j < 64) :
    rd (semXIR I (pull2L bytes) s).M (120 + j) =
      crCpW I (rd s.M crX) bytes j := by
  let u := semXIR I (.blk [.op .or 184 crX crX]) s
  have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs
  have h184 : rd u.M 184 = rd s.M crX := by
    unfold u
    rw [kc_blk_rd (by simp [Prim.dst, crX]) I s hs]
    simp [kcEval, kcStep, upd, XOp.eval, or_self_eval]
  rw [pull2L, semXIR_seq]
  have hb := pullBody2L_sem bytes I u hu 64 le_rfl (120 + j) (by omega)
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, h184] at hb
  exact hb

/-! ### 2. 32-lane (`5`-round) row-fold & checkRow2L semantics -/

theorem lane2L_raw (b : ByteArray) (i : Nat) (hi : i < 32) :
    RowFold2L.lane2L (RowFold.raw b) i = (readE b (16 * i)).toE2 := by
  simp only [RowFold2L.lane2L, RowFold2L.source2L, hi, ite_true, RowFold2L.access2L, RowFold.raw,
    Nat.add_zero, show 8 * (2 * i) = 16 * i by omega, show 8 * (2 * i + 1) = 16 * i + 8 by omega]
  rfl

theorem value2L_fold (z : E2) (j : Nat) (rs : List (Rnd E2))
    (f c : Nat → E2) (h : ∀ i < j, c i = (rs.getD i default).α + (rs.getD i default).β * z) :
    RowFold2L.value2L f c j 0 = Whir.foldRowE (m := 0) z j rs (fun u => f (bitsToNat u)) lane0 := by
  induction j generalizing rs f c with
  | zero => simp [RowFold2L.value2L, Whir.foldRowE, bitsToNat]
  | succ j ih =>
    rw [RowFold2L.value2L_shift, Whir.foldRowE]
    have hc (i : Nat) (hi : i < j) : c (i + 1) =
        (rs.tail.getD i default).α + (rs.tail.getD i default).β * z := by
      rw [h _ (by omega), show rs.tail.getD i default = rs.getD (i + 1) default by cases rs <;> rfl]
    rw [ih rs.tail _ _ hc]
    refine congrArg (fun g => Whir.foldRowE (m := 0) z j rs.tail g lane0) ?_
    funext u
    rw [Sound.bitsToNat_cons, Sound.bitsToNat_cons, h 0 (by omega),
      show rs.getD 0 default = rs.headD default by cases rs <;> rfl]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.zero_add, Nat.add_comm 1]

noncomputable def result2L (x : Word) (cs : Array (FE2 × FE2)) (b : ByteArray) : E2 :=
  (foldRow (RowFold.pointK x) cs (Array.ofFn fun i : Fin 32 => readE b (16 * i.val))).toE2

theorem program2L_sem (k : Fin 2) (cs : Array (FE2 × FE2)) (I : Array Word) (s : St)
    (hs : Inv s.M) (b : ByteArray) (hr : ∀ i < 64, rd s.M (120 + i) = RowFold.raw b i)
    (ch : Challenges2L k cs s.M) :
    let v := semXIR I (program2L k) s
    rdE2 v.M 16 = result2L (rd s.M 186) cs b ∧ ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  let c := fun j => RowFold.factor s.M (challenge2L k j)
  let z : E2 := Quad.C (RowFold.pointK (rd s.M 186)).toBF64
  let rs := cs.toList.map Packed674.roundOf
  have hc (j : Nat) (hj : j < 5) : c j = (rs.getD j default).α + (rs.getD j default).β * z := by
    have hcs : j < cs.size := hj.trans_eq ch.1.symm
    have e : rs.getD j default = Packed674.roundOf cs[j]! := by
      simp [rs, List.getD_eq_getElem?_getD, hcs, getElem!_pos]
    rw [e]
    unfold c RowFold.factor
    rw [(ch.2 _ hj).1, (ch.2 _ hj).2]
    rfl
  have inp : RowFold2L.Input2L k (RowFold.raw b) c s.M := ⟨hr, fun _ _ => rfl⟩
  obtain ⟨hv, hf⟩ := RowFold2L.tree2L_sem k (RowFold.raw b) c I 5 0 16 (by decide) (by decide)
    (by unfold rounds2L; decide) s hs inp
  refine ⟨hv.trans ?_, hf⟩
  rw [value2L_fold z 5 rs _ _ hc, result2L, Packed674.row_eq,
    Packed674.row_fold _ _ 5 (by simp [ch.1]) _ (by simp)]
  refine congrArg (fun g => Whir.foldRowE (m := 0) z 5 rs g lane0) ?_
  funext u
  rw [lane2L_raw _ _ (bitsToNat_lt u), getElem!_pos _ _ (by simpa using bitsToNat_lt u), Array.getElem_ofFn]

theorem checkRow2L_sem (l : Fin 2) (rs : Array (FE2 × FE2)) (P : Polynomial E2) (I : Array Word)
    (s : St) (hs : Inv s.M) (b : ByteArray)
    (hr : ∀ i < 64, rd s.M (120 + i) = RowFold.raw b i) (hc : Challenges2L l rs s.M)
    (ht : Table2L l P s.M) :
    let v := semXIR I (checkRow2L l) s
    (rd v.M 208 ≠ 0 ↔ result2L (rd s.M 186) rs b = P.eval (algebraMap K E2 (rdK s.M 186))) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  let u := semXIR I (program2L l) s
  let v := semXIR I (evaluate2L l) u
  obtain ⟨hh, hf⟩ := program2L_sem l rs I s hs b hr hc
  have hu : Inv u.M := inv_sem I (program2L_good l).1 hs
  have hx : rdK u.M 186 = rdK s.M 186 :=
    congrArg wK (frame I _ s (program2L_good l).1 hs 186 (by decide)
      ((program2L_good l).2.2.2 _ (by unfold RowFold.Keep; omega)))
  have ht' : Table2L l P u.M := by
    refine ⟨ht.1, fun j hj => ?_⟩
    have ha : regs ≤ RowFold.coeffBase + 2 * j := by unfold RowFold.coeffBase regs; omega
    exact (rdE2_of_frame (hf _ ha) (hf _ (by omega))).trans (ht.2 j hj)
  obtain ⟨hv, he, hg⟩ := eval2L_sem l I u hu P ht'
  have keep (i : Nat) (hi : i < 32) (hj : 9 ≤ i) : rd v.M i = rd u.M i :=
    frame I _ u (eval2L_static l).1.1 hu i (by unfold regs; omega)
      ((eval2L_static l).2.2.2 i hj (.inl hi))
  have eq : rdE2 v.M 16 = rdE2 u.M 16 := rdE2_of_frame
    (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
  change rdE2 u.M 16 = _ at hh
  change rdE2 v.M 32 = _ at he
  refine ⟨(RowFold.compare_sem I v hv).trans ?_, fun i hi => ?_⟩
  · rw [eq, hh, he, hx]
  · exact (hframe I RowFold.compareBoth v (by simp [RowFold.compareBoth, Lo, Prim.dst, regs]) i hi).trans
      ((hg i hi).trans (hf i hi))

/-! ### 3. `restore2L`, `Staged2L`, `prime2L`, `locate2L`, `probe2L`, `logIndex2L`, `pipeline2L` -/

theorem header2L_bounds (k : Fin 2) :
    Rows.positions + 65554 ≤ headerAddr2L k ∧ headerAddr2L k + 5 ≤ RowFold.coeffBase ∧
    headerAddr2L k + 5 < 2^64 ∧ regs ≤ headerAddr2L k ∧ headerAddr2L k + 5 ≤ XB.mem6B := by
  fin_cases k <;> decide

def restore2L (k : Fin 2) : XIR :=
  .seq (Machine.reload (headerAddr2L k) crSep)
  (.seq (Machine.reload (headerAddr2L k + 1) 212)
  (.seq (Machine.reload (headerAddr2L k + 2) 213)
  (.seq (Machine.reload (headerAddr2L k + 3) 214) (Machine.reload (headerAddr2L k + 4) 215))))

theorem restore2L_static (k : Fin 2) :
    SafeStage (restore2L k) ∧ LoK (restore2L k) ∧ NoLoopT (restore2L k) ∧ hasOut (restore2L k) = false ∧
    sizeIR (restore2L k) ≤ 40 ∧ (∀ t, cost (restore2L k) t ≤ 40) ∧
    ∀ z ∈ [cursor, 196, 209], ¬ Writes (restore2L k) z := by
  have hw : WF (restore2L k) ∧ NoLoopT (restore2L k) := by
    simp [restore2L, Machine.reload, WF, NoLoopT, Prim.dst, crSep]
  refine ⟨⟨hw.1, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hw.2 s⟩,
    by simp +decide [restore2L, Machine.reload, LoK, Prim.dst, crSep, regs], hw.2,
    by simp [restore2L, Machine.reload, hasOut],
    by simp [restore2L, Machine.reload, sizeIR, blkSteps],
    fun t => by simp [restore2L, Machine.reload, cost, blkSteps],
    fun z hz => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl <;>
        simp +decide [restore2L, Machine.reload, Writes, Prim.dst, crSep, cursor]⟩

theorem restore2L_sem (k : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (restore2L k) s
    Inv t.M ∧ rd t.M crSep = rd s.M (headerAddr2L k) ∧ Layer.savedRoot t.M = storedRoot2L k s.M ∧
      ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  obtain ⟨_, _, ha, hb, _⟩ := header2L_bounds k
  let a := headerAddr2L k
  let u := semXIR I (Machine.reload a crSep) s
  let v := semXIR I (Machine.reload (a + 1) 212) u
  let w := semXIR I (Machine.reload (a + 2) 213) v
  let x := semXIR I (Machine.reload (a + 3) 214) w
  have upper (j : Nat) : regs ≤ a + j := hb.trans (Nat.le_add_right ..)
  obtain ⟨hu, fu⟩ := Machine.reload_sem I s hs a crSep (by unfold a; omega) hb (by decide) (by decide)
  obtain ⟨hv, fv⟩ := Machine.reload_sem I u hu (a + 1) 212 (by unfold a; omega) (upper _) (by decide) (by decide)
  obtain ⟨hw, fw⟩ := Machine.reload_sem I v hv (a + 2) 213 (by unfold a; omega) (upper _) (by decide) (by decide)
  obtain ⟨hx, fx⟩ := Machine.reload_sem I w hw (a + 3) 214 (by unfold a; omega) (upper _) (by decide) (by decide)
  obtain ⟨hy, fy⟩ := Machine.reload_sem I x hx (a + 4) 215 (by unfold a; omega) (upper _) (by decide) (by decide)
  have mem (v : St) (d b : Nat) (hd : d < regs) (j : Nat) :
      rd (semXIR I (Machine.reload b d) v).M (a + j) = rd v.M (a + j) :=
    hframe I _ v (by simp [Machine.reload, Lo, Prim.dst, hd, show 210 < regs by decide]) _ (upper j)
  refine ⟨inv_sem I (restore2L_static k).1.wf hs, ?_, ?_, hframe I _ s
    (by simp [restore2L, Machine.reload, Lo, Prim.dst, crSep, regs])⟩
  · simp only [restore2L, semXIR_seq]
    rw [fy crSep (by decide), ite_eq_right (by decide), fx crSep (by decide), ite_eq_right (by decide),
      fw crSep (by decide), ite_eq_right (by decide), fv crSep (by decide), ite_eq_right (by decide),
      fu crSep (by decide), ite_eq_left rfl]
  · simp only [restore2L, semXIR_seq, Layer.savedRoot, storedRoot2L, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fy 212 (by decide), ite_eq_right (by decide), fx 212 (by decide), ite_eq_right (by decide),
        fw 212 (by decide), ite_eq_right (by decide), fv 212 (by decide), ite_eq_left rfl,
        mem s crSep _ (by decide) 1]
    · rw [fy 213 (by decide), ite_eq_right (by decide), fx 213 (by decide), ite_eq_right (by decide),
        fw 213 (by decide), ite_eq_left rfl, mem u 212 _ (by decide) 2, mem s crSep _ (by decide) 2]
    · rw [fy 214 (by decide), ite_eq_right (by decide), fx 214 (by decide), ite_eq_left rfl,
        mem v 213 _ (by decide) 3, mem u 212 _ (by decide) 3, mem s crSep _ (by decide) 3]
    · rw [fy 215 (by decide), ite_eq_left rfl, mem w 214 _ (by decide) 4,
        mem v 213 _ (by decide) 4, mem u 212 _ (by decide) 4, mem s crSep _ (by decide) 4]

def prime2L (k : Fin 2) : XIR := .seq (restore2L k) Machine.stageRoot

theorem prime2L_static (k : Fin 2) (t : Nat) :
    WF (prime2L k) ∧ LoK (prime2L k) ∧ NoLoopT (prime2L k) ∧ hasOut (prime2L k) = false ∧
    sizeIR (prime2L k) ≤ 55 ∧ cost (prime2L k) t ≤ 55 ∧
    ∀ z ∈ [cursor, 196, 209], ¬ Writes (prime2L k) z := by
  obtain ⟨sr, lor, nlr, hor, szr, ctr, fnr⟩ := restore2L_static k
  refine ⟨⟨sr.wf, by simp +decide [Machine.stageRoot, WF, Prim.dst, rQ0, rQ1, rQ2, rQ3]⟩,
    ⟨lor, by simp +decide [Machine.stageRoot, LoK, Prim.dst, rQ0, rQ1, rQ2, rQ3, regs]⟩,
    ⟨nlr, by simp [Machine.stageRoot, NoLoopT]⟩,
    by simp [prime2L, Machine.stageRoot, hasOut, hor],
    by simp [prime2L, Machine.stageRoot, sizeIR, blkSteps]; omega,
    by have := ctr t; simp [prime2L, Machine.stageRoot, cost, blkSteps]; omega,
    fun z hz => by
      refine not_or.mpr ⟨fnr z hz, ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl <;>
        simp +decide [Machine.stageRoot, Writes, Prim.dst, rQ0, rQ1, rQ2, rQ3, cursor]⟩

def locate2L (k : Fin 2) : XIR :=
  .seq (prime2L k) (leafRoute2L (Replay2L.tree2L k) (path2L (Replay2L.tree2L k) XB.mem6B pLSlot))

def probePrefix2L (k : Fin 2) : XIR :=
  .seq (locate2L k) (.seq Machine.logical (coordinate2L k))

def judge2L (k : Fin 2) : XIR := .seq (pull2L (Replay2L.tree2L k).payloadSize) (checkRow2L k)

def eligible2L (k : Fin 2) : XIR := .seq Machine.flags (.ite 208 (judge2L k) (.blk []))

def probe2L (k : Fin 2) : XIR := .seq (probePrefix2L k) (eligible2L k)

theorem locate2L_static (k : Fin 2) (t : Nat) :
    WF (locate2L k) ∧ LoK (locate2L k) ∧ NoLoopT (locate2L k) ∧ hasOut (locate2L k) = false ∧
    sizeIR (locate2L k) ≤ 22400 ∧ cost (locate2L k) t ≤ 200000 ∧
    ∀ z ∈ [cursor, 196, 209], ¬ Writes (locate2L k) z := by
  let l := Replay2L.tree2L k
  obtain ⟨w, lo, n, o, sz, ct, f⟩ := prime2L_static k t
  obtain ⟨wp, lp, np, op, sp, cp, fp⟩ := prepare2L_static l t
  obtain ⟨w1, l1, n1, o1, _, z1, s1, c1⟩ := path2L_static l XB.mem6B pLSlot l.depth t
  obtain ⟨w2, l2, n2, o2, _, z2, s2, c2⟩ := path2L_static l XB.mem6B pLSlot (l.depth - 1) t
  have hh : l.depth ≤ 25 := by unfold l; fin_cases k <;> decide
  refine ⟨⟨w, wp, w1, w2⟩, ⟨lo, lp, l1, l2⟩, ⟨n, np, n1, n2⟩, ?_, ?_, ?_, ?_⟩
  · simp only [locate2L, leafRoute2L, hasOut, show Replay2L.tree2L k = l from rfl, o, op, o1, o2, Bool.or_self]
  · simp only [locate2L, leafRoute2L, sizeIR, show Replay2L.tree2L k = l from rfl, sp]; omega
  · simp only [locate2L, leafRoute2L, cost, show Replay2L.tree2L k = l from rfl, cp]; omega
  · intro z hz
    have high : 186 ≤ z := by simp [cursor] at hz; omega
    have a := fp z (by unfold crP; omega) (by unfold crOk; omega) (by unfold crK; omega) (by unfold crB; omega)
    exact not_or.mpr ⟨f z hz, not_or.mpr ⟨a, not_or.mpr ⟨z1 z high, z2 z high⟩⟩⟩

theorem probePrefix2L_static (k : Fin 2) (t : Nat) :
    SafeProbe2L (probePrefix2L k) ∧ LoK (probePrefix2L k) ∧ ¬ Writes (probePrefix2L k) 209 ∧
    sizeIR (probePrefix2L k) ≤ 22430 ∧ cost (probePrefix2L k) t ≤ 200030 := by
  obtain ⟨w, lo, n, o, sz, ct, f⟩ := locate2L_static k t
  obtain ⟨⟨wc, _, nc, oc, _, _⟩, sc, cc⟩ := coord2L_static k
  have cl : LoK (coordinate2L k) := by simp [coordinate2L, addresses2L, LoK, Prim.dst, regs]
  have fr (z : Nat) (hz : z ∈ [cursor, 196, 209]) : ¬ Writes (probePrefix2L k) z := by
    have high : 195 ≤ z := by simp [cursor] at hz; omega
    simp [probePrefix2L, Writes, f z hz, Machine.logical, coordinate2L, addresses2L, Prim.dst, crP]
    omega
  refine ⟨⟨⟨w, by simp [Machine.logical, WF, Prim.dst, crP], wc⟩, ⟨n, trivial, nc⟩, ?_,
    fr _ (by simp), fr _ (by simp)⟩, ⟨lo, by simp [Machine.logical, LoK, Prim.dst, regs, crP], cl⟩,
    fr _ (by simp), ?_, ?_⟩
  · simp [probePrefix2L, Machine.logical, hasOut, o, oc]
  · simp [probePrefix2L, Machine.logical, sizeIR, blkSteps, sc]; omega
  · simp [probePrefix2L, Machine.logical, cost, blkSteps, cc]; omega

theorem judge2L_static (k : Fin 2) (t : Nat) :
    WF (judge2L k) ∧ NoLoopT (judge2L k) ∧ hasOut (judge2L k) = false ∧
    sizeIR (judge2L k) ≤ 4850 ∧ cost (judge2L k) t ≤ 4850 + 44 * terms2L k ∧
    ∀ z ∈ [cursor, 196, 209, 187, crP], ¬ Writes (judge2L k) z := by
  obtain ⟨wp, _, np, op, fwp, szp, ctp⟩ := pull2L_static (Replay2L.tree2L k).payloadSize
  obtain ⟨⟨wf, nl, ho, _, _⟩, nw⟩ := checkRow2L_static k
  obtain ⟨ps, pc⟩ := program2L_cost k t
  obtain ⟨_, es, ec, _⟩ := eval2L_static k
  have ht := ec t
  have hu := ctp t
  refine ⟨⟨wp, wf⟩, ⟨np, nl⟩, ?_, ?_, ?_, ?_⟩
  · simp [judge2L, hasOut, op, ho]
  · simp [judge2L, checkRow2L, RowFold.compareBoth, sizeIR, blkSteps, ps, es]; omega
  · simp [judge2L, checkRow2L, RowFold.compareBoth, cost, blkSteps, pc, ht]; omega
  · intro z hz
    refine not_or.mpr ⟨fwp z ?_, nw z ?_ ?_ ?_⟩
    all_goals simp [cursor, crP] at hz; omega

theorem eligible2L_static (k : Fin 2) (t : Nat) :
    SafeProbe2L (eligible2L k) ∧ sizeIR (eligible2L k) ≤ 4900 ∧
    cost (eligible2L k) t ≤ 4900 + 44 * terms2L k ∧
    ∀ z ∈ [209, 187, crP], ¬ Writes (eligible2L k) z := by
  obtain ⟨w, n, o, s, c, f⟩ := judge2L_static k t
  have g (z : Nat) (hz : z ∈ [cursor, 196, 209, 187, crP]) : ¬ Writes (eligible2L k) z := by
    simp [eligible2L, Machine.flags, Writes, Prim.dst, f z hz]
    simp [cursor, crP] at hz
    omega
  refine ⟨⟨?_, ?_, ?_, g _ (by simp), g _ (by simp)⟩, ?_, ?_, ?_⟩
  · simp [eligible2L, Machine.flags, WF, Prim.dst, w]
  · simp [eligible2L, Machine.flags, NoLoopT, n]
  · simp [eligible2L, Machine.flags, hasOut, o]
  · simp [eligible2L, Machine.flags, sizeIR, blkSteps]; omega
  · simp [eligible2L, Machine.flags, cost, blkSteps]; omega
  · intro z hz; exact g z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))

theorem probe2L_static (k : Fin 2) (t : Nat) :
    SafeProbe2L (probe2L k) ∧ sizeIR (probe2L k) ≤ 27350 ∧
    cost (probe2L k) t ≤ 204950 + 44 * terms2L k := by
  obtain ⟨⟨w, n, o, c, a⟩, _, _, sz, ct⟩ := probePrefix2L_static k t
  obtain ⟨⟨w', n', o', c', a'⟩, sz', ct', _⟩ := eligible2L_static k t
  exact ⟨⟨⟨w, w'⟩, ⟨n, n'⟩, by simp [probe2L, hasOut, o, o'], not_or.mpr ⟨c, c'⟩, not_or.mpr ⟨a, a'⟩⟩,
    by simp only [probe2L, sizeIR]; omega, by simp only [probe2L, cost]; omega⟩

/-! ### 4. `logIndex2L`, `load2L`, `ingest2L`, `level2L`, `pipeline2L`, `indexed2L`, `probe_resources2L` -/

def logIndex2L : XIR := .seq dynPLIR (Bip2L.idxIR4TDyn XB.mem6B pLSlot)

theorem index2L_run (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size) :
    let I := (extractorInput c π L).toArray
    BoundsOk I (extractorInput c π L).length logIndex2L s ∧
    Bip2L.SortedT4 (posL π.size) I L
      (fun a => rd (semXIR I logIndex2L s).M (XB.mem6B + a)) := by
  let I := (extractorInput c π L).toArray
  have hπ7 : π.size + 7 < 2 ^ 64 := by unfold outCap at hp; omega
  have hpL60 : posL π.size ≤ 2^60 := by unfold posL; unfold outCap at hp; omega
  have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hpB : pLSlot < XB.mem6B := by decide
  obtain ⟨hM0, hz0, _, hPL0⟩ := dynPLIR_sem I s hInv (by omega) hπ7 hI4
  let s0 := semXIR I dynPLIR s
  have hPL : rd s0.M pLSlot = toWord (posL π.size) := by simpa [s0] using hPL0 pLSlot (by decide)
  have hlog := log_le_input c π L
  have hsz : XB.mem6B + L.length + L.length ≤ s0.M.size := by
    unfold s0; rw [hz0]; unfold mpwX at hMem; omega
  obtain ⟨he, hb⟩ := Bip2L.idxIR4TDyn_eq_and_bounds (bX := XB.mem6B) (pLAddr := pLSlot)
    (pL := posL π.size) (by decide) hpB (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz hPL
  refine ⟨⟨boundsOk_of_noLoopT' noLoop_dynPLIR _, hb⟩, ?_⟩
  dsimp only [logIndex2L, semXIR_seq]
  rw [he]
  exact Bip2L.idxIR4T_sorted (by decide) (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz

theorem index2L_safe : SafeStage logIndex2L :=
  ⟨⟨wf_dynPLIR, Bip2L.wf_idxIR4TDyn _ _⟩, fun c π L s hp hq ht hs hz =>
    (index2L_run c π L s hp hq ht hs hz).1⟩

theorem index2L_static (t : Nat) :
    sizeIR logIndex2L ≤ 824 ∧ hasOut logIndex2L = false ∧ cost logIndex2L t ≤ 2751 + 7600 * t := by
  have h := Bip2L.cost_idxIR4TDyn XB.mem6B pLSlot t
  have a := Bip2L.sizeIR_idxIR4TDyn_le XB.mem6B pLSlot
  simp only [logIndex2L, sizeIR, sizeIR_dynPLIR, hasOut, hasOut_dynPLIR, Bip2L.hasOut_idxIR4TDyn,
    Bool.or_self, cost, cost_dynPLIR]
  refine ⟨?_, trivial, ?_⟩ <;> omega

def load2L (probe restore : Fin 2 → XIR) (k : Fin 2) : XIR :=
  .seq (collect2L k (probe k)) (.seq (restore k) (batch2L k XB.mem6B pLSlot))

def work2L (probe restore : Fin 2 → XIR) (k : Fin 2) (t : Nat) : Nat :=
  JointPrice2L.points k * cost (probe k) t + cost (restore k) t

theorem load2L_static (probe restore : Fin 2 → XIR) (k : Fin 2)
    (hp : SafeProbe2L (probe k)) (hr : SafeStage (restore k)) (ho : hasOut (restore k) = false) :
    SafeStage (load2L probe restore k) ∧ hasOut (load2L probe restore k) = false ∧
    sizeIR (load2L probe restore k) ≤ sizeIR (probe k) + sizeIR (restore k) + 22430 ∧
    ∀ t, cost (load2L probe restore k) t ≤ work2L probe restore k t +
      (37 + JointPrice2L.points k * (52 + 10 * quota2L k) + quota2L k * 201625) := by
  obtain ⟨w, n, o, sz, ct⟩ := collect2L_static k hp
  obtain ⟨w', n', o', sz', _⟩ := batch2L_static k XB.mem6B pLSlot 0
  have a : SafeStage (collect2L k (probe k)) :=
    ⟨w, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' n s⟩
  have b : SafeStage (batch2L k XB.mem6B pLSlot) :=
    ⟨w', fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' n' s⟩
  refine ⟨a.seq (hr.seq b), ?_, ?_, ?_⟩
  · simp only [load2L, hasOut, o, ho, o', Bool.or_self]
  · simp only [load2L, sizeIR, sz]; omega
  · intro t
    have hu := (batch2L_static k XB.mem6B pLSlot t).2.2.2.2
    simp only [load2L, cost, ct, work2L, Nat.mul_add]
    omega

def ingest2L (setup : Fin 2 → XIR) (k : Fin 2) : XIR :=
  .seq (setup k) (load2L probe2L restore2L k)

theorem ingest2L_static (setup : Fin 2 → XIR) (k : Fin 2)
    (hs : SafeStage (setup k)) (ho : hasOut (setup k) = false) :
    SafeStage (ingest2L setup k) ∧ hasOut (ingest2L setup k) = false ∧
    sizeIR (ingest2L setup k) ≤ sizeIR (setup k) + 49900 ∧
    ∀ t, cost (ingest2L setup k) t ≤ cost (setup k) t + (78 +
      JointPrice2L.points k * (205002 + 44 * terms2L k + 10 * quota2L k) + quota2L k * 201625) := by
  obtain ⟨sr, _, _, orr, szr, cr, _⟩ := restore2L_static k
  obtain ⟨hp, szp, _⟩ := probe2L_static k 0
  obtain ⟨hw, oh, sz, ct⟩ := load2L_static probe2L restore2L k hp sr orr
  refine ⟨hs.seq hw, by simp [ingest2L, hasOut, ho, oh], ?_, ?_⟩
  · simp only [ingest2L, sizeIR]; omega
  · intro t
    have hc := ct t
    unfold work2L at hc
    have ht := Nat.mul_le_mul_left (JointPrice2L.points k) (probe2L_static k t).2.2
    have hr := cr t
    simp only [ingest2L, cost]
    rw [show 205002 + 44 * terms2L k + 10 * quota2L k =
      (204950 + 44 * terms2L k) + (52 + 10 * quota2L k) by omega,
      Nat.mul_add (JointPrice2L.points k) (204950 + _)]
    omega

def level2L (i : Fin 2) (ingest : XIR) : XIR :=
  .seq (JointScan2L.scan i.val) (.seq ingest (columns2L i))

def pipeline2L (ingest : Fin 2 → XIR) (finish : XIR) : XIR :=
  .seq (level2L 1 (ingest 1)) (.seq (level2L 0 (ingest 0)) finish)

def indexedIngest2L (loadRows : Fin 2 → XIR) (i : Fin 2) : XIR :=
  if i = 1 then .seq logIndex2L (loadRows i) else loadRows i

def indexed2L (loadRows : Fin 2 → XIR) (finish : XIR) : XIR :=
  pipeline2L (indexedIngest2L loadRows) finish

theorem level2L_safe (i : Fin 2) {p : XIR} (h : SafeStage p) : SafeStage (level2L i p) := by
  have a : SafeStage (JointScan2L.scan i.val) :=
    ⟨(JointScan2L.scan_static _).1, fun c π L s hp _ ht hs _ =>
      JointScan2L.scan_bounds c π L s hs (lt_of_le_of_lt hp (by unfold outCap; decide)) ht _⟩
  obtain ⟨hw, hl, _⟩ := columns2L_static i
  have b : SafeStage (columns2L i) :=
    ⟨hw, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hl s⟩
  exact a.seq (h.seq b)

theorem level2L_outputs (i : Fin 2) (p : XIR) (t : Nat) (h : hasOut p = false) :
    outs (level2L i p) t = 0 := by
  apply no_outputs
  simp only [level2L, hasOut, h, (JointScan2L.scan_static i.val).2.1,
    (columns2L_static i).2.2.1, Bool.or_self]

theorem pipeline2L_resources (ingest : Fin 2 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (ingest i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (ingest i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (ingest 0) + sizeIR (ingest 1) + sizeIR finish ≤ 758570)
    (hc : ∀ t, cost (ingest 0) t + cost (ingest 1) t + cost finish t ≤
      279406257230000 + 7939 * t) :
    TerminalOk (pipeline2L ingest finish) ∧ sizeIR (pipeline2L ingest finish) ≤ 793000 := by
  have safe : SafeStage (pipeline2L ingest finish) :=
    (level2L_safe 1 (hi 1)).seq ((level2L_safe 0 (hi 0)).seq hf)
  refine ⟨⟨safe.wf, safe.bounds, ?_, ?_⟩, ?_⟩
  · intro t
    have hsc := (scans2L t).2
    have hcol := (columns2L_budget t).1
    have rem := hc t
    simp only [pipeline2L, level2L, cost, show (1 : Fin 2).val = 1 from rfl, Fin.val_zero]
    omega
  · intro t
    simp only [pipeline2L, outs, level2L_outputs _ _ _ (ho _), Nat.zero_add]
    exact hout t
  · have hsc := (scans2L 0).1
    have hcol := (columns2L_budget 0).2
    simp only [pipeline2L, level2L, sizeIR, show (1 : Fin 2).val = 1 from rfl, Fin.val_zero]
    omega

theorem indexed2L_resources (loadRows : Fin 2 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (loadRows i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (loadRows i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (loadRows 0) + sizeIR (loadRows 1) + sizeIR finish ≤ 757740)
    (hc : ∀ t, cost (loadRows 0) t + cost (loadRows 1) t + cost finish t ≤
      279406257220000 + 339 * t) :
    TerminalOk (indexed2L loadRows finish) ∧ sizeIR (indexed2L loadRows finish) ≤ 793000 := by
  refine pipeline2L_resources (indexedIngest2L loadRows) finish ?_ hf ?_ hout ?_ ?_
  · intro i
    unfold indexedIngest2L
    split
    · exact index2L_safe.seq (hi i)
    · exact hi i
  · intro i
    unfold indexedIngest2L
    split <;> simp only [hasOut, (index2L_static 0).2.1, ho, Bool.or_self]
  · have := (index2L_static 0).1
    simp only [indexedIngest2L, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, sizeIR]
    omega
  · intro t
    have := (index2L_static t).2.2
    have h := hc t
    simp only [indexedIngest2L, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, cost]
    omega

theorem probe_resources2L (setup : Fin 2 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR finish ≤ 657900)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost finish t ≤
      240000000000000 + 339 * t) :
    TerminalOk (indexed2L (ingest2L setup) finish) ∧
      sizeIR (indexed2L (ingest2L setup) finish) ≤ 793000 := by
  have h (k : Fin 2) := ingest2L_static setup k (hs k) (ho k)
  refine indexed2L_resources _ finish (fun i => (h i).1) hf (fun i => (h i).2.1) hout ?_ ?_
  · have a := (h 0).2.2.1
    have b := (h 1).2.2.1
    omega
  · intro t
    have a := (h 0).2.2.2 t
    have b := (h 1).2.2.2 t
    specialize hc t
    have hp0 : JointPrice2L.points 0 = 27262976 := rfl
    have hp1 : JointPrice2L.points 1 = 10485760 := rfl
    have ht0 : terms2L 0 = 11183 := rfl
    have ht1 : terms2L 1 = 355 := rfl
    have hq0 : quota2L 0 = 11193 := rfl
    have hq1 : quota2L 1 = 365 := rfl
    rw [hp0, ht0, hq0] at a
    rw [hp1, ht1, hq1] at b
    omega

/-! ### 5. End-to-end semantic theorems (`Staged2L`, `select_batch2L`, `batch_decode2L`, `probe2L_ok`) -/

variable {c : Digest} {π : Proof} {L : Log}

structure Staged2L (k : Fin 2) (r : Reader2L c π L) (root : Digest) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  base : r.base = XB.mem6B
  slot : r.slot = pLSlot
  ptr : rd M r.slot = toWord r.start
  index : ∀ a < L.length, rd M (r.base + a) = r.index a
  sep : rd M (headerAddr2L k) = toWord (posE4 r.start L r.cutoff)
  rootWords : storedRoot2L k M = lanes root

theorem Staged2L.keep {k : Fin 2} {r : Reader2L c π L} {root : Digest} {M N : Mem}
    (h : Staged2L k r root M) (sz : M.size ≤ N.size)
    (fr : ∀ a, regs ≤ a → (a < RowFold.coeffBase ∨ XB.mem6B ≤ a) → rd N a = rd M a) :
    Staged2L k r root N := by
  obtain ⟨_, hi, _, lo, _⟩ := header2L_bounds k
  have hlt (j : Nat) (hj : j < 5) : headerAddr2L k + j < RowFold.coeffBase :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hi
  refine ⟨h.mem.trans sz, h.base, h.slot, ?_, ?_, ?_, ?_⟩
  · exact (fr _ r.hs (.inl (by rw [h.slot]; decide))).trans h.ptr
  · intro a ha
    exact (fr _ (r.hb.trans (Nat.le_add_right ..)) (.inr (by rw [h.base]; exact Nat.le_add_right _ _))).trans (h.index a ha)
  · exact (fr _ lo (.inl (by simpa using hlt 0 (by decide)))).trans h.sep
  · have hrw := h.rootWords
    unfold storedRoot2L at hrw ⊢
    rw [fr _ (lo.trans (Nat.le_add_right _ 1)) (.inl (hlt 1 (by decide))),
      fr _ (lo.trans (Nat.le_add_right _ 2)) (.inl (hlt 2 (by decide))),
      fr _ (lo.trans (Nat.le_add_right _ 3)) (.inl (hlt 3 (by decide))),
      fr _ (lo.trans (Nat.le_add_right _ 4)) (.inl (hlt 4 (by decide)))]
    exact hrw

theorem Staged2L.outside {k : Fin 2} {r : Reader2L c π L} {root : Digest} {M N : Mem}
    (h : Staged2L k r root M) (out : Rows.Outside M N) : Staged2L k r root N := by
  obtain ⟨lo, _, _, reg, _⟩ := header2L_bounds k
  have hmem : Rows.positions + 65554 ≤ XB.mem6B := by decide
  refine ⟨h.mem.trans_eq out.1.symm, h.base, h.slot, ?_, ?_, ?_, ?_⟩
  · exact (out.2.2 _ r.hs (.inl (by rw [h.slot]; decide))).trans h.ptr
  · intro a ha
    exact (out.2.2 _ (r.hb.trans (Nat.le_add_right ..)) (.inr (by rw [h.base]; exact hmem.trans (Nat.le_add_right _ _)))).trans (h.index a ha)
  · exact (out.2.2 _ reg (.inr lo)).trans h.sep
  · have hrw := h.rootWords
    unfold storedRoot2L at hrw ⊢
    rw [out.2.2 _ (reg.trans (Nat.le_add_right _ 1)) (.inr (lo.trans (Nat.le_add_right _ 1))),
      out.2.2 _ (reg.trans (Nat.le_add_right _ 2)) (.inr (lo.trans (Nat.le_add_right _ 2))),
      out.2.2 _ (reg.trans (Nat.le_add_right _ 3)) (.inr (lo.trans (Nat.le_add_right _ 3))),
      out.2.2 _ (reg.trans (Nat.le_add_right _ 4)) (.inr (lo.trans (Nat.le_add_right _ 4)))]
    exact hrw

theorem prime2L_sem {k : Fin 2} {r : Reader2L c π L} {root : Digest}
    (I : Array Word) (s : St) (hs : Inv s.M) (st : Staged2L k r root s.M)
    (p : Nat) (hp : rd s.M cursor = toWord p) :
    Primed2L r root p (semXIR I (prime2L k) s) := by
  obtain ⟨hu, hsep, hdig, hf⟩ := restore2L_sem k I s hs
  have hcur_u : rd (semXIR I (restore2L k) s).M cursor = toWord p :=
    (frame I _ s (restore2L_static k).1.wf hs cursor (by decide) ((restore2L_static k).2.2.2.2.2.2 cursor (by simp))).trans hp
  rw [prime2L, semXIR_seq]
  generalize semXIR I (restore2L k) s = u at hu hsep hdig hf hcur_u ⊢
  have ws : WF Machine.stageRoot := by simp +decide [Machine.stageRoot, WF, rQ0, rQ1, rQ2, rQ3]
  have ls : Lo Machine.stageRoot := by simp +decide [Machine.stageRoot, Lo, Prim.dst, rQ0, rQ1, rQ2, rQ3, regs]
  have hhigh := hframe I Machine.stageRoot u ls
  have hcur : rd (semXIR I Machine.stageRoot u).M cursor = toWord p :=
    (frame I _ u ws hu cursor (by decide) (by simp +decide [Machine.stageRoot, Writes, cursor, rQ0, rQ1, rQ2, rQ3])).trans hcur_u
  have hsep' : rd (semXIR I Machine.stageRoot u).M crSep = toWord (posE4 r.start L r.cutoff) :=
    (frame I _ u ws hu crSep (by decide) (by simp +decide [Machine.stageRoot, Writes, crSep, rQ0, rQ1, rQ2, rQ3])).trans
      (hsep.trans st.sep)
  have htg : Layer.target (semXIR I Machine.stageRoot u) = lanes root := by
    unfold Layer.target Machine.stageRoot
    rw [kc_blk_rd (by simp [Prim.dst, rQ0, rQ1, rQ2, rQ3]) I u hu.1]
    simp [kcEval, kcStep, upd, XOp.eval, rQ0, rQ1, rQ2, rQ3]
    exact hdig.trans st.rootWords
  exact ⟨inv_sem I ws hu, (hhigh _ r.hs).trans ((hf _ r.hs).trans st.ptr), hsep',
    fun a ha => (hhigh _ (r.hb.trans (Nat.le_add_right ..))).trans ((hf _ (r.hb.trans (Nat.le_add_right ..))).trans (st.index a ha)),
    hcur, htg⟩

theorem locate2L_reads {k : Fin 2} {r : Reader2L c π L} {root : Digest}
    (s : St) (hs : Inv s.M) (st : Staged2L k r root s.M) (p : Nat)
    (hp : rd s.M cursor = toWord p) (row : ByteArray) (op : Reads2L (Replay2L.tree2L k) r root p row) :
    let u := semXIR (crTape c π L) (locate2L k) s
    rd u.M crOk = 1 ∧ ∃ a, ∃ ha : a < L.length, ∃ suffix : ByteArray,
      L[a].1 = (Replay2L.tree2L k).payload row ++ suffix ∧
      rd u.M crX = toWord (posE4 r.start L a) ∧ rd u.M crQn = toWord L[a].1.size := by
  let I := crTape c π L
  let l := Replay2L.tree2L k
  have hp' := prime2L_sem I s hs st p hp
  obtain ⟨hr, ht, _, hb⟩ := prepared2L l r root p _ hp' op.range
  have hdep := leaf_depth2L l p op.range
  obtain ⟨hu, a, ha, suffix, he, hx, hqn⟩ := op.run _ hr ht
  rw [locate2L, leafRoute2L, semXIR_seq, semXIR_seq, semXIR_ite, show Replay2L.tree2L k = l from rfl, hb, ← st.base, ← st.slot]
  by_cases hpd : p < l.deep
  · rw [ite_eq_left hpd, ite_eq_right (by decide : (1 : Word) ≠ 0)]
    rw [ite_eq_left hpd] at hdep; rw [← hdep]
    exact ⟨hu.ok, a, ha, suffix, he, hx, hqn⟩
  · rw [ite_eq_right hpd, ite_eq_left rfl]
    rw [ite_eq_right hpd] at hdep; rw [← hdep]
    exact ⟨hu.ok, a, ha, suffix, he, hx, hqn⟩

theorem prefix2L_sem (k : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    (j : Fin (JointPrice2L.points k)) (hj : rd s.M cursor = toWord j.val) :
    let u := semXIR I (probePrefix2L k) s
    Inv u.M ∧ rd u.M crP = toWord j.val ∧
    JointScan2L.point s.M k.val j.val = (if (rd u.M 192).toNat = 1 then some (rd u.M 187).toNat else none) ∧
    (∀ z ∈ [crOk, crX], rd u.M z = rd (semXIR I (locate2L k) s).M z) ∧
    rd u.M 209 = rd s.M 209 ∧ ∀ z, regs ≤ z → rd u.M z = rd s.M z := by
  obtain ⟨wl, lol, _, _, _, _, fl⟩ := locate2L_static k 0
  have hv : Inv (semXIR I (locate2L k) s).M := inv_sem I wl hs
  have hcur : rd (semXIR I (locate2L k) s).M cursor = toWord j.val :=
    (frame I _ s wl hs cursor (by decide) (fl cursor (by simp))).trans hj
  have h209 : rd (semXIR I (locate2L k) s).M 209 = rd s.M 209 :=
    frame I _ s wl hs 209 (by decide) (fl 209 (by simp))
  have hhigh_v := hframeK I _ s lol
  dsimp only
  rw [probePrefix2L, semXIR_seq, semXIR_seq]
  generalize semXIR I (locate2L k) s = v at hv hcur h209 hhigh_v ⊢
  let w := semXIR I Machine.logical v
  have ww : WF Machine.logical := by simp [Machine.logical, WF, Prim.dst, crP]
  have lw : Lo Machine.logical := by simp [Machine.logical, Lo, Prim.dst, crP, regs]
  have hw : Inv w.M := inv_sem I ww hv
  have hp : rd w.M crP = toWord j.val := by
    unfold w Machine.logical
    rw [kc_blk_rd (by simp [Prim.dst, crP, cursor]) I v hv.1]
    simp [kcEval, kcStep, upd, XOp.eval, hcur]
  have hfr_w (z : Nat) (hz : z < regs) (hne : z ≠ crP) : rd w.M z = rd v.M z :=
    frame I _ v ww hv z hz (by simp [Machine.logical, Writes, Prim.dst, hne.symm])
  have hhigh_w := hframe I _ v lw
  obtain ⟨⟨wc, lc, _, _, _, _⟩, _, _⟩ := coord2L_static k
  obtain ⟨hpt_w, hlow_c⟩ := coord2L_sem k I w hw hp j.isLt
  have hinv : Inv (semXIR I (coordinate2L k) w).M := inv_sem I wc hw
  have hhigh_c := hframe I _ w lc
  have hhigh (z : Nat) (hz : regs ≤ z) : rd (semXIR I (coordinate2L k) w).M z = rd s.M z :=
    (hhigh_c z hz).trans ((hhigh_w z hz).trans (hhigh_v z hz))
  have hcp : rd (semXIR I (coordinate2L k) w).M crP = toWord j.val :=
    (hlow_c crP (by decide)).trans hp
  have hpt : JointScan2L.point s.M k.val j.val =
      if (rd (semXIR I (coordinate2L k) w).M 192).toNat = 1
      then some (rd (semXIR I (coordinate2L k) w).M 187).toNat else none := by
    have hjlt : j.val / 4 < 2^23 := by
      have := j.isLt; fin_cases k <;> simp [JointPrice2L.points] at this ⊢ <;> omega
    have hsb := (JointScan2L.slot_bounds k.isLt hjlt).1
    have h4 := (hhigh_w _ (hsb.trans (Nat.le_add_right _ 4))).trans (hhigh_v _ (hsb.trans (Nat.le_add_right _ 4)))
    have hm := (hhigh_w _ (hsb.trans (Nat.le_add_right _ (j.val % 4)))).trans
      (hhigh_v _ (hsb.trans (Nat.le_add_right _ (j.val % 4))))
    change rd w.M _ = _ at h4
    change rd w.M _ = _ at hm
    rw [hpt_w]
    simp only [JointScan2L.point, h4, hm]
  refine ⟨hinv, hcp, hpt, ?_, ?_, hhigh⟩
  · intro z hz
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl
    · exact (hlow_c crOk (by decide)).trans (hfr_w crOk (by decide) (by decide))
    · exact (hlow_c crX (by decide)).trans (hfr_w crX (by decide) (by decide))
  · exact (frame I _ w wc hw 209 (by decide) (by simp [coordinate2L, addresses2L, Writes, Prim.dst])).trans
      ((hfr_w 209 (by decide) (by decide)).trans h209)

theorem tables2L_keep {k : Fin 2} {cs : Array (FE2 × FE2)} {P : E2[X]} {M N : Mem}
    (h : Tables2L k cs P M) (fr : ∀ i, Rows.positions + 65554 ≤ i → rd N i = rd M i) :
    Tables2L k cs P N := by
  have ha : Rows.positions + 65554 ≤ RowFold.coeffBase := by decide
  refine ⟨⟨h.1.1, fun j hj => ?_⟩, h.2.1, fun j hj => ?_⟩
  · have hc := (challenge2L_bounds k (show j < rounds2L k from hj)).2.2.1
    exact ⟨(rdE2_of_frame (fr _ hc) (fr _ (hc.trans (Nat.le_add_right _ 1)))).trans (h.1.2 j hj).1,
      (rdE2_of_frame (fr _ (hc.trans (Nat.le_add_right _ 2)))
        (fr _ ((hc.trans (Nat.le_add_right _ 2)).trans (Nat.le_add_right _ 1)))).trans (h.1.2 j hj).2⟩
  · exact (rdE2_of_frame (fr _ (ha.trans (Nat.le_add_right ..)))
      (fr _ ((ha.trans (Nat.le_add_right ..)).trans (Nat.le_add_right _ 1)))).trans (h.2.2 j hj)

theorem tables2L_high {k : Fin 2} {cs : Array (FE2 × FE2)} {P : E2[X]} {M N : Mem}
    (h : Tables2L k cs P M) (fr : ∀ i, regs ≤ i → rd N i = rd M i) :
    Tables2L k cs P N :=
  tables2L_keep h fun _ hi => fr _ (le_trans (by decide : regs ≤ Rows.positions + 65554) hi)

theorem judge2L_sem {k : Fin 2} {cs : Array (FE2 × FE2)} {P : E2[X]}
    (r : Reader2L c π L) (s : St) (hs : Inv s.M) (tb : Tables2L k cs P s.M)
    (a : Nat) (ha : a < L.length) (hx : rd s.M crX = toWord (posE4 r.start L a))
    (row hdr : ByteArray) (he : L[a].1 = (Replay2L.tree2L k).payload row ++ hdr) (sz : (Replay2L.tree2L k).ValidRow row) :
    let t := semXIR (crTape c π L) (judge2L k) s
    (rd t.M 208 ≠ 0 ↔ result2L (rd s.M 186) cs row = P.eval (algebraMap K E2 (rdK s.M 186))) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I (pull2L (Replay2L.tree2L k).payloadSize) s
  obtain ⟨w, lo, _, _, fwp, _, _⟩ := pull2L_static (Replay2L.tree2L k).payloadSize
  have hu : Inv u.M := inv_sem I w hs
  have high := hframe I _ s lo
  have tbl : Tables2L k cs P u.M := tables2L_high tb high
  have payload (j : Nat) (hj : j < 64) : rd u.M (120 + j) = RowFold.raw row j := by
    have hm := pull2L_sem (Replay2L.tree2L k).payloadSize I s hs.1 j hj
    rw [hx] at hm
    exact hm.trans (masked_tape2L (Replay2L.tree2L k) r a ha row hdr he sz j hj)
  have hp : rd u.M 186 = rd s.M 186 :=
    frame I _ s w hs 186 (by decide) (fwp 186 (by omega))
  obtain ⟨eq, fr⟩ := checkRow2L_sem k cs P I u hu row payload tbl.1 tbl.2
  rw [judge2L, semXIR_seq]
  unfold Lvm.X.rdK at eq
  rw [hp] at eq
  exact ⟨eq, fun z hz => (fr z hz).trans (high z hz)⟩

theorem eligible2L_hit {k : Fin 2} {cs : Array (FE2 × FE2)} {P : E2[X]}
    (r : Reader2L c π L) (s : St) (hs : Inv s.M) (tb : Tables2L k cs P s.M)
    (ok : rd s.M crOk = 1) (seen : rd s.M 192 = 1)
    (a : Nat) (ha : a < L.length) (hx : rd s.M crX = toWord (posE4 r.start L a))
    (row hdr : ByteArray) (he : L[a].1 = (Replay2L.tree2L k).payload row ++ hdr) (sz : (Replay2L.tree2L k).ValidRow row) :
    let t := semXIR (crTape c π L) (eligible2L k) s
    (rd t.M 208 ≠ 0 ↔ result2L (rd s.M 187) cs row = P.eval (algebraMap K E2 (rdK s.M 187))) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I Machine.flags s
  obtain ⟨sel, pt, ptr⟩ := Machine.flags_sem I s hs
  rw [seen, ok, ite_eq_left rfl, BitVec.and_self] at sel
  have wu : WF Machine.flags := by simp [Machine.flags, WF, Prim.dst]
  obtain ⟨eq, fr⟩ := judge2L_sem r u (inv_sem I wu hs) (tables2L_high tb (Machine.flags_frame I s))
    a ha (ptr.trans hx) row hdr he sz
  change rd u.M 186 = _ at pt
  unfold Lvm.X.rdK at eq
  rw [pt] at eq
  rw [eligible2L, semXIR_seq, semXIR_ite, sel, ite_eq_right (by decide)]
  exact ⟨eq, fun z hz => (fr z hz).trans (Machine.flags_frame I s z hz)⟩

theorem eligible2L_miss (k : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    (miss : rd s.M 192 ≠ 1 ∨ rd s.M crOk = 0) :
    let t := semXIR I (eligible2L k) s
    rd t.M 208 = 0 ∧ ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  have sel : rd (semXIR I Machine.flags s).M 208 = 0 := by
    rw [(Machine.flags_sem I s hs).1]
    rcases miss with h | h
    · rw [ite_eq_right h]
    · split <;> simp [h]
  dsimp only
  rw [eligible2L, semXIR_seq, semXIR_ite, sel, ite_eq_left rfl]
  exact ⟨sel, Machine.flags_frame I s⟩

noncomputable def accepts2L {k : Fin 2} (visible : Fin (JointPrice2L.points k) → Bool)
    (x : Fin (JointPrice2L.points k) → Word) (data : Fin (JointPrice2L.points k) → ByteArray)
    (cs : Array (FE2 × FE2)) (P : E2[X]) (j : Fin (JointPrice2L.points k)) : Bool :=
  visible j && decide (result2L (x j) cs (data j) = P.eval (algebraMap K E2 (wK (x j))))

structure Coverage2L (k : Fin 2) (r : Reader2L c π L) (root : Digest) (M : Mem)
    (visible : Fin (JointPrice2L.points k) → Bool)
    (x : Fin (JointPrice2L.points k) → Word)
    (data : Fin (JointPrice2L.points k) → ByteArray) : Prop where
  staged : Staged2L k r root M
  hit : ∀ j, visible j = true →
    JointScan2L.point M k.val j.val = some (x j).toNat ∧
    Reads2L (Replay2L.tree2L k) r root j.val (data j)
  miss : ∀ j, visible j = false → JointScan2L.point M k.val j.val = none ∨
    ∀ s : St, Inv s.M → Rows.Outside M s.M → rd s.M cursor = toWord j.val →
      rd (semXIR (crTape c π L) (locate2L k) s).M crOk = 0

theorem scan_point2L {k : Fin 2} {M N : Mem} (out : Rows.Outside M N)
    (j : Fin (JointPrice2L.points k)) :
    JointScan2L.point N k.val j.val = JointScan2L.point M k.val j.val := by
  have hj : j.val < 2^25 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
  have f (i : Nat) (hi : i ≤ 4) :
      rd N (JointScan2L.slot k.val (j.val / 4) + i) = rd M (JointScan2L.slot k.val (j.val / 4) + i) := by
    have := k.isLt
    apply out.2.2
    · unfold JointScan2L.slot JointScan2L.base regs; omega
    · left; unfold JointScan2L.slot JointScan2L.base Rows.countAddr; omega
  simp only [JointScan2L.point, f 4 le_rfl, f (j.val % 4) (by omega)]

theorem probe2L_ok {k : Fin 2} {r : Reader2L c π L} {root : Digest}
    {cs : Array (FE2 × FE2)} {P : E2[X]} {M : Mem}
    {visible : Fin (JointPrice2L.points k) → Bool}
    {x : Fin (JointPrice2L.points k) → Word}
    {data : Fin (JointPrice2L.points k) → ByteArray}
    (cov : Coverage2L k r root M visible x data) (tb : Tables2L k cs P M) :
    ProbeOk2L x (accepts2L visible x data cs P) (crTape c π L) M (probe2L k) := by
  intro j s hs out hj
  let I := crTape c π L
  obtain ⟨hu, idx, point, reg, keep, high⟩ := prefix2L_sem k I s hs j hj
  rw [scan_point2L out j] at point
  obtain ⟨⟨wf, _⟩, _, _, nw⟩ := eligible2L_static k 0
  rw [probe2L, semXIR_seq]
  generalize semXIR I (probePrefix2L k) s = u at hu idx point reg keep high ⊢
  have fr (a : Nat) (ha : a ∈ [209, 187, crP]) : rd (semXIR I (eligible2L k) u).M a = rd u.M a :=
    frame I _ u wf hu a ((by decide : ∀ i ∈ [209, 187, crP], i < regs) a ha) (nw a ha)
  let t := semXIR I (eligible2L k) u
  have res : (∀ z, regs ≤ z → rd t.M z = rd s.M z) ∧
      (rd t.M 208 ≠ 0 ↔ accepts2L visible x data cs P j = true) ∧
      (accepts2L visible x data cs P j = true → rd t.M 187 = x j) := by
    cases hv : visible j with
    | false =>
      have miss : rd u.M 192 ≠ 1 ∨ rd u.M crOk = 0 := by
        rcases cov.miss j hv with absent | fail
        · left
          intro h
          rw [absent, show (rd u.M 192).toNat = 1 by rw [h]; rfl, ite_eq_left rfl] at point
          cases point
        · exact .inr ((reg _ (by simp)).trans (fail s hs out hj))
      obtain ⟨zero, f⟩ := eligible2L_miss k I u hu miss
      refine ⟨fun z hz => (f z hz).trans (high z hz), ?_, ?_⟩
      · change rd t.M 208 = 0 at zero
        rw [zero]; simp only [accepts2L, hv, Bool.false_and]; decide
      · simp only [accepts2L, hv, Bool.false_and, Bool.false_eq_true, false_implies]
    | true =>
      obtain ⟨vis, op⟩ := cov.hit j hv
      rw [vis] at point
      split at point
      next h =>
        have seen : rd u.M 192 = 1 := BitVec.eq_of_toNat_eq h
        have hx : rd u.M 187 = x j := BitVec.eq_of_toNat_eq (Option.some.inj point).symm
        obtain ⟨ok, a, ha, suffix, he, addr, _⟩ := locate2L_reads s hs (cov.staged.outside out) j.val hj _ op
        have tables : Tables2L k cs P u.M :=
          tables2L_high (tables2L_keep tb fun z hz =>
            out.2.2 z (le_trans (by decide : regs ≤ Rows.positions + 65554) hz) (.inr hz)) high
        obtain ⟨eq, f⟩ := eligible2L_hit r u hu tables ((reg _ (by simp)).trans ok) seen
          a ha ((reg _ (by simp)).trans addr) _ suffix he op.size
        refine ⟨fun z hz => (f z hz).trans (high z hz), ?_, fun _ => (fr 187 (by simp)).trans hx⟩
        simpa only [accepts2L, hv, Bool.true_and, decide_eq_true_eq, Lvm.X.rdK, hx] using eq
      next => cases point
  exact ⟨(fr 209 (by simp)).trans keep, res.1, res.2.1, res.2.2, (fr crP (by simp)).trans idx⟩

/-! ### 6. Selection & batch-decode composition -/

private theorem enough_visible_19 {n : ℕ} {S : Type} [DecidableEq S] (w : Fin n → S)
    (ok : Fin n → Bool) (xs : List (Fin n)) (k b : ℕ)
    (h : ¬ Repeats 19 w) (A : Finset (Fin n))
    (miss : (A \ (xs.filter ok).toFinset).card ≤ b) (size : k + 18 + b ≤ A.card) :
    k ≤ ((xs.filter ok).toFinset.image w).card := by
  let V := (xs.filter ok).toFinset
  have ha : V.card ≤ (V \ redundant w).card + 18 := by
    have h0 := JointPrice2L.agreement_allowance w (by decide : 0 < 19)
      (fun ⟨a, b, ha, hb⟩ => h ⟨a, b, ha, hb⟩) V
    simpa [JointPrice2L.redundant, redundant] using h0
  have hi : Set.InjOn w ↑(V \ redundant w) := fun _ hx _ hy =>
    representative_inj w (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2
  have hc := Finset.card_le_card (Finset.image_mono
    (show V \ redundant w ⊆ V from Finset.sdiff_subset) (f := w))
  rw [Finset.card_image_of_injOn hi] at hc
  have hl := Finset.card_le_card (show A ⊆ (A \ V) ∪ V by
    intro i hi
    by_cases hv : i ∈ V
    · exact Finset.mem_union_right _ hv
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hv⟩))
  have hu := hl.trans (Finset.card_union_le _ _)
  change (A \ V).card ≤ b at miss
  change k ≤ (V.image w).card
  omega

theorem selected2L {l : Fin 2} (x : Fin (JointPrice2L.points l) → Word)
    (ok : Fin (JointPrice2L.points l) → Bool)
    (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {test : XIR} (safe : SafeProbe2L test) (good : ProbeOk2L x ok I s.M test)
    (hr : ¬ Repeats 19 x) (A : Finset (Fin (JointPrice2L.points l))) (loss : Nat)
    (miss : (A \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : quota2L l + 18 + loss ≤ A.card) :
    let t := semXIR I (collect2L l test) s
    Inv t.M ∧ Rows.Outside s.M t.M ∧ rd t.M Rows.countAddr = toWord (quota2L l) ∧
    ∃ (pos : Fin (quota2L l) → Fin (JointPrice2L.points l)) (dom : Fin (quota2L l) ↪ K),
      ∀ j, ok (pos j) = true ∧ rd t.M (Rows.positions + j.val) = toWord (pos j).val ∧
        rd t.M (Rows.coords + j.val) = x (pos j) ∧ dom j = rdK t.M (Rows.coords + j.val) := by
  let xs := List.finRange (JointPrice2L.points l)
  let ys := Select.pick x ok xs (quota2L l)
  obtain ⟨hv, ho, hs'⟩ := collect2L_run x ok I s hs hz safe good
  obtain ⟨hd, hq, ha⟩ := Select.pick_spec x ok xs (quota2L l)
    (enough_visible_19 x ok xs (quota2L l) loss hr A miss enough)
  have len : ys.length = quota2L l := hq
  let ix := fun j : Fin (quota2L l) => (⟨j.val, by rw [len]; exact j.isLt⟩ : Fin ys.length)
  let pos := fun j => ys.get (ix j)
  let dom : Fin (quota2L l) ↪ K := {
    toFun := fun j => wK (x (pos j))
    inj' := by
      intro i j e
      have eq := (Select.points x ys hd).injective (a₁ := ix i) (a₂ := ix j) (wK_inj.mp e)
      exact Fin.ext (congrArg (@Fin.val ys.length) eq) }
  refine ⟨hv, ho, hs'.1.trans (congrArg toWord hq), pos, dom, ?_⟩
  intro j
  obtain ⟨hx, hp⟩ := hs'.2 j.val (ix j).isLt
  refine ⟨(ha _ (List.get_mem ys (ix j))).2, hp, hx, ?_⟩
  exact congrArg wK hx.symm

theorem select_batch2L (k : Fin 2) (r : Reader2L c π L) (root : Digest)
    (s : St) (hs : Inv s.M) (stage : Staged2L k r root s.M)
    (x : Fin (JointPrice2L.points k) → Word) (ok : Fin (JointPrice2L.points k) → Bool)
    (data : Fin (JointPrice2L.points k) → ByteArray)
    (test : XIR) (safe : SafeProbe2L test) (good : ProbeOk2L x ok (crTape c π L) s.M test)
    (hr : ¬ Repeats 19 x) (A : Finset (Fin (JointPrice2L.points k))) (loss : Nat)
    (miss : (A \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : quota2L k + 18 + loss ≤ A.card)
    (opened : ∀ i, ok i = true → Reads2L (Replay2L.tree2L k) r root i.val (data i)) :
    let t := semXIR (crTape c π L) (.seq (collect2L k test) (restore2L k)) s
    Inv t.M ∧ Layer.Retains s.M t.M ∧
    ∃ (pos : Fin (quota2L k) → Fin (JointPrice2L.points k)) (dom : Fin (quota2L k) ↪ K),
      (∀ j, ok (pos j) = true ∧ dom j = rdK t.M (Rows.coords + j.val) ∧ dom j = wK (x (pos j))) ∧
      BatchInput2L k r root (fun j => (pos j).val) (fun j => data (pos j)) t.M := by
  let I := crTape c π L
  let u := semXIR I (collect2L k test) s
  let v := semXIR I (restore2L k) u
  obtain ⟨hu, out, _, pos, dom, hp⟩ := selected2L x ok I s hs stage.mem safe good hr A loss miss enough
  obtain ⟨hv, sep, dig, fr⟩ := restore2L_sem k I u hu
  obtain ⟨lo, _, _, hb, _⟩ := header2L_bounds k
  have he (j : Nat) : rd u.M (headerAddr2L k + j) = rd s.M (headerAddr2L k + j) :=
    out.2.2 _ (hb.trans (Nat.le_add_right ..)) (.inr (lo.trans (Nat.le_add_right ..)))
  rw [semXIR_seq]
  refine ⟨hv, ?_, pos, dom, ?_, ?_⟩
  · exact fun z hz => (fr z hz.1).trans (out.2.2 z hz.1 hz.2.1)
  · intro j
    obtain ⟨ho, _, hx, hd⟩ := hp j
    have hc : regs ≤ Rows.coords + j.val := le_trans (by decide : regs ≤ Rows.coords) (Nat.le_add_right ..)
    exact ⟨ho, hd.trans (congrArg wK (fr _ hc).symm), hd.trans (congrArg wK hx)⟩
  · constructor
    · exact stage.mem.trans_eq (Eq.trans (size_sem ..) out.1).symm
    · exact (fr _ r.hs).trans ((out.2.2 _ r.hs (.inl (by rw [stage.slot]; decide))).trans stage.ptr)
    · rw [stage.slot]; decide
    · exact stage.base.ge
    · intro a ha
      have hh := r.hb.trans (Nat.le_add_right r.base a)
      have hi : Rows.positions + 65554 ≤ r.base := by rw [stage.base]; decide
      exact (fr _ hh).trans ((out.2.2 _ hh (.inr (hi.trans (Nat.le_add_right ..)))).trans (stage.index a ha))
    · exact sep.trans ((he 0).trans stage.sep)
    · refine dig.trans (Eq.trans ?_ stage.rootWords)
      simp only [storedRoot2L, he 1, he 2, he 3, he 4]
    · intro j
      have hpos : regs ≤ Rows.positions + j.val := le_trans (by decide : regs ≤ Rows.positions) (Nat.le_add_right ..)
      exact (fr _ hpos).trans (hp j).2.1
    · intro j; exact opened (pos j) (hp j).1

end Packed674.S2.Pipeline2L
