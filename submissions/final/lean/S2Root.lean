import S2Pipeline
import PackedBundle0342
import PackedBundle0352
import PackedBundle0353

/-! ## S2Root: 2-layer `S2` root cutoff search (`TrialRoot2L`, `bitRootSearch2L`, `saveCut2L`,
`bitFindCut2L`, `bitBeginRoot2L`, `BeforeRoot2L`, `bitInputs2L`, `bitPrepare2L`). -/

namespace Packed674.S2.Root2L
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
open Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert Lvm6.Balanced
open Lvm6.Balanced.Rows (cursor)
open LeanVM.Parameters
open Packed674 Packed674.Machine Packed674.S2 Packed674.S2.Replay2L Packed674.S2.Path2L
open Packed674.S2.JointInput2L Packed674.S2.PolyLog2L Packed674.S2.Pipeline2L Lvm.Nb
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

structure TrialRoot2L (l : Layer2L) (L : Log) (root : Digest) (j : Fin L.length) : Prop where
  query : ∃ a b, L[j.val] = (l.pair 1 a b, root)
  successor : j.val + 1 < L.length
  unique : ∀ i : Fin L.length, L[i.val].2 = root → i = j

variable {L : Log} {l : Layer2L} {root : Digest} {j : Fin L.length}

theorem TrialRoot2L.early (e : TrialRoot2L l L root j) (q : ByteArray) (mem : (q, root) ∈ L) :
    (q, root) ∈ L.take (j.val + 1) := by
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp mem
  have same := congrArg Fin.val (e.unique ⟨k, hk⟩ (congrArg Prod.snd eq))
  have lt : k < (L.take (j.val + 1)).length := by simp; dsimp at same; omega
  exact List.mem_iff_getElem.mpr ⟨k, lt, by rwa [List.getElem_take]⟩

theorem TrialRoot2L.position (e : TrialRoot2L l L root j) (start : Nat) :
    posE4 start L (j.val + 1) = posE4 start L j.val + 14 := by
  obtain ⟨a, b, he⟩ := e.query
  have len : (l.pair 1 a b).size = 69 := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    have hsz : (l.header 1).size = 5 := by simp [Layer2L.header, ByteArray.size]
    simp only [Layer2L.pair, ByteArray.size_append, size, hsz]
  rw [posE4, posE4, entryOff_succ L j.isLt, he, qWords]
  simp only [len]
  omega

theorem TrialRoot2L.clear (e : TrialRoot2L l L root j) (q : ByteArray) :
    ¬ Competing2L l 1 (L.take j.val) q root := by
  rintro ⟨q', d, mem, _, _, _, eq⟩
  rw [show l.width 1 = 32 from rfl, trimMchg_32, trimMchg_32] at eq
  subst d
  obtain ⟨k, hk, h⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_take] at hk
  rw [List.getElem_take] at h
  have same := congrArg Fin.val (e.unique ⟨k, by omega⟩ (congrArg Prod.snd h))
  dsimp at same
  omega

def bitRootSearch2L (l : Layer2L) (base slot : Nat) : XIR :=
  .seq (fetch2L l l.depth (trialTag2L l 1) 0 base slot)
    (.blk [.const crK (toWord 14), .op .add crSep crX crK])

theorem bitRootSearch2L_static (l : Layer2L) (base slot t : Nat) :
    let a := bitRootSearch2L l base slot
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a ≤ 30 + Bip2L.lookMchgDynSize 0 ∧ cost a t ≤ 30 + Bip2L.lookMchgDynCost 0 := by
  obtain ⟨wf, lo, n, o, sz, ct⟩ := fetch2L_static l l.depth (trialTag2L l 1) 0 base slot t
  simp +decide [bitRootSearch2L, WF, LoK, NoLoopT, hasOut, wf, lo, n, o, crK, crSep, sizeIR, cost, sz, ct, blkSteps]

theorem TrialRoot2L.search {c : Digest} {π : Proof} (e : TrialRoot2L l L root j)
    (r : Reader2L c π L) (bound : j.val < r.cutoff) (s : St)
    (ready : Ready2L r (l.leaf 0) s) (ht : Layer.target s = lanes root) :
    let t := semXIR (crTape c π L) (bitRootSearch2L l r.base r.slot) s
    Inv t.M ∧ rd t.M crSep = toWord (posE4 r.start L (j.val + 1)) ∧
      ∀ a, regs ≤ a → rd t.M a = rd s.M a := by
  dsimp only
  obtain ⟨a, b, he⟩ := e.query
  let q := ByteArray.mk (trimMchg (l.width (2 * 1)) a).toArray ++
    ByteArray.mk (trimMchg (l.width (2 * 1)) b).toArray
  have big : 1 < l.sites := by cases l <;> decide
  have len : q.size = if 1 < l.sites then 64 else l.payloadSize := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    simp only [q, ByteArray.size_append, size, ite_eq_left big]
  have key : L[j.val].1 = q ++ l.header 1 := by rw [he]; rfl
  have digest : L[j.val].2 = root := congrArg Prod.snd he
  have rootTarget : Layer.target s = lanes (trimMchg (l.width 1) L[j.val].2) := by
    rw [digest, show l.width 1 = 32 from rfl, trimMchg_32]; exact ht
  have clear : ¬ Competing2L l 1 (L.take j.val) (q ++ l.header 1) L[j.val].2 := by
    rw [digest]; exact e.clear _
  have hdiv : l.leaf 0 / 2 ^ l.depth = 1 := by cases l <;> decide
  have fetch := fetch2L_exact l r s 0 l.depth 1 (by cases l <;> decide) (by cases l <;> decide)
    hdiv ready (trialTag2L l 1) rfl 0 (by rw [ite_eq_left big])
    j.val bound q key len rootTarget clear
  let I := crTape c π L
  let v := semXIR I (fetch2L l l.depth (trialTag2L l 1) 0 r.base r.slot) s
  have hv : Inv v.M := fetch.1.inv
  have hx : rd v.M crX = toWord (posE4 r.start L j.val) := fetch.2.1
  obtain ⟨wf, lo, _⟩ := bitRootSearch2L_static l r.base r.slot 0
  refine ⟨inv_sem I wf ready.inv, ?_, hframeK I _ s lo⟩
  rw [bitRootSearch2L, semXIR_seq, e.position]
  exact Layer.add14 I v hv _ hx

/-! ### `saveCut2L`, `bitFindCut2L`, `bitBeginRoot2L`, `BeforeRoot2L`, `bitInputs2L`, `bitPrepare2L` -/

def saveCut2L (k : Fin 2) : XIR :=
  .seq (.blk [.const 210 (toWord (headerAddr2L k))]) (.store 210 crSep)

theorem saveCut2L_sem (k : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    (mem : XB.mem6B ≤ s.M.size) :
    let t := semXIR I (saveCut2L k) s
    Inv t.M ∧ rd t.M (headerAddr2L k) = rd s.M crSep ∧
      ∀ a, regs ≤ a → a ≠ headerAddr2L k → rd t.M a = rd s.M a := by
  let v := semXIR I (.blk [.const 210 (toWord (headerAddr2L k))]) s
  have hv : Inv v.M := inv_sem I (by simp [WF, Prim.dst]) hs
  have addr : rd v.M 210 = toWord (headerAddr2L k) := by
    unfold v
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval, kcStep, upd]
  have fr (a : Nat) (ne : a ≠ 210) : rd v.M a = rd s.M a := by
    unfold v
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval, kcStep, upd, ne]
  have hlt : headerAddr2L k < XB.mem6B := by fin_cases k <;> decide
  obtain ⟨e, h, i⟩ := store_sem I v hv (by decide : 210 ≠ cTmp) (by decide : crSep ≠ cTmp)
    addr (header2L_bounds k).2.2.2.1 (by fin_cases k <;> decide) (by simpa [v] using hlt.trans_le mem)
  rw [saveCut2L, semXIR_seq]
  refine ⟨i, e.trans (fr _ (by decide)), fun a ha ne => ?_⟩
  unfold regs at ha
  exact (h a ne (by unfold cTmp; omega)).trans (fr a (by omega))

def bitFindCut2L (k : Fin 2) : XIR :=
  .seq (bitRootSearch2L (tree2L k) XB.mem6B pLSlot) (saveCut2L k)

theorem bitFindCut2L_static (k : Fin 2) (t : Nat) :
    SafeStage (bitFindCut2L k) ∧ hasOut (bitFindCut2L k) = false ∧
    sizeIR (bitFindCut2L k) ≤ 40 + Bip2L.lookMchgDynSize 0 ∧
    cost (bitFindCut2L k) t ≤ 40 + Bip2L.lookMchgDynCost 0 := by
  obtain ⟨wf, _, nl, o, sz, ct⟩ := bitRootSearch2L_static (tree2L k) XB.mem6B pLSlot t
  have hw : WF (bitFindCut2L k) ∧ NoLoopT (bitFindCut2L k) :=
    ⟨⟨wf, by simp +decide [saveCut2L, WF, Prim.dst]⟩, nl, by simp [saveCut2L, NoLoopT]⟩
  refine ⟨⟨hw.1, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hw.2 s⟩, ?_⟩
  simp [bitFindCut2L, saveCut2L, hasOut, o, sizeIR, cost, blkSteps] at *
  omega

theorem bitFindCut2L_sem {c : Digest} {π : Proof} {k : Fin 2}
    (r : Reader2L c π L) (entry : TrialRoot2L (tree2L k) L root j)
    (bound : j.val < r.cutoff) (s : St) (ready : Ready2L r ((tree2L k).leaf 0) s)
    (ht : Layer.target s = lanes root) (base : r.base = XB.mem6B) (slot : r.slot = pLSlot)
    (mem : XB.mem6B ≤ s.M.size) (stored : storedRoot2L k s.M = lanes root) :
    let t := semXIR (crTape c π L) (bitFindCut2L k) s
    Inv t.M ∧ Staged2L k { r with cutoff := j.val + 1, hc := entry.successor } root t.M ∧
      ∀ a, regs ≤ a → a ≠ headerAddr2L k → rd t.M a = rd s.M a := by
  let I := crTape c π L
  let v := semXIR I (bitRootSearch2L (tree2L k) r.base r.slot) s
  obtain ⟨hv, sep, fr⟩ := entry.search r bound s ready ht
  obtain ⟨inv, hdr, keep⟩ := saveCut2L_sem k I v hv (by simpa [v] using mem)
  have frame (a : Nat) (ha : regs ≤ a) (ne : a ≠ headerAddr2L k) :=
    (keep a ha ne).trans (fr a ha)
  dsimp only
  rw [bitFindCut2L, semXIR_seq, ← base, ← slot]
  refine ⟨inv, ⟨by simpa only [size_sem] using mem, base, slot, ?_, ?_, hdr.trans sep, ?_⟩, frame⟩
  · exact (frame r.slot r.hs (by rw [slot]; fin_cases k <;> decide)).trans ready.ptr
  · intro a ha
    have low : headerAddr2L k < r.base := by rw [base]; fin_cases k <;> decide
    exact (frame (r.base + a) (r.hb.trans (Nat.le_add_right ..)) (by omega)).trans (ready.ix a ha)
  · have hb := (header2L_bounds k).2.2.2.1
    unfold storedRoot2L at stored ⊢
    rw [frame _ (by omega) (by omega), frame _ (by omega) (by omega),
      frame _ (by omega) (by omega), frame _ (by omega) (by omega)]
    exact stored

def bitBeginRoot2L (k : Fin 2) : XIR :=
  .seq (.blk [.const cursor 0]) (.seq (prime2L k) (prepare2L (tree2L k)))

theorem bitBeginRoot2L_static (k : Fin 2) (t : Nat) :
    WF (bitBeginRoot2L k) ∧ LoK (bitBeginRoot2L k) ∧ NoLoopT (bitBeginRoot2L k) ∧
    hasOut (bitBeginRoot2L k) = false ∧ sizeIR (bitBeginRoot2L k) ≤ 72 ∧ cost (bitBeginRoot2L k) t ≤ 72 := by
  obtain ⟨wf, lo, n, o, sz, ct, _⟩ := prime2L_static k t
  obtain ⟨a, b, c, d, e, f, _⟩ := prepare2L_static (tree2L k) t
  refine ⟨⟨by simp +decide [WF], wf, a⟩, ⟨by simp +decide [LoK], lo, b⟩, ⟨trivial, n, c⟩, ?_, ?_, ?_⟩
  · simp [bitBeginRoot2L, hasOut, o, d]
  · simp [bitBeginRoot2L, sizeIR, e, blkSteps]; omega
  · simp [bitBeginRoot2L, cost, f, blkSteps]; omega

theorem bitBeginRoot2L_sem {c : Digest} {pi : Proof} {k : Fin 2} {r : Reader2L c pi L}
    (s : St) (hs : Inv s.M) (st : Staged2L k r root s.M) :
    let t := semXIR (crTape c pi L) (bitBeginRoot2L k) s
    Ready2L r ((tree2L k).leaf 0) t ∧ Layer.target t = lanes root ∧ Staged2L k r root t.M := by
  let I := crTape c pi L
  let a := XIR.blk [.const cursor 0]
  let u := semXIR I a s
  obtain ⟨wf, lo, _⟩ := bitBeginRoot2L_static k 0
  have hu : Inv u.M := inv_sem I wf.1 hs
  have st' : Staged2L k r root u.M := st.keep (size_sem ..).ge (fun i hi _ => hframeK I a s lo.1 i hi)
  have hc : rd u.M cursor = toWord 0 := by
    unfold u a
    rw [kc_blk_rd (by simp [Prim.dst, cursor]) I s hs.1]
    simp [kcEval, kcStep, upd, cursor, toWord]
  obtain ⟨ready, digest, _, _⟩ := prepared2L (tree2L k) r root 0 _ (prime2L_sem I u hu st' 0 hc)
    (by fin_cases k <;> decide)
  refine ⟨?_, ?_, st.keep (size_sem ..).ge (fun i hi _ => hframeK I _ s lo i hi)⟩
  · rw [bitBeginRoot2L, semXIR_seq, semXIR_seq]; exact ready
  · rw [bitBeginRoot2L, semXIR_seq, semXIR_seq]; exact digest

structure BeforeRoot2L (k : Fin 2) {c : Digest} {pi : Proof} {L : Log}
    (r : Reader2L c pi L) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  base : r.base = XB.mem6B
  slot : r.slot = pLSlot
  ptr : rd M r.slot = toWord r.start
  index : ∀ a < L.length, rd M (r.base + a) = r.index a
  sep : rd M (headerAddr2L k) = toWord (posE4 r.start L r.cutoff)

theorem RootBytes2L.read {c : Digest} {pi : Proof} {k : Fin 2} {r : Reader2L c pi L}
    (h : RootBytes2L k pi root) (s : St) (hs : Inv s.M) (pre : BeforeRoot2L k r s.M) :
    let t := semXIR (crTape c pi L) (readRoot2L k) s
    Inv t.M ∧ Staged2L k r root t.M ∧
      ∀ a, regs ≤ a → (a ≤ headerAddr2L k ∨ headerAddr2L k + 5 ≤ a) → rd t.M a = rd s.M a := by
  obtain ⟨u, rfl, off, len, rfl⟩ := h.eq
  obtain ⟨inv, out, frame⟩ := readRoot2L_sem k c u L s hs pre.mem len off
  have far : headerAddr2L k + 5 ≤ XB.mem6B := (header2L_bounds k).2.2.2.2
  refine ⟨inv, ⟨by rw [size_sem]; exact pre.mem, pre.base, pre.slot, ?_, ?_,
    (frame _ (header2L_bounds k).2.2.2.1 (.inl le_rfl)).trans pre.sep, out⟩, frame⟩
  · exact (frame r.slot r.hs (by rw [pre.slot]; fin_cases k <;> decide)).trans pre.ptr
  · intro a ha
    exact (frame _ (r.hb.trans (Nat.le_add_right ..)) (.inr (by rw [pre.base]; omega))).trans (pre.index a ha)

theorem source_read2L {k : Fin 2} {π : Proof} {p : Array FE2} (h : PolyLog2L.Source k π L p)
    {c : Digest} (r : Reader2L c π L) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c π L) (PolyLog2L.load k) s
    Inv t.M ∧ (∀ i < highCount2L k, rdE2 t.M (highBase2L k + 2 * i) = highE p i) ∧
      ∀ z, regs ≤ z → (z < highBase2L k ∨ highBase2L k + 2 * highCount2L k ≤ z) → rd t.M z = rd s.M z := by
  by_cases last : k = 1
  · subst k
    rw [PolyLog2L.Source, ite_eq_left rfl] at h
    obtain ⟨fits, nd, j, len, token, values⟩ := h
    have size : π.size < 2^64 := by have a := r.hp; have b := r.dom.hs; omega
    have hit := PolyLog2L.occurs_of_unique c π L j r.dom.hq r.dom.ht len
      (PolyLog2L.token_word π c L _ fits token) nd
    let I := crTape c π L
    have scanRes := PolyLog2L.scan_sem c π L r.dom.hq r.dom.ht size s hs j hit
    have bound := PolyLog2L.room c π L j.isLt r.dom.ht
    have hsize : (semXIR I PolyLog2L.scan s).M.size = s.M.size := size_sem ..
    generalize hscan : semXIR I PolyLog2L.scan s = u at scanRes hsize
    obtain ⟨hu, ptr, frame⟩ := scanRes
    have top : highBase2L 1 + 708 ≤ u.M.size := by
      rw [hsize]; exact le_trans (by decide) hz
    have copyRes := PolyLog2L.copy_sem I u hu _ ptr 708 top (by decide) (by omega)
    rw [PolyLog2L.load, ite_eq_left rfl, semXIR_seq, hscan]
    obtain ⟨inv, out, rest⟩ := copyRes
    have cnt : highCount2L 1 = 354 := by decide
    refine ⟨inv, ?_, fun z low range => (rest z low (by omega)).trans (frame z low)⟩
    intro i hi
    rw [cnt] at hi
    have h0 : 2 * i < 708 := by omega
    have h1 : 2 * i + 1 < 708 := by omega
    unfold Lvm6.X.rdE2 rdK
    rw [Nat.add_assoc (highBase2L 1), out (2 * i) h0, out (2 * i + 1) h1,
      PolyLog2L.query_limb c π L j len (2 * i) h0, PolyLog2L.query_limb c π L j len (2 * i + 1) h1,
      show 32 + 8 * (2 * i) = 32 + 16 * i by omega, show 32 + 8 * (2 * i + 1) = 32 + 16 * i + 8 by omega]
    exact values i hi
  · rw [PolyLog2L.Source, ite_eq_right last] at h
    rw [PolyLog2L.load, ite_eq_right last]
    have hk0 : k = 0 := by fin_cases k <;> simp_all
    subst hk0
    exact h.read c L s hs hz

def bitInputs2L (k : Fin 2) : XIR :=
  .seq (readRoot2L k) (.seq (bitBeginRoot2L k) (.seq (bitFindCut2L k) (PolyLog2L.load k)))

theorem bitInputs2L_static (k : Fin 2) (t : Nat) :
    SafeStage (bitInputs2L k) ∧ hasOut (bitInputs2L k) = false ∧
    sizeIR (bitInputs2L k) ≤ 11500 ∧ cost (bitInputs2L k) t ≤ 19000 + 19 * t := by
  obtain ⟨a, b, c, d⟩ := readRoot2L_static k t
  obtain ⟨e, _, f, g, h, i⟩ := bitBeginRoot2L_static k t
  obtain ⟨j, l, m, n⟩ := bitFindCut2L_static k t
  obtain ⟨o, p, q, r⟩ := PolyLog2L.load_static k t
  have init : SafeStage (bitBeginRoot2L k) := ⟨e, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' f s⟩
  refine ⟨a.seq (init.seq (j.seq o)), by simp only [bitInputs2L, hasOut, b, g, l, p, Bool.or_self], ?_, ?_⟩
  · rw [show Bip2L.lookMchgDynSize 0 = 368 by decide] at m
    simp only [bitInputs2L, sizeIR]; omega
  · rw [show Bip2L.lookMchgDynCost 0 = 7610 by decide] at n
    simp only [bitInputs2L, cost]; omega

theorem bitInputs2L_sem {c : Digest} {pi : Proof} {k : Fin 2} {r : Reader2L c pi L}
    {j : Fin L.length} {p : Array FE2} (h : RootBytes2L k pi root)
    (high : PolyLog2L.Source k pi L p) (e : TrialRoot2L (tree2L k) L root j) (bound : j.val < r.cutoff)
    (s : St) (hs : Inv s.M) (pre : BeforeRoot2L k r s.M) :
    let t := semXIR (crTape c pi L) (bitInputs2L k) s
    Inv t.M ∧ Staged2L k { r with cutoff := j.val + 1, hc := e.successor } root t.M ∧
    (∀ i < highCount2L k, rdE2 t.M (highBase2L k + 2 * i) = highE p i) ∧
    ∀ a, regs ≤ a → (a < headerAddr2L k ∨ headerAddr2L k + 5 ≤ a) →
      (a < highBase2L k ∨ highBase2L k + 2 * highCount2L k ≤ a) → rd t.M a = rd s.M a := by
  let I := crTape c pi L
  have h1 := RootBytes2L.read h s hs pre
  generalize hu_eq : semXIR I (readRoot2L k) s = u at h1
  obtain ⟨inv, st, f⟩ := h1
  have h2 := bitBeginRoot2L_sem u inv st
  have h2fr := hframeK I (bitBeginRoot2L k) u (bitBeginRoot2L_static k 0).2.1
  generalize hv_eq : semXIR I (bitBeginRoot2L k) u = v at h2 h2fr
  obtain ⟨ready, target, sv⟩ := h2
  have h3 := bitFindCut2L_sem r e bound v ready target pre.base pre.slot sv.mem sv.rootWords
  generalize hw_eq : semXIR I (bitFindCut2L k) v = w at h3
  obtain ⟨iw, sw, g⟩ := h3
  have h4 := source_read2L high r w iw sw.mem
  have h4sz : (semXIR I (PolyLog2L.load k) w).M.size = w.M.size := size_sem ..
  dsimp only [bitInputs2L]
  rw [semXIR_seq, hu_eq, semXIR_seq, hv_eq, semXIR_seq, hw_eq]
  obtain ⟨it, hp, fr⟩ := h4
  refine ⟨it, sw.keep h4sz.ge ?_, hp, ?_⟩
  · have low : RowFold.coeffBase ≤ highBase2L k := by fin_cases k <;> decide
    have top : highBase2L k + 2 * highCount2L k ≤ XB.mem6B := by fin_cases k <;> decide
    exact fun a ha h => fr a ha (by omega)
  · intro a ha hdr range
    exact (fr a ha range).trans ((g a ha (by omega)).trans ((h2fr a ha).trans (f a ha (by omega))))

def bitPrepare2L (chain : XIR) (k : Fin 2) : XIR :=
  if k = 1 then .seq chain (bitInputs2L k) else bitInputs2L k

end Packed674.S2.Root2L
