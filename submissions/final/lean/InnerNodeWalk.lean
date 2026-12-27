import InnerNodePlan
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Node

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm.Bits Lvm.BitsTab Lvm.Wots Lvm.KSponge
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Ty (TInst6 WiringRelE NoE3 wiringRelE_iff)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8
open scoped NNReal ENNReal

open private kOf_lane4 plan4OkB_full from InnerNodePlan

/-! ### 3.4. `walk4` `runSeq` Simulation & Stream Split -/

/-- Exact invariant between `WS4Sim` and `NS4` during `walk4` replay on `(decode6 P ws, reassemble4 P (decode6 P ws))`. -/
def Inv4 (P : List PE6) (os : List Open4Q) (L : List Lev4) (ws : List Word)
    (w : WS4Sim) (capCnt openIdx : ℕ) (lastPos : Option ℕ) (ns : NS4) (R : List Item4) : Prop :=
  let tr := decode6 P ws
  let π := reassemble4 P tr
  2 ≤ w.i ∧ w.i ≤ P.length ∧ w.st < w.i ∧ w.buf % 8 = 0 ∧
  ns.off = (bodyTo4 tr P w.i).length + w.buf ∧
  ns.off ≤ π.size ∧
  ns.st = Lvm.Replay.aOf tr w.st ∧
  ns.buf = π.extract (bodyTo4 tr P w.i).length ((bodyTo4 tr P w.i).length + w.buf) ∧
  ns.caps.length = capCnt ∧
  (∀ c < capCnt, ∃ ce, w.caps.find? (·.1 == c) = some (c, ce) ∧ 2 ≤ ce ∧ ce + 4 ≤ w.i ∧
    let l := L.getD c default
    ns.caps[c]? = some ((bodyTo4 tr P ce).length, l.ht, l.lv, l.leafB) ∧
    (∀ m < 4, ∃ st', P.getD (ce + m) default = ⟨.fs st' 0, capChunkQueryBytes4⟩)) ∧
  (∀ idx, lastPos = some idx →
    let l := L.getD idx default
    ns.ps = (List.range l.nOpen).map fun j => posL6 P ws (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht) ∧
  P.drop w.i = (walkPlan4Sim L w R).1 ∧
  schedOk4B L os w capCnt openIdx lastPos R = true

private theorem drop_getD_eq {α : Type} [Inhabited α] {P es rest : List α} {n j : ℕ}
    (h : P.drop n = es ++ rest) (hj : j < es.length) :
    n + j < P.length ∧ P.getD (n + j) default = es.getD j default := by
  have h0 : (P.drop n)[j]? = some es[j] := by
    rw [h, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  rw [List.getElem?_drop] at h0
  refine ⟨(List.getElem?_eq_some_iff.mp h0).1, ?_⟩
  rw [List.getD_eq_getElem?_getD, h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

private theorem trace_split_drop {tr : Trace} {i n : ℕ} (_hin : i + n ≤ tr.length) :
    tr.drop i = (tr.drop i).take n ++ tr.drop (i + n) := by
  conv_lhs => rw [← List.take_append_drop n (tr.drop i)]
  rw [List.drop_drop, Nat.add_comm]

private theorem trace_drop_cons {tr : Trace} {i : ℕ} (hi : i < tr.length) :
    tr.drop i = (Lvm.Replay.qOf tr i, Lvm.Replay.aOf tr i) :: tr.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi]
  congr 1
  simp only [Lvm.Replay.qOf, Lvm.Replay.aOf, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

private theorem rdStep4_rep_runSeq (π : ByteArray) (w : ℕ) :
    ∀ (m : ℕ) (ns : NS4) (k : NS4 → OProg Bool) (rest : Trace),
      ns.off + w * m ≤ π.size →
      ns.buf = π.extract (ns.off - ns.buf.size) ns.off →
      ns.buf.size ≤ ns.off →
      (repStep4 (rdStep4 π w) m ns k).runSeq rest =
        (k { ns with
          off := ns.off + w * m
          buf := π.extract (ns.off - ns.buf.size) (ns.off + w * m)
          acc := ((List.range m).map fun j => NV4.rd (ns.off + w * j) w).reverse ++ ns.acc }).runSeq rest
  | 0, ns, k, rest, _, hbuf, _ => by
    simp only [repStep4, Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil, List.reverse_nil,
      List.nil_append, ← hbuf]
  | m + 1, ns, k, rest, hsz, hbuf, hble => by
    have hmul : w * (m + 1) = w + w * m := by ring
    conv_lhs => rw [repStep4, rdStep4]
    have hnot : ¬ π.size - ns.off < w := by omega
    rw [ite_eq_right hnot]
    set ns1 : NS4 := { ns with
      off := ns.off + w
      buf := ns.buf ++ π.extract ns.off (ns.off + w)
      acc := NV4.rd ns.off w :: ns.acc }
    have hbuf1 : ns1.buf = π.extract (ns.off - ns.buf.size) (ns.off + w) := by
      dsimp only [ns1]
      conv_lhs => rw [hbuf]
      exact extract_append_extract π (by omega) (by omega) (by omega)
    have hszBuf1 : ns1.buf.size = ns.buf.size + w := by
      dsimp only [ns1]
      rw [ByteArray.size_append, ByteArray.size_extract]; omega
    have hsub1 : ns1.off - ns1.buf.size = ns.off - ns.buf.size := by rw [hszBuf1]; dsimp only [ns1]; omega
    have ih := rdStep4_rep_runSeq π w m ns1 k rest (by dsimp only [ns1]; omega)
      (by rw [hsub1]; exact hbuf1) (by rw [hszBuf1]; dsimp only [ns1]; omega)
    rw [ih]
    have hnsEq : ({ ns1 with
        off := ns1.off + w * m
        buf := π.extract (ns1.off - ns1.buf.size) (ns1.off + w * m)
        acc := ((List.range m).map fun j => NV4.rd (ns1.off + w * j) w).reverse ++ ns1.acc } : NS4) =
      { ns with
        off := ns.off + w * (m + 1)
        buf := π.extract (ns.off - ns.buf.size) (ns.off + w * (m + 1))
        acc := ((List.range (m + 1)).map fun j => NV4.rd (ns.off + w * j) w).reverse ++ ns.acc } := by
      have hoffEq : ns1.off + w * m = ns.off + w * (m + 1) := by dsimp only [ns1]; omega
      have haccEq : ((List.range m).map fun j => NV4.rd (ns1.off + w * j) w).reverse ++ ns1.acc =
          ((List.range (m + 1)).map fun j => NV4.rd (ns.off + w * j) w).reverse ++ ns.acc := by
        have ef : (fun j => NV4.rd (ns1.off + w * j) w) = (fun j => NV4.rd (ns.off + w * (j + 1)) w) := by
          funext j; dsimp only [ns1]; congr 1; ring
        rw [ef, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, List.append_assoc]
        simp only [Nat.mul_zero, Nat.add_zero, List.singleton_append, ns1]
        rfl
      dsimp only [ns1] at hoffEq hsub1 haccEq ⊢
      rw [hsub1, hoffEq, haccEq]
    rw [hnsEq]

/-- `absorbCapChunks4` sequentially consumes `rem` consecutive `544 B` `.fs` entries (`capChunkQuery4`). -/
private theorem absorbCapChunks4_runSeq {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws) :
    ∀ (rem ce st0 : ℕ) (k : Digest → ℕ → OProg Bool),
      ce + rem ≤ P.length →
      (∀ m < rem, P.getD (ce + m) default =
        ⟨.fs (if m = 0 then st0 else ce + m - 1) 0, capChunkQueryBytes4⟩) →
      (absorbCapChunks4 (reassemble4 P (decode6 P ws)) rem
          (Lvm.Replay.aOf (decode6 P ws) st0) (bodyTo4 (decode6 P ws) P ce).length k).runSeq
        ((decode6 P ws).drop ce) =
        (k (Lvm.Replay.aOf (decode6 P ws) (if rem = 0 then st0 else ce + rem - 1))
          (bodyTo4 (decode6 P ws) P (ce + rem)).length).runSeq ((decode6 P ws).drop (ce + rem))
  | 0, ce, st0, k, _, _ => by simp [absorbCapChunks4]
  | rem + 1, ce, st0, k, hle, hfs => by
    set tr := decode6 P ws
    set π := reassemble4 P tr
    have h0 := hfs 0 (by omega)
    simp only [Nat.add_zero, ↓reduceIte] at h0
    have hceLt : ce < P.length := by omega
    have hlenC : (Link4.contrib4 tr ce (P.getD ce default)).length = 32 * capChunkRoots4 := by
      rw [contrib4_fs_len hlink.size hceLt (by rw [h0]), h0]
      change capChunkQueryBytes4 - 32 = 32 * capChunkRoots4; decide
    have hbody1 : (bodyTo4 tr P (ce + 1)).length = (bodyTo4 tr P ce).length + 32 * capChunkRoots4 := by
      rw [bodyTo4_succ, List.length_append, hlenC]
    have hszLe : (bodyTo4 tr P ce).length + 32 * capChunkRoots4 ≤ π.size := by
      rw [← hbody1]; exact bodyTo4_len_le_size tr P (by omega)
    have hq0 : Lvm.Replay.qOf tr ce =
        capChunkQuery4 (Lvm.Replay.aOf tr st0)
          (π.extract (bodyTo4 tr P ce).length ((bodyTo4 tr P ce).length + 32 * capChunkRoots4)) := by
      have hq := qOf_fs_eq4 hplan hlink hceLt (by rw [h0])
      dsimp only at hq
      rw [h0] at hq
      exact hq
    have htrDrop : tr.drop ce = (Lvm.Replay.qOf tr ce, Lvm.Replay.aOf tr ce) :: tr.drop (ce + 1) :=
      trace_drop_cons (by rw [decode6_length]; exact hceLt)
    unfold absorbCapChunks4
    dsimp only
    rw [ite_eq_right (Nat.not_lt.mpr hszLe), htrDrop, OProg.runSeq, ite_eq_left hq0, ← hbody1]
    have ih := absorbCapChunks4_runSeq hplan hlink rem (ce + 1) ce k (by omega) fun m hm => by
      have hm1 := hfs (m + 1) (by omega)
      rw [show ce + 1 + m = ce + (m + 1) by omega, hm1]
      cases m <;> simp
    rw [ih]
    have hstEq : (if rem = 0 then ce else ce + 1 + rem - 1) = ce + (rem + 1) - 1 := by
      split_ifs <;> omega
    dsimp only [tr, π] at ih ⊢
    rw [hstEq, show ce + 1 + rem = ce + (rem + 1) by omega]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]

private theorem foldl_zipIdx_shift {α β : Type} (f : α → β → ℕ → α) :
    ∀ (l : List β) (s : ℕ) (acc0 : α),
      (l.zipIdx s).foldl (fun acc p => f acc p.1 p.2) acc0 =
        (l.zipIdx 0).foldl (fun acc p => f acc p.1 (s + p.2)) acc0
  | [], _, _ => rfl
  | x :: xs, s, acc0 => by
    simp only [List.zipIdx_cons, List.foldl_cons, Nat.add_zero]
    rw [foldl_zipIdx_shift f xs (s + 1), foldl_zipIdx_shift (fun acc b k => f acc b (s + k)) xs 1]
    congr 1; funext acc p; congr 1; omega

/-- `posRest4` sequentially consumes `cs.length` consecutive `32 B` ungrinded `.fs` draws. -/
private theorem posRest4_runSeq {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws) (ht : ℕ) :
    ∀ (cs : List ℕ) (i0 st0 : ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      i0 + cs.length ≤ P.length →
      ns.st = Lvm.Replay.aOf (decode6 P ws) st0 →
      ns.buf = ByteArray.empty →
      (∀ j < cs.length, P.getD (i0 + j) default = ⟨.fs (if j = 0 then st0 else i0 + j - 1) 0, 32⟩) →
      (posRest4 (reassemble4 P (decode6 P ws)) ht cs ns k).runSeq ((decode6 P ws).drop i0) =
        (k { ns with
          st := Lvm.Replay.aOf (decode6 P ws) (if cs.length = 0 then st0 else i0 + cs.length - 1)
          ps := (cs.zipIdx).foldl (fun ps p =>
            Lvm6.V.addPs ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf (decode6 P ws) (i0 + p.2)))) ns.ps
          acc := ((List.range cs.length).map fun j => NV4.draw (Lvm.Replay.aOf (decode6 P ws) (i0 + j))).reverse ++
            ns.acc }).runSeq ((decode6 P ws).drop (i0 + cs.length))
  | [], i0, st0, ns, k, _, hst, _, _ => by
    cases ns; simp [posRest4, List.zipIdx, Nat.add_zero] at hst ⊢; rw [hst]
  | c :: cs, i0, st0, ⟨off, buf, st, caps, ps, acc⟩, k, hle, hst, hbuf, hfs => by
    dsimp only at hst hbuf
    subst hbuf
    set tr := decode6 P ws
    set π := reassemble4 P tr
    have h0 := hfs 0 (by simp)
    simp only [Nat.add_zero, ↓reduceIte] at h0
    have hlt : i0 < P.length := by simp at hle; omega
    have hq0 : Lvm.Replay.qOf tr i0 = Lvm.digestBytes st ++ ByteArray.empty := by
      have hq := qOf_fs_eq4 hplan hlink (i := i0) hlt (by rw [h0])
      dsimp only at hq
      rw [h0] at hq
      have hemp : π.extract (bodyTo4 tr P i0).length ((bodyTo4 tr P i0).length + (32 - 32)) = ByteArray.empty :=
        extract_zero_empty π (bodyTo4 tr P i0).length
      rw [hemp] at hq
      rw [hq, hst]
    have hcap : 32 + ByteArray.empty.size ≤ queryCap := by decide
    have htrDrop : tr.drop i0 = (Lvm.Replay.qOf tr i0, Lvm.Replay.aOf tr i0) :: tr.drop (i0 + 1) :=
      trace_drop_cons (by rw [decode6_length]; exact hlt)
    unfold posRest4
    rw [ite_eq_left hcap, htrDrop, OProg.runSeq, ite_eq_left hq0]
    set ns1 : NS4 := ⟨off, ByteArray.empty, Lvm.Replay.aOf tr i0, caps,
      Lvm6.V.addPs ht c ps (Lvm.answerBits (Lvm.Replay.aOf tr i0)),
      NV4.draw (Lvm.Replay.aOf tr i0) :: acc⟩
    have ih := posRest4_runSeq hplan hlink ht cs (i0 + 1) i0 ns1 k (by simp at hle ⊢; omega) rfl rfl fun j hj => by
      have hj1 := hfs (j + 1) (by simp; omega)
      rw [show i0 + 1 + j = i0 + (j + 1) by omega, hj1]
      cases j <;> simp
    rw [ih]
    have hfold : ((c :: cs).zipIdx).foldl (fun ps p =>
        Lvm6.V.addPs ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf tr (i0 + p.2)))) ps =
        (cs.zipIdx).foldl (fun ps p =>
          Lvm6.V.addPs ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf tr (i0 + 1 + p.2)))) ns1.ps := by
      simp only [List.zipIdx_cons, List.foldl_cons, Nat.add_zero]
      rw [foldl_zipIdx_shift (fun ps x k => Lvm6.V.addPs ht x ps (Lvm.answerBits (Lvm.Replay.aOf tr (i0 + k)))) cs 1 ns1.ps]
      congr 1; funext ps' p; congr 3; omega
    have hacc : ((List.range cs.length).map fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + 1 + j))).reverse ++ ns1.acc =
        ((List.range (c :: cs).length).map fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + j))).reverse ++ acc := by
      have ef : (fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + 1 + j))) =
          (fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + (j + 1)))) := by
        funext j; congr 2; omega
      rw [ef, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
        List.append_assoc]
      simp only [Nat.add_zero, List.singleton_append, ns1]; rfl
    have hstEq : (if cs.length = 0 then i0 else i0 + (cs.length + 1) - 1) = i0 + (cs.length + 1) - 1 := by
      split_ifs <;> omega
    dsimp only [tr, π] at ih hfold hacc ⊢
    rw [show i0 + 1 + cs.length = i0 + (c :: cs).length by simp; omega]
    congr 1
    apply congrArg k
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
    rw [List.length_cons] at hacc
    rw [hstEq, hacc, ← hfold]

/-- Helper: `foldl addPs` over `cnts4 l` produces the exact `l.nOpen` positions `posL6`. -/
private theorem pos_foldl_eq_posL6 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    {l : Lev4} {pd0 : ℕ}
    (hpd : pd0 + l.draws ≤ P.length) (hper : 0 < l.per) (hfit : l.per * l.ht ≤ 128)
    (hlo : (l.draws - 1) * l.per < l.nOpen) (hhi : l.nOpen ≤ l.draws * l.per) :
    ((cnts4 l).zipIdx).foldl (fun ps p =>
      Lvm6.V.addPs l.ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf (decode6 P ws) (pd0 + p.2)))) [] =
      (List.range l.nOpen).map fun j => posL6 P ws (pd0 + j / l.per) (j % l.per * l.ht) l.ht := by
  have hstep : ∀ k ≤ l.draws,
      (((List.range k).map fun d => (min l.per (l.nOpen - d * l.per), d)).foldl (fun ps p =>
        Lvm6.V.addPs l.ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf (decode6 P ws) (pd0 + p.2)))) []) =
      (List.range (min (k * l.per) l.nOpen)).map fun j =>
        posL6 P ws (pd0 + j / l.per) (j % l.per * l.ht) l.ht := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.foldl_append]
      simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
      rw [ih (by omega)]
      unfold Lvm6.V.addPs
      rw [answerBits_mod_128, posList_eq_posL6_4 hplan hsz (by omega)
        (le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) hfit)]
      have hmin : min ((k + 1) * l.per) l.nOpen = min (k * l.per) l.nOpen + min l.per (l.nOpen - k * l.per) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hmin, List.range_add, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      have hkle : k * l.per ≤ l.nOpen := by
        have : k ≤ l.draws - 1 := by omega
        exact le_trans (Nat.mul_le_mul_right l.per this) (Nat.le_of_lt hlo)
      have hm : min (k * l.per) l.nOpen = k * l.per := Nat.min_eq_left hkle
      have hjper : j < l.per := lt_of_lt_of_le hj' (Nat.min_le_left _ _)
      simp only [Function.comp_def, hm]
      rw [Nat.add_comm (k * l.per) j, Nat.add_mul_div_right _ _ hper, Nat.div_eq_of_lt hjper, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjper]
  have hzip : (cnts4 l).zipIdx = (List.range l.draws).map fun d => (min l.per (l.nOpen - d * l.per), d) := by
    apply List.ext_getElem (by simp [cnts4])
    intro i hi1 _
    have hi : i < l.draws := by simpa [cnts4] using hi1
    simp [cnts4, hi]
  rw [hzip, hstep l.draws le_rfl, Nat.min_eq_right hhi]

private theorem digestAt_toList4 (π : ByteArray) {off : ℕ} (h : off + 32 ≤ π.size) :
    (Lvm.digestAt π off).toList = ((Lvm.Replay.bl π).drop off).take 32 := by
  apply List.ext_getElem (by rw [List.length_take, List.length_drop, Lvm6.Q.bl_size]; simp; omega)
  intro b hb1 _
  have hb32 : b < 32 := by simpa using hb1
  simp only [Lvm.digestAt, Vector.toList_ofFn, List.getElem_ofFn, Lvm.Replay.get!_bl,
    List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Lvm6.Q.bl_size]; omega), Option.getD_some]

/-- Construct `Open4Seq` + exact opened leaf offsets and `rowsOf` equality for one `.open4 idx` batch! -/
theorem open4Seq_of_laneLink4 {P : List PE6} {os : List Open4Q} {ws : List Word} {M : Mem}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {o : Open4Q} (ho : o ∈ os) (hce1 : 1 ≤ o.ce)
    (hpdLt : ∀ j < o.t, o.pd0 + j / o.per < P.length) (hperFit : o.per * o.h ≤ 128)
    (hcapEnt : ∀ m < 4, ∃ st', P.getD (o.ce + m) default = ⟨.fs st' 0, capChunkQueryBytes4⟩)
    (hopenEnt : ∀ j < o.t,
      P.getD (o.i0 + j * (1 + o.path4)) default = ⟨.leaf, o.row⟩ ∧
      ∀ lvl < o.path4, P.getD (o.i0 + j * (1 + o.path4) + 1 + lvl) default =
        ⟨.node (o.pd0 + j / o.per) (j % o.per * o.h) o.h (2 * lvl)
          (if lvl + 1 = o.path4 then some (o.ce, 32, 2 * o.path4) else none), nodePayloadBytes4W⟩)
    (hrow8 : o.row % 8 = 0) :
    let tr := decode6 P ws
    let π := reassemble4 P tr
    let ps := (List.range o.t).map fun j => posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h
    let offs := (List.range o.t).map fun j => (bodyTo4 tr P (o.i0 + j * (1 + o.path4))).length
    Open4Seq π (bodyTo4 tr P o.ce).length o.h capLog4 o.row ps (bodyTo4 tr P o.i0).length
      ((tr.drop o.i0).take (o.t * (1 + o.path4))) (bodyTo4 tr P (o.i0 + o.t * (1 + o.path4))).length offs ∧
    offs.map (fun off => Lvm.FS.padRowOf Lvm.FS.kOfBytes (o.row / 8) (o.row / 8)
      (((Lvm.Replay.bl π).drop off).take o.row)) =
      rowsOf M (canonOpenRows4 o (o.row / 8) (eLane6 P o.i0 + 1)) := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  obtain ⟨h2, h0, htail, _, hosB, _⟩ := plan4OkB_full hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ j, 1 ≤ j → j < P.length → (P.getD j default).len % 8 = 0 := fun j h1 hj => (htail j h1 hj).1
  obtain ⟨hi02, hi0End, hperPos, hp1, hhEq, hceLe⟩ := hosB o ho
  have hsz := hlink.size
  have hcapBody : ∀ m ≤ 4, (bodyTo4 tr P (o.ce + m)).length = (bodyTo4 tr P o.ce).length + 512 * m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨st', hst'⟩ := hcapEnt m (by omega)
      rw [show o.ce + (m + 1) = (o.ce + m) + 1 by omega, bodyTo4_succ, List.length_append, ih (by omega),
        contrib4_fs_len hsz (by omega) (by rw [hst']), hst']
      simp only [PE6.len, capChunkQueryBytes4, capChunkRoots4]; omega
  have hcapLane : ∀ m < 4, eLane6 P (o.ce + m) = eLane6 P o.ce + capChunkStride4 * m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨st', hst'⟩ := hcapEnt m (by omega)
      rw [show o.ce + (m + 1) = (o.ce + m) + 1 by omega,
        eLane6_step4 h0len h2 hmod (by omega) (by omega), ih (by omega), hst']
      simp only [PE6.len, capChunkStride4, capChunkQueryBytes4, capChunkRoots4]; omega
  have hshFit : ∀ j < o.t, j % o.per * o.h + o.h ≤ 128 := fun j _ => by
    have hm : j % o.per + 1 ≤ o.per := Nat.mod_lt j hperPos
    have hmul : (j % o.per + 1) * o.h ≤ o.per * o.h := Nat.mul_le_mul_right o.h hm
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hpos_of_posL6 : ∀ j < o.t,
      Lvm6.Q.posOf tr (o.pd0 + j / o.per) (j % o.per * o.h) o.h =
        posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h := fun j hj => by
    unfold Lvm6.Q.posOf
    have hf := hshFit j hj
    exact (Lvm6.Q.posL6_eq P ws _ (o.pd0 + j / o.per) (j % o.per * o.h) o.h fun n hn1 hn2 =>
      (testBit_drawN4 hplan hsz (hpdLt j hj) (by omega)).symm).symm
  have hsubPos : ∀ j < o.t, ∀ s w, s + w ≤ o.h →
      (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h / 2 ^ s) % 2 ^ w =
        posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + s) w := fun j hj s w hsw => by
    have hf := hshFit j hj
    rw [← hpos_of_posL6 j hj, Lvm6.Q.posOf,
      (Lvm6.Q.posL6_eq P ws _ (o.pd0 + j / o.per) (j % o.per * o.h + s) w fun n hn1 hn2 =>
        (testBit_drawN4 hplan hsz (hpdLt j hj) (by omega)).symm)]
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    by_cases ht : t < w
    · have hst : s + t < o.h := by omega
      simp only [ht, decide_true, Bool.true_and, hst, ↓reduceIte]
      congr 1; omega
    · simp [ht]
  -- Exact entry lane formula for every leaf and internal node of `o`
  have hopenLane : ∀ j < o.t, ∀ slot ≤ o.path4,
      eLane6 P (o.i0 + j * (1 + o.path4) + slot) =
        eLane6 P o.i0 + posStride4 o * j + (if slot = 0 then 0 else (5 + o.row / 8) + nodeStride4 * (slot - 1)) := by
    have hwithin : ∀ j < o.t, ∀ slot ≤ o.path4,
        eLane6 P (o.i0 + j * (1 + o.path4) + slot) =
          eLane6 P (o.i0 + j * (1 + o.path4)) + (if slot = 0 then 0 else (5 + o.row / 8) + nodeStride4 * (slot - 1)) := by
      intro j hj slot
      induction slot with
      | zero => intro _; simp
      | succ slot ih =>
        intro hsl
        have hidxLt : o.i0 + j * (1 + o.path4) + slot < P.length := by
          have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [← Nat.add_assoc, eLane6_step4 h0len h2 hmod (by omega) hidxLt, ih (by omega)]
        cases slot with
        | zero =>
          simp only [Nat.add_zero, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, Nat.sub_self,
            Nat.mul_zero, (hopenEnt j hj).1]
          omega
        | succ slot' =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hnd := (hopenEnt j hj).2 slot' (by omega)
          rw [show o.i0 + j * (1 + o.path4) + (slot' + 1) = o.i0 + j * (1 + o.path4) + 1 + slot' by omega, hnd]
          dsimp only; unfold nodeStride4 nodePayloadBytes4W; omega
    have hleaf : ∀ j < o.t, eLane6 P (o.i0 + j * (1 + o.path4)) = eLane6 P o.i0 + posStride4 o * j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hstep : o.i0 + (j + 1) * (1 + o.path4) = o.i0 + j * (1 + o.path4) + o.path4 + 1 := by ring
        have hidxLt : o.i0 + j * (1 + o.path4) + o.path4 < P.length := by
          have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [hstep, eLane6_step4 h0len h2 hmod (by omega) hidxLt, hwithin j (by omega) o.path4 le_rfl,
          ih (by omega)]
        have hnd := (hopenEnt j (by omega)).2 (o.path4 - 1) (by omega)
        rw [show o.i0 + j * (1 + o.path4) + o.path4 = o.i0 + j * (1 + o.path4) + 1 + (o.path4 - 1) by omega, hnd]
        simp only [show o.path4 ≠ 0 by omega, ↓reduceIte]
        have hns : nodeStride4 * (o.path4 - 1) + 21 = nodeStride4 * o.path4 := by unfold nodeStride4; omega
        unfold posStride4 nodePayloadBytes4W
        rw [Nat.mul_succ]; omega
    intro j hj slot hsl
    rw [hwithin j hj slot hsl, hleaf j hj]
  -- Exact body offset inside one opened position
  have hbodyWithin : ∀ j < o.t, ∀ slot ≤ o.path4 + 1,
      (bodyTo4 tr P (o.i0 + j * (1 + o.path4) + slot)).length =
        (bodyTo4 tr P (o.i0 + j * (1 + o.path4))).length +
          (if slot = 0 then 0 else o.row + 96 * (slot - 1)) := by
    intro j hj slot
    induction slot with
    | zero => intro _; simp
    | succ slot ih =>
      intro hsl
      have hidxLt : o.i0 + j * (1 + o.path4) + slot < P.length := by
        have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [← Nat.add_assoc, bodyTo4_succ, List.length_append, ih (by omega)]
      cases slot with
      | zero =>
        simp only [Nat.add_zero, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, Nat.sub_self,
          Nat.mul_zero, (hopenEnt j hj).1, Link4.contrib4, Lvm6.Q.bl_size]
        have hq : (Lvm.Replay.qOf tr (o.i0 + j * (1 + o.path4))).size = o.row := by
          rw [qOf_size6 P ws (by simpa using hidxLt) (Lvm6.Q.hB6 hsz (by simpa using hidxLt)), (hopenEnt j hj).1]
        rw [hq]
      | succ slot' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hnd := (hopenEnt j hj).2 slot' (by omega)
        have hEqIdx : o.i0 + j * (1 + o.path4) + (slot' + 1) = o.i0 + j * (1 + o.path4) + 1 + slot' := by omega
        rw [hEqIdx, hnd, Link4.contrib4]
        have hqsz : (Lvm.Replay.qOf tr (o.i0 + j * (1 + o.path4) + 1 + slot')).size = nodePayloadBytes4W := by
          rw [qOf_size6 P ws (by omega) (Lvm6.Q.hB6 hsz (by omega)), hnd]
        rw [sibs4Of_length _ _ hqsz]; omega
  -- Helper: digest of 4 consecutive stream words `a..a+3` equals `aOf tr k` when `lw` matches
  have hdigWordsEq : ∀ (a k : ℕ), a + 4 ≤ ws.length → k < P.length →
      (∀ l < 4, Lvm.QLink.lw ws (a + l) = Lvm.QLink.lw ws (ansLane6 P k + l)) →
      wordsBytes ((ws.drop a).take 4) = (Lvm.Replay.aOf tr k).toList := fun a k ha hk hlw => by
    rw [aOf_lanes4 hplan hsz hk]
    congr 1
    exact Lvm.QLink.slice_eq ha (ansLane6_bound4 h0len h2 hmod hsz hk) hlw
  -- Climb4Seq for any position `j < o.t` from `lvl` to `o.path4`
  have hclimbFrom : ∀ j < o.t, ∀ rem ≤ o.path4,
      let lvl := o.path4 - rem
      let p := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h
      let prevIdx := o.i0 + j * (1 + o.path4) + lvl
      Climb4Seq π rem (Lvm.Replay.aOf tr prevIdx) (p / 4 ^ lvl)
        (bodyTo4 tr P (prevIdx + 1)).length
        ((tr.drop (prevIdx + 1)).take rem)
        (Lvm.Replay.aOf tr (o.i0 + j * (1 + o.path4) + o.path4))
        (bodyTo4 tr P (o.i0 + j * (1 + o.path4) + o.path4 + 1)).length := by
    intro j hj rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero, List.take_zero, Climb4Seq, true_and]
    | succ rem ih =>
      intro hrem
      set lvl := o.path4 - (rem + 1)
      set p := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h
      set prevIdx := o.i0 + j * (1 + o.path4) + lvl
      set nodeIdx := prevIdx + 1
      have hlvlLt : lvl < o.path4 := by omega
      have hndEq : P.getD nodeIdx default =
          ⟨.node (o.pd0 + j / o.per) (j % o.per * o.h) o.h (2 * lvl)
            (if lvl + 1 = o.path4 then some (o.ce, 32, 2 * o.path4) else none), nodePayloadBytes4W⟩ := by
        have := (hopenEnt j hj).2 lvl hlvlLt
        rwa [show o.i0 + j * (1 + o.path4) + 1 + lvl = nodeIdx by omega] at this
      have hnodeLt : nodeIdx < P.length := by
        have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hqsz : (Lvm.Replay.qOf tr nodeIdx).size = nodePayloadBytes4W := by
        rw [qOf_size6 P ws hnodeLt (Lvm6.Q.hB6 hsz hnodeLt), hndEq]
      have hcontrib : Link4.contrib4 tr nodeIdx (P.getD nodeIdx default) =
          sibs4Of (Lvm.Replay.qOf tr nodeIdx) (p / 4 ^ lvl) := by
        rw [hndEq, Link4.contrib4, hpos_of_posL6 j hj, show (2 : ℕ) ^ (2 * lvl) = 4 ^ lvl by rw [pow_mul]; rfl]
      have hbodyNext : (bodyTo4 tr P (nodeIdx + 1)).length = (bodyTo4 tr P nodeIdx).length + 96 := by
        rw [bodyTo4_succ, List.length_append, hcontrib, sibs4Of_length _ _ hqsz]
      have hsz96 : (bodyTo4 tr P nodeIdx).length + 96 ≤ π.size := by
        rw [← hbodyNext]; exact bodyTo4_len_le_size tr P (by omega)
      -- Siblings from `π` at `(bodyTo4 tr P nodeIdx).length + 32*k`
      have hsib : ∀ k < 3, (Lvm.digestAt π ((bodyTo4 tr P nodeIdx).length + 32 * k)).toList =
          ((sibs4Of (Lvm.Replay.qOf tr nodeIdx) (p / 4 ^ lvl)).drop (32 * k)).take 32 := fun k hk => by
        have hlenC : (Link4.contrib4 tr nodeIdx (P.getD nodeIdx default)).length = 96 := by
          rw [hcontrib, sibs4Of_length _ _ hqsz]
        have hext := extract_reassemble4_sub tr P hnodeLt (a := 32 * k) (len := 32) (by omega)
        rw [hcontrib, Lvm.Replay.bl_extract, Nat.add_sub_cancel_left] at hext
        rw [digestAt_toList4 π (by omega), hext]
      -- Predecessor digest in `qOf tr nodeIdx` at slot `(p / 4 ^ lvl) % 4`
      have hslotEq : (p / 4 ^ lvl) % 4 = posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2 := by
        have h := hsubPos j hj (2 * lvl) 2 (by omega)
        rwa [show (2 : ℕ) ^ (2 * lvl) = 4 ^ lvl by rw [pow_mul]; rfl] at h
      have hwinCur : Lvm.FS.win (Lvm.Replay.qOf tr nodeIdx) (32 * ((p / 4 ^ lvl) % 4)) =
          Lvm.Replay.aOf tr prevIdx := by
        obtain ⟨_, hndL⟩ := hlink.openNode4 o ho j hj lvl hlvlLt
        have hnodeLane : eLane6 P nodeIdx = eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * lvl := by
          have := hopenLane j hj (lvl + 1) (by omega)
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
          rw [show nodeIdx = o.i0 + j * (1 + o.path4) + (lvl + 1) by omega, this]; omega
        have hprevAns : ansLane6 P prevIdx =
            if lvl = 0 then eLane6 P o.i0 + posStride4 o * j + 1 + o.row / 8
            else eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (lvl - 1) + 17 := by
          have hp0 : prevIdx ≠ 0 := by omega
          dsimp only [prevIdx] at hp0 ⊢
          simp only [ansLane6, hp0, ↓reduceIte]
          cases hlv : lvl with
          | zero =>
            have hpl := hopenLane j hj 0 (Nat.zero_le _)
            simp only [↓reduceIte, Nat.add_zero] at hpl ⊢
            rw [(hopenEnt j hj).1, hpl]
          | succ lvl' =>
            have hpl := hopenLane j hj (lvl' + 1) (by omega)
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hpl ⊢
            have hpe := (hopenEnt j hj).2 lvl' (by omega)
            rw [show o.i0 + j * (1 + o.path4) + (lvl' + 1) = o.i0 + j * (1 + o.path4) + 1 + lvl' by omega, hpe]
            rw [show o.i0 + j * (1 + o.path4) + 1 + lvl' = o.i0 + j * (1 + o.path4) + (lvl' + 1) by omega, hpl]
            simp only [PE6.len, nodePayloadBytes4W]; omega
        have hslotLt : (p / 4 ^ lvl) % 4 < 4 := Nat.mod_lt _ (by decide)
        have hwinBl : (Lvm.FS.win (Lvm.Replay.qOf tr nodeIdx) (32 * ((p / 4 ^ lvl) % 4))).toList =
            wordsBytes ((ws.drop (eLane6 P nodeIdx + 1 + 4 * ((p / 4 ^ lvl) % 4))).take 4) := by
          have hbm := bOff6_mod8 h0len h2 hmod nodeIdx hnodeLt.le (by omega)
          have h32 : 32 * ((p / 4 ^ lvl) % 4) + 32 ≤ (Lvm.Replay.qOf tr nodeIdx).size := by
            rw [hqsz]; unfold nodePayloadBytes4W; omega
          have hw32 : (Lvm.FS.win (Lvm.Replay.qOf tr nodeIdx) (32 * ((p / 4 ^ lvl) % 4))).toList =
              ((Lvm.Replay.bl (Lvm.Replay.qOf tr nodeIdx)).drop (32 * ((p / 4 ^ lvl) % 4))).take 32 := by
            have hqb : Lvm.FS.qb (Lvm.Replay.qOf tr nodeIdx) = Lvm.Replay.bl (Lvm.Replay.qOf tr nodeIdx) := rfl
            apply List.ext_getElem (by rw [List.length_take, List.length_drop, Lvm6.Q.bl_size]; simp; omega)
            intro b hb1 _
            have hb32 : b < 32 := by simpa using hb1
            simp only [Lvm.FS.win, Lvm.FS.dg, Vector.toList_ofFn, List.getElem_ofFn, List.getElem_take,
              List.getElem_drop, hqb]
            rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem (by rw [Lvm6.Q.bl_size]; omega),
              Option.getD_some]
          rw [hw32, bl_qOf6 P ws hnodeLt, hndEq, List.drop_take, List.take_take,
            Nat.min_eq_left (by simp only [PE6.len, nodePayloadBytes4W]; omega), List.drop_drop,
            show (32 : ℕ) = 8 * 4 from rfl,
            show bOff6 P nodeIdx + 8 + 32 * ((p / 4 ^ lvl) % 4) = 8 * (eLane6 P nodeIdx + 1 + 4 * ((p / 4 ^ lvl) % 4)) by
              simp only [eLane6]; omega,
            Lvm.QLink.wordsBytes_slice]
        apply Vector.ext; intro b hb
        have hlist : (Lvm.FS.win (Lvm.Replay.qOf tr nodeIdx) (32 * ((p / 4 ^ lvl) % 4))).toList =
            (Lvm.Replay.aOf tr prevIdx).toList := by
          rw [hwinBl]
          have hnb := eLane6_bound4 h0len h2 hmod hsz (by omega : 1 ≤ nodeIdx) hnodeLt
          rw [hndEq] at hnb
          refine hdigWordsEq _ prevIdx (by simp only [PE6.len, nodePayloadBytes4W] at hnb; omega) (by omega) fun l hl => ?_
          have heq := (hndL l hl).symm
          rw [← hslotEq, ← hnodeLane, ← hprevAns] at heq
          exact heq
        have hbi := congrArg (fun l => l[b]?) hlist
        simpa [Vector.getElem?_toList, hb] using hbi
      have hqNode : nodeQuery4W ((p / 4 ^ lvl) % 4) (Lvm.Replay.aOf tr prevIdx)
          (Lvm.digestAt π (bodyTo4 tr P nodeIdx).length)
          (Lvm.digestAt π ((bodyTo4 tr P nodeIdx).length + 32))
          (Lvm.digestAt π ((bodyTo4 tr P nodeIdx).length + 64)) = Lvm.Replay.qOf tr nodeIdx := by
        have hmod4 : ((p / 4 ^ lvl) % 4) % 4 = (p / 4 ^ lvl) % 4 := Nat.mod_mod _ 4
        have hsibsMod : sibs4Of (Lvm.Replay.qOf tr nodeIdx) ((p / 4 ^ lvl) % 4) =
            sibs4Of (Lvm.Replay.qOf tr nodeIdx) (p / 4 ^ lvl) := by simp [sibs4Of, hmod4]
        have hwin' : Lvm.FS.win (Lvm.Replay.qOf tr nodeIdx) (32 * (((p / 4 ^ lvl) % 4) % 4)) =
            Lvm.Replay.aOf tr prevIdx := by rwa [hmod4]
        rw [← hwin']
        exact nodeQuery4W_of_sibs4 (Lvm.Replay.qOf tr nodeIdx) ((p / 4 ^ lvl) % 4) hqsz _ _ _
          (by rw [hsibsMod]; simpa using hsib 0 (by decide))
          (by rw [hsibsMod]; simpa using hsib 1 (by decide))
          (by rw [hsibsMod]; simpa using hsib 2 (by decide))
      have htakeSucc : (tr.drop nodeIdx).take (rem + 1) =
          (Lvm.Replay.qOf tr nodeIdx, Lvm.Replay.aOf tr nodeIdx) :: (tr.drop (nodeIdx + 1)).take rem := by
        rw [trace_drop_cons (by rw [decode6_length]; exact hnodeLt), List.take_succ_cons]
      have hnext := ih (by omega)
      have hsubEq : o.path4 - rem = lvl + 1 := by omega
      have hdiv4 : p / 4 ^ lvl / 4 = p / 4 ^ (lvl + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
      simp only [hsubEq] at hnext
      refine ⟨hsz96, Lvm.Replay.aOf tr nodeIdx, (tr.drop (nodeIdx + 1)).take rem, ?_, ?_⟩
      · rw [htakeSucc, hqNode]
      · rw [hdiv4, ← hbodyNext]
        simpa [prevIdx, nodeIdx, Nat.add_assoc] using hnext
  -- Cap hit for every `j < o.t`
  have hcapHitJ : ∀ j < o.t,
      let p := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h
      let topIdx := o.i0 + j * (1 + o.path4) + o.path4
      capHit4 π (bodyTo4 tr P o.ce).length o.h capLog4 p (Lvm.Replay.aOf tr topIdx) = true := fun j hj => by
    dsimp only
    set p := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h
    set topIdx := o.i0 + j * (1 + o.path4) + o.path4
    have hpLt : p < 2 ^ o.h := Lvm6.Q.posL6_lt ..
    have hidxEq : p % 2 ^ o.h / 2 ^ (o.h - capLog4) =
        posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6 := by
      have h := hsubPos j hj (2 * o.path4) 6 (by omega)
      have hdivLt : p / 2 ^ (2 * o.path4) < 2 ^ 6 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
        rwa [show 6 + 2 * o.path4 = o.h by omega]
      rw [Nat.mod_eq_of_lt hpLt, show o.h - capLog4 = 2 * o.path4 by unfold capLog4; omega,
        ← Nat.mod_eq_of_lt hdivLt]
      exact h
    set capIdx := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6
    have hcapLt : capIdx < 64 := Lvm6.Q.posL6_lt ..
    unfold capHit4
    simp only [hidxEq, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hcapLt, ?_⟩
    set c := capIdx / 16
    set r := capIdx % 16
    have hc4 : c < 4 := by omega
    have hr16 : r < 16 := by omega
    have hceMLt : o.ce + c < P.length := by omega
    obtain ⟨st', hst'⟩ := hcapEnt c hc4
    have hcoEq : (bodyTo4 tr P o.ce).length + 32 * capIdx = (bodyTo4 tr P (o.ce + c)).length + 32 * r := by
      rw [hcapBody c (by omega)]; omega
    have hlenC : (Link4.contrib4 tr (o.ce + c) (P.getD (o.ce + c) default)).length = 512 := by
      rw [contrib4_fs_len hsz hceMLt (by rw [hst']), hst']
      change capChunkQueryBytes4 - 32 = 512; decide
    have hext := extract_reassemble4_sub tr P hceMLt (a := 32 * r) (len := 32) (by omega)
    have hdigBl : (Lvm.digestAt π ((bodyTo4 tr P o.ce).length + 32 * capIdx)).toList =
        wordsBytes ((ws.drop (eLane6 P o.ce + 5 + capChunkOffset4 capIdx)).take 4) := by
      rw [hcoEq]
      have h1 : (Lvm.digestAt π ((bodyTo4 tr P (o.ce + c)).length + 32 * r)).toList =
          ((Link4.contrib4 tr (o.ce + c) (P.getD (o.ce + c) default)).drop (32 * r)).take 32 := by
        have hceBodyLe : (bodyTo4 tr P (o.ce + c)).length + 32 * r + 32 ≤ π.size := by
          have hle1 := bodyTo4_len_le_size tr P (k := o.ce + c + 1) (by omega)
          rw [bodyTo4_succ, List.length_append, hlenC] at hle1; dsimp only [π] at hle1 ⊢; omega
        rw [Lvm.Replay.bl_extract, Nat.add_sub_cancel_left] at hext
        rw [digestAt_toList4 π hceBodyLe, hext]
      rw [h1, hst', Link4.contrib4, bl_qOf6 P ws hceMLt, hst', List.drop_drop, List.drop_take,
        List.take_take, Nat.min_eq_left (by simp only [PE6.len, capChunkQueryBytes4, capChunkRoots4]; omega), List.drop_drop,
        show (32 : ℕ) = 8 * 4 from rfl]
      have hbm := bOff6_mod8 h0len h2 hmod (o.ce + c) hceMLt.le (by omega)
      have hcl := hcapLane c hc4
      rw [show bOff6 P (o.ce + c) + 8 + (32 + 32 * r) = 8 * (eLane6 P o.ce + 5 + capChunkOffset4 capIdx) by
        have hbm2 := hbm.2
        simp only [capChunkOffset4, capChunkStride4] at hcl ⊢
        omega,
        Lvm.QLink.wordsBytes_slice]
    have htopLt : topIdx < P.length := by
      have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have htopAns : ansLane6 P topIdx =
        eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17 := by
      have htl := hopenLane j hj o.path4 le_rfl
      have htnd := (hopenEnt j hj).2 (o.path4 - 1) (by omega)
      have ht0 : topIdx ≠ 0 := by omega
      simp only [ansLane6, ht0, ↓reduceIte]
      rw [show topIdx = o.i0 + j * (1 + o.path4) + 1 + (o.path4 - 1) by omega, htnd]
      rw [show o.i0 + j * (1 + o.path4) + 1 + (o.path4 - 1) = o.i0 + j * (1 + o.path4) + o.path4 by omega, htl]
      simp only [show o.path4 ≠ 0 by omega, ↓reduceIte, PE6.len, nodePayloadBytes4W]; omega
    have hcapBnd : eLane6 P o.ce + 5 + capChunkOffset4 capIdx + 4 ≤ ws.length := by
      have hcb := eLane6_bound4 h0len h2 hmod hsz (by omega : 1 ≤ o.ce + c) hceMLt
      rw [hst', hcapLane c hc4] at hcb
      simp only [PE6.len, capChunkQueryBytes4, capChunkStride4, capChunkRoots4] at hcb
      simp only [capChunkOffset4, capChunkStride4, capChunkQueryBytes4, capChunkRoots4]; omega
    apply Vector.ext; intro b hb
    have hlist : (Lvm.digestAt π ((bodyTo4 tr P o.ce).length + 32 * capIdx)).toList =
        (Lvm.Replay.aOf tr topIdx).toList := by
      rw [hdigBl]
      refine hdigWordsEq _ topIdx hcapBnd htopLt fun l hl => ?_
      rw [htopAns]
      exact (hlink.openCap4 o ho j hj l hl).symm
    have hbi := congrArg (fun l => l[b]?) hlist
    simpa [Vector.getElem?_toList, hb] using hbi
  -- Assemble `Open4Seq` over `j = o.t - k .. o.t` by induction on `k ≤ o.t`
  have hopenSuffix : ∀ k ≤ o.t,
      let j0 := o.t - k
      let psS := ((List.range k).map fun d => posL6 P ws (o.pd0 + (j0 + d) / o.per) ((j0 + d) % o.per * o.h) o.h)
      let offsS := ((List.range k).map fun d => (bodyTo4 tr P (o.i0 + (j0 + d) * (1 + o.path4))).length)
      Open4Seq π (bodyTo4 tr P o.ce).length o.h capLog4 o.row psS
        (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length
        ((tr.drop (o.i0 + j0 * (1 + o.path4))).take (k * (1 + o.path4)))
        (bodyTo4 tr P (o.i0 + o.t * (1 + o.path4))).length offsS := by
    intro k
    induction k with
    | zero =>
      intro _; simp [Open4Seq]
    | succ k ih =>
      intro hk
      set j0 := o.t - (k + 1)
      have hj0 : j0 < o.t := by omega
      have hleafIdxLt : o.i0 + j0 * (1 + o.path4) < P.length := by
        have : (j0 + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj0
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hleafEnt := (hopenEnt j0 hj0).1
      have hleafLen : (Link4.contrib4 tr (o.i0 + j0 * (1 + o.path4)) (P.getD (o.i0 + j0 * (1 + o.path4)) default)).length = o.row := by
        rw [hleafEnt, Link4.contrib4, Lvm6.Q.bl_size, qOf_size6 P ws hleafIdxLt (Lvm6.Q.hB6 hsz hleafIdxLt), hleafEnt]
      have hbody1 : (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4) + 1)).length =
          (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length + o.row := by
        rw [bodyTo4_succ, List.length_append, hleafLen]
      have hszRow : o.row ≤ π.size - (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length := by
        have hle1 := bodyTo4_len_le_size tr P (k := o.i0 + j0 * (1 + o.path4) + 1) (by omega)
        rw [hbody1] at hle1; dsimp only [π] at hle1 ⊢; omega
      have hqLeaf : π.extract (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length
          ((bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length + o.row) =
          Lvm.Replay.qOf tr (o.i0 + j0 * (1 + o.path4)) := by
        have hext := extract_reassemble4_at tr P hleafIdxLt
        rw [hleafLen] at hext
        rw [hext, hleafEnt, Link4.contrib4]
        exact Lvm6.Q.ba_of_bl (Lvm.Replay.bl_mk _)
      have htrSplit : (tr.drop (o.i0 + j0 * (1 + o.path4))).take ((k + 1) * (1 + o.path4)) =
          (Lvm.Replay.qOf tr (o.i0 + j0 * (1 + o.path4)), Lvm.Replay.aOf tr (o.i0 + j0 * (1 + o.path4))) ::
            ((tr.drop (o.i0 + j0 * (1 + o.path4) + 1)).take o.path4 ++
              (tr.drop (o.i0 + (j0 + 1) * (1 + o.path4))).take (k * (1 + o.path4))) := by
        have hlenEq : (k + 1) * (1 + o.path4) = 1 + (o.path4 + k * (1 + o.path4)) := by ring
        rw [hlenEq, show (1 + (o.path4 + k * (1 + o.path4))) = (o.path4 + k * (1 + o.path4)) + 1 by omega,
          trace_drop_cons (by rw [decode6_length]; exact hleafIdxLt), List.take_succ_cons, List.take_add,
          List.drop_drop, show o.i0 + j0 * (1 + o.path4) + 1 + o.path4 = o.i0 + (j0 + 1) * (1 + o.path4) by ring]
      have hclimb0 := hclimbFrom j0 hj0 o.path4 le_rfl
      simp only [Nat.sub_self, Nat.add_zero, pow_zero, Nat.div_one] at hclimb0
      have hrest := ih (by omega)
      have hnextJ : o.t - k = j0 + 1 := by omega
      simp only [hnextJ] at hrest
      have hpsCons : (List.range (k + 1)).map (fun d => posL6 P ws (o.pd0 + (j0 + d) / o.per) ((j0 + d) % o.per * o.h) o.h) =
          posL6 P ws (o.pd0 + j0 / o.per) (j0 % o.per * o.h) o.h ::
            (List.range k).map (fun d => posL6 P ws (o.pd0 + (j0 + 1 + d) / o.per) ((j0 + 1 + d) % o.per * o.h) o.h) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, Function.comp_def]
        congr 1; apply List.map_congr_left; intro d _
        rw [show j0 + (d + 1) = j0 + 1 + d by omega]
      have hoffsCons : (List.range (k + 1)).map (fun d => (bodyTo4 tr P (o.i0 + (j0 + d) * (1 + o.path4))).length) =
          (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length ::
            (List.range k).map (fun d => (bodyTo4 tr P (o.i0 + (j0 + 1 + d) * (1 + o.path4))).length) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, Function.comp_def]
        congr 1; apply List.map_congr_left; intro d _
        rw [show j0 + (d + 1) = j0 + 1 + d by omega]
      dsimp only
      rw [hpsCons, Open4Seq]
      refine ⟨hszRow, Lvm.Replay.aOf tr (o.i0 + j0 * (1 + o.path4)),
        Lvm.Replay.aOf tr (o.i0 + j0 * (1 + o.path4) + o.path4),
        (bodyTo4 tr P (o.i0 + (j0 + 1) * (1 + o.path4))).length,
        (List.range k).map (fun d => (bodyTo4 tr P (o.i0 + (j0 + 1 + d) * (1 + o.path4))).length),
        (tr.drop (o.i0 + j0 * (1 + o.path4) + 1)).take o.path4,
        (tr.drop (o.i0 + (j0 + 1) * (1 + o.path4))).take (k * (1 + o.path4)),
        ?_, ?_, hcapHitJ j0 hj0, hrest, hoffsCons⟩
      · rw [htrSplit, hqLeaf]
      · have hpMod : posL6 P ws (o.pd0 + j0 / o.per) (j0 % o.per * o.h) o.h % 2 ^ o.h =
            posL6 P ws (o.pd0 + j0 / o.per) (j0 % o.per * o.h) o.h := Nat.mod_eq_of_lt (Lvm6.Q.posL6_lt ..)
        rw [show (o.h - capLog4) / 2 = o.path4 by unfold capLog4; omega, hpMod, ← hbody1,
          show o.i0 + (j0 + 1) * (1 + o.path4) = o.i0 + j0 * (1 + o.path4) + o.path4 + 1 by ring]
        exact hclimb0
  refine ⟨?_, ?_⟩
  · have h := hopenSuffix o.t le_rfl
    simpa [Nat.sub_self] using h
  · -- Prove opened rows equal `rowsOf M (canonOpenRows4 o (o.row / 8) (eLane6 P o.i0 + 1))`
    unfold Lvm6.QC.rowsOf canonOpenRows4 canonOpenRow4
    simp only [Nat.sub_self, List.replicate_zero, List.nil_append, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    have hleafIdxLt : o.i0 + j * (1 + o.path4) < P.length := by
      have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hleafEnt := (hopenEnt j hj').1
    have hleafLane : eLane6 P (o.i0 + j * (1 + o.path4)) = eLane6 P o.i0 + posStride4 o * j := by
      simpa using hopenLane j hj' 0 (Nat.zero_le _)
    have hleafLen : (Link4.contrib4 tr (o.i0 + j * (1 + o.path4)) (P.getD (o.i0 + j * (1 + o.path4)) default)).length = o.row := by
      rw [hleafEnt, Link4.contrib4, Lvm6.Q.bl_size, qOf_size6 P ws hleafIdxLt (Lvm6.Q.hB6 hsz hleafIdxLt), hleafEnt]
    have hrowBytes : ((Lvm.Replay.bl π).drop (bodyTo4 tr P (o.i0 + j * (1 + o.path4))).length).take o.row =
        Lvm.Replay.bl (Lvm.Replay.qOf tr (o.i0 + j * (1 + o.path4))) := by
      obtain ⟨rest, hr⟩ := bodyTo4_at tr P hleafIdxLt
      dsimp only [π]
      rw [reassemble4, Lvm.Replay.bl_mk, hr, List.append_assoc, List.drop_left,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hleafEnt, Link4.contrib4]
    dsimp only [tr, π] at hrowBytes ⊢
    simp only [Function.comp_def, Lvm.FS.padRowOf_full _ le_rfl, Lvm.FS.rowOf, hrowBytes, List.map_map]
    apply List.map_congr_left
    intro m hm
    have hm' := List.mem_range.mp hm
    have hlb := eLane6_bound4 h0len h2 hmod hsz (by omega : 1 ≤ o.i0 + j * (1 + o.path4)) hleafIdxLt
    rw [hleafEnt, hleafLane] at hlb
    simp only [PE6.len] at hlb
    have hcellLt : eLane6 P o.i0 + 1 + j * posStride4 o + m < ws.length := by
      rw [Nat.mul_comm j (posStride4 o)]; omega
    have hbm := bOff6_mod8 h0len h2 hmod (o.i0 + j * (1 + o.path4)) hleafIdxLt.le (by omega)
    show Lvm.FS.kOfBytes _ = lk M (eLane6 P o.i0 + 1 + j * posStride4 o + m)
    rw [lk, hM _ hcellLt]
    refine kOf_lane4 hcellLt fun b hb => ?_
    rw [bl_qOf6 P ws hleafIdxLt, hleafEnt, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hb,
      List.getElem?_drop, List.getElem?_take_of_lt (by dsimp only; omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    congr 1
    have hdiv : bOff6 P (o.i0 + j * (1 + o.path4)) / 8 = eLane6 P o.i0 + j * posStride4 o := by
      have : eLane6 P (o.i0 + j * (1 + o.path4)) = bOff6 P (o.i0 + j * (1 + o.path4)) / 8 := rfl
      rw [hleafLane, Nat.mul_comm (posStride4 o) j] at this
      exact this.symm
    omega

/-- Map a plain `Item4` (`.E`, `.K`, `.G`, `.D`, `.B`) to its `Lvm6.Item`. -/
def toItem6 : Item4 → Option Lvm6.Item
  | .E k => some (.E k)
  | .K k => some (.K k)
  | .G g => some (.G g)
  | .D k => some (.D k)
  | .B   => some .B
  | _    => none

def isPlain4 : Item4 → Bool
  | .E _ | .K _ | .G _ | .D _ | .B => true
  | _ => false

theorem toItem6_of_plain {it : Item4} (hp : isPlain4 it = true) : ∃ x : Lvm6.Item, toItem6 it = some x := by
  cases it <;> simp [isPlain4, toItem6] at hp ⊢

/-- **Single-item `stepItem4` `runSeq` simulation**:
executes ANY `Item4` on `tr.drop w.i`, preserves `Inv4`, and returns the exact new `NS4` state and transcript segment! -/
theorem sim_stepItem4 {P : List PE6} {os : List Open4Q} {L : List Lev4} {ws : List Word} {M : Mem}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P ws)
    (it : Item4) {w : WS4Sim} {capCnt openIdx : ℕ} {lastPos : Option ℕ} {ns : NS4} {R : List Item4}
    (hInv : Inv4 P os L ws w capCnt openIdx lastPos ns (it :: R)) :
    let tr := decode6 P ws
    let π := reassemble4 P tr
    let w' := (stepPlan4 L w it).2
    let m' := stepMeta4 capCnt openIdx lastPos it
    ∃ seg : List NV4, ∃ ns' : NS4,
      ns'.acc = seg ++ ns.acc ∧
      Inv4 P os L ws w' m'.1 m'.2.1 m'.2.2 ns' R ∧
      (∀ k : NS4 → OProg Bool,
        (stepItem4 π L it ns k).runSeq (tr.drop w.i) = (k ns').runSeq (tr.drop w'.i)) ∧
      (match it with
       | .E n =>
         EvMatch M (layItems [.E n] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧ PowLay M (layItems [.E n] (laneW4 P w)) ∧
         layEnd [.E n] (laneW4 P w) = laneW4 P w'
       | .K n =>
         EvMatch M (layItems [.K n] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧ PowLay M (layItems [.K n] (laneW4 P w)) ∧
         layEnd [.K n] (laneW4 P w) = laneW4 P w'
       | .G g =>
         EvMatch M (layItems [.G g] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧ PowLay M (layItems [.G g] (laneW4 P w)) ∧
         layEnd [.G g] (laneW4 P w) = laneW4 P w'
       | .D n =>
         EvMatch M (layItems [.D n] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧ PowLay M (layItems [.D n] (laneW4 P w)) ∧
         layEnd [.D n] (laneW4 P w) = laneW4 P w'
       | .B =>
         EvMatch M (layItems [.B] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧ PowLay M (layItems [.B] (laneW4 P w)) ∧
         layEnd [.B] (laneW4 P w) = laneW4 P w'
       | .cap4 idx =>
         valsOfNV4 π seg = [.cap (L.getD idx default).ht ((L.getD idx default).leafB / 8)]
       | .pos idx g =>
         EvMatch M (layItems [.G g, .D ((L.getD idx default).draws - 1)] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧
         PowLay M (layItems [.G g, .D ((L.getD idx default).draws - 1)] (laneW4 P w))
       | .open4 idx =>
         let o := os.getD openIdx default
         valsOfNV4 π seg = [.rows idx
           ((List.range o.t).map fun j => posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h)
           (rowsOf M (canonOpenRows4 o (o.row / 8) (eLane6 P o.i0 + 1)))]) := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  obtain ⟨h2, h0, htail, hfsP, hosB, _⟩ := plan4OkB_full hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ j, 1 ≤ j → j < P.length → (P.getD j default).len % 8 = 0 := fun j h1 hj => (htail j h1 hj).1
  have hsz := hlink.size
  obtain ⟨hwi2, hwiLe, hstLt, hbuf8, hoffEq, hoffLe, hstEq, hbufEq, hcapsLen, hcaps, hpsInv, hdrop, hok⟩ := hInv
  have hStepLen := stepPlan4_len_eq L w it
  have hdrop' : P.drop (stepPlan4 L w it).2.i = (walkPlan4Sim L (stepPlan4 L w it).2 R).1 := by
    rw [hStepLen.2, ← List.drop_drop, hdrop, walkPlan4Sim, List.drop_left]
  have hwi'Le : (stepPlan4 L w it).2.i ≤ P.length := by
    have hlen : (P.drop w.i).length = (walkPlan4Sim L w (it :: R)).1.length := congrArg List.length hdrop
    simp only [List.length_drop, walkPlan4Sim, List.length_append] at hlen; omega
  have hbufSz : ns.buf.size = w.buf := by
    have hle : (bodyTo4 (decode6 P ws) P w.i).length + w.buf ≤ (reassemble4 P (decode6 P ws)).size := by omega
    rw [hbufEq, ByteArray.size_extract, Nat.min_eq_left hle, Nat.add_sub_cancel_left]
  have hsubOff : ns.off - ns.buf.size = (bodyTo4 (decode6 P ws) P w.i).length := by rw [hoffEq, hbufSz]; omega
  have hgetD_take_drop : ∀ (l : List UInt8) (o n i : ℕ), i < n → ((l.drop o).take n).getD i 0 = l.getD (o + i) 0 :=
    fun l o n i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  have hforall₂_range : ∀ {α β : Type} {Rel : α → β → Prop} {f : ℕ → α} {g : ℕ → β} {k : ℕ},
      (∀ j < k, Rel (f j) (g j)) → List.Forall₂ Rel ((List.range k).map f) ((List.range k).map g) :=
    fun h => by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun j hj => h j (List.mem_range.mp hj)
  cases it with
  | E n =>
    have hok' : schedOk4B L os { w with buf := w.buf + 16 * n } capCnt openIdx lastPos R = true := hok
    have hoff'Le : ns.off + 16 * n ≤ π.size := by
      by_cases h0n : n = 0
      · subst h0n; simpa using hoffLe
      · obtain ⟨st, g, len, es, he, hlen⟩ := first_fs4 R { w with buf := w.buf + 16 * n } capCnt openIdx lastPos hok' (by dsimp only; omega)
        have hdropE : P.drop w.i = [⟨.fs st g, len⟩] ++ es := by simpa [walkPlan4Sim, stepPlan4, he] using hdrop
        obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdropE (j := 0) (by simp)
        simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
        have hb1 := bodyTo4_len_le_size tr P (k := w.i + 1) (by omega)
        rw [bodyTo4_succ, List.length_append, contrib4_fs_len hsz hwiLt (by rw [hget]), hget] at hb1
        dsimp only [tr, π] at hb1 hlen hoffEq ⊢; omega
    set seg := ((List.range n).map fun j => NV4.rd (ns.off + 16 * j) 16).reverse
    set ns' : NS4 := { ns with
      off := ns.off + 16 * n
      buf := π.extract (bodyTo4 tr P w.i).length ((bodyTo4 tr P w.i).length + (w.buf + 16 * n))
      acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨hwi2, hwiLe, hstLt, by simp [stepPlan4]; omega, by dsimp only [ns', stepPlan4]; omega, hoff'Le, hstEq, rfl,
       hcapsLen, hcaps, hpsInv, hdrop', hok'⟩,
      fun k => ?_, ?_, ?_, ?_, ?_⟩
    · have hrep := rdStep4_rep_runSeq π 16 n ns k (tr.drop w.i) hoff'Le
        (by rw [hsubOff, hoffEq]; exact hbufEq) (by omega)
      rw [hsubOff] at hrep
      simpa only [stepItem4, stepPlan4, ns', seg, tr, π, hoffEq, Nat.add_assoc] using hrep
    · -- EvMatch for `.E n`
      unfold valsOfNV4
      simp only [seg, List.reverse_reverse, List.map_map, layItems, List.append_nil]
      refine hforall₂_range fun j hj => ?_
      obtain ⟨st, g, len, es, he, hlen⟩ := first_fs4 R { w with buf := w.buf + 16 * n } capCnt openIdx lastPos hok' (by dsimp only; omega)
      have hdropE : P.drop w.i = [⟨.fs st g, len⟩] ++ es := by simpa [walkPlan4Sim, stepPlan4, he] using hdrop
      obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdropE (j := 0) (by simp)
      simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
      have hbd := eLane6_bound4 h0len h2 hmod hsz (by omega) hwiLt
      rw [hget] at hbd
      dsimp only at hbd hlen
      simp only [Function.comp_def, toEv, NV4.val]
      refine evm_e4 hM (by unfold laneW4; omega) fun b hb => ?_
      rw [hgetD_take_drop _ _ _ _ hb, hoffEq,
        show (bodyTo4 tr P w.i).length + w.buf + 16 * j + b = (bodyTo4 tr P w.i).length + (w.buf + 16 * j + b) by omega,
        pi_getD4 hplan hsz hwiLt (by rw [hget]) (by rw [hget]; dsimp only; omega)]
      congr 1; unfold laneW4; omega
    · intro v hv
      simp only [valsOfNV4, seg, List.reverse_reverse, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hv
      obtain ⟨j, -, rfl⟩ := hv; intro _ _ _ h; simp only [NV4.val, reduceCtorEq] at h
    · intro a g hm; simp [layItems] at hm
    · simp only [layEnd, laneW4, stepPlan4]; omega
  | K n =>
    have hok' : schedOk4B L os { w with buf := w.buf + 8 * n } capCnt openIdx lastPos R = true := hok
    have hoff'Le : ns.off + 8 * n ≤ π.size := by
      by_cases h0n : n = 0
      · subst h0n; simpa using hoffLe
      · obtain ⟨st, g, len, es, he, hlen⟩ := first_fs4 R { w with buf := w.buf + 8 * n } capCnt openIdx lastPos hok' (by dsimp only; omega)
        have hdropE : P.drop w.i = [⟨.fs st g, len⟩] ++ es := by simpa [walkPlan4Sim, stepPlan4, he] using hdrop
        obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdropE (j := 0) (by simp)
        simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
        have hb1 := bodyTo4_len_le_size tr P (k := w.i + 1) (by omega)
        rw [bodyTo4_succ, List.length_append, contrib4_fs_len hsz hwiLt (by rw [hget]), hget] at hb1
        dsimp only [tr, π] at hb1 hlen hoffEq ⊢; omega
    set seg := ((List.range n).map fun j => NV4.rd (ns.off + 8 * j) 8).reverse
    set ns' : NS4 := { ns with
      off := ns.off + 8 * n
      buf := π.extract (bodyTo4 tr P w.i).length ((bodyTo4 tr P w.i).length + (w.buf + 8 * n))
      acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨hwi2, hwiLe, hstLt, by simp [stepPlan4]; omega, by dsimp only [ns', stepPlan4]; omega, hoff'Le, hstEq, rfl,
       hcapsLen, hcaps, hpsInv, hdrop', hok'⟩,
      fun k => ?_, ?_, ?_, ?_, ?_⟩
    · have hrep := rdStep4_rep_runSeq π 8 n ns k (tr.drop w.i) hoff'Le
        (by rw [hsubOff, hoffEq]; exact hbufEq) (by omega)
      rw [hsubOff] at hrep
      simpa only [stepItem4, stepPlan4, ns', seg, tr, π, hoffEq, Nat.add_assoc] using hrep
    · unfold valsOfNV4
      simp only [seg, List.reverse_reverse, List.map_map, layItems, List.append_nil]
      refine hforall₂_range fun j hj => ?_
      obtain ⟨st, g, len, es, he, hlen⟩ := first_fs4 R { w with buf := w.buf + 8 * n } capCnt openIdx lastPos hok' (by dsimp only; omega)
      have hdropE : P.drop w.i = [⟨.fs st g, len⟩] ++ es := by simpa [walkPlan4Sim, stepPlan4, he] using hdrop
      obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdropE (j := 0) (by simp)
      simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
      have hbd := eLane6_bound4 h0len h2 hmod hsz (by omega) hwiLt
      rw [hget] at hbd
      dsimp only at hbd hlen
      simp only [Function.comp_def, toEv, NV4.val]
      refine evm_k4 hM (by unfold laneW4; omega) fun b hb => ?_
      rw [hgetD_take_drop _ _ _ _ hb, hoffEq,
        show (bodyTo4 tr P w.i).length + w.buf + 8 * j + b = (bodyTo4 tr P w.i).length + (w.buf + 8 * j + b) by omega,
        pi_getD4 hplan hsz hwiLt (by rw [hget]) (by rw [hget]; dsimp only; omega)]
      congr 1; unfold laneW4; omega
    · intro v hv
      simp only [valsOfNV4, seg, List.reverse_reverse, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hv
      obtain ⟨j, -, rfl⟩ := hv; intro _ _ _ h; simp only [NV4.val, reduceCtorEq] at h
    · intro a g hm; simp [layItems] at hm
    · simp only [layEnd, laneW4, stepPlan4]; omega
  | cap4 idx =>
    simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hbuf0, hidxEq⟩, hlvEq⟩, hidxLt⟩, hok'⟩ := hok
    set l := L.getD idx default
    have hdrop4 : P.drop w.i =
        [⟨.fs w.st 0, capChunkQueryBytes4⟩, ⟨.fs (w.i + 0) 0, capChunkQueryBytes4⟩,
         ⟨.fs (w.i + 1) 0, capChunkQueryBytes4⟩, ⟨.fs (w.i + 2) 0, capChunkQueryBytes4⟩] ++
          (walkPlan4Sim L (stepPlan4 L w (.cap4 idx)).2 R).1 := by
      simpa [walkPlan4Sim, stepPlan4, hbuf0, capChunkQueryBytes4, capChunkRoots4] using hdrop
    have hfs4 : ∀ m < 4, P.getD (w.i + m) default =
        ⟨.fs (if m = 0 then w.st else w.i + m - 1) 0, capChunkQueryBytes4⟩ := fun m hm => by
      obtain ⟨_, hg⟩ := drop_getD_eq hdrop4 hm
      rw [hg]; interval_cases m <;> rfl
    have habs := absorbCapChunks4_runSeq hplan hlink 4 w.i w.st
    have hemp : π.extract (bodyTo4 tr P (w.i + 4)).length ((bodyTo4 tr P (w.i + 4)).length + 0) = ByteArray.empty :=
      extract_zero_empty π (bodyTo4 tr P (w.i + 4)).length
    set seg := [NV4.cap4 idx ns.off l.ht l.leafB]
    set ns' : NS4 := { ns with
      off := (bodyTo4 tr P (w.i + 4)).length
      st := Lvm.Replay.aOf tr (w.i + 3)
      buf := ByteArray.empty
      caps := ns.caps ++ [(ns.off, l.ht, l.lv, l.leafB)]
      acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp [stepPlan4],
       by simp only [ns', stepPlan4, Nat.add_zero]; rfl, bodyTo4_len_le_size tr P hwi'Le, rfl,
       by simp only [ns', stepPlan4]; exact hemp.symm, by simp [ns', hcapsLen, stepMeta4], ?_, ?_, hdrop', hok'⟩,
      fun k => ?_, ?_⟩
    · intro c hc
      simp only [stepMeta4] at hc
      by_cases hlt : c < capCnt
      · obtain ⟨ce, hf, hce2, hce4, hget, hfe⟩ := hcaps c hlt
        refine ⟨ce, ?_, hce2, by simp only [stepPlan4]; omega, ?_, hfe⟩
        · simp only [stepPlan4, List.find?_cons, show (idx == c) = false from beq_false_of_ne (by omega)]
          exact hf
        · simp only [ns', List.getElem?_append_left (by omega : c < ns.caps.length)]
          exact hget
      · have hcEq : c = idx := by omega
        subst hcEq
        refine ⟨w.i, by simp [stepPlan4], hwi2, by simp only [stepPlan4]; omega, ?_, fun m hm => ⟨_, hfs4 m hm⟩⟩
        dsimp only [ns']
        rw [List.getElem?_append_right (by omega : ns.caps.length ≤ c), hcapsLen, hidxEq, Nat.sub_self]
        simp only [List.getElem?_cons_zero, hoffEq, hbuf0, Nat.add_zero, l, hidxEq]
    · intro idx' hlp
      simpa [ns', stepPlan4] using hpsInv idx' hlp
    · unfold stepItem4
      have hcond : ¬ (ns.buf.size ≠ 0 ∨ l.lv ≠ capLog4) := by rw [hbufSz, hbuf0, hlvEq]; simp
      dsimp only [l] at hcond ⊢
      rw [ite_eq_right hcond, hstEq, hoffEq, hbuf0, Nat.add_zero]
      let kCap : Digest → ℕ → OProg Bool := fun st' off' =>
        k { ns with
            off := off'
            st := st'
            buf := ByteArray.empty
            caps := ns.caps ++ [((bodyTo4 tr P w.i).length, (L.getD idx default).ht, (L.getD idx default).lv, (L.getD idx default).leafB)]
            acc := NV4.cap4 idx (bodyTo4 tr P w.i).length (L.getD idx default).ht (L.getD idx default).leafB :: ns.acc }
      have hrun := habs kCap hwi'Le hfs4
      dsimp only [tr, π] at hrun ⊢
      have h4 : (4 : ℕ) = capChunkCount4 := by decide
      rw [← h4]
      simpa only [kCap, ns', seg, hoffEq, hbuf0, Nat.add_zero, stepPlan4, l,
        List.cons_append, List.nil_append, show (4 : ℕ) ≠ 0 by decide, ↓reduceIte,
        show w.i + 4 - 1 = w.i + 3 by omega] using hrun
    · simp only [valsOfNV4, seg, List.reverse_singleton, List.map_singleton, NV4.val, l]
  | G g =>
    simp only [schedOk4B, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hg64, hok'⟩ := hok
    have hdrop1 : P.drop w.i = [⟨.fs w.st g, 32 + w.buf + 8⟩] ++ (walkPlan4Sim L (stepPlan4 L w (.G g)).2 R).1 := by
      simpa [walkPlan4Sim, stepPlan4] using hdrop
    obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdrop1 (j := 0) (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
    have hbody1 : (bodyTo4 tr P (w.i + 1)).length = ns.off + 8 := by
      rw [bodyTo4_succ, List.length_append, contrib4_fs_len hsz hwiLt (by rw [hget]), hget, hoffEq]
      dsimp only [tr]; omega
    have hsz8 : ns.off + 8 ≤ π.size := by rw [← hbody1]; exact bodyTo4_len_le_size tr P (by omega)
    have hq0 : Lvm.Replay.qOf tr w.i = Lvm.digestBytes ns.st ++ (ns.buf ++ π.extract ns.off (ns.off + 8)) := by
      have hq := qOf_fs_eq4 hplan hlink hwiLt (by rw [hget])
      dsimp only at hq
      rw [hget, show (PE6.mk (.fs w.st g) (32 + w.buf + 8)).len - 32 = w.buf + 8 by dsimp only; omega] at hq
      rw [hq, hstEq, hbufEq, hoffEq, extract_append_extract π (by omega) (by omega) (by omega), Nat.add_assoc]
    have hcap : 32 + (ns.buf ++ π.extract ns.off (ns.off + 8)).size ≤ queryCap := by
      have hlenCap := (htail w.i (by omega) hwiLt).2
      rw [hget] at hlenCap
      dsimp only at hlenCap
      simp only [ByteArray.size_append, hbufSz, ByteArray.size_extract]; omega
    have hpowG : Lvm6.V.pw g (Lvm.answerBits (Lvm.Replay.aOf tr w.i)) = true := by
      rw [pw_answerBits_iff hg64, powLane_lanes4 hplan hsz hwiLt]
      exact hpow w.i hwiLt w.st g (by rw [hget])
    have hemp : π.extract (bodyTo4 tr P (w.i + 1)).length ((bodyTo4 tr P (w.i + 1)).length + 0) = ByteArray.empty :=
      extract_zero_empty π (bodyTo4 tr P (w.i + 1)).length
    have hans : ansLane6 P w.i = eLane6 P w.i + 1 + (32 + w.buf + 8) / 8 := by
      simp only [ansLane6, show w.i ≠ 0 by omega, ↓reduceIte, hget]
    have hbd := eLane6_bound4 h0len h2 hmod hsz (by omega) hwiLt
    rw [hget] at hbd
    dsimp only at hbd
    have hab := ansLane6_bound4 h0len h2 hmod hsz hwiLt
    have hsucc := eLane6_step4 h0len h2 hmod (by omega) hwiLt
    rw [hget] at hsucc
    dsimp only at hsucc
    set seg := [NV4.draw (Lvm.Replay.aOf tr w.i), NV4.rd ns.off 8]
    set ns' : NS4 := { ns with
      off := ns.off + 8
      st := Lvm.Replay.aOf tr w.i
      buf := ByteArray.empty
      acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp [stepPlan4],
       by simp only [ns', stepPlan4, Nat.add_zero]; exact hbody1.symm, hsz8, rfl, by simp [ns', stepPlan4, hemp],
       hcapsLen, fun c hc => by
         obtain ⟨ce, hf, hce2, hce4, hg, hfe⟩ := hcaps c hc
         exact ⟨ce, hf, hce2, by simp only [stepPlan4]; omega, hg, hfe⟩,
       hpsInv, hdrop', hok'⟩,
      fun k => ?_, ?_, ?_, ?_, ?_⟩
    · unfold stepItem4 rdStep4 drawStep4
      dsimp only
      rw [ite_eq_right (show ¬ π.size - ns.off < 8 by omega)]
      rw [ite_eq_left hcap, trace_drop_cons (by rw [decode6_length]; exact hwiLt), OProg.runSeq, ite_eq_left hq0,
        ite_eq_left hpowG]
      rfl
    · unfold valsOfNV4
      simp only [seg, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, toEv, NV4.val, layItems, List.append_nil]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · refine evm_k4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [hgetD_take_drop _ _ _ _ hb, hoffEq, Nat.add_assoc,
          pi_getD4 hplan hsz hwiLt (by rw [hget]) (by rw [hget]; dsimp only; omega)]
        congr 1; unfold laneW4; omega
      · refine evm_d4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [aOf_getD4 hplan hsz hwiLt (by omega), hans]
        congr 1; unfold laneW4; omega
    · intro v hv
      simp only [valsOfNV4, seg, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨_, rfl | rfl, rfl⟩ <;> (intro _ _ _; simp [NV4.val])
    · intro a g' hm
      simp only [layItems, List.append_nil, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        false_or, LEv.d.injEq] at hm
      obtain ⟨haEq, hgEq⟩ := hm
      rw [haEq, hgEq]
      have hp := hpow w.i hwiLt w.st g (by rw [hget])
      rw [hans] at hp hab
      have hidx : laneW4 P w + 1 + 2 = eLane6 P w.i + 1 + (32 + w.buf + 8) / 8 + 2 := by unfold laneW4; omega
      rw [hidx, lk, hM _ (by omega)]
      exact hp
    · simp only [layEnd, laneW4, stepPlan4, hsucc]; omega
  | D k =>
    simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨hbuf0, hk1⟩, hok'⟩ := hok
    cases k with
    | zero => omega
    | succ k' =>
      have hdropD : P.drop w.i =
          (⟨.fs w.st 0, 32⟩ :: (List.range k').map fun j => ⟨.fs (w.i + j) 0, 32⟩) ++
            (walkPlan4Sim L (stepPlan4 L w (.D (k' + 1))).2 R).1 := by
        simpa [walkPlan4Sim, stepPlan4, hbuf0] using hdrop
      have hent : ∀ j < k' + 1, w.i + j < P.length ∧
          P.getD (w.i + j) default = ⟨.fs (if j = 0 then w.st else w.i + j - 1) 0, 32⟩ := fun j hj => by
        obtain ⟨hlt, hg⟩ := drop_getD_eq hdropD (j := j) (by simp; omega)
        refine ⟨hlt, ?_⟩
        rw [hg]
        cases j with
        | zero => simp
        | succ j' =>
          simp only [List.getD_cons_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
          rfl
      have hel : ∀ j ≤ k' + 1, eLane6 P (w.i + j) = eLane6 P w.i + 9 * j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          obtain ⟨hlt, hg⟩ := hent j (by omega)
          rw [← Nat.add_assoc, eLane6_step4 h0len h2 hmod (by omega) hlt, ih (by omega), hg]
          dsimp only; omega
      have hbdLen : ∀ j ≤ k' + 1, (bodyTo4 tr P (w.i + j)).length = (bodyTo4 tr P w.i).length := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
          obtain ⟨hlt, hg⟩ := hent j (by omega)
          rw [← Nat.add_assoc, bodyTo4_succ, List.length_append, contrib4_fs_len hsz hlt (by rw [hg]), hg,
            ih (by omega)]; simp
      have hbufEmp : ns.buf = ByteArray.empty := by
        apply Lvm6.Q.ba_of_bl
        have : (Lvm.Replay.bl ns.buf).length = 0 := by rw [Lvm6.Q.bl_size, hbufSz, hbuf0]
        exact List.eq_nil_of_length_eq_zero this
      have hrepDraw : ∀ (m : ℕ) (i0 st0 : ℕ) (ns0 : NS4) (k : NS4 → OProg Bool),
          1 ≤ i0 → i0 + m ≤ P.length → ns0.st = Lvm.Replay.aOf tr st0 → ns0.buf = ByteArray.empty →
          (∀ j < m, P.getD (i0 + j) default = ⟨.fs (if j = 0 then st0 else i0 + j - 1) 0, 32⟩) →
          (repStep4 (drawStep4 Lvm6.V.tt Lvm6.V.keepPs) m ns0 k).runSeq (tr.drop i0) =
            (k { ns0 with
              st := Lvm.Replay.aOf tr (if m = 0 then st0 else i0 + m - 1)
              acc := ((List.range m).map fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + j))).reverse ++ ns0.acc }).runSeq
              (tr.drop (i0 + m)) := by
        intro m
        induction m with
        | zero =>
          intro i0 st0 ns0 k _ _ hst0 _ _
          cases ns0; simp only [repStep4, ↓reduceIte, List.range_zero, List.map_nil, List.reverse_nil,
            List.nil_append, Nat.add_zero] at hst0 ⊢; rw [hst0]
        | succ m ih =>
          intro i0 st0 ns0 k hi0 hle hst0 hb0 hfsM
          have h0m := hfsM 0 (by omega)
          simp only [Nat.add_zero, ↓reduceIte] at h0m
          have hq0 : Lvm.Replay.qOf tr i0 = Lvm.digestBytes ns0.st ++ ns0.buf := by
            have hq := qOf_fs_eq4 hplan hlink (i := i0) (by omega) (by rw [h0m])
            dsimp only at hq
            rw [h0m] at hq
            have hemp : π.extract (bodyTo4 tr P i0).length ((bodyTo4 tr P i0).length + ((PE6.mk (.fs st0 0) 32).len - 32)) = ByteArray.empty :=
              extract_zero_empty π (bodyTo4 tr P i0).length
            rw [hemp] at hq; rw [hq, hst0, hb0]
          conv_lhs => rw [repStep4, drawStep4]
          rw [ite_eq_left (by rw [hb0]; decide),
            trace_drop_cons (by rw [decode6_length]; omega), OProg.runSeq, ite_eq_left hq0]
          simp only [Lvm6.V.tt, Lvm6.V.keepPs, ↓reduceIte]
          set ns1 : NS4 := { ns0 with
            st := Lvm.Replay.aOf tr i0
            buf := ByteArray.empty
            acc := NV4.draw (Lvm.Replay.aOf tr i0) :: ns0.acc }
          have hih := ih (i0 + 1) i0 ns1 k (by omega) (by omega) rfl rfl fun j hj => by
            have hj1 := hfsM (j + 1) (by omega)
            rw [show i0 + 1 + j = i0 + (j + 1) by omega, hj1]
            cases j <;> simp
          rw [hih]
          have hstEqM : (if m = 0 then i0 else i0 + 1 + m - 1) = i0 + (m + 1) - 1 := by split_ifs <;> omega
          have haccM : ((List.range m).map fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + 1 + j))).reverse ++ ns1.acc =
              ((List.range (m + 1)).map fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + j))).reverse ++ ns0.acc := by
            have ef : (fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + 1 + j))) =
                (fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + (j + 1)))) := by funext j; congr 2; omega
            rw [ef, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, List.append_assoc]
            simp only [Nat.add_zero, List.singleton_append, ns1]; rfl
          rw [hstEqM, haccM, show i0 + 1 + m = i0 + (m + 1) by omega]
          simp only [Nat.add_one_ne_zero, ↓reduceIte, ns1, hb0]
      have hemp : π.extract (bodyTo4 tr P (w.i + k' + 1)).length ((bodyTo4 tr P (w.i + k' + 1)).length + 0) = ByteArray.empty :=
        extract_zero_empty π (bodyTo4 tr P (w.i + k' + 1)).length
      set seg := ((List.range (k' + 1)).map fun j => NV4.draw (Lvm.Replay.aOf tr (w.i + j))).reverse
      set ns' : NS4 := { ns with st := Lvm.Replay.aOf tr (w.i + k'), buf := ByteArray.empty, acc := seg ++ ns.acc }
      refine ⟨seg, ns', rfl,
        ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp [stepPlan4],
         by simp only [ns', stepPlan4, hoffEq, hbuf0, Nat.add_zero,
              show w.i + k' + 1 = w.i + (k' + 1) by omega]; exact (hbdLen (k' + 1) le_rfl).symm,
         hoffLe, rfl, by simp only [ns', stepPlan4]; exact hemp.symm, hcapsLen,
         fun c hc => by
           obtain ⟨ce, hf, hce2, hce4, hg, hfe⟩ := hcaps c hc
           exact ⟨ce, hf, hce2, by simp only [stepPlan4]; omega, hg, hfe⟩,
         hpsInv, hdrop', hok'⟩,
        fun k => ?_, ?_, ?_, ?_, ?_⟩
      · have hr := hrepDraw (k' + 1) w.i w.st ns k (by omega) (by simp only [stepPlan4] at hwi'Le; omega) hstEq hbufEmp
          (fun j hj => (hent j hj).2)
        simpa [stepItem4, ns', seg, stepPlan4, hbufEmp, show w.i + (k' + 1) = w.i + k' + 1 by omega] using hr
      · unfold valsOfNV4
        simp only [seg, List.reverse_reverse, List.map_map, layItems, List.append_nil]
        refine hforall₂_range fun j hj => ?_
        obtain ⟨hlt, hg⟩ := hent j hj
        have hab := ansLane6_bound4 h0len h2 hmod hsz hlt
        have hans : ansLane6 P (w.i + j) = eLane6 P (w.i + j) + 5 := by
          simp only [ansLane6, show w.i + j ≠ 0 by omega, ↓reduceIte, hg]
        rw [hans, hel j hj.le] at hab
        simp only [Function.comp_def, toEv, NV4.val]
        refine evm_d4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [aOf_getD4 hplan hsz hlt (by omega), hans, hel j hj.le]
        congr 1; unfold laneW4; omega
      · intro v hv
        simp only [valsOfNV4, seg, List.reverse_reverse, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hv
        obtain ⟨j, -, rfl⟩ := hv; intro _ _ _ h; simp only [NV4.val, reduceCtorEq] at h
      · intro a g hm
        simp only [layItems, List.append_nil, List.mem_map, List.mem_range, LEv.d.injEq] at hm
        obtain ⟨_, -, -, rfl⟩ := hm
        exact (lk M _).toBitVec.isLt
      · simp only [layEnd, laneW4, stepPlan4, show w.i + k' + 1 = w.i + (k' + 1) by omega,
          hel (k' + 1) le_rfl, hbuf0]; omega
  | B =>
    have hok' : schedOk4B L os (stepPlan4 L w .B).2 capCnt openIdx lastPos R = true := hok
    have hdrop1 : P.drop w.i = [⟨.fs w.st 0, 32 + w.buf⟩] ++ (walkPlan4Sim L (stepPlan4 L w .B).2 R).1 := by
      simpa [walkPlan4Sim, stepPlan4] using hdrop
    obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdrop1 (j := 0) (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
    have hbody1 : (bodyTo4 tr P (w.i + 1)).length = ns.off := by
      rw [bodyTo4_succ, List.length_append, contrib4_fs_len hsz hwiLt (by rw [hget]), hget, hoffEq]
      dsimp only [tr]; omega
    have hq0 : Lvm.Replay.qOf tr w.i = Lvm.digestBytes ns.st ++ ns.buf := by
      have hq := qOf_fs_eq4 hplan hlink hwiLt (by rw [hget])
      dsimp only at hq
      rw [hget, show (PE6.mk (.fs w.st 0) (32 + w.buf)).len - 32 = w.buf by dsimp only; omega] at hq
      rw [hq, hstEq, hbufEq]
    have hcap : 32 + ns.buf.size ≤ queryCap := by
      have hlenCap := (htail w.i (by omega) hwiLt).2
      rw [hget] at hlenCap; dsimp only at hlenCap; omega
    have hemp : π.extract (bodyTo4 tr P (w.i + 1)).length ((bodyTo4 tr P (w.i + 1)).length + 0) = ByteArray.empty :=
      extract_zero_empty π (bodyTo4 tr P (w.i + 1)).length
    have hans : ansLane6 P w.i = eLane6 P w.i + 1 + (32 + w.buf) / 8 := by
      simp only [ansLane6, show w.i ≠ 0 by omega, ↓reduceIte, hget]
    have hab := ansLane6_bound4 h0len h2 hmod hsz hwiLt
    have hsucc := eLane6_step4 h0len h2 hmod (by omega) hwiLt
    rw [hget] at hsucc; dsimp only at hsucc
    set seg := [NV4.draw (Lvm.Replay.aOf tr w.i)]
    set ns' : NS4 := { ns with st := Lvm.Replay.aOf tr w.i, buf := ByteArray.empty, acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp [stepPlan4],
       by simp only [ns', stepPlan4, Nat.add_zero]; exact hbody1.symm, hoffLe, rfl, by simp [ns', stepPlan4, hemp],
       hcapsLen, fun c hc => by
         obtain ⟨ce, hf, hce2, hce4, hg, hfe⟩ := hcaps c hc
         exact ⟨ce, hf, hce2, by simp only [stepPlan4]; omega, hg, hfe⟩,
       hpsInv, hdrop', hok'⟩,
      fun k => ?_, ?_, ?_, ?_, ?_⟩
    · unfold stepItem4 drawStep4
      dsimp only
      rw [ite_eq_left hcap, trace_drop_cons (by rw [decode6_length]; exact hwiLt), OProg.runSeq, ite_eq_left hq0]
      rfl
    · unfold valsOfNV4
      simp only [seg, List.reverse_singleton, List.map_singleton, toEv, NV4.val, layItems, List.append_nil]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      refine evm_d4 hM (by unfold laneW4; omega) fun b hb => ?_
      rw [aOf_getD4 hplan hsz hwiLt (by omega), hans]
      congr 1; unfold laneW4; omega
    · intro v hv; simp only [valsOfNV4, seg, List.reverse_singleton, List.map_singleton, List.mem_singleton] at hv
      subst hv; intro _ _ _; simp [NV4.val]
    · intro a g' hm
      simp only [layItems, List.append_nil, List.mem_singleton, LEv.d.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm; exact (lk M _).toBitVec.isLt
    · simp only [layEnd, laneW4, stepPlan4, hsucc]; omega
  | pos idx g =>
    simp only [schedOk4B, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hg64, hd1, hperPos, hfit, hlo, hhi⟩, hok'⟩ := hok
    set l := L.getD idx default
    have hdropP : P.drop w.i =
        (⟨.fs w.st g, 32 + w.buf + 8⟩ :: (List.range (l.draws - 1)).map fun j => ⟨.fs (w.i + j) 0, 32⟩) ++
          (walkPlan4Sim L (stepPlan4 L w (.pos idx g)).2 R).1 := by
      simpa only [walkPlan4Sim, stepPlan4, List.cons_append, l] using hdrop
    have hent0 : w.i < P.length ∧ P.getD w.i default = ⟨.fs w.st g, 32 + w.buf + 8⟩ := by
      obtain ⟨hlt, hg⟩ := drop_getD_eq hdropP (j := 0) (by simp)
      exact ⟨by simpa using hlt, by simpa using hg⟩
    have hentRest : ∀ j < l.draws - 1, w.i + 1 + j < P.length ∧
        P.getD (w.i + 1 + j) default = ⟨.fs (w.i + j) 0, 32⟩ := fun j hj => by
      obtain ⟨hlt, hg⟩ := drop_getD_eq hdropP (j := j + 1) (by simp; omega)
      refine ⟨by omega, ?_⟩
      rw [show w.i + 1 + j = w.i + (j + 1) by omega, hg]
      simp only [List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl
    have hbody1 : (bodyTo4 tr P (w.i + 1)).length = ns.off + 8 := by
      rw [bodyTo4_succ, List.length_append, contrib4_fs_len hsz hent0.1 (by rw [hent0.2]), hent0.2, hoffEq]
      dsimp only [tr]; omega
    have hbodyEnd : ∀ j ≤ l.draws - 1, (bodyTo4 tr P (w.i + 1 + j)).length = ns.off + 8 := by
      intro j hj
      induction j with
      | zero => exact hbody1
      | succ j ih =>
        obtain ⟨hlt, hg⟩ := hentRest j (by omega)
        rw [← Nat.add_assoc, bodyTo4_succ, List.length_append, contrib4_fs_len hsz hlt (by rw [hg]), hg,
          ih (by omega)]; simp
    have hsz8 : ns.off + 8 ≤ π.size := by rw [← hbody1]; exact bodyTo4_len_le_size tr P (by omega)
    have hq0 : Lvm.Replay.qOf tr w.i = Lvm.digestBytes ns.st ++ (ns.buf ++ π.extract ns.off (ns.off + 8)) := by
      have hq := qOf_fs_eq4 hplan hlink hent0.1 (by rw [hent0.2])
      dsimp only at hq
      rw [hent0.2, show (PE6.mk (.fs w.st g) (32 + w.buf + 8)).len - 32 = w.buf + 8 by dsimp only; omega] at hq
      rw [hq, hstEq, hbufEq, hoffEq, extract_append_extract π (by omega) (by omega) (by omega), Nat.add_assoc]
    have hcap0 : 32 + (ns.buf ++ π.extract ns.off (ns.off + 8)).size ≤ queryCap := by
      have hlenCap := (htail w.i (by omega) hent0.1).2
      rw [hent0.2] at hlenCap; dsimp only at hlenCap
      simp only [ByteArray.size_append, hbufSz, ByteArray.size_extract]; omega
    have hpowG : Lvm6.V.pw g (Lvm.answerBits (Lvm.Replay.aOf tr w.i)) = true := by
      rw [pw_answerBits_iff hg64, powLane_lanes4 hplan hsz hent0.1]
      exact hpow w.i hent0.1 w.st g (by rw [hent0.2])
    have hcntCons : cnts4 l = (cnts4 l).headD 0 :: (cnts4 l).tail := by
      cases hc : cnts4 l with
      | nil => have := cnts4_length l; rw [hc] at this; simp at this; omega
      | cons a as => rfl
    have htailLen : (cnts4 l).tail.length = l.draws - 1 := by
      have := cnts4_length l
      rw [hcntCons, List.length_cons] at this; omega
    have hpsEq : ((cnts4 l).tail.zipIdx).foldl
        (fun ps p => Lvm6.V.addPs l.ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf tr (w.i + 1 + p.2))))
        (Lvm6.V.addPs l.ht ((cnts4 l).headD 0) [] (Lvm.answerBits (Lvm.Replay.aOf tr w.i))) =
        (List.range l.nOpen).map fun j => posL6 P ws (w.i + j / l.per) (j % l.per * l.ht) l.ht := by
      have hfull := pos_foldl_eq_posL6 hplan hsz (l := l) (pd0 := w.i) (by simp only [stepPlan4] at hwi'Le; exact hwi'Le)
        hperPos hfit hlo hhi
      rw [← hfull]
      conv_rhs => rw [hcntCons, List.zipIdx_cons, List.foldl_cons, Nat.add_zero]
      rw [foldl_zipIdx_shift (fun ps x k => Lvm6.V.addPs l.ht x ps (Lvm.answerBits (Lvm.Replay.aOf tr (w.i + k))))
        (cnts4 l).tail 1 _]
      congr 1; funext ps p; congr 3; omega
    have hemp : π.extract (bodyTo4 tr P (w.i + l.draws)).length ((bodyTo4 tr P (w.i + l.draws)).length + 0) = ByteArray.empty :=
      extract_zero_empty π (bodyTo4 tr P (w.i + l.draws)).length
    set seg := ((List.range (l.draws - 1)).map fun j => NV4.draw (Lvm.Replay.aOf tr (w.i + 1 + j))).reverse ++
      [NV4.draw (Lvm.Replay.aOf tr w.i), NV4.rd ns.off 8]
    set ns' : NS4 := { ns with
      off := ns.off + 8
      st := Lvm.Replay.aOf tr (w.i + l.draws - 1)
      buf := ByteArray.empty
      ps := (List.range l.nOpen).map fun j => posL6 P ws (w.i + j / l.per) (j % l.per * l.ht) l.ht
      acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp [stepPlan4],
       by simp only [ns', stepPlan4, Nat.add_zero]; rw [show w.i + l.draws = w.i + 1 + (l.draws - 1) by omega]; exact (hbodyEnd (l.draws - 1) le_rfl).symm,
       hsz8, rfl, by simp only [ns', stepPlan4]; exact hemp.symm, hcapsLen,
       fun c hc => by
         obtain ⟨ce, hf, hce2, hce4, hg, hfe⟩ := hcaps c hc
         exact ⟨ce, hf, hce2, by simp only [stepPlan4]; omega, hg, hfe⟩,
       fun idx' hlp => by
         simp only [stepMeta4, Option.some.injEq] at hlp; subst hlp; rfl,
       hdrop', hok'⟩,
      fun k => ?_, ?_, ?_, ?_⟩
    · unfold stepItem4 rdStep4 drawStep4
      dsimp only
      rw [ite_eq_right (show ¬ π.size - ns.off < 8 by omega)]
      rw [ite_eq_left hcap0,
        trace_drop_cons (by rw [decode6_length]; exact hent0.1), OProg.runSeq, ite_eq_left hq0,
        ite_eq_left hpowG]
      set ns1 : NS4 := { ns with
        off := ns.off + 8
        st := Lvm.Replay.aOf tr w.i
        buf := ByteArray.empty
        ps := Lvm6.V.addPs l.ht ((cnts4 l).headD 0) [] (Lvm.answerBits (Lvm.Replay.aOf tr w.i))
        acc := NV4.draw (Lvm.Replay.aOf tr w.i) :: NV4.rd ns.off 8 :: ns.acc }
      have hpr := posRest4_runSeq hplan hlink l.ht (cnts4 l).tail (w.i + 1) w.i ns1 k
        (by rw [htailLen]; simp only [stepPlan4] at hwi'Le; dsimp only [l] at hwi'Le ⊢; omega) rfl rfl fun j hj => by
          rw [htailLen] at hj
          have h1 := (hentRest j hj).2
          rw [h1]; cases j <;> simp <;> omega
      dsimp only [tr, π, l] at hpr hpsEq htailLen hd1 ⊢
      rw [hpr]
      have hstEqP : (if (cnts4 (L.getD idx default)).tail.length = 0 then w.i else w.i + 1 + (cnts4 (L.getD idx default)).tail.length - 1) =
          w.i + (L.getD idx default).draws - 1 := by rw [htailLen]; split_ifs <;> omega
      rw [hstEqP, htailLen, hpsEq, show w.i + 1 + ((L.getD idx default).draws - 1) = w.i + (L.getD idx default).draws by omega]
      simp only [ns1, ns', seg, tr, List.append_assoc, List.cons_append, List.nil_append, stepPlan4, l]
    · -- EvMatch for `.pos idx g` = `[.G g, .D (l.draws - 1)]`
      have hans0 : ansLane6 P w.i = eLane6 P w.i + 1 + (32 + w.buf + 8) / 8 := by
        simp only [ansLane6, show w.i ≠ 0 by omega, ↓reduceIte, hent0.2]
      have hbd0 := eLane6_bound4 h0len h2 hmod hsz (by omega) hent0.1
      rw [hent0.2] at hbd0; dsimp only at hbd0
      have hab0 := ansLane6_bound4 h0len h2 hmod hsz hent0.1
      have hsucc0 := eLane6_step4 h0len h2 hmod (by omega) hent0.1
      rw [hent0.2] at hsucc0; dsimp only at hsucc0
      have helRest : ∀ j ≤ l.draws - 1, eLane6 P (w.i + 1 + j) = eLane6 P (w.i + 1) + 9 * j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          obtain ⟨hlt, hg⟩ := hentRest j (by omega)
          rw [← Nat.add_assoc, eLane6_step4 h0len h2 hmod (by omega) hlt, ih (by omega), hg]
          dsimp only; omega
      unfold valsOfNV4
      simp only [seg, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.map_cons, List.map_append, List.map_map,
        toEv, NV4.val, layItems, List.append_nil]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ ?_)
      · refine evm_k4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [hgetD_take_drop _ _ _ _ hb, hoffEq, Nat.add_assoc,
          pi_getD4 hplan hsz hent0.1 (by rw [hent0.2]) (by rw [hent0.2]; dsimp only; omega)]
        congr 1; unfold laneW4; omega
      · refine evm_d4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [aOf_getD4 hplan hsz hent0.1 (by omega), hans0]
        congr 1; unfold laneW4; omega
      · refine hforall₂_range fun j hj => ?_
        obtain ⟨hlt, hg⟩ := hentRest j hj
        have hab := ansLane6_bound4 h0len h2 hmod hsz hlt
        have hans : ansLane6 P (w.i + 1 + j) = eLane6 P (w.i + 1 + j) + 5 := by
          simp only [ansLane6, show w.i + 1 + j ≠ 0 by omega, ↓reduceIte, hg]
        rw [hans, helRest j hj.le, hsucc0] at hab
        simp only [Function.comp_def, toEv, NV4.val]
        refine evm_d4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [aOf_getD4 hplan hsz hlt (by omega), hans, helRest j hj.le, hsucc0]
        congr 1; unfold laneW4; omega
    · intro v hv
      simp only [valsOfNV4, seg, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.mem_map, List.mem_cons, List.mem_append, List.mem_range] at hv
      rcases hv with ⟨_, rfl | rfl | ⟨j, -, rfl⟩, rfl⟩ <;> (intro _ _ _ h; simp [NV4.val] at h)
    · intro a g' hm
      simp only [layItems, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
        List.mem_range, reduceCtorEq, false_or, LEv.d.injEq] at hm
      rcases hm with ⟨haEq, hgEq⟩ | ⟨j, -, -, rfl⟩
      · rw [haEq, hgEq]
        have hp := hpow w.i hent0.1 w.st g (by rw [hent0.2])
        have hans0 : ansLane6 P w.i = eLane6 P w.i + 1 + (32 + w.buf + 8) / 8 := by
          simp only [ansLane6, show w.i ≠ 0 by omega, ↓reduceIte, hent0.2]
        have hab0 := ansLane6_bound4 h0len h2 hmod hsz hent0.1
        rw [hans0] at hp hab0
        have hidx : laneW4 P w + 1 + 2 = eLane6 P w.i + 1 + (32 + w.buf + 8) / 8 + 2 := by unfold laneW4; omega
        rw [hidx, lk, hM _ (by omega)]
        exact hp
      · exact (lk M _).toBitVec.isLt
  | open4 idx =>
    simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hbuf0, hlpEq⟩, ⟨hidxCap, hoLt, hoEq, hp1, hhEq, hlvEq, hrow8, hpdLe, hperFit, hnOpenLe, hcapSome⟩⟩, hok'⟩ := hok
    set l := L.getD idx default
    set o := os.getD openIdx default
    have hoMem : o ∈ os := by
      have hgetO : o = os[openIdx] := by
        dsimp only [o]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoLt, Option.getD_some]
      rw [hgetO]; exact List.getElem_mem hoLt
    obtain ⟨ce, hceFind, hce2, hce4, hcapGet, hcapEnt⟩ := hcaps idx hidxCap
    have hceEq : ((w.caps.find? (·.1 == idx)).map Prod.snd).getD 0 = ce := by rw [hceFind]; rfl
    rw [hceEq] at hoEq
    have hdropO : P.drop w.i =
        ((List.range l.nOpen).flatMap fun j =>
          ⟨.leaf, l.leafB⟩ :: (List.range l.path4).map fun lvl =>
            ⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
              (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩) ++
        (walkPlan4Sim L (stepPlan4 L w (.open4 idx)).2 R).1 := by
      simpa only [walkPlan4Sim, stepPlan4, hceFind, Option.map_some, Option.getD_some, l] using hdrop
    -- Check `hopenEnt` from `hdropO`
    have hopenEnt : ∀ j < o.t,
        P.getD (o.i0 + j * (1 + o.path4)) default = ⟨.leaf, o.row⟩ ∧
        ∀ lvl < o.path4, P.getD (o.i0 + j * (1 + o.path4) + 1 + lvl) default =
          ⟨.node (o.pd0 + j / o.per) (j % o.per * o.h) o.h (2 * lvl)
            (if lvl + 1 = o.path4 then some (o.ce, 32, 2 * o.path4) else none), nodePayloadBytes4W⟩ := by
      have hfLen : ∀ j, (⟨.leaf, l.leafB⟩ :: (List.range l.path4).map fun lvl =>
          (⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
            (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩ : PE6)).length = 1 + l.path4 := by
        intro j; simp; omega
      have hflatGet : ∀ j < l.nOpen, ∀ u < 1 + l.path4,
          (((List.range l.nOpen).flatMap fun j' =>
            (⟨.leaf, l.leafB⟩ : PE6) :: (List.range l.path4).map fun lvl =>
              (⟨.node (w.pd0 + j' / l.per) (j' % l.per * l.ht) l.ht (2 * lvl)
                (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩ : PE6)).getD
            (j * (1 + l.path4) + u) default) =
          ((⟨.leaf, l.leafB⟩ : PE6) :: (List.range l.path4).map fun lvl =>
            (⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
              (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩ : PE6)).getD u default := by
        intro j hj u hu
        have hlenFlat : ∀ xs : List ℕ, ∀ f : ℕ → List PE6, (∀ a, (f a).length = 1 + l.path4) →
            ∀ i < xs.length, ∀ u < 1 + l.path4,
              (xs.flatMap f).getD (i * (1 + l.path4) + u) default = (f (xs.getD i default)).getD u default := by
          intro xs f hfl
          induction xs with
          | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
          | cons a as ih =>
            intro i hi u hu
            cases i with
            | zero =>
              simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
              rw [List.getD_append _ _ _ _ (by rw [hfl]; exact hu)]
            | succ i =>
              simp only [List.flatMap_cons, List.getD_cons_succ]
              rw [show (i + 1) * (1 + l.path4) + u = (f a).length + (i * (1 + l.path4) + u) by rw [hfl]; ring,
                List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              exact ih i (by simp at hi; omega) u hu
        have h1 := hlenFlat (List.range l.nOpen) _ hfLen j (by simpa using hj) u hu
        have hrg : (List.range l.nOpen).getD j default = j := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_range hj]; rfl
        rwa [hrg] at h1
      have htotLen : ((List.range l.nOpen).flatMap fun j =>
          (⟨.leaf, l.leafB⟩ : PE6) :: (List.range l.path4).map fun lvl =>
            (⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
              (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩ : PE6)).length =
          l.nOpen * (1 + l.path4) := by
        rw [List.length_flatMap]
        have : ((List.range l.nOpen).map fun j => ((⟨.leaf, l.leafB⟩ : PE6) :: (List.range l.path4).map fun lvl =>
            (⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
              (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩ : PE6)).length) =
            List.replicate l.nOpen (1 + l.path4) := by
          rw [List.map_congr_left (fun j _ => hfLen j), List.map_const', List.length_range]
        rw [this, List.sum_replicate, smul_eq_mul]
      intro j hj
      rw [hoEq] at hj ⊢
      dsimp only at hj ⊢
      have hjLt : j * (1 + l.path4) < l.nOpen * (1 + l.path4) := by
        have : (j + 1) * (1 + l.path4) ≤ l.nOpen * (1 + l.path4) := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      refine ⟨?_, fun lvl hlvl => ?_⟩
      · have h1 := (drop_getD_eq hdropO (j := j * (1 + l.path4)) (by rw [htotLen]; exact hjLt)).2
        have h2 := hflatGet j hj 0 (by omega)
        simp only [Nat.add_zero, List.getD_cons_zero] at h2
        rw [h1, h2]
      · have hidxLt : j * (1 + l.path4) + (1 + lvl) < l.nOpen * (1 + l.path4) := by
          have : (j + 1) * (1 + l.path4) ≤ l.nOpen * (1 + l.path4) := Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have h1 := (drop_getD_eq hdropO (j := j * (1 + l.path4) + (1 + lvl)) (by rw [htotLen]; exact hidxLt)).2
        have h2 := hflatGet j hj (1 + lvl) (by omega)
        rw [show w.i + j * (1 + l.path4) + 1 + lvl = w.i + (j * (1 + l.path4) + (1 + lvl)) by omega, h1, h2]
        rw [show 1 + lvl = lvl + 1 by omega, List.getD_cons_succ, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hlvl]; rfl
    have hpdLt : ∀ j < o.t, o.pd0 + j / o.per < P.length := fun j hj => by
      have hdivLt : j / l.per < l.draws := by
        rw [hoEq] at hj; dsimp only at hj
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      rw [hoEq]; dsimp only; omega
    have hpsEq : ns.ps = (List.range o.t).map fun j => posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h := by
      have h1 := hpsInv idx hlpEq
      rw [hoEq]; exact h1
    obtain ⟨hseq, hrowsEq⟩ := open4Seq_of_laneLink4 hplan hlink hM hoMem (by rw [hoEq]; dsimp only; omega)
      hpdLt (by rw [hoEq]; exact hperFit) (by rw [hoEq]; exact hcapEnt) hopenEnt (by rw [hoEq]; exact hrow8)
    have hemp : π.extract (bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length
        ((bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length + 0) = ByteArray.empty :=
      extract_zero_empty π (bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length
    set offs := (List.range o.t).map fun j => (bodyTo4 tr P (o.i0 + j * (1 + o.path4))).length
    set seg := [NV4.rows4 idx ns.ps l.leafB offs]
    set ns' : NS4 := { ns with
      off := (bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length
      acc := seg ++ ns.acc }
    have hbufEmp : ns.buf = ByteArray.empty := by
      apply Lvm6.Q.ba_of_bl
      have : (Lvm.Replay.bl ns.buf).length = 0 := by rw [Lvm6.Q.bl_size, hbufSz, hbuf0]
      exact List.eq_nil_of_length_eq_zero this
    refine ⟨seg, ns', rfl,
      ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp only [stepPlan4]; omega,
       by simp only [ns', stepPlan4, hbuf0, Nat.add_zero]; rfl, bodyTo4_len_le_size tr P hwi'Le, hstEq,
       by rw [hbufEmp]; simp only [stepPlan4, hbuf0]; exact hemp.symm, hcapsLen,
       fun c hc => by
         obtain ⟨ce', hf, hce2', hce4', hg, hfe⟩ := hcaps c hc
         exact ⟨ce', hf, hce2', by simp only [stepPlan4]; omega, hg, hfe⟩,
       fun idx' hlp' => by simpa [ns', stepPlan4] using hpsInv idx' hlp',
       hdrop', hok'⟩,
      fun k => ?_, ?_⟩
    · unfold stepItem4
      dsimp only
      rw [hcapGet]
      dsimp only
      have hcond : ns.ps.length ≤ l.nOpen ∧ l.ht = l.ht ∧ l.lv = l.lv ∧ l.leafB = l.leafB := by
        rw [hpsEq, hoEq]; simp
      dsimp only [l] at hcond ⊢
      rw [ite_eq_left hcond]
      have htrSplit : tr.drop w.i = (tr.drop o.i0).take (o.t * (1 + o.path4)) ++ tr.drop (w.i + l.nOpen * (1 + l.path4)) := by
        have hwiEq : o.i0 = w.i := by rw [hoEq]
        have hotEq : o.t * (1 + o.path4) = l.nOpen * (1 + l.path4) := by rw [hoEq]
        rw [hwiEq, hotEq]
        exact trace_split_drop (by rw [decode6_length]; exact hwi'Le)
      rw [htrSplit]
      have hseq' : Open4Seq π (bodyTo4 tr P ce).length l.ht l.lv l.leafB ns.ps ns.off
          ((tr.drop o.i0).take (o.t * (1 + o.path4)))
          (bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length offs := by
        have hco : (bodyTo4 tr P o.ce).length = (bodyTo4 tr P ce).length := by rw [hoEq]
        have hoi : (bodyTo4 tr P o.i0).length = ns.off := by rw [hoEq, hoffEq, hbuf0, Nat.add_zero]
        have hEnd : (bodyTo4 tr P (o.i0 + o.t * (1 + o.path4))).length =
            (bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length := by rw [hoEq]
        have hrow : o.row = l.leafB := by rw [hoEq]
        have hht : o.h = l.ht := by rw [hoEq]
        rw [← hpsEq, hco, hoi, hEnd, hrow, hht, ← hlvEq] at hseq
        exact hseq
      exact openN4W_runSeq_of_seq4 hseq'
    · unfold valsOfNV4
      simp only [seg, List.reverse_singleton, List.map_singleton, NV4.val]
      have hrow : o.row = l.leafB := by rw [hoEq]
      rw [← hrow, hrowsEq, hpsEq]

theorem walk4_append (π : ByteArray) (L : List Lev4) :
    ∀ (a b : List Item4) (ns : NS4) (k : NS4 → OProg Bool),
      walk4 π L (a ++ b) ns k = walk4 π L a ns fun ns' => walk4 π L b ns' k
  | [], _, _, _ => rfl
  | it :: a, b, ns, k => by
    simp only [List.cons_append, walk4]
    congr 1; funext ns'; exact walk4_append π L a b ns' k

/-- **Walk simulation over any plain `Item4` slice** (`.E`, `.K`, `.G`, `.D`, `.B`):
executes `walk4` on `tr.drop w.i`, preserves `Inv4`, and yields `EvMatch`, `NoRows`, `PowLay`, `layEnd`! -/
theorem sim_walk4_plain {P : List PE6} {os : List Open4Q} {L : List Lev4} {ws : List Word} {M : Mem}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P ws) :
    ∀ (its : List Item4), (∀ it ∈ its, isPlain4 it = true) →
      ∀ {w : WS4Sim} {capCnt openIdx : ℕ} {lastPos : Option ℕ} {ns : NS4} {R : List Item4},
      Inv4 P os L ws w capCnt openIdx lastPos ns (its ++ R) →
      let tr := decode6 P ws
      let π := reassemble4 P tr
      let w' := (walkPlan4Sim L w its).2
      let lits := its.filterMap toItem6
      ∃ seg : List NV4, ∃ ns' : NS4,
        ns'.acc = seg ++ ns.acc ∧
        Inv4 P os L ws w' capCnt openIdx lastPos ns' R ∧
        (∀ k : NS4 → OProg Bool,
          (walk4 π L its ns k).runSeq (tr.drop w.i) = (k ns').runSeq (tr.drop w'.i)) ∧
        EvMatch M (layItems lits (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
        NoRows (valsOfNV4 π seg) ∧
        PowLay M (layItems lits (laneW4 P w)) ∧
        layEnd lits (laneW4 P w) = laneW4 P w'
  | [], _, w, capCnt, openIdx, lastPos, ns, R, hInv => by
    refine ⟨[], ns, rfl, hInv, fun _ => rfl, List.Forall₂.nil, ?_, ?_, rfl⟩
    · intro v hv; simp [valsOfNV4] at hv
    · intro a g hm; simp [layItems] at hm
  | it :: its, hpl, w, capCnt, openIdx, lastPos, ns, R, hInv => by
    have hpl0 := hpl it List.mem_cons_self
    have hplRest : ∀ x ∈ its, isPlain4 x = true := fun x hx => hpl x (List.mem_cons_of_mem _ hx)
    obtain ⟨seg1, ns1, hacc1, hInv1, hrun1, hspec1⟩ :=
      sim_stepItem4 hplan hlink hM hpow it (R := its ++ R) hInv
    have hm1 : stepMeta4 capCnt openIdx lastPos it = (capCnt, openIdx, lastPos) := by
      cases it <;> simp [isPlain4, stepMeta4] at hpl0 ⊢
    rw [hm1] at hInv1
    obtain ⟨seg2, ns2, hacc2, hInv2, hrun2, hev2, hnr2, hpw2, hle2⟩ :=
      sim_walk4_plain hplan hlink hM hpow its hplRest hInv1
    obtain ⟨x6, hx6⟩ := toItem6_of_plain hpl0
    have h1 : EvMatch M (layItems [x6] (laneW4 P w)) ((valsOfNV4 (reassemble4 P (decode6 P ws)) seg1).map toEv) ∧
        NoRows (valsOfNV4 (reassemble4 P (decode6 P ws)) seg1) ∧
        PowLay M (layItems [x6] (laneW4 P w)) ∧
        layEnd [x6] (laneW4 P w) = laneW4 P (stepPlan4 L w it).2 := by
      cases it <;> simp only [isPlain4, toItem6, Option.some.injEq, reduceCtorEq, Bool.false_eq_true] at hpl0 hx6
      all_goals subst hx6; exact hspec1
    have hfilt : (it :: its).filterMap toItem6 = x6 :: its.filterMap toItem6 := by
      simp [List.filterMap_cons, hx6]
    have hlayCons : layItems (x6 :: its.filterMap toItem6) (laneW4 P w) =
        layItems [x6] (laneW4 P w) ++ layItems (its.filterMap toItem6) (layEnd [x6] (laneW4 P w)) := by
      cases x6 <;> simp [layItems, layEnd]
    have hleCons : layEnd (x6 :: its.filterMap toItem6) (laneW4 P w) =
        layEnd (its.filterMap toItem6) (layEnd [x6] (laneW4 P w)) := by
      cases x6 <;> rfl
    have hvalsApp : valsOfNV4 (reassemble4 P (decode6 P ws)) (seg2 ++ seg1) =
        valsOfNV4 (reassemble4 P (decode6 P ws)) seg1 ++ valsOfNV4 (reassemble4 P (decode6 P ws)) seg2 := by
      simp [valsOfNV4]
    refine ⟨seg2 ++ seg1, ns2, by rw [hacc2, hacc1, List.append_assoc], hInv2,
      fun k => by rw [walk4, hrun1, hrun2]; rfl, ?_, ?_, ?_, ?_⟩
    · rw [hfilt, hlayCons, h1.2.2.2, hvalsApp, List.map_append]
      exact List.rel_append h1.1 hev2
    · rw [hvalsApp]; intro v hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · exact h1.2.1 v hv1
      · exact hnr2 v hv2
    · rw [hfilt, hlayCons, h1.2.2.2]; intro a g hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · exact h1.2.2.1 a g hm1
      · exact hpw2 a g hm2
    · rw [hfilt, hleCons, h1.2.2.2, hle2]; rfl

/-- **Top-level `VInner4Fast` `runSeq` bridge**:
reduces `(VInner4Fast F vk c (reassemble4 P (decode6 P ws))).runSeq (decode6 P ws) = some true`
to showing that `walk4` from `Inv4` at `w₀ = ⟨2, 1, 0, [], 0⟩` reaches a final `nsFin` with
`F π nsFin.acc = true`! -/
theorem VInner4Fast_runSeq_of_walk4 {F : ByteArray → List NV4 → Bool} {P : List PE6}
    {os : List Open4Q} {L : List Lev4} {s : List Item4} {isPure : Bool} {vk c : Digest} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hP1 : P.getD 1 default = ⟨.fs 0 0, 32 + (if isPure then hdrLen4 44 else hdrLen4 43)⟩)
    (hHdr : ChildHdr4 isPure vk c (decode6 P ws))
    (hDrop2 : P.drop 2 = (walkPlan4Sim L ⟨2, 1, 0, [], 0⟩ s).1)
    (hSchOk : schedOk4B L os ⟨2, 1, 0, [], 0⟩ 0 0 none s = true)
    (hMode : if isPure then L = levsPure4_t7 ∧ s = schedPure4_t7 else L = PLeaf4_t8.levels ∧ s = schedLeaf4_t8)
    (hWalk : ∀ (ns0 : NS4),
      ns0 = ⟨if isPure then hdrLen4 44 else hdrLen4 43, ByteArray.empty, Lvm.Replay.aOf (decode6 P ws) 1, [], [], []⟩ →
      Inv4 P os L ws ⟨2, 1, 0, [], 0⟩ 0 0 none ns0 s →
      ∃ nsFin : NS4,
        (walk4 (reassemble4 P (decode6 P ws)) L s ns0
          (fun ns => .ret (F (reassemble4 P (decode6 P ws)) ns.acc &&
            decide ((reassemble4 P (decode6 P ws)).size ≤ ns.off)))).runSeq ((decode6 P ws).drop 2) =
          some true) :
    (VInner4Fast F vk c (reassemble4 P (decode6 P ws))).runSeq (decode6 P ws) = some true := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  set hdrB := if isPure then hdrLen4 44 else hdrLen4 43
  obtain ⟨hP2, h0, _, _, _, _⟩ := plan4OkB_full hplan
  have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrB := by
    rw [qOf_size6 P ws (by omega) (Lvm6.Q.hB6 hlink.size (by omega)), hP1]
  have hbody0 : (bodyTo4 tr P 0).length = 0 := rfl
  have hbody1 : (bodyTo4 tr P 1).length = 0 := by
    rw [bodyTo4_succ, h0]; simp [bodyTo4, Link4.contrib4]
  have hbody2 : (bodyTo4 tr P 2).length = hdrB := by
    rw [bodyTo4_succ, List.length_append, hbody1, Nat.zero_add,
      contrib4_fs_len hlink.size (by omega) (by rw [hP1]), hP1]; dsimp only; omega
  have hpiGe : hdrB ≤ π.size := by rw [← hbody2]; exact bodyTo4_len_le_size tr P hP2
  have h16 : 16 ≤ π.size := by
    have : 16 ≤ hdrB := by cases isPure <;> decide
    omega
  have hblHdr : Lvm.Replay.bl (π.extract 0 hdrB) = Lvm6.Q.hdrOf6 tr :=
    extract_hdr_reassemble4 hP2 h0 hP1 hsz1
  have hbEq : Lvm.u64At π 8 = le8 (Lvm6.Q.hdrOf6 tr) 8 := by
    obtain ⟨rest, hrest⟩ := bl_reassemble4_hdr tr P hP2 h0 ⟨hdrB, hP1⟩
    have hlenH : (Lvm6.Q.hdrOf6 tr).length = hdrB := by rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, hsz1]; omega
    have hu : Lvm.u64At π 8 = le8 (Lvm.Replay.bl π) 8 := by
      show (Lvm.laneAt π 8).toNat = _
      rw [Lvm.VEq.toNat_laneAt]
      simp only [le8, Fin.sum_univ_eight, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_append, List.sum_append, Lvm.Replay.get!_bl]
      norm_num
    rw [hu, hrest]
    unfold le8
    congr 1
    apply List.map_congr_left
    intro k hk
    have hk8 := List.mem_range.mp hk
    have h16h : 8 + k < (Lvm6.Q.hdrOf6 tr).length := by
      rw [hlenH]; dsimp only [hdrB]; cases isPure <;> (simp only [Bool.false_eq_true, ↓reduceIte, hdrLen4]; omega)
    rw [List.getD_append _ _ _ _ h16h]
  have hbCond : (if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44) = hdrB := by
    rw [hbEq]
    unfold ChildHdr4 at hHdr
    dsimp only [hdrB]
    cases isPure with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hHdr ⊢
      simp [hHdr.2.2.1]
    | true =>
      simp only [↓reduceIte] at hHdr ⊢
      rcases hHdr.2.2.1 with hb | hb <;> simp [hb]
  have hhdrOk : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 hdrB) = true :=
    hdrOkWith4_of_childHdr4 hP2 h0 hP1 hsz1 hHdr
  have htr01 : tr = (Lvm.Replay.qOf tr 0, Lvm.Replay.aOf tr 0) ::
      (Lvm.Replay.qOf tr 1, Lvm.Replay.aOf tr 1) :: tr.drop 2 := by
    have h0' := trace_drop_cons (tr := tr) (i := 0) (by rw [decode6_length]; omega)
    have h1' := trace_drop_cons (tr := tr) (i := 1) (by rw [decode6_length]; omega)
    simpa [List.drop_zero] using h0'.trans (congrArg _ h1')
  have hq0 : Lvm.Replay.qOf tr 0 = ⟨q0Inner4.toArray⟩ := qOf_zero_of_laneLink4 hplan hlink
  have hq1 : Lvm.Replay.qOf tr 1 = Lvm.digestBytes (Lvm.Replay.aOf tr 0) ++ π.extract 0 hdrB := by
    have h := qOf_fs_eq4 hplan hlink (i := 1) (by omega) (by rw [hP1])
    dsimp only at h
    rw [hP1, hbody1, Nat.zero_add, Nat.add_sub_cancel_left] at h
    exact h
  have hemp2 : π.extract (bodyTo4 tr P 2).length ((bodyTo4 tr P 2).length + 0) = ByteArray.empty :=
    extract_zero_empty π (bodyTo4 tr P 2).length
  have hInv0 : Inv4 P os L ws ⟨2, 1, 0, [], 0⟩ 0 0 none
      ⟨hdrB, ByteArray.empty, Lvm.Replay.aOf tr 1, [], [], []⟩ s := by
    refine ⟨le_rfl, hP2, by decide, by decide, by simp only [Nat.add_zero]; exact hbody2.symm, hpiGe, rfl,
      by exact hemp2.symm, rfl, fun c hc => absurd hc (Nat.not_lt_zero _),
      fun _ h => by simp at h, hDrop2, hSchOk⟩
  obtain ⟨_, hrunW⟩ := hWalk ⟨hdrB, ByteArray.empty, Lvm.Replay.aOf tr 1, [], [], []⟩ rfl hInv0
  unfold VInner4Fast
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr h16), hbCond, ite_eq_right (Nat.not_lt.mpr hpiGe), hhdrOk]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [htr01, OProg.runSeq, ite_eq_left hq0, OProg.runSeq, ite_eq_left hq1]
  cases isPure with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hMode
    obtain ⟨rfl, rfl⟩ := hMode
    have hb0 : Lvm.u64At π 8 = 0 := by rw [hbEq]; exact hHdr.2.2.1
    rw [ite_eq_left (by simp [hb0])]
    exact hrunW
  | true =>
    simp only [↓reduceIte] at hMode
    obtain ⟨rfl, rfl⟩ := hMode
    have hb12 : Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2 := by rw [hbEq]; exact hHdr.2.2.1
    have hnot0 : (Lvm.u64At π 8 == 0) = false := by rcases hb12 with hb | hb <;> simp [hb]
    have h12b : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true := by rcases hb12 with hb | hb <;> simp [hb]
    rw [ite_eq_right (by simp [hnot0]), ite_eq_left h12b]
    exact hrunW


end Lvm6.Inner4Ary.Node
