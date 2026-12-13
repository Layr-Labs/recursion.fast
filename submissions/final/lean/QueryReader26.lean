import Region26
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 12000000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters Lvm6
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (occB zpB lvB reqsB)
open Lvm6.CompactB Wide.Priced
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem logicalAnswer)
def fsQB (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06 else digestBytes a ++ π.extract (msgBwide p).1 ((msgBwide p).1 + (msgBwide p).2)

section InvB

variable (π : Proof) (L : Log)

structure RSB (p o b : ℕ) (st : Digest) (buf body : List UInt8) (h : List Ev) : Prop where
  body : body = π.data.toList.drop o
  buf : buf = (π.data.toList.drop (o - b)).take b
  bo : b ≤ o
  fm : fmAns (fsQB π) zeroDL L p = some st
  len : (samples h).length + 1 = p
  hist : ∀ j (hj : j < (samples h).length),
    ∃ a, fmAns (fsQB π) zeroDL L (j + 2) = some a ∧ (samples h)[j] = Lvm.FS.chalOf a

variable {π L}

theorem RSB.absorb {p o b : ℕ} {st : Digest} {buf body : List UInt8} {h : List Ev}
    (hR : RSB π L p o b st buf body h) (n : ℕ) (h' : List Ev) (hs : samples h' = samples h) :
    RSB π L p (o + n) (b + n) st (buf ++ body.take n) (body.drop n) h' := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hR
  refine ⟨by rw [e1, List.drop_drop], ?_, by omega, e4, by rw [hs]; exact e5, by rw [hs]; exact e6⟩
  rw [e2, e1, show o + n - (b + n) = o - b by omega, List.take_add, List.drop_drop,
    show o - b + b = o by omega]

theorem msgs_consB {p : ℕ} {m : ℕ × ℕ} {M : List (ℕ × ℕ)} (hm : (msgsBwide).drop p = m :: M) :
    msgBwide (p + 1) = m ∧ (msgsBwide).drop (p + 1) = M := by
  constructor
  · have h0 := congrArg (fun l => l[0]?) hm
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
    rw [msgBwide, show p + 1 - 1 = p by omega, List.getD_eq_getElem?_getD, h0] <;> rfl
  · rw [← List.drop_drop, hm] <;> rfl

theorem fsQB_msg {p u n : ℕ} (hm : msgBwide (p + 1) = (u, n)) (a : Digest) :
    fsQB π (p + 1) a = toQ (a.toList ++ (π.data.toList.drop u).take n) := by
  rw [fsQB, if_neg (by omega), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop] <;> rfl

def EvSrcB (S : Scheme) (π : Proof) (L : Log) : Src → Ev → Prop
  | .rd off w, .read x => x = S.decE ((π.data.toList.drop off).take w)
  | .smp p, .sample c => ∃ a, fmAns (fsQB π) zeroDL L p = some a ∧ c = Lvm.FS.chalOf a
  | .cap, .commit _ _ _ => True
  | .opn, .query _ => True
  | _, _ => False

def ChainHistB (π : Proof) (L : Log) (H : List Ev) : Prop :=
  ∀ j (hj : j < (samples H).length), ∃ a, fmAns (fsQB π) zeroDL L (j + 2) = some a ∧
    (samples H)[j] = Lvm.FS.chalOf a ∧ j + 2 < nChBwide

end InvB
abbrev ChainOKB : Prop := msgsBwide.all msgOkB = true ∧ nChBwide = 434 ∧ Lvm6.CompactB.B26.wideRawBytes < 2 ^ 32
theorem msgB_ok (hok : ChainOKB) {p : ℕ} (hp0 : 0 < p) (hpN : p < nChBwide) :
    (msgBwide p).1 % 8 = 0 ∧ (msgBwide p).2 % 8 = 0 ∧ (msgBwide p).1 + (msgBwide p).2 ≤ Lvm6.CompactB.B26.wideRawBytes ∧
      32 + (msgBwide p).2 ≤ queryCap := by
  have hl : p - 1 < (msgsBwide).length := by simp only [nChBwide] at hpN; omega
  have h := List.all_eq_true.mp hok.1 _ (List.getElem_mem hl)
  rw [msgBwide, List.getD_eq_getElem _ _ hl]
  simp only [msgOkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem msgB_cap (hok : ChainOKB) (p : ℕ) : 32 + (msgBwide p).2 ≤ queryCap := by
  rw [msgBwide]
  by_cases h : p - 1 < (msgsBwide).length
  · rw [List.getD_eq_getElem _ _ h]
    have h' := List.all_eq_true.mp hok.1 _ (List.getElem_mem h)
    simp only [msgOkB, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.2
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem fsQB_data {π : Proof} (p : ℕ) (hp0 : 0 < p) (d : Digest) :
    (fsQB π p d).data.toList =
      d.toList ++ (π.extract (msgBwide p).1 ((msgBwide p).1 + (msgBwide p).2)).data.toList := by
  rw [fsQB, if_neg (by omega), ByteArray.data_append, Array.toList_append]
  rfl

theorem stateIn_fsQB (hok : ChainOKB) (π : Proof) {p : ℕ} (hp0 : 0 < p) (d : Digest) :
    stateIn (fsQB π p d) = some d := by
  have hc := msgB_cap hok p
  have hd := fsQB_data (π := π) p hp0 d
  have hz : (fsQB π p d).size = 32 + (π.extract (msgBwide p).1 ((msgBwide p).1 + (msgBwide p).2)).size := by
    rw [fsQB, if_neg (by omega), ByteArray.size_append, digestBytes_size]
  generalize msgBwide p = m at hc hd hz
  have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by
    rw [ByteArray.size_extract]; omega
  generalize fsQB π p d = q at hd hz ⊢
  generalize π.extract m.1 (m.1 + m.2) = x at hd hz he
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [stateIn, if_pos ⟨by omega, by omega⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]
theorem ev_atB {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hf : List.Forall₂ (EvSrcB S π L) srcsBwide h)
    {n : ℕ} {e : Ev} (he : h[n]? = some e) : EvSrcB S π L (srcsBwide.getD n default) e := by
  obtain ⟨a, ha, hR⟩ := forall₂_getElem? hf n e he
  rw [List.getD_eq_getElem?_getD, ha, Option.getD_some]
  exact hR

end Wide.Front
