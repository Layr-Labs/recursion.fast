-- New for H6 (L2, shape B): the accepting replay read against shape B's chain (`msgsB`): the twins of `Lvm6XChainRun`'s
-- invariant `RS`, `Lvm6XFront6Run`'s `EvSrc`, `ChainHist`, `trun_front`, with `msgs6 sh` replaced by `msgsB` (B's schedule
-- `sched6B P17B` is not any shape's `sched6`). Proofs verbatim.
import PackedBundle0250

/-!
# The replay against shape B's chain

* **`fsQB`** (the chain's query at position `p` over `msgsB`), `fsQB_one`.
* **`RSB`**, `RSB.absorb`, `msgs_consB`, `fsQB_msg`; **`EvSrcB`**, **`ChainHistB`**; **`trun_frontB`**: an accepting
  replay of a program following `os` from `RSB` has the chain's challenges and `capsOp`'s commitments.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS
open Lvm6.X
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)

/-- **The query of chain position `p` at shape B**, the previous answer being `a`. -/
def fsQB (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06 else digestBytes a ++ π.extract (msgB p).1 ((msgB p).1 + (msgB p).2)

section InvB

variable (π : Proof) (L : Log)

/-- **The replay's invariant** at chain position `p`, π offset `o`, a buffer of `b` bytes. -/
structure RSB (p o b : ℕ) (st : Digest) (buf body : List UInt8) (h : List Ev) : Prop where
  body : body = π.data.toList.drop o
  buf : buf = (π.data.toList.drop (o - b)).take b
  bo : b ≤ o
  fm : fmAns (fsQB π) zeroDL L p = some st
  len : (samples h).length + 1 = p
  hist : ∀ j (hj : j < (samples h).length),
    ∃ a, fmAns (fsQB π) zeroDL L (j + 2) = some a ∧ (samples h)[j] = Lvm.FS.chalOf a

variable {π L}

/-- Absorbing `n` body bytes. -/
theorem RSB.absorb {p o b : ℕ} {st : Digest} {buf body : List UInt8} {h : List Ev}
    (hR : RSB π L p o b st buf body h) (n : ℕ) (h' : List Ev) (hs : samples h' = samples h) :
    RSB π L p (o + n) (b + n) st (buf ++ body.take n) (body.drop n) h' := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hR
  refine ⟨by rw [e1, List.drop_drop], ?_, by omega, e4, by rw [hs]; exact e5, by rw [hs]; exact e6⟩
  rw [e2, e1, show o + n - (b + n) = o - b by omega, List.take_add, List.drop_drop,
    show o - b + b = o by omega]

theorem msgs_consB {p : ℕ} {m : ℕ × ℕ} {M : List (ℕ × ℕ)} (hm : (msgsB).drop p = m :: M) :
    msgB (p + 1) = m ∧ (msgsB).drop (p + 1) = M := by
  constructor
  · have h0 := congrArg (fun l => l[0]?) hm
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
    rw [msgB, show p + 1 - 1 = p by omega, List.getD_eq_getElem?_getD, h0] <;> rfl
  · rw [← List.drop_drop, hm] <;> rfl

theorem fsQB_msg {p u n : ℕ} (hm : msgB (p + 1) = (u, n)) (a : Digest) :
    fsQB π (p + 1) a = toQ (a.toList ++ (π.data.toList.drop u).take n) := by
  rw [fsQB, if_neg (by omega), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop] <;> rfl



/-- **An event and its source**: a read is the scheme's scalar of its bytes of π, a draw the challenge of the chain's
answer at its position. -/
def EvSrcB (S : Scheme) (π : Proof) (L : Log) : Src → Ev → Prop
  | .rd off w, .read x => x = S.decE ((π.data.toList.drop off).take w)
  | .smp p, .sample c => ∃ a, fmAns (fsQB π) zeroDL L p = some a ∧ c = Lvm.FS.chalOf a
  | .cap, .commit _ _ _ => True
  | .opn, .query _ => True
  | _, _ => False


/-- **The history's challenges are the scan's chain**, inside the scan's targets. -/
def ChainHistB (π : Proof) (L : Log) (H : List Ev) : Prop :=
  ∀ j (hj : j < (samples H).length), ∃ a, fmAns (fsQB π) zeroDL L (j + 2) = some a ∧
    (samples H)[j] = Lvm.FS.chalOf a ∧ j + 2 < nChB



/-- **The replay of a following program**: from `RS` at chain position `P` (π offset `o`, `b` buffered bytes),
with the messages still to come those of `os`, an accepting replay's history has the chain's challenges and
its commitments are `capsOp`'s caps. -/
theorem trun_frontB (S : Scheme) (hc : ∀ a, S.chal a = Lvm.FS.chalOf a) (π : Proof) (L : Log)
    (t : ℕ → ℕ) :
    ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List ℕ) (P o b : ℕ) (st : Digest) (buf : List UInt8)
      (caps : List CapI) (body : List UInt8) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (nReads h + k) = ws.getD k 8) →
    RSB π L P o b st buf body h → P ≤ (msgsB).length →
    (msgsB).drop P = msgsOp S.capOf S.occ t (caps.map shp) ws o b os →
    contigOp S.capOf (caps.map shp) ws b os = true →
    S.trun L p st buf caps body h = some (true, h') →
    ChainHistB π L h' ∧
      commits h' = commits h ++ (capsOp S.capOf S.occ t (caps.map shp) ws o os).map (capEnt S L π) ∧
      ∃ evs, h' = h ++ evs ∧ List.Forall₂ (EvSrcB S π L) (srcsOp S.capOf S.occ t (caps.map shp) ws o P os) evs := by
  intro p
  induction p with
  | ret r =>
    intro os ws P o b st buf caps body h h' hF _ _ hR hP _ _ hT
    have hos : os = [] := hF
    subst hos
    have hH := trun_ret S L hT
    subst hH
    refine ⟨fun j hj => ?_, by simp [capsOp], [], by simp, by simp [srcsOp]⟩
    obtain ⟨a, ha1, ha2⟩ := hR.hist j hj
    have := hR.len
    exact ⟨a, ha1, ha2, by simp only [nChB]; omega⟩
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT; exact (trun_fail S L hT).elim
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ hF; exact hF.elim
  | read k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .rd := by simpa using h1
      subst ho
      have hT' := trun_read S L hT
      have h0 : S.rw (nReads h) = ws.getD 0 8 := by simpa using hw 0
      rw [h0] at hT'
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))]) + j) =
          ws.tail.getD j 8 := by
        intro j
        rw [Len.getD_tail, ← hw (j + 1), Lvm6.X.nReads_read, Nat.add_assoc, Nat.add_comm 1 j]
      have hR' := hR.absorb (ws.getD 0 8) (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))])
        (samples_read _ _)
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws.tail P _ _ st _ caps _ _ h' (h2 _) (hQ _) hw' hR' hP
        (by rw [hm]; rfl) (by rw [← hct]; rfl) hT'
      refine ⟨e1, ?_, Ev.read (S.decE (body.take (ws.getD 0 8))) :: evs, by rw [e3, List.append_assoc]; rfl,
        List.Forall₂.cons ?_ e4⟩
      · rw [e2, commits_snoc]
        simp [commits, capsOp]
      · show _ = _
        rw [hR.body]
  | sample k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .smp := by simpa using h1
      subst ho
      obtain ⟨e, hf, hT'⟩ := trun_sample S L hT
      rw [msgsOp] at hm
      obtain ⟨hm1, hm2⟩ := msgs_consB hm
      have hPl : P < (msgsB).length := by
        by_contra hc'
        rw [List.drop_eq_nil_of_le (by omega)] at hm
        exact List.cons_ne_nil _ _ hm.symm
      have hfm : fmAns (fsQB π) zeroDL L (P + 1) = some e.2 := by
        simp only [fmAns, hR.fm, Option.bind_some]
        rw [fsQB_msg hm1, ← hR.buf, hf]; rfl
      have hR' : RSB π L (P + 1) o 0 e.2 [] body (h ++ [Ev.sample (S.chal e.2)]) := by
        refine ⟨hR.body, by simp, Nat.zero_le _, hfm, ?_, ?_⟩
        · rw [samples_sample, List.length_append, List.length_singleton, hR.len]
        · intro j hj
          rw [samples_sample, List.length_append, List.length_singleton] at hj
          by_cases hjl : j < (samples h).length
          · obtain ⟨a, ha1, ha2⟩ := hR.hist j hjl
            refine ⟨a, ha1, ?_⟩
            simp only [samples_sample, List.getElem_append_left hjl, ha2]
          · have hj' : j = (samples h).length := by omega
            subst hj'
            refine ⟨e.2, by rw [show (samples h).length + 2 = P + 1 by have := hR.len; omega]; exact hfm, ?_⟩
            simp [samples_sample, hc]
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.sample (S.chal e.2)]) + j) = ws.getD j 8 := by
        intro j; rw [Lvm6.X.nReads_sample]; exact hw j
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws (P + 1) o 0 e.2 [] caps body _ h' (h2 _) (hQ _) hw' hR'
        (by omega) hm2 (by rw [← hct]; rfl) hT'
      refine ⟨e1, ?_, Ev.sample (S.chal e.2) :: evs, by rw [e3, List.append_assoc]; rfl,
        List.Forall₂.cons ⟨e.2, hfm, hc _⟩ e4⟩
      rw [e2, commits_snoc]
      simp [commits, capsOp]
  | commit ht w k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .cap ht w := by simpa using h1
      subst ho
      have hT' := trun_commit S L hT
      have hcb : S.capBytes ht w = 32 * 2 ^ S.capOf ht w := rfl
      rw [hcb] at hT'
      have hR' := hR.absorb (32 * 2 ^ S.capOf ht w)
        (h ++ [Ev.commit ht w (S.wordOf L (S.capI ht w body))]) (samples_commit _ _ _ _)
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.commit ht w (S.wordOf L (S.capI ht w body))]) + j) =
          ws.getD j 8 := by
        intro j; rw [Lvm6.X.nReads_commit]; exact hw j
      have hs : (caps ++ [S.capI ht w body]).map shp = caps.map shp ++ [(ht, w, S.capOf ht w)] := by
        rw [List.map_append]; rfl
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih os ws P _ _ st _ _ _ _ h' h2 hQ hw' hR' hP
        (by rw [hm, hs]; rfl) (by rw [← hct, hs]; rfl) hT'
      rw [hs] at e4
      refine ⟨e1, ?_, Ev.commit ht w (S.wordOf L (S.capI ht w body)) :: evs, by rw [e3, List.append_assoc]; rfl,
        List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc, hs, hR.body]
      simp [commits, capsOp, capEnt]
  | query i ps k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .opn i := by simpa using h1
      subst ho
      obtain ⟨hq1, hq2⟩ := hQ
      simp only [contigOp, Bool.and_eq_true, beq_iff_eq] at hct
      obtain ⟨hb, hct⟩ := hct
      subst hb
      obtain ⟨ci, rows, rest, hci, ho, hT'⟩ := trun_query S L hT
      have hrest := openAll_rest S L ci ps body rest rows ho
      have hm' : (caps.map shp)[i]? = some (ci.ht, ci.wd, ci.lv) := by
        rw [List.getElem?_map, hci]; rfl
      have hn : opnB S.occ t (caps.map shp) i = ps.length * (S.lb ci + 32 * (ci.ht - ci.lv)) := by
        rw [opnB, hm', hq1]; rfl
      have hbuf : buf = [] := by rw [hR.buf]; simp
      have hR' : RSB π L P (o + ps.length * (S.lb ci + 32 * (ci.ht - ci.lv))) 0 st buf rest
          (h ++ [Ev.query rows]) :=
        ⟨by rw [hrest, hR.body, List.drop_drop], by rw [hbuf]; simp, Nat.zero_le _, hR.fm,
          by rw [samples_query]; exact hR.len, by rw [samples_query]; exact hR.hist⟩
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.query rows]) + j) = ws.getD j 8 := by
        intro j; rw [Lvm6.X.nReads_query]; exact hw j
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih rows os ws P _ 0 st buf caps rest _ h' (h2 rows) (hq2 rows) hw' hR'
        hP (by rw [hm, msgsOp, hn]) hct hT'
      rw [← hn] at e4
      refine ⟨e1, ?_, Ev.query rows :: evs, by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc]
      simp [commits, capsOp, hn]

end InvB

end Lvm6.XB
