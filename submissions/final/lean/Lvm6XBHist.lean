import Lvm6XBFront
import Lvm6UnionBSnd

section
-- Lvm6XBRun
-- New for H6 (L2, shape B): the accepting replay read against shape B's chain (`msgsB`): the twins of `Lvm6XChainRun`'s
-- invariant `RS`, `Lvm6XFront6Run`'s `EvSrc`, `ChainHist`, `trun_front`, with `msgs6 sh` replaced by `msgsB` (B's schedule
-- `sched6B P17B` is not any shape's `sched6`). Proofs verbatim.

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

end

-- Shape B (`M = 22`, `CONV-CROWN-24`): the replayed history of an accepting shape-B replay (`schemeBU`)
-- over unified 252-bit tag-0 `Lvm.FS.Scheme`: its challenges are the chain's over `msgsB`, its three commitments
-- are the padded rows (`Multiproof.TruncatedMerkle.projectedRow`) at the caps `π` carries, and every event
-- is its source's.

/-!
# The history at shape B (unified 252-bit tag-0 `TruncatedMerkle`)

* `capB`, `rowsB` (`projectedRow`), **`levDB`**, **`capEntB`** (via `projectedRow_wordOf6`).
* `fmAnsB_zero`, `fsQB_one`, **`ex_runB`**.
* `srcsB`, **`front_histB`**: `ChainHistB`, `commits h` = the three padded rows, `Forall₂ EvSrcB srcsB h`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open Lvm6.X
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open Lvm6.Cert (schemeBU)
open Multiproof.TruncatedMerkle (projectedRow)

/-! ## The commitments -/

/-- Level `i`'s cap as π carries it at shape B. -/
def capB (π : Proof) (i : ℕ) : List Digest := capOf6 π (8 * (capWB i - 5)) (lvB i)

/-- Level `i`'s rows at shape B under the cap `cap` (unified 252-bit tag-0 `projectedRow`). -/
def rowsB (i : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List LeanVM.Parameters.K :=
  projectedRow (htB i) (lvB i) 0 (occB i) L cap p

/-- Level `i`'s shape at shape B: cap level `lvB i`, `occB i` occupied words. -/
theorem levDB {i : ℕ} (hi : i < 3) : V.capOfL (levsB P17B) (htB i) (zpB i + occB i) = lvB i ∧
    V.occL (levsB P17B) (htB i) (zpB i + occB i) = occB i ∧ 5 ≤ capWB i := by
  have h := List.all_eq_true.1 frontDB.2.2.2 i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

section Sch

variable (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

/-- **The history's record of commitment `i`** at shape B: the leaf's words `rowsB` after `zpB i` zeros. -/
theorem capEntB (x : List UInt8) (L : Log) (π : Proof) {i : ℕ} (hi : i < 3) :
    capEnt ((schemeBU Φ vk P₂ ok₂).atS x) L π (htB i, zpB i + occB i, 8 * (capWB i - 5)) =
      (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsB i L (capB π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := levDB hi
  have hcO' : ((schemeBU Φ vk P₂ ok₂).atS x).capOf (htB i) (zpB i + occB i) = lvB i := hcO
  have hoc' : ((schemeBU Φ vk P₂ ok₂).atS x).occ (htB i) (zpB i + occB i) = occB i := hoc
  have hci : ((schemeBU Φ vk P₂ ok₂).atS x).capI (htB i) (zpB i + occB i)
      (π.data.toList.drop (8 * (capWB i - 5))) = ⟨htB i, zpB i + occB i, lvB i, capB π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]
    rfl
  simp only [capEnt, hci]
  congr 2
  funext p
  rw [← projectedRow_wordOf6 _ rfl hoc', rowsB, projectedRow, projectedRow, List.replicate_zero, List.nil_append]

/-! ## The replay `Ex` returns -/

theorem fmAnsB_zero (π : Proof) (L : Log) :
    fmAns (fsQB π) zeroDL L 0 = (L.find? fun e => e.1 = Lvm.FS.toQ V.q06).map Prod.snd := by
  simp only [fmAns, fsQB, if_pos]

/-- **The seed query**: the previous answer, then the header `π[0, 824)`. -/
theorem fsQB_one (π : Proof) (a : Digest) :
    fsQB π 1 a = Lvm.FS.toQ (a.toList ++ π.data.toList.take 824) := by
  have hm : msgB 1 = (0, 824) := rfl
  rw [fsQB, if_neg (by decide), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, Lvm.FS.toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  rfl

/-- **`Ex` returns `(x, h)` after an accepting replay** from the seed's answer (chain position 1) on the body. -/
theorem ex_runB {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeBU Φ vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take 824 ∧ ∃ a₁, fmAns (fsQB π) zeroDL L 1 = some a₁ ∧
      ((schemeBU Φ vk P₂ ok₂).atS x).trun L (P₂ x) a₁ [] [] (π.data.toList.drop 824) [] = some (true, h) := by
  unfold Scheme.Ex at hE
  have hh : (schemeBU Φ vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, h0, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, h1, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨⟨b, h'⟩, hr, hE⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hE with hr1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
    have hb : b = true := hr1
    subst hb
    refine ⟨rfl, e₁.2, ?_, hr⟩
    show ((fmAns (fsQB π) zeroDL L 0).bind fun st => (L.find? fun e => e.1 = fsQB π 1 st).map Prod.snd) = _
    rw [fmAnsB_zero]
    have h0' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ V.q06)) = some e₀ := h0
    rw [h0', Option.map_some, Option.bind_some, fsQB_one]
    have h1' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ (e₀.2.toList ++ π.data.toList.take 824))) =
        some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, if_neg hs] at hE
    cases hE

/-! ## The history -/

/-- **The sources of the shape-B replay's events**, from π offset `824` and chain position 1. -/
def srcsB : List Src :=
  srcsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B)) 824 1
    (opsOf (levsB P17B) (sched6B P17B))

/-- **The replayed history at shape B**: its challenges are the chain's, its three commitments are the padded rows of
the three caps `π` carries, and every event is its source's (`srcsB`). -/
theorem front_histB {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂ x))
    (hE : (schemeBU Φ vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ChainHistB π L h ∧
      commits h = (List.range 3).map (fun i =>
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsB i L (capB π i) p)) ∧
      List.Forall₂ (EvSrcB ((schemeBU Φ vk P₂ ok₂).atS x) π L) srcsB h := by
  obtain ⟨-, a₁, hfm, hT⟩ := ex_runB Φ vk P₂ ok₂ hE
  have hR : RSB π L 1 824 0 a₁ [] (π.data.toList.drop 824) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨hm, hct, hcaps, -⟩ := frontDB
  have hw : ∀ k, ((schemeBU Φ vk P₂ ok₂).atS x).rw (Lvm.FS.nReads [] + k) =
      (V.widths (sched6B P17B)).getD k 8 := fun k => by
    show max 1 (V.rwOf (sched6B P17B) (Lvm.FS.nReads [] + k)) = _
    rw [Nat.max_eq_right (V.rwOf_pos _ _), V.rwOf, Lvm.FS.nReads_nil, Nat.zero_add]
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trun_frontB ((schemeBU Φ vk P₂ ok₂).atS x) (fun _ => rfl) π L tPB
    (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) (V.widths (sched6B P17B)) 1 824 0 a₁ [] [] _ [] h hF hQ hw hR
    (by simp [msgsB]) hm hct hT
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp ((schemeBU Φ vk P₂ ok₂).atS x).capOf ((schemeBU Φ vk P₂ ok₂).atS x).occ tPB
      (([] : List CapI).map shp) (V.widths (sched6B P17B)) 824 (opsOf (levsB P17B) (sched6B P17B)) =
      (List.range 3).map (fun i => (htB i, zpB i + occB i, 8 * (capWB i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => ?_
  exact capEntB Φ vk P₂ ok₂ x L π (List.mem_range.1 hi)

end Sch

end Lvm6.XB
