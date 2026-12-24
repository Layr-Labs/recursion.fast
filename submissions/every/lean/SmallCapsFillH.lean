-- New for every H(0) (Δ6 step 6): the replayed history at a schedule map (`RSAt`, `ChainHistAt`, `EvSrcAt`,
-- `trun_frontAt`, `ex_runAt`; the leader's `RS`/`trun_front`/`ex_run` at `sched6`), the H(0) history `front6_histH`,
-- the fill's templates (`reqsAt`, `fillTabAt`, `FrontSegAt`), the H(0) fill `layeredFillH` and `fillFromReadyH`.
import Lvm6XFrontIn
import SmallCapsFrontDataH
import SmallCapsCertPfH
import Lvm6P17MemoH

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6 Lvm6.X
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)

/-! ## The replay at a schedule map -/

section At

variable (schedOf : Shape → List V.Item) (sh : Shape) (π : Proof) (L : Log)

/-- **The replay's invariant** at the schedule map `schedOf` (`RS` at `schedOf`): chain position `p`, π offset
`o`, a buffer of `b` bytes. -/
structure RSAt (p o b : ℕ) (st : Digest) (buf body : List UInt8) (h : List Ev) : Prop where
  /-- The body is π from `o`. -/
  body : body = π.data.toList.drop o
  /-- The buffer is `π[o − b, o)`. -/
  buf : buf = (π.data.toList.drop (o - b)).take b
  /-- The buffer starts inside π. -/
  bo : b ≤ o
  /-- The state is the chain's answer at `p`. -/
  fm : fmAns (fsQAt schedOf sh π) zeroDL L p = some st
  /-- One sample per position past the seed. -/
  len : (samples h).length + 1 = p
  /-- The samples are the chain's challenges. -/
  hist : ∀ j (hj : j < (samples h).length),
    ∃ a, fmAns (fsQAt schedOf sh π) zeroDL L (j + 2) = some a ∧ (samples h)[j] = Lvm.FS.chalOf a

/-- **The history's challenges are the chain's** at `schedOf` (`ChainHist` at `schedOf`), inside the scan. -/
def ChainHistAt (H : List Ev) : Prop :=
  ∀ j (hj : j < (samples H).length), ∃ a, fmAns (fsQAt schedOf sh π) zeroDL L (j + 2) = some a ∧
    (samples H)[j] = Lvm.FS.chalOf a ∧ j + 2 < nChAt schedOf sh

/-- **An event and its source** at `schedOf` (`EvSrc` at `schedOf`): a read is the scheme's scalar of its bytes, a
draw the challenge of the chain's answer at its position. -/
def EvSrcAt (S : Scheme) : Src → Ev → Prop
  | .rd off w, .read x => x = S.decE ((π.data.toList.drop off).take w)
  | .smp p, .sample c => ∃ a, fmAns (fsQAt schedOf sh π) zeroDL L p = some a ∧ c = Lvm.FS.chalOf a
  | .cap, .commit _ _ _ => True
  | .opn, .query _ => True
  | _, _ => False

variable {schedOf sh π L}

/-- Absorbing `n` body bytes (`RS.absorb` at `schedOf`). -/
theorem RSAt.absorb {p o b : ℕ} {st : Digest} {buf body : List UInt8} {h : List Ev}
    (hR : RSAt schedOf sh π L p o b st buf body h) (n : ℕ) (h' : List Ev) (hs : samples h' = samples h) :
    RSAt schedOf sh π L p (o + n) (b + n) st (buf ++ body.take n) (body.drop n) h' := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hR
  refine ⟨by rw [e1, List.drop_drop], ?_, by omega, e4, by rw [hs]; exact e5, by rw [hs]; exact e6⟩
  rw [e2, e1, show o + n - (b + n) = o - b by omega, List.take_add, List.drop_drop,
    show o - b + b = o by omega]

theorem msgsAt_cons {p : ℕ} {m : ℕ × ℕ} {M : List (ℕ × ℕ)} (hm : (msgsAt schedOf sh).drop p = m :: M) :
    msgAt schedOf sh (p + 1) = m ∧ (msgsAt schedOf sh).drop (p + 1) = M := by
  constructor
  · have h0 := congrArg (fun l => l[0]?) hm
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
    rw [msgAt, show p + 1 - 1 = p by omega, List.getD_eq_getElem?_getD, h0]; rfl
  · rw [← List.drop_drop, hm]; rfl

theorem fsQAt_msg {p u n : ℕ} (hm : msgAt schedOf sh (p + 1) = (u, n)) (a : Digest) :
    fsQAt schedOf sh π (p + 1) a = toQ (a.toList ++ (π.data.toList.drop u).take n) := by
  rw [fsQAt, if_neg (by omega), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]; rfl

/-- The seed query at `schedOf` (`fsQ6_one`). -/
theorem fsQAt_one (a : Digest) :
    fsQAt schedOf sh π 1 a = Lvm.FS.toQ (a.toList ++ π.data.toList.take (hdrLen sh)) := by
  have hm : msgAt schedOf sh 1 = (0, hdrLen sh) := rfl
  rw [fsQAt, if_neg (by decide), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, Lvm.FS.toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  rfl

end At

/-- **`Ex` returns `(x, h)` after an accepting replay** at a schedule map (`ex_run` at `schedOf`). -/
theorem ex_runAt {schedOf : Shape → List V.Item} {prog : Shape → Digest → List UInt8 → VerifierProgram Bool}
    {sh : Shape} {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfAt schedOf prog sh vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ∃ a₁, fmAns (fsQAt schedOf sh π) zeroDL L 1 = some a₁ ∧
      (schemeOfAt schedOf prog sh vk).trun L (prog sh vk x) a₁ [] [] (π.data.toList.drop (hdrLen sh)) [] =
        some (true, h) := by
  obtain ⟨hx, -⟩ := Ex_hdrP hE
  subst hx
  unfold Scheme.Ex at hE
  have hh : (schemeOfAt schedOf prog sh vk).hdr π = V.hdr6 (toVAt schedOf sh) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toVAt schedOf sh) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, h0, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, h1, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨⟨b, h'⟩, hr, hE⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hE with hr1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
    have hb : b = true := hr1
    subst hb
    refine ⟨e₁.2, ?_, hr⟩
    show ((fmAns (fsQAt schedOf sh π) zeroDL L 0).bind fun st =>
      (L.find? fun e => e.1 = fsQAt schedOf sh π 1 st).map Prod.snd) = _
    have h0' : L.find? (fun e => decide (e.1 = fsQAt schedOf sh π 0 zeroDL)) = some e₀ := h0
    simp only [fmAns, h0', Option.map_some, Option.bind_some, fsQAt_one]
    have h1' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ (e₀.2.toList ++
        π.data.toList.take (hdrLen sh)))) = some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, if_neg hs] at hE
    cases hE

/-- **The replay of a following program** at `schedOf` (`trun_front` at `schedOf`): from `RSAt` at chain position
`P`, with the messages still to come those of `os`, an accepting replay's history has the chain's challenges, its
commitments are `capsOp`'s caps and its events are `srcsOp`'s sources. -/
theorem trun_frontAt (schedOf : Shape → List V.Item) (S : Scheme) (hc : ∀ a, S.chal a = Lvm.FS.chalOf a)
    (sh : Shape) (π : Proof) (L : Log) (t : ℕ → ℕ) :
    ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List ℕ) (P o b : ℕ) (st : Digest) (buf : List UInt8)
      (caps : List CapI) (body : List UInt8) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (nReads h + k) = ws.getD k 8) →
    RSAt schedOf sh π L P o b st buf body h → P ≤ (msgsAt schedOf sh).length →
    (msgsAt schedOf sh).drop P = msgsOp S.capOf S.occ t (caps.map shp) ws o b os →
    contigOp S.capOf (caps.map shp) ws b os = true →
    S.trun L p st buf caps body h = some (true, h') →
    ChainHistAt schedOf sh π L h' ∧
      commits h' = commits h ++ (capsOp S.capOf S.occ t (caps.map shp) ws o os).map (capEnt S L π) ∧
      ∃ evs, h' = h ++ evs ∧
        List.Forall₂ (EvSrcAt schedOf sh π L S) (srcsOp S.capOf S.occ t (caps.map shp) ws o P os) evs := by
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
    exact ⟨a, ha1, ha2, by simp only [nChAt]; omega⟩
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
        rw [Len.getD_tail, ← hw (j + 1), X.nReads_read, Nat.add_assoc, Nat.add_comm 1 j]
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
      obtain ⟨hm1, hm2⟩ := msgsAt_cons hm
      have hPl : P < (msgsAt schedOf sh).length := by
        by_contra hc'
        rw [List.drop_eq_nil_of_le (by omega)] at hm
        exact List.cons_ne_nil _ _ hm.symm
      have hfm : fmAns (fsQAt schedOf sh π) zeroDL L (P + 1) = some e.2 := by
        simp only [fmAns, hR.fm, Option.bind_some]
        rw [fsQAt_msg hm1, ← hR.buf, hf]; rfl
      have hR' : RSAt schedOf sh π L (P + 1) o 0 e.2 [] body (h ++ [Ev.sample (S.chal e.2)]) := by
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
        intro j; rw [X.nReads_sample]; exact hw j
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
        intro j; rw [X.nReads_commit]; exact hw j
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
      have hR' : RSAt schedOf sh π L P (o + ps.length * (S.lb ci + 32 * (ci.ht - ci.lv))) 0 st buf rest
          (h ++ [Ev.query rows]) :=
        ⟨by rw [hrest, hR.body, List.drop_drop], by rw [hbuf]; simp, Nat.zero_le _, hR.fm,
          by rw [samples_query]; exact hR.len, by rw [samples_query]; exact hR.hist⟩
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.query rows]) + j) = ws.getD j 8 := by
        intro j; rw [X.nReads_query]; exact hw j
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih rows os ws P _ 0 st buf caps rest _ h' (h2 rows) (hq2 rows) hw' hR'
        hP (by rw [hm, msgsOp, hn]) hct hT'
      rw [← hn] at e4
      refine ⟨e1, ?_, Ev.query rows :: evs, by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc]
      simp [commits, capsOp, hn]

/-! ## The history at H(0) -/

/-- **The H(0) replay's sources** (`srcsD` at `sched6H`, `P17H`): from π offset `hdrLen` and chain position 1. -/
def srcsDH : List Src :=
  srcsOp (V.capOfL P17H.levs) (V.occL P17H.levs) tPD [] (V.widths (sched6H P17H)) (hdrLen P17H) 1
    (opsOf P17H.levs (sched6H P17H))

/-- Level `i`'s cap as an H(0) raw proof carries it (`cap6` at `capWH`). -/
def cap6H (π : Proof) (i : ℕ) : List Digest := capOf6 π (8 * (capWH i - 5)) (lv6 i)

/-- **The parts before the opening open no commitment** at `P17H` (`noOpn_parts` with `treePartH`). -/
theorem noOpn_partsH : noOpnB (opsOf P17H.levs P17H.commitPart) = true ∧
    noOpnB (opsOf P17H.levs P17H.treePartH) = true ∧ noOpnB (opsOf P17H.levs P17H.spongePart) = true ∧
    noOpnB (opsOf P17H.levs (P17H.subT.typed ++ P17H.subT.bus)) = true ∧
    noOpnB (opsOf P17H.levs P17H.ringPart) = true := by
  decide +kernel

/-- **The composed program's queries open `tPD i` positions** at H(0) (`qlen_prog6` at `PhasesFollowH`). -/
theorem qlen_prog6H {Φ : Phases} (hF : PhasesFollowH Φ P17H) (hW : ∀ cl, QLen tPD (Φ.whir P17H cl))
    (vk : Digest) (x : List UInt8) : QLen tPD (prog6 Φ P17H vk x) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := noOpn_partsH
  unfold prog6 rest6 batchJ
  exact QLen.bind' (qlen_of_follows hF.commit (noOpn_of _ n1)) fun _ ↦
    QLen.bind' (qlen_of_follows (hF.tree _) (noOpn_of _ n2)) fun _ ↦
    QLen.bind' (qlen_of_follows (hF.sponge _) (noOpn_of _ n3)) fun _ ↦
    QLen.bind' (qlen_of_follows (hF.typed _) (noOpn_of _ n4)) fun _ ↦
    QLen.bind' (QLen.bind' (qlen_of_follows (follows_require _) (noOpn_of [] rfl)) fun _ ↦
      qlen_of_follows (hF.ring _ _) (noOpn_of _ n5)) fun _ ↦ hW _

/-- **The walk at H(0)** (`frontD` at `sched6H`, through the memos): the walk's messages are the chain's, every
opening finds an empty buffer, the caps are `(ht6 i, zp6 i + occ6 i)` at π offset `8 (capWH i − 5)`. -/
theorem frontDH :
    (msgsAt sched6H P17H).drop 1 = msgsOp (V.capOfL P17H.levs) (V.occL P17H.levs) tPD []
      (V.widths (sched6H P17H)) (hdrLen P17H) 0 (opsOf P17H.levs (sched6H P17H)) ∧
    contigOp (V.capOfL P17H.levs) [] (V.widths (sched6H P17H)) 0 (opsOf P17H.levs (sched6H P17H)) = true ∧
    capsOp (V.capOfL P17H.levs) (V.occL P17H.levs) tPD [] (V.widths (sched6H P17H)) (hdrLen P17H)
      (opsOf P17H.levs (sched6H P17H)) = (List.range 3).map (fun i => (ht6 i, zp6 i + occ6 i, 8 * (capWH i - 5))) := by
  unfold msgsAt
  rw [opsOfH_P17H, sched6H_P17H_eq]
  decide +kernel

/-- **The history's record of commitment `i`** at H(0) (`capEnt6` at `schemeOfAt sched6H`, `capWH`). -/
theorem capEnt6H (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (vk : Digest) (L : Log)
    (π : Proof) {i : ℕ} (hi : i < 3) :
    capEnt (schemeOfAt sched6H prog P17H vk) L π (ht6 i, zp6 i + occ6 i, 8 * (capWH i - 5)) =
      (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap6H π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := levD hi
  have hcO' : (schemeOfAt sched6H prog P17H vk).capOf (ht6 i) (zp6 i + occ6 i) = lv6 i := hcO
  have hoc' : (schemeOfAt sched6H prog P17H vk).occ (ht6 i) (zp6 i + occ6 i) = occ6 i := hoc
  have hci : (schemeOfAt sched6H prog P17H vk).capI (ht6 i) (zp6 i + occ6 i)
      (π.data.toList.drop (8 * (capWH i - 5))) = ⟨ht6 i, zp6 i + occ6 i, lv6 i, cap6H π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]
    rfl
  simp only [capEnt, hci]
  congr 2
  funext p
  rw [← projectedRow_wordOf6 _ rfl hoc', rows6, TruncatedMerkle.projectedRow, TruncatedMerkle.projectedRow,
    List.replicate_zero, List.nil_append]

/-- **The replayed history at H(0)** (`front6_hist` at `sched6H`, `P17H`): its challenges are the H(0) chain's, its
three commitments are W1's padded rows of the caps π carries at `capWH`, and every event is its source's. -/
theorem front6_histH {Φ : Phases} (hF : PhasesFollowH Φ P17H) (hW : ∀ cl, QLen tPD (Φ.whir P17H cl))
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfAt sched6H (prog6 Φ) P17H vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ChainHistAt sched6H P17H π L h ∧
      commits h = (List.range 3).map (fun i =>
        (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap6H π i) p)) ∧
      List.Forall₂ (EvSrcAt sched6H P17H π L (schemeOfAt sched6H (prog6 Φ) P17H vk)) srcsDH h := by
  obtain ⟨a₁, hfm, hT⟩ := ex_runAt hE
  have hR : RSAt sched6H P17H π L 1 (hdrLen P17H) 0 a₁ [] (π.data.toList.drop (hdrLen P17H)) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨hm, hct, hcaps⟩ := frontDH
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trun_frontAt sched6H (schemeOfAt sched6H (prog6 Φ) P17H vk) (fun _ => rfl)
    P17H π L tPD (prog6 Φ P17H vk x) (opsOf P17H.levs (sched6H P17H)) (V.widths (sched6H P17H)) 1
    (hdrLen P17H) 0 a₁ [] [] _ [] h (V.prog6H_sched Φ hF vk x) (qlen_prog6H hF hW vk x)
    (fun k => by rw [nReads_nil, Nat.zero_add]; rfl) hR (by simp [msgsAt]) hm hct hT
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp (schemeOfAt sched6H (prog6 Φ) P17H vk).capOf (schemeOfAt sched6H (prog6 Φ) P17H vk).occ tPD
      (([] : List CapI).map shp) (V.widths (sched6H P17H)) (hdrLen P17H) (opsOf P17H.levs (sched6H P17H)) =
      (List.range 3).map (fun i => (ht6 i, zp6 i + occ6 i, 8 * (capWH i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => ?_
  exact capEnt6H (prog6 Φ) vk L π (List.mem_range.1 hi)

/-! ## The fill's templates -/

section Fill

open Lvm6.Whir
open LeanVM.Parameters (E E2 e2OfE)
open ShortFrontAligned (denseBase)

/-- **The fill's requests** `(event index, cell)` with the opening's first event at `N` (`reqs` at `N`): the rounds'
challenge pairs of levels 0–2, the tails' high parts of levels 0–1 and the `516` final scalars. -/
def reqsAt (N : ℕ) : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i ↦ (List.range (rndD i)).flatMap fun k ↦
    [(N + baseD i + 7 * k + 5, FDep.ch i k), (N + baseD i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (rndD i)).map fun k ↦
    (N + baseD i + 7 * rndD i + k, FDep.hi i + 2 * k)) ++
  ((List.range 516).map fun k ↦ (N + baseD 2 + 7 * 4 + k, FDep.s + 2 * k))

/-- **The fill's copies** of the requests at `N` from the event sources `srcs` (`fillTab` at `N`, `srcs`): two word
copies per request, from its event's chain answer or proof bytes. -/
def fillTabAt (N : ℕ) (srcs : List Src) : List (Bool × ℕ × ℕ) :=
  (reqsAt N).flatMap fun r ↦ cpOf (srcs.getD r.1 default) r.2

/-- **The front's cells on every decomposition of the opening's log** `h.drop N` into the levels' runs (`FrontSeg`
at `N`): the rounds' challenges, the tails' high parts and the final scalars are at their cells. -/
def FrontSegAt (N : ℕ) (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    RunMidE mid0 (h.drop N) rs0 o0 l1 → RunMidE mid1 l1 rs1 o1 l2 →
    RunFinE finD l2 rs2 sc →
    ChF M 0 rs0 ∧ ChF M 1 rs1 ∧ ChF M 2 rs2 ∧
      HiF M 0 o0.hi ∧ HiF M 1 o1.hi ∧ SF M sc

/-- **A copy's source relocated to the dense front** at the layout `y` (`relocatedSource` at `y`): a proof word
`src` is read from the dense front's word `localOffAt y (8 (src − 5)) / 8`. -/
def relocAt (y : Layout) (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e else (true, denseBase + localOffAt y (8 * (e.2.1 - 5)) / 8, e.2.2)

theorem memAt_ch (N : ℕ) {i k : ℕ} (hi : i < 3) (hk : k < rndD i) :
    (N + baseD i + 7 * k + 5, FDep.ch i k) ∈ reqsAt N ∧ (N + baseD i + 7 * k + 6, FDep.ch i k + 2) ∈ reqsAt N := by
  unfold reqsAt
  constructor <;>
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp⟩⟩))))

theorem memAt_hi (N : ℕ) {i k : ℕ} (hi : i < 2) (hk : k < rndD i) :
    (N + baseD i + 7 * rndD i + k, FDep.hi i + 2 * k) ∈ reqsAt N := by
  unfold reqsAt
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩))))

theorem memAt_s (N : ℕ) {k : ℕ} (hk : k < 516) : (N + baseD 2 + 7 * 4 + k, FDep.s + 2 * k) ∈ reqsAt N := by
  unfold reqsAt
  exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))

section Levels

variable {N : ℕ} {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ reqsAt N → ∀ cc, h[n]? = some (Ev.sample cc) → rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ reqsAt N → ∀ x, h[n]? = some (Ev.read x) → rdE2 M dst = e2OfE x)
include hS

theorem chF_ofAt {i : ℕ} (hi : i < 3) {rs : List (Rnd E2)} (_hl : rs.length = rndD i)
    (hr : ∀ k < rndD i, ∃ c c' : E, h[N + baseD i + 7 * k + 5]? = some (Ev.sample c) ∧
      h[N + baseD i + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') : ChF M i rs := by
  intro k hk
  obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
  obtain ⟨m1, m2⟩ := memAt_ch N hi hk
  have e : (rs.map fun r ↦ (r.α, r.β)).getD k (0, 0) = ((rs.getD k default).α, (rs.getD k default).β) := by
    rw [show ((0 : E2), (0 : E2)) = (fun r : Rnd E2 ↦ (r.α, r.β)) default from rfl, List.getD_map]
  rw [e]
  exact ⟨by rw [hS _ _ m1 c b1, b3], by rw [hS _ _ m2 c' b2, b4]⟩

omit hS in
include hR in
theorem hiF_ofAt {i : ℕ} (hi : i < 2) {hs : List E2}
    (hh : ∀ k < rndD i, ∃ x, h[N + baseD i + 7 * rndD i + k]? = some (Ev.read x) ∧ hs.getD k 0 = e2OfE x) :
    HiF M i hs := fun k hk => by
  obtain ⟨x, b1, b2⟩ := hh k hk
  rw [hR _ _ (memAt_hi N hi hk) x b1, b2]

include hR in
theorem mid_levelAt {n ℓ n' ℓ' : ℕ} (Md : MidLv E2 WtE n ℓ n' ℓ') {i : ℕ} (hi : i < 2) (hℓ : ℓ = rndD i)
    (hnh : Md.L.nh = rndD i) (hT : (tailOps Md.L.nh Md.ht Md.wd Md.L.ko Md.L.kq Md.i).length = tlD i)
    {rs : List (Rnd E2)} {o : TailOut E2 Md.L.ko Md.L.t n} {l' : List Ev}
    (hRun : RunMidE Md (h.drop (N + baseD i)) rs o l') :
    l' = h.drop (N + baseD (i + 1)) ∧ ChF M i rs ∧ HiF M i o.hi := by
  obtain ⟨e1, e2, e3, e4⟩ := mid_seg Md hRun
  subst hℓ
  refine ⟨?_, chF_ofAt hS (by omega) e2 e3, hiF_ofAt hR hi fun k hk => e4 k (by omega)⟩
  rw [e1, hT, show baseD (i + 1) = baseD i + 7 * rndD i + tlD i from rfl, ← Nat.add_assoc, ← Nat.add_assoc]

include hR in
theorem fin_levelAt {rs : List (Rnd E2)} {sc : List E2} (hRun : RunFinE finD (h.drop (N + baseD 2)) rs sc) :
    ChF M 2 rs ∧ SF M sc := by
  obtain ⟨e1, e2, e3⟩ := fin_seg hRun
  refine ⟨chF_ofAt hS (by norm_num) e1 e2, fun k hk => ?_⟩
  obtain ⟨x, b1, b2⟩ := e3 k hk
  rw [hR _ _ (memAt_s N hk) x b1, b2]

include hR in
/-- **`FrontSegAt N`** from the requests' cells (`frontSeg_of` at `N`). -/
theorem frontSegAt_of : FrontSegAt N M h := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have r0' : RunMidE mid0 (h.drop (N + baseD 0)) rs0 o0 l1 := by simpa only [baseD, Nat.add_zero] using r0
  have n0 : mid0.L.nh = rndD 0 := rfl
  have n1 : mid1.L.nh = rndD 1 := rfl
  have t0 : (tailOps mid0.L.nh mid0.ht mid0.wd mid0.L.ko mid0.L.kq mid0.i).length = tlD 0 := rfl
  have t1 : (tailOps mid1.L.nh mid1.ht mid1.wd mid1.L.ko mid1.L.kq mid1.i).length = tlD 1 := rfl
  obtain ⟨q1, c0, h0⟩ := mid_levelAt hS hR mid0 (i := 0) (by norm_num) rfl n0 t0 r0'
  rw [show (0 + 1 : ℕ) = 1 from rfl] at q1
  rw [q1] at r1
  obtain ⟨q2, c1, h1⟩ := mid_levelAt hS hR mid1 (i := 1) (by norm_num) rfl n1 t1 r1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at q2
  rw [q2] at r2
  obtain ⟨c2, s2⟩ := fin_levelAt hS hR r2
  exact ⟨c0, c1, c2, h0, h1, s2⟩

end Levels

end Fill

/-! ## The H(0) fill -/

section FillH

open Lvm6.Whir
open LeanVM.Parameters (E E2 e2OfE)
open ShortFrontAligned (denseBase)

/-- **The opening's first event in the H(0) history** (`ND` at H(0); `NDH_eq`). -/
def NDH : ℕ := 4755

/-- `NDH` is the H(0) history's events before the opening (through the memo `opsOfH_P17H`). -/
theorem NDH_eq : NDH = (opsOf P17H.levs (sched6H P17H)).length - opsG.length := by
  rw [opsOfH_P17H]
  decide +kernel

/-- **The H(0) opening's event sources** (`srcsDH` from `NDH` on, its evaluated value, pinned by `fillSourcesH_eq`). -/
def fillSourcesH : List Src := [
  .rd 56912 16, .rd 56928 16, .rd 56944 16, .rd 56960 16, .rd 56976 8, .smp 903,
  .smp 904, .rd 56984 16, .rd 57000 16, .rd 57016 16, .rd 57032 16, .rd 57048 8,
  .smp 905, .smp 906, .rd 57056 16, .rd 57072 16, .rd 57088 16, .rd 57104 16,
  .rd 57120 8, .smp 907, .smp 908, .rd 57128 16, .rd 57144 16, .rd 57160 16,
  .rd 57176 16, .rd 57192 8, .smp 909, .smp 910, .rd 57200 16, .rd 57216 16,
  .rd 57232 16, .rd 57248 16, .rd 57264 8, .smp 911, .smp 912, .rd 57272 16,
  .rd 57288 16, .rd 57304 16, .rd 57320 16, .rd 57336 16, .smp 913, .cap,
  .smp 914, .rd 57864 8, .smp 915, .smp 916, .smp 917, .smp 918,
  .smp 919, .smp 920, .smp 921, .smp 922, .smp 923, .smp 924,
  .smp 925, .smp 926, .smp 927, .smp 928, .smp 929, .smp 930,
  .smp 931, .rd 57872 16, .rd 57888 8, .smp 932, .smp 933, .smp 934,
  .smp 935, .smp 936, .smp 937, .smp 938, .smp 939, .opn,
  .rd 84264 16, .rd 84280 16, .rd 84296 16, .rd 84312 16, .rd 84328 8, .smp 940,
  .smp 941, .rd 84336 16, .rd 84352 16, .rd 84368 16, .rd 84384 16, .rd 84400 8,
  .smp 942, .smp 943, .rd 84408 16, .rd 84424 16, .rd 84440 16, .rd 84456 16,
  .rd 84472 8, .smp 944, .smp 945, .rd 84480 16, .rd 84496 16, .rd 84512 16,
  .rd 84528 16, .rd 84544 8, .smp 946, .smp 947, .rd 84552 16, .rd 84568 16,
  .rd 84584 16, .rd 84600 16, .smp 948, .cap, .smp 949, .rd 84872 8,
  .smp 950, .smp 951, .smp 952, .smp 953, .smp 954, .smp 955,
  .smp 956, .smp 957, .smp 958, .smp 959, .smp 960, .smp 961,
  .smp 962, .rd 84880 16, .rd 84896 8, .smp 963, .smp 964, .smp 965,
  .smp 966, .smp 967, .smp 968, .smp 969, .opn, .rd 106536 16,
  .rd 106552 16, .rd 106568 16, .rd 106584 16, .rd 106600 8, .smp 970, .smp 971,
  .rd 106608 16, .rd 106624 16, .rd 106640 16, .rd 106656 16, .rd 106672 8, .smp 972,
  .smp 973, .rd 106680 16, .rd 106696 16, .rd 106712 16, .rd 106728 16, .rd 106744 8,
  .smp 974, .smp 975, .rd 106752 16, .rd 106768 16, .rd 106784 16, .rd 106800 16,
  .rd 106816 8, .smp 976, .smp 977, .rd 106824 16, .rd 106840 16, .rd 106856 16,
  .rd 106872 16, .rd 106888 16, .rd 106904 16, .rd 106920 16, .rd 106936 16, .rd 106952 16,
  .rd 106968 16, .rd 106984 16, .rd 107000 16, .rd 107016 16, .rd 107032 16, .rd 107048 16,
  .rd 107064 16, .rd 107080 16, .rd 107096 16, .rd 107112 16, .rd 107128 16, .rd 107144 16,
  .rd 107160 16, .rd 107176 16, .rd 107192 16, .rd 107208 16, .rd 107224 16, .rd 107240 16,
  .rd 107256 16, .rd 107272 16, .rd 107288 16, .rd 107304 16, .rd 107320 16, .rd 107336 16,
  .rd 107352 16, .rd 107368 16, .rd 107384 16, .rd 107400 16, .rd 107416 16, .rd 107432 16,
  .rd 107448 16, .rd 107464 16, .rd 107480 16, .rd 107496 16, .rd 107512 16, .rd 107528 16,
  .rd 107544 16, .rd 107560 16, .rd 107576 16, .rd 107592 16, .rd 107608 16, .rd 107624 16,
  .rd 107640 16, .rd 107656 16, .rd 107672 16, .rd 107688 16, .rd 107704 16, .rd 107720 16,
  .rd 107736 16, .rd 107752 16, .rd 107768 16, .rd 107784 16, .rd 107800 16, .rd 107816 16,
  .rd 107832 16, .rd 107848 16, .rd 107864 16, .rd 107880 16, .rd 107896 16, .rd 107912 16,
  .rd 107928 16, .rd 107944 16, .rd 107960 16, .rd 107976 16, .rd 107992 16, .rd 108008 16,
  .rd 108024 16, .rd 108040 16, .rd 108056 16, .rd 108072 16, .rd 108088 16, .rd 108104 16,
  .rd 108120 16, .rd 108136 16, .rd 108152 16, .rd 108168 16, .rd 108184 16, .rd 108200 16,
  .rd 108216 16, .rd 108232 16, .rd 108248 16, .rd 108264 16, .rd 108280 16, .rd 108296 16,
  .rd 108312 16, .rd 108328 16, .rd 108344 16, .rd 108360 16, .rd 108376 16, .rd 108392 16,
  .rd 108408 16, .rd 108424 16, .rd 108440 16, .rd 108456 16, .rd 108472 16, .rd 108488 16,
  .rd 108504 16, .rd 108520 16, .rd 108536 16, .rd 108552 16, .rd 108568 16, .rd 108584 16,
  .rd 108600 16, .rd 108616 16, .rd 108632 16, .rd 108648 16, .rd 108664 16, .rd 108680 16,
  .rd 108696 16, .rd 108712 16, .rd 108728 16, .rd 108744 16, .rd 108760 16, .rd 108776 16,
  .rd 108792 16, .rd 108808 16, .rd 108824 16, .rd 108840 16, .rd 108856 16, .rd 108872 16,
  .rd 108888 16, .rd 108904 16, .rd 108920 16, .rd 108936 16, .rd 108952 16, .rd 108968 16,
  .rd 108984 16, .rd 109000 16, .rd 109016 16, .rd 109032 16, .rd 109048 16, .rd 109064 16,
  .rd 109080 16, .rd 109096 16, .rd 109112 16, .rd 109128 16, .rd 109144 16, .rd 109160 16,
  .rd 109176 16, .rd 109192 16, .rd 109208 16, .rd 109224 16, .rd 109240 16, .rd 109256 16,
  .rd 109272 16, .rd 109288 16, .rd 109304 16, .rd 109320 16, .rd 109336 16, .rd 109352 16,
  .rd 109368 16, .rd 109384 16, .rd 109400 16, .rd 109416 16, .rd 109432 16, .rd 109448 16,
  .rd 109464 16, .rd 109480 16, .rd 109496 16, .rd 109512 16, .rd 109528 16, .rd 109544 16,
  .rd 109560 16, .rd 109576 16, .rd 109592 16, .rd 109608 16, .rd 109624 16, .rd 109640 16,
  .rd 109656 16, .rd 109672 16, .rd 109688 16, .rd 109704 16, .rd 109720 16, .rd 109736 16,
  .rd 109752 16, .rd 109768 16, .rd 109784 16, .rd 109800 16, .rd 109816 16, .rd 109832 16,
  .rd 109848 16, .rd 109864 16, .rd 109880 16, .rd 109896 16, .rd 109912 16, .rd 109928 16,
  .rd 109944 16, .rd 109960 16, .rd 109976 16, .rd 109992 16, .rd 110008 16, .rd 110024 16,
  .rd 110040 16, .rd 110056 16, .rd 110072 16, .rd 110088 16, .rd 110104 16, .rd 110120 16,
  .rd 110136 16, .rd 110152 16, .rd 110168 16, .rd 110184 16, .rd 110200 16, .rd 110216 16,
  .rd 110232 16, .rd 110248 16, .rd 110264 16, .rd 110280 16, .rd 110296 16, .rd 110312 16,
  .rd 110328 16, .rd 110344 16, .rd 110360 16, .rd 110376 16, .rd 110392 16, .rd 110408 16,
  .rd 110424 16, .rd 110440 16, .rd 110456 16, .rd 110472 16, .rd 110488 16, .rd 110504 16,
  .rd 110520 16, .rd 110536 16, .rd 110552 16, .rd 110568 16, .rd 110584 16, .rd 110600 16,
  .rd 110616 16, .rd 110632 16, .rd 110648 16, .rd 110664 16, .rd 110680 16, .rd 110696 16,
  .rd 110712 16, .rd 110728 16, .rd 110744 16, .rd 110760 16, .rd 110776 16, .rd 110792 16,
  .rd 110808 16, .rd 110824 16, .rd 110840 16, .rd 110856 16, .rd 110872 16, .rd 110888 16,
  .rd 110904 16, .rd 110920 16, .rd 110936 16, .rd 110952 16, .rd 110968 16, .rd 110984 16,
  .rd 111000 16, .rd 111016 16, .rd 111032 16, .rd 111048 16, .rd 111064 16, .rd 111080 16,
  .rd 111096 16, .rd 111112 16, .rd 111128 16, .rd 111144 16, .rd 111160 16, .rd 111176 16,
  .rd 111192 16, .rd 111208 16, .rd 111224 16, .rd 111240 16, .rd 111256 16, .rd 111272 16,
  .rd 111288 16, .rd 111304 16, .rd 111320 16, .rd 111336 16, .rd 111352 16, .rd 111368 16,
  .rd 111384 16, .rd 111400 16, .rd 111416 16, .rd 111432 16, .rd 111448 16, .rd 111464 16,
  .rd 111480 16, .rd 111496 16, .rd 111512 16, .rd 111528 16, .rd 111544 16, .rd 111560 16,
  .rd 111576 16, .rd 111592 16, .rd 111608 16, .rd 111624 16, .rd 111640 16, .rd 111656 16,
  .rd 111672 16, .rd 111688 16, .rd 111704 16, .rd 111720 16, .rd 111736 16, .rd 111752 16,
  .rd 111768 16, .rd 111784 16, .rd 111800 16, .rd 111816 16, .rd 111832 16, .rd 111848 16,
  .rd 111864 16, .rd 111880 16, .rd 111896 16, .rd 111912 16, .rd 111928 16, .rd 111944 16,
  .rd 111960 16, .rd 111976 16, .rd 111992 16, .rd 112008 16, .rd 112024 16, .rd 112040 16,
  .rd 112056 16, .rd 112072 16, .rd 112088 16, .rd 112104 16, .rd 112120 16, .rd 112136 16,
  .rd 112152 16, .rd 112168 16, .rd 112184 16, .rd 112200 16, .rd 112216 16, .rd 112232 16,
  .rd 112248 16, .rd 112264 16, .rd 112280 16, .rd 112296 16, .rd 112312 16, .rd 112328 16,
  .rd 112344 16, .rd 112360 16, .rd 112376 16, .rd 112392 16, .rd 112408 16, .rd 112424 16,
  .rd 112440 16, .rd 112456 16, .rd 112472 16, .rd 112488 16, .rd 112504 16, .rd 112520 16,
  .rd 112536 16, .rd 112552 16, .rd 112568 16, .rd 112584 16, .rd 112600 16, .rd 112616 16,
  .rd 112632 16, .rd 112648 16, .rd 112664 16, .rd 112680 16, .rd 112696 16, .rd 112712 16,
  .rd 112728 16, .rd 112744 16, .rd 112760 16, .rd 112776 16, .rd 112792 16, .rd 112808 16,
  .rd 112824 16, .rd 112840 16, .rd 112856 16, .rd 112872 16, .rd 112888 16, .rd 112904 16,
  .rd 112920 16, .rd 112936 16, .rd 112952 16, .rd 112968 16, .rd 112984 16, .rd 113000 16,
  .rd 113016 16, .rd 113032 16, .rd 113048 16, .rd 113064 16, .rd 113080 16, .rd 113096 16,
  .rd 113112 16, .rd 113128 16, .rd 113144 16, .rd 113160 16, .rd 113176 16, .rd 113192 16,
  .rd 113208 16, .rd 113224 16, .rd 113240 16, .rd 113256 16, .rd 113272 16, .rd 113288 16,
  .rd 113304 16, .rd 113320 16, .rd 113336 16, .rd 113352 16, .rd 113368 16, .rd 113384 16,
  .rd 113400 16, .rd 113416 16, .rd 113432 16, .rd 113448 16, .rd 113464 16, .rd 113480 16,
  .rd 113496 16, .rd 113512 16, .rd 113528 16, .rd 113544 16, .rd 113560 16, .rd 113576 16,
  .rd 113592 16, .rd 113608 16, .rd 113624 16, .rd 113640 16, .rd 113656 16, .rd 113672 16,
  .rd 113688 16, .rd 113704 16, .rd 113720 16, .rd 113736 16, .rd 113752 16, .rd 113768 16,
  .rd 113784 16, .rd 113800 16, .rd 113816 16, .rd 113832 16, .rd 113848 16, .rd 113864 16,
  .rd 113880 16, .rd 113896 16, .rd 113912 16, .rd 113928 16, .rd 113944 16, .rd 113960 16,
  .rd 113976 16, .rd 113992 16, .rd 114008 16, .rd 114024 16, .rd 114040 16, .rd 114056 16,
  .rd 114072 16, .rd 114088 16, .rd 114104 16, .rd 114120 16, .rd 114136 16, .rd 114152 16,
  .rd 114168 16, .rd 114184 16, .rd 114200 16, .rd 114216 16, .rd 114232 16, .rd 114248 16,
  .rd 114264 16, .rd 114280 16, .rd 114296 16, .rd 114312 16, .rd 114328 16, .rd 114344 16,
  .rd 114360 16, .rd 114376 16, .rd 114392 16, .rd 114408 16, .rd 114424 16, .rd 114440 16,
  .rd 114456 16, .rd 114472 16, .rd 114488 16, .rd 114504 16, .rd 114520 16, .rd 114536 16,
  .rd 114552 16, .rd 114568 16, .rd 114584 16, .rd 114600 16, .rd 114616 16, .rd 114632 16,
  .rd 114648 16, .rd 114664 16, .rd 114680 16, .rd 114696 16, .rd 114712 16, .rd 114728 16,
  .rd 114744 16, .rd 114760 16, .rd 114776 16, .rd 114792 16, .rd 114808 16, .rd 114824 16,
  .rd 114840 16, .rd 114856 16, .rd 114872 16, .rd 114888 16, .rd 114904 16, .rd 114920 16,
  .rd 114936 16, .rd 114952 16, .rd 114968 16, .rd 114984 16, .rd 115000 16, .rd 115016 16,
  .rd 115032 16, .rd 115048 16, .rd 115064 16, .smp 978, .rd 115080 8, .smp 979,
  .smp 980, .smp 981, .smp 982, .opn, .rd 132560 16, .rd 132576 16,
  .rd 132592 8, .smp 983, .rd 132600 16, .rd 132616 16, .rd 132632 8, .smp 984,
  .rd 132640 16, .rd 132656 16, .rd 132672 8, .smp 985, .rd 132680 16, .rd 132696 16,
  .rd 132712 8, .smp 986, .rd 132720 16, .rd 132736 16, .rd 132752 8, .smp 987,
  .rd 132760 16, .rd 132776 16, .rd 132792 8, .smp 988, .rd 132800 16, .rd 132816 16,
  .rd 132832 8, .smp 989, .rd 132840 16, .rd 132856 16, .rd 132872 8, .smp 990,
  .rd 132880 16, .rd 132896 16, .rd 132912 8, .smp 991
]

/-- **The literal is the H(0) sources from `NDH` on** (through the memos). -/
theorem fillSourcesH_eq : srcsDH.drop NDH = fillSourcesH := by
  unfold srcsDH
  rw [opsOfH_P17H, sched6H_P17H_eq]
  decide +kernel

/-- **The H(0) fill's copies** (`fillTabAt` at `NDH`, `srcsDH`). -/
def fillTabH : List (Bool × ℕ × ℕ) := fillTabAt NDH srcsDH

/-- **The H(0) fill's copies, relocated to the dense front** at `layoutH` (`layeredFillTab` at H(0)). -/
def layeredFillTabH : List (Bool × ℕ × ℕ) := fillTabH.map (relocAt layoutH)

/-- **The H(0) fill** (`layeredFill` at H(0)): the relocated copies in order. -/
def layeredFillH : XIR := cpsIR layeredFillTabH

/-- **The front's cells at H(0)** (`FrontSegAt` at `NDH`). -/
abbrev FrontSegH : Mem → List Ev → Prop := FrontSegAt NDH

/-- A request's H(0) source check (`reqOK` at H(0)): a draw inside the H(0) chain, or a word-aligned 16-byte read
inside an H(0) raw proof. -/
def reqOKH (r : ℕ × ℕ) : Bool := srcOKAt layoutH.rawBytes (nChAt sched6H P17H) (srcsDH.getD r.1 default)

theorem reqs_geH : (reqsAt NDH).all (fun r => decide (NDH ≤ r.1)) = true := by decide +kernel

theorem fillTabH_memo :
    fillTabH = (reqsAt NDH).flatMap (fun r => cpOf (fillSourcesH.getD (r.1 - NDH) default) r.2) := by
  unfold fillTabH fillTabAt
  rw [flatMap_getD_drop srcsDH default NDH cpOf _ reqs_geH, fillSourcesH_eq]

theorem fillTab_factsH : fillTabH.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTabH.map fun e ↦ e.2.2) = true ∧ (reqsAt NDH).all reqOKH = true ∧ fillTabH.length = 1102 ∧
    0 < opsG.length ∧ opsG.length ≤ (opsOf P17H.levs (sched6H P17H)).length := by
  have hr : (reqsAt NDH).all reqOKH = (reqsAt NDH).all
      (fun r => srcOKAt layoutH.rawBytes (nChAt sched6H P17H) (fillSourcesH.getD (r.1 - NDH) default)) := by
    change (reqsAt NDH).all (fun r => srcOKAt layoutH.rawBytes (nChAt sched6H P17H) (srcsDH.getD r.1 default)) = _
    rw [all_getD_drop srcsDH default NDH _ _ reqs_geH, fillSourcesH_eq]
  rw [fillTabH_memo, hr, nChAt_H, opsOfH_P17H]
  decide +kernel

/-- **The H(0) fill's static facts** (`fill_ok` at H(0)). -/
theorem fill_okH : fillTabH.all (cpOK 33554432 67108864) = true ∧ (fillTabH.map fun e ↦ e.2.2).Nodup ∧
    (reqsAt NDH).all reqOKH = true ∧ srcsDH.length = (opsOf P17H.levs (sched6H P17H)).length ∧
    0 < opsG.length ∧ opsG.length ≤ (opsOf P17H.levs (sched6H P17H)).length ∧ fillTabH.length = 1102 := by
  obtain ⟨a, b, c, d, e, f⟩ := fillTab_factsH
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

end FillH

/-! ## The H(0) fill on the history -/

section FillHist

open Lvm6.Whir
open LeanVM.Parameters (E E2 e2OfE)
open ShortFrontAligned (denseBase)

/-- An event satisfies its source (`ev_at` for any source relation). -/
theorem ev_atR {R : Src → Ev → Prop} {srcs : List Src} {h : List Ev} (hf : List.Forall₂ R srcs h)
    {n : ℕ} {e : Ev} (he : h[n]? = some e) : R (srcs.getD n default) e := by
  obtain ⟨a, ha, hR⟩ := forall₂_getElem? hf n e he
  rw [List.getD_eq_getElem?_getD, ha, Option.getD_some]
  exact hR

/-- **The H(0) opening starts at `NDH`** (`n0_eq` at H(0)). -/
theorem n0_eqH {S : Scheme} {π : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (EvSrcAt sched6H P17H π L S) srcsDH h)
    {cl : StackClaim6} {N₀ : ℕ} {b : Bool} (hN : (whirP cl).after (h.drop N₀) = some (.ret b)) : N₀ = NDH := by
  have h1 := after_length _ (whirP_follows_opsD cl) hN
  have h2 := hf.length_eq
  obtain ⟨-, -, -, h3, h4, h5, -⟩ := fill_okH
  rw [List.length_drop] at h1
  rw [NDH_eq]
  rw [Lvm6.X.opsD_eq] at h1
  omega

section Values

variable {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}

/-- A request's cell after the H(0) fill, from a draw: the challenge's `E2` lanes (`req_smp` at H(0)). -/
theorem req_smpH (hf : List.Forall₂ (EvSrcAt sched6H P17H π L S) srcsDH h)
    (hfill : ∀ e ∈ fillTabH, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p < nChAt sched6H P17H, ∀ a, fmAns (fsQAt sched6H P17H π) zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : ℕ} (hr : (n, dst) ∈ reqsAt NDH) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    Lvm6.X.rdE2 M dst = e2OfE cc := by
  have hev := ev_atR hf he
  have hok := List.all_eq_true.1 fill_okH.2.2.1 _ hr
  unfold reqOKH at hok
  have hmem : ∀ e ∈ cpOf (srcsDH.getD n default) dst, e ∈ fillTabH := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsDH.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [srcOKAt, decide_eq_true_eq] at hok
    have w0 := hfill _ (hmem (true, ansB + 4 * p, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, if_true] at w0 w1
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [w0, w1]
    have c0 := hch p hok a ha 0 (by norm_num)
    have c1 := hch p hok a ha 1 (by norm_num)
    rw [Nat.add_zero] at c0
    rw [c0, c1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl
  | rd off w => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

/-- A request's cell after the H(0) fill, from a read: the scalar's `E2` lanes (`req_rd` at H(0)). -/
theorem req_rdH (hI : I = (extractorInput c π L).toArray) (hS : S.decE = Lvm.FS.eOfBytes)
    (hs : π.size = layoutH.rawBytes) (hf : List.Forall₂ (EvSrcAt sched6H P17H π L S) srcsDH h)
    (hfill : ∀ e ∈ fillTabH, rd M e.2.2 = cpV I Mf e)
    {n dst : ℕ} (hr : (n, dst) ∈ reqsAt NDH) {x : E} (he : h[n]? = some (Ev.read x)) :
    Lvm6.X.rdE2 M dst = e2OfE x := by
  have hev := ev_atR hf he
  have hok := List.all_eq_true.1 fill_okH.2.2.1 _ hr
  unfold reqOKH at hok
  have hmem : ∀ e ∈ cpOf (srcsDH.getD n default) dst, e ∈ fillTabH := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  have hz : layoutH.rawBytes = 132920 := rfl
  rw [hz] at hs hok
  revert hev hok hmem
  cases srcsDH.getD n default with
  | rd off w =>
    intro hev hok hmem
    simp only [srcOKAt, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨rfl, ho8⟩, hoz⟩ := hok
    have hx : x = Lvm.FS.eOfBytes ((π.data.toList.drop off).take 16) := by rw [← hS]; exact hev
    subst hx
    have w0 := hfill _ (hmem (false, 5 + off / 8, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (false, 5 + off / 8 + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, Bool.false_eq_true, if_false] at w0 w1
    have hpl : (packBytes π.data.toList).length = (π.size + 7) / 8 := by
      rw [packBytes_length, ← WitnessSending.size_eq_length]
    have t0 : I.getD (5 + off / 8) 0 = (packBytes π.data.toList).getD (off / 8) 0 := by
      rw [hI, getD_toArray, tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0]
    have t1 : I.getD (5 + off / 8 + 1) 0 = (packBytes π.data.toList).getD (off / 8 + 1) 0 := by
      rw [hI, getD_toArray, show 5 + off / 8 + 1 = 5 + (off / 8 + 1) by omega,
        tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0]
    have k0 : Lvm.FS.kOfBytes ((π.data.toList.drop off).take 16) = Lvm.FS.kOfBytes (π.data.toList.drop off) := by
      rw [kOfBytes_decLE, kOfBytes_decLE, List.take_take]; rfl
    have k1 : Lvm.FS.kOfBytes (((π.data.toList.drop off).take 16).drop 8) =
        Lvm.FS.kOfBytes (π.data.toList.drop (off + 8)) := by
      rw [kOfBytes_decLE, kOfBytes_decLE]
      congr 1
      simp [List.drop_take, List.take_take, List.drop_drop]
    unfold Lvm6.X.rdE2 rdK e2OfE
    rw [w0, w1, t0, t1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega), eOfBytes_limb0, eOfBytes_limb1,
      k0, k1, show 8 * (off / 8) = off by omega, show 8 * (off / 8 + 1) = off + 8 by omega]
  | smp p => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

end Values

end FillHist

/-! ## The relocated H(0) fill -/

section Reloc

open ShortFrontAligned (denseBase)

/-- A copy reads a word inside the H(0) front (`fillWordOk` at `layoutH`). -/
def fillWordOkH (e : Bool × Nat × Nat) : Bool :=
  e.1 || (decide (5 ≤ e.2.1) && decide (allowedAt layoutH (8 * (e.2.1 - 5), 8)))

/-- A 16-byte read's two words lie in the H(0) front (`sourceKept` at `layoutH`). -/
def sourceKeptH : Src → Bool
  | .rd off 16 => decide (allowedAt layoutH (8 * (off / 8), 8) ∧ allowedAt layoutH (8 * (off / 8 + 1), 8))
  | _ => true

theorem fillSources_checkedH : fillSourcesH.all sourceKeptH = true := by decide +kernel

attribute [local irreducible] fillSourcesH srcsDH

theorem fillWords_checkedH : fillTabH.all fillWordOkH = true := by
  rw [fillTabH_memo, List.all_eq_true]
  intro entry h
  obtain ⟨r, hr, belongs⟩ := List.mem_flatMap.mp h
  have check := List.all_eq_true.mp fill_okH.2.2.1 r hr
  have above := of_decide_eq_true (List.all_eq_true.mp reqs_geH r hr)
  unfold reqOKH at check
  rw [getD_eq_getD_drop _ _ above, fillSourcesH_eq] at check
  have kept : sourceKeptH (fillSourcesH.getD (r.1 - NDH) default) = true := by
    by_cases h : r.1 - NDH < fillSourcesH.length
    · apply List.all_eq_true.mp fillSources_checkedH
      rw [List.getD_eq_getElem _ _ h]
      exact List.getElem_mem h
    · rw [List.getD_eq_default _ _ (by omega)]
      decide
  generalize fillSourcesH.getD (r.1 - NDH) default = src at check belongs kept
  cases src with
  | cap | opn => simp [cpOf] at belongs
  | smp p =>
    simp only [cpOf, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with rfl | rfl <;> rfl
  | rd off width =>
    simp only [srcOKAt, Bool.and_eq_true, decide_eq_true_eq] at check
    have widthEq := check.1.1
    subst width
    simp only [sourceKeptH, decide_eq_true_eq] at kept
    simp only [cpOf, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with rfl | rfl
    · simp [fillWordOkH, kept.1]
    · simp [fillWordOkH, show 5 + off / 8 + 1 - 5 = off / 8 + 1 by omega, kept.2]
      omega

/-- A readable message ends inside the last region (`RegsOk`). -/
theorem allowedAt_le (y : Layout) (hy : RegsOk (regsOf y) y.frontBytes) {m : Nat × Nat}
    (kept : allowedAt y m) (nonzero : m.2 ≠ 0) : m.1 + m.2 ≤ (regsOf y).e3 := by
  unfold allowedAt at kept
  generalize regsOf y = r at *
  generalize y.frontBytes = fb at *
  obtain ⟨e0, s1, e1, d1, s2, e2, d2, s3, e3, d3⟩ := r
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := hy
  dsimp only at *
  obtain ⟨-, -, ranges⟩ := kept.resolve_left nonzero
  rcases ranges with h | h | h | h <;> omega

theorem layeredFill_checkedH : layeredFillTabH.all (cpOK 33554432 67108864) = true := by
  rw [layeredFillTabH, List.all_eq_true]
  intro e he
  obtain ⟨⟨b, src, dst⟩, mem, rfl⟩ := List.mem_map.mp he
  have h := List.all_eq_true.mp fill_okH.1 _ mem
  cases b
  · have hit := List.all_eq_true.mp fillWords_checkedH _ mem
    simp only [fillWordOkH, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hit
    obtain ⟨_, k⟩ := hit
    obtain ⟨_, bound, _⟩ := wordAt_local layoutH regsOk_H k (by decide : (8:Nat) ≠ 0) (j := 0) (by norm_num)
    have hfb : layoutH.frontBytes / 8 = 8431 := rfl
    rw [hfb] at bound
    change localOffAt layoutH (8 * (src - 5)) / 8 + 0 < 8431 at bound
    simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [relocAt, Bool.false_eq_true, if_false, cpOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_true,
      Bool.false_or, denseBase, regs] at *
    obtain ⟨⟨⟨⟨⟨_, low⟩, high⟩, _⟩, _⟩, _⟩ := h
    repeat' apply And.intro
    all_goals first | omega | simp
  · exact h

theorem relocAt_dst (y : Layout) (e : Bool × Nat × Nat) : (relocAt y e).2.2 = e.2.2 := by
  unfold relocAt
  split <;> rfl

theorem layeredFillDestsH : (layeredFillTabH.map fun e => e.2.2) = fillTabH.map fun e => e.2.2 := by
  rw [layeredFillTabH, List.map_map]
  exact List.map_congr_left fun e _ => relocAt_dst layoutH e

/-- **The relocated H(0) fill's static facts**: every copy is in range, the destinations are distinct. -/
theorem layeredFill_okH : layeredFillTabH.all (cpOK 33554432 67108864) = true ∧
    (layeredFillTabH.map fun e => e.2.2).Nodup := by
  rw [layeredFillDestsH]
  exact ⟨layeredFill_checkedH, fill_okH.2.1⟩

/-- **A relocated copy reads the raw proof's word** from the dense front (`layeredFill_word` at H(0)). -/
theorem layeredFill_wordH (c : Digest) (p raw : Proof) (L : Log) (s : St) (hs : raw.size = layoutH.rawBytes)
    (dense : ∀ j < layoutH.frontBytes / 8,
      rd s.M (denseBase + j) = (packBytes raw.data.toList).getD (wordAt layoutH j) 0)
    (e : Bool × Nat × Nat) (he : e ∈ fillTabH) :
    cpV (extractorInput c p L).toArray s.M (relocAt layoutH e) = cpV (extractorInput c raw L).toArray s.M e := by
  rcases e with ⟨b, src, dst⟩
  cases b
  · have h := List.all_eq_true.mp fillWords_checkedH _ he
    simp only [fillWordOkH, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨before, fit⟩ := h
    let j := localOffAt layoutH (8 * (src - 5)) / 8
    have ⟨_, bound, addr⟩ := wordAt_local layoutH regsOk_H fit (by decide : (8:Nat) ≠ 0) (j := 0) (by norm_num)
    have offset : wordAt layoutH j = src - 5 := by simpa [j] using addr
    have range : j < layoutH.frontBytes / 8 := by simpa [j] using bound
    have below : src - 5 < (raw.size + 7) / 8 := by
      have hle := allowedAt_le layoutH regsOk_H fit (by norm_num)
      have e3 : (regsOf layoutH).e3 = 132920 := rfl
      rw [e3] at hle
      rw [hs, show layoutH.rawBytes = 132920 from rfl]
      simp only at hle
      omega
    change rd s.M (denseBase + j) = (extractorInput c raw L).toArray.getD src 0
    rw [dense j range, offset, show src = 5 + (src - 5) by omega, getD_toArray,
      tape_getD_proof c raw L below, ← List.getD_eq_getElem _ 0, Nat.add_sub_cancel_left]
  · rfl

end Reloc

/-! ## `fillFromReady` at H(0) -/

section Ready

open Lvm6.Whir
open ShortFrontAligned (denseBase)

attribute [local irreducible] semXIR fillTabH layeredFillTabH cpsIR fillSourcesH srcsDH

/-- **The committed rows survive the fill** at H(0) (`restoreRows` at `FrontReadyH`). -/
theorem restoreRowsH {raw : Proof} {L : Log} {h : List Ev} {A B : Mem}
    (source : FrontReadyH A raw L)
    (comm : commits h = (List.range 3).map fun i =>
      (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap6H raw i) p))
    (keep : ∀ y, regs ≤ y → 67108864 ≤ y → rd B y = rd A y) :
    RowsD B h := by
  unfold RowsD
  constructor
  · rw [comm, List.length_map, List.length_range]
  · intro i hi
    have q : (commits h).getD i default =
        (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap6H raw i) p) := by
      rw [comm, List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hi),
        List.getElem_map, List.getElem_range]
    rw [q]
    refine ⟨rfl, rfl, fun p t hz => ?_, fun p hp t ht => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa only [List.length_replicate] using hz), List.getD_replicate]
      simp [hz]
    · have high : 67108864 ≤ wB6 i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
      let a := wB6 i + occ6 i * p + t
      have hA : rdK B a = rdK A a := by
        unfold rdK
        rw [keep a (by change 256 ≤ _; unfold a; omega) (by unfold a; omega)]
      change rdK B a = _
      rw [hA, source.1 i hi p hp t ht, List.getD_append_right _ _ _ _ (by simp only [List.length_replicate]; omega),
        List.length_replicate, Nat.add_sub_cancel_left]
      rfl

/-- **The H(0) fill's facts on the history** (`fillFacts` at H(0)): the rows, the front's cells, the opening's
start. -/
theorem fillFactsH {Φ : Phases} (hF : PhasesFollowH Φ P17H) (hW : ∀ cl, QLen tPD (Φ.whir P17H cl))
    {vk c : Digest} {raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfAt sched6H (prog6 Φ) P17H vk).Ex (fun _ x h => (x, h)) c raw L = some (x, h))
    (hs : raw.size = layoutH.rawBytes) (A B : Mem) (ready : FrontReadyH A raw L)
    (keep : ∀ y, regs ≤ y → 67108864 ≤ y → rd B y = rd A y)
    (copy : ∀ e ∈ fillTabH, rd B e.2.2 = cpV (extractorInput c raw L).toArray A e) :
    RowsD B h ∧ FrontSegH B h ∧
    ∀ (cl : StackClaim6) (n : Nat) (b : Bool), (whirP cl).after (h.drop n) = some (.ret b) → n = NDH := by
  obtain ⟨_, comm, hist⟩ := front6_histH hF hW hE
  refine ⟨restoreRowsH ready comm keep, ?_, ?_⟩
  · apply frontSegAt_of
    · intro n dst hr cc he
      exact req_smpH (I := (extractorInput c raw L).toArray) (Mf := A) (M := B) hist copy ready.2.1 hr he
    · intro n dst hr cc he
      exact req_rdH (I := (extractorInput c raw L).toArray) (Mf := A) (M := B) rfl rfl hs hist copy hr he
  · intro cl n b ex
    exact n0_eqH hist ex

theorem notin_dstsH {y : ℕ} (hy : y < 33554432 ∨ 67108864 ≤ y) : y ∉ fillTabH.map fun e ↦ e.2.2 := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have := List.all_eq_true.1 fill_okH.1 e he
  simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

/-- `fillFromReadyH` over any table `tab` with the relocated table's facts (`fillFromReadyWith` at H(0)). -/
theorem fillFromReadyWithH {Φ : Phases} (hF : PhasesFollowH Φ P17H) (hW : ∀ cl, QLen tPD (Φ.whir P17H cl))
    {vk c : Digest} {π raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfAt sched6H (prog6 Φ) P17H vk).Ex (fun _ x h => (x, h)) c raw L = some (x, h))
    (hs : raw.size = layoutH.rawBytes) (front : St) (m1 : Inv front.M) (m2 : front.o = #[])
    (tab : List (Bool × Nat × Nat)) (tabOk : tab.all (cpOK 33554432 67108864) = true)
    (uniq : (tab.map fun e => e.2.2).Nodup)
    (destinations : tab.map (fun e => e.2.2) = fillTabH.map (fun e => e.2.2))
    (maps : ∀ e ∈ fillTabH, relocAt layoutH e ∈ tab)
    (ready : FrontReadyH front.M raw L) (hsz : 67108864 ≤ front.M.size) :
    let final := semXIR (extractorInput c π L).toArray (cpsIR tab) front
    Inv final.M ∧ final.o = #[] ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) → rd final.M y = rd front.M y) ∧
    RowsD final.M h ∧ FrontSegH final.M h ∧
    ∀ (cl : StackClaim6) (n : Nat) (b : Bool), (whirP cl).after (h.drop n) = some (.ret b) → n = NDH := by
  dsimp only
  obtain ⟨reads, keep, inv, same, _⟩ := cpsIR_sem (extractorInput c π L).toArray 33554432 67108864
    tab front m1 hsz tabOk uniq
  let final := semXIR (extractorInput c π L).toArray (cpsIR tab) front
  have unaffected : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) → rd final.M y = rd front.M y :=
    fun y hy out => keep y hy (by rw [destinations]; exact notin_dstsH out)
  have copy : ∀ e ∈ fillTabH, rd final.M e.2.2 = cpV (extractorInput c raw L).toArray front.M e := by
    intro e he
    have hRead := reads _ (maps e he)
    rw [relocAt_dst] at hRead
    exact hRead.trans (layeredFill_wordH c π raw L front hs ready.2.2 e he)
  exact ⟨inv, same.trans m2, unaffected,
    fillFactsH hF hW hE hs front.M final.M ready (fun y hy high => unaffected y hy (Or.inr high)) copy⟩

/-- **The H(0) fill from a ready front** (`fillFromReady` at H(0)): from `FrontReadyH` on the H(0) raw proof
`raw` (of `layoutH.rawBytes` bytes) whose H(0) replay returns `(x, h)`, the state after `layeredFillH` on the
tape of `π` has `Inv`, no output, the heap outside `[2^25, 2^26)` as the front left it, the committed rows
(`RowsD`), the front's cells (`FrontSegH`), and the opening starts at `NDH`. -/
theorem fillFromReadyH {Φ : Phases} (hF : PhasesFollowH Φ P17H) (hW : ∀ cl, QLen tPD (Φ.whir P17H cl))
    {vk c : Digest} {π raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfAt sched6H (prog6 Φ) P17H vk).Ex (fun _ x h => (x, h)) c raw L = some (x, h))
    (hs : raw.size = layoutH.rawBytes) (front : St) (m1 : Inv front.M) (m2 : front.o = #[])
    (ready : FrontReadyH front.M raw L) (hsz : 67108864 ≤ front.M.size) :
    let final := semXIR (extractorInput c π L).toArray layeredFillH front
    Inv final.M ∧ final.o = #[] ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) → rd final.M y = rd front.M y) ∧
    RowsD final.M h ∧ FrontSegH final.M h ∧
    ∀ (cl : StackClaim6) (n : Nat) (b : Bool), (whirP cl).after (h.drop n) = some (.ret b) → n = NDH := by
  have hfill : layeredFillH = cpsIR layeredFillTabH := rfl
  rw [hfill]
  exact fillFromReadyWithH hF hW (π := π) hE hs front m1 m2 layeredFillTabH layeredFill_okH.1 layeredFill_okH.2
    layeredFillDestsH (fun e he => by unfold layeredFillTabH; exact List.mem_map.mpr ⟨e, he, rfl⟩) ready hsz

end Ready

end Multiproof.SmallCaps
