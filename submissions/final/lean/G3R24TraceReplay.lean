import G3R24ChainProof
import G3RBudget
import Lvm6XFront6Run
import Lvm6LenP18

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

namespace Lvm6.X.ScheduleChain

open RecursionFast Lvm Lvm.X Lvm.FS
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open V.T24 (P17T24 shV24 sched6T24)

def nchOfV (sh : V.VShape) : ℕ := (msgsOfV sh).length + 1

def EvSrc (S : Scheme) (sh : V.VShape) (π : Proof) (L : Log) : Src → Ev → Prop
  | .rd off w, .read x => x = S.decE ((π.data.toList.drop off).take w)
  | .smp p, .sample c => ∃ a, fmAns (fsQuery sh π) zeroDL L p = some a ∧ c = Lvm.FS.chalOf a
  | .cap, .commit _ _ _ => True
  | .opn, .query _ => True
  | _, _ => False

def ChainHist (sh : V.VShape) (π : Proof) (L : Log) (H : List Ev) : Prop :=
  ∀ j (hj : j < (samples H).length), ∃ a, fmAns (fsQuery sh π) zeroDL L (j + 2) = some a ∧
    (samples H)[j] = Lvm.FS.chalOf a ∧ j + 2 < nchOfV sh

theorem trun_frontOfV (S : Scheme) (hc : ∀ a, S.chal a = Lvm.FS.chalOf a) (sh : V.VShape) (π : Proof) (L : Log)
    (t : ℕ → ℕ) :
    ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List ℕ) (P o b : ℕ) (st : Digest) (buf : List UInt8)
      (caps : List CapI) (body : List UInt8) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (nReads h + k) = ws.getD k 8) →
    ScheduleChain.RS sh π L P o b st buf body h → P ≤ (msgsOfV sh).length →
    (msgsOfV sh).drop P = msgsOp S.capOf S.occ t (caps.map shp) ws o b os →
    contigOp S.capOf (caps.map shp) ws b os = true →
    S.trun L p st buf caps body h = some (true, h') →
    ChainHist sh π L h' ∧
      commits h' = commits h ++ (capsOp S.capOf S.occ t (caps.map shp) ws o os).map (capEnt S L π) ∧
      ∃ evs, h' = h ++ evs ∧ List.Forall₂ (EvSrc S sh π L) (srcsOp S.capOf S.occ t (caps.map shp) ws o P os) evs := by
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
    exact ⟨a, ha1, ha2, by simp only [nchOfV]; omega⟩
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
        rw [Len.getD_tail, ← hw (j + 1), nReads_read, Nat.add_assoc, Nat.add_comm 1 j]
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
      obtain ⟨hm1, hm2⟩ := ScheduleChain.msgs_cons hm
      have hPl : P < (msgsOfV sh).length := by
        by_contra hc'
        rw [List.drop_eq_nil_of_le (by omega)] at hm
        exact List.cons_ne_nil _ _ hm.symm
      have hfm : fmAns (fsQuery sh π) zeroDL L (P + 1) = some e.2 := by
        simp only [fmAns, hR.fm, Option.bind_some]
        rw [fsQuery_msg hm1, ← hR.buf, hf]; rfl
      have hR' : ScheduleChain.RS sh π L (P + 1) o 0 e.2 [] body (h ++ [Ev.sample (S.chal e.2)]) := by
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
        intro j; rw [nReads_sample]; exact hw j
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
        intro j; rw [nReads_commit]; exact hw j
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
      have hR' : ScheduleChain.RS sh π L P (o + ps.length * (S.lb ci + 32 * (ci.ht - ci.lv))) 0 st buf rest
          (h ++ [Ev.query rows]) :=
        ⟨by rw [hrest, hR.body, List.drop_drop], by rw [hbuf]; simp, Nat.zero_le _, hR.fm,
          by rw [samples_query]; exact hR.len, by rw [samples_query]; exact hR.hist⟩
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.query rows]) + j) = ws.getD j 8 := by
        intro j; rw [nReads_query]; exact hw j
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih rows os ws P _ 0 st buf caps rest _ h' (h2 rows) (hq2 rows) hw' hR'
        hP (by rw [hm, msgsOp, hn]) hct hT'
      rw [← hn] at e4
      refine ⟨e1, ?_, Ev.query rows :: evs, by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc]
      simp [commits, capsOp, hn]

abbrev ops24 := opsOf P17T24.levs (sched6T24 P17T24)
abbrev widths24 := V.widths (sched6T24 P17T24)

theorem drawCounts24 : (P17T24.levs.map V.Lev.t) = P17.levs.map V.Lev.t := by
  decide +kernel

theorem tPD24 (i : ℕ) : (P17T24.levs.getD i default).t = tPD i := by
  unfold tPD
  have ht := congrArg (fun a : List ℕ => a.getD i (default : V.Lev).t) drawCounts24
  simpa only [List.getD_map] using ht

def srcs24 : List Src :=
  srcsOp (V.capOfL P17T24.levs) (V.occL P17T24.levs) tPD [] widths24 (V.hdrLen shV24) 1 ops24

def caps24 : List (ℕ × ℕ × ℕ) :=
  capsOp (V.capOfL P17T24.levs) (V.occL P17T24.levs) tPD [] widths24 (V.hdrLen shV24) ops24

open V.T24N

/-- The same transcript traversal checks the messages, body length and cap offsets. -/
theorem checkedReplay24 :
    ((msgsOfV shV24).drop 1 =
      msgsOp (V.capOfL P17T24.levs) (V.occL P17T24.levs) tPD [] widths24 (V.hdrLen shV24) 0 ops24 ∧
    contigOp (V.capOfL P17T24.levs) [] widths24 0 ops24 = true) ∧
    opB (V.capOfL P17T24.levs) (V.occL P17T24.levs) tPD [] widths24 ops24 = 243648 ∧
    nch24 = 1362 ∧
    caps24 = [(20,64,824), (18,32,87088), (18,32,155040), (15,32,193312), (12,32,213664)] := by
  decide +kernel

theorem frontStatic24 :
    (msgsOfV shV24).drop 1 =
      msgsOp (V.capOfL P17T24.levs) (V.occL P17T24.levs) tPD [] widths24 (V.hdrLen shV24) 0 ops24 ∧
    contigOp (V.capOfL P17T24.levs) [] widths24 0 ops24 = true := by
  exact checkedReplay24.1

theorem qlen_program24 (inst : V.T24.Inst24) (vk : Digest) (x : List UInt8) :
    QLen tPD ((scheme24 inst vk).P x) := by
  have hn : noOpnB (opsOf P17T24.levs P17T24.commitPart) = true ∧
      noOpnB (opsOf P17T24.levs (V.T24.treePartT24 P17T24)) = true ∧
      noOpnB (opsOf P17T24.levs P17T24.spongePart) = true ∧
      noOpnB (opsOf P17T24.levs (P17T24.subT.typed ++ P17T24.subT.bus)) = true ∧
      noOpnB (opsOf P17T24.levs P17T24.ringPart) = true := by decide +kernel
  have ht : R9T24.treeItems24 (P17T24.logN + 1) = V.T24.treePartT24 P17T24 := by decide +kernel
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  change QLen tPD (prog6 (phases24 inst) P17T24 vk x)
  unfold prog6 rest6 batchJ
  exact QLen.bind' (qlen_of_follows (commit6_follows _) (noOpn_of _ n1)) fun _ ↦
    QLen.bind' (qlen_of_follows (V.T24.treeProgS24_follows _ _ ht) (noOpn_of _ n2)) fun _ ↦
    QLen.bind' (qlen_of_follows (spongePhase24_follows P17T24) (noOpn_of _ n3)) fun _ ↦
    QLen.bind' (qlen_of_follows (typedPhase24_follows P17T24 rfl (inst (hdrView P17T24 x)).1
      (inst (hdrView P17T24 x)).2.1 (inst (hdrView P17T24 x)).2.2) (noOpn_of _ n4)) fun _ ↦
    QLen.bind' (QLen.bind' (qlen_of_follows (follows_require _) (noOpn_of [] rfl)) fun _ ↦
      qlen_of_follows (ringPhase24_follows _ _ _) (noOpn_of _ n5)) fun _ ↦ Whir.qlen_whirP _

/-- Source offsets, first-match answers and cap records for the actual composed T24 verifier. -/
theorem frontHist24 (inst : V.T24.Inst24) (vk : Digest) (π : Proof) (L : Log)
    (x : List UInt8) (a₁ : Digest) (h : List Ev)
    (hfm : fmAns (fsQ24 π) zeroDL L 1 = some a₁)
    (hT : (scheme24 inst vk).trun L ((scheme24 inst vk).P x) a₁ [] []
      (π.data.toList.drop (V.hdrLen shV24)) [] = some (true, h)) :
    ChainHist shV24 π L h ∧
      commits h = caps24.map (capEnt (scheme24 inst vk) L π) ∧
      List.Forall₂ (EvSrc (scheme24 inst vk) shV24 π L) srcs24 h := by
  let S := scheme24 inst vk
  have hR : ScheduleChain.RS shV24 π L 1 (V.hdrLen shV24) 0 a₁ [] (π.data.toList.drop (V.hdrLen shV24)) [] :=
    ⟨rfl, by simp, Nat.zero_le _, by rw [fsQuery_shV24]; exact hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  have hp : 1 ≤ (msgsOfV shV24).length := by simp [msgsOfV]
  obtain ⟨hc, hcm, evs, he, hs⟩ := trun_frontOfV S (fun _ ↦ rfl) shV24 π L tPD (S.P x)
    ops24 widths24 1 (V.hdrLen shV24) 0 a₁ [] [] _ [] h (prog6_sched24 inst vk x)
    (qlen_program24 inst vk x) (fun _ ↦ by rw [nReads_nil, Nat.zero_add]; rfl) hR hp frontStatic24.1 frontStatic24.2 hT
  exact ⟨hc, hcm, he.symm ▸ hs⟩

#print axioms frontHist24

theorem replayBodySize24 :
    opB (V.capOfL P17T24.levs) (V.occL P17T24.levs) tPD [] widths24 ops24 = 243648 := by
  exact checkedReplay24.2.1

/-- The T24 verifier replay consumes exactly the T24 proof length, including its header. -/
theorem replaySize24 (inst : V.T24.Inst24) (vk : Digest) (π : Proof) (L : Log)
    (x : List UInt8) (a₁ : Digest) (h : List Ev)
    (hT : (scheme24 inst vk).trun L ((scheme24 inst vk).P x) a₁ [] []
      (π.data.toList.drop (V.hdrLen shV24)) [] = some (true, h)) : π.size = P17T24.piLen := by
  let S := scheme24 inst vk
  have hl := Len.trun_len S L tPD (S.P x) ops24 widths24 a₁ [] [] _ [] h
    (prog6_sched24 inst vk x) (qlen_program24 inst vk x)
    (fun _ ↦ by rw [nReads_nil, Nat.zero_add]; rfl) hT
  have hb : (π.data.toList.drop (V.hdrLen shV24)).length = 243648 := hl.trans replayBodySize24
  rw [List.length_drop, Array.length_toList] at hb
  change π.size - 824 = 243648 at hb
  change π.size = 244472
  omega

#print axioms replaySize24

end Lvm6.X.ScheduleChain
