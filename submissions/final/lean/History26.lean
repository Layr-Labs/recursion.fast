import QueryReader26
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 12000000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters Lvm6
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (occB zpB lvB reqsB)
open Lvm6.CompactB Wide.Priced
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem logicalAnswer)
open Multiproof.TruncatedMerkle (trimDigest projectedRead projectedRow)
theorem trunT_frontB (S : Scheme) (hc : ∀ a, S.chal a = Lvm.FS.chalOf a) (π : Proof) (L : Log) (t : Nat → Nat) :
    ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List Nat) (P o b : Nat) (st : Digest) (buf : List UInt8)
      (caps : List CapI) (body : List UInt8) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (Lvm.FS.nReads h + k) = ws.getD k 8) →
    RSB π L P o b st buf body h → P ≤ msgsBwide.length →
    msgsBwide.drop P = msgsOp S.capOf S.occ t (caps.map shp) ws o b os →
    contigOp S.capOf (caps.map shp) ws b os = true →
    trunT S true L p st buf caps body h = some (true, h') →
    ChainHistB π L h' ∧
      commits h' = commits h ++ (capsOp S.capOf S.occ t (caps.map shp) ws o os).map (capEntT S L π) ∧
      ∃ evs, h' = h ++ evs ∧ List.Forall₂ (EvSrcB S π L) (srcsOp S.capOf S.occ t (caps.map shp) ws o P os) evs := by
  intro p
  induction p with
  | ret r =>
    intro os ws P o b st buf caps body h h' hF _ _ hR hP _ _ hT
    have hos : os = [] := hF; subst hos
    simp only [trunT, Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨_, rfl⟩ := hT
    refine ⟨fun j hj => ?_, by simp [capsOp], [], by simp, by simp [srcsOp]⟩
    obtain ⟨a, ha1, ha2⟩ := hR.hist j hj
    have := hR.len
    exact ⟨a, ha1, ha2, by simp only [nChBwide]; omega⟩
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT; simp [trunT] at hT
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ hF; exact hF.elim
  | read k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .rd := by simpa using h1
      subst ho
      simp only [trunT] at hT
      split at hT
      · simp at hT
      · have h0 : S.rw (Lvm.FS.nReads h) = ws.getD 0 8 := by simpa using hw 0
        rw [h0] at hT
        have hw' : ∀ j, S.rw (Lvm.FS.nReads (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))]) + j) =
            ws.tail.getD j 8 := by
          intro j; rw [Len.getD_tail, ← hw (j + 1), Lvm6.X.nReads_read, Nat.add_assoc, Nat.add_comm 1 j]
        have hR' := hR.absorb (ws.getD 0 8) (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))]) (samples_read _ _)
        obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws.tail P _ _ st _ caps _ _ h' (h2 _) (hQ _) hw' hR' hP
          (by rw [hm]; rfl) (by rw [← hct]; rfl) hT
        refine ⟨e1, ?_, Ev.read (S.decE (body.take (ws.getD 0 8))) :: evs, by rw [e3, List.append_assoc]; rfl,
          List.Forall₂.cons ?_ e4⟩
        · rw [e2, commits_snoc]; simp [commits, capsOp]
        · show _ = _; rw [hR.body]
  | sample k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .smp := by simpa using h1
      subst ho
      simp only [trunT] at hT
      split at hT
      · obtain ⟨e, hf, hT'⟩ := Option.bind_eq_some_iff.mp hT
        rw [msgsOp] at hm
        obtain ⟨hm1, hm2⟩ := msgs_consB hm
        have hPl : P < msgsBwide.length := by
          by_contra hc'; rw [List.drop_eq_nil_of_le (by omega)] at hm; exact List.cons_ne_nil _ _ hm.symm
        have hfm : fmAns (fsQB π) zeroDL L (P + 1) = some e.2 := by
          simp only [fmAns, hR.fm, Option.bind_some]; rw [fsQB_msg hm1, ← hR.buf, hf]; rfl
        have hR' : RSB π L (P + 1) o 0 e.2 [] body (h ++ [Ev.sample (S.chal e.2)]) := by
          refine ⟨hR.body, by simp, Nat.zero_le _, hfm, ?_, ?_⟩
          · rw [samples_sample, List.length_append, List.length_singleton, hR.len]
          · intro j hj
            rw [samples_sample, List.length_append, List.length_singleton] at hj
            by_cases hjl : j < (samples h).length
            · obtain ⟨a, ha1, ha2⟩ := hR.hist j hjl
              exact ⟨a, ha1, by simp only [samples_sample, List.getElem_append_left hjl, ha2]⟩
            · have hj' : j = (samples h).length := by omega
              subst hj'
              refine ⟨e.2, by rw [show (samples h).length + 2 = P + 1 by have := hR.len; omega]; exact hfm, ?_⟩
              simp [samples_sample, hc]
        have hw' : ∀ j, S.rw (Lvm.FS.nReads (h ++ [Ev.sample (S.chal e.2)]) + j) = ws.getD j 8 := by
          intro j; rw [Lvm6.X.nReads_sample]; exact hw j
        obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws (P + 1) o 0 e.2 [] caps body _ h' (h2 _) (hQ _) hw' hR'
          (by omega) hm2 (by rw [← hct]; rfl) hT'
        refine ⟨e1, ?_, Ev.sample (S.chal e.2) :: evs, by rw [e3, List.append_assoc]; rfl,
          List.Forall₂.cons ⟨e.2, hfm, hc _⟩ e4⟩
        rw [e2, commits_snoc]; simp [commits, capsOp]
      · simp at hT
  | commit ht w k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .cap ht w := by simpa using h1
      subst ho
      simp only [trunT] at hT
      split at hT
      · simp at hT
      · have hcb : S.capBytes ht w = 32 * 2 ^ S.capOf ht w := rfl
        rw [hcb] at hT
        have hR' := hR.absorb (32 * 2 ^ S.capOf ht w)
          (h ++ [Ev.commit ht w (wordOfTrunc S L (S.capI ht w body))]) (samples_commit _ _ _ _)
        have hw' : ∀ j, S.rw (Lvm.FS.nReads (h ++ [Ev.commit ht w (wordOfTrunc S L (S.capI ht w body))]) + j) =
            ws.getD j 8 := by
          intro j; rw [Lvm6.X.nReads_commit]; exact hw j
        have hs : (caps ++ [S.capI ht w body]).map shp = caps.map shp ++ [(ht, w, S.capOf ht w)] := by
          rw [List.map_append]; rfl
        obtain ⟨e1, e2, evs, e3, e4⟩ := ih os ws P _ _ st _ _ _ _ h' h2 hQ hw' hR' hP
          (by rw [hm, hs]; rfl) (by rw [← hct, hs]; rfl) hT
        rw [hs] at e4
        refine ⟨e1, ?_, Ev.commit ht w (wordOfTrunc S L (S.capI ht w body)) :: evs,
          by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
        rw [e2, commits_snoc, hs, hR.body]
        simp [commits, capsOp, capEntT]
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
      obtain ⟨hb, hct⟩ := hct; subst hb
      simp only [trunT] at hT
      cases hci : caps[i]? with
      | none => rw [hci] at hT; simp at hT
      | some ci =>
        rw [hci] at hT; simp only at hT
        obtain ⟨r, ho, hT'⟩ := Option.bind_eq_some_iff.mp hT
        rcases r with _ | ⟨rows, rest⟩
        · simp at hT'
        · have hrest := openAllT_true_rest S L ci ps body rest rows ho
          have hm' : (caps.map shp)[i]? = some (ci.ht, ci.wd, ci.lv) := by rw [List.getElem?_map, hci]; rfl
          have hn : opnB S.occ t (caps.map shp) i = ps.length * (S.lb ci + 32 * (ci.ht - ci.lv)) := by
            rw [opnB, hm', hq1]; rfl
          have hbuf : buf = [] := by rw [hR.buf]; simp
          have hR' : RSB π L P (o + ps.length * (S.lb ci + 32 * (ci.ht - ci.lv))) 0 st buf rest
              (h ++ [Ev.query rows]) :=
            ⟨by rw [hrest, hR.body, List.drop_drop], by rw [hbuf]; simp, Nat.zero_le _, hR.fm,
              by rw [samples_query]; exact hR.len, by rw [samples_query]; exact hR.hist⟩
          have hw' : ∀ j, S.rw (Lvm.FS.nReads (h ++ [Ev.query rows]) + j) = ws.getD j 8 := by
            intro j; rw [Lvm6.X.nReads_query]; exact hw j
          obtain ⟨e1, e2, evs, e3, e4⟩ := ih rows os ws P _ 0 st buf caps rest _ h' (h2 rows) (hq2 rows) hw' hR'
            hP (by rw [hm, msgsOp, hn]) hct hT'
          rw [← hn] at e4
          refine ⟨e1, ?_, Ev.query rows :: evs, by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
          rw [e2, commits_snoc]; simp [commits, capsOp, hn]

end Wide.Front
