-- Bipartite 224-bit + P17 tag-0 228-bit bridge (`mode3`, `VBip3_off`, `ExBip3_off`, `VBip3_on`,
-- `ExBip3_on`, `noMerkleFS_scheme3`, `leafShapesOK_scheme3`, `front6_hist_bip`, `front_histB_bip`,
-- `rowsBBip`, `g6_of_avail3_bip`, `notStateHit_of_notBadBip`) connecting `BipartitePotential` and
-- `BipartiteRead` to the deployed two-shape union extractor.
import BipartiteRead
import BipartiteVReplay
import Lvm6XFront6
import Lvm6XBHist
import Lvm6UnionBSnd
import Lvm6XDom

set_option autoImplicit false

namespace Lvm6.BipBridge

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert (scheme3 schemeBU isBH isB)
open scoped NNReal ENNReal

/-! ## 1. Basic `BadBip`, `trunBip`, and `openAllBip_rest` helpers -/

theorem notStateHit_of_notBadBip {L : Log} (h : ¬ BadBip L) : ¬ StateHit L := by
  rintro ⟨i, j, hij, hj, hs⟩
  refine not_inWins_of_not_badBip h hij (List.getElem?_eq_getElem (by omega))
    (List.getElem?_eq_getElem hj) ?_
  unfold stateIn at hs
  split_ifs at hs with hc
  refine ⟨hc.2, 0, hc.1, ?_⟩
  have e := (Option.some.inj hs).symm
  rw [e]
  apply Vector.ext
  intro k hk
  simp [Lvm.FS.win, Lvm.FS.dg, Lvm.FS.qb]

section TrunBip

variable (S : Scheme) (m : BipMode) (L : Log)

theorem trunBip_ret {b : Bool} {st : Digest} {buf : List UInt8} {caps : List CapI}
    {body : List UInt8} {h H : List Ev}
    (hT : trunBip S m L (.ret b) st buf caps body h = some (true, H)) : H = h := by
  simp only [trunBip, Option.some.injEq, Prod.mk.injEq] at hT
  exact hT.2.symm

theorem trunBip_fail {st : Digest} {buf : List UInt8} {caps : List CapI}
    {body : List UInt8} {h H : List Ev}
    (hT : trunBip S m L .fail st buf caps body h = some (true, H)) : False := by
  simp [trunBip] at hT

theorem trunBip_read {k : _} {st : Digest} {buf : List UInt8} {caps : List CapI}
    {body : List UInt8} {h H : List Ev}
    (hT : trunBip S m L (.read k) st buf caps body h = some (true, H)) :
    trunBip S m L (k (S.decE (body.take (S.rw (nReads h))))) st
      (buf ++ body.take (S.rw (nReads h))) caps (body.drop (S.rw (nReads h)))
      (h ++ [.read (S.decE (body.take (S.rw (nReads h))))]) = some (true, H) := by
  rw [trunBip] at hT
  split_ifs at hT with h1
  · simp at hT
  · exact hT

theorem trunBip_sample {k : _} {st : Digest} {buf : List UInt8} {caps : List CapI}
    {body : List UInt8} {h H : List Ev}
    (hT : trunBip S m L (.sample k) st buf caps body h = some (true, H)) :
    ∃ e, L.find? (fun e => e.1 = toQ (st.toList ++ buf)) = some e ∧
      trunBip S m L (k (S.chal e.2)) e.2 [] caps body (h ++ [.sample (S.chal e.2)]) = some (true, H) := by
  rw [trunBip] at hT
  split_ifs at hT with h1
  · cases hf : L.find? (fun e => e.1 = toQ (st.toList ++ buf)) with
    | none => rw [hf] at hT; simp at hT
    | some e => rw [hf, Option.bind_some] at hT; exact ⟨e, rfl, hT⟩
  · simp at hT

theorem trunBip_commit {ht w : ℕ} {k : VerifierProgram Bool} {st : Digest} {buf : List UInt8}
    {caps : List CapI} {body : List UInt8} {h H : List Ev}
    (hT : trunBip S m L (.commit ht w k) st buf caps body h = some (true, H)) :
    trunBip S m L k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w)) (h ++ [.commit ht w (wordOfBip S m L (S.capI ht w body))]) =
      some (true, H) := by
  rw [trunBip] at hT
  split_ifs at hT with h1
  · simp at hT
  · exact hT

theorem trunBip_query {i : ℕ} {ps : List ℕ} {k : _} {st : Digest} {buf : List UInt8}
    {caps : List CapI} {body : List UInt8} {h H : List Ev}
    (hT : trunBip S m L (.query i ps k) st buf caps body h = some (true, H)) :
    ∃ ci rows rest, caps[i]? = some ci ∧ (openAllBip S m ci ps body).runLog L = some (some (rows, rest)) ∧
      trunBip S m L (k rows) st buf caps rest (h ++ [.query rows]) = some (true, H) := by
  rw [trunBip] at hT
  cases hc : caps[i]? with
  | none => rw [hc] at hT; simp at hT
  | some ci =>
    rw [hc] at hT
    cases ho : (openAllBip S m ci ps body).runLog L with
    | none => simp only [ho, Option.bind_none, reduceCtorEq] at hT
    | some r =>
      rcases r with _ | ⟨rows, rest⟩
      · simp only [ho, Option.bind_some, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true,
          false_and] at hT
      · simp only [ho, Option.bind_some] at hT
        exact ⟨ci, rows, rest, rfl, ho, hT⟩

theorem climbBip_rest : ∀ (n level : ℕ) (d : Digest) (q : ℕ) (body : List UInt8) (top : Digest) (rest : List UInt8),
    (climbBip level n d q body).runLog L = some (some (top, rest)) → rest = body.drop (32 * n) := by
  intro n
  induction n with
  | zero =>
    intro level d q body top rest h
    simp only [climbBip, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | succ n ih =>
    intro level d q body top rest h
    rw [climbBip] at h
    by_cases hl : body.length < 32
    · rw [if_pos hl] at h; simp [OProg.runLog] at h
    · rw [if_neg hl, OProg.runLog] at h
      cases hf : L.find? (fun e => decide (e.1 = pathQueryBip level d (dg body) (q % 2))) with
      | none => rw [hf] at h; simp at h
      | some e =>
        rw [hf, Option.bind_some] at h
        rw [ih (level + 1) _ _ _ _ _ h, List.drop_drop]
        congr 1; ring

theorem openOneBip_rest (ci : CapI) (p : ℕ) (body rest : List UInt8) (row : List K)
    (h : (openOneBip S m ci p body).runLog L = some (some (row, rest))) :
    rest = body.drop (S.lb ci + 32 * (ci.ht - ci.lv)) := by
  cases m with
  | tag228 => exact Lvm6.X.openOne_rest S L ci p body rest row h
  | bip224 =>
    rw [openOneBip] at h
    by_cases hl : body.length < S.lb ci
    · rw [if_pos hl] at h; simp [OProg.runLog] at h
    · rw [if_neg hl, OProg.runLog] at h
      cases hf : L.find? (fun e => decide (e.1 = toQ (body.take (S.lb ci) ++ [0]))) with
      | none => rw [hf] at h; simp at h
      | some e =>
        rw [hf, Option.bind_some, OProgFacts.runLog_bind] at h
        cases hcl : (climbBip 0 (ci.ht - ci.lv) e.2 (p % 2 ^ ci.ht) (body.drop (S.lb ci))).runLog L with
        | none => rw [hcl] at h; simp at h
        | some r =>
          rw [hcl, Option.bind_some] at h
          rcases r with _ | ⟨top, rest'⟩
          · simp [OProg.runLog] at h
          · simp only [OProg.runLog] at h
            have hr := climbBip_rest L _ 0 _ _ _ _ _ hcl
            by_cases hcap : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top
            · rw [if_pos hcap] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.2, hr, List.drop_drop]
            · rw [if_neg hcap] at h
              simp at h

theorem openAllBip_rest (ci : CapI) :
    ∀ (ps : List ℕ) (body rest : List UInt8) (rows : List (List K)),
    (openAllBip S m ci ps body).runLog L = some (some (rows, rest)) →
    rest = body.drop (ps.length * (S.lb ci + 32 * (ci.ht - ci.lv))) := by
  intro ps
  induction ps with
  | nil =>
    intro body rest rows h
    simp only [openAllBip, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | cons p ps ih =>
    intro body rest rows h
    simp only [openAllBip] at h
    rw [OProgFacts.runLog_bind] at h
    cases h1 : (openOneBip S m ci p body).runLog L with
    | none => simp [h1] at h
    | some r =>
      rw [h1, Option.bind_some] at h
      rcases r with _ | ⟨row, rest₁⟩
      · simp [OProg.runLog] at h
      · simp only at h
        rw [OProgFacts.runLog_bind] at h
        cases h2 : (openAllBip S m ci ps rest₁).runLog L with
        | none => simp [h2] at h
        | some r' =>
          rw [h2, Option.bind_some] at h
          rcases r' with _ | ⟨rs, rest₂⟩
          · simp [OProg.runLog] at h
          · simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.2, ih rest₁ rest₂ rs h2, openOneBip_rest S m L ci p body rest₁ row h1,
              List.drop_drop, List.length_cons]
            congr 1; ring

end TrunBip

/-- Commitment record of a cap at π offset `c.2.2`, under `wordOfBip S m`. -/
def capEntBip (S : Scheme) (m : BipMode) (L : Log) (π : Proof) (c : ℕ × ℕ × ℕ) :
    ℕ × ℕ × LeanVM.Protocol.Compile.Word :=
  (c.1, c.2.1, wordOfBip S m L (S.capI c.1 c.2.1 (π.data.toList.drop c.2.2)))

/-! ## 2. `ExBip` header, key, and `P17` tag-0 history (`front6_hist_bip`) -/

theorem ExBip_map_pair {S : Scheme} (modeX : S.Stmt → BipMode) {W' : Type}
    (ext : Digest → S.Stmt → List Ev → W') (c : Digest) (π : Proof) (L : Log) :
    ExBip S modeX ext c π L =
      (ExBip S modeX (fun _ x h => (x, h)) c π L).map (fun p => ext c p.1 p.2) := by
  unfold ExBip
  rcases S.hdr π with _ | ⟨x, body⟩
  · rfl
  · simp only
    split_ifs
    · cases L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rfl
      | some e₀ =>
        simp only [Option.bind_some]
        cases L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rfl
        | some e₁ =>
          simp only [Option.bind_some]
          cases trunBip (S.atS x) (modeX x) L (S.P x) e₁.2 [] [] body [] with
          | none => rfl
          | some r =>
            simp only [Option.bind_some]
            split_ifs <;> rfl
    · rfl

theorem ExBip_hdr {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk : Digest}
    {modeX : List UInt8 → BipMode} {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExBip (schemeOf prog P17 vk) modeX (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen (toV P17)) ∧ V.hdrLen (toV P17) ≤ π.size := by
  unfold ExBip at hE
  have hh : (schemeOf prog P17 vk).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    refine ⟨?_, hs⟩
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hr
    cases hr
    rfl
  · rw [V.hdr6, if_neg hs] at hE
    cases hE

theorem ExBip_ok {S : Scheme} {modeX : S.Stmt → BipMode} {c : Digest} {π : Proof} {L : Log}
    {x : S.Stmt} {h : List Ev}
    (hE : ExBip S modeX (fun _ x h => (x, h)) c π L = some (x, h)) : S.ok c x = true := by
  unfold ExBip at hE
  rcases hh : S.hdr π with _ | ⟨x', body⟩
  · rw [hh] at hE; cases hE
  · rw [hh] at hE; dsimp only at hE
    by_cases hp : S.preOk c x' = true
    · rw [if_pos hp] at hE
      obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
      split_ifs at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      simp only [Scheme.preOk, Bool.and_eq_true] at hp
      exact hp.1
    · rw [if_neg hp] at hE; cases hE

theorem hdrTape6_bip {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk : Digest}
    {modeX : List UInt8 → BipMode} (c : Digest) (π : Proof) (L : Log) (x : List UInt8) (h : List Ev)
    (hE : ExBip (schemeOf prog P17 vk) modeX (fun _ x h => (x, h)) c π L = some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView P17 x) := by
  obtain ⟨rfl, hH⟩ := ExBip_hdr hE
  have h136 : 136 ≤ V.hdrLen (toV P17) := by simp only [V.hdrLen]; omega
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact tape_u64 (o := 8) (by norm_num) (by omega) hH
  · exact tape_u64 (o := 16) (by norm_num) (by omega) hH
  · exact tape_digest (o := 24) (by norm_num) (by omega) hH hi
  · have hl : (packBytes (hdrView P17 (π.data.toList.take (V.hdrLen (toV P17)))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact tape_digest (o := 56) (by norm_num) (by omega) hH (by simpa using h1)

theorem hdrKey6_of_ExBip {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk c : Digest}
    {modeX : List UInt8 → BipMode} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExBip (schemeOf prog P17 vk) modeX (fun _ x h => (x, h)) c π L = some (x, h)) :
    X.hdrKey6 π = vk := by
  have hok := ExBip_ok hE
  obtain ⟨rfl, hH⟩ := ExBip_hdr hE
  have hH' : V.hdrLen (toV P17) ≤ π.data.size := hH
  have hlen : (π.data.toList.take (hdrLen P17)).length = hdrLen P17 := by
    rw [List.length_take, Array.length_toList]
    exact Nat.min_eq_left hH'
  exact (hdrView_okV vk c _ hlen hok).2.2

theorem exBip_run {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk c : Digest}
    {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExBip (schemeOf prog P17 vk) (fun _ => .tag228) (fun _ x h => (x, h)) c π L = some (x, h)) :
    ∃ a₁, fmAns (fsQ6 P17 π) zeroDL L 1 = some a₁ ∧
      trunBip (schemeOf prog P17 vk) .tag228 L (prog P17 vk x) a₁ [] []
        (π.data.toList.drop (hdrLen P17)) [] = some (true, h) := by
  obtain ⟨hx, -⟩ := ExBip_hdr hE
  subst hx
  unfold ExBip at hE
  have hh : (schemeOf prog P17 vk).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, h0, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, h1, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨⟨b, h'⟩, hr, hE⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hE with hr1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
    have hb : b = true := hr1
    subst hb
    refine ⟨e₁.2, ?_, hr⟩
    rw [fmAns6_one P17 vk (fun _ _ => true), fmAns6_zero]
    have h0' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ V.q06)) = some e₀ := h0
    rw [h0', Option.map_some, Option.bind_some]
    have h1' : L.find? (fun e => decide (e.1 = (V.scheme6V (toV P17) vk fun _ _ => true).seedQ e₀.2
        (π.data.toList.take (hdrLen P17)))) = some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, if_neg hs] at hE; cases hE

theorem trunBip_front (S : Scheme) (m : BipMode) (hc : ∀ a, S.chal a = Lvm.FS.chalOf a) (sh : Shape)
    (π : Proof) (L : Log) (t : ℕ → ℕ) :
    ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List ℕ) (P o b : ℕ) (st : Digest) (buf : List UInt8)
      (caps : List CapI) (body : List UInt8) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (nReads h + k) = ws.getD k 8) →
    RS sh π L P o b st buf body h → P ≤ (msgs6 sh).length →
    (msgs6 sh).drop P = msgsOp S.capOf S.occ t (caps.map shp) ws o b os →
    contigOp S.capOf (caps.map shp) ws b os = true →
    trunBip S m L p st buf caps body h = some (true, h') →
    ChainHist sh π L h' ∧
      commits h' = commits h ++ (capsOp S.capOf S.occ t (caps.map shp) ws o os).map (capEntBip S m L π) ∧
      ∃ evs, h' = h ++ evs ∧ List.Forall₂ (EvSrc S sh π L) (srcsOp S.capOf S.occ t (caps.map shp) ws o P os) evs := by
  intro p
  induction p with
  | ret r =>
    intro os ws P o b st buf caps body h h' hF _ _ hR hP _ _ hT
    have hos : os = [] := hF
    subst hos
    have hH := trunBip_ret S m L hT
    subst hH
    refine ⟨fun j hj => ?_, by simp [capsOp], [], by simp, by simp [srcsOp]⟩
    obtain ⟨a, ha1, ha2⟩ := hR.hist j hj
    have := hR.len
    exact ⟨a, ha1, ha2, by simp only [nCh6]; omega⟩
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT; exact (trunBip_fail S m L hT).elim
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ hF; exact hF.elim
  | read k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .rd := by simpa using h1
      subst ho
      have hT' := trunBip_read S m L hT
      have h0 : S.rw (nReads h) = ws.getD 0 8 := by simpa using hw 0
      rw [h0] at hT'
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))]) + j) =
          ws.tail.getD j 8 := by
        intro j
        rw [Len.getD_tail, ← hw (j + 1), Lvm.FS.nReads_read, Nat.add_assoc, Nat.add_comm 1 j]
      have hR' := hR.absorb (ws.getD 0 8) (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))])
        (samples_read _ _)
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws.tail P _ _ st _ caps _ _ h' (h2 _) (hQ _) hw' hR' hP
        (by rw [hm]; rfl) (by rw [← hct]; rfl) hT'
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
      obtain ⟨e, hf, hT'⟩ := trunBip_sample S m L hT
      rw [msgsOp] at hm
      obtain ⟨hm1, hm2⟩ := msgs_cons hm
      have hPl : P < (msgs6 sh).length := by
        by_contra hc'
        rw [List.drop_eq_nil_of_le (by omega)] at hm
        exact List.cons_ne_nil _ _ hm.symm
      have hfm : fmAns (fsQ6 sh π) zeroDL L (P + 1) = some e.2 := by
        simp only [fmAns, hR.fm, Option.bind_some]
        rw [fsQ6_msg hm1, ← hR.buf, hf]; rfl
      have hR' : RS sh π L (P + 1) o 0 e.2 [] body (h ++ [Ev.sample (S.chal e.2)]) := by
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
        intro j; rw [Lvm.FS.nReads_sample]; exact hw j
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws (P + 1) o 0 e.2 [] caps body _ h' (h2 _) (hQ _) hw' hR'
        (by omega) hm2 (by rw [← hct]; rfl) hT'
      refine ⟨e1, ?_, Ev.sample (S.chal e.2) :: evs, by rw [e3, List.append_assoc]; rfl,
        List.Forall₂.cons ⟨e.2, hfm, hc _⟩ e4⟩
      rw [e2, commits_snoc]; simp [commits, capsOp]
  | commit ht w k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .cap ht w := by simpa using h1
      subst ho
      have hT' := trunBip_commit S m L hT
      have hcb : S.capBytes ht w = 32 * 2 ^ S.capOf ht w := rfl
      rw [hcb] at hT'
      have hR' := hR.absorb (32 * 2 ^ S.capOf ht w)
        (h ++ [Ev.commit ht w (wordOfBip S m L (S.capI ht w body))]) (samples_commit _ _ _ _)
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.commit ht w (wordOfBip S m L (S.capI ht w body))]) + j) =
          ws.getD j 8 := by
        intro j; rw [Lvm.FS.nReads_commit]; exact hw j
      have hs : (caps ++ [S.capI ht w body]).map shp = caps.map shp ++ [(ht, w, S.capOf ht w)] := by
        rw [List.map_append]; rfl
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih os ws P _ _ st _ _ _ _ h' h2 hQ hw' hR' hP
        (by rw [hm, hs]; rfl) (by rw [← hct, hs]; rfl) hT'
      rw [hs] at e4
      refine ⟨e1, ?_, Ev.commit ht w (wordOfBip S m L (S.capI ht w body)) :: evs,
        by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc, hs, hR.body]
      simp [commits, capsOp, capEntBip]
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
      obtain ⟨ci, rows, rest, hci, ho, hT'⟩ := trunBip_query S m L hT
      have hrest := openAllBip_rest S m L ci ps body rest rows ho
      have hm' : (caps.map shp)[i]? = some (ci.ht, ci.wd, ci.lv) := by
        rw [List.getElem?_map, hci]; rfl
      have hn : opnB S.occ t (caps.map shp) i = ps.length * (S.lb ci + 32 * (ci.ht - ci.lv)) := by
        rw [opnB, hm', hq1]; rfl
      have hbuf : buf = [] := by rw [hR.buf]; simp
      have hR' : RS sh π L P (o + ps.length * (S.lb ci + 32 * (ci.ht - ci.lv))) 0 st buf rest
          (h ++ [Ev.query rows]) :=
        ⟨by rw [hrest, hR.body, List.drop_drop], by rw [hbuf]; simp, Nat.zero_le _, hR.fm,
          by rw [samples_query]; exact hR.len, by rw [samples_query]; exact hR.hist⟩
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.query rows]) + j) = ws.getD j 8 := by
        intro j; rw [Lvm.FS.nReads_query]; exact hw j
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih rows os ws P _ 0 st buf caps rest _ h' (h2 rows) (hq2 rows) hw' hR'
        hP (by rw [hm, msgsOp, hn]) hct hT'
      rw [← hn] at e4
      refine ⟨e1, ?_, Ev.query rows :: evs, by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc]
      simp [commits, capsOp, hn]

theorem capEnt6_bip (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (vk : Digest)
    {L : Log} (hnd : (L.map Prod.snd).Nodup) (π : Proof) {i : ℕ} (hi : i < 3) :
    capEntBip (schemeOf prog P17 vk) .tag228 L π (ht6 i, zp6 i + occ6 i, 8 * (capW6 i - 5)) =
      (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6T i L (cap6 π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := levD hi
  have hcO' : (schemeOf prog P17 vk).capOf (ht6 i) (zp6 i + occ6 i) = lv6 i := hcO
  have hoc' : (schemeOf prog P17 vk).occ (ht6 i) (zp6 i + occ6 i) = occ6 i := hoc
  have hlt : lv6 i < ht6 i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have hci : (schemeOf prog P17 vk).capI (ht6 i) (zp6 i + occ6 i) (π.data.toList.drop (8 * (capW6 i - 5))) =
      ⟨ht6 i, zp6 i + occ6 i, lv6 i, cap6 π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]; rfl
  simp only [capEntBip, hci]
  congr 2
  funext p
  have hdec : ∀ b : List UInt8, (schemeOf prog P17 vk).decK (b.take 8) = decLE (b.take 8) := fun b => by
    show Lvm.FS.kOfBytes (b.take 8) = decLE (b.take 8)
    rw [Lvm6.X.kOfBytes_decLE, List.take_take, Nat.min_self]
  rw [← projectedRowT_eq_wordOfBip (schemeOf prog P17 vk) hnd hdec hlt hoc',
    rows6T, projectedRowT, projectedRowT, List.replicate_zero, List.nil_append]

theorem front6_hist_bip {Φ : Phases} (hF : PhasesFollow Φ P17) (hW : ∀ cl, QLen tPD (Φ.whir P17 cl))
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hnd : (L.map Prod.snd).Nodup)
    (hE : ExBip (schemeOf (prog6 Φ) P17 vk) (fun _ => .tag228) (fun _ x h => (x, h)) c π L = some (x, h)) :
    ChainHist P17 π L h ∧
      commits h = (List.range 3).map (fun i =>
        (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6T i L (cap6 π i) p)) ∧
      List.Forall₂ (EvSrc (schemeOf (prog6 Φ) P17 vk) P17 π L) srcsD h := by
  obtain ⟨a₁, hfm, hT⟩ := exBip_run hE
  have hR : RS P17 π L 1 (hdrLen P17) 0 a₁ [] (π.data.toList.drop (hdrLen P17)) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨⟨hm, hct, hcaps, -⟩⟩ := (⟨frontD⟩ : Nonempty _)
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trunBip_front (schemeOf (prog6 Φ) P17 vk) .tag228 (fun _ => rfl)
    P17 π L tPD (prog6 Φ P17 vk x) (opsOf P17.levs (sched6 P17)) (V.widths (sched6 P17))
    1 (hdrLen P17) 0 a₁ [] [] _ [] h (prog6_sched Φ hF vk x) (qlen_prog6 hF hW vk x)
    (fun k => by rw [Lvm.FS.nReads_nil, Nat.zero_add]; rfl) hR (by simp [msgs6]) hm hct hT
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp (schemeOf (prog6 Φ) P17 vk).capOf (schemeOf (prog6 Φ) P17 vk).occ tPD
      (([] : List CapI).map shp) (V.widths (sched6 P17)) (hdrLen P17) (opsOf P17.levs (sched6 P17)) =
      (List.range 3).map (fun i => (ht6 i, zp6 i + occ6 i, 8 * (capW6 i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => ?_
  exact capEnt6_bip (prog6 Φ) vk hnd π (List.mem_range.1 hi)

/-! ## 3. Shape-B bipartite 224-bit history (`rowsBBip`, `exBip_runB`, `front_histB_bip`) -/

/-- Level `i`'s rows at shape B under the bipartite 224-bit reader (`projectedRowBip`). -/
def rowsBBip (i : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List K :=
  projectedRowBip (XB.htB i) (XB.lvB i) 0 (XB.occB i) L cap p

theorem trunBip_frontB (S : Scheme) (m : BipMode) (hc : ∀ a, S.chal a = Lvm.FS.chalOf a) (π : Proof)
    (L : Log) (t : ℕ → ℕ) :
    ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List ℕ) (P o b : ℕ) (st : Digest) (buf : List UInt8)
      (caps : List CapI) (body : List UInt8) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (nReads h + k) = ws.getD k 8) →
    XB.RSB π L P o b st buf body h → P ≤ XB.msgsB.length →
    XB.msgsB.drop P = msgsOp S.capOf S.occ t (caps.map shp) ws o b os →
    contigOp S.capOf (caps.map shp) ws b os = true →
    trunBip S m L p st buf caps body h = some (true, h') →
    XB.ChainHistB π L h' ∧
      commits h' = commits h ++ (capsOp S.capOf S.occ t (caps.map shp) ws o os).map (capEntBip S m L π) ∧
      ∃ evs, h' = h ++ evs ∧ List.Forall₂ (XB.EvSrcB S π L) (srcsOp S.capOf S.occ t (caps.map shp) ws o P os) evs := by
  intro p
  induction p with
  | ret r =>
    intro os ws P o b st buf caps body h h' hF _ _ hR hP _ _ hT
    have hos : os = [] := hF
    subst hos
    have hH := trunBip_ret S m L hT
    subst hH
    refine ⟨fun j hj => ?_, by simp [capsOp], [], by simp, by simp [srcsOp]⟩
    obtain ⟨a, ha1, ha2⟩ := hR.hist j hj
    have := hR.len
    exact ⟨a, ha1, ha2, by simp only [XB.nChB]; omega⟩
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT; exact (trunBip_fail S m L hT).elim
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ hF; exact hF.elim
  | read k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .rd := by simpa using h1
      subst ho
      have hT' := trunBip_read S m L hT
      have h0 : S.rw (nReads h) = ws.getD 0 8 := by simpa using hw 0
      rw [h0] at hT'
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))]) + j) =
          ws.tail.getD j 8 := by
        intro j
        rw [Len.getD_tail, ← hw (j + 1), Lvm.FS.nReads_read, Nat.add_assoc, Nat.add_comm 1 j]
      have hR' := hR.absorb (ws.getD 0 8) (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))])
        (samples_read _ _)
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws.tail P _ _ st _ caps _ _ h' (h2 _) (hQ _) hw' hR' hP
        (by rw [hm]; rfl) (by rw [← hct]; rfl) hT'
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
      obtain ⟨e, hf, hT'⟩ := trunBip_sample S m L hT
      rw [msgsOp] at hm
      obtain ⟨hm1, hm2⟩ := XB.msgs_consB hm
      have hPl : P < XB.msgsB.length := by
        by_contra hc'
        rw [List.drop_eq_nil_of_le (by omega)] at hm
        exact List.cons_ne_nil _ _ hm.symm
      have hfm : fmAns (XB.fsQB π) zeroDL L (P + 1) = some e.2 := by
        simp only [fmAns, hR.fm, Option.bind_some]
        rw [XB.fsQB_msg hm1, ← hR.buf, hf]; rfl
      have hR' : XB.RSB π L (P + 1) o 0 e.2 [] body (h ++ [Ev.sample (S.chal e.2)]) := by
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
        intro j; rw [Lvm.FS.nReads_sample]; exact hw j
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws (P + 1) o 0 e.2 [] caps body _ h' (h2 _) (hQ _) hw' hR'
        (by omega) hm2 (by rw [← hct]; rfl) hT'
      refine ⟨e1, ?_, Ev.sample (S.chal e.2) :: evs, by rw [e3, List.append_assoc]; rfl,
        List.Forall₂.cons ⟨e.2, hfm, hc _⟩ e4⟩
      rw [e2, commits_snoc]; simp [commits, capsOp]
  | commit ht w k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .cap ht w := by simpa using h1
      subst ho
      have hT' := trunBip_commit S m L hT
      have hcb : S.capBytes ht w = 32 * 2 ^ S.capOf ht w := rfl
      rw [hcb] at hT'
      have hR' := hR.absorb (32 * 2 ^ S.capOf ht w)
        (h ++ [Ev.commit ht w (wordOfBip S m L (S.capI ht w body))]) (samples_commit _ _ _ _)
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.commit ht w (wordOfBip S m L (S.capI ht w body))]) + j) =
          ws.getD j 8 := by
        intro j; rw [Lvm.FS.nReads_commit]; exact hw j
      have hs : (caps ++ [S.capI ht w body]).map shp = caps.map shp ++ [(ht, w, S.capOf ht w)] := by
        rw [List.map_append]; rfl
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih os ws P _ _ st _ _ _ _ h' h2 hQ hw' hR' hP
        (by rw [hm, hs]; rfl) (by rw [← hct, hs]; rfl) hT'
      rw [hs] at e4
      refine ⟨e1, ?_, Ev.commit ht w (wordOfBip S m L (S.capI ht w body)) :: evs,
        by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc, hs, hR.body]
      simp [commits, capsOp, capEntBip]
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
      obtain ⟨ci, rows, rest, hci, ho, hT'⟩ := trunBip_query S m L hT
      have hrest := openAllBip_rest S m L ci ps body rest rows ho
      have hm' : (caps.map shp)[i]? = some (ci.ht, ci.wd, ci.lv) := by
        rw [List.getElem?_map, hci]; rfl
      have hn : opnB S.occ t (caps.map shp) i = ps.length * (S.lb ci + 32 * (ci.ht - ci.lv)) := by
        rw [opnB, hm', hq1]; rfl
      have hbuf : buf = [] := by rw [hR.buf]; simp
      have hR' : XB.RSB π L P (o + ps.length * (S.lb ci + 32 * (ci.ht - ci.lv))) 0 st buf rest
          (h ++ [Ev.query rows]) :=
        ⟨by rw [hrest, hR.body, List.drop_drop], by rw [hbuf]; simp, Nat.zero_le _, hR.fm,
          by rw [samples_query]; exact hR.len, by rw [samples_query]; exact hR.hist⟩
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.query rows]) + j) = ws.getD j 8 := by
        intro j; rw [Lvm.FS.nReads_query]; exact hw j
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih rows os ws P _ 0 st buf caps rest _ h' (h2 rows) (hq2 rows) hw' hR'
        hP (by rw [hm, msgsOp, hn]) hct hT'
      rw [← hn] at e4
      refine ⟨e1, ?_, Ev.query rows :: evs, by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc]
      simp [commits, capsOp, hn]

section ShapeBBip

variable (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

theorem capEntB_bip (x : List UInt8) {L : Log} (hnd : (L.map Prod.snd).Nodup) (π : Proof) {i : ℕ} (hi : i < 3) :
    capEntBip ((schemeBU Φ vk P₂ ok₂).atS x) .bip224 L π
        (XB.htB i, XB.zpB i + XB.occB i, 8 * (XB.capWB i - 5)) =
      (XB.htB i, XB.zpB i + XB.occB i,
        fun p => List.replicate (XB.zpB i) 0 ++ rowsBBip i L (XB.capB π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := XB.levDB hi
  have hcO' : ((schemeBU Φ vk P₂ ok₂).atS x).capOf (XB.htB i) (XB.zpB i + XB.occB i) = XB.lvB i := hcO
  have hoc' : ((schemeBU Φ vk P₂ ok₂).atS x).occ (XB.htB i) (XB.zpB i + XB.occB i) = XB.occB i := hoc
  have hlt : XB.lvB i < XB.htB i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have hci : ((schemeBU Φ vk P₂ ok₂).atS x).capI (XB.htB i) (XB.zpB i + XB.occB i)
      (π.data.toList.drop (8 * (XB.capWB i - 5))) = ⟨XB.htB i, XB.zpB i + XB.occB i, XB.lvB i, XB.capB π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]; rfl
  simp only [capEntBip, hci]
  congr 2
  funext p
  have hdec : ∀ b : List UInt8, ((schemeBU Φ vk P₂ ok₂).atS x).decK (b.take 8) = decLE (b.take 8) := fun b => by
    show Lvm.FS.kOfBytes (b.take 8) = decLE (b.take 8)
    rw [Lvm6.X.kOfBytes_decLE, List.take_take, Nat.min_self]
  rw [← projectedRowBip_eq_wordOfBip ((schemeBU Φ vk P₂ ok₂).atS x) hnd hdec hlt hoc',
    rowsBBip, projectedRowBip, projectedRowBip, List.replicate_zero, List.nil_append]

theorem exBip_runB {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExBip (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take 824 ∧ ∃ a₁, fmAns (XB.fsQB π) zeroDL L 1 = some a₁ ∧
      trunBip ((schemeBU Φ vk P₂ ok₂).atS x) .bip224 L (P₂ x) a₁ [] []
        (π.data.toList.drop 824) [] = some (true, h) := by
  unfold ExBip at hE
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
    show ((fmAns (XB.fsQB π) zeroDL L 0).bind fun st => (L.find? fun e => e.1 = XB.fsQB π 1 st).map Prod.snd) = _
    rw [XB.fmAnsB_zero]
    have h0' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ V.q06)) = some e₀ := h0
    rw [h0', Option.map_some, Option.bind_some, XB.fsQB_one]
    have h1' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ (e₀.2.toList ++ π.data.toList.take 824))) = some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, if_neg hs] at hE; cases hE

theorem front_histB_bip {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hnd : (L.map Prod.snd).Nodup)
    (hF : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen XB.tPB (P₂ x))
    (hE : ExBip (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) (fun _ x h => (x, h)) c π L = some (x, h)) :
    XB.ChainHistB π L h ∧
      commits h = (List.range 3).map (fun i =>
        (XB.htB i, XB.zpB i + XB.occB i, fun p => List.replicate (XB.zpB i) 0 ++ rowsBBip i L (XB.capB π i) p)) ∧
      List.Forall₂ (XB.EvSrcB ((schemeBU Φ vk P₂ ok₂).atS x) π L) XB.srcsB h := by
  obtain ⟨-, a₁, hfm, hT⟩ := exBip_runB Φ vk P₂ ok₂ hE
  have hR : XB.RSB π L 1 824 0 a₁ [] (π.data.toList.drop 824) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨hm, hct, hcaps, -⟩ := XB.frontDB
  have hw : ∀ k, ((schemeBU Φ vk P₂ ok₂).atS x).rw (Lvm.FS.nReads [] + k) =
      (V.widths (sched6B P17B)).getD k 8 := fun k => by
    show max 1 (V.rwOf (sched6B P17B) (Lvm.FS.nReads [] + k)) = _
    rw [Nat.max_eq_right (V.rwOf_pos _ _), V.rwOf, Lvm.FS.nReads_nil, Nat.zero_add]
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trunBip_frontB ((schemeBU Φ vk P₂ ok₂).atS x) .bip224 (fun _ => rfl)
    π L XB.tPB (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) (V.widths (sched6B P17B))
    1 824 0 a₁ [] [] _ [] h hF hQ hw hR (by simp [XB.msgsB]) hm hct hT
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp ((schemeBU Φ vk P₂ ok₂).atS x).capOf ((schemeBU Φ vk P₂ ok₂).atS x).occ XB.tPB
      (([] : List CapI).map shp) (V.widths (sched6B P17B)) 824 (opsOf (levsB P17B) (sched6B P17B)) =
      (List.range 3).map (fun i => (XB.htB i, XB.zpB i + XB.occB i, 8 * (XB.capWB i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => ?_
  exact capEntB_bip Φ vk P₂ ok₂ x hnd π (List.mem_range.1 hi)

end ShapeBBip

/-! ## 4. Union scheme mode dispatch (`mode3`) and congruences (`VBip3_off/on`, `ExBip3_off/on`) -/

/-- Merkle mode of the two-shape union scheme: `bip224` on version-3 Shape B, `tag228` on fallback `P17`. -/
def mode3 (x : List UInt8) : BipMode := if isBH x then .bip224 else .tag228

section AgreeOnBip

variable {S S' : Scheme} {K : ℕ → ℕ → Prop}

theorem openOneBip_agreeOn (hA : Scheme.AgreeOn S S' K) (m : BipMode) {ci : CapI}
    (hk : K ci.ht ci.wd) (p : ℕ) (body : Bytes) :
    openOneBip S m ci p body = openOneBip S' m ci p body := by
  cases m with
  | tag228 => exact Scheme.openOne_congr hA hk p body
  | bip224 => simp only [openOneBip, Scheme.lb_congr hA hk, Scheme.padRow_congr hA hk]

theorem openAllBip_agreeOn (hA : Scheme.AgreeOn S S' K) (m : BipMode) {ci : CapI}
    (hk : K ci.ht ci.wd) :
    ∀ (ps : List ℕ) (body : Bytes), openAllBip S m ci ps body = openAllBip S' m ci ps body
  | [], _ => rfl
  | p :: ps, body => by
    simp only [openAllBip, openOneBip_agreeOn hA m hk, openAllBip_agreeOn hA m hk ps]

theorem wordOfBip_agreeOn (hA : Scheme.AgreeOn S S' K) (m : BipMode) (L : Log) {ci : CapI}
    (hk : K ci.ht ci.wd) : wordOfBip S m L ci = wordOfBip S' m L ci := by
  funext p
  simp only [wordOfBip, Scheme.padRow_congr hA hk]

theorem runWBip_agreeOn (hA : Scheme.AgreeOn S S' K) (m : BipMode) :
    ∀ (p : VerifierProgram Bool), CommitsIn K p → ∀ (n : ℕ) (st : Digest) (buf : Bytes)
      (caps : List CapI) (body : Bytes), (∀ ci ∈ caps, K ci.ht ci.wd) →
      runWBip S m n p st buf caps body = runWBip S' m n p st buf caps body
  | .ret _, _, _, _, _, _, _, _ => rfl
  | .fail, _, _, _, _, _, _, _ => rfl
  | .grind _ _, _, _, _, _, _, _, _ => rfl
  | .read k, hp, n, st, buf, caps, body, hc => by
    simp only [runWBip, hA.rw, hA.decE]
    split
    · rfl
    · exact runWBip_agreeOn hA m _ (hp _) _ _ _ _ _ hc
  | .sample k, hp, n, st, buf, caps, body, hc => by
    simp only [runWBip, hA.chal]
    split
    · congr 1; funext a; exact runWBip_agreeOn hA m _ (hp _) _ _ _ _ _ hc
    · rfl
  | .commit ht w k, hp, n, st, buf, caps, body, hc => by
    simp only [runWBip, Scheme.capBytes_congr hA hp.1, Scheme.capI_congr hA hp.1]
    split
    · rfl
    · refine runWBip_agreeOn hA m _ hp.2 _ _ _ _ _ fun ci hci => ?_
      rcases List.mem_append.mp hci with h | h
      · exact hc ci h
      · rw [List.mem_singleton] at h; subst h; exact hp.1
  | .query i ps k, hp, n, st, buf, caps, body, hc => by
    simp only [runWBip]
    cases hci : caps[i]? with
    | none => rfl
    | some ci =>
      have hk : K ci.ht ci.wd := hc ci (List.mem_of_getElem? hci)
      simp only [openAllBip_agreeOn hA m hk]
      congr 1; funext r
      rcases r with _ | ⟨rows, rest⟩
      · rfl
      · exact runWBip_agreeOn hA m _ (hp _) _ _ _ _ _ hc

theorem trunBip_agreeOn (hA : Scheme.AgreeOn S S' K) (m : BipMode) (L : Log) :
    ∀ (p : VerifierProgram Bool), CommitsIn K p → ∀ (st : Digest) (buf : Bytes) (caps : List CapI)
      (body : Bytes) (h : List Ev), (∀ ci ∈ caps, K ci.ht ci.wd) →
      trunBip S m L p st buf caps body h = trunBip S' m L p st buf caps body h
  | .ret _, _, _, _, _, _, _, _ => rfl
  | .fail, _, _, _, _, _, _, _ => rfl
  | .grind _ _, _, _, _, _, _, _, _ => rfl
  | .read k, hp, st, buf, caps, body, h, hc => by
    simp only [trunBip, hA.rw, hA.decE]
    split
    · rfl
    · exact trunBip_agreeOn hA m L _ (hp _) _ _ _ _ _ hc
  | .sample k, hp, st, buf, caps, body, h, hc => by
    simp only [trunBip, hA.chal]
    split
    · congr 1; funext e; exact trunBip_agreeOn hA m L _ (hp _) _ _ _ _ _ hc
    · rfl
  | .commit ht w k, hp, st, buf, caps, body, h, hc => by
    simp only [trunBip, Scheme.capBytes_congr hA hp.1, Scheme.capI_congr hA hp.1]
    split
    · rfl
    · rw [wordOfBip_agreeOn hA m L (ci := S'.capI ht w body) (by simpa [Scheme.capI] using hp.1)]
      refine trunBip_agreeOn hA m L _ hp.2 _ _ _ _ _ fun ci hci => ?_
      rcases List.mem_append.mp hci with h | h
      · exact hc ci h
      · rw [List.mem_singleton] at h; subst h; simpa [Scheme.capI] using hp.1
  | .query i ps k, hp, st, buf, caps, body, h, hc => by
    simp only [trunBip]
    cases hci : caps[i]? with
    | none => rfl
    | some ci =>
      have hk : K ci.ht ci.wd := hc ci (List.mem_of_getElem? hci)
      simp only [openAllBip_agreeOn hA m hk]
      congr 1; funext r
      rcases r with _ | ⟨rows, rest⟩
      · rfl
      · exact trunBip_agreeOn hA m L _ (hp _) _ _ _ _ _ hc

end AgreeOnBip

theorem VBip_some (S : Scheme) (modeX : S.Stmt → BipMode) {π : Proof} {x : S.Stmt} {body : Bytes}
    (h : S.hdr π = some (x, body)) (c : Digest) :
    VBip S modeX c π = if S.preOk c x then
      OProg.query (toQ S.q0) fun a₀ => OProg.query (S.seedQ a₀ x) fun st =>
        runWBip (S.atS x) (modeX x) 0 (S.P x) st [] [] body
      else OProg.ret false := by
  unfold VBip; rw [h]

theorem VBip_none (S : Scheme) (modeX : S.Stmt → BipMode) {π : Proof} (h : S.hdr π = none)
    (c : Digest) : VBip S modeX c π = OProg.ret false := by
  unfold VBip; rw [h]

theorem ExBip_some (S : Scheme) (modeX : S.Stmt → BipMode) {W' : Type}
    (ext : Digest → S.Stmt → List Ev → W') {π : Proof} {x : S.Stmt} {body : Bytes}
    (h : S.hdr π = some (x, body)) (c : Digest) (L : Log) :
    ExBip S modeX ext c π L = if S.preOk c x then
      (L.find? fun e => e.1 = toQ S.q0).bind fun e₀ =>
      (L.find? fun e => e.1 = S.seedQ e₀.2 x).bind fun e₁ =>
      (trunBip (S.atS x) (modeX x) L (S.P x) e₁.2 [] [] body []).bind fun r =>
        if r.1 then some (ext c x r.2) else none
      else none := by
  unfold ExBip; rw [h]

theorem ExBip_none (S : Scheme) (modeX : S.Stmt → BipMode) {W' : Type}
    (ext : Digest → S.Stmt → List Ev → W') {π : Proof} (h : S.hdr π = none)
    (c : Digest) (L : Log) : ExBip S modeX ext c π L = none := by
  unfold ExBip; rw [h]

/-- Off version 3, `VBip (scheme3 ...) mode3` equals `P17`'s compiled verifier `Scheme.V`. -/
theorem VBip3_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (c : Digest) (π : Proof) (hb : isB π = false) :
    VBip (scheme3 Φ vk P₂ ok₂) mode3 c π = (schemeOf (prog6 Φ) P17 vk).V c π := by
  rcases e : (schemeOf (prog6 Φ) P17 vk).hdr π with _ | ⟨x, body⟩
  · exact (VBip_none (scheme3 Φ vk P₂ ok₂) mode3 (π := π) e c).trans
      (UB.V_none (schemeOf (prog6 Φ) P17 vk) e c).symm
  · obtain ⟨hxb, K, hK, hAg⟩ := Cert.agreeOff Φ hF17 vk P₂ ok₂ π hb x body e
    rw [VBip_some (scheme3 Φ vk P₂ ok₂) mode3 (π := π) (x := x) e,
      UB.V_some (schemeOf (prog6 Φ) P17 vk) e]
    have hpre : (scheme3 Φ vk P₂ ok₂).preOk c x = (schemeOf (prog6 Φ) P17 vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((if isBH x = true then _ else _) && _) = _
      rw [hxb]; try rfl
    have hP : (scheme3 Φ vk P₂ ok₂).P x = (schemeOf (prog6 Φ) P17 vk).P x := by
      show (if isBH x = true then _ else _) = _
      rw [hxb]; try rfl
    have hm : mode3 x = .tag228 := by simp [mode3, hxb]
    rw [hpre, hP, hm]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      rw [runWBip_tag228]
      exact Scheme.runW_congr hAg _ hK 0 st [] [] body (by simp)
    · rfl

/-- Off version 3, `ExBip (scheme3 ...) mode3` equals `P17`'s tag-0 extractor `ExBip _ (fun _ => .tag228)`. -/
theorem ExBip3_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hb : isB π = false) :
    ExBip (scheme3 Φ vk P₂ ok₂) mode3 ext c π L =
      ExBip (schemeOf (prog6 Φ) P17 vk) (fun _ => .tag228) ext c π L := by
  rcases e : (schemeOf (prog6 Φ) P17 vk).hdr π with _ | ⟨x, body⟩
  · exact (ExBip_none (scheme3 Φ vk P₂ ok₂) mode3 ext (π := π) e c L).trans
      (ExBip_none (schemeOf (prog6 Φ) P17 vk) (fun _ => .tag228) ext e c L).symm
  · obtain ⟨hxb, K, hK, hAg⟩ := Cert.agreeOff Φ hF17 vk P₂ ok₂ π hb x body e
    rw [ExBip_some (scheme3 Φ vk P₂ ok₂) mode3 ext (π := π) (x := x) e,
      ExBip_some (schemeOf (prog6 Φ) P17 vk) (fun _ => .tag228) ext e]
    have hpre : (scheme3 Φ vk P₂ ok₂).preOk c x = (schemeOf (prog6 Φ) P17 vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((if isBH x = true then _ else _) && _) = _
      rw [hxb]; try rfl
    have hP : (scheme3 Φ vk P₂ ok₂).P x = (schemeOf (prog6 Φ) P17 vk).P x := by
      show (if isBH x = true then _ else _) = _
      rw [hxb]; try rfl
    have hm : mode3 x = .tag228 := by simp [mode3, hxb]
    rw [hpre, hP, hm]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [trunBip_agreeOn hAg .tag228 L _ hK e₁.2 [] [] body [] (by simp)]
    · rfl

/-- On version 3, `VBip (scheme3 ...) mode3` equals Shape B's `VBip (schemeBU ...) (fun _ => .bip224)`. -/
theorem VBip3_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    (c : Digest) (π : Proof) (hb : isB π = true) :
    VBip (scheme3 Φ vk P₂ ok₂) mode3 c π =
      VBip (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) c π := by
  rcases e : (schemeOf (prog6 Φ) P17 vk).hdr π with _ | ⟨x, body⟩
  · exact (VBip_none (scheme3 Φ vk P₂ ok₂) mode3 (π := π) e c).trans
      (VBip_none (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) (π := π) e c).symm
  · obtain ⟨hxb, K, hK, hAg⟩ := Cert.agreeOn Φ vk P₂ ok₂ hFB π hb x body e
    rw [VBip_some (scheme3 Φ vk P₂ ok₂) mode3 (π := π) (x := x) e,
      VBip_some (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) (π := π) (x := x) e]
    have hpre : (scheme3 Φ vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      simp only [Scheme.preOk]
      show ((if isBH x = true then _ else _) && _) = _
      rw [hxb]; try rfl
    have hP : (scheme3 Φ vk P₂ ok₂).P x = P₂ x := by
      show (if isBH x = true then _ else _) = _
      rw [hxb]; try rfl
    have hm : mode3 x = .bip224 := by simp [mode3, hxb]
    rw [hpre, hP, hm]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact runWBip_agreeOn hAg .bip224 _ hK 0 st [] [] body (by simp)
    · rfl

/-- On version 3, `ExBip (scheme3 ...) mode3` equals Shape B's `ExBip (schemeBU ...) (fun _ => .bip224)`. -/
theorem ExBip3_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hb : isB π = true) :
    ExBip (scheme3 Φ vk P₂ ok₂) mode3 ext c π L =
      ExBip (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) ext c π L := by
  rcases e : (schemeOf (prog6 Φ) P17 vk).hdr π with _ | ⟨x, body⟩
  · exact (ExBip_none (scheme3 Φ vk P₂ ok₂) mode3 ext (π := π) e c L).trans
      (ExBip_none (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) ext (π := π) e c L).symm
  · obtain ⟨hxb, K, hK, hAg⟩ := Cert.agreeOn Φ vk P₂ ok₂ hFB π hb x body e
    rw [ExBip_some (scheme3 Φ vk P₂ ok₂) mode3 ext (π := π) (x := x) e,
      ExBip_some (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) ext (π := π) (x := x) e]
    have hpre : (scheme3 Φ vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      simp only [Scheme.preOk]
      show ((if isBH x = true then _ else _) && _) = _
      rw [hxb]; try rfl
    have hP : (scheme3 Φ vk P₂ ok₂).P x = P₂ x := by
      show (if isBH x = true then _ else _) = _
      rw [hxb]; try rfl
    have hm : mode3 x = .bip224 := by simp [mode3, hxb]
    rw [hpre, hP, hm]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [trunBip_agreeOn hAg .bip224 L _ hK e₁.2 [] [] body [] (by simp)]
      rfl
    · rfl

/-! ## 5. Static FS-vs-Merkle disjointness (`noMerkleFS_scheme3`) and `leafShapesOK_scheme3` -/

/-- Exact byte lengths `32 + buf.length` of every Fiat-Shamir `sample` query along an `Op` list. -/
def segLensOp (cO : ℕ → ℕ → ℕ) : List ℕ → ℕ → List Op → List ℕ
  | _, _, [] => []
  | ws, b, .rd :: os => segLensOp cO ws.tail (b + ws.getD 0 8) os
  | ws, b, .smp :: os => (32 + b) :: segLensOp cO ws 0 os
  | ws, b, .cap ht w :: os => segLensOp cO ws (b + 32 * 2 ^ cO ht w) os
  | ws, b, .opn _ :: os => segLensOp cO ws b os

theorem step_follow_seg (S' : Scheme) (W : CapI → LeanVM.Protocol.Compile.Word)
    {a b : PS × Bytes} (hstep : S'.Step W a b) :
    ∀ (os₁ : List Op) (ws₁ : List ℕ) (buf₁ : ℕ),
      Follows a.1.p os₁ →
      (∀ k, S'.rw (nReads a.1.h + k) = ws₁.getD k 8) →
      ∃ os₂ ws₂ buf₂,
        Follows b.1.p os₂ ∧
        (∀ k, S'.rw (nReads b.1.h + k) = ws₂.getD k 8) ∧
        buf₂ + b.2.length = buf₁ + a.2.length ∧
        segLensOp S'.capOf ws₂ buf₂ os₂ = segLensOp S'.capOf ws₁ buf₁ os₁ := by
  cases hstep with
  | @read k h hb caps msg hlen =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .rd := by simpa using h1
      subst ho
      have hw0 : S'.rw (nReads h) = ws₁.getD 0 8 := by simpa using hrw 0
      refine ⟨os, ws₁.tail, buf₁ + ws₁.getD 0 8, h2 _, ?_, ?_, rfl⟩
      · intro j
        rw [Lvm.FS.nReads_read, Len.getD_tail, ← hrw (j + 1), Nat.add_assoc, Nat.add_comm 1 j]
      · simp only [List.length_drop]; omega
  | @commit ht w k h hb caps msg hlen =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .cap ht w := by simpa using h1
      subst ho
      have hcb : S'.capBytes ht w = 32 * 2 ^ S'.capOf ht w := rfl
      refine ⟨os, ws₁, buf₁ + 32 * 2 ^ S'.capOf ht w, h2, ?_, ?_, rfl⟩
      · intro j; rw [Lvm.FS.nReads_commit]; exact hrw j
      · simp only [List.length_drop]; omega
  | @«open» i ps k h hb caps msg rows _ =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .opn i := by simpa using h1
      subst ho
      refine ⟨os, ws₁, buf₁, h2 rows, ?_, rfl, rfl⟩
      intro j; rw [Lvm.FS.nReads_query]; exact hrw j

theorem steps_follow_seg (S' : Scheme) (W : CapI → LeanVM.Protocol.Compile.Word)
    {a b : PS × Bytes} (hsteps : S'.Steps W a b) :
    ∀ (os₁ : List Op) (ws₁ : List ℕ) (buf₁ : ℕ),
      Follows a.1.p os₁ →
      (∀ k, S'.rw (nReads a.1.h + k) = ws₁.getD k 8) →
      ∃ os₂ ws₂ buf₂,
        Follows b.1.p os₂ ∧
        (∀ k, S'.rw (nReads b.1.h + k) = ws₂.getD k 8) ∧
        buf₂ + b.2.length = buf₁ + a.2.length ∧
        segLensOp S'.capOf ws₂ buf₂ os₂ = segLensOp S'.capOf ws₁ buf₁ os₁ := by
  induction hsteps with
  | refl =>
    intro os₁ ws₁ buf₁ hF hrw
    exact ⟨os₁, ws₁, buf₁, hF, hrw, rfl, rfl⟩
  | tail _ hstep ih =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨osm, wsm, bufm, hFm, hrwm, hlm, hsm⟩ := ih os₁ ws₁ buf₁ hF hrw
    obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hl₂, hs₂⟩ := step_follow_seg S' W hstep osm wsm bufm hFm hrwm
    exact ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hl₂.trans hlm, hs₂.trans hsm⟩

theorem isNodeBip_follow_seg (S : Scheme) (modeX : S.Stmt → BipMode)
    (hInit : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true)
    {L : Log} {j : ℕ} {I : S.NI} (hN : IsNodeBip S modeX L j I) :
    ∃ os ws,
      Follows I.st.p os ∧
      (∀ k, (S.atS I.x).rw (nReads I.st.h + k) = ws.getD k 8) ∧
      (segLensOp (S.atS I.x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true := by
  induction hN with
  | seed x hv _ _ _ _ =>
    obtain ⟨os, ws, hF, hrw, hall⟩ := hInit x hv
    exact ⟨os, ws, hF, fun k => by rw [show (S.seedNI x).st.h = [] from rfl, Lvm.FS.nReads_nil, Nat.zero_add]; exact hrw k, hall⟩
  | @child i j I qi ai a msg k hs hb caps hI hij hi hq hcap hst ih =>
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := ih
    obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, -, hseg⟩ :=
      steps_follow_seg (S.atS I.x) (wordOfBip S (modeX I.x) L) hst os₁ ws₁ 0 hF₁ hrw₁
    obtain ⟨h1, h2⟩ := hF₂
    cases os₂ with
    | nil => simp at h1
    | cons o os₃ =>
      have ho : o = .smp := by simpa using h1
      subst ho
      rw [← hseg] at hall₁
      simp only [segLensOp, List.all_cons, Bool.and_eq_true] at hall₁
      refine ⟨os₃, ws₂, h2 (S.chal a), ?_, hall₁.2⟩
      intro m
      show (S.atS I.x).rw (nReads (hs ++ [.sample (S.chal a)]) + m) = ws₂.getD m 8
      rw [Lvm.FS.nReads_sample]; exact hrw₂ m

theorem hdr6_length {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    x.length = 824 := by
  unfold V.hdr6 at e
  split at e
  · rename_i hs
    have h1 := (Prod.mk.inj (Option.some.inj e)).1
    rw [← h1, List.length_take]
    change min 824 π.data.size = 824
    have hsz : π.size = π.data.size := rfl
    have hlen : V.hdrLen (toV P17) = 824 := rfl
    omega
  · cases e

theorem segLens_P17_ok :
    (segLensOp (V.capOfL Cert.levs3) (V.widths (sched6 P17)) 0 (opsOf P17.levs (sched6 P17))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold Cert.levs3
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

theorem segLens_P17B_ok :
    (segLensOp (V.capOfL Cert.levs3) (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold Cert.levs3
  decide +kernel

/-- **Exact FS-vs-Merkle query-length disjointness** for `scheme3` under `mode3`. -/
theorem noMerkleFS_scheme3 (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hF2 : ∀ x, Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) :
    NoMerkleFS (scheme3 Φ vk P₂ ok₂) mode3 := by
  set S := scheme3 Φ vk P₂ ok₂
  have hInit : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true := by
    intro x _
    by_cases hxb : isBH x = true
    · refine ⟨opsOf (levsB P17B) (sched6B P17B), V.widths (sched6B P17B), ?_, ?_, segLens_P17B_ok⟩
      · show Follows (if isBH x = true then P₂ x else _) _
        rw [if_pos hxb]; exact hF2 x
      · intro k
        have hr : (S.atS x).rw k = ((schemeBU Φ vk P₂ ok₂).atS x).rw k :=
          congrFun (Cert.agree3B Φ vk P₂ ok₂ x hxb).rw k
        rw [hr]
        show max 1 (V.rwOf (sched6B P17B) k) = (V.widths (sched6B P17B)).getD k 8
        rw [Nat.max_eq_right (V.rwOf_pos _ _), V.rwOf]
    · have hxf : isBH x = false := Bool.eq_false_iff.mpr hxb
      refine ⟨opsOf P17.levs (sched6 P17), V.widths (sched6 P17), ?_, ?_, segLens_P17_ok⟩
      · show Follows (if isBH x = true then P₂ x else (schemeOf (prog6 Φ) P17 vk).P x) _
        rw [if_neg hxb]; exact prog6_sched Φ hF17 vk x
      · intro k
        have hr : (S.atS x).rw k = ((schemeOf (prog6 Φ) P17 vk).atS x).rw k :=
          congrFun (Cert.agree3A Φ vk P₂ ok₂ x hxf).rw k
        rw [hr]; rfl
  intro L q hqtag
  constructor
  · rintro ⟨x, ⟨⟨π, body, hhdr⟩, r, a₀, -, rfl, -⟩⟩
    have hxlen : x.length = 824 := hdr6_length hhdr
    have hsz : (S.seedQ a₀ x).size = 856 := by
      rw [Scheme.seedQ_size]
      show 32 + x.length = 856
      omega
    exact hqtag (by unfold qTag; rw [hsz]; decide)
  · rintro ⟨i, I₀, msg, k, hs, hb, caps, ⟨hI, ⟨qi, ai, -, rfl⟩, -, hst⟩⟩
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := isNodeBip_follow_seg S mode3 hInit hI
    obtain ⟨os₂, ws₂, buf₂, hF₂, -, hlen, hseg⟩ :=
      steps_follow_seg (S.atS I₀.x) (wordOfBip S (mode3 I₀.x) L) hst os₁ ws₁ 0 hF₁ hrw₁
    simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlen
    obtain ⟨h1, -⟩ := hF₂
    cases os₂ with
    | nil => simp at h1
    | cons o os₃ =>
      have ho : o = .smp := by simpa using h1
      subst ho
      rw [← hseg] at hall₁
      simp only [segLensOp, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall₁
      have hsz : (toQ (ai.toList ++ msg)).size = 32 + msg.length := by
        simp [size_toQ]
      exact hqtag (by unfold qTag; rw [hsz, ← hlen]; exact hall₁.1)

theorem commitsTagOK_of_follows (S : Scheme) (m : BipMode) :
    ∀ (p : VerifierProgram Bool) (os : List Op), Follows p os →
      (∀ ht w, Op.cap ht w ∈ os →
        match m with
        | .tag228 => qTagLen (8 * min (S.occ ht w) w) = 0
        | .bip224 => qTagLen (8 * min (S.occ ht w) w + 1) = 1) →
      CommitsTagOK S m p
  | .ret _, _, _, _ => trivial
  | .fail, _, _, _ => trivial
  | .grind _ _, _, h, _ => False.elim h
  | .read k, os, h, hK => fun x => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK_of_follows S m (k x) os (h.2 x) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)
  | .sample k, os, h, hK => fun c => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK_of_follows S m (k c) os (h.2 c) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)
  | .commit ht w k, os, h, hK => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      have ho : o = Op.cap ht w := Option.some.inj h.1
      subst ho
      exact ⟨hK ht w List.mem_cons_self,
        commitsTagOK_of_follows S m k os h.2 fun a b hm => hK a b (List.mem_cons_of_mem _ hm)⟩
  | .query i ps k, os, h, hK => fun r => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK_of_follows S m (k r) os (h.2 r) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)

theorem leafTags_P17_ok :
    (opsOf P17.levs (sched6 P17)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (8 * min (V.occL Cert.levs3 ht w) w) = 0)
      | _ => true) = true := by
  unfold Cert.levs3
  rw [opsOf_P17]
  decide +kernel

theorem leafTags_P17B_ok :
    (opsOf (levsB P17B) (sched6B P17B)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (8 * min (V.occL Cert.levs3 ht w) w + 1) = 1)
      | _ => true) = true := by
  unfold Cert.levs3
  decide +kernel

/-- **Exact leaf-tag compliance** (`LeafShapesOK`) for `scheme3` under `mode3`. -/
theorem leafShapesOK_scheme3 (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hF2 : ∀ x, Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) :
    LeafShapesOK (scheme3 Φ vk P₂ ok₂) mode3 := by
  intro x _
  by_cases hxb : isBH x = true
  · have hm : mode3 x = .bip224 := by simp [mode3, hxb]
    have hP : (scheme3 Φ vk P₂ ok₂).P x = P₂ x := by
      show (if isBH x = true then P₂ x else _) = P₂ x; rw [if_pos hxb]
    rw [hm, hP]
    exact commitsTagOK_of_follows (scheme3 Φ vk P₂ ok₂) .bip224 (P₂ x)
      (opsOf (levsB P17B) (sched6B P17B)) (hF2 x) fun ht w hmem =>
        of_decide_eq_true (List.all_eq_true.mp leafTags_P17B_ok (.cap ht w) hmem)
  · have hxf : isBH x = false := Bool.eq_false_iff.mpr hxb
    have hm : mode3 x = .tag228 := by simp [mode3, hxf]
    have hP : (scheme3 Φ vk P₂ ok₂).P x = (schemeOf (prog6 Φ) P17 vk).P x := by
      show (if isBH x = true then P₂ x else _) = _; rw [if_neg hxb]
    rw [hm, hP]
    exact commitsTagOK_of_follows (scheme3 Φ vk P₂ ok₂) .tag228 ((schemeOf (prog6 Φ) P17 vk).P x)
      (opsOf P17.levs (sched6 P17)) (prog6_sched Φ hF17 vk x) fun ht w hmem =>
        of_decide_eq_true (List.all_eq_true.mp leafTags_P17_ok (.cap ht w) hmem)

/-! ## 6. Available-log `G6` extraction for the fallback branch under `μBip` -/

theorem g6_of_avail3_bip (hB : V.staticOk6 V.base6 = true) (VSB : SProg)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) (vk : Digest)
    (hF2 : ∀ x, Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)))
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (Cert.VScU3 VSB) vk)))
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev} (hb : isB π = false)
    (hμ : μBip mode3 (Cert.K3 hB VSB P₂ ok₂ vk KB) L < 1)
    (hacc : (VBip (scheme3 (V.Φ6 V.base6 hB) vk P₂ ok₂) mode3 c π).runLog L = some true)
    (hE : ExBip (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk) (fun _ => .tag228)
      (fun _ x h => (x, h)) c π L = some (x, h)) :
    X.G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) x h := by
  have hLeaf := leafShapesOK_scheme3 (V.Φ6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk P₂ ok₂ hF2
  obtain ⟨x', h', -, hr, ha, hBd, -, -, hEx⟩ :=
    final_good_bip (S := scheme3 (V.Φ6 V.base6 hB) vk P₂ ok₂) mode3 _ hLeaf L c π hμ hacc
  have hE3 := (ExBip3_off (V.Φ6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk P₂ ok₂
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = false := by
    rw [(ExBip_hdr hE).1]
    change isBH (π.data.toList.take 824) = false
    rw [Cert.isBH_take π 824 (by norm_num)]
    exact hb
  change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).P x)).Reachable h at hr
  change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).P x)).after h = some (.ret true) at ha
  change ¬ (if isBH x = true then KB.B x h else (Cert.K0 hB VSB vk).B x h) at hBd
  rw [hxb] at hr ha hBd
  simp only [Bool.false_eq_true, ↓reduceIte] at hr ha hBd
  have hD : (SI6G (V.phaseSpecs6 V.base6 hB) (V.openGood6 V.base6 hB) P17 vk x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  exact (SI6G (V.phaseSpecs6 V.base6 hB) (V.openGood6 V.base6 hB) P17 vk x).post
    (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

end Lvm6.BipBridge
