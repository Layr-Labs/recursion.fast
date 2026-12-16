import FocusColumn
import FocusContract
import Lvm6XFront6
import Lvm6XBHist
import Lvm6UnionBSnd
import Lvm6XDom
import CombinedEnd

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Lvm6.BipBridge

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert (scheme4 scheme0L schemeBU isBH isB isBH_of_isLeafH)
open Lvm6.Leaf (isLeaf isLeafH progLeaf schemeLeaf ExtLeaf RGLeaf specLeafG)
open Lvm6.Params17BS (mchgDrawC mchgDrawKq queryT)
open Lvm6.Whir (drawDig)
open scoped NNReal ENNReal

/-! ## 1. Basic `FullBad`, `trunBip`, and `openAllBip_rest` helpers -/

theorem notStateHit_of_notFullBad {L : Log} (h : ¬ FullBad L) : ¬ StateHit L := by
  rintro ⟨i, j, hij, hj, hs⟩
  refine not_inWins_of_not_fullBad h hij (List.getElem?_eq_getElem (by omega))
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

theorem trunBip_commit_tag228 {ht w : ℕ} {k : VerifierProgram Bool} {st : Digest} {buf : List UInt8}
    {caps : List CapI} {body : List UInt8} {h H : List Ev}
    (hT : trunBip S .tag228 L (.commit ht w k) st buf caps body h = some (true, H)) :
    trunBip S .tag228 L k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w)) (h ++ [.commit ht w (wordOfP17 S L (S.capI ht w body))]) =
      some (true, H) := by
  rw [trunBip] at hT
  split_ifs at hT with h1
  · simp at hT
  · exact hT

theorem trunBip_commit_mchg {ht w : ℕ} {k : VerifierProgram Bool} {st : Digest} {buf : List UInt8}
    {caps : List CapI} {body : List UInt8} {h H : List Ev}
    (hT : trunBip S .mchg L (.commit ht w k) st buf caps body h = some (true, H)) :
    let buf' := buf ++ body.take (S.capBytes ht w)
    let body' := body.drop (S.capBytes ht w)
    trunBip S .mchg L k st buf' (caps ++ [S.capI ht w body]) body'
      (h ++ [.commit ht w (wordOfMchg S (L.take (sepIdx L st (commitSepBuf S k buf' body' (nReads h)))) caps.length (S.capI ht w body))]) =
      some (true, H) := by
  rw [trunBip] at hT
  split_ifs at hT with h1
  · simp at hT
  · exact hT

theorem trunBip_query {i : ℕ} {ps : List ℕ} {k : _} {st : Digest} {buf : List UInt8}
    {caps : List CapI} {body : List UInt8} {h H : List Ev}
    (hT : trunBip S m L (.query i ps k) st buf caps body h = some (true, H)) :
    ∃ ci rows rest, caps[i]? = some ci ∧ (openAllBip S m i ci ps body).runLog L = some (some (rows, rest)) ∧
      trunBip S m L (k rows) st buf caps rest (h ++ [.query rows]) = some (true, H) := by
  rw [trunBip] at hT
  cases hc : caps[i]? with
  | none => rw [hc] at hT; simp at hT
  | some ci =>
    rw [hc] at hT
    cases ho : (openAllBip S m i ci ps body).runLog L with
    | none => simp only [ho, Option.bind_none, reduceCtorEq] at hT
    | some r =>
      rcases r with _ | ⟨rows, rest⟩
      · simp only [ho, Option.bind_some, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true,
          false_and] at hT
      · simp only [ho, Option.bind_some] at hT
        exact ⟨ci, rows, rest, rfl, ho, hT⟩

theorem climbMchg_rest (tree ht : ℕ) :
    ∀ (n level : ℕ) (d : Digest) (q : ℕ) (body : List UInt8) (top : Digest) (rest : List UInt8),
    (climbMchg tree ht level n d q body).runLog L = some (some (top, rest)) → rest = body.drop (32 * n) := by
  intro n
  induction n with
  | zero =>
    intro level d q body top rest h
    simp only [climbMchg, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | succ n ih =>
    intro level d q body top rest h
    rw [climbMchg] at h
    by_cases hl : body.length < 32
    · rw [ite_eq_left hl] at h; simp [OProg.runLog] at h
    · rw [ite_eq_right hl, OProg.runLog] at h
      cases hf : L.find? (fun e => decide (e.1 = Lvm6.FocusWire.pathQueryMchg tree (ht - 1 - level) (q / 2) d (dg body) (q % 2))) with
      | none => rw [hf] at h; simp at h
      | some e =>
        rw [hf, Option.bind_some] at h
        rw [ih (level + 1) _ _ _ _ _ h, List.drop_drop]
        congr 1; ring

theorem openOneBip_rest (tree : ℕ) (ci : CapI) (p : ℕ) (body rest : List UInt8) (row : List K)
    (h : (openOneBip S m tree ci p body).runLog L = some (some (row, rest))) :
    rest = body.drop (S.lb ci + 32 * (ci.ht - ci.lv)) := by
  cases m with
  | tag228 => exact Lvm6.X.openOne_rest S L ci p body rest row h
  | mchg =>
    rw [openOneBip] at h
    by_cases hl : body.length < S.lb ci
    · rw [ite_eq_left hl] at h; simp [OProg.runLog] at h
    · rw [ite_eq_right hl, OProg.runLog] at h
      cases hf : L.find? (fun e => decide (e.1 = Lvm6.FocusWire.leafQueryMchg tree (p % 2 ^ ci.ht) (body.take (S.lb ci)))) with
      | none => rw [hf] at h; simp at h
      | some e =>
        rw [hf, Option.bind_some, OProgFacts.runLog_bind] at h
        cases hcl : (climbMchg tree ci.ht 0 (ci.ht - ci.lv) e.2 (p % 2 ^ ci.ht) (body.drop (S.lb ci))).runLog L with
        | none => rw [hcl] at h; simp at h
        | some r =>
          rw [hcl, Option.bind_some] at h
          rcases r with _ | ⟨top, rest'⟩
          · simp [OProg.runLog] at h
          · simp only [OProg.runLog] at h
            have hr := climbMchg_rest L tree ci.ht _ 0 _ _ _ _ _ hcl
            by_cases hcap : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top
            · rw [ite_eq_left hcap] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.2, hr, List.drop_drop]
            · rw [ite_eq_right hcap] at h
              simp at h

theorem openAllBip_rest (tree : ℕ) (ci : CapI) :
    ∀ (ps : List ℕ) (body rest : List UInt8) (rows : List (List K)),
    (openAllBip S m tree ci ps body).runLog L = some (some (rows, rest)) →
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
    cases h1 : (openOneBip S m tree ci p body).runLog L with
    | none => simp [h1] at h
    | some r =>
      rw [h1, Option.bind_some] at h
      rcases r with _ | ⟨row, rest₁⟩
      · simp [OProg.runLog] at h
      · simp only at h
        rw [OProgFacts.runLog_bind] at h
        cases h2 : (openAllBip S m tree ci ps rest₁).runLog L with
        | none => simp [h2] at h
        | some r' =>
          rw [h2, Option.bind_some] at h
          rcases r' with _ | ⟨rs, rest₂⟩
          · simp [OProg.runLog] at h
          · simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.2, ih rest₁ rest₂ rs h2, openOneBip_rest S m L tree ci p body rest₁ row h1,
              List.drop_drop, List.length_cons]
            congr 1; ring

end TrunBip

/-- Commitment record of a legacy P17 cap at `π` offset `c.2.2`, under `wordOfP17`. -/
def capEntP17 (S : Scheme) (L : Log) (π : Proof) (c : ℕ × ℕ × ℕ) :
    ℕ × ℕ × LeanVM.Protocol.Compile.Word :=
  (c.1, c.2.1, wordOfP17 S L (S.capI c.1 c.2.1 (π.data.toList.drop c.2.2)))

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
  · rw [V.hdr6, ite_eq_left hs] at hE
    refine ⟨?_, hs⟩
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hr
    cases hr
    rfl
  · rw [V.hdr6, ite_eq_right hs] at hE
    cases hE

theorem ExBip_ok {S : Scheme} {modeX : S.Stmt → BipMode} {c : Digest} {π : Proof} {L : Log}
    {x : S.Stmt} {h : List Ev}
    (hE : ExBip S modeX (fun _ x h => (x, h)) c π L = some (x, h)) : S.ok c x = true := by
  unfold ExBip at hE
  rcases hh : S.hdr π with _ | ⟨x', body⟩
  · rw [hh] at hE; cases hE
  · rw [hh] at hE; dsimp only at hE
    by_cases hp : S.preOk c x' = true
    · rw [ite_eq_left hp] at hE
      obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
      split_ifs at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      simp only [Scheme.preOk, Bool.and_eq_true] at hp
      exact hp.1
    · rw [ite_eq_right hp] at hE; cases hE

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
  · rw [V.hdr6, ite_eq_left hs] at hE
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
  · rw [V.hdr6, ite_eq_right hs] at hE; cases hE

theorem trunBip_front (S : Scheme) (hc : ∀ a, S.chal a = Lvm.FS.chalOf a) (sh : Shape)
    (π : Proof) (L : Log) (t : ℕ → ℕ) :
    ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List ℕ) (P o b : ℕ) (st : Digest) (buf : List UInt8)
      (caps : List CapI) (body : List UInt8) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (nReads h + k) = ws.getD k 8) →
    RS sh π L P o b st buf body h → P ≤ (msgs6 sh).length →
    (msgs6 sh).drop P = msgsOp S.capOf S.occ t (caps.map shp) ws o b os →
    contigOp S.capOf (caps.map shp) ws b os = true →
    trunBip S .tag228 L p st buf caps body h = some (true, h') →
    ChainHist sh π L h' ∧
      commits h' = commits h ++ (capsOp S.capOf S.occ t (caps.map shp) ws o os).map (capEntP17 S L π) ∧
      ∃ evs, h' = h ++ evs ∧ List.Forall₂ (EvSrc S sh π L) (srcsOp S.capOf S.occ t (caps.map shp) ws o P os) evs := by
  intro p
  induction p with
  | ret r =>
    intro os ws P o b st buf caps body h h' hF _ _ hR hP _ _ hT
    have hos : os = [] := hF
    subst hos
    have hH := trunBip_ret S .tag228 L hT
    subst hH
    refine ⟨fun j hj => ?_, by simp [capsOp], [], by simp, by simp [srcsOp]⟩
    obtain ⟨a, ha1, ha2⟩ := hR.hist j hj
    have := hR.len
    exact ⟨a, ha1, ha2, by simp only [nCh6]; omega⟩
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT; exact (trunBip_fail S .tag228 L hT).elim
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ hF; exact hF.elim
  | read k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .rd := by simpa using h1
      subst ho
      have hT' := trunBip_read S .tag228 L hT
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
      obtain ⟨e, hf, hT'⟩ := trunBip_sample S .tag228 L hT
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
      have hT' := trunBip_commit_tag228 S L hT
      have hcb : S.capBytes ht w = 32 * 2 ^ S.capOf ht w := rfl
      rw [hcb] at hT'
      have hR' := hR.absorb (32 * 2 ^ S.capOf ht w)
        (h ++ [Ev.commit ht w (wordOfP17 S L (S.capI ht w body))]) (samples_commit _ _ _ _)
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.commit ht w (wordOfP17 S L (S.capI ht w body))]) + j) =
          ws.getD j 8 := by
        intro j; rw [Lvm.FS.nReads_commit]; exact hw j
      have hs : (caps ++ [S.capI ht w body]).map shp = caps.map shp ++ [(ht, w, S.capOf ht w)] := by
        rw [List.map_append]; rfl
      obtain ⟨e1, e2, evs, e3, e4⟩ := ih os ws P _ _ st _ _ _ _ h' h2 hQ hw' hR' hP
        (by rw [hm, hs]; rfl) (by rw [← hct, hs]; rfl) hT'
      rw [hs] at e4
      refine ⟨e1, ?_, Ev.commit ht w (wordOfP17 S L (S.capI ht w body)) :: evs,
        by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc, hs, hR.body]
      simp [commits, capsOp, capEntP17]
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
      obtain ⟨ci, rows, rest, hci, ho, hT'⟩ := trunBip_query S .tag228 L hT
      have hrest := openAllBip_rest S .tag228 L i ci ps body rest rows ho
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
    capEntP17 (schemeOf prog P17 vk) L π (ht6 i, zp6 i + occ6 i, 8 * (capW6 i - 5)) =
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
  simp only [capEntP17, hci]
  congr 2
  funext p
  have hdec : ∀ b : List UInt8, (schemeOf prog P17 vk).decK (b.take 8) = decLE (b.take 8) := fun b => by
    show Lvm.FS.kOfBytes (b.take 8) = decLE (b.take 8)
    rw [Lvm6.X.kOfBytes_decLE, List.take_take, Nat.min_self]
  rw [← projectedRowT_eq_wordOfP17 (schemeOf prog P17 vk) hnd hdec hlt hoc',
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
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trunBip_front (schemeOf (prog6 Φ) P17 vk) (fun _ => rfl)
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

/-! ## 3. Shape-B MCHG-Merkle history (`sepChainIdx`, `rowsBMchg`, `front_histB_mchg`) -/

/-- Exact FS chain position of the bind (`.smp`) query immediately following commitment `i ∈ {0, 1, 2}`
at Shape B (`A3b` + Phase-B Front Pack, `nChB = 383`). -/
def sepChainIdx : ℕ → ℕ
  | 0 => 2
  | 1 => 261
  | _ => 310

/-- Level `i`'s rows at shape B under MCHG-Merkle (`projectedRowMchg`) frozen at log prefix `Lc`. -/
def rowsBMchg (i : ℕ) (Lc : Log) (cap : List Digest) (p : ℕ) : List K :=
  projectedRowMchg i (XB.htB i) 0 (XB.occB i) Lc cap p

/-- Index in `L` of the tag-3 FS entry whose answer is `a`. -/
def sepIdxOf (L : Log) (a : Digest) : ℕ :=
  L.findIdx fun e => decide (qTag e.1 = 3 ∧ e.2 = a)


/-- Every `.cap` in `os` is followed by `.smp` or `.rd :: .smp` (the latter for `A3b` `commitB`). -/
def capNextSmpOk : List Op → Bool
  | [] => true
  | .cap _ _ :: .smp :: os => capNextSmpOk os
  | .cap _ _ :: .rd :: .smp :: os => capNextSmpOk os
  | .cap _ _ :: _ => false
  | _ :: os => capNextSmpOk os

/-- Commitment descriptors `(ht, wd, off, sepP, treeIdx)` along `os`. -/
def capSepOp (cO occ : ℕ → ℕ → ℕ) (t : ℕ → ℕ) :
    List (ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ → List Op → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | _, _, _, _, [] => []
  | cs, ws, o, P, .rd :: os => capSepOp cO occ t cs ws.tail (o + ws.getD 0 8) P os
  | cs, ws, o, P, .smp :: os => capSepOp cO occ t cs ws o (P + 1) os
  | cs, ws, o, P, .cap ht w :: os =>
      (ht, w, o, P + 1, cs.length) ::
        capSepOp cO occ t (cs ++ [(ht, w, cO ht w)]) ws (o + 32 * 2 ^ cO ht w) P os
  | cs, ws, o, P, .opn i :: os => capSepOp cO occ t cs ws (o + opnB occ t cs i) P os

theorem capNextSmp_P17B_ok : capNextSmpOk (opsOf (levsB P17B) (sched6B P17B)) = true := by
  decide +kernel

theorem capSepB_ok :
    capSepOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) XB.tPB [] (V.widths (sched6B P17B)) 824 1
      (opsOf (levsB P17B) (sched6B P17B)) =
      (List.range 3).map (fun i => (XB.htB i, XB.zpB i + XB.occB i, 8 * (XB.capWB i - 5), sepChainIdx i, i)) := by
  decide +kernel

/-- Commitment record of an MCHG cap descriptor `(ht, wd, off, sepP, tree)` frozen at `sepIdxOf L aSep`. -/
def capEntMchg (S : Scheme) (L : Log) (π : Proof) (c : ℕ × ℕ × ℕ × ℕ × ℕ) :
    ℕ × ℕ × LeanVM.Protocol.Compile.Word :=
  let aSep := (fmAns (XB.fsQB π) zeroDL L c.2.2.2.1).getD default
  (c.1, c.2.1, wordOfMchg S (L.take (sepIdxOf L aSep)) c.2.2.2.2 (S.capI c.1 c.2.1 (π.data.toList.drop c.2.2.1)))

theorem sepIdx_eq_sepIdxOf {L : Log} (hnd : (L.map Prod.snd).Nodup)
    {q : ByteArray} {e : ByteArray × Digest}
    (hf : L.find? (fun e' => decide (e'.1 = q)) = some e) (htag : qTag q = 3) :
    L.findIdx (fun e' => decide (e'.1 = q)) = sepIdxOf L e.2 ∧
      L.findIdx? (fun e' => decide (qTag e'.1 = 3 ∧ e'.2 = e.2)) = some (sepIdxOf L e.2) ∧
      sepIdxOf L e.2 < L.length := by
  obtain ⟨hp, j, hj, hLj, hmin⟩ := List.find?_eq_some_iff_getElem.mp hf
  have heq : e.1 = q := of_decide_eq_true hp
  have hf1 : L.findIdx? (fun e' => decide (e'.1 = q)) = some j := by
    rw [List.findIdx?_eq_some_iff_getElem]
    exact ⟨hj, by rw [hLj]; exact hp, fun k hk => by
      have hm := hmin k hk
      cases h : decide (L[k].1 = q) <;> simp [h] at hm ⊢⟩
  have hi1 : L.findIdx (fun e' => decide (e'.1 = q)) = j := by
    have := List.findIdx?_eq_some_iff_findIdx_eq.mp hf1
    exact this.2
  have hf2 : L.findIdx? (fun e' => decide (qTag e'.1 = 3 ∧ e'.2 = e.2)) = some j := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hj, ?_, fun k hk => ?_⟩
    · rw [hLj, heq]; exact decide_eq_true ⟨htag, rfl⟩
    · simp only [decide_eq_true_eq, not_and]
      intro _ he2
      have hkl : k < L.length := lt_trans hk hj
      have hne : L[k].2 ≠ L[j].2 := by
        intro hEq
        have hinj := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨k, by simpa using hkl⟩)
          (a₂ := ⟨j, by simpa using hj⟩) (by simpa using hEq)
        have : k = j := congrArg Fin.val hinj
        omega
      rw [hLj] at hne
      exact hne he2
  have hi2 : sepIdxOf L e.2 = j := (List.findIdx?_eq_some_iff_findIdx_eq.mp hf2).2
  exact ⟨hi1.trans hi2.symm, by rwa [hi2], by omega⟩

theorem trunBip_frontB_mchg (S : Scheme) (hc : ∀ a, S.chal a = Lvm.FS.chalOf a) (π : Proof)
    (L : Log) (hnd : (L.map Prod.snd).Nodup) (t : ℕ → ℕ) :
    ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List ℕ) (P o b : ℕ) (st : Digest) (buf : List UInt8)
      (caps : List CapI) (body : List UInt8) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (nReads h + k) = ws.getD k 8) →
    XB.RSB π L P o b st buf body h → P ≤ XB.msgsB.length →
    XB.msgsB.drop P = msgsOp S.capOf S.occ t (caps.map shp) ws o b os →
    contigOp S.capOf (caps.map shp) ws b os = true →
    capNextSmpOk os = true →
    (segLensOp S.capOf ws b os).all (fun n => decide (qTagLen n = 3)) = true →
    trunBip S .mchg L p st buf caps body h = some (true, h') →
    XB.ChainHistB π L h' ∧
      (∀ c ∈ capSepOp S.capOf S.occ t (caps.map shp) ws o P os,
        ∃ aSep, fmAns (XB.fsQB π) zeroDL L c.2.2.2.1 = some aSep ∧
          L.findIdx? (fun e => decide (qTag e.1 = 3 ∧ e.2 = aSep)) = some (sepIdxOf L aSep) ∧
          sepIdxOf L aSep < L.length) ∧
      commits h' = commits h ++ (capSepOp S.capOf S.occ t (caps.map shp) ws o P os).map (capEntMchg S L π) ∧
      ∃ evs, h' = h ++ evs ∧ List.Forall₂ (XB.EvSrcB S π L) (srcsOp S.capOf S.occ t (caps.map shp) ws o P os) evs := by
  intro p
  induction p with
  | ret r =>
    intro os ws P o b st buf caps body h h' hF _ _ hR hP _ _ _ _ hT
    have hos : os = [] := hF
    subst hos
    have hH := trunBip_ret S .mchg L hT
    subst hH
    refine ⟨fun j hj => ?_, fun _ hc => by simp [capSepOp] at hc, by simp [capSepOp], [], by simp, by simp [srcsOp]⟩
    obtain ⟨a, ha1, ha2⟩ := hR.hist j hj
    have := hR.len
    exact ⟨a, ha1, ha2, by simp only [XB.nChB]; omega⟩
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT; exact (trunBip_fail S .mchg L hT).elim
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ hF; exact hF.elim
  | read k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hnx hseg hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .rd := by simpa using h1
      subst ho
      have hT' := trunBip_read S .mchg L hT
      have h0 : S.rw (nReads h) = ws.getD 0 8 := by simpa using hw 0
      rw [h0] at hT'
      have hw' : ∀ j, S.rw (nReads (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))]) + j) =
          ws.tail.getD j 8 := by
        intro j
        rw [Len.getD_tail, ← hw (j + 1), Lvm.FS.nReads_read, Nat.add_assoc, Nat.add_comm 1 j]
      have hR' := hR.absorb (ws.getD 0 8) (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))])
        (samples_read _ _)
      obtain ⟨e1, esep, e2, evs, e3, e4⟩ := ih _ os ws.tail P _ _ st _ caps _ _ h' (h2 _) (hQ _) hw' hR' hP
        (by rw [hm]; rfl) (by rw [← hct]; rfl) hnx hseg hT'
      refine ⟨e1, esep, ?_, Ev.read (S.decE (body.take (ws.getD 0 8))) :: evs, by rw [e3, List.append_assoc]; rfl,
        List.Forall₂.cons ?_ e4⟩
      · rw [e2, commits_snoc]; simp [commits, capSepOp]
      · show _ = _; rw [hR.body]
  | sample k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hnx hseg hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .smp := by simpa using h1
      subst ho
      obtain ⟨e, hf, hT'⟩ := trunBip_sample S .mchg L hT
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
      simp only [segLensOp, List.all_cons, Bool.and_eq_true] at hseg
      obtain ⟨e1, esep, e2, evs, e3, e4⟩ := ih _ os ws (P + 1) o 0 e.2 [] caps body _ h' (h2 _) (hQ _) hw' hR'
        (by omega) hm2 (by rw [← hct]; rfl) hnx hseg.2 hT'
      refine ⟨e1, esep, ?_, Ev.sample (S.chal e.2) :: evs, by rw [e3, List.append_assoc]; rfl,
        List.Forall₂.cons ⟨e.2, hfm, hc _⟩ e4⟩
      rw [e2, commits_snoc]; simp [commits, capSepOp]
  | commit ht w k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hnx hseg hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .cap ht w := by simpa using h1
      subst ho
      cases os with
      | nil => simp [capNextSmpOk] at hnx
      | cons o2 os2 =>
        cases o2 with
        | smp =>
          have hT' := trunBip_commit_mchg S L hT
          dsimp only at hT'
          have hcb : S.capBytes ht w = 32 * 2 ^ S.capOf ht w := rfl
          rw [hcb] at hT'
          set buf' := buf ++ body.take (32 * 2 ^ S.capOf ht w)
          set body' := body.drop (32 * 2 ^ S.capOf ht w)
          -- `k` follows `.smp :: os2` and `trunBip ... k ... = some (true, h')`, so `k` MUST be `.sample k'`!
          have hkSmp : ∃ k', k = .sample k' := by
            cases k with
            | sample k' => exact ⟨k', rfl⟩
            | fail => exact (trunBip_fail S .mchg L hT').elim
            | ret _ => simp [Follows] at h2
            | grind _ _ => exact h2.elim
            | read _ => simp [Follows] at h2
            | commit _ _ _ => simp [Follows] at h2
            | query _ _ _ => simp [Follows] at h2
          obtain ⟨k', hkEq⟩ := hkSmp
          have hcsb : commitSepBuf S k buf' body' (nReads h) = buf' := by rw [hkEq]; rfl
          rw [hcsb] at hT'
          have hT_smp : trunBip S .mchg L (.sample k') st buf' (caps ++ [S.capI ht w body]) body'
              (h ++ [Ev.commit ht w (wordOfMchg S (L.take (sepIdx L st buf')) caps.length (S.capI ht w body))]) =
              some (true, h') := hkEq ▸ hT'
          obtain ⟨eSep, hfSep, _⟩ := trunBip_sample S .mchg L hT_smp
          have hs : (caps ++ [S.capI ht w body]).map shp = caps.map shp ++ [(ht, w, S.capOf ht w)] := by
            rw [List.map_append]; rfl
          have hR' := hR.absorb (32 * 2 ^ S.capOf ht w)
            (h ++ [Ev.commit ht w (wordOfMchg S (L.take (sepIdx L st buf')) caps.length (S.capI ht w body))])
            (samples_commit _ _ _ _)
          have hm' : XB.msgsB.drop P = (o + 32 * 2 ^ S.capOf ht w - (b + 32 * 2 ^ S.capOf ht w),
              b + 32 * 2 ^ S.capOf ht w) ::
              msgsOp S.capOf S.occ t (caps.map shp ++ [(ht, w, S.capOf ht w)]) ws
                (o + 32 * 2 ^ S.capOf ht w) 0 os2 := by
            simpa [msgsOp] using hm
          obtain ⟨hm1, _⟩ := XB.msgs_consB hm'
          have hfmSep : fmAns (XB.fsQB π) zeroDL L (P + 1) = some eSep.2 := by
            simp only [fmAns, hR'.fm, Option.bind_some]
            rw [XB.fsQB_msg hm1, ← hR'.buf, hfSep]; rfl
          have hseg' : qTagLen (32 + (b + 32 * 2 ^ S.capOf ht w)) = 3 := by
            simp only [segLensOp, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hseg
            exact hseg.1
          have hbufLen : buf'.length = b + 32 * 2 ^ S.capOf ht w := by
            have hblen : 32 * 2 ^ S.capOf ht w ≤ body.length := by
              rw [trunBip] at hT; split_ifs at hT with hlt
              · simp at hT
              · exact Nat.le_of_not_lt hlt
            have hbuf_orig : buf.length = b := by
              have hrb := congrArg List.length hR.buf
              have hle : o ≤ π.data.size := by
                have hbd := congrArg List.length hR.body
                simp only [List.length_drop, Array.length_toList] at hbd
                have hpos : 0 < 32 * 2 ^ S.capOf ht w := by have := Nat.two_pow_pos (S.capOf ht w); omega
                omega
              simp only [List.length_take, List.length_drop, Array.length_toList] at hrb
              have := hR.bo; omega
            simp only [buf', List.length_append, List.length_take, Nat.min_eq_left hblen, hbuf_orig]
          have hqTagSep : qTag (toQ (st.toList ++ buf')) = 3 := by
            unfold qTag
            rw [size_toQ, List.length_append, Vector.length_toList, hbufLen]
            exact hseg'
          obtain ⟨hSepEq, hFindSep, hSepLt⟩ := sepIdx_eq_sepIdxOf hnd hfSep hqTagSep
          have hsepIdx : sepIdx L st buf' = sepIdxOf L eSep.2 := hSepEq
          have hw' : ∀ j, S.rw (nReads (h ++ [Ev.commit ht w
              (wordOfMchg S (L.take (sepIdx L st buf')) caps.length (S.capI ht w body))]) + j) = ws.getD j 8 := by
            intro j; rw [Lvm.FS.nReads_commit]; exact hw j
          have hnx' : capNextSmpOk (.smp :: os2) = true := by simpa [capNextSmpOk] using hnx
          obtain ⟨e1, esep, e2, evs, e3, e4⟩ := ih (.smp :: os2) ws P _ _ st buf' _ _ _ h' h2 hQ hw' hR' hP
            (by rw [hm, hs]; rfl) (by rw [← hct, hs]; rfl) hnx' (by simpa [segLensOp] using hseg) hT'
          rw [hs] at e4 esep
          refine ⟨e1, ?_, ?_,
            Ev.commit ht w (wordOfMchg S (L.take (sepIdx L st buf')) caps.length (S.capI ht w body)) :: evs,
            by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
          · intro c hc'
            simp only [capSepOp, List.mem_cons] at hc'
            rcases hc' with rfl | hc'
            · exact ⟨eSep.2, hfmSep, hFindSep, hSepLt⟩
            · exact esep c hc'
          · rw [e2, commits_snoc, hs, hR.body]
            simp only [commits, capSepOp, List.map_cons, List.append_assoc, List.singleton_append,
              capEntMchg, hfmSep, Option.getD_some, hsepIdx, List.length_map]
        | rd =>
          cases os2 with
          | nil => simp [capNextSmpOk] at hnx
          | cons o3 os3 =>
            cases o3 with
            | smp =>
              have hT' := trunBip_commit_mchg S L hT
              dsimp only at hT'
              have hcb : S.capBytes ht w = 32 * 2 ^ S.capOf ht w := rfl
              rw [hcb] at hT'
              set buf' := buf ++ body.take (32 * 2 ^ S.capOf ht w)
              set body' := body.drop (32 * 2 ^ S.capOf ht w)
              have hkRd : ∃ k1, k = .read k1 := by
                cases k with
                | read k1 => exact ⟨k1, rfl⟩
                | fail => exact (trunBip_fail S .mchg L hT').elim
                | ret _ => simp [Follows] at h2
                | grind _ _ => exact h2.elim
                | sample _ => simp [Follows] at h2
                | commit _ _ _ => simp [Follows] at h2
                | query _ _ _ => simp [Follows] at h2
              obtain ⟨k1, hkEq⟩ := hkRd
              have h0 : S.rw (nReads h) = ws.getD 0 8 := by simpa using hw 0
              have hcsb : commitSepBuf S k buf' body' (nReads h) = buf' ++ body'.take (ws.getD 0 8) := by
                rw [hkEq, commitSepBuf, h0]
              rw [hcsb] at hT'
              set buf'' := buf' ++ body'.take (ws.getD 0 8)
              set h1c := h ++ [Ev.commit ht w (wordOfMchg S (L.take (sepIdx L st buf'')) caps.length (S.capI ht w body))]
              have hT_rd : trunBip S .mchg L (.read k1) st buf' (caps ++ [S.capI ht w body]) body' h1c =
                  some (true, h') := hkEq ▸ hT'
              have hT_afterRd := trunBip_read S .mchg L hT_rd
              have hnr1 : S.rw (nReads h1c) = ws.getD 0 8 := by
                rw [show nReads h1c = nReads h from Lvm.FS.nReads_commit _ _ _ _]; exact h0
              rw [hnr1] at hT_afterRd
              have h2' : Follows (k1 (S.decE (body'.take (ws.getD 0 8)))) (.smp :: os3) := by
                rw [hkEq] at h2; exact h2.2 _
              have hkSmp2 : ∃ k2, k1 (S.decE (body'.take (ws.getD 0 8))) = .sample k2 := by
                cases hk : k1 (S.decE (body'.take (ws.getD 0 8))) with
                | sample k2 => exact ⟨k2, rfl⟩
                | fail => rw [hk] at hT_afterRd; exact (trunBip_fail S .mchg L hT_afterRd).elim
                | ret _ => rw [hk] at h2'; simp [Follows] at h2'
                | grind _ _ => rw [hk] at h2'; exact h2'.elim
                | read _ => rw [hk] at h2'; simp [Follows] at h2'
                | commit _ _ _ => rw [hk] at h2'; simp [Follows] at h2'
                | query _ _ _ => rw [hk] at h2'; simp [Follows] at h2'
              obtain ⟨k2, hk2Eq⟩ := hkSmp2
              have hT_smp : trunBip S .mchg L (.sample k2) st buf'' (caps ++ [S.capI ht w body])
                  (body'.drop (ws.getD 0 8)) (h1c ++ [.read (S.decE (body'.take (ws.getD 0 8)))]) =
                  some (true, h') := hk2Eq ▸ hT_afterRd
              obtain ⟨eSep, hfSep, _⟩ := trunBip_sample S .mchg L hT_smp
              have hs : (caps ++ [S.capI ht w body]).map shp = caps.map shp ++ [(ht, w, S.capOf ht w)] := by
                rw [List.map_append]; rfl
              have hR' := hR.absorb (32 * 2 ^ S.capOf ht w) h1c (samples_commit _ _ _ _)
              have hR'' := hR'.absorb (ws.getD 0 8) (h1c ++ [.read (S.decE (body'.take (ws.getD 0 8)))])
                (samples_read _ _)
              have hm' : XB.msgsB.drop P = (o + 32 * 2 ^ S.capOf ht w + ws.getD 0 8 -
                  (b + 32 * 2 ^ S.capOf ht w + ws.getD 0 8),
                  b + 32 * 2 ^ S.capOf ht w + ws.getD 0 8) ::
                  msgsOp S.capOf S.occ t (caps.map shp ++ [(ht, w, S.capOf ht w)]) ws.tail
                    (o + 32 * 2 ^ S.capOf ht w + ws.getD 0 8) 0 os3 := by
                simpa [msgsOp] using hm
              obtain ⟨hm1, _⟩ := XB.msgs_consB hm'
              have hfmSep : fmAns (XB.fsQB π) zeroDL L (P + 1) = some eSep.2 := by
                simp only [fmAns, hR''.fm, Option.bind_some]
                rw [XB.fsQB_msg hm1, ← hR''.buf, hfSep]; rfl
              have hseg' : qTagLen (32 + (b + 32 * 2 ^ S.capOf ht w + ws.getD 0 8)) = 3 := by
                simp only [segLensOp, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hseg
                exact hseg.1
              have hbufLen : buf''.length = b + 32 * 2 ^ S.capOf ht w + ws.getD 0 8 := by
                have hblen : 32 * 2 ^ S.capOf ht w ≤ body.length := by
                  rw [trunBip] at hT; split_ifs at hT with hlt
                  · simp at hT
                  · exact Nat.le_of_not_lt hlt
                have hblen2 : ws.getD 0 8 ≤ body'.length := by
                  rw [trunBip] at hT_rd; rw [hnr1] at hT_rd; split_ifs at hT_rd with hlt
                  · simp at hT_rd
                  · exact Nat.le_of_not_lt hlt
                have hbuf_orig : buf.length = b := by
                  have hrb := congrArg List.length hR.buf
                  have hle : o ≤ π.data.size := by
                    have hbd := congrArg List.length hR.body
                    simp only [List.length_drop, Array.length_toList] at hbd
                    have hpos : 0 < 32 * 2 ^ S.capOf ht w := by have := Nat.two_pow_pos (S.capOf ht w); omega
                    omega
                  simp only [List.length_take, List.length_drop, Array.length_toList] at hrb
                  have := hR.bo; omega
                simp only [buf'', buf', List.length_append, List.length_take,
                  Nat.min_eq_left hblen, Nat.min_eq_left hblen2, hbuf_orig]
              have hqTagSep : qTag (toQ (st.toList ++ buf'')) = 3 := by
                unfold qTag
                rw [size_toQ, List.length_append, Vector.length_toList, hbufLen]
                exact hseg'
              obtain ⟨hSepEq, hFindSep, hSepLt⟩ := sepIdx_eq_sepIdxOf hnd hfSep hqTagSep
              have hsepIdx : sepIdx L st buf'' = sepIdxOf L eSep.2 := hSepEq
              have hw' : ∀ j, S.rw (nReads h1c + j) = ws.getD j 8 := by
                intro j; rw [show nReads h1c = nReads h from Lvm.FS.nReads_commit _ _ _ _]; exact hw j
              have hnx' : capNextSmpOk (.rd :: .smp :: os3) = true := by simpa [capNextSmpOk] using hnx
              obtain ⟨e1, esep, e2, evs, e3, e4⟩ := ih (.rd :: .smp :: os3) ws P _ _ st buf' _ _ _ h' h2 hQ hw' hR' hP
                (by rw [hm, hs]; rfl) (by rw [← hct, hs]; rfl) hnx' (by simpa [segLensOp] using hseg) hT'
              rw [hs] at e4 esep
              refine ⟨e1, ?_, ?_,
                Ev.commit ht w (wordOfMchg S (L.take (sepIdx L st buf'')) caps.length (S.capI ht w body)) :: evs,
                by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
              · intro c hc'
                simp only [capSepOp, List.mem_cons] at hc'
                rcases hc' with rfl | hc'
                · exact ⟨eSep.2, hfmSep, hFindSep, hSepLt⟩
                · exact esep c hc'
              · rw [e2, commits_snoc, hs, hR.body]
                simp only [commits, capSepOp, List.map_cons, List.append_assoc, List.singleton_append,
                  capEntMchg, hfmSep, Option.getD_some, hsepIdx, List.length_map]
            | rd => simp [capNextSmpOk] at hnx
            | cap _ _ => simp [capNextSmpOk] at hnx
            | opn _ => simp [capNextSmpOk] at hnx
        | cap _ _ => simp [capNextSmpOk] at hnx
        | opn _ => simp [capNextSmpOk] at hnx
  | query i ps k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hnx hseg hT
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
      obtain ⟨ci, rows, rest, hci, ho, hT'⟩ := trunBip_query S .mchg L hT
      have hrest := openAllBip_rest S .mchg L i ci ps body rest rows ho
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
      obtain ⟨e1, esep, e2, evs, e3, e4⟩ := ih rows os ws P _ 0 st buf caps rest _ h' (h2 rows) (hq2 rows) hw' hR'
        hP (by rw [hm, msgsOp, hn]) hct hnx hseg hT'
      rw [← hn] at e4
      refine ⟨e1, by simpa [capSepOp, hn] using esep, ?_, Ev.query rows :: evs,
        by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
      rw [e2, commits_snoc]
      simp [commits, capSepOp, hn]

section ShapeBMchg

variable (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

theorem capEntB_mchg (x : List UInt8) (L : Log) (π : Proof) {i : ℕ} (hi : i < 3) :
    capEntMchg ((schemeBU Φ vk P₂ ok₂).atS x) L π
        (XB.htB i, XB.zpB i + XB.occB i, 8 * (XB.capWB i - 5), sepChainIdx i, i) =
      (XB.htB i, XB.zpB i + XB.occB i,
        fun p => List.replicate (XB.zpB i) 0 ++
          rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB π) zeroDL L (sepChainIdx i)).getD default)))
            (XB.capB π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := XB.levDB hi
  have hcO' : ((schemeBU Φ vk P₂ ok₂).atS x).capOf (XB.htB i) (XB.zpB i + XB.occB i) = 0 := hcO
  have hoc' : ((schemeBU Φ vk P₂ ok₂).atS x).occ (XB.htB i) (XB.zpB i + XB.occB i) = XB.occB i := hoc
  have hH : XB.htB i = mchgTreeHt i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
  have hHpos : 0 < XB.htB i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
  have hci : ((schemeBU Φ vk P₂ ok₂).atS x).capI (XB.htB i) (XB.zpB i + XB.occB i)
      (π.data.toList.drop (8 * (XB.capWB i - 5))) = ⟨XB.htB i, XB.zpB i + XB.occB i, 0, XB.capB π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]; rfl
  simp only [capEntMchg, hci]
  congr 2
  funext p
  have hdec : ∀ b : List UInt8, ((schemeBU Φ vk P₂ ok₂).atS x).decK (b.take 8) = decLE (b.take 8) := fun b => by
    show Lvm.FS.kOfBytes (b.take 8) = decLE (b.take 8)
    rw [Lvm6.X.kOfBytes_decLE, List.take_take, Nat.min_self]
  rw [← projectedRowMchg_eq_wordOfMchg ((schemeBU Φ vk P₂ ok₂).atS x) hi hH hHpos hdec hoc',
    rowsBMchg, projectedRowMchg, projectedRowMchg, List.replicate_zero, List.nil_append]

theorem exBip_runB {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExBip (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take 824 ∧ ∃ a₁, fmAns (XB.fsQB π) zeroDL L 1 = some a₁ ∧
      trunBip ((schemeBU Φ vk P₂ ok₂).atS x) .mchg L (P₂ x) a₁ [] []
        (π.data.toList.drop 824) [] = some (true, h) := by
  unfold ExBip at hE
  have hh : (schemeBU Φ vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
  · rw [V.hdr6, ite_eq_left hs] at hE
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
  · rw [V.hdr6, ite_eq_right hs] at hE; cases hE

theorem segLens_P17B_levsB_ok :
    (segLensOp (V.capOfL (levsB P17B)) (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  decide +kernel

theorem front_histB_mchg {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hnd : (L.map Prod.snd).Nodup)
    (hF : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen XB.tPB (P₂ x))
    (hE : ExBip (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) (fun _ x h => (x, h)) c π L = some (x, h)) :
    (∀ i < 3, ∃ aSep, fmAns (XB.fsQB π) zeroDL L (sepChainIdx i) = some aSep ∧
      L.findIdx? (fun e => decide (qTag e.1 = 3 ∧ e.2 = aSep)) = some (sepIdxOf L aSep) ∧
      sepIdxOf L aSep < L.length) ∧
    XB.ChainHistB π L h ∧
      commits h = (List.range 3).map (fun i =>
        (XB.htB i, XB.zpB i + XB.occB i,
          fun p => List.replicate (XB.zpB i) 0 ++
            rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB π) zeroDL L (sepChainIdx i)).getD default)))
              (XB.capB π i) p)) ∧
      List.Forall₂ (XB.EvSrcB ((schemeBU Φ vk P₂ ok₂).atS x) π L) XB.srcsB h := by
  obtain ⟨-, a₁, hfm, hT⟩ := exBip_runB Φ vk P₂ ok₂ hE
  have hR : XB.RSB π L 1 824 0 a₁ [] (π.data.toList.drop 824) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨hm, hct, -, -⟩ := XB.frontDB
  have hw : ∀ k, ((schemeBU Φ vk P₂ ok₂).atS x).rw (Lvm.FS.nReads [] + k) =
      (V.widths (sched6B P17B)).getD k 8 := fun k => by
    show max 1 (V.rwOf (sched6B P17B) (Lvm.FS.nReads [] + k)) = _
    rw [Nat.max_eq_right (V.rwOf_pos _ _), V.rwOf, Lvm.FS.nReads_nil, Nat.zero_add]
  obtain ⟨hc, esep, hcm, evs, he1, he2⟩ := trunBip_frontB_mchg ((schemeBU Φ vk P₂ ok₂).atS x) (fun _ => rfl)
    π L hnd XB.tPB (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) (V.widths (sched6B P17B))
    1 824 0 a₁ [] [] _ [] h hF hQ hw hR (by simp [XB.msgsB]) hm hct capNextSmp_P17B_ok segLens_P17B_levsB_ok hT
  have hcaps' : capSepOp ((schemeBU Φ vk P₂ ok₂).atS x).capOf ((schemeBU Φ vk P₂ ok₂).atS x).occ XB.tPB
      (([] : List CapI).map shp) (V.widths (sched6B P17B)) 824 1 (opsOf (levsB P17B) (sched6B P17B)) =
      (List.range 3).map (fun i => (XB.htB i, XB.zpB i + XB.occB i, 8 * (XB.capWB i - 5), sepChainIdx i, i)) :=
    capSepB_ok
  refine ⟨fun i hi => ?_, hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  · have hmem : (XB.htB i, XB.zpB i + XB.occB i, 8 * (XB.capWB i - 5), sepChainIdx i, i) ∈
        capSepOp ((schemeBU Φ vk P₂ ok₂).atS x).capOf ((schemeBU Φ vk P₂ ok₂).atS x).occ XB.tPB
          (([] : List CapI).map shp) (V.widths (sched6B P17B)) 824 1 (opsOf (levsB P17B) (sched6B P17B)) := by
      rw [hcaps']; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    exact esep _ hmem
  · rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append, hcaps', List.map_map]
    refine List.map_congr_left fun i hi => ?_
    exact capEntB_mchg Φ vk P₂ ok₂ x L π (List.mem_range.1 hi)

end ShapeBMchg

#print axioms front_histB_mchg
end Lvm6.BipBridge
