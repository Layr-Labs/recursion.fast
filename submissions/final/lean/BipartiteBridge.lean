-- MCHG-Merkle (`28/26/25/24 B` height-graded truncation, `hdr5` odd-length domain separation) +
-- P17 / Pure-Leaf_16 tag-0 228-bit bridge (`mode4`, `VBip4_off/leaf/on`, `ExBip4_off/leaf/on`,
-- `noMerkleFS_scheme4`, `commitsTagOK0_scheme4`, `mchgProgOK_scheme4`, `front6_hist_bip`,
-- `sepChainIdx`, `rowsBMchg`, `front_histB_mchg`, `SameNQ` transport, `g6_of_avail4_mchg`,
-- `gLeaf_of_avail4_mchg`, `notStateHit_of_notFullBad`) connecting `BipartitePotential` and
-- `BipartiteRead` to the deployed three-shape union extractor.
import BipartiteRead
import BipartiteVReplay
import Lvm6XFront6
import Lvm6XBHist
import Lvm6UnionBSnd
import Lvm6XDom
import CombinedEnd

set_option autoImplicit false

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
      cases hf : L.find? (fun e => decide (e.1 = pathQueryMchg tree (ht - 1 - level) (q / 2) d (dg body) (q % 2))) with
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
      cases hf : L.find? (fun e => decide (e.1 = leafQueryMchg tree (p % 2 ^ ci.ht) (body.take (S.lb ci)))) with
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

/-- Exact byte lengths `32 + buf.length` of every Fiat-Shamir `sample` query along an `Op` list. -/
def segLensOp (cO : ℕ → ℕ → ℕ) : List ℕ → ℕ → List Op → List ℕ
  | _, _, [] => []
  | ws, b, .rd :: os => segLensOp cO ws.tail (b + ws.getD 0 8) os
  | ws, b, .smp :: os => (32 + b) :: segLensOp cO ws 0 os
  | ws, b, .cap ht w :: os => segLensOp cO ws (b + 32 * 2 ^ cO ht w) os
  | ws, b, .opn _ :: os => segLensOp cO ws b os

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

/-! ## 4. Three-shape union mode dispatch (`mode4`) and congruences (`VBip4_off/leaf/on`, `ExBip4_off/leaf/on`) -/

/-- Merkle mode of the three-shape union scheme: `mchg` on version-3 Shape B, `tag228` on `P17` and `Pure-Leaf_16`. -/
def mode4 (x : List UInt8) : BipMode := if isBH x then .mchg else .tag228

section AgreeOnBip

variable {S S' : Scheme} {K : ℕ → ℕ → Prop}

theorem openOneBip_agreeOn (hA : Scheme.AgreeOn S S' K) (m : BipMode) (tree : ℕ) {ci : CapI}
    (hk : K ci.ht ci.wd) (p : ℕ) (body : Bytes) :
    openOneBip S m tree ci p body = openOneBip S' m tree ci p body := by
  cases m with
  | tag228 => exact Scheme.openOne_congr hA hk p body
  | mchg => simp only [openOneBip, Scheme.lb_congr hA hk, Scheme.padRow_congr hA hk]

theorem openAllBip_agreeOn (hA : Scheme.AgreeOn S S' K) (m : BipMode) (tree : ℕ) {ci : CapI}
    (hk : K ci.ht ci.wd) :
    ∀ (ps : List ℕ) (body : Bytes), openAllBip S m tree ci ps body = openAllBip S' m tree ci ps body
  | [], _ => rfl
  | p :: ps, body => by
    simp only [openAllBip, openOneBip_agreeOn hA m tree hk, openAllBip_agreeOn hA m tree hk ps]

theorem wordOfP17_agreeOn (hA : Scheme.AgreeOn S S' K) (L : Log) {ci : CapI}
    (hk : K ci.ht ci.wd) : wordOfP17 S L ci = wordOfP17 S' L ci := by
  funext p
  simp only [wordOfP17, Scheme.padRow_congr hA hk]

theorem wordOfMchg_agreeOn (hA : Scheme.AgreeOn S S' K) (Lc : Log) (tree : ℕ) {ci : CapI}
    (hk : K ci.ht ci.wd) : wordOfMchg S Lc tree ci = wordOfMchg S' Lc tree ci := by
  funext p
  simp only [wordOfMchg, Scheme.padRow_congr hA hk]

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
      simp only [openAllBip_agreeOn hA m i hk]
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
    · cases m with
      | tag228 =>
        simp only
        rw [wordOfP17_agreeOn hA L (ci := S'.capI ht w body) (by simpa [Scheme.capI] using hp.1)]
        refine trunBip_agreeOn hA .tag228 L _ hp.2 _ _ _ _ _ fun ci hci => ?_
        rcases List.mem_append.mp hci with h | h
        · exact hc ci h
        · rw [List.mem_singleton] at h; subst h; simpa [Scheme.capI] using hp.1
      | mchg =>
        simp only
        have hcsb : commitSepBuf S k (buf ++ body.take (S'.capBytes ht w)) (body.drop (S'.capBytes ht w)) (nReads h) =
            commitSepBuf S' k (buf ++ body.take (S'.capBytes ht w)) (body.drop (S'.capBytes ht w)) (nReads h) := by
          cases k <;> simp [commitSepBuf, hA.rw]
        rw [hcsb, wordOfMchg_agreeOn hA _ caps.length (ci := S'.capI ht w body) (by simpa [Scheme.capI] using hp.1)]
        refine trunBip_agreeOn hA .mchg L _ hp.2 _ _ _ _ _ fun ci hci => ?_
        rcases List.mem_append.mp hci with h | h
        · exact hc ci h
        · rw [List.mem_singleton] at h; subst h; simpa [Scheme.capI] using hp.1
  | .query i ps k, hp, st, buf, caps, body, h, hc => by
    simp only [trunBip]
    cases hci : caps[i]? with
    | none => rfl
    | some ci =>
      have hk : K ci.ht ci.wd := hc ci (List.mem_of_getElem? hci)
      simp only [openAllBip_agreeOn hA m i hk]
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

/-- Off versions 3 and 4, `VBip (scheme4 ...) mode4` equals `P17`'s compiled verifier `Scheme.V`. -/
theorem VBip4_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (c : Digest) (π : Proof) (hb : isB π = false) (hl : isLeaf π = false) :
    VBip (scheme4 Φ vk P₂ ok₂) mode4 c π = (schemeOf (prog6 Φ) P17 vk).V c π := by
  rcases e : (schemeOf (prog6 Φ) P17 vk).hdr π with _ | ⟨x, body⟩
  · exact (VBip_none (scheme4 Φ vk P₂ ok₂) mode4 (π := π) e c).trans
      (UB.V_none (schemeOf (prog6 Φ) P17 vk) e c).symm
  · obtain ⟨hxb, hxl, K, hK, hAg⟩ := Cert.agreeOff4 Φ hF17 vk P₂ ok₂ π hb hl x body e
    rw [VBip_some (scheme4 Φ vk P₂ ok₂) mode4 (π := π) (x := x) e,
      UB.V_some (schemeOf (prog6 Φ) P17 vk) e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeOf (prog6 Φ) P17 vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((if isBH x = true then _ else if isLeafH x = true then _ else _) && _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]; rfl
    have hP : (scheme4 Φ vk P₂ ok₂).P x = (schemeOf (prog6 Φ) P17 vk).P x := by
      show (if isBH x = true then _ else if isLeafH x = true then _ else _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
    have hm : mode4 x = .tag228 := by simp [mode4, hxb]
    rw [hpre, hP, hm]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      rw [runWBip_tag228]
      exact Scheme.runW_congr hAg _ hK 0 st [] [] body (by simp)
    · rfl

/-- Off versions 3 and 4, `ExBip (scheme4 ...) mode4` equals `P17`'s tag-0 extractor `ExBip _ (fun _ => .tag228)`. -/
theorem ExBip4_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hb : isB π = false) (hl : isLeaf π = false) :
    ExBip (scheme4 Φ vk P₂ ok₂) mode4 ext c π L =
      ExBip (schemeOf (prog6 Φ) P17 vk) (fun _ => .tag228) ext c π L := by
  rcases e : (schemeOf (prog6 Φ) P17 vk).hdr π with _ | ⟨x, body⟩
  · exact (ExBip_none (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) e c L).trans
      (ExBip_none (schemeOf (prog6 Φ) P17 vk) (fun _ => .tag228) ext e c L).symm
  · obtain ⟨hxb, hxl, K, hK, hAg⟩ := Cert.agreeOff4 Φ hF17 vk P₂ ok₂ π hb hl x body e
    rw [ExBip_some (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) (x := x) e,
      ExBip_some (schemeOf (prog6 Φ) P17 vk) (fun _ => .tag228) ext e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeOf (prog6 Φ) P17 vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((if isBH x = true then _ else if isLeafH x = true then _ else _) && _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]; rfl
    have hP : (scheme4 Φ vk P₂ ok₂).P x = (schemeOf (prog6 Φ) P17 vk).P x := by
      show (if isBH x = true then _ else if isLeafH x = true then _ else _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
    have hm : mode4 x = .tag228 := by simp [mode4, hxb]
    rw [hpre, hP, hm]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [trunBip_agreeOn hAg .tag228 L _ hK e₁.2 [] [] body [] (by simp)]
    · rfl

/-- On version 4 (`Pure-Leaf_16`), `VBip (scheme4 ...) mode4` equals `(schemeLeaf vk).V`. -/
theorem VBip4_leaf (Φ : Phases) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (c : Digest) (π : Proof) (hl : isLeaf π = true) :
    VBip (scheme4 Φ vk P₂ ok₂) mode4 c π = (schemeLeaf vk).V c π := by
  rcases e : (scheme0L Φ vk).hdr π with _ | ⟨x, body⟩
  · exact (VBip_none (scheme4 Φ vk P₂ ok₂) mode4 (π := π) e c).trans
      (UB.V_none (schemeLeaf vk) e c).symm
  · obtain ⟨hxb, hxl, K, hK, hAg⟩ := Cert.agreeLeaf4 Φ vk P₂ ok₂ π hl x body e
    rw [VBip_some (scheme4 Φ vk P₂ ok₂) mode4 (π := π) (x := x) e,
      UB.V_some (schemeLeaf vk) (π := π) (x := x) e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeLeaf vk).preOk c x := by
      have h1 : (scheme4 Φ vk P₂ ok₂).preOk c x =
          ((schemeLeaf vk).ok c x && decide (32 + x.length ≤ queryCap)) := by
        show ((if isBH x = true then _ else if isLeafH x = true then _ else _) &&
          decide (32 + x.length ≤ queryCap)) = _
        simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
      have h2 : ((schemeLeaf vk).ok c x && decide (32 + x.length ≤ queryCap)) =
          (schemeLeaf vk).preOk c x := rfl
      exact h1.trans h2
    have hP1 : (scheme4 Φ vk P₂ ok₂).P x = progLeaf x := by
      show (if isBH x = true then _ else if isLeafH x = true then _ else _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
    have hP2 : (schemeLeaf vk).P x = progLeaf x := rfl
    have hm : mode4 x = .tag228 := by simp [mode4, hxb]
    have henc : (scheme4 Φ vk P₂ ok₂).enc x = (schemeLeaf vk).enc x :=
      (rfl : (scheme4 Φ vk P₂ ok₂).enc x = x).trans (rfl : x = (schemeLeaf vk).enc x)
    have hq0 : (scheme4 Φ vk P₂ ok₂).q0 = (schemeLeaf vk).q0 :=
      (rfl : (scheme4 Φ vk P₂ ok₂).q0 = V.q06).trans (rfl : V.q06 = (schemeLeaf vk).q0)
    have hseed : ∀ a₀, (scheme4 Φ vk P₂ ok₂).seedQ a₀ x = (schemeLeaf vk).seedQ a₀ x := fun a₀ => by
      simp only [Scheme.seedQ, henc]
    rw [hpre, hP1, hP2, hm]
    split
    · rw [hq0]
      refine congrArg (OProg.query _) (funext fun a₀ => ?_)
      rw [hseed a₀]
      refine congrArg (OProg.query _) (funext fun st => ?_)
      rw [runWBip_tag228]
      exact Scheme.runW_congr hAg (progLeaf x) hK 0 st [] [] body (by simp)
    · rfl

/-- On version 4 (`Pure-Leaf_16`), `ExBip (scheme4 ...) mode4` equals `ExBip (schemeLeaf vk) (fun _ => .tag228)`. -/
theorem ExBip4_leaf (Φ : Phases) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hl : isLeaf π = true) :
    ExBip (scheme4 Φ vk P₂ ok₂) mode4 ext c π L =
      ExBip (schemeLeaf vk) (fun _ => .tag228) ext c π L := by
  rcases e : (scheme0L Φ vk).hdr π with _ | ⟨x, body⟩
  · exact (ExBip_none (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) e c L).trans
      (ExBip_none (schemeLeaf vk) (fun _ => .tag228) ext (π := π) e c L).symm
  · obtain ⟨hxb, hxl, K, hK, hAg⟩ := Cert.agreeLeaf4 Φ vk P₂ ok₂ π hl x body e
    rw [ExBip_some (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) (x := x) e,
      ExBip_some (schemeLeaf vk) (fun _ => .tag228) ext (π := π) (x := x) e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeLeaf vk).preOk c x := by
      have h1 : (scheme4 Φ vk P₂ ok₂).preOk c x =
          ((schemeLeaf vk).ok c x && decide (32 + x.length ≤ queryCap)) := by
        show ((if isBH x = true then _ else if isLeafH x = true then _ else _) &&
          decide (32 + x.length ≤ queryCap)) = _
        simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
      have h2 : ((schemeLeaf vk).ok c x && decide (32 + x.length ≤ queryCap)) =
          (schemeLeaf vk).preOk c x := rfl
      exact h1.trans h2
    have hP1 : (scheme4 Φ vk P₂ ok₂).P x = progLeaf x := by
      show (if isBH x = true then _ else if isLeafH x = true then _ else _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
    have hP2 : (schemeLeaf vk).P x = progLeaf x := rfl
    have hm : mode4 x = .tag228 := by simp [mode4, hxb]
    have henc : (scheme4 Φ vk P₂ ok₂).enc x = (schemeLeaf vk).enc x :=
      (rfl : (scheme4 Φ vk P₂ ok₂).enc x = x).trans (rfl : x = (schemeLeaf vk).enc x)
    have hq0 : (scheme4 Φ vk P₂ ok₂).q0 = (schemeLeaf vk).q0 :=
      (rfl : (scheme4 Φ vk P₂ ok₂).q0 = V.q06).trans (rfl : V.q06 = (schemeLeaf vk).q0)
    have hseed : ∀ a₀, (scheme4 Φ vk P₂ ok₂).seedQ a₀ x = (schemeLeaf vk).seedQ a₀ x := fun a₀ => by
      simp only [Scheme.seedQ, henc]
    rw [hpre, hP1, hP2, hm]
    split
    · rw [hq0]
      refine congrArg (Option.bind _) (funext fun e₀ => ?_)
      rw [hseed e₀.2]
      refine congrArg (Option.bind _) (funext fun e₁ => ?_)
      exact congrArg (fun m => Option.bind m _)
        (trunBip_agreeOn hAg .tag228 L (progLeaf x) hK e₁.2 [] [] body [] (by simp))
    · rfl

/-- On version 3, `VBip (scheme4 ...) mode4` equals Shape B's `VBip (schemeBU ...) (fun _ => .mchg)`. -/
theorem VBip4_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    (c : Digest) (π : Proof) (hb : isB π = true) :
    VBip (scheme4 Φ vk P₂ ok₂) mode4 c π =
      VBip (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) c π := by
  rcases e : (scheme0L Φ vk).hdr π with _ | ⟨x, body⟩
  · exact (VBip_none (scheme4 Φ vk P₂ ok₂) mode4 (π := π) e c).trans
      (VBip_none (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) (π := π) e c).symm
  · obtain ⟨hxb, K, hK, hAg⟩ := Cert.agreeOn4 Φ vk P₂ ok₂ hFB π hb x body e
    rw [VBip_some (scheme4 Φ vk P₂ ok₂) mode4 (π := π) (x := x) e,
      VBip_some (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) (π := π) (x := x) e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      have h1 : (scheme4 Φ vk P₂ ok₂).preOk c x = (ok₂ c x && decide (32 + x.length ≤ queryCap)) := by
        show ((if isBH x = true then _ else _) && decide (32 + x.length ≤ queryCap)) = _
        simp only [hxb, ↓reduceIte]
      have h2 : (ok₂ c x && decide (32 + x.length ≤ queryCap)) = (schemeBU Φ vk P₂ ok₂).preOk c x := rfl
      exact h1.trans h2
    have hP : (scheme4 Φ vk P₂ ok₂).P x = P₂ x := by
      show (if isBH x = true then _ else _) = _
      simp only [hxb, ↓reduceIte]
    have hm : mode4 x = .mchg := by simp [mode4, hxb]
    rw [hpre, hP, hm]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact runWBip_agreeOn hAg .mchg _ hK 0 st [] [] body (by simp)
    · rfl

/-- On version 3, `ExBip (scheme4 ...) mode4` equals Shape B's `ExBip (schemeBU ...) (fun _ => .mchg)`. -/
theorem ExBip4_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hb : isB π = true) :
    ExBip (scheme4 Φ vk P₂ ok₂) mode4 ext c π L =
      ExBip (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) ext c π L := by
  rcases e : (scheme0L Φ vk).hdr π with _ | ⟨x, body⟩
  · exact (ExBip_none (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) e c L).trans
      (ExBip_none (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) ext (π := π) e c L).symm
  · obtain ⟨hxb, K, hK, hAg⟩ := Cert.agreeOn4 Φ vk P₂ ok₂ hFB π hb x body e
    rw [ExBip_some (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) (x := x) e,
      ExBip_some (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) ext (π := π) (x := x) e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      have h1 : (scheme4 Φ vk P₂ ok₂).preOk c x = (ok₂ c x && decide (32 + x.length ≤ queryCap)) := by
        show ((if isBH x = true then _ else _) && decide (32 + x.length ≤ queryCap)) = _
        simp only [hxb, ↓reduceIte]
      have h2 : (ok₂ c x && decide (32 + x.length ≤ queryCap)) = (schemeBU Φ vk P₂ ok₂).preOk c x := rfl
      exact h1.trans h2
    have hP : (scheme4 Φ vk P₂ ok₂).P x = P₂ x := by
      show (if isBH x = true then _ else _) = _
      simp only [hxb, ↓reduceIte]
    have hm : mode4 x = .mchg := by simp [mode4, hxb]
    rw [hpre, hP, hm]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [trunBip_agreeOn hAg .mchg L _ hK e₁.2 [] [] body [] (by simp)]
      rfl
    · rfl

/-! ## 5. Static FS-vs-Merkle disjointness (`noMerkleFS_scheme4`) and `commitsTagOK0_scheme4` -/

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

theorem isNodeP17_follow_seg (S : Scheme) (modeX : S.Stmt → BipMode)
    (hInit : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true)
    {L : Log} {j : ℕ} {I : S.NI} (hN : IsNodeP17 S modeX L j I) :
    ∃ os ws,
      Follows I.st.p os ∧
      (∀ k, (S.atS I.x).rw (nReads I.st.h + k) = ws.getD k 8) ∧
      (segLensOp (S.atS I.x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true := by
  induction hN with
  | seed x hv _ _ _ _ _ =>
    obtain ⟨os, ws, hF, hrw, hall⟩ := hInit x hv
    exact ⟨os, ws, hF, fun k => by rw [show (S.seedNI x).st.h = [] from rfl, Lvm.FS.nReads_nil, Nat.zero_add]; exact hrw k, hall⟩
  | @child i j I qi ai a msg k hs hb caps hI hij hi hq hcap hst ih =>
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := ih
    obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, -, hseg⟩ :=
      steps_follow_seg (S.atS I.x) (wordOfP17 S L) hst os₁ ws₁ 0 hF₁ hrw₁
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

theorem mchgMoveStep_follow_seg (S : Scheme) (Lc : Log) (j : ℕ) (x : S.Stmt)
    {a b : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hstep : MchgMoveStep S Lc j x a b) :
    ∀ (os₁ : List Op) (ws₁ : List ℕ) (buf₁ : ℕ),
      Follows a.1 os₁ →
      (∀ k, (S.atS x).rw (nReads a.2.1 + k) = ws₁.getD k 8) →
      ∃ os₂ ws₂ buf₂,
        Follows b.1 os₂ ∧
        (∀ k, (S.atS x).rw (nReads b.2.1 + k) = ws₂.getD k 8) ∧
        buf₂ + b.2.2.2.2.length = buf₁ + a.2.2.2.2.length ∧
        segLensOp (S.atS x).capOf ws₂ buf₂ os₂ = segLensOp (S.atS x).capOf ws₁ buf₁ os₁ := by
  cases hstep with
  | @read k h caps jcs msg hlen =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .rd := by simpa using h1
      subst ho
      have hw0 : (S.atS x).rw (nReads h) = ws₁.getD 0 8 := by simpa using hrw 0
      refine ⟨os, ws₁.tail, buf₁ + ws₁.getD 0 8, h2 _, ?_, ?_, rfl⟩
      · intro m
        rw [Lvm.FS.nReads_read, Len.getD_tail, ← hrw (m + 1), Nat.add_assoc, Nat.add_comm 1 m]
      · simp only [List.length_drop]; omega
  | @commit ht w k h caps jcs msg hlen =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .cap ht w := by simpa using h1
      subst ho
      have hcb : S.capBytes ht w = 32 * 2 ^ (S.atS x).capOf ht w := rfl
      refine ⟨os, ws₁, buf₁ + 32 * 2 ^ (S.atS x).capOf ht w, h2, ?_, ?_, rfl⟩
      · intro m; rw [Lvm.FS.nReads_commit]; exact hrw m
      · simp only [List.length_drop]; omega

theorem mchgMoveSteps_follow_seg (S : Scheme) (Lc : Log) (j : ℕ) (x : S.Stmt)
    {a b : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hsteps : MchgMoveSteps S Lc j x a b) :
    ∀ (os₁ : List Op) (ws₁ : List ℕ) (buf₁ : ℕ),
      Follows a.1 os₁ →
      (∀ k, (S.atS x).rw (nReads a.2.1 + k) = ws₁.getD k 8) →
      ∃ os₂ ws₂ buf₂,
        Follows b.1 os₂ ∧
        (∀ k, (S.atS x).rw (nReads b.2.1 + k) = ws₂.getD k 8) ∧
        buf₂ + b.2.2.2.2.length = buf₁ + a.2.2.2.2.length ∧
        segLensOp (S.atS x).capOf ws₂ buf₂ os₂ = segLensOp (S.atS x).capOf ws₁ buf₁ os₁ := by
  induction hsteps with
  | refl =>
    intro os₁ ws₁ buf₁ hF hrw
    exact ⟨os₁, ws₁, buf₁, hF, hrw, rfl, rfl⟩
  | tail _ hstep ih =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨osm, wsm, bufm, hFm, hrwm, hlm, hsm⟩ := ih os₁ ws₁ buf₁ hF hrw
    obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hl₂, hs₂⟩ := mchgMoveStep_follow_seg S Lc j x hstep osm wsm bufm hFm hrwm
    exact ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hl₂.trans hlm, hs₂.trans hsm⟩

theorem mchgBridge_follow_seg (S : Scheme) (Lc : Log) (j : ℕ) {I : MchgNI S} {msg : Bytes}
    {k' : E → VerifierProgram Bool} {h' : List Ev} {caps' : List CapI} {jcs' : List ℕ}
    (hb : MchgBridge S Lc j I msg k' h' caps' jcs')
    {os₁ : List Op} {ws₁ : List ℕ}
    (hF₁ : Follows I.p os₁) (hrw₁ : ∀ m, (S.atS I.x).rw (nReads I.h + m) = ws₁.getD m 8) :
    ∃ os₃ ws₂,
      (∀ a, Follows (k' (S.chal a)) os₃) ∧
      (∀ a m, (S.atS I.x).rw (nReads (h' ++ [.sample (S.chal a)]) + m) = ws₂.getD m 8) ∧
      segLensOp (S.atS I.x).capOf ws₁ 0 os₁ = (32 + msg.length) :: segLensOp (S.atS I.x).capOf ws₂ 0 os₃ := by
  unfold MchgBridge at hb
  by_cases hm : msg = []
  · rw [ite_eq_left hm] at hb
    obtain ⟨hp, rfl, -, -⟩ := hb
    rw [hp] at hF₁
    obtain ⟨h1, h2⟩ := hF₁
    cases os₁ with
    | nil => simp at h1
    | cons o os₃ =>
      have ho : o = .smp := by simpa using h1
      subst ho
      refine ⟨os₃, ws₁, fun a => h2 (S.chal a), fun a m => by rw [Lvm.FS.nReads_sample]; exact hrw₁ m, ?_⟩
      simp [hm, segLensOp]
  · rw [ite_eq_right hm] at hb
    cases hp : I.p with
    | query i_q ps k_q =>
      rw [hp] at hb hF₁
      obtain ⟨hex, hst⟩ := hb
      obtain ⟨h1, h2⟩ := hF₁
      cases os₁ with
      | nil => simp at h1
      | cons o os₁' =>
        have ho : o = .opn i_q := by simpa using h1
        subst ho
        obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hlen, hseg⟩ := mchgMoveSteps_follow_seg S Lc j I.x hst
          os₁' ws₁ 0 (h2 (Classical.choose hex)) (fun m => by rw [Lvm.FS.nReads_query]; exact hrw₁ m)
        simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlen
        obtain ⟨h1', h2'⟩ := hF₂
        cases os₂ with
        | nil => simp at h1'
        | cons o' os₃ =>
          have ho' : o' = .smp := by simpa using h1'
          subst ho'
          refine ⟨os₃, ws₂, fun a => h2' (S.chal a),
            fun a m => by rw [Lvm.FS.nReads_sample]; exact hrw₂ m, ?_⟩
          simp only [segLensOp, ← hseg, hlen]
    | ret _ | fail | grind _ _ | read _ | sample _ | commit _ _ _ =>
      rw [hp] at hb hF₁
      obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hlen, hseg⟩ :=
        mchgMoveSteps_follow_seg S Lc j I.x hb os₁ ws₁ 0 hF₁ hrw₁
      simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlen
      obtain ⟨h1', h2'⟩ := hF₂
      cases os₂ with
      | nil => simp at h1'
      | cons o' os₃ =>
        have ho' : o' = .smp := by simpa using h1'
        subst ho'
        refine ⟨os₃, ws₂, fun a => h2' (S.chal a),
          fun a m => by rw [Lvm.FS.nReads_sample]; exact hrw₂ m, ?_⟩
        rw [← hseg, segLensOp, hlen]

theorem isNodeMchg_follow_seg (S : Scheme) (modeX : S.Stmt → BipMode)
    (hInit : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true)
    {L : Log} {j : ℕ} {I : MchgNI S} (hN : IsNodeMchg S modeX L j I) :
    ∃ os ws,
      Follows I.p os ∧
      (∀ k, (S.atS I.x).rw (nReads I.h + k) = ws.getD k 8) ∧
      (segLensOp (S.atS I.x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true := by
  induction hN with
  | seed x hv _ _ _ _ _ =>
    obtain ⟨os, ws, hF, hrw, hall⟩ := hInit x hv
    exact ⟨os, ws, hF, fun k => by rw [show (seedMchgNI S x).h = [] from rfl, Lvm.FS.nReads_nil, Nat.zero_add]; exact hrw k, hall⟩
  | @child i j I qi ai a msg k' h' caps' jcs' hI hij hi hq hcap hb ih =>
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := ih
    obtain ⟨os₃, ws₂, hF₃, hrw₂, hseg⟩ := mchgBridge_follow_seg S (L.take j) j hb hF₁ hrw₁
    rw [hseg, List.all_cons, Bool.and_eq_true] at hall₁
    refine ⟨os₃, ws₂, ?_, ?_, hall₁.2⟩
    · unfold childMchgNI; split_ifs <;> exact hF₃ a
    · intro m; unfold childMchgNI; split_ifs <;> exact hrw₂ a m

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
    (segLensOp (V.capOfL Cert.levs4) (V.widths (sched6 P17)) 0 (opsOf P17.levs (sched6 P17))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold Cert.levs4
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

theorem segLens_P17L_ok :
    (segLensOp (V.capOfL Cert.levs4) (V.widths (sched6L P17L)) 0 (opsOf P17L.levs (sched6L P17L))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold Cert.levs4
  decide +kernel

theorem segLens_P17B_ok :
    (segLensOp (V.capOfL Cert.levs4) (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold Cert.levs4
  decide +kernel

/-- **Exact FS-vs-Merkle query-length disjointness** for `scheme4` under `mode4` (P17, Pure-Leaf_16, and MCHG). -/
theorem noMerkleFS_scheme4 (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hF2 : ∀ x, Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) :
    NoMerkleFS (scheme4 Φ vk P₂ ok₂) mode4 := by
  set S := scheme4 Φ vk P₂ ok₂
  have hInit : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true := by
    intro x _
    by_cases hxb : isBH x = true
    · refine ⟨opsOf (levsB P17B) (sched6B P17B), V.widths (sched6B P17B), ?_, ?_, segLens_P17B_ok⟩
      · show Follows (if isBH x = true then P₂ x else _) _
        rw [ite_eq_left hxb]; exact hF2 x
      · intro k
        have hr : (S.atS x).rw k = ((schemeBU Φ vk P₂ ok₂).atS x).rw k :=
          congrFun (Cert.agree4B Φ vk P₂ ok₂ x hxb).rw k
        rw [hr]
        show max 1 (V.rwOf (sched6B P17B) k) = (V.widths (sched6B P17B)).getD k 8
        rw [Nat.max_eq_right (V.rwOf_pos _ _), V.rwOf]
    · have hxf : isBH x = false := Bool.eq_false_iff.mpr hxb
      by_cases hxl : isLeafH x = true
      · refine ⟨opsOf P17L.levs (sched6L P17L), V.widths (sched6L P17L), ?_, ?_, segLens_P17L_ok⟩
        · show Follows (if isBH x = true then P₂ x else if isLeafH x = true then progLeaf x else _) _
          simp only [hxf, hxl, Bool.false_eq_true, ↓reduceIte]
          exact Lvm6.Leaf.progLeaf_follows x
        · intro k
          have hr : (S.atS x).rw k = ((schemeLeaf vk).atS x).rw k :=
            congrFun (Cert.agree4L Φ vk P₂ ok₂ x hxl).rw k
          rw [hr]; rfl
      · have hxlf : isLeafH x = false := Bool.eq_false_iff.mpr hxl
        refine ⟨opsOf P17.levs (sched6 P17), V.widths (sched6 P17), ?_, ?_, segLens_P17_ok⟩
        · show Follows (if isBH x = true then P₂ x else if isLeafH x = true then progLeaf x else
              (schemeOf (prog6 Φ) P17 vk).P x) _
          simp only [hxf, hxlf, Bool.false_eq_true, ↓reduceIte]
          exact prog6_sched Φ hF17 vk x
        · intro k
          have hr : (S.atS x).rw k = ((schemeOf (prog6 Φ) P17 vk).atS x).rw k :=
            congrFun (Cert.agree4A Φ vk P₂ ok₂ x hxf hxlf).rw k
          rw [hr]; rfl
  intro L q hqtag
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, ⟨⟨π, body, hhdr⟩, -, r, a₀, -, rfl, -⟩⟩
    have hxlen : x.length = 824 := hdr6_length hhdr
    have hsz : (S.seedQ a₀ x).size = 856 := by rw [Scheme.seedQ_size]; show 32 + x.length = 856; omega
    exact hqtag (by unfold qTag; rw [hsz]; decide)
  · rintro ⟨i, I₀, msg, k, hs, hb, caps, ⟨hI, ⟨qi, ai, -, rfl⟩, -, hst⟩⟩
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := isNodeP17_follow_seg S mode4 hInit hI
    obtain ⟨os₂, ws₂, buf₂, hF₂, -, hlen, hseg⟩ :=
      steps_follow_seg (S.atS I₀.x) (wordOfP17 S L) hst os₁ ws₁ 0 hF₁ hrw₁
    simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlen
    obtain ⟨h1, -⟩ := hF₂
    cases os₂ with
    | nil => simp at h1
    | cons o os₃ =>
      have ho : o = .smp := by simpa using h1
      subst ho
      rw [← hseg] at hall₁
      simp only [segLensOp, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall₁
      have hsz : (toQ (ai.toList ++ msg)).size = 32 + msg.length := by simp [size_toQ]
      exact hqtag (by unfold qTag; rw [hsz, ← hlen]; exact hall₁.1)
  · rintro ⟨x, ⟨⟨π, body, hhdr⟩, -, r, a₀, -, rfl, -⟩⟩
    have hxlen : x.length = 824 := hdr6_length hhdr
    have hsz : (S.seedQ a₀ x).size = 856 := by rw [Scheme.seedQ_size]; show 32 + x.length = 856; omega
    exact hqtag (by unfold qTag; rw [hsz]; decide)
  · rintro ⟨i, I₀, msg, k', h', caps', jcs', ⟨hI, ⟨qi, ai, -, rfl⟩, -, hb⟩⟩
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := isNodeMchg_follow_seg S mode4 hInit hI
    obtain ⟨_, _, _, _, hseg⟩ := mchgBridge_follow_seg S L L.length hb hF₁ hrw₁
    rw [hseg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall₁
    have hsz : (toQ (ai.toList ++ msg)).size = 32 + msg.length := by simp [size_toQ]
    exact hqtag (by unfold qTag; rw [hsz]; exact hall₁.1)

theorem commitsTagOK0_of_follows (S : Scheme) :
    ∀ (p : VerifierProgram Bool) (os : List Op), Follows p os →
      (∀ ht w, Op.cap ht w ∈ os → qTagLen (8 * min (S.occ ht w) w) = 0) →
      CommitsTagOK0 S p
  | .ret _, _, _, _ => trivial
  | .fail, _, _, _ => trivial
  | .grind _ _, _, h, _ => False.elim h
  | .read k, os, h, hK => fun x => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK0_of_follows S (k x) os (h.2 x) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)
  | .sample k, os, h, hK => fun c => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK0_of_follows S (k c) os (h.2 c) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)
  | .commit ht w k, os, h, hK => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      have ho : o = Op.cap ht w := Option.some.inj h.1
      subst ho
      exact ⟨hK ht w List.mem_cons_self,
        commitsTagOK0_of_follows S k os h.2 fun a b hm => hK a b (List.mem_cons_of_mem _ hm)⟩
  | .query i ps k, os, h, hK => fun r => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK0_of_follows S (k r) os (h.2 r) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)

theorem leafTags_P17_ok :
    (opsOf P17.levs (sched6 P17)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (8 * min (V.occL Cert.levs4 ht w) w) = 0)
      | _ => true) = true := by
  unfold Cert.levs4
  rw [opsOf_P17]
  decide +kernel

theorem leafTags_P17L_ok :
    (opsOf P17L.levs (sched6L P17L)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (8 * min (V.occL Cert.levs4 ht w) w) = 0)
      | _ => true) = true := by
  unfold Cert.levs4
  decide +kernel

/-- **Exact P17 / Pure-Leaf_16 leaf-tag compliance** (`CommitsTagOK0`) for `scheme4` on `mode4 x = .tag228`. -/
theorem commitsTagOK0_scheme4 (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    ∀ x, ValidStmt (scheme4 Φ vk P₂ ok₂) x → mode4 x = .tag228 →
      CommitsTagOK0 (scheme4 Φ vk P₂ ok₂) ((scheme4 Φ vk P₂ ok₂).P x) := by
  intro x _ hmx
  have hxb : isBH x = false := by
    unfold mode4 at hmx
    cases hb : isBH x
    · rfl
    · simp [hb] at hmx
  by_cases hxl : isLeafH x = true
  · have hP : (scheme4 Φ vk P₂ ok₂).P x = progLeaf x := by
      show (if isBH x = true then P₂ x else if isLeafH x = true then progLeaf x else _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
    rw [hP]
    exact commitsTagOK0_of_follows (scheme4 Φ vk P₂ ok₂) (progLeaf x)
      (opsOf P17L.levs (sched6L P17L)) (Lvm6.Leaf.progLeaf_follows x) fun ht w hmem =>
        of_decide_eq_true (List.all_eq_true.mp leafTags_P17L_ok (.cap ht w) hmem)
  · have hxlf : isLeafH x = false := Bool.eq_false_iff.mpr hxl
    have hP : (scheme4 Φ vk P₂ ok₂).P x = (schemeOf (prog6 Φ) P17 vk).P x := by
      show (if isBH x = true then P₂ x else if isLeafH x = true then progLeaf x else _) = _
      simp only [hxb, hxlf, Bool.false_eq_true, ↓reduceIte]
    rw [hP]
    exact commitsTagOK0_of_follows (scheme4 Φ vk P₂ ok₂) ((schemeOf (prog6 Φ) P17 vk).P x)
      (opsOf P17.levs (sched6 P17)) (prog6_sched Φ hF17 vk x) fun ht w hmem =>
        of_decide_eq_true (List.all_eq_true.mp leafTags_P17_ok (.cap ht w) hmem)

/-! ## 6. Structural `MchgProgOK` proof for `Subfield32.Snd.P₂` -/

section MchgProgOKProof

private def noCapOpnB (os : List Op) : Bool :=
  os.all fun | .cap _ _ => false | .opn _ => false | _ => true

private structure NoCapOpn {α : Type} (p : VerifierProgram α) : Prop where
  noCommit : ∀ l ht w k, p.after l ≠ some (.commit ht w k)
  noQuery : ∀ l i ps k, p.after l ≠ some (.query i ps k)
  retNC : ∀ l a, p.after l = some (.ret a) → commits l = []

private theorem noCapOpn_of_follows {α : Type} :
    ∀ {p : VerifierProgram α} {os : List Op}, Follows p os → noCapOpnB os = true → NoCapOpn p := by
  intro p os hF hno
  have hmain : ∀ l q, p.after l = some q →
      commits l = [] ∧ (∀ ht w k, q ≠ .commit ht w k) ∧ (∀ i ps k, q ≠ .query i ps k) := by
    intro l
    induction l generalizing p os with
    | nil =>
      intro q hq
      simp only [VerifierProgram.after, Option.some.injEq] at hq; subst hq
      refine ⟨rfl, fun ht w k hEq => ?_, fun i ps k hEq => ?_⟩
      · subst hEq; cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have : o = .cap ht w := by simpa [Follows] using hF.1
          subst this; simp [noCapOpnB] at hno
      · subst hEq; cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have : o = .opn i := by simpa [Follows] using hF.1
          subst this; simp [noCapOpnB] at hno
    | cons e l ih =>
      intro q hq
      cases p with
      | ret _ | fail => simp [VerifierProgram.after] at hq
      | grind _ _ => exact hF.elim
      | read k =>
        cases e <;> simp [VerifierProgram.after] at hq
        cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have hno' : noCapOpnB os = true := by
            unfold noCapOpnB at hno ⊢
            simp only [List.all_cons, Bool.and_eq_true] at hno
            exact hno.2
          obtain ⟨hc, h1, h2⟩ := ih (hF.2 _) hno' q hq
          exact ⟨by simpa [commits] using hc, h1, h2⟩
      | sample k =>
        cases e <;> simp [VerifierProgram.after] at hq
        cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have hno' : noCapOpnB os = true := by
            unfold noCapOpnB at hno ⊢
            simp only [List.all_cons, Bool.and_eq_true] at hno
            exact hno.2
          obtain ⟨hc, h1, h2⟩ := ih (hF.2 _) hno' q hq
          exact ⟨by simpa [commits] using hc, h1, h2⟩
      | commit ht w k =>
        cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have : o = .cap ht w := by simpa [Follows] using hF.1
          subst this; simp [noCapOpnB] at hno
      | query i ps k =>
        cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have : o = .opn i := by simpa [Follows] using hF.1
          subst this; simp [noCapOpnB] at hno
  exact ⟨fun l ht w k h => (hmain l _ h).2.1 ht w k rfl,
    fun l i ps k h => (hmain l _ h).2.2 i ps k rfl,
    fun l a h => (hmain l _ h).1⟩

private theorem noCapOpn_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : NoCapOpn p) (hf : ∀ a, NoCapOpn (f a)) : NoCapOpn (p >>= f) := by
  refine ⟨fun l ht w k h => ?_, fun l i ps k h => ?_, fun l b h => ?_⟩
  · rcases VerifierProgram.after_bind_cases f h with ⟨q, hq, heq⟩ | ⟨a, l₁, l₂, _, _, _, hf2⟩
    · cases q with
      | ret a => exact (hf a).noCommit [] ht w k (by simpa [VerifierProgram.after] using heq.symm)
      | commit ht' w' k' => exact hp.noCommit l ht' w' k' hq
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · exact (hf a).noCommit l₂ ht w k hf2
  · rcases VerifierProgram.after_bind_cases f h with ⟨q, hq, heq⟩ | ⟨a, l₁, l₂, _, _, _, hf2⟩
    · cases q with
      | ret a => exact (hf a).noQuery [] i ps k (by simpa [VerifierProgram.after] using heq.symm)
      | query i' ps' k' => exact hp.noQuery l i' ps' k' hq
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · exact (hf a).noQuery l₂ i ps k hf2
  · rcases VerifierProgram.after_bind_cases f h with ⟨q, hq, heq⟩ | ⟨a, l₁, l₂, rfl, h1, _, h2⟩
    · cases q with
      | ret a => exact hp.retNC l a hq
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · rw [VerifierProgram.commits_app, hp.retNC l₁ a h1, (hf a).retNC l₂ b h2]; rfl

private theorem noCapOpn_ret {α : Type} (a : α) : NoCapOpn (VerifierProgram.ret a) :=
  ⟨fun l _ _ _ h => by cases l <;> simp [VerifierProgram.after] at h,
   fun l _ _ _ h => by cases l <;> simp [VerifierProgram.after] at h,
   fun l _ h => by cases l <;> simp [VerifierProgram.after, commits] at h ⊢⟩

private theorem noCapOpn_fail {α : Type} : NoCapOpn (VerifierProgram.fail : VerifierProgram α) :=
  ⟨fun l _ _ _ h => by cases l <;> simp [VerifierProgram.after] at h,
   fun l _ _ _ h => by cases l <;> simp [VerifierProgram.after] at h,
   fun l _ h => by cases l <;> simp [VerifierProgram.after] at h⟩

private theorem noCapOpn_require (c : Prop) [Decidable c] : NoCapOpn (VerifierProgram.require c) := by
  unfold VerifierProgram.require; split_ifs; exact noCapOpn_ret (); exact noCapOpn_fail

private theorem noCapOpn_sep : NoCapOpn (Lvm6.Whir.chalE2T.sep) :=
  noCapOpn_of_follows (show Follows Lvm6.Whir.chalE2.sep [Op.smp] from ⟨rfl, fun _ => rfl⟩) rfl

private theorem noCapOpn_readF : NoCapOpn (Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface) :=
  noCapOpn_of_follows Lvm6.Whir.follows_readF rfl

private theorem noCapOpn_readFs (n : ℕ) : NoCapOpn (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface n) :=
  noCapOpn_of_follows (Lvm6.Whir.follows_readFs n) (by induction n <;> simp [noCapOpnB, List.replicate_succ, *])

private theorem noCapOpn_grpT (T k : ℕ) : NoCapOpn (Lvm6.Whir.chalE2T.grpT T k) :=
  noCapOpn_of_follows (Lvm6.Subfield32.Deployed.follows_grpT T k)
    (by simp [noCapOpnB, List.all_replicate])

private theorem noCapOpn_roundsPT (T j : ℕ) : NoCapOpn (Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T T j) :=
  noCapOpn_of_follows (Lvm6.Subfield32.Deployed.follows_roundsPT T j)
    (by induction j with | zero => rfl | succ n ih => simpa [List.replicate_succ, noCapOpnB, Lvm6.Whir.roundOps] using ih)

private theorem trailingSamples_append_nonSample (h₁ l₂ : List Ev)
    (hne : ∃ e ∈ l₂, ∀ c, e ≠ Ev.sample c) :
    trailingSamples (h₁ ++ l₂) = trailingSamples l₂ := by
  induction h₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | sample c =>
      simp only [List.cons_append, trailingSamples]
      rw [if_neg]
      · exact ih
      · rw [List.all_eq_true]; push_neg
        obtain ⟨x, hx, hnc⟩ := hne
        refine ⟨x, List.mem_append_right rest hx, ?_⟩
        cases x with
        | sample c' => exact absurd rfl (hnc c')
        | read _ | grind _ | commit _ _ _ | query _ => simp
    | read _ | grind _ | commit _ _ _ | query _ => simp only [List.cons_append, trailingSamples, ih]

private theorem drawN_after_ret {α : Type} :
    ∀ (k : ℕ) (f : List E → VerifierProgram α) (l : List Ev) (a : α),
      (∀ cs, ∃ b, f cs = .ret b) →
      (drawN k f).after l = some (.ret a) →
      ∃ cs : List E, cs.length = k ∧ l = cs.map Ev.sample ∧ f cs = .ret a := by
  intro k
  induction k with
  | zero =>
    intro f l a hf h
    obtain ⟨b, hb⟩ := hf []
    rw [drawN, hb] at h
    cases l with
    | nil => exact ⟨[], rfl, rfl, by rw [hb]; simpa [VerifierProgram.after] using h⟩
    | cons _ _ => simp [VerifierProgram.after] at h
  | succ k ih =>
    intro f l a hf h
    cases l with
    | nil => simp [drawN, VerifierProgram.after] at h
    | cons e l' =>
      cases e with
      | sample c =>
        simp only [drawN, VerifierProgram.after] at h
        obtain ⟨cs, hlen, rfl, hret⟩ := ih (fun cs => f (c :: cs)) l' a (fun cs => hf (c :: cs)) h
        exact ⟨c :: cs, by simp [hlen], rfl, hret⟩
      | read _ | grind _ | commit _ _ _ | query _ => simp [drawN, VerifierProgram.after] at h

private theorem grp6T_after_ret (T k : ℕ) {l : List Ev} {qv : List E2}
    (h : (Lvm6.Whir.chalE2T.grpT T k).after l = some (.ret qv)) :
    commits l = [] ∧
    ∃ (x : E) (c0 : E) (cs : List E),
      cs.length = k ∧ powOKT T c0 ∧ l = Ev.read x :: Ev.sample c0 :: cs.map Ev.sample ∧
      qv = e2OfE c0 :: cs.map e2OfE := by
  change (VerifierProgram.readScalar >>= fun _ => draws6P (powOKT T) k).after l = some (.ret qv) at h
  cases l with
  | nil => simp [Bind.bind, VerifierProgram.readScalar, VerifierProgram.bind, VerifierProgram.after] at h
  | cons e l1 =>
    cases e with
    | read x =>
      simp only [Bind.bind, VerifierProgram.readScalar, VerifierProgram.bind, VerifierProgram.after] at h
      cases l1 with
      | nil => simp [draws6P, VerifierProgram.after] at h
      | cons e2 l2 =>
        cases e2 with
        | sample c0 =>
          simp only [draws6P, VerifierProgram.after] at h
          by_cases hpow : powOKT T c0
          · rw [ite_eq_left hpow] at h
            obtain ⟨cs, hlen, rfl, hret⟩ := drawN_after_ret k (fun cs => .ret (e2OfE c0 :: cs.map e2OfE))
              l2 qv (fun cs => ⟨_, rfl⟩) h
            have hqeq : e2OfE c0 :: cs.map e2OfE = qv := VerifierProgram.ret.inj hret
            have hc : commits (Ev.read x :: Ev.sample c0 :: cs.map Ev.sample) = [] := by
              simp only [commits]
              clear * -
              induction cs with
              | nil => rfl
              | cons _ _ ih => exact ih
            exact ⟨hc, x, c0, cs, hlen, hpow, rfl, hqeq.symm⟩
          · rw [ite_eq_right hpow] at h
            cases l2 <;> simp [VerifierProgram.after] at h
        | read _ | grind _ | commit _ _ _ | query _ => simp [draws6P, VerifierProgram.after] at h
    | sample _ | grind _ | commit _ _ _ | query _ =>
      simp [Bind.bind, VerifierProgram.readScalar, VerifierProgram.bind, VerifierProgram.after] at h

/-- Compositional MCHG program structural invariant starting with `n0` existing commitments. -/
private structure MchgSubOK {α : Type} (p : VerifierProgram α) (n0 : ℕ) : Prop where
  hCommit : ∀ h_pre l ht w k, (commits h_pre).length = n0 → p.after l = some (.commit ht w k) →
    let i := (commits (h_pre ++ l)).length
    i < 3 ∧ ht = mchgTreeHt i ∧ V.capOfL Cert.levs4 ht w = 0 ∧
      8 * min (V.occL Cert.levs4 ht w) w = mchgLeafBytes i ∧
      ((∃ k', k = .sample k') ∨ (∃ k₁, k = .read k₁ ∧ ∀ v, ∃ k₂, k₁ v = .sample k₂))
  hQuery : ∀ h_pre l i ps k, (commits h_pre).length = n0 → p.after l = some (.query i ps k) →
    let cs := trailingSamples (h_pre ++ l)
    i < 3 ∧ i < (commits (h_pre ++ l)).length ∧
    ps.length ≤ (mchgDrawKq i + 1) * mchgDrawC i ∧
    mchgDrawKq i + 1 ≤ cs.length ∧
    powOKT (queryT.getD i 0) (cs.getD 0 0) ∧
    (∀ (r : ℕ) (hr : r < ps.length),
      ps[r] % 2 ^ mchgTreeHt i =
        (drawDig (mchgTreeHt i) (e2OfE (cs.getD (r / mchgDrawC i) 0)) (r % mchgDrawC i)).val)
  hAfterQ : ∀ l i ps k, p.after l = some (.query i ps k) →
    (∀ rows, (∃ k', k rows = .read k') ∨ (∃ b, k rows = .ret b) ∨ k rows = .fail) ∧
    (∀ rows (es : List E) ht w kc, (k rows).after (es.map Ev.read) ≠ some (.commit ht w kc)) ∧
    (∀ rows₁ rows₂ (es₁ es₂ : List E) k₁ k₂,
      (k rows₁).after (es₁.map Ev.read) = some (.sample k₁) →
      (k rows₂).after (es₂.map Ev.read) = some (.sample k₂) →
      es₁.length = es₂.length ∧ (es₁ = es₂ → k₁ = k₂))

private theorem mchgSubOK_bind_noCapOpn {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {n0 : ℕ} (hp : NoCapOpn p) (hf : ∀ a, MchgSubOK (f a) n0) : MchgSubOK (p >>= f) n0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht w k hn0 ha
    rcases VerifierProgram.after_bind_cases f ha with ⟨q, hq, heq⟩ | ⟨a, l₁, l₂, rfl, h1, _, h2⟩
    · cases q with
      | ret a =>
        have hlen : (commits (h_pre ++ l)).length = n0 := by
          rw [VerifierProgram.commits_app, hp.retNC l a hq, List.append_nil]; exact hn0
        simpa using (hf a).hCommit (h_pre ++ l) [] ht w k hlen (by simpa [VerifierProgram.after] using heq.symm)
      | commit ht' w' k' => exact absurd hq (hp.noCommit l ht' w' k')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · have hlen : (commits (h_pre ++ l₁)).length = n0 := by
        rw [VerifierProgram.commits_app, hp.retNC l₁ a h1, List.append_nil]; exact hn0
      simpa [List.append_assoc] using (hf a).hCommit (h_pre ++ l₁) l₂ ht w k hlen h2
  · intro h_pre l i ps k hn0 ha
    rcases VerifierProgram.after_bind_cases f ha with ⟨q, hq, heq⟩ | ⟨a, l₁, l₂, rfl, h1, _, h2⟩
    · cases q with
      | ret a =>
        have hlen : (commits (h_pre ++ l)).length = n0 := by
          rw [VerifierProgram.commits_app, hp.retNC l a hq, List.append_nil]; exact hn0
        simpa using (hf a).hQuery (h_pre ++ l) [] i ps k hlen (by simpa [VerifierProgram.after] using heq.symm)
      | query i' ps' k' => exact absurd hq (hp.noQuery l i' ps' k')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · have hlen : (commits (h_pre ++ l₁)).length = n0 := by
        rw [VerifierProgram.commits_app, hp.retNC l₁ a h1, List.append_nil]; exact hn0
      simpa [List.append_assoc] using (hf a).hQuery (h_pre ++ l₁) l₂ i ps k hlen h2
  · intro l i ps k ha
    rcases VerifierProgram.after_bind_cases f ha with ⟨q, hq, heq⟩ | ⟨a, _, l₂, _, _, _, h2⟩
    · cases q with
      | ret a => exact (hf a).hAfterQ [] i ps k (by simpa [VerifierProgram.after] using heq.symm)
      | query i' ps' k' => exact absurd hq (hp.noQuery l i' ps' k')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · exact (hf a).hAfterQ l₂ i ps k h2

private theorem mchgSubOK_commit_sep {β : Type} (ht wd n0 : ℕ)
    (f : Unit → VerifierProgram β)
    (hsh : n0 < 3 ∧ ht = mchgTreeHt n0 ∧ V.capOfL Cert.levs4 ht wd = 0 ∧
      8 * min (V.occL Cert.levs4 ht wd) wd = mchgLeafBytes n0)
    (hf : ∀ u, MchgSubOK (f u) (n0 + 1)) :
    MchgSubOK (VerifierProgram.readCommitment ht wd >>= fun _ => Lvm6.Whir.chalE2T.sep >>= f) n0 := by
  have hProgEq : (VerifierProgram.readCommitment ht wd >>= fun _ => Lvm6.Whir.chalE2T.sep >>= f) =
      .commit ht wd (.sample fun _ => f ()) := by
    simp only [VerifierProgram.readCommitment, Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2, Lvm.E2V.e2Sep,
      VerifierProgram.sampleChallenge, Bind.bind, Pure.pure, VerifierProgram.bind]
  rw [hProgEq]
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k hn0 ha
    cases l with
    | nil =>
      simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.commit.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      rw [List.append_nil, hn0]
      exact ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2, Or.inl ⟨fun _ => f (), rfl⟩⟩
    | cons e l' =>
      cases e with
      | commit ht'' w'' W'' =>
        simp only [VerifierProgram.after] at ha
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | sample c =>
            simp only [VerifierProgram.after] at ha
            split_ifs at ha with hhw
            have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c])).length = n0 + 1 := by
              rw [VerifierProgram.commits_app]; simp [commits, hn0]
            simpa [List.append_assoc] using (hf ()).hCommit (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c]) l'' ht' w' k hlen ha
          | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha
  · intro h_pre l i ps k hn0 ha
    cases l with
    | nil => simp [VerifierProgram.after] at ha
    | cons e l' =>
      cases e with
      | commit ht'' w'' W'' =>
        simp only [VerifierProgram.after] at ha
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | sample c =>
            simp only [VerifierProgram.after] at ha
            split_ifs at ha with hhw
            have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c])).length = n0 + 1 := by
              rw [VerifierProgram.commits_app]; simp [commits, hn0]
            simpa [List.append_assoc] using (hf ()).hQuery (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c]) l'' i ps k hlen ha
          | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha
  · intro l i ps k ha
    cases l with
    | nil => simp [VerifierProgram.after] at ha
    | cons e l' =>
      cases e with
      | commit _ _ _ =>
        simp only [VerifierProgram.after] at ha
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | sample _ =>
            simp only [VerifierProgram.after] at ha
            split_ifs at ha with hhw
            exact (hf ()).hAfterQ l'' i ps k ha
          | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha

private theorem follows_drawN_ret {α : Type} :
    ∀ (k : ℕ) (f : List E → α), Follows (drawN k fun cs => .ret (f cs)) (List.replicate k .smp) := by
  intro k
  induction k with
  | zero => intro f; rfl
  | succ k ih => intro f; exact ⟨rfl, fun c => ih (fun cs => f (c :: cs))⟩

private theorem mchgSubOK_commit_grp {β : Type} (ht wd g k n0 : ℕ)
    (f : List E2 → VerifierProgram β)
    (hsh : n0 < 3 ∧ ht = mchgTreeHt n0 ∧ V.capOfL Cert.levs4 ht wd = 0 ∧
      8 * min (V.occL Cert.levs4 ht wd) wd = mchgLeafBytes n0)
    (hf : ∀ z, MchgSubOK (f z) (n0 + 1)) :
    MchgSubOK (VerifierProgram.readCommitment ht wd >>= fun _ => grp6 g k >>= f) n0 := by
  let restOf : E → VerifierProgram β := fun c0 =>
    (if LeanVM.Protocol.Verifier.powOK g c0 then drawN k (fun cs => .ret (e2OfE c0 :: cs.map e2OfE)) else .fail) >>= f
  have hProgEq : (VerifierProgram.readCommitment ht wd >>= fun _ => grp6 g k >>= f) =
      .commit ht wd (.read fun _ => .sample restOf) := by
    simp only [VerifierProgram.readCommitment, grp6, draws6, VerifierProgram.readScalar,
      Bind.bind, VerifierProgram.bind, restOf]
  have hRestSub : ∀ c0, MchgSubOK (restOf c0) (n0 + 1) := fun c0 => by
    refine mchgSubOK_bind_noCapOpn ?_ hf
    split_ifs
    · exact noCapOpn_of_follows (follows_drawN_ret k _) (by simp [noCapOpnB, List.all_replicate])
    · exact noCapOpn_fail
  rw [hProgEq]
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k' hn0 ha
    cases l with
    | nil =>
      simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.commit.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      rw [List.append_nil, hn0]
      exact ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2, Or.inr ⟨_, rfl, fun _ => ⟨restOf, rfl⟩⟩⟩
    | cons e l' =>
      cases e with
      | commit ht'' w'' W'' =>
        simp only [VerifierProgram.after] at ha
        split_ifs at ha with hhw
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | read x =>
            simp only [VerifierProgram.after] at ha
            cases l'' with
            | nil => simp [VerifierProgram.after] at ha
            | cons e3 l''' =>
              cases e3 with
              | sample c0 =>
                simp only [VerifierProgram.after] at ha
                have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.read x, Ev.sample c0])).length = n0 + 1 := by
                  rw [VerifierProgram.commits_app]; simp [commits, hn0]
                simpa [List.append_assoc] using (hRestSub c0).hCommit
                  (h_pre ++ [Ev.commit ht'' w'' W'', Ev.read x, Ev.sample c0]) l''' ht' w' k' hlen ha
              | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
          | sample _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha
  · intro h_pre l i ps k' hn0 ha
    cases l with
    | nil => simp [VerifierProgram.after] at ha
    | cons e l' =>
      cases e with
      | commit ht'' w'' W'' =>
        simp only [VerifierProgram.after] at ha
        split_ifs at ha with hhw
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | read x =>
            simp only [VerifierProgram.after] at ha
            cases l'' with
            | nil => simp [VerifierProgram.after] at ha
            | cons e3 l''' =>
              cases e3 with
              | sample c0 =>
                simp only [VerifierProgram.after] at ha
                have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.read x, Ev.sample c0])).length = n0 + 1 := by
                  rw [VerifierProgram.commits_app]; simp [commits, hn0]
                simpa [List.append_assoc] using (hRestSub c0).hQuery
                  (h_pre ++ [Ev.commit ht'' w'' W'', Ev.read x, Ev.sample c0]) l''' i ps k' hlen ha
              | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
          | sample _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha
  · intro l i ps k' ha
    cases l with
    | nil => simp [VerifierProgram.after] at ha
    | cons e l' =>
      cases e with
      | commit _ _ _ =>
        simp only [VerifierProgram.after] at ha
        split_ifs at ha with hhw
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | read _ =>
            simp only [VerifierProgram.after] at ha
            cases l'' with
            | nil => simp [VerifierProgram.after] at ha
            | cons e3 l''' =>
              cases e3 with
              | sample c0 =>
                simp only [VerifierProgram.after] at ha
                exact (hRestSub c0).hAfterQ l''' i ps k' ha
              | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
          | sample _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha

private theorem trailingSamples_grp6T (h_pre : List Ev) (x c0 : E) (cs : List E) :
    trailingSamples (h_pre ++ Ev.read x :: Ev.sample c0 :: cs.map Ev.sample) = c0 :: cs := by
  rw [trailingSamples_append_nonSample h_pre _ ⟨Ev.read x, List.mem_cons_self, fun c h => by cases h⟩]
  simp only [trailingSamples]
  rw [if_pos (by simp)]
  congr 1
  clear * -
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [trailingSamples, ih]

private theorem finPS_finB_subOK (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ : E2) :
    MchgSubOK (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.fin Lvm6.Subfield32.Deployed.finB) w σ) 3 := by
  unfold Lvm6.Whir.ladPS Lvm6.Whir.finPS
  refine mchgSubOK_bind_noCapOpn (noCapOpn_roundsPT _ _) fun rs =>
    mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun s =>
      mchgSubOK_bind_noCapOpn noCapOpn_sep fun _ => ?_
  -- `grpT Tq 2 >>= fun qv => queryOpenings 2 ps >>= fun rows => if ... then chkDirect ... else fail`
  let Fv := Lvm6.Subfield32.Deployed.finB.Fv
  let cont : List E2 → VerifierProgram Bool := fun qv =>
    VerifierProgram.queryOpenings 2 (List.ofFn fun k : Fin 14 => (Lvm6.Whir.fPos Fv qv k : ℕ)) >>= fun rows =>
      if ∀ k, Lvm6.Subfield32.Deployed.finB.fv rs (Lvm6.Whir.fPos Fv qv) rows k =
          (Fv.fpoly s Lvm6.Whir.lane0).eval (Fv.dom (Lvm6.Whir.fPos Fv qv k)) then
        Lvm6.Subfield32.Deployed.finB.chk (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE 4 rs w)
          (Lvm6.Whir.foldsC 4 rs σ) s
      else VerifierProgram.fail
  change MchgSubOK (Lvm6.Whir.chalE2T.grpT 41389532773586 2 >>= cont) 3
  have hCont_noC : ∀ qv l ht w' k, (cont qv).after l ≠ some (.commit ht w' k) := by
    intro qv l ht w' k h
    cases l with
    | nil => simp [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h
    | cons e l' =>
      cases e with
      | query rows =>
        simp only [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h
        split_ifs at h
        · cases l' <;> simp [Lvm6.Subfield32.Deployed.finB, Lvm6.Subfield32.Deployed.finEOfIS,
            Lvm6.Subfield32.Deployed.chkDirect, VerifierProgram.after] at h
        · cases l' <;> simp [VerifierProgram.after] at h
      | read _ | sample _ | grind _ | commit _ _ _ =>
        simp [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht w' k _ ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, _, l₂, _, _, _, h2⟩
    · cases q with
      | ret qv => exact absurd (by simpa [VerifierProgram.after] using heq.symm) (hCont_noC qv [] ht w' k)
      | commit ht'' w'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noCommit l ht'' w'' k'')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · exact absurd h2 (hCont_noC qv l₂ ht w' k)
  · intro h_pre l i ps k hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, _, l₂, _, _, hl2, h2⟩
    · cases q with
      | ret qv =>
        obtain ⟨hc, x, c0, cs, hlen, hpow, rfl, rfl⟩ := grp6T_after_ret 41389532773586 2 hq
        simp only [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨rfl, rfl, -⟩ := heq
        have htr : trailingSamples (h_pre ++ Ev.read x :: Ev.sample c0 :: cs.map Ev.sample) = c0 :: cs :=
          trailingSamples_grp6T h_pre x c0 cs
        rw [htr, VerifierProgram.commits_app, hc, List.append_nil, hn0]
        refine ⟨by decide, by decide, by simp [mchgDrawKq, mchgDrawC], by simp [mchgDrawKq, hlen], ?_, ?_⟩
        · simpa [queryT] using hpow
        · intro r hr
          simp only [List.length_ofFn] at hr
          simp only [List.getElem_ofFn, Lvm6.Whir.fPos, Fv, Lvm6.Subfield32.Deployed.finB,
            Lvm6.Subfield32.Deployed.finEOfIS, Lvm6.Subfield32.Deployed.finE2, Lvm6.Whir.posE2,
            Lvm6.Whir.gv, mchgTreeHt, mchgDrawC, drawDig]
          have hmod : (Lvm6.Whir.e2Nat ((e2OfE c0 :: cs.map e2OfE).getD (r / 5) 0) / (2 ^ 24) ^ (r % 5) % 2 ^ 24) % 2 ^ 24 =
              Lvm6.Whir.e2Nat ((e2OfE c0 :: cs.map e2OfE).getD (r / 5) 0) / (2 ^ 24) ^ (r % 5) % 2 ^ 24 :=
            Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
          rw [hmod]
          have hgd : (e2OfE c0 :: cs.map e2OfE).getD (r / 5) 0 = e2OfE ((c0 :: cs).getD (r / 5) 0) := by
            cases hq' : r / 5 with
            | zero => rfl
            | succ m =>
              have hm : m < cs.length := by omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
          rw [hgd]
      | query i' ps' k' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i' ps' k')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          split_ifs at h2
          · cases l₂' <;> simp [Lvm6.Subfield32.Deployed.finB, Lvm6.Subfield32.Deployed.finEOfIS,
              Lvm6.Subfield32.Deployed.chkDirect, VerifierProgram.after] at h2
          · cases l₂' <;> simp [VerifierProgram.after] at h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro l i ps k ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, _, l₂, _, _, hl2, h2⟩
    · cases q with
      | ret qv =>
        simp only [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨-, -, rfl⟩ := heq
        refine ⟨fun rows => ?_, fun rows es ht w kc ha' => ?_, fun rows₁ rows₂ es₁ es₂ k₁ k₂ ha1 _ => ?_⟩
        · dsimp only; split_ifs
          · exact .inr (.inl ⟨_, rfl⟩)
          · exact .inr (.inr rfl)
        · dsimp only at ha'; split_ifs at ha'
          · cases es <;> simp [Lvm6.Subfield32.Deployed.finB, Lvm6.Subfield32.Deployed.finEOfIS,
              Lvm6.Subfield32.Deployed.chkDirect, VerifierProgram.after] at ha'
          · cases es <;> simp [VerifierProgram.after] at ha'
        · dsimp only at ha1; split_ifs at ha1
          · cases es₁ <;> simp [Lvm6.Subfield32.Deployed.finB, Lvm6.Subfield32.Deployed.finEOfIS,
              Lvm6.Subfield32.Deployed.chkDirect, VerifierProgram.after] at ha1
          · cases es₁ <;> simp [VerifierProgram.after] at ha1
      | query i' ps' k' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i' ps' k')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          split_ifs at h2
          · cases l₂' <;> simp [Lvm6.Subfield32.Deployed.finB, Lvm6.Subfield32.Deployed.finEOfIS,
              Lvm6.Subfield32.Deployed.chkDirect, VerifierProgram.after] at h2
          · cases l₂' <;> simp [VerifierProgram.after] at h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2

private theorem readFs_bind_after_reads {β : Type} :
    ∀ (n : ℕ) (f : List E2 → VerifierProgram β) (es : List E) (q : VerifierProgram β),
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface n >>= f).after (es.map Ev.read) = some q →
      (es.length < n ∧ ∃ k', q = .read k') ∨
      (n ≤ es.length ∧ (f ((es.take n).map e2OfE)).after ((es.drop n).map Ev.read) = some q) := by
  intro n
  induction n with
  | zero =>
    intro f es q h
    exact Or.inr ⟨Nat.zero_le _, by simpa [Lvm6.Whir.readFs, Bind.bind, Pure.pure, VerifierProgram.bind] using h⟩
  | succ n ih =>
    intro f es q h
    cases es with
    | nil =>
      refine Or.inl ⟨Nat.zero_lt_succ n, ?_⟩
      simp only [List.map_nil, Lvm6.Whir.readFs, Lvm6.Whir.readF, Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2,
        VerifierProgram.readScalar, Bind.bind, Pure.pure, VerifierProgram.bind, VerifierProgram.after,
        Option.some.injEq] at h
      exact ⟨_, h.symm⟩
    | cons e es' =>
      simp only [List.map_cons, Lvm6.Whir.readFs, Lvm6.Whir.readF, Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2,
        VerifierProgram.readScalar, Bind.bind, Pure.pure, VerifierProgram.bind, VerifierProgram.after,
        VerifierProgram.bind_assoc] at h
      have h' : (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface n >>= fun xs => f (e2OfE e :: xs)).after (es'.map Ev.read) = some q := h
      rcases ih (fun xs => f (e2OfE e :: xs)) es' q h' with ⟨hlt, hkr⟩ | ⟨hle, ha⟩
      · exact Or.inl ⟨Nat.succ_lt_succ hlt, hkr⟩
      · exact Or.inr ⟨Nat.succ_le_succ hle, by simpa using ha⟩

private theorem midLevel_subOK {n ℓ n' ℓ' : ℕ}
    (M : Lvm6.Whir.MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ')
    (rest : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE n' ℓ')
    (i : ℕ) (hi_eq : M.i = i) (hi3 : i < 3) (hi1 : i + 1 < 3)
    (hsh : M.ht = mchgTreeHt (i + 1) ∧ V.capOfL Cert.levs4 M.ht M.wd = 0 ∧
      8 * min (V.occL Cert.levs4 M.ht M.wd) M.wd = mchgLeafBytes (i + 1))
    (hTQ : M.TQ = queryT.getD i 0) (hkq : M.L.kq = mchgDrawKq i)
    (htle : M.L.t ≤ (mchgDrawKq i + 1) * mchgDrawC i)
    (hnBind : 0 < M.nBind)
    (hrowBind : M.rowBind = Lvm6.Subfield32.Deployed.rowsToE2)
    (hpos : ∀ (qv : List E2) (k : Fin M.L.t),
      (Lvm6.Whir.qPos M.L qv k : ℕ) % 2 ^ mchgTreeHt i =
        (drawDig (mchgTreeHt i) (qv.getD (k.val / mchgDrawC i) 0) (k.val % mchgDrawC i)).val)
    (hrest : ∀ w' σ', MchgSubOK (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w' σ') (i + 2))
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ : E2) :
    MchgSubOK (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid M rest) w σ) (i + 1) := by
  unfold Lvm6.Whir.ladPS
  refine mchgSubOK_bind_noCapOpn (noCapOpn_roundsPT _ _) fun rs => ?_
  -- Expand `tailP2 >>= fun o => ladPS rest ...` using `VerifierProgram.bind_assoc`
  have hAssoc : (Lvm6.Whir.tailP2 M.L Lvm6.Whir.chalE2T M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs) >>= fun o =>
        Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
          (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w) o)
          (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)) =
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface M.L.nh >>= fun hi =>
        VerifierProgram.readCommitment M.ht M.wd >>= fun _ =>
        Lvm6.Whir.chalE2T.sep >>= fun _ =>
        Lvm6.Whir.chalE2T.grpT M.TO ((M.L.ko + 1) + M.L.ko) >>= fun zv =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y' =>
        Lvm6.Whir.chalE2T.grpT M.TQ M.L.kq >>= fun qv =>
        VerifierProgram.queryOpenings M.i (List.ofFn fun k => (Lvm6.Whir.qPos M.L qv k : ℕ)) >>= fun rows =>
        Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface M.nBind >>= fun rb =>
        VerifierProgram.require (rb = M.rowBind rows ∧ rows.length = M.L.t ∧ rows.all (fun r => r.length == 32)) >>= fun _ =>
        Lvm6.Whir.chalE2T.sep >>= fun _ =>
        Lvm6.Whir.chalE2T.grpT M.TLam 0 >>= fun lv =>
        let lam := lv.getD 0 0
        let cSum := ∑ k : Fin M.L.t, lam ^ ((k : ℕ) + 3) * M.vals rs hi (Lvm6.Whir.qPos M.L qv) rows k
        Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
          (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w)
            ⟨hi, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).1, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).2,
              y, y', Lvm6.Whir.qPos M.L qv, lam, cSum⟩)
          (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) y y' lam cSum)) := by
    unfold Lvm6.Whir.tailP2
    have hRetBind : ∀ {α β : Type} (a : α) (f : α → VerifierProgram β),
        VerifierProgram.bind (.ret a) f = f a := fun _ _ => rfl
    simp only [Bind.bind, Pure.pure, VerifierProgram.bind_assoc, hRetBind]
  rw [hAssoc]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun hi =>
    mchgSubOK_commit_sep M.ht M.wd (i + 1) _ ⟨hi1, hsh⟩ fun _ =>
      mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun zv =>
        mchgSubOK_bind_noCapOpn noCapOpn_readF fun y =>
          mchgSubOK_bind_noCapOpn noCapOpn_readF fun y' => ?_
  let mkNext : List E2 → List (List K) → List E2 → VerifierProgram Bool := fun qv rows lv =>
    let lam := lv.getD 0 0
    let cSum := ∑ k : Fin M.L.t, lam ^ ((k : ℕ) + 3) * M.vals rs hi (Lvm6.Whir.qPos M.L qv) rows k
    Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
      (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w)
        ⟨hi, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).1, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).2,
          y, y', Lvm6.Whir.qPos M.L qv, lam, cSum⟩)
      (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) y y' lam cSum)
  let afterQ : List E2 → List (List K) → VerifierProgram Bool := fun qv rows =>
    Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface M.nBind >>= fun rb =>
    VerifierProgram.require (rb = M.rowBind rows ∧ rows.length = M.L.t ∧ rows.all (fun r => r.length == 32)) >>= fun _ =>
    Lvm6.Whir.chalE2T.sep >>= fun _ =>
    Lvm6.Whir.chalE2T.grpT M.TLam 0 >>= fun lv =>
    mkNext qv rows lv
  let cont : List E2 → VerifierProgram Bool := fun qv =>
    VerifierProgram.queryOpenings M.i (List.ofFn fun k => (Lvm6.Whir.qPos M.L qv k : ℕ)) >>= afterQ qv
  have hAfterSub : ∀ qv rows, MchgSubOK (afterQ qv rows) (i + 2) := fun qv rows =>
    mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun _ =>
      mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ =>
        mchgSubOK_bind_noCapOpn noCapOpn_sep fun _ =>
          mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun _ => hrest _ _
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, l₁, l₂, rfl, h1, hl2, h2⟩
    · cases q with
      | ret qv => simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind] at heq
      | commit ht'' w'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noCommit l ht'' w'' k'')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          have hlen : (commits (h_pre ++ l₁ ++ [Ev.query rows])).length = i + 2 := by
            rw [VerifierProgram.commits_app, VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits, hn0]
          simpa [List.append_assoc] using (hAfterSub qv rows).hCommit (h_pre ++ l₁ ++ [Ev.query rows]) l₂' ht' w' k hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro h_pre l i' ps k hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, l₁, l₂, rfl, h1, hl2, h2⟩
    · cases q with
      | ret qv =>
        obtain ⟨hc, x, c0, cs, hlen, hpow, rfl, rfl⟩ := grp6T_after_ret M.TQ M.L.kq hq
        simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨rfl, rfl, -⟩ := heq
        have htr : trailingSamples (h_pre ++ Ev.read x :: Ev.sample c0 :: cs.map Ev.sample) = c0 :: cs :=
          trailingSamples_grp6T h_pre x c0 cs
        rw [htr, VerifierProgram.commits_app, hc, List.append_nil, hn0, hi_eq]
        refine ⟨hi3, by omega, by simpa using htle, by simp [hlen, hkq], by rwa [← hTQ], ?_⟩
        intro r hr
        simp only [List.length_ofFn] at hr
        simp only [List.getElem_ofFn]
        rw [hpos (e2OfE c0 :: cs.map e2OfE) ⟨r, hr⟩]
        have hdiv : r / mchgDrawC i < mchgDrawKq i + 1 := by
          have hcpos : 0 < mchgDrawC i := by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
          exact (Nat.div_lt_iff_lt_mul hcpos).mpr (lt_of_lt_of_le hr htle)
        have hgd : (e2OfE c0 :: cs.map e2OfE).getD (r / mchgDrawC i) 0 = e2OfE ((c0 :: cs).getD (r / mchgDrawC i) 0) := by
          cases hq' : r / mchgDrawC i with
          | zero => rfl
          | succ m =>
            have hm : m < cs.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
              List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
        rw [hgd]
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          have hlen : (commits (h_pre ++ l₁ ++ [Ev.query rows])).length = i + 2 := by
            rw [VerifierProgram.commits_app, VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits, hn0]
          simpa [List.append_assoc] using (hAfterSub qv rows).hQuery (h_pre ++ l₁ ++ [Ev.query rows]) l₂' i' ps k hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro l i' ps k ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, _, l₂, _, _, hl2, h2⟩
    · cases q with
      | ret qv =>
        simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨-, -, rfl⟩ := heq
        have hsep : ∀ rows, (Lvm6.Whir.chalE2T.sep.bind fun _ => (Lvm6.Whir.chalE2T.grpT M.TLam 0).bind fun lv => mkNext qv rows lv) =
            .sample (fun _ => (Lvm6.Whir.chalE2T.grpT M.TLam 0).bind fun lv => mkNext qv rows lv) := fun _ => by
          simp only [Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2, Lvm.E2V.e2Sep, VerifierProgram.sampleChallenge,
            Bind.bind, Pure.pure, VerifierProgram.bind]
        refine ⟨fun rows => ?_, fun rows es ht' w' kc haC => ?_, fun rows₁ rows₂ es₁ es₂ k₁ k₂ ha1 ha2 => ?_⟩
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnBind)
          simp only [afterQ, hm, Lvm6.Whir.readFs, Lvm6.Whir.readF, Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2,
            VerifierProgram.readScalar, Bind.bind, Pure.pure, VerifierProgram.bind]
          exact .inl ⟨_, rfl⟩
        · rcases readFs_bind_after_reads M.nBind _ es (.commit ht' w' kc) haC with ⟨_, _, hEq⟩ | ⟨_, hpost⟩
          · cases hEq
          · simp only [VerifierProgram.require, Bind.bind, Pure.pure] at hpost
            split_ifs at hpost <;> simp only [VerifierProgram.bind] at hpost
            · rw [hsep rows] at hpost
              cases hd : es.drop M.nBind <;> simp [hd, VerifierProgram.after] at hpost
            · cases hd : es.drop M.nBind <;> simp [hd, VerifierProgram.after] at hpost
        · rcases readFs_bind_after_reads M.nBind _ es₁ (.sample k₁) ha1 with ⟨_, _, hEq⟩ | ⟨hle1, hpost1⟩
          · cases hEq
          · rcases readFs_bind_after_reads M.nBind _ es₂ (.sample k₂) ha2 with ⟨_, _, hEq⟩ | ⟨hle2, hpost2⟩
            · cases hEq
            · simp only [VerifierProgram.require, Bind.bind, Pure.pure] at hpost1 hpost2
              split_ifs at hpost1 with hcond1 <;> simp only [VerifierProgram.bind] at hpost1
              · split_ifs at hpost2 with hcond2 <;> simp only [VerifierProgram.bind] at hpost2
                · rw [hsep rows₁] at hpost1; rw [hsep rows₂] at hpost2
                  cases hd1 : es₁.drop M.nBind with
                  | cons _ _ => rw [hd1] at hpost1; simp [VerifierProgram.after] at hpost1
                  | nil =>
                    cases hd2 : es₂.drop M.nBind with
                    | cons _ _ => rw [hd2] at hpost2; simp [VerifierProgram.after] at hpost2
                    | nil =>
                      have hlen1 : es₁.length = M.nBind := by
                        have := List.drop_eq_nil_iff.mp hd1; omega
                      have hlen2 : es₂.length = M.nBind := by
                        have := List.drop_eq_nil_iff.mp hd2; omega
                      refine ⟨by omega, fun hes => ?_⟩
                      subst hes
                      rw [hd1] at hpost1; rw [hd2] at hpost2
                      simp only [List.map_nil, VerifierProgram.after, Option.some.injEq,
                        VerifierProgram.sample.injEq] at hpost1 hpost2
                      have hrows_eq : rows₁ = rows₂ := by
                        have hb1 := hcond1.1
                        have hb2 := hcond2.1
                        rw [hrowBind] at hb1 hb2
                        exact Lvm6.Subfield32.Deployed.rowsToE2_inj
                          (hcond1.2.1.trans hcond2.2.1.symm)
                          (fun r hr => of_decide_eq_true (by
                            simpa using List.all_eq_true.mp hcond1.2.2 r hr))
                          (fun r hr => of_decide_eq_true (by
                            simpa using List.all_eq_true.mp hcond2.2.2 r hr))
                          (hb1.symm.trans hb2)
                      rw [← hpost1, ← hpost2, hrows_eq]
                · cases hd2 : es₂.drop M.nBind <;> simp [hd2, VerifierProgram.after] at hpost2
              · cases hd1 : es₁.drop M.nBind <;> simp [hd1, VerifierProgram.after] at hpost1
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          exact (hAfterSub qv rows).hAfterQ l₂' i' ps k h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2

private theorem whirPB_subOK (cl : StackClaim6) : MchgSubOK (Lvm6.Subfield32.Deployed.whirPB cl) 1 := by
  unfold Lvm6.Subfield32.Deployed.whirPB Lvm6.Subfield32.Deployed.ladB
  refine midLevel_subOK Lvm6.Subfield32.Deployed.midB0L _ 0 rfl (by decide) (by decide)
    ⟨rfl, by decide +kernel, by decide +kernel⟩ rfl rfl (by decide) (by decide) rfl ?_ ?_ _ _
  · intro qv k
    simp only [Lvm6.Whir.qPos, Lvm6.Subfield32.Deployed.midB0L, Lvm6.Subfield32.Deployed.midEOfWS,
      Lvm6.Subfield32.Deployed.tailE2, Lvm6.Whir.posE2, mchgTreeHt, mchgDrawC, drawDig]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
  · intro w1 σ1
    refine midLevel_subOK Lvm6.Subfield32.Deployed.midB1 _ 1 rfl (by decide) (by decide)
      ⟨rfl, by decide +kernel, by decide +kernel⟩ rfl rfl (by decide) (by decide) rfl ?_
      (fun w2 σ2 => finPS_finB_subOK w2 σ2) w1 σ1
    intro qv k
    simp only [Lvm6.Whir.qPos, Lvm6.Subfield32.Deployed.midB1, Lvm6.Subfield32.Deployed.midEOfWS,
      Lvm6.Subfield32.Deployed.tailE2, Lvm6.Whir.posE2, mchgTreeHt, mchgDrawC, drawDig]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))

private theorem P2_subOK (x : List UInt8) : MchgSubOK (Lvm6.Subfield32.Snd.P₂ x) 0 := by
  unfold Lvm6.Subfield32.Snd.P₂ Lvm6.Subfield32.SpecB.progB Lvm6.Subfield32.SpecB.restB
  have hNoSp : NoCapOpn Lvm6.SPB.spongeBodyB :=
    noCapOpn_of_follows (Lvm6.SPB.spongeBodyB_follows (levsB P17B)) (by decide +kernel)
  have hNoTy : NoCapOpn (Lvm6.PhB.typedProgB (V.iBdep (hdrView P17B x)).Ti0 (V.iBdep (hdrView P17B x)).Ti1
      (V.iBdep (hdrView P17B x)).pwA (V.iBdep (hdrView P17B x)).pwB (V.iBdep (hdrView P17B x)).acc) :=
    noCapOpn_of_follows (Lvm6.PhB.typedProgB_follows _ _ _ _ _ (levsB P17B)) (by decide +kernel)
  have hNoFb : ∀ sp o, NoCapOpn (Lvm6.ProgB.frobEndB sp o) := fun sp o =>
    noCapOpn_of_follows (Lvm6.frobEndB_follows (levsB P17B) sp o) (by decide +kernel)
  have hNoRg : ∀ fb cs, NoCapOpn (Lvm6.ProgB.ringPhaseB P17B fb cs) := fun fb cs =>
    noCapOpn_of_follows (Lvm6.ringPhaseB_follows P17B (levsB P17B) fb cs) (by decide +kernel)
  have hNoE2R : NoCapOpn Lvm.E2V.e2Read := noCapOpn_readF
  have hComEq : (Lvm6.ProgB.commitB >>= fun c =>
      Lvm6.SPB.spongeBodyB >>= fun s =>
      Lvm6.PhB.typedProgB (V.iBdep (hdrView P17B x)).Ti0 (V.iBdep (hdrView P17B x)).Ti1
        (V.iBdep (hdrView P17B x)).pwA (V.iBdep (hdrView P17B x)).pwB (V.iBdep (hdrView P17B x)).acc >>= fun o =>
      Lvm6.ProgB.frobEndB s.spClaim o >>= fun fb =>
      VerifierProgram.require (1 + (c.1 :: c.2 :: (s.claims ++ Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o)).length ≤ P17B.J₀) >>= fun _ =>
      Lvm6.ProgB.ringPhaseB P17B fb (c.1 :: c.2 :: (s.claims ++ Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o)) >>= fun cl =>
      Lvm6.Subfield32.Deployed.whirPB cl) =
      (VerifierProgram.readCommitment 26 32 >>= fun _ =>
        grp6 (P17B.lvl 0).gOod (2 * P17B.M - 1) >>= fun z =>
        Lvm.E2V.e2Read >>= fun y => Lvm.E2V.e2Read >>= fun y' =>
        Lvm6.SPB.spongeBodyB >>= fun s =>
        Lvm6.PhB.typedProgB (V.iBdep (hdrView P17B x)).Ti0 (V.iBdep (hdrView P17B x)).Ti1
          (V.iBdep (hdrView P17B x)).pwA (V.iBdep (hdrView P17B x)).pwB (V.iBdep (hdrView P17B x)).acc >>= fun o =>
        Lvm6.ProgB.frobEndB s.spClaim o >>= fun fb =>
        VerifierProgram.require (1 + (((fun pt => eqPt (z.take P17B.M) pt, y) ::
          (fun pt => eqPt (z.drop P17B.M) pt, y') ::
          (s.claims ++ Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o))).length ≤ P17B.J₀) >>= fun _ =>
        Lvm6.ProgB.ringPhaseB P17B fb
          (((fun pt => eqPt (z.take P17B.M) pt, y) ::
            (fun pt => eqPt (z.drop P17B.M) pt, y') ::
            (s.claims ++ Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o))) >>= fun cl =>
        Lvm6.Subfield32.Deployed.whirPB cl) := by
    unfold Lvm6.ProgB.commitB
    have hRetBind : ∀ {α β : Type} (a : α) (f : α → VerifierProgram β),
        VerifierProgram.bind (.ret a) f = f a := fun _ _ => rfl
    simp only [Bind.bind, Pure.pure, VerifierProgram.bind_assoc, hRetBind]
    rfl
  rw [hComEq]
  refine mchgSubOK_commit_grp 26 32 (P17B.lvl 0).gOod (2 * P17B.M - 1) 0 _
    ⟨by decide, rfl, by decide +kernel, by decide +kernel⟩ fun _ =>
      mchgSubOK_bind_noCapOpn hNoE2R fun _ =>
        mchgSubOK_bind_noCapOpn hNoE2R fun _ =>
          mchgSubOK_bind_noCapOpn hNoSp fun _ =>
            mchgSubOK_bind_noCapOpn hNoTy fun _ =>
              mchgSubOK_bind_noCapOpn (hNoFb _ _) fun _ =>
                mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ =>
                  mchgSubOK_bind_noCapOpn (hNoRg _ _) fun cl => whirPB_subOK cl

end MchgProgOKProof

/-- **Full `MchgProgOK` structural certificate** for the deployed three-shape union scheme (`scheme4` with `Subfield32.Snd.P₂`). -/
theorem mchgProgOK_scheme4 (Φ : Phases) (vk : Digest) (ok₂ : Digest → List UInt8 → Bool) :
    MchgProgOK (scheme4 Φ vk Lvm6.Subfield32.Snd.P₂ ok₂) mode4 := by
  have hP : ∀ x, mode4 x = .mchg → (scheme4 Φ vk Lvm6.Subfield32.Snd.P₂ ok₂).P x = Lvm6.Subfield32.Snd.P₂ x := by
    intro x hmx
    have hxb : isBH x = true := by
      unfold mode4 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
    show (if isBH x = true then Lvm6.Subfield32.Snd.P₂ x else _) = _
    rw [hxb]; rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro x _ hmx l b k h
    rw [hP x hmx] at h
    exact Lvm6.Whir.noGrind_after (@Follows.noGrind Bool (Lvm6.Subfield32.Snd.P₂ x) _ (Lvm6.Subfield32.Snd.followsP₂ x)) h
  · intro x _ hmx h _ ht w k _ ha
    rw [hP x hmx] at ha
    simpa [Cert.scheme4, UB.mk3, Scheme.atS] using (P2_subOK x).hCommit [] h ht w k rfl ha
  · intro x _ hmx h _ i ps k _ ha
    rw [hP x hmx] at ha
    simpa using (P2_subOK x).hQuery [] h i ps k rfl ha
  · intro x _ hmx h _ i ps k _ ha
    rw [hP x hmx] at ha
    exact (P2_subOK x).hAfterQ h i ps k ha

/-! ## 7. `SameNQ` transport lemmas for Shape-B extraction & descent -/

theorem SameNQ.evSrcB {S : Scheme} {π : Proof} {L : Log} {srcs : List Src} {h₁ h₂ : List Ev}
    (hf : List.Forall₂ (XB.EvSrcB S π L) srcs h₁) (hs : SameNQ h₁ h₂) :
    List.Forall₂ (XB.EvSrcB S π L) srcs h₂ := by
  induction hf generalizing h₂ with
  | nil => cases hs; exact .nil
  | @cons s e₁ srcs' h₁' hse _ ih =>
    cases hs with
    | @cons _ e₂ _ h₂' he hs' =>
      refine List.Forall₂.cons ?_ (ih hs')
      cases s <;> cases e₁ <;> cases e₂ <;> simp [XB.EvSrcB, EvSameNQ] at hse he ⊢
      · rwa [← he]
      · rwa [← he]

theorem SameNQ.map_evVal {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    h₁.map Lvm6.Whir.evVal = h₂.map Lvm6.Whir.evVal := by
  induction hs with
  | nil => rfl
  | @cons e₁ e₂ _ _ he _ ih =>
    cases e₁ <;> cases e₂ <;> simp [EvSameNQ, Lvm6.Whir.evVal] at he ⊢
    all_goals first | (subst he; exact ⟨rfl, ih⟩) | exact ⟨rfl, ih⟩ | exact ih

theorem SameNQ.firstCommit_eq {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Whir.firstCommit h₁ = Lvm6.Whir.firstCommit h₂ := by
  induction hs with
  | nil => rfl
  | @cons e₁ e₂ _ _ he _ ih =>
    cases e₁ <;> cases e₂ <;> simp [EvSameNQ, Lvm6.Whir.firstCommit] at he ⊢ <;> omega

theorem SameNQ.hasOodB_iff {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Whir.HasOodB h₁ ↔ Lvm6.Whir.HasOodB h₂ := by
  simp only [Lvm6.Whir.HasOodB, SameNQ.commits_eq hs, SameNQ.firstCommit_eq hs, hs.length_eq]

theorem SameNQ.claim0B_eq {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Whir.claim0B h₁ = Lvm6.Whir.claim0B h₂ := by
  have hm := SameNQ.map_evVal hs
  have hf := SameNQ.firstCommit_eq hs
  unfold Lvm6.Whir.claim0B Lvm6.Whir.oodZB Lvm6.Whir.oodYB
  rw [hf, List.map_take, List.map_drop, hm, ← List.map_drop, ← List.map_take]
  have hget : h₁[Lvm6.Whir.firstCommit h₂ + 46]?.map Lvm6.Whir.evVal =
      h₂[Lvm6.Whir.firstCommit h₂ + 46]?.map Lvm6.Whir.evVal := by
    rw [← List.getElem?_map, hm, List.getElem?_map]
  rw [hget]

theorem SameNQ.claim1B_eq {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Whir.claim1B h₁ = Lvm6.Whir.claim1B h₂ := by
  have hm := SameNQ.map_evVal hs
  have hf := SameNQ.firstCommit_eq hs
  unfold Lvm6.Whir.claim1B Lvm6.Whir.oodZB1 Lvm6.Whir.oodYB1
  rw [hf, List.map_take, List.map_drop, hm, ← List.map_drop, ← List.map_take]
  have hget : h₁[Lvm6.Whir.firstCommit h₂ + 47]?.map Lvm6.Whir.evVal =
      h₂[Lvm6.Whir.firstCommit h₂ + 47]?.map Lvm6.Whir.evVal := by
    rw [← List.getElem?_map, hm, List.getElem?_map]
  rw [hget]

theorem SameNQ.ballDB_eq {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Subfield32.Deployed.ballDB h₁ = Lvm6.Subfield32.Deployed.ballDB h₂ := by
  simp only [Lvm6.Subfield32.Deployed.ballDB, Lvm6.Whir.ballS, SameNQ.commits_eq hs]

theorem SameNQ.candsDB_eq {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Subfield32.Deployed.candsDB h₁ = Lvm6.Subfield32.Deployed.candsDB h₂ := by
  simp only [Lvm6.Subfield32.Deployed.candsDB, SameNQ.ballDB_eq hs, SameNQ.claim0B_eq hs, SameNQ.claim1B_eq hs]

theorem SameNQ.pinnedDB_iff {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Subfield32.Deployed.pinnedDB h₁ ↔ Lvm6.Subfield32.Deployed.pinnedDB h₂ := by
  simp only [Lvm6.Subfield32.Deployed.pinnedDB, SameNQ.hasOodB_iff hs, SameNQ.candsDB_eq hs]

theorem SameNQ.extB_iff (i : Lvm6.ProgB.InstB) {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Subfield32.Snd.ExtB i h₁ ↔ Lvm6.Subfield32.Snd.ExtB i h₂ := by
  simp only [Lvm6.Subfield32.Snd.ExtB, Lvm6.Subfield32.Deployed.IDBc, Lvm6.Subfield32.Deployed.IDB,
    SameNQ.pinnedDB_iff hs, SameNQ.candsDB_eq hs]

open Classical in
theorem SameNQ.pick6_IDB {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    pick6 Lvm6.Subfield32.Deployed.IDB h₁ = pick6 Lvm6.Subfield32.Deployed.IDB h₂ := by
  have hc := SameNQ.candsDB_eq hs
  unfold pick6
  simp only [Lvm6.Subfield32.Deployed.IDB]
  exact congrArg (fun S : Set Stack => if hq : ∃ q, q ∈ S then Classical.choose hq else fun _ => 0) hc

/-! ## 8. Available-log `G6` and `Pure-Leaf_16` extraction under `μMchg` -/

theorem g6_of_avail4_mchg (hB : V.staticOk6 V.base6 = true) (VSB : SProg)
    (ok₂ : Digest → List UInt8 → Bool) (vk : Digest)
    (KM : KCertMchg (scheme4 (V.Φ6 V.base6 hB) vk Lvm6.Subfield32.Snd.P₂ ok₂) mode4
      (Rel (accV (Cert.VScU4 VSB) vk)))
    (hK0 : ∀ x h, isBH x = false → isLeafH x = false → (KM.K0.B x h ↔ (Cert.K0 hB VSB vk).B x h))
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev} (hb : isB π = false) (hl : isLeaf π = false)
    (hoff : ¬ BadOff L) (hμ : μMchg (S := scheme4 (V.Φ6 V.base6 hB) vk Lvm6.Subfield32.Snd.P₂ ok₂) mode4 KM L < 1)
    (hacc : (VBip (scheme4 (V.Φ6 V.base6 hB) vk Lvm6.Subfield32.Snd.P₂ ok₂) mode4 c π).runLog L = some true)
    (hE : ExBip (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk) (fun _ => .tag228)
      (fun _ x h => (x, h)) c π L = some (x, h)) :
    X.G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) x h := by
  have hNoFS := noMerkleFS_scheme4 (V.Φ6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk
    Lvm6.Subfield32.Snd.P₂ ok₂ Lvm6.Subfield32.Snd.followsP₂
  have hProg := mchgProgOK_scheme4 (V.Φ6 V.base6 hB) vk ok₂
  have hTag0 := commitsTagOK0_scheme4 (V.Φ6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk
    Lvm6.Subfield32.Snd.P₂ ok₂
  obtain ⟨x', h', -, -, hEx, hcase⟩ :=
    final_good_mchg (S := scheme4 (V.Φ6 V.base6 hB) vk Lvm6.Subfield32.Snd.P₂ ok₂) mode4 KM hNoFS hProg hTag0 L c π hoff hμ hacc
  have hE3 := (ExBip4_off (V.Φ6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk
    Lvm6.Subfield32.Snd.P₂ ok₂ (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb hl).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = false := by
    rw [(ExBip_hdr hE).1]
    change isBH (π.data.toList.take 824) = false
    rw [Cert.isBH_take π 824 (by norm_num)]
    exact hb
  have hxl : isLeafH x = false := by
    rw [(ExBip_hdr hE).1]
    change isLeafH (π.data.toList.take 824) = false
    rw [Lvm6.Leaf.isLeafH_take π 824 (by norm_num)]
    exact hl
  have hmx : mode4 x = .tag228 := by simp [mode4, hxb]
  rcases hcase with ⟨_, hr, ha, hBd, -, -⟩ | ⟨hmchg, _⟩
  · change (if isBH x = true then _ else if isLeafH x = true then _ else
      ((schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).P x)).Reachable h at hr
    change (if isBH x = true then _ else if isLeafH x = true then _ else
      ((schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).P x)).after h = some (.ret true) at ha
    simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte] at hr ha
    have hBd0 : ¬ (Cert.K0 hB VSB vk).B x h := fun hb0 => hBd ((hK0 x h hxb hxl).mpr hb0)
    have hD : (SI6G (V.phaseSpecs6 V.base6 hB) (V.openGood6 V.base6 hB) P17 vk x).D [] h := by
      by_contra hD
      exact hBd0 (Or.inl hD)
    exact (SI6G (V.phaseSpecs6 V.base6 hB) (V.openGood6 V.base6 hB) P17 vk x).post
      (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl
  · rw [hmx] at hmchg; cases hmchg

theorem ExBip_hdr_leaf {vk c : Digest} {modeX : List UInt8 → BipMode}
    {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExBip (schemeLeaf vk) modeX (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take 824 ∧ 824 ≤ π.size := by
  unfold ExBip at hE
  have hh : (schemeLeaf vk).hdr π = V.hdr6 (toV P17) π := rfl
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

theorem gLeaf_of_avail4_mchg (hB : V.staticOk6 V.base6 = true) (VSB : SProg)
    (ok₂ : Digest → List UInt8 → Bool) (vk : Digest)
    (KM : KCertMchg (scheme4 (V.Φ6 V.base6 hB) vk Lvm6.Subfield32.Snd.P₂ ok₂) mode4
      (Rel (accV (Cert.VScU4 VSB) vk)))
    (hKL : ∀ x h, isLeafH x = true → (KM.K0.B x h ↔ (Cert.KLeafU hB VSB vk).B x h))
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev} (hl : isLeaf π = true)
    (hoff : ¬ BadOff L) (hμ : μMchg (S := scheme4 (V.Φ6 V.base6 hB) vk Lvm6.Subfield32.Snd.P₂ ok₂) mode4 KM L < 1)
    (hacc : (VBip (scheme4 (V.Φ6 V.base6 hB) vk Lvm6.Subfield32.Snd.P₂ ok₂) mode4 c π).runLog L = some true)
    (hE : ExBip (schemeLeaf vk) (fun _ => .tag228) (fun _ x h => (x, h)) c π L = some (x, h)) :
    ExtLeaf x h ∧ RGLeaf h := by
  have hNoFS := noMerkleFS_scheme4 (V.Φ6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk
    Lvm6.Subfield32.Snd.P₂ ok₂ Lvm6.Subfield32.Snd.followsP₂
  have hProg := mchgProgOK_scheme4 (V.Φ6 V.base6 hB) vk ok₂
  have hTag0 := commitsTagOK0_scheme4 (V.Φ6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk
    Lvm6.Subfield32.Snd.P₂ ok₂
  obtain ⟨x', h', -, -, hEx, hcase⟩ :=
    final_good_mchg (S := scheme4 (V.Φ6 V.base6 hB) vk Lvm6.Subfield32.Snd.P₂ ok₂) mode4 KM hNoFS hProg hTag0 L c π hoff hμ hacc
  have hE3 := (ExBip4_leaf (V.Φ6 V.base6 hB) vk Lvm6.Subfield32.Snd.P₂ ok₂
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hl).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxl : isLeafH x = true := by
    rw [(ExBip_hdr_leaf hE).1, Lvm6.Leaf.isLeafH_take π 824 (by norm_num)]
    exact hl
  have hxb : isBH x = false := isBH_of_isLeafH hxl
  have hmx : mode4 x = .tag228 := by simp [mode4, hxb]
  rcases hcase with ⟨_, hr, ha, hBd, -, -⟩ | ⟨hmchg, _⟩
  · change (if isBH x = true then _ else if isLeafH x = true then progLeaf x else _).Reachable h at hr
    change (if isBH x = true then _ else if isLeafH x = true then progLeaf x else _).after h = some (.ret true) at ha
    simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte] at hr ha
    have hBdL : ¬ (Cert.KLeafU hB VSB vk).B x h := fun hbL => hBd ((hKL x h hxl).mpr hbL)
    have hD : (specLeafG x).D [] h := by
      by_contra hD
      exact hBdL (Or.inl hD)
    exact (specLeafG x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl
  · rw [hmx] at hmchg; cases hmchg

end Lvm6.BipBridge
