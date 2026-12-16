-- Adaptive transcript forest adapted from ArthurOstapenko bdf611d.
import FocusReach
import FocusKS
import BipartiteMerkle
import LvmFSGen
import Lvm6WhirST

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Lvm.Bip

open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying)
open Lvm6.Params17BS
open Lvm6.Whir (Snap SnapOK AnsOK AReach ASpec drawDig)
open scoped NNReal

attribute [local irreducible] Finset.univ

/-- Per-statement Merkle mode inside the unified compiler:
  * `tag228`: legacy P17 228-bit Merkle (`64 B` nodes, raw leaves, tag `0`),
  * `mchg`: Shape-B MCHG-Merkle (`69 B` internal nodes, `261/349 B` leaves with `hdr5` suffix, tag `1`). -/
inductive BipMode : Type
  | tag228
  | mchg
  deriving DecidableEq

/-! ## 1. Compiled verifier (`VBip`) and MCHG/P17 Merkle climbs -/

/-- MCHG-Merkle climb of `n` levels starting at `level` above the leaf (`level = 0` directly above leaf).
At step `level`, the parent is at depth `ht - 1 - level` and index `q / 2`, combining two children at depth
`ht - level` (trimmed to `mchgBytes tree (ht - level)`). -/
def climbMchg (tree ht level : ℕ) : ℕ → Digest → ℕ → Bytes → OProg (Option (Digest × Bytes))
  | 0, d, _, body => .ret (some (d, body))
  | n + 1, d, q, body =>
    if body.length < 32 then .ret none else
    .query (Lvm6.FocusWire.pathQueryMchg tree (ht - 1 - level) (q / 2) d (dg body) (q % 2))
      fun d' => climbMchg tree ht (level + 1) n d' (q / 2) (body.drop 32)

/-- Open one position of commitment `tree` under `BipMode`:
  * `tag228`: identical to `Scheme.openOne` (`64 B` internal nodes, raw leaf),
  * `mchg`: leaf query `leafQueryMchg tree (p % 2^ht) row`, then `climbMchg tree ci.ht 0 (ci.ht - ci.lv)`. -/
def openOneBip (S : Scheme) (m : BipMode) (tree : ℕ) (ci : CapI) (p : ℕ) (body : Bytes) :
    OProg (Option (List K × Bytes)) :=
  match m with
  | .tag228 => S.openOne ci p body
  | .mchg =>
    if body.length < S.lb ci then .ret none else
    .query (Lvm6.FocusWire.leafQueryMchg tree (p % 2 ^ ci.ht) (body.take (S.lb ci))) fun d₀ =>
      (climbMchg tree ci.ht 0 (ci.ht - ci.lv) d₀ (p % 2 ^ ci.ht) (body.drop (S.lb ci))).bind fun
        | some (top, rest) =>
          .ret (if ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top then
            some (S.padRow ci (body.take (S.lb ci)), rest) else none)
        | none => .ret none

/-- Open positions in order for commitment `tree` under `BipMode`. -/
def openAllBip (S : Scheme) (m : BipMode) (tree : ℕ) (ci : CapI) :
    List ℕ → Bytes → OProg (Option (List (List K) × Bytes))
  | [], body => .ret (some ([], body))
  | p :: ps, body => (openOneBip S m tree ci p body).bind fun
      | some (r, rest) => (openAllBip S m tree ci ps rest).bind fun
          | some (rs, rest') => .ret (some (r :: rs, rest'))
          | none => .ret none
      | none => .ret none

theorem openAllBip_tag228 (S : Scheme) (tree : ℕ) (ci : CapI) (ps : List ℕ) (body : Bytes) :
    openAllBip S .tag228 tree ci ps body = S.openAll ci ps body := by
  induction ps generalizing body with
  | nil => rfl
  | cons p ps ih =>
    simp only [openAllBip, Scheme.openAll, openOneBip]
    congr 1; funext o
    cases o with
    | none => rfl
    | some r => simp only [ih]; rfl

/-- Compiled run with read widths under a fixed `BipMode`. -/
def runWBip (S : Scheme) (m : BipMode) :
    ℕ → VerifierProgram Bool → Digest → Bytes → List CapI → Bytes → OProg Bool
  | _, .ret b, _, _, _, body => .ret (b && body.isEmpty)
  | _, .fail, _, _, _, _ => .ret false
  | _, .grind _ _, _, _, _, _ => .ret false
  | n, .read k, st, buf, caps, body =>
    if body.length < S.rw n then .ret false else
    runWBip S m (n + 1) (k (S.decE (body.take (S.rw n)))) st (buf ++ body.take (S.rw n)) caps
      (body.drop (S.rw n))
  | n, .sample k, st, buf, caps, body =>
    if 32 + buf.length ≤ queryCap then
      .query (toQ (st.toList ++ buf)) fun a => runWBip S m n (k (S.chal a)) a [] caps body
    else .ret false
  | n, .commit ht w k, st, buf, caps, body =>
    if body.length < S.capBytes ht w then .ret false else
    runWBip S m n k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w))
  | n, .query i ps k, st, buf, caps, body =>
    match caps[i]? with
    | none => .ret false
    | some ci => (openAllBip S m i ci ps body).bind fun
      | some (rows, rest) => runWBip S m n (k rows) st buf caps rest
      | none => .ret false

theorem runWBip_tag228 (S : Scheme) (n : ℕ) (p : VerifierProgram Bool) (st : Digest) (buf : Bytes)
    (caps : List CapI) (body : Bytes) :
    runWBip S .tag228 n p st buf caps body = S.runW n p st buf caps body := by
  induction p generalizing n st buf caps body with
  | ret b => rfl
  | fail => rfl
  | grind _ _ _ => rfl
  | read k ih =>
    simp only [runWBip, Scheme.runW]
    split_ifs <;> [rfl; exact ih _ _ _ _ _ _]
  | sample k ih =>
    simp only [runWBip, Scheme.runW]
    split_ifs
    · congr 1; funext a; exact ih _ _ _ _ _ _
    · rfl
  | commit ht w k ih =>
    simp only [runWBip, Scheme.runW]
    split_ifs <;> [rfl; exact ih _ _ _ _ _]
  | query i ps k ih =>
    simp only [runWBip, Scheme.runW, openAllBip_tag228]
    cases caps[i]? with
    | none => rfl
    | some ci =>
      dsimp only; congr 1; funext o
      cases o with
      | none => rfl
      | some r => exact ih r.1 _ _ _ _ _

/-- Compiled verifier dispatching Merkle mode per statement `modeX x`. -/
def VBip (S : Scheme) (modeX : S.Stmt → BipMode) (c : Digest) (π : Proof) : OProg Bool :=
  match S.hdr π with
  | none => .ret false
  | some (x, body) =>
    if S.preOk c x then
      .query (toQ S.q0) fun a₀ => .query (S.seedQ a₀ x) fun st =>
        runWBip (S.atS x) (modeX x) 0 (S.P x) st [] [] body
    else .ret false

@[simp] theorem atS_openOneBip (S : Scheme) (m : BipMode) (tree : ℕ) (x : S.Stmt) :
    openOneBip (S.atS x) m tree = openOneBip S m tree := by
  cases m <;> rfl

@[simp] theorem atS_openAllBip (S : Scheme) (m : BipMode) (tree : ℕ) (x : S.Stmt) :
    openAllBip (S.atS x) m tree = openAllBip S m tree := by
  funext ci ps
  induction ps with
  | nil => rfl
  | cons p ps ih => funext body; simp only [openAllBip, ih, atS_openOneBip]

/-! ## 2. Canonical First-Preimage Words (`wordOfP17`, `wordOfMchg`) & Replay (`trunBip`, `ExBip`) -/

/-- Find the first log entry whose tag is `0` (P17 228-bit) and trimmed digest equals `v`. -/
def findProjected0 (L : Log) (v : Digest) : Option (ByteArray × Digest) :=
  L.find? fun e => decide (qTag e.1 = 0 ∧ trimDigest e.2 = v)

/-- Tag-0 228-bit inner descent (`P17`). -/
def descendInnerT (L : Log) : ℕ → Digest → ℕ → Option Digest
  | 0, v, _ => some v
  | n + 1, v, q => (findProjected0 L v).bind fun e =>
    if e.1.size = 64 then descendInnerT L n (Scheme.child e.1 (q / 2 ^ n % 2)) q else none

/-- Tag-0 228-bit root descent (`P17`). -/
def descendT (L : Log) : ℕ → Digest → ℕ → Option Digest
  | 0, v, _ => some v
  | n + 1, v, q => (findA L v).bind fun e =>
    if e.1.size = 64 then descendInnerT L n (Scheme.child e.1 (q / 2 ^ n % 2)) q else none

/-- First-preimage leaf bytes for legacy P17 (`tag228`). -/
def leafBytesP17 (L : Log) (ci : CapI) (p : ℕ) : Option Bytes :=
  (ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]?).bind fun v =>
    (descendT L (ci.ht - ci.lv) v (p % 2 ^ ci.ht)).bind fun d =>
      (if ci.ht - ci.lv = 0 then findA L d else findProjected0 L d).map fun e => qb e.1

/-- First-preimage word for legacy P17 (`tag228`). -/
def wordOfP17 (S : Scheme) (L : Log) (ci : CapI) : LeanVM.Protocol.Compile.Word :=
  fun p => S.padRow ci ((leafBytesP17 L ci p).getD [])

theorem wellShaped_wordOfP17 (S : Scheme) (L : Log) (ci : CapI) :
    WellShaped ci.wd (wordOfP17 S L ci) :=
  fun _ => S.length_padRow _ _

@[simp] theorem atS_wordOfP17 (S : Scheme) (x : S.Stmt) :
    wordOfP17 (S.atS x) = wordOfP17 S := rfl

/-- Index in `L` of the Fiat-Shamir `sep` query absorbing `st || buf` (equals `L.length` if absent). -/
def sepIdx (L : Log) (st : Digest) (buf : Bytes) : ℕ :=
  L.findIdx fun e => decide (e.1 = toQ (st.toList ++ buf))

/-- Canonical first-preimage leaf bytes for MCHG-Merkle in frozen commit log `Lc`. -/
def leafBytesMchg (Lc : Log) (tree : ℕ) (ci : CapI) (p : ℕ) : Option Bytes :=
  (ci.cap[0]?).bind fun root =>
    Lvm6.FocusWire.Frozen.tapeRow Lc tree ci.ht (p % 2 ^ ci.ht) root

/-- Canonical first-preimage word for MCHG-Merkle in frozen commit log `Lc`. -/
def wordOfMchg (S : Scheme) (Lc : Log) (tree : ℕ) (ci : CapI) : LeanVM.Protocol.Compile.Word :=
  fun p => S.padRow ci ((leafBytesMchg Lc tree ci p).getD [])

theorem wellShaped_wordOfMchg (S : Scheme) (Lc : Log) (tree : ℕ) (ci : CapI) :
    WellShaped ci.wd (wordOfMchg S Lc tree ci) :=
  fun _ => S.length_padRow _ _

@[simp] theorem atS_wordOfMchg (S : Scheme) (x : S.Stmt) :
    wordOfMchg (S.atS x) = wordOfMchg S := rfl

theorem padRow_append_suf (S : Scheme) (ci : CapI) (b suf : Bytes) (hb : b.length = S.lb ci) :
    S.padRow ci (b ++ suf) = S.padRow ci b := by
  unfold Scheme.padRow padRowOf rowOf
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have hlen : 8 * i + 8 ≤ b.length := by rw [hb]; unfold Scheme.lb; omega
  have hd : ((b ++ suf).drop (8 * i)).take 8 = (b.drop (8 * i)).take 8 := by
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  rw [hd]

/-- Separator buffer for an MCHG commitment: if the continuation is `.sample`, the separator FS query
is immediately on `buf'`; if the continuation is `.read` (e.g. `A3b` `commitB` without `p_B`), the
single following read is included in the separator FS query before `.sample`. -/
def commitSepBuf (S : Scheme) (k : VerifierProgram Bool) (buf' body' : Bytes) (nR : ℕ) : Bytes :=
  match k with
  | .read _ => buf' ++ body'.take (S.rw nR)
  | _ => buf'

/-- Compiled replay on a log under `BipMode`. For `.mchg`, each commitment `tree = caps.length` reads its
canonical word from the frozen prefix `L.take (sepIdx L st (commitSepBuf S k (buf ++ capRaw) body' (nReads h)))`. -/
def trunBip (S : Scheme) (m : BipMode) (L : Log) :
    VerifierProgram Bool → Digest → Bytes → List CapI → Bytes → List Ev →
      Option (Bool × List Ev)
  | .ret b, _, _, _, body, h => some (b && body.isEmpty, h)
  | .fail, _, _, _, _, h => some (false, h)
  | .grind _ _, _, _, _, _, h => some (false, h)
  | .read k, st, buf, caps, body, h =>
    if body.length < S.rw (nReads h) then some (false, h) else
    trunBip S m L (k (S.decE (body.take (S.rw (nReads h))))) st (buf ++ body.take (S.rw (nReads h))) caps
      (body.drop (S.rw (nReads h))) (h ++ [.read (S.decE (body.take (S.rw (nReads h))))])
  | .sample k, st, buf, caps, body, h =>
    if 32 + buf.length ≤ queryCap then
      (L.find? fun e => e.1 = toQ (st.toList ++ buf)).bind fun e =>
        trunBip S m L (k (S.chal e.2)) e.2 [] caps body (h ++ [.sample (S.chal e.2)])
    else some (false, h)
  | .commit ht w k, st, buf, caps, body, h =>
    if body.length < S.capBytes ht w then some (false, h) else
    let ci := S.capI ht w body
    let buf' := buf ++ body.take (S.capBytes ht w)
    let body' := body.drop (S.capBytes ht w)
    let W := match m with
      | .tag228 => wordOfP17 S L ci
      | .mchg => wordOfMchg S (L.take (sepIdx L st (commitSepBuf S k buf' body' (nReads h)))) caps.length ci
    trunBip S m L k st buf' (caps ++ [ci]) body' (h ++ [.commit ht w W])
  | .query i ps k, st, buf, caps, body, h =>
    match caps[i]? with
    | none => some (false, h)
    | some ci => ((openAllBip S m i ci ps body).runLog L).bind fun
      | some (rows, rest) => trunBip S m L (k rows) st buf caps rest (h ++ [.query rows])
      | none => some (false, h)

/-- Specification extractor under `modeX`. -/
def ExBip (S : Scheme) (modeX : S.Stmt → BipMode) {Wit' : Type}
    (ext : Digest → S.Stmt → List Ev → Wit') (c : Digest) (π : Proof) (L : Log) : Option Wit' :=
  match S.hdr π with
  | none => none
  | some (x, body) =>
    if S.preOk c x then
      (L.find? fun e => e.1 = toQ S.q0).bind fun e₀ =>
      (L.find? fun e => e.1 = S.seedQ e₀.2 x).bind fun e₁ =>
      (trunBip (S.atS x) (modeX x) L (S.P x) e₁.2 [] [] body []).bind fun r =>
        if r.1 then some (ext c x r.2) else none
    else none

theorem runLog_runWBip (S : Scheme) (m : BipMode) (L : Log) :
    ∀ (p : VerifierProgram Bool) (st : Digest) (buf : Bytes) (caps : List CapI) (body : Bytes) (h : List Ev),
      (runWBip S m (nReads h) p st buf caps body).runLog L =
        (trunBip S m L p st buf caps body h).map Prod.fst := by
  intro p
  induction p with
  | ret b => intros; simp [runWBip, trunBip, OProg.runLog]
  | fail => intros; simp [runWBip, trunBip, OProg.runLog]
  | grind _ _ _ => intros; simp [runWBip, trunBip, OProg.runLog]
  | read k ih =>
    intro st buf caps body h
    simp only [runWBip, trunBip]
    split_ifs
    · simp [OProg.runLog]
    · rw [← nReads_read h]; exact ih _ _ _ _ _ _
  | sample k ih =>
    intro st buf caps body h
    simp only [runWBip, trunBip]
    split_ifs
    · simp only [OProg.runLog]
      cases L.find? (fun e => decide (e.1 = toQ (st.toList ++ buf))) with
      | none => rfl
      | some e => rw [← nReads_sample h (S.chal e.2)]; exact ih _ _ _ _ _ _
    · simp [OProg.runLog]
  | commit ht w k ih =>
    intro st buf caps body h
    simp only [runWBip, trunBip]
    split_ifs
    · simp [OProg.runLog]
    · exact (congrArg (fun n => (runWBip S m n k _ _ _ _).runLog L) (nReads_commit h ht w _).symm).trans (ih _ _ _ _ _)
  | query i ps k ih =>
    intro st buf caps body h
    simp only [runWBip, trunBip]
    cases caps[i]? with
    | none => simp [OProg.runLog]
    | some ci =>
      simp only
      rw [OProgFacts.runLog_bind]
      cases (openAllBip S m i ci ps body).runLog L with
      | none => rfl
      | some r =>
        rcases r with _ | ⟨rows, rest⟩
        · simp [OProg.runLog]
        · rw [← nReads_query h rows]; exact ih rows _ _ _ _ _

theorem runLog_VBip (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) (c : Digest) (π : Proof) :
    (VBip S modeX c π).runLog L = match S.hdr π with
      | none => some false
      | some (x, body) =>
        if S.preOk c x then
          (L.find? fun e => e.1 = toQ S.q0).bind fun e₀ =>
          (L.find? fun e => e.1 = S.seedQ e₀.2 x).bind fun e₁ =>
          (trunBip (S.atS x) (modeX x) L (S.P x) e₁.2 [] [] body []).map Prod.fst
        else some false := by
  unfold VBip
  rcases S.hdr π with _ | ⟨x, body⟩
  · rfl
  · simp only
    split_ifs
    · simp only [OProg.runLog]
      cases L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rfl
      | some e₀ =>
        simp only [Option.bind_some]
        cases L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rfl
        | some e₁ => exact runLog_runWBip (S.atS x) (modeX x) L _ _ _ _ _ []
    · rfl

theorem ExBip_map (S : Scheme) (modeX : S.Stmt → BipMode) {W₁ W₂ : Type}
    (ext : Digest → S.Stmt → List Ev → W₁) (f : W₁ → W₂) (c : Digest) (π : Proof) (L : Log) :
    ExBip S modeX (fun c x h => f (ext c x h)) c π L = (ExBip S modeX ext c π L).map f := by
  unfold ExBip
  cases S.hdr π with
  | none => rfl
  | some p =>
    dsimp only
    split_ifs
    · cases L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rfl
      | some e₀ =>
        simp only [Option.bind_some]
        cases L.find? (fun e => decide (e.1 = S.seedQ e₀.2 p.1)) with
        | none => rfl
        | some e₁ =>
          simp only [Option.bind_some]
          cases trunBip (S.atS p.1) (modeX p.1) L (S.P p.1) e₁.2 [] [] p.2 [] with
          | none => rfl
          | some res => simp only [Option.bind_some]; split_ifs <;> rfl
    · rfl

/-! ## 3. Basic Log Helpers (`FullBad`, `BadP17`, `sepIdx`) & P17 Tag-0 Soundness -/

theorem nodup_fst_of_not_fullBad {L : Log} (hb : ¬ FullBad L) : (L.map Prod.fst).Nodup := by
  by_contra h; exact hb (Or.inl h)

theorem nodup_snd_of_not_fullBad {L : Log} (hb : ¬ FullBad L) : (L.map Prod.snd).Nodup := by
  by_contra h; exact hb (Or.inr (Or.inl h))

theorem not_inWins_of_not_fullBad {L : Log} (hb : ¬ FullBad L) {i j : ℕ} (hij : i ≤ j)
    {e e' : ByteArray × Digest} (hi : L[i]? = some e) (hj : L[j]? = some e') :
    ¬ InWins e'.2 e.1 := by
  intro hw
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact hb (Or.inr (Or.inr ⟨i, j, hij, hj', hw⟩))

theorem noWin_append_fullBad {L L₂ : Log} (hb : ¬ FullBad (L ++ L₂)) :
    ∀ e' ∈ L₂, ∀ e ∈ L, ¬ InWins e'.2 e.1 := by
  intro e' he' e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he'
  have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
  refine not_inWins_of_not_fullBad hb (i := i) (j := L.length + j) (by omega) ?_ ?_
  · rw [List.getElem?_append_left hiL]; exact hi
  · rw [List.getElem?_append_right (by omega)]; simpa using hj

theorem sepIdx_eq_of_getElem? {L : Log} (hnd : (L.map Prod.fst).Nodup) {j : ℕ} {st : Digest} {buf : Bytes}
    {a : Digest} (hj : L[j]? = some (toQ (st.toList ++ buf), a)) :
    sepIdx L st buf = j := by
  have hjlt : j < L.length := (List.getElem?_eq_some_iff.mp hj).1
  have hLj : L[j] = (toQ (st.toList ++ buf), a) := (List.getElem?_eq_some_iff.mp hj).2
  unfold sepIdx
  set p : ByteArray × Digest → Bool := fun e => decide (e.1 = toQ (st.toList ++ buf))
  have hltL : L.findIdx p < L.length :=
    List.findIdx_lt_length_of_exists ⟨L[j], List.getElem_mem hjlt, by simp [p, hLj]⟩
  have hsat : p (L[L.findIdx p]'hltL) = true := List.findIdx_getElem (p := p) (w := hltL)
  have heq1 : (L[L.findIdx p]'hltL).1 = toQ (st.toList ++ buf) := by simpa [p] using hsat
  exact idx_eq_of_fst hnd (List.getElem?_eq_getElem hltL) hj heq1

theorem sepIdx_append_of_mem {L L₂ : Log} {st : Digest} {buf : Bytes}
    (hm : ∃ e ∈ L, e.1 = toQ (st.toList ++ buf)) :
    sepIdx (L ++ L₂) st buf = sepIdx L st buf ∧ sepIdx L st buf < L.length := by
  obtain ⟨e, he, heq⟩ := hm
  have hlt : sepIdx L st buf < L.length := List.findIdx_lt_length_of_exists ⟨e, he, by simp [heq]⟩
  refine ⟨?_, hlt⟩
  unfold sepIdx at hlt ⊢
  rw [List.findIdx_append]
  simp only [hlt, ↓reduceIte]

theorem sepIdx_not_mem {L : Log} {st : Digest} {buf : Bytes}
    (hnm : toQ (st.toList ++ buf) ∉ L.map Prod.fst) :
    sepIdx L st buf = L.length := by
  unfold sepIdx
  exact List.findIdx_eq_length.mpr fun e he => by
    simp only [decide_eq_false_iff_not]
    intro h; exact hnm (List.mem_map.mpr ⟨e, he, h⟩)

theorem sepIdx_snoc_self {L : Log} {st : Digest} {buf : Bytes} {a : Digest}
    (hnm : toQ (st.toList ++ buf) ∉ L.map Prod.fst) :
    sepIdx (L ++ [(toQ (st.toList ++ buf), a)]) st buf = L.length := by
  unfold sepIdx
  rw [List.findIdx_append]
  have hlen : L.findIdx (fun e => decide (e.1 = toQ (st.toList ++ buf))) = L.length := sepIdx_not_mem hnm
  simp [hlen]

theorem tag0_eq_of_not_badP17 {L : Log} (hp : ¬ BadP17 L) {i j : ℕ}
    {ei ej : ByteArray × Digest} (hi : L[i]? = some ei) (hj : L[j]? = some ej)
    (ht1 : qTag ei.1 = 0) (ht2 : qTag ej.1 = 0) (heq : trimDigest ei.2 = trimDigest ej.2) :
    i = j := by
  obtain ⟨hiL, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjL, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hp (Or.inl ⟨i, j, hlt, hjL, ht1, ht2, heq⟩)
  · exact hp (Or.inl ⟨j, i, hgt, hiL, ht2, ht1, heq.symm⟩)

theorem noRef0_append_badP17 {L L₂ : Log} (hp : ¬ BadP17 (L ++ L₂)) :
    ∀ e' ∈ L₂, ∀ e ∈ L, qTag e'.1 = 0 → trimDigest e'.2 ∉ refDigests0 e.1 := by
  intro e' he' e he ht0 hit
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he'
  have hiL := (List.getElem?_eq_some_iff.mp hi).1
  have hjL := (List.getElem?_eq_some_iff.mp hj).1
  have hpos : L.length + j < (L ++ L₂).length := by simp only [List.length_append]; omega
  have h1 : (L ++ L₂)[i]'(by omega) = e := by
    have := List.getElem?_append_left hiL (l₂ := L₂); rw [hi] at this
    exact (List.getElem?_eq_some_iff.mp this).2
  have h2 : (L ++ L₂)[L.length + j]'hpos = e' := by
    have := List.getElem?_append_right (l₁ := L) (l₂ := L₂) (i := L.length + j) (by omega)
    rw [Nat.add_sub_cancel_left, hj] at this
    exact (List.getElem?_eq_some_iff.mp this).2
  exact hp (Or.inr ⟨i, L.length + j, by omega, hpos, by rw [h2]; exact ht0, by rw [h1, h2]; exact hit⟩)

theorem findProjected0_mem {L : Log} {v : Digest} {e : ByteArray × Digest}
    (h : findProjected0 L v = some e) : e ∈ L ∧ qTag e.1 = 0 ∧ trimDigest e.2 = v := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [decide_eq_true_eq] at h2
  exact ⟨h1, h2.1, h2.2⟩

theorem findProjected0_of_mem {L : Log} (hp : ¬ BadP17 L) {e : ByteArray × Digest}
    (he : e ∈ L) (ht : qTag e.1 = 0) :
    findProjected0 L (trimDigest e.2) = some e := by
  cases hf : findProjected0 L (trimDigest e.2) with
  | none =>
    have h := List.find?_eq_none.mp hf e he
    simp [ht] at h
  | some e' =>
    obtain ⟨he', ht', htr⟩ := findProjected0_mem hf
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he'
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    have hij := tag0_eq_of_not_badP17 hp hi hj ht' ht htr
    subst hij
    rw [hi] at hj; cases hj; rfl

theorem findProjected0_append {L L₂ : Log} {v : Digest}
    (h : ∀ e ∈ L₂, qTag e.1 = 0 → trimDigest e.2 ≠ v) :
    findProjected0 (L ++ L₂) v = findProjected0 L v := by
  unfold findProjected0
  rw [List.find?_append]
  cases hf : L.find? (fun e => decide (qTag e.1 = 0 ∧ trimDigest e.2 = v)) with
  | some e => rfl
  | none =>
    simp only [Option.none_or]
    exact List.find?_eq_none.mpr fun e he => by
      simp only [decide_eq_true_eq, not_and]
      exact h e he

theorem child_refDigests0 {q : ByteArray} (h : q.size = 64) (b : ℕ) :
    Scheme.child q b ∈ refDigests0 q := by
  classical
  simp only [refDigests0, ite_eq_left h, Finset.mem_insert, Finset.mem_singleton]
  by_cases hb : b = 0 <;> simp [Scheme.child, hb]

theorem descendInnerT_append {L L₂ : Log}
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, qTag e'.1 = 0 → trimDigest e'.2 ∉ refDigests0 e.1) :
    ∀ (n : ℕ) (v : Digest) (q : ℕ), (∀ e' ∈ L₂, qTag e'.1 = 0 → trimDigest e'.2 ≠ v) →
      descendInnerT (L ++ L₂) n v q = descendInnerT L n v q := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro v q hv
    rw [descendInnerT, descendInnerT, findProjected0_append hv]
    cases hf : findProjected0 L v with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      by_cases h64 : e.1.size = 64
      · simp only [ite_eq_left h64]
        apply ih
        intro e' he' ht0 heq
        apply hL e' he' e (findProjected0_mem hf).1 ht0
        rw [heq]; exact child_refDigests0 h64 _
      · simp [h64]

theorem descendInnerT_cases {L : Log} : ∀ (n : ℕ) (v : Digest) (q : ℕ) (d : Digest),
    descendInnerT L n v q = some d → d = v ∨ ∃ e ∈ L, d ∈ refDigests0 e.1 := by
  intro n
  induction n with
  | zero => intro v q d run; exact Or.inl (Option.some.inj run).symm
  | succ n ih =>
    intro v q d run
    rw [descendInnerT] at run
    cases hf : findProjected0 L v with
    | none => simp [hf] at run
    | some e =>
      by_cases h64 : e.1.size = 64
      · simp only [hf, Option.bind_some, ite_eq_left h64] at run
        rcases ih _ q d run with rfl | prev
        · exact Or.inr ⟨e, (findProjected0_mem hf).1, child_refDigests0 h64 _⟩
        · exact Or.inr prev
      · simp [hf, h64] at run

theorem wordOfP17_append' (S : Scheme) {L L₂ : Log}
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, qTag e'.1 = 0 → trimDigest e'.2 ∉ refDigests0 e.1) (ci : CapI)
    (hci : ∀ v ∈ ci.cap, ∀ e' ∈ L₂, e'.2 ≠ v) :
    wordOfP17 S (L ++ L₂) ci = wordOfP17 S L ci := by
  funext p
  unfold wordOfP17 leafBytesP17
  congr 1
  cases hv : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    have noCap : ∀ e' ∈ L₂, e'.2 ≠ v := hci v (List.mem_of_getElem? hv)
    cases depth : ci.ht - ci.lv with
    | zero => simp [descendT, findA_append noCap]
    | succ n =>
      simp only [descendT, Nat.succ_ne_zero, ite_false, findA_append noCap]
      cases hf : findA L v with
      | none => rfl
      | some e =>
        by_cases h64 : e.1.size = 64
        · simp only [Option.bind_some, ite_eq_left h64]
          rw [descendInnerT_append hL _ _ _ (fun e' he' ht0 eq =>
            hL e' he' e (findA_mem hf).1 ht0 (eq.symm ▸ child_refDigests0 h64 _))]
          cases hw : descendInnerT L n (Scheme.child e.1 (p % 2 ^ ci.ht / 2 ^ n % 2)) (p % 2 ^ ci.ht) with
          | none => rfl
          | some d =>
            simp only [Option.bind_some]
            rw [findProjected0_append]
            intro e' he' ht0 eq
            rcases descendInnerT_cases _ _ _ _ hw with rfl | ⟨prior, hprior, hit⟩
            · exact hL e' he' e (findA_mem hf).1 ht0 (eq.symm ▸ child_refDigests0 h64 _)
            · exact hL e' he' prior hprior ht0 (eq.symm ▸ hit)
        · simp [h64]

theorem wordOfP17_append (S : Scheme) {L L₂ : Log} (hfb : ¬ FullBad (L ++ L₂))
    (hp : ¬ BadP17 (L ++ L₂)) (ci : CapI) (hci : ∀ v ∈ ci.cap, ∃ e ∈ L, InWins v e.1) :
    wordOfP17 S (L ++ L₂) ci = wordOfP17 S L ci :=
  wordOfP17_append' S (noRef0_append_badP17 hp) ci fun v hv e' he' heq => by
    obtain ⟨e, he, hw⟩ := hci v hv
    exact noWin_append_fullBad hfb e' he' e he (heq ▸ hw)

/-- Legacy P17 leaf query byte length matches tag `0`. -/
def LeafTagOK0 (S : Scheme) (ci : CapI) : Prop := qTagLen (S.lb ci) = 0

/-- Legacy P17 program commitment shapes satisfy `LeafTagOK0`. -/
def CommitsTagOK0 (S : Scheme) : VerifierProgram Bool → Prop
  | .ret _ => True
  | .fail => True
  | .grind _ _ => True
  | .read k => ∀ x, CommitsTagOK0 S (k x)
  | .sample k => ∀ c, CommitsTagOK0 S (k c)
  | .commit ht w k => qTagLen (8 * min (S.occ ht w) w) = 0 ∧ CommitsTagOK0 S k
  | .query _ _ k => ∀ rows, CommitsTagOK0 S (k rows)

private def stepInnerT (L : Log) (v : Digest) (b : ℕ) : Option Digest :=
  (findProjected0 L v).bind fun e => if e.1.size = 64 then some (Scheme.child e.1 b) else none

theorem descendInnerT_bottom (L : Log) : ∀ (n : ℕ) (v : Digest) (q : ℕ),
    descendInnerT L (n + 1) v q = (descendInnerT L n v (q / 2)).bind fun d => stepInnerT L d (q % 2) := by
  intro n
  induction n with
  | zero => intros; simp [descendInnerT, stepInnerT]
  | succ n ih =>
    intro v q
    have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    conv_lhs => rw [descendInnerT]
    conv_rhs => rw [descendInnerT]
    rw [hdiv]
    cases findProjected0 L v with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      by_cases w : e.1.size = 64 <;> simp [w, ih]

theorem descendT_bottom (L : Log) (n : ℕ) (v : Digest) (q : ℕ) :
    descendT L (n + 2) v q = (descendT L (n + 1) v (q / 2)).bind fun d => stepInnerT L d (q % 2) := by
  have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
  rw [descendT, descendT, hdiv]
  cases findA L v with
  | none => rfl
  | some e =>
    simp only [Option.bind_some]
    by_cases w : e.1.size = 64 <;> simp [w, descendInnerT_bottom]

theorem stepInnerT_path {L : Log} (hp : ¬ BadP17 L)
    {e : ByteArray × Digest} (he : e ∈ L) (d s : Digest) (b : ℕ)
    (hq : e.1 = pathQuery d s b) :
    stepInnerT L (trimDigest e.2) b = some (trimDigest d) := by
  have htag : qTag e.1 = 0 := by unfold qTag; rw [hq, pathQuery_size]; rfl
  have hf := findProjected0_of_mem hp he htag
  simp [stepInnerT, hf, hq]

private def pathDownT (tag : Bool) (L : Log) (n : ℕ) (top : Digest) (q : ℕ) : Option Digest :=
  if tag then descendT L n top q else descendInnerT L n (trimDigest top) q

theorem climb_inverseT {L : Log} (hn : (L.map Prod.snd).Nodup)
    (hp : ¬ BadP17 L) (tag : Bool) :
    ∀ (n : ℕ) (d : Digest) (q : ℕ) (body : Bytes) (top : Digest) (rest : Bytes),
      (Scheme.climb (n + 1) d q body).runLog L = some (some (top, rest)) →
      pathDownT tag L (n + 1) top q = some (trimDigest d) := by
  intro n
  induction n with
  | zero =>
    intro d q body top rest run
    rw [Scheme.climb] at run
    split at run
    · simp [OProg.runLog] at run
    · simp only [OProg.runLog] at run
      let query := pathQuery d (dg body) (q % 2)
      change ((L.find? fun e => decide (e.1 = query)).bind fun e =>
        some (some (e.2, body.drop 32))) = some (some (top, rest)) at run
      cases h : L.find? (fun e => decide (e.1 = query)) with
      | none => simp [h] at run
      | some e =>
        simp only [h, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at run
        cases run.1
        have he := List.mem_of_find?_eq_some h
        have hq : e.1 = query := by simpa using List.find?_some h
        cases tag
        · simpa [pathDownT, descendInnerT_bottom, descendInnerT, stepInnerT] using
            stepInnerT_path hp he d (dg body) (q % 2) hq
        · simp [pathDownT, descendT, findA_of_mem hn he, hq, query, descendInnerT]
  | succ n ih =>
    intro d q body top rest run
    rw [Scheme.climb] at run
    split at run
    · simp [OProg.runLog] at run
    · simp only [OProg.runLog] at run
      let query := pathQuery d (dg body) (q % 2)
      change ((L.find? fun e => decide (e.1 = query)).bind fun e =>
        (Scheme.climb (n + 1) e.2 (q / 2) (body.drop 32)).runLog L) = some (some (top, rest)) at run
      cases h : L.find? (fun e => decide (e.1 = query)) with
      | none => simp [h] at run
      | some e =>
        simp only [h, Option.bind_some] at run
        have read := ih e.2 (q / 2) (body.drop 32) top rest run
        have he := List.mem_of_find?_eq_some h
        have hq : e.1 = query := by simpa using List.find?_some h
        have step := stepInnerT_path hp he d (dg body) (q % 2) hq
        cases tag
        · simp only [pathDownT, Bool.false_eq_true, ite_false] at read ⊢
          rw [descendInnerT_bottom, read, Option.bind_some, step]
        · simp only [pathDownT, ite_true] at read ⊢
          rw [descendT_bottom, read, Option.bind_some, step]

theorem openOneP17_row (S : Scheme) {L : Log}
    (hc : (L.map Prod.snd).Nodup) (hp : ¬ BadP17 L) (tree : ℕ) (ci : CapI)
    (htag : LeafTagOK0 S ci) (p : ℕ) (body rest : Bytes) (row : List K)
    (h : (openOneBip S .tag228 tree ci p body).runLog L = some (some (row, rest))) :
    row = wordOfP17 S L ci (p % 2 ^ ci.ht) := by
  rw [openOneBip, Scheme.openOne] at h
  by_cases hl : body.length < S.lb ci
  · rw [ite_eq_left hl] at h; exact absurd h (by simp [OProg.runLog])
  · rw [ite_eq_right hl, OProg.runLog] at h
    cases hf : L.find? (fun e => decide (e.1 = toQ (body.take (S.lb ci)))) with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some e =>
      rw [hf, Option.bind_some, OProgFacts.runLog_bind] at h
      have he : e ∈ L := List.mem_of_find?_eq_some hf
      have heq : e.1 = toQ (body.take (S.lb ci)) := by simpa using List.find?_some hf
      have hqtag : qTag e.1 = 0 := by
        unfold qTag
        rw [heq, size_toQ, List.length_take, Nat.min_eq_left (by omega)]
        exact htag
      cases hcl : (Scheme.climb (ci.ht - ci.lv) e.2 (p % 2 ^ ci.ht) (body.drop (S.lb ci))).runLog L with
      | none => rw [hcl] at h; exact absurd h (by simp)
      | some r =>
        rw [hcl, Option.bind_some] at h
        rcases r with _ | ⟨top, rest'⟩
        · exact absurd h (by simp [OProg.runLog])
        · simp only [OProg.runLog] at h
          by_cases hcap : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top
          · rw [ite_eq_left hcap, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            unfold wordOfP17 leafBytesP17
            rw [Nat.mod_mod, hcap, Option.bind_some]
            cases dep : ci.ht - ci.lv with
            | zero =>
              rw [dep, Scheme.climb, OProg.runLog, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at hcl
              rw [descendT, Option.bind_some, ite_eq_left rfl, ← hcl.1,
                findA_of_mem hc he, Option.map_some, Option.getD_some, heq, qb_toQ]
            | succ n =>
              rw [dep] at hcl
              have down := climb_inverseT hc hp true _ _ _ _ _ _ hcl
              simp only [pathDownT, ite_true] at down
              have hfp := findProjected0_of_mem hp he hqtag
              rw [down, Option.bind_some, ite_eq_right (Nat.succ_ne_zero n), hfp,
                Option.map_some, Option.getD_some, heq, qb_toQ]
          · rw [ite_eq_right hcap] at h; exact absurd h (by simp)

theorem openAllP17_rows (S : Scheme) {L : Log}
    (hc : (L.map Prod.snd).Nodup) (hp : ¬ BadP17 L) (tree : ℕ) (ci : CapI)
    (htag : LeafTagOK0 S ci) : ∀ (ps : List ℕ) (body rest : Bytes) (rows : List (List K)),
    (openAllBip S .tag228 tree ci ps body).runLog L = some (some (rows, rest)) →
    rows = ps.map fun p => wordOfP17 S L ci (p % 2 ^ ci.ht) := by
  intro ps
  induction ps with
  | nil =>
    intro body rest rows h
    simp only [openAllBip, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1]
  | cons p ps ih =>
    intro body rest rows h
    simp only [openAllBip] at h
    rw [OProgFacts.runLog_bind] at h
    cases h1 : (openOneBip S .tag228 tree ci p body).runLog L with
    | none => simp [h1] at h
    | some r =>
      rw [h1, Option.bind_some] at h
      rcases r with _ | ⟨row, rest₁⟩
      · simp [OProg.runLog] at h
      · simp only at h
        rw [OProgFacts.runLog_bind] at h
        cases h2 : (openAllBip S .tag228 tree ci ps rest₁).runLog L with
        | none => simp [h2] at h
        | some r' =>
          rw [h2, Option.bind_some] at h
          rcases r' with _ | ⟨rs, rest₂⟩
          · simp [OProg.runLog] at h
          · simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            rw [List.map_cons, openOneP17_row S hc hp tree ci htag p body rest₁ row h1, ih rest₁ rest₂ rs h2]

/-! ## 4. Legacy P17 (`tag228`) Forest (`IsNodeP17`, `termP17`, `sumTP17`) -/

/-- Statement is a valid header of some proof. -/
def ValidStmt (S : Scheme) (x : S.Stmt) : Prop := ∃ π body, S.hdr π = some (x, body)

/-- Nodes of a log for legacy P17 statements (`modeX x = .tag228`) under `wordOfP17`. -/
inductive IsNodeP17 (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) : ℕ → S.NI → Prop
  | seed {r j : ℕ} {a₀ st : Digest} (x : S.Stmt) : ValidStmt S x → modeX x = .tag228 → r < j →
      L[r]? = some (toQ S.q0, a₀) → L[j]? = some (S.seedQ a₀ x, st) →
      32 + (S.enc x).length ≤ queryCap → IsNodeP17 S modeX L j (S.seedNI x)
  | child {i j : ℕ} {I : S.NI} {qi : ByteArray} {ai a : Digest} {msg : Bytes}
      {k : E → VerifierProgram Bool} {hs hb : List Ev} {caps : List CapI} :
      IsNodeP17 S modeX L i I → i < j → L[i]? = some (qi, ai) →
      L[j]? = some (toQ (ai.toList ++ msg), a) → 32 + msg.length ≤ queryCap →
      (S.atS I.x).Steps (wordOfP17 S L) (I.st, msg) (⟨.sample k, hs, hb, caps⟩, []) →
      IsNodeP17 S modeX L j (S.childNI I.x k hs hb caps a)

/-- Seed query of a valid legacy P17 statement. -/
def SeedQP17 (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) (q : ByteArray) (x : S.Stmt) : Prop :=
  ValidStmt S x ∧ modeX x = .tag228 ∧ ∃ (r : ℕ) (a₀ : Digest),
    L[r]? = some (toQ S.q0, a₀) ∧ q = S.seedQ a₀ x ∧ 32 + (S.enc x).length ≤ queryCap

/-- Child query of an old legacy P17 node under `wordOfP17`. -/
def ChildQP17 (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) (q : ByteArray) (i : ℕ) (I : S.NI) (msg : Bytes)
    (k : E → VerifierProgram Bool) (hs hb : List Ev) (caps : List CapI) : Prop :=
  IsNodeP17 S modeX L i I ∧
    (∃ (qi : ByteArray) (ai : Digest), L[i]? = some (qi, ai) ∧ q = toQ (ai.toList ++ msg)) ∧
    32 + msg.length ≤ queryCap ∧
    (S.atS I.x).Steps (wordOfP17 S L) (I.st, msg) (⟨.sample k, hs, hb, caps⟩, [])

theorem isNodeP17_size {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log} {j : ℕ} {I : S.NI}
    (h : IsNodeP17 S modeX L j I) : ∃ e, L[j]? = some e ∧ 32 ≤ e.1.size := by
  cases h with
  | seed x _ _ _ _ hq _ => exact ⟨_, hq, by rw [S.seedQ_size]; omega⟩
  | child _ _ _ hq _ _ => exact ⟨_, hq, by simp⟩

theorem isNodeP17_mode {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log} {j : ℕ} {I : S.NI}
    (h : IsNodeP17 S modeX L j I) : ValidStmt S I.x ∧ modeX I.x = .tag228 := by
  induction h with
  | seed x hv hm _ _ _ _ => exact ⟨hv, hm⟩
  | child _ _ _ _ _ _ ih => exact ih

theorem isNodeP17_unique {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log} (hfb : ¬ FullBad L)
    {j : ℕ} {I I' : S.NI} : IsNodeP17 S modeX L j I → IsNodeP17 S modeX L j I' → I = I' := by
  intro h
  induction h generalizing I' with
  | seed x hv hm hr h0 hq hcap =>
    intro h'
    cases h' with
    | seed x' hv' hm' hr' h0' hq' hcap' =>
      have hrr := idx_eq_of_fst (nodup_fst_of_not_fullBad hfb) h0 h0' rfl
      subst hrr
      rw [h0] at h0'; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h0'; subst h0'
      rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      rw [S.enc_inj (toQ_append_inj hq'.1).2]
    | child hI' hij' hi' hq' hcap' hs' =>
      exfalso; rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have ha := (toQ_append_inj hq'.1).1
      have hri := idx_eq_of_snd (nodup_snd_of_not_fullBad hfb) h0 hi' ha; subst hri
      obtain ⟨e, he, hsz⟩ := isNodeP17_size hI'
      rw [h0] at he; simp only [Option.some.injEq] at he; subst he
      simp only [size_toQ] at hsz; have := S.q0_short; omega
  | child hI hij hi hq hcap hs ih =>
    intro h'
    cases h' with
    | seed x' hv' hm' hr' h0' hq' hcap' =>
      exfalso; rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have ha := (toQ_append_inj hq'.1).1
      have hri := idx_eq_of_snd (nodup_snd_of_not_fullBad hfb) hi h0' ha; subst hri
      obtain ⟨e, he, hsz⟩ := isNodeP17_size hI
      rw [h0'] at he; simp only [Option.some.injEq] at he; subst he
      simp only [size_toQ] at hsz; have := S.q0_short; omega
    | child hI' hij' hi' hq' hcap' hs' =>
      rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      obtain ⟨ha, hm⟩ := toQ_append_inj hq'.1
      have hii := idx_eq_of_snd (nodup_snd_of_not_fullBad hfb) hi hi' ha; subst hii
      have hII := ih hI'; subst hII hm
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := (S.atS _).steps_sample_unique hs hs'
      rw [hq'.2]

theorem isNodeP17_append_aux (S : Scheme) (modeX : S.Stmt → BipMode) {L L₂ : Log} {j : ℕ} {I : S.NI}
    (hW : ∀ (a : Digest) (msg : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ msg) → 32 + msg.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v msg) → wordOfP17 S L ci = wordOfP17 S (L ++ L₂) ci) :
    IsNodeP17 S modeX (L ++ L₂) j I → j < L.length → IsNodeP17 S modeX L j I := by
  intro h
  induction h with
  | seed x hv hm hr h0 hq hcap =>
    intro hj
    rw [List.getElem?_append_left (by omega)] at h0
    rw [List.getElem?_append_left hj] at hq
    exact IsNodeP17.seed x hv hm hr h0 hq hcap
  | child hI hij hi hq hcap hs ih =>
    intro hj
    have hi' := hi
    rw [List.getElem?_append_left (by omega)] at hi'
    rw [List.getElem?_append_left hj] at hq
    refine IsNodeP17.child (ih (by omega)) hij hi' hq hcap ?_
    exact (S.atS _).steps_congrW' (fun ci hci =>
      (hW _ _ _ (List.mem_of_getElem? hq) rfl hcap ci hci).symm) hs

theorem isNodeP17_append_aux' (S : Scheme) (modeX : S.Stmt → BipMode) {L L₂ : Log} {j : ℕ} {I : S.NI}
    (hW : ∀ (a : Digest) (msg : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ msg) → 32 + msg.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v msg) → wordOfP17 S L ci = wordOfP17 S (L ++ L₂) ci) :
    IsNodeP17 S modeX L j I → IsNodeP17 S modeX (L ++ L₂) j I := by
  intro h
  induction h with
  | @seed r j a₀ st x hv hm hr h0 hq hcap =>
    have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
    exact IsNodeP17.seed x hv hm hr
      (by rw [List.getElem?_append_left (by omega)]; exact h0)
      (by rw [List.getElem?_append_left hj]; exact hq) hcap
  | @child i j I qi ai a msg k hs' hb' caps hI hij hi hq hcap hs ih =>
    have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
    exact IsNodeP17.child ih hij
      (by rw [List.getElem?_append_left (by omega)]; exact hi)
      (by rw [List.getElem?_append_left hj]; exact hq) hcap
      ((S.atS _).steps_congrW' (fun ci hci =>
        hW _ _ _ (List.mem_of_getElem? hq) rfl hcap ci hci) hs)

theorem isNodeP17_append (S : Scheme) (modeX : S.Stmt → BipMode) {L L₂ : Log}
    (hfb : ¬ FullBad (L ++ L₂)) (hp : ¬ BadP17 (L ++ L₂)) {j : ℕ} (hj : j < L.length) (I : S.NI) :
    IsNodeP17 S modeX (L ++ L₂) j I ↔ IsNodeP17 S modeX L j I := by
  have hW : ∀ (a : Digest) (msg : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ msg) → 32 + msg.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v msg) → wordOfP17 S L ci = wordOfP17 S (L ++ L₂) ci := by
    intro a msg e he heq hcap ci hci
    refine (wordOfP17_append S hfb hp ci fun v hv => ⟨e, he, ?_⟩).symm
    rw [heq]; exact inWins_of_inMsg hcap (hci v hv)
  exact ⟨fun h => isNodeP17_append_aux S modeX hW h hj, isNodeP17_append_aux' S modeX hW⟩

theorem isNodeP17_new (S : Scheme) (modeX : S.Stmt → BipMode) {L : Log} {q : ByteArray} {a : Digest}
    (hfb : ¬ FullBad (L ++ [(q, a)])) (hp : ¬ BadP17 (L ++ [(q, a)])) (I : S.NI) :
    IsNodeP17 S modeX (L ++ [(q, a)]) L.length I ↔
      (∃ x, SeedQP17 S modeX L q x ∧ I = S.seedNI x) ∨
      (∃ i I₀ msg k hs hb' caps, ChildQP17 S modeX L q i I₀ msg k hs hb' caps ∧
        I = S.childNI I₀.x k hs hb' caps a) := by
  have hself : ¬ InWins a q := by
    have := not_inWins_of_not_fullBad hfb (i := L.length) (j := L.length) le_rfl
      List.getElem?_concat_length List.getElem?_concat_length
    simpa using this
  have hW : ∀ (msg : Bytes), (∃ ai : Digest, q = toQ (ai.toList ++ msg)) →
      32 + msg.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v msg) → wordOfP17 S L ci = wordOfP17 S (L ++ [(q, a)]) ci := by
    rintro msg ⟨ai, rfl⟩ hcap ci hci
    refine (wordOfP17_append' S (noRef0_append_badP17 hp) ci fun v hv e' he' heq => ?_).symm
    simp only [List.mem_singleton] at he'; subst he'; simp only at heq
    apply hself; rw [heq]; exact inWins_of_inMsg hcap (hci v hv)
  constructor
  · intro h
    cases h with
    | seed x hv hm hr h0 hq hcap =>
      left
      rw [List.getElem?_append_left hr] at h0
      rw [List.getElem?_concat_length] at hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      exact ⟨x, ⟨hv, hm, _, _, h0, hq.1, hcap⟩, rfl⟩
    | child hI hij hi hq hcap hs =>
      right
      rw [List.getElem?_concat_length] at hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨hq1, rfl⟩ := hq
      have hi' := hi; rw [List.getElem?_append_left hij] at hi'
      refine ⟨_, _, _, _, _, _, _, ⟨(isNodeP17_append S modeX hfb hp hij _).mp hI, ⟨_, _, hi', hq1⟩, hcap,
        (S.atS _).steps_congrW' (fun ci hci => (hW _ ⟨_, hq1⟩ hcap ci hci).symm) hs⟩, rfl⟩
  · rintro (⟨x, ⟨hv, hm, r, a₀, h0, rfl, hcap⟩, rfl⟩ | ⟨i, I₀, msg, k, hs, hb', caps,
      ⟨hI, ⟨qi, ai, hi, rfl⟩, hcap, hst⟩, rfl⟩)
    · have hr : r < L.length := (List.getElem?_eq_some_iff.mp h0).1
      exact IsNodeP17.seed x hv hm hr (by rw [List.getElem?_append_left hr]; exact h0)
        List.getElem?_concat_length hcap
    · have hi' : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
      exact IsNodeP17.child ((isNodeP17_append S modeX hfb hp hi' _).mpr hI) hi'
        (by rw [List.getElem?_append_left hi']; exact hi) List.getElem?_concat_length hcap
        ((S.atS _).steps_congrW' (fun ci hci => hW _ ⟨_, rfl⟩ hcap ci hci) hst)

theorem nodeP17_inv {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log} {j : ℕ} {I : S.NI}
    (h : IsNodeP17 S modeX L j I) : Inv (S.P I.x) I.st := by
  induction h with
  | seed _ _ _ _ _ _ _ => exact ⟨VerifierProgram.Reachable.nil, after_nil _⟩
  | child _ _ _ _ _ hs ih =>
    obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfP17 S L) ih _ hs
    refine ⟨VerifierProgram.Reachable.sample _ hr ha, ?_⟩
    simpa [VerifierProgram.after, Scheme.childNI] using after_snoc ha (Ev.sample (S.chal _))

section P17Pot
variable {S : Scheme} {R : Digest → Wit → Prop} (modeX : S.Stmt → BipMode)

open Classical in
noncomputable def termP17 (K : KCert S R) (L : Log) (j : ℕ) : ℝ≥0 :=
  if h : ∃ I, IsNodeP17 S modeX L j I then contrib K L j h.choose else 0

noncomputable def sumTP17 (K : KCert S R) (L : Log) : ℝ≥0 :=
  ∑ j ∈ Finset.range L.length, termP17 modeX K L j

theorem termP17_of_node (K : KCert S R) {L : Log} {j : ℕ} {I : S.NI} (hfb : ¬ FullBad L)
    (h : IsNodeP17 S modeX L j I) : termP17 modeX K L j = contrib K L j I := by
  unfold termP17
  rw [dite_eq_left ⟨I, h⟩, isNodeP17_unique hfb (Exists.choose_spec ⟨I, h⟩) h]

theorem termP17_of_not_node (K : KCert S R) {L : Log} {j : ℕ} (h : ¬ ∃ I, IsNodeP17 S modeX L j I) :
    termP17 modeX K L j = 0 := by
  unfold termP17; rw [dite_eq_right h]

open Classical in
noncomputable def tdropP17 (K : KCert S R) (L : Log) (q : ByteArray) (j : ℕ) : ℝ≥0 :=
  if ∃ I, IsNodeP17 S modeX L j I ∧ S.Cont I ∧ ∃ e, L[j]? = some e ∧ toQ e.2.toList = q then
    termP17 modeX K L j
  else 0

theorem tdropP17_le (K : KCert S R) (L : Log) (q : ByteArray) (j : ℕ) :
    tdropP17 modeX K L q j ≤ termP17 modeX K L j := by
  unfold tdropP17; split_ifs <;> simp

theorem termP17_old (K : KCert S R) {L : Log} {q : ByteArray} {a : Digest}
    (hfb : ¬ FullBad (L ++ [(q, a)])) (hp : ¬ BadP17 (L ++ [(q, a)]))
    (hq : q ∉ L.map Prod.fst) {j : ℕ} (hj : j < L.length) :
    termP17 modeX K (L ++ [(q, a)]) j + tdropP17 modeX K L q j = termP17 modeX K L j := by
  classical
  have hfbL := not_fullBad_of_append hfb
  by_cases hn : ∃ I, IsNodeP17 S modeX L j I
  · obtain ⟨I, hI⟩ := hn
    have hI' := (isNodeP17_append S modeX hfb hp hj I).mpr hI
    obtain ⟨e, he⟩ : ∃ e, L[j]? = some e := ⟨L[j], List.getElem?_eq_getElem hj⟩
    have hget : (L ++ [(q, a)])[j]? = some e := by rw [List.getElem?_append_left hj]; exact he
    have hmem : toQ e.2.toList ∈ (L ++ [(q, a)]).map Prod.fst ↔
        toQ e.2.toList ∈ L.map Prod.fst ∨ toQ e.2.toList = q := by simp
    rw [termP17_of_node modeX K hfb hI', termP17_of_node modeX K hfbL hI]
    unfold tdropP17 contrib
    simp only [hget, he, Option.some.injEq, exists_eq_left', hmem]
    by_cases hc : S.Cont I
    · by_cases heq : toQ e.2.toList = q
      · have hnm : toQ e.2.toList ∉ L.map Prod.fst := heq ▸ hq
        have hex : ∃ I', IsNodeP17 S modeX L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q := ⟨I, hI, hc, heq⟩
        rw [ite_eq_left hex, termP17_of_node modeX K hfbL hI]
        unfold contrib; simp only [he, Option.some.injEq, exists_eq_left']; simp [hc, heq]
      · have hex : ¬ ∃ I', IsNodeP17 S modeX L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q :=
          fun ⟨_, _, _, h⟩ => heq h
        rw [ite_eq_right hex]; simp [hc, heq]
    · have hex : ¬ ∃ I', IsNodeP17 S modeX L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q := by
        rintro ⟨I', hI'', hc', -⟩
        rw [isNodeP17_unique hfbL hI'' hI] at hc'; exact hc hc'
      rw [ite_eq_right hex]; simp [hc]
  · have hn' : ¬ ∃ I, IsNodeP17 S modeX (L ++ [(q, a)]) j I :=
      fun ⟨I, hI⟩ => hn ⟨I, (isNodeP17_append S modeX hfb hp hj I).mp hI⟩
    rw [termP17_of_not_node modeX K hn', termP17_of_not_node modeX K hn]
    unfold tdropP17
    rw [ite_eq_right (fun ⟨I, hI, _⟩ => hn ⟨I, hI⟩)]; simp

theorem sumTP17_good (K : KCert S R) {L : Log} {q : ByteArray} {a : Digest}
    (hfb : ¬ FullBad (L ++ [(q, a)])) (hp : ¬ BadP17 (L ++ [(q, a)]))
    (hq : q ∉ L.map Prod.fst) :
    sumTP17 modeX K (L ++ [(q, a)]) + ∑ j ∈ Finset.range L.length, tdropP17 modeX K L q j =
      sumTP17 modeX K L + termP17 modeX K (L ++ [(q, a)]) L.length := by
  unfold sumTP17
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj => termP17_old modeX K hfb hp hq (Finset.mem_range.mp hj)

open Classical in
theorem group_end_p17 (K : KCert S R) {L : Log} (hfb : ¬ FullBad L) (hS : sumTP17 modeX K L < 1)
    {j : ℕ} {I : S.NI} (hN : IsNodeP17 S modeX L j I) {s : PS} {buf : Bytes}
    (hst : (S.atS I.x).Steps (wordOfP17 S L) (I.st, buf) (s, [])) (hp : IsEnd s.p) :
    ((K.cert I.x).D s.hb → (K.cert I.x).D s.h) ∧ (¬ K.B I.x s.hb → ¬ K.B I.x s.h) := by
  by_cases hm : buf = []
  · subst hm
    obtain ⟨ho, hhb, -⟩ := ((S.atS _).steps_nil_iff _ _ _).mp hst
    have hnc := S.not_cont_of_opens ho (isEnd_not_query hp) (isEnd_not_sample hp)
    have hj : j < L.length := by
      obtain ⟨e, he, -⟩ := isNodeP17_size hN
      exact (List.getElem?_eq_some_iff.mp he).1
    have hlt : contrib K L j I < 1 := by
      rw [← termP17_of_node modeX K hfb hN]
      refine lt_of_le_of_lt ?_ hS
      exact Finset.single_le_sum (f := termP17 modeX K L) (fun _ _ => zero_le) (Finset.mem_range.mpr hj)
    unfold contrib at hlt
    rw [ite_eq_right (fun h => hnc h.1)] at hlt
    unfold gterm at hlt
    rw [escR_opens' _ ho, escR_opens' _ ho, escR_isEnd _ _ hp, escR_isEnd _ _ hp, ← hhb] at hlt
    constructor
    · intro hD; by_contra hD'
      rw [ite_eq_left hD, ite_eq_right hD'] at hlt
      exact absurd (le_add_of_le_of_nonneg le_rfl zero_le) (not_le.mpr hlt)
    · intro hB hB'
      rw [ite_eq_left hB, ite_eq_right (show ¬ ¬ K.B I.x s.h from fun h => h hB')] at hlt
      exact absurd (le_add_of_nonneg_left zero_le) (not_le.mpr hlt)
  · obtain ⟨-, hbd⟩ := (S.atS _).steps_inv (wellShaped_wordOfP17 S L) (nodeP17_inv hN) _ hst
    obtain ⟨pb, h1, h2, h3, h4⟩ := hbd (by simp only [List.length_nil]; exact List.length_pos_of_ne_nil hm)
    by_cases hg : (∃ k, pb = .sample k) ∨ (∃ i ps k, pb = .query i ps k)
    · constructor
      · intro hD; by_contra hD'
        have := escD_le K h1 h3 h2 hg hD
        rw [escR_opens' _ h4, escR_isEnd _ _ hp, ite_eq_right hD'] at this
        exact absurd K.ε_lt_one (not_lt.mpr this)
      · intro hB hB'
        have := escB_le K h1 h3 h2 hg hB
        rw [escR_opens' _ h4, escR_isEnd _ _ hp, ite_eq_right (show ¬ ¬ K.B I.x s.h from fun h => h hB')] at this
        exact absurd K.εB_lt_one (not_lt.mpr this)
    · have hq : ¬ ∃ i ps k, pb = .query i ps k := fun h => hg (Or.inr h)
      have := opens_of_not_query h4 hq
      simp only [Prod.mk.injEq] at this
      rw [← this.2]
      exact ⟨id, id⟩

def AlignP17 (S : Scheme) (L : Log) (caps : List CapI) (h : List Ev) : Prop :=
  commits h = caps.map fun ci => (ci.ht, ci.wd, wordOfP17 S L ci)

open Classical in
theorem trunBip_accept_p17 (K : KCert S R) {L : Log} (hfb : ¬ FullBad L) (hp17 : ¬ BadP17 L)
    (hS : sumTP17 modeX K L < 1) (x : S.Stmt) (hmx : modeX x = .tag228) :
    ∀ (p : VerifierProgram Bool) (st : Digest) (buf : Bytes) (caps : List CapI) (body : Bytes)
      (h hbc : List Ev) (j : ℕ) (I : S.NI) (hf : List Ev),
      IsNodeP17 S modeX L j I → I.x = x → (∃ e, L[j]? = some e ∧ e.2 = st) →
      (S.atS x).Steps (wordOfP17 S L) (I.st, buf) (⟨p, h, hbc, caps⟩, []) →
      (∀ h', h' <+: h → Boundary h' → (K.cert x).D h' → (K.cert x).D hbc) →
      ¬ K.B x hbc → (∀ h', h' <+: h → Boundary h' → ¬ K.B x h') →
      AlignP17 S L caps h →
      (∀ ci ∈ caps, LeafTagOK0 S ci) →
      CommitsTagOK0 S p →
      trunBip (S.atS x) .tag228 L p st buf caps body h = some (true, hf) →
      (S.P x).Reachable hf ∧ (S.P x).after hf = some (.ret true) ∧ ¬ K.B x hf ∧
        (∀ h', h' <+: hf → Boundary h' → ¬ K.B x h') ∧
        ∀ h', h' <+: hf → Boundary h' → ¬ (K.cert x).D h' := by
  intro p
  induction p with
  | ret b =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hct hcp hrun
    simp only [trunBip, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨hb1, rfl⟩ := hrun
    have hbt : b = true := by cases b <;> simp_all
    subst hbt; subst hx
    obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfP17 S L) (nodeP17_inv hN) _ hsteps
    obtain ⟨hgD, hgB⟩ := group_end_p17 modeX K hfb hS hN hsteps (Or.inr (Or.inr rfl))
    have hfin : ¬ (K.cert I.x).D h := (K.cert I.x).final hr ha
    exact ⟨hr, ha, hgB hB, hB', fun h' hp' hbd' hD' => hfin (hgD (hD h' hp' hbd' hD'))⟩
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun; simp [trunBip] at hrun
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun; simp [trunBip] at hrun
  | read k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hct hcp hrun
    simp only [trunBip, atS_capBytes, atS_capI, atS_wordOfP17, atS_openAllBip, atS_chal, atS_decE] at hrun
    by_cases hl : body.length < ((S.atS x).rw (nReads h))
    · rw [ite_eq_left hl] at hrun; simp at hrun
    · rw [ite_eq_right hl] at hrun; subst hx
      obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfP17 S L) (nodeP17_inv hN) _ hsteps
      obtain ⟨hgD, hgB⟩ := group_end_p17 modeX K hfb hS hN hsteps (Or.inl ⟨k, rfl⟩)
      set y := S.decE (body.take ((S.atS I.x).rw (nReads h))) with hy
      have h24 : (body.take ((S.atS I.x).rw (nReads h))).length = (S.atS I.x).rw (nReads h) := by simp; omega
      have hBn : ¬ K.B I.x (h ++ [Ev.read y]) := K.B_read y hr ha (hgB hB)
      refine ih y st (buf ++ body.take ((S.atS I.x).rw (nReads h))) caps (body.drop ((S.atS I.x).rw (nReads h)))
        (h ++ [Ev.read y]) (h ++ [Ev.read y]) j I hf hN rfl hst ?_ ?_ hBn ?_ ?_ hct (hcp y) hrun
      · have h1 := (S.atS _).steps_append_msg hsteps (body.take ((S.atS I.x).rw (nReads h)))
        simp only [List.nil_append] at h1
        refine h1.tail ?_
        have := Step.read (S := S.atS I.x) (W := wordOfP17 S L) (k := k) (h := h) (hb := hbc)
          (caps := caps) (msg := body.take ((S.atS I.x).rw (nReads h))) (by omega)
        rwa [List.take_take, min_self, List.drop_eq_nil_of_le (by rw [h24])] at this
      · intro h' hp' hbd' hD'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hD'
        · exact (K.cert I.x).read y hr ha (hgD (hD h' hp'' hbd' hD'))
      · intro h' hp' hbd'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hBn
        · exact hB' h' hp'' hbd'
      · unfold AlignP17 at hal ⊢; rw [commits_append, hal]; simp [commits]
  | sample k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hct hcp hrun
    simp only [trunBip, atS_capBytes, atS_capI, atS_wordOfP17, atS_openAllBip, atS_chal, atS_decE] at hrun
    by_cases hcap : 32 + buf.length ≤ queryCap
    · rw [ite_eq_left hcap] at hrun
      cases hf' : L.find? (fun e => decide (e.1 = toQ (st.toList ++ buf))) with
      | none => rw [hf'] at hrun; simp at hrun
      | some e =>
        rw [hf', Option.bind_some] at hrun
        obtain ⟨hpe, j', hj', hLj', -⟩ := List.find?_eq_some_iff_getElem.mp hf'
        have he1 : e.1 = toQ (st.toList ++ buf) := by simpa using hpe
        have hgj' : L[j']? = some (toQ (st.toList ++ buf), e.2) := by
          rw [List.getElem?_eq_some_iff]; exact ⟨hj', by rw [hLj', ← he1]⟩
        obtain ⟨e₀, he₀, hst₀⟩ := hst
        have hjj : j < j' := by
          by_contra hle
          refine not_inWins_of_not_fullBad hfb (i := j') (j := j) (by omega) hgj' he₀ ?_
          refine ⟨by rw [size_toQ, List.length_append, Vector.length_toList]; exact hcap, 0,
            by rw [size_toQ, List.length_append, Vector.length_toList]; omega, ?_⟩
          unfold win; rw [qb_toQ, List.drop_zero, dg_toList_append]; exact hst₀
        have hN' : IsNodeP17 S modeX L j' (S.childNI I.x k h hbc caps e.2) :=
          IsNodeP17.child hN hjj (by rw [he₀]) (by rw [hgj', ← hst₀]) hcap (by rw [hx]; exact hsteps)
        refine ih (S.chal e.2) e.2 [] caps body (h ++ [Ev.sample (S.chal e.2)]) hbc j'
          (S.childNI I.x k h hbc caps e.2) hf hN' hx ⟨_, hgj', rfl⟩ Relation.ReflTransGen.refl
          ?_ hB ?_ ?_ hct (hcp (S.chal e.2)) hrun
        · intro h' hp' hbd' hD'
          rcases List.prefix_concat_iff.mp hp' with rfl | hp''
          · exact absurd hbd' (not_boundary_snoc_sample _ _)
          · exact hD h' hp'' hbd' hD'
        · intro h' hp' hbd'
          rcases List.prefix_concat_iff.mp hp' with rfl | hp''
          · exact absurd hbd' (not_boundary_snoc_sample _ _)
          · exact hB' h' hp'' hbd'
        · unfold AlignP17 at hal ⊢; rw [commits_append, hal]; simp [commits]
    · rw [ite_eq_right hcap] at hrun; simp at hrun
  | commit ht w k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hct hcp hrun
    simp only [trunBip, atS_capBytes, atS_capI, atS_wordOfP17, atS_openAllBip, atS_chal, atS_decE] at hrun
    by_cases hl : body.length < S.capBytes ht w
    · simp only [hl, ↓reduceIte] at hrun; simp at hrun
    · simp only [hl, ↓reduceIte] at hrun; subst hx
      obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfP17 S L) (nodeP17_inv hN) _ hsteps
      obtain ⟨hgD, hgB⟩ := group_end_p17 modeX K hfb hS hN hsteps (Or.inr (Or.inl ⟨ht, w, k, rfl⟩))
      set ci := S.capI ht w body with hci
      have hcb : (body.take (S.capBytes ht w)).length = S.capBytes ht w := by simp; omega
      have hci' : S.capI ht w (body.take (S.capBytes ht w)) = ci := by
        rw [hci]; unfold capI; rw [List.take_take, min_self]
      have hws : WellShaped w (wordOfP17 S L ci) := wellShaped_wordOfP17 S L ci
      have hBn : ¬ K.B I.x (h ++ [Ev.commit ht w (wordOfP17 S L ci)]) := K.B_commit _ hr ha hws (hgB hB)
      have hct' : ∀ c' ∈ caps ++ [ci], LeafTagOK0 S c' := by
        intro c' hc'; rcases List.mem_append.mp hc' with hc' | hc'
        · exact hct c' hc'
        · simp only [List.mem_singleton] at hc'; subst hc'; exact hcp.1
      refine ih st (buf ++ body.take (S.capBytes ht w)) (caps ++ [ci]) (body.drop (S.capBytes ht w))
        (h ++ [Ev.commit ht w (wordOfP17 S L ci)]) (h ++ [Ev.commit ht w (wordOfP17 S L ci)]) j I hf
        hN rfl hst ?_ ?_ hBn ?_ ?_ hct' hcp.2 hrun
      · have h1 := (S.atS _).steps_append_msg hsteps (body.take (S.capBytes ht w))
        simp only [List.nil_append] at h1
        refine h1.tail ?_
        have := Step.commit (S := S.atS I.x) (W := wordOfP17 S L) (ht := ht) (w := w)
          (k := k) (h := h) (hb := hbc) (caps := caps) (msg := body.take (S.capBytes ht w))
          (by simp only [atS_capBytes]; omega)
        simp only [atS_capBytes, atS_capI] at this
        rwa [hci', List.drop_eq_nil_of_le (by omega)] at this
      · intro h' hp' hbd' hD'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hD'
        · exact (K.cert I.x).commit _ hr ha hws (hgD (hD h' hp'' hbd' hD'))
      · intro h' hp' hbd'
        rcases List.prefix_concat_iff.mp hp' with rfl | hp''
        · exact hBn
        · exact hB' h' hp'' hbd'
      · unfold AlignP17 at hal ⊢; rw [commits_append, hal]; simp [commits, hci, capI]
  | query i ps k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hct hcp hrun
    simp only [trunBip, atS_capBytes, atS_capI, atS_wordOfP17, atS_openAllBip, atS_chal, atS_decE] at hrun
    cases hci : caps[i]? with
    | none => rw [hci] at hrun; simp at hrun
    | some ci =>
      rw [hci] at hrun; simp only at hrun
      cases ho : (openAllBip S .tag228 i ci ps body).runLog L with
      | none => rw [ho] at hrun; simp at hrun
      | some r =>
        rw [ho, Option.bind_some] at hrun
        rcases r with _ | ⟨rows, rest⟩
        · simp at hrun
        · simp only at hrun
          have hrows := openAllP17_rows S (nodup_snd_of_not_fullBad hfb) hp17 i ci
            (hct ci (List.mem_of_getElem? hci)) ps body rest rows ho
          have hans : answer h i ps = some rows := by
            unfold answer; rw [hal, List.getElem?_map, hci, Option.map_some, Option.map_some, hrows]
          refine ih rows st buf caps rest (h ++ [Ev.query rows]) hbc j I hf hN hx hst ?_ ?_ hB ?_ ?_
            hct (hcp rows) hrun
          · exact hsteps.tail (Step.open hans)
          · intro h' hp' hbd' hD'
            rcases List.prefix_concat_iff.mp hp' with rfl | hp''
            · exact absurd hbd' (not_boundary_snoc_query _ _)
            · exact hD h' hp'' hbd' hD'
          · intro h' hp' hbd'
            rcases List.prefix_concat_iff.mp hp' with rfl | hp''
            · exact absurd hbd' (not_boundary_snoc_query _ _)
            · exact hB' h' hp'' hbd'
          · unfold AlignP17 at hal ⊢; rw [commits_append, hal]; simp [commits]

end P17Pot


/-! ## 5. MCHG-Merkle Snapshots, Transcript Equivalence (`SameNQ`), Forest (`IsNodeMchg`), and `BadRetro` -/

section MchgForest

open Lvm6 (powOKT powOK6T powOK6T_iff)
open LeanVM.Parameters (e2OfE)

/-- Extract the maximal trailing suffix of `.sample` challenges at the end of a history. -/
def trailingSamples : List Ev → List E
  | [] => []
  | Ev.sample c :: rest =>
      let r := trailingSamples rest
      if rest.all (fun | Ev.sample _ => true | _ => false) then c :: r else r
  | _ :: rest => trailingSamples rest

@[simp] theorem trailingSamples_nil : trailingSamples [] = [] := rfl

theorem all_isSample_append {l₁ l₂ : List Ev} :
    (l₁ ++ l₂).all (fun | Ev.sample _ => true | _ => false) =
      (l₁.all (fun | Ev.sample _ => true | _ => false) &&
        l₂.all (fun | Ev.sample _ => true | _ => false)) :=
  List.all_append

theorem trailingSamples_snoc_sample (h : List Ev) (c : E) :
    trailingSamples (h ++ [Ev.sample c]) = trailingSamples h ++ [c] := by
  induction h with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | sample c' =>
      simp only [List.cons_append, trailingSamples, all_isSample_append, List.all_cons, List.all_nil,
        Bool.and_true]
      split_ifs <;> simp [ih]
    | read _ => simp [List.cons_append, trailingSamples, ih]
    | grind _ => simp [List.cons_append, trailingSamples, ih]
    | commit _ _ _ => simp [List.cons_append, trailingSamples, ih]
    | query _ => simp [List.cons_append, trailingSamples, ih]

theorem trailingSamples_snoc_nonSample (h : List Ev) {e : Ev} (hne : ∀ c, e ≠ Ev.sample c) :
    trailingSamples (h ++ [e]) = [] := by
  induction h with
  | nil =>
    cases e with
    | sample c => exact absurd rfl (hne c)
    | read _ => rfl
    | grind _ => rfl
    | commit _ _ _ => rfl
    | query _ => rfl
  | cons e' rest ih =>
    have hf : (rest ++ [e]).all (fun | Ev.sample _ => true | _ => false) = false := by
      rw [all_isSample_append]
      cases e with
      | sample c => exact absurd rfl (hne c)
      | read _ => simp
      | grind _ => simp
      | commit _ _ _ => simp
      | query _ => simp
    cases e' with
    | sample c' => simp only [List.cons_append, trailingSamples, hf, Bool.false_eq_true, ↓reduceIte, ih]
    | read _ => simp [List.cons_append, trailingSamples, ih]
    | grind _ => simp [List.cons_append, trailingSamples, ih]
    | commit _ _ _ => simp [List.cons_append, trailingSamples, ih]
    | query _ => simp [List.cons_append, trailingSamples, ih]

/-- Two events agree except possibly on the opened row list inside `.query`. -/
def EvSameNQ : Ev → Ev → Prop
  | .read x, .read y => x = y
  | .sample c, .sample d => c = d
  | .grind b, .grind c => b = c
  | .commit ht w W, .commit ht' w' W' => ht = ht' ∧ w = w' ∧ W = W'
  | .query _, .query _ => True
  | _, _ => False

/-- Two histories agree on every non-`.query` event (same reads, samples, grinds, commitments). -/
def SameNQ : List Ev → List Ev → Prop := List.Forall₂ EvSameNQ

theorem evSameNQ_refl (e : Ev) : EvSameNQ e e := by cases e <;> simp [EvSameNQ]

theorem evSameNQ_symm {e₁ e₂ : Ev} (h : EvSameNQ e₁ e₂) : EvSameNQ e₂ e₁ := by
  cases e₁ <;> cases e₂ <;> simp [EvSameNQ] at h ⊢ <;> tauto

theorem evSameNQ_trans {e₁ e₂ e₃ : Ev} (h1 : EvSameNQ e₁ e₂) (h2 : EvSameNQ e₂ e₃) : EvSameNQ e₁ e₃ := by
  cases e₁ <;> cases e₂ <;> cases e₃ <;> simp [EvSameNQ] at h1 h2 ⊢
  · exact h1.trans h2
  · exact h1.trans h2
  · exact h1.trans h2
  · exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem SameNQ.refl (h : List Ev) : SameNQ h h := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons e r ih => exact List.Forall₂.cons (evSameNQ_refl e) ih

theorem SameNQ.symm {h₁ h₂ : List Ev} (h : SameNQ h₁ h₂) : SameNQ h₂ h₁ := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons he _ ih => exact List.Forall₂.cons (evSameNQ_symm he) ih

theorem SameNQ.trans {h₁ h₂ h₃ : List Ev} (h12 : SameNQ h₁ h₂) (h23 : SameNQ h₂ h₃) : SameNQ h₁ h₃ := by
  induction h12 generalizing h₃ with
  | nil => cases h23; exact List.Forall₂.nil
  | cons he12 _ ih =>
    cases h23 with
    | cons he23 hr23 => exact List.Forall₂.cons (evSameNQ_trans he12 he23) (ih hr23)

theorem SameNQ.append {a₁ a₂ b₁ b₂ : List Ev} (ha : SameNQ a₁ a₂) (hb : SameNQ b₁ b₂) :
    SameNQ (a₁ ++ b₁) (a₂ ++ b₂) := by
  induction ha with
  | nil => exact hb
  | cons he _ ih => exact List.Forall₂.cons he ih

theorem SameNQ.commits_eq {h₁ h₂ : List Ev} (h : SameNQ h₁ h₂) : commits h₁ = commits h₂ := by
  induction h with
  | nil => rfl
  | @cons e₁ e₂ _ _ he _ ih =>
    cases e₁ <;> cases e₂ <;> simp only [EvSameNQ] at he
    · simp [commits, ih]
    · simp [commits, ih]
    · simp [commits, ih]
    · obtain ⟨rfl, rfl, rfl⟩ := he; simp [commits, ih]
    · simp [commits, ih]

theorem SameNQ.nReads_eq {h₁ h₂ : List Ev} (h : SameNQ h₁ h₂) : nReads h₁ = nReads h₂ := by
  induction h with
  | nil => rfl
  | @cons e₁ e₂ _ _ he _ ih =>
    unfold nReads at ih ⊢
    cases e₁ <;> cases e₂ <;> simp only [EvSameNQ] at he <;> try contradiction
    all_goals simp [ih]

theorem SameNQ.trailingSamples_eq {h₁ h₂ : List Ev} (h : SameNQ h₁ h₂) :
    trailingSamples h₁ = trailingSamples h₂ := by
  induction h with
  | nil => rfl
  | @cons e₁ e₂ r₁ r₂ he hr ih =>
    have hall : r₁.all (fun | Ev.sample _ => true | _ => false) =
        r₂.all (fun | Ev.sample _ => true | _ => false) := by
      clear ih he e₁ e₂
      induction hr with
      | nil => rfl
      | @cons a b _ _ h1 _ ihr =>
        cases a <;> cases b <;> simp only [EvSameNQ] at h1 <;> simp [ihr]
    cases e₁ <;> cases e₂ <;> simp only [EvSameNQ] at he <;> try contradiction
    · exact ih
    · subst he; simp only [trailingSamples, hall]; split_ifs <;> simp [ih]
    · exact ih
    · exact ih
    · exact ih


noncomputable def logSnap (_S : Scheme) (L : Log) (_caps : List CapI) (_jcs : List ℕ) : Snap :=
  Lvm6.FocusWire.Frozen.snapshot L
/-- Commitment-list alignment for MCHG: `commits h` matches `wordOfMchg` at frozen indices `jcs`. -/
def AlignMchg (S : Scheme) (L : Log) (caps : List CapI) (jcs : List ℕ) (h : List Ev) : Prop :=
  commits h = (caps.zipIdx).map fun p =>
    (p.1.ht, p.1.wd, wordOfMchg S (L.take (jcs.getD p.2 L.length)) p.2 p.1)

/-- Well-formedness of MCHG commitment metadata and commit freeze indices against log `L`. -/
def CapsMchgOK (S : Scheme) (L : Log) (caps : List CapI) (jcs : List ℕ) : Prop :=
  jcs.length = caps.length ∧ caps.length ≤ 3 ∧
  ∀ (i : ℕ) (ci : CapI), caps[i]? = some ci →
    ci.ht = mchgTreeHt i ∧ ci.lv = 0 ∧ S.lb ci = mchgLeafBytes i ∧
    jcs.getD i L.length ≤ L.length ∧
    ∀ root, ci.cap[0]? = some root → ∀ e ∈ L, e.2 = root → e ∈ L.take (jcs.getD i L.length)

theorem alignMchg_take {S : Scheme} {L : Log} {caps : List CapI} {jcs : List ℕ} {h : List Ev} {k : ℕ}
    (hal : AlignMchg S L caps jcs h) (hk : ∀ i < caps.length, jcs.getD i L.length ≤ k)
    (hkl : k ≤ L.length) (hjlen : jcs.length = caps.length) :
    AlignMchg S (L.take k) caps jcs h := by
  unfold AlignMchg at hal ⊢
  rw [hal]
  refine List.map_congr_left fun p hp => ?_
  have hi : p.2 < caps.length := by
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hp
    rw [List.length_zipIdx] at hidx
    rw [List.getElem_zipIdx] at heq
    have := congrArg Prod.snd heq
    simp only [Nat.zero_add] at this
    omega
  have hj_lt : p.2 < jcs.length := by omega
  have h1 : jcs.getD p.2 L.length = jcs[p.2]'hj_lt := List.getD_eq_getElem _ _ hj_lt
  have h2 : jcs.getD p.2 (L.take k).length = jcs[p.2]'hj_lt := List.getD_eq_getElem _ _ hj_lt
  have hle : jcs[p.2]'hj_lt ≤ k := h1 ▸ hk p.2 hi
  rw [h1, h2, List.take_take, Nat.min_eq_left hle]

theorem alignMchg_append {S : Scheme} {L L₂ : Log} {caps : List CapI} {jcs : List ℕ} {h : List Ev}
    (hal : AlignMchg S L caps jcs h) (hjlen : jcs.length = caps.length)
    (hkle : ∀ i < caps.length, jcs.getD i L.length ≤ L.length) :
    AlignMchg S (L ++ L₂) caps jcs h := by
  unfold AlignMchg at hal ⊢
  rw [hal]
  refine List.map_congr_left fun p hp => ?_
  have hi : p.2 < caps.length := by
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hp
    rw [List.length_zipIdx] at hidx
    rw [List.getElem_zipIdx] at heq
    have := congrArg Prod.snd heq
    simp only [Nat.zero_add] at this
    omega
  have hj_lt : p.2 < jcs.length := by omega
  have h1 : jcs.getD p.2 L.length = jcs[p.2]'hj_lt := List.getD_eq_getElem _ _ hj_lt
  have h2 : jcs.getD p.2 (L ++ L₂).length = jcs[p.2]'hj_lt := List.getD_eq_getElem _ _ hj_lt
  have hle : jcs[p.2]'hj_lt ≤ L.length := h1 ▸ hkle p.2 hi
  rw [h1, h2, List.take_append_of_le_length hle]

theorem capsMchgOK_append {S : Scheme} {L L₂ : Log} {caps : List CapI} {jcs : List ℕ}
    (hfb : ¬ FullBad (L ++ L₂)) (hc : CapsMchgOK S L caps jcs)
    (hsep : ∀ (i : ℕ) (ci : CapI), caps[i]? = some ci →
      ∃ ek ∈ L, ∀ v ∈ ci.cap, InWins v ek.1) :
    CapsMchgOK S (L ++ L₂) caps jcs := by
  obtain ⟨hjlen, hclen, hall⟩ := hc
  refine ⟨hjlen, hclen, fun i ci hci => ?_⟩
  obtain ⟨hht, hlv, hlb, hle, hrb⟩ := hall i ci hci
  have hi : i < caps.length := (List.getElem?_eq_some_iff.mp hci).1
  have hji : i < jcs.length := by omega
  have hgd1 : jcs.getD i L.length = jcs[i]'hji := List.getD_eq_getElem _ _ hji
  have hgd2 : jcs.getD i (L ++ L₂).length = jcs[i]'hji := List.getD_eq_getElem _ _ hji
  rw [hgd1] at hle hrb
  rw [hgd2]
  refine ⟨hht, hlv, hlb, le_trans hle (by simp), fun root hroot e he he2 => ?_⟩
  rw [List.take_append_of_le_length hle]
  rcases List.mem_append.mp he with heL | heL₂
  · exact hrb root hroot e heL he2
  · exfalso
    obtain ⟨ek, hek, hwin⟩ := hsep i ci hci
    exact noWin_append_fullBad hfb e heL₂ ek hek
      (he2 ▸ hwin root (List.mem_of_getElem? hroot))


def SnapSafe (L : Log) : Prop :=
  ∀ P D : Log, L = P ++ D → ∀ h, SnapOK h (Lvm6.FocusWire.Frozen.snapshot P)
theorem snapOK_logSnap (S : Scheme) {L : Log} (hs : SnapSafe L)
    {caps : List CapI} {jcs : List ℕ} {h : List Ev}
    (_hal : AlignMchg S L caps jcs h) (_hc : CapsMchgOK S L caps jcs) :
    SnapOK h (logSnap S L caps jcs) := hs L [] (by simp) h
/-- Structural contract on MCHG programs (`modeX x = .mchg`) satisfied by `P₂`:
  1. `S.chal = chalOf` (so `powOK6T` and `drawPosAt` match `powOKT` and `drawDig`),
  2. no `.grind` instructions,
  3. every `.commit` has `i < 3`, `ht = mchgTreeHt i`, `capOf = 0`, `lb = mchgLeafBytes i`,
     and is immediately followed by `.sample`,
  4. every `.query i ps k` has `i < 3`, `i < |commits|`, `ps` drawn via `drawDig` from the
     current trailing `.sample` group whose first draw passed `powOKT (queryT[i])`,
     and `k rows` is never immediately `.sample`,
  5. after `.query i ps k`, `k rows` is `.read` / `.ret` / `.fail`, never reaches `.commit` along
     pure `.read` prefixes, and any two pure `.read` prefixes reaching `.sample` have equal length
     and (when equal) yield identical continuations (`open-before-lam` raw-leaf binding!). -/
structure MchgProgOK (S : Scheme) (modeX : S.Stmt → BipMode) : Prop where
  hchal : S.chal = chalOf
  hNoGrind : ∀ x, ValidStmt S x → modeX x = .mchg →
    ∀ l b k, (S.P x).after l ≠ some (.grind b k)
  hCommitShape : ∀ x, ValidStmt S x → modeX x = .mchg →
    ∀ h σs ht w k, AReach (S.P x) [] [] h σs → (S.P x).after h = some (.commit ht w k) →
      let i := (commits h).length
      i < 3 ∧ ht = mchgTreeHt i ∧ (S.atS x).capOf ht w = 0 ∧
        8 * min ((S.atS x).occ ht w) w = mchgLeafBytes i ∧
        ((∃ k', k = .sample k') ∨ (∃ k₁, k = .read k₁ ∧ ∀ v, ∃ k₂, k₁ v = .sample k₂))
  hQueryShape : ∀ x, ValidStmt S x → modeX x = .mchg →
    ∀ h σs i ps k, AReach (S.P x) [] [] h σs → (S.P x).after h = some (.query i ps k) →
      let cs := trailingSamples h
      i < 3 ∧ i < (commits h).length ∧
      ps.length ≤ (mchgDrawKq i + 1) * mchgDrawC i ∧
      mchgDrawKq i + 1 ≤ cs.length ∧
      powOKT (Lvm6.Focus.queryT.getD i 0) (cs.getD 0 0) ∧
      (∀ (r : ℕ) (hr : r < ps.length),
        ps[r] % 2 ^ mchgTreeHt i =
          (drawDig (mchgTreeHt i) (e2OfE (cs.getD (r / mchgDrawC i) 0)) (r % mchgDrawC i)).val)
  hAfterQuery : ∀ x, ValidStmt S x → modeX x = .mchg →
    ∀ h σs i ps k, AReach (S.P x) [] [] h σs → (S.P x).after h = some (.query i ps k) →
      (∀ rows, (∃ k', k rows = .read k') ∨ (∃ b, k rows = .ret b) ∨ k rows = .fail) ∧
      (∀ rows (es : List E) ht w kc, (k rows).after (es.map Ev.read) ≠ some (.commit ht w kc)) ∧
      (∀ rows₁ rows₂ (es₁ es₂ : List E) k₁ k₂,
        (k rows₁).after (es₁.map Ev.read) = some (.sample k₁) →
        (k rows₂).after (es₂.map Ev.read) = some (.sample k₂) →
        es₁.length = es₂.length ∧ (es₁ = es₂ → k₁ = k₂))

/-- Node state in the MCHG Fiat-Shamir forest. -/
structure MchgNI (S : Scheme) where
  x : S.Stmt
  p : VerifierProgram Bool
  h : List Ev
  σs : List Snap
  gjs : List ℕ
  caps : List CapI
  jcs : List ℕ

/-- Seed node of an MCHG statement `x`. -/
def seedMchgNI (S : Scheme) (x : S.Stmt) : MchgNI S :=
  ⟨x, S.P x, [], [], [], [], []⟩

/-- Deterministic move-only (`.read` / `.commit`) consumption of `msg` frozen at log prefix `Lc = L.take j`
and commit-freeze index `j`. -/
inductive MchgMoveStep (S : Scheme) (Lc : Log) (j : ℕ) (x : S.Stmt) :
    (VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes) →
    (VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes) → Prop
  | read {k h caps jcs msg} :
      (S.atS x).rw (nReads h) ≤ msg.length →
      MchgMoveStep S Lc j x (.read k, h, caps, jcs, msg)
        (k (S.decE (msg.take ((S.atS x).rw (nReads h)))),
         h ++ [.read (S.decE (msg.take ((S.atS x).rw (nReads h))))],
         caps, jcs, msg.drop ((S.atS x).rw (nReads h)))
  | commit {ht w k h caps jcs msg} :
      S.capBytes ht w ≤ msg.length →
      MchgMoveStep S Lc j x (.commit ht w k, h, caps, jcs, msg)
        (k, h ++ [.commit ht w (wordOfMchg S Lc caps.length (S.capI ht w msg))],
         caps ++ [S.capI ht w msg], jcs ++ [j], msg.drop (S.capBytes ht w))

abbrev MchgMoveSteps (S : Scheme) (Lc : Log) (j : ℕ) (x : S.Stmt) :=
  Relation.ReflTransGen (MchgMoveStep S Lc j x)

theorem mchgMoveStep_det {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt} {s s₁ s₂}
    (h1 : MchgMoveStep S Lc j x s s₁) (h2 : MchgMoveStep S Lc j x s s₂) : s₁ = s₂ := by
  cases h1 <;> cases h2 <;> rfl

theorem mchgMoveStep_not_sample {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt} {k h caps jcs msg s'} :
    ¬ MchgMoveStep S Lc j x (.sample k, h, caps, jcs, msg) s' := by
  intro hs; cases hs

theorem mchgMoveStep_len_lt {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt} {s s'}
    (h : MchgMoveStep S Lc j x s s') : s'.2.2.2.2.length < s.2.2.2.2.length := by
  cases h with
  | @read _ h_ev _ _ _ hlen =>
    simp only [List.length_drop]
    have hpos := (S.atS x).rw_pos (nReads h_ev)
    omega
  | @commit ht w _ _ _ _ _ hlen =>
    simp only [List.length_drop]
    have hpos : 0 < S.capBytes ht w := by
      unfold Scheme.capBytes; have := Nat.two_pow_pos (S.capOf ht w); omega
    omega

theorem mchgMoveSteps_nil {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt} {p h caps jcs s'}
    (hs : MchgMoveSteps S Lc j x (p, h, caps, jcs, []) s') :
    s' = (p, h, caps, jcs, []) := by
  cases hs using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact absurd (mchgMoveStep_len_lt hstep) (by simp)

theorem mchgMoveSteps_sample_unique {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt} {s}
    {k₁ k₂ h₁ h₂ caps₁ caps₂ jcs₁ jcs₂}
    (hs1 : MchgMoveSteps S Lc j x s (.sample k₁, h₁, caps₁, jcs₁, []))
    (hs2 : MchgMoveSteps S Lc j x s (.sample k₂, h₂, caps₂, jcs₂, [])) :
    (VerifierProgram.sample k₁, h₁, caps₁, jcs₁, ([] : Bytes)) =
      (VerifierProgram.sample k₂, h₂, caps₂, jcs₂, []) := by
  induction hs1 using Relation.ReflTransGen.head_induction_on with
  | refl =>
    cases hs2 using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => exact absurd hstep mchgMoveStep_not_sample
  | head hstep _ ih =>
    cases hs2 using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd hstep mchgMoveStep_not_sample
    | head hstep2 hrest2 =>
      rw [mchgMoveStep_det hstep hstep2] at ih
      exact ih hrest2

/-- Existence of a valid `AnsOK` opening `rows` followed by deterministic move steps consuming `msg` to `.sample`. -/
def ValidQMove (S : Scheme) (Lc : Log) (j : ℕ) (I : MchgNI S) (i_q : ℕ) (ps : List ℕ)
    (k_q : List (List K) → VerifierProgram Bool) (msg : Bytes) (rows : List (List K)) : Prop :=
  AnsOK I.h I.σs i_q ps rows ∧
  ∃ k' h' caps' jcs',
    MchgMoveSteps S Lc j I.x (k_q rows, I.h ++ [.query rows], I.caps, I.jcs, msg)
      (.sample k', h', caps', jcs', [])

open Classical in
/-- Bridge from an existing MCHG node `I` across FS message `msg` to the next `.sample` at index `j`:
  * `msg = []`: direct continuation (`I.p = .sample k`, preserving `h, σs, gjs, caps, jcs`),
  * `msg ≠ []` and `I.p` not `.query`: deterministic `MchgMoveSteps` consuming `msg`,
  * `msg ≠ []` and `I.p = .query i_q ps k_q`: canonical `Classical.choose` `rows` satisfying `ValidQMove`,
    followed by deterministic `MchgMoveSteps` consuming `msg`.
Note: `MchgBridge` depends ONLY on `Lc = L.take j` and `j`, so it is unconditionally append-invariant! -/
def MchgBridge (S : Scheme) (Lc : Log) (j : ℕ) (I : MchgNI S) (msg : Bytes)
    (k' : E → VerifierProgram Bool) (h' : List Ev) (caps' : List CapI) (jcs' : List ℕ) : Prop :=
  if msg = [] then
    I.p = .sample k' ∧ h' = I.h ∧ caps' = I.caps ∧ jcs' = I.jcs
  else
    match I.p with
    | .query i_q ps k_q =>
      ∃ hex : ∃ rows, ValidQMove S Lc j I i_q ps k_q msg rows,
        let rows := Classical.choose hex
        MchgMoveSteps S Lc j I.x (k_q rows, I.h ++ [.query rows], I.caps, I.jcs, msg)
          (.sample k', h', caps', jcs', [])
    | _ =>
      MchgMoveSteps S Lc j I.x (I.p, I.h, I.caps, I.jcs, msg) (.sample k', h', caps', jcs', [])

theorem mchgBridge_unique {S : Scheme} {Lc : Log} {j : ℕ} {I : MchgNI S} {msg : Bytes}
    {k₁ k₂ h₁ h₂ caps₁ caps₂ jcs₁ jcs₂}
    (hb1 : MchgBridge S Lc j I msg k₁ h₁ caps₁ jcs₁)
    (hb2 : MchgBridge S Lc j I msg k₂ h₂ caps₂ jcs₂) :
    (VerifierProgram.sample k₁, h₁, caps₁, jcs₁) = (VerifierProgram.sample k₂, h₂, caps₂, jcs₂) := by
  unfold MchgBridge at hb1 hb2
  by_cases hm : msg = []
  · simp only [hm, ↓reduceIte] at hb1 hb2
    obtain ⟨hp1, rfl, rfl, rfl⟩ := hb1
    obtain ⟨hp2, rfl, rfl, rfl⟩ := hb2
    rw [← hp1, hp2]
  · simp only [hm, ↓reduceIte] at hb1 hb2
    cases hp : I.p with
    | query i_q ps k_q =>
      rw [hp] at hb1 hb2
      obtain ⟨hex1, hs1⟩ := hb1
      obtain ⟨hex2, hs2⟩ := hb2
      have h := mchgMoveSteps_sample_unique hs1 hs2
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2.1))
    | _ =>
      rw [hp] at hb1 hb2
      have h := mchgMoveSteps_sample_unique hb1 hb2
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2.1))

open Classical in
/-- Child node constructor for `IsNodeMchg`. -/
noncomputable def childMchgNI (S : Scheme) (Lc : Log) (j : ℕ) (I : MchgNI S) (msg : Bytes)
    (k' : E → VerifierProgram Bool) (h' : List Ev) (caps' : List CapI) (jcs' : List ℕ) (a : Digest) :
    MchgNI S :=
  let σ := logSnap S Lc caps' jcs'
  if msg = [] then
    ⟨I.x, k' (S.chal a), h' ++ [.sample (S.chal a)], I.σs ++ [σ], I.gjs ++ [j], caps', jcs'⟩
  else
    ⟨I.x, k' (S.chal a), h' ++ [.sample (S.chal a)], [σ], [j], caps', jcs'⟩

/-- Nodes of a log for MCHG statements (`modeX x = .mchg`). -/
inductive IsNodeMchg (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) : ℕ → MchgNI S → Prop
  | seed {r j : ℕ} {a₀ st : Digest} (x : S.Stmt) : ValidStmt S x → modeX x = .mchg → r < j →
      L[r]? = some (toQ S.q0, a₀) → L[j]? = some (S.seedQ a₀ x, st) →
      32 + (S.enc x).length ≤ queryCap → IsNodeMchg S modeX L j (seedMchgNI S x)
  | child {i j : ℕ} {I : MchgNI S} {qi : ByteArray} {ai a : Digest} {msg : Bytes}
      {k' : E → VerifierProgram Bool} {h' : List Ev} {caps' : List CapI} {jcs' : List ℕ} :
      IsNodeMchg S modeX L i I → i < j → L[i]? = some (qi, ai) →
      L[j]? = some (toQ (ai.toList ++ msg), a) → 32 + msg.length ≤ queryCap →
      MchgBridge S (L.take j) j I msg k' h' caps' jcs' →
      IsNodeMchg S modeX L j (childMchgNI S (L.take j) j I msg k' h' caps' jcs' a)

/-- Seed query of a valid MCHG statement. -/
def SeedQMchg (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) (q : ByteArray) (x : S.Stmt) : Prop :=
  ValidStmt S x ∧ modeX x = .mchg ∧ ∃ (r : ℕ) (a₀ : Digest),
    L[r]? = some (toQ S.q0, a₀) ∧ q = S.seedQ a₀ x ∧ 32 + (S.enc x).length ≤ queryCap

/-- Child query of an old MCHG node. -/
def ChildQMchg (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) (q : ByteArray)
    (i : ℕ) (I : MchgNI S) (msg : Bytes) (k' : E → VerifierProgram Bool)
    (h' : List Ev) (caps' : List CapI) (jcs' : List ℕ) : Prop :=
  IsNodeMchg S modeX L i I ∧
    (∃ (qi : ByteArray) (ai : Digest), L[i]? = some (qi, ai) ∧ q = toQ (ai.toList ++ msg)) ∧
    32 + msg.length ≤ queryCap ∧
    MchgBridge S L L.length I msg k' h' caps' jcs'

theorem isNodeMchg_size {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log} {j : ℕ} {I : MchgNI S}
    (h : IsNodeMchg S modeX L j I) : ∃ e, L[j]? = some e ∧ 32 ≤ e.1.size := by
  cases h with
  | seed x _ _ _ _ hq _ => exact ⟨_, hq, by rw [S.seedQ_size]; omega⟩
  | child _ _ _ hq _ _ => exact ⟨_, hq, by simp⟩

theorem isNodeMchg_mode {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log} {j : ℕ} {I : MchgNI S}
    (h : IsNodeMchg S modeX L j I) : ValidStmt S I.x ∧ modeX I.x = .mchg := by
  induction h with
  | seed x hv hm _ _ _ _ => exact ⟨hv, hm⟩
  | child _ _ _ _ _ _ ih =>
    unfold childMchgNI; split_ifs <;> exact ih

theorem isNodeMchg_unique {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log} (hfb : ¬ FullBad L)
    {j : ℕ} {I I' : MchgNI S} : IsNodeMchg S modeX L j I → IsNodeMchg S modeX L j I' → I = I' := by
  intro h
  induction h generalizing I' with
  | seed x hv hm hr h0 hq hcap =>
    intro h'
    cases h' with
    | seed x' _ _ _ h0' hq' _ =>
      have hrr := idx_eq_of_fst (nodup_fst_of_not_fullBad hfb) h0 h0' rfl
      subst hrr
      rw [h0] at h0'; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h0'; subst h0'
      rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      rw [S.enc_inj (toQ_append_inj hq'.1).2]
    | child hI' _ hi' hq' _ _ =>
      exfalso; rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have ha := (toQ_append_inj hq'.1).1
      have hri := idx_eq_of_snd (nodup_snd_of_not_fullBad hfb) h0 hi' ha; subst hri
      obtain ⟨e, he, hsz⟩ := isNodeMchg_size hI'
      rw [h0] at he; simp only [Option.some.injEq] at he; subst he
      simp only [size_toQ] at hsz; have := S.q0_short; omega
  | child hI hij hi hq hcap hb ih =>
    intro h'
    cases h' with
    | seed x' _ _ _ h0' hq' _ =>
      exfalso; rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have ha := (toQ_append_inj hq'.1).1
      have hri := idx_eq_of_snd (nodup_snd_of_not_fullBad hfb) hi h0' ha; subst hri
      obtain ⟨e, he, hsz⟩ := isNodeMchg_size hI
      rw [h0'] at he; simp only [Option.some.injEq] at he; subst he
      simp only [size_toQ] at hsz; have := S.q0_short; omega
    | child hI' hij' hi' hq' hcap' hb' =>
      rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      obtain ⟨ha, hm⟩ := toQ_append_inj hq'.1
      have hii := idx_eq_of_snd (nodup_snd_of_not_fullBad hfb) hi hi' ha; subst hii
      have hII := ih hI'; subst hII hm
      have hbu := mchgBridge_unique hb hb'
      simp only [Prod.mk.injEq, VerifierProgram.sample.injEq] at hbu
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hbu
      rw [hq'.2]

theorem isNodeMchg_disjoint_p17 {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log} (hfb : ¬ FullBad L)
    {j : ℕ} {I₁ : S.NI} {I₂ : MchgNI S} :
    IsNodeP17 S modeX L j I₁ → IsNodeMchg S modeX L j I₂ → False := by
  intro h1
  induction h1 generalizing I₂ with
  | seed x _ hm _ h0 hq _ =>
    intro h2
    cases h2 with
    | seed x' _ hm' _ h0' hq' _ =>
      have hrr := idx_eq_of_fst (nodup_fst_of_not_fullBad hfb) h0 h0' rfl
      subst hrr
      rw [h0] at h0'; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h0'; subst h0'
      rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have hx := S.enc_inj (toQ_append_inj hq'.1).2
      subst hx; rw [hm] at hm'; cases hm'
    | child hI' _ hi' hq' _ _ =>
      rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have ha := (toQ_append_inj hq'.1).1
      have hri := idx_eq_of_snd (nodup_snd_of_not_fullBad hfb) h0 hi' ha; subst hri
      obtain ⟨e, he, hsz⟩ := isNodeMchg_size hI'
      rw [h0] at he; simp only [Option.some.injEq] at he; subst he
      simp only [size_toQ] at hsz; have := S.q0_short; omega
  | child hI _ hi hq _ _ ih =>
    intro h2
    cases h2 with
    | seed _ _ _ _ h0' hq' _ =>
      rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have ha := (toQ_append_inj hq'.1).1
      have hri := idx_eq_of_snd (nodup_snd_of_not_fullBad hfb) hi h0' ha; subst hri
      obtain ⟨e, he, hsz⟩ := isNodeP17_size hI
      rw [h0'] at he; simp only [Option.some.injEq] at he; subst he
      simp only [size_toQ] at hsz; have := S.q0_short; omega
    | child hI' _ hi' hq' _ _ =>
      rw [hq] at hq'; simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have ha := (toQ_append_inj hq'.1).1
      have hii := idx_eq_of_snd (nodup_snd_of_not_fullBad hfb) hi hi' ha; subst hii
      exact ih hI'

/-- Unconditional append-invariance of `IsNodeMchg` (zero bad-event hypotheses needed!). -/
theorem isNodeMchg_append (S : Scheme) (modeX : S.Stmt → BipMode) {L L₂ : Log}
    {j : ℕ} (hj : j < L.length) (I : MchgNI S) :
    IsNodeMchg S modeX (L ++ L₂) j I ↔ IsNodeMchg S modeX L j I := by
  constructor
  · intro h
    induction h with
    | seed x hv hm hr h0 hq hcap =>
      rw [List.getElem?_append_left (by omega)] at h0
      rw [List.getElem?_append_left hj] at hq
      exact IsNodeMchg.seed x hv hm hr h0 hq hcap
    | @child i j' I₀ qi ai a msg k' h' caps' jcs' hI hij hi hq hcap hb ih =>
      rw [List.getElem?_append_left (by omega)] at hi
      rw [List.getElem?_append_left hj] at hq
      rw [List.take_append_of_le_length (by omega)] at hb ⊢
      exact IsNodeMchg.child (ih (by omega)) hij hi hq hcap hb
  · intro h
    induction h with
    | @seed r j' a₀ st x hv hm hr h0 hq hcap =>
      have hj' : j' < L.length := (List.getElem?_eq_some_iff.mp hq).1
      exact IsNodeMchg.seed x hv hm hr
        (by rw [List.getElem?_append_left (by omega)]; exact h0)
        (by rw [List.getElem?_append_left hj']; exact hq) hcap
    | @child i j' I₀ qi ai a msg k' h' caps' jcs' hI hij hi hq hcap hb ih =>
      have hj' : j' < L.length := (List.getElem?_eq_some_iff.mp hq).1
      have htake : (L ++ L₂).take j' = L.take j' := List.take_append_of_le_length (by omega)
      have hres := IsNodeMchg.child (ih (by omega)) hij
        (by rw [List.getElem?_append_left (by omega)]; exact hi)
        (by rw [List.getElem?_append_left hj']; exact hq) hcap (by rwa [htake])
      rwa [htake] at hres

/-- Unconditional characterization of newly created `IsNodeMchg` nodes at `L.length`. -/
theorem isNodeMchg_new (S : Scheme) (modeX : S.Stmt → BipMode) {L : Log} {q : ByteArray} {a : Digest}
    (I : MchgNI S) :
    IsNodeMchg S modeX (L ++ [(q, a)]) L.length I ↔
      (∃ x, SeedQMchg S modeX L q x ∧ I = seedMchgNI S x) ∨
      (∃ i I₀ msg k' h' caps' jcs', ChildQMchg S modeX L q i I₀ msg k' h' caps' jcs' ∧
        I = childMchgNI S L L.length I₀ msg k' h' caps' jcs' a) := by
  have htake : (L ++ [(q, a)]).take L.length = L := by
    rw [List.take_append_of_le_length le_rfl, List.take_length]
  constructor
  · intro h
    cases h with
    | seed x hv hm hr h0 hq hcap =>
      left
      rw [List.getElem?_append_left hr] at h0
      rw [List.getElem?_concat_length] at hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      exact ⟨x, ⟨hv, hm, _, _, h0, hq.1, hcap⟩, rfl⟩
    | child hI hij hi hq hcap hb =>
      right
      rw [List.getElem?_concat_length] at hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨hq1, rfl⟩ := hq
      rw [List.getElem?_append_left hij] at hi
      rw [htake] at hb ⊢
      exact ⟨_, _, _, _, _, _, _, ⟨(isNodeMchg_append S modeX hij _).mp hI, ⟨_, _, hi, hq1⟩, hcap, hb⟩, rfl⟩
  · rintro (⟨x, ⟨hv, hm, r, a₀, h0, rfl, hcap⟩, rfl⟩ | ⟨i, I₀, msg, k', h', caps', jcs',
      ⟨hI, ⟨qi, ai, hi, rfl⟩, hcap, hb⟩, rfl⟩)
    · have hr : r < L.length := (List.getElem?_eq_some_iff.mp h0).1
      exact IsNodeMchg.seed x hv hm hr (by rw [List.getElem?_append_left hr]; exact h0)
        List.getElem?_concat_length hcap
    · have hi' : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
      have hres := IsNodeMchg.child ((isNodeMchg_append S modeX hi' _).mpr hI) hi'
        (by rw [List.getElem?_append_left hi']; exact hi) List.getElem?_concat_length hcap
        (by rwa [htake])
      rwa [htake] at hres

/-- Exact FS-vs-Merkle query-length disjointness for both legacy P17 and MCHG statements. -/
def NoMerkleFS (S : Scheme) (modeX : S.Stmt → BipMode) : Prop :=
  ∀ L q, qTag q ≠ 3 →
    (¬ ∃ x, SeedQP17 S modeX L q x) ∧
    (¬ ∃ i I₀ msg k hs hb caps, ChildQP17 S modeX L q i I₀ msg k hs hb caps) ∧
    (¬ ∃ x, SeedQMchg S modeX L q x) ∧
    (¬ ∃ i I₀ msg k' h' caps' jcs', ChildQMchg S modeX L q i I₀ msg k' h' caps' jcs')

theorem isNodeMchg_qTag3 {S : Scheme} {modeX : S.Stmt → BipMode}
    (hNoFS : NoMerkleFS S modeX) {L : Log} {j : ℕ} {I : MchgNI S}
    (hN : IsNodeMchg S modeX L j I) : ∃ e, L[j]? = some e ∧ qTag e.1 = 3 := by
  obtain ⟨e, he, _⟩ := isNodeMchg_size hN
  refine ⟨e, he, ?_⟩
  by_contra hne
  have hj : j < L.length := (List.getElem?_eq_some_iff.mp he).1
  have htake : L.take (j + 1) = L.take j ++ [e] := by
    rw [List.take_succ, he]; simp
  have hpre : L.take (j + 1) <+: L := List.take_prefix _ _
  obtain ⟨suf, hsuf⟩ := hpre
  have hj_lt : j < (L.take (j + 1)).length := by rw [List.length_take]; omega
  have hN1 : IsNodeMchg S modeX (L.take (j + 1)) j I :=
    (isNodeMchg_append S modeX hj_lt I).mp (hsuf ▸ hN)
  have hlenj : (L.take j).length = j := by rw [List.length_take]; exact Nat.min_eq_left (by omega)
  have hN2 : IsNodeMchg S modeX (L.take j ++ [(e.1, e.2)]) (L.take j).length I := by
    rw [hlenj]; exact htake ▸ hN1
  rcases (isNodeMchg_new S modeX I).mp hN2 with ⟨x, hseed, _⟩ | ⟨i, I₀, msg, k', h', caps', jcs', hch, _⟩
  · exact (hNoFS (L.take j) e.1 hne).2.2.1 ⟨x, hseed⟩
  · exact (hNoFS (L.take j) e.1 hne).2.2.2 ⟨i, I₀, msg, k', h', caps', jcs', hch⟩

end MchgForest
section MchgPot

open Lvm6 (powOKT powOK6T powOK6T_iff)
open LeanVM.Parameters (e2OfE)

/-- Group-chain invariant linking an `IsNodeMchg` node's `gjs` and `σs` to its trailing `.sample` log entries. -/
def GroupChainOK (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) (j : ℕ) (I : MchgNI S) : Prop :=
  I.gjs.length = (trailingSamples I.h).length ∧
  I.σs.length = I.gjs.length ∧
  (I.gjs ≠ [] → I.gjs.getLast? = some j) ∧
  (∀ (k : ℕ) (hk : k < I.gjs.length),
    I.gjs[k] ≤ j ∧
    (∀ idx < I.caps.length, I.jcs.getD idx L.length ≤ I.gjs[k]) ∧
    (∃ qk ak, L[I.gjs[k]]? = some (qk, ak) ∧ S.chal ak = (trailingSamples I.h).getD k 0) ∧
    I.σs[k]? = some (logSnap S (L.take I.gjs[k]) I.caps I.jcs) ∧
    ∃ I_k, IsNodeMchg S modeX L I.gjs[k] I_k ∧ I_k.caps = I.caps) ∧
  (∀ (k : ℕ) (hk : k + 1 < I.gjs.length),
    I.gjs[k] < I.gjs[k + 1] ∧
    ∃ qk ak qk1 ak1, L[I.gjs[k]]? = some (qk, ak) ∧ L[I.gjs[k + 1]]? = some (qk1, ak1) ∧
      qk1 = toQ ak.toList)

/-- Full invariant carried by every `IsNodeMchg` node in a good log. -/
structure MchgNodeInv (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) (j : ℕ) (I : MchgNI S) : Prop where
  hA : AReach (S.P I.x) [] [] I.h I.σs
  hP : (S.P I.x).after I.h = some I.p
  hAl : AlignMchg S L I.caps I.jcs I.h
  hCaps : CapsMchgOK S L I.caps I.jcs
  hCapSep : ∀ i ci, I.caps[i]? = some ci →
    ∃ k < L.length, k = I.jcs.getD i L.length ∧ ∃ ek, L[k]? = some ek ∧ ∀ v ∈ ci.cap, InWins v ek.1
  hJcsLe : ∀ i < I.caps.length, I.jcs.getD i L.length ≤ j
  hChain : GroupChainOK S modeX L j I

theorem mchgMoveSteps_isMove_of_ne_nil {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {p : VerifierProgram Bool} {h : List Ev} {caps : List CapI} {jcs : List ℕ} {msg : Bytes}
    {s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x (p, h, caps, jcs, msg) s₂) (hne : msg ≠ []) (h0 : s₂.2.2.2.2 = []) :
    p.IsMove := by
  generalize hs1 : (p, h, caps, jcs, msg) = s₁ at hs
  cases hs using Relation.ReflTransGen.head_induction_on with
  | refl => rw [← hs1] at h0; exact absurd h0 hne
  | head hst _ =>
    rw [← hs1] at hst
    cases hst <;> trivial

theorem mchgMoveSteps_not_sample_of_ne_nil {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {k : E → VerifierProgram Bool} {h : List Ev} {caps : List CapI} {jcs : List ℕ} {msg : Bytes}
    {s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x (.sample k, h, caps, jcs, msg) s₂) (hne : msg ≠ []) (h0 : s₂.2.2.2.2 = []) :
    False :=
  mchgMoveSteps_isMove_of_ne_nil hs hne h0

theorem mchgMoveSteps_not_query_of_ne_nil {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {i_q : ℕ} {ps_q : List ℕ} {k_q : List (List LeanVM.Parameters.K) → VerifierProgram Bool}
    {h : List Ev} {caps : List CapI} {jcs : List ℕ} {msg : Bytes}
    {s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x (.query i_q ps_q k_q, h, caps, jcs, msg) s₂)
    (hne : msg ≠ []) (h0 : s₂.2.2.2.2 = []) : False :=
  mchgMoveSteps_isMove_of_ne_nil hs hne h0

theorem mchgMoveSteps_not_fail {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {h : List Ev} {caps : List CapI} {jcs : List ℕ} {msg : Bytes}
    {s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x (.fail, h, caps, jcs, msg) s₂) : s₂.1 = .fail := by
  generalize hs1 : (VerifierProgram.fail, h, caps, jcs, msg) = s₁ at hs
  cases hs using Relation.ReflTransGen.head_induction_on with
  | refl => rw [← hs1]
  | head hst _ => rw [← hs1] at hst; cases hst

theorem mchgMoveSteps_len_le {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {s₁ s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x s₁ s₂) : s₂.2.2.2.2.length ≤ s₁.2.2.2.2.length := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head hstep _ ih => exact le_trans ih (Nat.le_of_lt (mchgMoveStep_len_lt hstep))

/-- Move steps preserve `AReach`, `after`, `AlignMchg`, `CapsMchgOK` (against `L.take j`), and `jcs ≤ j`. -/
theorem mchgMoveSteps_inv {S : Scheme} {modeX : S.Stmt → BipMode}
    (hProg : MchgProgOK S modeX) {L : Log} {j : ℕ} (hj : j ≤ L.length) {x : S.Stmt}
    (hvx : ValidStmt S x) (hmx : modeX x = .mchg)
    {s₁ s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S (L.take j) j x s₁ s₂) :
    ∀ {σs₁ : List Snap},
      AReach (S.P x) [] [] s₁.2.1 σs₁ →
      (S.P x).after s₁.2.1 = some s₁.1 →
      AlignMchg S (L.take j) s₁.2.2.1 s₁.2.2.2.1 s₁.2.1 →
      CapsMchgOK S (L.take j) s₁.2.2.1 s₁.2.2.2.1 →
      (∀ i < s₁.2.2.1.length, s₁.2.2.2.1.getD i (L.take j).length ≤ j) →
      AReach (S.P x) [] [] s₂.2.1 (if s₁.2.2.2.2 = s₂.2.2.2.2 then σs₁ else []) ∧
      (S.P x).after s₂.2.1 = some s₂.1 ∧
      AlignMchg S (L.take j) s₂.2.2.1 s₂.2.2.2.1 s₂.2.1 ∧
      CapsMchgOK S (L.take j) s₂.2.2.1 s₂.2.2.2.1 ∧
      (∀ i < s₂.2.2.1.length, s₂.2.2.2.1.getD i (L.take j).length ≤ j) ∧
      (s₁.2.2.2.2 ≠ s₂.2.2.2.2 → s₂.2.1 ≠ [] ∧ EndsMove s₂.2.1 ∧ trailingSamples s₂.2.1 = []) := by
  have hlen_take : (L.take j).length = j := by rw [List.length_take]; exact Nat.min_eq_left hj
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro σs₁ hA hP hAl hC hJ
    simp only [↓reduceIte]
    exact ⟨hA, hP, hAl, hC, hJ, fun hne => absurd rfl hne⟩
  | @head a b hstep hrest ih =>
    intro σs₁ hA hP hAl hC hJ
    have hlt_len : s₂.2.2.2.2.length < a.2.2.2.2.length := by
      have h1 := mchgMoveStep_len_lt hstep
      have hle : s₂.2.2.2.2.length ≤ b.2.2.2.2.length := by
        clear hstep h1 hA hP hAl hC hJ ih
        induction hrest using Relation.ReflTransGen.head_induction_on with
        | refl => exact le_rfl
        | head hs' _ ih' => exact le_trans ih' (Nat.le_of_lt (mchgMoveStep_len_lt hs'))
      omega
    have hne_ab : a.2.2.2.2 ≠ s₂.2.2.2.2 := fun h => by rw [h] at hlt_len; omega
    have hstep_ok : AReach (S.P x) [] [] b.2.1 [] ∧ (S.P x).after b.2.1 = some b.1 ∧
        AlignMchg S (L.take j) b.2.2.1 b.2.2.2.1 b.2.1 ∧
        CapsMchgOK S (L.take j) b.2.2.1 b.2.2.2.1 ∧
        (∀ i < b.2.2.1.length, b.2.2.2.1.getD i (L.take j).length ≤ j) ∧
        (b.2.1 ≠ [] ∧ EndsMove b.2.1 ∧ trailingSamples b.2.1 = []) := by
      cases hstep with
      | @read k h caps jcs msg hlen =>
        refine ⟨hA.read _ hP, by rw [after_snoc hP]; simp [VerifierProgram.after],
          by unfold AlignMchg at hAl ⊢; rw [commits_append, hAl]; simp [commits],
          hC, hJ, by simp, by unfold EndsMove; simp, trailingSamples_snoc_nonSample _ (fun _ h => by cases h)⟩
      | @commit ht w k h caps jcs msg hlen =>
        set ci := S.capI ht w msg
        have hcom_len : (commits h).length = caps.length := by rw [hAl]; simp
        obtain ⟨hi3, hht, hcap0, hlb, _⟩ := hProg.hCommitShape x hvx hmx h σs₁ ht w k hA hP
        rw [hcom_len] at hi3 hht hlb
        have hci_ht : ci.ht = mchgTreeHt caps.length := hht
        have hci_lv : ci.lv = 0 := by show (S.atS x).capOf ht w = 0; exact hcap0
        have hci_lb : S.lb ci = mchgLeafBytes caps.length := by
          show 8 * min ((S.atS x).occ ht w) w = mchgLeafBytes caps.length; exact hlb
        have hjlen : jcs.length = caps.length := hC.1
        have hAl' : AlignMchg S (L.take j) (caps ++ [ci]) (jcs ++ [j])
            (h ++ [.commit ht w (wordOfMchg S (L.take j) caps.length ci)]) := by
          unfold AlignMchg at hAl ⊢
          rw [commits_append, hAl]
          simp only [commits, List.zipIdx_append, List.map_append, List.zipIdx_cons, List.zipIdx_nil,
            List.map_cons, List.map_nil]
          congr 1
          · refine List.map_congr_left fun p hp => ?_
            have hp2 : p.2 < caps.length := by
              obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hp
              rw [List.length_zipIdx] at hidx; rw [List.getElem_zipIdx] at heq
              have := congrArg Prod.snd heq; simp at this; omega
            have hj_lt : p.2 < jcs.length := by omega
            have h1 : (jcs ++ [j]).getD p.2 (L.take j).length = jcs.getD p.2 (L.take j).length := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj_lt,
                List.getD_eq_getElem _ _ hj_lt]
            rw [h1]
          · have h1 : (jcs ++ [j]).getD caps.length (L.take j).length = j := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
              simp [hjlen]
            have h2 : (L.take j).take j = L.take j := by rw [List.take_take, min_self]
            simp only [Nat.zero_add, h1, h2]; rfl
        have hC' : CapsMchgOK S (L.take j) (caps ++ [ci]) (jcs ++ [j]) := by
          refine ⟨by simp [hjlen], by simp; omega, fun i c hci => ?_⟩
          by_cases hilt : i < caps.length
          · rw [List.getElem?_append_left hilt] at hci
            obtain ⟨a1, a2, a3, a4, a5⟩ := hC.2.2 i c hci
            have hgd : (jcs ++ [j]).getD i (L.take j).length = jcs.getD i (L.take j).length := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
                List.getD_eq_getElem _ _ (by omega)]
            rw [hgd]; exact ⟨a1, a2, a3, a4, a5⟩
          · have hieq : i = caps.length := by
              have := (List.getElem?_eq_some_iff.mp hci).1; simp at this; omega
            subst hieq
            rw [List.getElem?_append_right le_rfl] at hci
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hci
            subst hci
            have hgd : (jcs ++ [j]).getD caps.length (L.take j).length = j := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
              simp [hjlen]
            rw [hgd, hlen_take]
            exact ⟨hci_ht, hci_lv, hci_lb, le_rfl, fun _ _ e he _ => by rwa [List.take_take, min_self]⟩
        have hJ' : ∀ i < (caps ++ [ci]).length, (jcs ++ [j]).getD i (L.take j).length ≤ j := by
          intro i hi; simp only [List.length_append, List.length_singleton] at hi
          by_cases hilt : i < caps.length
          · have hgd : (jcs ++ [j]).getD i (L.take j).length = jcs.getD i (L.take j).length := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
                List.getD_eq_getElem _ _ (by omega)]
            rw [hgd]; exact hJ i hilt
          · have hieq : i = caps.length := by omega
            subst hieq
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
            simp [hjlen]
        refine ⟨hA.commit _ hP (wellShaped_wordOfMchg S (L.take j) caps.length ci),
          by rw [after_snoc hP]; simp [VerifierProgram.after],
          hAl', hC', hJ', by simp, by unfold EndsMove; simp,
          trailingSamples_snoc_nonSample _ (fun _ h => by cases h)⟩
    obtain ⟨hbA, hbP, hbAl, hbC, hbJ, hbEnd⟩ := hstep_ok
    obtain ⟨h2A, h2P, h2Al, h2C, h2J, h2End⟩ := ih hbA hbP hbAl hbC hbJ
    rw [ite_eq_right hne_ab]
    by_cases hbe : b.2.2.2.2 = s₂.2.2.2.2
    · have h2A' : AReach (S.P x) [] [] s₂.2.1 [] := by simpa [hbe] using h2A
      have hs2_eq : s₂ = b := by
        -- Since `hrest` starts at `b` and ends with the same `msg` length, `hrest` must be `refl`!
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hs' hr' =>
          exfalso
          have hlt1 := mchgMoveStep_len_lt hs'
          have hle2 := mchgMoveSteps_len_le hr'
          rw [← hbe] at hle2; omega
      subst hs2_eq
      exact ⟨h2A', h2P, h2Al, h2C, h2J, fun _ => hbEnd⟩
    · rw [ite_eq_right hbe] at h2A
      exact ⟨h2A, h2P, h2Al, h2C, h2J, fun _ => h2End hbe⟩

/-- Move steps preserve `AS.D [] h σs` into `AS.D [] h_end []` whenever `msg ≠ []`. -/
theorem mchgMoveSteps_D {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {Pre : List Ev → Prop} {Post : Bool → List Ev → Prop} {εmax : ENNReal}
    (AS : ASpec (S.P x) Pre Post εmax)
    {s₁ s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x s₁ s₂) :
    ∀ {σs₁ : List Snap},
      AReach (S.P x) [] [] s₁.2.1 σs₁ →
      (S.P x).after s₁.2.1 = some s₁.1 →
      AS.D [] s₁.2.1 σs₁ →
      AS.D [] s₂.2.1 (if s₁.2.2.2.2 = s₂.2.2.2.2 then σs₁ else []) := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ _ hD; simpa using hD
  | @head a b hstep hrest ih =>
    intro σs₁ hA hP hD
    have hlt : s₂.2.2.2.2.length < a.2.2.2.2.length := by
      have h1 := mchgMoveStep_len_lt hstep
      have hle : s₂.2.2.2.2.length ≤ b.2.2.2.2.length := by
        clear hstep h1 hA hP hD ih
        induction hrest using Relation.ReflTransGen.head_induction_on with
        | refl => exact le_rfl
        | head hs' _ ih' => exact le_trans ih' (Nat.le_of_lt (mchgMoveStep_len_lt hs'))
      omega
    have hne : a.2.2.2.2 ≠ s₂.2.2.2.2 := fun h => by rw [h] at hlt; omega
    rw [ite_eq_right hne]
    have hb : AReach (S.P x) [] [] b.2.1 [] ∧ (S.P x).after b.2.1 = some b.1 ∧ AS.D [] b.2.1 [] := by
      cases hstep with
      | read _ =>
        exact ⟨hA.read _ hP, by rw [after_snoc hP]; simp [VerifierProgram.after], AS.read _ hA hP hD⟩
      | @commit ht w _ _ _ _ _ _ =>
        exact ⟨hA.commit _ hP (wellShaped_wordOfMchg S Lc _ _),
          by rw [after_snoc hP]; simp [VerifierProgram.after],
          AS.commit _ hA hP (wellShaped_wordOfMchg S Lc _ _) hD⟩
    have hres := ih hb.1 hb.2.1 hb.2.2
    split_ifs at hres <;> exact hres

/-- Every `IsNodeMchg` node in a good log satisfies `MchgNodeInv`. -/
theorem nodeMchg_inv {S : Scheme} {modeX : S.Stmt → BipMode}
    (hProg : MchgProgOK S modeX) {L : Log} (hfb : ¬ FullBad L) (hs : SnapSafe L)
    {j : ℕ} {I : MchgNI S} (hN : IsNodeMchg S modeX L j I) :
    MchgNodeInv S modeX L j I := by
  induction hN with
  | @seed r j a₀ st x hv hm hr h0 hq hcap =>
    refine ⟨AReach.nil, after_nil _, rfl, ⟨rfl, by show 0 ≤ 3; omega, fun _ _ h => by simp [seedMchgNI] at h⟩,
      fun _ _ h => by simp [seedMchgNI] at h, fun _ h => by simp [seedMchgNI] at h,
      ⟨rfl, rfl, fun h => absurd rfl h, fun _ hk => by simp [seedMchgNI] at hk, fun _ hk => by simp [seedMchgNI] at hk⟩⟩
  | @child i j I qi ai a msg k' h' caps' jcs' hI hij hi hq hcap hb ih =>
    have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
    have hlen_take : (L.take j).length = j := by rw [List.length_take]; exact Nat.min_eq_left (by omega)
    have hpre : L.take j <+: L := List.take_prefix _ _
    obtain ⟨suf, hsuf⟩ := hpre
    have hfb_j : ¬ FullBad (L.take j) := not_fullBad_of_append (hsuf ▸ hfb)
    have hs_j : SnapSafe (L.take j) := by
      intro P D he
      apply hs P (D ++ suf)
      rw [← List.append_assoc, ← he]
      exact hsuf.symm
    obtain ⟨hvx, hmx⟩ := isNodeMchg_mode hI
    have hAl_j : AlignMchg S (L.take j) I.caps I.jcs I.h :=
      alignMchg_take ih.hAl (fun idx hidx => le_trans (ih.hJcsLe idx hidx) (by omega)) (by omega) ih.hCaps.1
    have hCaps_j : CapsMchgOK S (L.take j) I.caps I.jcs := by
      refine ⟨ih.hCaps.1, ih.hCaps.2.1, fun idx ci hci => ?_⟩
      obtain ⟨hht, hlv, hlb, hle, hrb⟩ := ih.hCaps.2.2 idx ci hci
      have hidx : idx < I.caps.length := (List.getElem?_eq_some_iff.mp hci).1
      have hjlen0 : I.jcs.length = I.caps.length := ih.hCaps.1
      have hj_le : I.jcs.getD idx L.length ≤ j := le_trans (ih.hJcsLe idx hidx) (by omega)
      have hgd : I.jcs.getD idx (L.take j).length = I.jcs.getD idx L.length := by
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      rw [hgd, hlen_take]
      refine ⟨hht, hlv, hlb, hj_le, fun root hroot e he he2 => ?_⟩
      have heL : e ∈ L := List.mem_of_mem_take he
      have h1 := hrb root hroot e heL he2
      rwa [List.take_take, Nat.min_eq_left hj_le]
    have hJcs_j : ∀ idx < I.caps.length, I.jcs.getD idx (L.take j).length ≤ j := fun idx hidx => by
      have hgd : I.jcs.getD idx (L.take j).length = I.jcs.getD idx L.length := by
        rw [List.getD_eq_getElem _ _ (by have := ih.hCaps.1; omega),
          List.getD_eq_getElem _ _ (by have := ih.hCaps.1; omega)]
      rw [hgd]; exact le_trans (ih.hJcsLe idx hidx) (by omega)
    have hchild_node : IsNodeMchg S modeX L j (childMchgNI S (L.take j) j I msg k' h' caps' jcs' a) :=
      IsNodeMchg.child hI hij hi hq hcap hb
    by_cases hmsg : msg = []
    · -- Continuation (`msg = []`): `I.p = .sample k'`, `caps' = I.caps`, `jcs' = I.jcs`
      unfold MchgBridge at hb; rw [ite_eq_left hmsg] at hb
      obtain ⟨hIp, rfl, rfl, rfl⟩ := hb
      have hSnap : SnapOK I.h (logSnap S (L.take j) I.caps I.jcs) :=
        snapOK_logSnap S hs_j hAl_j hCaps_j
      have hA' : AReach (S.P I.x) [] [] (I.h ++ [.sample (S.chal a)])
          (I.σs ++ [logSnap S (L.take j) I.caps I.jcs]) :=
        ih.hA.sample (logSnap S (L.take j) I.caps I.jcs) (S.chal a) (hIp ▸ ih.hP) (by simpa using hSnap)
      have hP' : (S.P I.x).after (I.h ++ [.sample (S.chal a)]) = some (k' (S.chal a)) := by
        rw [after_snoc (hIp ▸ ih.hP)]; simp [VerifierProgram.after]
      have hAl' : AlignMchg S L I.caps I.jcs (I.h ++ [.sample (S.chal a)]) := by
        unfold AlignMchg; rw [commits_append, ih.hAl]; simp [commits]
      have hChain' : GroupChainOK S modeX L j (childMchgNI S (L.take j) j I msg k' I.h I.caps I.jcs a) := by
        simp only [childMchgNI, hmsg, ↓reduceIte, GroupChainOK, trailingSamples_snoc_sample,
          List.length_append, List.length_singleton]
        obtain ⟨c1, c2, c3, c4, c5⟩ := ih.hChain
        refine ⟨by omega, by omega, fun _ => by simp, fun k hk => ?_, fun k hk => ?_⟩
        · by_cases hk_old : k < I.gjs.length
          · rw [List.getElem_append_left hk_old, List.getElem?_append_left (by omega)]
            obtain ⟨g1, gjc, ⟨qk, ak, hgq, hch⟩, g3, ⟨Ik, hIk, hIkc⟩⟩ := c4 k hk_old
            refine ⟨by omega, gjc, ⟨qk, ak, hgq, ?_⟩, g3, ⟨Ik, hIk, hIkc⟩⟩
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ _ (by omega)]
            exact hch
          · have hkeq : k = I.gjs.length := by omega
            subst hkeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            rw [List.getElem?_append_right (by omega)]
            simp only [c2, Nat.sub_self, List.getElem?_cons_zero]
            refine ⟨le_rfl, fun idx hidx => le_trans (ih.hJcsLe idx hidx) (by omega),
              ⟨toQ (ai.toList ++ msg), a, hq, ?_⟩, trivial,
              ⟨childMchgNI S (L.take j) j I msg k' I.h I.caps I.jcs a, hchild_node, by simp [childMchgNI, hmsg]⟩⟩
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
            simp [c1]
        · by_cases hk1 : k + 1 < I.gjs.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
            exact c5 k hk1
          · have hkeq : k + 1 = I.gjs.length := by omega
            have hk_old : k < I.gjs.length := by omega
            rw [List.getElem_append_left hk_old, List.getElem_append_right (by omega)]
            simp only [hkeq, Nat.sub_self, List.getElem_cons_zero]
            have hne_gjs : I.gjs ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hlast : I.gjs.getLast? = some i := c3 hne_gjs
            have hgi : I.gjs[k]'hk_old = i := by
              rw [List.getLast?_eq_getElem?] at hlast
              have hsub : I.gjs.length - 1 = k := by omega
              rw [hsub, List.getElem?_eq_getElem hk_old, Option.some.injEq] at hlast
              exact hlast
            rw [hgi]
            exact ⟨hij, qi, ai, toQ (ai.toList ++ msg), a, hi, hq, by simp [hmsg]⟩
      have hc_eq : childMchgNI S (L.take j) j I msg k' I.h I.caps I.jcs a =
          ⟨I.x, k' (S.chal a), I.h ++ [.sample (S.chal a)], I.σs ++ [logSnap S (L.take j) I.caps I.jcs],
            I.gjs ++ [j], I.caps, I.jcs⟩ := by unfold childMchgNI; rw [ite_eq_left hmsg]
      exact ⟨hc_eq ▸ hA', hc_eq ▸ hP', hc_eq ▸ hAl', hc_eq ▸ ih.hCaps, hc_eq ▸ ih.hCapSep,
        hc_eq ▸ fun idx hidx => le_trans (ih.hJcsLe idx hidx) (by omega), hChain'⟩
    · -- Fresh group (`msg ≠ []`): `MchgMoveSteps` from either `I` or `I` + canonical `.query`!
      unfold MchgBridge at hb; rw [ite_eq_right hmsg] at hb
      -- Extract starting state `(p0, h0, σs0)` for `MchgMoveSteps`
      have hstart : ∃ (p0 : VerifierProgram Bool) (h0 : List Ev) (σs0 : List Snap),
          AReach (S.P I.x) [] [] h0 σs0 ∧ (S.P I.x).after h0 = some p0 ∧
          AlignMchg S (L.take j) I.caps I.jcs h0 ∧
          MchgMoveSteps S (L.take j) j I.x (p0, h0, I.caps, I.jcs, msg) (.sample k', h', caps', jcs', []) := by
        cases hIp : I.p with
        | query i_q ps_q k_q =>
          rw [hIp] at hb
          obtain ⟨hex, hsteps⟩ := hb
          set rows := Classical.choose hex
          have hans : AnsOK I.h I.σs i_q ps_q rows := (Classical.choose_spec hex).1
          refine ⟨k_q rows, I.h ++ [.query rows], I.σs,
            ih.hA.query (hIp ▸ ih.hP) (by simpa using hans),
            by rw [after_snoc (hIp ▸ ih.hP)]; simp [VerifierProgram.after],
            by unfold AlignMchg; rw [commits_append, hAl_j]; simp [commits],
            hsteps⟩
        | _ =>
          rw [hIp] at hb
          exact ⟨I.p, I.h, I.σs, ih.hA, ih.hP, hAl_j, by simpa [hIp] using hb⟩
      obtain ⟨p0, h0, σs0, h0A, h0P, h0Al, hsteps⟩ := hstart
      obtain ⟨hmA, hmP, hmAl, hmC, hmJ, hmEnd⟩ :=
        mchgMoveSteps_inv hProg (by omega) hvx hmx hsteps h0A h0P h0Al hCaps_j hJcs_j
      rw [ite_eq_right hmsg] at hmA
      obtain ⟨_, _, hmTrail⟩ := hmEnd hmsg
      have hSnap : SnapOK h' (logSnap S (L.take j) caps' jcs') :=
        snapOK_logSnap S hs_j hmAl hmC
      have hA' : AReach (S.P I.x) [] [] (h' ++ [.sample (S.chal a)]) [logSnap S (L.take j) caps' jcs'] :=
        hmA.sample (logSnap S (L.take j) caps' jcs') (S.chal a) hmP (by simpa using hSnap)
      have hP' : (S.P I.x).after (h' ++ [.sample (S.chal a)]) = some (k' (S.chal a)) := by
        rw [after_snoc hmP]; simp [VerifierProgram.after]
      have hAl_L : AlignMchg S L caps' jcs' h' := by
        have h1 := alignMchg_append (L := L.take j) (L₂ := suf) hmAl hmC.1
          (fun idx hidx => (hmJ idx hidx).trans_eq hlen_take.symm)
        rwa [hsuf] at h1
      have hAl' : AlignMchg S L caps' jcs' (h' ++ [.sample (S.chal a)]) := by
        unfold AlignMchg; rw [commits_append, hAl_L]; simp [commits]
      -- Prove `hCapSep'` and `CapsMchgOK S L caps' jcs'`!
      have hCapSep' : ∀ idx ci, caps'[idx]? = some ci →
          ∃ k < L.length, k = jcs'.getD idx L.length ∧ ∃ ek, L[k]? = some ek ∧ ∀ v ∈ ci.cap, InWins v ek.1 := by
        intro idx ci hci
        have hidx : idx < caps'.length := (List.getElem?_eq_some_iff.mp hci).1
        have hji : idx < jcs'.length := by rw [hmC.1]; exact hidx
        -- Track whether `idx < I.caps.length` (old cap) or new cap created in `hsteps`
        have hpre_caps : I.caps <+: caps' ∧ I.jcs <+: jcs' ∧
            (∀ idx', I.caps.length ≤ idx' → idx' < caps'.length →
              jcs'.getD idx' L.length = j ∧
              ∀ ci', caps'[idx']? = some ci' → ∀ v ∈ ci'.cap, InMsg v msg) := by
          clear hmA hmP hmAl hmC hmJ hmEnd hSnap hA' hP' hAl_L hAl' hidx hji hci idx ci
          have hjlen0 : I.jcs.length = I.caps.length := ih.hCaps.1
          generalize hs1 : (p0, h0, I.caps, I.jcs, msg) = s₁ at hsteps
          generalize hs2 : (VerifierProgram.sample k', h', caps', jcs', ([] : Bytes)) = s₂ at hsteps
          have hgen : ∀ (a b : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes),
              MchgMoveSteps S (L.take j) j I.x a b → a.2.2.2.1.length = a.2.2.1.length →
              a.2.2.1 <+: b.2.2.1 ∧ a.2.2.2.1 <+: b.2.2.2.1 ∧
              b.2.2.2.1.length = b.2.2.1.length ∧
              ∀ idx', a.2.2.1.length ≤ idx' → idx' < b.2.2.1.length →
                b.2.2.2.1.getD idx' L.length = j ∧
                ∀ ci', b.2.2.1[idx']? = some ci' → ∀ v ∈ ci'.cap, InMsg v a.2.2.2.2 := by
            intro a b hst
            induction hst using Relation.ReflTransGen.head_induction_on with
            | refl => intro hl; exact ⟨List.prefix_refl _, List.prefix_refl _, hl, fun _ h1 h2 => by omega⟩
            | head hst1 _ ih1 =>
              intro hl
              cases hst1 with
              | @read k h caps jcs msg' hlen =>
                obtain ⟨p1, p2, hl', hall⟩ := ih1 hl
                refine ⟨p1, p2, hl', fun idx' hge hlt => ?_⟩
                obtain ⟨hj', hmsg'⟩ := hall idx' hge hlt
                refine ⟨hj', fun ci' hci' v hv => inMsg_drop (hmsg' ci' hci' v hv)⟩
              | @commit ht w k h caps jcs msg' hlen =>
                dsimp only at hl
                obtain ⟨p1, p2, hl', hall⟩ := ih1 (by simp [hl])
                refine ⟨(List.prefix_append caps _).trans p1, (List.prefix_append jcs _).trans p2, hl', ?_⟩
                intro idx' hge hlt
                dsimp only at hge
                by_cases heq : idx' = caps.length
                · subst heq
                  obtain ⟨t1, ht1⟩ := p1
                  obtain ⟨t2, ht2⟩ := p2
                  refine ⟨?_, fun ci' hci' v hv => ?_⟩
                  · rw [List.getD_eq_getElem?_getD, ← ht2,
                      List.getElem?_append_left (by simp [hl]),
                      List.getElem?_append_right (by omega), hl, Nat.sub_self]
                    rfl
                  · rw [← ht1, List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl,
                      Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hci'
                    subst hci'
                    exact S.capI_inMsg hlen v hv
                · obtain ⟨hj', hmsg'⟩ := hall idx' (by dsimp only; simp only [List.length_append, List.length_singleton]; omega) hlt
                  refine ⟨hj', fun ci' hci' v hv => inMsg_drop (hmsg' ci' hci' v hv)⟩
          have h := hgen _ _ hsteps (by rw [← hs1]; exact hjlen0)
          rw [← hs1, ← hs2] at h
          exact ⟨h.1, h.2.1, h.2.2.2⟩
        obtain ⟨hp_caps, hp_jcs, hnew_jcs⟩ := hpre_caps
        by_cases hold : idx < I.caps.length
        · obtain ⟨tc, htc⟩ := hp_caps
          obtain ⟨tj, htj⟩ := hp_jcs
          have hci0 : I.caps[idx]? = some ci := by
            rw [← htc, List.getElem?_append_left hold] at hci; exact hci
          have hgd : jcs'.getD idx L.length = I.jcs.getD idx L.length := by
            have hji0 : idx < I.jcs.length := by rw [ih.hCaps.1]; exact hold
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← htj,
              List.getElem?_append_left hji0]
          rw [hgd]
          exact ih.hCapSep idx ci hci0
        · obtain ⟨hjeq, hci_msg⟩ := hnew_jcs idx (by omega) hidx
          refine ⟨j, hj, hjeq.symm, (toQ (ai.toList ++ msg), a), hq, fun v hv => ?_⟩
          exact inWins_of_inMsg hcap (hci_msg ci hci v hv)
      have hCaps_L : CapsMchgOK S L caps' jcs' := by
        have h1 : CapsMchgOK S (L.take j ++ suf) caps' jcs' := by
          refine ⟨hmC.1, hmC.2.1, fun idx ci hci => ?_⟩
          obtain ⟨hht, hlv, hlb, hle, hrb⟩ := hmC.2.2 idx ci hci
          have hidx : idx < caps'.length := (List.getElem?_eq_some_iff.mp hci).1
          have hji : idx < jcs'.length := by rw [hmC.1]; exact hidx
          have hgd1 : jcs'.getD idx (L.take j).length = jcs'[idx]'hji := List.getD_eq_getElem _ _ hji
          have hgd2 : jcs'.getD idx (L.take j ++ suf).length = jcs'[idx]'hji := List.getD_eq_getElem _ _ hji
          rw [hgd1] at hle hrb
          rw [hlen_take] at hle
          rw [hgd2]
          refine ⟨hht, hlv, hlb, le_trans hle (by rw [hsuf]; omega), fun root hroot e he he2 => ?_⟩
          have htk1 : (L.take j ++ suf).take (jcs'[idx]'hji) = L.take (jcs'[idx]'hji) := by
            rw [List.take_append_of_le_length (by rw [hlen_take]; exact hle), List.take_take, Nat.min_eq_left hle]
          rw [htk1]
          rcases List.mem_append.mp he with he_j | he_suf
          · have h2 := hrb root hroot e he_j he2
            rwa [List.take_take, Nat.min_eq_left hle] at h2
          · exfalso
            obtain ⟨k, hkL, hk_eq, ek, hLk, hwin⟩ := hCapSep' idx ci hci
            rw [List.getD_eq_getElem _ _ hji] at hk_eq
            have hkj : k ≤ j := hk_eq ▸ hle
            obtain ⟨s_idx, hs_idx, hs_get⟩ := List.mem_iff_getElem.mp he_suf
            have hget_e : L[j + s_idx]? = some e := by
              rw [← hsuf, List.getElem?_append_right (by rw [hlen_take]; omega), hlen_take,
                Nat.add_sub_cancel_left, List.getElem?_eq_getElem hs_idx, hs_get]
            exact not_inWins_of_not_fullBad hfb (i := k) (j := j + s_idx) (by omega) hLk hget_e
              (he2 ▸ hwin root (List.mem_of_getElem? hroot))
        rwa [hsuf] at h1
      have hJcs_L : ∀ idx < caps'.length, jcs'.getD idx L.length ≤ j := fun idx hidx => by
        have hji : idx < jcs'.length := by rw [hmC.1]; exact hidx
        rw [List.getD_eq_getElem _ _ hji]
        have := hmJ idx hidx
        rwa [List.getD_eq_getElem _ _ hji] at this
      have hChain' : GroupChainOK S modeX L j (childMchgNI S (L.take j) j I msg k' h' caps' jcs' a) := by
        simp only [childMchgNI, hmsg, ↓reduceIte, GroupChainOK, trailingSamples_snoc_sample, hmTrail,
          List.nil_append, List.length_singleton]
        refine ⟨trivial, trivial, fun _ => rfl, fun k hk => ?_, fun k hk => by omega⟩
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [List.getElem_cons_zero, List.getElem?_cons_zero, List.getD_cons_zero]
        exact ⟨le_rfl, hJcs_L, ⟨toQ (ai.toList ++ msg), a, hq, rfl⟩, trivial,
          ⟨childMchgNI S (L.take j) j I msg k' h' caps' jcs' a, hchild_node, by simp [childMchgNI, hmsg]⟩⟩
      have hc_eq : childMchgNI S (L.take j) j I msg k' h' caps' jcs' a =
          ⟨I.x, k' (S.chal a), h' ++ [.sample (S.chal a)], [logSnap S (L.take j) caps' jcs'],
            [j], caps', jcs'⟩ := by unfold childMchgNI; rw [ite_eq_right hmsg]
      exact ⟨hc_eq ▸ hA', hc_eq ▸ hP', hc_eq ▸ hAl', hc_eq ▸ hCaps_L, hc_eq ▸ hCapSep',
        hc_eq ▸ hJcs_L, hChain'⟩

/-- Unified knowledge certificate combining a legacy P17 `KCert` (`modeX x = .tag228`) with an
adaptive multi-valued `ASpec` (`modeX x = .mchg`) whose witness extractor is `SameNQ`-compatible. -/
structure KCertMchg (S : Scheme) (modeX : S.Stmt → BipMode) (R : Digest → Wit → Prop) where
  K0 : KCert S R
  εM : ℝ≥0
  εM_lt_one : εM < 1
  PostM : S.Stmt → Bool → List Ev → Prop
  specM : ∀ x, ValidStmt S x → modeX x = .mchg →
    ASpec (S.P x) (fun h => h = []) (PostM x) (εM : ENNReal)
  extM : Digest → S.Stmt → List Ev → Wit
  extractM : ∀ {c x h_act h_rep}, S.preOk c x = true → ValidStmt S x → modeX x = .mchg →
    SameNQ h_act h_rep → PostM x true h_rep → R c (extM c x h_act)

variable {S : Scheme} {R : Digest → Wit → Prop} (modeX : S.Stmt → BipMode)

/-- Continuation predicate for an MCHG node (`I.p` is `.sample`). -/
def ContMchg (I : MchgNI S) : Prop := ∃ k, I.p = .sample k

open Classical in
/-- Group term of an MCHG node (`V [] I.h I.σs` projected to `ℝ≥0`). -/
noncomputable def gtermMchg (K : KCertMchg S modeX R) (I : MchgNI S) : ℝ≥0 :=
  if h : ValidStmt S I.x ∧ modeX I.x = .mchg then
    ((K.specM I.x h.1 h.2).V [] I.h I.σs).toNNReal
  else 0

open Classical in
noncomputable def contribMchg (K : KCertMchg S modeX R) (L : Log) (j : ℕ) (I : MchgNI S) : ℝ≥0 :=
  if ContMchg I ∧ ∃ e, L[j]? = some e ∧ toQ e.2.toList ∈ L.map Prod.fst then 0 else gtermMchg modeX K I

theorem contribMchg_le_gterm (K : KCertMchg S modeX R) (L : Log) (j : ℕ) (I : MchgNI S) :
    contribMchg modeX K L j I ≤ gtermMchg modeX K I := by
  unfold contribMchg; split_ifs <;> simp

open Classical in
noncomputable def termMchg (K : KCertMchg S modeX R) (L : Log) (j : ℕ) : ℝ≥0 :=
  if h : ∃ I, IsNodeMchg S modeX L j I then contribMchg modeX K L j h.choose else 0

noncomputable def sumTMchg (K : KCertMchg S modeX R) (L : Log) : ℝ≥0 :=
  ∑ j ∈ Finset.range L.length, termMchg modeX K L j

theorem termMchg_of_node (K : KCertMchg S modeX R) {L : Log} {j : ℕ} {I : MchgNI S}
    (hfb : ¬ FullBad L) (h : IsNodeMchg S modeX L j I) :
    termMchg modeX K L j = contribMchg modeX K L j I := by
  unfold termMchg
  rw [dite_eq_left ⟨I, h⟩, isNodeMchg_unique hfb (Exists.choose_spec ⟨I, h⟩) h]

theorem termMchg_of_not_node (K : KCertMchg S modeX R) {L : Log} {j : ℕ}
    (h : ¬ ∃ I, IsNodeMchg S modeX L j I) : termMchg modeX K L j = 0 := by
  unfold termMchg; rw [dite_eq_right h]

open Classical in
noncomputable def tdropMchg (K : KCertMchg S modeX R) (L : Log) (q : ByteArray) (j : ℕ) : ℝ≥0 :=
  if ∃ I, IsNodeMchg S modeX L j I ∧ ContMchg I ∧ ∃ e, L[j]? = some e ∧ toQ e.2.toList = q then
    termMchg modeX K L j
  else 0

theorem tdropMchg_le (K : KCertMchg S modeX R) (L : Log) (q : ByteArray) (j : ℕ) :
    tdropMchg modeX K L q j ≤ termMchg modeX K L j := by
  unfold tdropMchg; split_ifs <;> simp

theorem termMchg_old (K : KCertMchg S modeX R) {L : Log} {q : ByteArray} {a : Digest}
    (hfb : ¬ FullBad (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) {j : ℕ} (hj : j < L.length) :
    termMchg modeX K (L ++ [(q, a)]) j + tdropMchg modeX K L q j = termMchg modeX K L j := by
  classical
  have hfbL := not_fullBad_of_append hfb
  by_cases hn : ∃ I, IsNodeMchg S modeX L j I
  · obtain ⟨I, hI⟩ := hn
    have hI' : IsNodeMchg S modeX (L ++ [(q, a)]) j I := (isNodeMchg_append S modeX hj I).mpr hI
    obtain ⟨e, he⟩ : ∃ e, L[j]? = some e := ⟨L[j], List.getElem?_eq_getElem hj⟩
    have hget : (L ++ [(q, a)])[j]? = some e := by rw [List.getElem?_append_left hj]; exact he
    have hmem : toQ e.2.toList ∈ (L ++ [(q, a)]).map Prod.fst ↔
        toQ e.2.toList ∈ L.map Prod.fst ∨ toQ e.2.toList = q := by simp
    rw [termMchg_of_node modeX K hfb hI', termMchg_of_node modeX K hfbL hI]
    unfold tdropMchg contribMchg
    simp only [hget, he, Option.some.injEq, exists_eq_left', hmem]
    by_cases hc : ContMchg I
    · by_cases heq : toQ e.2.toList = q
      · have hnm : toQ e.2.toList ∉ L.map Prod.fst := heq ▸ hq
        have hex : ∃ I', IsNodeMchg S modeX L j I' ∧ ContMchg I' ∧ toQ e.2.toList = q := ⟨I, hI, hc, heq⟩
        rw [ite_eq_left hex, termMchg_of_node modeX K hfbL hI]
        unfold contribMchg; simp only [he, Option.some.injEq, exists_eq_left']; simp [hc, heq]
      · have hex : ¬ ∃ I', IsNodeMchg S modeX L j I' ∧ ContMchg I' ∧ toQ e.2.toList = q :=
          fun ⟨_, _, _, h⟩ => heq h
        rw [ite_eq_right hex]; simp [hc, heq]
    · have hex : ¬ ∃ I', IsNodeMchg S modeX L j I' ∧ ContMchg I' ∧ toQ e.2.toList = q := by
        rintro ⟨I', hI'', hc', -⟩
        rw [isNodeMchg_unique hfbL hI'' hI] at hc'; exact hc hc'
      rw [ite_eq_right hex]; simp [hc]
  · have hn' : ¬ ∃ I, IsNodeMchg S modeX (L ++ [(q, a)]) j I :=
      fun ⟨I, hI⟩ => hn ⟨I, (isNodeMchg_append S modeX hj I).mp hI⟩
    rw [termMchg_of_not_node modeX K hn', termMchg_of_not_node modeX K hn]
    unfold tdropMchg
    rw [ite_eq_right (fun ⟨I, hI, _⟩ => hn ⟨I, hI⟩)]; simp

theorem sumTMchg_good (K : KCertMchg S modeX R) {L : Log} {q : ByteArray} {a : Digest}
    (hfb : ¬ FullBad (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) :
    sumTMchg modeX K (L ++ [(q, a)]) + ∑ j ∈ Finset.range L.length, tdropMchg modeX K L q j =
      sumTMchg modeX K L + termMchg modeX K (L ++ [(q, a)]) L.length := by
  unfold sumTMchg
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj => termMchg_old modeX K hfb hq (Finset.mem_range.mp hj)

end MchgPot
end Lvm.Bip
#print axioms Lvm.Bip.nodeMchg_inv
#print axioms Lvm.Bip.sumTMchg_good
