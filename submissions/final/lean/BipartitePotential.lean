-- MCHG-Merkle (`28/26/25/24 B` height-graded truncation, `hdr5` odd-length domain separation) +
-- legacy P17 tag-0 228-bit Fiat-Shamir compiler (`VBip`, `ExBip`, `IsNodeP17`, `IsNodeMchg`,
-- `logSnap`, `BadRetro`, `BadMain`, `μMchg`, `muMchg_step`, `final_good_mchg`, `ks_of_kcert_mchg`)
-- restoring `2046/2048` interactive slack (`2046 + 1 BadOff + 1 FullBad = 2048`, `εFS ≤ 2^-128`).
import BipartiteMerkle
import LvmFSGen
import Lvm6WhirST

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Lvm.Bip

open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying trimFiberCap)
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
    .query (pathQueryMchg tree (ht - 1 - level) (q / 2) d (dg body) (q % 2))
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
    .query (leafQueryMchg tree (p % 2 ^ ci.ht) (body.take (S.lb ci))) fun d₀ =>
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
    (canonEntry Lc tree root ci.ht (p % 2 ^ ci.ht)).map fun e => qb e.1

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

private theorem descendInnerT_bottom (L : Log) : ∀ (n : ℕ) (v : Digest) (q : ℕ),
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

private theorem descendT_bottom (L : Log) (n : ℕ) (v : Digest) (q : ℕ) :
    descendT L (n + 2) v q = (descendT L (n + 1) v (q / 2)).bind fun d => stepInnerT L d (q % 2) := by
  have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
  rw [descendT, descendT, hdiv]
  cases findA L v with
  | none => rfl
  | some e =>
    simp only [Option.bind_some]
    by_cases w : e.1.size = 64 <;> simp [w, descendInnerT_bottom]

private theorem stepInnerT_path {L : Log} (hp : ¬ BadP17 L)
    {e : ByteArray × Digest} (he : e ∈ L) (d s : Digest) (b : ℕ)
    (hq : e.1 = pathQuery d s b) :
    stepInnerT L (trimDigest e.2) b = some (trimDigest d) := by
  have htag : qTag e.1 = 0 := by unfold qTag; rw [hq, pathQuery_size]; rfl
  have hf := findProjected0_of_mem hp he htag
  simp [stepInnerT, hf, hq]

private def pathDownT (tag : Bool) (L : Log) (n : ℕ) (top : Digest) (q : ℕ) : Option Digest :=
  if tag then descendT L n top q else descendInnerT L n (trimDigest top) q

private theorem climb_inverseT {L : Log} (hn : (L.map Prod.snd).Nodup)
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

private theorem isNodeP17_msgOffset_zero {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log} {j : ℕ} {I : S.NI}
    (h : IsNodeP17 S modeX L j I) :
    msgOffsetSinceSample (S.atS I.x).rw (S.atS I.x).capBytes I.st.h 0 0 = 0 := by
  cases h with
  | seed _ _ _ _ _ _ _ => rfl
  | child _ _ _ _ _ _ =>
    change msgOffsetSinceSample _ _ (_ ++ [.sample _]) 0 0 = 0
    rw [msgOffsetSinceSample_append]; rfl

private theorem isNodeP17_append_aux (S : Scheme) (modeX : S.Stmt → BipMode) {L L₂ : Log} {j : ℕ} {I : S.NI}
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
      (hW _ _ _ (List.mem_of_getElem? hq) rfl hcap ci hci).symm) (isNodeP17_msgOffset_zero hI) hs

private theorem isNodeP17_append_aux' (S : Scheme) (modeX : S.Stmt → BipMode) {L L₂ : Log} {j : ℕ} {I : S.NI}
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
        hW _ _ _ (List.mem_of_getElem? hq) rfl hcap ci hci) (isNodeP17_msgOffset_zero hI) hs)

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
        (S.atS _).steps_congrW' (fun ci hci => (hW _ ⟨_, hq1⟩ hcap ci hci).symm) (isNodeP17_msgOffset_zero hI) hs⟩, rfl⟩
  · rintro (⟨x, ⟨hv, hm, r, a₀, h0, rfl, hcap⟩, rfl⟩ | ⟨i, I₀, msg, k, hs, hb', caps,
      ⟨hI, ⟨qi, ai, hi, rfl⟩, hcap, hst⟩, rfl⟩)
    · have hr : r < L.length := (List.getElem?_eq_some_iff.mp h0).1
      exact IsNodeP17.seed x hv hm hr (by rw [List.getElem?_append_left hr]; exact h0)
        List.getElem?_concat_length hcap
    · have hi' : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
      exact IsNodeP17.child ((isNodeP17_append S modeX hfb hp hi' _).mpr hI) hi'
        (by rw [List.getElem?_append_left hi']; exact hi) List.getElem?_concat_length hcap
        ((S.atS _).steps_congrW' (fun ci hci => hW _ ⟨_, rfl⟩ hcap ci hci) (isNodeP17_msgOffset_zero hI) hst)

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
    (hS : sumTP17 modeX K L < 1) (x : S.Stmt) (hmx : modeX x = .tag228)
    (hCap0 : ∀ h ht w k, (S.P x).Reachable h → (S.P x).after h = some (.commit ht w k) →
      (S.atS x).CapStepOK ht w k h) :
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
          refine ⟨by rw [size_toQ, List.length_append, Vector.length_toList]; exact hcap, 0, mem_refOffsets_zero _,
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
          (by simp only [atS_capBytes]; omega) (hCap0 h ht w k hr ha)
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

private theorem all_isSample_append {l₁ l₂ : List Ev} :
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

open Classical in
/-- Ambiguous-leaf snapshot (`CANON-RETRO`) extracted from log `L`: per commitment `i`, the finite set
of leaf positions `mchgAmbigLeaves L i` descending from any hit node. -/
noncomputable def logSnap (_S : Scheme) (L : Log) (_caps : List CapI) (_jcs : List ℕ) : Snap :=
  fun i => mchgAmbigLeaves L i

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

open Classical in
/-- **`logSnap` satisfies `SnapOK`**: directly from `card_mchgAmbigLeaves_le` (`PHI-DISJ-E1`). -/
theorem snapOK_logSnap (S : Scheme) {L : Log} (_hfb : ¬ FullBad L) (h28 : ¬ BadTop28 L) (hM : ¬ BadMchg L)
    {caps : List CapI} {jcs : List ℕ} {h : List Ev}
    (hal : AlignMchg S L caps jcs h) (hc : CapsMchgOK S L caps jcs) :
    SnapOK h (logSnap S L caps jcs) := by
  intro i ht wd W hcom
  rw [hal, List.getElem?_map, List.getElem?_zipIdx] at hcom
  cases hci : caps[i]? with
  | none => rw [hci] at hcom; simp at hcom
  | some ci =>
    have hi3 : i < 3 := by
      have hi : i < caps.length := (List.getElem?_eq_some_iff.mp hci).1; exact lt_of_lt_of_le hi hc.2.1
    exact (Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2).trans
      (card_mchgAmbigLeaves_le h28 hM hi3)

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
        (((∃ k', k = .sample k') ∧
            msgOffsetSinceSample (S.atS x).rw (S.atS x).capBytes h 0 0 ∈ msgHeadOffsets) ∨
          (∃ k₁, k = .read k₁ ∧ (S.atS x).rw (nReads h) = 8 ∧ ∀ v, ∃ k₂, k₁ v = .sample k₂))
  hQueryShape : ∀ x, ValidStmt S x → modeX x = .mchg →
    ∀ h σs i ps k, AReach (S.P x) [] [] h σs → (S.P x).after h = some (.query i ps k) →
      let cs := trailingSamples h
      i < 3 ∧ i < (commits h).length ∧
      ps.length ≤ (mchgDrawKq i + 1) * mchgDrawC i ∧
      mchgDrawKq i + 1 ≤ cs.length ∧
      powOKT (queryT.getD i 0) (cs.getD 0 0) ∧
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

/-- Active passing draw at index `gj < Lprev.length` for MCHG node `(tree, d, j)`. -/
def isPassingDraw (tree d j : ℕ) (Lprev : Log) (gj : ℕ) : Prop :=
  match Lprev[gj]? with
  | some (q_g, a_g) =>
      drawHitsNode tree d j a_g ∧
      (powOK6T (queryT.getD tree 0) a_g = true ∨ isPowCont tree (Lprev.take gj) q_g)
  | none => False

open Classical in
/-- Retroactive target digests exposed at `(tree, d, j)` by all earlier passing draws `gj < Lprev.length`
belonging to an `IsNodeMchg` node with a committed `tree` root. -/
noncomputable def retroTargets (S : Scheme) (modeX : S.Stmt → BipMode) (Lprev : Log)
    (tree d j : ℕ) : Finset Digest :=
  ((Finset.range Lprev.length).filter (isPassingDraw tree d j Lprev)).biUnion fun gj =>
    if h : ∃ I, IsNodeMchg S modeX Lprev gj I then
      match h.choose.caps[tree]?.bind (·.cap[0]?) with
      | some root => canonTarget (Lprev.take gj) tree root d j
      | none => ∅
    else ∅

/-- Single-step retroactive second-preimage event on a truncated (`bw < mchgTopBytes`) MCHG query. -/
def retroHit (S : Scheme) (modeX : S.Stmt → BipMode) (Lprev : Log) (q : ByteArray) (a : Digest) : Prop :=
  match mchgMeta q with
  | some (_, tree, d, j, bw) =>
      1 ≤ d ∧ bw < mchgTopBytes ∧ trimMchg bw a ∈ retroTargets S modeX Lprev tree d j
  | none => False

/-- Log-level retroactive second-preimage event (`BadRetro`). -/
def BadRetro (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) : Prop :=
  ∃ t < L.length, match L[t]? with
    | some (q, a) => retroHit S modeX (L.take t) q a
    | none => False

theorem not_badRetro_nil (S : Scheme) (modeX : S.Stmt → BipMode) : ¬ BadRetro S modeX [] := by
  rintro ⟨t, ht, _⟩; simp at ht

theorem not_badRetro_of_append {S : Scheme} {modeX : S.Stmt → BipMode} {L suf : Log}
    (h : ¬ BadRetro S modeX (L ++ suf)) : ¬ BadRetro S modeX L := by
  rintro ⟨t, ht, hhit⟩
  apply h
  refine ⟨t, by simp; omega, ?_⟩
  rw [List.getElem?_append_left ht, List.take_append_of_le_length (by omega)]
  exact hhit

theorem badRetro_snoc_iff (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) (q : ByteArray) (a : Digest) :
    BadRetro S modeX (L ++ [(q, a)]) ↔ BadRetro S modeX L ∨ retroHit S modeX L q a := by
  constructor
  · rintro ⟨t, ht, hhit⟩
    simp only [List.length_append, List.length_singleton] at ht
    by_cases hlt : t < L.length
    · left
      rw [List.getElem?_append_left hlt, List.take_append_of_le_length (by omega)] at hhit
      exact ⟨t, hlt, hhit⟩
    · right
      have heq : t = L.length := by omega
      subst heq
      rw [List.getElem?_concat_length, List.take_append_of_le_length le_rfl, List.take_length] at hhit
      exact hhit
  · rintro (⟨t, ht, hhit⟩ | hhit)
    · refine ⟨t, by simp; omega, ?_⟩
      rw [List.getElem?_append_left ht, List.take_append_of_le_length (by omega)]
      exact hhit
    · refine ⟨L.length, by simp, ?_⟩
      rw [List.getElem?_concat_length, List.take_append_of_le_length le_rfl, List.take_length]
      exact hhit

/-! ### Exact `activeCount (isPowCont tree) ≤ kq * PMax` and `card_badRetro_snoc` -/

private theorem inWins_toQ_digest (d : Digest) : InWins d (toQ d.toList) := by
  refine ⟨by rw [size_toQ, Vector.length_toList]; decide, 0, mem_refOffsets_zero _,
    by rw [size_toQ, Vector.length_toList], ?_⟩
  unfold win
  rw [qb_toQ, List.drop_zero]
  unfold dg; ext i hi
  simp [List.getD_eq_getElem?_getD]

private theorem isPowChainStep_mono {tree m : ℕ} {L₁ L₂ : Log} {q : ByteArray}
    (hsub : ∀ e ∈ L₁, e ∈ L₂) (h : isPowChainStep tree L₁ m q) :
    isPowChainStep tree L₂ m q := by
  induction m generalizing q with
  | zero => exact h
  | succ m ih =>
    cases m with
    | zero =>
      obtain ⟨e, he, hp, hq⟩ := h
      exact ⟨e, hsub e he, hp, hq⟩
    | succ m' =>
      obtain ⟨e, he, hprev, hq⟩ := h
      exact ⟨e, hsub e he, ih hprev, hq⟩

private theorem isPowChainStep_take_of_not_fullBad {L : Log} (hfb : ¬ FullBad L) {tree : ℕ} :
    ∀ {m s t : ℕ} (hs : s < t) (ht : t ≤ L.length),
      isPowChainStep tree (L.take t) m (L[s]'(by omega)).1 →
      isPowChainStep tree (L.take s) m (L[s]'(by omega)).1 := by
  intro m
  induction m with
  | zero => intro _ _ _ _ h; exact h
  | succ m ih =>
    cases m with
    | zero =>
      intro s t hs ht ⟨e, he, hp, hq⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
      have hidx_lt : idx < t := by rw [List.length_take] at hidx; omega
      have hLidx : L[idx]'(by omega) = e := by rw [← hget, List.getElem_take]
      have hlt_s : idx < s := by
        by_contra hge
        have hw : InWins e.2 (L[s]'(by omega)).1 := by rw [hq]; exact inWins_toQ_digest e.2
        exact not_inWins_of_not_fullBad hfb (i := s) (j := idx) (by omega)
          (List.getElem?_eq_getElem (by omega))
          (by rw [List.getElem?_eq_getElem (by omega), hLidx]) hw
      have he_take : e ∈ L.take s := by
        rw [← hLidx]
        have ht1 : idx < (L.take s).length := by rw [List.length_take]; omega
        rw [← List.getElem_take (i := idx) (h := ht1)]
        exact List.getElem_mem ht1
      exact ⟨e, he_take, hp, hq⟩
    | succ m' =>
      intro s t hs ht ⟨e, he, hprev, hq⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
      have hidx_lt : idx < t := by rw [List.length_take] at hidx; omega
      have hLidx : L[idx]'(by omega) = e := by rw [← hget, List.getElem_take]
      have hlt_s : idx < s := by
        by_contra hge
        have hw : InWins e.2 (L[s]'(by omega)).1 := by rw [hq]; exact inWins_toQ_digest e.2
        exact not_inWins_of_not_fullBad hfb (i := s) (j := idx) (by omega)
          (List.getElem?_eq_getElem (by omega))
          (by rw [List.getElem?_eq_getElem (by omega), hLidx]) hw
      have he_take : e ∈ L.take s := by
        rw [← hLidx]
        have ht1 : idx < (L.take s).length := by rw [List.length_take]; omega
        rw [← List.getElem_take (i := idx) (h := ht1)]
        exact List.getElem_mem ht1
      have hprev_idx : isPowChainStep tree (L.take idx) (m' + 1) (L[idx]'(by omega)).1 :=
        ih hidx_lt ht (hLidx ▸ hprev)
      have hprev_s : isPowChainStep tree (L.take s) (m' + 1) e.1 := by
        rw [← hLidx]
        exact isPowChainStep_mono (fun x hx => by
          have htake : L.take idx = (L.take s).take idx := by rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [htake] at hx; exact List.mem_of_mem_take hx) hprev_idx
      exact ⟨e, he_take, hprev_s, hq⟩

open Classical in
private theorem activeCount_eq_card_filter (active : Log → ByteArray → Prop) (L : Log) :
    activeCount active L =
      ((Finset.range L.length).filter fun t =>
        match L[t]? with | some (q, _) => active (L.take t) q | none => False).card := by
  induction L using List.reverseRecOn with
  | nil => simp [activeCount_nil]
  | append_singleton L e ih =>
    rcases e with ⟨q, a⟩
    rw [activeCount_snoc, ih, List.length_append, List.length_singleton, Finset.range_add_one,
      Finset.filter_insert]
    have hnot : L.length ∉ (Finset.range L.length).filter (fun t =>
        match (L ++ [(q, a)])[t]? with | some (q', _) => active ((L ++ [(q, a)]).take t) q' | none => False) := by
      simp
    have hfilt : (Finset.range L.length).filter (fun t =>
          match (L ++ [(q, a)])[t]? with | some (q', _) => active ((L ++ [(q, a)]).take t) q' | none => False) =
        (Finset.range L.length).filter (fun t =>
          match L[t]? with | some (q', _) => active (L.take t) q' | none => False) := by
      refine Finset.filter_congr fun t ht => ?_
      have htl : t < L.length := Finset.mem_range.mp ht
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
    rw [List.getElem?_concat_length, List.take_append_of_le_length le_rfl, List.take_length]
    split_ifs with ha
    · rw [Finset.card_insert_of_notMem hnot, hfilt]
    · rw [hfilt, add_zero]

open Classical in
private theorem boundedCount_eq_card_filter (active : Log → ByteArray → Prop)
    (hit : Log → ByteArray → Digest → Prop) (M : ℕ) (L : Log)
    (hact : activeCount active L ≤ M) :
    boundedCount active hit M L =
      ((Finset.range L.length).filter fun t =>
        match L[t]? with | some (q, a) => active (L.take t) q ∧ hit (L.take t) q a | none => False).card := by
  induction L using List.reverseRecOn with
  | nil => simp [boundedCount_nil]
  | append_singleton L e ih =>
    rcases e with ⟨q, a⟩
    have hact_snoc : activeCount active (L ++ [(q, a)]) = activeCount active L + if active L q then 1 else 0 :=
      activeCount_snoc active L q a
    have hactL : activeCount active L ≤ M := by omega
    rw [boundedCount_snoc, ih hactL, List.length_append, List.length_singleton, Finset.range_add_one,
      Finset.filter_insert]
    have hnot : L.length ∉ (Finset.range L.length).filter (fun t =>
        match (L ++ [(q, a)])[t]? with
        | some (q', a') => active ((L ++ [(q, a)]).take t) q' ∧ hit ((L ++ [(q, a)]).take t) q' a'
        | none => False) := by simp
    have hfilt : (Finset.range L.length).filter (fun t =>
          match (L ++ [(q, a)])[t]? with
          | some (q', a') => active ((L ++ [(q, a)]).take t) q' ∧ hit ((L ++ [(q, a)]).take t) q' a'
          | none => False) =
        (Finset.range L.length).filter (fun t =>
          match L[t]? with
          | some (q', a') => active (L.take t) q' ∧ hit (L.take t) q' a'
          | none => False) := by
      refine Finset.filter_congr fun t ht => ?_
      have htl : t < L.length := Finset.mem_range.mp ht
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
    rw [List.getElem?_concat_length, List.take_append_of_le_length le_rfl, List.take_length]
    by_cases h1 : active L q ∧ hit L q a
    · have hltM : activeCount active L < M := by rw [hact_snoc, ite_eq_left h1.1] at hact; omega
      rw [ite_eq_left ⟨h1.1, hltM, h1.2⟩, ite_eq_left h1, Finset.card_insert_of_notMem hnot, hfilt]
    · rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.2⟩), ite_eq_right h1, hfilt, add_zero]

open Classical in
/-- Under `¬ FullBad L ∧ ¬ BadPow L` and `L.length ≤ logCap`, the number of continuation draws
for `tree` satisfies `activeCount (isPowCont tree) L ≤ mchgDrawKq tree * mchgPMax tree`. -/
theorem activeCount_isPowCont_le {L : Log} (hfb : ¬ FullBad L) (hpow : ¬ BadPow L)
    (hlen : L.length ≤ logCap) {tree : ℕ} (ht : tree < 3) :
    activeCount (isPowCont tree) L ≤ mchgDrawKq tree * mchgPMax tree := by
  have hndF : (L.map Prod.fst).Nodup := nodup_fst_of_not_fullBad hfb
  have hactTrue : activeCount (fun _ _ => True) L = L.length := by
    clear hfb hpow hlen ht hndF
    induction L using List.reverseRecOn with
    | nil => exact activeCount_nil _
    | append_singleton L e ih =>
      rcases e with ⟨q, a⟩
      simp [activeCount_snoc, ih]
  have hP0 : ((Finset.range L.length).filter fun t =>
      match L[t]? with | some (_, a) => powOK6T (queryT.getD tree 0) a = true | none => False).card ≤
      mchgPMax tree := by
    have hbc := boundedCount_eq_card_filter (fun _ _ => True)
      (fun _ _ a => powOK6T (queryT.getD tree 0) a = true) logCap L (by omega)
    have hnot : ¬ mchgPMax tree < boundedCount (fun _ _ => True)
        (fun _ _ a => powOK6T (queryT.getD tree 0) a = true) logCap L := fun hgt => hpow ⟨tree, ht, hgt⟩
    have hle : boundedCount (fun _ _ => True)
        (fun _ _ a => powOK6T (queryT.getD tree 0) a = true) logCap L ≤ mchgPMax tree := by omega
    rw [hbc] at hle
    convert hle using 2
    ext t; simp only [Finset.mem_filter, Finset.mem_range]
    cases L[t]? <;> simp
  have hstep_le : ∀ m ≥ 1, ((Finset.range L.length).filter fun t =>
      match L[t]? with | some (q, _) => isPowChainStep tree (L.take t) m q | none => False).card ≤
      mchgPMax tree := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        set S1 := (Finset.range L.length).filter fun t =>
          match L[t]? with | some (q, _) => isPowChainStep tree (L.take t) 1 q | none => False
        set S0 := (Finset.range L.length).filter fun s =>
          match L[s]? with | some (_, a) => powOK6T (queryT.getD tree 0) a = true | none => False
        have hwit : ∀ t ∈ S1, ∃ s ∈ S0, ∃ et es, L[t]? = some et ∧ L[s]? = some es ∧ et.1 = toQ es.2.toList := by
          intro t htS1
          have htl : t < L.length := Finset.mem_range.mp (Finset.mem_filter.mp htS1).1
          have hch := (Finset.mem_filter.mp htS1).2
          rw [List.getElem?_eq_getElem htl] at hch
          obtain ⟨e, he, hp, hq⟩ := hch
          obtain ⟨s, hs, hget⟩ := List.mem_iff_getElem.mp he
          have hsl : s < t := by rw [List.length_take] at hs; omega
          have hLs : L[s]'(by omega) = e := by rw [← hget, List.getElem_take]
          refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, L[t]'htl, e,
            List.getElem?_eq_getElem htl, by rw [List.getElem?_eq_getElem (by omega), hLs], hq⟩
          rw [List.getElem?_eq_getElem (by omega), hLs]; exact hp
        let f : ℕ → ℕ := fun t => if h : t ∈ S1 then (hwit t h).choose else 0
        have hinj : Set.InjOn f S1 := by
          intro t1 h1 t2 h2 heq
          have h1' : t1 ∈ S1 := h1
          have h2' : t2 ∈ S1 := h2
          simp only [f, dite_eq_left h1', dite_eq_left h2'] at heq
          obtain ⟨_, et1, es1, hLt1, hLs1, hq1⟩ := (hwit t1 h1').choose_spec
          obtain ⟨_, et2, es2, hLt2, hLs2, hq2⟩ := (hwit t2 h2').choose_spec
          rw [heq, hLs2, Option.some.injEq] at hLs1
          subst hLs1
          exact idx_eq_of_fst hndF hLt1 hLt2 (hq1.trans hq2.symm)
        exact (Finset.card_le_card_of_injOn f (fun t ht => by
          have ht' : t ∈ S1 := ht
          simp only [Finset.mem_coe, f, dite_eq_left ht']; exact (hwit t ht').choose_spec.1) hinj).trans hP0
      | succ m' =>
        set S2 := (Finset.range L.length).filter fun t =>
          match L[t]? with | some (q, _) => isPowChainStep tree (L.take t) (m' + 2) q | none => False
        set S1 := (Finset.range L.length).filter fun s =>
          match L[s]? with | some (q, _) => isPowChainStep tree (L.take s) (m' + 1) q | none => False
        have hwit : ∀ t ∈ S2, ∃ s ∈ S1, ∃ et es, L[t]? = some et ∧ L[s]? = some es ∧ et.1 = toQ es.2.toList := by
          intro t htS2
          have htl : t < L.length := Finset.mem_range.mp (Finset.mem_filter.mp htS2).1
          have hch := (Finset.mem_filter.mp htS2).2
          rw [List.getElem?_eq_getElem htl] at hch
          obtain ⟨e, he, hprev, hq⟩ := hch
          obtain ⟨s, hs, hget⟩ := List.mem_iff_getElem.mp he
          have hsl : s < t := by rw [List.length_take] at hs; omega
          have hLs : L[s]'(by omega) = e := by rw [← hget, List.getElem_take]
          have hprev_s : isPowChainStep tree (L.take s) (m' + 1) (L[s]'(by omega)).1 :=
            isPowChainStep_take_of_not_fullBad hfb hsl (by omega) (hLs ▸ hprev)
          refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, L[t]'htl, e,
            List.getElem?_eq_getElem htl, by rw [List.getElem?_eq_getElem (by omega), hLs], hq⟩
          rw [List.getElem?_eq_getElem (by omega)]; exact hprev_s
        let f : ℕ → ℕ := fun t => if h : t ∈ S2 then (hwit t h).choose else 0
        have hinj : Set.InjOn f S2 := by
          intro t1 h1 t2 h2 heq
          have h1' : t1 ∈ S2 := h1
          have h2' : t2 ∈ S2 := h2
          simp only [f, dite_eq_left h1', dite_eq_left h2'] at heq
          obtain ⟨_, et1, es1, hLt1, hLs1, hq1⟩ := (hwit t1 h1').choose_spec
          obtain ⟨_, et2, es2, hLt2, hLs2, hq2⟩ := (hwit t2 h2').choose_spec
          rw [heq, hLs2, Option.some.injEq] at hLs1
          subst hLs1
          exact idx_eq_of_fst hndF hLt1 hLt2 (hq1.trans hq2.symm)
        exact (Finset.card_le_card_of_injOn f (fun t ht => by
          have ht' : t ∈ S2 := ht
          simp only [Finset.mem_coe, f, dite_eq_left ht']; exact (hwit t ht').choose_spec.1) hinj).trans (ih (by omega))
  rw [activeCount_eq_card_filter]
  have hsub : ((Finset.range L.length).filter fun t =>
      match L[t]? with | some (q, _) => isPowCont tree (L.take t) q | none => False) ⊆
      (Finset.range (mchgDrawKq tree)).biUnion fun k =>
        (Finset.range L.length).filter fun t =>
          match L[t]? with | some (q, _) => isPowChainStep tree (L.take t) (k + 1) q | none => False := by
    intro t ht
    obtain ⟨htR, hpc⟩ := Finset.mem_filter.mp ht
    have htl : t < L.length := Finset.mem_range.mp htR
    rw [List.getElem?_eq_getElem htl] at hpc
    obtain ⟨m, hm1, hmkq, hch⟩ := hpc
    refine Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨htR, ?_⟩⟩
    rw [List.getElem?_eq_getElem htl, show m - 1 + 1 = m by omega]; exact hch
  calc ((Finset.range L.length).filter fun t =>
        match L[t]? with | some (q, _) => isPowCont tree (L.take t) q | none => False).card
      ≤ ((Finset.range (mchgDrawKq tree)).biUnion fun k =>
          (Finset.range L.length).filter fun t =>
            match L[t]? with | some (q, _) => isPowChainStep tree (L.take t) (k + 1) q | none => False).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (mchgDrawKq tree),
          ((Finset.range L.length).filter fun t =>
            match L[t]? with | some (q, _) => isPowChainStep tree (L.take t) (k + 1) q | none => False).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (mchgDrawKq tree), mchgPMax tree :=
        Finset.sum_le_sum fun k _ => hstep_le (k + 1) (by omega)
    _ = mchgDrawKq tree * mchgPMax tree := by simp

open Classical in
/-- Exact per-step retroactive bad-answer count for a truncated (`bw < mchgTopBytes`) MCHG query. -/
theorem card_badRetro_snoc (S : Scheme) (modeX : S.Stmt → BipMode) {L : Log} {q : ByteArray}
    (hfb : ¬ FullBad L) (h28 : ¬ BadTop28 L) (hM : ¬ BadMchg L) (hoff : ¬ BadOff L) (hret : ¬ BadRetro S modeX L)
    (hlen : L.length < logCap) :
    (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card ≤
      match mchgMeta q with
      | some (_, tree, d, _, bw) =>
          if 1 ≤ d ∧ bw < mchgTopBytes then mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw)) else 0
      | none => 0 := by
  have hPow : ¬ BadPow L := fun h => hoff (Or.inl h)
  have hL0 : ¬ BadLoad0 L := fun h => hoff (Or.inr (Or.inl h))
  have hL1 : ¬ BadLoad1 L := fun h => hoff (Or.inr (Or.inr h))
  cases hm : mchgMeta q with
  | none =>
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
    rcases (badRetro_snoc_iff S modeX L q a).mp hbad with h1 | hhit
    · exact hret h1
    · unfold retroHit at hhit; rw [hm] at hhit; exact hhit
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    dsimp only
    by_cases hcond : 1 ≤ d ∧ bw < mchgTopBytes
    · rw [ite_eq_left hcond]
      obtain ⟨hd1, hbw28⟩ := hcond
      have hb := mchgMeta_bounds hm
      have ht : tree < 3 := hb.1
      have hd2 : d ≤ mchgTreeHt tree := hb.2.1
      have hj : j < 2 ^ d := hb.2.2.1
      have hbw_eq : bw = mchgBytes tree d := hb.2.2.2.1
      have hbw_ge : 23 ≤ bw := hbw_eq ▸ (mchgBytes_range ht hd2).1
      have hbw_le : bw ≤ 32 := hbw_eq ▸ (mchgBytes_range ht hd2).2
      have hp_mem : (tree, d) ∈ mchgTruncDepths := mem_mchgTruncDepths ht hd1 hd2 (hbw_eq ▸ hbw28)
      -- Bound passing draws `≤ mchgL0Max tree d + mchgL1Max tree d = mchgLMax tree d`
      set P0 := (Finset.range L.length).filter fun gj =>
        match L[gj]? with
        | some (_, a_g) => powOK6T (queryT.getD tree 0) a_g = true ∧ drawHitsNode tree d j a_g
        | none => False
      set P1 := (Finset.range L.length).filter fun gj =>
        match L[gj]? with
        | some (q_g, a_g) => isPowCont tree (L.take gj) q_g ∧ drawHitsNode tree d j a_g
        | none => False
      have hsub_pass : (Finset.range L.length).filter (isPassingDraw tree d j L) ⊆ P0 ∪ P1 := by
        intro gj hgj
        obtain ⟨hgjR, hpd⟩ := Finset.mem_filter.mp hgj
        unfold isPassingDraw at hpd
        cases hget : L[gj]? with
        | none => rw [hget] at hpd; exact hpd.elim
        | some qa =>
          rw [hget] at hpd
          rcases hpd with ⟨hdraw, hpow | hcont⟩
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hgjR, ?_⟩)
            rw [hget]; exact ⟨hpow, hdraw⟩
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hgjR, ?_⟩)
            rw [hget]; exact ⟨hcont, hdraw⟩
      have hactTrue : activeCount (fun _ _ => True) L ≤ logCap := by
        rw [activeCount_eq_card_filter]
        exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)
      have hP0_le : P0.card ≤ mchgL0Max tree d := by
        have hbc := boundedCount_eq_card_filter (fun _ _ => True)
          (fun _ _ a => powOK6T (queryT.getD tree 0) a = true ∧ drawHitsNode tree d j a) logCap L hactTrue
        have hle : boundedCount (fun _ _ => True)
            (fun _ _ a => powOK6T (queryT.getD tree 0) a = true ∧ drawHitsNode tree d j a) logCap L ≤
            mchgL0Max tree d := by
          by_contra hgt; exact hL0 ⟨(tree, d), hp_mem, j, hj, Nat.lt_of_not_le hgt⟩
        rw [hbc] at hle
        convert hle using 2
        ext gj; simp only [P0, Finset.mem_filter, Finset.mem_range]
        cases L[gj]? <;> simp
      have hact1 : activeCount (isPowCont tree) L ≤ mchgDrawKq tree * mchgPMax tree :=
        activeCount_isPowCont_le hfb hPow (by omega) ht
      have hP1_le : P1.card ≤ mchgL1Max tree d := by
        have hbc := boundedCount_eq_card_filter (isPowCont tree)
          (fun _ _ a => drawHitsNode tree d j a) (mchgDrawKq tree * mchgPMax tree) L hact1
        have hle : boundedCount (isPowCont tree)
            (fun _ _ a => drawHitsNode tree d j a) (mchgDrawKq tree * mchgPMax tree) L ≤
            mchgL1Max tree d := by
          by_contra hgt; exact hL1 ⟨(tree, d), hp_mem, j, hj, Nat.lt_of_not_le hgt⟩
        rw [hbc] at hle
        exact hle
      have hpass_le : ((Finset.range L.length).filter (isPassingDraw tree d j L)).card ≤ mchgLMax tree d := by
        calc _ ≤ (P0 ∪ P1).card := Finset.card_le_card hsub_pass
          _ ≤ P0.card + P1.card := Finset.card_union_le P0 P1
          _ ≤ mchgL0Max tree d + mchgL1Max tree d := Nat.add_le_add hP0_le hP1_le
          _ = mchgLMax tree d := rfl
      -- Bound `(retroTargets ...).card ≤ mchgLMax tree d * mchgRMax tree d` (`CANON-RETRO`: `mchgRMax = 1`)
      have htarg_le : (retroTargets S modeX L tree d j).card ≤ mchgLMax tree d * mchgRMax tree d := by
        unfold retroTargets
        refine (Finset.card_biUnion_le_card_mul _ _ (mchgRMax tree d) fun gj _ => ?_).trans
          (Nat.mul_le_mul_right _ hpass_le)
        split_ifs with hI
        · cases hroot : hI.choose.caps[tree]?.bind (·.cap[0]?) with
          | none => simp
          | some root => exact card_canonTarget_le (L.take gj) tree root d j
        · simp
      -- Apply `card_trimMchg_fiber`
      have hsub : (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])) ⊆
          satisfying fun a : Digest => trimMchg bw a ∈ retroTargets S modeX L tree d j := by
        intro a ha
        rw [mem_satisfying]
        rcases (badRetro_snoc_iff S modeX L q a).mp ((mem_satisfying _ a).mp ha) with h1 | hhit
        · exact (hret h1).elim
        · unfold retroHit at hhit; rw [hm] at hhit; exact hhit.2.2
      calc (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card
          ≤ (satisfying fun a : Digest => trimMchg bw a ∈ retroTargets S modeX L tree d j).card :=
            Finset.card_le_card hsub
        _ ≤ (retroTargets S modeX L tree d j).card * 2 ^ (8 * (32 - bw)) :=
            Multiproof.TruncatedMerkle.card_filter_mem_le (trimMchg bw) (retroTargets S modeX L tree d j)
              (2 ^ (8 * (32 - bw))) (card_trimMchg_fiber hbw_ge)
        _ ≤ mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw)) :=
            Nat.mul_le_mul_right _ htarg_le
    · rw [ite_eq_right hcond]
      refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
      rcases (badRetro_snoc_iff S modeX L q a).mp hbad with h1 | hhit
      · exact hret h1
      · unfold retroHit at hhit; rw [hm] at hhit; exact hcond ⟨hhit.1, hhit.2.1⟩

/-! ### `openOneMchg_mem_snap` and `openAllMchg_ansOK` -/

open Classical in
/-- Auxiliary climb extraction for MCHG: under `¬ FullBad L ∧ ¬ BadTop28 L ∧ ¬ BadRetro S modeX L`,
every entry along a successful `climbMchg` path whose ancestor targets are covered by `retroTargets`
must already belong to `reachEntries (L.take gj) tree root d_cur`. -/
private theorem climbMchg_mem_reach {S : Scheme} {modeX : S.Stmt → BipMode}
    {L : Log} {tree ht : ℕ} (ht3 : tree < 3) (hht : ht = mchgTreeHt tree)
    {gj : ℕ} {root : Digest} (hgj : gj ≤ L.length)
    (hrb : ∀ e ∈ L, e.2 = root → e ∈ L.take gj)
    (hgj_nonMchg : ∀ e, L[gj]? = some e → mchgMeta e.1 = none)
    (hfb : ¬ FullBad L) (h28 : ¬ BadTop28 L) (hret : ¬ BadRetro S modeX L) :
    ∀ (n level : ℕ) (d : Digest) (q : ℕ) (body : Bytes) (top : Digest) (rest : Bytes),
      level + n = ht → q < 2 ^ (ht - level) → top = root →
      (climbMchg tree ht level n d q body).runLog L = some (some (top, rest)) →
      (∀ d' (hd1 : 1 ≤ d') (hd2 : d' ≤ ht - level),
        ∀ (t : ℕ) (et : ByteArray × Digest), gj < t → t < L.length → L[t]? = some et →
        (∃ isInt bw, mchgMeta et.1 = some (isInt, tree, d', q / 2 ^ (ht - level - d'), bw)) →
        reachDigestsAt (L.take gj) tree root d' (q / 2 ^ (ht - level - d')) ⊆
          retroTargets S modeX (L.take t) tree d' (q / 2 ^ (ht - level - d'))) →
      ∀ (eL : ByteArray × Digest), eL ∈ L → eL.2 = d →
        (∃ isInt bw, mchgMeta eL.1 = some (isInt, tree, ht - level, q, bw)) →
        (q, eL) ∈ reachEntries (L.take gj) tree root (ht - level) := by
  intro n
  induction n with
  | zero =>
    intro level d q body top rest hsum hq htop hcl _ eL heL he2 hmeta
    simp only [climbMchg, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at hcl
    have hd0 : ht - level = 0 := by omega
    rw [hd0] at hq hmeta ⊢
    have hq0 : q = 0 := by omega
    subst hq0; subst htop
    obtain ⟨rfl, -⟩ := hcl
    obtain ⟨isInt, bw, hm⟩ := hmeta
    have hb := mchgMeta_bounds hm
    have hisInt : isInt = true := hb.2.2.2.2.1.mpr (by
      rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide)
    have hbw32 : bw = 32 := by rw [hb.2.2.2.1]; rfl
    subst hisInt; subst hbw32
    unfold reachEntries
    exact Finset.mem_image.mpr ⟨eL, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (hrb eL heL he2), he2, hm⟩, rfl⟩
  | succ n ih =>
    intro level d q body top rest hsum hq htop hcl hretro eL heL he2 hmeta
    rw [climbMchg] at hcl
    by_cases hl : body.length < 32
    · rw [ite_eq_left hl] at hcl; simp [OProg.runLog] at hcl
    · rw [ite_eq_right hl, OProg.runLog] at hcl
      set d_p := ht - 1 - level
      set pq := pathQueryMchg tree d_p (q / 2) d (dg body) (q % 2)
      cases hf : L.find? (fun e => decide (e.1 = pq)) with
      | none => rw [hf] at hcl; simp at hcl
      | some ep =>
        rw [hf, Option.bind_some] at hcl
        have hepL : ep ∈ L := List.mem_of_find?_eq_some hf
        have hep1 : ep.1 = pq := by simpa using List.find?_some hf
        have hdp_eq : ht - (level + 1) = d_p := by omega
        have hd_succ : ht - level = d_p + 1 := by omega
        have hd_parent : d_p < mchgTreeHt tree := by omega
        have hq_div : q / 2 < 2 ^ (ht - (level + 1)) := by
          have hpow : 2 ^ (ht - level) = 2 ^ (ht - (level + 1)) * 2 := by
            rw [← pow_succ, show ht - (level + 1) + 1 = ht - level by omega]
          omega
        have hep_meta : mchgMeta ep.1 = some (true, tree, d_p, q / 2, mchgBytes tree d_p) := by
          rw [hep1]
          exact mchgMeta_pathQueryMchg ht3 hd_parent (by rw [← hdp_eq]; exact hq_div) d (dg body) (q % 2)
        have hep_in : (q / 2, ep) ∈ reachEntries (L.take gj) tree root d_p := by
          rw [← hdp_eq]
          refine ih (level + 1) ep.2 (q / 2) (body.drop 32) top rest (by omega) hq_div htop hcl ?_
            ep hepL rfl ⟨true, mchgBytes tree d_p, by rwa [hdp_eq]⟩
          intro d' hd1 hd2 t et hgt htl hLt hmt
          have hdiv_eq : q / 2 / 2 ^ (ht - (level + 1) - d') = q / 2 ^ (ht - level - d') := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ', show ht - (level + 1) - d' + 1 = ht - level - d' by omega]
          rw [hdiv_eq] at hmt ⊢
          exact hretro d' hd1 (by omega) t et hgt htl hLt hmt
        have hdig : trimMchg (mchgBytes tree (d_p + 1)) eL.2 =
            childMchg (mchgBytes tree (d_p + 1)) ep.1 (q % 2) := by
          rw [he2, hep1]
          have hc := childMchg_pathQueryMchg tree d_p (q / 2) d (dg body) (q % 2)
          exact hc.symm
        -- Now prove `eL ∈ L.take gj` by ruling out `t ≥ gj` via `¬ BadTop28` / `¬ BadRetro`!
        have heL_take : eL ∈ L.take gj := by
          by_contra hnot
          obtain ⟨t, htL, hLt⟩ := List.mem_iff_getElem.mp heL
          have ht_ge : gj ≤ t := by
            by_contra hlt
            apply hnot
            have ht1 : t < (L.take gj).length := by rw [List.length_take]; omega
            rw [← hLt, ← List.getElem_take (i := t) (h := ht1)]
            exact List.getElem_mem ht1
          have hLt_opt : L[t]? = some eL := by rw [List.getElem?_eq_getElem htL, hLt]
          obtain ⟨isInt, bw, hmL⟩ := hmeta
          have hgj_lt_t : gj < t := by
            by_contra hle
            have heq : t = gj := by omega
            subst heq
            have hnone := hgj_nonMchg eL hLt_opt
            rw [hmL] at hnone; cases hnone
          have hmL' : mchgMeta eL.1 = some (isInt, tree, d_p + 1, q, bw) := by rwa [hd_succ] at hmL
          have hbw_eq : bw = mchgBytes tree (d_p + 1) := (mchgMeta_bounds hmL').2.2.2.1
          have hbw_range := mchgBytes_range ht3 (show d_p + 1 ≤ mchgTreeHt tree by omega)
          have hbw_valid := mchgBytes_valid tree (d_p + 1) ht3 (by omega)
          have hle_top : mchgBytes tree (d_p + 1) ≤ mchgTopBytes := by
            have hcheck : (List.range 3).all (fun tr =>
                (List.range (mchgTreeHt tr)).all (fun k =>
                  decide (mchgBytes tr (k + 1) ≤ mchgTopBytes))) = true := by decide +kernel
            have h1 := List.all_eq_true.mp hcheck tree (List.mem_range.mpr ht3)
            have h2 := List.all_eq_true.mp h1 d_p (List.mem_range.mpr hd_parent)
            exact of_decide_eq_true h2
          by_cases h28_eq : bw = mchgTopBytes
          · -- Top band `mchgTopBytes`: triggers `BadTop28 L`!
            have hep_in_take_gj : ep ∈ L.take gj := by
              generalize hd_eq : d_p = d' at hep_in
              cases d' with
              | zero =>
                simp only [reachEntries, Finset.mem_image, Finset.mem_filter, List.mem_toFinset, Prod.mk.injEq] at hep_in
                obtain ⟨e', ⟨he', _, _⟩, _, rfl⟩ := hep_in; exact he'
              | succ d_p' => exact (mem_reachEntries_succ.mp hep_in).1
            have hep_in_take_t : ep ∈ L.take t := by
              have htake : L.take gj = (L.take t).take gj := by rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [htake] at hep_in_take_gj
              exact List.mem_of_mem_take hep_in_take_gj
            apply h28
            refine ⟨t, htL, tree, d_p + 1, by omega, hbw_eq.symm.trans h28_eq, ?_⟩
            rw [hLt]
            refine ⟨isInt, q, hbw_eq ▸ hmL', ?_⟩
            unfold exposedMchg
            refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr
              ⟨ep, List.mem_filter.mpr ⟨hep_in_take_t, ?_⟩, hdig.symm⟩))
            simp [hep_meta]
          · -- Truncated depth `bw < mchgTopBytes`: triggers `BadRetro S modeX L`!
            have hbw_lt28 : bw < mchgTopBytes := by
              rw [hbw_eq] at h28_eq ⊢; omega
            have hmem_reachDig : trimMchg bw eL.2 ∈ reachDigestsAt (L.take gj) tree root (d_p + 1) q := by
              unfold reachDigestsAt
              rw [hbw_eq, hdig]
              refine Finset.mem_image.mpr ⟨(q / 2, ep), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
              simpa only [Nat.add_sub_cancel] using hep_in
            have hsub := hretro (d_p + 1) (by omega) (by omega) t eL hgj_lt_t htL hLt_opt
              ⟨isInt, bw, by
                have hzero : ht - level - (d_p + 1) = 0 := by omega
                rw [hzero, pow_zero, Nat.div_one]; exact hmL'⟩
            have hzero : ht - level - (d_p + 1) = 0 := by omega
            rw [hzero, pow_zero, Nat.div_one] at hsub
            apply hret
            refine ⟨t, htL, ?_⟩
            rw [hLt_opt]
            dsimp only
            unfold retroHit
            rw [hmL']
            exact ⟨by omega, hbw_lt28, hsub hmem_reachDig⟩
        rw [hd_succ]
        rw [mem_reachEntries_succ]
        refine ⟨heL_take, ?_, ep, hep_in, hdig⟩
        rw [hd_succ] at hmeta
        exact hmeta

open Classical in
/-- Every opening accepted by `openOneBip S .mchg` at a CLEAN leaf (`p % 2^ci.ht ∉ mchgAmbigLeaves (L.take gj) tree`)
whose draw `gj` is covered by `retroTargets` (`CANON-RETRO`) MUST equal the canonical committed row `wordOfMchg`! -/
theorem openOneMchg_canon {S : Scheme} {modeX : S.Stmt → BipMode}
    {L : Log} (hfb : ¬ FullBad L) (h28 : ¬ BadTop28 L) (hret : ¬ BadRetro S modeX L)
    {tree : ℕ} {ci : CapI} (ht3 : tree < 3) (hht : ci.ht = mchgTreeHt tree)
    (hlv : ci.lv = 0) (hlb : S.lb ci = mchgLeafBytes tree)
    {jc gj : ℕ} (hjcq : jc ≤ gj) (hgj : gj ≤ L.length)
    (hgj_nonMchg : ∀ e, L[gj]? = some e → mchgMeta e.1 = none)
    (hrb : ∀ root, ci.cap[0]? = some root → ∀ e ∈ L, e.2 = root → e ∈ L.take jc)
    {p : ℕ} {body rest : Bytes} {row : List K}
    (hopen : (openOneBip S .mchg tree ci p body).runLog L = some (some (row, rest)))
    (hclean : p % 2 ^ ci.ht ∉ mchgAmbigLeaves (L.take gj) tree)
    (hretro : ∀ root, ci.cap[0]? = some root →
      ∀ d' (hd1 : 1 ≤ d') (hd2 : d' ≤ ci.ht),
        ∀ (t : ℕ) (et : ByteArray × Digest), gj < t → t < L.length → L[t]? = some et →
        (∃ isInt bw, mchgMeta et.1 = some (isInt, tree, d', (p % 2 ^ ci.ht) / 2 ^ (ci.ht - d'), bw)) →
        canonTarget (L.take gj) tree root d' ((p % 2 ^ ci.ht) / 2 ^ (ci.ht - d')) ⊆
          retroTargets S modeX (L.take t) tree d' ((p % 2 ^ ci.ht) / 2 ^ (ci.ht - d'))) :
    row = wordOfMchg S (L.take jc) tree ci (p % 2 ^ ci.ht) := by
  rw [openOneBip] at hopen
  by_cases hl : body.length < S.lb ci
  · rw [ite_eq_left hl] at hopen; simp [OProg.runLog] at hopen
  · rw [ite_eq_right hl, OProg.runLog] at hopen
    set p0 := p % 2 ^ ci.ht
    set lq := leafQueryMchg tree p0 (body.take (S.lb ci))
    cases hf : L.find? (fun e => decide (e.1 = lq)) with
    | none => rw [hf] at hopen; simp at hopen
    | some eL =>
      rw [hf, Option.bind_some, OProgFacts.runLog_bind] at hopen
      have heL : eL ∈ L := List.mem_of_find?_eq_some hf
      have heL1 : eL.1 = lq := by simpa using List.find?_some hf
      cases hcl : (climbMchg tree ci.ht 0 (ci.ht - ci.lv) eL.2 p0 (body.drop (S.lb ci))).runLog L with
      | none => rw [hcl] at hopen; simp at hopen
      | some r =>
        rw [hcl, Option.bind_some] at hopen
        rcases r with _ | ⟨top, rest'⟩
        · simp [OProg.runLog] at hopen
        · simp only [OProg.runLog] at hopen
          have hp0_lt : p0 < 2 ^ ci.ht := Nat.mod_lt _ (by positivity)
          have hdiv0 : p0 / 2 ^ (ci.ht - ci.lv) = 0 := by rw [hlv, Nat.sub_zero]; exact Nat.div_eq_of_lt hp0_lt
          rw [hdiv0] at hopen
          by_cases hcap : ci.cap[0]? = some top
          · rw [ite_eq_left hcap, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at hopen
            obtain ⟨rfl, -⟩ := hopen
            have htake_len : (body.take (S.lb ci)).length = mchgLeafBytes tree := by
              rw [List.length_take, Nat.min_eq_left (by omega), hlb]
            have hmetaL : mchgMeta eL.1 = some (false, tree, ci.ht, p0, mchgBytes tree ci.ht) := by
              rw [heL1, hht]
              exact mchgMeta_leafQueryMchg ht3 (by rwa [← hht]) htake_len
            have hcl' : (climbMchg tree ci.ht 0 ci.ht eL.2 p0 (body.drop (S.lb ci))).runLog L =
                some (some (top, rest')) := by simpa [hlv] using hcl
            have hrb_gj : ∀ e ∈ L, e.2 = top → e ∈ L.take gj := fun e he he2 => by
              have h1 := hrb top hcap e he he2
              have htk : L.take jc = (L.take gj).take jc := by rw [List.take_take, Nat.min_eq_left hjcq]
              rw [htk] at h1; exact List.mem_of_mem_take h1
            have hroot_bef : ∀ e ∈ L.take gj, e.2 = top → e ∈ L.take jc := fun e he he2 =>
              hrb top hcap e (List.mem_of_mem_take he) he2
            have hmemR : (p0, eL) ∈ reachEntries (L.take gj) tree top ci.ht := by
              have h := climbMchg_mem_reach (S := S) (modeX := modeX) ht3 hht hgj
                hrb_gj hgj_nonMchg hfb h28 hret ci.ht 0 eL.2 p0 (body.drop (S.lb ci)) top rest'
                (by omega) (by simpa using hp0_lt) rfl hcl'
                (fun d' hd1 hd2 t et hgt htl hLt hmt => by
                  rw [Nat.sub_zero] at hmt ⊢
                  have hceq := canonTarget_eq_of_clean hfb ht3 hjcq hgj top hroot_bef
                    (hht ▸ hp0_lt) hclean hd1 (by omega)
                  rw [← hht] at hceq
                  rw [← hceq]
                  exact hretro top hcap d' hd1 hd2 t et hgt htl hLt hmt)
                eL heL rfl ⟨false, mchgBytes tree ci.ht, by simpa using hmetaL⟩
              simpa using h
            have hcan_eL : some eL = canonEntry (L.take jc) tree top ci.ht p0 := by
              have hc := clean_leaf_unique_canon hfb ht3 hjcq hgj top hroot_bef
                (hht ▸ hp0_lt) hclean ci.ht (by omega) eL (by
                  rw [← hht, Nat.sub_self, pow_zero, Nat.div_one]; exact hmemR)
              simpa only [← hht, Nat.sub_self, pow_zero, Nat.div_one] using hc
            have hrow_eq : S.padRow ci (body.take (S.lb ci)) = S.padRow ci (qb eL.1) := by
              rw [heL1]; simp only [lq, leafQueryMchg, qb_toQ]
              exact (padRow_append_suf S ci (body.take (S.lb ci)) (hdr5Leaf tree p0)
                (by rw [List.length_take]; exact Nat.min_eq_left (by omega))).symm
            unfold wordOfMchg leafBytesMchg
            simp only [hcap, Option.bind_some, Nat.mod_eq_of_lt hp0_lt]
            rw [← hcan_eL, Option.map_some, Option.getD_some]
            exact hrow_eq
          · rw [ite_eq_right hcap] at hopen; simp at hopen

end MchgForest



/-! ## 6. MCHG Node Invariants, `openAllMchg_ansOK`, Unified Potential `μMchg`, and `ks_of_kcert_mchg` -/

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

private theorem mchgMoveSteps_isMove_of_ne_nil {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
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

private theorem mchgMoveSteps_not_sample_of_ne_nil {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {k : E → VerifierProgram Bool} {h : List Ev} {caps : List CapI} {jcs : List ℕ} {msg : Bytes}
    {s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x (.sample k, h, caps, jcs, msg) s₂) (hne : msg ≠ []) (h0 : s₂.2.2.2.2 = []) :
    False :=
  mchgMoveSteps_isMove_of_ne_nil hs hne h0

private theorem mchgMoveSteps_not_query_of_ne_nil {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {i_q : ℕ} {ps_q : List ℕ} {k_q : List (List LeanVM.Parameters.K) → VerifierProgram Bool}
    {h : List Ev} {caps : List CapI} {jcs : List ℕ} {msg : Bytes}
    {s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x (.query i_q ps_q k_q, h, caps, jcs, msg) s₂)
    (hne : msg ≠ []) (h0 : s₂.2.2.2.2 = []) : False :=
  mchgMoveSteps_isMove_of_ne_nil hs hne h0

private theorem mchgMoveSteps_not_fail {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {h : List Ev} {caps : List CapI} {jcs : List ℕ} {msg : Bytes}
    {s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x (.fail, h, caps, jcs, msg) s₂) : s₂.1 = .fail := by
  generalize hs1 : (VerifierProgram.fail, h, caps, jcs, msg) = s₁ at hs
  cases hs using Relation.ReflTransGen.head_induction_on with
  | refl => rw [← hs1]
  | head hst _ => rw [← hs1] at hst; cases hst

private theorem mchgMoveSteps_len_le {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {s₁ s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x s₁ s₂) : s₂.2.2.2.2.length ≤ s₁.2.2.2.2.length := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head hstep _ ih => exact le_trans ih (Nat.le_of_lt (mchgMoveStep_len_lt hstep))

/-- Move steps preserve `AReach`, `after`, `AlignMchg`, `CapsMchgOK` (against `L.take j`), and `jcs ≤ j`. -/
private theorem mchgMoveSteps_inv {S : Scheme} {modeX : S.Stmt → BipMode}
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
private theorem mchgMoveSteps_D {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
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
    (hProg : MchgProgOK S modeX) {L : Log} (hfb : ¬ FullBad L) (h28 : ¬ BadTop28 L) (hM : ¬ BadMchg L)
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
    have h28_j : ¬ BadTop28 (L.take j) := not_badTop28_of_append (hsuf ▸ h28)
    have hM_j : ¬ BadMchg (L.take j) := fun hm => hM (hsuf ▸ badMchg_mono hm)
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
        snapOK_logSnap S hfb_j h28_j hM_j hAl_j hCaps_j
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
      have hOffI : msgOffsetSinceSample (S.atS I.x).rw (S.atS I.x).capBytes I.h 0 0 = 0 := by
        cases hI with
        | seed _ _ _ _ _ _ _ => rfl
        | child _ _ _ _ _ _ =>
          unfold childMchgNI
          split_ifs <;> (change msgOffsetSinceSample _ _ (_ ++ [.sample _]) 0 0 = 0; rw [msgOffsetSinceSample_append]; rfl)
      have hstart : ∃ (p0 : VerifierProgram Bool) (h0 : List Ev) (σs0 : List Snap),
          AReach (S.P I.x) [] [] h0 σs0 ∧ (S.P I.x).after h0 = some p0 ∧
          AlignMchg S (L.take j) I.caps I.jcs h0 ∧
          msgOffsetSinceSample (S.atS I.x).rw (S.atS I.x).capBytes h0 0 0 = 0 ∧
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
            by rw [msgOffsetSinceSample_append, hOffI]; rfl,
            hsteps⟩
        | _ =>
          rw [hIp] at hb
          exact ⟨I.p, I.h, I.σs, ih.hA, ih.hP, hAl_j, hOffI, by simpa [hIp] using hb⟩
      obtain ⟨p0, h0, σs0, h0A, h0P, h0Al, h0Off, hsteps⟩ := hstart
      obtain ⟨hmA, hmP, hmAl, hmC, hmJ, hmEnd⟩ :=
        mchgMoveSteps_inv hProg (by omega) hvx hmx hsteps h0A h0P h0Al hCaps_j hJcs_j
      rw [ite_eq_right hmsg] at hmA
      obtain ⟨_, _, hmTrail⟩ := hmEnd hmsg
      have hSnap : SnapOK h' (logSnap S (L.take j) caps' jcs') :=
        snapOK_logSnap S hfb_j h28_j hM_j hmAl hmC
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
              MchgMoveSteps S (L.take j) j I.x a b →
              (∃ σs, AReach (S.P I.x) [] [] a.2.1 σs) →
              (S.P I.x).after a.2.1 = some a.1 →
              (∃ k_e, b.1 = .sample k_e) → b.2.2.2.2 = [] →
              a.2.2.2.1.length = a.2.2.1.length →
              ∀ d, msgOffsetSinceSample (S.atS I.x).rw (S.atS I.x).capBytes a.2.1 0 0 = d →
              a.2.2.1 <+: b.2.2.1 ∧ a.2.2.2.1 <+: b.2.2.2.1 ∧
              b.2.2.2.1.length = b.2.2.1.length ∧
              ∀ idx', a.2.2.1.length ≤ idx' → idx' < b.2.2.1.length →
                b.2.2.2.1.getD idx' L.length = j ∧
                ∀ ci', b.2.2.1[idx']? = some ci' → ∀ v ∈ ci'.cap, InMsgAt d v a.2.2.2.2 := by
            intro a b hst
            induction hst using Relation.ReflTransGen.head_induction_on with
            | refl => intro _ _ _ _ hl _ _; exact ⟨List.prefix_refl _, List.prefix_refl _, hl, fun _ h1 h2 => by omega⟩
            | @head a_st mid hst1 hrest ih1 =>
              intro ⟨σs, hAa⟩ hPa hbS hbNil hl d hd
              cases hst1 with
              | @read k h caps jcs msg' hlen =>
                have hA' : ∃ σs', AReach (S.P I.x) [] [] (h ++ [.read (S.decE (msg'.take ((S.atS I.x).rw (nReads h))))]) σs' :=
                  ⟨[], hAa.read _ hPa⟩
                have hP' : (S.P I.x).after (h ++ [.read (S.decE (msg'.take ((S.atS I.x).rw (nReads h))))]) =
                    some (k (S.decE (msg'.take ((S.atS I.x).rw (nReads h))))) := by
                  rw [after_snoc hPa]; simp [VerifierProgram.after]
                have hd' : msgOffsetSinceSample (S.atS I.x).rw (S.atS I.x).capBytes
                    (h ++ [.read (S.decE (msg'.take ((S.atS I.x).rw (nReads h))))]) 0 0 =
                    d + (S.atS I.x).rw (nReads h) := by
                  rw [msgOffsetSinceSample_append, hd, Nat.zero_add]; rfl
                obtain ⟨p1, p2, hl', hall⟩ := ih1 hA' hP' hbS hbNil hl _ hd'
                refine ⟨p1, p2, hl', fun idx' hge hlt => ?_⟩
                obtain ⟨hj', hmsg'⟩ := hall idx' hge hlt
                refine ⟨hj', fun ci' hci' v hv => inMsgAt_drop hlen (hmsg' ci' hci' v hv)⟩
              | @commit ht w k h caps jcs msg' hlen =>
                dsimp only at hl hAa hPa
                have hA' : ∃ σs', AReach (S.P I.x) [] []
                    (h ++ [.commit ht w (wordOfMchg S (L.take j) caps.length (S.capI ht w msg'))]) σs' :=
                  ⟨[], hAa.commit _ hPa (wellShaped_wordOfMchg S _ _ _)⟩
                have hP' : (S.P I.x).after (h ++ [.commit ht w (wordOfMchg S (L.take j) caps.length (S.capI ht w msg'))]) =
                    some k := by
                  rw [after_snoc hPa]; simp [VerifierProgram.after]
                obtain ⟨_, _, hlv0, _, hnext⟩ := hProg.hCommitShape I.x hvx hmx h σs ht w k hAa hPa
                have hd' : msgOffsetSinceSample (S.atS I.x).rw (S.atS I.x).capBytes
                    (h ++ [.commit ht w (wordOfMchg S (L.take j) caps.length (S.capI ht w msg'))]) 0 0 =
                    d + (S.atS I.x).capBytes ht w := by
                  rw [msgOffsetSinceSample_append, hd]; rfl
                obtain ⟨p1, p2, hl', hall⟩ := ih1 hA' hP' hbS hbNil (by simp [hl]) _ hd'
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
                    have htail : ((S.atS I.x).capOf ht w = 0 ∧ msg'.length = (S.atS I.x).capBytes ht w ∧ d ∈ msgHeadOffsets) ∨
                        ((S.atS I.x).capOf ht w = 0 ∧ msg'.length = 40) := by
                      rcases hnext with ⟨⟨k₂, rfl⟩, hdMem⟩ | ⟨k₁, rfl, hrw8, hnext₁⟩
                      · cases hrest using Relation.ReflTransGen.head_induction_on with
                        | refl =>
                          simp only at hbNil
                          have hle : msg'.length ≤ S.capBytes ht w := List.drop_eq_nil_iff.mp hbNil
                          exact Or.inl ⟨hlv0, by rw [atS_capBytes]; omega, hd ▸ hdMem⟩
                        | head hst2 _ => exact absurd hst2 mchgMoveStep_not_sample
                      · cases hrest using Relation.ReflTransGen.head_induction_on with
                        | refl =>
                          obtain ⟨k_e, hk_e⟩ := hbS; simp at hk_e
                        | head hst2 hrest2 =>
                          cases hst2 with
                          | read hl2 =>
                            have hnr : nReads (h ++ [.commit ht w (wordOfMchg S (L.take j) caps.length (S.capI ht w msg'))]) = nReads h :=
                              nReads_commit h ht w _
                            rw [hnr, hrw8] at hl2
                            obtain ⟨k₂, hk₂⟩ := hnext₁ _
                            rw [hk₂] at hrest2
                            cases hrest2 using Relation.ReflTransGen.head_induction_on with
                            | refl =>
                              simp only at hbNil
                              rw [hnr, hrw8, List.drop_drop] at hbNil
                              have hcb : S.capBytes ht w = 32 := by
                                rw [← atS_capBytes (x := I.x)]; unfold Scheme.capBytes; rw [hlv0]; rfl
                              rw [hcb] at hbNil hlen hl2
                              have hle : msg'.length ≤ 32 + 8 := List.drop_eq_nil_iff.mp hbNil
                              simp only [List.length_drop] at hl2
                              exact Or.inr ⟨hlv0, by omega⟩
                            | head hst3 _ => exact absurd hst3 mchgMoveStep_not_sample
                    have hci_atS : (S.atS I.x).capI ht w msg' = S.capI ht w msg' := rfl
                    exact (S.atS I.x).capI_inMsgAt_tail htail v (hci_atS.symm ▸ hv)
                · obtain ⟨hj', hmsg'⟩ := hall idx' (by dsimp only; simp only [List.length_append, List.length_singleton]; omega) hlt
                  refine ⟨hj', fun ci' hci' v hv => inMsgAt_drop (by rw [atS_capBytes]; exact hlen) (hmsg' ci' hci' v hv)⟩
          have h := hgen _ _ hsteps (by rw [← hs1]; exact ⟨σs0, h0A⟩) (by rw [← hs1]; exact h0P)
            (by rw [← hs2]; exact ⟨k', rfl⟩) (by rw [← hs2]) (by rw [← hs1]; exact hjlen0) 0 (by rw [← hs1]; exact h0Off)
          rw [← hs1, ← hs2] at h
          exact ⟨h.1, h.2.1, fun idx' hge hlt =>
            let ⟨hj', hmsg'⟩ := h.2.2.2 idx' hge hlt
            ⟨hj', fun ci' hci' v hv => (inMsgAt_zero v msg).mp (hmsg' ci' hci' v hv)⟩⟩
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

open Classical in
/-- Every multi-opening accepted by `openAllBip S .mchg` at an `IsNodeMchg` node satisfies `AnsOK I.h I.σs`. -/
theorem openAllMchg_ansOK {S : Scheme} {modeX : S.Stmt → BipMode}
    (hNoFS : NoMerkleFS S modeX) (hProg : MchgProgOK S modeX)
    {L : Log} (hfb : ¬ FullBad L) (h28 : ¬ BadTop28 L) (hret : ¬ BadRetro S modeX L)
    {j : ℕ} {I : MchgNI S} (hN : IsNodeMchg S modeX L j I) (hInv : MchgNodeInv S modeX L j I)
    {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram Bool} (hIp : I.p = .query i ps k)
    {ci : CapI} (hci : I.caps[i]? = some ci) {body rest : Bytes} {rows : List (List K)}
    (hopen : (openAllBip S .mchg i ci ps body).runLog L = some (some (rows, rest))) :
    AnsOK I.h I.σs i ps rows := by
  obtain ⟨hvx, hmx⟩ := isNodeMchg_mode hN
  have hP : (S.P I.x).after I.h = some (.query i ps k) := hIp ▸ hInv.hP
  obtain ⟨hi3, hi_com, hps_len, hcs_len, hpow0, hpos_eq⟩ :=
    hProg.hQueryShape I.x hvx hmx I.h I.σs i ps k hInv.hA hP
  obtain ⟨hht, hlv, hlb, hjle, hrb⟩ := hInv.hCaps.2.2 i ci hci
  obtain ⟨c_gjs, c_sig, c_last, c_each, c_step⟩ := hInv.hChain
  have hchal := hProg.hchal
  have hW_com : (commits I.h)[i]? = some (ci.ht, ci.wd, wordOfMchg S (L.take (I.jcs.getD i L.length)) i ci) := by
    rw [hInv.hAl, List.getElem?_map, List.getElem?_zipIdx, hci]; simp
  -- Show every draw `k_idx ≤ mchgDrawKq i` (`< I.gjs.length`) is either `powOK6T` (`k_idx = 0`) or `isPowCont` (`k_idx ≥ 1`)
  have hpow_chain : ∀ (k_idx : ℕ) (hk : k_idx < I.gjs.length), k_idx ≤ mchgDrawKq i →
      ∀ qk ak, L[I.gjs[k_idx]]? = some (qk, ak) →
        if k_idx = 0 then powOK6T (queryT.getD i 0) ak = true
        else isPowChainStep i (L.take I.gjs[k_idx]) k_idx qk := by
    intro k_idx
    induction k_idx with
    | zero =>
      intro hk _ q0 a0 hL0
      simp only [↓reduceIte]
      obtain ⟨_, _, ⟨q0', a0', hL0', hch0⟩, _, _⟩ := c_each 0 hk
      rw [hL0] at hL0'; simp only [Option.some.injEq, Prod.mk.injEq] at hL0'
      obtain ⟨_, rfl⟩ := hL0'
      rw [powOK6T_iff, ← hchal, hch0]
      exact hpow0
    | succ m ih =>
      intro hk hm_le q1 a1 hL1
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hm_lt : m < I.gjs.length := by omega
      obtain ⟨hlt_gj, q0, a0, q1', a1', hL0, hL1', hq1⟩ := c_step m hk
      rw [hL1] at hL1'; simp only [Option.some.injEq, Prod.mk.injEq] at hL1'
      obtain ⟨rfl, _⟩ := hL1'
      have hgj0_lt : I.gjs[m] < L.length := (List.getElem?_eq_some_iff.mp hL0).1
      have he0_in_take : (q0, a0) ∈ L.take I.gjs[m + 1] := by
        have ht1 : I.gjs[m] < (L.take I.gjs[m + 1]).length := by rw [List.length_take]; omega
        have hget : (L.take I.gjs[m + 1])[I.gjs[m]]'ht1 = (q0, a0) := by
          rw [List.getElem_take]
          exact (List.getElem?_eq_some_iff.mp hL0).2
        rw [← hget]; exact List.getElem_mem ht1
      have hprev := ih hm_lt (by omega) q0 a0 hL0
      cases m with
      | zero =>
        simp only [↓reduceIte] at hprev
        exact ⟨(q0, a0), he0_in_take, hprev, hq1⟩
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hprev
        have hprev_mono : isPowChainStep i (L.take I.gjs[m' + 2]) (m' + 1) q0 :=
          isPowChainStep_mono (fun e he => by
            have htk : L.take I.gjs[m' + 1] = (L.take I.gjs[m' + 2]).take I.gjs[m' + 1] := by
              rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt_gj)]
            rw [htk] at he; exact List.mem_of_mem_take he) hprev
        exact ⟨(q0, a0), he0_in_take, hprev_mono, hq1⟩
  -- Extract per-index `openOneBip` witness from `openAllBip`
  have hopen_elem : ∀ (ps' : List ℕ) (b' r' : Bytes) (rs' : List (List K)),
      (openAllBip S .mchg i ci ps' b').runLog L = some (some (rs', r')) →
      rs'.length = ps'.length ∧
      ∀ (r : ℕ) (hr : r < ps'.length),
        ∃ b1 r1, (openOneBip S .mchg i ci ps'[r] b1).runLog L = some (some (rs'.getD r [], r1)) := by
    intro ps'
    induction ps' with
    | nil =>
      intro b' r' rs' ho
      simp only [openAllBip, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, _⟩ := ho
      exact ⟨rfl, fun _ hr => by simp at hr⟩
    | cons p0 ps_t ih =>
      intro b' r' rs' ho
      simp only [openAllBip] at ho
      rw [OProgFacts.runLog_bind] at ho
      cases h1 : (openOneBip S .mchg i ci p0 b').runLog L with
      | none => rw [h1] at ho; simp at ho
      | some o1 =>
        rw [h1, Option.bind_some] at ho
        rcases o1 with _ | ⟨row0, b1⟩
        · simp [OProg.runLog] at ho
        · simp only at ho
          rw [OProgFacts.runLog_bind] at ho
          cases h2 : (openAllBip S .mchg i ci ps_t b1).runLog L with
          | none => rw [h2] at ho; simp at ho
          | some o2 =>
            rw [h2, Option.bind_some] at ho
            rcases o2 with _ | ⟨rs_t, b2⟩
            · simp [OProg.runLog] at ho
            · simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at ho
              obtain ⟨rfl, _⟩ := ho
              obtain ⟨hlen_t, helem_t⟩ := ih b1 b2 rs_t h2
              refine ⟨by simp [hlen_t], fun r hr => ?_⟩
              cases r with
              | zero => exact ⟨b', b1, h1⟩
              | succ r' =>
                simp only [List.getElem_cons_succ, List.getD_cons_succ]
                exact helem_t r' (by simp at hr; omega)
  obtain ⟨hrows_len, hrows_each⟩ := hopen_elem ps body rest rows hopen
  refine ⟨ci.ht, ci.wd, wordOfMchg S (L.take (I.jcs.getD i L.length)) i ci, hW_com, hrows_len, fun r hr => ?_⟩
  have hc_pos : 0 < mchgDrawC i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
  set k_idx := r / mchgDrawC i
  have hk_le : k_idx ≤ mchgDrawKq i := by
    have : r < (mchgDrawKq i + 1) * mchgDrawC i := lt_of_lt_of_le hr hps_len
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hc_pos).mpr this)
  have hk_lt : k_idx < I.gjs.length := by omega
  set gj := I.gjs[k_idx]'hk_lt
  obtain ⟨hgj_le, hgj_jcs, ⟨qk, ak, hLgk, hchk⟩, hsig_k, ⟨Ik, hIk, hIk_caps⟩⟩ := c_each k_idx hk_lt
  rw [hsig_k]
  have hgj_ltL : gj < L.length := (List.getElem?_eq_some_iff.mp hLgk).1
  obtain ⟨b1, r1, hopen1⟩ := hrows_each r hr
  have hgj_nonMchg : ∀ e, L[gj]? = some e → mchgMeta e.1 = none := by
    intro e hLe
    obtain ⟨e', hLe', htag3⟩ := isNodeMchg_qTag3 hNoFS hIk
    rw [hLe] at hLe'; simp only [Option.some.injEq] at hLe'; subst hLe'
    cases hm : mchgMeta e.1 with
    | none => rfl
    | some m =>
      have htag1 := mchgMeta_qTag hm
      rw [htag3] at htag1; cases htag1
  have hjc_le_gj : I.jcs.getD i L.length ≤ gj :=
    hgj_jcs i (List.getElem?_eq_some_iff.mp hci).1
  intro hclean
  refine openOneMchg_canon (modeX := modeX) hfb h28 hret hi3 hht hlv hlb hjc_le_gj (by omega) hgj_nonMchg
    hrb hopen1 hclean ?_
  intro root hroot d' hd1 hd2 t et hgt htl hLt _
  -- Show `gj` is an active passing draw for `(i, d', (ps[r] % 2^ci.ht) / 2^(ci.ht - d'))` in `L.take t`
  have hdraw : drawHitsNode i d' ((ps[r] % 2 ^ ci.ht) / 2 ^ (ci.ht - d')) ak := by
    refine ⟨r % mchgDrawC i, Nat.mod_lt r hc_pos, ?_⟩
    have hpos := hpos_eq r hr
    rw [hht]
    congr 1
    rw [hpos, ← hchk, hchal]
    rfl
  have hpass : isPassingDraw i d' ((ps[r] % 2 ^ ci.ht) / 2 ^ (ci.ht - d')) (L.take t) gj := by
    unfold isPassingDraw
    rw [List.getElem?_take_of_lt hgt, hLgk]
    refine ⟨hdraw, ?_⟩
    have hp := hpow_chain k_idx hk_lt hk_le qk ak hLgk
    by_cases hk0 : k_idx = 0
    · left; simpa [hk0] using hp
    · right
      simp only [hk0, ↓reduceIte] at hp
      refine ⟨k_idx, Nat.one_le_iff_ne_zero.mpr hk0, hk_le, ?_⟩
      rwa [List.take_take, Nat.min_eq_left (by omega)]
  have hIk_t : IsNodeMchg S modeX (L.take t) gj Ik := by
    have hpre : L.take t <+: L := List.take_prefix _ _
    obtain ⟨suf, hsuf⟩ := hpre
    have hlt_t : gj < (L.take t).length := by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hgt, hgj_ltL⟩
    exact (isNodeMchg_append S modeX hlt_t Ik).mp (hsuf ▸ hIk)
  have hfb_t : ¬ FullBad (L.take t) := by
    obtain ⟨suf, hsuf⟩ := List.take_prefix t L
    exact not_fullBad_of_append (hsuf ▸ hfb)
  intro dig hdig
  unfold retroTargets
  refine Finset.mem_biUnion.mpr ⟨gj, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by rw [List.length_take]; omega), hpass⟩, ?_⟩
  have hex : ∃ I', IsNodeMchg S modeX (L.take t) gj I' := ⟨Ik, hIk_t⟩
  rw [dite_eq_left hex]
  have hch_eq : hex.choose = Ik := isNodeMchg_unique hfb_t hex.choose_spec hIk_t
  rw [hch_eq, hIk_caps, hci]
  simp only [Option.bind_some, hroot]
  rwa [List.take_take, Nat.min_eq_left (by omega)]

/-! ### Unified Potential `KCertMchg`, `μMchg`, `muMchg_step`, `final_good_mchg`, `ks_of_kcert_mchg` -/

/-- Main on-potential bad event (`BadMain`): full collisions/window hits, P17 tag-0 collisions,
top-band `28 B` MCHG hits, or truncated MCHG retroactive second-preimages. -/
def BadMain (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) : Prop :=
  FullBad L ∨ BadP17 L ∨ BadTop28 L ∨ BadRetro S modeX L

theorem not_badMain_nil (S : Scheme) (modeX : S.Stmt → BipMode) : ¬ BadMain S modeX [] := by
  rintro (h | h | h | h)
  · exact not_fullBad_nil h
  · exact not_badP17_nil h
  · exact not_badTop28_nil h
  · exact not_badRetro_nil S modeX h

theorem not_badMain_of_append {S : Scheme} {modeX : S.Stmt → BipMode} {L suf : Log}
    (h : ¬ BadMain S modeX (L ++ suf)) : ¬ BadMain S modeX L := by
  rintro (h1 | h2 | h3 | h4)
  · exact not_fullBad_of_append (fun hf => h (Or.inl hf)) h1
  · exact not_badP17_of_append (fun hp => h (Or.inr (Or.inl hp))) h2
  · exact not_badTop28_of_append (fun ht => h (Or.inr (Or.inr (Or.inl ht)))) h3
  · exact not_badRetro_of_append (fun hr => h (Or.inr (Or.inr (Or.inr hr)))) h4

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

open Classical in
/-- Unified potential for `VBip` (zeroed out on `BadOff`, `1` on `BadMain`, else P17 + MCHG + `PTop` + `sumHMchg`). -/
noncomputable def μMchg (K : KCertMchg S modeX R) (L : Log) : ℝ≥0 :=
  if BadOff L then 0
  else if BadMain S modeX L then 1
  else sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L

/-- Per-query drift ceiling of the MCHG unified potential (`≤ 2047 · 2^-139` when `εM, ε0 ≤ εIB`). -/
noncomputable def εFSMchg (K : KCertMchg S modeX R) : ℝ≥0 :=
  max (max (K.K0.ε + K.K0.εB) K.εM + (fullBadCount : ℝ≥0) / 2 ^ 256)
    (2047 * (2 : ℝ≥0)⁻¹ ^ 139)

theorem muMchg_empty (K : KCertMchg S modeX R) : μMchg modeX K [] = 0 := by
  unfold μMchg
  rw [ite_eq_right not_badOff_nil, ite_eq_right (not_badMain_nil S modeX)]
  simp [sumTP17, sumTMchg, mTop, sumHMchg_nil]

theorem muMchg_lt_one {K : KCertMchg S modeX R} {L : Log} (hoff : ¬ BadOff L) (h : μMchg modeX K L < 1) :
    ¬ BadMain S modeX L ∧ sumTP17 modeX K.K0 L < 1 ∧ sumTMchg modeX K L < 1 := by
  unfold μMchg at h
  rw [ite_eq_right hoff] at h
  by_cases hm : BadMain S modeX L
  · rw [ite_eq_left hm] at h; exact absurd h (lt_irrefl _)
  · rw [ite_eq_right hm] at h
    exact ⟨hm, lt_of_le_of_lt (le_trans (le_trans le_self_add le_self_add) le_self_add) h,
      lt_of_le_of_lt (le_trans (le_trans le_add_self le_self_add) le_self_add) h⟩

theorem not_badMchg_of_muMchg_lt_one {K : KCertMchg S modeX R} {L : Log} (hoff : ¬ BadOff L)
    (h : μMchg modeX K L < 1) : ¬ BadMchg L := by
  unfold μMchg at h
  rw [ite_eq_right hoff] at h
  by_cases hm : BadMain S modeX L
  · rw [ite_eq_left hm] at h; exact absurd h (lt_irrefl _)
  · rw [ite_eq_right hm] at h
    exact not_badMchg_of_sumHMchg_lt_one (lt_of_le_of_lt le_add_self h)

private theorem arith_mchg_tag0 :
    ((fullBadCount + 3 * logCap * trimFiberCap : ℕ) : ℝ) ≤ 2047 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
  have hle : fullBadCount + 3 * logCap * trimFiberCap ≤ 19 * logCapBound + 3 * logCapBound * trimFiberCap := by
    unfold fullBadCount
    exact Nat.add_le_add (Nat.mul_le_mul_left 19 logCap_le_bound)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 logCap_le_bound))
  calc ((fullBadCount + 3 * logCap * trimFiberCap : ℕ) : ℝ)
      ≤ ((19 * logCapBound + 3 * logCapBound * trimFiberCap : ℕ) : ℝ) := by exact_mod_cast hle
    _ ≤ 2047 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
        unfold logCapBound trimFiberCap logCapBits; push_cast; norm_num

private theorem mchg_row_retro_ok {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree) :
    mchgRetroDepthOK tree d = true := by
  have hok_all := mchg_ok
  unfold mchgOK at hok_all
  simp only [Bool.and_eq_true] at hok_all
  have hrow := List.all_eq_true.mp hok_all.2 tree (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at hrow
  have hH_eq : (levels.getD tree (0, 0, 0, 0, [])).1 + (levels.getD tree (0, 0, 0, 0, [])).2.1 = mchgTreeHt tree := by
    rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> rfl
  have hret_ok := List.all_eq_true.mp hrow.1.2 (d - 1) (List.mem_range.mpr (by rw [hH_eq]; omega))
  rwa [show d - 1 + 1 = d by omega] at hret_ok

private theorem mchg_depth1_28 {tree : ℕ} (ht : tree < 3) : mchgBytes tree 1 = mchgTopBytes := by
  rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide

private theorem mchgBytes_le28 {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree) :
    mchgBytes tree d ≤ mchgTopBytes := by
  have hall : (List.range 3).all (fun t => (List.range (mchgTreeHt t)).all fun k =>
      decide (mchgBytes t (k + 1) ≤ mchgTopBytes)) = true := by decide +kernel
  have ht' := List.all_eq_true.mp hall tree (List.mem_range.mpr ht)
  have hk := List.all_eq_true.mp ht' (d - 1) (List.mem_range.mpr (by omega))
  rw [show d - 1 + 1 = d by omega, decide_eq_true_eq] at hk
  exact hk

private theorem stepDeltaH_top_le {q : ByteArray} (htop : isTopMchg q = true) :
    mchgTopStepUnits + stepDeltaH q ≤ 2047 := by
  unfold isTopMchg at htop
  cases hm : mchgMeta q with
  | none => rw [hm] at htop; simp at htop
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    rw [hm, decide_eq_true_eq] at htop
    have hb := mchgMeta_bounds hm
    unfold stepDeltaH; rw [hm]; dsimp only
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : mchgDeltaAt tree 0 = 0 := by unfold mchgDeltaAt; dsimp only; simp
      have h1 : mchgDeltaAt tree 1 = 0 := by
        unfold mchgDeltaAt; dsimp only
        split_ifs
        · rw [mchg_depth1_28 hb.1]; unfold mchgTopBytes; split_ifs <;> rfl
        · rfl
      rw [Nat.zero_add, h0, h1]
      unfold mchgTopStepUnits Lvm6.Params17BS.fullBadUnits logCapBits; decide
    · have hd1 : 1 ≤ d := by omega
      have hbw_le28 : mchgBytes tree d ≤ mchgTopBytes := mchgBytes_le28 hb.1 hd1 hb.2.1
      have hbw28 : mchgBytes tree d = mchgTopBytes := by have := hb.2.2.2.1; omega
      have hdu0 : mchgDeltaAt tree d = 0 := by
        unfold mchgDeltaAt; dsimp only
        split_ifs
        · rw [hbw28]; unfold mchgTopBytes; split_ifs <;> rfl
        · rfl
      have hret := mchg_row_retro_ok hb.1 hd1 hb.2.1
      unfold mchgRetroDepthOK at hret
      rw [hbw28] at hret
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hret
      omega

theorem arith_mchg_top28 {q : ByteArray} (htop : isTopMchg q = true) :
    (fullBadCount : ℝ) + (2 : ℝ) ^ (8 * (32 - mchgTopBytes) - 1) * ((logCap : ℝ) - 1) +
      (stepDeltaH q : ℝ) * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 ≤
      2047 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
  have h1025 : (fullBadCount : ℝ) + (2 : ℝ) ^ (8 * (32 - mchgTopBytes) - 1) * ((logCap : ℝ) - 1) ≤
      (mchgTopStepUnits : ℝ) * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
    have hlogR : (logCap : ℝ) ≤ (logCapBound : ℝ) := by exact_mod_cast logCap_le_bound
    have hfbR : (fullBadCount : ℝ) ≤ 19 * (logCapBound : ℝ) := by
      unfold fullBadCount; push_cast; linarith
    have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (8 * (32 - mchgTopBytes) - 1) := by positivity
    calc (fullBadCount : ℝ) + (2 : ℝ) ^ (8 * (32 - mchgTopBytes) - 1) * ((logCap : ℝ) - 1)
        ≤ 19 * (logCapBound : ℝ) + (2 : ℝ) ^ (8 * (32 - mchgTopBytes) - 1) * ((logCapBound : ℝ) - 1) := by
          nlinarith
      _ ≤ (mchgTopStepUnits : ℝ) * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
          unfold logCapBound mchgTopBytes mchgTopStepUnits Lvm6.Params17BS.fullBadUnits logCapBits
          push_cast; norm_num
  have hsd : (mchgTopStepUnits : ℝ) + (stepDeltaH q : ℝ) ≤ 2047 := by
    exact_mod_cast stepDeltaH_top_le htop
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by positivity
  nlinarith

theorem arith_mchg_retro {tree d bw : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree)
    (hbw : bw = mchgBytes tree d) (hlt28 : bw < mchgTopBytes) :
    ((fullBadCount + mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw)) : ℕ) : ℝ) +
      ((mchgDeltaAt tree d + mchgDeltaAt tree (d + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 ≤
      2047 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
  have hret_ok := mchg_row_retro_ok ht hd1 hd2
  unfold mchgRetroDepthOK at hret_ok
  rw [← hbw] at hret_ok
  dsimp only at hret_ok
  have hne28 : (bw == mchgTopBytes) = false := beq_false_of_ne (by omega)
  simp only [hne28, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hret_ok
  obtain ⟨hdu_le, hret_le⟩ := hret_ok
  set du := mchgDeltaAt tree d
  set duNext := mchgDeltaAt tree (d + 1)
  have hbw_le : bw ≤ 32 := by have := (mchgBytes_range ht hd2).2; omega
  have hmul : 2 ^ 139 * (mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw))) ≤
      (epsIBNum - du - duNext) * 2 ^ 256 := by
    calc 2 ^ 139 * (mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw)))
        = (2 ^ 139 * mchgRMax tree d * mchgLMax tree d) * 2 ^ (8 * (32 - bw)) := by ring
      _ ≤ ((epsIBNum - du - duNext) * 2 ^ (8 * bw)) * 2 ^ (8 * (32 - bw)) := Nat.mul_le_mul_right _ hret_le
      _ = (epsIBNum - du - duNext) * 2 ^ (8 * bw + 8 * (32 - bw)) := by rw [mul_assoc, ← pow_add]
      _ = (epsIBNum - du - duNext) * 2 ^ 256 := by congr 2; omega
  have hfb_le : 2 ^ 139 * fullBadCount ≤ Lvm6.Params17BS.fullBadUnits * 2 ^ 256 := by
    calc 2 ^ 139 * fullBadCount
        ≤ 2 ^ 139 * (19 * logCapBound) := Nat.mul_le_mul_left _ (by unfold fullBadCount; exact Nat.mul_le_mul_left 19 logCap_le_bound)
      _ ≤ Lvm6.Params17BS.fullBadUnits * 2 ^ 256 := by
          unfold logCapBound Lvm6.Params17BS.fullBadUnits logCapBits; norm_num
  have hsum2047 : Lvm6.Params17BS.fullBadUnits + epsIBNum = 2047 := by
    unfold epsIBNum Lvm6.Params17BS.fullBadUnits logCapBits; decide
  have htot : 2 ^ 139 * (fullBadCount + mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw))) +
      (du + duNext) * 2 ^ 256 ≤ 2047 * 2 ^ 256 := by
    have hsplit : (epsIBNum - du - duNext) * 2 ^ 256 + (du + duNext) * 2 ^ 256 = epsIBNum * 2 ^ 256 := by
      rw [← Nat.add_mul]; congr 1; omega
    have h1 : 2 ^ 139 * (fullBadCount + mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw))) ≤
        Lvm6.Params17BS.fullBadUnits * 2 ^ 256 + (epsIBNum - du - duNext) * 2 ^ 256 := by
      rw [Nat.mul_add]; exact Nat.add_le_add hfb_le hmul
    have h2 : Lvm6.Params17BS.fullBadUnits * 2 ^ 256 + epsIBNum * 2 ^ 256 = 2047 * 2 ^ 256 := by
      rw [← Nat.add_mul, hsum2047]
    omega
  have htotR : (2 : ℝ) ^ 139 * ((fullBadCount + mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw)) : ℕ) : ℝ) +
      ((du + duNext : ℕ) : ℝ) * (2 : ℝ) ^ 256 ≤ 2047 * (2 : ℝ) ^ 256 := by
    exact_mod_cast htot
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ 139 := by positivity
  calc ((fullBadCount + mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw)) : ℕ) : ℝ) +
        ((du + duNext : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256
      = ((2 : ℝ)⁻¹ ^ 139) * ((2 : ℝ) ^ 139 * ((fullBadCount + mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw)) : ℕ) : ℝ) +
          ((du + duNext : ℕ) : ℝ) * (2 : ℝ) ^ 256) := by
        rw [inv_pow, mul_add, ← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]; ring
    _ ≤ ((2 : ℝ)⁻¹ ^ 139) * (2047 * (2 : ℝ) ^ 256) := mul_le_mul_of_nonneg_left htotR (by positivity)
    _ = 2047 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by ring

theorem toNNReal_le_of_le_one {x : ENNReal} {y : ℝ≥0} (hx : x ≤ (y : ENNReal)) :
    x.toNNReal ≤ y :=
  (ENNReal.toNNReal_mono ENNReal.coe_ne_top hx).trans_eq (ENNReal.toNNReal_coe y)

theorem sum_toNNReal_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ENNReal)
    (hf : ∀ i ∈ s, f i ≠ ⊤) :
    ∑ i ∈ s, (f i).toNNReal = (∑ i ∈ s, f i).toNNReal :=
  (ENNReal.toNNReal_sum hf).symm

theorem top28_nnreal_aux {s1 s2 h0 p0 p1 e0 : ℝ≥0} {fb m sd : ℕ} {l31 t : ℝ}
    (hstep : (m : ℝ) * (2 : ℝ) ^ (8 * (32 - mchgTopBytes)) + (2 : ℝ) ^ 256 * (p1 : ℝ) = (2 : ℝ) ^ 256 * (p0 : ℝ) + l31)
    (harith : (fb : ℝ) + l31 + (sd : ℝ) * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 ≤ t)
    (hmax' : t ≤ (e0 : ℝ) * (2 : ℝ) ^ 256) :
    ((fb + m * 2 ^ (8 * (32 - mchgTopBytes)) : ℕ) : ℝ≥0) + (s1 + s2 + p1) * 2 ^ 256 +
      (h0 + (sd : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 ≤
      (s1 + s2 + p0 + h0 + e0) * 2 ^ 256 := by
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat,
    NNReal.coe_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linarith

theorem retro_nnreal_aux {c sd : ℕ}
    (h : (c : ℝ) + (sd : ℝ) * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 ≤ 2047 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256) :
    (c : ℝ≥0) + (sd : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 * 2 ^ 256 ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 * 2 ^ 256 := by
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat,
    NNReal.coe_natCast]
  exact h

theorem nnreal_add_mul_comm (a b p : ℝ≥0) : (a + b) * p = b * p + a * p := by
  rw [add_mul, add_comm]

theorem nnreal_retro_rearr (c s h sd p : ℝ≥0) :
    c + s * p + (h + sd) * p = (c + sd * p) + (s + h) * p := by
  rw [add_mul, add_mul]; ac_rfl

theorem nnreal_fs_rearr (fb x1 d1 x2 d2 p0 h0 m p : ℝ≥0) (hp : p ≠ 0) :
    fb + ((x1 + x2 + p0 + h0) * p + p * (d1 + d2 + m)) =
      ((x1 + d1) + (x2 + d2) + p0 + h0 + (m + fb / p)) * p := by
  have hdiv : (fb / p) * p = fb := div_mul_cancel₀ fb hp
  calc fb + ((x1 + x2 + p0 + h0) * p + p * (d1 + d2 + m))
      = (fb / p) * p + ((x1 + x2 + p0 + h0) * p + (d1 + d2 + m) * p) := by rw [hdiv, mul_comm p]
    _ = ((x1 + d1) + (x2 + d2) + p0 + h0 + (m + fb / p)) * p := by
        simp only [add_mul]; ac_rfl

/-- Reusable MCHG new-node drift bound (independent of `BadP17` / `sumTP17` for unified potentials). -/
theorem sum_newMchg_le (K : KCertMchg S modeX R) (hProg : MchgProgOK S modeX)
    {L : Log} {q : ByteArray} (hfbL : ¬ FullBad L) (h28L : ¬ BadTop28 L) (hML : ¬ BadMchg L)
    (hsmchg : sumTMchg modeX K L < 1) (hq : q ∉ L.map Prod.fst) :
    ∃ newF : Digest → ℝ≥0,
      (∀ a, ¬ FullBad (L ++ [(q, a)]) → termMchg modeX K (L ++ [(q, a)]) L.length ≤ newF a) ∧
      ∑ a : Digest, newF a ≤ 2 ^ 256 * ((∑ j ∈ Finset.range L.length, tdropMchg modeX K L q j) + K.εM) := by
  classical
  set D2 := ∑ j ∈ Finset.range L.length, tdropMchg modeX K L q j
  by_cases hsm : ∃ x, SeedQMchg S modeX L q x
  · obtain ⟨x, hx⟩ := hsm
    refine ⟨fun _ => gtermMchg modeX K (seedMchgNI S x), fun a ha => ?_, ?_⟩
    · have hN := (isNodeMchg_new S modeX (a := a) (seedMchgNI S x)).mpr (Or.inl ⟨x, hx, rfl⟩)
      rw [termMchg_of_node modeX K ha hN]
      exact contribMchg_le_gterm modeX K _ _ _
    · have h0 : gtermMchg modeX K (seedMchgNI S x) = 0 := by
        unfold gtermMchg seedMchgNI
        rw [dite_eq_left ⟨hx.1, hx.2.1⟩, (K.specM x hx.1 hx.2.1).start_V [] [] rfl]; simp
      simp [h0]
  · by_cases hcm : ∃ i I₀ msg k' h' caps' jcs', ChildQMchg S modeX L q i I₀ msg k' h' caps' jcs'
    · obtain ⟨i, I₀, msg, k', h', caps', jcs', hC⟩ := hcm
      refine ⟨fun a => gtermMchg modeX K (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a), fun a ha => ?_, ?_⟩
      · have hN := (isNodeMchg_new S modeX (a := a) (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a)).mpr
          (Or.inr ⟨i, I₀, msg, k', h', caps', jcs', hC, rfl⟩)
        rw [termMchg_of_node modeX K ha hN]
        exact contribMchg_le_gterm modeX K _ _ _
      · obtain ⟨hI₀, ⟨qi, ai, hi, hqeq⟩, _, hb⟩ := hC
        obtain ⟨hvx, hmx⟩ := isNodeMchg_mode hI₀
        have hInv₀ := nodeMchg_inv hProg hfbL h28L hML hI₀
        set AS := K.specM I₀.x hvx hmx
        set σ := logSnap S L caps' jcs'
        have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
        have hsum_step : ∀ (σs_pre : List Snap),
            AReach (S.P I₀.x) [] [] h' σs_pre →
            (S.P I₀.x).after h' = some (.sample k') →
            SnapOK h' σ →
            (∀ a : Digest, gtermMchg modeX K (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a) =
              (AS.V [] (h' ++ [.sample (S.chal a)]) (σs_pre ++ [σ])).toNNReal) →
            ∑ a : Digest, gtermMchg modeX K (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a) ≤
              2 ^ 256 * (AS.V [] h' σs_pre).toNNReal := by
          intro σs_pre hA_pre hP_pre hSnap_pre hgt_eq
          have hcs := S.chal_sum (f := fun c : E => (AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal)
          rw [Finset.sum_congr rfl (fun a _ => hgt_eq a), hcs]
          have hne_top : ∀ c ∈ (Finset.univ : Finset E), AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ]) ≠ ⊤ :=
            fun c _ => ne_top_of_le_ne_top ENNReal.one_ne_top (AS.le_one _ _ _)
          have hne_pre : AS.V [] h' σs_pre ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (AS.le_one _ _ _)
          rw [sum_toNNReal_of_le_one Finset.univ _ hne_top]
          have hsamp := AS.sample σ hA_pre hP_pre (by simpa using hSnap_pre)
          have hcardE : (Fintype.card E : ENNReal) = (2 : ENNReal) ^ 192 := by
            rw [BF64.card_ext3, Nat.cast_pow, Nat.cast_ofNat]
          have hsum_enn : ∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ]) ≤ (2 : ENNReal) ^ 192 * AS.V [] h' σs_pre := by
            have hmul := mul_le_mul_of_nonneg_left hsamp (show (0 : ENNReal) ≤ (Fintype.card E : ENNReal) from zero_le)
            rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _), one_mul, hcardE] at hmul; exact hmul
          have hsum_nn : (∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal ≤
              (2 : ℝ≥0) ^ 192 * (AS.V [] h' σs_pre).toNNReal := by
            refine toNNReal_le_of_le_one ?_
            calc ∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])
                ≤ (2 : ENNReal) ^ 192 * AS.V [] h' σs_pre := hsum_enn
              _ = (((2 : ℝ≥0) ^ 192 * (AS.V [] h' σs_pre).toNNReal : ℝ≥0) : ENNReal) := by
                  rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_toNNReal hne_pre]
          calc (2 : ℝ≥0) ^ 64 * (∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal
              ≤ (2 : ℝ≥0) ^ 64 * ((2 : ℝ≥0) ^ 192 * (AS.V [] h' σs_pre).toNNReal) :=
                mul_le_mul_of_nonneg_left hsum_nn zero_le
            _ = (2 : ℝ≥0) ^ 256 * (AS.V [] h' σs_pre).toNNReal := by
                rw [← mul_assoc, ← pow_add, show (64 : ℕ) + 192 = 256 from rfl]
        by_cases hmsg : msg = []
        · unfold MchgBridge at hb; rw [ite_eq_left hmsg] at hb
          obtain ⟨hIp, rfl, rfl, rfl⟩ := hb
          have hSnap : SnapOK I₀.h σ := snapOK_logSnap S hfbL h28L hML hInv₀.hAl hInv₀.hCaps
          have hsum1 := hsum_step I₀.σs hInv₀.hA (hIp ▸ hInv₀.hP) hSnap (fun a => by
            have hch : childMchgNI S L L.length I₀ msg k' I₀.h I₀.caps I₀.jcs a =
                ⟨I₀.x, k' (S.chal a), I₀.h ++ [.sample (S.chal a)], I₀.σs ++ [σ], I₀.gjs ++ [L.length],
                  I₀.caps, I₀.jcs⟩ := by unfold childMchgNI; simp only [hmsg, ↓reduceIte]; rfl
            rw [hch]; unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩])
          have hg_eq : (AS.V [] I₀.h I₀.σs).toNNReal = gtermMchg modeX K I₀ := by
            unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩]
          have hg_le_D2 : gtermMchg modeX K I₀ ≤ D2 := by
            have hq' : toQ (qi, ai).2.toList = q := by rw [hqeq]; simp [hmsg]
            have hcont : ContMchg I₀ := ⟨k', hIp⟩
            have ht : tdropMchg modeX K L q i = gtermMchg modeX K I₀ := by
              unfold tdropMchg
              rw [ite_eq_left ⟨I₀, hI₀, hcont, (qi, ai), hi, hq'⟩, termMchg_of_node modeX K hfbL hI₀]
              unfold contribMchg
              rw [ite_eq_right]
              rintro ⟨-, e, he, hm⟩
              rw [hi, Option.some.injEq] at he; subst he; exact hq (hq' ▸ hm)
            rw [← ht]
            exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
          refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [hg_eq]; exact hg_le_D2.trans le_self_add
        · unfold MchgBridge at hb; rw [ite_eq_right hmsg] at hb
          have hnot_cont : ¬ ContMchg I₀ := fun ⟨k0, hk0⟩ => mchgMoveSteps_not_sample_of_ne_nil (hk0 ▸ hb) hmsg rfl
          have hV0_lt : AS.V [] I₀.h I₀.σs < 1 := by
            have hle_sum : gtermMchg modeX K I₀ ≤ sumTMchg modeX K L := by
              have h1 : termMchg modeX K L i = gtermMchg modeX K I₀ := by
                rw [termMchg_of_node modeX K hfbL hI₀]; unfold contribMchg; rw [ite_eq_right (fun h => hnot_cont h.1)]
              rw [← h1]; exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
            have hlt1 : (AS.V [] I₀.h I₀.σs).toNNReal < 1 := by
              have : gtermMchg modeX K I₀ < 1 := lt_of_le_of_lt hle_sum hsmchg
              unfold gtermMchg at this; rwa [dite_eq_left ⟨hvx, hmx⟩] at this
            have hne : AS.V [] I₀.h I₀.σs ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (AS.le_one _ _ _)
            rw [← ENNReal.coe_toNNReal hne]; exact_mod_cast hlt1
          have hstart : ∃ (p0 : VerifierProgram Bool) (h0 : List Ev) (σs0 : List Snap),
              AReach (S.P I₀.x) [] [] h0 σs0 ∧ (S.P I₀.x).after h0 = some p0 ∧
              AlignMchg S L I₀.caps I₀.jcs h0 ∧ AS.D [] h0 σs0 ∧
              MchgMoveSteps S L L.length I₀.x (p0, h0, I₀.caps, I₀.jcs, msg) (.sample k', h', caps', jcs', []) := by
            cases hIp : I₀.p with
            | query i_q ps_q k_q =>
              rw [hIp] at hb; obtain ⟨hex, hsteps⟩ := hb
              set rows := Classical.choose hex
              have hans : AnsOK I₀.h I₀.σs i_q ps_q rows := (Classical.choose_spec hex).1
              have hA0 : AReach (S.P I₀.x) [] [] (I₀.h ++ [.query rows]) I₀.σs :=
                hInv₀.hA.query (hIp ▸ hInv₀.hP) (by simpa using hans)
              have hP0 : (S.P I₀.x).after (I₀.h ++ [.query rows]) = some (k_q rows) := by
                rw [after_snoc (hIp ▸ hInv₀.hP)]; simp [VerifierProgram.after]
              have hV_q : AS.V [] (I₀.h ++ [.query rows]) I₀.σs < 1 :=
                lt_of_le_of_lt (AS.query hInv₀.hA (hIp ▸ hInv₀.hP) (by simpa using hans)) hV0_lt
              have hmove : (k_q rows).IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hmsg rfl
              have hD0 : AS.D [] (I₀.h ++ [.query rows]) I₀.σs := by
                by_contra hnotD; exact absurd (AS.moveEnd hA0 hP0 hmove hnotD) (not_le.mpr hV_q)
              exact ⟨k_q rows, I₀.h ++ [.query rows], I₀.σs, hA0, hP0,
                by unfold AlignMchg; rw [commits_append, hInv₀.hAl]; simp [commits], hD0, hsteps⟩
            | _ =>
              rw [hIp] at hb
              have hsteps : MchgMoveSteps S L L.length I₀.x (I₀.p, I₀.h, I₀.caps, I₀.jcs, msg)
                  (.sample k', h', caps', jcs', []) := by simpa [hIp] using hb
              have hmove : I₀.p.IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hmsg rfl
              have hD0 : AS.D [] I₀.h I₀.σs := by
                by_contra hnotD; exact absurd (AS.moveEnd hInv₀.hA hInv₀.hP hmove hnotD) (not_le.mpr hV0_lt)
              exact ⟨I₀.p, I₀.h, I₀.σs, hInv₀.hA, hInv₀.hP, hInv₀.hAl, hD0, hsteps⟩
          obtain ⟨p0, h0, σs0, h0A, h0P, h0Al, h0D, hsteps⟩ := hstart
          have htakeL : L.take L.length = L := List.take_length
          have hsteps' : MchgMoveSteps S (L.take L.length) L.length I₀.x
              (p0, h0, I₀.caps, I₀.jcs, msg) (.sample k', h', caps', jcs', []) := by rwa [htakeL]
          have h0Al' : AlignMchg S (L.take L.length) I₀.caps I₀.jcs h0 := by rwa [htakeL]
          have hC0' : CapsMchgOK S (L.take L.length) I₀.caps I₀.jcs := by rw [htakeL]; exact hInv₀.hCaps
          have hJ0' : ∀ idx < I₀.caps.length, I₀.jcs.getD idx (L.take L.length).length ≤ L.length := by
            intro idx hidx; rw [htakeL]; exact le_trans (hInv₀.hJcsLe idx hidx) (by omega)
          obtain ⟨hmA, hmP, hmAl, hmC, _, hmEnd⟩ :=
            mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps' h0A h0P h0Al' hC0' hJ0'
          rw [ite_eq_right hmsg] at hmA
          obtain ⟨hne_h', hend_h', _⟩ := hmEnd hmsg
          have hD' : AS.D [] h' [] := by
            have h1 := mchgMoveSteps_D AS hsteps h0A h0P h0D; rwa [ite_eq_right hmsg] at h1
          have hV_le : AS.V [] h' [] ≤ (K.εM : ENNReal) := AS.bound hmA hne_h' hend_h' hD'
          have hmAlL : AlignMchg S L caps' jcs' h' := by rwa [htakeL] at hmAl
          have hmCL : CapsMchgOK S L caps' jcs' := by rwa [htakeL] at hmC
          have hSnap : SnapOK h' σ := snapOK_logSnap S hfbL h28L hML hmAlL hmCL
          have hsum1 := hsum_step [] hmA hmP hSnap (fun a => by
            have hch : childMchgNI S L L.length I₀ msg k' h' caps' jcs' a =
                ⟨I₀.x, k' (S.chal a), h' ++ [.sample (S.chal a)], [σ], [L.length], caps', jcs'⟩ := by
              unfold childMchgNI; simp only [hmsg, ↓reduceIte]; rfl
            rw [hch]; unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩]; rfl)
          refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact (toNNReal_le_of_le_one hV_le).trans le_add_self
    · refine ⟨fun _ => 0, fun a _ => ?_, by simp⟩
      rw [termMchg_of_not_node]
      rintro ⟨I, hI⟩
      rcases (isNodeMchg_new S modeX I).mp hI with ⟨x', hx', _⟩ | ⟨i', I₀', msg', k', h', caps', jcs', hC', _⟩
      · exact hsm ⟨x', hx'⟩
      · exact hcm ⟨i', I₀', msg', k', h', caps', jcs', hC'⟩

set_option maxHeartbeats 400000 in
/-- **The unified MCHG + P17 `step` law.** -/
theorem muMchg_step (K : KCertMchg S modeX R) (hNoFS : NoMerkleFS S modeX)
    (hProg : MchgProgOK S modeX) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (hμ : μMchg modeX K L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, μMchg modeX K (L ++ [(q, a)]) ≤ (μMchg modeX K L + εFSMchg modeX K) * 2 ^ 256 := by
  classical
  by_cases hoff : BadOff L
  · have hzero : ∀ a : Digest, μMchg modeX K (L ++ [(q, a)]) = 0 := fun a => by
      unfold μMchg; rw [ite_eq_left (badOff_mono hoff)]
    simp [hzero]
  obtain ⟨hbmL, hsp17, hsmchg⟩ := muMchg_lt_one modeX hoff hμ
  have hfbL : ¬ FullBad L := fun h => hbmL (Or.inl h)
  have hp17L : ¬ BadP17 L := fun h => hbmL (Or.inr (Or.inl h))
  have h28L : ¬ BadTop28 L := fun h => hbmL (Or.inr (Or.inr (Or.inl h)))
  have hretL : ¬ BadRetro S modeX L := fun h => hbmL (Or.inr (Or.inr (Or.inr h)))
  have hML : ¬ BadMchg L := not_badMchg_of_muMchg_lt_one modeX hoff hμ
  have hμL : μMchg modeX K L = sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L := by
    unfold μMchg; rw [ite_eq_right hoff, ite_eq_right hbmL]
  rw [hμL]
  set D1 := ∑ j ∈ Finset.range L.length, tdropP17 modeX K.K0 L q j
  set D2 := ∑ j ∈ Finset.range L.length, tdropMchg modeX K L q j
  have hD1 : D1 ≤ sumTP17 modeX K.K0 L := Finset.sum_le_sum fun j _ => tdropP17_le modeX K.K0 L q j
  have hD2 : D2 ≤ sumTMchg modeX K L := Finset.sum_le_sum fun j _ => tdropMchg_le modeX K L q j
  set X1 := sumTP17 modeX K.K0 L - D1
  set X2 := sumTMchg modeX K L - D2
  have hXD1 : X1 + D1 = sumTP17 modeX K.K0 L := tsub_add_cancel_of_le hD1
  have hXD2 : X2 + D2 = sumTMchg modeX K L := tsub_add_cancel_of_le hD2
  have hX1le : X1 ≤ sumTP17 modeX K.K0 L := by rw [← hXD1]; exact le_self_add
  have hX2le : X2 ≤ sumTMchg modeX K L := by rw [← hXD2]; exact le_self_add
  have hgood1 : ∀ a, ¬ BadMain S modeX (L ++ [(q, a)]) →
      sumTP17 modeX K.K0 (L ++ [(q, a)]) = X1 + termP17 modeX K.K0 (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumTP17_good modeX K.K0 (fun hf => ha (Or.inl hf)) (fun hp => ha (Or.inr (Or.inl hp))) hq
    rw [← hXD1, add_right_comm] at h1
    exact add_right_cancel h1
  have hgood2 : ∀ a, ¬ BadMain S modeX (L ++ [(q, a)]) →
      sumTMchg modeX K (L ++ [(q, a)]) = X2 + termMchg modeX K (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumTMchg_good modeX K (fun hf => ha (Or.inl hf)) hq
    rw [← hXD2, add_right_comm] at h1
    exact add_right_cancel h1
  have hcard : ∀ (P : Digest → Prop),
      (∑ a : Digest, (if P a then (1 : ℝ≥0) else 0)) = ((satisfying P).card : ℝ≥0) := by
    intro P; rw [Finset.sum_boole]; congr 1
  have hfb_card : (satisfying fun a : Digest => FullBad (L ++ [(q, a)])).card ≤ fullBadCount := by
    simpa [satisfying] using full_bad_step_frac hfbL hq hl
  have hcard_union : ∀ (P Q : Digest → Prop),
      (satisfying fun a : Digest => P a ∨ Q a).card ≤ (satisfying P).card + (satisfying Q).card := by
    intro P Q
    calc (satisfying fun a => P a ∨ Q a).card
        ≤ (satisfying P ∪ satisfying Q).card := Finset.card_le_card fun a ha => by
          rw [mem_satisfying] at ha; rcases ha with h | h
          · exact Finset.mem_union_left _ ((mem_satisfying _ a).mpr h)
          · exact Finset.mem_union_right _ ((mem_satisfying _ a).mpr h)
      _ ≤ (satisfying P).card + (satisfying Q).card := Finset.card_union_le _ _
  -- Helper for non-FS queries (`qTag q ≠ 3`): zero new P17 and zero new MCHG nodes
  have hno_nodes : qTag q ≠ 3 →
      ∀ a, ¬ BadMain S modeX (L ++ [(q, a)]) →
        termP17 modeX K.K0 (L ++ [(q, a)]) L.length = 0 ∧
        termMchg modeX K (L ++ [(q, a)]) L.length = 0 := by
    intro hne3 a ha
    obtain ⟨hns1, hnc1, hns2, hnc2⟩ := hNoFS L q hne3
    constructor
    · apply termP17_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, _⟩
      · exact hns1 ⟨x, hx⟩
      · exact hnc1 ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
    · apply termMchg_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeMchg_new S modeX I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k', h', caps', jcs', hC, _⟩
      · exact hns2 ⟨x, hx⟩
      · exact hnc2 ⟨i, I₀, msg, k', h', caps', jcs', hC⟩
  -- Case split on `qTag q` (`0, 1, 3`; `2` never occurs)
  rcases htv : qTag q with ⟨v, hv⟩
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
  · -- Case `qTag q = 0` (`P17` 228-bit Merkle)
    have ht0 : qTag q = 0 := htv
    have hne3 : qTag q ≠ 3 := by rw [ht0]; decide
    have hm_none : mchgMeta q = none := by
      cases hm : mchgMeta q with
      | none => rfl
      | some m => have := mchgMeta_qTag hm; rw [ht0] at this; cases this
    have htop_f : isTopMchg q = false := by unfold isTopMchg; rw [hm_none]
    have hmtop : ∀ a, mTop (L ++ [(q, a)]) = mTop L := fun a => by rw [mTop_snoc, htop_f]; simp
    have hH : ∀ a, sumHMchg (L ++ [(q, a)]) = sumHMchg L := sumHMchg_snoc_of_none hm_none
    have hbm_le : (satisfying fun a : Digest => BadMain S modeX (L ++ [(q, a)])).card ≤
        fullBadCount + 3 * logCap * trimFiberCap := by
      have h28_0 : (satisfying fun a : Digest => BadTop28 (L ++ [(q, a)])).card = 0 := by
        have h := card_badTop28_snoc (q := q) h28L; rw [hm_none] at h; exact Nat.eq_zero_of_le_zero h
      have hret_0 : (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card = 0 := by
        have h := card_badRetro_snoc S modeX (q := q) hfbL h28L hML hoff hretL hl; rw [hm_none] at h; exact Nat.eq_zero_of_le_zero h
      have hp17_le := card_badP17_snoc (q := q) hp17L hl
      rw [ite_eq_left ht0] at hp17_le
      have hu1 := hcard_union (fun a => FullBad (L ++ [(q, a)]))
        (fun a => BadP17 (L ++ [(q, a)]) ∨ BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)]))
      have hu2 := hcard_union (fun a => BadP17 (L ++ [(q, a)]))
        (fun a => BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)]))
      have hu3 := hcard_union (fun a => BadTop28 (L ++ [(q, a)])) (fun a => BadRetro S modeX (L ++ [(q, a)]))
      change (satisfying fun a => FullBad (L ++ [(q, a)]) ∨ BadP17 (L ++ [(q, a)]) ∨
        BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)])).card ≤ _
      omega
    have hpt : ∀ a, μMchg modeX K (L ++ [(q, a)]) ≤
        (if BadMain S modeX (L ++ [(q, a)]) then 1 else 0) +
        (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L) := by
      intro a; unfold μMchg; rw [hmtop a, hH a]
      by_cases h1 : BadOff (L ++ [(q, a)])
      · rw [ite_eq_left h1]; exact zero_le
      · rw [ite_eq_right h1]
        by_cases h2 : BadMain S modeX (L ++ [(q, a)])
        · rw [ite_eq_left h2, ite_eq_left h2]; exact le_add_of_le_of_nonneg le_rfl zero_le
        · rw [ite_eq_right h2, ite_eq_right h2, zero_add, hgood1 a h2, hgood2 a h2,
            (hno_nodes hne3 a h2).1, (hno_nodes hne3 a h2).2, add_zero, add_zero]
          exact add_le_add (add_le_add (add_le_add hX1le hX2le) le_rfl) le_rfl
    calc ∑ a : Digest, μMchg modeX K (L ++ [(q, a)])
        ≤ ∑ a : Digest, ((if BadMain S modeX (L ++ [(q, a)]) then 1 else 0) +
            (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L)) :=
          Finset.sum_le_sum fun a _ => hpt a
      _ = ((satisfying fun a => BadMain S modeX (L ++ [(q, a)])).card : ℝ≥0) +
            (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L) * 2 ^ 256 := by
          rw [Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ, fintype_card_digest,
            nsmul_eq_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ((fullBadCount + 3 * logCap * trimFiberCap : ℕ) : ℝ≥0) +
            (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L) * 2 ^ 256 :=
          add_le_add (by exact_mod_cast hbm_le) le_rfl
      _ ≤ (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L + εFSMchg modeX K) * 2 ^ 256 := by
          rw [nnreal_add_mul_comm (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L)
            (εFSMchg modeX K) (2 ^ 256)]
          refine add_le_add ?_ le_rfl
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
          rw [← NNReal.coe_le_coe]; have h0 := arith_mchg_tag0; push_cast at h0 ⊢; exact h0
  · -- Case `qTag q = 1` (`MCHG` Merkle: top-band `mchgTopBytes` vs truncated `< mchgTopBytes` vs `d = 0`/non-meta)
    have ht1 : qTag q = 1 := htv
    have hne3 : qTag q ≠ 3 := by rw [ht1]; decide
    have hne0 : qTag q ≠ 0 := by rw [ht1]; decide
    have hp17_0 : (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])).card = 0 := by
      have h := card_badP17_snoc (q := q) hp17L hl; rw [ite_eq_right hne0] at h; omega
    by_cases htop : isTopMchg q = true
    · -- Top band `mchgTopBytes/32 B`: `mTop ↦ mTop + 1`, `BadTop28 ≤ mTop * 2^(8*(32-top))`, `BadRetro = 0`, `PTop_step_real` + `sumHMchg_step`!
      have hmtop : ∀ a, mTop (L ++ [(q, a)]) = mTop L + 1 := fun a => by rw [mTop_snoc, htop]; simp
      have hm_top : ∃ isInt tree d j bw, mchgMeta q = some (isInt, tree, d, j, bw) ∧ mchgTopBytes ≤ bw := by
        unfold isTopMchg at htop
        cases hm : mchgMeta q with
        | none => rw [hm] at htop; simp at htop
        | some v =>
          rcases v with ⟨isInt, tree, d, j, bw⟩
          rw [hm] at htop; simp only [decide_eq_true_eq] at htop
          exact ⟨isInt, tree, d, j, bw, rfl, htop⟩
      obtain ⟨isInt, tree, d, j, bw, hmq, hbw28⟩ := hm_top
      have h28_le : (satisfying fun a : Digest => BadTop28 (L ++ [(q, a)])).card ≤ mTop L * 2 ^ (8 * (32 - mchgTopBytes)) := by
        have h := card_badTop28_snoc (q := q) h28L
        rw [hmq] at h
        split at h
        · split_ifs at h <;> omega
        · omega
      have hret_0 : (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card = 0 := by
        have h := card_badRetro_snoc S modeX (q := q) hfbL h28L hML hoff hretL hl
        rw [hmq] at h; dsimp only at h; rw [ite_eq_right (by omega)] at h; exact Nat.eq_zero_of_le_zero h
      have hbm_le : (satisfying fun a : Digest => BadMain S modeX (L ++ [(q, a)])).card ≤
          fullBadCount + mTop L * 2 ^ (8 * (32 - mchgTopBytes)) := by
        have hu1 := hcard_union (fun a => FullBad (L ++ [(q, a)]))
          (fun a => BadP17 (L ++ [(q, a)]) ∨ BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)]))
        have hu2 := hcard_union (fun a => BadP17 (L ++ [(q, a)]))
          (fun a => BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)]))
        have hu3 := hcard_union (fun a => BadTop28 (L ++ [(q, a)])) (fun a => BadRetro S modeX (L ++ [(q, a)]))
        change (satisfying fun a => FullBad (L ++ [(q, a)]) ∨ BadP17 (L ++ [(q, a)]) ∨
          BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)])).card ≤ _
        omega
      have hpt : ∀ a, μMchg modeX K (L ++ [(q, a)]) ≤
          (if BadMain S modeX (L ++ [(q, a)]) then 1 else 0) +
          (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L + 1)) +
          sumHMchg (L ++ [(q, a)]) := by
        intro a; unfold μMchg; rw [hmtop a]
        by_cases h1 : BadOff (L ++ [(q, a)])
        · rw [ite_eq_left h1]; exact zero_le
        · rw [ite_eq_right h1]
          by_cases h2 : BadMain S modeX (L ++ [(q, a)])
          · rw [ite_eq_left h2, ite_eq_left h2]
            exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl zero_le) zero_le
          · rw [ite_eq_right h2, ite_eq_right h2, zero_add, hgood1 a h2, hgood2 a h2,
              (hno_nodes hne3 a h2).1, (hno_nodes hne3 a h2).2, add_zero, add_zero]
            exact add_le_add (add_le_add (add_le_add hX1le hX2le) le_rfl) le_rfl
      have hmtop_lt : mTop L < logCap := lt_of_le_of_lt (mTop_le_length L) hl
      have hHstep := sumHMchg_step (q := q) hl
      have hsum : ∑ a : Digest, μMchg modeX K (L ++ [(q, a)]) ≤
          ((fullBadCount + mTop L * 2 ^ (8 * (32 - mchgTopBytes)) : ℕ) : ℝ≥0) +
          (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L + 1)) * 2 ^ 256 +
          (sumHMchg L + (stepDeltaH q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
        calc ∑ a : Digest, μMchg modeX K (L ++ [(q, a)])
            ≤ ∑ a : Digest, ((if BadMain S modeX (L ++ [(q, a)]) then 1 else 0) +
                (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L + 1)) +
                sumHMchg (L ++ [(q, a)])) :=
              Finset.sum_le_sum fun a _ => hpt a
          _ = ((satisfying fun a => BadMain S modeX (L ++ [(q, a)])).card : ℝ≥0) +
                (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L + 1)) * 2 ^ 256 +
                ∑ a : Digest, sumHMchg (L ++ [(q, a)]) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ,
                fintype_card_digest, nsmul_eq_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ _ := add_le_add (add_le_add (by exact_mod_cast hbm_le) le_rfl) hHstep
      have hstep := PTop_step_real hmtop_lt
      have harith := arith_mchg_top28 htop
      have hmax : (2047 * (2 : ℝ)⁻¹ ^ 139) ≤ (εFSMchg modeX K : ℝ) := by
        have hle := le_max_right (max (K.K0.ε + K.K0.εB) K.εM + (fullBadCount : ℝ≥0) / 2 ^ 256)
          (2047 * (2 : ℝ≥0)⁻¹ ^ 139)
        have hle' : ((2047 * (2 : ℝ≥0)⁻¹ ^ 139 : ℝ≥0) : ℝ) ≤ (εFSMchg modeX K : ℝ) :=
          NNReal.coe_le_coe.mpr hle
        simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat] using hle'
      have hmax' : 2047 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 ≤ (εFSMchg modeX K : ℝ) * (2 : ℝ) ^ 256 :=
        mul_le_mul_of_nonneg_right hmax (by positivity)
      exact hsum.trans (top28_nnreal_aux hstep harith hmax')
    · -- Non-top-band MCHG query (`isTopMchg q = false`): `mTop` unchanged, `BadTop28 = 0`, `BadRetro + sumHMchg` bounded!
      have htop_f : isTopMchg q = false := Bool.eq_false_iff.mpr htop
      have hmtop : ∀ a, mTop (L ++ [(q, a)]) = mTop L := fun a => by rw [mTop_snoc, htop_f]; simp
      have h28_0 : (satisfying fun a : Digest => BadTop28 (L ++ [(q, a)])).card = 0 := by
        have h := card_badTop28_snoc (q := q) h28L
        cases hm : mchgMeta q with
        | none => rw [hm] at h; exact Nat.eq_zero_of_le_zero h
        | some v =>
          rcases v with ⟨isInt, tree, d, j, bw⟩
          rw [hm] at h
          unfold isTopMchg at htop_f; rw [hm] at htop_f
          by_cases hbw28 : bw = mchgTopBytes
          · subst hbw28
            simp at htop_f
          · dsimp only at h
            rw [ite_eq_right (fun hc => hbw28 hc.1)] at h
            exact Nat.eq_zero_of_le_zero h
      have hbm_bound : ((satisfying fun a : Digest => BadMain S modeX (L ++ [(q, a)])).card : ℝ) +
          (stepDeltaH q : ℝ) * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 ≤
          2047 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
        have hret_c := card_badRetro_snoc S modeX (q := q) hfbL h28L hML hoff hretL hl
        have hu1 := hcard_union (fun a => FullBad (L ++ [(q, a)]))
          (fun a => BadP17 (L ++ [(q, a)]) ∨ BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)]))
        have hu2 := hcard_union (fun a => BadP17 (L ++ [(q, a)]))
          (fun a => BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)]))
        have hu3 := hcard_union (fun a => BadTop28 (L ++ [(q, a)])) (fun a => BadRetro S modeX (L ++ [(q, a)]))
        have hbm_sum : (satisfying fun a : Digest => BadMain S modeX (L ++ [(q, a)])).card ≤
            fullBadCount + (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card := by
          change (satisfying fun a => FullBad (L ++ [(q, a)]) ∨ BadP17 (L ++ [(q, a)]) ∨
            BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)])).card ≤ _
          omega
        cases hm : mchgMeta q with
        | none =>
          rw [hm] at hret_c; dsimp only at hret_c
          have hsd0 : stepDeltaH q = 0 := by unfold stepDeltaH; rw [hm]
          rw [hsd0, Nat.cast_zero, zero_mul, zero_mul, add_zero]
          have hle : (satisfying fun a : Digest => BadMain S modeX (L ++ [(q, a)])).card ≤ fullBadCount := by omega
          have hleR : ((satisfying fun a : Digest => BadMain S modeX (L ++ [(q, a)])).card : ℝ) ≤ (fullBadCount : ℝ) := by
            exact_mod_cast hle
          refine hleR.trans ?_
          have hfbR : (fullBadCount : ℝ) ≤ 19 * (logCapBound : ℝ) := by
            unfold fullBadCount; have : (logCap : ℝ) ≤ (logCapBound : ℝ) := by exact_mod_cast logCap_le_bound
            push_cast; linarith
          calc (fullBadCount : ℝ) ≤ 19 * (logCapBound : ℝ) := hfbR
            _ ≤ 2047 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
                unfold logCapBound logCapBits; push_cast; norm_num
        | some v =>
          rcases v with ⟨isInt, tree, d, j, bw⟩
          rw [hm] at hret_c; dsimp only at hret_c
          unfold isTopMchg at htop_f; rw [hm] at htop_f
          have hbw28 : bw < mchgTopBytes := by simp only [decide_eq_false_iff_not, not_le] at htop_f; exact htop_f
          have hb := mchgMeta_bounds hm
          have hd1 : 1 ≤ d := by
            by_contra hd0
            have hdeq : d = 0 := by omega
            subst hdeq
            have : bw = 32 := by rw [hb.2.2.2.1]; rfl
            have htop_le : mchgTopBytes ≤ 32 := by unfold mchgTopBytes; split_ifs <;> decide
            omega
          have hcond : 1 ≤ d ∧ bw < mchgTopBytes := ⟨hd1, hbw28⟩
          rw [ite_eq_left hcond] at hret_c
          have hle : (satisfying fun a : Digest => BadMain S modeX (L ++ [(q, a)])).card ≤
              fullBadCount + mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw)) := by omega
          have hleR : ((satisfying fun a : Digest => BadMain S modeX (L ++ [(q, a)])).card : ℝ) ≤
              ((fullBadCount + mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw)) : ℕ) : ℝ) := by
            exact_mod_cast hle
          have hsd : stepDeltaH q = mchgDeltaAt tree d + mchgDeltaAt tree (d + 1) := by
            unfold stepDeltaH; rw [hm]
          rw [hsd]
          exact (add_le_add hleR le_rfl).trans (arith_mchg_retro hb.1 hd1 hb.2.1 hb.2.2.2.1 hbw28)
      have hpt : ∀ a, μMchg modeX K (L ++ [(q, a)]) ≤
          (if BadMain S modeX (L ++ [(q, a)]) then 1 else 0) +
          (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L)) +
          sumHMchg (L ++ [(q, a)]) := by
        intro a; unfold μMchg; rw [hmtop a]
        by_cases h1 : BadOff (L ++ [(q, a)])
        · rw [ite_eq_left h1]; exact zero_le
        · rw [ite_eq_right h1]
          by_cases h2 : BadMain S modeX (L ++ [(q, a)])
          · rw [ite_eq_left h2, ite_eq_left h2]
            exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl zero_le) zero_le
          · rw [ite_eq_right h2, ite_eq_right h2, zero_add, hgood1 a h2, hgood2 a h2,
              (hno_nodes hne3 a h2).1, (hno_nodes hne3 a h2).2, add_zero, add_zero]
            exact add_le_add (add_le_add (add_le_add hX1le hX2le) le_rfl) le_rfl
      have hHstep := sumHMchg_step (q := q) hl
      calc ∑ a : Digest, μMchg modeX K (L ++ [(q, a)])
          ≤ ∑ a : Digest, ((if BadMain S modeX (L ++ [(q, a)]) then 1 else 0) +
              (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L)) +
              sumHMchg (L ++ [(q, a)])) :=
            Finset.sum_le_sum fun a _ => hpt a
        _ = ((satisfying fun a => BadMain S modeX (L ++ [(q, a)])).card : ℝ≥0) +
              (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L)) * 2 ^ 256 +
              ∑ a : Digest, sumHMchg (L ++ [(q, a)]) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ,
              fintype_card_digest, nsmul_eq_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ((satisfying fun a => BadMain S modeX (L ++ [(q, a)])).card : ℝ≥0) +
              (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L)) * 2 ^ 256 +
              (sumHMchg L + (stepDeltaH q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 :=
            add_le_add le_rfl hHstep
        _ ≤ (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L + εFSMchg modeX K) * 2 ^ 256 := by
            rw [nnreal_retro_rearr ((satisfying fun a => BadMain S modeX (L ++ [(q, a)])).card : ℝ≥0)
              (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L)) (sumHMchg L)
              ((stepDeltaH q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) (2 ^ 256),
              nnreal_add_mul_comm (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L)
                (εFSMchg modeX K) (2 ^ 256)]
            refine add_le_add ?_ le_rfl
            refine le_trans (retro_nnreal_aux hbm_bound) (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
  · -- Case `qTag q = 2`: impossible since `qTagLen` only outputs `0, 1, 3`
    exfalso; unfold qTag qTagLen at htv
    split_ifs at htv <;> simp at htv
  · -- Case `qTag q = 3` (Fiat-Shamir query): `BadP17`, `BadTop28`, `BadRetro` = 0; `mTop` and `sumHMchg` unchanged!
    have ht3 : qTag q = 3 := htv
    have hne0 : qTag q ≠ 0 := by rw [ht3]; decide
    have hm_none : mchgMeta q = none := by
      cases hm : mchgMeta q with
      | none => rfl
      | some m => have := mchgMeta_qTag hm; rw [ht3] at this; cases this
    have htop_f : isTopMchg q = false := by unfold isTopMchg; rw [hm_none]
    have hmtop : ∀ a, mTop (L ++ [(q, a)]) = mTop L := fun a => by rw [mTop_snoc, htop_f]; simp
    have hH : ∀ a, sumHMchg (L ++ [(q, a)]) = sumHMchg L := sumHMchg_snoc_of_none hm_none
    have hbm_le : (satisfying fun a : Digest => BadMain S modeX (L ++ [(q, a)])).card ≤ fullBadCount := by
      have hp17_0 : (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])).card = 0 := by
        have h := card_badP17_snoc (q := q) hp17L hl; rw [ite_eq_right hne0] at h; exact Nat.eq_zero_of_le_zero h
      have h28_0 : (satisfying fun a : Digest => BadTop28 (L ++ [(q, a)])).card = 0 := by
        have h := card_badTop28_snoc (q := q) h28L; rw [hm_none] at h; exact Nat.eq_zero_of_le_zero h
      have hret_0 : (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card = 0 := by
        have h := card_badRetro_snoc S modeX (q := q) hfbL h28L hML hoff hretL hl; rw [hm_none] at h; exact Nat.eq_zero_of_le_zero h
      have hu1 := hcard_union (fun a => FullBad (L ++ [(q, a)]))
        (fun a => BadP17 (L ++ [(q, a)]) ∨ BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)]))
      have hu2 := hcard_union (fun a => BadP17 (L ++ [(q, a)]))
        (fun a => BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)]))
      have hu3 := hcard_union (fun a => BadTop28 (L ++ [(q, a)])) (fun a => BadRetro S modeX (L ++ [(q, a)]))
      change (satisfying fun a => FullBad (L ++ [(q, a)]) ∨ BadP17 (L ++ [(q, a)]) ∨
        BadTop28 (L ++ [(q, a)]) ∨ BadRetro S modeX (L ++ [(q, a)])).card ≤ _
      omega
    -- Master bound given upper bounds `newF1, newF2` on the newly created P17 and MCHG node terms
    suffices hsuff : ∀ (newF1 newF2 : Digest → ℝ≥0),
        (∀ a, ¬ BadMain S modeX (L ++ [(q, a)]) → termP17 modeX K.K0 (L ++ [(q, a)]) L.length ≤ newF1 a) →
        (∀ a, ¬ BadMain S modeX (L ++ [(q, a)]) → termMchg modeX K (L ++ [(q, a)]) L.length ≤ newF2 a) →
        ∑ a : Digest, (newF1 a + newF2 a) ≤
          2 ^ 256 * (D1 + D2 + max (K.K0.ε + K.K0.εB) K.εM) →
        ∑ a : Digest, μMchg modeX K (L ++ [(q, a)]) ≤
          (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L + εFSMchg modeX K) * 2 ^ 256 by
      -- First prove disjointness between P17 and MCHG node creation at `L.length`
      have hdisj_seed_p17_mchg : ∀ x₁ x₂, SeedQP17 S modeX L q x₁ → SeedQMchg S modeX L q x₂ → False := by
        rintro x₁ x₂ ⟨_, hm1, r₁, a₁, h01, hq1, _⟩ ⟨_, hm2, r₂, a₂, h02, hq2, _⟩
        have hrr := idx_eq_of_fst (nodup_fst_of_not_fullBad hfbL) h01 h02 rfl
        subst hrr; rw [h01] at h02; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h02; subst h02
        have hqeq : S.seedQ a₁ x₁ = S.seedQ a₁ x₂ := hq1.symm.trans hq2
        have hx := S.enc_inj (toQ_append_inj hqeq).2
        subst hx; rw [hm1] at hm2; cases hm2
      have hdisj_seed_child_pm : ∀ x i I₀ msg k' h' caps' jcs',
          SeedQP17 S modeX L q x → ChildQMchg S modeX L q i I₀ msg k' h' caps' jcs' → False := by
        rintro x i I₀ msg k' h' caps' jcs' ⟨_, _, r, a₀, h0, hq1, _⟩ ⟨hI, ⟨qi, ai, hi, hq2⟩, _, _⟩
        have ha := (toQ_append_inj (hq1.symm.trans hq2)).1
        have hri := idx_eq_of_snd (nodup_snd_of_not_fullBad hfbL) h0 hi ha; subst hri
        obtain ⟨e, he, hsz⟩ := isNodeMchg_size hI
        rw [h0] at he; simp only [Option.some.injEq] at he; subst he
        simp only [size_toQ] at hsz; have := S.q0_short; omega
      have hdisj_seed_child_mp : ∀ x i I₀ msg k hs hb' caps,
          SeedQMchg S modeX L q x → ChildQP17 S modeX L q i I₀ msg k hs hb' caps → False := by
        rintro x i I₀ msg k hs hb' caps ⟨_, _, r, a₀, h0, hq1, _⟩ ⟨hI, ⟨qi, ai, hi, hq2⟩, _, _⟩
        have ha := (toQ_append_inj (hq1.symm.trans hq2)).1
        have hri := idx_eq_of_snd (nodup_snd_of_not_fullBad hfbL) h0 hi ha; subst hri
        obtain ⟨e, he, hsz⟩ := isNodeP17_size hI
        rw [h0] at he; simp only [Option.some.injEq] at he; subst he
        simp only [size_toQ] at hsz; have := S.q0_short; omega
      have hdisj_child : ∀ i₁ I₁ msg₁ k₁ hs hb' caps i₂ I₂ msg₂ k₂ h' caps' jcs',
          ChildQP17 S modeX L q i₁ I₁ msg₁ k₁ hs hb' caps →
          ChildQMchg S modeX L q i₂ I₂ msg₂ k₂ h' caps' jcs' → False := by
        rintro i₁ I₁ msg₁ k₁ hs hb' caps i₂ I₂ msg₂ k₂ h' caps' jcs'
          ⟨hI1, ⟨_, a₁, hi1, hq1⟩, _, _⟩ ⟨hI2, ⟨_, a₂, hi2, hq2⟩, _, _⟩
        have ha := (toQ_append_inj (hq1.symm.trans hq2)).1
        have hii := idx_eq_of_snd (nodup_snd_of_not_fullBad hfbL) hi1 hi2 ha; subst hii
        exact isNodeMchg_disjoint_p17 hfbL hI1 hI2
      -- Case 1: `SeedQP17`
      by_cases hsp : ∃ x, SeedQP17 S modeX L q x
      · obtain ⟨x, hx⟩ := hsp
        refine hsuff (fun _ => gterm K.K0 (S.seedNI x)) (fun _ => 0) (fun a ha => ?_) (fun a ha => ?_) ?_
        · have hN := (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h)))
            (S.seedNI x)).mpr (Or.inl ⟨x, hx, rfl⟩)
          rw [termP17_of_node modeX K.K0 (fun h => ha (Or.inl h)) hN]
          exact contrib_le_gterm K.K0 _ _ _
        · rw [termMchg_of_not_node]
          rintro ⟨I, hI⟩
          rcases (isNodeMchg_new S modeX I).mp hI with ⟨x', hx', _⟩ | ⟨i, I₀, msg, k', h', caps', jcs', hC, _⟩
          · exact hdisj_seed_p17_mchg x x' hx hx'
          · exact hdisj_seed_child_pm x i I₀ msg k' h' caps' jcs' hx hC
        · simp only [add_zero, Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (group_le K.K0 (x := x) VerifierProgram.Reachable.nil trivial (after_nil _)).trans ?_
          exact le_trans (le_max_left _ _) (le_add_of_nonneg_left zero_le)
      -- Case 2: `ChildQP17`
      · by_cases hcp : ∃ i I₀ msg k hs hb' caps, ChildQP17 S modeX L q i I₀ msg k hs hb' caps
        · obtain ⟨i, I₀, msg, k, hs, hb', caps, hC⟩ := hcp
          refine hsuff (fun a => gterm K.K0 (S.childNI I₀.x k hs hb' caps a)) (fun _ => 0)
            (fun a ha => ?_) (fun a ha => ?_) ?_
          · have hN := (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) _).mpr
              (Or.inr ⟨i, I₀, msg, k, hs, hb', caps, hC, rfl⟩)
            rw [termP17_of_node modeX K.K0 (fun h => ha (Or.inl h)) hN]
            exact contrib_le_gterm K.K0 _ _ _
          · rw [termMchg_of_not_node]
            rintro ⟨I, hI⟩
            rcases (isNodeMchg_new S modeX I).mp hI with ⟨x', hx', _⟩ | ⟨i', I₀', msg', k', h', caps', jcs', hC', _⟩
            · exact hdisj_seed_child_mp x' i I₀ msg k hs hb' caps hx' hC
            · exact hdisj_child i I₀ msg k hs hb' caps i' I₀' msg' k' h' caps' jcs' hC hC'
          · simp only [add_zero]
            rw [sum_child]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            obtain ⟨hI, ⟨qi, ai, hi, hqeq⟩, hcap, hst⟩ := hC
            by_cases hm : msg = []
            · subst hm
              obtain ⟨ho, hhb, -⟩ := ((S.atS _).steps_nil_iff _ _ _).mp hst
              simp only at ho hhb; subst hhb
              have hg : gterm K.K0 I₀ ≤ D1 := by
                have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
                have hq' : toQ (qi, ai).2.toList = q := by rw [hqeq]; simp
                have hcont : S.Cont I₀ := ⟨k, hs, ho⟩
                have ht : tdropP17 modeX K.K0 L q i = gterm K.K0 I₀ := by
                  unfold tdropP17
                  rw [ite_eq_left ⟨I₀, hI, hcont, (qi, ai), hi, hq'⟩, termP17_of_node modeX K.K0 hfbL hI]
                  unfold contrib
                  rw [ite_eq_right]
                  rintro ⟨-, e, he, hm⟩
                  rw [hi, Option.some.injEq] at he; subst he; exact hq (hq' ▸ hm)
                rw [← ht]
                exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
              have heq : (if (K.K0.cert I₀.x).D I₀.st.hb then escR (K.K0.cert I₀.x).D hs (.sample k) else 0) +
                  (if ¬ K.K0.B I₀.x I₀.st.hb then escR (fun h => ¬ K.K0.B I₀.x h) hs (.sample k) else 0) = gterm K.K0 I₀ := by
                unfold gterm
                rw [← escR_opens' _ ho, ← escR_opens' _ ho]
              rw [heq]
              exact le_trans hg (le_trans le_self_add le_self_add)
            · obtain ⟨-, hbd⟩ := (S.atS _).steps_inv (wellShaped_wordOfP17 S L) (nodeP17_inv hI) _ hst
              obtain ⟨pb, h1, h2, h3, h4⟩ := hbd (by
                simp only [List.length_nil]; exact List.length_pos_of_ne_nil hm)
              simp only at h1 h2 h3 h4
              rw [← escR_opens' _ h4, ← escR_opens' _ h4]
              exact (group_le K.K0 h1 h3 h2).trans (le_trans (le_max_left _ _) (le_add_of_nonneg_left zero_le))
        -- Case 3: `SeedQMchg`
        · by_cases hsm : ∃ x, SeedQMchg S modeX L q x
          · obtain ⟨x, hx⟩ := hsm
            refine hsuff (fun _ => 0) (fun _ => gtermMchg modeX K (seedMchgNI S x))
              (fun a ha => ?_) (fun a ha => ?_) ?_
            · rw [termP17_of_not_node]
              rintro ⟨I, hI⟩
              rcases (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) I).mp hI with
                ⟨x', hx', _⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, _⟩
              · exact hsp ⟨x', hx'⟩
              · exact hcp ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
            · have hN := (isNodeMchg_new S modeX (a := a) (seedMchgNI S x)).mpr (Or.inl ⟨x, hx, rfl⟩)
              rw [termMchg_of_node modeX K (fun h => ha (Or.inl h)) hN]
              exact contribMchg_le_gterm modeX K _ _ _
            · have h0 : gtermMchg modeX K (seedMchgNI S x) = 0 := by
                unfold gtermMchg seedMchgNI
                rw [dite_eq_left ⟨hx.1, hx.2.1⟩, (K.specM x hx.1 hx.2.1).start_V [] [] rfl]
                simp
              simp [h0]
          -- Case 4: `ChildQMchg`
          · by_cases hcm : ∃ i I₀ msg k' h' caps' jcs', ChildQMchg S modeX L q i I₀ msg k' h' caps' jcs'
            · obtain ⟨i, I₀, msg, k', h', caps', jcs', hC⟩ := hcm
              refine hsuff (fun _ => 0) (fun a => gtermMchg modeX K (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a))
                (fun a ha => ?_) (fun a ha => ?_) ?_
              · rw [termP17_of_not_node]
                rintro ⟨I, hI⟩
                rcases (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) I).mp hI with
                  ⟨x', hx', _⟩ | ⟨i', I₀', msg', k, hs, hb', caps, hC', _⟩
                · exact hsp ⟨x', hx'⟩
                · exact hcp ⟨i', I₀', msg', k, hs, hb', caps, hC'⟩
              · have hN := (isNodeMchg_new S modeX (a := a) (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a)).mpr
                  (Or.inr ⟨i, I₀, msg, k', h', caps', jcs', hC, rfl⟩)
                rw [termMchg_of_node modeX K (fun h => ha (Or.inl h)) hN]
                exact contribMchg_le_gterm modeX K _ _ _
              · simp only [zero_add]
                obtain ⟨hI₀, ⟨qi, ai, hi, hqeq⟩, hcap, hb⟩ := hC
                obtain ⟨hvx, hmx⟩ := isNodeMchg_mode hI₀
                have hInv₀ := nodeMchg_inv hProg hfbL h28L hML hI₀
                set AS := K.specM I₀.x hvx hmx
                set σ := logSnap S L caps' jcs'
                have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
                -- Express the sum over `a : Digest` via `S.chal_sum` and `AS.sample`
                have hsum_step : ∀ (σs_pre : List Snap),
                    AReach (S.P I₀.x) [] [] h' σs_pre →
                    (S.P I₀.x).after h' = some (.sample k') →
                    SnapOK h' σ →
                    (∀ a : Digest, gtermMchg modeX K (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a) =
                      (AS.V [] (h' ++ [.sample (S.chal a)]) (σs_pre ++ [σ])).toNNReal) →
                    ∑ a : Digest, gtermMchg modeX K (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a) ≤
                      2 ^ 256 * (AS.V [] h' σs_pre).toNNReal := by
                  intro σs_pre hA_pre hP_pre hSnap_pre hgt_eq
                  have hcs := S.chal_sum (f := fun c : E => (AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal)
                  rw [Finset.sum_congr rfl (fun a _ => hgt_eq a), hcs]
                  have hne_top : ∀ c ∈ (Finset.univ : Finset E), AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ]) ≠ ⊤ :=
                    fun c _ => ne_top_of_le_ne_top ENNReal.one_ne_top (AS.le_one _ _ _)
                  have hne_pre : AS.V [] h' σs_pre ≠ ⊤ :=
                    ne_top_of_le_ne_top ENNReal.one_ne_top (AS.le_one _ _ _)
                  rw [sum_toNNReal_of_le_one Finset.univ _ hne_top]
                  have hsamp := AS.sample σ hA_pre hP_pre (by simpa using hSnap_pre)
                  have hcardE : (Fintype.card E : ENNReal) = (2 : ENNReal) ^ 192 := by
                    rw [BF64.card_ext3, Nat.cast_pow, Nat.cast_ofNat]
                  have hsum_enn : ∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ]) ≤
                      (2 : ENNReal) ^ 192 * AS.V [] h' σs_pre := by
                    have hmul := mul_le_mul_of_nonneg_left hsamp (show (0 : ENNReal) ≤ (Fintype.card E : ENNReal) from zero_le)
                    rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
                      (ENNReal.natCast_ne_top _), one_mul, hcardE] at hmul
                    exact hmul
                  have hsum_nn : (∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal ≤
                      (2 : ℝ≥0) ^ 192 * (AS.V [] h' σs_pre).toNNReal := by
                    refine toNNReal_le_of_le_one ?_
                    calc ∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])
                        ≤ (2 : ENNReal) ^ 192 * AS.V [] h' σs_pre := hsum_enn
                      _ = (((2 : ℝ≥0) ^ 192 * (AS.V [] h' σs_pre).toNNReal : ℝ≥0) : ENNReal) := by
                          rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_toNNReal hne_pre]
                  calc (2 : ℝ≥0) ^ 64 * (∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal
                      ≤ (2 : ℝ≥0) ^ 64 * ((2 : ℝ≥0) ^ 192 * (AS.V [] h' σs_pre).toNNReal) :=
                        mul_le_mul_of_nonneg_left hsum_nn zero_le
                    _ = (2 : ℝ≥0) ^ 256 * (AS.V [] h' σs_pre).toNNReal := by
                        rw [← mul_assoc, ← pow_add, show (64 : ℕ) + 192 = 256 from rfl]
                by_cases hmsg : msg = []
                · -- Continuation (`msg = []`): paid 100% by `D2` (`tdropMchg`)!
                  unfold MchgBridge at hb; rw [ite_eq_left hmsg] at hb
                  obtain ⟨hIp, rfl, rfl, rfl⟩ := hb
                  have hSnap : SnapOK I₀.h σ := snapOK_logSnap S hfbL h28L hML hInv₀.hAl hInv₀.hCaps
                  have hsum1 := hsum_step I₀.σs hInv₀.hA (hIp ▸ hInv₀.hP) hSnap (fun a => by
                    have hch : childMchgNI S L L.length I₀ msg k' I₀.h I₀.caps I₀.jcs a =
                        ⟨I₀.x, k' (S.chal a), I₀.h ++ [.sample (S.chal a)], I₀.σs ++ [σ], I₀.gjs ++ [L.length],
                          I₀.caps, I₀.jcs⟩ := by unfold childMchgNI; simp only [hmsg, ↓reduceIte]; rfl
                    rw [hch]; unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩])
                  have hg_eq : (AS.V [] I₀.h I₀.σs).toNNReal = gtermMchg modeX K I₀ := by
                    unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩]
                  have hg_le_D2 : gtermMchg modeX K I₀ ≤ D2 := by
                    have hq' : toQ (qi, ai).2.toList = q := by rw [hqeq]; simp [hmsg]
                    have hcont : ContMchg I₀ := ⟨k', hIp⟩
                    have ht : tdropMchg modeX K L q i = gtermMchg modeX K I₀ := by
                      unfold tdropMchg
                      rw [ite_eq_left ⟨I₀, hI₀, hcont, (qi, ai), hi, hq'⟩, termMchg_of_node modeX K hfbL hI₀]
                      unfold contribMchg
                      rw [ite_eq_right]
                      rintro ⟨-, e, he, hm⟩
                      rw [hi, Option.some.injEq] at he; subst he; exact hq (hq' ▸ hm)
                    rw [← ht]
                    exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
                  refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                  rw [hg_eq]
                  exact le_trans hg_le_D2 (le_trans le_add_self le_self_add)
                · -- Fresh group (`msg ≠ []`): paid by `K.εM` via `AS.bound`!
                  unfold MchgBridge at hb; rw [ite_eq_right hmsg] at hb
                  -- First show `gtermMchg K I₀ < 1` (since `I₀.p` is not `.sample` when `msg ≠ []`!)
                  have hnot_cont : ¬ ContMchg I₀ := by
                    rintro ⟨k0, hk0⟩
                    rw [hk0] at hb
                    exact mchgMoveSteps_not_sample_of_ne_nil hb hmsg rfl
                  have hV0_lt : AS.V [] I₀.h I₀.σs < 1 := by
                    have hle_sum : gtermMchg modeX K I₀ ≤ sumTMchg modeX K L := by
                      have h1 : termMchg modeX K L i = gtermMchg modeX K I₀ := by
                        rw [termMchg_of_node modeX K hfbL hI₀]; unfold contribMchg
                        rw [ite_eq_right (fun h => hnot_cont h.1)]
                      rw [← h1]
                      exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
                    have hlt1 : (AS.V [] I₀.h I₀.σs).toNNReal < 1 := by
                      have : gtermMchg modeX K I₀ < 1 := lt_of_le_of_lt hle_sum hsmchg
                      unfold gtermMchg at this; rwa [dite_eq_left ⟨hvx, hmx⟩] at this
                    have hne : AS.V [] I₀.h I₀.σs ≠ ⊤ :=
                      ne_top_of_le_ne_top ENNReal.one_ne_top (AS.le_one _ _ _)
                    rw [← ENNReal.coe_toNNReal hne]; exact_mod_cast hlt1
                  -- Extract `(p0, h0, σs0)` with `AS.D [] h0 σs0` and `MchgMoveSteps` to `h'`
                  have hstart : ∃ (p0 : VerifierProgram Bool) (h0 : List Ev) (σs0 : List Snap),
                      AReach (S.P I₀.x) [] [] h0 σs0 ∧ (S.P I₀.x).after h0 = some p0 ∧
                      AlignMchg S L I₀.caps I₀.jcs h0 ∧ AS.D [] h0 σs0 ∧
                      MchgMoveSteps S L L.length I₀.x (p0, h0, I₀.caps, I₀.jcs, msg)
                        (.sample k', h', caps', jcs', []) := by
                    cases hIp : I₀.p with
                    | query i_q ps_q k_q =>
                      rw [hIp] at hb
                      obtain ⟨hex, hsteps⟩ := hb
                      set rows := Classical.choose hex
                      have hans : AnsOK I₀.h I₀.σs i_q ps_q rows := (Classical.choose_spec hex).1
                      have hA0 : AReach (S.P I₀.x) [] [] (I₀.h ++ [.query rows]) I₀.σs :=
                        hInv₀.hA.query (hIp ▸ hInv₀.hP) (by simpa using hans)
                      have hP0 : (S.P I₀.x).after (I₀.h ++ [.query rows]) = some (k_q rows) := by
                        rw [after_snoc (hIp ▸ hInv₀.hP)]; simp [VerifierProgram.after]
                      have hV_q : AS.V [] (I₀.h ++ [.query rows]) I₀.σs < 1 :=
                        lt_of_le_of_lt (AS.query hInv₀.hA (hIp ▸ hInv₀.hP) (by simpa using hans)) hV0_lt
                      have hmove : (k_q rows).IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hmsg rfl
                      have hD0 : AS.D [] (I₀.h ++ [.query rows]) I₀.σs := by
                        by_contra hnotD
                        exact absurd (AS.moveEnd hA0 hP0 hmove hnotD) (not_le.mpr hV_q)
                      exact ⟨k_q rows, I₀.h ++ [.query rows], I₀.σs, hA0, hP0,
                        by unfold AlignMchg; rw [commits_append, hInv₀.hAl]; simp [commits], hD0, hsteps⟩
                    | _ =>
                      rw [hIp] at hb
                      have hsteps : MchgMoveSteps S L L.length I₀.x (I₀.p, I₀.h, I₀.caps, I₀.jcs, msg)
                          (.sample k', h', caps', jcs', []) := by simpa [hIp] using hb
                      have hmove : I₀.p.IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hmsg rfl
                      have hD0 : AS.D [] I₀.h I₀.σs := by
                        by_contra hnotD
                        exact absurd (AS.moveEnd hInv₀.hA hInv₀.hP hmove hnotD) (not_le.mpr hV0_lt)
                      exact ⟨I₀.p, I₀.h, I₀.σs, hInv₀.hA, hInv₀.hP, hInv₀.hAl, hD0, hsteps⟩
                  obtain ⟨p0, h0, σs0, h0A, h0P, h0Al, h0D, hsteps⟩ := hstart
                  have htakeL : L.take L.length = L := List.take_length
                  have hsteps' : MchgMoveSteps S (L.take L.length) L.length I₀.x
                      (p0, h0, I₀.caps, I₀.jcs, msg) (.sample k', h', caps', jcs', []) := by
                    rwa [htakeL]
                  have h0Al' : AlignMchg S (L.take L.length) I₀.caps I₀.jcs h0 := by rwa [htakeL]
                  have hC0' : CapsMchgOK S (L.take L.length) I₀.caps I₀.jcs := by rw [htakeL]; exact hInv₀.hCaps
                  have hJ0' : ∀ idx < I₀.caps.length, I₀.jcs.getD idx (L.take L.length).length ≤ L.length := by
                    intro idx hidx; rw [htakeL]; exact le_trans (hInv₀.hJcsLe idx hidx) (by omega)
                  obtain ⟨hmA, hmP, hmAl, hmC, _, hmEnd⟩ :=
                    mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps' h0A h0P h0Al' hC0' hJ0'
                  rw [ite_eq_right hmsg] at hmA
                  obtain ⟨hne_h', hend_h', _⟩ := hmEnd hmsg
                  have hD' : AS.D [] h' [] := by
                    have h1 := mchgMoveSteps_D AS hsteps h0A h0P h0D
                    rwa [ite_eq_right hmsg] at h1
                  have hV_le : AS.V [] h' [] ≤ (K.εM : ENNReal) := AS.bound hmA hne_h' hend_h' hD'
                  have hmAlL : AlignMchg S L caps' jcs' h' := by rwa [htakeL] at hmAl
                  have hmCL : CapsMchgOK S L caps' jcs' := by rwa [htakeL] at hmC
                  have hSnap : SnapOK h' σ := snapOK_logSnap S hfbL h28L hML hmAlL hmCL
                  have hsum1 := hsum_step [] hmA hmP hSnap (fun a => by
                    have hch : childMchgNI S L L.length I₀ msg k' h' caps' jcs' a =
                        ⟨I₀.x, k' (S.chal a), h' ++ [.sample (S.chal a)], [σ], [L.length], caps', jcs'⟩ := by
                      unfold childMchgNI; simp only [hmsg, ↓reduceIte]; rfl
                    rw [hch]; unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩]; rfl)
                  refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                  exact (toNNReal_le_of_le_one hV_le).trans
                    (le_trans (le_max_right _ _) (le_add_of_nonneg_left zero_le))
            -- Case 5: neither P17 nor MCHG node created
            · refine hsuff (fun _ => 0) (fun _ => 0) (fun a ha => ?_) (fun a ha => ?_) (by simp)
              · rw [termP17_of_not_node]
                rintro ⟨I, hI⟩
                rcases (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) I).mp hI with
                  ⟨x', hx', _⟩ | ⟨i', I₀', msg', k, hs, hb', caps, hC', _⟩
                · exact hsp ⟨x', hx'⟩
                · exact hcp ⟨i', I₀', msg', k, hs, hb', caps, hC'⟩
              · rw [termMchg_of_not_node]
                rintro ⟨I, hI⟩
                rcases (isNodeMchg_new S modeX I).mp hI with
                  ⟨x', hx', _⟩ | ⟨i', I₀', msg', k', h', caps', jcs', hC', _⟩
                · exact hsm ⟨x', hx'⟩
                · exact hcm ⟨i', I₀', msg', k', h', caps', jcs', hC'⟩
    -- Prove `hsuff`
    intro newF1 newF2 h1 h2 hsum_new
    have hpt : ∀ a : Digest, μMchg modeX K (L ++ [(q, a)]) ≤
        (if BadMain S modeX (L ++ [(q, a)]) then 1 else 0) +
        (X1 + X2 + PTop (mTop L) + sumHMchg L + (newF1 a + newF2 a)) := by
      intro a; unfold μMchg; rw [hmtop a, hH a]
      by_cases h1a : BadOff (L ++ [(q, a)])
      · rw [ite_eq_left h1a]; exact zero_le
      · rw [ite_eq_right h1a]
        by_cases h2a : BadMain S modeX (L ++ [(q, a)])
        · rw [ite_eq_left h2a, ite_eq_left h2a]; exact le_add_of_le_of_nonneg le_rfl zero_le
        · rw [ite_eq_right h2a, ite_eq_right h2a, zero_add, hgood1 a h2a, hgood2 a h2a]
          have := add_le_add (h1 a h2a) (h2 a h2a)
          calc X1 + termP17 modeX K.K0 (L ++ [(q, a)]) L.length +
                (X2 + termMchg modeX K (L ++ [(q, a)]) L.length) + PTop (mTop L) + sumHMchg L
              = X1 + X2 + PTop (mTop L) + sumHMchg L +
                (termP17 modeX K.K0 (L ++ [(q, a)]) L.length + termMchg modeX K (L ++ [(q, a)]) L.length) := by ring
            _ ≤ X1 + X2 + PTop (mTop L) + sumHMchg L + (newF1 a + newF2 a) := add_le_add le_rfl this
    calc ∑ a : Digest, μMchg modeX K (L ++ [(q, a)])
        ≤ ∑ a : Digest, ((if BadMain S modeX (L ++ [(q, a)]) then 1 else 0) +
            (X1 + X2 + PTop (mTop L) + sumHMchg L + (newF1 a + newF2 a))) := Finset.sum_le_sum fun a _ => hpt a
      _ = ((satisfying fun a => BadMain S modeX (L ++ [(q, a)])).card : ℝ≥0) +
            ((X1 + X2 + PTop (mTop L) + sumHMchg L) * 2 ^ 256 + ∑ a : Digest, (newF1 a + newF2 a)) := by
          rw [Finset.sum_add_distrib, hcard, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            fintype_card_digest, nsmul_eq_mul, mul_comm _ (2 ^ 256 : ℝ≥0), Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (fullBadCount : ℝ≥0) +
            ((X1 + X2 + PTop (mTop L) + sumHMchg L) * 2 ^ 256 + 2 ^ 256 * (D1 + D2 + max (K.K0.ε + K.K0.εB) K.εM)) :=
          add_le_add (by exact_mod_cast hbm_le) (add_le_add le_rfl hsum_new)
      _ = (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L +
            (max (K.K0.ε + K.K0.εB) K.εM + (fullBadCount : ℝ≥0) / 2 ^ 256)) * 2 ^ 256 := by
          have h256ne : (2 : ℝ≥0) ^ 256 ≠ 0 := by positivity
          rw [← hXD1, ← hXD2]
          exact nnreal_fs_rearr _ X1 D1 X2 D2 _ _ _ _ h256ne
      _ ≤ (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + sumHMchg L + εFSMchg modeX K) * 2 ^ 256 := by
          refine mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_left _ _)) zero_le

/-! ### MCHG Acceptance Replay (`trunBip_accept_mchg`), `final_good_mchg`, and `ks_of_kcert_mchg` -/

/-- Read-only move chain (independent of commit freeze index `j`). -/
inductive MchgReadSteps (S : Scheme) (x : S.Stmt) :
    (VerifierProgram Bool × List Ev × Bytes) → (VerifierProgram Bool × List Ev × Bytes) → Prop
  | refl (s) : MchgReadSteps S x s s
  | tail {s k h msg} : MchgReadSteps S x s (.read k, h, msg) →
      (S.atS x).rw (nReads h) ≤ msg.length →
      MchgReadSteps S x s
        (k (S.decE (msg.take ((S.atS x).rw (nReads h)))),
         h ++ [.read (S.decE (msg.take ((S.atS x).rw (nReads h))))],
         msg.drop ((S.atS x).rw (nReads h)))

private theorem mchgReadSteps_append_msg {S : Scheme} {x : S.Stmt} {s₁ s₂}
    (hs : MchgReadSteps S x s₁ s₂) (extra : Bytes) :
    MchgReadSteps S x (s₁.1, s₁.2.1, s₁.2.2 ++ extra) (s₂.1, s₂.2.1, s₂.2.2 ++ extra) := by
  induction hs with
  | refl => exact .refl _
  | @tail k h msg _ hlen ih =>
    have h1 := MchgReadSteps.tail ih (by simp; omega)
    rwa [List.take_append_of_le_length hlen, List.drop_append_of_le_length hlen] at h1

private theorem mchgReadSteps_to_moveSteps {S : Scheme} {x : S.Stmt} {Lc : Log} {j : ℕ}
    {caps : List CapI} {jcs : List ℕ} {s₁ s₂}
    (hs : MchgReadSteps S x s₁ s₂) :
    MchgMoveSteps S Lc j x (s₁.1, s₁.2.1, caps, jcs, s₁.2.2) (s₂.1, s₂.2.1, caps, jcs, s₂.2.2) := by
  induction hs with
  | refl => exact .refl
  | @tail k h msg _ hlen ih => exact ih.tail (MchgMoveStep.read hlen)

private theorem mchgMoveSteps_append_msg {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt} {s₁ s₂}
    (hs : MchgMoveSteps S Lc j x s₁ s₂) (extra : Bytes) :
    MchgMoveSteps S Lc j x (s₁.1, s₁.2.1, s₁.2.2.1, s₁.2.2.2.1, s₁.2.2.2.2 ++ extra)
      (s₂.1, s₂.2.1, s₂.2.2.1, s₂.2.2.2.1, s₂.2.2.2.2 ++ extra) := by
  induction hs with
  | refl => exact .refl
  | tail _ hstep ih =>
    cases hstep with
    | @read k h caps jcs msg hlen =>
      have h1 := MchgMoveStep.read (S := S) (Lc := Lc) (j := j) (x := x) (k := k) (h := h)
        (caps := caps) (jcs := jcs) (msg := msg ++ extra) (by simp; omega)
      rw [List.take_append_of_le_length hlen, List.drop_append_of_le_length hlen] at h1
      exact ih.tail h1
    | @commit ht w k h caps jcs msg hlen =>
      have h1 := MchgMoveStep.commit (S := S) (Lc := Lc) (j := j) (x := x) (ht := ht) (w := w)
        (k := k) (h := h) (caps := caps) (jcs := jcs) (msg := msg ++ extra) (by simp; omega)
      have hcap : S.capI ht w (msg ++ extra) = S.capI ht w msg := by
        unfold Scheme.capI; rw [List.take_append_of_le_length hlen]
      rw [hcap, List.drop_append_of_le_length hlen] at h1
      exact ih.tail h1

private theorem mchgMoveSteps_head_read {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {p : VerifierProgram Bool} {h : List Ev} {caps : List CapI} {jcs : List ℕ} {msg : Bytes}
    {s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x (p, h, caps, jcs, msg) s₂)
    (hne : msg ≠ []) (h0 : s₂.2.2.2.2 = [])
    (hshape : (∃ k', p = .read k') ∨ (∃ b, p = .ret b) ∨ p = .fail) :
    ∃ kr, p = .read kr ∧ (S.atS x).rw (nReads h) ≤ msg.length ∧
      MchgMoveSteps S Lc j x
        (kr (S.decE (msg.take ((S.atS x).rw (nReads h)))),
         h ++ [.read (S.decE (msg.take ((S.atS x).rw (nReads h))))],
         caps, jcs, msg.drop ((S.atS x).rw (nReads h))) s₂ := by
  generalize hs1 : (p, h, caps, jcs, msg) = s₁ at hs
  cases hs using Relation.ReflTransGen.head_induction_on with
  | refl => rw [← hs1] at h0; exact absurd h0 hne
  | head hst hrest =>
    rw [← hs1] at hst
    cases hst with
    | @read kr _ _ _ _ hlen => exact ⟨kr, rfl, hlen, hrest⟩
    | commit _ => rcases hshape with ⟨_, hc⟩ | ⟨_, hc⟩ | hc <;> cases hc

/-- Deterministic decoder of `n` sequential `.read` scalars from `msg` starting at read index `nr`. -/
private def decodeReads (S : Scheme) (x : S.Stmt) : ℕ → Bytes → ℕ → List E
  | _, _, 0 => []
  | nr, msg, n + 1 =>
      let w := (S.atS x).rw nr
      S.decE (msg.take w) :: decodeReads S x (nr + 1) (msg.drop w) n

private theorem nReads_append_read (h : List Ev) (e : E) : nReads (h ++ [.read e]) = nReads h + 1 := by
  simp [nReads, List.filter_append]

/-- Any `MchgMoveSteps` from a program that never hits `.commit` along `.read` prefixes consists purely
of `.read` steps, preserving `caps` and `jcs` and reading `decodeReads S x (nReads h) msg es.length`. -/
private theorem mchgMoveSteps_pure_reads {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {k_end : E → VerifierProgram Bool} {h_end : List Ev} {caps_end : List CapI} {jcs_end : List ℕ} :
    ∀ {p h caps jcs msg},
      MchgMoveSteps S Lc j x (p, h, caps, jcs, msg) (.sample k_end, h_end, caps_end, jcs_end, []) →
      (∀ (es : List E) ht w kc, p.after (es.map Ev.read) ≠ some (.commit ht w kc)) →
      ∃ es : List E,
        p.after (es.map Ev.read) = some (.sample k_end) ∧
        h_end = h ++ es.map Ev.read ∧
        caps_end = caps ∧ jcs_end = jcs ∧
        es = decodeReads S x (nReads h) msg es.length := by
  intro p h caps jcs msg hsteps hnoC
  generalize hs : (p, h, caps, jcs, msg) = s0 at hsteps
  induction hsteps using Relation.ReflTransGen.head_induction_on generalizing p h caps jcs msg with
  | refl =>
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
    exact ⟨[], rfl, by simp, rfl, rfl, rfl⟩
  | @head s1 s2 hst hrest ih =>
    subst hs
    cases hst with
    | @read kr _ _ _ _ _ =>
      set w := (S.atS x).rw (nReads h)
      set e0 := S.decE (msg.take w)
      have hnoC' : ∀ (es : List E) ht w' kc, (kr e0).after (es.map Ev.read) ≠ some (.commit ht w' kc) :=
        fun es ht w' kc hEq => hnoC (e0 :: es) ht w' kc (by simpa [VerifierProgram.after] using hEq)
      obtain ⟨es, ha, hh, hc, hj, hd⟩ := ih hnoC' rfl
      refine ⟨e0 :: es, by simpa [VerifierProgram.after] using ha, ?_, hc, hj, ?_⟩
      · rw [hh, List.map_cons, List.append_assoc]; rfl
      · simp only [List.length_cons, decodeReads]
        congr 1
        rwa [nReads_append_read] at hd
    | @commit ht w' kc _ _ _ _ _ =>
      exact absurd rfl (hnoC [] ht w' kc)

/-- Crucial raw-leaf binding congruence (`open-before-lam`): two `MchgMoveSteps` chains on the SAME `msg`
starting from `k_q rows₁` and `k_q rows₂` (after `.query i_q ps_q k_q`) that BOTH reach `.sample` produce
the EXACT SAME continuation `k'`, `caps'`, `jcs'`, and `SameNQ` histories! -/
private theorem mchgMoveSteps_after_query_congr {S : Scheme} {modeX : S.Stmt → BipMode}
    (hProg : MchgProgOK S modeX) {Lc : Log} {j : ℕ} {I : MchgNI S}
    (hvx : ValidStmt S I.x) (hmx : modeX I.x = .mchg)
    (hA : AReach (S.P I.x) [] [] I.h I.σs)
    {i_q : ℕ} {ps_q : List ℕ} {k_q : List (List K) → VerifierProgram Bool}
    (hP : (S.P I.x).after I.h = some (.query i_q ps_q k_q))
    {rows₁ rows₂ : List (List K)} {msg : Bytes} (_hmsg : msg ≠ [])
    {k₁ k₂ : E → VerifierProgram Bool} {h₁ h₂ : List Ev} {caps₁ caps₂ : List CapI} {jcs₁ jcs₂ : List ℕ}
    (hs1 : MchgMoveSteps S Lc j I.x (k_q rows₁, I.h ++ [.query rows₁], I.caps, I.jcs, msg)
      (.sample k₁, h₁, caps₁, jcs₁, []))
    (hs2 : MchgMoveSteps S Lc j I.x (k_q rows₂, I.h ++ [.query rows₂], I.caps, I.jcs, msg)
      (.sample k₂, h₂, caps₂, jcs₂, [])) :
    k₁ = k₂ ∧ caps₁ = caps₂ ∧ jcs₁ = jcs₂ ∧ SameNQ h₁ h₂ := by
  obtain ⟨_, hnoC, hcongr⟩ := hProg.hAfterQuery I.x hvx hmx I.h I.σs i_q ps_q k_q hA hP
  obtain ⟨es₁, ha1, hh1, rfl, rfl, hd1⟩ := mchgMoveSteps_pure_reads hs1 (hnoC rows₁)
  obtain ⟨es₂, ha2, hh2, rfl, rfl, hd2⟩ := mchgMoveSteps_pure_reads hs2 (hnoC rows₂)
  obtain ⟨hlen, hk_imp⟩ := hcongr rows₁ rows₂ es₁ es₂ k₁ k₂ ha1 ha2
  rw [nReads_query] at hd1 hd2
  have hes : es₁ = es₂ := by rw [hd1, hd2, hlen]
  refine ⟨hk_imp hes, rfl, rfl, ?_⟩
  rw [hh1, hh2, hes]
  exact ((SameNQ.refl I.h).append
    (List.Forall₂.cons (show EvSameNQ (.query rows₁) (.query rows₂) from trivial) List.Forall₂.nil)).append
    (SameNQ.refl _)

/-- Post-commit wait state during `trunBip_accept_mchg`. -/
inductive AfterCom
  | none
  | waitSample
  | waitReadSample

open Classical in
/-- Inductive replay soundness for MCHG statements: an accepting `trunBip` run produces an actual
history `hf_act` paired with a representative `hf_rep` satisfying `SameNQ hf_act hf_rep` and `KM.PostM x true hf_rep`. -/
theorem trunBip_accept_mchg (KM : KCertMchg S modeX R)
    (hNoFS : NoMerkleFS S modeX) (hProg : MchgProgOK S modeX)
    {L : Log} (hM : ¬ BadMchg L) (hfb : ¬ FullBad L) (h28 : ¬ BadTop28 L) (hret : ¬ BadRetro S modeX L)
    (hS : sumTMchg modeX KM L < 1)
    (x : S.Stmt) (hvx : ValidStmt S x) (hmx : modeX x = .mchg) :
    ∀ (p : VerifierProgram Bool) (st : Digest) (buf : Bytes) (caps : List CapI) (jcs : List ℕ)
      (body : Bytes) (h_act h_rep : List Ev) (j : ℕ) (I : MchgNI S) (hf_act : List Ev)
      (pq : Option (Σ (i_q : ℕ) (ps_q : List ℕ) (k_q : List (List LeanVM.Parameters.K) → VerifierProgram Bool), List (List LeanVM.Parameters.K)))
      (afterCom : AfterCom),
      IsNodeMchg S modeX L j I → I.x = x → (∃ e, L[j]? = some e ∧ e.2 = st) →
      (afterCom = .none → caps = I.caps ∧ jcs = I.jcs) →
      (afterCom = .waitSample → ∃ k', p = .sample k') →
      (afterCom = .waitReadSample → ∃ k₁, p = .read k₁ ∧ ∀ v, ∃ k₂, k₁ v = .sample k₂) →
      SameNQ h_act h_rep →
      (match afterCom with
        | .none =>
          match pq with
          | none => MchgReadSteps S x (I.p, I.h, buf) (p, h_rep, [])
          | some ⟨i_q, ps_q, k_q, rows_q⟩ =>
              I.p = .query i_q ps_q k_q ∧ AnsOK I.h I.σs i_q ps_q rows_q ∧
              MchgReadSteps S x (k_q rows_q, I.h ++ [.query rows_q], buf) (p, h_rep, [])
        | .waitSample =>
          let jt := sepIdx L st buf
          buf ≠ [] ∧
          match pq with
          | none => MchgMoveSteps S (L.take jt) jt x (I.p, I.h, I.caps, I.jcs, buf) (p, h_rep, caps, jcs, [])
          | some ⟨i_q, ps_q, k_q, rows_q⟩ =>
              I.p = .query i_q ps_q k_q ∧ AnsOK I.h I.σs i_q ps_q rows_q ∧
              MchgMoveSteps S (L.take jt) jt x (k_q rows_q, I.h ++ [.query rows_q], I.caps, I.jcs, buf)
                (p, h_rep, caps, jcs, [])
        | .waitReadSample =>
          let jt := sepIdx L st (buf ++ body.take ((S.atS x).rw (nReads h_act)))
          buf ≠ [] ∧
          match pq with
          | none => MchgMoveSteps S (L.take jt) jt x (I.p, I.h, I.caps, I.jcs, buf) (p, h_rep, caps, jcs, [])
          | some ⟨i_q, ps_q, k_q, rows_q⟩ =>
              I.p = .query i_q ps_q k_q ∧ AnsOK I.h I.σs i_q ps_q rows_q ∧
              MchgMoveSteps S (L.take jt) jt x (k_q rows_q, I.h ++ [.query rows_q], I.caps, I.jcs, buf)
                (p, h_rep, caps, jcs, [])) →
      trunBip (S.atS x) .mchg L p st buf caps body h_act = some (true, hf_act) →
      ∃ hf_rep, SameNQ hf_act hf_rep ∧ KM.PostM x true hf_rep := by
  set AS := KM.specM x hvx hmx
  have hV_lt_one : ∀ {j : ℕ} {I : MchgNI S} (hN : IsNodeMchg S modeX L j I) (hx : I.x = x),
      ¬ ContMchg I → AS.V [] I.h I.σs < 1 := by
    intro j I hN hx hnc
    obtain ⟨e, he, _⟩ := isNodeMchg_size hN
    have hjL : j < L.length := (List.getElem?_eq_some_iff.mp he).1
    have hlt : gtermMchg modeX KM I < 1 := by
      have h1 : termMchg modeX KM L j = gtermMchg modeX KM I := by
        rw [termMchg_of_node modeX KM hfb hN]; unfold contribMchg; rw [ite_eq_right (fun h => hnc h.1)]
      rw [← h1]
      exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hjL)) hS
    subst hx
    unfold gtermMchg at hlt; rw [dite_eq_left ⟨hvx, hmx⟩] at hlt
    have hne : AS.V [] I.h I.σs ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (AS.le_one _ _ _)
    rw [← ENNReal.coe_toNNReal hne]; exact_mod_cast hlt
  intro p
  induction p with
  | ret b =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hcrs hsnq hbr hrun
    cases afterCom
    · obtain ⟨rfl, rfl⟩ := hcf rfl
      simp only [trunBip, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨hb1, rfl⟩ := hrun
      have hbt : b = true := by cases b <;> simp_all
      subst hbt; subst hx
      have hInv := nodeMchg_inv hProg hfb h28 hM hN
      cases pq with
      | none =>
        have hsteps : MchgMoveSteps S L j I.x (I.p, I.h, I.caps, I.jcs, buf) (.ret true, h_rep, I.caps, I.jcs, []) :=
          mchgReadSteps_to_moveSteps hbr
        have hnc : ¬ ContMchg I := by
          rintro ⟨k, hk⟩; rw [hk] at hsteps
          by_cases hbuf : buf = []
          · subst hbuf; have heq := mchgMoveSteps_nil hsteps; simp at heq
          · exact mchgMoveSteps_not_sample_of_ne_nil hsteps hbuf rfl
        have hVlt := hV_lt_one hN rfl hnc
        by_cases hbuf : buf = []
        · subst hbuf
          have heq := mchgMoveSteps_nil hsteps
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hIp, rfl, _, _, _⟩ := heq
          have hD : AS.D [] I.h I.σs := by
            by_contra hnotD; exact absurd (AS.retEnd hInv.hA (hIp ▸ hInv.hP) hnotD) (not_le.mpr hVlt)
          exact ⟨I.h, hsnq, AS.post hInv.hA (hIp ▸ hInv.hP) hD⟩
        · have hmove : I.p.IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hbuf rfl
          have hD0 : AS.D [] I.h I.σs := by
            by_contra hnotD; exact absurd (AS.moveEnd hInv.hA hInv.hP hmove hnotD) (not_le.mpr hVlt)
          have hD1 : AS.D [] h_rep [] := by
            have := mchgMoveSteps_D AS hsteps hInv.hA hInv.hP hD0
            rwa [ite_eq_right hbuf] at this
          have hsteps_j : MchgMoveSteps S (L.take L.length) L.length I.x
              (I.p, I.h, I.caps, I.jcs, buf) (.ret true, h_rep, I.caps, I.jcs, []) :=
            mchgReadSteps_to_moveSteps hbr
          have htakeL : L.take L.length = L := List.take_length
          have hAlL : AlignMchg S (L.take L.length) I.caps I.jcs I.h := by rw [htakeL]; exact hInv.hAl
          have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
          obtain ⟨hA1, hP1, _, _, _, _⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps_j
            hInv.hA hInv.hP hAlL hCL
            (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
              obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
          rw [ite_eq_right hbuf] at hA1
          exact ⟨h_rep, hsnq, AS.post hA1 hP1 hD1⟩
      | some qinfo =>
        rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
        obtain ⟨hIp, hans, hbr_q⟩ := hbr
        have hnc : ¬ ContMchg I := by rintro ⟨_, hk⟩; rw [hIp] at hk; cases hk
        have hVlt : AS.V [] (I.h ++ [.query rows_q]) I.σs < 1 :=
          lt_of_le_of_lt (AS.query hInv.hA (hIp ▸ hInv.hP) (by simpa using hans)) (hV_lt_one hN rfl hnc)
        have hAq : AReach (S.P I.x) [] [] (I.h ++ [.query rows_q]) I.σs :=
          hInv.hA.query (hIp ▸ hInv.hP) (by simpa using hans)
        have hPq : (S.P I.x).after (I.h ++ [.query rows_q]) = some (k_q rows_q) := by
          rw [after_snoc (hIp ▸ hInv.hP)]; simp [VerifierProgram.after]
        have hsteps : MchgMoveSteps S (L.take L.length) L.length I.x
            (k_q rows_q, I.h ++ [.query rows_q], I.caps, I.jcs, buf) (.ret true, h_rep, I.caps, I.jcs, []) :=
          mchgReadSteps_to_moveSteps hbr_q
        by_cases hbuf : buf = []
        · subst hbuf
          have heq := mchgMoveSteps_nil hsteps
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hkq, rfl, _, _, _⟩ := heq
          have hD : AS.D [] (I.h ++ [.query rows_q]) I.σs := by
            by_contra hnotD; exact absurd (AS.retEnd (h₀ := []) hAq (hkq ▸ hPq) hnotD) (not_le.mpr hVlt)
          exact ⟨I.h ++ [.query rows_q], hsnq, AS.post (h₀ := []) hAq (hkq ▸ hPq) hD⟩
        · have hmove : (k_q rows_q).IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hbuf rfl
          have hD0 : AS.D [] (I.h ++ [.query rows_q]) I.σs := by
            by_contra hnotD; exact absurd (AS.moveEnd hAq hPq hmove hnotD) (not_le.mpr hVlt)
          have hD1 : AS.D [] h_rep [] := by
            have := mchgMoveSteps_D AS hsteps hAq hPq hD0
            rwa [ite_eq_right hbuf] at this
          have htakeL : L.take L.length = L := List.take_length
          have hAlq : AlignMchg S (L.take L.length) I.caps I.jcs (I.h ++ [.query rows_q]) := by
            rw [htakeL]; unfold AlignMchg; rw [commits_append, hInv.hAl]; simp [commits]
          have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
          obtain ⟨hA1, hP1, _, _, _, _⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps hAq hPq
            hAlq hCL
            (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
              obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
          rw [ite_eq_right hbuf] at hA1
          exact ⟨h_rep, hsnq, AS.post hA1 hP1 hD1⟩
    · obtain ⟨_, h⟩ := hct rfl; cases h
    · obtain ⟨_, h, _⟩ := hcrs rfl; cases h
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun; simp [trunBip] at hrun
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun; simp [trunBip] at hrun
  | read k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hcrs hsnq hbr hrun
    cases afterCom
    · obtain ⟨rfl, rfl⟩ := hcf rfl
      simp only [trunBip, atS_decE] at hrun
      by_cases hl : body.length < (S.atS x).rw (nReads h_act)
      · rw [ite_eq_left hl] at hrun; simp at hrun
      · rw [ite_eq_right hl] at hrun
        set rw_cur := (S.atS x).rw (nReads h_act)
        set chunk := body.take rw_cur
        have hchunk_len : chunk.length = rw_cur := by simp [chunk]; omega
        have hnr_eq : nReads h_rep = nReads h_act := hsnq.nReads_eq.symm
        have hdrop : chunk.drop ((S.atS x).rw (nReads h_rep)) = [] := by
          rw [hnr_eq, List.drop_eq_nil_of_le (by omega)]
        have htake : chunk.take ((S.atS x).rw (nReads h_rep)) = chunk := by
          rw [hnr_eq, List.take_of_length_le (by omega)]
        refine ih (S.decE chunk) st (buf ++ chunk) I.caps I.jcs (body.drop rw_cur)
          (h_act ++ [.read (S.decE chunk)]) (h_rep ++ [.read (S.decE chunk)]) j I hf_act pq .none
          hN hx hst (fun _ => ⟨rfl, rfl⟩) (fun h => AfterCom.noConfusion h) (fun h => AfterCom.noConfusion h)
          (hsnq.append (SameNQ.refl _)) ?_ hrun
        cases pq with
        | none =>
          have h1 := mchgReadSteps_append_msg hbr chunk
          simp only [List.nil_append] at h1
          have h2 := MchgReadSteps.tail h1 (by rw [hnr_eq]; omega)
          rwa [htake, hdrop] at h2
        | some qinfo =>
          rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
          obtain ⟨hIp, hans, hbr_q⟩ := hbr
          refine ⟨hIp, hans, ?_⟩
          have h1 := mchgReadSteps_append_msg hbr_q chunk
          simp only [List.nil_append] at h1
          have h2 := MchgReadSteps.tail h1 (by rw [hnr_eq]; omega)
          rwa [htake, hdrop] at h2
    · obtain ⟨_, h⟩ := hct rfl; cases h
    · obtain ⟨k₁, hk1, hnext⟩ := hcrs rfl
      cases hk1
      simp only [trunBip, atS_decE] at hrun
      by_cases hl : body.length < (S.atS x).rw (nReads h_act)
      · rw [ite_eq_left hl] at hrun; simp at hrun
      · rw [ite_eq_right hl] at hrun
        set rw_cur := (S.atS x).rw (nReads h_act)
        set chunk := body.take rw_cur
        have hchunk_len : chunk.length = rw_cur := by simp [chunk]; omega
        have hnr_eq : nReads h_rep = nReads h_act := hsnq.nReads_eq.symm
        have hdrop : chunk.drop ((S.atS x).rw (nReads h_rep)) = [] := by
          rw [hnr_eq, List.drop_eq_nil_of_le (by omega)]
        have htake : chunk.take ((S.atS x).rw (nReads h_rep)) = chunk := by
          rw [hnr_eq, List.take_of_length_le (by omega)]
        dsimp only at hbr
        obtain ⟨hbuf_ne, hbr_m⟩ := hbr
        have hbuf'_ne : buf ++ chunk ≠ [] := by simp [hbuf_ne]
        refine ih (S.decE chunk) st (buf ++ chunk) caps jcs (body.drop rw_cur)
          (h_act ++ [.read (S.decE chunk)]) (h_rep ++ [.read (S.decE chunk)]) j I hf_act pq .waitSample
          hN hx hst (fun h => AfterCom.noConfusion h) (fun _ => hnext (S.decE chunk))
          (fun h => AfterCom.noConfusion h) (hsnq.append (SameNQ.refl _)) ?_ hrun
        refine ⟨hbuf'_ne, ?_⟩
        cases pq with
        | none =>
          have h1 := mchgMoveSteps_append_msg hbr_m chunk
          simp only [List.nil_append] at h1
          have hstep := MchgMoveStep.read (S := S) (Lc := L.take (sepIdx L st (buf ++ chunk)))
            (j := sepIdx L st (buf ++ chunk)) (x := x) (k := k) (h := h_rep) (caps := caps) (jcs := jcs)
            (msg := chunk) (by rw [hnr_eq]; omega)
          rw [htake, hdrop] at hstep
          exact h1.tail hstep
        | some qinfo =>
          rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
          obtain ⟨hIp, hans, hbr_q⟩ := hbr_m
          refine ⟨hIp, hans, ?_⟩
          have h1 := mchgMoveSteps_append_msg hbr_q chunk
          simp only [List.nil_append] at h1
          have hstep := MchgMoveStep.read (S := S) (Lc := L.take (sepIdx L st (buf ++ chunk)))
            (j := sepIdx L st (buf ++ chunk)) (x := x) (k := k) (h := h_rep) (caps := caps) (jcs := jcs)
            (msg := chunk) (by rw [hnr_eq]; omega)
          rw [htake, hdrop] at hstep
          exact h1.tail hstep
  | sample k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hcrs hsnq hbr hrun
    simp only [trunBip, atS_chal] at hrun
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
        have hsep_eq : sepIdx L st buf = j' := sepIdx_eq_of_getElem? (nodup_fst_of_not_fullBad hfb) hgj'
        obtain ⟨e₀, he₀, hst₀⟩ := hst
        have hjj : j < j' := by
          by_contra hle
          refine not_inWins_of_not_fullBad hfb (i := j') (j := j) (by omega) hgj' he₀ ?_
          refine ⟨by rw [size_toQ, List.length_append, Vector.length_toList]; exact hcap, 0, mem_refOffsets_zero _,
            by rw [size_toQ, List.length_append, Vector.length_toList]; omega, ?_⟩
          unfold win; rw [qb_toQ, List.drop_zero, dg_toList_append]; exact hst₀
        subst hx
        cases pq with
        | none =>
          have hmove : MchgMoveSteps S (L.take j') j' I.x (I.p, I.h, I.caps, I.jcs, buf) (.sample k, h_rep, caps, jcs, []) := by
            cases afterCom
            · obtain ⟨rfl, rfl⟩ := hcf rfl; exact mchgReadSteps_to_moveSteps hbr
            · dsimp only at hbr; rw [hsep_eq] at hbr; exact hbr.2
            · obtain ⟨_, h, _⟩ := hcrs rfl; cases h
          have hbridge : MchgBridge S (L.take j') j' I buf k h_rep caps jcs := by
            unfold MchgBridge
            by_cases hbuf : buf = []
            · rw [ite_eq_left hbuf]
              subst hbuf
              have heq := mchgMoveSteps_nil hmove
              simp only [Prod.mk.injEq] at heq
              exact ⟨heq.1.symm, heq.2.1, heq.2.2.1, heq.2.2.2.1⟩
            · rw [ite_eq_right hbuf]
              have hnotQ : ∀ i_q ps_q k_q, I.p ≠ .query i_q ps_q k_q := by
                intro i_q ps_q k_q hq_eq
                rw [hq_eq] at hmove
                exact mchgMoveSteps_not_query_of_ne_nil hmove hbuf rfl
              cases hIp : I.p with
              | query i_q ps_q k_q => exact absurd hIp (hnotQ i_q ps_q k_q)
              | _ => rw [hIp] at hmove; exact hmove
          set I' := childMchgNI S (L.take j') j' I buf k h_rep caps jcs e.2
          have hN' : IsNodeMchg S modeX L j' I' :=
            IsNodeMchg.child hN hjj he₀ (by rw [hgj', ← hst₀]) hcap hbridge
          have hIp' : I'.p = k (S.chal e.2) := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIh' : I'.h = h_rep ++ [.sample (S.chal e.2)] := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIcaps' : I'.caps = caps := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIjcs' : I'.jcs = jcs := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIx' : I'.x = I.x := by unfold I' childMchgNI; split_ifs <;> rfl
          refine ih (S.chal e.2) e.2 [] caps jcs body (h_act ++ [.sample (S.chal e.2)])
            I'.h j' I' hf_act none .none hN' hIx' ⟨_, hgj', rfl⟩
            (fun _ => ⟨hIcaps'.symm, hIjcs'.symm⟩) (fun h => AfterCom.noConfusion h)
            (fun h => AfterCom.noConfusion h)
            (hIh' ▸ hsnq.append (SameNQ.refl _)) (by rw [hIp']; exact .refl _) hrun
        | some qinfo =>
          rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
          have hmove : I.p = .query i_q ps_q k_q ∧ AnsOK I.h I.σs i_q ps_q rows_q ∧
              MchgMoveSteps S (L.take j') j' I.x (k_q rows_q, I.h ++ [.query rows_q], I.caps, I.jcs, buf)
                (.sample k, h_rep, caps, jcs, []) := by
            cases afterCom
            · obtain ⟨rfl, rfl⟩ := hcf rfl; exact ⟨hbr.1, hbr.2.1, mchgReadSteps_to_moveSteps hbr.2.2⟩
            · dsimp only at hbr; rw [hsep_eq] at hbr; exact hbr.2
            · obtain ⟨_, h, _⟩ := hcrs rfl; cases h
          obtain ⟨hIp, hans, hsteps_act⟩ := hmove
          have hInv := nodeMchg_inv hProg hfb h28 hM hN
          have hbuf_ne : buf ≠ [] := by
            intro hnil; subst hnil
            have heq := mchgMoveSteps_nil hsteps_act
            simp only [Prod.mk.injEq] at heq
            rcases (hProg.hAfterQuery I.x hvx hmx I.h I.σs i_q ps_q k_q hInv.hA (hIp ▸ hInv.hP)).1 rows_q with
              ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [h] at heq <;> cases heq.1
          have hex : ∃ rows, ValidQMove S (L.take j') j' I i_q ps_q k_q buf rows :=
            ⟨rows_q, hans, k, h_rep, caps, jcs, hsteps_act⟩
          obtain ⟨_, k_can, h_can, caps_can, jcs_can, hsteps_can⟩ := Classical.choose_spec hex
          obtain ⟨rfl, rfl, rfl, hsnq_can⟩ := mchgMoveSteps_after_query_congr hProg hvx hmx hInv.hA
            (hIp ▸ hInv.hP) hbuf_ne hsteps_act hsteps_can
          have hbridge : MchgBridge S (L.take j') j' I buf k h_can caps jcs := by
            unfold MchgBridge; rw [ite_eq_right hbuf_ne, hIp]
            exact ⟨hex, hsteps_can⟩
          set I' := childMchgNI S (L.take j') j' I buf k h_can caps jcs e.2
          have hN' : IsNodeMchg S modeX L j' I' :=
            IsNodeMchg.child hN hjj he₀ (by rw [hgj', ← hst₀]) hcap hbridge
          have hIp' : I'.p = k (S.chal e.2) := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIh' : I'.h = h_can ++ [.sample (S.chal e.2)] := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIcaps' : I'.caps = caps := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIjcs' : I'.jcs = jcs := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIx' : I'.x = I.x := by unfold I' childMchgNI; split_ifs <;> rfl
          refine ih (S.chal e.2) e.2 [] caps jcs body (h_act ++ [.sample (S.chal e.2)])
            I'.h j' I' hf_act none .none hN' hIx' ⟨_, hgj', rfl⟩
            (fun _ => ⟨hIcaps'.symm, hIjcs'.symm⟩) (fun h => AfterCom.noConfusion h)
            (fun h => AfterCom.noConfusion h)
            (hIh' ▸ (hsnq.trans hsnq_can).append (SameNQ.refl _)) (by rw [hIp']; exact .refl _) hrun
    · rw [ite_eq_right hcap] at hrun; simp at hrun
  | commit ht w k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hcrs hsnq hbr hrun
    cases afterCom
    · obtain ⟨rfl, rfl⟩ := hcf rfl
      simp only [trunBip, atS_capBytes, atS_capI, atS_wordOfMchg] at hrun
      by_cases hl : body.length < S.capBytes ht w
      · simp only [hl, ↓reduceIte] at hrun; simp at hrun
      · simp only [hl, ↓reduceIte] at hrun; subst hx
        have hInv := nodeMchg_inv hProg hfb h28 hM hN
        have htakeL : L.take L.length = L := List.take_length
        have hA_P_cur : ∃ σs_cur, AReach (S.P I.x) [] [] h_rep σs_cur ∧
            (S.P I.x).after h_rep = some (.commit ht w k) := by
          cases pq with
          | none =>
            have hsteps := mchgReadSteps_to_moveSteps (Lc := L.take L.length) (j := L.length)
              (caps := I.caps) (jcs := I.jcs) hbr
            have hAlL : AlignMchg S (L.take L.length) I.caps I.jcs I.h := by rw [htakeL]; exact hInv.hAl
            have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
            obtain ⟨hA1, hP1, _, _, _, _⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps
              hInv.hA hInv.hP hAlL hCL
              (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
                obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
            exact ⟨_, hA1, hP1⟩
          | some qinfo =>
            rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
            obtain ⟨hIp, hans, hbr_q⟩ := hbr
            have hAq : AReach (S.P I.x) [] [] (I.h ++ [.query rows_q]) I.σs :=
              hInv.hA.query (hIp ▸ hInv.hP) (by simpa using hans)
            have hPq : (S.P I.x).after (I.h ++ [.query rows_q]) = some (k_q rows_q) := by
              rw [after_snoc (hIp ▸ hInv.hP)]; simp [VerifierProgram.after]
            have hAlq : AlignMchg S (L.take L.length) I.caps I.jcs (I.h ++ [.query rows_q]) := by
              rw [htakeL]; unfold AlignMchg; rw [commits_append, hInv.hAl]; simp [commits]
            have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
            have hsteps := mchgReadSteps_to_moveSteps (Lc := L.take L.length) (j := L.length)
              (caps := I.caps) (jcs := I.jcs) hbr_q
            obtain ⟨hA1, hP1, _, _, _, _⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps hAq hPq
              hAlq hCL
              (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
                obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
            exact ⟨_, hA1, hP1⟩
        obtain ⟨σs_cur, hA_cur, hP_cur⟩ := hA_P_cur
        obtain ⟨_, _, _, _, hnext⟩ := hProg.hCommitShape I.x hvx hmx h_rep σs_cur ht w k hA_cur hP_cur
        set capRaw := body.take (S.capBytes ht w)
        set ci := S.capI ht w body
        set buf' := buf ++ capRaw
        set body' := body.drop (S.capBytes ht w)
        have hbuf'_ne : buf' ≠ [] := by
          have hpos : 0 < S.capBytes ht w := by unfold Scheme.capBytes; have := Nat.two_pow_pos (S.capOf ht w); omega
          intro hnil; have := congrArg List.length hnil
          simp only [buf', capRaw, List.length_append, List.length_take, List.length_nil] at this; omega
        have hcapRaw_len : capRaw.length = S.capBytes ht w := by simp [capRaw]; omega
        have hci_eq : S.capI ht w capRaw = ci := by
          unfold ci capRaw Scheme.capI; rw [List.take_take, min_self]
        have hcap_drop : capRaw.drop (S.capBytes ht w) = [] := List.drop_eq_nil_of_le (by omega)
        rcases hnext with ⟨⟨k', hk'⟩, _⟩ | ⟨k₁, hk₁, _, hnext₁⟩
        · have hcsb : commitSepBuf (S.atS I.x) k buf' body' (nReads h_act) = buf' := by
            rw [hk']; rfl
          rw [hcsb] at hrun
          set jt := sepIdx L st buf'
          refine ih st buf' (I.caps ++ [ci]) (I.jcs ++ [jt]) body'
            (h_act ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)])
            (h_rep ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)])
            j I hf_act pq .waitSample hN rfl hst (fun h => AfterCom.noConfusion h)
            (fun _ => ⟨k', hk'⟩) (fun h => AfterCom.noConfusion h)
            (hsnq.append (SameNQ.refl _)) ?_ hrun
          refine ⟨hbuf'_ne, ?_⟩
          cases pq with
          | none =>
            have h1 := mchgReadSteps_to_moveSteps (Lc := L.take jt) (j := jt) (caps := I.caps) (jcs := I.jcs)
              (mchgReadSteps_append_msg hbr capRaw)
            simp only [List.nil_append] at h1
            have hstep := MchgMoveStep.commit (S := S) (Lc := L.take jt) (j := jt) (x := I.x)
              (ht := ht) (w := w) (k := k) (h := h_rep) (caps := I.caps) (jcs := I.jcs) (msg := capRaw) (by omega)
            rw [hci_eq, hcap_drop] at hstep
            exact h1.tail hstep
          | some qinfo =>
            rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
            obtain ⟨hIp, hans, hbr_q⟩ := hbr
            refine ⟨hIp, hans, ?_⟩
            have h1 := mchgReadSteps_to_moveSteps (Lc := L.take jt) (j := jt) (caps := I.caps) (jcs := I.jcs)
              (mchgReadSteps_append_msg hbr_q capRaw)
            simp only [List.nil_append] at h1
            have hstep := MchgMoveStep.commit (S := S) (Lc := L.take jt) (j := jt) (x := I.x)
              (ht := ht) (w := w) (k := k) (h := h_rep) (caps := I.caps) (jcs := I.jcs) (msg := capRaw) (by omega)
            rw [hci_eq, hcap_drop] at hstep
            exact h1.tail hstep
        · have hcsb : commitSepBuf (S.atS I.x) k buf' body' (nReads h_act) =
              buf' ++ body'.take ((S.atS I.x).rw (nReads h_act)) := by
            rw [hk₁]; rfl
          rw [hcsb] at hrun
          set jt := sepIdx L st (buf' ++ body'.take ((S.atS I.x).rw (nReads h_act)))
          have hnr_com : nReads (h_act ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)]) =
              nReads h_act := nReads_commit h_act ht w _
          refine ih st buf' (I.caps ++ [ci]) (I.jcs ++ [jt]) body'
            (h_act ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)])
            (h_rep ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)])
            j I hf_act pq .waitReadSample hN rfl hst (fun h => AfterCom.noConfusion h)
            (fun h => AfterCom.noConfusion h) (fun _ => ⟨k₁, hk₁, hnext₁⟩)
            (hsnq.append (SameNQ.refl _)) ?_ hrun
          dsimp only; rw [hnr_com]
          refine ⟨hbuf'_ne, ?_⟩
          cases pq with
          | none =>
            have h1 := mchgReadSteps_to_moveSteps (Lc := L.take jt) (j := jt) (caps := I.caps) (jcs := I.jcs)
              (mchgReadSteps_append_msg hbr capRaw)
            simp only [List.nil_append] at h1
            have hstep := MchgMoveStep.commit (S := S) (Lc := L.take jt) (j := jt) (x := I.x)
              (ht := ht) (w := w) (k := k) (h := h_rep) (caps := I.caps) (jcs := I.jcs) (msg := capRaw) (by omega)
            rw [hci_eq, hcap_drop] at hstep
            exact h1.tail hstep
          | some qinfo =>
            rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
            obtain ⟨hIp, hans, hbr_q⟩ := hbr
            refine ⟨hIp, hans, ?_⟩
            have h1 := mchgReadSteps_to_moveSteps (Lc := L.take jt) (j := jt) (caps := I.caps) (jcs := I.jcs)
              (mchgReadSteps_append_msg hbr_q capRaw)
            simp only [List.nil_append] at h1
            have hstep := MchgMoveStep.commit (S := S) (Lc := L.take jt) (j := jt) (x := I.x)
              (ht := ht) (w := w) (k := k) (h := h_rep) (caps := I.caps) (jcs := I.jcs) (msg := capRaw) (by omega)
            rw [hci_eq, hcap_drop] at hstep
            exact h1.tail hstep
    · obtain ⟨_, h⟩ := hct rfl; cases h
    · obtain ⟨_, h, _⟩ := hcrs rfl; cases h
  | query i ps k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hcrs hsnq hbr hrun
    cases afterCom
    · obtain ⟨rfl, rfl⟩ := hcf rfl
      simp only [trunBip, atS_openAllBip] at hrun
      cases hci : I.caps[i]? with
      | none => rw [hci] at hrun; simp at hrun
      | some ci =>
        rw [hci] at hrun; simp only at hrun
        cases ho : (openAllBip S .mchg i ci ps body).runLog L with
        | none => rw [ho] at hrun; simp at hrun
        | some r =>
          rw [ho, Option.bind_some] at hrun
          rcases r with _ | ⟨rows, rest⟩
          · simp at hrun
          · simp only at hrun; subst hx
            have hInv := nodeMchg_inv hProg hfb h28 hM hN
            have htakeL : L.take L.length = L := List.take_length
            have hpq_none : pq = none := by
              cases pq with
              | none => rfl
              | some qinfo =>
                exfalso
                rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
                obtain ⟨hIp, hans, hbr_q⟩ := hbr
                have hsteps := mchgReadSteps_to_moveSteps (Lc := L.take L.length) (j := L.length)
                  (caps := I.caps) (jcs := I.jcs) hbr_q
                by_cases hbuf : buf = []
                · subst hbuf
                  have heq := mchgMoveSteps_nil hsteps
                  simp only [Prod.mk.injEq] at heq
                  rcases (hProg.hAfterQuery I.x hvx hmx I.h I.σs i_q ps_q k_q hInv.hA (hIp ▸ hInv.hP)).1 rows_q with
                    ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [h] at heq <;> cases heq.1
                · have hAq : AReach (S.P I.x) [] [] (I.h ++ [.query rows_q]) I.σs :=
                    hInv.hA.query (hIp ▸ hInv.hP) (by simpa using hans)
                  have hPq : (S.P I.x).after (I.h ++ [.query rows_q]) = some (k_q rows_q) := by
                    rw [after_snoc (hIp ▸ hInv.hP)]; simp [VerifierProgram.after]
                  have hAlq : AlignMchg S (L.take L.length) I.caps I.jcs (I.h ++ [.query rows_q]) := by
                    rw [htakeL]; unfold AlignMchg; rw [commits_append, hInv.hAl]; simp [commits]
                  have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
                  obtain ⟨hA1, hP1, _, _, _, hEnd1⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps hAq hPq
                    hAlq hCL
                    (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
                      obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
                  obtain ⟨_, _, htr0⟩ := hEnd1 hbuf
                  obtain ⟨_, _, _, hcs, _, _⟩ := hProg.hQueryShape I.x hvx hmx h_rep _ i ps k hA1 hP1
                  rw [htr0] at hcs; simp at hcs
            subst hpq_none
            have hbuf_nil : buf = [] := by
              by_contra hbuf
              have hsteps := mchgReadSteps_to_moveSteps (Lc := L.take L.length) (j := L.length)
                (caps := I.caps) (jcs := I.jcs) hbr
              have hAlL : AlignMchg S (L.take L.length) I.caps I.jcs I.h := by rw [htakeL]; exact hInv.hAl
              have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
              obtain ⟨hA1, hP1, _, _, _, hEnd1⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps
                hInv.hA hInv.hP hAlL hCL
                (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
                  obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
              obtain ⟨_, _, htr0⟩ := hEnd1 hbuf
              obtain ⟨_, _, _, hcs, _, _⟩ := hProg.hQueryShape I.x hvx hmx h_rep _ i ps k hA1 hP1
              rw [htr0] at hcs; simp at hcs
            subst hbuf_nil
            have heq := mchgMoveSteps_nil (mchgReadSteps_to_moveSteps (Lc := L.take L.length) (j := L.length)
              (caps := I.caps) (jcs := I.jcs) hbr)
            simp only [Prod.mk.injEq] at heq
            obtain ⟨hIp, rfl, _, _, _⟩ := heq
            have hans : AnsOK I.h I.σs i ps rows :=
              openAllMchg_ansOK hNoFS hProg hfb h28 hret hN hInv hIp.symm hci ho
            exact ih rows st [] I.caps I.jcs rest (h_act ++ [.query rows]) (I.h ++ [.query rows]) j I hf_act
              (some ⟨i, ps, k, rows⟩) .none hN rfl hst (fun _ => ⟨rfl, rfl⟩)
              (fun h => AfterCom.noConfusion h) (fun h => AfterCom.noConfusion h)
              (hsnq.append (SameNQ.refl _)) ⟨hIp.symm, hans, .refl _⟩ hrun
    · obtain ⟨_, h⟩ := hct rfl; cases h
    · obtain ⟨_, h, _⟩ := hcrs rfl; cases h

/-- End-to-end extraction on a single accepting `VBip` proof over a good log (`¬ BadOff L ∧ μMchg < 1`).
Returns either the P17 acceptance witness (`modeX x = .tag228`) or the MCHG `SameNQ` + `PostM` witness (`modeX x = .mchg`). -/
theorem final_good_mchg (K : KCertMchg S modeX R)
    (hNoFS : NoMerkleFS S modeX) (hProg : MchgProgOK S modeX)
    (hTag0 : ∀ x, ValidStmt S x → modeX x = .tag228 → CommitsTagOK0 S (S.P x))
    (hCap0 : ∀ x, ValidStmt S x → modeX x = .tag228 →
      ∀ h ht w k, (S.P x).Reachable h → (S.P x).after h = some (.commit ht w k) → (S.atS x).CapStepOK ht w k h)
    (L : Log) (c : Digest) (π : Proof) (hoff : ¬ BadOff L) (hμ : μMchg modeX K L < 1)
    (hacc : (VBip S modeX c π).runLog L = some true) :
    ∃ (x : S.Stmt) (h_act : List Ev),
      S.preOk c x = true ∧ ValidStmt S x ∧
      (∀ {W : Type} (ext : Digest → S.Stmt → List Ev → W), ExBip S modeX ext c π L = some (ext c x h_act)) ∧
      ((modeX x = .tag228 ∧ (S.P x).Reachable h_act ∧ (S.P x).after h_act = some (.ret true) ∧
          ¬ K.K0.B x h_act ∧ (∀ h', h' <+: h_act → Boundary h' → ¬ K.K0.B x h') ∧
          ∀ h', h' <+: h_act → Boundary h' → ¬ (K.K0.cert x).D h') ∨
       (modeX x = .mchg ∧ ∃ h_rep, SameNQ h_act h_rep ∧ K.PostM x true h_rep)) := by
  obtain ⟨hbm, hS1, hS2⟩ := muMchg_lt_one modeX hoff hμ
  have hM : ¬ BadMchg L := not_badMchg_of_muMchg_lt_one modeX hoff hμ
  have hfb : ¬ FullBad L := fun h => hbm (Or.inl h)
  have hp17 : ¬ BadP17 L := fun h => hbm (Or.inr (Or.inl h))
  rw [runLog_VBip] at hacc
  cases hh : S.hdr π with
  | none => rw [hh] at hacc; simp at hacc
  | some p =>
    rcases p with ⟨x, body⟩
    rw [hh] at hacc; dsimp only at hacc
    by_cases hok : S.preOk c x = true
    · rw [ite_eq_left hok] at hacc
      cases hf0 : L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rw [hf0] at hacc; simp at hacc
      | some e₀ =>
        rw [hf0, Option.bind_some] at hacc
        cases hf1 : L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rw [hf1] at hacc; simp at hacc
        | some e₁ =>
          rw [hf1, Option.bind_some] at hacc
          cases htr : trunBip (S.atS x) (modeX x) L (S.P x) e₁.2 [] [] body [] with
          | none => rw [htr] at hacc; simp at hacc
          | some res =>
            rcases res with ⟨b, hf_act⟩
            rw [htr, Option.map_some, Option.some.injEq] at hacc
            subst hacc
            obtain ⟨hpe0, r, hr, hLr, -⟩ := List.find?_eq_some_iff_getElem.mp hf0
            obtain ⟨hpe1, j, hj, hLj, -⟩ := List.find?_eq_some_iff_getElem.mp hf1
            have he0_1 : e₀.1 = toQ S.q0 := by simpa using hpe0
            have he1_1 : e₁.1 = S.seedQ e₀.2 x := by simpa using hpe1
            have hgr : L[r]? = some (toQ S.q0, e₀.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hr, by rw [hLr, ← he0_1]⟩
            have hgj : L[j]? = some (S.seedQ e₀.2 x, e₁.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hj, by rw [hLj, ← he1_1]⟩
            have hcap_seed : 32 + (S.enc x).length ≤ queryCap := by
              unfold Scheme.preOk at hok; simp at hok; exact hok.2
            have hrj : r < j := by
              by_contra hle
              refine not_inWins_of_not_fullBad hfb (i := j) (j := r) (by omega) hgj hgr ?_
              refine ⟨by rw [Scheme.seedQ_size]; exact hcap_seed, 0, mem_refOffsets_zero _,
                by rw [Scheme.seedQ_size]; omega, ?_⟩
              unfold win Scheme.seedQ; rw [qb_toQ, List.drop_zero, dg_toList_append]
            have hvx : ValidStmt S x := ⟨π, body, hh⟩
            have hEx : ∀ {W : Type} (ext : Digest → S.Stmt → List Ev → W),
                ExBip S modeX ext c π L = some (ext c x hf_act) := fun ext => by
              unfold ExBip; rw [hh]; dsimp only; rw [ite_eq_left hok, hf0, Option.bind_some, hf1,
                Option.bind_some, htr, Option.bind_some]; simp
            cases hmx : modeX x with
            | tag228 =>
              rw [hmx] at htr
              have hN : IsNodeP17 S modeX L j (S.seedNI x) :=
                IsNodeP17.seed x hvx hmx hrj hgr hgj hcap_seed
              obtain ⟨h1, h2, h3, h4, h5⟩ := trunBip_accept_p17 modeX K.K0 hfb hp17 hS1 x hmx (hCap0 x hvx hmx)
                (S.P x) e₁.2 [] [] body [] [] j (S.seedNI x) hf_act hN rfl ⟨_, hgj, rfl⟩
                Relation.ReflTransGen.refl (fun _ hp _ hD => by
                  rw [List.prefix_nil.mp hp] at hD; exact hD)
                (K.K0.B_nil x) (fun _ hp _ => by rw [List.prefix_nil.mp hp]; exact K.K0.B_nil x)
                rfl (fun _ hc => by simp at hc) (hTag0 x hvx hmx) htr
              exact ⟨x, hf_act, hok, hvx, hEx, Or.inl ⟨hmx, h1, h2, h3, h4, h5⟩⟩
            | mchg =>
              rw [hmx] at htr
              have hN : IsNodeMchg S modeX L j (seedMchgNI S x) :=
                IsNodeMchg.seed x hvx hmx hrj hgr hgj hcap_seed
              obtain ⟨hf_rep, hsnq, hpost⟩ := trunBip_accept_mchg modeX K hNoFS hProg hM hfb
                (fun h => hbm (Or.inr (Or.inr (Or.inl h)))) (fun h => hbm (Or.inr (Or.inr (Or.inr h)))) hS2
                x hvx hmx (S.P x) e₁.2 [] [] [] body [] [] j (seedMchgNI S x) hf_act none .none
                hN rfl ⟨_, hgj, rfl⟩ (fun _ => ⟨rfl, rfl⟩) (fun h => AfterCom.noConfusion h)
                (fun h => AfterCom.noConfusion h)
                (SameNQ.refl []) (.refl _) htr
              exact ⟨x, hf_act, hok, hvx, hEx, Or.inr ⟨hmx, hf_rep, hsnq, hpost⟩⟩
    · rw [ite_eq_right hok] at hacc; simp at hacc

/-- **Unified MCHG + P17 knowledge-soundness theorem** (`KS R V' E' (2^-128) qV`):
combines `prob_badOff_le` (`≤ n · 2^-139`) with `PaperTheorem.prob_le_of_pot` on `μMchg`
(`≤ n · 2047 · 2^-139`) to achieve exact `2^-128` knowledge soundness! -/
theorem ks_of_kcert_mchg {V' : Digest → Proof → OProg Bool}
    {E' : Digest → Proof → Log → Option Wit} {qV : ℕ}
    (K : KCertMchg S modeX R)
    (hNoFS : NoMerkleFS S modeX) (hProg : MchgProgOK S modeX)
    (hε : εFSMchg modeX K ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139)
    (hqV : ∀ H c π, ((V' c π).queries H).length ≤ qV)
    (hfinal : ∀ L c π, L.length ≤ logCap → ¬ BadOff L → μMchg modeX K L < 1 →
      (V' c π).runLog L = some true → ∃ w, E' c π L = some w ∧ R c w) :
    KS R V' E' ((2 : ℝ≥0)⁻¹ ^ 128) qV := by
  refine ⟨hqV, fun A Q hA hQ => ?_⟩
  set G : OProg (Digest × Proof) := A.bind fun x => (V' x.1 x.2).bind fun _ => .ret x
  set n := Q + qV
  have hG : ∀ H, (G.queries H).length ≤ n := fun H => by
    rw [OProg.queries_bind, OProg.queries_bind, List.length_append, List.length_append]
    have hret : ((OProg.ret (A.run H) : OProg (Digest × Proof)).queries H).length = 0 := rfl
    simp only [OProg.queries, List.length_nil, add_zero]
    exact Nat.add_le_add (hA H) (hqV H _ _)
  let Win : (Digest × Proof) → Log → Prop := fun x L =>
    (V' x.1 x.2).runLog L = some true ∧ ¬ ∃ w, E' x.1 x.2 L = some w ∧ R x.1 w
  have hsplit : prob Win G [] ≤ prob (fun _ L => BadOff L) G [] +
      prob (fun x L => ¬ BadOff L ∧ Win x L) G [] := by
    refine (prob_mono (fun x L hw => ?_) G []).trans (prob_or_le _ _ G [])
    by_cases ho : BadOff L
    · exact Or.inl ho
    · exact Or.inr ⟨ho, hw⟩
  have h1 : prob (fun _ L => BadOff L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 :=
    prob_badOff_le G n hG hQ
  let kDummy : KState R (fun _ _ => .ret false) (fun _ _ _ => none) (εFSMchg modeX K) :=
    { μ := μMchg modeX K
      empty := muMchg_empty modeX K
      step := fun L q hl hμ hq => muMchg_step modeX K hNoFS hProg L q hl hμ hq
      final := fun _ _ _ _ _ h => by simp [OProg.runLog] at h }
  have h2 : prob (fun x L => ¬ BadOff L ∧ Win x L) G [] ≤ (n : ℝ≥0) * εFSMchg modeX K :=
    PaperTheorem.prob_le_of_pot kDummy (fun x L => ¬ BadOff L ∧ Win x L)
      (fun x L ⟨hno, hacc, hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno hlt hacc))
      G n hG hQ
  calc prob Win G []
      ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * εFSMchg modeX K := hsplit.trans (add_le_add h1 h2)
    _ ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * (2047 * (2 : ℝ≥0)⁻¹ ^ 139) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hε zero_le)
    _ = ((Q : ℝ≥0) + (qV : ℝ≥0)) * (2 : ℝ≥0)⁻¹ ^ 128 := by
        have h2048 : (2 : ℝ≥0)⁻¹ ^ 139 + 2047 * (2 : ℝ≥0)⁻¹ ^ 139 = (2 : ℝ≥0)⁻¹ ^ 128 := by
          rw [← NNReal.coe_inj]; push_cast; norm_num
        rw [← mul_add, h2048]; simp [n]

end MchgPot

end Lvm.Bip

