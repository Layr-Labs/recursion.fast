-- MCHG-Merkle (`31/30/29 B` height-graded truncation at logCap `2^120`, `hdr5` odd-length domain separation) +
-- legacy P17 tag-0 252-bit Fiat-Shamir compiler (`VBip`, `ExBip`, `IsNodeP17`, `IsNodeMchg`,
-- `logSnap`, `BadRetro`, `BadMain`, `μMchg`, `muMchg_step`, `final_good_mchg`, `ks_of_kcert_mchg`)
-- with `2023/2048` interactive slack (`2023 + 24 FullBad + 1 BadOff = 2048`, `εFS ≤ 2^-128`).
import BipartiteMerkle
import BipartiteHitCap
import LvmFSGen
import Lvm6WhirST
import BipartiteBank

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Lvm.Bip

open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying projCount projCount_eq)
open Lvm6.Params17BS
open Lvm6.Whir (Snap AnsOK AReachθ SnapOKθ Amb ASpecAt ASpecFam mchgX mchgM mchgEps1 mchgEps2 drawDig)
open scoped NNReal

attribute [local irreducible] Finset.univ

/-- Per-statement Merkle mode inside the unified compiler:
  * `tag228`: legacy P17 252-bit Merkle (`64 B` nodes, raw leaves, tag `0`),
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

/-- Find the first log entry whose tag is `0` (P17 252-bit) and trimmed digest equals `v`. -/
def findProjected0 (L : Log) (v : Digest) : Option (ByteArray × Digest) :=
  L.find? fun e => decide (qTag e.1 = 0 ∧ trimDigest e.2 = v)

/-- Tag-0 252-bit inner descent (`P17`). -/
def descendInnerT (L : Log) : ℕ → Digest → ℕ → Option Digest
  | 0, v, _ => some v
  | n + 1, v, q => (findProjected0 L v).bind fun e =>
    if e.1.size = 64 then descendInnerT L n (Scheme.child e.1 (q / 2 ^ n % 2)) q else none

/-- Tag-0 252-bit root descent (`P17`). -/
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
    (canonEntry Lc tree root ci.ht (p % 2 ^ ci.ht)).map fun e => (qb e.1).drop (mchgLeafPad tree)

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

/-- Compiled replay on a log under `BipMode`. For `.mchg`, each commitment `tree = caps.length` reads its
canonical word from the frozen prefix `L.take (sepIdx L st (buf ++ capRaw))`. -/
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
    let W := match m with
      | .tag228 => wordOfP17 S L ci
      | .mchg => wordOfMchg S (L.take (sepIdx L st buf')) caps.length ci
    trunBip S m L k st buf' (caps ++ [ci]) (body.drop (S.capBytes ht w)) (h ++ [.commit ht w W])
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
    · rw [← nReads_commit h ht w _]; exact ih _ _ _ _ _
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

theorem not_tgt_of_not_fullBad {L : Log} (hb : ¬ FullBad L) {i j : ℕ} (hij : i ≤ j)
    {e e' : ByteArray × Digest} (hi : L[i]? = some e) (hj : L[j]? = some e') :
    ¬ InTgt e'.2 e.1 := by
  intro ht
  obtain ⟨hiL, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjL, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact hb (Or.inr (Or.inr ⟨i, j, hij, hjL, ht⟩))

/-- No 64-byte answer of a later block is a cap node of a query of the earlier block, at the offsets `offs`. -/
theorem noCap_append {offs : ℕ → List ℕ} {L L₂ : Log} (hc : ¬ CapHit offs (L ++ L₂)) :
    ∀ e' ∈ L₂, ∀ e ∈ L, e'.1.size = 64 → ∀ o ∈ offs (e.1.size - 32), e'.2 ≠ win e.1 (32 + o) := by
  intro e' he' e he h64 o ho heq
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp he'
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨hiL, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj'L, rfl⟩ := List.getElem?_eq_some_iff.mp hj'
  have e1 : (L ++ L₂)[L.length + j']'(by simp; omega) = L₂[j'] := by
    rw [List.getElem_append_right (by omega)]; simp
  have e2 : (L ++ L₂)[i]'(by simp; omega) = L[i] := List.getElem_append_left hiL
  apply hc
  refine ⟨i, L.length + j', by omega, by simp; omega, ?_, o, ?_, ?_⟩
  · rw [e1]; exact h64
  · rw [e2]; exact ho
  · rw [e1, e2]; exact heq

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
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, qTag e'.1 = 0 → trimDigest e'.2 ∉ refDigests0 e.1) (ci : CapI) (hlt : ci.lv < ci.ht)
    (hci : ∀ v ∈ ci.cap, ∀ e' ∈ L₂, e'.2 = v → e'.1.size ≠ 64) :
    wordOfP17 S (L ++ L₂) ci = wordOfP17 S L ci := by
  funext p
  unfold wordOfP17 leafBytesP17
  congr 1
  cases hv : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    have hv64 := hci v (List.mem_of_getElem? hv)
    have hfa : findA (L ++ L₂) v = (findA L v).or (findA L₂ v) := by unfold findA; rw [List.find?_append]
    cases depth : ci.ht - ci.lv with
    | zero => exact absurd depth (by omega)
    | succ n =>
      simp only [descendT, Nat.succ_ne_zero, ite_false, hfa]
      cases hf : findA L v with
      | none =>
        simp only [Option.none_or]
        cases hf₂ : findA L₂ v with
        | none => rfl
        | some e' =>
          have h64 := hv64 e' (findA_mem hf₂).1 (findA_mem hf₂).2
          simp [h64]
      | some e =>
        simp only [Option.some_or]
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

theorem wordOfP17_append (S : Scheme) {L L₂ : Log}
    (hp : ¬ BadP17 (L ++ L₂)) (ci : CapI) (hlt : ci.lv < ci.ht)
    (hci : ∀ v ∈ ci.cap, ∀ e' ∈ L₂, e'.2 = v → e'.1.size ≠ 64) :
    wordOfP17 S (L ++ L₂) ci = wordOfP17 S L ci :=
  wordOfP17_append' S (noRef0_append_badP17 hp) ci hlt hci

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



/-- A P17 node's state is its program's after its history, which is a node history. -/
theorem isNodeP17_after {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log} {j : ℕ} {I : S.NI}
    (h : IsNodeP17 S modeX L j I) : (S.P I.x).after I.st.h = some I.st.p ∧ NodeHist I.st.h := by
  induction h with
  | seed x _ _ _ _ _ _ => exact ⟨after_nil _, Or.inl rfl⟩
  | @child i j I qi ai a msg k hs' hb' caps hI hij hi hq hcap hs ih =>
    have ha := (S.atS I.x).steps_after (P := S.P I.x) ih.1 _ hs
    have ha' := after_snoc ha (Ev.sample (S.chal a))
    simp only [VerifierProgram.after] at ha'
    exact ⟨ha', Or.inr ⟨_, _, rfl⟩⟩

/-- **A P17 node's message reads the same in both logs** when no later 64-byte query answers a cap node it
appends (`steps_stable` for `wordOfP17`). -/
private theorem stepsP17_stable (S : Scheme) {offs : ℕ → List ℕ} (hC : S.CapsOK offs) {L L₂ : Log}
    (hp : ¬ BadP17 (L ++ L₂)) {x : S.Stmt} {st : PS} {m : Bytes} {k : E → VerifierProgram Bool}
    {hs hb : List Ev} {caps : List CapI} (ha : (S.P x).after st.h = some st.p) (hn : NodeHist st.h)
    (hf : ∀ o ∈ offs m.length, ∀ e' ∈ L₂, e'.2 = dg (m.drop o) → e'.1.size ≠ 64) :
    (S.atS x).Steps (wordOfP17 S (L ++ L₂)) (st, m) (⟨.sample k, hs, hb, caps⟩, []) ↔
      (S.atS x).Steps (wordOfP17 S L) (st, m) (⟨.sample k, hs, hb, caps⟩, []) := by
  have key : ∀ ci, (ci.lv < ci.ht ∧ ∀ v ∈ ci.cap, ∃ o ∈ offs m.length, v = dg (m.drop o)) →
      wordOfP17 S (L ++ L₂) ci = wordOfP17 S L ci := by
    rintro ci ⟨hlt, hv⟩
    refine wordOfP17_append S hp ci hlt fun v hv' e' he' heq => ?_
    obtain ⟨o, ho, rfl⟩ := hv v hv'
    exact hf o ho e' he' heq
  constructor
  · intro h
    exact (S.atS x).steps_congrW h fun ci hci => key ci (hC ha hn h ci hci)
  · intro h
    exact (S.atS x).steps_congrW h fun ci hci => (key ci (hC ha hn h ci hci)).symm

theorem isNodeP17_append (S : Scheme) (modeX : S.Stmt → BipMode) {offs : ℕ → List ℕ} (hC : S.CapsOK offs)
    {L L₂ : Log} (hfb : ¬ FullBad (L ++ L₂)) (hp : ¬ BadP17 (L ++ L₂)) (hc : ¬ CapHit offs (L ++ L₂))
    {j : ℕ} (hj : j < L.length) (I : S.NI) :
    IsNodeP17 S modeX (L ++ L₂) j I ↔ IsNodeP17 S modeX L j I := by
  have h1 : ∀ {j I}, IsNodeP17 S modeX (L ++ L₂) j I → j < L.length → IsNodeP17 S modeX L j I := by
    intro j I h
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
      have hI' := ih (by omega)
      obtain ⟨ha, hn⟩ := isNodeP17_after hI'
      exact IsNodeP17.child hI' hij hi' hq hcap
        ((stepsP17_stable S hC hp ha hn (capFree_append hc hq)).mp hs)
  have h2 : ∀ {j I}, IsNodeP17 S modeX L j I → IsNodeP17 S modeX (L ++ L₂) j I := by
    intro j I h
    induction h with
    | @seed r j a₀ st x hv hm hr h0 hq hcap =>
      have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
      exact IsNodeP17.seed x hv hm hr
        (by rw [List.getElem?_append_left (by omega)]; exact h0)
        (by rw [List.getElem?_append_left hj]; exact hq) hcap
    | @child i j I qi ai a msg k hs' hb' caps hI hij hi hq hcap hs ih =>
      have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨ha, hn⟩ := isNodeP17_after hI
      exact IsNodeP17.child ih hij
        (by rw [List.getElem?_append_left (by omega)]; exact hi)
        (by rw [List.getElem?_append_left hj]; exact hq) hcap
        ((stepsP17_stable S hC hp ha hn (capFree_append hc hq)).mpr hs)
  exact ⟨fun h => h1 h hj, h2⟩

theorem isNodeP17_new (S : Scheme) (modeX : S.Stmt → BipMode) {offs : ℕ → List ℕ} (hC : S.CapsOK offs)
    {L : Log} {q : ByteArray} {a : Digest}
    (hfb : ¬ FullBad (L ++ [(q, a)])) (hp : ¬ BadP17 (L ++ [(q, a)])) (hc : ¬ CapHit offs (L ++ [(q, a)]))
    (I : S.NI) :
    IsNodeP17 S modeX (L ++ [(q, a)]) L.length I ↔
      (∃ x, SeedQP17 S modeX L q x ∧ I = S.seedNI x) ∨
      (∃ i I₀ msg k hs hb' caps, ChildQP17 S modeX L q i I₀ msg k hs hb' caps ∧
        I = S.childNI I₀.x k hs hb' caps a) := by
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
      have hIL := (isNodeP17_append S modeX hC hfb hp hc hij _).mp hI
      obtain ⟨ha, hn⟩ := isNodeP17_after hIL
      refine ⟨_, _, _, _, _, _, _, ⟨hIL, ⟨_, _, hi', hq1⟩, hcap,
        (stepsP17_stable S hC hp ha hn (capFree_new hc hq1)).mp hs⟩, rfl⟩
  · rintro (⟨x, ⟨hv, hm, r, a₀, h0, rfl, hcap⟩, rfl⟩ | ⟨i, I₀, msg, k, hs, hb', caps,
      ⟨hI, ⟨qi, ai, hi, rfl⟩, hcap, hst⟩, rfl⟩)
    · have hr : r < L.length := (List.getElem?_eq_some_iff.mp h0).1
      exact IsNodeP17.seed x hv hm hr (by rw [List.getElem?_append_left hr]; exact h0)
        List.getElem?_concat_length hcap
    · have hi' : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨ha, hn⟩ := isNodeP17_after hI
      exact IsNodeP17.child ((isNodeP17_append S modeX hC hfb hp hc hi' _).mpr hI) hi'
        (by rw [List.getElem?_append_left hi']; exact hi) List.getElem?_concat_length hcap
        ((stepsP17_stable S hC hp ha hn (capFree_new hc rfl)).mpr hst)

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

theorem termP17_old (K : KCert S R) {offs : ℕ → List ℕ} (hC : S.CapsOK offs) {L : Log} {q : ByteArray} {a : Digest}
    (hfb : ¬ FullBad (L ++ [(q, a)])) (hp : ¬ BadP17 (L ++ [(q, a)])) (hc : ¬ CapHit offs (L ++ [(q, a)]))
    (hq : q ∉ L.map Prod.fst) {j : ℕ} (hj : j < L.length) :
    termP17 modeX K (L ++ [(q, a)]) j + tdropP17 modeX K L q j = termP17 modeX K L j := by
  classical
  have hfbL := not_fullBad_of_append hfb
  by_cases hn : ∃ I, IsNodeP17 S modeX L j I
  · obtain ⟨I, hI⟩ := hn
    have hI' := (isNodeP17_append S modeX hC hfb hp hc hj I).mpr hI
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
      fun ⟨I, hI⟩ => hn ⟨I, (isNodeP17_append S modeX hC hfb hp hc hj I).mp hI⟩
    rw [termP17_of_not_node modeX K hn', termP17_of_not_node modeX K hn]
    unfold tdropP17
    rw [ite_eq_right (fun ⟨I, hI, _⟩ => hn ⟨I, hI⟩)]; simp

theorem sumTP17_good (K : KCert S R) {offs : ℕ → List ℕ} (hC : S.CapsOK offs) {L : Log} {q : ByteArray} {a : Digest}
    (hfb : ¬ FullBad (L ++ [(q, a)])) (hp : ¬ BadP17 (L ++ [(q, a)])) (hc : ¬ CapHit offs (L ++ [(q, a)]))
    (hq : q ∉ L.map Prod.fst) :
    sumTP17 modeX K (L ++ [(q, a)]) + ∑ j ∈ Finset.range L.length, tdropP17 modeX K L q j =
      sumTP17 modeX K L + termP17 modeX K (L ++ [(q, a)]) L.length := by
  unfold sumTP17
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj => termP17_old modeX K hC hfb hp hc hq (Finset.mem_range.mp hj)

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
          refine not_tgt_of_not_fullBad hfb (i := j') (j := j) (by omega) hgj' he₀ (Or.inl ⟨?_, ?_, ?_⟩)
          · rw [size_toQ, List.length_append, Vector.length_toList]; omega
          · rw [size_toQ, List.length_append, Vector.length_toList]; exact hcap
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
/-- Multi-valued row snapshot extracted from log `L` for commitments `caps` frozen at indices `jcs`. -/
noncomputable def logSnap (S : Scheme) (L : Log) (caps : List CapI) (jcs : List ℕ) : Snap :=
  fun i p =>
    match caps[i]? with
    | none => ∅
    | some ci =>
      let W := wordOfMchg S (L.take (jcs.getD i L.length)) i ci
      let reachRows : Finset (List K) :=
        match ci.cap[0]? with
        | none => ∅
        | some root =>
          ((reachEntries L i root ci.ht).filter fun pe => pe.1 = p).image fun pe =>
            S.padRow ci ((qb pe.2.1).drop (mchgLeafPad i))
      insert (W p) reachRows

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
    ∀ root, ci.cap[0]? = some root → ∀ e ∈ L, e.2 = root → IsRootQ e.1 → e ∈ L.take (jcs.getD i L.length)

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

theorem capsMchgOK_append {S : Scheme} {offs : ℕ → List ℕ} {L L₂ : Log} {caps : List CapI} {jcs : List ℕ}
    (hrc : ¬ BadRootCap offs (L ++ L₂)) (hc : CapsMchgOK S L caps jcs)
    (hsep : ∀ (i : ℕ) (ci : CapI), caps[i]? = some ci →
      ∃ ek ∈ L, ∀ v ∈ ci.cap, ∃ o ∈ offs (ek.1.size - 32), v = win ek.1 (32 + o)) :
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
  refine ⟨hht, hlv, hlb, le_trans hle (by simp), fun root hroot e he he2 hR => ?_⟩
  rw [List.take_append_of_le_length hle]
  rcases List.mem_append.mp he with heL | heL₂
  · exact hrb root hroot e heL he2 hR
  · exfalso
    obtain ⟨ek, hek, hwin⟩ := hsep i ci hci
    obtain ⟨o, ho, hwo⟩ := hwin root (List.mem_of_getElem? hroot)
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp hek
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.mp heL₂
    obtain ⟨haL, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hbL, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    have e1 : (L ++ L₂)[L.length + b]'(by simp; omega) = L₂[b] := by
      rw [List.getElem_append_right (by omega)]; simp
    have e2 : (L ++ L₂)[a]'(by simp; omega) = L[a] := List.getElem_append_left haL
    refine hrc ⟨a, L.length + b, by omega, by simp; omega, by rw [e1]; exact hR, o, by rw [e2]; exact ho, ?_⟩
    rw [e1, e2, he2]; exact hwo


/-- Structural contract on MCHG programs (`modeX x = .mchg`) satisfied by `P₂`:
  1. `S.chal = chalOf` (so `powOK6T` and `drawPosAt` match `powOKT` and `drawDig`),
  2. no `.grind` instructions,
  3. every `.commit` has `i < 3`, `ht = mchgTreeHt i`, `capOf = 0`, `lb = mchgLeafBytes i`,
     and is immediately followed by `.sample`,
  4. every `.query i ps k` has `i < 3`, `i < |commits|`, `ps` drawn via `drawDig` from the
     current trailing `.sample` group whose first draw passed `powOKT (queryT[i])`,
     and `k rows` is never immediately `.sample`,
  5. after `.query i ps k`, `k rows` is `.read` / `.ret` / `.fail`, and any non-failing `.read e`
     yields a continuation independent of `rows` (`cSum` binding!).
Items 3-5 hold at every reachable state at any ambiguity budget `θ`: the shape facts do not depend on the snapshots. -/
structure MchgProgOK (S : Scheme) (modeX : S.Stmt → BipMode) : Prop where
  hchal : S.chal = chalOf
  hNoGrind : ∀ x, ValidStmt S x → modeX x = .mchg →
    ∀ l b k, (S.P x).after l ≠ some (.grind b k)
  hCommitShape : ∀ x, ValidStmt S x → modeX x = .mchg →
    ∀ θ h σs ht w k, AReachθ θ (S.P x) [] [] h σs → (S.P x).after h = some (.commit ht w k) →
      let i := (commits h).length
      i < 3 ∧ ht = mchgTreeHt i ∧ (S.atS x).capOf ht w = 0 ∧
        8 * min ((S.atS x).occ ht w) w = mchgLeafBytes i ∧ ∃ k', k = .sample k'
  hQueryShape : ∀ x, ValidStmt S x → modeX x = .mchg →
    ∀ θ h σs i ps k, AReachθ θ (S.P x) [] [] h σs → (S.P x).after h = some (.query i ps k) →
      let cs := trailingSamples h
      i < 3 ∧ i < (commits h).length ∧
      ps.length ≤ (mchgDrawKq i + 1) * mchgDrawC i ∧
      mchgDrawKq i + 1 ≤ cs.length ∧
      powOKT (queryT.getD i 0) (cs.getD 0 0) ∧
      (∀ (r : ℕ) (hr : r < ps.length),
        ps[r] % 2 ^ mchgTreeHt i =
          (drawDig (mchgTreeHt i) (e2OfE (cs.getD (r / mchgDrawC i) 0)) (r % mchgDrawC i)).val)
  hAfterQuery : ∀ x, ValidStmt S x → modeX x = .mchg →
    ∀ θ h σs i ps k, AReachθ θ (S.P x) [] [] h σs → (S.P x).after h = some (.query i ps k) →
      (∀ rows, (∃ k', k rows = .read k') ∨ (∃ b, k rows = .ret b) ∨ k rows = .fail) ∧
      (∀ rows₁ rows₂ e, (k rows₁).after [Ev.read e] ≠ some .fail →
        (k rows₂).after [Ev.read e] ≠ some .fail →
        (k rows₁).after [Ev.read e] = (k rows₂).after [Ev.read e])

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

/-- **The commitments an MCHG node's message appends** (`KCertMchg.capsMchg`): from a node history `h` (empty or
ending at a draw) whose program is `p`, a move run over `m` to the next draw, started at `p` or, when `p` is a query,
after any answer `rows` to it (the MCHG bridge reads multi-valued openings), appends caps below their height with
their digests at offsets `offs m.length` of `m`. The MCHG twin of `Scheme.CapsOK`, whose open step reads the
history's own single-valued answer. -/
def MoveCapsOK (S : Scheme) (offs : ℕ → List ℕ) : Prop :=
  ∀ {x : S.Stmt} {h h₀ : List Ev} {p p₀ : VerifierProgram Bool} {Lc : Log} {j : ℕ}
    {caps caps' : List CapI} {jcs jcs' : List ℕ} {m : Bytes} {k : E → VerifierProgram Bool} {h' : List Ev},
    (S.P x).after h = some p → NodeHist h →
    (p₀ = p ∧ h₀ = h ∨ ∃ i ps kq rows, p = .query i ps kq ∧ p₀ = kq rows ∧ h₀ = h ++ [.query rows]) →
    MchgMoveSteps S Lc j x (p₀, h₀, caps, jcs, m) (.sample k, h', caps', jcs', []) →
    ∀ ci ∈ caps'.drop caps.length, ci.lv < ci.ht ∧ ∀ v ∈ ci.cap, ∃ o ∈ offs m.length, v = dg (m.drop o)

/-- Move steps only append commitments. -/
theorem mchgMoveSteps_caps {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {y z : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (h : MchgMoveSteps S Lc j x y z) : ∃ new, z.2.2.1 = y.2.2.1 ++ new := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | tail _ hs ih =>
    obtain ⟨new, hn⟩ := ih
    cases hs with
    | read _ => exact ⟨new, hn⟩
    | @commit ht w _ _ _ _ msg _ =>
      refine ⟨new ++ [S.capI ht w msg], ?_⟩
      dsimp only at hn ⊢
      rw [hn, List.append_assoc]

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
      | some root => reachDigestsAt (Lprev.take gj) tree root d j
      | none => ∅
    else ∅

/-- Single-step retroactive second-preimage event on a truncated (`bw < 31`) MCHG query. -/
def retroHit (S : Scheme) (modeX : S.Stmt → BipMode) (Lprev : Log) (q : ByteArray) (a : Digest) : Prop :=
  match mchgMeta q with
  | some (_, tree, d, j, bw) =>
      1 ≤ d ∧ bw < 31 ∧ trimMchg bw a ∈ retroTargets S modeX Lprev tree d j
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

private theorem inTgt_toQ_digest (d : Digest) : InTgt d (toQ d.toList) := by
  refine Or.inl ⟨by simp, by simp [queryCap], ?_⟩
  unfold win; rw [qb_toQ, List.drop_zero, dg_toList]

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
        have hw : InTgt e.2 (L[s]'(by omega)).1 := by rw [hq]; exact inTgt_toQ_digest e.2
        exact not_tgt_of_not_fullBad hfb (i := s) (j := idx) (by omega)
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
        have hw : InTgt e.2 (L[s]'(by omega)).1 := by rw [hq]; exact inTgt_toQ_digest e.2
        exact not_tgt_of_not_fullBad hfb (i := s) (j := idx) (by omega)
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

/-- Proof helper: off `BadOff` and `BadTop`, within `logCap` steps, the hit steps at a depth `1 ≤ k ≤ H` are at most
the depth's cap `mchgCapAtMC` (the hit cap at a truncated depth, `0` at a `31 B` depth). -/
theorem mchgHits_le_capAt {L : Log} (hL : L.length ≤ logCap) (hoff : ¬ BadOff L) (h28 : ¬ BadTop L)
    {i k : ℕ} (hi : i < 3) (hk1 : 1 ≤ k) (hkH : k ≤ mchgTreeHt i) : mchgHits i k L ≤ mchgCapAtMC i k := by
  classical
  have hK : ¬ BadHitK L := fun h => hoff (Or.inr (Or.inr (Or.inr h)))
  unfold mchgCapAtMC
  split_ifs with hb
  · exact mchgHits_le_hitCap hL hK (mem_mchgTruncDepths hi hk1 hkH hb)
  · have hall : (List.range 3).all (fun t => (List.range (mchgTreeHt t)).all fun k =>
        decide (mchgBytes t (k + 1) ≤ 31)) = true := by decide +kernel
    have h31 : mchgBytes i k = 31 := by
      have := List.all_eq_true.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hi)) (k - 1)
        (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel hk1] at this
      simp only [decide_eq_true_eq] at this; omega
    refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t ht hhit => ?_))
    have htl : t < L.length := Finset.mem_range.mp ht
    rw [List.getElem?_eq_getElem htl] at hhit
    exact h28 ⟨t, htl, i, k, hk1, h31, hhit⟩

/-- Proof helper: U4's bound `1 + Σ_{k<d-1} hits_{k+1}` is at most the reach `mchgRMaxMC` off `BadOff`, `BadTop`. -/
theorem one_add_hits_le_rMaxMC {L : Log} (hL : L.length ≤ logCap) (hoff : ¬ BadOff L) (h28 : ¬ BadTop L)
    {tree d : ℕ} (ht : tree < 3) (hd2 : d ≤ mchgTreeHt tree) :
    1 + ((List.range (d - 1)).map fun k => mchgHits tree (k + 1) L).sum ≤ mchgRMaxMC tree d := by
  unfold mchgRMaxMC
  refine Nat.add_le_add_left (List.sum_le_sum fun k hk => ?_) 1
  have hk' : k < d - 1 := List.mem_range.mp hk
  exact mchgHits_le_capAt hL hoff h28 ht (by omega) (by omega)

open Classical in
/-- Exact per-step retroactive bad-answer count for a truncated (`bw < 31`) MCHG query. -/
theorem card_badRetro_snoc (S : Scheme) (modeX : S.Stmt → BipMode) {L : Log} {q : ByteArray}
    (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hoff : ¬ BadOff L) (hret : ¬ BadRetro S modeX L)
    (hlen : L.length < logCap) :
    (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card ≤
      match mchgMeta q with
      | some (_, tree, d, _, bw) =>
          if 1 ≤ d ∧ bw < 31 then mchgLMax tree d * mchgRMaxMC tree d * 2 ^ (8 * (32 - bw)) else 0
      | none => 0 := by
  have hPow : ¬ BadPow L := fun h => hoff (Or.inl h)
  have hL0 : ¬ BadLoad0 L := fun h => hoff (Or.inr (Or.inl h))
  have hL1 : ¬ BadLoad1 L := fun h => hoff (Or.inr (Or.inr (Or.inl h)))
  cases hm : mchgMeta q with
  | none =>
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
    rcases (badRetro_snoc_iff S modeX L q a).mp hbad with h1 | hhit
    · exact hret h1
    · unfold retroHit at hhit; rw [hm] at hhit; exact hhit
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    dsimp only
    by_cases hcond : 1 ≤ d ∧ bw < 31
    · rw [ite_eq_left hcond]
      obtain ⟨hd1, hbw28⟩ := hcond
      have hb := mchgMeta_bounds hm
      have ht : tree < 3 := hb.1
      have hd2 : d ≤ mchgTreeHt tree := hb.2.1
      have hj : j < 2 ^ d := hb.2.2.1
      have hbw_eq : bw = mchgBytes tree d := hb.2.2.2.1
      have hbw_ge : 24 ≤ bw := hbw_eq ▸ (mchgBytes_range ht hd2).1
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
      -- Bound `(retroTargets ...).card ≤ mchgLMax tree d * mchgRMaxMC tree d`
      have htarg_le : (retroTargets S modeX L tree d j).card ≤ mchgLMax tree d * mchgRMaxMC tree d := by
        unfold retroTargets
        refine (Finset.card_biUnion_le_card_mul _ _ (mchgRMaxMC tree d) fun gj _ => ?_).trans
          (Nat.mul_le_mul_right _ hpass_le)
        split_ifs with hI
        · cases hroot : hI.choose.caps[tree]?.bind (·.cap[0]?) with
          | none => simp
          | some root =>
            have hpre : L.take gj <+: L := List.take_prefix _ _
            obtain ⟨suf, hsuf⟩ := hpre
            have hfb' : ¬ FullBad (L.take gj) := not_fullBad_of_append (hsuf ▸ hfb)
            have h28' : ¬ BadTop (L.take gj) := not_badTop_of_append (hsuf ▸ h28)
            have hoff' : ¬ BadOff (L.take gj) := fun h' => hoff (hsuf ▸ badOff_mono h')
            have hlen' : (L.take gj).length ≤ logCap := by
              rw [List.length_take]; omega
            exact (card_reachDigestsAt_le_hits hfb' ht hd1 hd2 root).trans
              (one_add_hits_le_rMaxMC hlen' hoff' h28' ht hd2)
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
        _ ≤ mchgLMax tree d * mchgRMaxMC tree d * 2 ^ (8 * (32 - bw)) :=
            Nat.mul_le_mul_right _ htarg_le
    · rw [ite_eq_right hcond]
      refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
      rcases (badRetro_snoc_iff S modeX L q a).mp hbad with h1 | hhit
      · exact hret h1
      · unfold retroHit at hhit; rw [hm] at hhit; exact hcond ⟨hhit.1, hhit.2.1⟩

/-! ### `openOneMchg_mem_snap` and `openAllMchg_ansOK` -/

open Classical in
/-- Auxiliary climb extraction for MCHG: under `¬ FullBad L ∧ ¬ BadTop L ∧ ¬ BadRetro S modeX L`,
every entry along a successful `climbMchg` path whose ancestor targets are covered by `retroTargets`
must already belong to `reachEntries (L.take gj) tree root d_cur`. -/
private theorem climbMchg_mem_reach {S : Scheme} {modeX : S.Stmt → BipMode}
    {L : Log} {tree ht : ℕ} (ht3 : tree < 3) (hht : ht = mchgTreeHt tree)
    {gj : ℕ} {root : Digest} (hgj : gj ≤ L.length)
    (hrb : ∀ e ∈ L, e.2 = root → IsRootQ e.1 → e ∈ L.take gj)
    (hgj_nonMchg : ∀ e, L[gj]? = some e → mchgMeta e.1 = none)
    (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hret : ¬ BadRetro S modeX L) :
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
      ⟨List.mem_toFinset.mpr (hrb eL heL he2 ⟨_, _, _, _, hm⟩), he2, hm⟩, rfl⟩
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
        -- Now prove `eL ∈ L.take gj` by ruling out `t ≥ gj` via `¬ BadTop` / `¬ BadRetro`!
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
          have hne32 : mchgBytes tree (d_p + 1) ≠ 32 := by
            have hcheck : (List.range 3).all (fun tr =>
                (List.range (mchgTreeHt tr)).all (fun k =>
                  decide (mchgBytes tr (k + 1) ≠ 32))) = true := by decide +kernel
            have h1 := List.all_eq_true.mp hcheck tree (List.mem_range.mpr ht3)
            have h2 := List.all_eq_true.mp h1 d_p (List.mem_range.mpr hd_parent)
            exact of_decide_eq_true h2
          by_cases h28_eq : bw = 31
          · -- Top band `31 B`: triggers `BadTop L`!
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
          · -- Truncated depth `bw < 31`: triggers `BadRetro S modeX L`!
            have hbw_lt28 : bw < 31 := by
              rw [hbw_eq] at h28_eq ⊢
              rcases hbw_valid with h | h | h | h <;> omega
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
/-- Every opening accepted by `openOneBip S .mchg` at a position whose draw `gj` is covered by `retroTargets`
produces a row belonging to `logSnap S (L.take gj) caps jcs tree (p % 2 ^ ci.ht)`. -/
theorem openOneMchg_mem_snap {S : Scheme} {modeX : S.Stmt → BipMode}
    {L : Log} (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hret : ¬ BadRetro S modeX L)
    {caps : List CapI} {jcs : List ℕ} {tree : ℕ} {ci : CapI}
    (hci : caps[tree]? = some ci) (ht3 : tree < 3) (hht : ci.ht = mchgTreeHt tree)
    (hlv : ci.lv = 0) (hlb : S.lb ci = mchgLeafBytes tree)
    {gj : ℕ} (hgj : gj ≤ L.length)
    (hgj_nonMchg : ∀ e, L[gj]? = some e → mchgMeta e.1 = none)
    (hrb : ∀ root, ci.cap[0]? = some root → ∀ e ∈ L, e.2 = root → IsRootQ e.1 → e ∈ L.take gj)
    {p : ℕ} {body rest : Bytes} {row : List K}
    (hopen : (openOneBip S .mchg tree ci p body).runLog L = some (some (row, rest)))
    (hretro : ∀ root, ci.cap[0]? = some root →
      ∀ d' (hd1 : 1 ≤ d') (hd2 : d' ≤ ci.ht),
        ∀ (t : ℕ) (et : ByteArray × Digest), gj < t → t < L.length → L[t]? = some et →
        (∃ isInt bw, mchgMeta et.1 = some (isInt, tree, d', (p % 2 ^ ci.ht) / 2 ^ (ci.ht - d'), bw)) →
        reachDigestsAt (L.take gj) tree root d' ((p % 2 ^ ci.ht) / 2 ^ (ci.ht - d')) ⊆
          retroTargets S modeX (L.take t) tree d' ((p % 2 ^ ci.ht) / 2 ^ (ci.ht - d'))) :
    row ∈ logSnap S (L.take gj) caps jcs tree (p % 2 ^ ci.ht) := by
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
            have hmemR : (p0, eL) ∈ reachEntries (L.take gj) tree top ci.ht := by
              have h := climbMchg_mem_reach (S := S) (modeX := modeX) ht3 hht hgj
                (hrb top hcap) hgj_nonMchg hfb h28 hret ci.ht 0 eL.2 p0 (body.drop (S.lb ci)) top rest'
                (by omega) (by simpa using hp0_lt) rfl hcl'
                (fun d' hd1 hd2 t et hgt htl hLt hmt => hretro top hcap d' hd1 hd2 t et hgt htl hLt hmt)
                eL heL rfl ⟨false, mchgBytes tree ci.ht, by simpa using hmetaL⟩
              simpa using h
            have hrow_eq : S.padRow ci (body.take (S.lb ci)) = S.padRow ci ((qb eL.1).drop (mchgLeafPad tree)) := by
              rw [heL1]; simp only [lq, leafQueryMchg, qb_toQ]
              rw [List.append_assoc, List.drop_left' (by simp)]
              exact (padRow_append_suf S ci (body.take (S.lb ci)) (hdr5Leaf tree p0)
                (by rw [List.length_take]; exact Nat.min_eq_left (by omega))).symm
            simp only [logSnap, hci, hcap]
            refine Finset.mem_insert_of_mem ?_
            exact Finset.mem_image.mpr ⟨(p0, eL), Finset.mem_filter.mpr ⟨hmemR, rfl⟩, hrow_eq.symm⟩
          · rw [ite_eq_right hcap] at hopen; simp at hopen

end MchgForest



/-! ## 5b. Global hit weight and the snapshot ambiguity `rootAmb` (L1-L4) -/

section RootAmb

open Lvm6.Whir (Snap Amb SnapOKθ)

/-- **Hit weight of tree `i` in leaves**: `Σ_{k=1}^{H} hits_k(L) · 2^(H−k)`. -/
noncomputable def mchgHitLeaves (i : ℕ) (L : Log) : ℕ :=
  ((List.range (mchgTreeHt i)).map fun k => mchgHits i (k + 1) L * 2 ^ (mchgTreeHt i - (k + 1))).sum

open Classical in
/-- **Ambiguity of the snapshot `logSnap S L caps jcs`**: per commitment `i`, (positions with a reachable row other
than the canonical one, excess of reachable rows over `2^ht`). -/
noncomputable def rootAmb (S : Scheme) (L : Log) (caps : List CapI) (jcs : List ℕ) : Amb := fun i =>
  match caps[i]? with
  | none => (0, 0)
  | some ci =>
    let σ := logSnap S L caps jcs
    let W := wordOfMchg S (L.take (jcs.getD i L.length)) i ci
    (((Finset.range (2 ^ ci.ht)).filter fun p => ∃ r ∈ σ i p, r ≠ W p).card,
     (∑ p ∈ Finset.range (2 ^ ci.ht), (σ i p).card) - 2 ^ ci.ht)

/-! Proof helpers for L1-L4 (not load-bearing statements). -/

/-- The committed word of commitment `i` does not change when the log grows (commitments frozen inside `L`). -/
theorem wordOfMchg_append (S : Scheme) {L suf : Log} {caps : List CapI} {jcs : List ℕ}
    (hc : CapsMchgOK S L caps jcs) {i : ℕ} {ci : CapI} (hci : caps[i]? = some ci) :
    wordOfMchg S ((L ++ suf).take (jcs.getD i (L ++ suf).length)) i ci =
      wordOfMchg S (L.take (jcs.getD i L.length)) i ci := by
  obtain ⟨hjlen, -, hall⟩ := hc
  obtain ⟨-, -, -, hle, -⟩ := hall i ci hci
  have hi : i < caps.length := (List.getElem?_eq_some_iff.mp hci).1
  have hji : i < jcs.length := by omega
  rw [List.getD_eq_getElem _ _ hji] at hle
  rw [List.getD_eq_getElem _ _ hji, List.getD_eq_getElem _ _ hji, List.take_append_of_le_length hle]

open Classical in
/-- `rootAmb` at a present commitment, unfolded. -/
theorem rootAmb_some (S : Scheme) {L : Log} {caps : List CapI} {jcs : List ℕ} {i : ℕ} {ci : CapI}
    (hci : caps[i]? = some ci) :
    rootAmb S L caps jcs i =
      (((Finset.range (2 ^ ci.ht)).filter fun p => ∃ r ∈ logSnap S L caps jcs i p,
          r ≠ wordOfMchg S (L.take (jcs.getD i L.length)) i ci p).card,
       (∑ p ∈ Finset.range (2 ^ ci.ht), (logSnap S L caps jcs i p).card) - 2 ^ ci.ht) := by
  simp only [rootAmb, hci]

open Classical in
/-- `logSnap` at a present commitment with a root, unfolded. -/
theorem logSnap_root (S : Scheme) {L : Log} {caps : List CapI} {jcs : List ℕ} {i : ℕ} {ci : CapI} {root : Digest}
    (hci : caps[i]? = some ci) (hroot : ci.cap[0]? = some root) (p : ℕ) :
    logSnap S L caps jcs i p = insert (wordOfMchg S (L.take (jcs.getD i L.length)) i ci p)
      (((reachEntries L i root ci.ht).filter fun pe => pe.1 = p).image fun pe =>
        S.padRow ci ((qb pe.2.1).drop (mchgLeafPad i))) := by
  simp only [logSnap, hci, hroot]

/-- `logSnap` at a present commitment without a root: only the committed row. -/
theorem logSnap_noRoot (S : Scheme) {L : Log} {caps : List CapI} {jcs : List ℕ} {i : ℕ} {ci : CapI}
    (hci : caps[i]? = some ci) (hroot : ci.cap[0]? = none) (p : ℕ) :
    logSnap S L caps jcs i p = {wordOfMchg S (L.take (jcs.getD i L.length)) i ci p} := by
  simp [logSnap, hci, hroot]

/-- `logSnap` only grows along the log. -/
theorem logSnap_mono (S : Scheme) {L suf : Log} {caps : List CapI} {jcs : List ℕ}
    (hc : CapsMchgOK S L caps jcs) (i p : ℕ) :
    logSnap S L caps jcs i p ⊆ logSnap S (L ++ suf) caps jcs i p := by
  cases hci : caps[i]? with
  | none => simp [logSnap, hci]
  | some ci =>
    cases hroot : ci.cap[0]? with
    | none =>
      rw [logSnap_noRoot S hci hroot, logSnap_noRoot S hci hroot, wordOfMchg_append S hc hci]
    | some root =>
      rw [logSnap_root S hci hroot, logSnap_root S hci hroot, wordOfMchg_append S hc hci]
      exact Finset.insert_subset_insert _ (Finset.image_subset_image
        (Finset.filter_subset_filter _ (reachEntries_mono _)))

/-- A step that changes no reach set of the roots of commitment `i` leaves `logSnap … i` unchanged. -/
theorem logSnap_snoc_eq_at (S : Scheme) {L : Log} {q : ByteArray} {a : Digest} {caps : List CapI} {jcs : List ℕ}
    (hc : CapsMchgOK S L caps jcs) (i : ℕ)
    (H : ∀ (ci : CapI) (root : Digest), caps[i]? = some ci → ci.cap[0]? = some root →
      (IsRootQ q → a ≠ root) ∧ ¬ TargetedAt L i root q a) (p : ℕ) :
    logSnap S (L ++ [(q, a)]) caps jcs i p = logSnap S L caps jcs i p := by
  cases hci : caps[i]? with
  | none => simp [logSnap, hci]
  | some ci =>
    cases hroot : ci.cap[0]? with
    | none =>
      rw [logSnap_noRoot S hci hroot, logSnap_noRoot S hci hroot, wordOfMchg_append S hc hci]
    | some root =>
      obtain ⟨h0, hT⟩ := H ci root hci hroot
      rw [logSnap_root S hci hroot, logSnap_root S hci hroot, wordOfMchg_append S hc hci,
        reachEntries_snoc_of_not_targeted h0 hT]

/-- `rootAmb … i` under the hypothesis of `logSnap_snoc_eq_at`. -/
theorem rootAmb_snoc_eq_at (S : Scheme) {L : Log} {q : ByteArray} {a : Digest} {caps : List CapI} {jcs : List ℕ}
    (hc : CapsMchgOK S L caps jcs) (i : ℕ)
    (H : ∀ (ci : CapI) (root : Digest), caps[i]? = some ci → ci.cap[0]? = some root →
      (IsRootQ q → a ≠ root) ∧ ¬ TargetedAt L i root q a) :
    rootAmb S (L ++ [(q, a)]) caps jcs i = rootAmb S L caps jcs i := by
  cases hci : caps[i]? with
  | none => simp [rootAmb, hci]
  | some ci =>
    rw [rootAmb_some S hci, rootAmb_some S hci, wordOfMchg_append S hc hci]
    simp only [logSnap_snoc_eq_at S hc i H]

open Classical in
/-- The a′ content of `snapOK_logSnap`, with the non-canonical reachable entries `NC` left as a set: the ambiguous
positions and the excess rows of commitment `i` are each at most `|NC|`. -/
theorem logSnap_amb_le_nc (S : Scheme) {L : Log} {caps : List CapI} {jcs : List ℕ} {i : ℕ} {ci : CapI}
    {root : Digest} (hci : caps[i]? = some ci) (hroot : ci.cap[0]? = some root) :
    ((Finset.range (2 ^ ci.ht)).filter fun p => ∃ r ∈ logSnap S L caps jcs i p,
        r ≠ wordOfMchg S (L.take (jcs.getD i L.length)) i ci p).card ≤
      ((reachEntries L i root ci.ht).filter fun je =>
        some je.2 ≠ canonEntry (L.take (jcs.getD i L.length)) i root ci.ht je.1).card ∧
    (∑ p ∈ Finset.range (2 ^ ci.ht), (logSnap S L caps jcs i p).card) ≤ 2 ^ ci.ht +
      ((reachEntries L i root ci.ht).filter fun je =>
        some je.2 ≠ canonEntry (L.take (jcs.getD i L.length)) i root ci.ht je.1).card := by
  set jc := jcs.getD i L.length
  set Wc := wordOfMchg S (L.take jc) i ci
  set NC : Finset (ℕ × (ByteArray × Digest)) :=
    (reachEntries L i root ci.ht).filter fun je => some je.2 ≠ canonEntry (L.take jc) i root ci.ht je.1
  have hrow : ∀ p ∈ Finset.range (2 ^ ci.ht), ∀ r ∈ logSnap S L caps jcs i p, r ≠ Wc p →
      ∃ pe ∈ NC, pe.1 = p ∧ S.padRow ci ((qb pe.2.1).drop (mchgLeafPad i)) = r := by
    intro p hp r hr hne
    rw [logSnap_root S hci hroot] at hr
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hr
    rcases hr with rfl | ⟨pe, ⟨hpeR, hpe1⟩, rfl⟩
    · exact absurd rfl hne
    · refine ⟨pe, Finset.mem_filter.mpr ⟨hpeR, ?_⟩, hpe1, rfl⟩
      intro hcan
      apply hne
      unfold Wc wordOfMchg leafBytesMchg
      simp only [hroot, Option.bind_some, Nat.mod_eq_of_lt (Finset.mem_range.mp hp)]
      rw [← hpe1, ← hcan]; rfl
  refine ⟨?_, ?_⟩
  · have hbad_sub : ((Finset.range (2 ^ ci.ht)).filter fun p =>
        ∃ r ∈ logSnap S L caps jcs i p, r ≠ Wc p) ⊆ NC.image Prod.fst := by
      intro p hp
      obtain ⟨hpR, r, hr, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨pe, hpeNC, hpe1, _⟩ := hrow p hpR r hr hne
      exact Finset.mem_image.mpr ⟨pe, hpeNC, hpe1⟩
    exact (Finset.card_le_card hbad_sub).trans Finset.card_image_le
  · have hcard_p : ∀ p ∈ Finset.range (2 ^ ci.ht),
        (logSnap S L caps jcs i p).card ≤ 1 + (NC.filter fun pe => pe.1 = p).card := by
      intro p hp
      have hsub : logSnap S L caps jcs i p ⊆ insert (Wc p) ((NC.filter fun pe => pe.1 = p).image
          fun pe => S.padRow ci ((qb pe.2.1).drop (mchgLeafPad i))) := by
        intro r hr
        by_cases hre : r = Wc p
        · exact hre ▸ Finset.mem_insert_self _ _
        · obtain ⟨pe, hpeNC, hpe1, rfl⟩ := hrow p hp r hr hre
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pe, Finset.mem_filter.mpr ⟨hpeNC, hpe1⟩, rfl⟩)
      calc (logSnap S L caps jcs i p).card
          ≤ (insert (Wc p) ((NC.filter fun pe => pe.1 = p).image
              fun pe => S.padRow ci ((qb pe.2.1).drop (mchgLeafPad i)))).card := Finset.card_le_card hsub
        _ ≤ ((NC.filter fun pe => pe.1 = p).image
              fun pe => S.padRow ci ((qb pe.2.1).drop (mchgLeafPad i))).card + 1 := Finset.card_insert_le _ _
        _ ≤ (NC.filter fun pe => pe.1 = p).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = 1 + (NC.filter fun pe => pe.1 = p).card := Nat.add_comm _ _
    have hsum_disj : ∑ p ∈ Finset.range (2 ^ ci.ht), (NC.filter fun pe => pe.1 = p).card ≤ NC.card := by
      rw [← Finset.card_biUnion (fun p₁ _ p₂ _ hne => Finset.disjoint_left.mpr fun pe h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
    calc ∑ p ∈ Finset.range (2 ^ ci.ht), (logSnap S L caps jcs i p).card
        ≤ ∑ p ∈ Finset.range (2 ^ ci.ht), (1 + (NC.filter fun pe => pe.1 = p).card) :=
          Finset.sum_le_sum hcard_p
      _ = 2 ^ ci.ht + ∑ p ∈ Finset.range (2 ^ ci.ht), (NC.filter fun pe => pe.1 = p).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ ≤ 2 ^ ci.ht + NC.card := Nat.add_le_add_left hsum_disj _

/-- Positions below `2^H` inside the subtree of `(d₀, j₀)`: at most `2^k`, `k = H − d₀`. -/
theorem card_range_div_eq_le (n k j₀ : ℕ) :
    ((Finset.range n).filter fun p => p / 2 ^ k = j₀).card ≤ 2 ^ k := by
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  calc ((Finset.range n).filter fun p => p / 2 ^ k = j₀).card ≤ (Finset.range (2 ^ k)).card := by
        refine Finset.card_le_card_of_injOn (fun p => p % 2 ^ k) (fun p _ => ?_) ?_
        · exact Finset.mem_range.mpr (Nat.mod_lt _ hpos)
        · intro p₁ h₁ p₂ h₂ heq
          have e₁ := (Finset.mem_filter.mp h₁).2
          have e₂ := (Finset.mem_filter.mp h₂).2
          have d₁ := Nat.div_add_mod p₁ (2 ^ k)
          have d₂ := Nat.div_add_mod p₂ (2 ^ k)
          simp only at heq
          rw [e₁] at d₁; rw [e₂] at d₂
          omega
    _ = 2 ^ k := Finset.card_range _

/-- **L1.** The ambiguity of each tree is at most its hit weight (the uncapped content of a′ `snapOK_logSnap`).
Note for S5/S6: `mchgHitLeaves` sums over all depths, the `31 B` ones included (weights up to `2^22`), while
`BadHitK` caps only depths below `31 B`; L1 is used together with `¬ BadTop` (no hit at a `31 B` depth). -/
theorem rootAmb_le_hitLeaves (S : Scheme) {L : Log} (hfb : ¬ FullBad L) {caps : List CapI} {jcs : List ℕ}
    (hc : CapsMchgOK S L caps jcs) (i : ℕ) :
    (rootAmb S L caps jcs i).1 ≤ mchgHitLeaves i L ∧ (rootAmb S L caps jcs i).2 ≤ mchgHitLeaves i L := by
  cases hci : caps[i]? with
  | none => simp [rootAmb, hci]
  | some ci =>
    rw [rootAmb_some S hci]
    obtain ⟨hjlen, hclen, hall⟩ := hc
    obtain ⟨hht, -, -, hjle, hrb⟩ := hall i ci hci
    have hi3 : i < 3 := by
      have hi : i < caps.length := (List.getElem?_eq_some_iff.mp hci).1; omega
    cases hroot : ci.cap[0]? with
    | none =>
      simp only [logSnap_noRoot S hci hroot, Finset.mem_singleton, Finset.card_singleton, exists_eq_left,
        ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one, Nat.sub_self]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some root =>
      obtain ⟨h1, h2⟩ := logSnap_amb_le_nc S (L := L) (jcs := jcs) hci hroot
      have htake : L.take L.length = L := List.take_length
      have hNC := card_nonCanon_le_hits hfb hi3 hjle le_rfl root
        (fun e he he2 hR => hrb root hroot e (htake ▸ he) he2 hR) ci.ht (hht ▸ le_rfl)
      rw [htake] at hNC
      have hH : ((List.range ci.ht).map fun k => mchgHits i (k + 1) L * 2 ^ (ci.ht - (k + 1))).sum =
          mchgHitLeaves i L := by rw [hht]; rfl
      rw [hH] at hNC
      exact ⟨h1.trans hNC, by dsimp only; omega⟩
/-- The log snapshot is valid at its own ambiguity (replaces a′ `snapOK_logSnap` as used by the potential). -/
theorem snapOKθ_logSnap (S : Scheme) {L : Log} {caps : List CapI} {jcs : List ℕ}
    {h : List Ev} (hal : AlignMchg S L caps jcs h) (hc : CapsMchgOK S L caps jcs) :
    SnapOKθ (rootAmb S L caps jcs) h (logSnap S L caps jcs) := by
  intro i ht wd W hcom
  rw [hal, List.getElem?_map, List.getElem?_zipIdx] at hcom
  cases hci : caps[i]? with
  | none => rw [hci] at hcom; simp at hcom
  | some ci =>
    rw [hci] at hcom
    simp only [Option.map_some, Nat.zero_add, Option.some.injEq, Prod.mk.injEq] at hcom
    obtain ⟨rfl, rfl, rfl⟩ := hcom
    rw [rootAmb_some S hci]
    refine ⟨?_, le_rfl, by dsimp only; omega⟩
    intro p r hr
    cases hroot : ci.cap[0]? with
    | none =>
      rw [logSnap_noRoot S hci hroot, Finset.mem_singleton] at hr
      rw [hr]; exact wellShaped_wordOfMchg S _ i ci p
    | some root =>
      rw [logSnap_root S hci hroot] at hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact wellShaped_wordOfMchg S _ i ci p
      · obtain ⟨pe, _, rfl⟩ := Finset.mem_image.mp hr
        exact S.length_padRow ci _
/-- **L4.** Ambiguity only grows along the log (commitments frozen inside `L`). -/
theorem rootAmb_mono (S : Scheme) {L suf : Log} {caps : List CapI} {jcs : List ℕ}
    (hc : CapsMchgOK S L caps jcs) :
    rootAmb S L caps jcs ≤ rootAmb S (L ++ suf) caps jcs := by
  intro i
  cases hci : caps[i]? with
  | none => simp [rootAmb, hci]
  | some ci =>
    rw [rootAmb_some S hci, rootAmb_some S hci, wordOfMchg_append S hc hci]
    refine Prod.mk_le_mk.mpr ⟨Finset.card_le_card fun p hp => ?_, Nat.sub_le_sub_right
      (Finset.sum_le_sum fun p _ => Finset.card_le_card (logSnap_mono S hc i p)) _⟩
    obtain ⟨hpR, r, hr, hne⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpR, r, logSnap_mono S hc i p hr, hne⟩

/-- Proof helper: extending the commitment list (new commitments appended) does not lower any node ambiguity:
an old commitment keeps its component, a new one starts from `(0, 0)`. -/
theorem rootAmb_prefix_le (S : Scheme) (L : Log) {caps caps' : List CapI} {jcs jcs' : List ℕ}
    (hc : caps <+: caps') (hj : jcs <+: jcs') (hlen : jcs.length = caps.length) :
    rootAmb S L caps jcs ≤ rootAmb S L caps' jcs' := by
  intro i
  cases hci : caps[i]? with
  | none =>
    simp only [rootAmb, hci]
    exact Prod.le_def.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some ci =>
    have hi : i < caps.length := (List.getElem?_eq_some_iff.mp hci).1
    obtain ⟨tc, rfl⟩ := hc
    obtain ⟨tj, rfl⟩ := hj
    have hci' : (caps ++ tc)[i]? = some ci := by rw [List.getElem?_append_left hi]; exact hci
    have hgd : (jcs ++ tj).getD i L.length = jcs.getD i L.length := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    have hsnap : ∀ p, logSnap S L (caps ++ tc) (jcs ++ tj) i p = logSnap S L caps jcs i p := by
      intro p; simp only [logSnap, hci, hci', hgd]
    rw [rootAmb_some S hci, rootAmb_some S hci']
    simp only [hsnap, hgd, le_refl]

/-- **L2.** U1 lifted to `rootAmb`: a step targeted at no committed root leaves the ambiguity unchanged. -/
theorem rootAmb_snoc_of_not_targeted (S : Scheme) {L : Log} {q : ByteArray} {a : Digest}
    {caps : List CapI} {jcs : List ℕ} (hc : CapsMchgOK S L caps jcs)
    (h0 : IsRootQ q → ∀ (i : ℕ) (ci : CapI) (root : Digest), caps[i]? = some ci → ci.cap[0]? = some root → a ≠ root)
    (hT : ∀ (i : ℕ) (ci : CapI) (root : Digest), caps[i]? = some ci → ci.cap[0]? = some root → ¬ TargetedAt L i root q a) :
    rootAmb S (L ++ [(q, a)]) caps jcs = rootAmb S L caps jcs := by
  funext i
  exact rootAmb_snoc_eq_at S hc i fun ci root hci hroot => ⟨fun hq => h0 hq i ci root hci hroot, hT i ci root hci hroot⟩
/-- **L3.** U2b lifted to `rootAmb`: a step at `(tree, d₀, j₀)` raises the ambiguous positions of `tree` by at most
`2^(H − d₀)` and changes no other tree's ambiguity. Note for S5/S6: only the FIRST component is bounded per step;
the excess-row component can jump by more than `2^(H − d₀)` and is bounded only globally (L1 under `¬ BadHitK`). -/
theorem rootAmb_snoc_pos_le (S : Scheme) {L : Log} {q : ByteArray} {a : Digest}
    {caps : List CapI} {jcs : List ℕ} (hc : CapsMchgOK S L caps jcs)
    {isInt : Bool} {tree d₀ j₀ : ℕ} (hm : mchgMeta q = some (isInt, tree, d₀, j₀, mchgBytes tree d₀)) (hd₀ : 1 ≤ d₀) :
    (rootAmb S (L ++ [(q, a)]) caps jcs tree).1 ≤ (rootAmb S L caps jcs tree).1 + 2 ^ (mchgTreeHt tree - d₀) ∧
    ∀ i ≠ tree, rootAmb S (L ++ [(q, a)]) caps jcs i = rootAmb S L caps jcs i := by
  refine ⟨?_, fun i hi => rootAmb_snoc_eq_at S hc i fun ci root _ _ => ⟨fun ⟨b, t, j, bw, hq⟩ => ?_, ?_⟩⟩
  · -- the tree of the step
    cases hci : caps[tree]? with
    | none => simp [rootAmb, hci]
    | some ci =>
      rw [rootAmb_some S hci, rootAmb_some S hci, wordOfMchg_append S hc hci]
      dsimp only
      obtain ⟨hht, -⟩ := hc.2.2 tree ci hci
      set W := wordOfMchg S (L.take (jcs.getD tree L.length)) tree ci
      have hsub : ((Finset.range (2 ^ ci.ht)).filter fun p =>
          ∃ r ∈ logSnap S (L ++ [(q, a)]) caps jcs tree p, r ≠ W p) ⊆
          ((Finset.range (2 ^ ci.ht)).filter fun p => ∃ r ∈ logSnap S L caps jcs tree p, r ≠ W p) ∪
          ((Finset.range (2 ^ ci.ht)).filter fun p => p / 2 ^ (ci.ht - d₀) = j₀) := by
        intro p hp
        obtain ⟨hpR, r, hr, hne⟩ := Finset.mem_filter.mp hp
        by_cases hold : r ∈ logSnap S L caps jcs tree p
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, r, hold, hne⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpR, ?_⟩)
          cases hroot : ci.cap[0]? with
          | none =>
            rw [logSnap_noRoot S hci hroot, Finset.mem_singleton] at hr
            exact absurd (hr.trans (wordOfMchg_append S hc hci ▸ rfl)) hne
          | some root =>
            rw [logSnap_root S hci hroot, wordOfMchg_append S hc hci] at hr
            rcases Finset.mem_insert.mp hr with rfl | hr
            · exact absurd rfl hne
            obtain ⟨pe, hpe, rfl⟩ := Finset.mem_image.mp hr
            obtain ⟨hpeR, hpe1⟩ := Finset.mem_filter.mp hpe
            have hpe_new : pe ∉ reachEntries L tree root ci.ht := fun hpo => hold (by
              rw [logSnap_root S hci hroot]
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pe, Finset.mem_filter.mpr ⟨hpo, hpe1⟩, rfl⟩))
            have := (reachEntries_snoc_sub hm hd₀ ci.ht pe hpeR hpe_new).2
            rwa [hpe1] at this
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_left (card_range_div_eq_le _ _ _) _
        _ = _ := by rw [hht]
  · have h := hm.symm.trans hq
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    omega
  · rintro ⟨isInt', d, j, -, hm', -⟩
    have h := hm.symm.trans hm'
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact hi h.2.1.symm
end RootAmb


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
structure MchgNodeInv (S : Scheme) (modeX : S.Stmt → BipMode) (offs : ℕ → List ℕ) (L : Log) (j : ℕ)
    (I : MchgNI S) : Prop where
  /-- Reachable at the node's own ambiguity in the current log. -/
  hA : AReachθ (rootAmb S L I.caps I.jcs) (S.P I.x) [] [] I.h I.σs
  hP : (S.P I.x).after I.h = some I.p
  hAl : AlignMchg S L I.caps I.jcs I.h
  hCaps : CapsMchgOK S L I.caps I.jcs
  hCapSep : ∀ i ci, I.caps[i]? = some ci →
    ∃ k < L.length, k = I.jcs.getD i L.length ∧ ∃ ek, L[k]? = some ek ∧
      ∀ v ∈ ci.cap, ∃ o ∈ offs (ek.1.size - 32), v = win ek.1 (32 + o)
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

/-- Move steps preserve `AReachθ θ`, `after`, `AlignMchg`, `CapsMchgOK` (against `L.take j`), and `jcs ≤ j`. -/
private theorem mchgMoveSteps_inv {θ : Amb} {S : Scheme} {modeX : S.Stmt → BipMode}
    (hProg : MchgProgOK S modeX) {L : Log} {j : ℕ} (hj : j ≤ L.length) {x : S.Stmt}
    (hvx : ValidStmt S x) (hmx : modeX x = .mchg)
    {s₁ s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S (L.take j) j x s₁ s₂) :
    ∀ {σs₁ : List Snap},
      AReachθ θ (S.P x) [] [] s₁.2.1 σs₁ →
      (S.P x).after s₁.2.1 = some s₁.1 →
      AlignMchg S (L.take j) s₁.2.2.1 s₁.2.2.2.1 s₁.2.1 →
      CapsMchgOK S (L.take j) s₁.2.2.1 s₁.2.2.2.1 →
      (∀ i < s₁.2.2.1.length, s₁.2.2.2.1.getD i (L.take j).length ≤ j) →
      AReachθ θ (S.P x) [] [] s₂.2.1 (if s₁.2.2.2.2 = s₂.2.2.2.2 then σs₁ else []) ∧
      (S.P x).after s₂.2.1 = some s₂.1 ∧
      AlignMchg S (L.take j) s₂.2.2.1 s₂.2.2.2.1 s₂.2.1 ∧
      CapsMchgOK S (L.take j) s₂.2.2.1 s₂.2.2.2.1 ∧
      (∀ i < s₂.2.2.1.length, s₂.2.2.2.1.getD i (L.take j).length ≤ j) ∧
      (s₁.2.2.2.2 ≠ s₂.2.2.2.2 → s₂.2.1 ≠ [] ∧ EndsMove s₂.2.1 ∧ trailingSamples s₂.2.1 = []) := by
  have mchgMoveSteps_len_le : ∀ {s₁ s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes},
      MchgMoveSteps S (L.take j) j x s₁ s₂ → s₂.2.2.2.2.length ≤ s₁.2.2.2.2.length := by
    intro s₁ s₂ hs
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl => exact le_rfl
    | head hstep _ ih => exact le_trans ih (Nat.le_of_lt (mchgMoveStep_len_lt hstep))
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
    have hstep_ok : AReachθ θ (S.P x) [] [] b.2.1 [] ∧ (S.P x).after b.2.1 = some b.1 ∧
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
        obtain ⟨hi3, hht, hcap0, hlb, _⟩ := hProg.hCommitShape x hvx hmx θ h σs₁ ht w k hA hP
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
            exact ⟨hci_ht, hci_lv, hci_lb, le_rfl, fun _ _ e he _ _ => by rwa [List.take_take, min_self]⟩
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
    · have h2A' : AReachθ θ (S.P x) [] [] s₂.2.1 [] := by simpa [hbe] using h2A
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
private theorem mchgMoveSteps_D {θ : Amb} {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {Pre : List Ev → Prop} {Post : Bool → List Ev → Prop} {εmax : ENNReal}
    (AS : ASpecAt θ (S.P x) Pre Post εmax)
    {s₁ s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x s₁ s₂) :
    ∀ {σs₁ : List Snap},
      AReachθ θ (S.P x) [] [] s₁.2.1 σs₁ →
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
    have hb : AReachθ θ (S.P x) [] [] b.2.1 [] ∧ (S.P x).after b.2.1 = some b.1 ∧ AS.D [] b.2.1 [] := by
      cases hstep with
      | read _ =>
        exact ⟨hA.read _ hP, by rw [after_snoc hP]; simp [VerifierProgram.after], AS.read _ hA hP hD⟩
      | @commit ht w _ _ _ _ _ _ =>
        exact ⟨hA.commit _ hP (wellShaped_wordOfMchg S Lc _ _),
          by rw [after_snoc hP]; simp [VerifierProgram.after],
          AS.commit _ hA hP (wellShaped_wordOfMchg S Lc _ _) hD⟩
    have hres := ih hb.1 hb.2.1 hb.2.2
    split_ifs at hres <;> exact hres

/-- An MCHG node's history is a node history: empty (a seed) or ending at its challenge. -/
theorem isNodeMchg_nodeHist {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log} {j : ℕ} {I : MchgNI S}
    (hN : IsNodeMchg S modeX L j I) : NodeHist I.h := by
  cases hN with
  | seed => exact Or.inl rfl
  | child =>
    unfold childMchgNI
    split_ifs <;> exact Or.inr ⟨_, _, rfl⟩

/-- Every `IsNodeMchg` node in a good log satisfies `MchgNodeInv`. -/
theorem nodeMchg_inv {S : Scheme} {modeX : S.Stmt → BipMode}
    (hProg : MchgProgOK S modeX) {offs : ℕ → List ℕ} (hCm : MoveCapsOK S offs) {L : Log} (hfb : ¬ FullBad L)
    (hrc : ¬ BadRootCap offs L)
    {j : ℕ} {I : MchgNI S} (hN : IsNodeMchg S modeX L j I) :
    MchgNodeInv S modeX offs L j I := by
  induction hN with
  | @seed r j a₀ st x hv hm hr h0 hq hcap =>
    refine ⟨AReachθ.nil, after_nil _, rfl, ⟨rfl, by show 0 ≤ 3; omega, fun _ _ h => by simp [seedMchgNI] at h⟩,
      fun _ _ h => by simp [seedMchgNI] at h, fun _ h => by simp [seedMchgNI] at h,
      ⟨rfl, rfl, fun h => absurd rfl h, fun _ hk => by simp [seedMchgNI] at hk, fun _ hk => by simp [seedMchgNI] at hk⟩⟩
  | @child i j I qi ai a msg k' h' caps' jcs' hI hij hi hq hcap hb ih =>
    have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
    have hlen_take : (L.take j).length = j := by rw [List.length_take]; exact Nat.min_eq_left (by omega)
    have hpre : L.take j <+: L := List.take_prefix _ _
    obtain ⟨suf, hsuf⟩ := hpre
    have hfb_j : ¬ FullBad (L.take j) := not_fullBad_of_append (hsuf ▸ hfb)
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
      refine ⟨hht, hlv, hlb, hj_le, fun root hroot e he he2 hR => ?_⟩
      have heL : e ∈ L := List.mem_of_mem_take he
      have h1 := hrb root hroot e heL he2 hR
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
      have hθj : rootAmb S (L.take j) I.caps I.jcs ≤ rootAmb S L I.caps I.jcs := by
        have h1 := rootAmb_mono S (suf := suf) hCaps_j; rwa [hsuf] at h1
      have hSnap : SnapOKθ (rootAmb S L I.caps I.jcs) I.h (logSnap S (L.take j) I.caps I.jcs) :=
        (snapOKθ_logSnap S hAl_j hCaps_j).mono hθj
      have hA' : AReachθ (rootAmb S L I.caps I.jcs) (S.P I.x) [] [] (I.h ++ [.sample (S.chal a)])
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
          AReachθ (rootAmb S L I.caps I.jcs) (S.P I.x) [] [] h0 σs0 ∧ (S.P I.x).after h0 = some p0 ∧
          AlignMchg S (L.take j) I.caps I.jcs h0 ∧
          (p0 = I.p ∧ h0 = I.h ∨ ∃ i ps kq rows, I.p = .query i ps kq ∧ p0 = kq rows ∧ h0 = I.h ++ [.query rows]) ∧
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
            Or.inr ⟨i_q, ps_q, k_q, rows, rfl, rfl, rfl⟩, hsteps⟩
        | _ =>
          rw [hIp] at hb
          exact ⟨I.p, I.h, I.σs, ih.hA, ih.hP, hAl_j, Or.inl ⟨hIp, rfl⟩, by simpa [hIp] using hb⟩
      obtain ⟨p0, h0, σs0, h0A, h0P, h0Al, h0st, hsteps⟩ := hstart
      have hnewcap := hCm ih.hP (isNodeMchg_nodeHist hI) h0st hsteps
      obtain ⟨hmA, hmP, hmAl, hmC, hmJ, hmEnd⟩ :=
        mchgMoveSteps_inv hProg (by omega) hvx hmx hsteps h0A h0P h0Al hCaps_j hJcs_j
      rw [ite_eq_right hmsg] at hmA
      obtain ⟨_, _, hmTrail⟩ := hmEnd hmsg
      have hSnap : SnapOKθ (rootAmb S (L.take j) caps' jcs') h' (logSnap S (L.take j) caps' jcs') :=
        snapOKθ_logSnap S hmAl hmC
      have hP' : (S.P I.x).after (h' ++ [.sample (S.chal a)]) = some (k' (S.chal a)) := by
        rw [after_snoc hmP]; simp [VerifierProgram.after]
      have hAl_L : AlignMchg S L caps' jcs' h' := by
        have h1 := alignMchg_append (L := L.take j) (L₂ := suf) hmAl hmC.1
          (fun idx hidx => (hmJ idx hidx).trans_eq hlen_take.symm)
        rwa [hsuf] at h1
      have hAl' : AlignMchg S L caps' jcs' (h' ++ [.sample (S.chal a)]) := by
        unfold AlignMchg; rw [commits_append, hAl_L]; simp [commits]
      -- Track whether `idx < I.caps.length` (old cap) or new cap created in `hsteps`
      have hpre_caps : I.caps <+: caps' ∧ I.jcs <+: jcs' ∧
          (∀ idx', I.caps.length ≤ idx' → idx' < caps'.length →
            jcs'.getD idx' L.length = j) := by
        clear hmA hmP hmAl hmC hmJ hmEnd hSnap hP' hAl_L hAl' hnewcap
        have hjlen0 : I.jcs.length = I.caps.length := ih.hCaps.1
        generalize hs1 : (p0, h0, I.caps, I.jcs, msg) = s₁ at hsteps
        generalize hs2 : (VerifierProgram.sample k', h', caps', jcs', ([] : Bytes)) = s₂ at hsteps
        have hgen : ∀ (a b : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes),
            MchgMoveSteps S (L.take j) j I.x a b → a.2.2.2.1.length = a.2.2.1.length →
            a.2.2.1 <+: b.2.2.1 ∧ a.2.2.2.1 <+: b.2.2.2.1 ∧
            b.2.2.2.1.length = b.2.2.1.length ∧
            ∀ idx', a.2.2.1.length ≤ idx' → idx' < b.2.2.1.length →
              b.2.2.2.1.getD idx' L.length = j := by
          intro a b hst
          induction hst using Relation.ReflTransGen.head_induction_on with
          | refl => intro hl; exact ⟨List.prefix_refl _, List.prefix_refl _, hl, fun _ h1 h2 => by omega⟩
          | head hst1 _ ih1 =>
            intro hl
            cases hst1 with
            | @read k h caps jcs msg' hlen =>
              exact ih1 hl
            | @commit ht w k h caps jcs msg' hlen =>
              dsimp only at hl
              obtain ⟨p1, p2, hl', hall⟩ := ih1 (by simp [hl])
              refine ⟨(List.prefix_append caps _).trans p1, (List.prefix_append jcs _).trans p2, hl', ?_⟩
              intro idx' hge hlt
              dsimp only at hge
              by_cases heq : idx' = caps.length
              · subst heq
                obtain ⟨t2, ht2⟩ := p2
                rw [List.getD_eq_getElem?_getD, ← ht2,
                  List.getElem?_append_left (by simp [hl]),
                  List.getElem?_append_right (by omega), hl, Nat.sub_self]
                rfl
              · exact hall idx' (by dsimp only; simp only [List.length_append, List.length_singleton]; omega) hlt
        have h := hgen _ _ hsteps (by rw [← hs1]; exact hjlen0)
        rw [← hs1, ← hs2] at h
        exact ⟨h.1, h.2.1, h.2.2.2⟩
      -- Prove `hCapSep'` and `CapsMchgOK S L caps' jcs'`!
      have hCapSep' : ∀ idx ci, caps'[idx]? = some ci →
          ∃ k < L.length, k = jcs'.getD idx L.length ∧ ∃ ek, L[k]? = some ek ∧
            ∀ v ∈ ci.cap, ∃ o ∈ offs (ek.1.size - 32), v = win ek.1 (32 + o) := by
        intro idx ci hci
        have hidx : idx < caps'.length := (List.getElem?_eq_some_iff.mp hci).1
        have hji : idx < jcs'.length := by rw [hmC.1]; exact hidx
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
        · have hjeq := hnew_jcs idx (by omega) hidx
          refine ⟨j, hj, hjeq.symm, (toQ (ai.toList ++ msg), a), hq, fun v hv => ?_⟩
          have hmem : ci ∈ caps'.drop I.caps.length := by
            obtain ⟨tc, htc⟩ := hp_caps
            rw [← htc, List.drop_left]
            rw [← htc, List.getElem?_append_right (by omega)] at hci
            exact List.mem_of_getElem? hci
          obtain ⟨-, hv'⟩ := hnewcap ci hmem
          obtain ⟨o, ho, rfl⟩ := hv' v hv
          refine ⟨o, by simpa using ho, ?_⟩
          rw [win_toQ]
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
          refine ⟨hht, hlv, hlb, le_trans hle (by rw [hsuf]; omega), fun root hroot e he he2 hR => ?_⟩
          have htk1 : (L.take j ++ suf).take (jcs'[idx]'hji) = L.take (jcs'[idx]'hji) := by
            rw [List.take_append_of_le_length (by rw [hlen_take]; exact hle), List.take_take, Nat.min_eq_left hle]
          rw [htk1]
          rcases List.mem_append.mp he with he_j | he_suf
          · have h2 := hrb root hroot e he_j he2 hR
            rwa [List.take_take, Nat.min_eq_left hle] at h2
          · exfalso
            obtain ⟨k, hkL, hk_eq, ek, hLk, hwin⟩ := hCapSep' idx ci hci
            rw [List.getD_eq_getElem _ _ hji] at hk_eq
            have hkj : k ≤ j := hk_eq ▸ hle
            obtain ⟨s_idx, hs_idx, hs_get⟩ := List.mem_iff_getElem.mp he_suf
            have hget_e : L[j + s_idx]? = some e := by
              rw [← hsuf, List.getElem?_append_right (by rw [hlen_take]; omega), hlen_take,
                Nat.add_sub_cancel_left, List.getElem?_eq_getElem hs_idx, hs_get]
            obtain ⟨o, ho, hwo⟩ := hwin root (List.mem_of_getElem? hroot)
            have hkL' : k < L.length := hkL
            have hjs : j + s_idx < L.length := (List.getElem?_eq_some_iff.mp hget_e).1
            have e1 : L[k] = ek := (List.getElem?_eq_some_iff.mp hLk).2
            have e2 : L[j + s_idx] = e := (List.getElem?_eq_some_iff.mp hget_e).2
            exact hrc ⟨k, j + s_idx, by omega, hjs, by rw [e2]; exact hR, o, by rw [e1]; exact ho,
              by rw [e1, e2, he2]; exact hwo⟩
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
      obtain ⟨hp_caps0, hp_jcs0, -⟩ := hpre_caps
      have hθle : rootAmb S L I.caps I.jcs ≤ rootAmb S L caps' jcs' :=
        rootAmb_prefix_le S L hp_caps0 hp_jcs0 ih.hCaps.1
      have hθj : rootAmb S (L.take j) caps' jcs' ≤ rootAmb S L caps' jcs' := by
        have h1 := rootAmb_mono S (suf := suf) hmC; rwa [hsuf] at h1
      have hA' : AReachθ (rootAmb S L caps' jcs') (S.P I.x) [] [] (h' ++ [.sample (S.chal a)])
          [logSnap S (L.take j) caps' jcs'] :=
        (hmA.mono hθle).sample (logSnap S (L.take j) caps' jcs') (S.chal a) hmP (by simpa using hSnap.mono hθj)
      exact ⟨hc_eq ▸ hA', hc_eq ▸ hP', hc_eq ▸ hAl', hc_eq ▸ hCaps_L, hc_eq ▸ hCapSep',
        hc_eq ▸ hJcs_L, hChain'⟩

open Classical in
/-- Every multi-opening accepted by `openAllBip S .mchg` at an `IsNodeMchg` node satisfies `AnsOK I.h I.σs`. -/
theorem openAllMchg_ansOK {S : Scheme} {modeX : S.Stmt → BipMode}
    (hNoFS : NoMerkleFS S modeX) (hProg : MchgProgOK S modeX)
    {L : Log} (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hret : ¬ BadRetro S modeX L)
    {j : ℕ} {I : MchgNI S} {offs : ℕ → List ℕ} (hN : IsNodeMchg S modeX L j I) (hInv : MchgNodeInv S modeX offs L j I)
    {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram Bool} (hIp : I.p = .query i ps k)
    {ci : CapI} (hci : I.caps[i]? = some ci) {body rest : Bytes} {rows : List (List K)}
    (hopen : (openAllBip S .mchg i ci ps body).runLog L = some (some (rows, rest))) :
    AnsOK I.h I.σs i ps rows := by
  obtain ⟨hvx, hmx⟩ := isNodeMchg_mode hN
  have hP : (S.P I.x).after I.h = some (.query i ps k) := hIp ▸ hInv.hP
  obtain ⟨hi3, hi_com, hps_len, hcs_len, hpow0, hpos_eq⟩ :=
    hProg.hQueryShape I.x hvx hmx _ I.h I.σs i ps k hInv.hA hP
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
  refine openOneMchg_mem_snap (modeX := modeX) hfb h28 hret hci hi3 hht hlv hlb (by omega) hgj_nonMchg
    (fun root hroot e he he2 hR => by
      have h1 := hrb root hroot e he he2 hR
      have htk : L.take (I.jcs.getD i L.length) = (L.take gj).take (I.jcs.getD i L.length) := by
        rw [List.take_take, Nat.min_eq_left hjc_le_gj]
      rw [htk] at h1; exact List.mem_of_mem_take h1)
    hopen1 ?_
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

/-- Main on-potential bad event (`BadMain`), under the cap offsets `offs` of the certificate's message format:
full collisions and target hits, P17 tag-0 collisions, top-band MCHG hits, truncated MCHG retroactive
second-preimages, an MCHG root query answering a cap digest (`BadRootCap`), or a 64-byte query answering a cap
digest (`CapHit`). -/
def BadMain (S : Scheme) (modeX : S.Stmt → BipMode) (offs : ℕ → List ℕ) (L : Log) : Prop :=
  FullBad L ∨ BadP17 L ∨ BadTop L ∨ BadRetro S modeX L ∨ BadRootCap offs L ∨ CapHit offs L

theorem not_badMain_nil (S : Scheme) (modeX : S.Stmt → BipMode) (offs : ℕ → List ℕ) :
    ¬ BadMain S modeX offs [] := by
  rintro (h | h | h | h | h | h)
  · exact not_fullBad_nil h
  · exact not_badP17_nil h
  · exact not_badTop_nil h
  · exact not_badRetro_nil S modeX h
  · exact not_badRootCap_nil offs h
  · exact not_capHit_nil offs h

theorem not_badMain_of_append {S : Scheme} {modeX : S.Stmt → BipMode} {offs : ℕ → List ℕ} {L suf : Log}
    (h : ¬ BadMain S modeX offs (L ++ suf)) : ¬ BadMain S modeX offs L := by
  rintro (h1 | h2 | h3 | h4 | h5 | h6)
  · exact not_fullBad_of_append (fun hf => h (Or.inl hf)) h1
  · exact not_badP17_of_append (fun hp => h (Or.inr (Or.inl hp))) h2
  · exact not_badTop_of_append (fun ht => h (Or.inr (Or.inr (Or.inl ht)))) h3
  · exact not_badRetro_of_append (fun hr => h (Or.inr (Or.inr (Or.inr (Or.inl hr))))) h4
  · exact not_badRootCap_of_append (fun hr => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))) h5
  · exact not_capHit_of_append (fun hr => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))) h6

/-- Unified knowledge certificate combining a legacy P17 `KCert` (`modeX x = .tag228`) with an
adaptive multi-valued θ-family `ASpecFam` (`modeX x = .mchg`) whose witness extractor is `SameNQ`-compatible. -/
structure KCertMchg (S : Scheme) (modeX : S.Stmt → BipMode) (R : Digest → Wit → Prop) where
  K0 : KCert S R
  εM : ℝ≥0
  εM_lt_one : εM < 1
  PostM : S.Stmt → Bool → List Ev → Prop
  specM : ∀ x, ValidStmt S x → modeX x = .mchg →
    ASpecFam (S.P x) (fun h => h = []) (PostM x) (εM : ENNReal)
  extM : Digest → S.Stmt → List Ev → Wit
  extractM : ∀ {c x h_act h_rep}, S.preOk c x = true → ValidStmt S x → modeX x = .mchg →
    SameNQ h_act h_rep → PostM x true h_rep → R c (extM c x h_act)
  /-- The cap offsets of node messages, by message length (the format walker's table). -/
  capOffs : ℕ → List ℕ
  /-- At most `capN` cap digests in one message. -/
  capN : ℕ
  capOffs_le : ∀ n, (capOffs n).length ≤ capN
  /-- At most `mchgCapNMax = 124` cap digests a message: the root row's bound (`mchgRootRowOKMC`); the tag-0 row
  (`arith_mchg_tag0`) would admit up to 204. -/
  capN_le : capN ≤ mchgCapNMax
  /-- Node messages append caps below their height with digests at `capOffs` (`Scheme.CapsOK`, the P17 reading). -/
  capsOK : S.CapsOK capOffs
  /-- MCHG move runs, after any opening rows, append caps the same way (`MoveCapsOK`). -/
  capsMchg : MoveCapsOK S capOffs

/-- **Hit ambiguity of a log**: per tree, its hit weight `mchgHitLeaves` in both components. L1
(`rootAmb_le_hitLeaves`) puts the ambiguity of every node's snapshot below it, so it is the budget the bank pays for. -/
noncomputable def ambOfLog (L : Log) : Amb := fun i => (mchgHitLeaves i L, mchgHitLeaves i L)

/-- **The bank of mean charging**: `(logCap − |L|)·mchgX (ambOfLog L)`, the escape excess of the log's hit ambiguity
reserved once for each query still to come. Every oracle step releases one `mchgX (ambOfLog L)`; a hit raises the
multiplier, which the node row's bank term pays. -/
noncomputable def bankMchg (L : Log) : ℝ≥0 :=
  ((logCap - L.length : ℕ) : ℝ≥0) * (mchgX (ambOfLog L)).toNNReal

variable {S : Scheme} {R : Digest → Wit → Prop} (modeX : S.Stmt → BipMode)

/-- Continuation predicate for an MCHG node (`I.p` is `.sample`). -/
def ContMchg (I : MchgNI S) : Prop := ∃ k, I.p = .sample k

open Classical in
/-- Group term of an MCHG node: the family member at the node's ambiguity in the current log,
`(S (rootAmb S L I.caps I.jcs)).V [] I.h I.σs`, projected to `ℝ≥0`. -/
noncomputable def gtermMchg (K : KCertMchg S modeX R) (L : Log) (I : MchgNI S) : ℝ≥0 :=
  if h : ValidStmt S I.x ∧ modeX I.x = .mchg then
    (((K.specM I.x h.1 h.2).S (rootAmb S L I.caps I.jcs)).V [] I.h I.σs).toNNReal
  else 0

open Classical in
noncomputable def contribMchg (K : KCertMchg S modeX R) (L : Log) (j : ℕ) (I : MchgNI S) : ℝ≥0 :=
  if ContMchg I ∧ ∃ e, L[j]? = some e ∧ toQ e.2.toList ∈ L.map Prod.fst then 0 else gtermMchg modeX K L I

theorem contribMchg_le_gterm (K : KCertMchg S modeX R) (L : Log) (j : ℕ) (I : MchgNI S) :
    contribMchg modeX K L j I ≤ gtermMchg modeX K L I := by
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

open Classical in
/-- **Budget ratio of the node at `j`** from log `L` to log `L'`: `mchgM` at its ambiguity in `L'` over `mchgM` at its
ambiguity in `L` (`1` where `j` is no node). By the ratio law (`ASpecFam.raise`) and L4 its term rises at most by
this factor. -/
noncomputable def ratioMchg (L L' : Log) (j : ℕ) : ℝ≥0 :=
  if h : ∃ I, IsNodeMchg S modeX L j I then
    (mchgM (rootAmb S L' h.choose.caps h.choose.jcs) / mchgM (rootAmb S L h.choose.caps h.choose.jcs)).toNNReal
  else 1

theorem tdropMchg_le (K : KCertMchg S modeX R) (L : Log) (q : ByteArray) (j : ℕ) :
    tdropMchg modeX K L q j ≤ termMchg modeX K L j := by
  unfold tdropMchg; split_ifs <;> simp

/-- Proof helper: by the ratio law (`ASpecFam.raise`), a node's group term at a larger ambiguity is at most the
budget ratio times its old term. -/
theorem gtermMchg_le_ratio (K : KCertMchg S modeX R) {L L' : Log} (I : MchgNI S)
    (hθ : rootAmb S L I.caps I.jcs ≤ rootAmb S L' I.caps I.jcs) :
    gtermMchg modeX K L' I ≤
      (mchgM (rootAmb S L' I.caps I.jcs) / mchgM (rootAmb S L I.caps I.jcs)).toNNReal * gtermMchg modeX K L I := by
  unfold gtermMchg
  split_ifs with h
  · set F := K.specM I.x h.1 h.2
    set θ := rootAmb S L I.caps I.jcs
    set θ' := rootAmb S L' I.caps I.jcs
    have hr := F.raise θ θ' hθ [] I.h I.σs
    have hV : (F.S θ).V [] I.h I.σs ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((F.S θ).le_one _ _ _)
    have hM0 : mchgM θ ≠ 0 := (zero_lt_one.trans_le (Lvm6.Whir.one_le_mchgM _)).ne'
    have hMt : mchgM θ ≠ ⊤ := Lvm6.Whir.mchgM_ne_top _
    have hMt' : mchgM θ' ≠ ⊤ := Lvm6.Whir.mchgM_ne_top _
    rw [← ENNReal.toNNReal_mul]
    refine ENNReal.toNNReal_mono (ENNReal.mul_ne_top (ENNReal.div_ne_top hMt' hM0) hV) ?_
    rw [mul_comm, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hMt), mul_comm,
      mul_comm ((F.S θ).V [] I.h I.σs)]
    exact hr
  · simp

/-- Proof helper: the budget ratio is at least `1` (`mchgM` is monotone and node ambiguity only grows). -/
theorem one_le_mchgM_div {θ θ' : Amb} (hθ : θ ≤ θ') : 1 ≤ (mchgM θ' / mchgM θ).toNNReal := by
  have hM0 : mchgM θ ≠ 0 := (zero_lt_one.trans_le (Lvm6.Whir.one_le_mchgM _)).ne'
  have h1 : (1 : ENNReal) ≤ mchgM θ' / mchgM θ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl (Lvm6.Whir.mchgM_ne_top _)), one_mul]
    exact Lvm6.Whir.mchgM_mono hθ
  have h2 := ENNReal.toNNReal_mono (ENNReal.div_ne_top (Lvm6.Whir.mchgM_ne_top _) hM0) h1
  rwa [ENNReal.toNNReal_one] at h2

/-- An old term either is dropped (its challenge is the new query) or rises at most by its budget ratio. -/
theorem termMchg_old (K : KCertMchg S modeX R) (hProg : MchgProgOK S modeX) {L : Log} {q : ByteArray}
    {a : Digest} (hfb : ¬ FullBad (L ++ [(q, a)])) (hrc : ¬ BadRootCap K.capOffs L)
    (hq : q ∉ L.map Prod.fst) {j : ℕ} (hj : j < L.length) :
    termMchg modeX K (L ++ [(q, a)]) j + tdropMchg modeX K L q j ≤
      ratioMchg modeX L (L ++ [(q, a)]) j * termMchg modeX K L j := by
  classical
  have hfbL := not_fullBad_of_append hfb
  by_cases hn : ∃ I, IsNodeMchg S modeX L j I
  · obtain ⟨I, hI⟩ := hn
    have hI' : IsNodeMchg S modeX (L ++ [(q, a)]) j I := (isNodeMchg_append S modeX hj I).mpr hI
    have hInv := nodeMchg_inv hProg K.capsMchg hfbL hrc hI
    have hθ : rootAmb S L I.caps I.jcs ≤ rootAmb S (L ++ [(q, a)]) I.caps I.jcs := rootAmb_mono S hInv.hCaps
    have hratio : ratioMchg modeX L (L ++ [(q, a)]) j =
        (mchgM (rootAmb S (L ++ [(q, a)]) I.caps I.jcs) / mchgM (rootAmb S L I.caps I.jcs)).toNNReal := by
      unfold ratioMchg
      rw [dite_eq_left ⟨I, hI⟩, isNodeMchg_unique hfbL (Exists.choose_spec ⟨I, hI⟩) hI]
    have hone : 1 ≤ ratioMchg modeX L (L ++ [(q, a)]) j := hratio ▸ one_le_mchgM_div hθ
    have hg : gtermMchg modeX K (L ++ [(q, a)]) I ≤ ratioMchg modeX L (L ++ [(q, a)]) j * gtermMchg modeX K L I :=
      hratio ▸ gtermMchg_le_ratio modeX K I hθ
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
        unfold contribMchg; simp only [he, Option.some.injEq, exists_eq_left']
        simp only [hc, heq, true_and, or_true, if_true, zero_add, hnm, heq ▸ hnm, if_false]
        exact le_mul_of_one_le_left (by simp) hone
      · have hex : ¬ ∃ I', IsNodeMchg S modeX L j I' ∧ ContMchg I' ∧ toQ e.2.toList = q :=
          fun ⟨_, _, _, h⟩ => heq h
        rw [ite_eq_right hex, add_zero]
        by_cases hmL : toQ e.2.toList ∈ L.map Prod.fst
        · simp only [hc, hmL, true_or, and_self, if_true]; simp
        · simp only [hc, hmL, heq, or_self, and_false, if_false]; exact hg
    · have hex : ¬ ∃ I', IsNodeMchg S modeX L j I' ∧ ContMchg I' ∧ toQ e.2.toList = q := by
        rintro ⟨I', hI'', hc', -⟩
        rw [isNodeMchg_unique hfbL hI'' hI] at hc'; exact hc hc'
      rw [ite_eq_right hex, add_zero]
      simp only [hc, false_and, if_false]; exact hg
  · have hn' : ¬ ∃ I, IsNodeMchg S modeX (L ++ [(q, a)]) j I :=
      fun ⟨I, hI⟩ => hn ⟨I, (isNodeMchg_append S modeX hj I).mp hI⟩
    rw [termMchg_of_not_node modeX K hn', termMchg_of_not_node modeX K hn]
    unfold tdropMchg
    rw [ite_eq_right (fun ⟨I, hI, _⟩ => hn ⟨I, hI⟩)]; simp

/-- The new sum of terms, plus the dropped terms, is at most the ratio-weighted old terms plus the new node's term. -/
theorem sumTMchg_good (K : KCertMchg S modeX R) (hProg : MchgProgOK S modeX) {L : Log} {q : ByteArray}
    {a : Digest} (hfb : ¬ FullBad (L ++ [(q, a)])) (hrc : ¬ BadRootCap K.capOffs L)
    (hq : q ∉ L.map Prod.fst) :
    sumTMchg modeX K (L ++ [(q, a)]) + ∑ j ∈ Finset.range L.length, tdropMchg modeX K L q j ≤
      ∑ j ∈ Finset.range L.length, ratioMchg modeX L (L ++ [(q, a)]) j * termMchg modeX K L j +
        termMchg modeX K (L ++ [(q, a)]) L.length := by
  unfold sumTMchg
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, add_right_comm,
    ← Finset.sum_add_distrib]
  exact add_le_add (Finset.sum_le_sum fun j hj =>
    termMchg_old modeX K hProg hfb hrc hq (Finset.mem_range.mp hj)) le_rfl

/-- A node's ambiguity is at most the log's hit ambiguity. -/
theorem rootAmb_le_ambOfLog (S : Scheme) {L : Log} (hfb : ¬ FullBad L) {caps : List CapI} {jcs : List ℕ}
    (hc : CapsMchgOK S L caps jcs) : rootAmb S L caps jcs ≤ ambOfLog L := by
  intro i
  exact Prod.le_def.mpr (rootAmb_le_hitLeaves S hfb hc i)

/-- An answer that changes no node ambiguity leaves the ratio at `1`. -/
theorem ratioMchg_eq_one (L L' : Log) (j : ℕ)
    (h : ∀ I, IsNodeMchg S modeX L j I → rootAmb S L' I.caps I.jcs = rootAmb S L I.caps I.jcs) :
    ratioMchg modeX L L' j = 1 := by
  unfold ratioMchg
  split_ifs with hN
  · rw [h _ hN.choose_spec, ENNReal.div_self (zero_lt_one.trans_le (Lvm6.Whir.one_le_mchgM _)).ne'
      (Lvm6.Whir.mchgM_ne_top _), ENNReal.toNNReal_one]
  · rfl

open Classical in
/-- Unified potential for `VBip` (zeroed out on `BadOff`, `1` on `BadMain`, else P17 + MCHG + `PTop` + the bank
`bankMchg`). -/
noncomputable def μMchg (K : KCertMchg S modeX R) (L : Log) : ℝ≥0 :=
  if BadOff L then 0
  else if BadMain S modeX K.capOffs L then 1
  else sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L

/-- Per-query drift ceiling of the MCHG unified potential (`≤ 2047 · 2^-139` when `εM, ε0 ≤ 2023 · 2^-139` and the
full-digest charge is `≤ 24 · 2^-139`). -/
noncomputable def εFSMchg (K : KCertMchg S modeX R) : ℝ≥0 :=
  max (max (K.K0.ε + K.K0.εB) K.εM + (fullBadCount : ℝ≥0) / 2 ^ 256)
    (2046 * (2 : ℝ≥0)⁻¹ ^ 139)

/-- Proof helper: `x ≤ ⌈x/d⌉·d` for the ceiling `(x + d − 1)/d`. -/
theorem le_ceilDiv_mul (x d : ℕ) (hd : 0 < d) : x ≤ (x + d - 1) / d * d := by
  have h1 := Nat.div_add_mod (x + d - 1) d
  have h2 := Nat.mod_lt (x + d - 1) hd
  rw [Nat.mul_comm] at h1
  generalize (x + d - 1) / d * d = P at h1 ⊢
  omega

/-- Proof helper: the real content of a decided node row, abstract over its naturals. -/
theorem unpack_core {w a n s b R Lm Y T l' B1 B2 : ℕ} (ha : 0 < a) (hn : 0 < n)
    (h1 : ((a + s) ^ w - a ^ w) * 2 ^ 240 ≤ a ^ w * 2 ^ (8 * b + 2))
    (h2 : ((n + s) ^ w - n ^ w) * 2 ^ 240 ≤ n ^ w * 2 ^ (8 * b + 2))
    (hr : 2 ^ 139 * R * ((a + s) ^ w * (n + Y) ^ w - a ^ w * n ^ w) ≤ a ^ w * n ^ w * 2 ^ (8 * b))
    (hc1 : T * ((a + s) ^ w - a ^ w) * 2 ^ 240 * 2 ^ 139 ≤ B1 * (2 ^ 64 * n ^ w * 2 ^ (8 * b + 2)))
    (hc2 : T * (w + 2) * l' * ((n + s) ^ w - n ^ w) * 2 ^ 240 * 2 ^ 139 ≤ B2 * (2 ^ 192 * n ^ w * 2 ^ (8 * b + 2)))
    (hbank : 24 + (B1 + B2) + 1 ≤ 2046)
    (hret : 2 ^ 139 * R * Lm ≤ (2046 - 24 - (B1 + B2) - 1) * 2 ^ (8 * b)) (L2 : ℝ≥0) (hL : L2 = 2 ^ 240) :
    let A : ℝ≥0 := a; let Nn : ℝ≥0 := n; let S : ℝ≥0 := s; let q : ℝ≥0 := (2 : ℝ≥0) ^ (8 * b)
    let β₁ : ℝ≥0 := (((A + S) / A) ^ w - 1) * (L2 / 4) / q
    let β₂ : ℝ≥0 := (((Nn + S) / Nn) ^ w - 1) * (L2 / 4) / q
    let ρ : ℝ≥0 := ((A + S) / A) ^ w * ((Nn + (Y : ℝ≥0)) / Nn) ^ w
    β₁ ≤ 1 ∧ β₂ ≤ 1 ∧
      ((3 * 2 ^ 120 : ℕ) : ℝ≥0) / 2 ^ 256 + (T : ℝ≥0) / 2 ^ 64 * (A / Nn) ^ w * β₁ +
          (T : ℝ≥0) / 2 ^ 64 * (((w + 2) * l' : ℕ) : ℝ≥0) / 2 ^ 128 * β₂ +
          ((R * Lm : ℕ) : ℝ≥0) / q + (R : ℝ≥0) / q * (ρ - 1) ≤
        2046 * (2 : ℝ≥0)⁻¹ ^ 139 := by
  intro A Nn S q β₁ β₂ ρ
  subst hL
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hAw : (0 : ℝ) < (a : ℝ) ^ w := pow_pos haR w
  have hNw : (0 : ℝ) < (n : ℝ) ^ w := pow_pos hnR w
  have hqR : (0 : ℝ) < (2 : ℝ) ^ (8 * b) := by positivity
  have hle_a : a ^ w ≤ (a + s) ^ w := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  have hle_n : n ^ w ≤ (n + s) ^ w := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  have hle_r : a ^ w * n ^ w ≤ (a + s) ^ w * (n + Y) ^ w :=
    Nat.mul_le_mul hle_a (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  -- real casts of the row facts
  have h1R : (((a + s : ℕ) : ℝ) ^ w - (a : ℝ) ^ w) * 2 ^ 240 ≤ (a : ℝ) ^ w * (4 * 2 ^ (8 * b)) := by
    have := (Nat.cast_le (α := ℝ)).mpr h1; push_cast [Nat.cast_sub hle_a] at this
    rw [pow_add] at this; push_cast; linarith
  have h2R : (((n + s : ℕ) : ℝ) ^ w - (n : ℝ) ^ w) * 2 ^ 240 ≤ (n : ℝ) ^ w * (4 * 2 ^ (8 * b)) := by
    have := (Nat.cast_le (α := ℝ)).mpr h2; push_cast [Nat.cast_sub hle_n] at this
    rw [pow_add] at this; push_cast; linarith
  have hrR : 2 ^ 139 * (R : ℝ) * (((a + s : ℕ) : ℝ) ^ w * ((n + Y : ℕ) : ℝ) ^ w - (a : ℝ) ^ w * (n : ℝ) ^ w) ≤
      (a : ℝ) ^ w * (n : ℝ) ^ w * 2 ^ (8 * b) := by
    have := (Nat.cast_le (α := ℝ)).mpr hr; push_cast [Nat.cast_sub hle_r] at this; push_cast; linarith
  have hc1R : (T : ℝ) * (((a + s : ℕ) : ℝ) ^ w - (a : ℝ) ^ w) * 2 ^ 240 * 2 ^ 139 ≤
      B1 * (2 ^ 64 * (n : ℝ) ^ w * (4 * 2 ^ (8 * b))) := by
    have := (Nat.cast_le (α := ℝ)).mpr hc1; push_cast [Nat.cast_sub hle_a] at this
    rw [pow_add] at this; push_cast; linarith
  have hc2R : (T : ℝ) * ((w : ℝ) + 2) * l' * (((n + s : ℕ) : ℝ) ^ w - (n : ℝ) ^ w) * 2 ^ 240 * 2 ^ 139 ≤
      B2 * (2 ^ 192 * (n : ℝ) ^ w * (4 * 2 ^ (8 * b))) := by
    have := (Nat.cast_le (α := ℝ)).mpr hc2; push_cast [Nat.cast_sub hle_n] at this
    rw [pow_add] at this; push_cast; linarith
  have hB : B1 + B2 ≤ 2021 := by omega
  have hretR : 2 ^ 139 * (R : ℝ) * Lm ≤ (2021 - ((B1 : ℝ) + B2)) * 2 ^ (8 * b) := by
    have := (Nat.cast_le (α := ℝ)).mpr hret
    rw [show 2046 - 24 - (B1 + B2) - 1 = 2021 - (B1 + B2) by omega] at this
    push_cast [Nat.cast_sub hB] at this; linarith
  -- the NNReal pieces as reals
  have hgeA : (1 : ℝ≥0) ≤ ((A + S) / A) ^ w :=
    one_le_pow₀ ((one_le_div (by positivity)).mpr le_self_add)
  have hgeN : (1 : ℝ≥0) ≤ ((Nn + S) / Nn) ^ w :=
    one_le_pow₀ ((one_le_div (by positivity)).mpr le_self_add)
  have hgeρ : (1 : ℝ≥0) ≤ ρ :=
    one_le_mul hgeA (one_le_pow₀ ((one_le_div (by positivity)).mpr le_self_add))
  have eA : ((((A + S) / A) ^ w : ℝ≥0) : ℝ) = ((a + s : ℕ) : ℝ) ^ w / (a : ℝ) ^ w := by
    simp only [A, S]; push_cast; rw [div_pow]
  have eN : ((((Nn + S) / Nn) ^ w : ℝ≥0) : ℝ) = ((n + s : ℕ) : ℝ) ^ w / (n : ℝ) ^ w := by
    simp only [Nn, S]; push_cast; rw [div_pow]
  have eρ : ((ρ : ℝ≥0) : ℝ) = ((a + s : ℕ) : ℝ) ^ w * ((n + Y : ℕ) : ℝ) ^ w / ((a : ℝ) ^ w * (n : ℝ) ^ w) := by
    simp only [ρ, A, S, Nn]; push_cast; rw [div_pow, div_pow]; field_simp
  have eβ₁ : ((β₁ : ℝ≥0) : ℝ) = (((a + s : ℕ) : ℝ) ^ w - (a : ℝ) ^ w) * 2 ^ 240 / ((a : ℝ) ^ w * (4 * 2 ^ (8 * b))) := by
    simp only [β₁, q]; rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hgeA, eA]; push_cast
    field_simp
  have eβ₂ : ((β₂ : ℝ≥0) : ℝ) = (((n + s : ℕ) : ℝ) ^ w - (n : ℝ) ^ w) * 2 ^ 240 / ((n : ℝ) ^ w * (4 * 2 ^ (8 * b))) := by
    simp only [β₂, q]; rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hgeN, eN]; push_cast
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, eβ₁, NNReal.coe_one, div_le_one (by positivity)]; exact h1R
  · rw [← NNReal.coe_le_coe, eβ₂, NNReal.coe_one, div_le_one (by positivity)]; exact h2R
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_sub hgeρ, eβ₁, eβ₂, eρ]
    simp only [A, Nn, q]
    push_cast
    push_cast at h1R h2R hrR hc1R hc2R
    have hQ : (0 : ℝ) < 2 ^ (8 * b) := hqR
    have e2 : (T : ℝ) / 2 ^ 64 * ((a : ℝ) / n) ^ w * ((((a : ℝ) + s) ^ w - (a : ℝ) ^ w) * 2 ^ 240 /
        ((a : ℝ) ^ w * (4 * 2 ^ (8 * b)))) =
        (T : ℝ) * (((a : ℝ) + s) ^ w - (a : ℝ) ^ w) * 2 ^ 240 / (2 ^ 64 * (n : ℝ) ^ w * (4 * 2 ^ (8 * b))) := by
      rw [div_pow]; field_simp
    have t2 : (T : ℝ) * (((a : ℝ) + s) ^ w - (a : ℝ) ^ w) * 2 ^ 240 / (2 ^ 64 * (n : ℝ) ^ w * (4 * 2 ^ (8 * b))) ≤
        B1 * (2 : ℝ)⁻¹ ^ 139 := by
      rw [div_le_iff₀ (by positivity)]; linear_combination (2 : ℝ)⁻¹ ^ 139 * hc1R
    have e3 : (T : ℝ) / 2 ^ 64 * (((w : ℝ) + 2) * l') / 2 ^ 128 * ((((n : ℝ) + s) ^ w - (n : ℝ) ^ w) * 2 ^ 240 /
        ((n : ℝ) ^ w * (4 * 2 ^ (8 * b)))) =
        (T : ℝ) * ((w : ℝ) + 2) * l' * (((n : ℝ) + s) ^ w - (n : ℝ) ^ w) * 2 ^ 240 /
          (2 ^ 192 * (n : ℝ) ^ w * (4 * 2 ^ (8 * b))) := by
      field_simp
    have t3 : (T : ℝ) * ((w : ℝ) + 2) * l' * (((n : ℝ) + s) ^ w - (n : ℝ) ^ w) * 2 ^ 240 /
          (2 ^ 192 * (n : ℝ) ^ w * (4 * 2 ^ (8 * b))) ≤ B2 * (2 : ℝ)⁻¹ ^ 139 := by
      rw [div_le_iff₀ (by positivity)]; linear_combination (2 : ℝ)⁻¹ ^ 139 * hc2R
    have t4 : (R : ℝ) * Lm / 2 ^ (8 * b) ≤ (2021 - ((B1 : ℝ) + B2)) * (2 : ℝ)⁻¹ ^ 139 := by
      rw [div_le_iff₀ hQ]; linear_combination (2 : ℝ)⁻¹ ^ 139 * hretR
    have e5 : (R : ℝ) / 2 ^ (8 * b) * (((a : ℝ) + s) ^ w * ((n : ℝ) + Y) ^ w / ((a : ℝ) ^ w * (n : ℝ) ^ w) - 1) =
        (R : ℝ) * (((a : ℝ) + s) ^ w * ((n : ℝ) + Y) ^ w - (a : ℝ) ^ w * (n : ℝ) ^ w) /
          ((a : ℝ) ^ w * (n : ℝ) ^ w * 2 ^ (8 * b)) := by
      field_simp
    have t5 : (R : ℝ) * (((a : ℝ) + s) ^ w * ((n : ℝ) + Y) ^ w - (a : ℝ) ^ w * (n : ℝ) ^ w) /
          ((a : ℝ) ^ w * (n : ℝ) ^ w * 2 ^ (8 * b)) ≤ (2 : ℝ)⁻¹ ^ 139 := by
      rw [div_le_iff₀ (by positivity)]; linear_combination (2 : ℝ)⁻¹ ^ 139 * hrR
    rw [e2, e3, e5]
    have t1 : (3987683987354747618711421180841033728 : ℝ) / 2 ^ 256 = 24 * (2 : ℝ)⁻¹ ^ 139 := by norm_num
    rw [t1]
    linarith [t2, t3, t4, t5]

/-- **The node row, unpacked** (S1-5 deliverable): at a truncated depth `(i, d)` of the schedule the decided row
`mchgNodeRowOK i d` is the real inequality the truncated case of `muMchg_step` consumes through
`Lvm.Bank.node_drift_abstract`. Here `q = 2^(8b)` (`b = mchgBytes i d`), `φ, ψ` are the first-term and row-term hit
factors at span `s = mchgSpan i d`, `β₁, β₂` their bank rates with `logCap²/4 ≥ t·(logCap − t − 1)` (this is where
the row's `2^240 = logCap²` is tied to the contract), `ρ` is the rise factor of `ratioMchg_le_rise`, and the five
summands are: full-digest charge, the two bank terms `ε₁β₁ + ε₂β₂` (`mchgEps1/2 i`), the retro charge
`R·L_max/q` and the rise charge `R/q·(ρ − 1)` (`R = mchgRMaxMC i d`, `L_max = mchgLMax i d`). -/
theorem mchgNodeRow_unpack {i d : ℕ} (hi : i < 3) (hd1 : 1 ≤ d) (hdH : d ≤ whirH i) (hb : mchgBytes i d < 31)
    (hrow : mchgNodeRowOK i d = true) :
    let w := whirW i
    let a : ℝ≥0 := ((whirA i - 1 : ℕ) : ℝ≥0)
    let n : ℝ≥0 := ((2 ^ whirH i : ℕ) : ℝ≥0)
    let s : ℝ≥0 := ((mchgSpan i d : ℕ) : ℝ≥0)
    let q : ℝ≥0 := (2 : ℝ≥0) ^ (8 * mchgBytes i d)
    let β₁ : ℝ≥0 := (((a + s) / a) ^ w - 1) * ((logCap : ℝ≥0) * logCap / 4) / q
    let β₂ : ℝ≥0 := (((n + s) / n) ^ w - 1) * ((logCap : ℝ≥0) * logCap / 4) / q
    let ρ : ℝ≥0 := ((a + s) / a) ^ w * ((n + ((mchgYMax i : ℕ) : ℝ≥0)) / n) ^ w
    β₁ ≤ 1 ∧ β₂ ≤ 1 ∧
      (fullBadCount : ℝ≥0) / 2 ^ 256 + (mchgEps1 i).toNNReal * β₁ + (mchgEps2 i).toNNReal * β₂ +
          ((mchgRMaxMC i d * mchgLMax i d : ℕ) : ℝ≥0) / q + ((mchgRMaxMC i d : ℕ) : ℝ≥0) / q * (ρ - 1) ≤
        2046 * (2 : ℝ≥0)⁻¹ ^ 139 := by
  have hrow' := hrow
  unfold mchgNodeRowOK mchgNodeRowAt at hrow'
  rw [if_neg (by omega)] at hrow'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow'
  obtain ⟨⟨⟨hβ, hrise⟩, hbank⟩, hret⟩ := hrow'
  unfold mchgBetaAt at hβ
  unfold mchgRiseAt at hrise
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hβ hrise
  unfold mchgBankU at hbank hret
  simp only [fullBadU, oodSamples] at hbank hret
  have ha : 0 < whirA i - 1 := by interval_cases i <;> decide
  have hn : 0 < 2 ^ whirH i := by positivity
  have core := unpack_core (Y := mchgYMax i) (Lm := mchgLMax i d) ha hn hβ.1 hβ.2 hrise
    (le_ceilDiv_mul _ _ (by positivity)) (le_ceilDiv_mul _ _ (by positivity)) hbank hret
    ((logCap : ℝ≥0) * logCap) (by exact_mod_cast logCap_sq)
  have hn0 : ((2 ^ whirH i : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  have heps1 : (mchgEps1 i).toNNReal = ((queryT.getD i 0 : ℕ) : ℝ≥0) / 2 ^ 64 *
      (((whirA i - 1 : ℕ) : ℝ≥0) / ((2 ^ whirH i : ℕ) : ℝ≥0)) ^ whirW i := by
    unfold mchgEps1 Lvm6.Whir.thrP
    simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_div, ENNReal.toNNReal_pow, ENNReal.toNNReal_natCast,
      ENNReal.toNNReal_ofNat]
    rfl
  have heps2 : (mchgEps2 i).toNNReal = ((queryT.getD i 0 : ℕ) : ℝ≥0) / 2 ^ 64 *
      (((whirW i + 2) * nextList i : ℕ) : ℝ≥0) / 2 ^ 128 := by
    unfold mchgEps2 Lvm6.Whir.thrP
    simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_div, ENNReal.toNNReal_pow, ENNReal.toNNReal_natCast,
      ENNReal.toNNReal_ofNat]
    rfl
  obtain ⟨c1, c2, c3⟩ := core
  refine ⟨c1, c2, ?_⟩
  rw [heps1, heps2, show (fullBadCount : ℝ≥0) = ((3 * 2 ^ 120 : ℕ) : ℝ≥0) from rfl]
  exact c3


theorem muMchg_empty (K : KCertMchg S modeX R) : μMchg modeX K [] = 0 := by
  unfold μMchg
  rw [ite_eq_right not_badOff_nil, ite_eq_right (not_badMain_nil S modeX K.capOffs)]
  have hx : mchgX (ambOfLog []) = 0 := by
    have h0 : ambOfLog [] = fun _ => (0, 0) := by
      funext i; simp [ambOfLog, mchgHitLeaves, mchgHits_nil]
    rw [h0]; exact Lvm6.Whir.mchgX_zero
  simp [sumTP17, sumTMchg, mTop, bankMchg, hx]

theorem muMchg_lt_one {K : KCertMchg S modeX R} {L : Log} (hoff : ¬ BadOff L) (h : μMchg modeX K L < 1) :
    ¬ BadMain S modeX K.capOffs L ∧ sumTP17 modeX K.K0 L < 1 ∧ sumTMchg modeX K L < 1 := by
  unfold μMchg at h
  rw [ite_eq_right hoff] at h
  by_cases hm : BadMain S modeX K.capOffs L
  · rw [ite_eq_left hm] at h; exact absurd h (lt_irrefl _)
  · rw [ite_eq_right hm] at h
    exact ⟨hm, lt_of_le_of_lt (le_trans (le_trans le_self_add le_self_add) le_self_add) h,
      lt_of_le_of_lt (le_trans (le_trans le_add_self le_self_add) le_self_add) h⟩

/-- A step that is a hit step of tree `i` at no depth leaves the hit weight of tree `i` unchanged. -/
theorem mchgHitLeaves_snoc_of_not_hit (i : ℕ) (L : Log) (q : ByteArray) (a : Digest)
    (h : ∀ d, ¬ isMchgHitAt L i d q a) : mchgHitLeaves i (L ++ [(q, a)]) = mchgHitLeaves i L := by
  unfold mchgHitLeaves
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [mchgHits_snoc, if_neg (h _), add_zero]

/-- Proof helper: raising one summand of a weighted range sum by one. -/
private theorem sum_range_bump (n d : ℕ) (g c : ℕ → ℕ) :
    ((List.range n).map fun k => (g k + if k + 1 = d then 1 else 0) * c k).sum =
      ((List.range n).map fun k => g k * c k).sum + if 1 ≤ d ∧ d ≤ n then c (d - 1) else 0 := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hd : n + 1 = d
    · subst hd
      rw [if_neg (show ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) by omega), if_pos rfl,
        if_pos (show 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 by omega), Nat.add_sub_cancel]
      ring
    · rw [if_neg hd, add_zero]
      by_cases h2 : 1 ≤ d ∧ d ≤ n
      · rw [if_pos h2, if_pos ⟨h2.1, by omega⟩]; ring
      · rw [if_neg h2, if_neg (by omega)]; ring

/-- A hit step at `(tree, d)` adds exactly the span `mchgSpan tree d` to the hit weight of `tree` (and, by
`mchgHitLeaves_snoc_of_not_hit`, nothing to any other tree, since a query has one `mchgMeta`). -/
theorem mchgHitLeaves_snoc_hit {L : Log} {q : ByteArray} {a : Digest} {tree d : ℕ} (htr : tree < 3) (hd1 : 1 ≤ d)
    (hdH : d ≤ mchgTreeHt tree) (hhit : isMchgHitAt L tree d q a) :
    mchgHitLeaves tree (L ++ [(q, a)]) = mchgHitLeaves tree L + mchgSpan tree d := by
  have huniq : ∀ d', isMchgHitAt L tree d' q a ↔ d' = d := by
    intro d'
    refine ⟨fun h' => ?_, fun h' => h' ▸ hhit⟩
    obtain ⟨i1, j1, hm1, -⟩ := h'
    obtain ⟨i2, j2, hm2, -⟩ := hhit
    rw [hm1] at hm2
    simp only [Option.some.injEq, Prod.mk.injEq] at hm2
    exact hm2.2.2.1
  unfold mchgHitLeaves
  have hcongr : ((List.range (mchgTreeHt tree)).map fun k =>
      mchgHits tree (k + 1) (L ++ [(q, a)]) * 2 ^ (mchgTreeHt tree - (k + 1))) =
      ((List.range (mchgTreeHt tree)).map fun k =>
      (mchgHits tree (k + 1) L + if k + 1 = d then 1 else 0) * 2 ^ (mchgTreeHt tree - (k + 1))) := by
    refine List.map_congr_left fun k _ => ?_
    rw [mchgHits_snoc]
    congr 2
    by_cases hk : k + 1 = d
    · rw [if_pos ((huniq _).mpr hk), if_pos hk]
    · rw [if_neg (fun h => hk ((huniq _).mp h)), if_neg hk]
  rw [hcongr, sum_range_bump (mchgTreeHt tree) d (fun k => mchgHits tree (k + 1) L)
    (fun k => 2 ^ (mchgTreeHt tree - (k + 1))), if_pos ⟨hd1, hdH⟩]
  unfold mchgSpan
  rw [whirH_eq_mchgTreeHt tree htr, Nat.sub_add_cancel hd1]

/-- Off `BadOff` and `BadTop`, within `logCap` steps, the hit weight of tree `i` is at most `mchgYMax i` (the hit
caps at the truncated depths; no hit at a `31 B` depth). -/
theorem mchgHitLeaves_le_yMax {i : ℕ} (hi : i < 3) {L : Log} (hL : L.length ≤ logCap) (hoff : ¬ BadOff L)
    (h28 : ¬ BadTop L) : mchgHitLeaves i L ≤ mchgYMax i := by
  unfold mchgHitLeaves mchgYMax mchgSpan
  rw [whirH_eq_mchgTreeHt i hi]
  refine List.sum_le_sum fun k hk => ?_
  have hk' : k < mchgTreeHt i := List.mem_range.mp hk
  exact Nat.mul_le_mul_right _ (mchgHits_le_capAt hL hoff h28 hi (by omega) (by omega))


/-- Proof helper: a step that is not a root query adds no root cap hit. -/
theorem not_badRootCap_snoc_of_not_root {offs : ℕ → List ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hrc : ¬ BadRootCap offs L) (hq : ¬ IsRootQ q) : ¬ BadRootCap offs (L ++ [(q, a)]) := by
  rintro ⟨i, j, hij, hj, hr, o, ho, he⟩
  have hj' : j < L.length + 1 := by simpa using hj
  by_cases hjl : j < L.length
  · apply hrc
    refine ⟨i, j, hij, hjl, ?_, o, ?_, ?_⟩
    · rwa [List.getElem_append_left hjl] at hr
    · rwa [List.getElem_append_left (by omega)] at ho
    · rwa [List.getElem_append_left hjl, List.getElem_append_left (by omega)] at he
  · have hjeq : j = L.length := by omega
    subst hjeq
    rw [List.getElem_append_right (le_refl _)] at hr
    simp at hr
    exact hq hr

/-- Proof helper: a query with `mchgMeta` at a depth `d₀ ≥ 1` is not a root query. -/
theorem not_isRootQ_of_meta {q : ByteArray} {isInt : Bool} {tree d₀ j₀ bw : ℕ}
    (hm : mchgMeta q = some (isInt, tree, d₀, j₀, bw)) (hd₀ : 1 ≤ d₀) : ¬ IsRootQ q := by
  rintro ⟨b, t, j', bw', h⟩
  rw [hm] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  omega

/-- The rise factor `ρ` of the node row: after a truncated node query at `(tree, d₀)` with a good new log, every
old node's ratio is at most `((a + s)/a)^w · ((n + Y)/n)^w` (`a = A − 1`, `n = 2^H`, `s = mchgSpan tree d₀`,
`Y = mchgYMax tree`): L3 bounds the first component's jump by `s`, L1 with the hit caps the second by `Y`. -/
theorem ratioMchg_le_rise (hProg : MchgProgOK S modeX) {offs : ℕ → List ℕ} (hCm : MoveCapsOK S offs)
    {L : Log} {q : ByteArray} {a : Digest} {isInt : Bool} {tree d₀ j₀ : ℕ}
    (hm : mchgMeta q = some (isInt, tree, d₀, j₀, mchgBytes tree d₀)) (hd₀ : 1 ≤ d₀) (htr : tree < 3)
    (hfb : ¬ FullBad (L ++ [(q, a)])) (h28 : ¬ BadTop (L ++ [(q, a)])) (hrc : ¬ BadRootCap offs L)
    (hoff : ¬ BadOff (L ++ [(q, a)])) (hl : L.length < logCap) (j : ℕ) :
    ratioMchg modeX L (L ++ [(q, a)]) j ≤
      ((((whirA tree - 1 + mchgSpan tree d₀ : ℕ) : ℝ≥0) / (whirA tree - 1 : ℕ)) ^ whirW tree *
        (((2 ^ whirH tree + mchgYMax tree : ℕ) : ℝ≥0) / (2 ^ whirH tree : ℕ)) ^ whirW tree) := by
  classical
  have hfbL := not_fullBad_of_append hfb
  have hnr := not_isRootQ_of_meta hm hd₀
  have ha : 0 < whirA tree - 1 := by interval_cases tree <;> decide
  have haR : ((whirA tree - 1 : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast ha.ne'
  have hnR : ((2 ^ whirH tree : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast (pow_pos (by norm_num : 0 < 2) _).ne'
  set Ca : ℝ≥0 := (((whirA tree - 1 + mchgSpan tree d₀ : ℕ) : ℝ≥0) / (whirA tree - 1 : ℕ)) ^ whirW tree with hCa
  set Cn : ℝ≥0 := (((2 ^ whirH tree + mchgYMax tree : ℕ) : ℝ≥0) / (2 ^ whirH tree : ℕ)) ^ whirW tree with hCn
  have hCa1 : 1 ≤ Ca := one_le_pow₀ ((one_le_div (pos_iff_ne_zero.mpr haR)).mpr (by exact_mod_cast Nat.le_add_right _ _))
  have hCn1 : 1 ≤ Cn := one_le_pow₀ ((one_le_div (pos_iff_ne_zero.mpr hnR)).mpr (by exact_mod_cast Nat.le_add_right _ _))
  unfold ratioMchg
  split_ifs with hN
  · have hI := hN.choose_spec
    set I := hN.choose
    have hInv := nodeMchg_inv hProg hCm hfbL hrc hI
    have hc := hInv.hCaps
    have hrc' := not_badRootCap_snoc_of_not_root (a := a) hrc hnr
    have hsep : ∀ (i : ℕ) (ci : CapI), I.caps[i]? = some ci → ∃ ek ∈ L, ∀ v ∈ ci.cap,
        ∃ o ∈ offs (ek.1.size - 32), v = win ek.1 (32 + o) := fun i ci hci => by
      obtain ⟨k, -, -, ek, hek, hv⟩ := hInv.hCapSep i ci hci
      exact ⟨ek, List.mem_of_getElem? hek, hv⟩
    have hc' : CapsMchgOK S (L ++ [(q, a)]) I.caps I.jcs := capsMchgOK_append hrc' hc hsep
    obtain ⟨h1, hrest⟩ := rootAmb_snoc_pos_le S (a := a) hc hm hd₀
    have hspan : 2 ^ (mchgTreeHt tree - d₀) = mchgSpan tree d₀ := by
      unfold mchgSpan; rw [whirH_eq_mchgTreeHt tree htr]
    rw [hspan] at h1
    have hy' : (rootAmb S (L ++ [(q, a)]) I.caps I.jcs tree).2 ≤ mchgYMax tree :=
      (rootAmb_le_hitLeaves S hfb hc' tree).2.trans
        (mchgHitLeaves_le_yMax htr (by simp only [List.length_append, List.length_singleton]; omega) hoff h28)
    have eCa : (((Lvm6.Whir.treeA tree - 1 + mchgSpan tree d₀ : ℕ) : ENNReal) / (Lvm6.Whir.treeA tree - 1 : ℕ)) ^
        Lvm6.Whir.treeW tree = (Ca : ENNReal) := by
      rw [hCa, ENNReal.coe_pow, ENNReal.coe_div haR, ENNReal.coe_natCast, ENNReal.coe_natCast]; rfl
    have eCn : Lvm6.Whir.mchgP2 tree (mchgYMax tree) = (Cn : ENNReal) := by
      unfold Lvm6.Whir.mchgP2
      rw [hCn, ENNReal.coe_pow, ENNReal.coe_div hnR, ENNReal.coe_natCast, ENNReal.coe_natCast]; rfl
    have hW : Lvm6.Whir.mchgW1 tree (rootAmb S (L ++ [(q, a)]) I.caps I.jcs tree).1 ≤
        Lvm6.Whir.mchgW1 tree (rootAmb S L I.caps I.jcs tree).1 * (Ca : ENNReal) :=
      (Lvm6.Whir.mchgW1_mono tree h1).trans ((Lvm6.Whir.mchgW1_add_le htr _ _).trans_eq (by rw [eCa]))
    have hP : Lvm6.Whir.mchgP2 tree (rootAmb S (L ++ [(q, a)]) I.caps I.jcs tree).2 ≤
        (Cn : ENNReal) * Lvm6.Whir.mchgP2 tree (rootAmb S L I.caps I.jcs tree).2 :=
      (Lvm6.Whir.mchgP2_mono tree hy').trans (eCn.le.trans
        (le_mul_of_one_le_right (by simp) (Lvm6.Whir.one_le_mchgP2 _ _)))
    have hRest : ∏ k ∈ (Finset.range 3).erase tree, (Lvm6.Whir.mchgW1 k (rootAmb S (L ++ [(q, a)]) I.caps I.jcs k).1 *
        Lvm6.Whir.mchgP2 k (rootAmb S (L ++ [(q, a)]) I.caps I.jcs k).2) =
        ∏ k ∈ (Finset.range 3).erase tree, (Lvm6.Whir.mchgW1 k (rootAmb S L I.caps I.jcs k).1 *
        Lvm6.Whir.mchgP2 k (rootAmb S L I.caps I.jcs k).2) :=
      Finset.prod_congr rfl fun k hk => by rw [hrest k (Finset.ne_of_mem_erase hk)]
    have hM : mchgM (rootAmb S (L ++ [(q, a)]) I.caps I.jcs) ≤
        ((Ca * Cn : ℝ≥0) : ENNReal) * mchgM (rootAmb S L I.caps I.jcs) := by
      rw [Lvm6.Whir.mchgM_split htr, Lvm6.Whir.mchgM_split htr (rootAmb S L I.caps I.jcs), hRest, ENNReal.coe_mul]
      calc _ ≤ (Lvm6.Whir.mchgW1 tree (rootAmb S L I.caps I.jcs tree).1 * (Ca : ENNReal)) *
            ((Cn : ENNReal) * Lvm6.Whir.mchgP2 tree (rootAmb S L I.caps I.jcs tree).2) *
            ∏ k ∈ (Finset.range 3).erase tree, (Lvm6.Whir.mchgW1 k (rootAmb S L I.caps I.jcs k).1 *
              Lvm6.Whir.mchgP2 k (rootAmb S L I.caps I.jcs k).2) := by gcongr
        _ = _ := by ring
    have hdiv : mchgM (rootAmb S (L ++ [(q, a)]) I.caps I.jcs) / mchgM (rootAmb S L I.caps I.jcs) ≤
        ((Ca * Cn : ℝ≥0) : ENNReal) := ENNReal.div_le_of_le_mul hM
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hdiv).trans_eq (ENNReal.toNNReal_coe _)
  · exact one_le_mul hCa1 hCn1

set_option maxRecDepth 4000 in
/-- The targeted count `c` of the node row: at most `mchgRMaxMC tree d₀ · 2^(8(32 − b))` answers move an old
node's ratio (U4' with the hit caps, times the `trimMchg` fibre), `b = mchgBytes tree d₀`. -/
theorem card_ratioMchg_ne_one_le (hProg : MchgProgOK S modeX) {offs : ℕ → List ℕ} (hCm : MoveCapsOK S offs)
    {L : Log} {q : ByteArray} {isInt : Bool} {tree d₀ j₀ : ℕ}
    (hm : mchgMeta q = some (isInt, tree, d₀, j₀, mchgBytes tree d₀)) (hd₀ : 1 ≤ d₀) (htr : tree < 3)
    (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hrc : ¬ BadRootCap offs L) (hoff : ¬ BadOff L)
    (hl : L.length < logCap) (j : ℕ) :
    (satisfying fun a : Digest => ratioMchg modeX L (L ++ [(q, a)]) j ≠ 1).card ≤
      mchgRMaxMC tree d₀ * 2 ^ (8 * (32 - mchgBytes tree d₀)) := by
  have hnr := not_isRootQ_of_meta hm hd₀
  have hmb := mchgMeta_bounds hm
  have hd2 : d₀ ≤ mchgTreeHt tree := hmb.2.1
  have hb24 : 24 ≤ mchgBytes tree d₀ := (mchgBytes_range htr hd2).1
  by_cases hN : ∃ I, IsNodeMchg S modeX L j I
  · have hI := hN.choose_spec
    set I := hN.choose
    have hInv := nodeMchg_inv hProg hCm hfb hrc hI
    obtain ⟨T, hT⟩ : ∃ T : Finset Digest, T = match I.caps[tree]?.bind (fun ci => ci.cap[0]?) with
      | some root => reachDigestsAt L tree root d₀ j₀
      | none => ∅ := ⟨_, rfl⟩
    have hsub : (satisfying fun a : Digest => ratioMchg modeX L (L ++ [(q, a)]) j ≠ 1) ⊆
        satisfying fun a : Digest => trimMchg (mchgBytes tree d₀) a ∈ T := by
      intro a ha
      rw [mem_satisfying] at ha ⊢
      by_contra hTa
      apply ha
      refine ratioMchg_eq_one modeX _ _ _ fun I' hI' => ?_
      rw [isNodeMchg_unique hfb hI' hI]
      funext i
      refine rootAmb_snoc_eq_at S hInv.hCaps i fun ci root hci hroot => ⟨fun hR => absurd hR hnr, ?_⟩
      rintro ⟨isInt', d, j', hd1, hm', hmem⟩
      rw [hm] at hm'
      simp only [Option.some.injEq, Prod.mk.injEq] at hm'
      obtain ⟨-, rfl, rfl, rfl, -⟩ := hm'
      apply hTa
      rw [hT]
      simp only [hci, Option.bind_some, hroot]
      exact hmem
    have hTc : T.card ≤ mchgRMaxMC tree d₀ := by
      rw [hT]
      cases hr : I.caps[tree]?.bind (fun ci => ci.cap[0]?) with
      | none => simp
      | some root =>
        exact (card_reachDigestsAt_le_hits hfb htr hd₀ hd2 root).trans
          (one_add_hits_le_rMaxMC hl.le hoff h28 htr hd2)
    calc _ ≤ (satisfying fun a : Digest => trimMchg (mchgBytes tree d₀) a ∈ T).card := Finset.card_le_card hsub
      _ ≤ T.card * 2 ^ (8 * (32 - mchgBytes tree d₀)) :=
          Multiproof.TruncatedMerkle.card_filter_mem_le (trimMchg (mchgBytes tree d₀)) T _ (card_trimMchg_fiber hb24)
      _ ≤ _ := Nat.mul_le_mul_right _ hTc
  · have h1 : ∀ a : Digest, ratioMchg modeX L (L ++ [(q, a)]) j = 1 := fun a => by
      unfold ratioMchg
      split_ifs <;> trivial
    have hempty : (satisfying fun a : Digest => ratioMchg modeX L (L ++ [(q, a)]) j ≠ 1) = ∅ := by
      ext a; simp only [mem_satisfying, h1, ne_eq, not_true_eq_false, Finset.notMem_empty]
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

private theorem arith_mchg_tag0 {N : ℕ} (hN : N ≤ mchgCapNMax) :
    ((fullBadCount + projCount + N * 2 ^ 120 : ℕ) : ℝ) ≤ 2046 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
  have hN' : (N : ℝ) ≤ 124 := by exact_mod_cast (show N ≤ 124 from hN)
  rw [projCount_eq]; unfold fullBadCount
  push_cast
  norm_num
  nlinarith [hN']


private theorem mchg_depth1_28 {tree : ℕ} (ht : tree < 3) : mchgBytes tree 1 = 31 := by
  rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide

private theorem mchgBytes_le28 {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree) :
    mchgBytes tree d ≤ 31 := by
  have hall : (List.range 3).all (fun t => (List.range (mchgTreeHt t)).all fun k =>
      decide (mchgBytes t (k + 1) ≤ 31)) = true := by decide +kernel
  have ht' := List.all_eq_true.mp hall tree (List.mem_range.mpr ht)
  have hk := List.all_eq_true.mp ht' (d - 1) (List.mem_range.mpr (by omega))
  rw [show d - 1 + 1 = d by omega, decide_eq_true_eq] at hk
  exact hk

/-- **The full-digest charge in units**: `fullBadCount = 3·2^120` answers of `2^256` are `fullBadU = 24` units of
`2^-139`. -/
theorem fullBadCount_le_units : 2 ^ 139 * fullBadCount ≤ fullBadU * 2 ^ 256 := by
  unfold fullBadCount fullBadU; norm_num

open Classical in
/-- The root-cap charge of a step in units of `2^-139`: `8·N` (`N·2^120` cap digests of `2^256`) on an MCHG root
query at `N` cap digests per message, `0` on any other query. -/
noncomputable def rootCapU (N : ℕ) (q : ByteArray) : ℕ :=
  if IsRootQ q then 8 * N else 0




private theorem toNNReal_le_of_le_one {x : ENNReal} {y : ℝ≥0} (hx : x ≤ (y : ENNReal)) :
    x.toNNReal ≤ y :=
  (ENNReal.toNNReal_mono ENNReal.coe_ne_top hx).trans_eq (ENNReal.toNNReal_coe y)

private theorem sum_toNNReal_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ENNReal)
    (hf : ∀ i ∈ s, f i ≠ ⊤) :
    ∑ i ∈ s, (f i).toNNReal = (∑ i ∈ s, f i).toNNReal :=
  (ENNReal.toNNReal_sum hf).symm


/-- **The six `BadMain` disjuncts of a fresh step**, counted apart (FullBad with CapHit, as `fullBadCap_step_frac`
counts them). -/
theorem card_badMain_snoc_le (S : Scheme) (modeX : S.Stmt → BipMode) (offs : ℕ → List ℕ) (L : Log) (q : ByteArray) :
    (satisfying fun a : Digest => BadMain S modeX offs (L ++ [(q, a)])).card ≤
      (satisfying fun a : Digest => FullBad (L ++ [(q, a)]) ∨ CapHit offs (L ++ [(q, a)])).card + (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])).card +
        (satisfying fun a : Digest => BadTop (L ++ [(q, a)])).card + (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card +
        (satisfying fun a : Digest => BadRootCap offs (L ++ [(q, a)])).card := by
  classical
  refine (Finset.card_le_card (t := satisfying (fun a : Digest => FullBad (L ++ [(q, a)]) ∨ CapHit offs (L ++ [(q, a)])) ∪
    satisfying (fun a : Digest => BadP17 (L ++ [(q, a)])) ∪ satisfying (fun a : Digest => BadTop (L ++ [(q, a)])) ∪
    satisfying (fun a : Digest => BadRetro S modeX (L ++ [(q, a)])) ∪
    satisfying (fun a : Digest => BadRootCap offs (L ++ [(q, a)]))) fun a ha => ?_).trans ?_
  · simp only [mem_satisfying, Finset.mem_union] at ha ⊢
    unfold BadMain at ha
    tauto
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact Finset.card_union_le _ _

/-- An MCHG root query is a top-band query (its digest is the untrimmed `32 B` root). -/
private theorem isTopMchg_of_isRootQ {q : ByteArray} (h : IsRootQ q) : isTopMchg q = true := by
  obtain ⟨b, tree, j, bw, hm⟩ := h
  have hb := mchgMeta_bounds hm
  unfold isTopMchg; rw [hm, hb.2.2.2.1]; simp [mchgBytes]

/-- A tag other than `0` is not a 64-byte query. -/
private theorem size_ne_64_of_qTag {q : ByteArray} (h : qTag q ≠ 0) : q.size ≠ 64 := by
  intro h64; apply h; unfold qTag; rw [h64]; rfl

/-- Proof helper: a query without `mchgMeta` is a hit step nowhere. -/
theorem noHit_of_meta_none {L : Log} {q : ByteArray} {a : Digest} (hm : mchgMeta q = none) :
    ∀ i d, 1 ≤ d → ¬ isMchgHitAt L i d q a := by
  rintro i d - ⟨_, _, hm', -⟩; rw [hm] at hm'; cases hm'

/-- Proof helper: a top-band (`31/32 B`) query is a hit step at no depth `≥ 1` unless the step is `BadTop`. -/
theorem noHit_of_top {L : Log} {q : ByteArray} {a : Digest} (htop : isTopMchg q = true)
    (h28 : ¬ BadTop (L ++ [(q, a)])) : ∀ i d, 1 ≤ d → ¬ isMchgHitAt L i d q a := by
  intro i d hd1 hhit
  have ⟨isInt, j, hm, _⟩ := hhit
  have hb := mchgMeta_bounds hm
  have hall : (List.range 3).all (fun t => (List.range (mchgTreeHt t)).all fun k =>
      decide (mchgBytes t (k + 1) ≤ 31)) = true := by decide +kernel
  have hle := List.all_eq_true.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hb.1)) (d - 1)
    (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hd1, decide_eq_true_eq] at hle
  have hge : 31 ≤ mchgBytes i d := by
    unfold isTopMchg at htop; rw [hm] at htop; simpa using htop
  exact h28 ⟨L.length, by simp, i, d, hd1, by omega, by simpa using hhit⟩

/-- Proof helper: a step that is a hit at no depth `≥ 1` leaves the hit ambiguity of the log unchanged. -/
theorem ambOfLog_snoc_eq {L : Log} {q : ByteArray} {a : Digest}
    (hnh : ∀ i d, 1 ≤ d → ¬ isMchgHitAt L i d q a) : ambOfLog (L ++ [(q, a)]) = ambOfLog L := by
  have hL : ∀ i, mchgHitLeaves i (L ++ [(q, a)]) = mchgHitLeaves i L := fun i => by
    unfold mchgHitLeaves
    congr 1
    refine List.map_congr_left fun k _ => ?_
    rw [mchgHits_snoc, if_neg (hnh i (k + 1) (by omega)), add_zero]
  funext i; simp only [ambOfLog, hL]

/-- Proof helper: on a step that is a hit nowhere, the bank keeps its multiplier and has one query fewer to come. -/
theorem bankMchg_snoc_eq {L : Log} {q : ByteArray} {a : Digest}
    (hnh : ∀ i d, 1 ≤ d → ¬ isMchgHitAt L i d q a) :
    bankMchg (L ++ [(q, a)]) = ((logCap - (L.length + 1) : ℕ) : ℝ≥0) * (mchgX (ambOfLog L)).toNNReal := by
  unfold bankMchg; rw [ambOfLog_snoc_eq hnh, List.length_append, List.length_singleton]

/-- Proof helper: one bank unit splits off (`(N − |L|)·x = (N − |L| − 1)·x + x`). -/
theorem bank_split {L : Log} (hl : L.length < logCap) (x : ℝ≥0) :
    ((logCap - (L.length + 1) : ℕ) : ℝ≥0) * x + x = ((logCap - L.length : ℕ) : ℝ≥0) * x := by
  have h : logCap - L.length = (logCap - (L.length + 1)) + 1 := by omega
  rw [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Proof helper: the escape excess of any budget is finite. -/
theorem mchgX_ne_top (θ : Amb) : mchgX θ ≠ ⊤ := by
  unfold mchgX
  refine ENNReal.sum_ne_top.mpr fun i hi => ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ?_ ?_,
    ENNReal.mul_ne_top ?_ ?_⟩
  · unfold mchgEps1 Lvm6.Whir.thrP
    exact ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp))
      (ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Lvm6.Whir.pow_treeH_cast_ne_zero i)))
  · exact ne_top_of_le_ne_top (Lvm6.Whir.mchgW1_ne_top (Finset.mem_range.mp hi) _) tsub_le_self
  · unfold mchgEps2 Lvm6.Whir.thrP
    exact ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp))
      (ENNReal.natCast_ne_top _)) (by simp)
  · exact ne_top_of_le_ne_top (Lvm6.Whir.mchgP2_ne_top _ _) tsub_le_self

/-- Proof helper: a step that is a hit nowhere and is not a root cap hit leaves every old node's ratio at `1`
(L2 with `MchgNodeInv.hCapSep`). -/
theorem ratioMchg_snoc_eq_one (K : KCertMchg S modeX R) (hProg : MchgProgOK S modeX) {L : Log} {q : ByteArray}
    {a : Digest} (hfb : ¬ FullBad L) (hrc' : ¬ BadRootCap K.capOffs (L ++ [(q, a)]))
    (hnh : ∀ i d, 1 ≤ d → ¬ isMchgHitAt L i d q a) (j : ℕ) : ratioMchg modeX L (L ++ [(q, a)]) j = 1 := by
  refine ratioMchg_eq_one modeX L _ j fun I hI => ?_
  have hInv := nodeMchg_inv hProg K.capsMchg hfb (not_badRootCap_of_append hrc') hI
  refine rootAmb_snoc_of_not_targeted S hInv.hCaps ?_ fun i ci root _ _ hT => ?_
  · intro hR i ci root hci hroot hEq
    obtain ⟨k, hk, -, ek, hek, hwin⟩ := hInv.hCapSep i ci hci
    obtain ⟨o, ho, hv⟩ := hwin root (List.mem_of_getElem? hroot)
    have e1 : L[k] = ek := (List.getElem?_eq_some_iff.mp hek).2
    apply hrc'
    refine ⟨k, L.length, by omega, by simp, ?_, o, ?_, ?_⟩
    · simpa using hR
    · rw [List.getElem_append_left hk, e1]; exact ho
    · rw [List.getElem_append_left hk, e1]; simpa [hEq] using hv
  · obtain ⟨d, hd1, hhit⟩ := isMchgHitAt_of_targetedAt hT; exact hnh i d hd1 hhit

/-- Proof helper: with every ratio `1`, the new terms plus the dropped ones are at most the old sum plus the new
node's term. -/
theorem sumTMchg_snoc_le_of_one (K : KCertMchg S modeX R) (hProg : MchgProgOK S modeX) {L : Log} {q : ByteArray}
    {a : Digest} (hfb : ¬ FullBad (L ++ [(q, a)])) (hrc : ¬ BadRootCap K.capOffs L) (hq : q ∉ L.map Prod.fst)
    (hr : ∀ j, ratioMchg modeX L (L ++ [(q, a)]) j = 1) :
    sumTMchg modeX K (L ++ [(q, a)]) + ∑ j ∈ Finset.range L.length, tdropMchg modeX K L q j ≤
      sumTMchg modeX K L + termMchg modeX K (L ++ [(q, a)]) L.length := by
  have h1 := sumTMchg_good modeX K hProg hfb hrc hq
  simp only [hr, one_mul] at h1
  exact h1

/-- Proof helper: `MchgMoveSteps` only appends commitments. -/
theorem mchgMoveSteps_prefix {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {s₁ s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes} (hs : MchgMoveSteps S Lc j x s₁ s₂) :
    s₁.2.2.1 <+: s₂.2.2.1 ∧ s₁.2.2.2.1 <+: s₂.2.2.2.1 := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | head hst _ ih =>
    cases hst with
    | read => exact ih
    | commit => exact ⟨(List.prefix_append _ _).trans ih.1, (List.prefix_append _ _).trans ih.2⟩

/-- Proof helper: on a query without `mchgMeta`, every node ambiguity is unchanged. -/
theorem rootAmb_snoc_eq_of_none (S : Scheme) {L : Log} {q : ByteArray} {a : Digest} {caps : List CapI}
    {jcs : List ℕ} (hc : CapsMchgOK S L caps jcs) (hm : mchgMeta q = none) :
    rootAmb S (L ++ [(q, a)]) caps jcs = rootAmb S L caps jcs :=
  rootAmb_snoc_of_not_targeted S hc (fun ⟨_, _, _, _, h⟩ => by rw [hm] at h; cases h)
    (fun _ _ _ _ _ ⟨_, _, _, _, h, _⟩ => by rw [hm] at h; cases h)

open Classical in
/-- The top-band tail of the step law (mean charging): the `PTop` step at `mTop L = m`, the full-digest charge and the
root cap hits (`N ≤ mchgCapNMax` cap digests a message) close within `εFSMchg`'s `2046` arm; the bank does not move. -/
private theorem muMchg_top_tail_mc {A1 A2 B ε : ℝ≥0} {m : ℕ} (hm : m < logCap) {q : ByteArray} {N : ℕ}
    (hN : N ≤ mchgCapNMax) (hε : 2046 * (2 : ℝ≥0)⁻¹ ^ 139 ≤ ε) :
    ((fullBadCount + m * 2 ^ 8 + (if IsRootQ q then N * logCap else 0) : ℕ) : ℝ≥0) +
        (A1 + A2 + PTop (m + 1) + B) * 2 ^ 256 ≤
      (A1 + A2 + PTop m + B + ε) * 2 ^ 256 := by
  rw [← NNReal.coe_le_coe]
  have hstep := PTop_step_real hm
  have hr : ((if IsRootQ q then N * logCap else 0 : ℕ) : ℝ) ≤ 124 * 2 ^ 120 := by
    have hN' : N ≤ 124 := hN
    split_ifs
    · have h := Nat.mul_le_mul_right logCap hN'
      unfold logCap at h ⊢; exact_mod_cast h
    · simp
  have harith : (fullBadCount : ℝ) + (2 : ℝ) ^ 7 * ((logCap : ℝ) - 1) +
      ((if IsRootQ q then N * logCap else 0 : ℕ) : ℝ) ≤ 2046 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
    have hfb : (fullBadCount : ℝ) + (2 : ℝ) ^ 7 * ((logCap : ℝ) - 1) ≤ 1048 * 2 ^ 117 := by
      unfold fullBadCount logCap; norm_num
    have h2 : (2046 : ℝ) * (2 : ℝ)⁻¹ ^ 139 * 2 ^ 256 = 2046 * 2 ^ 117 := by norm_num
    have h3 : (124 : ℝ) * 2 ^ 120 = 992 * 2 ^ 117 := by norm_num
    rw [h2]; linarith
  generalize (if IsRootQ q then N * logCap else 0) = r at harith ⊢
  have hmax : (2046 * (2 : ℝ)⁻¹ ^ 139) ≤ (ε : ℝ) := by
    rw [← NNReal.coe_le_coe] at hε; push_cast at hε; exact hε
  push_cast
  nlinarith

set_option maxHeartbeats 400000 in
/-- Case `qTag q = 0` (P17 252-bit Merkle): as a′; no MCHG node, bank and hit weight unchanged (the bank only
releases). -/
private theorem muMchg_step_tag0 (K : KCertMchg S modeX R) (hNoFS : NoMerkleFS S modeX)
    (hProg : MchgProgOK S modeX) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (hμ : μMchg modeX K L < 1) (hq : q ∉ L.map Prod.fst) (hoff : ¬ BadOff L)
    (htag : qTag q = 0) :
    ∑ a : Digest, μMchg modeX K (L ++ [(q, a)]) ≤ (μMchg modeX K L + εFSMchg modeX K) * 2 ^ 256 := by
  classical
  obtain ⟨hbmL, hsp17, hsmchg⟩ := muMchg_lt_one modeX hoff hμ
  have hfbL : ¬ FullBad L := fun h => hbmL (Or.inl h)
  have hp17L : ¬ BadP17 L := fun h => hbmL (Or.inr (Or.inl h))
  have h28L : ¬ BadTop L := fun h => hbmL (Or.inr (Or.inr (Or.inl h)))
  have hrcL : ¬ BadRootCap K.capOffs L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hretL : ¬ BadRetro S modeX L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hμL : μMchg modeX K L = sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L := by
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
  have hgood1 : ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
      sumTP17 modeX K.K0 (L ++ [(q, a)]) = X1 + termP17 modeX K.K0 (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumTP17_good modeX K.K0 K.capsOK (fun hf => ha (Or.inl hf)) (fun hp => ha (Or.inr (Or.inl hp)))
      (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) hq
    rw [← hXD1, add_right_comm] at h1
    exact add_right_cancel h1
  have hgood2 : ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
      (∀ j, ratioMchg modeX L (L ++ [(q, a)]) j = 1) →
      sumTMchg modeX K (L ++ [(q, a)]) ≤ X2 + termMchg modeX K (L ++ [(q, a)]) L.length := by
    intro a ha hr
    have h1 := sumTMchg_snoc_le_of_one modeX K hProg (fun hf => ha (Or.inl hf)) hrcL hq hr
    rw [← hXD2, add_right_comm X2 D2] at h1
    exact le_of_add_le_add_right h1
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
  -- The six `BadMain` disjuncts, each bounded by a named card lemma: `fullBadCap_step_frac` (FullBad with CapHit,
  -- whose cap part is `0` off 64-byte queries), `card_badP17_snoc`, `card_badTop_snoc`, `card_badRetro_snoc`,
  -- `card_badRootCap_snoc` (`0` off root queries).
  have hcL : ¬ CapHit K.capOffs L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hFC : (satisfying fun a : Digest => FullBad (L ++ [(q, a)]) ∨ CapHit K.capOffs (L ++ [(q, a)])).card ≤
      if q.size = 64 then (3 + K.capN) * 2 ^ 120 else fullBadCount := by
    refine le_trans (Finset.card_le_card fun a ha => ?_) (fullBadCap_step_frac K.capOffs_le hfbL hcL hq hl)
    rw [mem_satisfying] at ha; simpa using ha
  have hFC_n : q.size ≠ 64 → (satisfying fun a : Digest => FullBad (L ++ [(q, a)]) ∨ CapHit K.capOffs (L ++ [(q, a)])).card ≤ fullBadCount := fun h => by
    have := hFC; rwa [if_neg h] at this
  have hRC := card_badRootCap_snoc K.capOffs_le (q := q) hrcL
  have hRC_n : ¬ IsRootQ q → (satisfying fun a : Digest => BadRootCap K.capOffs (L ++ [(q, a)])).card = 0 := fun h => by
    have := hRC; rw [if_neg h] at this; exact Nat.eq_zero_of_le_zero this
  have hbm_split := card_badMain_snoc_le S modeX K.capOffs L q
  -- Helper for non-FS queries (`qTag q ≠ 3`): zero new P17 and zero new MCHG nodes
  have hno_nodes : qTag q ≠ 3 →
      ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
        termP17 modeX K.K0 (L ++ [(q, a)]) L.length = 0 ∧
        termMchg modeX K (L ++ [(q, a)]) L.length = 0 := by
    intro hne3 a ha
    obtain ⟨hns1, hnc1, hns2, hnc2⟩ := hNoFS L q hne3
    constructor
    · apply termP17_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeP17_new S modeX K.capsOK (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, _⟩
      · exact hns1 ⟨x, hx⟩
      · exact hnc1 ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
    · apply termMchg_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeMchg_new S modeX I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k', h', caps', jcs', hC, _⟩
      · exact hns2 ⟨x, hx⟩
      · exact hnc2 ⟨i, I₀, msg, k', h', caps', jcs', hC⟩
  have ht0 : qTag q = 0 := htag
  have hne3 : qTag q ≠ 3 := by rw [ht0]; decide
  have hm_none : mchgMeta q = none := by
    cases hm : mchgMeta q with
    | none => rfl
    | some m => have := mchgMeta_qTag hm; rw [ht0] at this; cases this
  have htop_f : isTopMchg q = false := by unfold isTopMchg; rw [hm_none]
  have hmtop : ∀ a, mTop (L ++ [(q, a)]) = mTop L := fun a => by rw [mTop_snoc, htop_f]; simp
  have hnh : ∀ a, ∀ i d, 1 ≤ d → ¬ isMchgHitAt L i d q a := fun a => noHit_of_meta_none hm_none
  have hbank : ∀ a, bankMchg (L ++ [(q, a)]) ≤ bankMchg L := fun a => by
    rw [bankMchg_snoc_eq (hnh a)]; unfold bankMchg; rw [← bank_split hl]; exact le_self_add
  have hbm_le : (satisfying fun a : Digest => BadMain S modeX K.capOffs (L ++ [(q, a)])).card ≤
      fullBadCount + projCount + K.capN * 2 ^ 120 := by
    have hFC0 : (satisfying fun a : Digest => FullBad (L ++ [(q, a)]) ∨ CapHit K.capOffs (L ++ [(q, a)])).card ≤
        fullBadCount + K.capN * 2 ^ 120 := by
      refine hFC.trans ?_
      split_ifs
      · rw [add_mul]; exact le_rfl
      · exact Nat.le_add_right _ _
    have hRC0 := hRC_n fun ⟨_, _, _, _, hm⟩ => by rw [hm_none] at hm; cases hm
    have hpc : projCount = 3 * 2 ^ 124 := projCount_eq
    have h28_0 : (satisfying fun a : Digest => BadTop (L ++ [(q, a)])).card = 0 := by
      have h := card_badTop_snoc (q := q) h28L; rw [hm_none] at h; exact Nat.eq_zero_of_le_zero h
    have hret_0 : (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card = 0 := by
      have h := card_badRetro_snoc S modeX (q := q) hfbL h28L hoff hretL hl; rw [hm_none] at h; exact Nat.eq_zero_of_le_zero h
    have hp17_le := card_badP17_snoc (q := q) hp17L hl
    rw [ite_eq_left ht0] at hp17_le
    have hsplit := hbm_split
    omega
  have hpt : ∀ a, μMchg modeX K (L ++ [(q, a)]) ≤
      (if BadMain S modeX K.capOffs (L ++ [(q, a)]) then 1 else 0) +
      (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L) := by
    intro a; unfold μMchg; rw [hmtop a]
    by_cases h1 : BadOff (L ++ [(q, a)])
    · rw [ite_eq_left h1]; exact zero_le
    · rw [ite_eq_right h1]
      by_cases h2 : BadMain S modeX K.capOffs (L ++ [(q, a)])
      · rw [ite_eq_left h2, ite_eq_left h2]; exact le_add_of_le_of_nonneg le_rfl zero_le
      · rw [ite_eq_right h2, ite_eq_right h2, zero_add, hgood1 a h2, (hno_nodes hne3 a h2).1, add_zero]
        have hT2 := hgood2 a h2 (ratioMchg_snoc_eq_one modeX K hProg hfbL
          (fun h => h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) (hnh a))
        rw [(hno_nodes hne3 a h2).2, add_zero] at hT2
        exact add_le_add (add_le_add (add_le_add hX1le (hT2.trans hX2le)) le_rfl) (hbank a)
  calc ∑ a : Digest, μMchg modeX K (L ++ [(q, a)])
      ≤ ∑ a : Digest, ((if BadMain S modeX K.capOffs (L ++ [(q, a)]) then 1 else 0) +
          (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L)) :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = ((satisfying fun a => BadMain S modeX K.capOffs (L ++ [(q, a)])).card : ℝ≥0) +
          (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L) * 2 ^ 256 := by
        rw [Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ, fintype_card_digest,
          nsmul_eq_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ((fullBadCount + projCount + K.capN * 2 ^ 120 : ℕ) : ℝ≥0) +
          (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L) * 2 ^ 256 :=
        add_le_add (by exact_mod_cast hbm_le) le_rfl
    _ ≤ (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L + εFSMchg modeX K) * 2 ^ 256 := by
        have hrhs : (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L + εFSMchg modeX K) * 2 ^ 256 =
            εFSMchg modeX K * 2 ^ 256 + (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L) * 2 ^ 256 := by ring
        rw [hrhs]
        refine add_le_add ?_ le_rfl
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
        rw [← NNReal.coe_le_coe]; have h0 := arith_mchg_tag0 K.capN_le; push_cast at h0 ⊢; exact h0

set_option maxHeartbeats 400000 in
/-- Case top band (`qTag q = 1`, `isTopMchg q`, `31/32 B`): `PTop` as a′ minus the `H_C` drift `duNext`; a hit here is
`BadTop`, so the hit weight, the bank multiplier and every node ambiguity are unchanged off `BadMain`. -/
private theorem muMchg_step_top (K : KCertMchg S modeX R) (hNoFS : NoMerkleFS S modeX)
    (hProg : MchgProgOK S modeX) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (hμ : μMchg modeX K L < 1) (hq : q ∉ L.map Prod.fst) (hoff : ¬ BadOff L)
    (htag : qTag q = 1) (htop : isTopMchg q = true) :
    ∑ a : Digest, μMchg modeX K (L ++ [(q, a)]) ≤ (μMchg modeX K L + εFSMchg modeX K) * 2 ^ 256 := by
  classical
  obtain ⟨hbmL, hsp17, hsmchg⟩ := muMchg_lt_one modeX hoff hμ
  have hfbL : ¬ FullBad L := fun h => hbmL (Or.inl h)
  have hp17L : ¬ BadP17 L := fun h => hbmL (Or.inr (Or.inl h))
  have h28L : ¬ BadTop L := fun h => hbmL (Or.inr (Or.inr (Or.inl h)))
  have hrcL : ¬ BadRootCap K.capOffs L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hretL : ¬ BadRetro S modeX L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hμL : μMchg modeX K L = sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L := by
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
  have hgood1 : ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
      sumTP17 modeX K.K0 (L ++ [(q, a)]) = X1 + termP17 modeX K.K0 (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumTP17_good modeX K.K0 K.capsOK (fun hf => ha (Or.inl hf)) (fun hp => ha (Or.inr (Or.inl hp)))
      (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) hq
    rw [← hXD1, add_right_comm] at h1
    exact add_right_cancel h1
  have hgood2 : ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
      (∀ j, ratioMchg modeX L (L ++ [(q, a)]) j = 1) →
      sumTMchg modeX K (L ++ [(q, a)]) ≤ X2 + termMchg modeX K (L ++ [(q, a)]) L.length := by
    intro a ha hr
    have h1 := sumTMchg_snoc_le_of_one modeX K hProg (fun hf => ha (Or.inl hf)) hrcL hq hr
    rw [← hXD2, add_right_comm X2 D2] at h1
    exact le_of_add_le_add_right h1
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
  -- The six `BadMain` disjuncts, each bounded by a named card lemma: `fullBadCap_step_frac` (FullBad with CapHit,
  -- whose cap part is `0` off 64-byte queries), `card_badP17_snoc`, `card_badTop_snoc`, `card_badRetro_snoc`,
  -- `card_badRootCap_snoc` (`0` off root queries).
  have hcL : ¬ CapHit K.capOffs L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hFC : (satisfying fun a : Digest => FullBad (L ++ [(q, a)]) ∨ CapHit K.capOffs (L ++ [(q, a)])).card ≤
      if q.size = 64 then (3 + K.capN) * 2 ^ 120 else fullBadCount := by
    refine le_trans (Finset.card_le_card fun a ha => ?_) (fullBadCap_step_frac K.capOffs_le hfbL hcL hq hl)
    rw [mem_satisfying] at ha; simpa using ha
  have hFC_n : q.size ≠ 64 → (satisfying fun a : Digest => FullBad (L ++ [(q, a)]) ∨ CapHit K.capOffs (L ++ [(q, a)])).card ≤ fullBadCount := fun h => by
    have := hFC; rwa [if_neg h] at this
  have hRC := card_badRootCap_snoc K.capOffs_le (q := q) hrcL
  have hRC_n : ¬ IsRootQ q → (satisfying fun a : Digest => BadRootCap K.capOffs (L ++ [(q, a)])).card = 0 := fun h => by
    have := hRC; rw [if_neg h] at this; exact Nat.eq_zero_of_le_zero this
  have hbm_split := card_badMain_snoc_le S modeX K.capOffs L q
  -- Helper for non-FS queries (`qTag q ≠ 3`): zero new P17 and zero new MCHG nodes
  have hno_nodes : qTag q ≠ 3 →
      ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
        termP17 modeX K.K0 (L ++ [(q, a)]) L.length = 0 ∧
        termMchg modeX K (L ++ [(q, a)]) L.length = 0 := by
    intro hne3 a ha
    obtain ⟨hns1, hnc1, hns2, hnc2⟩ := hNoFS L q hne3
    constructor
    · apply termP17_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeP17_new S modeX K.capsOK (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, _⟩
      · exact hns1 ⟨x, hx⟩
      · exact hnc1 ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
    · apply termMchg_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeMchg_new S modeX I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k', h', caps', jcs', hC, _⟩
      · exact hns2 ⟨x, hx⟩
      · exact hnc2 ⟨i, I₀, msg, k', h', caps', jcs', hC⟩
  have ht1 : qTag q = 1 := htag
  have hne3 : qTag q ≠ 3 := by rw [ht1]; decide
  have hne0 : qTag q ≠ 0 := by rw [ht1]; decide
  have hp17_0 : (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])).card = 0 := by
    have h := card_badP17_snoc (q := q) hp17L hl; rw [ite_eq_right hne0] at h; omega
  have hmtop : ∀ a, mTop (L ++ [(q, a)]) = mTop L + 1 := fun a => by rw [mTop_snoc, htop]; simp
  have hm_top : ∃ isInt tree d j bw, mchgMeta q = some (isInt, tree, d, j, bw) ∧ 31 ≤ bw := by
    unfold isTopMchg at htop
    cases hm : mchgMeta q with
    | none => rw [hm] at htop; simp at htop
    | some v =>
      rcases v with ⟨isInt, tree, d, j, bw⟩
      rw [hm] at htop; simp only [decide_eq_true_eq] at htop
      exact ⟨isInt, tree, d, j, bw, rfl, htop⟩
  obtain ⟨isInt, tree, d, j, bw, hmq, hbw28⟩ := hm_top
  have h28_le : (satisfying fun a : Digest => BadTop (L ++ [(q, a)])).card ≤ mTop L * 2 ^ 8 := by
    have h := card_badTop_snoc (q := q) h28L
    rw [hmq] at h
    split at h
    · split_ifs at h <;> omega
    · omega
  have hret_0 : (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card = 0 := by
    have h := card_badRetro_snoc S modeX (q := q) hfbL h28L hoff hretL hl
    rw [hmq] at h; dsimp only at h; rw [ite_eq_right (by omega)] at h; exact Nat.eq_zero_of_le_zero h
  have hbm_le : (satisfying fun a : Digest => BadMain S modeX K.capOffs (L ++ [(q, a)])).card ≤
      fullBadCount + mTop L * 2 ^ 8 + (if IsRootQ q then K.capN * logCap else 0) := by
    have hFC1 := hFC_n (size_ne_64_of_qTag hne0)
    have hRCt : (satisfying fun a : Digest => BadRootCap K.capOffs (L ++ [(q, a)])).card ≤
        if IsRootQ q then K.capN * logCap else 0 := by
      refine hRC.trans ?_
      split_ifs
      · exact Nat.mul_le_mul_left _ (by omega)
      · exact le_rfl
    have hsplit := hbm_split
    generalize (if IsRootQ q then K.capN * logCap else 0) = r at hRCt ⊢
    omega
  have hpt : ∀ a, μMchg modeX K (L ++ [(q, a)]) ≤
      (if BadMain S modeX K.capOffs (L ++ [(q, a)]) then 1 else 0) +
      (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L + 1) + bankMchg L) := by
    intro a; unfold μMchg; rw [hmtop a]
    by_cases h1 : BadOff (L ++ [(q, a)])
    · rw [ite_eq_left h1]; exact zero_le
    · rw [ite_eq_right h1]
      by_cases h2 : BadMain S modeX K.capOffs (L ++ [(q, a)])
      · rw [ite_eq_left h2, ite_eq_left h2]; exact le_add_of_le_of_nonneg le_rfl zero_le
      · have hnh := noHit_of_top (a := a) htop (fun h => h2 (Or.inr (Or.inr (Or.inl h))))
        rw [ite_eq_right h2, ite_eq_right h2, zero_add, hgood1 a h2, (hno_nodes hne3 a h2).1, add_zero]
        have hT2 := hgood2 a h2 (ratioMchg_snoc_eq_one modeX K hProg hfbL
          (fun h => h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) hnh)
        rw [(hno_nodes hne3 a h2).2, add_zero] at hT2
        have hb : bankMchg (L ++ [(q, a)]) ≤ bankMchg L := by
          rw [bankMchg_snoc_eq hnh]; unfold bankMchg; rw [← bank_split hl]; exact le_self_add
        exact add_le_add (add_le_add (add_le_add hX1le (hT2.trans hX2le)) le_rfl) hb
  have hmtop_lt : mTop L < logCap := lt_of_le_of_lt (mTop_le_length L) hl
  have hsum : ∑ a : Digest, μMchg modeX K (L ++ [(q, a)]) ≤
      ((fullBadCount + mTop L * 2 ^ 8 + (if IsRootQ q then K.capN * logCap else 0) : ℕ) : ℝ≥0) +
      (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L + 1) + bankMchg L) * 2 ^ 256 := by
    calc ∑ a : Digest, μMchg modeX K (L ++ [(q, a)])
        ≤ ∑ a : Digest, ((if BadMain S modeX K.capOffs (L ++ [(q, a)]) then 1 else 0) +
            (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L + 1) + bankMchg L)) :=
          Finset.sum_le_sum fun a _ => hpt a
      _ = ((satisfying fun a => BadMain S modeX K.capOffs (L ++ [(q, a)])).card : ℝ≥0) +
            (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L + 1) + bankMchg L) * 2 ^ 256 := by
          rw [Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ, fintype_card_digest,
            nsmul_eq_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := add_le_add (by exact_mod_cast hbm_le) le_rfl
  refine hsum.trans (muMchg_top_tail_mc hmtop_lt K.capN_le ?_)
  exact le_max_right _ _

/-- Proof helper: the bank excess splits into tree `tr`'s two terms and the other trees' terms. -/
theorem mchgX_toNNReal_split {tr : ℕ} (htr : tr < 3) (θ : Amb) :
    (mchgX θ).toNNReal =
      (mchgEps1 tr).toNNReal * ((Lvm6.Whir.mchgW1 tr (θ tr).1).toNNReal - 1) +
        (mchgEps2 tr).toNNReal * ((Lvm6.Whir.mchgP2 tr (θ tr).2).toNNReal - 1) +
        ∑ i ∈ (Finset.range 3).erase tr, (mchgEps1 i * (Lvm6.Whir.mchgW1 i (θ i).1 - 1) +
          mchgEps2 i * (Lvm6.Whir.mchgP2 i (θ i).2 - 1)).toNNReal := by
  have he1 : ∀ i, mchgEps1 i ≠ ⊤ := fun i => by
    unfold mchgEps1 Lvm6.Whir.thrP
    exact ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp))
      (ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
        (Nat.cast_ne_zero.mpr (pow_pos (by norm_num) _).ne')))
  have he2 : ∀ i, mchgEps2 i ≠ ⊤ := fun i => by
    unfold mchgEps2 Lvm6.Whir.thrP
    exact ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp))
      (ENNReal.natCast_ne_top _)) (by simp)
  have hterm : ∀ i, i < 3 → (mchgEps1 i * (Lvm6.Whir.mchgW1 i (θ i).1 - 1) +
      mchgEps2 i * (Lvm6.Whir.mchgP2 i (θ i).2 - 1)) ≠ ⊤ := fun i hi =>
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (he1 i) (ENNReal.sub_ne_top (Lvm6.Whir.mchgW1_ne_top hi _)),
      ENNReal.mul_ne_top (he2 i) (ENNReal.sub_ne_top (Lvm6.Whir.mchgP2_ne_top i _))⟩
  unfold mchgX
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr htr),
    ENNReal.toNNReal_add (hterm tr htr) (ENNReal.sum_ne_top.mpr fun i hi =>
      hterm i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))),
    ENNReal.toNNReal_sum fun i hi => hterm i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)),
    ENNReal.toNNReal_add (ENNReal.mul_ne_top (he1 tr) (ENNReal.sub_ne_top (Lvm6.Whir.mchgW1_ne_top htr _)))
      (ENNReal.mul_ne_top (he2 tr) (ENNReal.sub_ne_top (Lvm6.Whir.mchgP2_ne_top tr _))),
    ENNReal.toNNReal_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_sub (by simp), ENNReal.toNNReal_sub (by simp),
    ENNReal.toNNReal_one]

/-- Proof helper: `4·t·(N − t − 1) ≤ N²` for `t < N`. -/
theorem four_mul_le_sq {t N : ℕ} (ht : t < N) : 4 * t * (N - t - 1) ≤ N * N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = t + m + 1 := ⟨N - t - 1, by omega⟩
  rw [show t + m + 1 - t - 1 = m by omega]
  zify
  nlinarith [sq_nonneg ((t : ℤ) - m)]

/-- Proof helper: the hit rate times the remaining queries is at most `N²/4` per `2^(8b)`. -/
theorem beta_rate_le {t N b : ℕ} (ht : t < N) (hb : b ≤ 32) (φ : ℝ≥0) :
    ((t * 2 ^ (8 * (32 - b)) : ℕ) : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * ((N - t - 1 : ℕ) : ℝ≥0) * φ ≤
      φ * ((N : ℝ≥0) * N / 4) / (2 : ℝ≥0) ^ (8 * b) := by
  have h4 := four_mul_le_sq ht
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, NNReal.coe_pow, NNReal.coe_ofNat]
  have hpow : (2 : ℝ) ^ (8 * (32 - b)) * 2 ^ (8 * b) = 2 ^ 256 := by
    rw [← pow_add]; congr 1; omega
  have h4R : 4 * (t : ℝ) * ((N - t - 1 : ℕ) : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast h4
  have hφ : (0 : ℝ) ≤ φ := φ.2
  have hq : (0 : ℝ) < 2 ^ (8 * b) := by positivity
  rw [show (2 : ℝ) ^ 256 = 2 ^ (8 * (32 - b)) * 2 ^ (8 * b) from hpow.symm]
  rw [show (t : ℝ) * 2 ^ (8 * (32 - b)) / (2 ^ (8 * (32 - b)) * 2 ^ (8 * b)) = t / 2 ^ (8 * b) by
    field_simp]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq]
  have h := mul_le_mul_of_nonneg_left h4R hφ
  linarith

/-- Proof helper: the targeted rate `c/2^256` of the node row is `R/2^(8b)`. -/
theorem kappa_trunc_eq {R b : ℕ} (hb : b ≤ 32) :
    ((R * 2 ^ (8 * (32 - b)) : ℕ) : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) = (R : ℝ≥0) / (2 : ℝ≥0) ^ (8 * b) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  rw [mul_assoc, ← pow_add, show 8 * (32 - b) + 8 * b = 256 by omega]
  norm_num

/-- Proof helper: the truncated step's final sum (bad answers, open terms, bank) against the node row. -/
theorem trunc_assemble {nb O B fb retro sumT bankL e1 e2 β1 β2 κ ρ εF M D D1 W P Rst : ℝ≥0}
    (hB : B ≤ (e1 * D * (W - 1) + e1 * β1) * M + (e2 * D * (P - 1) + e2 * β2) * M + M * (D1 * Rst))
    (hbank : bankL = D * (e1 * (W - 1) + e2 * (P - 1) + Rst)) (hD : D1 ≤ D)
    (hnb : nb ≤ (fb + retro) * M) (hO : O ≤ sumT * (1 + κ * (ρ - 1)) * M) (hS : sumT ≤ 1)
    (hrow : fb + e1 * β1 + e2 * β2 + retro + κ * (ρ - 1) ≤ 2046 * (2 : ℝ≥0)⁻¹ ^ 139)
    (hc : 2046 * (2 : ℝ≥0)⁻¹ ^ 139 ≤ εF) :
    nb + O + B ≤ (sumT + bankL + εF) * M := by
  have hdr := (Lvm.Bank.node_drift_abstract hS hrow).trans hc
  have hB' : B ≤ (bankL + e1 * β1 + e2 * β2) * M := by
    refine hB.trans ?_
    rw [hbank]
    have : M * (D1 * Rst) ≤ M * (D * Rst) := by gcongr
    calc _ ≤ (e1 * D * (W - 1) + e1 * β1) * M + (e2 * D * (P - 1) + e2 * β2) * M + M * (D * Rst) := by gcongr
      _ = _ := by ring
  calc nb + O + B ≤ (fb + retro) * M + sumT * (1 + κ * (ρ - 1)) * M + (bankL + e1 * β1 + e2 * β2) * M := by
        gcongr
    _ = (sumT + bankL + (fb + e1 * β1 + e2 * β2 + retro + sumT * (κ * (ρ - 1)))) * M := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Case `qTag q = 1`, `isTopMchg q = false` (a truncated node query, or a tag-1 query with `mchgMeta q = none`,
which moves nothing): full-digest and retro charges as a′ (retro at
`mchgRMaxMC`), the bank by `Lvm.Bank.bank_step_sum_le` (two terms, hit count `card_isMchgHitAt_le`), the open terms
by `Lvm.Bank.open_rise_sum_le` (`ratioMchg_le_rise`, `card_ratioMchg_ne_one_le`), summed by
`Lvm.Bank.node_drift_abstract` against `mchgNodeRow_unpack`. -/
private theorem muMchg_step_trunc (K : KCertMchg S modeX R) (hNoFS : NoMerkleFS S modeX)
    (hProg : MchgProgOK S modeX) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (hμ : μMchg modeX K L < 1) (hq : q ∉ L.map Prod.fst) (hoff : ¬ BadOff L)
    (htag : qTag q = 1) (htop : isTopMchg q = false) :
    ∑ a : Digest, μMchg modeX K (L ++ [(q, a)]) ≤ (μMchg modeX K L + εFSMchg modeX K) * 2 ^ 256 := by
  classical
  obtain ⟨hbmL, hsp17, hsmchg⟩ := muMchg_lt_one modeX hoff hμ
  have hfbL : ¬ FullBad L := fun h => hbmL (Or.inl h)
  have hp17L : ¬ BadP17 L := fun h => hbmL (Or.inr (Or.inl h))
  have h28L : ¬ BadTop L := fun h => hbmL (Or.inr (Or.inr (Or.inl h)))
  have hrcL : ¬ BadRootCap K.capOffs L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hretL : ¬ BadRetro S modeX L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hcL : ¬ CapHit K.capOffs L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hμL : μMchg modeX K L = sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L := by
    unfold μMchg; rw [ite_eq_right hoff, ite_eq_right hbmL]
  have hne3 : qTag q ≠ 3 := by rw [htag]; decide
  have hne0 : qTag q ≠ 0 := by rw [htag]; decide
  have hsz : q.size ≠ 64 := fun h64 => hne0 (by unfold qTag; rw [h64]; rfl)
  have hmtop : ∀ a, mTop (L ++ [(q, a)]) = mTop L := fun a => by rw [mTop_snoc, htop]; simp
  -- no new node (not a Fiat-Shamir query)
  have hno_nodes : ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
      termP17 modeX K.K0 (L ++ [(q, a)]) L.length = 0 ∧
      termMchg modeX K (L ++ [(q, a)]) L.length = 0 := by
    intro a ha
    obtain ⟨hns1, hnc1, hns2, hnc2⟩ := hNoFS L q hne3
    constructor
    · apply termP17_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeP17_new S modeX K.capsOK (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h)))
        (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, _⟩
      · exact hns1 ⟨x, hx⟩
      · exact hnc1 ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
    · apply termMchg_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeMchg_new S modeX I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k', h', caps', jcs', hC, _⟩
      · exact hns2 ⟨x, hx⟩
      · exact hnc2 ⟨i, I₀, msg, k', h', caps', jcs', hC⟩
  -- the P17 sum does not rise off `BadMain`
  have hP17 : ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
      sumTP17 modeX K.K0 (L ++ [(q, a)]) ≤ sumTP17 modeX K.K0 L := by
    intro a ha
    have h1 := sumTP17_good modeX K.K0 K.capsOK (fun hf => ha (Or.inl hf)) (fun hp => ha (Or.inr (Or.inl hp)))
      (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) hq
    rw [(hno_nodes a ha).1, add_zero] at h1
    exact le_of_add_le_left h1.le
  -- the MCHG sum rises at most by the ratios off `BadMain`
  have hT : ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
      sumTMchg modeX K (L ++ [(q, a)]) ≤
        ∑ j ∈ Finset.range L.length, ratioMchg modeX L (L ++ [(q, a)]) j * termMchg modeX K L j := by
    intro a ha
    have h1 := sumTMchg_good modeX K hProg (fun hf => ha (Or.inl hf)) hrcL hq
    rw [(hno_nodes a ha).2, add_zero] at h1
    exact le_of_add_le_left h1
  -- bad-answer count off the retro part
  have hbm_split := card_badMain_snoc_le S modeX K.capOffs L q
  have hFC : (satisfying fun a : Digest => FullBad (L ++ [(q, a)]) ∨ CapHit K.capOffs (L ++ [(q, a)])).card ≤
      fullBadCount := by
    have h := fullBadCap_step_frac K.capOffs_le hfbL hcL hq hl
    rw [if_neg hsz] at h
    refine le_trans (Finset.card_le_card fun a ha => ?_) h
    rw [mem_satisfying] at ha; simpa using ha
  have hP17c : (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])).card = 0 := by
    have h := card_badP17_snoc (q := q) hp17L hl; rw [if_neg hne0] at h; omega
  have hnr : ¬ IsRootQ q := by
    rintro ⟨b, tr, j, bw, hm⟩
    have hb := mchgMeta_bounds hm
    unfold isTopMchg at htop; rw [hm, hb.2.2.2.1] at htop; simp [mchgBytes] at htop
  have hRC : (satisfying fun a : Digest => BadRootCap K.capOffs (L ++ [(q, a)])).card = 0 := by
    have h := card_badRootCap_snoc K.capOffs_le (q := q) hrcL; rw [if_neg hnr] at h; omega
  have hret_c := card_badRetro_snoc S modeX (q := q) hfbL h28L hoff hretL hl
  have hpt : ∀ a, μMchg modeX K (L ++ [(q, a)]) ≤
      (if BadMain S modeX K.capOffs (L ++ [(q, a)]) then 1 else 0) +
        (sumTP17 modeX K.K0 L + PTop (mTop L)) +
        (if BadMain S modeX K.capOffs (L ++ [(q, a)]) ∨ BadOff (L ++ [(q, a)]) then 0 else
          ∑ j ∈ Finset.range L.length, ratioMchg modeX L (L ++ [(q, a)]) j * termMchg modeX K L j) +
        bankMchg (L ++ [(q, a)]) := by
    intro a
    unfold μMchg
    by_cases h1 : BadOff (L ++ [(q, a)])
    · rw [ite_eq_left h1]; exact zero_le
    · rw [ite_eq_right h1]
      by_cases h2 : BadMain S modeX K.capOffs (L ++ [(q, a)])
      · rw [ite_eq_left h2, ite_eq_left h2]
        exact le_add_right (le_add_right (le_add_right le_rfl))
      · rw [ite_eq_right h2, ite_eq_right h2,
          ite_eq_right (show ¬ (BadMain S modeX K.capOffs (L ++ [(q, a)]) ∨ BadOff (L ++ [(q, a)])) from
            fun h => h.elim h2 h1), zero_add, hmtop a]
        have := hP17 a h2
        have := hT a h2
        calc _ ≤ sumTP17 modeX K.K0 L + ∑ j ∈ Finset.range L.length,
              ratioMchg modeX L (L ++ [(q, a)]) j * termMchg modeX K L j + PTop (mTop L) +
              bankMchg (L ++ [(q, a)]) := by gcongr
          _ = _ := by ring
  have hcardD : Fintype.card Digest = 2 ^ 256 := fintype_card_digest
  have hMpos : (0 : ℕ) < 2 ^ 256 := by positivity
  have hMc : ((2 ^ 256 : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hεFC : (fullBadCount : ℝ≥0) / 2 ^ 256 ≤ εFSMchg modeX K := by
    unfold εFSMchg; exact le_add_self.trans (le_max_left _ _)
  have hTopc : (satisfying fun a : Digest => BadTop (L ++ [(q, a)])).card = 0 := by
    have h := card_badTop_snoc (q := q) h28L
    cases hm : mchgMeta q with
    | none => rw [hm] at h; exact Nat.le_zero.mp h
    | some v =>
      obtain ⟨isInt, tree, d, j, bw⟩ := v
      have hbw : bw < 31 := by unfold isTopMchg at htop; rw [hm] at htop; simpa using htop
      rw [hm] at h
      split at h
      · rename_i heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq; omega
      · exact Nat.le_zero.mp h
  have hbm0 : (satisfying fun a : Digest => BadMain S modeX K.capOffs (L ++ [(q, a)])).card ≤
      fullBadCount + (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card := by
    have := hbm_split; rw [hP17c, hTopc, hRC] at this; omega
  have hFCM : (fullBadCount : ℝ≥0) ≤ εFSMchg modeX K * 2 ^ 256 :=
    calc (fullBadCount : ℝ≥0) = fullBadCount / 2 ^ 256 * 2 ^ 256 := by
          rw [div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := by gcongr
  suffices key : ((satisfying fun a : Digest => BadMain S modeX K.capOffs (L ++ [(q, a)])).card : ℝ≥0) +
      ∑ a : Digest, (if BadMain S modeX K.capOffs (L ++ [(q, a)]) ∨ BadOff (L ++ [(q, a)]) then 0 else
          ∑ j ∈ Finset.range L.length, ratioMchg modeX L (L ++ [(q, a)]) j * termMchg modeX K L j) +
      ∑ a : Digest, bankMchg (L ++ [(q, a)]) ≤
      (sumTMchg modeX K L + bankMchg L + εFSMchg modeX K) * 2 ^ 256 by
    refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, hcardD, Finset.sum_boole, nsmul_eq_mul, hμL]
    have hk : ((Finset.univ.filter fun a : Digest => BadMain S modeX K.capOffs (L ++ [(q, a)])).card : ℝ≥0) =
        ((satisfying fun a : Digest => BadMain S modeX K.capOffs (L ++ [(q, a)])).card : ℝ≥0) := by
      congr 2
    rw [hk]
    calc _ = ((satisfying fun a : Digest => BadMain S modeX K.capOffs (L ++ [(q, a)])).card : ℝ≥0) +
            ∑ a : Digest, (if BadMain S modeX K.capOffs (L ++ [(q, a)]) ∨ BadOff (L ++ [(q, a)]) then 0 else
              ∑ j ∈ Finset.range L.length, ratioMchg modeX L (L ++ [(q, a)]) j * termMchg modeX K L j) +
            ∑ a : Digest, bankMchg (L ++ [(q, a)]) + ((2 ^ 256 : ℕ) : ℝ≥0) * (sumTP17 modeX K.K0 L + PTop (mTop L)) := by
          ring
      _ ≤ (sumTMchg modeX K L + bankMchg L + εFSMchg modeX K) * 2 ^ 256 +
            ((2 ^ 256 : ℕ) : ℝ≥0) * (sumTP17 modeX K.K0 L + PTop (mTop L)) := by gcongr
      _ = _ := by rw [hMc]; ring
  cases hm : mchgMeta q with
  | none =>
    have hret0 : (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card = 0 := by
      rw [hm] at hret_c; exact Nat.le_zero.mp hret_c
    have hamb : ∀ a, ambOfLog (L ++ [(q, a)]) = ambOfLog L := fun a => by
      funext i; unfold ambOfLog
      rw [mchgHitLeaves_snoc_of_not_hit i L q a (fun d ⟨_, _, h, _⟩ => by rw [hm] at h; cases h)]
    have hB : ∀ a, bankMchg (L ++ [(q, a)]) ≤ bankMchg L := fun a => by
      unfold bankMchg; rw [hamb a]
      gcongr
      simp only [List.length_append, List.length_singleton]; omega
    have hO : ∀ a, (if BadMain S modeX K.capOffs (L ++ [(q, a)]) ∨ BadOff (L ++ [(q, a)]) then 0 else
          ∑ j ∈ Finset.range L.length, ratioMchg modeX L (L ++ [(q, a)]) j * termMchg modeX K L j) ≤
        sumTMchg modeX K L := fun a => by
      split_ifs
      · exact zero_le
      · unfold sumTMchg
        refine Finset.sum_le_sum fun j _ => ?_
        rw [ratioMchg_eq_one modeX _ _ _ ?_, one_mul]
        intro I hI; funext i
        refine rootAmb_snoc_eq_at S (nodeMchg_inv hProg K.capsMchg hfbL hrcL hI).hCaps i
          fun ci root _ _ => ⟨fun hR => absurd hR hnr, ?_⟩
        rintro ⟨isInt', d, j', hd1, hm', hmem⟩; rw [hm] at hm'; cases hm'
    have h1 : ((satisfying fun a : Digest => BadMain S modeX K.capOffs (L ++ [(q, a)])).card : ℝ≥0) ≤
        fullBadCount := by
      have := hbm0; rw [hret0, add_zero] at this; exact_mod_cast this
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hO a
    have h3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hB a
    rw [Finset.sum_const, Finset.card_univ, hcardD, nsmul_eq_mul] at h2 h3
    rw [hMc] at h2 h3
    calc _ ≤ (fullBadCount : ℝ≥0) + 2 ^ 256 * sumTMchg modeX K L + 2 ^ 256 * bankMchg L := by gcongr
      _ ≤ εFSMchg modeX K * 2 ^ 256 + 2 ^ 256 * sumTMchg modeX K L + 2 ^ 256 * bankMchg L := by gcongr
      _ = _ := by ring
  | some v =>
    obtain ⟨isInt, tree, d, j₀, bw⟩ := v
    obtain ⟨htr, hdT, -, hbw, -⟩ := mchgMeta_bounds hm
    have hbw31 : bw < 31 := by unfold isTopMchg at htop; rw [hm] at htop; simpa using htop
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0; rw [hbw] at hbw31; simp [mchgBytes] at hbw31
      · exact h0
    subst hbw
    have hdH : d ≤ whirH tree := (whirH_eq_mchgTreeHt tree htr).symm ▸ hdT
    have hb24 : 24 ≤ mchgBytes tree d := (mchgBytes_range htr hdT).1
    have hrow : mchgNodeRowOK tree d = true := by
      have h := mchgOKMC_ok
      unfold mchgOKMC at h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
      have h' := (h.2 tree htr).2 (d - 1) (by omega)
      rwa [Nat.sub_add_cancel hd1] at h'
    obtain ⟨hβ1, hβ2, hrowI⟩ := mchgNodeRow_unpack htr hd1 hdH hbw31 hrow
    have ha0 : 0 < whirA tree - 1 := by interval_cases tree <;> decide
    have hb32 : mchgBytes tree d ≤ 32 := (mchgBytes_range htr hdT).2
    -- hits move only tree `tree`, by the span
    have hhit_eq : ∀ a d', isMchgHitAt L tree d' q a → d' = d := by
      rintro a d' ⟨_, _, h, _⟩; rw [hm] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.2.1.symm
    have hoth : ∀ a i, i ≠ tree → mchgHitLeaves i (L ++ [(q, a)]) = mchgHitLeaves i L := fun a i hi =>
      mchgHitLeaves_snoc_of_not_hit i L q a fun d' ⟨_, _, h, _⟩ => by
        rw [hm] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact hi h.2.1.symm
    have hnohit : ∀ a, ¬ isMchgHitAt L tree d q a →
        mchgHitLeaves tree (L ++ [(q, a)]) = mchgHitLeaves tree L := fun a ha =>
      mchgHitLeaves_snoc_of_not_hit tree L q a fun d' h' => by
        obtain rfl := hhit_eq a d' h'; exact ha h'
    have hyeshit : ∀ a, isMchgHitAt L tree d q a →
        mchgHitLeaves tree (L ++ [(q, a)]) = mchgHitLeaves tree L + mchgSpan tree d := fun a ha =>
      mchgHitLeaves_snoc_hit htr hd1 hdT ha
    have hlen : ∀ a, logCap - (L ++ [(q, a)]).length = logCap - L.length - 1 := fun a => by
      simp only [List.length_append, List.length_singleton]; omega
    obtain ⟨Rst, hRstdef⟩ : ∃ Rst : ℝ≥0, Rst = ∑ i ∈ (Finset.range 3).erase tree,
        (mchgEps1 i * (Lvm6.Whir.mchgW1 i (ambOfLog L i).1 - 1) + mchgEps2 i * (Lvm6.Whir.mchgP2 i (ambOfLog L i).2 - 1)).toNNReal :=
      ⟨_, rfl⟩
    have hRst : ∀ a, ∑ i ∈ (Finset.range 3).erase tree,
        (mchgEps1 i * (Lvm6.Whir.mchgW1 i (ambOfLog (L ++ [(q, a)]) i).1 - 1) + mchgEps2 i * (Lvm6.Whir.mchgP2 i (ambOfLog (L ++ [(q, a)]) i).2 - 1)).toNNReal =
          Rst := fun a => by
      rw [hRstdef]; refine Finset.sum_congr rfl fun i hi => ?_
      simp only [ambOfLog, hoth a i (Finset.ne_of_mem_erase hi)]
    have hbankL : bankMchg L = ((logCap - L.length : ℕ) : ℝ≥0) *
        ((mchgEps1 tree).toNNReal * ((Lvm6.Whir.mchgW1 tree (mchgHitLeaves tree L)).toNNReal - 1) +
          (mchgEps2 tree).toNNReal * ((Lvm6.Whir.mchgP2 tree (mchgHitLeaves tree L)).toNNReal - 1) + Rst) := by
      unfold bankMchg; rw [mchgX_toNNReal_split htr, hRstdef]; rfl
    have hbank' : ∀ a, bankMchg (L ++ [(q, a)]) =
        (mchgEps1 tree).toNNReal * ((logCap - L.length - 1 : ℕ) : ℝ≥0) *
            ((Lvm6.Whir.mchgW1 tree (mchgHitLeaves tree (L ++ [(q, a)]))).toNNReal - 1) +
          (mchgEps2 tree).toNNReal * ((logCap - L.length - 1 : ℕ) : ℝ≥0) *
            ((Lvm6.Whir.mchgP2 tree (mchgHitLeaves tree (L ++ [(q, a)]))).toNNReal - 1) +
          ((logCap - L.length - 1 : ℕ) : ℝ≥0) * Rst := fun a => by
      unfold bankMchg; rw [mchgX_toNNReal_split htr, hRst a, hlen a]; simp only [ambOfLog]; ring
    -- the hit count
    have hcM : L.length * 2 ^ (8 * (32 - mchgBytes tree d)) ≤ 2 ^ 256 := by
      have hlc : L.length ≤ 2 ^ 120 := hl.le
      calc L.length * 2 ^ (8 * (32 - mchgBytes tree d)) ≤ 2 ^ 120 * 2 ^ 64 :=
            Nat.mul_le_mul hlc (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ ≤ 2 ^ 256 := by norm_num
    have hchit : (Finset.univ.filter fun a : Digest => isMchgHitAt L tree d q a).card ≤
        L.length * 2 ^ (8 * (32 - mchgBytes tree d)) :=
      (Finset.card_le_card fun a ha => by
        rw [mem_satisfying]; exact (Finset.mem_filter.mp ha).2).trans (card_isMchgHitAt_le hd1 hb24 q)
    -- first bank term
    have hF1 : 1 ≤ ((((whirA tree - 1 : ℕ) : ℝ≥0) + ((mchgSpan tree d : ℕ) : ℝ≥0)) /
        ((whirA tree - 1 : ℕ) : ℝ≥0)) ^ whirW tree :=
      one_le_pow₀ ((one_le_div (by exact_mod_cast ha0)).mpr le_self_add)
    have hF2 : 1 ≤ ((((2 ^ whirH tree : ℕ) : ℝ≥0) + ((mchgSpan tree d : ℕ) : ℝ≥0)) /
        ((2 ^ whirH tree : ℕ) : ℝ≥0)) ^ whirW tree :=
      one_le_pow₀ ((one_le_div (by positivity)).mpr le_self_add)
    have hsB1 := Lvm.Bank.bank_step_sum_le hcardD hMpos (ε := (mchgEps1 tree).toNNReal)
      (W := (Lvm6.Whir.mchgW1 tree (mchgHitLeaves tree L)).toNNReal)
      (φ := ((((whirA tree - 1 : ℕ) : ℝ≥0) + ((mchgSpan tree d : ℕ) : ℝ≥0)) /
        ((whirA tree - 1 : ℕ) : ℝ≥0)) ^ whirW tree - 1) hl
      (by
        have h := ENNReal.toNNReal_mono (Lvm6.Whir.mchgW1_ne_top htr (mchgHitLeaves tree L))
          (Lvm6.Whir.one_le_mchgW1 htr _)
        rw [ENNReal.toNNReal_one] at h; exact h)
      (fun a => (mchgEps1 tree).toNNReal * ((logCap - L.length - 1 : ℕ) : ℝ≥0) *
        ((Lvm6.Whir.mchgW1 tree (mchgHitLeaves tree (L ++ [(q, a)]))).toNNReal - 1))
      (fun a => isMchgHitAt L tree d q a) _ hchit hcM
      (fun a ha => by simp only [hnohit a ha]; exact le_rfl)
      (fun a ha => by
        simp only [hyeshit a ha]
        refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) (by positivity)
        rw [add_tsub_cancel_of_le hF1]
        have h := ENNReal.toNNReal_mono (ENNReal.mul_ne_top (Lvm6.Whir.mchgW1_ne_top htr _)
          (ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
            (Lvm6.Whir.treeA_cast_ne_zero htr)))) (Lvm6.Whir.mchgW1_add_le htr (mchgHitLeaves tree L) (mchgSpan tree d))
        simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_div,
          ENNReal.toNNReal_natCast] at h
        rw [Nat.cast_add] at h
        exact h)
      (beta_rate_le hl hb32 _) hβ1
    have hsB2 := Lvm.Bank.bank_step_sum_le hcardD hMpos (ε := (mchgEps2 tree).toNNReal)
      (W := (Lvm6.Whir.mchgP2 tree (mchgHitLeaves tree L)).toNNReal)
      (φ := ((((2 ^ whirH tree : ℕ) : ℝ≥0) + ((mchgSpan tree d : ℕ) : ℝ≥0)) /
        ((2 ^ whirH tree : ℕ) : ℝ≥0)) ^ whirW tree - 1) hl
      (by
        have h := ENNReal.toNNReal_mono (Lvm6.Whir.mchgP2_ne_top tree (mchgHitLeaves tree L))
          (Lvm6.Whir.one_le_mchgP2 tree _)
        rw [ENNReal.toNNReal_one] at h; exact h)
      (fun a => (mchgEps2 tree).toNNReal * ((logCap - L.length - 1 : ℕ) : ℝ≥0) *
        ((Lvm6.Whir.mchgP2 tree (mchgHitLeaves tree (L ++ [(q, a)]))).toNNReal - 1))
      (fun a => isMchgHitAt L tree d q a) _ hchit hcM
      (fun a ha => by simp only [hnohit a ha]; exact le_rfl)
      (fun a ha => by
        simp only [hyeshit a ha]
        refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) (by positivity)
        rw [add_tsub_cancel_of_le hF2]
        have h := ENNReal.toNNReal_mono (ENNReal.mul_ne_top (Lvm6.Whir.mchgP2_ne_top tree _)
          (ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
            (Lvm6.Whir.pow_treeH_cast_ne_zero tree))))
          (Lvm6.Whir.mchgP2_add_le tree (mchgHitLeaves tree L) (mchgSpan tree d))
        simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_div,
          ENNReal.toNNReal_natCast] at h
        rw [Nat.cast_add] at h
        exact h)
      (beta_rate_le hl hb32 _) hβ2
    -- open terms
    have hF3 : 1 ≤ ((((2 ^ whirH tree : ℕ) : ℝ≥0) + ((mchgYMax tree : ℕ) : ℝ≥0)) /
        ((2 ^ whirH tree : ℕ) : ℝ≥0)) ^ whirW tree :=
      one_le_pow₀ ((one_le_div (by positivity)).mpr le_self_add)
    have hopen := Lvm.Bank.open_rise_sum_le hcardD hMpos (Finset.range L.length) (fun j => termMchg modeX K L j)
      (fun a j => if BadMain S modeX K.capOffs (L ++ [(q, a)]) ∨ BadOff (L ++ [(q, a)]) then 0 else
        ratioMchg modeX L (L ++ [(q, a)]) j * termMchg modeX K L j) _ (one_le_mul hF1 hF3)
      (fun j a => ratioMchg modeX L (L ++ [(q, a)]) j ≠ 1) (mchgRMaxMC tree d * 2 ^ (8 * (32 - mchgBytes tree d)))
      (fun j _ => (Finset.card_le_card fun a ha => by
        rw [mem_satisfying]; exact (Finset.mem_filter.mp ha).2).trans
        (card_ratioMchg_ne_one_le modeX hProg K.capsMchg hm hd1 htr hfbL h28L hrcL hoff hl j))
      (fun a j _ h => by
        split_ifs
        · exact zero_le
        · rw [not_not.mp h, one_mul])
      (fun a j _ _ => by
        split_ifs with hbad
        · exact zero_le
        · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h := ratioMchg_le_rise modeX hProg K.capsMchg hm hd1 htr (a := a)
            (fun hf => hbad (Or.inl (Or.inl hf))) (fun ht => hbad (Or.inl (Or.inr (Or.inr (Or.inl ht)))))
            hrcL (fun ho => hbad (Or.inr ho)) hl j
          simp only [Nat.cast_add] at h; exact h)
    rw [kappa_trunc_eq hb32] at hopen
    -- bad answers
    have hret1 := hret_c
    rw [hm] at hret1; dsimp only at hret1; rw [if_pos ⟨hd1, hbw31⟩] at hret1
    have hnb : ((satisfying fun a : Digest => BadMain S modeX K.capOffs (L ++ [(q, a)])).card : ℝ≥0) ≤
        ((fullBadCount : ℝ≥0) / 2 ^ 256 + ((mchgRMaxMC tree d * mchgLMax tree d : ℕ) : ℝ≥0) /
          2 ^ (8 * mchgBytes tree d)) * ((2 ^ 256 : ℕ) : ℝ≥0) := by
      rw [← kappa_trunc_eq hb32, hMc, add_mul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
      have h := hbm0.trans (Nat.add_le_add_left hret1 _)
      rw [Nat.mul_comm (mchgLMax tree d)] at h
      exact_mod_cast h
    have hBeq : ∑ a : Digest, bankMchg (L ++ [(q, a)]) =
        ∑ a : Digest, (mchgEps1 tree).toNNReal * ((logCap - L.length - 1 : ℕ) : ℝ≥0) *
            ((Lvm6.Whir.mchgW1 tree (mchgHitLeaves tree (L ++ [(q, a)]))).toNNReal - 1) +
          ∑ a : Digest, (mchgEps2 tree).toNNReal * ((logCap - L.length - 1 : ℕ) : ℝ≥0) *
            ((Lvm6.Whir.mchgP2 tree (mchgHitLeaves tree (L ++ [(q, a)]))).toNNReal - 1) +
          ((2 ^ 256 : ℕ) : ℝ≥0) * (((logCap - L.length - 1 : ℕ) : ℝ≥0) * Rst) := by
      simp only [hbank']
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcardD,
        nsmul_eq_mul]
    have hOeq : ∀ a : Digest, (if BadMain S modeX K.capOffs (L ++ [(q, a)]) ∨ BadOff (L ++ [(q, a)]) then (0 : ℝ≥0) else
        ∑ j ∈ Finset.range L.length, ratioMchg modeX L (L ++ [(q, a)]) j * termMchg modeX K L j) =
        ∑ j ∈ Finset.range L.length, (if BadMain S modeX K.capOffs (L ++ [(q, a)]) ∨ BadOff (L ++ [(q, a)]) then 0 else
          ratioMchg modeX L (L ++ [(q, a)]) j * termMchg modeX K L j) := fun a => by
      split_ifs <;> simp
    rw [← hMc, Finset.sum_congr rfl fun a _ => hOeq a]
    exact trunc_assemble (hBeq.le.trans (add_le_add (add_le_add hsB1 hsB2) le_rfl)) hbankL
      (Nat.cast_le.mpr (by omega)) hnb hopen hsmchg.le hrowI (by unfold εFSMchg; exact le_max_right _ _)

set_option maxHeartbeats 400000 in
/-- Case Fiat-Shamir query (`qTag q = 3`): no Merkle answer, so hit weight and node ambiguities are unchanged; the
bank releases `mchgX (ambOfLog L)` once (`Lvm.Bank.bank_release_le`), which pays the excess `mchgX θ` of the one new
group's start bound `εM + mchgX θ` at `θ = rootAmb ≤ ambOfLog L` (`rootAmb_le_ambOfLog`, `mchgX_mono`). -/
private theorem muMchg_step_fs (K : KCertMchg S modeX R) (hNoFS : NoMerkleFS S modeX)
    (hProg : MchgProgOK S modeX) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (hμ : μMchg modeX K L < 1) (hq : q ∉ L.map Prod.fst) (hoff : ¬ BadOff L)
    (htag : qTag q = 3) :
    ∑ a : Digest, μMchg modeX K (L ++ [(q, a)]) ≤ (μMchg modeX K L + εFSMchg modeX K) * 2 ^ 256 := by
  classical
  obtain ⟨hbmL, hsp17, hsmchg⟩ := muMchg_lt_one modeX hoff hμ
  have hfbL : ¬ FullBad L := fun h => hbmL (Or.inl h)
  have hp17L : ¬ BadP17 L := fun h => hbmL (Or.inr (Or.inl h))
  have h28L : ¬ BadTop L := fun h => hbmL (Or.inr (Or.inr (Or.inl h)))
  have hrcL : ¬ BadRootCap K.capOffs L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hretL : ¬ BadRetro S modeX L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hμL : μMchg modeX K L = sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L := by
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
  have hgood1 : ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
      sumTP17 modeX K.K0 (L ++ [(q, a)]) = X1 + termP17 modeX K.K0 (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumTP17_good modeX K.K0 K.capsOK (fun hf => ha (Or.inl hf)) (fun hp => ha (Or.inr (Or.inl hp)))
      (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) hq
    rw [← hXD1, add_right_comm] at h1
    exact add_right_cancel h1
  have hgood2 : ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
      (∀ j, ratioMchg modeX L (L ++ [(q, a)]) j = 1) →
      sumTMchg modeX K (L ++ [(q, a)]) ≤ X2 + termMchg modeX K (L ++ [(q, a)]) L.length := by
    intro a ha hr
    have h1 := sumTMchg_snoc_le_of_one modeX K hProg (fun hf => ha (Or.inl hf)) hrcL hq hr
    rw [← hXD2, add_right_comm X2 D2] at h1
    exact le_of_add_le_add_right h1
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
  -- The six `BadMain` disjuncts, each bounded by a named card lemma: `fullBadCap_step_frac` (FullBad with CapHit,
  -- whose cap part is `0` off 64-byte queries), `card_badP17_snoc`, `card_badTop_snoc`, `card_badRetro_snoc`,
  -- `card_badRootCap_snoc` (`0` off root queries).
  have hcL : ¬ CapHit K.capOffs L := fun h => hbmL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hFC : (satisfying fun a : Digest => FullBad (L ++ [(q, a)]) ∨ CapHit K.capOffs (L ++ [(q, a)])).card ≤
      if q.size = 64 then (3 + K.capN) * 2 ^ 120 else fullBadCount := by
    refine le_trans (Finset.card_le_card fun a ha => ?_) (fullBadCap_step_frac K.capOffs_le hfbL hcL hq hl)
    rw [mem_satisfying] at ha; simpa using ha
  have hFC_n : q.size ≠ 64 → (satisfying fun a : Digest => FullBad (L ++ [(q, a)]) ∨ CapHit K.capOffs (L ++ [(q, a)])).card ≤ fullBadCount := fun h => by
    have := hFC; rwa [if_neg h] at this
  have hRC := card_badRootCap_snoc K.capOffs_le (q := q) hrcL
  have hRC_n : ¬ IsRootQ q → (satisfying fun a : Digest => BadRootCap K.capOffs (L ++ [(q, a)])).card = 0 := fun h => by
    have := hRC; rw [if_neg h] at this; exact Nat.eq_zero_of_le_zero this
  have hbm_split := card_badMain_snoc_le S modeX K.capOffs L q
  -- Helper for non-FS queries (`qTag q ≠ 3`): zero new P17 and zero new MCHG nodes
  have hno_nodes : qTag q ≠ 3 →
      ∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) →
        termP17 modeX K.K0 (L ++ [(q, a)]) L.length = 0 ∧
        termMchg modeX K (L ++ [(q, a)]) L.length = 0 := by
    intro hne3 a ha
    obtain ⟨hns1, hnc1, hns2, hnc2⟩ := hNoFS L q hne3
    constructor
    · apply termP17_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeP17_new S modeX K.capsOK (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, _⟩
      · exact hns1 ⟨x, hx⟩
      · exact hnc1 ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
    · apply termMchg_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeMchg_new S modeX I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k', h', caps', jcs', hC, _⟩
      · exact hns2 ⟨x, hx⟩
      · exact hnc2 ⟨i, I₀, msg, k', h', caps', jcs', hC⟩
  have ht3 : qTag q = 3 := htag
  have hne0 : qTag q ≠ 0 := by rw [ht3]; decide
  have hm_none : mchgMeta q = none := by
    cases hm : mchgMeta q with
    | none => rfl
    | some m => have := mchgMeta_qTag hm; rw [ht3] at this; cases this
  have htop_f : isTopMchg q = false := by unfold isTopMchg; rw [hm_none]
  have hmtop : ∀ a, mTop (L ++ [(q, a)]) = mTop L := fun a => by rw [mTop_snoc, htop_f]; simp
  have hnh : ∀ a, ∀ i d, 1 ≤ d → ¬ isMchgHitAt L i d q a := fun a => noHit_of_meta_none hm_none
  set Xb := (mchgX (ambOfLog L)).toNNReal with hXb
  set Bn := ((logCap - (L.length + 1) : ℕ) : ℝ≥0) * Xb with hBn
  have hBnq : ∀ a, bankMchg (L ++ [(q, a)]) = Bn := fun a => bankMchg_snoc_eq (hnh a)
  have hBn2 : Bn + Xb = bankMchg L := by unfold bankMchg; exact bank_split hl _
  have hbm_le : (satisfying fun a : Digest => BadMain S modeX K.capOffs (L ++ [(q, a)])).card ≤ fullBadCount := by
    have hp17_0 : (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])).card = 0 := by
      have h := card_badP17_snoc (q := q) hp17L hl; rw [ite_eq_right hne0] at h; exact Nat.eq_zero_of_le_zero h
    have h28_0 : (satisfying fun a : Digest => BadTop (L ++ [(q, a)])).card = 0 := by
      have h := card_badTop_snoc (q := q) h28L; rw [hm_none] at h; exact Nat.eq_zero_of_le_zero h
    have hret_0 : (satisfying fun a : Digest => BadRetro S modeX (L ++ [(q, a)])).card = 0 := by
      have h := card_badRetro_snoc S modeX (q := q) hfbL h28L hoff hretL hl; rw [hm_none] at h; exact Nat.eq_zero_of_le_zero h
    have hFC3 := hFC_n (size_ne_64_of_qTag hne0)
    have hRC3 := hRC_n fun ⟨_, _, _, _, hm⟩ => by rw [hm_none] at hm; cases hm
    have hsplit := hbm_split
    omega
  -- Master bound given upper bounds `newF1, newF2` on the newly created P17 and MCHG node terms
  suffices hsuff : ∀ (newF1 newF2 : Digest → ℝ≥0),
      (∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) → termP17 modeX K.K0 (L ++ [(q, a)]) L.length ≤ newF1 a) →
      (∀ a, ¬ BadMain S modeX K.capOffs (L ++ [(q, a)]) → termMchg modeX K (L ++ [(q, a)]) L.length ≤ newF2 a) →
      ∑ a : Digest, (newF1 a + newF2 a) ≤
        2 ^ 256 * (D1 + D2 + max (K.K0.ε + K.K0.εB) K.εM + Xb) →
      ∑ a : Digest, μMchg modeX K (L ++ [(q, a)]) ≤
        (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L + εFSMchg modeX K) * 2 ^ 256 by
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
      · have hN := (isNodeP17_new S modeX K.capsOK (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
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
        exact (le_trans (le_max_left _ _) (le_add_of_nonneg_left zero_le)).trans le_self_add
    -- Case 2: `ChildQP17`
    · by_cases hcp : ∃ i I₀ msg k hs hb' caps, ChildQP17 S modeX L q i I₀ msg k hs hb' caps
      · obtain ⟨i, I₀, msg, k, hs, hb', caps, hC⟩ := hcp
        refine hsuff (fun a => gterm K.K0 (S.childNI I₀.x k hs hb' caps a)) (fun _ => 0)
          (fun a ha => ?_) (fun a ha => ?_) ?_
        · have hN := (isNodeP17_new S modeX K.capsOK (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) _).mpr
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
            exact le_trans hg ((le_trans le_self_add le_self_add).trans le_self_add)
          · obtain ⟨-, hbd⟩ := (S.atS _).steps_inv (wellShaped_wordOfP17 S L) (nodeP17_inv hI) _ hst
            obtain ⟨pb, h1, h2, h3, h4⟩ := hbd (by
              simp only [List.length_nil]; exact List.length_pos_of_ne_nil hm)
            simp only at h1 h2 h3 h4
            rw [← escR_opens' _ h4, ← escR_opens' _ h4]
            exact (group_le K.K0 h1 h3 h2).trans ((le_trans (le_max_left _ _) (le_add_of_nonneg_left zero_le)).trans le_self_add)
      -- Case 3: `SeedQMchg`
      · by_cases hsm : ∃ x, SeedQMchg S modeX L q x
        · obtain ⟨x, hx⟩ := hsm
          refine hsuff (fun _ => 0) (fun a => gtermMchg modeX K (L ++ [(q, a)]) (seedMchgNI S x))
            (fun a ha => ?_) (fun a ha => ?_) ?_
          · rw [termP17_of_not_node]
            rintro ⟨I, hI⟩
            rcases (isNodeP17_new S modeX K.capsOK (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) I).mp hI with
              ⟨x', hx', _⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, _⟩
            · exact hsp ⟨x', hx'⟩
            · exact hcp ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
          · have hN := (isNodeMchg_new S modeX (a := a) (seedMchgNI S x)).mpr (Or.inl ⟨x, hx, rfl⟩)
            rw [termMchg_of_node modeX K (fun h => ha (Or.inl h)) hN]
            exact contribMchg_le_gterm modeX K _ _ _
          · have h0 : ∀ a, gtermMchg modeX K (L ++ [(q, a)]) (seedMchgNI S x) = 0 := fun a => by
              unfold gtermMchg seedMchgNI
              rw [dite_eq_left ⟨hx.1, hx.2.1⟩, ((K.specM x hx.1 hx.2.1).S _).start_V [] [] rfl]
              simp
            simp [h0]
        -- Case 4: `ChildQMchg`
        · by_cases hcm : ∃ i I₀ msg k' h' caps' jcs', ChildQMchg S modeX L q i I₀ msg k' h' caps' jcs'
          · obtain ⟨i, I₀, msg, k', h', caps', jcs', hC⟩ := hcm
            refine hsuff (fun _ => 0) (fun a => gtermMchg modeX K (L ++ [(q, a)]) (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a))
              (fun a ha => ?_) (fun a ha => ?_) ?_
            · rw [termP17_of_not_node]
              rintro ⟨I, hI⟩
              rcases (isNodeP17_new S modeX K.capsOK (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) I).mp hI with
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
              have hInv₀ := nodeMchg_inv hProg K.capsMchg hfbL hrcL hI₀
              set AS := K.specM I₀.x hvx hmx
              set σ := logSnap S L caps' jcs'
              have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
              -- Express the sum over `a : Digest` via `S.chal_sum` and `AS.sample`
              have hsum_step : ∀ (θ : Amb) (σs_pre : List Snap),
                  AReachθ θ (S.P I₀.x) [] [] h' σs_pre →
                  (S.P I₀.x).after h' = some (.sample k') →
                  SnapOKθ θ h' σ →
                  (∀ a : Digest, gtermMchg modeX K (L ++ [(q, a)]) (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a) =
                    ((AS.S θ).V [] (h' ++ [.sample (S.chal a)]) (σs_pre ++ [σ])).toNNReal) →
                  ∑ a : Digest, gtermMchg modeX K (L ++ [(q, a)]) (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a) ≤
                    2 ^ 256 * ((AS.S θ).V [] h' σs_pre).toNNReal := by
                intro θ σs_pre hA_pre hP_pre hSnap_pre hgt_eq
                have hcs := S.chal_sum (f := fun c : E => ((AS.S θ).V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal)
                rw [Finset.sum_congr rfl (fun a _ => hgt_eq a), hcs]
                have hne_top : ∀ c ∈ (Finset.univ : Finset E), (AS.S θ).V [] (h' ++ [.sample c]) (σs_pre ++ [σ]) ≠ ⊤ :=
                  fun c _ => ne_top_of_le_ne_top ENNReal.one_ne_top ((AS.S θ).le_one _ _ _)
                have hne_pre : (AS.S θ).V [] h' σs_pre ≠ ⊤ :=
                  ne_top_of_le_ne_top ENNReal.one_ne_top ((AS.S θ).le_one _ _ _)
                rw [sum_toNNReal_of_le_one Finset.univ _ hne_top]
                have hsamp := (AS.S θ).sample σ hA_pre hP_pre (by simpa using hSnap_pre)
                have hcardE : (Fintype.card E : ENNReal) = (2 : ENNReal) ^ 192 := by
                  rw [BF64.card_ext3, Nat.cast_pow, Nat.cast_ofNat]
                have hsum_enn : ∑ c : E, (AS.S θ).V [] (h' ++ [.sample c]) (σs_pre ++ [σ]) ≤
                    (2 : ENNReal) ^ 192 * (AS.S θ).V [] h' σs_pre := by
                  have hmul := mul_le_mul_of_nonneg_left hsamp (show (0 : ENNReal) ≤ (Fintype.card E : ENNReal) from zero_le)
                  rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
                    (ENNReal.natCast_ne_top _), one_mul, hcardE] at hmul
                  exact hmul
                have hsum_nn : (∑ c : E, (AS.S θ).V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal ≤
                    (2 : ℝ≥0) ^ 192 * ((AS.S θ).V [] h' σs_pre).toNNReal := by
                  refine toNNReal_le_of_le_one ?_
                  calc ∑ c : E, (AS.S θ).V [] (h' ++ [.sample c]) (σs_pre ++ [σ])
                      ≤ (2 : ENNReal) ^ 192 * (AS.S θ).V [] h' σs_pre := hsum_enn
                    _ = (((2 : ℝ≥0) ^ 192 * ((AS.S θ).V [] h' σs_pre).toNNReal : ℝ≥0) : ENNReal) := by
                        rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_toNNReal hne_pre]
                calc (2 : ℝ≥0) ^ 64 * (∑ c : E, (AS.S θ).V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal
                    ≤ (2 : ℝ≥0) ^ 64 * ((2 : ℝ≥0) ^ 192 * ((AS.S θ).V [] h' σs_pre).toNNReal) :=
                      mul_le_mul_of_nonneg_left hsum_nn zero_le
                  _ = (2 : ℝ≥0) ^ 256 * ((AS.S θ).V [] h' σs_pre).toNNReal := by
                      rw [← mul_assoc, ← pow_add, show (64 : ℕ) + 192 = 256 from rfl]
              by_cases hmsg : msg = []
              · -- Continuation (`msg = []`): paid 100% by `D2` (`tdropMchg`)!
                unfold MchgBridge at hb; rw [ite_eq_left hmsg] at hb
                obtain ⟨hIp, rfl, rfl, rfl⟩ := hb
                have hSnap : SnapOKθ (rootAmb S L I₀.caps I₀.jcs) I₀.h σ := snapOKθ_logSnap S hInv₀.hAl hInv₀.hCaps
                have hsum1 := hsum_step _ I₀.σs hInv₀.hA (hIp ▸ hInv₀.hP) hSnap (fun a => by
                  have hch : childMchgNI S L L.length I₀ msg k' I₀.h I₀.caps I₀.jcs a =
                      ⟨I₀.x, k' (S.chal a), I₀.h ++ [.sample (S.chal a)], I₀.σs ++ [σ], I₀.gjs ++ [L.length],
                        I₀.caps, I₀.jcs⟩ := by unfold childMchgNI; simp only [hmsg, ↓reduceIte]; rfl
                  rw [hch]; unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩, rootAmb_snoc_eq_of_none S hInv₀.hCaps hm_none])
                have hg_eq : ((AS.S (rootAmb S L I₀.caps I₀.jcs)).V [] I₀.h I₀.σs).toNNReal = gtermMchg modeX K L I₀ := by
                  unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩]
                have hg_le_D2 : gtermMchg modeX K L I₀ ≤ D2 := by
                  have hq' : toQ (qi, ai).2.toList = q := by rw [hqeq]; simp [hmsg]
                  have hcont : ContMchg I₀ := ⟨k', hIp⟩
                  have ht : tdropMchg modeX K L q i = gtermMchg modeX K L I₀ := by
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
                exact le_trans hg_le_D2 ((le_trans le_add_self le_self_add).trans le_self_add)
              · -- Fresh group (`msg ≠ []`): paid by `K.εM` via `AS.bound`!
                unfold MchgBridge at hb; rw [ite_eq_right hmsg] at hb
                -- First show `gtermMchg K I₀ < 1` (since `I₀.p` is not `.sample` when `msg ≠ []`!)
                have hnot_cont : ¬ ContMchg I₀ := by
                  rintro ⟨k0, hk0⟩
                  rw [hk0] at hb
                  exact mchgMoveSteps_not_sample_of_ne_nil hb hmsg rfl
                have hV0_lt : (AS.S (rootAmb S L I₀.caps I₀.jcs)).V [] I₀.h I₀.σs < 1 := by
                  have hle_sum : gtermMchg modeX K L I₀ ≤ sumTMchg modeX K L := by
                    have h1 : termMchg modeX K L i = gtermMchg modeX K L I₀ := by
                      rw [termMchg_of_node modeX K hfbL hI₀]; unfold contribMchg
                      rw [ite_eq_right (fun h => hnot_cont h.1)]
                    rw [← h1]
                    exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
                  have hlt1 : ((AS.S (rootAmb S L I₀.caps I₀.jcs)).V [] I₀.h I₀.σs).toNNReal < 1 := by
                    have : gtermMchg modeX K L I₀ < 1 := lt_of_le_of_lt hle_sum hsmchg
                    unfold gtermMchg at this; rwa [dite_eq_left ⟨hvx, hmx⟩] at this
                  have hne : (AS.S (rootAmb S L I₀.caps I₀.jcs)).V [] I₀.h I₀.σs ≠ ⊤ :=
                    ne_top_of_le_ne_top ENNReal.one_ne_top ((AS.S (rootAmb S L I₀.caps I₀.jcs)).le_one _ _ _)
                  rw [← ENNReal.coe_toNNReal hne]; exact_mod_cast hlt1
                -- Extract `(p0, h0, σs0)` with `(AS.S (rootAmb S L I₀.caps I₀.jcs)).D [] h0 σs0` and `MchgMoveSteps` to `h'`
                have hstart : ∃ (p0 : VerifierProgram Bool) (h0 : List Ev) (σs0 : List Snap),
                    AReachθ (rootAmb S L I₀.caps I₀.jcs) (S.P I₀.x) [] [] h0 σs0 ∧ (S.P I₀.x).after h0 = some p0 ∧
                    AlignMchg S L I₀.caps I₀.jcs h0 ∧ (AS.S (rootAmb S L I₀.caps I₀.jcs)).D [] h0 σs0 ∧
                    MchgMoveSteps S L L.length I₀.x (p0, h0, I₀.caps, I₀.jcs, msg)
                      (.sample k', h', caps', jcs', []) := by
                  cases hIp : I₀.p with
                  | query i_q ps_q k_q =>
                    rw [hIp] at hb
                    obtain ⟨hex, hsteps⟩ := hb
                    set rows := Classical.choose hex
                    have hans : AnsOK I₀.h I₀.σs i_q ps_q rows := (Classical.choose_spec hex).1
                    have hA0 : AReachθ (rootAmb S L I₀.caps I₀.jcs) (S.P I₀.x) [] [] (I₀.h ++ [.query rows]) I₀.σs :=
                      hInv₀.hA.query (hIp ▸ hInv₀.hP) (by simpa using hans)
                    have hP0 : (S.P I₀.x).after (I₀.h ++ [.query rows]) = some (k_q rows) := by
                      rw [after_snoc (hIp ▸ hInv₀.hP)]; simp [VerifierProgram.after]
                    have hV_q : (AS.S (rootAmb S L I₀.caps I₀.jcs)).V [] (I₀.h ++ [.query rows]) I₀.σs < 1 :=
                      lt_of_le_of_lt ((AS.S (rootAmb S L I₀.caps I₀.jcs)).query hInv₀.hA (hIp ▸ hInv₀.hP) (by simpa using hans)) hV0_lt
                    have hmove : (k_q rows).IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hmsg rfl
                    have hD0 : (AS.S (rootAmb S L I₀.caps I₀.jcs)).D [] (I₀.h ++ [.query rows]) I₀.σs := by
                      by_contra hnotD
                      exact absurd ((AS.S (rootAmb S L I₀.caps I₀.jcs)).moveEnd hA0 hP0 hmove hnotD) (not_le.mpr hV_q)
                    exact ⟨k_q rows, I₀.h ++ [.query rows], I₀.σs, hA0, hP0,
                      by unfold AlignMchg; rw [commits_append, hInv₀.hAl]; simp [commits], hD0, hsteps⟩
                  | _ =>
                    rw [hIp] at hb
                    have hsteps : MchgMoveSteps S L L.length I₀.x (I₀.p, I₀.h, I₀.caps, I₀.jcs, msg)
                        (.sample k', h', caps', jcs', []) := by simpa [hIp] using hb
                    have hmove : I₀.p.IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hmsg rfl
                    have hD0 : (AS.S (rootAmb S L I₀.caps I₀.jcs)).D [] I₀.h I₀.σs := by
                      by_contra hnotD
                      exact absurd ((AS.S (rootAmb S L I₀.caps I₀.jcs)).moveEnd hInv₀.hA hInv₀.hP hmove hnotD) (not_le.mpr hV0_lt)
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
                have hD' : (AS.S (rootAmb S L I₀.caps I₀.jcs)).D [] h' [] := by
                  have h1 := mchgMoveSteps_D (AS.S (rootAmb S L I₀.caps I₀.jcs)) hsteps h0A h0P h0D
                  rwa [ite_eq_right hmsg] at h1
                obtain ⟨hpc, hpj⟩ := mchgMoveSteps_prefix hsteps
                have hle : rootAmb S L I₀.caps I₀.jcs ≤ rootAmb S L caps' jcs' :=
                  rootAmb_prefix_le S L hpc hpj hInv₀.hCaps.1
                have hmA' := hmA.mono hle
                have hDc : (AS.S (rootAmb S L caps' jcs')).D [] h' [] := by
                  rw [AS.D_eq _ (rootAmb S L I₀.caps I₀.jcs)]; exact hD'
                have hV_le := (AS.S (rootAmb S L caps' jcs')).bound hmA' hne_h' hend_h' hDc
                have hmAlL : AlignMchg S L caps' jcs' h' := by rwa [htakeL] at hmAl
                have hmCL : CapsMchgOK S L caps' jcs' := by rwa [htakeL] at hmC
                have hSnap : SnapOKθ (rootAmb S L caps' jcs') h' σ := snapOKθ_logSnap S hmAlL hmCL
                have hsum1 := hsum_step _ [] hmA' hmP hSnap (fun a => by
                  have hch : childMchgNI S L L.length I₀ msg k' h' caps' jcs' a =
                      ⟨I₀.x, k' (S.chal a), h' ++ [.sample (S.chal a)], [σ], [L.length], caps', jcs'⟩ := by
                    unfold childMchgNI; simp only [hmsg, ↓reduceIte]; rfl
                  rw [hch]; unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩, rootAmb_snoc_eq_of_none S hmCL hm_none]; rfl)
                refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                have hX : mchgX (rootAmb S L caps' jcs') ≤ ((Xb : ℝ≥0) : ENNReal) := by
                  rw [hXb, ENNReal.coe_toNNReal (mchgX_ne_top _)]
                  exact Lvm6.Whir.mchgX_mono (rootAmb_le_ambOfLog S hfbL hmCL)
                have hV' : (AS.S (rootAmb S L caps' jcs')).V [] h' [] ≤ ((K.εM + Xb : ℝ≥0) : ENNReal) := by
                  rw [ENNReal.coe_add]; exact hV_le.trans (add_le_add le_rfl hX)
                exact (toNNReal_le_of_le_one hV').trans
                  (add_le_add (le_trans (le_max_right _ _) (le_add_of_nonneg_left zero_le)) le_rfl)
          -- Case 5: neither P17 nor MCHG node created
          · refine hsuff (fun _ => 0) (fun _ => 0) (fun a ha => ?_) (fun a ha => ?_) (by simp)
            · rw [termP17_of_not_node]
              rintro ⟨I, hI⟩
              rcases (isNodeP17_new S modeX K.capsOK (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) I).mp hI with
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
      (if BadMain S modeX K.capOffs (L ++ [(q, a)]) then 1 else 0) +
      (X1 + X2 + PTop (mTop L) + Bn + (newF1 a + newF2 a)) := by
    intro a; unfold μMchg; rw [hmtop a, hBnq a]
    by_cases h1a : BadOff (L ++ [(q, a)])
    · rw [ite_eq_left h1a]; exact zero_le
    · rw [ite_eq_right h1a]
      by_cases h2a : BadMain S modeX K.capOffs (L ++ [(q, a)])
      · rw [ite_eq_left h2a, ite_eq_left h2a]; exact le_add_of_le_of_nonneg le_rfl zero_le
      · rw [ite_eq_right h2a, ite_eq_right h2a, zero_add, hgood1 a h2a]
        have hT2 := hgood2 a h2a (ratioMchg_snoc_eq_one modeX K hProg hfbL
          (fun h => h2a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) (hnh a))
        have := add_le_add (h1 a h2a) (h2 a h2a)
        calc X1 + termP17 modeX K.K0 (L ++ [(q, a)]) L.length + sumTMchg modeX K (L ++ [(q, a)]) +
              PTop (mTop L) + Bn
            ≤ X1 + termP17 modeX K.K0 (L ++ [(q, a)]) L.length +
              (X2 + termMchg modeX K (L ++ [(q, a)]) L.length) + PTop (mTop L) + Bn := by gcongr
          _ = X1 + X2 + PTop (mTop L) + Bn +
              (termP17 modeX K.K0 (L ++ [(q, a)]) L.length + termMchg modeX K (L ++ [(q, a)]) L.length) := by ring
          _ ≤ X1 + X2 + PTop (mTop L) + Bn + (newF1 a + newF2 a) := add_le_add le_rfl this
  calc ∑ a : Digest, μMchg modeX K (L ++ [(q, a)])
      ≤ ∑ a : Digest, ((if BadMain S modeX K.capOffs (L ++ [(q, a)]) then 1 else 0) +
          (X1 + X2 + PTop (mTop L) + Bn + (newF1 a + newF2 a))) := Finset.sum_le_sum fun a _ => hpt a
    _ = ((satisfying fun a => BadMain S modeX K.capOffs (L ++ [(q, a)])).card : ℝ≥0) +
          ((X1 + X2 + PTop (mTop L) + Bn) * 2 ^ 256 + ∑ a : Digest, (newF1 a + newF2 a)) := by
        rw [Finset.sum_add_distrib, hcard, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          fintype_card_digest, nsmul_eq_mul, mul_comm _ (2 ^ 256 : ℝ≥0), Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (fullBadCount : ℝ≥0) +
          ((X1 + X2 + PTop (mTop L) + Bn) * 2 ^ 256 + 2 ^ 256 * (D1 + D2 + max (K.K0.ε + K.K0.εB) K.εM + Xb)) :=
        add_le_add (by exact_mod_cast hbm_le) (add_le_add le_rfl hsum_new)
    _ = (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L +
          (max (K.K0.ε + K.K0.εB) K.εM + (fullBadCount : ℝ≥0) / 2 ^ 256)) * 2 ^ 256 := by
        have h256ne : (2 : ℝ≥0) ^ 256 ≠ 0 := by positivity
        rw [← hXD1, ← hXD2, ← hBn2]
        field_simp [h256ne]
        ring
    _ ≤ (sumTP17 modeX K.K0 L + sumTMchg modeX K L + PTop (mTop L) + bankMchg L + εFSMchg modeX K) * 2 ^ 256 := by
        refine mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_left _ _)) zero_le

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
  rcases htv : qTag q with ⟨v, hv⟩
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
  · exact muMchg_step_tag0 modeX K hNoFS hProg L q hl hμ hq hoff htv
  · by_cases htop : isTopMchg q = true
    · exact muMchg_step_top modeX K hNoFS hProg L q hl hμ hq hoff htv htop
    · exact muMchg_step_trunc modeX K hNoFS hProg L q hl hμ hq hoff htv (by simpa using htop)
  · exfalso; unfold qTag qTagLen at htv
    split_ifs at htv <;> simp at htv
  · exact muMchg_step_fs modeX K hNoFS hProg L q hl hμ hq hoff htv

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

/-- Crucial `cSum`-binding congruence: two `MchgMoveSteps` chains on the SAME `msg ≠ []` starting from
`k_q rows₁` and `k_q rows₂` (after `.query i_q ps_q k_q`) that BOTH reach `.sample` produce the
EXACT SAME continuation `k'`, `caps'`, `jcs'`, and `SameNQ` histories! -/
private theorem mchgMoveSteps_after_query_congr {θ : Amb} {S : Scheme} {modeX : S.Stmt → BipMode}
    (hProg : MchgProgOK S modeX) {Lc : Log} {j : ℕ} {I : MchgNI S}
    (hvx : ValidStmt S I.x) (hmx : modeX I.x = .mchg)
    (hA : AReachθ θ (S.P I.x) [] [] I.h I.σs)
    {i_q : ℕ} {ps_q : List ℕ} {k_q : List (List K) → VerifierProgram Bool}
    (hP : (S.P I.x).after I.h = some (.query i_q ps_q k_q))
    {rows₁ rows₂ : List (List K)} {msg : Bytes} (hmsg : msg ≠ [])
    {k₁ k₂ : E → VerifierProgram Bool} {h₁ h₂ : List Ev} {caps₁ caps₂ : List CapI} {jcs₁ jcs₂ : List ℕ}
    (hs1 : MchgMoveSteps S Lc j I.x (k_q rows₁, I.h ++ [.query rows₁], I.caps, I.jcs, msg)
      (.sample k₁, h₁, caps₁, jcs₁, []))
    (hs2 : MchgMoveSteps S Lc j I.x (k_q rows₂, I.h ++ [.query rows₂], I.caps, I.jcs, msg)
      (.sample k₂, h₂, caps₂, jcs₂, [])) :
    k₁ = k₂ ∧ caps₁ = caps₂ ∧ jcs₁ = jcs₂ ∧ SameNQ h₁ h₂ := by
  have mchgMoveSteps_not_fail : ∀ {h : List Ev} {caps : List CapI} {jcs : List ℕ} {msg : Bytes}
      {s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes},
      MchgMoveSteps S Lc j I.x (.fail, h, caps, jcs, msg) s₂ → s₂.1 = .fail := by
    intro h caps jcs msg s₂ hs
    generalize hs1 : (VerifierProgram.fail, h, caps, jcs, msg) = s₁ at hs
    cases hs using Relation.ReflTransGen.head_induction_on with
    | refl => rw [← hs1]
    | head hst _ => rw [← hs1] at hst; cases hst
  have mchgMoveSteps_head_read : ∀ {p : VerifierProgram Bool} {h : List Ev} {caps : List CapI} {jcs : List ℕ}
      {msg : Bytes} {s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes},
      MchgMoveSteps S Lc j I.x (p, h, caps, jcs, msg) s₂ → msg ≠ [] → s₂.2.2.2.2 = [] →
      ((∃ k', p = .read k') ∨ (∃ b, p = .ret b) ∨ p = .fail) →
      ∃ kr, p = .read kr ∧ (S.atS I.x).rw (nReads h) ≤ msg.length ∧
        MchgMoveSteps S Lc j I.x
          (kr (S.decE (msg.take ((S.atS I.x).rw (nReads h)))),
           h ++ [.read (S.decE (msg.take ((S.atS I.x).rw (nReads h))))],
           caps, jcs, msg.drop ((S.atS I.x).rw (nReads h))) s₂ := by
    intro p h caps jcs msg s₂ hs hne h0 hshape
    generalize hs1 : (p, h, caps, jcs, msg) = s₁ at hs
    cases hs using Relation.ReflTransGen.head_induction_on with
    | refl => rw [← hs1] at h0; exact absurd h0 hne
    | head hst hrest =>
      rw [← hs1] at hst
      cases hst with
      | @read kr _ _ _ _ hlen => exact ⟨kr, rfl, hlen, hrest⟩
      | commit _ => rcases hshape with ⟨_, hc⟩ | ⟨_, hc⟩ | hc <;> cases hc
  obtain ⟨hshape, hcongr⟩ := hProg.hAfterQuery I.x hvx hmx θ I.h I.σs i_q ps_q k_q hA hP
  obtain ⟨kr1, heq1, hlen1, hrest1⟩ := mchgMoveSteps_head_read hs1 hmsg rfl (hshape rows₁)
  obtain ⟨kr2, heq2, hlen2, hrest2⟩ := mchgMoveSteps_head_read hs2 hmsg rfl (hshape rows₂)
  have hnr1 : nReads (I.h ++ [.query rows₁]) = nReads I.h := nReads_query I.h rows₁
  have hnr2 : nReads (I.h ++ [.query rows₂]) = nReads I.h := nReads_query I.h rows₂
  set rw0 := (S.atS I.x).rw (nReads I.h)
  set e0 := S.decE (msg.take rw0)
  have hnf1 : (k_q rows₁).after [.read e0] ≠ some .fail := by
    rw [heq1]; simp only [VerifierProgram.after]
    intro hfail; simp only [Option.some.injEq] at hfail
    have hfail' : kr1 (S.decE (msg.take ((S.atS I.x).rw (nReads (I.h ++ [.query rows₁]))))) = .fail := by
      simpa [hnr1, rw0, e0] using hfail
    rw [hfail'] at hrest1
    have := mchgMoveSteps_not_fail hrest1; cases this
  have hnf2 : (k_q rows₂).after [.read e0] ≠ some .fail := by
    rw [heq2]; simp only [VerifierProgram.after]
    intro hfail; simp only [Option.some.injEq] at hfail
    have hfail' : kr2 (S.decE (msg.take ((S.atS I.x).rw (nReads (I.h ++ [.query rows₂]))))) = .fail := by
      simpa [hnr2, rw0, e0] using hfail
    rw [hfail'] at hrest2
    have := mchgMoveSteps_not_fail hrest2; cases this
  have hp_eq : kr1 e0 = kr2 e0 := by
    have hc := hcongr rows₁ rows₂ e0 hnf1 hnf2
    rw [heq1, heq2] at hc
    simpa [VerifierProgram.after] using hc
  have hlock : ∀ {p h_a h_b caps jcs rem}, SameNQ h_a h_b →
      MchgMoveSteps S Lc j I.x (p, h_a, caps, jcs, rem) (.sample k₁, h₁, caps₁, jcs₁, []) →
      MchgMoveSteps S Lc j I.x (p, h_b, caps, jcs, rem) (.sample k₂, h₂, caps₂, jcs₂, []) →
      k₁ = k₂ ∧ caps₁ = caps₂ ∧ jcs₁ = jcs₂ ∧ SameNQ h₁ h₂ := by
    intro p h_a h_b caps jcs rem hsnq ha hb
    generalize hsa : (p, h_a, caps, jcs, rem) = sa at ha
    induction ha using Relation.ReflTransGen.head_induction_on generalizing p h_a h_b caps jcs rem with
    | refl =>
      simp only [Prod.mk.injEq] at hsa
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsa
      cases hb using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨rfl, rfl, rfl, hsnq⟩
      | head hst _ => exact absurd hst mchgMoveStep_not_sample
    | @head sa1 sb1 hst_a hr_a iha =>
      subst hsa
      cases hb using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd hst_a mchgMoveStep_not_sample
      | head hst_b hr_b =>
        cases hst_a with
        | read _ =>
          cases hst_b with
          | read _ =>
            have hnr := hsnq.nReads_eq
            rw [hnr] at iha
            exact iha (hsnq.append (SameNQ.refl _)) hr_b rfl
        | commit _ =>
          cases hst_b with
          | commit _ =>
            exact iha (hsnq.append (SameNQ.refl _)) hr_b rfl
  have hsnq0 : SameNQ (I.h ++ [.query rows₁] ++ [.read e0]) (I.h ++ [.query rows₂] ++ [.read e0]) :=
    ((SameNQ.refl I.h).append (List.Forall₂.cons (show EvSameNQ (.query rows₁) (.query rows₂) from trivial) List.Forall₂.nil)).append (SameNQ.refl _)
  have hr1' : MchgMoveSteps S Lc j I.x
      (kr1 e0, I.h ++ [.query rows₁] ++ [.read e0], I.caps, I.jcs, msg.drop rw0)
      (.sample k₁, h₁, caps₁, jcs₁, []) := by
    simpa [hnr1, rw0, e0] using hrest1
  have hr2' : MchgMoveSteps S Lc j I.x
      (kr1 e0, I.h ++ [.query rows₂] ++ [.read e0], I.caps, I.jcs, msg.drop rw0)
      (.sample k₂, h₂, caps₂, jcs₂, []) := by
    rw [hp_eq]; simpa [hnr2, rw0, e0] using hrest2
  exact hlock hsnq0 hr1' hr2'

open Classical in
/-- Inductive replay soundness for MCHG statements: an accepting `trunBip` run produces an actual
history `hf_act` paired with a representative `hf_rep` satisfying `SameNQ hf_act hf_rep` and `KM.PostM x true hf_rep`. -/
theorem trunBip_accept_mchg (KM : KCertMchg S modeX R)
    (hNoFS : NoMerkleFS S modeX) (hProg : MchgProgOK S modeX)
    {L : Log} (hbm : ¬ BadMain S modeX KM.capOffs L) (hS : sumTMchg modeX KM L < 1)
    (x : S.Stmt) (hvx : ValidStmt S x) (hmx : modeX x = .mchg) :
    ∀ (p : VerifierProgram Bool) (st : Digest) (buf : Bytes) (caps : List CapI) (jcs : List ℕ)
      (body : Bytes) (h_act h_rep : List Ev) (j : ℕ) (I : MchgNI S) (hf_act : List Ev)
      (pq : Option (Σ (i_q : ℕ) (ps_q : List ℕ) (k_q : List (List LeanVM.Parameters.K) → VerifierProgram Bool), List (List LeanVM.Parameters.K)))
      (afterCom : Bool),
      IsNodeMchg S modeX L j I → I.x = x → (∃ e, L[j]? = some e ∧ e.2 = st) →
      (afterCom = false → caps = I.caps ∧ jcs = I.jcs) →
      (afterCom = true → ∃ k', p = .sample k') →
      SameNQ h_act h_rep →
      (match afterCom with
        | false =>
          match pq with
          | none => MchgReadSteps S x (I.p, I.h, buf) (p, h_rep, [])
          | some ⟨i_q, ps_q, k_q, rows_q⟩ =>
              I.p = .query i_q ps_q k_q ∧ AnsOK I.h I.σs i_q ps_q rows_q ∧
              MchgReadSteps S x (k_q rows_q, I.h ++ [.query rows_q], buf) (p, h_rep, [])
        | true =>
          let jt := sepIdx L st buf
          buf ≠ [] ∧
          match pq with
          | none => MchgMoveSteps S (L.take jt) jt x (I.p, I.h, I.caps, I.jcs, buf) (p, h_rep, caps, jcs, [])
          | some ⟨i_q, ps_q, k_q, rows_q⟩ =>
              I.p = .query i_q ps_q k_q ∧ AnsOK I.h I.σs i_q ps_q rows_q ∧
              MchgMoveSteps S (L.take jt) jt x (k_q rows_q, I.h ++ [.query rows_q], I.caps, I.jcs, buf)
                (p, h_rep, caps, jcs, [])) →
      trunBip (S.atS x) .mchg L p st buf caps body h_act = some (true, hf_act) →
      ∃ hf_rep, SameNQ hf_act hf_rep ∧ KM.PostM x true hf_rep := by
  have hfb : ¬ FullBad L := fun h => hbm (Or.inl h)
  have h28 : ¬ BadTop L := fun h => hbm (Or.inr (Or.inr (Or.inl h)))
  have hrc : ¬ BadRootCap KM.capOffs L := fun h => hbm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hret : ¬ BadRetro S modeX L := fun h => hbm (Or.inr (Or.inr (Or.inr (Or.inl h))))
  set AS := KM.specM x hvx hmx
  have hV_lt_one : ∀ {j : ℕ} {I : MchgNI S} (hN : IsNodeMchg S modeX L j I) (hx : I.x = x),
      ¬ ContMchg I → (AS.S (rootAmb S L I.caps I.jcs)).V [] I.h I.σs < 1 := by
    intro j I hN hx hnc
    obtain ⟨e, he, _⟩ := isNodeMchg_size hN
    have hjL : j < L.length := (List.getElem?_eq_some_iff.mp he).1
    have hlt : gtermMchg modeX KM L I < 1 := by
      have h1 : termMchg modeX KM L j = gtermMchg modeX KM L I := by
        rw [termMchg_of_node modeX KM hfb hN]; unfold contribMchg; rw [ite_eq_right (fun h => hnc h.1)]
      rw [← h1]
      exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hjL)) hS
    subst hx
    unfold gtermMchg at hlt; rw [dite_eq_left ⟨hvx, hmx⟩] at hlt
    have hne : (AS.S (rootAmb S L I.caps I.jcs)).V [] I.h I.σs ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((AS.S (rootAmb S L I.caps I.jcs)).le_one _ _ _)
    rw [← ENNReal.coe_toNNReal hne]; exact_mod_cast hlt
  intro p
  induction p with
  | ret b =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hsnq hbr hrun
    cases afterCom
    · obtain ⟨rfl, rfl⟩ := hcf rfl
      simp only [trunBip, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨hb1, rfl⟩ := hrun
      have hbt : b = true := by cases b <;> simp_all
      subst hbt; subst hx
      have hInv := nodeMchg_inv hProg KM.capsMchg hfb hrc hN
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
          have hD : (AS.S (rootAmb S L I.caps I.jcs)).D [] I.h I.σs := by
            by_contra hnotD; exact absurd ((AS.S (rootAmb S L I.caps I.jcs)).retEnd hInv.hA (hIp ▸ hInv.hP) hnotD) (not_le.mpr hVlt)
          exact ⟨I.h, hsnq, (AS.S (rootAmb S L I.caps I.jcs)).post hInv.hA (hIp ▸ hInv.hP) hD⟩
        · have hmove : I.p.IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hbuf rfl
          have hD0 : (AS.S (rootAmb S L I.caps I.jcs)).D [] I.h I.σs := by
            by_contra hnotD; exact absurd ((AS.S (rootAmb S L I.caps I.jcs)).moveEnd hInv.hA hInv.hP hmove hnotD) (not_le.mpr hVlt)
          have hD1 : (AS.S (rootAmb S L I.caps I.jcs)).D [] h_rep [] := by
            have := mchgMoveSteps_D (AS.S (rootAmb S L I.caps I.jcs)) hsteps hInv.hA hInv.hP hD0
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
          exact ⟨h_rep, hsnq, (AS.S (rootAmb S L I.caps I.jcs)).post hA1 hP1 hD1⟩
      | some qinfo =>
        rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
        obtain ⟨hIp, hans, hbr_q⟩ := hbr
        have hnc : ¬ ContMchg I := by rintro ⟨_, hk⟩; rw [hIp] at hk; cases hk
        have hVlt : (AS.S (rootAmb S L I.caps I.jcs)).V [] (I.h ++ [.query rows_q]) I.σs < 1 :=
          lt_of_le_of_lt ((AS.S (rootAmb S L I.caps I.jcs)).query hInv.hA (hIp ▸ hInv.hP) (by simpa using hans)) (hV_lt_one hN rfl hnc)
        have hAq : AReachθ (rootAmb S L I.caps I.jcs) (S.P I.x) [] [] (I.h ++ [.query rows_q]) I.σs :=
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
          have hD : (AS.S (rootAmb S L I.caps I.jcs)).D [] (I.h ++ [.query rows_q]) I.σs := by
            by_contra hnotD; exact absurd ((AS.S (rootAmb S L I.caps I.jcs)).retEnd (h₀ := []) hAq (hkq ▸ hPq) hnotD) (not_le.mpr hVlt)
          exact ⟨I.h ++ [.query rows_q], hsnq, (AS.S (rootAmb S L I.caps I.jcs)).post (h₀ := []) hAq (hkq ▸ hPq) hD⟩
        · have hmove : (k_q rows_q).IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hbuf rfl
          have hD0 : (AS.S (rootAmb S L I.caps I.jcs)).D [] (I.h ++ [.query rows_q]) I.σs := by
            by_contra hnotD; exact absurd ((AS.S (rootAmb S L I.caps I.jcs)).moveEnd hAq hPq hmove hnotD) (not_le.mpr hVlt)
          have hD1 : (AS.S (rootAmb S L I.caps I.jcs)).D [] h_rep [] := by
            have := mchgMoveSteps_D (AS.S (rootAmb S L I.caps I.jcs)) hsteps hAq hPq hD0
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
          exact ⟨h_rep, hsnq, (AS.S (rootAmb S L I.caps I.jcs)).post hA1 hP1 hD1⟩
    · obtain ⟨_, h⟩ := hct rfl; cases h
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun; simp [trunBip] at hrun
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun; simp [trunBip] at hrun
  | read k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hsnq hbr hrun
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
          (h_act ++ [.read (S.decE chunk)]) (h_rep ++ [.read (S.decE chunk)]) j I hf_act pq false
          hN hx hst (fun _ => ⟨rfl, rfl⟩) (fun h => Bool.noConfusion h) (hsnq.append (SameNQ.refl _)) ?_ hrun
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
  | sample k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hsnq hbr hrun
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
          refine not_tgt_of_not_fullBad hfb (i := j') (j := j) (by omega) hgj' he₀ (Or.inl ⟨?_, ?_, ?_⟩)
          · rw [size_toQ, List.length_append, Vector.length_toList]; omega
          · rw [size_toQ, List.length_append, Vector.length_toList]; exact hcap
          unfold win; rw [qb_toQ, List.drop_zero, dg_toList_append]; exact hst₀
        subst hx
        cases pq with
        | none =>
          have hmove : MchgMoveSteps S (L.take j') j' I.x (I.p, I.h, I.caps, I.jcs, buf) (.sample k, h_rep, caps, jcs, []) := by
            cases afterCom
            · obtain ⟨rfl, rfl⟩ := hcf rfl; exact mchgReadSteps_to_moveSteps hbr
            · dsimp only at hbr; rw [hsep_eq] at hbr; exact hbr.2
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
            I'.h j' I' hf_act none false hN' hIx' ⟨_, hgj', rfl⟩
            (fun _ => ⟨hIcaps'.symm, hIjcs'.symm⟩) (fun h => Bool.noConfusion h)
            (hIh' ▸ hsnq.append (SameNQ.refl _)) (by rw [hIp']; exact .refl _) hrun
        | some qinfo =>
          rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
          have hmove : I.p = .query i_q ps_q k_q ∧ AnsOK I.h I.σs i_q ps_q rows_q ∧
              MchgMoveSteps S (L.take j') j' I.x (k_q rows_q, I.h ++ [.query rows_q], I.caps, I.jcs, buf)
                (.sample k, h_rep, caps, jcs, []) := by
            cases afterCom
            · obtain ⟨rfl, rfl⟩ := hcf rfl; exact ⟨hbr.1, hbr.2.1, mchgReadSteps_to_moveSteps hbr.2.2⟩
            · dsimp only at hbr; rw [hsep_eq] at hbr; exact hbr.2
          obtain ⟨hIp, hans, hsteps_act⟩ := hmove
          have hInv := nodeMchg_inv hProg KM.capsMchg hfb hrc hN
          have hbuf_ne : buf ≠ [] := by
            intro hnil; subst hnil
            have heq := mchgMoveSteps_nil hsteps_act
            simp only [Prod.mk.injEq] at heq
            rcases (hProg.hAfterQuery I.x hvx hmx _ I.h I.σs i_q ps_q k_q hInv.hA (hIp ▸ hInv.hP)).1 rows_q with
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
            I'.h j' I' hf_act none false hN' hIx' ⟨_, hgj', rfl⟩
            (fun _ => ⟨hIcaps'.symm, hIjcs'.symm⟩) (fun h => Bool.noConfusion h)
            (hIh' ▸ (hsnq.trans hsnq_can).append (SameNQ.refl _)) (by rw [hIp']; exact .refl _) hrun
    · rw [ite_eq_right hcap] at hrun; simp at hrun
  | commit ht w k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hsnq hbr hrun
    cases afterCom
    · obtain ⟨rfl, rfl⟩ := hcf rfl
      simp only [trunBip, atS_capBytes, atS_capI, atS_wordOfMchg] at hrun
      by_cases hl : body.length < S.capBytes ht w
      · simp only [hl, ↓reduceIte] at hrun; simp at hrun
      · simp only [hl, ↓reduceIte] at hrun; subst hx
        have hInv := nodeMchg_inv hProg KM.capsMchg hfb hrc hN
        have htakeL : L.take L.length = L := List.take_length
        have hA_P_cur : ∃ σs_cur, AReachθ (rootAmb S L I.caps I.jcs) (S.P I.x) [] [] h_rep σs_cur ∧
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
            have hAq : AReachθ (rootAmb S L I.caps I.jcs) (S.P I.x) [] [] (I.h ++ [.query rows_q]) I.σs :=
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
        obtain ⟨_, _, _, _, k', hk'⟩ := hProg.hCommitShape I.x hvx hmx _ h_rep σs_cur ht w k hA_cur hP_cur
        set capRaw := body.take (S.capBytes ht w)
        set ci := S.capI ht w body
        set buf' := buf ++ capRaw
        set jt := sepIdx L st buf'
        have hbuf'_ne : buf' ≠ [] := by
          have hpos : 0 < S.capBytes ht w := by unfold Scheme.capBytes; have := Nat.two_pow_pos (S.capOf ht w); omega
          intro hnil; have := congrArg List.length hnil
          simp only [buf', capRaw, List.length_append, List.length_take, List.length_nil] at this; omega
        have hcapRaw_len : capRaw.length = S.capBytes ht w := by simp [capRaw]; omega
        have hci_eq : S.capI ht w capRaw = ci := by
          unfold ci capRaw Scheme.capI; rw [List.take_take, min_self]
        have hcap_drop : capRaw.drop (S.capBytes ht w) = [] := List.drop_eq_nil_of_le (by omega)
        refine ih st buf' (I.caps ++ [ci]) (I.jcs ++ [jt]) (body.drop (S.capBytes ht w))
          (h_act ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)])
          (h_rep ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)])
          j I hf_act pq true hN rfl hst (fun h => Bool.noConfusion h) (fun _ => ⟨k', hk'⟩)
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
    · obtain ⟨_, h⟩ := hct rfl; cases h
  | query i ps k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hsnq hbr hrun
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
            have hInv := nodeMchg_inv hProg KM.capsMchg hfb hrc hN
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
                  rcases (hProg.hAfterQuery I.x hvx hmx _ I.h I.σs i_q ps_q k_q hInv.hA (hIp ▸ hInv.hP)).1 rows_q with
                    ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [h] at heq <;> cases heq.1
                · have hAq : AReachθ (rootAmb S L I.caps I.jcs) (S.P I.x) [] [] (I.h ++ [.query rows_q]) I.σs :=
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
                  obtain ⟨_, _, _, hcs, _, _⟩ := hProg.hQueryShape I.x hvx hmx _ h_rep _ i ps k hA1 hP1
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
              obtain ⟨_, _, _, hcs, _, _⟩ := hProg.hQueryShape I.x hvx hmx _ h_rep _ i ps k hA1 hP1
              rw [htr0] at hcs; simp at hcs
            subst hbuf_nil
            have heq := mchgMoveSteps_nil (mchgReadSteps_to_moveSteps (Lc := L.take L.length) (j := L.length)
              (caps := I.caps) (jcs := I.jcs) hbr)
            simp only [Prod.mk.injEq] at heq
            obtain ⟨hIp, rfl, _, _, _⟩ := heq
            have hans : AnsOK I.h I.σs i ps rows :=
              openAllMchg_ansOK hNoFS hProg hfb h28 hret hN hInv hIp.symm hci ho
            exact ih rows st [] I.caps I.jcs rest (h_act ++ [.query rows]) (I.h ++ [.query rows]) j I hf_act
              (some ⟨i, ps, k, rows⟩) false hN rfl hst (fun _ => ⟨rfl, rfl⟩) (fun h => Bool.noConfusion h)
              (hsnq.append (SameNQ.refl _)) ⟨hIp.symm, hans, .refl _⟩ hrun
    · obtain ⟨_, h⟩ := hct rfl; cases h

/-- End-to-end extraction on a single accepting `VBip` proof over a good log (`¬ BadOff L ∧ μMchg < 1`).
Returns either the P17 acceptance witness (`modeX x = .tag228`) or the MCHG `SameNQ` + `PostM` witness (`modeX x = .mchg`). -/
theorem final_good_mchg (K : KCertMchg S modeX R)
    (hNoFS : NoMerkleFS S modeX) (hProg : MchgProgOK S modeX)
    (hTag0 : ∀ x, ValidStmt S x → modeX x = .tag228 → CommitsTagOK0 S (S.P x))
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
              refine not_tgt_of_not_fullBad hfb (i := j) (j := r) (by omega) hgj hgr (Or.inl ⟨?_, ?_, ?_⟩)
              · rw [Scheme.seedQ_size]; omega
              · rw [Scheme.seedQ_size]; exact hcap_seed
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
              obtain ⟨h1, h2, h3, h4, h5⟩ := trunBip_accept_p17 modeX K.K0 hfb hp17 hS1 x hmx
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
              obtain ⟨hf_rep, hsnq, hpost⟩ := trunBip_accept_mchg modeX K hNoFS hProg hbm hS2
                x hvx hmx (S.P x) e₁.2 [] [] [] body [] [] j (seedMchgNI S x) hf_act none false
                hN rfl ⟨_, hgj, rfl⟩ (fun _ => ⟨rfl, rfl⟩) (fun h => Bool.noConfusion h)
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

/-! ### Controls (W7): `CapsMchgOK`'s root-only freeze clause and `MoveCapsOK` -/

section Controls

/-- **Control for `CapsMchgOK`'s narrowed freeze clause**: one commitment of tree `0` (`43` words, cap level `0`)
frozen at `jc = 0`, its root `r`. A depth-1 MCHG node query answered by `r` after the freeze is allowed (only root
queries must predate the commit); the same answer to a depth-0 root query after the freeze is not. Any scheme with
the default occupancy at that shape (`occ = w`) instantiates it. -/
theorem capsMchgOK_root_ctl (S : Scheme) (r : Digest) (hocc : S.occ (mchgTreeHt 0) 43 = 43) :
    CapsMchgOK S [(pathQueryMchg 0 1 0 r r 0, r)] [⟨mchgTreeHt 0, 43, 0, [r]⟩] [0] ∧
      ¬ CapsMchgOK S [(pathQueryMchg 0 0 0 r r 0, r)] [⟨mchgTreeHt 0, 43, 0, [r]⟩] [0] := by
  have hlb : S.lb ⟨mchgTreeHt 0, 43, 0, [r]⟩ = mchgLeafBytes 0 := by
    unfold Scheme.lb; simp only [hocc]; rfl
  refine ⟨⟨rfl, by simp, fun i ci hci => ?_⟩, fun ⟨_, _, hall⟩ => ?_⟩
  · rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hci
      subst hci
      refine ⟨rfl, rfl, hlb, by simp, fun root _ e he _ ⟨b, t, j', bw, hm⟩ => ?_⟩
      simp only [List.mem_singleton] at he
      subst he
      rw [mchgMeta_pathQueryMchg (tree := 0) (d := 1) (j := 0) (by decide) (by decide) (by decide) r r 0] at hm
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      omega
    · simp at hci
  · have h := (hall 0 _ rfl).2.2.2.2 r rfl (pathQueryMchg 0 0 0 r r 0, r) (by simp) rfl
      ⟨true, 0, 0, _, mchgMeta_pathQueryMchg (by decide) (by decide) (by decide) r r 0⟩
    simp at h

/-- The control program: one commitment (`2^1` rows of one word), one draw, accept. -/
def ctlMoveP : VerifierProgram Bool := .commit 1 1 (.sample fun _ => .ret true)

/-- **The control scheme** for `MoveCapsOK`: one statement running `ctlMoveP`, caps at level `0` (one 32-byte root). -/
def ctlMoveScheme : Scheme where
  Stmt := Unit
  P := fun _ => ctlMoveP
  enc := fun _ => []
  enc_inj := fun a b _ => Subsingleton.elim a b
  hdr := fun _ => none
  ok := fun _ _ => true
  capOf := fun _ _ => 0
  q0 := []
  q0_short := by decide
  decE := fun _ => 0
  decK := fun _ => 0
  chal := chalOf
  chal_sum := chalOf_sum

private theorem ctlMove_after_ret {es : List Ev} {p : VerifierProgram Bool}
    (hp : (VerifierProgram.ret true : VerifierProgram Bool).after es = some p) : p = .ret true := by
  rcases es with _ | ⟨e, es⟩
  · simp only [VerifierProgram.after, Option.some.injEq] at hp; exact hp.symm
  · cases e <;> simp [VerifierProgram.after] at hp

private theorem ctlMove_after_sample {es : List Ev} {p : VerifierProgram Bool}
    (hp : (VerifierProgram.sample fun _ => .ret true : VerifierProgram Bool).after es = some p) :
    p = (.sample fun _ => .ret true) ∨ p = .ret true := by
  rcases es with _ | ⟨e, es⟩
  · simp only [VerifierProgram.after, Option.some.injEq] at hp; exact Or.inl hp.symm
  · cases e with
    | sample c => simp only [VerifierProgram.after] at hp; exact Or.inr (ctlMove_after_ret hp)
    | _ => simp [VerifierProgram.after] at hp

/-- The states `ctlMoveP` reaches: itself, its draw, its return. -/
private theorem ctlMove_after {h : List Ev} {p : VerifierProgram Bool} (hp : ctlMoveP.after h = some p) :
    p = ctlMoveP ∨ p = (.sample fun _ => .ret true) ∨ p = .ret true := by
  rcases h with _ | ⟨e, es⟩
  · simp only [VerifierProgram.after, Option.some.injEq] at hp; exact Or.inl hp.symm
  · cases e with
    | commit ht w W =>
      simp only [ctlMoveP, VerifierProgram.after] at hp
      split_ifs at hp
      exact Or.inr (ctlMove_after_sample hp)
    | _ => simp [ctlMoveP, VerifierProgram.after] at hp

/-- A move run from a draw is empty. -/
private theorem mchgMoveSteps_from_sample {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt} {k₀ : E → VerifierProgram Bool}
    {h : List Ev} {caps : List CapI} {jcs : List ℕ} {m : Bytes}
    {y : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hr : MchgMoveSteps S Lc j x (.sample k₀, h, caps, jcs, m) y) : y = (.sample k₀, h, caps, jcs, m) := by
  rcases Relation.ReflTransGen.cases_head hr with he | ⟨z, hs, -⟩
  · exact he.symm
  · cases hs

/-- **Positive control for `MoveCapsOK`**: in the control scheme every committed root is the message's first 32
bytes, so the cap offsets `[0]` cover it. -/
theorem moveCapsOK_ctl_pos : MoveCapsOK ctlMoveScheme (fun _ => [0]) := by
  intro x h h₀ p p₀ Lc j caps caps' jcs jcs' m k h' hafter _ hstart hrun ci hci
  have ha : ctlMoveP.after h = some p := hafter
  have hp₀ : p₀ = p := by
    rcases hstart with ⟨hp, -⟩ | ⟨i, ps, kq, rows, hq, -, -⟩
    · exact hp
    · exfalso
      rcases ctlMove_after ha with h1 | h1 | h1 <;> rw [h1] at hq <;> cases hq
  subst hp₀
  rcases ctlMove_after ha with rfl | rfl | rfl
  · rcases Relation.ReflTransGen.cases_head hrun with he | ⟨y, hs, hrest⟩
    · simp [ctlMoveP] at he
    · cases hs with
      | commit hl =>
        have hy := mchgMoveSteps_from_sample hrest
        simp only [Prod.mk.injEq] at hy
        obtain ⟨-, -, hc, -, -⟩ := hy
        subst hc
        simp only [List.drop_left', List.mem_singleton] at hci
        subst hci
        refine ⟨Nat.zero_lt_one, fun v hv => ⟨0, List.mem_singleton_self _, ?_⟩⟩
        simp only [Scheme.capI, Scheme.capBytes, ctlMoveScheme, digestsOf, pow_zero, List.range_one,
          List.map_cons, List.map_nil, List.mem_singleton, Nat.mul_zero, List.drop_zero, mul_one] at hv
        rw [hv, List.drop_zero]
        unfold dg; congr 1; funext i
        simp [List.getD_eq_getElem?_getD, List.getElem?_take, i.isLt]
  · have hy := mchgMoveSteps_from_sample hrun
    simp only [Prod.mk.injEq] at hy
    obtain ⟨-, -, hc, -, -⟩ := hy
    subst hc
    simp at hci
  · rcases Relation.ReflTransGen.cases_head hrun with he | ⟨y, hs, -⟩
    · simp at he
    · cases hs

/-- **Negative control for `MoveCapsOK`**: with no cap offsets, the control scheme's one commitment escapes
(`MoveCapsOK` is not vacuous: a format that misplaces its caps fails it). -/
theorem moveCapsOK_ctl_neg : ¬ MoveCapsOK ctlMoveScheme (fun _ => []) := by
  intro hC
  have hstep := MchgMoveStep.commit (S := ctlMoveScheme) (Lc := []) (j := 0) (x := ()) (ht := 1) (w := 1)
    (k := .sample fun _ => .ret true) (h := []) (caps := []) (jcs := []) (msg := List.replicate 32 0) (by decide)
  have hdrop : (List.replicate 32 (0 : UInt8)).drop (ctlMoveScheme.capBytes 1 1) = [] := by decide
  rw [hdrop] at hstep
  have hci : ctlMoveScheme.capI 1 1 (List.replicate 32 0) ∈
      ([] ++ [ctlMoveScheme.capI 1 1 (List.replicate 32 0)]).drop ([] : List CapI).length := by simp
  have h := hC (x := ()) (h := []) (p := ctlMoveP) (after_nil _) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)
    (Relation.ReflTransGen.single hstep) _ hci
  obtain ⟨o, ho, -⟩ := h.2 _ (List.mem_map.mpr ⟨0, by simp [ctlMoveScheme], rfl⟩)
  simp at ho


/-- **Negative control for `MoveCapsOK`, wrong offset**: the control scheme's root is the first 32 bytes of its
message, so the non-empty table `[1]` misses it on a message whose first byte is nonzero. -/
theorem moveCapsOK_ctl_neg_off : ¬ MoveCapsOK ctlMoveScheme (fun _ => [1]) := by
  intro hC
  have hstep := MchgMoveStep.commit (S := ctlMoveScheme) (Lc := []) (j := 0) (x := ()) (ht := 1) (w := 1)
    (k := .sample fun _ => .ret true) (h := []) (caps := []) (jcs := [])
    (msg := (1 : UInt8) :: List.replicate 31 0) (by decide)
  have hdrop : ((1 : UInt8) :: List.replicate 31 0).drop (ctlMoveScheme.capBytes 1 1) = [] := by decide
  rw [hdrop] at hstep
  have hci : ctlMoveScheme.capI 1 1 ((1 : UInt8) :: List.replicate 31 0) ∈
      ([] ++ [ctlMoveScheme.capI 1 1 ((1 : UInt8) :: List.replicate 31 0)]).drop ([] : List CapI).length := by simp
  have h := hC (x := ()) (h := []) (p := ctlMoveP) (after_nil _) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)
    (Relation.ReflTransGen.single hstep) _ hci
  obtain ⟨o, ho, heq⟩ := h.2 _ (List.mem_map.mpr ⟨0, by simp [ctlMoveScheme], rfl⟩)
  simp only [List.mem_singleton] at ho
  subst ho
  exact absurd heq (by decide)

/-- `capsMchgOK_root_ctl` is instantiated: the control scheme has the default occupancy. -/
example (r : Digest) := capsMchgOK_root_ctl ctlMoveScheme r rfl


/-! ### Controls of the hit weight and `rootAmb` -/

section RootAmbCtl

open Lvm6.Whir (Snap Amb SnapOKθ)

/-- A root query of tree `0` whose two child labels are the zero digest, answered by `r`. -/
def toyRootQ : ByteArray := pathQueryMchg 0 0 0 (Vector.replicate 32 0) (Vector.replicate 32 0) 0

/-- `TargetedAt` control: after the root entry `(toyRootQ, r)`, a node query at `(0, 1, 0)` answered by the zero
digest (the root's left label) is targeted at `r`, and not at another root `r' ≠ r`. -/
theorem targetedAt_ctl (r r' : Digest) (hr : r ≠ r') :
    TargetedAt [(toyRootQ, r)] 0 r (pathQueryMchg 0 1 0 r r 0) (Vector.replicate 32 0) ∧
    ¬ TargetedAt [(toyRootQ, r)] 0 r' (pathQueryMchg 0 1 0 r r 0) (Vector.replicate 32 0) := by
  have hm1 : mchgMeta (pathQueryMchg 0 1 0 r r 0) = some (true, 0, 1, 0, 31) :=
    mchgMeta_pathQueryMchg (tree := 0) (d := 1) (j := 0) (by decide) (by decide) (by decide) r r 0
  have hm0 : mchgMeta toyRootQ = some (true, 0, 0, 0, 32) :=
    mchgMeta_pathQueryMchg (tree := 0) (d := 0) (j := 0) (by decide) (by decide) (by decide) _ _ 0
  have hb : mchgBytes 0 1 = 31 := by decide
  have htz : trimMchg 31 (Vector.replicate 32 0) = Vector.replicate 32 0 := by ext i hi; simp [trimMchg]
  have hchild : childMchg 31 toyRootQ 0 = Vector.replicate 32 0 := by
    have h := childMchg_pathQueryMchg 0 0 0 (Vector.replicate 32 0) (Vector.replicate 32 0) 0
    rw [show mchgBytes 0 (0 + 1) = 31 by decide, htz] at h
    exact h
  refine ⟨⟨true, 1, 0, le_rfl, by rw [hm1, hb], ?_⟩, ?_⟩
  · rw [hb, htz]
    unfold reachDigestsAt
    refine Finset.mem_image.mpr ⟨(0, (toyRootQ, r)), Finset.mem_filter.mpr ⟨?_, rfl⟩, by rw [hb]; exact hchild⟩
    show (0, (toyRootQ, r)) ∈ reachEntries [(toyRootQ, r)] 0 r 0
    simp only [reachEntries]
    rw [Finset.mem_image]
    exact ⟨(toyRootQ, r), by simp [hm0], rfl⟩
  · rintro ⟨isInt, d, j, hd1, hm, hmem⟩
    rw [hm1] at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨-, -, rfl, rfl, -⟩ := hm
    unfold reachDigestsAt at hmem
    obtain ⟨pe, hpe, -⟩ := Finset.mem_image.mp hmem
    obtain ⟨hpe, -⟩ := Finset.mem_filter.mp hpe
    simp only [Nat.sub_self, reachEntries, Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
      List.mem_singleton] at hpe
    obtain ⟨e, ⟨rfl, heq, -⟩, -⟩ := hpe
    exact hr heq

/-- Two-version control at the reach level (the structure `rootAmb` counts): a node query at `(0, 1, 0)` answered by
the zero digest, then the root entry (whose left label at `31 B` is zero), then a second, distinct node query at
`(0, 1, 0)` whose answer trims to zero. Both node entries are reachable at depth `1` and only the third step is a hit
step (the first sees an empty log, the root step is at depth `0`), so `card_reachEntries_node_le_hits` is tight here:
`2 = 1 + 1`. -/
theorem twoVersion_ctl (r : Digest) :
    let z : Digest := Vector.replicate 32 0
    let z1 : Digest := Vector.ofFn fun k => if k.val = 0 then 1 else 0
    let a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 1 else 0
    let L : Log := [(pathQueryMchg 0 1 0 z z 0, z), (toyRootQ, r), (pathQueryMchg 0 1 0 z1 z 0, a2)]
    pathQueryMchg 0 1 0 z z 0 ≠ pathQueryMchg 0 1 0 z1 z 0 ∧
      ((reachEntries L 0 r 1).filter fun pe => pe.1 = 0).card = 2 ∧ mchgHits 0 1 L = 1 := by
  intro z z1 a2 L
  have hm1 : ∀ c : Digest, mchgMeta (pathQueryMchg 0 1 0 c z 0) = some (true, 0, 1, 0, 31) := fun c =>
    mchgMeta_pathQueryMchg (tree := 0) (d := 1) (j := 0) (by decide) (by decide) (by decide) c z 0
  have hm0 : mchgMeta toyRootQ = some (true, 0, 0, 0, 32) :=
    mchgMeta_pathQueryMchg (tree := 0) (d := 0) (j := 0) (by decide) (by decide) (by decide) z z 0
  have hb : mchgBytes 0 1 = 31 := by decide
  have htz : trimMchg 31 z = z := by ext i hi; simp [z, trimMchg]
  have hta : trimMchg 31 a2 = z := by
    ext i hi
    by_cases h : i = 24
    · subst h; simp [z, a2, trimMchg, keptMchg]
    · simp [z, a2, trimMchg, keptMchg, h]
  have hchild : childMchg 31 toyRootQ 0 = z := by
    have h := childMchg_pathQueryMchg 0 0 0 z z 0
    rw [show mchgBytes 0 (0 + 1) = 31 by decide, htz] at h
    exact h
  have hq : pathQueryMchg 0 1 0 z z 0 ≠ pathQueryMchg 0 1 0 z1 z 0 := by
    intro h
    have h' := congrArg (fun q => childMchg (mchgBytes 0 (1 + 1)) q 0) h
    simp only [childMchg_pathQueryMchg] at h'
    have h0 := congrArg (fun v : Digest => v[0]) h'
    simp [z, z1, trimMchg, keptMchg] at h0
  refine ⟨hq, ?_, ?_⟩
  · have hR0 : (0, (toyRootQ, r)) ∈ reachEntries L 0 r 0 := by
      simp only [reachEntries]
      rw [Finset.mem_image]
      exact ⟨(toyRootQ, r), by simp [L, hm0], rfl⟩
    have key : ∀ e, (0, e) ∈ reachEntries L 0 r 1 ↔
        e = (pathQueryMchg 0 1 0 z z 0, z) ∨ e = (pathQueryMchg 0 1 0 z1 z 0, a2) := by
      intro e
      refine (mem_reachEntries_succ (d := 0)).trans ⟨?_, ?_⟩
      · rintro ⟨he, ⟨isInt, bw, hm⟩, _⟩
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact Or.inl rfl
        · rw [hm0] at hm; simp at hm
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · refine ⟨by simp [L], ⟨true, 31, hm1 z⟩, (toyRootQ, r), hR0, ?_⟩
          show trimMchg (mchgBytes 0 1) z = childMchg (mchgBytes 0 1) toyRootQ 0
          rw [hb, htz, hchild]
        · refine ⟨by simp [L], ⟨true, 31, hm1 z1⟩, (toyRootQ, r), hR0, ?_⟩
          show trimMchg (mchgBytes 0 1) a2 = childMchg (mchgBytes 0 1) toyRootQ 0
          rw [hb, hta, hchild]
    have hset : ((reachEntries L 0 r 1).filter fun pe => pe.1 = 0) =
        {(0, (pathQueryMchg 0 1 0 z z 0, z)), (0, (pathQueryMchg 0 1 0 z1 z 0, a2))} := by
      ext ⟨j, e⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        rcases (key e).mp h with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨(key _).mpr (Or.inl rfl), rfl⟩
        · exact ⟨(key _).mpr (Or.inr rfl), rfl⟩
    rw [hset, Finset.card_pair]
    intro h
    simp only [Prod.mk.injEq] at h
    exact hq h.2.1
  · have hL : L = [] ++ [(pathQueryMchg 0 1 0 z z 0, z)] ++ [(toyRootQ, r)] ++
        [(pathQueryMchg 0 1 0 z1 z 0, a2)] := rfl
    rw [hL, mchgHits_snoc, mchgHits_snoc, mchgHits_snoc, mchgHits_nil]
    have h1 : ¬ isMchgHitAt [] 0 1 (pathQueryMchg 0 1 0 z z 0) z := by
      rintro ⟨_, _, _, hmem⟩; simp [exposedMchg] at hmem
    have h2 : ¬ isMchgHitAt [(pathQueryMchg 0 1 0 z z 0, z)] 0 1 toyRootQ r := by
      rintro ⟨_, _, hm, _⟩; rw [hm0] at hm; simp at hm
    have h3 : isMchgHitAt [(pathQueryMchg 0 1 0 z z 0, z), (toyRootQ, r)] 0 1 (pathQueryMchg 0 1 0 z1 z 0) a2 := by
      refine ⟨true, 0, by rw [hm1, hb], ?_⟩
      rw [hb, hta]
      unfold exposedMchg
      refine Finset.mem_union_left _ ?_
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨(pathQueryMchg 0 1 0 z z 0, z), by simp [hm1], by rw [hb, htz]⟩
    simp [h1, h2, h3]

/-- `rootAmb` zero control: a log holding only the committed root (frozen right after it) has ambiguity `(0, 0)` at
every commitment index, for every scheme. This alone would also pass for a constant-zero `rootAmb`; the nonzero
control (a cap of height `1` over the `twoVersion_ctl` log, under a hypothesis that `S.padRow` keeps the two leaf rows
apart) lands with the L1-L4 proofs and is an exit condition of the proof phase. -/
theorem rootAmb_ctl_canon (S : Scheme) (r : Digest) :
    rootAmb S [(toyRootQ, r)] [⟨mchgTreeHt 0, 1, 0, [r]⟩] [1] = fun _ => (0, 0) := by
  funext i
  cases i with
  | succ i => simp [rootAmb]
  | zero =>
    have hci : [(⟨mchgTreeHt 0, 1, 0, [r]⟩ : CapI)][0]? = some ⟨mchgTreeHt 0, 1, 0, [r]⟩ := rfl
    have hroot : (⟨mchgTreeHt 0, 1, 0, [r]⟩ : CapI).cap[0]? = some r := rfl
    have hm0 : mchgMeta toyRootQ = some (true, 0, 0, 0, 32) :=
      mchgMeta_pathQueryMchg (tree := 0) (d := 0) (j := 0) (by decide) (by decide) (by decide) _ _ 0
    have hempty : reachEntries [(toyRootQ, r)] 0 r (mchgTreeHt 0) = ∅ := by
      rw [show mchgTreeHt 0 = 22 + 1 from rfl]
      refine Finset.eq_empty_of_forall_notMem ?_
      rintro ⟨j, e⟩ h
      obtain ⟨he, ⟨isInt, bw, hm⟩, -⟩ := mem_reachEntries_succ.mp h
      rw [List.mem_singleton] at he
      subst he
      have h := hm0.symm.trans hm
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    rw [rootAmb_some S hci]
    simp [logSnap_root S hci hroot, hempty]

/-- `rootAmb` nonzero control (proof-phase exit condition 1): a commitment of height `1` with root `r` over the
`twoVersion_ctl` log, frozen after the whole log. Position `0` has two reachable rows (the canonical node entry and
the later hit-step entry), position `1` has only its committed row; so if `S.padRow` keeps the two entries' rows
apart, exactly one position is ambiguous and there is exactly one excess row: `rootAmb = (1, 1)`. -/
theorem rootAmb_ctl_twoVersion (S : Scheme) (r : Digest) (wd : ℕ) :
    let z : Digest := Vector.replicate 32 0
    let z1 : Digest := Vector.ofFn fun k => if k.val = 0 then 1 else 0
    let a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 1 else 0
    let L : Log := [(pathQueryMchg 0 1 0 z z 0, z), (toyRootQ, r), (pathQueryMchg 0 1 0 z1 z 0, a2)]
    let ci : CapI := ⟨1, wd, 0, [r]⟩
    S.padRow ci (qb (pathQueryMchg 0 1 0 z z 0)) ≠ S.padRow ci (qb (pathQueryMchg 0 1 0 z1 z 0)) →
      rootAmb S L [ci] [3] 0 = (1, 1) := by
  intro z z1 a2 L ci hsep
  set q1 := pathQueryMchg 0 1 0 z z 0
  set q3 := pathQueryMchg 0 1 0 z1 z 0
  have hm1 : ∀ c : Digest, mchgMeta (pathQueryMchg 0 1 0 c z 0) = some (true, 0, 1, 0, 31) := fun c =>
    mchgMeta_pathQueryMchg (tree := 0) (d := 1) (j := 0) (by decide) (by decide) (by decide) c z 0
  have hm0 : mchgMeta toyRootQ = some (true, 0, 0, 0, 32) :=
    mchgMeta_pathQueryMchg (tree := 0) (d := 0) (j := 0) (by decide) (by decide) (by decide) z z 0
  have hb : mchgBytes 0 1 = 31 := by decide
  have htz : trimMchg 31 z = z := by ext i hi; simp [z, trimMchg]
  have hta : trimMchg 31 a2 = z := by
    ext i hi
    by_cases h : i = 24
    · subst h; simp [z, a2, trimMchg, keptMchg]
    · simp [z, a2, trimMchg, keptMchg, h]
  have hchild : childMchg 31 toyRootQ 0 = z := by
    have h := childMchg_pathQueryMchg 0 0 0 z z 0
    rw [show mchgBytes 0 (0 + 1) = 31 by decide, htz] at h
    exact h
  have hq : q1 ≠ q3 := by
    intro h
    have h' := congrArg (fun q => childMchg (mchgBytes 0 (1 + 1)) q 0) h
    simp only [q1, q3, childMchg_pathQueryMchg] at h'
    have h0 := congrArg (fun v : Digest => v[0]) h'
    simp [z, z1, trimMchg, keptMchg] at h0
  have hrz : (toyRootQ, r) ≠ (q1, z) := fun h => by
    have := congrArg (fun e : ByteArray × Digest => mchgMeta e.1) h
    simp only [hm0, q1, hm1] at this
    simp at this
  -- reach sets
  have hR0 : (0, (toyRootQ, r)) ∈ reachEntries L 0 r 0 := by
    simp only [reachEntries]
    rw [Finset.mem_image]
    exact ⟨(toyRootQ, r), by simp [L, hm0], rfl⟩
  have hreach : reachEntries L 0 r 1 = {(0, (q1, z)), (0, (q3, a2))} := by
    ext ⟨j, e⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine (mem_reachEntries_succ (d := 0)).trans ⟨?_, ?_⟩
    · rintro ⟨he, ⟨isInt, bw, hm⟩, _⟩
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · rw [hm1] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
        exact Or.inl ⟨hm.2.2.2.1.symm, rfl⟩
      · rw [hm0] at hm; simp at hm
      · rw [hm1] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
        exact Or.inr ⟨hm.2.2.2.1.symm, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨by simp [L, q1], ⟨true, 31, hm1 z⟩, (toyRootQ, r), hR0, ?_⟩
        show trimMchg (mchgBytes 0 1) z = childMchg (mchgBytes 0 1) toyRootQ 0
        rw [hb, htz, hchild]
      · refine ⟨by simp [L, q3], ⟨true, 31, hm1 z1⟩, (toyRootQ, r), hR0, ?_⟩
        show trimMchg (mchgBytes 0 1) a2 = childMchg (mchgBytes 0 1) toyRootQ 0
        rw [hb, hta, hchild]
  -- the canonical descent picks the first node entry
  have hcan0 : canonEntry L 0 r 0 0 = some (toyRootQ, r) := by
    simp [canonEntry, L, List.find?, hm1, hm0]
  have hcan1 : canonEntry L 0 r 1 0 = some (q1, z) := by
    have h1 : canonEntry L 0 r (0 + 1) 0 = (canonEntry L 0 r 0 0).bind fun ep => L.find? fun e =>
        (match mchgMeta e.1 with | some (_, t, d', j', _) => decide (t = 0 ∧ d' = 0 + 1 ∧ j' = 0) | none => false) &&
        decide (trimMchg (mchgBytes 0 (0 + 1)) e.2 = childMchg (mchgBytes 0 (0 + 1)) ep.1 (0 % 2)) := rfl
    rw [h1, hcan0]
    simp [L, List.find?, q1, hm1, hb, htz, hchild]
  have hci : [ci][0]? = some ci := rfl
  have hroot : ci.cap[0]? = some r := rfl
  have htake : L.take ([3].getD 0 L.length) = L := rfl
  have hW0 : wordOfMchg S L 0 ci 0 = S.padRow ci (qb q1) := by
    simp [wordOfMchg, leafBytesMchg, ci, hcan1, mchgLeafPad]
  have hσ : ∀ p, logSnap S L [ci] [3] 0 p =
      insert (wordOfMchg S L 0 ci p) (if p = 0 then {S.padRow ci (qb q1), S.padRow ci (qb q3)} else ∅) := by
    intro p
    rw [logSnap_root S hci hroot, htake, show ci.ht = 1 from rfl, hreach]
    refine congrArg (insert (wordOfMchg S L 0 ci p)) ?_
    split_ifs with hp
    · subst hp
      simp only [mchgLeafPad, List.drop_zero, Finset.filter_insert, Finset.image_insert, if_true]
      rw [Finset.filter_singleton, if_pos rfl, Finset.image_singleton]
    · simp only [Finset.filter_insert, if_neg (Ne.symm hp)]
      rw [Finset.filter_singleton, if_neg (Ne.symm hp)]
      rfl
  rw [rootAmb_some S hci, htake]
  have hr2 : (Finset.range (2 ^ ci.ht)) = {0, 1} := by rfl
  rw [hr2]
  simp only [hσ]
  simp [hW0, hsep, hsep.symm, Finset.filter_insert, Finset.card_insert_of_notMem, ci]

/-- **Control scheme** (a witness for `rootAmb_ctl_twoVersion`'s hypothesis, not a deployed scheme): the trivial
program on `Unit` statements with the deployed challenge map (`chalOf`, `eOfBytes`), default `occ` (every leaf carries
its whole row) and an explicit word decoder: an 8-byte block reads as `1` if its first byte is `1`, else `0`. -/
def ctlScheme : Scheme where
  Stmt := Unit
  P := fun _ => VerifierProgram.ret true
  enc := fun _ => []
  enc_inj := fun _ _ _ => Subsingleton.elim _ _
  hdr := fun _ => none
  ok := fun _ _ => true
  capOf := fun _ _ => 0
  q0 := []
  q0_short := by decide
  decE := eOfBytes
  decK := fun b => if b.head? = some 1 then 1 else 0
  chal := chalOf
  chal_sum := chalOf_sum

/-- Under `ctlScheme` at width `1` the two node entries of the `twoVersion_ctl` log read as different rows (`[0]` and
`[1]`: their first bytes are the left child labels' first bytes, `0` and `1`). -/
theorem ctlScheme_sep (r : Digest) :
    let z : Digest := Vector.replicate 32 0
    let z1 : Digest := Vector.ofFn fun k => if k.val = 0 then 1 else 0
    let ci : CapI := ⟨1, 1, 0, [r]⟩
    ctlScheme.padRow ci (qb (pathQueryMchg 0 1 0 z z 0)) ≠ ctlScheme.padRow ci (qb (pathQueryMchg 0 1 0 z1 z 0)) := by
  intro z z1 ci
  have hhd : ∀ (f : Fin 32 → UInt8) (l : List UInt8), (((Vector.ofFn f).toList ++ l).take 8).head? = some (f 0) := by
    intro f l
    rw [Vector.toList_ofFn, List.ofFn_succ]
    rfl
  simp only [Scheme.padRow, padRowOf, rowOf, ctlScheme, ci, pathQueryMchg, trimMchg, z, z1, Lvm.FS.qb_toQ]
  simp only [if_true, min_self, List.range_one, List.map_cons, List.map_nil, Nat.sub_self, List.replicate_zero,
    List.nil_append, mul_zero, List.drop_zero, List.append_assoc]
  rw [hhd, hhd]
  simp [keptMchg]

/-- **`rootAmb` nonzero control, hypothesis-free**: `rootAmb_ctl_twoVersion` at `ctlScheme`, width `1`. -/
theorem rootAmb_ctl_twoVersion_ctlScheme (r : Digest) :
    let z : Digest := Vector.replicate 32 0
    let z1 : Digest := Vector.ofFn fun k => if k.val = 0 then 1 else 0
    let a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 1 else 0
    let L : Log := [(pathQueryMchg 0 1 0 z z 0, z), (toyRootQ, r), (pathQueryMchg 0 1 0 z1 z 0, a2)]
    rootAmb ctlScheme L [⟨1, 1, 0, [r]⟩] [3] 0 = (1, 1) :=
  rootAmb_ctl_twoVersion ctlScheme r 1 (ctlScheme_sep r)

end RootAmbCtl

/-! ### Controls of the bank, the hit ambiguity, the ratio and the potential -/

section BankCtl

variable {S : Scheme} {R : Digest → Wit → Prop} (modeX : S.Stmt → BipMode)

/-- Proof helper: the hit weight of tree `0` on `toyHitLog` is the span of its one hit step at `(0, 16)`. -/
theorem mchgHitLeaves_toyHitLog : mchgHitLeaves 0 toyHitLog = mchgSpan 0 16 := by
  set z : Digest := Vector.replicate 32 0
  set z1 : Digest := Vector.ofFn fun k => if k.val = 0 then 1 else 0
  set a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 1 else 0
  have hm : ∀ c : Digest, mchgMeta (pathQueryMchg 0 16 0 c z 0) = some (true, 0, 16, 0, 29) := fun c =>
    mchgMeta_pathQueryMchg (tree := 0) (d := 16) (j := 0) (by decide) (by decide) (by decide) c z 0
  have hb : mchgBytes 0 16 = 29 := by decide
  have htrim : trimMchg 29 a2 = trimMchg 29 z := by
    ext i hi
    by_cases h : i = 24
    · subst h; simp [z, a2, trimMchg, keptMchg]
    · simp [z, a2, trimMchg, keptMchg, h]
  have hL : toyHitLog = [(pathQueryMchg 0 16 0 z z 0, z)] ++ [(pathQueryMchg 0 16 0 z1 z 0, a2)] := rfl
  have h1 : ∀ d, ¬ isMchgHitAt [] 0 d (pathQueryMchg 0 16 0 z z 0) z := by
    rintro d ⟨_, _, _, hmem⟩; simp [exposedMchg] at hmem
  have h2 : isMchgHitAt [(pathQueryMchg 0 16 0 z z 0, z)] 0 16 (pathQueryMchg 0 16 0 z1 z 0) a2 := by
    refine ⟨true, 0, by rw [hm, hb], ?_⟩
    rw [hb, htrim]
    unfold exposedMchg
    refine Finset.mem_union_left _ ?_
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(pathQueryMchg 0 16 0 z z 0, z), ?_, by rw [hb]⟩
    simp [hm]
  rw [hL, mchgHitLeaves_snoc_hit (by decide) (by decide) (by decide) h2,
    ← List.nil_append [(pathQueryMchg 0 16 0 z z 0, z)], mchgHitLeaves_snoc_of_not_hit 0 [] _ _ h1]
  simp [mchgHitLeaves, mchgHits_nil]

/-- Proof helper: a log of at most two steps is off `BadOff`: every count is at most `2`, every cap at least
`4440` (`mchgTailK`) or `185` (`mchgHitCap`). -/
theorem not_badOff_of_length_le_two {L : Log} (hL : L.length ≤ 2) : ¬ BadOff L := by
  classical
  have hc : ∀ (act : Log → ByteArray → Prop) (hit : Log → ByteArray → Digest → Prop) (M : ℕ),
      boundedCount act hit M L ≤ 2 := fun act hit M => by
    unfold boundedCount; exact (Finset.card_filter_le _ _).trans (by simpa using hL)
  rintro (⟨t, _, h⟩ | ⟨p, _, j, _, h⟩ | ⟨p, _, j, _, h⟩ | ⟨p, _, h⟩)
  · have hlt := lt_of_lt_of_le h (hc _ _ _)
    have : mchgTailK ≤ mchgPMax t := Nat.le_add_left _ _
    unfold mchgTailK at this; omega
  · have hlt := lt_of_lt_of_le h (hc _ _ _)
    have : mchgTailK ≤ mchgL0Max p.1 p.2 := Nat.le_add_left _ _
    unfold mchgTailK at this; omega
  · have hlt := lt_of_lt_of_le h (hc _ _ _)
    have : mchgTailK ≤ mchgL1Max p.1 p.2 := Nat.le_add_left _ _
    unfold mchgTailK at this; omega
  · have hlt := lt_of_lt_of_le h (hc _ _ _)
    have : 185 ≤ mchgHitCap (mchgBytes p.1 p.2) := by unfold mchgHitCap; exact Nat.le_add_left _ _
    omega

/-- `ambOfLog` controls: `0` on the empty log; on `toyHitLog` (one hit step at `(0, 16)`) tree `0` has hit weight
`mchgSpan 0 16 = 2^7` in both components. -/
theorem ambOfLog_ctl : ambOfLog [] = (fun _ => (0, 0)) ∧ ambOfLog toyHitLog 0 = (mchgSpan 0 16, mchgSpan 0 16) := by
  refine ⟨?_, ?_⟩
  · funext i; simp [ambOfLog, mchgHitLeaves, mchgHits_nil]
  · simp [ambOfLog, mchgHitLeaves_toyHitLog]

/-- `bankMchg` controls: `0` on the empty log, positive on `toyHitLog`. -/
theorem bankMchg_ctl : bankMchg [] = 0 ∧ 0 < bankMchg toyHitLog := by
  refine ⟨?_, ?_⟩
  · have h0 : ambOfLog [] = fun _ => (0, 0) := by funext i; simp [ambOfLog, mchgHitLeaves, mchgHits_nil]
    simp [bankMchg, h0, Lvm6.Whir.mchgX_zero]
  · unfold bankMchg
    have hle : Function.update (fun _ => (0, 0)) 0 (1, 0) ≤ ambOfLog toyHitLog := by
      intro j
      by_cases hj : j = 0
      · subst hj
        have h16 : mchgSpan 0 16 = 2 ^ 7 := by decide
        simp [ambOfLog, mchgHitLeaves_toyHitLog, h16]
      · rw [Function.update_of_ne hj]; exact Prod.le_def.2 ⟨Nat.zero_le _, Nat.zero_le _⟩
    have hpos : 0 < mchgX (ambOfLog toyHitLog) := lt_of_lt_of_le Lvm6.Whir.mchgX_ctl.2 (Lvm6.Whir.mchgX_mono hle)
    have hn : (0 : ℝ≥0) < ((logCap - toyHitLog.length : ℕ) : ℝ≥0) := by simp [toyHitLog, logCap]
    exact mul_pos hn (ENNReal.toNNReal_pos hpos.ne' (mchgX_ne_top _))

/-- `ratioMchg` negative control: the ratio is `1` at every index of the empty log (no node there). -/
theorem ratioMchg_ctl_nil (L' : Log) (j : ℕ) : ratioMchg modeX [] L' j = 1 := by
  unfold ratioMchg
  rw [dif_neg]
  rintro ⟨I, hI⟩
  obtain ⟨e, he, -⟩ := isNodeMchg_size hI
  simp at he

/-- Proof helper: before the second version arrives (the first two steps of the `twoVersion_ctl` log), the
`ctlScheme` cap of height `1` has ambiguity `(0, 0)` everywhere. -/
theorem rootAmb_ctl_oneVersion_ctlScheme (r : Digest) :
    let z : Digest := Vector.replicate 32 0
    let L : Log := [(pathQueryMchg 0 1 0 z z 0, z), (toyRootQ, r)]
    rootAmb ctlScheme L [⟨1, 1, 0, [r]⟩] [3] = fun _ => (0, 0) := by
  intro z L
  funext i
  cases i with
  | succ i => simp [rootAmb]
  | zero =>
  set ci : CapI := ⟨1, 1, 0, [r]⟩
  set q1 := pathQueryMchg 0 1 0 z z 0
  have hm1 : mchgMeta q1 = some (true, 0, 1, 0, 31) :=
    mchgMeta_pathQueryMchg (tree := 0) (d := 1) (j := 0) (by decide) (by decide) (by decide) z z 0
  have hm0 : mchgMeta toyRootQ = some (true, 0, 0, 0, 32) :=
    mchgMeta_pathQueryMchg (tree := 0) (d := 0) (j := 0) (by decide) (by decide) (by decide) z z 0
  have hb : mchgBytes 0 1 = 31 := by decide
  have htz : trimMchg 31 z = z := by ext i hi; simp [z, trimMchg]
  have hchild : childMchg 31 toyRootQ 0 = z := by
    have h := childMchg_pathQueryMchg 0 0 0 z z 0
    rw [show mchgBytes 0 (0 + 1) = 31 by decide, htz] at h
    exact h
  have hR0 : (0, (toyRootQ, r)) ∈ reachEntries L 0 r 0 := by
    simp only [reachEntries]
    rw [Finset.mem_image]
    exact ⟨(toyRootQ, r), by simp [L, hm0], rfl⟩
  have hreach : reachEntries L 0 r 1 = {(0, (q1, z))} := by
    ext ⟨j, e⟩
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    refine (mem_reachEntries_succ (d := 0)).trans ⟨?_, ?_⟩
    · rintro ⟨he, ⟨isInt, bw, hm⟩, _⟩
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [hm1] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
        exact ⟨hm.2.2.2.1.symm, rfl⟩
      · rw [hm0] at hm; simp at hm
    · rintro ⟨rfl, rfl⟩
      refine ⟨by simp [L, q1], ⟨true, 31, hm1⟩, (toyRootQ, r), hR0, ?_⟩
      show trimMchg (mchgBytes 0 1) z = childMchg (mchgBytes 0 1) toyRootQ 0
      rw [hb, htz, hchild]
  have hcan0 : canonEntry L 0 r 0 0 = some (toyRootQ, r) := by
    have hm1' : mchgMeta (pathQueryMchg 0 1 0 z z 0) = some (true, 0, 1, 0, 31) := hm1
    simp [canonEntry, L, List.find?, hm1', hm0]
  have hcan1 : canonEntry L 0 r 1 0 = some (q1, z) := by
    have h1 : canonEntry L 0 r (0 + 1) 0 = (canonEntry L 0 r 0 0).bind fun ep => L.find? fun e =>
        (match mchgMeta e.1 with | some (_, t, d', j', _) => decide (t = 0 ∧ d' = 0 + 1 ∧ j' = 0) | none => false) &&
        decide (trimMchg (mchgBytes 0 (0 + 1)) e.2 = childMchg (mchgBytes 0 (0 + 1)) ep.1 (0 % 2)) := rfl
    rw [h1, hcan0]
    simp [L, List.find?, q1, hm1, hb, htz, hchild]
  have hci : [ci][0]? = some ci := rfl
  have hroot : ci.cap[0]? = some r := rfl
  have htake : L.take ([3].getD 0 L.length) = L := rfl
  have hW0 : wordOfMchg ctlScheme L 0 ci 0 = ctlScheme.padRow ci (qb q1) := by
    simp [wordOfMchg, leafBytesMchg, ci, hcan1, mchgLeafPad]
  have hσ : ∀ p, logSnap ctlScheme L [ci] [3] 0 p =
      insert (wordOfMchg ctlScheme L 0 ci p) (if p = 0 then {ctlScheme.padRow ci (qb q1)} else ∅) := by
    intro p
    rw [logSnap_root ctlScheme hci hroot, htake, show ci.ht = 1 from rfl, hreach]
    refine congrArg (insert (wordOfMchg ctlScheme L 0 ci p)) ?_
    split_ifs with hp
    · subst hp
      simp only [mchgLeafPad, List.drop_zero]
      rw [Finset.filter_singleton, if_pos rfl, Finset.image_singleton]
    · rw [Finset.filter_singleton, if_neg (Ne.symm hp)]
      rfl
  rw [rootAmb_some ctlScheme hci, htake]
  have hr2 : (Finset.range (2 ^ ci.ht)) = {0, 1} := by rfl
  rw [hr2]
  simp only [hσ]
  simp [hW0, ci]

/-- `ratioMchg` positive control, on the quotient `ratioMchg` takes (an `IsNodeMchg` witness at `ctlScheme` is not
built): over the `twoVersion_ctl` log with the `ctlScheme` cap of height `1`, the third step raises the cap's
ambiguity from `(0, 0)` to `(1, 1)`, so `mchgM` of the later log over `mchgM` of the earlier one exceeds `1`. -/
theorem ratioMchg_ctl_twoVersion (r : Digest) :
    let z : Digest := Vector.replicate 32 0
    let z1 : Digest := Vector.ofFn fun k => if k.val = 0 then 1 else 0
    let a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 1 else 0
    let L : Log := [(pathQueryMchg 0 1 0 z z 0, z), (toyRootQ, r)]
    let ci : CapI := ⟨1, 1, 0, [r]⟩
    1 < mchgM (rootAmb ctlScheme (L ++ [(pathQueryMchg 0 1 0 z1 z 0, a2)]) [ci] [3]) /
      mchgM (rootAmb ctlScheme L [ci] [3]) := by
  intro z z1 a2 L ci
  have h1 : rootAmb ctlScheme (L ++ [(pathQueryMchg 0 1 0 z1 z 0, a2)]) [ci] [3] =
      Function.update (fun _ => (0, 0)) 0 (1, 1) := by
    funext i
    cases i with
    | zero => exact rootAmb_ctl_twoVersion_ctlScheme r
    | succ i => simp [rootAmb, ci]
  have h0 : rootAmb ctlScheme L [ci] [3] = fun _ => (0, 0) := rootAmb_ctl_oneVersion_ctlScheme r
  rw [h1, h0, Lvm6.Whir.mchgM_ctl.1, div_one]
  refine lt_of_lt_of_le Lvm6.Whir.mchgM_ctl.2 (Lvm6.Whir.mchgM_mono fun j => ?_)
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

/-- The bank control's log: the two `toyHitLog` queries at `(0, 16, 0)`, answered `0xFF^32` and `0xFF^32` with byte
`24` cleared (`trimMchg 29` clears byte `24`, so step 2 is a hit). No answer is a window of a query and the first
answer fails the tree-`0` PoW, so the log is off `BadMain` (`toyHitLog`, answering `0^32`, is a target hit). -/
def toyBankLog : Log :=
  let z : Digest := Vector.replicate 32 0
  let z1 : Digest := Vector.ofFn fun k => if k.val = 0 then 1 else 0
  let a1 : Digest := Vector.replicate 32 255
  let a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 0 else 255
  [(pathQueryMchg 0 16 0 z z 0, a1), (pathQueryMchg 0 16 0 z1 z 0, a2)]

/-- Proof helper: the hit weight of tree `0` on `toyBankLog` is the span of its one hit step at `(0, 16)`. -/
theorem mchgHitLeaves_toyBankLog : mchgHitLeaves 0 toyBankLog = mchgSpan 0 16 := by
  set z : Digest := Vector.replicate 32 0
  set z1 : Digest := Vector.ofFn fun k => if k.val = 0 then 1 else 0
  set a1 : Digest := Vector.replicate 32 255
  set a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 0 else 255
  have hm : ∀ c : Digest, mchgMeta (pathQueryMchg 0 16 0 c z 0) = some (true, 0, 16, 0, 29) := fun c =>
    mchgMeta_pathQueryMchg (tree := 0) (d := 16) (j := 0) (by decide) (by decide) (by decide) c z 0
  have hb : mchgBytes 0 16 = 29 := by decide
  have htrim : trimMchg 29 a2 = trimMchg 29 a1 := by
    ext i hi
    by_cases h : i = 24
    · subst h; simp [a1, a2, trimMchg, keptMchg]
    · simp [a1, a2, trimMchg, keptMchg, h]
  have hL : toyBankLog = [(pathQueryMchg 0 16 0 z z 0, a1)] ++ [(pathQueryMchg 0 16 0 z1 z 0, a2)] := rfl
  have h1 : ∀ d, ¬ isMchgHitAt [] 0 d (pathQueryMchg 0 16 0 z z 0) a1 := by
    rintro d ⟨_, _, _, hmem⟩; simp [exposedMchg] at hmem
  have h2 : isMchgHitAt [(pathQueryMchg 0 16 0 z z 0, a1)] 0 16 (pathQueryMchg 0 16 0 z1 z 0) a2 := by
    refine ⟨true, 0, by rw [hm, hb], ?_⟩
    rw [hb, htrim]
    unfold exposedMchg
    refine Finset.mem_union_left _ ?_
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(pathQueryMchg 0 16 0 z z 0, a1), ?_, by rw [hb]⟩
    simp [hm]
  rw [hL, mchgHitLeaves_snoc_hit (by decide) (by decide) (by decide) h2,
    ← List.nil_append [(pathQueryMchg 0 16 0 z z 0, a1)], mchgHitLeaves_snoc_of_not_hit 0 [] _ _ h1]
  simp [mchgHitLeaves, mchgHits_nil]

/-- Proof helper: the bank is positive on `toyBankLog`. -/
theorem bankMchg_toyBankLog_pos : 0 < bankMchg toyBankLog := by
  unfold bankMchg
  have hle : Function.update (fun _ => (0, 0)) 0 (1, 0) ≤ ambOfLog toyBankLog := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have h16 : mchgSpan 0 16 = 2 ^ 7 := by decide
      simp [ambOfLog, mchgHitLeaves_toyBankLog, h16]
    · rw [Function.update_of_ne hj]; exact Prod.le_def.2 ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hpos : 0 < mchgX (ambOfLog toyBankLog) := lt_of_lt_of_le Lvm6.Whir.mchgX_ctl.2 (Lvm6.Whir.mchgX_mono hle)
  have hn : (0 : ℝ≥0) < ((logCap - toyBankLog.length : ℕ) : ℝ≥0) := by simp [toyBankLog, logCap]
  exact mul_pos hn (ENNReal.toNNReal_pos hpos.ne' (mchgX_ne_top _))

/-- Proof helper: both `toyBankLog` queries are tree-`0` depth-`16` node queries. -/
theorem mchgMeta_toyBankLog (t : ℕ) (ht : t < toyBankLog.length) :
    mchgMeta toyBankLog[t].1 = some (true, 0, 16, 0, 29) := by
  have hm : ∀ c : Digest, mchgMeta (pathQueryMchg 0 16 0 c (Vector.replicate 32 0) 0) = some (true, 0, 16, 0, 29) :=
    fun c => mchgMeta_pathQueryMchg (tree := 0) (d := 16) (j := 0) (by decide) (by decide) (by decide) c _ 0
  have ht2 : t < 2 := by simpa [toyBankLog] using ht
  interval_cases t
  · exact hm _
  · exact hm _

/-- Proof helper: the first `toyBankLog` step is no passing draw (its answer fails the tree-`0` PoW, and no
continuation chain starts on the empty log). -/
theorem not_isPassingDraw_toyBankLog : ¬ isPassingDraw 0 16 0 (toyBankLog.take 1) 0 := by
  have hp : Lvm6.powOK6T (queryT.getD 0 0) (Vector.replicate 32 255) = false := by decide +kernel
  change ¬ (drawHitsNode 0 16 0 (Vector.replicate 32 255) ∧ (Lvm6.powOK6T (queryT.getD 0 0) (Vector.replicate 32 255) = true ∨
    isPowCont 0 [] (pathQueryMchg 0 16 0 (Vector.replicate 32 0) (Vector.replicate 32 0) 0)))
  rintro ⟨-, h | ⟨m, -, -, hs⟩⟩
  · rw [hp] at h; exact Bool.false_ne_true h
  · rcases m with _ | _ | m
    · exact hs
    · obtain ⟨e, he, -⟩ := hs; simp at he
    · obtain ⟨e, he, -⟩ := hs; simp at he

/-- Proof helper: no retroactive target at `(0, 16, 0)` on a prefix of `toyBankLog`. -/
theorem retroTargets_toyBankLog (S : Scheme) (modeX : S.Stmt → BipMode) (t : ℕ) (ht : t < 2) :
    retroTargets S modeX (toyBankLog.take t) 0 16 0 = ∅ := by
  ext x
  simp only [retroTargets, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
  rintro ⟨gj, ⟨hlt, hpd⟩, -⟩
  have hg : gj = 0 ∧ t = 1 := by simp [toyBankLog] at hlt; omega
  obtain ⟨rfl, rfl⟩ := hg
  exact not_isPassingDraw_toyBankLog hpd

/-- Proof helper: `toyBankLog` is off `BadMain`, for every scheme and every cap-offset map. -/
theorem not_badMain_toyBankLog (S : Scheme) (modeX : S.Stmt → BipMode) (offs : ℕ → List ℕ) :
    ¬ BadMain S modeX offs toyBankLog := by
  have hlen : toyBankLog.length = 2 := rfl
  have hq : pathQueryMchg 0 16 0 (Vector.replicate 32 0) (Vector.replicate 32 0) 0 ≠
      pathQueryMchg 0 16 0 (Vector.ofFn fun k => if k.val = 0 then 1 else 0) (Vector.replicate 32 0) 0 := by
    decide +kernel
  have ha : (Vector.replicate 32 255 : Digest) ≠ Vector.ofFn fun k => if k.val = 24 then 0 else 255 := by
    decide +kernel
  have hs : ∀ t (ht : t < toyBankLog.length), toyBankLog[t].1.size ≠ 64 ∧ qTag toyBankLog[t].1 ≠ 0 := by
    have h0 : (pathQueryMchg 0 16 0 (Vector.replicate 32 0) (Vector.replicate 32 0) 0).size ≠ 64 ∧
        qTag (pathQueryMchg 0 16 0 (Vector.replicate 32 0) (Vector.replicate 32 0) 0) ≠ 0 := by decide +kernel
    have h1 : (pathQueryMchg 0 16 0 (Vector.ofFn fun k => if k.val = 0 then 1 else 0)
        (Vector.replicate 32 0) 0).size ≠ 64 ∧ qTag (pathQueryMchg 0 16 0
        (Vector.ofFn fun k => if k.val = 0 then 1 else 0) (Vector.replicate 32 0) 0) ≠ 0 := by decide +kernel
    intro t ht
    have ht2 : t < 2 := by simpa [toyBankLog] using ht
    interval_cases t
    · exact h0
    · exact h1
  have hT00 : ¬ InTgt (Vector.replicate 32 255)
      (pathQueryMchg 0 16 0 (Vector.replicate 32 0) (Vector.replicate 32 0) 0) := by unfold InTgt; decide +kernel
  have hT01 : ¬ InTgt (Vector.ofFn fun k => if k.val = 24 then 0 else 255)
      (pathQueryMchg 0 16 0 (Vector.replicate 32 0) (Vector.replicate 32 0) 0) := by unfold InTgt; decide +kernel
  have hT11 : ¬ InTgt (Vector.ofFn fun k => if k.val = 24 then 0 else 255)
      (pathQueryMchg 0 16 0 (Vector.ofFn fun k => if k.val = 0 then 1 else 0) (Vector.replicate 32 0) 0) := by
    unfold InTgt; decide +kernel
  rintro ((h | h | ⟨i, j, hij, hj, hin⟩) | h | h | h | h | h)
  · exact h (List.nodup_cons.2 ⟨by simpa using hq, List.nodup_singleton _⟩)
  · exact h (List.nodup_cons.2 ⟨by simpa using ha, List.nodup_singleton _⟩)
  · have hj2 : j < 2 := hlen ▸ hj
    interval_cases j <;> interval_cases i
    · exact hT00 hin
    · exact hT01 hin
    · exact hT11 hin
  · rcases h with ⟨i, j, -, hj, -, h0, -⟩ | ⟨i, j, -, hj, h0, -⟩
    · exact (hs j hj).2 h0
    · exact (hs j hj).2 h0
  · obtain ⟨t, ht, tree, d, -, h31, _, _, hm, -⟩ := h
    have hk := hm.symm.trans (mchgMeta_toyBankLog t ht)
    simp only [Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨-, rfl, rfl, -, -⟩ := hk
    exact absurd h31 (by decide)
  · obtain ⟨t, ht, h⟩ := h
    have ht2 : t < 2 := hlen ▸ ht
    rw [List.getElem?_eq_getElem ht] at h
    have h' : retroHit S modeX (toyBankLog.take t) toyBankLog[t].1 toyBankLog[t].2 := h
    unfold retroHit at h'
    split at h'
    · rename_i heq
      have hk := heq.symm.trans (mchgMeta_toyBankLog t ht)
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hk
      rw [retroTargets_toyBankLog S modeX t ht2] at h'
      exact Finset.notMem_empty _ h'.2.2
    · exact h'
  · obtain ⟨i, j, -, hj, ⟨b, tree, j', bw, hr⟩, -⟩ := h
    have hk := hr.symm.trans (mchgMeta_toyBankLog j hj)
    simp at hk
  · obtain ⟨i, j, -, hj, h64, -⟩ := h
    exact (hs j hj).1 h64

set_option maxRecDepth 8000 in
/-- `μMchg` control: on `toyBankLog`, off `BadOff` and `BadMain` (both proved here), the potential is strictly above
its a′-shaped part (the bank is positive there); on `[]` it is `0` (`muMchg_empty`). -/
theorem muMchg_bank_ctl (K : KCertMchg S modeX R) :
    sumTP17 modeX K.K0 toyBankLog + sumTMchg modeX K toyBankLog + PTop (mTop toyBankLog) <
      μMchg modeX K toyBankLog := by
  unfold μMchg
  rw [ite_eq_right (not_badOff_of_length_le_two (by simp [toyBankLog])),
    ite_eq_right (not_badMain_toyBankLog S modeX K.capOffs)]
  exact lt_add_of_pos_right _ bankMchg_toyBankLog_pos

end BankCtl

end Controls

end Lvm.Bip
