-- Bipartite 224-bit + P17 tag-0 228-bit Fiat-Shamir compiler (`VBip`, `ExBip`, `IsNodeBip`,
-- `μBip`, `muBip_step`, `final_law_bip`, `kstate_of_kcert_bip`) with quadratic-compensated
-- disjoint-query potential restoring full `2047/2048` interactive slack (`εFSBip ≤ 2^-128`).
import BipartiteMerkle
import LvmFSGen

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Lvm.Bip

open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying)
open scoped NNReal

attribute [local irreducible] Finset.univ

/-- Per-statement Merkle mode inside the bipartite compiler:
  * `tag228`: legacy P17 228-bit Merkle (`64 B` nodes, raw leaves, tag `0`),
  * `bip224`: Shape-B 224-bit bipartite Merkle (`65/66 B` nodes, `0x00`-tagged leaves, tags `1`/`2`). -/
inductive BipMode : Type
  | tag228
  | bip224
  deriving DecidableEq

/-! ## Compiled verifier (`VBip`) and first-preimage reading (`wordOfBip`) -/

/-- Bipartite climb of `n` levels starting at `level` above the leaf (`level = 0` directly above leaf). -/
def climbBip (level : ℕ) : ℕ → Digest → ℕ → Bytes → OProg (Option (Digest × Bytes))
  | 0, d, _, body => .ret (some (d, body))
  | n + 1, d, q, body =>
    if body.length < 32 then .ret none else
    .query (pathQueryBip level d (dg body) (q % 2))
      fun d' => climbBip (level + 1) n d' (q / 2) (body.drop 32)

/-- Open one position under `BipMode`:
  * `tag228`: identical to `Scheme.openOne` (`64 B` internal nodes, raw leaf),
  * `bip224`: leaf query `leaf ++ [0x00]`, then bipartite `climbBip 0` (`65 B`/`66 B` alternating). -/
def openOneBip (S : Scheme) (m : BipMode) (ci : CapI) (p : ℕ) (body : Bytes) :
    OProg (Option (List K × Bytes)) :=
  match m with
  | .tag228 => S.openOne ci p body
  | .bip224 =>
    if body.length < S.lb ci then .ret none else
    .query (toQ (body.take (S.lb ci) ++ [0])) fun d₀ =>
      (climbBip 0 (ci.ht - ci.lv) d₀ (p % 2 ^ ci.ht) (body.drop (S.lb ci))).bind fun
        | some (top, rest) =>
          .ret (if ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top then
            some (S.padRow ci (body.take (S.lb ci)), rest) else none)
        | none => .ret none

/-- Open positions in order under `BipMode`. -/
def openAllBip (S : Scheme) (m : BipMode) (ci : CapI) :
    List ℕ → Bytes → OProg (Option (List (List K) × Bytes))
  | [], body => .ret (some ([], body))
  | p :: ps, body => (openOneBip S m ci p body).bind fun
      | some (r, rest) => (openAllBip S m ci ps rest).bind fun
          | some (rs, rest') => .ret (some (r :: rs, rest'))
          | none => .ret none
      | none => .ret none

theorem openAllBip_tag228 (S : Scheme) (ci : CapI) (ps : List ℕ) (body : Bytes) :
    openAllBip S .tag228 ci ps body = S.openAll ci ps body := by
  induction ps generalizing body with
  | nil => rfl
  | cons p ps ih =>
    simp only [openAllBip, Scheme.openAll, openOneBip]
    congr 1; funext o
    cases o with
    | none => rfl
    | some r => simp only [ih]
                rfl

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
    | some ci => (openAllBip S m ci ps body).bind fun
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
      dsimp only
      congr 1; funext o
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

/-! ## Tagged first-preimage descent (`wordOfBip`) -/

/-- Find the first log entry whose tagged projected label equals `(t, v)`. -/
def findProjectedT (L : Log) (t : Fin 4) (v : Digest) : Option (ByteArray × Digest) :=
  L.find? fun e => decide (logicalAnswerBip e = (t, v))

/-- Tag-0 228-bit inner descent (`P17`). -/
def descendInnerT (L : Log) : ℕ → Digest → ℕ → Option Digest
  | 0, v, _ => some v
  | n + 1, v, q => (findProjectedT L 0 v).bind fun e =>
    if e.1.size = 64 then descendInnerT L n (Scheme.child e.1 (q / 2 ^ n % 2)) q else none

/-- Tag-0 228-bit root descent (`P17`). -/
def descendT (L : Log) : ℕ → Digest → ℕ → Option Digest
  | 0, v, _ => some v
  | n + 1, v, q => (findA L v).bind fun e =>
    if e.1.size = 64 then descendInnerT L n (Scheme.child e.1 (q / 2 ^ n % 2)) q else none

/-- Bipartite 224-bit inner descent to height `bot` above the leaf (`P17B`). -/
def descendInnerBip (L : Log) (bot : ℕ) : ℕ → Digest → ℕ → Option Digest
  | 0, v, _ => some v
  | n + 1, v, q => (findProjectedT L (bipTag (bot + n + 1)) v).bind fun e =>
    if e.1.size = bipNodeSize (bot + n + 1) then
      descendInnerBip L bot n (child224 e.1 (q / 2 ^ n % 2)) q
    else none

/-- Bipartite 224-bit root descent to height `bot` above the leaf (`P17B`). -/
def descendBip (L : Log) (bot : ℕ) : ℕ → Digest → ℕ → Option Digest
  | 0, v, _ => some v
  | n + 1, v, q => (findA L v).bind fun e =>
    if e.1.size = bipNodeSize (bot + n + 1) then
      descendInnerBip L bot n (child224 e.1 (q / 2 ^ n % 2)) q
    else none

/-- First-preimage leaf bytes under `BipMode`. -/
def leafBytesBip (m : BipMode) (L : Log) (ci : CapI) (p : ℕ) : Option Bytes :=
  match m with
  | .tag228 =>
    (ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]?).bind fun v =>
      (descendT L (ci.ht - ci.lv) v (p % 2 ^ ci.ht)).bind fun d =>
        (if ci.ht - ci.lv = 0 then findA L d else findProjectedT L 0 d).map fun e => qb e.1
  | .bip224 =>
    (ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]?).bind fun v =>
      (descendBip L 0 (ci.ht - ci.lv) v (p % 2 ^ ci.ht)).bind fun d =>
        (if ci.ht - ci.lv = 0 then findA L d else findProjectedT L 1 d).map fun e => qb e.1

/-- First-preimage word under `BipMode`. -/
def wordOfBip (S : Scheme) (m : BipMode) (L : Log) (ci : CapI) : LeanVM.Protocol.Compile.Word :=
  fun p => S.padRow ci ((leafBytesBip m L ci p).getD [])

theorem wellShaped_wordOfBip (S : Scheme) (m : BipMode) (L : Log) (ci : CapI) :
    WellShaped ci.wd (wordOfBip S m L ci) :=
  fun _ => S.length_padRow _ _

@[simp] theorem atS_openOneBip (S : Scheme) (m : BipMode) (x : S.Stmt) :
    openOneBip (S.atS x) m = openOneBip S m := by
  cases m <;> rfl

@[simp] theorem atS_openAllBip (S : Scheme) (m : BipMode) (x : S.Stmt) :
    openAllBip (S.atS x) m = openAllBip S m := by
  funext ci ps
  induction ps with
  | nil => rfl
  | cons p ps ih => funext body; simp only [openAllBip, ih, atS_openOneBip]

@[simp] theorem atS_wordOfBip (S : Scheme) (m : BipMode) (x : S.Stmt) :
    wordOfBip (S.atS x) m = wordOfBip S m := rfl

/-- Compiled replay on a log under `BipMode`. -/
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
    trunBip S m L k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w)) (h ++ [.commit ht w (wordOfBip S m L (S.capI ht w body))])
  | .query i ps k, st, buf, caps, body, h =>
    match caps[i]? with
    | none => some (false, h)
    | some ci => ((openAllBip S m ci ps body).runLog L).bind fun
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
    · rw [← nReads_commit h ht w (wordOfBip S m L (S.capI ht w body))]; exact ih _ _ _ _ _
  | query i ps k ih =>
    intro st buf caps body h
    simp only [runWBip, trunBip]
    cases caps[i]? with
    | none => simp [OProg.runLog]
    | some ci =>
      simp only
      rw [OProgFacts.runLog_bind]
      cases (openAllBip S m ci ps body).runLog L with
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

/-! ## Basic log helpers under `¬ BadBip L` -/

theorem nodup_fst_of_not_badBip {L : Log} (hb : ¬ BadBip L) : (L.map Prod.fst).Nodup := by
  by_contra h; exact hb (Or.inl (Or.inl h))

theorem nodup_snd_of_not_badBip {L : Log} (hb : ¬ BadBip L) : (L.map Prod.snd).Nodup := by
  by_contra h; exact hb (Or.inl (Or.inr (Or.inl h)))

theorem nodup_logicalBip_of_not_badBip {L : Log} (hb : ¬ BadBip L) : (L.map logicalAnswerBip).Nodup := by
  by_contra h; exact hb (Or.inr (Or.inl h))

theorem not_inWins_of_not_badBip {L : Log} (hb : ¬ BadBip L) {i j : ℕ} (hij : i ≤ j)
    {e e' : ByteArray × Digest} (hi : L[i]? = some e) (hj : L[j]? = some e') :
    ¬ InWins e'.2 e.1 := by
  intro hw
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact hb (Or.inl (Or.inr (Or.inr ⟨i, j, hij, hj', hw⟩)))

theorem noWin_appendBip {L L₂ : Log} (hb : ¬ BadBip (L ++ L₂)) :
    ∀ e' ∈ L₂, ∀ e ∈ L, ¬ InWins e'.2 e.1 := by
  intro e' he' e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he'
  have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
  refine not_inWins_of_not_badBip hb (i := i) (j := L.length + j) (by omega) ?_ ?_
  · rw [List.getElem?_append_left hiL]; exact hi
  · rw [List.getElem?_append_right (by omega)]; simpa using hj

theorem noChild_appendBip {L L₂ : Log} (hb : ¬ BadBip (L ++ L₂)) :
    ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswerBip e' ∉ referencedBip e.1 := by
  intro e' he' e he hit
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he'
  have hiL := (List.getElem?_eq_some_iff.mp hi).1
  have hjL := (List.getElem?_eq_some_iff.mp hj).1
  have hpos : L.length + j < (L ++ L₂).length := by simp only [List.length_append]; omega
  have first : (L ++ L₂)[i]? = some e := by rw [List.getElem?_append_left hiL]; exact hi
  have second : (L ++ L₂)[L.length + j]? = some e' := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hj
  have first' := (List.getElem?_eq_some_iff.mp first).2
  have second' := (List.getElem?_eq_some_iff.mp second).2
  refine hb (Or.inr (Or.inr ⟨i, L.length + j, by omega, hpos, ?_⟩))
  rwa [first', second']

theorem findProjectedT_mem {L : Log} {t : Fin 4} {v : Digest} {e : ByteArray × Digest}
    (h : findProjectedT L t v = some e) : e ∈ L ∧ logicalAnswerBip e = (t, v) :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem findProjectedT_of_mem {L : Log} (hn : (L.map logicalAnswerBip).Nodup)
    {e : ByteArray × Digest} (he : e ∈ L) {t : Fin 4} (ht : qTag e.1 = t) :
    findProjectedT L t (trimForTag t e.2) = some e := by
  have hlbl : logicalAnswerBip e = (t, trimForTag t e.2) := by
    unfold logicalAnswerBip projectAnswerBip; rw [ht]
  cases hf : findProjectedT L t (trimForTag t e.2) with
  | none =>
    have h := List.find?_eq_none.mp hf e he
    simp [hlbl] at h
  | some e' =>
    have h := findProjectedT_mem hf
    rw [List.inj_on_of_nodup_map hn h.1 he (h.2.trans hlbl.symm)]

theorem findProjectedT_append {L L₂ : Log} {t : Fin 4} {v : Digest}
    (h : ∀ e ∈ L₂, logicalAnswerBip e ≠ (t, v)) :
    findProjectedT (L ++ L₂) t v = findProjectedT L t v := by
  unfold findProjectedT
  rw [List.find?_append]
  cases hf : L.find? (fun e => decide (logicalAnswerBip e = (t, v))) with
  | some e => rfl
  | none =>
    simp only [Option.none_or]
    exact List.find?_eq_none.mpr fun e he => by simp [h e he]

/-! ## Word stability (`wordOfBip_append`) -/

theorem child_referencedBip0 {q : ByteArray} (h : q.size = 64) (b : ℕ) :
    (0, Scheme.child q b) ∈ referencedBip q := by
  classical
  simp only [referencedBip, ite_eq_left h, Finset.mem_insert, Finset.mem_singleton]
  by_cases hb : b = 0 <;> simp [Scheme.child, hb]

theorem child224_referencedBip {q : ByteArray} {k : ℕ} (h : q.size = bipNodeSize (k + 1)) (b : ℕ) :
    (bipTag k, child224 q b) ∈ referencedBip q := by
  classical
  unfold bipNodeSize at h
  unfold bipTag referencedBip child224
  by_cases hk : k % 2 = 0
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp only [h1, ↓reduceIte] at h
    simp only [hk, h, ↓reduceIte, show (65 : ℕ) ≠ 64 by decide, Finset.mem_insert, Finset.mem_singleton]
    by_cases hb : b = 0 <;> simp [hb]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp only [h1, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at h
    simp only [hk, h, ↓reduceIte, show (66 : ℕ) ≠ 64 by decide, show (66 : ℕ) ≠ 65 by decide,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hb : b = 0 <;> simp [hb]

theorem descendInnerT_append {L L₂ : Log}
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswerBip e' ∉ referencedBip e.1) :
    ∀ (n : ℕ) (v : Digest) (q : ℕ), (∀ e' ∈ L₂, logicalAnswerBip e' ≠ (0, v)) →
      descendInnerT (L ++ L₂) n v q = descendInnerT L n v q := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro v q hv
    rw [descendInnerT, descendInnerT, findProjectedT_append hv]
    cases hf : findProjectedT L 0 v with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      by_cases h64 : e.1.size = 64
      · simp only [ite_eq_left h64]
        apply ih
        intro e' he' heq
        apply hL e' he' e (findProjectedT_mem hf).1
        rw [heq]
        exact child_referencedBip0 h64 _
      · simp [h64]

theorem descendInnerT_cases {L : Log} : ∀ (n : ℕ) (v : Digest) (q : ℕ) (d : Digest),
    descendInnerT L n v q = some d → d = v ∨ ∃ e ∈ L, (0, d) ∈ referencedBip e.1 := by
  intro n
  induction n with
  | zero => intro v q d run; exact Or.inl (Option.some.inj run).symm
  | succ n ih =>
    intro v q d run
    rw [descendInnerT] at run
    cases hf : findProjectedT L 0 v with
    | none => simp [hf] at run
    | some e =>
      by_cases h64 : e.1.size = 64
      · simp only [hf, Option.bind_some, ite_eq_left h64] at run
        rcases ih _ q d run with rfl | prev
        · exact Or.inr ⟨e, (findProjectedT_mem hf).1, child_referencedBip0 h64 _⟩
        · exact Or.inr prev
      · simp [hf, h64] at run

theorem descendInnerBip_append {L L₂ : Log}
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswerBip e' ∉ referencedBip e.1) (bot : ℕ) :
    ∀ (n : ℕ) (v : Digest) (q : ℕ), (∀ e' ∈ L₂, logicalAnswerBip e' ≠ (bipTag (bot + n), v)) →
      descendInnerBip (L ++ L₂) bot n v q = descendInnerBip L bot n v q := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro v q hv
    rw [descendInnerBip, descendInnerBip, findProjectedT_append (by simpa only [Nat.add_assoc] using hv)]
    cases hf : findProjectedT L (bipTag (bot + n + 1)) v with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      by_cases hsz : e.1.size = bipNodeSize (bot + n + 1)
      · simp only [ite_eq_left hsz]
        apply ih
        intro e' he' heq
        apply hL e' he' e (findProjectedT_mem hf).1
        rw [heq]
        exact child224_referencedBip hsz _
      · simp [hsz]

theorem descendInnerBip_cases {L : Log} (bot : ℕ) : ∀ (n : ℕ) (v : Digest) (q : ℕ) (d : Digest),
    descendInnerBip L bot n v q = some d →
      (bipTag bot, d) = (bipTag (bot + n), v) ∨ ∃ e ∈ L, (bipTag bot, d) ∈ referencedBip e.1 := by
  intro n
  induction n with
  | zero =>
    intro v q d run
    have hdv : d = v := (Option.some.inj run).symm
    exact Or.inl (by simp [hdv])
  | succ n ih =>
    intro v q d run
    rw [descendInnerBip] at run
    cases hf : findProjectedT L (bipTag (bot + n + 1)) v with
    | none => simp [hf] at run
    | some e =>
      by_cases hsz : e.1.size = bipNodeSize (bot + n + 1)
      · simp only [hf, Option.bind_some, ite_eq_left hsz] at run
        rcases ih _ q d run with heq | prev
        · exact Or.inr ⟨e, (findProjectedT_mem hf).1, heq ▸ child224_referencedBip hsz _⟩
        · exact Or.inr prev
      · simp [hf, hsz] at run

theorem wordOfBip_append' (S : Scheme) (m : BipMode) {L L₂ : Log}
    (hL : ∀ e' ∈ L₂, ∀ e ∈ L, logicalAnswerBip e' ∉ referencedBip e.1) (ci : CapI)
    (hci : ∀ v ∈ ci.cap, ∀ e' ∈ L₂, e'.2 ≠ v) :
    wordOfBip S m (L ++ L₂) ci = wordOfBip S m L ci := by
  funext p
  unfold wordOfBip leafBytesBip
  congr 1
  cases m with
  | tag228 =>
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
            rw [descendInnerT_append hL _ _ _ (fun e' he' eq =>
              hL e' he' e (findA_mem hf).1 (eq.symm ▸ child_referencedBip0 h64 _))]
            cases hw : descendInnerT L n (Scheme.child e.1 (p % 2 ^ ci.ht / 2 ^ n % 2)) (p % 2 ^ ci.ht) with
            | none => rfl
            | some d =>
              simp only [Option.bind_some]
              rw [findProjectedT_append]
              intro e' he' eq
              rcases descendInnerT_cases _ _ _ _ hw with rfl | ⟨prior, hprior, hit⟩
              · exact hL e' he' e (findA_mem hf).1 (eq.symm ▸ child_referencedBip0 h64 _)
              · exact hL e' he' prior hprior (eq.symm ▸ hit)
          · simp [h64]
  | bip224 =>
    cases hv : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      have noCap : ∀ e' ∈ L₂, e'.2 ≠ v := hci v (List.mem_of_getElem? hv)
      cases depth : ci.ht - ci.lv with
      | zero => simp [descendBip, findA_append noCap]
      | succ n =>
        simp only [descendBip, Nat.succ_ne_zero, ite_false, findA_append noCap]
        cases hf : findA L v with
        | none => rfl
        | some e =>
          by_cases hsz : e.1.size = bipNodeSize (0 + n + 1)
          · simp only [Option.bind_some, ite_eq_left hsz]
            rw [descendInnerBip_append hL 0 n _ _ (fun e' he' eq =>
              hL e' he' e (findA_mem hf).1 (eq.symm ▸ child224_referencedBip hsz _))]
            cases hw : descendInnerBip L 0 n (child224 e.1 (p % 2 ^ ci.ht / 2 ^ n % 2)) (p % 2 ^ ci.ht) with
            | none => rfl
            | some d =>
              simp only [Option.bind_some]
              rw [findProjectedT_append]
              intro e' he' eq
              rcases descendInnerBip_cases 0 n _ _ _ hw with heq | ⟨prior, hprior, hit⟩
              · have heq' : (1, d) = (bipTag (0 + n), child224 e.1 (p % 2 ^ ci.ht / 2 ^ n % 2)) := heq
                exact hL e' he' e (findA_mem hf).1 (eq.symm ▸ heq' ▸ child224_referencedBip hsz _)
              · exact hL e' he' prior hprior (eq.symm ▸ hit)
          · rw [Nat.zero_add] at hsz; simp [hsz]

theorem wordOfBip_append (S : Scheme) (m : BipMode) {L L₂ : Log} (hb : ¬ BadBip (L ++ L₂)) (ci : CapI)
    (hci : ∀ v ∈ ci.cap, ∃ e ∈ L, InWins v e.1) :
    wordOfBip S m (L ++ L₂) ci = wordOfBip S m L ci :=
  wordOfBip_append' S m (noChild_appendBip hb) ci fun v hv e' he' heq => by
    obtain ⟨e, he, hw⟩ := hci v hv
    exact noWin_appendBip hb e' he' e he (heq ▸ hw)

/-! ## Merkle openings read `wordOfBip` (`openAllBip_rows`) -/

/-- Leaf query byte length matches its expected tag (`0` for `tag228`, `1` for `bip224`). -/
def LeafTagOK (S : Scheme) (m : BipMode) (ci : CapI) : Prop :=
  match m with
  | .tag228 => qTagLen (S.lb ci) = 0
  | .bip224 => qTagLen (S.lb ci + 1) = 1

/-- Program commitment shapes satisfy `LeafTagOK`. -/
def CommitsTagOK (S : Scheme) (m : BipMode) : VerifierProgram Bool → Prop
  | .ret _ => True
  | .fail => True
  | .grind _ _ => True
  | .read k => ∀ x, CommitsTagOK S m (k x)
  | .sample k => ∀ c, CommitsTagOK S m (k c)
  | .commit ht w k =>
      (match m with
        | .tag228 => qTagLen (8 * min (S.occ ht w) w) = 0
        | .bip224 => qTagLen (8 * min (S.occ ht w) w + 1) = 1) ∧
      CommitsTagOK S m k
  | .query _ _ k => ∀ rows, CommitsTagOK S m (k rows)

private def stepInnerT (L : Log) (v : Digest) (b : ℕ) : Option Digest :=
  (findProjectedT L 0 v).bind fun e => if e.1.size = 64 then some (Scheme.child e.1 b) else none

private theorem descendInnerT_bottom (L : Log) : ∀ (n : ℕ) (v : Digest) (q : ℕ),
    descendInnerT L (n + 1) v q = (descendInnerT L n v (q / 2)).bind fun d => stepInnerT L d (q % 2) := by
  intro n
  induction n with
  | zero => intros; simp [descendInnerT, stepInnerT]
  | succ n ih =>
    intro v q
    have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    conv_lhs => rw [descendInnerT]
    conv_rhs => rw [descendInnerT]
    rw [hdiv]
    cases findProjectedT L 0 v with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      by_cases w : e.1.size = 64 <;> simp [w, ih]

private theorem descendT_bottom (L : Log) (n : ℕ) (v : Digest) (q : ℕ) :
    descendT L (n + 2) v q = (descendT L (n + 1) v (q / 2)).bind fun d => stepInnerT L d (q % 2) := by
  have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
  rw [descendT, descendT, hdiv]
  cases findA L v with
  | none => rfl
  | some e =>
    simp only [Option.bind_some]
    by_cases w : e.1.size = 64 <;> simp [w, descendInnerT_bottom]

private theorem stepInnerT_path {L : Log} (hn : (L.map logicalAnswerBip).Nodup)
    {e : ByteArray × Digest} (he : e ∈ L) (d s : Digest) (b : ℕ)
    (hq : e.1 = pathQuery d s b) :
    stepInnerT L (trimDigest e.2) b = some (trimDigest d) := by
  have htag : qTag e.1 = 0 := by unfold qTag; rw [hq, pathQuery_size]; rfl
  have hf := findProjectedT_of_mem hn he htag
  simp only [trimForTag] at hf
  simp [stepInnerT, hf, hq]

private def pathDownT (tag : Bool) (L : Log) (n : ℕ) (top : Digest) (q : ℕ) : Option Digest :=
  if tag then descendT L n top q else descendInnerT L n (trimDigest top) q

private theorem climb_inverseT {L : Log} (hn : (L.map Prod.snd).Nodup)
    (hp : (L.map logicalAnswerBip).Nodup) (tag : Bool) :
    ∀ (n : ℕ) (d : Digest) (q : ℕ) (body : Bytes) (top : Digest) (rest : Bytes),
      (climb (n + 1) d q body).runLog L = some (some (top, rest)) →
      pathDownT tag L (n + 1) top q = some (trimDigest d) := by
  intro n
  induction n with
  | zero =>
    intro d q body top rest run
    rw [climb] at run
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
    rw [climb] at run
    split at run
    · simp [OProg.runLog] at run
    · simp only [OProg.runLog] at run
      let query := pathQuery d (dg body) (q % 2)
      change ((L.find? fun e => decide (e.1 = query)).bind fun e =>
        (climb (n + 1) e.2 (q / 2) (body.drop 32)).runLog L) = some (some (top, rest)) at run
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

private def stepInnerBip (L : Log) (bot : ℕ) (v : Digest) (b : ℕ) : Option Digest :=
  (findProjectedT L (bipTag (bot + 1)) v).bind fun e =>
    if e.1.size = bipNodeSize (bot + 1) then some (child224 e.1 b) else none

private theorem descendInnerBip_bottom (L : Log) :
    ∀ (n bot : ℕ) (v : Digest) (q : ℕ),
      descendInnerBip L bot (n + 1) v q =
        (descendInnerBip L (bot + 1) n v (q / 2)).bind fun d => stepInnerBip L bot d (q % 2) := by
  intro n
  induction n with
  | zero => intros; simp [descendInnerBip, stepInnerBip]
  | succ n ih =>
    intro bot v q
    have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    have hadd : bot + (n + 1) + 1 = (bot + 1) + n + 1 := by omega
    conv_lhs => rw [descendInnerBip]
    conv_rhs => rw [descendInnerBip]
    simp only [hdiv, hadd]
    cases findProjectedT L (bipTag (bot + 1 + n + 1)) v with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      by_cases w : e.1.size = bipNodeSize (bot + 1 + n + 1) <;> simp [w, ih]

private theorem descendBip_bottom (L : Log) (bot n : ℕ) (v : Digest) (q : ℕ) :
    descendBip L bot (n + 2) v q =
      (descendBip L (bot + 1) (n + 1) v (q / 2)).bind fun d => stepInnerBip L bot d (q % 2) := by
  have hdiv : q / 2 / 2 ^ n = q / 2 ^ (n + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
  have hadd : bot + (n + 1) + 1 = (bot + 1) + n + 1 := by omega
  rw [descendBip, descendBip]
  simp only [hdiv, hadd]
  cases findA L v with
  | none => rfl
  | some e =>
    simp only [Option.bind_some]
    by_cases w : e.1.size = bipNodeSize (bot + 1 + n + 1) <;> simp [w, descendInnerBip_bottom]

private theorem trimForTag_bipTag (k : ℕ) (d : Digest) :
    trimForTag (bipTag k) d = trimDigest224 d := by
  unfold bipTag
  split_ifs <;> rfl

private theorem stepInnerBip_path {L : Log} (hn : (L.map logicalAnswerBip).Nodup)
    (bot : ℕ) {e : ByteArray × Digest} (he : e ∈ L) (d s : Digest) (b : ℕ)
    (hq : e.1 = pathQueryBip bot d s b) :
    stepInnerBip L bot (trimDigest224 e.2) b = some (trimDigest224 d) := by
  have htag : qTag e.1 = bipTag (bot + 1) := by rw [hq, qTag_pathQueryBip]
  have hf := findProjectedT_of_mem hn he htag
  rw [trimForTag_bipTag] at hf
  simp [stepInnerBip, hf, hq, child224_pathQueryBip]

private def pathDownBip (tag : Bool) (L : Log) (bot n : ℕ) (top : Digest) (q : ℕ) : Option Digest :=
  if tag then descendBip L bot n top q else descendInnerBip L bot n (trimDigest224 top) q

private theorem climbBip_inverse {L : Log} (hn : (L.map Prod.snd).Nodup)
    (hp : (L.map logicalAnswerBip).Nodup) (tag : Bool) :
    ∀ (n bot : ℕ) (d : Digest) (q : ℕ) (body : Bytes) (top : Digest) (rest : Bytes),
      (climbBip bot (n + 1) d q body).runLog L = some (some (top, rest)) →
      pathDownBip tag L bot (n + 1) top q = some (trimDigest224 d) := by
  intro n
  induction n with
  | zero =>
    intro bot d q body top rest run
    rw [climbBip] at run
    split at run
    · simp [OProg.runLog] at run
    · simp only [OProg.runLog] at run
      let query := pathQueryBip bot d (dg body) (q % 2)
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
        · simpa [pathDownBip, descendInnerBip_bottom, descendInnerBip, stepInnerBip] using
            stepInnerBip_path hp bot he d (dg body) (q % 2) hq
        · simp [pathDownBip, descendBip, findA_of_mem hn he, hq, query, descendInnerBip,
            child224_pathQueryBip, pathQueryBip_size]
  | succ n ih =>
    intro bot d q body top rest run
    rw [climbBip] at run
    split at run
    · simp [OProg.runLog] at run
    · simp only [OProg.runLog] at run
      let query := pathQueryBip bot d (dg body) (q % 2)
      change ((L.find? fun e => decide (e.1 = query)).bind fun e =>
        (climbBip (bot + 1) (n + 1) e.2 (q / 2) (body.drop 32)).runLog L) = some (some (top, rest)) at run
      cases h : L.find? (fun e => decide (e.1 = query)) with
      | none => simp [h] at run
      | some e =>
        simp only [h, Option.bind_some] at run
        have read := ih (bot + 1) e.2 (q / 2) (body.drop 32) top rest run
        have he := List.mem_of_find?_eq_some h
        have hq : e.1 = query := by simpa using List.find?_some h
        have step := stepInnerBip_path hp bot he d (dg body) (q % 2) hq
        cases tag
        · simp only [pathDownBip, Bool.false_eq_true, ite_false] at read ⊢
          rw [descendInnerBip_bottom, read, Option.bind_some, step]
        · simp only [pathDownBip, ite_true] at read ⊢
          rw [descendBip_bottom, read, Option.bind_some, step]

private theorem padRow_append_tag (S : Scheme) (ci : CapI) (b : Bytes) (hb : b.length = S.lb ci) :
    S.padRow ci (b ++ [0]) = S.padRow ci b := by
  unfold Scheme.padRow padRowOf rowOf
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have hlen : 8 * i + 8 ≤ b.length := by
    rw [hb]; unfold Scheme.lb; omega
  have hd : ((b ++ [0]).drop (8 * i)).take 8 = (b.drop (8 * i)).take 8 := by
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  rw [hd]

theorem openOneBip_row (S : Scheme) (m : BipMode) {L : Log}
    (hc : (L.map Prod.snd).Nodup) (hp : (L.map logicalAnswerBip).Nodup) (ci : CapI)
    (htag : LeafTagOK S m ci) (p : ℕ) (body rest : Bytes) (row : List K)
    (h : (openOneBip S m ci p body).runLog L = some (some (row, rest))) :
    row = wordOfBip S m L ci (p % 2 ^ ci.ht) := by
  cases m with
  | tag228 =>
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
        cases hcl : (climb (ci.ht - ci.lv) e.2 (p % 2 ^ ci.ht) (body.drop (S.lb ci))).runLog L with
        | none => rw [hcl] at h; exact absurd h (by simp)
        | some r =>
          rw [hcl, Option.bind_some] at h
          rcases r with _ | ⟨top, rest'⟩
          · exact absurd h (by simp [OProg.runLog])
          · simp only [OProg.runLog] at h
            by_cases hcap : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top
            · rw [ite_eq_left hcap, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              unfold wordOfBip leafBytesBip
              rw [Nat.mod_mod, hcap, Option.bind_some]
              cases dep : ci.ht - ci.lv with
              | zero =>
                rw [dep, climb, OProg.runLog, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at hcl
                rw [descendT, Option.bind_some, ite_eq_left rfl, ← hcl.1,
                  findA_of_mem hc he, Option.map_some, Option.getD_some, heq, qb_toQ]
              | succ n =>
                rw [dep] at hcl
                have down := climb_inverseT hc hp true _ _ _ _ _ _ hcl
                simp only [pathDownT, ite_true] at down
                have hfp := findProjectedT_of_mem hp he hqtag
                simp only [trimForTag] at hfp
                rw [down, Option.bind_some, ite_eq_right (Nat.succ_ne_zero n), hfp,
                  Option.map_some, Option.getD_some, heq, qb_toQ]
            · rw [ite_eq_right hcap] at h; exact absurd h (by simp)
  | bip224 =>
    rw [openOneBip] at h
    by_cases hl : body.length < S.lb ci
    · rw [ite_eq_left hl] at h; exact absurd h (by simp [OProg.runLog])
    · rw [ite_eq_right hl, OProg.runLog] at h
      cases hf : L.find? (fun e => decide (e.1 = toQ (body.take (S.lb ci) ++ [0]))) with
      | none => rw [hf] at h; exact absurd h (by simp)
      | some e =>
        rw [hf, Option.bind_some, OProgFacts.runLog_bind] at h
        have he : e ∈ L := List.mem_of_find?_eq_some hf
        have heq : e.1 = toQ (body.take (S.lb ci) ++ [0]) := by simpa using List.find?_some hf
        have htl : (body.take (S.lb ci)).length = S.lb ci := by
          rw [List.length_take]; exact Nat.min_eq_left (by omega)
        have hqtag : qTag e.1 = 1 := by
          unfold qTag
          rw [heq, size_toQ, List.length_append, htl, List.length_singleton]
          exact htag
        cases hcl : (climbBip 0 (ci.ht - ci.lv) e.2 (p % 2 ^ ci.ht) (body.drop (S.lb ci))).runLog L with
        | none => rw [hcl] at h; exact absurd h (by simp)
        | some r =>
          rw [hcl, Option.bind_some] at h
          rcases r with _ | ⟨top, rest'⟩
          · exact absurd h (by simp [OProg.runLog])
          · simp only [OProg.runLog] at h
            by_cases hcap : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top
            · rw [ite_eq_left hcap, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              unfold wordOfBip leafBytesBip
              dsimp only
              rw [Nat.mod_mod, hcap, Option.bind_some]
              cases dep : ci.ht - ci.lv with
              | zero =>
                rw [dep, climbBip, OProg.runLog, Option.some.injEq, Option.some.injEq, Prod.mk.injEq] at hcl
                rw [descendBip, Option.bind_some, ite_eq_left rfl, ← hcl.1,
                  findA_of_mem hc he, Option.map_some, Option.getD_some, heq, qb_toQ,
                  padRow_append_tag S ci _ htl]
              | succ n =>
                rw [dep] at hcl
                have down := climbBip_inverse hc hp true n 0 e.2 (p % 2 ^ ci.ht) (body.drop (S.lb ci)) top rest' hcl
                simp only [pathDownBip, ite_true] at down
                have hfp := findProjectedT_of_mem hp he hqtag
                simp only [trimForTag] at hfp
                rw [down, Option.bind_some, ite_eq_right (Nat.succ_ne_zero n), hfp,
                  Option.map_some, Option.getD_some, heq, qb_toQ, padRow_append_tag S ci _ htl]
            · rw [ite_eq_right hcap] at h; exact absurd h (by simp)

theorem openAllBip_rows (S : Scheme) (m : BipMode) {L : Log}
    (hc : (L.map Prod.snd).Nodup) (hp : (L.map logicalAnswerBip).Nodup) (ci : CapI)
    (htag : LeafTagOK S m ci) : ∀ (ps : List ℕ) (body rest : Bytes) (rows : List (List K)),
    (openAllBip S m ci ps body).runLog L = some (some (rows, rest)) →
    rows = ps.map fun p => wordOfBip S m L ci (p % 2 ^ ci.ht) := by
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
            obtain ⟨rfl, -⟩ := h
            rw [List.map_cons, openOneBip_row S m hc hp ci htag p body rest₁ row h1, ih rest₁ rest₂ rs h2]

/-! ## Bipartite transcript forest (`IsNodeBip`, `SeedQBip`, `ChildQBip`) -/

section Forest

variable (S : Scheme) (modeX : S.Stmt → BipMode)

/-- Statement is a valid header of some proof. -/
def ValidStmt (x : S.Stmt) : Prop := ∃ π body, S.hdr π = some (x, body)

/-- Nodes of a log under `wordOfBip` (seed requires `ValidStmt x`). -/
inductive IsNodeBip (L : Log) : ℕ → S.NI → Prop
  | seed {r j : ℕ} {a₀ st : Digest} (x : S.Stmt) : ValidStmt S x → r < j →
      L[r]? = some (toQ S.q0, a₀) → L[j]? = some (S.seedQ a₀ x, st) →
      32 + (S.enc x).length ≤ queryCap → IsNodeBip L j (S.seedNI x)
  | child {i j : ℕ} {I : S.NI} {qi : ByteArray} {ai a : Digest} {msg : Bytes}
      {k : E → VerifierProgram Bool} {hs hb : List Ev} {caps : List CapI} :
      IsNodeBip L i I → i < j → L[i]? = some (qi, ai) →
      L[j]? = some (toQ (ai.toList ++ msg), a) → 32 + msg.length ≤ queryCap →
      (S.atS I.x).Steps (wordOfBip S (modeX I.x) L) (I.st, msg) (⟨.sample k, hs, hb, caps⟩, []) →
      IsNodeBip L j (S.childNI I.x k hs hb caps a)

/-- Seed query of a valid header statement. -/
def SeedQBip (L : Log) (q : ByteArray) (x : S.Stmt) : Prop :=
  ValidStmt S x ∧ ∃ (r : ℕ) (a₀ : Digest),
    L[r]? = some (toQ S.q0, a₀) ∧ q = S.seedQ a₀ x ∧ 32 + (S.enc x).length ≤ queryCap

/-- Child query of an old node under `wordOfBip`. -/
def ChildQBip (L : Log) (q : ByteArray) (i : ℕ) (I : S.NI) (msg : Bytes)
    (k : E → VerifierProgram Bool) (hs hb : List Ev) (caps : List CapI) : Prop :=
  IsNodeBip S modeX L i I ∧
    (∃ (qi : ByteArray) (ai : Digest), L[i]? = some (qi, ai) ∧ q = toQ (ai.toList ++ msg)) ∧
    32 + msg.length ≤ queryCap ∧
    (S.atS I.x).Steps (wordOfBip S (modeX I.x) L) (I.st, msg) (⟨.sample k, hs, hb, caps⟩, [])

/-- Disjointness between Fiat-Shamir queries (`qTag = 3`) and Merkle queries (`qTag ∈ {0, 1, 2}`). -/
def NoMerkleFS : Prop :=
  ∀ L q, qTag q ≠ 3 →
    (¬ ∃ x, SeedQBip S L q x) ∧
    (¬ ∃ i I₀ msg k hs hb caps, ChildQBip S modeX L q i I₀ msg k hs hb caps)

/-- Every valid header's program commits only at leaf lengths matching its Merkle tag. -/
def LeafShapesOK : Prop :=
  ∀ x, ValidStmt S x → CommitsTagOK S (modeX x) (S.P x)

theorem isNodeBip_size {L : Log} {j : ℕ} {I : S.NI} (h : IsNodeBip S modeX L j I) :
    ∃ e, L[j]? = some e ∧ 32 ≤ e.1.size := by
  cases h with
  | seed x _ _ _ hq _ => exact ⟨_, hq, by rw [S.seedQ_size]; omega⟩
  | child _ _ _ hq _ _ => exact ⟨_, hq, by simp⟩

theorem isNodeBip_validStmt {L : Log} {j : ℕ} {I : S.NI} (h : IsNodeBip S modeX L j I) :
    ValidStmt S I.x := by
  induction h with
  | seed x hv _ _ _ _ => exact hv
  | child _ _ _ _ _ _ ih => exact ih

theorem isNodeBip_unique {L : Log} (hb : ¬ BadBip L) {j : ℕ} {I I' : S.NI} :
    IsNodeBip S modeX L j I → IsNodeBip S modeX L j I' → I = I' := by
  intro h
  induction h generalizing I' with
  | seed x hv hr h0 hq hcap =>
    intro h'
    cases h' with
    | seed x' hv' hr' h0' hq' hcap' =>
      have hrr := idx_eq_of_fst (nodup_fst_of_not_badBip hb) h0 h0' rfl
      subst hrr
      rw [h0] at h0'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h0'
      subst h0'
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      rw [S.enc_inj (toQ_append_inj hq'.1).2]
    | child hI' hij' hi' hq' hcap' hs' =>
      exfalso
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have ha := (toQ_append_inj hq'.1).1
      have hri := idx_eq_of_snd (nodup_snd_of_not_badBip hb) h0 hi' ha
      subst hri
      obtain ⟨e, he, hsz⟩ := isNodeBip_size S modeX hI'
      rw [h0] at he; simp only [Option.some.injEq] at he; subst he
      simp only [size_toQ] at hsz
      have := S.q0_short; omega
  | child hI hij hi hq hcap hs ih =>
    intro h'
    cases h' with
    | seed x' hv' hr' h0' hq' hcap' =>
      exfalso
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      have ha := (toQ_append_inj hq'.1).1
      have hri := idx_eq_of_snd (nodup_snd_of_not_badBip hb) hi h0' ha
      subst hri
      obtain ⟨e, he, hsz⟩ := isNodeBip_size S modeX hI
      rw [h0'] at he; simp only [Option.some.injEq] at he; subst he
      simp only [size_toQ] at hsz
      have := S.q0_short; omega
    | child hI' hij' hi' hq' hcap' hs' =>
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      obtain ⟨ha, hm⟩ := toQ_append_inj hq'.1
      have hii := idx_eq_of_snd (nodup_snd_of_not_badBip hb) hi hi' ha
      subst hii
      have hII := ih hI'
      subst hII hm
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := (S.atS _).steps_sample_unique hs hs'
      rw [hq'.2]

private theorem isNodeBip_append_aux {L L₂ : Log} {j : ℕ} {I : S.NI}
    (hW : ∀ (m : BipMode) (a : Digest) (msg : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ msg) → 32 + msg.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v msg) → wordOfBip S m L ci = wordOfBip S m (L ++ L₂) ci) :
    IsNodeBip S modeX (L ++ L₂) j I → j < L.length → IsNodeBip S modeX L j I := by
  intro h
  induction h with
  | seed x hv hr h0 hq hcap =>
    intro hj
    rw [List.getElem?_append_left (by omega)] at h0
    rw [List.getElem?_append_left hj] at hq
    exact IsNodeBip.seed x hv hr h0 hq hcap
  | child hI hij hi hq hcap hs ih =>
    intro hj
    have hi' := hi
    rw [List.getElem?_append_left (by omega)] at hi'
    rw [List.getElem?_append_left hj] at hq
    refine IsNodeBip.child (ih (by omega)) hij hi' hq hcap ?_
    exact (S.atS _).steps_congrW' (fun ci hci =>
      (hW _ _ _ _ (List.mem_of_getElem? hq) rfl hcap ci hci).symm) hs

private theorem isNodeBip_append_aux' {L L₂ : Log} {j : ℕ} {I : S.NI}
    (hW : ∀ (m : BipMode) (a : Digest) (msg : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ msg) → 32 + msg.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v msg) → wordOfBip S m L ci = wordOfBip S m (L ++ L₂) ci) :
    IsNodeBip S modeX L j I → IsNodeBip S modeX (L ++ L₂) j I := by
  intro h
  induction h with
  | @seed r j a₀ st x hv hr h0 hq hcap =>
    have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
    exact IsNodeBip.seed x hv hr
      (by rw [List.getElem?_append_left (by omega)]; exact h0)
      (by rw [List.getElem?_append_left hj]; exact hq) hcap
  | @child i j I qi ai a msg k hs' hb' caps hI hij hi hq hcap hs ih =>
    have hj : j < L.length := (List.getElem?_eq_some_iff.mp hq).1
    exact IsNodeBip.child ih hij
      (by rw [List.getElem?_append_left (by omega)]; exact hi)
      (by rw [List.getElem?_append_left hj]; exact hq) hcap
      ((S.atS _).steps_congrW' (fun ci hci =>
        hW _ _ _ _ (List.mem_of_getElem? hq) rfl hcap ci hci) hs)

theorem isNodeBip_append {L L₂ : Log} (hb : ¬ BadBip (L ++ L₂)) {j : ℕ} (hj : j < L.length) (I : S.NI) :
    IsNodeBip S modeX (L ++ L₂) j I ↔ IsNodeBip S modeX L j I := by
  have hW : ∀ (m : BipMode) (a : Digest) (msg : Bytes) (e : ByteArray × Digest), e ∈ L →
      e.1 = toQ (a.toList ++ msg) → 32 + msg.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v msg) → wordOfBip S m L ci = wordOfBip S m (L ++ L₂) ci := by
    intro m a msg e he heq hcap ci hci
    refine (wordOfBip_append S m hb ci fun v hv => ⟨e, he, ?_⟩).symm
    rw [heq]; exact inWins_of_inMsg hcap (hci v hv)
  exact ⟨fun h => isNodeBip_append_aux S modeX hW h hj, isNodeBip_append_aux' S modeX hW⟩

theorem isNodeBip_new {L : Log} {q : ByteArray} {a : Digest} (hb : ¬ BadBip (L ++ [(q, a)])) (I : S.NI) :
    IsNodeBip S modeX (L ++ [(q, a)]) L.length I ↔
      (∃ x, SeedQBip S L q x ∧ I = S.seedNI x) ∨
      (∃ i I₀ msg k hs hb' caps, ChildQBip S modeX L q i I₀ msg k hs hb' caps ∧
        I = S.childNI I₀.x k hs hb' caps a) := by
  have hself : ¬ InWins a q := by
    have := not_inWins_of_not_badBip hb (i := L.length) (j := L.length) le_rfl
      List.getElem?_concat_length List.getElem?_concat_length
    simpa using this
  have hW : ∀ (m : BipMode) (msg : Bytes), (∃ ai : Digest, q = toQ (ai.toList ++ msg)) →
      32 + msg.length ≤ queryCap →
      ∀ ci, (∀ v ∈ ci.cap, InMsg v msg) → wordOfBip S m L ci = wordOfBip S m (L ++ [(q, a)]) ci := by
    rintro m msg ⟨ai, rfl⟩ hcap ci hci
    refine (wordOfBip_append' S m (noChild_appendBip hb) ci fun v hv e' he' heq => ?_).symm
    simp only [List.mem_singleton] at he'; subst he'; simp only at heq
    apply hself; rw [heq]; exact inWins_of_inMsg hcap (hci v hv)
  constructor
  · intro h
    cases h with
    | seed x hv hr h0 hq hcap =>
      left
      rw [List.getElem?_append_left hr] at h0
      rw [List.getElem?_concat_length] at hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      exact ⟨x, ⟨hv, _, _, h0, hq.1, hcap⟩, rfl⟩
    | child hI hij hi hq hcap hs =>
      right
      rw [List.getElem?_concat_length] at hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨hq1, rfl⟩ := hq
      have hi' := hi; rw [List.getElem?_append_left hij] at hi'
      refine ⟨_, _, _, _, _, _, _, ⟨(isNodeBip_append S modeX hb hij _).mp hI, ⟨_, _, hi', hq1⟩, hcap,
        (S.atS _).steps_congrW' (fun ci hci => (hW _ _ ⟨_, hq1⟩ hcap ci hci).symm) hs⟩, rfl⟩
  · rintro (⟨x, ⟨hv, r, a₀, h0, rfl, hcap⟩, rfl⟩ | ⟨i, I₀, msg, k, hs, hb', caps,
      ⟨hI, ⟨qi, ai, hi, rfl⟩, hcap, hst⟩, rfl⟩)
    · have hr : r < L.length := (List.getElem?_eq_some_iff.mp h0).1
      exact IsNodeBip.seed x hv hr (by rw [List.getElem?_append_left hr]; exact h0)
        List.getElem?_concat_length hcap
    · have hi' : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
      exact IsNodeBip.child ((isNodeBip_append S modeX hb hi' _).mpr hI) hi'
        (by rw [List.getElem?_append_left hi']; exact hi) List.getElem?_concat_length hcap
        ((S.atS _).steps_congrW' (fun ci hci => hW _ _ ⟨_, rfl⟩ hcap ci hci) hst)

theorem nodeBip_inv {L : Log} {j : ℕ} {I : S.NI} (h : IsNodeBip S modeX L j I) :
    Inv (S.P I.x) I.st := by
  induction h with
  | seed _ _ _ _ _ _ => exact ⟨VerifierProgram.Reachable.nil, after_nil _⟩
  | child _ _ _ _ _ hs ih =>
    obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfBip S _ L) ih _ hs
    refine ⟨VerifierProgram.Reachable.sample _ hr ha, ?_⟩
    simpa [VerifierProgram.after, Scheme.childNI] using after_snoc ha (Ev.sample (S.chal _))

end Forest

/-! ## Quadratic-compensated potential (`μBip`, `muBip_step`, `final_law_bip`, `kstate_of_kcert_bip`) -/

section Potential

variable {S : Scheme} {R : Digest → Wit → Prop} (modeX : S.Stmt → BipMode)

open Classical in
noncomputable def termBip (K : KCert S R) (L : Log) (j : ℕ) : ℝ≥0 :=
  if h : ∃ I, IsNodeBip S modeX L j I then contrib K L j h.choose else 0

noncomputable def sumTBip (K : KCert S R) (L : Log) : ℝ≥0 :=
  ∑ j ∈ Finset.range L.length, termBip modeX K L j

open Classical in
/-- Quadratic-compensated potential restoring full `2047/2048` interactive slack. -/
noncomputable def μBip (K : KCert S R) (L : Log) : ℝ≥0 :=
  if BadBip L then 1 else sumTBip modeX K L + P2 (m0 L) (m1 L)

/-- Per-query drift ceiling of the bipartite quadratic-compensated compiler. -/
noncomputable def εFSBip (K : KCert S R) : ℝ≥0 :=
  max (K.ε + K.εB + (fullBadCount : ℝ≥0) / 2 ^ 256) (1537 * (2 : ℝ≥0)⁻¹ ^ 139)

theorem termBip_of_node (K : KCert S R) {L : Log} {j : ℕ} {I : S.NI} (hb : ¬ BadBip L)
    (h : IsNodeBip S modeX L j I) : termBip modeX K L j = contrib K L j I := by
  unfold termBip
  rw [dite_eq_left ⟨I, h⟩, isNodeBip_unique S modeX hb (Exists.choose_spec ⟨I, h⟩) h]

theorem termBip_of_not_node (K : KCert S R) {L : Log} {j : ℕ} (h : ¬ ∃ I, IsNodeBip S modeX L j I) :
    termBip modeX K L j = 0 := by
  unfold termBip; rw [dite_eq_right h]

open Classical in
noncomputable def tdropBip (K : KCert S R) (L : Log) (q : ByteArray) (j : ℕ) : ℝ≥0 :=
  if ∃ I, IsNodeBip S modeX L j I ∧ S.Cont I ∧ ∃ e, L[j]? = some e ∧ toQ e.2.toList = q then
    termBip modeX K L j
  else 0

theorem tdropBip_le (K : KCert S R) (L : Log) (q : ByteArray) (j : ℕ) :
    tdropBip modeX K L q j ≤ termBip modeX K L j := by
  unfold tdropBip; split_ifs <;> simp

theorem termBip_old (K : KCert S R) {L : Log} {q : ByteArray} {a : Digest}
    (hb : ¬ BadBip (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) {j : ℕ} (hj : j < L.length) :
    termBip modeX K (L ++ [(q, a)]) j + tdropBip modeX K L q j = termBip modeX K L j := by
  classical
  have hbL := not_badBip_of_append hb
  by_cases hn : ∃ I, IsNodeBip S modeX L j I
  · obtain ⟨I, hI⟩ := hn
    have hI' := (isNodeBip_append S modeX hb hj I).mpr hI
    obtain ⟨e, he⟩ : ∃ e, L[j]? = some e := ⟨L[j], List.getElem?_eq_getElem hj⟩
    have hget : (L ++ [(q, a)])[j]? = some e := by rw [List.getElem?_append_left hj]; exact he
    have hmem : toQ e.2.toList ∈ (L ++ [(q, a)]).map Prod.fst ↔
        toQ e.2.toList ∈ L.map Prod.fst ∨ toQ e.2.toList = q := by simp
    rw [termBip_of_node modeX K hb hI', termBip_of_node modeX K hbL hI]
    unfold tdropBip contrib
    simp only [hget, he, Option.some.injEq, exists_eq_left', hmem]
    by_cases hc : S.Cont I
    · by_cases heq : toQ e.2.toList = q
      · have hnm : toQ e.2.toList ∉ L.map Prod.fst := heq ▸ hq
        have hex : ∃ I', IsNodeBip S modeX L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q := ⟨I, hI, hc, heq⟩
        rw [ite_eq_left hex, termBip_of_node modeX K hbL hI]
        unfold contrib; simp only [he, Option.some.injEq, exists_eq_left']; simp [hc, heq]
      · have hex : ¬ ∃ I', IsNodeBip S modeX L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q :=
          fun ⟨_, _, _, h⟩ => heq h
        rw [ite_eq_right hex]; simp [hc, heq]
    · have hex : ¬ ∃ I', IsNodeBip S modeX L j I' ∧ S.Cont I' ∧ toQ e.2.toList = q := by
        rintro ⟨I', hI'', hc', -⟩
        rw [isNodeBip_unique S modeX hbL hI'' hI] at hc'
        exact hc hc'
      rw [ite_eq_right hex]; simp [hc]
  · have hn' : ¬ ∃ I, IsNodeBip S modeX (L ++ [(q, a)]) j I :=
      fun ⟨I, hI⟩ => hn ⟨I, (isNodeBip_append S modeX hb hj I).mp hI⟩
    rw [termBip_of_not_node modeX K hn', termBip_of_not_node modeX K hn]
    unfold tdropBip
    rw [ite_eq_right (fun ⟨I, hI, _⟩ => hn ⟨I, hI⟩)]; simp

theorem muBip_empty (K : KCert S R) : μBip modeX K [] = 0 := by
  unfold μBip; rw [ite_eq_right not_badBip_nil]; simp [sumTBip]

theorem muBip_lt_one {K : KCert S R} {L : Log} (h : μBip modeX K L < 1) :
    ¬ BadBip L ∧ sumTBip modeX K L < 1 := by
  unfold μBip at h
  by_cases hb : BadBip L
  · rw [ite_eq_left hb] at h; exact absurd h (lt_irrefl _)
  · rw [ite_eq_right hb] at h
    exact ⟨hb, lt_of_le_of_lt le_self_add h⟩

theorem sumTBip_good (K : KCert S R) {L : Log} {q : ByteArray} {a : Digest}
    (hb : ¬ BadBip (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) :
    sumTBip modeX K (L ++ [(q, a)]) + ∑ j ∈ Finset.range L.length, tdropBip modeX K L q j =
      sumTBip modeX K L + termBip modeX K (L ++ [(q, a)]) L.length := by
  unfold sumTBip
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj => termBip_old modeX K hb hq (Finset.mem_range.mp hj)

private theorem arith_tag0 :
    ((fullBadCount + 3 * 2 ^ 124 : ℕ) : ℝ) ≤ 1537 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
  unfold fullBadCount; norm_num

private theorem arith_tag12 :
    (fullBadCount : ℝ) + (2 : ℝ) ^ 30 * (3 * (logCap : ℝ) - 2) ≤
      1537 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
  unfold fullBadCount logCap; norm_num

/-- **The bipartite quadratic-compensated `step` law.** -/
theorem muBip_step (K : KCert S R) (hNoFS : NoMerkleFS S modeX) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (hμ : μBip modeX K L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, μBip modeX K (L ++ [(q, a)]) ≤ (μBip modeX K L + εFSBip K) * 2 ^ 256 := by
  classical
  obtain ⟨hbL, -⟩ := muBip_lt_one modeX hμ
  have hμL : μBip modeX K L = sumTBip modeX K L + P2 (m0 L) (m1 L) := by
    unfold μBip; rw [ite_eq_right hbL]
  rw [hμL]
  set D := ∑ j ∈ Finset.range L.length, tdropBip modeX K L q j with hDdef
  have hD : D ≤ sumTBip modeX K L := Finset.sum_le_sum fun j _ => tdropBip_le modeX K L q j
  set X := sumTBip modeX K L - D with hX
  have hXD : X + D = sumTBip modeX K L := tsub_add_cancel_of_le hD
  have hXle : X ≤ sumTBip modeX K L := by rw [← hXD]; exact le_self_add
  have hgood : ∀ a, ¬ BadBip (L ++ [(q, a)]) →
      sumTBip modeX K (L ++ [(q, a)]) = X + termBip modeX K (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumTBip_good modeX K ha hq
    rw [← hXD, add_right_comm] at h1
    exact add_right_cancel h1
  have hcard : ∀ (P : Digest → Prop),
      (∑ a : Digest, (if P a then (1 : ℝ≥0) else 0)) = ((satisfying P).card : ℝ≥0) := by
    intro P
    rw [Finset.sum_boole]
    congr 1
  -- Case split on `qTag q ∈ {0, 1, 2, 3}`
  rcases htv : qTag q with ⟨v, hv⟩
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
  · -- Case `qTag q = 0` (`P17` 228-bit Merkle): `newF = 0`, `P2` unchanged, `card ≤ fullBadCount + 3 * 2^124`.
    have ht0 : qTag q = 0 := htv
    have hne3 : qTag q ≠ 3 := by rw [ht0]; decide
    obtain ⟨hns, hnc⟩ := hNoFS L q hne3
    have hnew0 : ∀ a, ¬ BadBip (L ++ [(q, a)]) → termBip modeX K (L ++ [(q, a)]) L.length = 0 := by
      intro a ha
      apply termBip_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeBip_new S modeX ha I).mp hI with ⟨x, hx, -⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, -⟩
      · exact hns ⟨x, hx⟩
      · exact hnc ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
    have hm0 : ∀ a, m0 (L ++ [(q, a)]) = m0 L := fun a => by rw [m0_snoc, ht0]; simp
    have hm1 : ∀ a, m1 (L ++ [(q, a)]) = m1 L := fun a => by rw [m1_snoc, ht0]; simp
    have hpt : ∀ a, μBip modeX K (L ++ [(q, a)]) ≤
        (if BadBip (L ++ [(q, a)]) then 1 else 0) + (sumTBip modeX K L + P2 (m0 L) (m1 L)) := by
      intro a; unfold μBip; rw [hm0 a, hm1 a]
      split_ifs with ha
      · exact le_add_of_le_of_nonneg le_rfl zero_le
      · rw [zero_add, hgood a ha, hnew0 a ha, add_zero]
        exact add_le_add hXle le_rfl
    have hbad := card_badBip_tag0 hbL hq hl ht0
    have hsum : ∑ a : Digest, μBip modeX K (L ++ [(q, a)]) ≤
        ((fullBadCount + 3 * 2 ^ 124 : ℕ) : ℝ≥0) + (sumTBip modeX K L + P2 (m0 L) (m1 L)) * 2 ^ 256 := by
      calc ∑ a : Digest, μBip modeX K (L ++ [(q, a)])
          ≤ ∑ a : Digest, ((if BadBip (L ++ [(q, a)]) then 1 else 0) +
              (sumTBip modeX K L + P2 (m0 L) (m1 L))) := Finset.sum_le_sum fun a _ => hpt a
        _ = ((satisfying fun a : Digest => BadBip (L ++ [(q, a)])).card : ℝ≥0) +
              (sumTBip modeX K L + P2 (m0 L) (m1 L)) * 2 ^ 256 := by
            rw [Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ, fintype_card_digest,
              nsmul_eq_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ _ := add_le_add (by exact_mod_cast hbad) le_rfl
    refine hsum.trans ?_
    rw [add_mul (sumTBip modeX K L + P2 (m0 L) (m1 L)), add_mul (sumTBip modeX K L),
      add_comm _ (εFSBip K * 2 ^ 256)]
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
    rw [← NNReal.coe_le_coe]
    have h0 := arith_tag0
    push_cast at h0 ⊢
    exact h0
  · -- Case `qTag q = 1` (`P17B` even 224-bit): `newF = 0`, `m0 ↦ m0 + 1`, exact `P2` cancellation.
    have ht1 : qTag q = 1 := htv
    have hne3 : qTag q ≠ 3 := by rw [ht1]; decide
    obtain ⟨hns, hnc⟩ := hNoFS L q hne3
    have hnew0 : ∀ a, ¬ BadBip (L ++ [(q, a)]) → termBip modeX K (L ++ [(q, a)]) L.length = 0 := by
      intro a ha
      apply termBip_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeBip_new S modeX ha I).mp hI with ⟨x, hx, -⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, -⟩
      · exact hns ⟨x, hx⟩
      · exact hnc ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
    have hm0 : ∀ a, m0 (L ++ [(q, a)]) = m0 L + 1 := fun a => by rw [m0_snoc, ht1]; simp
    have hm1 : ∀ a, m1 (L ++ [(q, a)]) = m1 L := fun a => by rw [m1_snoc, ht1]; simp
    have hpt : ∀ a, μBip modeX K (L ++ [(q, a)]) ≤
        (if BadBip (L ++ [(q, a)]) then 1 else 0) + (sumTBip modeX K L + P2 (m0 L + 1) (m1 L)) := by
      intro a; unfold μBip; rw [hm0 a, hm1 a]
      split_ifs with ha
      · exact le_add_of_le_of_nonneg le_rfl zero_le
      · rw [zero_add, hgood a ha, hnew0 a ha, add_zero]
        exact add_le_add hXle le_rfl
    have hbad := card_badBip_tag1 hbL hq hl ht1
    have hsum : ∑ a : Digest, μBip modeX K (L ++ [(q, a)]) ≤
        ((fullBadCount + (m0 L + 2 * m1 L) * 2 ^ 32 : ℕ) : ℝ≥0) +
          (sumTBip modeX K L + P2 (m0 L + 1) (m1 L)) * 2 ^ 256 := by
      calc ∑ a : Digest, μBip modeX K (L ++ [(q, a)])
          ≤ ∑ a : Digest, ((if BadBip (L ++ [(q, a)]) then 1 else 0) +
              (sumTBip modeX K L + P2 (m0 L + 1) (m1 L))) := Finset.sum_le_sum fun a _ => hpt a
        _ = ((satisfying fun a : Digest => BadBip (L ++ [(q, a)])).card : ℝ≥0) +
              (sumTBip modeX K L + P2 (m0 L + 1) (m1 L)) * 2 ^ 256 := by
            rw [Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ, fintype_card_digest,
              nsmul_eq_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ _ := add_le_add (by exact_mod_cast hbad) le_rfl
    refine hsum.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_right _ _)) zero_le)
    rw [← NNReal.coe_le_coe]
    have hstep := P2_step_left_real (lt_of_le_of_lt (m0_add_m1_le L) hl)
    have ha := arith_tag12
    push_cast
    have h32 : (4294967296 : ℝ) = (2 : ℝ) ^ 32 := by norm_num
    rw [h32]
    calc (fullBadCount : ℝ) + ((m0 L : ℝ) + 2 * (m1 L : ℝ)) * (2 : ℝ) ^ 32 +
            ((sumTBip modeX K L : ℝ) + (P2 (m0 L + 1) (m1 L) : ℝ)) * (2 : ℝ) ^ 256
        = (sumTBip modeX K L : ℝ) * (2 : ℝ) ^ 256 + (fullBadCount : ℝ) +
            (((m0 L : ℝ) + 2 * (m1 L : ℝ)) * (2 : ℝ) ^ 32 + (2 : ℝ) ^ 256 * (P2 (m0 L + 1) (m1 L) : ℝ)) := by ring
      _ = (sumTBip modeX K L : ℝ) * (2 : ℝ) ^ 256 + (2 : ℝ) ^ 256 * (P2 (m0 L) (m1 L) : ℝ) +
            ((fullBadCount : ℝ) + (2 : ℝ) ^ 30 * (3 * (logCap : ℝ) - 2)) := by rw [hstep]; ring
      _ ≤ (sumTBip modeX K L : ℝ) * (2 : ℝ) ^ 256 + (2 : ℝ) ^ 256 * (P2 (m0 L) (m1 L) : ℝ) +
            1537 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := add_le_add le_rfl ha
      _ = ((sumTBip modeX K L : ℝ) + (P2 (m0 L) (m1 L) : ℝ) + 1537 * (2 : ℝ)⁻¹ ^ 139) * (2 : ℝ) ^ 256 := by ring
  · -- Case `qTag q = 2` (`P17B` odd 224-bit): symmetric `m1 ↦ m1 + 1`, exact `P2` cancellation.
    have ht2 : qTag q = 2 := htv
    have hne3 : qTag q ≠ 3 := by rw [ht2]; decide
    obtain ⟨hns, hnc⟩ := hNoFS L q hne3
    have hnew0 : ∀ a, ¬ BadBip (L ++ [(q, a)]) → termBip modeX K (L ++ [(q, a)]) L.length = 0 := by
      intro a ha
      apply termBip_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeBip_new S modeX ha I).mp hI with ⟨x, hx, -⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, -⟩
      · exact hns ⟨x, hx⟩
      · exact hnc ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
    have hm0 : ∀ a, m0 (L ++ [(q, a)]) = m0 L := fun a => by rw [m0_snoc, ht2]; simp
    have hm1 : ∀ a, m1 (L ++ [(q, a)]) = m1 L + 1 := fun a => by rw [m1_snoc, ht2]; simp
    have hpt : ∀ a, μBip modeX K (L ++ [(q, a)]) ≤
        (if BadBip (L ++ [(q, a)]) then 1 else 0) + (sumTBip modeX K L + P2 (m0 L) (m1 L + 1)) := by
      intro a; unfold μBip; rw [hm0 a, hm1 a]
      split_ifs with ha
      · exact le_add_of_le_of_nonneg le_rfl zero_le
      · rw [zero_add, hgood a ha, hnew0 a ha, add_zero]
        exact add_le_add hXle le_rfl
    have hbad := card_badBip_tag2 hbL hq hl ht2
    have hsum : ∑ a : Digest, μBip modeX K (L ++ [(q, a)]) ≤
        ((fullBadCount + (m1 L + 2 * m0 L) * 2 ^ 32 : ℕ) : ℝ≥0) +
          (sumTBip modeX K L + P2 (m0 L) (m1 L + 1)) * 2 ^ 256 := by
      calc ∑ a : Digest, μBip modeX K (L ++ [(q, a)])
          ≤ ∑ a : Digest, ((if BadBip (L ++ [(q, a)]) then 1 else 0) +
              (sumTBip modeX K L + P2 (m0 L) (m1 L + 1))) := Finset.sum_le_sum fun a _ => hpt a
        _ = ((satisfying fun a : Digest => BadBip (L ++ [(q, a)])).card : ℝ≥0) +
              (sumTBip modeX K L + P2 (m0 L) (m1 L + 1)) * 2 ^ 256 := by
            rw [Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ, fintype_card_digest,
              nsmul_eq_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ _ := add_le_add (by exact_mod_cast hbad) le_rfl
    refine hsum.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_right _ _)) zero_le)
    rw [← NNReal.coe_le_coe]
    have hstep := P2_step_right_real (lt_of_le_of_lt (m0_add_m1_le L) hl)
    have ha := arith_tag12
    push_cast
    have h32 : (4294967296 : ℝ) = (2 : ℝ) ^ 32 := by norm_num
    rw [h32]
    calc (fullBadCount : ℝ) + ((m1 L : ℝ) + 2 * (m0 L : ℝ)) * (2 : ℝ) ^ 32 +
            ((sumTBip modeX K L : ℝ) + (P2 (m0 L) (m1 L + 1) : ℝ)) * (2 : ℝ) ^ 256
        = (sumTBip modeX K L : ℝ) * (2 : ℝ) ^ 256 + (fullBadCount : ℝ) +
            (((m1 L : ℝ) + 2 * (m0 L : ℝ)) * (2 : ℝ) ^ 32 + (2 : ℝ) ^ 256 * (P2 (m0 L) (m1 L + 1) : ℝ)) := by ring
      _ = (sumTBip modeX K L : ℝ) * (2 : ℝ) ^ 256 + (2 : ℝ) ^ 256 * (P2 (m0 L) (m1 L) : ℝ) +
            ((fullBadCount : ℝ) + (2 : ℝ) ^ 30 * (3 * (logCap : ℝ) - 2)) := by rw [hstep]; ring
      _ ≤ (sumTBip modeX K L : ℝ) * (2 : ℝ) ^ 256 + (2 : ℝ) ^ 256 * (P2 (m0 L) (m1 L) : ℝ) +
            1537 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := add_le_add le_rfl ha
      _ = ((sumTBip modeX K L : ℝ) + (P2 (m0 L) (m1 L) : ℝ) + 1537 * (2 : ℝ)⁻¹ ^ 139) * (2 : ℝ) ^ 256 := by ring
  · -- Case `qTag q = 3` (Fiat-Shamir): `P2` unchanged, `card ≤ fullBadCount`, full `2047/2048` slack!
    have ht3 : qTag q = 3 := htv
    have hm0 : ∀ a, m0 (L ++ [(q, a)]) = m0 L := fun a => by rw [m0_snoc, ht3]; simp
    have hm1 : ∀ a, m1 (L ++ [(q, a)]) = m1 L := fun a => by rw [m1_snoc, ht3]; simp
    suffices hsuff : ∀ newF : Digest → ℝ≥0,
        (∀ a, ¬ BadBip (L ++ [(q, a)]) → termBip modeX K (L ++ [(q, a)]) L.length ≤ newF a) →
        ∑ a, newF a ≤ 2 ^ 256 * (D + K.ε + K.εB) →
        ∑ a : Digest, μBip modeX K (L ++ [(q, a)]) ≤
          (sumTBip modeX K L + P2 (m0 L) (m1 L) + εFSBip K) * 2 ^ 256 by
      by_cases hseed : ∃ x, SeedQBip S L q x
      · obtain ⟨x, hx⟩ := hseed
        refine hsuff (fun _ => gterm K (S.seedNI x)) (fun a ha => ?_) ?_
        · have hN := (isNodeBip_new S modeX ha (S.seedNI x)).mpr (Or.inl ⟨x, hx, rfl⟩)
          rw [termBip_of_node modeX K ha hN]; exact contrib_le_gterm K _ _ _
        · rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine le_trans ?_ (le_add_of_nonneg_left zero_le |>.trans_eq (add_assoc _ _ _).symm)
          exact group_le K (x := x) VerifierProgram.Reachable.nil trivial (after_nil _)
      · by_cases hchild : ∃ i I₀ msg k hs hb' caps, ChildQBip S modeX L q i I₀ msg k hs hb' caps
        · obtain ⟨i, I₀, msg, k, hs, hb', caps, hC⟩ := hchild
          refine hsuff (fun a => gterm K (S.childNI I₀.x k hs hb' caps a)) (fun a ha => ?_) ?_
          · have hN := (isNodeBip_new S modeX ha _).mpr
              (Or.inr ⟨i, I₀, msg, k, hs, hb', caps, hC, rfl⟩)
            rw [termBip_of_node modeX K ha hN]; exact contrib_le_gterm K _ _ _
          · rw [sum_child]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            obtain ⟨hI, ⟨qi, ai, hi, hqeq⟩, hcap, hst⟩ := hC
            by_cases hm : msg = []
            · subst hm
              obtain ⟨ho, hhb, -⟩ := ((S.atS _).steps_nil_iff _ _ _).mp hst
              simp only at ho hhb; subst hhb
              have hg : gterm K I₀ ≤ D := by
                have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
                have hq' : toQ (qi, ai).2.toList = q := by rw [hqeq]; simp
                have hcont : S.Cont I₀ := ⟨k, hs, ho⟩
                have ht : tdropBip modeX K L q i = gterm K I₀ := by
                  unfold tdropBip
                  rw [ite_eq_left ⟨I₀, hI, hcont, (qi, ai), hi, hq'⟩, termBip_of_node modeX K hbL hI]
                  unfold contrib; rw [ite_eq_right]
                  rintro ⟨-, e, he, hm⟩
                  rw [hi, Option.some.injEq] at he; subst he; exact hq (hq' ▸ hm)
                rw [← ht]
                exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
              refine le_trans ?_ (le_add_of_nonneg_right zero_le)
              refine le_trans ?_ (le_add_of_nonneg_right zero_le)
              refine le_trans (le_of_eq ?_) hg
              unfold gterm; rw [← escR_opens' _ ho, ← escR_opens' _ ho]
            · obtain ⟨-, hbd⟩ := (S.atS _).steps_inv (wellShaped_wordOfBip S _ L) (nodeBip_inv S modeX hI) _ hst
              obtain ⟨pb, h1, h2, h3, h4⟩ := hbd (by
                simp only [List.length_nil]; exact List.length_pos_of_ne_nil hm)
              simp only at h1 h2 h3 h4
              rw [← escR_opens' _ h4, ← escR_opens' _ h4]
              refine (group_le K h1 h3 h2).trans ?_
              rw [add_assoc]; exact le_add_of_nonneg_left zero_le
        · refine hsuff (fun _ => 0) (fun a ha => ?_) (by simp)
          have hn : ¬ ∃ I, IsNodeBip S modeX (L ++ [(q, a)]) L.length I := by
            rintro ⟨I, hI⟩
            rcases (isNodeBip_new S modeX ha I).mp hI with ⟨x, hx, -⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, -⟩
            · exact hseed ⟨x, hx⟩
            · exact hchild ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
          rw [termBip_of_not_node modeX K hn]
    intro newF h1 h2
    have hbad := card_badBip_tag3 hbL hq hl ht3
    have hpt : ∀ a, μBip modeX K (L ++ [(q, a)]) ≤
        (if BadBip (L ++ [(q, a)]) then 1 else 0) + (X + P2 (m0 L) (m1 L) + newF a) := by
      intro a; unfold μBip; rw [hm0 a, hm1 a]
      split_ifs with ha
      · exact le_add_of_le_of_nonneg le_rfl zero_le
      · rw [zero_add, hgood a ha]
        have eq : X + termBip modeX K (L ++ [(q, a)]) L.length + P2 (m0 L) (m1 L) =
            X + P2 (m0 L) (m1 L) + termBip modeX K (L ++ [(q, a)]) L.length := by ring
        rw [eq]; exact add_le_add le_rfl (h1 a ha)
    calc ∑ a : Digest, μBip modeX K (L ++ [(q, a)])
        ≤ ∑ a : Digest, ((if BadBip (L ++ [(q, a)]) then 1 else 0) +
            (X + P2 (m0 L) (m1 L) + newF a)) := Finset.sum_le_sum fun a _ => hpt a
      _ = ((satisfying fun a : Digest => BadBip (L ++ [(q, a)])).card : ℝ≥0) +
            (2 ^ 256 * (X + P2 (m0 L) (m1 L)) + ∑ a, newF a) := by
          rw [Finset.sum_add_distrib, hcard, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (fullBadCount : ℝ≥0) + (2 ^ 256 * (X + P2 (m0 L) (m1 L)) + 2 ^ 256 * (D + K.ε + K.εB)) :=
          add_le_add (by exact_mod_cast hbad) (add_le_add le_rfl h2)
      _ = (sumTBip modeX K L + P2 (m0 L) (m1 L) + (K.ε + K.εB + (fullBadCount : ℝ≥0) / 2 ^ 256)) * 2 ^ 256 := by
          rw [← hXD]
          have h256 : (2 : ℝ≥0) ^ 256 ≠ 0 := by positivity
          field_simp; ring
      _ ≤ (sumTBip modeX K L + P2 (m0 L) (m1 L) + εFSBip K) * 2 ^ 256 :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_left _ _)) zero_le

/-! ## The bipartite `final` law (`final_law_bip`) and `kstate_of_kcert_bip` -/

open Classical in
theorem group_end_bip (K : KCert S R) {L : Log} (hb : ¬ BadBip L) (hS : sumTBip modeX K L < 1)
    {j : ℕ} {I : S.NI} (hN : IsNodeBip S modeX L j I) {s : PS} {buf : Bytes}
    (hst : (S.atS I.x).Steps (wordOfBip S (modeX I.x) L) (I.st, buf) (s, [])) (hp : IsEnd s.p) :
    ((K.cert I.x).D s.hb → (K.cert I.x).D s.h) ∧ (¬ K.B I.x s.hb → ¬ K.B I.x s.h) := by
  by_cases hm : buf = []
  · subst hm
    obtain ⟨ho, hhb, -⟩ := ((S.atS _).steps_nil_iff _ _ _).mp hst
    have hnc := S.not_cont_of_opens ho (isEnd_not_query hp) (isEnd_not_sample hp)
    have hj : j < L.length := by
      obtain ⟨e, he, -⟩ := isNodeBip_size S modeX hN
      exact (List.getElem?_eq_some_iff.mp he).1
    have hlt : contrib K L j I < 1 := by
      rw [← termBip_of_node modeX K hb hN]
      refine lt_of_le_of_lt ?_ hS
      exact Finset.single_le_sum (f := termBip modeX K L) (fun _ _ => zero_le) (Finset.mem_range.mpr hj)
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
  · obtain ⟨-, hbd⟩ := (S.atS _).steps_inv (wellShaped_wordOfBip S _ L) (nodeBip_inv S modeX hN) _ hst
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

def AlignBip (S : Scheme) (m : BipMode) (L : Log) (caps : List CapI) (h : List Ev) : Prop :=
  commits h = caps.map fun ci => (ci.ht, ci.wd, wordOfBip S m L ci)

open Classical in
theorem trunBip_accept (K : KCert S R) {L : Log} (hb : ¬ BadBip L) (hS : sumTBip modeX K L < 1) (x : S.Stmt) :
    ∀ (p : VerifierProgram Bool) (st : Digest) (buf : Bytes) (caps : List CapI) (body : Bytes)
      (h hbc : List Ev) (j : ℕ) (I : S.NI) (hf : List Ev),
      IsNodeBip S modeX L j I → I.x = x → (∃ e, L[j]? = some e ∧ e.2 = st) →
      (S.atS x).Steps (wordOfBip S (modeX x) L) (I.st, buf) (⟨p, h, hbc, caps⟩, []) →
      (∀ h', h' <+: h → Boundary h' → (K.cert x).D h' → (K.cert x).D hbc) →
      ¬ K.B x hbc → (∀ h', h' <+: h → Boundary h' → ¬ K.B x h') →
      AlignBip S (modeX x) L caps h →
      (∀ ci ∈ caps, LeafTagOK S (modeX x) ci) →
      CommitsTagOK S (modeX x) p →
      trunBip (S.atS x) (modeX x) L p st buf caps body h = some (true, hf) →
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
    obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfBip S _ L) (nodeBip_inv S modeX hN) _ hsteps
    obtain ⟨hgD, hgB⟩ := group_end_bip modeX K hb hS hN hsteps (Or.inr (Or.inr rfl))
    have hfin : ¬ (K.cert I.x).D h := (K.cert I.x).final hr ha
    exact ⟨hr, ha, hgB hB, hB', fun h' hp' hbd' hD' => hfin (hgD (hD h' hp' hbd' hD'))⟩
  | fail =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hct hcp hrun
    simp [trunBip] at hrun
  | grind _ _ _ =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hct hcp hrun
    simp [trunBip] at hrun
  | read k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hct hcp hrun
    simp only [trunBip, atS_capBytes, atS_capI, atS_wordOfBip, atS_openAllBip, atS_chal, atS_decE] at hrun
    by_cases hl : body.length < ((S.atS x).rw (nReads h))
    · rw [ite_eq_left hl] at hrun; simp at hrun
    · rw [ite_eq_right hl] at hrun
      subst hx
      obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfBip S _ L) (nodeBip_inv S modeX hN) _ hsteps
      obtain ⟨hgD, hgB⟩ := group_end_bip modeX K hb hS hN hsteps (Or.inl ⟨k, rfl⟩)
      set y := S.decE (body.take ((S.atS I.x).rw (nReads h))) with hy
      have h24 : (body.take ((S.atS I.x).rw (nReads h))).length = (S.atS I.x).rw (nReads h) := by simp; omega
      have hBn : ¬ K.B I.x (h ++ [Ev.read y]) := K.B_read y hr ha (hgB hB)
      refine ih y st (buf ++ body.take ((S.atS I.x).rw (nReads h))) caps (body.drop ((S.atS I.x).rw (nReads h)))
        (h ++ [Ev.read y]) (h ++ [Ev.read y]) j I hf hN rfl hst ?_ ?_ hBn ?_ ?_ hct (hcp y) hrun
      · have h1 := (S.atS _).steps_append_msg hsteps (body.take ((S.atS I.x).rw (nReads h)))
        simp only [List.nil_append] at h1
        refine h1.tail ?_
        have := Step.read (S := S.atS I.x) (W := wordOfBip S (modeX I.x) L) (k := k) (h := h) (hb := hbc)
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
      · unfold AlignBip at hal ⊢
        rw [commits_append, hal]; simp [commits]
  | sample k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hct hcp hrun
    simp only [trunBip, atS_capBytes, atS_capI, atS_wordOfBip, atS_openAllBip, atS_chal, atS_decE] at hrun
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
          refine not_inWins_of_not_badBip hb (i := j') (j := j) (by omega) hgj' he₀ ?_
          refine ⟨by rw [size_toQ, List.length_append, Vector.length_toList]; exact hcap, 0,
            by rw [size_toQ, List.length_append, Vector.length_toList]; omega, ?_⟩
          unfold win; rw [qb_toQ, List.drop_zero, dg_toList_append]; exact hst₀
        have hN' : IsNodeBip S modeX L j' (S.childNI I.x k h hbc caps e.2) :=
          IsNodeBip.child hN hjj (by rw [he₀]) (by rw [hgj', ← hst₀]) hcap (by rw [hx]; exact hsteps)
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
        · unfold AlignBip at hal ⊢
          rw [commits_append, hal]; simp [commits]
    · rw [ite_eq_right hcap] at hrun; simp at hrun
  | commit ht w k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hct hcp hrun
    simp only [trunBip, atS_capBytes, atS_capI, atS_wordOfBip, atS_openAllBip, atS_chal, atS_decE] at hrun
    by_cases hl : body.length < S.capBytes ht w
    · simp only [hl, ↓reduceIte] at hrun; simp at hrun
    · simp only [hl, ↓reduceIte] at hrun
      subst hx
      obtain ⟨⟨hr, ha⟩, -⟩ := (S.atS _).steps_inv (wellShaped_wordOfBip S _ L) (nodeBip_inv S modeX hN) _ hsteps
      obtain ⟨hgD, hgB⟩ := group_end_bip modeX K hb hS hN hsteps (Or.inr (Or.inl ⟨ht, w, k, rfl⟩))
      set ci := S.capI ht w body with hci
      have hcb : (body.take (S.capBytes ht w)).length = S.capBytes ht w := by simp; omega
      have hci' : S.capI ht w (body.take (S.capBytes ht w)) = ci := by
        rw [hci]; unfold capI; rw [List.take_take, min_self]
      have hws : WellShaped w (wordOfBip S (modeX I.x) L ci) := wellShaped_wordOfBip S (modeX I.x) L ci
      have hBn : ¬ K.B I.x (h ++ [Ev.commit ht w (wordOfBip S (modeX I.x) L ci)]) :=
        K.B_commit _ hr ha hws (hgB hB)
      have hct' : ∀ c' ∈ caps ++ [ci], LeafTagOK S (modeX I.x) c' := by
        intro c' hc'
        rcases List.mem_append.mp hc' with hc' | hc'
        · exact hct c' hc'
        · simp only [List.mem_singleton] at hc'; subst hc'
          exact hcp.1
      refine ih st (buf ++ body.take (S.capBytes ht w)) (caps ++ [ci]) (body.drop (S.capBytes ht w))
        (h ++ [Ev.commit ht w (wordOfBip S (modeX I.x) L ci)])
        (h ++ [Ev.commit ht w (wordOfBip S (modeX I.x) L ci)]) j I hf hN rfl hst ?_ ?_ hBn ?_ ?_ hct' hcp.2 hrun
      · have h1 := (S.atS _).steps_append_msg hsteps (body.take (S.capBytes ht w))
        simp only [List.nil_append] at h1
        refine h1.tail ?_
        have := Step.commit (S := S.atS I.x) (W := wordOfBip S (modeX I.x) L) (ht := ht) (w := w)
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
      · unfold AlignBip at hal ⊢
        rw [commits_append, hal]; simp [commits, hci, capI]
  | query i ps k ih =>
    intro st buf caps body h hbc j I hf hN hx hst hsteps hD hB hB' hal hct hcp hrun
    simp only [trunBip, atS_capBytes, atS_capI, atS_wordOfBip, atS_openAllBip, atS_chal, atS_decE] at hrun
    cases hci : caps[i]? with
    | none => rw [hci] at hrun; simp at hrun
    | some ci =>
      rw [hci] at hrun; simp only at hrun
      cases ho : (openAllBip S (modeX x) ci ps body).runLog L with
      | none => rw [ho] at hrun; simp at hrun
      | some r =>
        rw [ho, Option.bind_some] at hrun
        rcases r with _ | ⟨rows, rest⟩
        · simp at hrun
        · simp only at hrun
          have hrows := openAllBip_rows S (modeX x) (nodup_snd_of_not_badBip hb)
            (nodup_logicalBip_of_not_badBip hb) ci (hct ci (List.mem_of_getElem? hci)) ps body rest rows ho
          have hans : answer h i ps = some rows := by
            unfold answer
            rw [hal, List.getElem?_map, hci, Option.map_some, Option.map_some, hrows]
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
          · unfold AlignBip at hal ⊢
            rw [commits_append, hal]; simp [commits]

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
          | some res =>
            simp only [Option.bind_some]
            split_ifs <;> rfl
    · rfl

/-- **The bipartite `final_good` law** (analogous to `Scheme.final_good`). -/
theorem final_good_bip (K : KCert S R) (hLeaf : LeafShapesOK S modeX) (L : Log) (c : Digest) (π : Proof)
    (hμ : μBip modeX K L < 1) (hacc : (VBip S modeX c π).runLog L = some true) :
    ∃ x h, S.ok c x = true ∧ (S.P x).Reachable h ∧ (S.P x).after h = some (.ret true) ∧
      ¬ K.B x h ∧ (∀ h', h' <+: h → Boundary h' → ¬ K.B x h') ∧
      (∀ h', h' <+: h → Boundary h' → ¬ (K.cert x).D h') ∧
      ∀ {W' : Type} (ext : Digest → S.Stmt → List Ev → W'), ExBip S modeX ext c π L = some (ext c x h) := by
  obtain ⟨hb, hS⟩ := muBip_lt_one modeX hμ
  rw [runLog_VBip] at hacc
  rcases hhdr : S.hdr π with _ | ⟨x, body⟩
  · rw [hhdr] at hacc; simp at hacc
  · rw [hhdr] at hacc; simp only at hacc
    by_cases hpre : S.preOk c x
    · rw [ite_eq_left hpre] at hacc
      have hok : S.ok c x = true := by unfold preOk at hpre; simp at hpre; exact hpre.1
      have hcap : 32 + (S.enc x).length ≤ queryCap := by unfold preOk at hpre; simp at hpre; exact hpre.2
      cases h0 : L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rw [h0] at hacc; simp at hacc
      | some e₀ =>
        rw [h0, Option.bind_some] at hacc
        cases h1 : L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rw [h1] at hacc; simp at hacc
        | some e₁ =>
          rw [h1, Option.bind_some] at hacc
          cases hr : trunBip (S.atS x) (modeX x) L (S.P x) e₁.2 [] [] body [] with
          | none => rw [hr] at hacc; simp at hacc
          | some res =>
            rw [hr] at hacc
            obtain ⟨b, hf⟩ := res
            simp only [Option.map_some, Option.some.injEq] at hacc
            subst hacc
            obtain ⟨hp0, r, hrL, hLr, -⟩ := List.find?_eq_some_iff_getElem.mp h0
            obtain ⟨hp1, j₁, hj₁, hLj₁, -⟩ := List.find?_eq_some_iff_getElem.mp h1
            have he0 : e₀.1 = toQ S.q0 := by simpa using hp0
            have he1 : e₁.1 = S.seedQ e₀.2 x := by simpa using hp1
            have hgr : L[r]? = some (toQ S.q0, e₀.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hrL, by rw [hLr, ← he0]⟩
            have hgj : L[j₁]? = some (S.seedQ e₀.2 x, e₁.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hj₁, by rw [hLj₁, ← he1]⟩
            have hrj : r < j₁ := by
              by_contra hle
              refine not_inWins_of_not_badBip hb (i := j₁) (j := r) (by omega) hgj hgr ?_
              refine ⟨by rw [seedQ_size]; exact hcap, 0, by rw [seedQ_size]; omega, ?_⟩
              unfold win seedQ; rw [qb_toQ, List.drop_zero, dg_toList_append]
            have hval : ValidStmt S x := ⟨π, body, hhdr⟩
            have hN : IsNodeBip S modeX L j₁ (S.seedNI x) := IsNodeBip.seed x hval hrj hgr hgj hcap
            obtain ⟨hr', ha', hB', hBp, hD'⟩ := trunBip_accept modeX K hb hS x (S.P x) e₁.2 [] [] body []
              [] j₁ (S.seedNI x) hf hN rfl ⟨_, hgj, rfl⟩ Relation.ReflTransGen.refl
              (fun h' hp' _ hD => by rw [List.prefix_nil.mp hp'] at hD; exact hD) (K.B_nil x)
              (fun h' hp' _ => by rw [List.prefix_nil.mp hp']; exact K.B_nil x)
              (by unfold AlignBip; rfl) (by simp) (hLeaf x hval) hr
            refine ⟨x, hf, hok, hr', ha', hB', hBp, hD', fun ext => ?_⟩
            unfold ExBip
            rw [hhdr]; simp only [ite_eq_left hpre, h0, Option.bind_some, h1, hr, ite_true]
    · rw [ite_eq_right hpre] at hacc; simp at hacc

/-- **The bipartite `final` law.** -/
theorem final_law_bip (K : KCert S R) (hLeaf : LeafShapesOK S modeX) (L : Log) (c : Digest) (π : Proof)
    (hμ : μBip modeX K L < 1) (hacc : (VBip S modeX c π).runLog L = some true) :
    ∃ w, ExBip S modeX K.ext c π L = some w ∧ R c w := by
  obtain ⟨x, h, hok, hr', ha', hB', hBp, hD', hEx⟩ := final_good_bip modeX K hLeaf L c π hμ hacc
  exact ⟨K.ext c x h, hEx K.ext, K.extract hok hr' ha' hB' hBp hD'⟩

/-- **The bipartite 224-bit Fiat-Shamir compiler theorem** (restoring full `2047/2048` interactive slack). -/
noncomputable def kstate_of_kcert_bip (K : KCert S R)
    (hNoFS : NoMerkleFS S modeX) (hLeaf : LeafShapesOK S modeX) :
    KState R (VBip S modeX) (ExBip S modeX K.ext) (εFSBip K) where
  μ := μBip modeX K
  empty := muBip_empty modeX K
  step L q hl hμ hq := muBip_step modeX K hNoFS L q hl hμ hq
  final L c π _ hμ hacc := final_law_bip modeX K hLeaf L c π hμ hacc

theorem fullBadCount_div_le_139 :
    (fullBadCount : ℝ≥0) / 2 ^ 256 ≤ (2 : ℝ≥0)⁻¹ ^ 139 := by
  rw [← NNReal.coe_le_coe]
  push_cast [fullBadCount]
  norm_num

theorem εFSBip_le_128 (K : KCert S R)
    (h : K.ε + K.εB ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139) :
    εFSBip K ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  unfold εFSBip
  refine max_le ?_ ?_
  · refine (add_le_add h fullBadCount_div_le_139).trans ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  · rw [← NNReal.coe_le_coe]; push_cast; norm_num

end Potential

end Lvm.Bip
