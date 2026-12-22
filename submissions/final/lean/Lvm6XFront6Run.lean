import Lvm6LenRun
import Lvm6XChain

section
-- Lvm6XChainRun
section
-- Lvm6XChainSpec
-- lvm6 X2 (part 2): the chain scan against the compiled scheme (FORMAT6 v2.5: seed `a₀ ‖ HDR`). New.

/-!
# The scan's chain is the scheme's

* **`fmAns6_zero`**, **`fmAns6_one`**: positions 0 and 1 of the first-match chain are the answers the
  specification extractor (`Lvm.FS.Scheme.Ex`) finds for `q₀` and for the seed `seedQ a₀ x`, `x` the header
  bytes (v2.5: `enc6 x = x`, so the seed is `fsQ6 1 a₀ = a₀ ‖ π[0, hdrLen)`, `fsQ6_one`).
* **`Chain6Spec`** (frozen; `chain6_spec` proves it): on an accepting replay `trun` from the seed's answer, the
  `j`-th challenge of the history is `chalOf` of position `j + 2` of the first-match chain.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X
open LeanVM.Protocol.Compile (Ev)

/-- The challenges of a history, in order. -/
def samples (H : List Ev) : List LeanVM.Parameters.E :=
  H.filterMap fun
    | .sample c => some c
    | _ => none

/-- **`chain6_spec`'s statement**: the challenges of an accepting replay are the first-match chain's. -/
def Chain6Spec (sh : Shape) : Prop :=
  ∀ (vk : Digest) (dec : List UInt8 → List V.Val → Bool) (π : Proof) (L : Log) (x body : List UInt8)
    (a₁ : Digest) (H : List Ev),
    (V.scheme6V (toV sh) vk dec).hdr π = some (x, body) →
    fmAns (fsQ6 sh π) zeroDL L 1 = some a₁ →
    (V.scheme6V (toV sh) vk dec).trun L ((V.scheme6V (toV sh) vk dec).P x) a₁ [] [] body [] = some (true, H) →
    ∀ j (hj : j < (samples H).length), j + 2 < nCh6 sh →
      ∃ a, fmAns (fsQ6 sh π) zeroDL L (j + 2) = some a ∧ (samples H)[j] = Lvm.FS.chalOf a

/-- Position 0 is `q₀`'s first answer. -/
theorem fmAns6_zero (sh : Shape) (π : Proof) (L : Log) :
    fmAns (fsQ6 sh π) zeroDL L 0 = (L.find? fun e => e.1 = Lvm.FS.toQ V.q06).map Prod.snd := by
  simp only [fmAns, fsQ6, if_pos]

/-- **The seed query** (v2.5): the previous answer, then the header `π[0, hdrLen)`. -/
theorem fsQ6_one (sh : Shape) (π : Proof) (a : Digest) :
    fsQ6 sh π 1 a = Lvm.FS.toQ (a.toList ++ π.data.toList.take (hdrLen sh)) := by
  have hm : msg6 sh 1 = (0, hdrLen sh) := rfl
  rw [fsQ6, if_neg (by decide), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, Lvm.FS.toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  rfl

/-- **Position 1 is the seed's first answer**, the seed query being the scheme's `seedQ a₀ x` on the header
bytes `x`. -/
theorem fmAns6_one (sh : Shape) (vk : Digest) (dec : List UInt8 → List V.Val → Bool) (π : Proof) (L : Log) :
    fmAns (fsQ6 sh π) zeroDL L 1 = (fmAns (fsQ6 sh π) zeroDL L 0).bind fun a₀ =>
      (L.find? fun e => e.1 = (V.scheme6V (toV sh) vk dec).seedQ a₀ (π.data.toList.take (hdrLen sh))).map
        Prod.snd := by
  show ((fmAns (fsQ6 sh π) zeroDL L 0).bind fun st => (L.find? fun e => e.1 = fsQ6 sh π 1 st).map Prod.snd) = _
  congr 1
  funext a₀
  rw [fsQ6_one]
  rfl

end Lvm6.X

end

-- lvm6 X3 (extractor): `chain6_spec`, the accepting replay's challenges are the scan's chain (FORMAT6 v2.5.2,
-- seed `a₀ ‖ HDR`). New: an induction over V1's walk (`Lvm6VSpec.PS`), item by item, against `msgsAux`.

/-!
# The replay follows the chain

The replay `trun` of V1's program walks the schedule from the seed's answer. The invariant `RS` at chain
position `p`, π offset `o`, buffer of `b` bytes: the body is `π.drop o`, the buffer `π[o − b, o)`, the state is
`fmAns … p`, and the history's challenges are the chain's answers at positions `2 … p`. A draw then asks
`fsQ6 (p + 1)` exactly when the next message is `(o − b, b)`, which is what `msgsAux` lists.

* **`walkOK`**: the static facts the induction uses (caps committed in order with V1's cap widths, every opening
  with an empty buffer, as many positions as openings, the occupied words of `occL`); **`walkOK_P18`** (in `Lvm6P18Park` since INT11).
* **`trun_*`**: one step of the replay; **`openAll_rest`**: an accepted opening consumes
  `|ps| · (lb + 32 · (ht − lv))` bytes.
* **`draw_step`**, **`lanes_step`**, **`draws_step`**, **`posRest_step`**, **`item_step`**, **`walk_run`**.
* **`chain6_spec_of`** (`walkOK` → `Chain6Spec`), **`chain6_spec : Chain6Spec P18`** (in `Lvm6P18Park` since INT11).
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS
open LeanVM.Protocol.Compile (Ev VerifierProgram)

/-! ## The static facts -/

/-- **The walk's static facts**, the items from `nc` committed caps, `pl` positions held, a buffer of `b` bytes:
`cap i` is the `nc`-th cap and its width is V1's (`capOfL`), `open i` has an empty buffer, `t` positions and
V1's occupied words (`occL`). -/
def walkOK (L : List V.Lev) : List V.Item → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | .E k :: r, nc, pl, b => walkOK L r nc pl (b + 16 * k)
  | .K k :: r, nc, pl, b => walkOK L r nc pl (b + 8 * k)
  | .cap i :: r, nc, pl, b =>
    i == nc && V.capOfL L (L.getD i default).ht (L.getD i default).wd == (L.getD i default).lv &&
      walkOK L r (nc + 1) pl (b + 32 * 2 ^ (L.getD i default).lv)
  | .G _ :: r, nc, pl, _ => walkOK L r nc pl 0
  | .D 0 :: r, nc, pl, b => walkOK L r nc pl b
  | .D (_ + 1) :: r, nc, pl, _ => walkOK L r nc pl 0
  | .B :: r, nc, pl, _ => walkOK L r nc pl 0
  | .pos i _ :: r, nc, _, _ => walkOK L r nc (L.getD i default).cnts.sum 0
  | .open i :: r, nc, pl, b =>
    b == 0 && pl == (L.getD i default).t &&
      V.occL L (L.getD i default).ht (L.getD i default).wd == (L.getD i default).oc && walkOK L r nc pl b

/-! ## One step of the replay -/

section Trun

variable (S : Scheme) (L : Log)

theorem trun_ret {b : Bool} {st : Digest} {buf : List UInt8} {caps : List CapI} {body : List UInt8}
    {h H : List Ev} (hT : S.trun L (.ret b) st buf caps body h = some (true, H)) : H = h := by
  simp only [Scheme.trun, Option.some.injEq, Prod.mk.injEq] at hT
  exact hT.2.symm

theorem trun_fail {st : Digest} {buf : List UInt8} {caps : List CapI} {body : List UInt8} {h H : List Ev}
    (hT : S.trun L .fail st buf caps body h = some (true, H)) : False := by
  simp [Scheme.trun] at hT

theorem trun_read {k : _} {st : Digest} {buf : List UInt8}
    {caps : List CapI} {body : List UInt8} {h H : List Ev}
    (hT : S.trun L (.read k) st buf caps body h = some (true, H)) :
    S.trun L (k (S.decE (body.take (S.rw (nReads h))))) st (buf ++ body.take (S.rw (nReads h))) caps
      (body.drop (S.rw (nReads h))) (h ++ [.read (S.decE (body.take (S.rw (nReads h))))]) = some (true, H) := by
  rw [Scheme.trun] at hT
  split_ifs at hT with h1
  · simp at hT
  · exact hT

theorem trun_sample {k : _} {st : Digest} {buf : List UInt8}
    {caps : List CapI} {body : List UInt8} {h H : List Ev}
    (hT : S.trun L (.sample k) st buf caps body h = some (true, H)) :
    ∃ e, L.find? (fun e => e.1 = toQ (st.toList ++ buf)) = some e ∧
      S.trun L (k (S.chal e.2)) e.2 [] caps body (h ++ [.sample (S.chal e.2)]) = some (true, H) := by
  rw [Scheme.trun] at hT
  split_ifs at hT with h1
  · cases hf : L.find? (fun e => e.1 = toQ (st.toList ++ buf)) with
    | none => rw [hf] at hT; simp at hT
    | some e => rw [hf, Option.bind_some] at hT; exact ⟨e, rfl, hT⟩
  · simp at hT

theorem trun_commit {ht w : ℕ} {k : VerifierProgram Bool} {st : Digest} {buf : List UInt8}
    {caps : List CapI} {body : List UInt8} {h H : List Ev}
    (hT : S.trun L (.commit ht w k) st buf caps body h = some (true, H)) :
    S.trun L k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w)) (h ++ [.commit ht w (S.wordOf L (S.capI ht w body))]) = some (true, H) := by
  rw [Scheme.trun] at hT
  split_ifs at hT with h1
  · simp at hT
  · exact hT

theorem trun_query {i : ℕ} {ps : List ℕ} {k : _}
    {st : Digest} {buf : List UInt8} {caps : List CapI} {body : List UInt8} {h H : List Ev}
    (hT : S.trun L (.query i ps k) st buf caps body h = some (true, H)) :
    ∃ ci rows rest, caps[i]? = some ci ∧ (S.openAll ci ps body).runLog L = some (some (rows, rest)) ∧
      S.trun L (k rows) st buf caps rest (h ++ [.query rows]) = some (true, H) := by
  rw [Scheme.trun] at hT
  cases hc : caps[i]? with
  | none => rw [hc] at hT; simp at hT
  | some ci =>
    rw [hc] at hT
    cases ho : (S.openAll ci ps body).runLog L with
    | none => simp only [ho, Option.bind_none, reduceCtorEq] at hT
    | some r =>
      rcases r with _ | ⟨rows, rest⟩
      · simp only [ho, Option.bind_some, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true,
          false_and] at hT
      · simp only [ho, Option.bind_some] at hT
        exact ⟨ci, rows, rest, rfl, ho, hT⟩

/-- A climb consumes `32` bytes a level. -/
theorem climb_rest : ∀ (n : ℕ) (d : Digest) (q : ℕ) (body : List UInt8) (top : Digest) (rest : List UInt8),
    (Scheme.climb n d q body).runLog L = some (some (top, rest)) → rest = body.drop (32 * n) := by
  intro n
  induction n with
  | zero =>
    intro d q body top rest h
    simp only [Scheme.climb, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | succ n ih =>
    intro d q body top rest h
    rw [Scheme.climb] at h
    by_cases hl : body.length < 32
    · rw [if_pos hl] at h; simp [OProg.runLog] at h
    · rw [if_neg hl, OProg.runLog] at h
      cases hf : L.find? (fun e => decide (e.1 = pathQuery d (dg body) (q % 2))) with
      | none => rw [hf] at h; simp at h
      | some e =>
        rw [hf, Option.bind_some] at h
        rw [ih _ _ _ _ _ h, List.drop_drop]
        congr 1
        ring

/-- An accepted opening of one position consumes the leaf and the path. -/
theorem openOne_rest (ci : CapI) (p : ℕ) (body rest : List UInt8) (row : List LeanVM.Parameters.K)
    (h : (S.openOne ci p body).runLog L = some (some (row, rest))) :
    rest = body.drop (S.lb ci + 32 * (ci.ht - ci.lv)) := by
  rw [Scheme.openOne] at h
  by_cases hl : body.length < S.lb ci
  · rw [if_pos hl] at h; simp [OProg.runLog] at h
  · rw [if_neg hl, OProg.runLog] at h
    cases hf : L.find? (fun e => decide (e.1 = toQ (body.take (S.lb ci)))) with
    | none => rw [hf] at h; simp at h
    | some e =>
      rw [hf, Option.bind_some, OProgFacts.runLog_bind] at h
      cases hcl : (Scheme.climb (ci.ht - ci.lv) e.2 (p % 2 ^ ci.ht) (body.drop (S.lb ci))).runLog L with
      | none => rw [hcl] at h; simp at h
      | some r =>
        rw [hcl, Option.bind_some] at h
        rcases r with _ | ⟨top, rest'⟩
        · simp [OProg.runLog] at h
        · simp only [OProg.runLog] at h
          have hr := climb_rest L _ _ _ _ _ _ hcl
          by_cases hcap : ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top
          · rw [if_pos hcap] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.2, hr, List.drop_drop]
          · rw [if_neg hcap] at h
            simp at h

/-- **An accepted opening consumes `|ps| · (lb + 32 · (ht − lv))` bytes.** -/
theorem openAll_rest (ci : CapI) : ∀ (ps : List ℕ) (body rest : List UInt8) (rows : List (List LeanVM.Parameters.K)),
    (S.openAll ci ps body).runLog L = some (some (rows, rest)) →
    rest = body.drop (ps.length * (S.lb ci + 32 * (ci.ht - ci.lv))) := by
  intro ps
  induction ps with
  | nil =>
    intro body rest rows h
    simp only [Scheme.openAll, OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | cons p ps ih =>
    intro body rest rows h
    simp only [Scheme.openAll] at h
    rw [OProgFacts.runLog_bind] at h
    cases h1 : (S.openOne ci p body).runLog L with
    | none => simp [h1] at h
    | some r =>
      rw [h1, Option.bind_some] at h
      rcases r with _ | ⟨row, rest₁⟩
      · simp [OProg.runLog] at h
      · simp only at h
        rw [OProgFacts.runLog_bind] at h
        cases h2 : (S.openAll ci ps rest₁).runLog L with
        | none => simp [h2] at h
        | some r' =>
          rw [h2, Option.bind_some] at h
          rcases r' with _ | ⟨rs, rest₂⟩
          · simp [OProg.runLog] at h
          · simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.2, ih rest₁ rest₂ rs h2, openOne_rest S L ci p body rest₁ row h1, List.drop_drop,
              List.length_cons]
            congr 1
            ring

end Trun

/-! ## The specification's steps, unfolded -/

section PSeq

variable {L : List V.Lev} {ps : List ℕ} {acc : List V.Val} {K : V.Kt}

theorem ps_rd (w : ℕ) : V.PS.rd w ps acc K = .read fun x => K ps (.e x :: acc) := rfl

theorem ps_draw (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) :
    V.PS.draw chk upd ps acc K = .sample fun c =>
      if chk (LeanVM.Protocol.Verifier.eToNat c) then K (upd ps (LeanVM.Protocol.Verifier.eToNat c)) (.c c :: acc)
      else .fail := rfl

theorem ps_rep_succ (f : V.St) (m : ℕ) :
    V.PS.rep f (m + 1) ps acc K = f ps acc (fun ps' acc' => V.PS.rep f m ps' acc' K) := rfl

theorem ps_posRest_cons (ht c : ℕ) (cs : List ℕ) :
    V.PS.posRest ht (c :: cs) ps acc K =
      V.PS.draw V.tt (V.addPs ht c) ps acc (fun ps' acc' => V.PS.posRest ht cs ps' acc' K) := rfl

theorem ps_walk_nil : V.PS.walk L [] ps acc K = K ps acc := rfl

theorem ps_walk_cons (it : V.Item) (r : List V.Item) :
    V.PS.walk L (it :: r) ps acc K = V.PS.item L it ps acc (fun ps' acc' => V.PS.walk L r ps' acc' K) := rfl

theorem ps_item_E (k : ℕ) : V.PS.item L (.E k) = V.PS.rep (V.PS.rd 16) k := rfl

theorem ps_item_K (k : ℕ) : V.PS.item L (.K k) = V.PS.rep (V.PS.rd 8) k := rfl

theorem ps_item_cap (i : ℕ) :
    V.PS.item L (.cap i) ps acc K =
      .commit (L.getD i default).ht (L.getD i default).wd (K ps (.cap (L.getD i default).ht (L.getD i default).wd :: acc)) :=
    rfl

theorem ps_item_G (g : ℕ) :
    V.PS.item L (.G g) ps acc K = V.PS.rd 8 ps acc (fun ps' acc' => V.PS.draw (V.pw g) V.keepPs ps' acc' K) := rfl

theorem ps_item_D (k : ℕ) : V.PS.item L (.D k) = V.PS.rep (V.PS.draw V.tt V.keepPs) k := rfl

theorem ps_item_B : V.PS.item L .B = V.PS.draw V.tt V.keepPs := rfl

theorem ps_item_pos (i g : ℕ) :
    V.PS.item L (.pos i g) ps acc K = V.PS.rd 8 [] acc (fun ps' acc' =>
      V.PS.draw (V.pw g) (V.addPs (L.getD i default).ht ((L.getD i default).cnts.headD 0)) ps' acc'
        (fun ps'' acc'' => V.PS.posRest (L.getD i default).ht (L.getD i default).cnts.tail ps'' acc'' K)) := rfl

theorem ps_item_open (i : ℕ) :
    V.PS.item L (.open i) ps acc K = .query i ps (fun rows => K ps (.rows i ps rows :: acc)) := rfl

end PSeq

/-! ## Read widths (V1 `ce6ea3e0`: `rd w`, `rw = rwOf sched`) -/

theorem nReads_read (h : List Ev) (x : _) : nReads (h ++ [.read x]) = nReads h + 1 := by
  simp [nReads, List.countP_append]

theorem nReads_sample (h : List Ev) (c : _) : nReads (h ++ [.sample c]) = nReads h := by
  simp [nReads, List.countP_append]

theorem nReads_commit (h : List Ev) (ht w : ℕ) (W : _) : nReads (h ++ [.commit ht w W]) = nReads h := by
  simp [nReads, List.countP_append]

theorem nReads_query (h : List Ev) (rows : _) : nReads (h ++ [.query rows]) = nReads h := by
  simp [nReads, List.countP_append]

/-- **The widths of the reads still to come** are `ws`: the scheme's width of read `nReads h + j` is `ws[j]`. -/
def RdW (S : Scheme) (h : List Ev) (ws : List ℕ) : Prop := ∀ j, S.rw (nReads h + j) = ws.getD j 8

theorem RdW.head {S : Scheme} {h : List Ev} {w : ℕ} {ws : List ℕ} (hW : RdW S h (w :: ws)) :
    S.rw (nReads h) = w := by simpa using hW 0

theorem RdW.read {S : Scheme} {h : List Ev} {w : ℕ} {ws : List ℕ} (hW : RdW S h (w :: ws)) (x : _) :
    RdW S (h ++ [.read x]) ws := fun j => by
  have e := hW (j + 1)
  rw [nReads_read, show nReads h + 1 + j = nReads h + (j + 1) by omega, e]; simp

theorem RdW.congr {S : Scheme} {h h' : List Ev} {ws : List ℕ} (hW : RdW S h ws) (he : nReads h' = nReads h) :
    RdW S h' ws := fun j => by rw [he]; exact hW j

theorem flatten_replicate_single (k a : ℕ) : (List.replicate k [a]).flatten = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl

/-! ## The invariant -/

theorem samples_read (h : List Ev) (x : _) : samples (h ++ [.read x]) = samples h := by
  simp [samples]

theorem samples_commit (h : List Ev) (ht w : ℕ) (W : _) :
    samples (h ++ [.commit ht w W]) = samples h := by
  simp [samples]

theorem samples_query (h : List Ev) (rows : _) :
    samples (h ++ [.query rows]) = samples h := by
  simp [samples]

theorem samples_sample (h : List Ev) (c : _) :
    samples (h ++ [.sample c]) = samples h ++ [c] := by
  simp [samples]

section Inv

variable (sh : Shape) (π : Proof) (L : Log)

/-- **The replay's invariant** at chain position `p`, π offset `o`, a buffer of `b` bytes. -/
structure RS (p o b : ℕ) (st : Digest) (buf body : List UInt8) (h : List Ev) : Prop where
  body : body = π.data.toList.drop o
  buf : buf = (π.data.toList.drop (o - b)).take b
  bo : b ≤ o
  fm : fmAns (fsQ6 sh π) zeroDL L p = some st
  len : (samples h).length + 1 = p
  hist : ∀ j (hj : j < (samples h).length),
    ∃ a, fmAns (fsQ6 sh π) zeroDL L (j + 2) = some a ∧ (samples h)[j] = Lvm.FS.chalOf a

/-- The caps committed so far have their levels' shapes. -/
def CapsOK (Lv : List V.Lev) (caps : List CapI) : Prop :=
  ∀ k (hk : k < caps.length), caps[k].ht = (Lv.getD k default).ht ∧ caps[k].wd = (Lv.getD k default).wd ∧
    caps[k].lv = (Lv.getD k default).lv

variable {sh π L}

/-- Absorbing `n` body bytes. -/
theorem RS.absorb {p o b : ℕ} {st : Digest} {buf body : List UInt8} {h : List Ev}
    (hR : RS sh π L p o b st buf body h) (n : ℕ) (h' : List Ev) (hs : samples h' = samples h) :
    RS sh π L p (o + n) (b + n) st (buf ++ body.take n) (body.drop n) h' := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hR
  refine ⟨by rw [e1, List.drop_drop], ?_, by omega, e4, by rw [hs]; exact e5, by rw [hs]; exact e6⟩
  rw [e2, e1, show o + n - (b + n) = o - b by omega, List.take_add, List.drop_drop,
    show o - b + b = o by omega]

theorem msgs_cons {p : ℕ} {m : ℕ × ℕ} {M : List (ℕ × ℕ)} (hm : (msgs6 sh).drop p = m :: M) :
    msg6 sh (p + 1) = m ∧ (msgs6 sh).drop (p + 1) = M := by
  constructor
  · have h0 := congrArg (fun l => l[0]?) hm
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
    rw [msg6, show p + 1 - 1 = p by omega, List.getD_eq_getElem?_getD, h0] <;> rfl
  · rw [← List.drop_drop, hm] <;> rfl

theorem fsQ6_msg {p u n : ℕ} (hm : msg6 sh (p + 1) = (u, n)) (a : Digest) :
    fsQ6 sh π (p + 1) a = toQ (a.toList ++ (π.data.toList.drop u).take n) := by
  rw [fsQ6, if_neg (by omega), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop] <;> rfl

/-- The specified scheme at a shape. -/
abbrev S6 (sh : Shape) (vk : Digest) (dec : List UInt8 → List V.Val → Bool) : Scheme :=
  V.scheme6V (toV sh) vk dec

variable {vk : Digest} {dec : List UInt8 → List V.Val → Bool}

/-- **A draw** at a buffer `π[o − b, o)`: it asks `fsQ6 (p + 1)`, the chain's next query. -/
theorem draw_step {p o b : ℕ} {st : Digest} {buf body : List UInt8} {h H : List Ev} {caps : List CapI}
    {chk : ℕ → Bool} {upd : List ℕ → ℕ → List ℕ} {ps : List ℕ} {acc : List V.Val} {K : V.Kt}
    {M : List (ℕ × ℕ)} (hR : RS sh π L p o b st buf body h) (hm : (msgs6 sh).drop p = (o - b, b) :: M)
    (hT : (S6 sh vk dec).trun L (V.PS.draw chk upd ps acc K) st buf caps body h = some (true, H)) :
    ∃ st' h' acc' N, RS sh π L (p + 1) o 0 st' [] body h' ∧ nReads h' = nReads h ∧ (msgs6 sh).drop (p + 1) = M ∧
      (S6 sh vk dec).trun L (K (upd ps N) acc') st' [] caps body h' = some (true, H) := by
  obtain ⟨hm1, hm2⟩ := msgs_cons hm
  rw [ps_draw] at hT
  obtain ⟨e, hf, hT'⟩ := trun_sample _ _ hT
  have hfm : fmAns (fsQ6 sh π) zeroDL L (p + 1) = some e.2 := by
    simp only [fmAns, hR.fm, Option.bind_some]
    rw [fsQ6_msg hm1, ← hR.buf, hf] <;> rfl
  by_cases hc : chk (LeanVM.Protocol.Verifier.eToNat ((S6 sh vk dec).chal e.2)) = true
  · simp only [hc, ↓reduceIte] at hT'
    refine ⟨e.2, _, _, _, ⟨hR.body, by simp, Nat.zero_le _, hfm, ?_, ?_⟩, nReads_sample _ _, hm2, hT'⟩
    · rw [samples_sample, List.length_append, List.length_singleton, hR.len]
    · intro j hj
      rw [samples_sample, List.length_append, List.length_singleton] at hj
      by_cases hjl : j < (samples h).length
      · obtain ⟨a, ha1, ha2⟩ := hR.hist j hjl
        refine ⟨a, ha1, ?_⟩
        simp only [samples_sample, List.getElem_append_left hjl, ha2]
      · have hj' : j = (samples h).length := by omega
        subst hj'
        refine ⟨e.2, by rw [show (samples h).length + 2 = p + 1 by have := hR.len; omega]; exact hfm, ?_⟩
        simp [samples_sample]
        rfl
  · simp only [hc, ↓reduceIte] at hT'
    exact (trun_fail _ _ hT').elim

/-- **`m` reads of `w` bytes**: `w·m` bytes absorbed. -/
theorem rds_step {p : ℕ} {caps : List CapI} {ps : List ℕ} {K : V.Kt} {H : List Ev} (w : ℕ) {ws : List ℕ} :
    ∀ (m : ℕ) {o b : ℕ} {st : Digest} {buf body : List UInt8} {h : List Ev} {acc : List V.Val},
    RS sh π L p o b st buf body h → RdW (S6 sh vk dec) h (List.replicate m w ++ ws) →
    (S6 sh vk dec).trun L (V.PS.rep (V.PS.rd w) m ps acc K) st buf caps body h = some (true, H) →
    ∃ acc' buf' body' h', RS sh π L p (o + w * m) (b + w * m) st buf' body' h' ∧ RdW (S6 sh vk dec) h' ws ∧
      (S6 sh vk dec).trun L (K ps acc') st buf' caps body' h' = some (true, H)
  | 0, o, b, st, buf, body, h, acc, hR, hW, hT => ⟨acc, buf, body, h, hR, hW, hT⟩
  | m + 1, o, b, st, buf, body, h, acc, hR, hW, hT => by
    rw [ps_rep_succ, ps_rd] at hT
    have hT' := trun_read _ _ hT
    rw [List.replicate_succ, List.cons_append] at hW
    rw [hW.head] at hT'
    have hR' := hR.absorb w (h ++ [Ev.read ((S6 sh vk dec).decE (body.take w))]) (samples_read _ _)
    obtain ⟨acc', buf', body', h', hR'', hW'', hT''⟩ := rds_step w m hR' (hW.read _) hT'
    refine ⟨acc', buf', body', h', ?_, hW'', hT''⟩
    rw [show o + w * (m + 1) = o + w + w * m by ring, show b + w * (m + 1) = b + w + w * m by ring]
    exact hR''

/-- **`k` draws** on an empty buffer. -/
theorem draws_step {o : ℕ} {body : List UInt8} {caps : List CapI} {ps : List ℕ} {K : V.Kt} {H : List Ev}
    {M : List (ℕ × ℕ)} :
    ∀ (k : ℕ) {p : ℕ} {st : Digest} {h : List Ev} {acc : List V.Val},
    RS sh π L p o 0 st [] body h → (msgs6 sh).drop p = List.replicate k (o, 0) ++ M →
    (S6 sh vk dec).trun L (V.PS.rep (V.PS.draw V.tt V.keepPs) k ps acc K) st [] caps body h = some (true, H) →
    ∃ st' h' acc', RS sh π L (p + k) o 0 st' [] body h' ∧ nReads h' = nReads h ∧ (msgs6 sh).drop (p + k) = M ∧
      (S6 sh vk dec).trun L (K ps acc') st' [] caps body h' = some (true, H)
  | 0, p, st, h, acc, hR, hm, hT => ⟨st, h, acc, hR, rfl, hm, hT⟩
  | k + 1, p, st, h, acc, hR, hm, hT => by
    rw [ps_rep_succ] at hT
    obtain ⟨st', h', acc', N, hR', hn', hm', hT'⟩ :=
      draw_step (M := List.replicate k (o, 0) ++ M) hR (by rw [hm, Nat.sub_zero] <;> rfl) hT
    obtain ⟨st'', h'', acc'', hR'', hn'', hm'', hT''⟩ := draws_step k hR' hm' hT'
    refine ⟨st'', h'', acc'', ?_, hn''.trans hn', ?_, hT''⟩
    · rw [show p + (k + 1) = p + 1 + k by ring]; exact hR''
    · rw [show p + (k + 1) = p + 1 + k by ring]; exact hm''

theorem length_posList (ht cnt N : ℕ) : (V.posList ht cnt N).length = cnt := by
  simp [V.posList]

/-- **A level's further draws**: one per count, each adding its positions. -/
theorem posRest_step {o : ℕ} {body : List UInt8} {caps : List CapI} {K : V.Kt} {H : List Ev}
    {M : List (ℕ × ℕ)} (ht : ℕ) :
    ∀ (cs : List ℕ) {p : ℕ} {st : Digest} {h : List Ev} {ps : List ℕ} {acc : List V.Val},
    RS sh π L p o 0 st [] body h → (msgs6 sh).drop p = List.replicate cs.length (o, 0) ++ M →
    (S6 sh vk dec).trun L (V.PS.posRest ht cs ps acc K) st [] caps body h = some (true, H) →
    ∃ st' h' ps' acc', RS sh π L (p + cs.length) o 0 st' [] body h' ∧ nReads h' = nReads h ∧
      (msgs6 sh).drop (p + cs.length) = M ∧
      ps'.length = ps.length + cs.sum ∧ (S6 sh vk dec).trun L (K ps' acc') st' [] caps body h' = some (true, H)
  | [], p, st, h, ps, acc, hR, hm, hT => ⟨st, h, ps, acc, hR, rfl, hm, by simp, hT⟩
  | c :: cs, p, st, h, ps, acc, hR, hm, hT => by
    rw [ps_posRest_cons] at hT
    obtain ⟨st', h', acc', N, hR', hn', hm', hT'⟩ :=
      draw_step (M := List.replicate cs.length (o, 0) ++ M) hR (by rw [hm, Nat.sub_zero] <;> rfl) hT
    obtain ⟨st'', h'', ps'', acc'', hR'', hn'', hm'', hl'', hT''⟩ := posRest_step ht cs hR' hm' hT'
    refine ⟨st'', h'', ps'', acc'', ?_, hn''.trans hn', ?_, ?_, hT''⟩
    · rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by ring]; exact hR''
    · rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by ring]; exact hm''
    · simp only [hl'', V.addPs, List.length_append, length_posList, List.sum_cons] <;> omega

theorem headD_add_sum_tail (l : List ℕ) : l.headD 0 + l.tail.sum = l.sum := by
  cases l <;> simp

theorem length_cnts (l : V.Lev) : l.cnts.length = l.draws := by
  simp [V.Lev.cnts]

/-- **One item** of the schedule. -/
theorem item_step (it : V.Item) (r : List V.Item) {p o b : ℕ} {st : Digest} {buf body : List UInt8}
    {h H : List Ev} {caps : List CapI} {ps : List ℕ} {acc : List V.Val} {K : V.Kt}
    (hR : RS sh π L p o b st buf body h) (hC : CapsOK sh.levs caps)
    (hok : walkOK sh.levs (it :: r) caps.length ps.length b = true)
    (hm : (msgs6 sh).drop p = msgsAux sh.levs (it :: r) o b) (hW : RdW (S6 sh vk dec) h (V.widths (it :: r)))
    (hT : (S6 sh vk dec).trun L (V.PS.item sh.levs it ps acc K) st buf caps body h = some (true, H)) :
    ∃ p' o' b' st' buf' body' h' caps' ps' acc', RS sh π L p' o' b' st' buf' body' h' ∧
      RdW (S6 sh vk dec) h' (V.widths r) ∧
      CapsOK sh.levs caps' ∧ walkOK sh.levs r caps'.length ps'.length b' = true ∧
      (msgs6 sh).drop p' = msgsAux sh.levs r o' b' ∧
      (S6 sh vk dec).trun L (K ps' acc') st' buf' caps' body' h' = some (true, H) := by
  cases it with
  | E k =>
    rw [ps_item_E] at hT
    rw [V.widths, V.widthsI, flatten_replicate_single] at hW
    obtain ⟨acc', buf', body', h', hR', hW', hT'⟩ := rds_step 16 k hR hW hT
    exact ⟨p, _, _, st, buf', body', h', caps, ps, acc', hR', hW', hC, hok, hm, hT'⟩
  | K k =>
    rw [ps_item_K] at hT
    rw [V.widths, V.widthsI, flatten_replicate_single] at hW
    obtain ⟨acc', buf', body', h', hR', hW', hT'⟩ := rds_step 8 k hR hW hT
    exact ⟨p, _, _, st, buf', body', h', caps, ps, acc', hR', hW', hC, hok, hm, hT'⟩
  | cap i =>
    simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hi, hlv⟩, hok⟩ := hok
    rw [ps_item_cap] at hT
    have hT' := trun_commit _ _ hT
    have hcb : (S6 sh vk dec).capBytes (sh.levs.getD i default).ht (sh.levs.getD i default).wd =
        32 * 2 ^ (sh.levs.getD i default).lv := by
      show 32 * 2 ^ V.capOfL sh.levs _ _ = _
      rw [hlv]
    rw [hcb] at hT'
    have hR' := hR.absorb (32 * 2 ^ (sh.levs.getD i default).lv)
      (h ++ [Ev.commit (sh.levs.getD i default).ht (sh.levs.getD i default).wd
        ((S6 sh vk dec).wordOf L ((S6 sh vk dec).capI (sh.levs.getD i default).ht (sh.levs.getD i default).wd body))])
      (samples_commit _ _ _ _)
    refine ⟨p, _, _, st, _, _, _, _, ps, _, hR', hW.congr (nReads_commit _ _ _ _), fun k hk => ?_,
      by rw [List.length_append, List.length_singleton]; exact hok, hm, hT'⟩
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · rw [List.getElem_append_left hk]; exact hC k hk
    · subst hk
      simp only [List.getElem_concat_length]
      rw [← hi]
      exact ⟨rfl, rfl, hlv⟩
  | G g =>
    rw [ps_item_G, ps_rd] at hT
    have hT' := trun_read _ _ hT
    have hW8 : RdW (S6 sh vk dec) h (8 :: V.widths r) := hW
    rw [hW8.head] at hT'
    have hR' := hR.absorb 8 (h ++ [Ev.read ((S6 sh vk dec).decE (body.take 8))]) (samples_read _ _)
    obtain ⟨st', h', acc', N, hR'', hn'', hm'', hT''⟩ :=
      draw_step (M := msgsAux sh.levs r (o + 8) 0) hR'
        (by rw [hm, show o + 8 - (b + 8) = o - b by omega] <;> rfl) hT'
    exact ⟨_, _, _, st', _, _, h', caps, ps, acc', hR'', (hW8.read _).congr hn'', hC, hok, hm'', hT''⟩
  | D k =>
    cases k with
    | zero => exact ⟨p, o, b, st, buf, body, h, caps, ps, acc, hR, hW, hC, hok, hm, hT⟩
    | succ k =>
      rw [ps_item_D, ps_rep_succ] at hT
      obtain ⟨st', h', acc', N, hR', hn', hm', hT'⟩ :=
        draw_step (M := List.replicate k (o, 0) ++ msgsAux sh.levs r o 0) hR (by rw [hm] <;> rfl) hT
      obtain ⟨st'', h'', acc'', hR'', hn'', hm'', hT''⟩ := draws_step k hR' hm' hT'
      exact ⟨_, _, _, st'', _, _, h'', caps, ps, acc'', hR'', hW.congr (hn''.trans hn'), hC, hok, hm'', hT''⟩
  | B =>
    rw [ps_item_B] at hT
    obtain ⟨st', h', acc', N, hR', hn', hm', hT'⟩ :=
      draw_step (M := msgsAux sh.levs r o 0) hR (by rw [hm] <;> rfl) hT
    exact ⟨_, _, _, st', _, _, h', caps, ps, acc', hR', hW.congr hn', hC, hok, hm', hT'⟩
  | pos i g =>
    rw [ps_item_pos, ps_rd] at hT
    have hT' := trun_read _ _ hT
    have hW8 : RdW (S6 sh vk dec) h (8 :: V.widths r) := hW
    rw [hW8.head] at hT'
    have hR' := hR.absorb 8 (h ++ [Ev.read ((S6 sh vk dec).decE (body.take 8))]) (samples_read _ _)
    obtain ⟨st', h', acc', N, hR'', hn'', hm'', hT''⟩ :=
      draw_step (M := List.replicate ((sh.levs.getD i default).draws - 1) (o + 8, 0) ++
        msgsAux sh.levs r (o + 8) 0) hR' (by rw [hm, show o + 8 - (b + 8) = o - b by omega] <;> rfl) hT'
    have hcl : (sh.levs.getD i default).cnts.tail.length = (sh.levs.getD i default).draws - 1 := by
      rw [List.length_tail, length_cnts]
    rw [← hcl] at hm''
    obtain ⟨st₃, h₃, ps₃, acc₃, hR₃, hn₃, hm₃, hl₃, hT₃⟩ :=
      posRest_step (sh.levs.getD i default).ht (sh.levs.getD i default).cnts.tail hR'' hm'' hT''
    refine ⟨_, _, _, st₃, _, _, h₃, caps, ps₃, acc₃, hR₃, (hW8.read _).congr (hn₃.trans hn''), hC, ?_, hm₃, hT₃⟩
    have hl : ps₃.length = (sh.levs.getD i default).cnts.sum := by
      simp only [hl₃, V.addPs, List.length_append, length_posList, List.length_nil, Nat.zero_add,
        headD_add_sum_tail]
    rw [hl]
    exact hok
  | «open» i =>
    simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hb, hpl⟩, hoc⟩, hok⟩ := hok
    subst hb
    rw [ps_item_open] at hT
    obtain ⟨ci, rows, rest, hci, ho, hT'⟩ := trun_query _ _ hT
    have hrest := openAll_rest _ _ ci ps body rest rows ho
    obtain ⟨hi, hci'⟩ := List.getElem?_eq_some_iff.mp hci
    obtain ⟨c1, c2, c3⟩ := hC i hi
    rw [hci'] at c1 c2 c3
    have hlb : (S6 sh vk dec).lb ci + 32 * (ci.ht - ci.lv) =
        (sh.levs.getD i default).lb + 32 * (sh.levs.getD i default).path := by
      show 8 * min (V.occL sh.levs ci.ht ci.wd) ci.wd + 32 * (ci.ht - ci.lv) = _
      rw [c1, c2, c3, hoc]; rfl
    rw [hlb, hpl] at hrest
    have hbuf : buf = [] := by rw [hR.buf]; simp
    refine ⟨p, o + (sh.levs.getD i default).t * ((sh.levs.getD i default).lb + 32 * (sh.levs.getD i default).path),
      0, st, buf, rest, _, caps, ps, _, ⟨?_, ?_, Nat.zero_le _, hR.fm, ?_, ?_⟩, hW.congr (nReads_query _ _), hC, hok,
      hm, hT'⟩
    · rw [hrest, hR.body, List.drop_drop]
    · rw [hbuf]; simp
    · rw [samples_query]; exact hR.len
    · rw [samples_query]; exact hR.hist

/-- **The walk**: along an accepting replay, the history's challenges are the chain's. -/
theorem walk_run (x : List UInt8) :
    ∀ (s : List V.Item) {p o b : ℕ} {st : Digest} {buf body : List UInt8} {h H : List Ev} {caps : List CapI}
      {ps : List ℕ} {acc : List V.Val},
    RS sh π L p o b st buf body h → CapsOK sh.levs caps → walkOK sh.levs s caps.length ps.length b = true →
    (msgs6 sh).drop p = msgsAux sh.levs s o b → RdW (S6 sh vk dec) h (V.widths s) →
    (S6 sh vk dec).trun L (V.PS.walk sh.levs s ps acc fun _ acc => .ret (dec x acc)) st buf caps body h =
      some (true, H) →
    ∀ j (hj : j < (samples H).length),
      ∃ a, fmAns (fsQ6 sh π) zeroDL L (j + 2) = some a ∧ (samples H)[j] = Lvm.FS.chalOf a
  | [], p, o, b, st, buf, body, h, H, caps, ps, acc, hR, _, _, _, _, hT => by
    rw [ps_walk_nil] at hT
    have hH := trun_ret _ _ hT
    subst hH
    exact hR.hist
  | it :: r, p, o, b, st, buf, body, h, H, caps, ps, acc, hR, hC, hok, hm, hW, hT => by
    rw [ps_walk_cons] at hT
    obtain ⟨p', o', b', st', buf', body', h', caps', ps', acc', hR', hW', hC', hok', hm', hT'⟩ :=
      item_step it r hR hC hok hm hW hT
    exact walk_run x r hR' hC' hok' hm' hW' hT'

end Inv

/-- **`chain6_spec` at a shape** whose walk has the static facts. -/
theorem chain6_spec_of (sh : Shape) (hw : walkOK sh.levs (sched6 sh) 0 0 0 = true) : Chain6Spec sh := by
  intro vk dec π L x body a₁ H hh h1 hT j hj _
  have hh' : V.hdr6 (toV sh) π = some (x, body) := hh
  have hb : body = π.data.toList.drop (hdrLen sh) := by
    rw [V.hdr6] at hh'
    by_cases hz : V.hdrLen (toV sh) ≤ π.size
    · rw [if_pos hz] at hh'
      simp only [Option.some.injEq, Prod.mk.injEq] at hh'
      exact hh'.2.symm
    · rw [if_neg hz] at hh'
      exact absurd hh' (by simp)
  have hR : RS sh π L 1 (hdrLen sh) 0 a₁ [] body [] :=
    ⟨hb, by simp, Nat.zero_le _, h1, rfl, fun j hj => absurd hj (by simp [samples])⟩
  exact walk_run (vk := vk) (dec := dec) x (sched6 sh) (caps := []) (ps := []) (acc := []) hR
    (fun k hk => absurd hk (by simp)) hw rfl (fun j => by simp [nReads]; rfl) hT j hj

end Lvm6.X

end

-- lvm6 EXF (DP6 §2 item 1, part 1): the accepting replay of any program that follows an operation list, read
-- against the chain scan's messages and the proof's bytes. New; the invariant is X3's `RS` (`Lvm6XChainRun`), the
-- induction LEN's `trun_len` (`Lvm6LenRun`), here over `Follows` instead of V1's walk.

/-!
# The replay's challenges and commitments, from its operations

X3's `chain6_spec` is about V1's walk; the composed program `prog6 Φ` only *follows* the walk's operations
(`prog6_sched`). Here the replay of any program `p` with `Follows p os` and `QLen t p`:

* **`opnB`**, **`msgsOp`**, **`capsOp`**, **`contigOp`**: the bytes of an opening, the chain's messages
  `(offset, length)` (as `msgsAux`), the caps `(ht, w, offset)`, and "every opening finds an empty buffer", walking
  `os` from π offset `o` with `b` buffered bytes (`opB`'s widths and shapes).
* **`ChainHist sh π L H`**: sample `j` of `H` is `chalOf` of chain position `j + 2`, inside the scan (`j + 2 < nCh6`).
* **`trun_front`**: an accepting replay from `RS` ends with `ChainHist`, and its commitments are the ones before
  followed by `capsOp`'s caps, each the word `wordOf L (capI ht w (π.drop o))` of the cap at its offset.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)

/-! ## The walk over operations -/

/-- The source of a replayed event. -/
inductive Src
  | rd (off w : ℕ)
  | smp (p : ℕ)
  | cap
  | opn
  deriving DecidableEq, Inhabited

section Walk

variable (cO oc : ℕ → ℕ → ℕ) (t : ℕ → ℕ)

/-- The bytes the openings of commitment `i` take (`opB`'s term). -/
def opnB (cs : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ :=
  match cs[i]? with
  | some (ht, w, lv) => t i * (8 * min (oc ht w) w + 32 * (ht - lv))
  | none => 0

/-- **The chain's messages** of an operation list: one `(o − b, b)` per draw. -/
def msgsOp : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ → List Op → List (ℕ × ℕ)
  | _, _, _, _, [] => []
  | cs, ws, o, b, .rd :: os => msgsOp cs ws.tail (o + ws.getD 0 8) (b + ws.getD 0 8) os
  | cs, ws, o, b, .smp :: os => (o - b, b) :: msgsOp cs ws o 0 os
  | cs, ws, o, b, .cap ht w :: os =>
    msgsOp (cs ++ [(ht, w, cO ht w)]) ws (o + 32 * 2 ^ cO ht w) (b + 32 * 2 ^ cO ht w) os
  | cs, ws, o, b, .opn i :: os => msgsOp cs ws (o + opnB oc t cs i) b os

/-- **The caps** of an operation list: `(ht, w, π offset)` each. -/
def capsOp : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → List Op → List (ℕ × ℕ × ℕ)
  | _, _, _, [] => []
  | cs, ws, o, .rd :: os => capsOp cs ws.tail (o + ws.getD 0 8) os
  | cs, ws, o, .smp :: os => capsOp cs ws o os
  | cs, ws, o, .cap ht w :: os => (ht, w, o) :: capsOp (cs ++ [(ht, w, cO ht w)]) ws (o + 32 * 2 ^ cO ht w) os
  | cs, ws, o, .opn i :: os => capsOp cs ws (o + opnB oc t cs i) os

/-- **Every opening finds an empty buffer.** -/
def contigOp : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → List Op → Bool
  | _, _, _, [] => true
  | cs, ws, b, .rd :: os => contigOp cs ws.tail (b + ws.getD 0 8) os
  | cs, ws, _, .smp :: os => contigOp cs ws 0 os
  | cs, ws, b, .cap ht w :: os => contigOp (cs ++ [(ht, w, cO ht w)]) ws (b + 32 * 2 ^ cO ht w) os
  | cs, ws, b, .opn _ :: os => b == 0 && contigOp cs ws b os

/-- **The source of each event** of the replay: a read's π offset and width, a draw's chain position. -/
def srcsOp : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ → List Op → List Src
  | _, _, _, _, [] => []
  | cs, ws, o, P, .rd :: os => .rd o (ws.getD 0 8) :: srcsOp cs ws.tail (o + ws.getD 0 8) P os
  | cs, ws, o, P, .smp :: os => .smp (P + 1) :: srcsOp cs ws o (P + 1) os
  | cs, ws, o, P, .cap ht w :: os => .cap :: srcsOp (cs ++ [(ht, w, cO ht w)]) ws (o + 32 * 2 ^ cO ht w) P os
  | cs, ws, o, P, .opn i :: os => .opn :: srcsOp cs ws (o + opnB oc t cs i) P os

end Walk

/-- **An event and its source**: a read is the scheme's scalar of its bytes of π, a draw the challenge of the chain's
answer at its position. -/
def EvSrc (S : Scheme) (sh : Shape) (π : Proof) (L : Log) : Src → Ev → Prop
  | .rd off w, .read x => x = S.decE ((π.data.toList.drop off).take w)
  | .smp p, .sample c => ∃ a, fmAns (fsQ6 sh π) zeroDL L p = some a ∧ c = Lvm.FS.chalOf a
  | .cap, .commit _ _ _ => True
  | .opn, .query _ => True
  | _, _ => False

/-- **A returning run of a following program has one event per operation.** -/
theorem after_length {α : Type} (p : VerifierProgram α) :
    ∀ {os : List Op} {l : List Ev} {a : α}, Follows p os → p.after l = some (.ret a) → l.length = os.length := by
  induction p with
  | ret r =>
    intro os l a hF h
    have hos : os = [] := hF
    subst hos
    cases l with
    | nil => rfl
    | cons e es => cases e <;> simp [VerifierProgram.after] at h
  | fail =>
    intro os l a _ h
    cases l with
    | nil => simp [VerifierProgram.after] at h
    | cons e es => cases e <;> simp [VerifierProgram.after] at h
  | grind _ _ _ => intro _ _ _ hF; exact hF.elim
  | read k ih =>
    intro os l a hF h
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o os =>
      cases l with
      | nil => simp [VerifierProgram.after] at h
      | cons e es =>
        cases e <;> simp [VerifierProgram.after] at h
        rename_i x
        simpa using ih x (h2 x) h
  | sample k ih =>
    intro os l a hF h
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o os =>
      cases l with
      | nil => simp [VerifierProgram.after] at h
      | cons e es =>
        cases e <;> simp [VerifierProgram.after] at h
        rename_i x
        simpa using ih x (h2 x) h
  | commit ht w k ih =>
    intro os l a hF h
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o os =>
      cases l with
      | nil => simp [VerifierProgram.after] at h
      | cons e es =>
        cases e <;> simp [VerifierProgram.after] at h
        simpa using ih h2 h.2
  | query i ps k ih =>
    intro os l a hF h
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o os =>
      cases l with
      | nil => simp [VerifierProgram.after] at h
      | cons e es =>
        cases e <;> simp [VerifierProgram.after] at h
        rename_i x
        simpa using ih x (h2 x) h

/-- **The history's challenges are the scan's chain**, inside the scan's targets. -/
def ChainHist (sh : Shape) (π : Proof) (L : Log) (H : List Ev) : Prop :=
  ∀ j (hj : j < (samples H).length), ∃ a, fmAns (fsQ6 sh π) zeroDL L (j + 2) = some a ∧
    (samples H)[j] = Lvm.FS.chalOf a ∧ j + 2 < nCh6 sh

theorem commits_snoc (h : List Ev) (e : Ev) :
    commits (h ++ [e]) = commits h ++ commits [e] := by
  induction h with
  | nil => simp [commits]
  | cons e' h ih => cases e' <;> simp [commits, ih]

/-- The commitment record of a cap at π offset `o`, as the history holds it. -/
def capEnt (S : Scheme) (L : Log) (π : Proof) (c : ℕ × ℕ × ℕ) : ℕ × ℕ × LeanVM.Protocol.Compile.Word :=
  (c.1, c.2.1, S.wordOf L (S.capI c.1 c.2.1 (π.data.toList.drop c.2.2)))

/-! ## The induction -/

/-- **The replay of a following program**: from `RS` at chain position `P` (π offset `o`, `b` buffered bytes),
with the messages still to come those of `os`, an accepting replay's history has the chain's challenges and
its commitments are `capsOp`'s caps. -/
theorem trun_front (S : Scheme) (hc : ∀ a, S.chal a = Lvm.FS.chalOf a) (sh : Shape) (π : Proof) (L : Log)
    (t : ℕ → ℕ) :
    ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List ℕ) (P o b : ℕ) (st : Digest) (buf : List UInt8)
      (caps : List CapI) (body : List UInt8) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (nReads h + k) = ws.getD k 8) →
    RS sh π L P o b st buf body h → P ≤ (msgs6 sh).length →
    (msgs6 sh).drop P = msgsOp S.capOf S.occ t (caps.map shp) ws o b os →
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
    exact ⟨a, ha1, ha2, by simp only [nCh6]; omega⟩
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
      have hR' : RS sh π L P (o + ps.length * (S.lb ci + 32 * (ci.ht - ci.lv))) 0 st buf rest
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

end Lvm6.X
