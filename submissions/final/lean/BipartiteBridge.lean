-- MCHG-Merkle (`28/26/25/24/23 B` height-graded truncation, `hdr5` odd-length domain separation)
-- bridge for Step-16 `1-SP` (`T0-3L-S6D4-Mid`, `M_32 = 21`, `ht = [25, 24, 24]`, `schemeB16`):
-- `sepChainIdx`, `rowsBMchg`, `front_histB_mchg`, `noMerkleFS_schemeB16`, `mchgProgOK_schemeB16`,
-- `SameNQ` transport, and `notStateHit_of_notFullBad` — ZERO legacy 3L / P17 / Pure-Leaf_16 imports!
import BipartiteRead
import BipartiteVReplay
import Lvm6XBHist
import CombinedEnd

set_option autoImplicit false

namespace Lvm6.BipBridge

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Snd (schemeB16 atS_schemeB16)
open Lvm6.Params17BS (mchgDrawC mchgDrawKq queryT)
open Lvm6.Whir (drawDig)
open scoped NNReal ENNReal

private theorem kOfBytes_decLE_b (b : List UInt8) : Lvm.FS.kOfBytes b = decLE (b.take 8) := by
  have hlt : ofLE (b.take 8) < 2 ^ 64 := (RecursionFast.ofLE_lt _).trans_le (by
    rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by simp))
  unfold Lvm.FS.kOfBytes decLE
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toWord hlt, Lvm6.X.ofLE_take, ← Fin.sum_univ_eq_sum_range (fun i => (b.getD i 0).toNat * 256 ^ i)]
  simp only [BitVec.toNat_ofFin, Fin.val_cast, finFunctionFinEquiv_apply]
  rfl

/-! ## 1. Basic `FullBad`, `trunBip`, `ExBip`, and `openAllBip_rest` helpers -/

theorem notStateHit_of_notFullBad {L : Log} (h : ¬ FullBad L) : ¬ StateHit L := by
  rintro ⟨i, j, hij, hj, hs⟩
  refine not_inWins_of_not_fullBad h hij (List.getElem?_eq_getElem (by omega))
    (List.getElem?_eq_getElem hj) ?_
  unfold stateIn at hs
  split_ifs at hs with hc
  refine ⟨hc.2, 0, Lvm.FS.mem_refOffsets_zero _, by omega, ?_⟩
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

theorem openOneBip_rest_mchg (tree : ℕ) (ci : CapI) (p : ℕ) (body rest : List UInt8) (row : List K)
    (h : (openOneBip S .mchg tree ci p body).runLog L = some (some (row, rest))) :
    rest = body.drop (S.lb ci + 32 * (ci.ht - ci.lv)) := by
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

theorem openAllBip_rest_mchg (tree : ℕ) (ci : CapI) :
    ∀ (ps : List ℕ) (body rest : List UInt8) (rows : List (List K)),
    (openAllBip S .mchg tree ci ps body).runLog L = some (some (rows, rest)) →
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
    cases h1 : (openOneBip S .mchg tree ci p body).runLog L with
    | none => simp [h1] at h
    | some r =>
      rw [h1, Option.bind_some] at h
      rcases r with _ | ⟨row, rest₁⟩
      · simp [OProg.runLog] at h
      · simp only at h
        rw [OProgFacts.runLog_bind] at h
        cases h2 : (openAllBip S .mchg tree ci ps rest₁).runLog L with
        | none => simp [h2] at h
        | some r' =>
          rw [h2, Option.bind_some] at h
          rcases r' with _ | ⟨rs, rest₂⟩
          · simp [OProg.runLog] at h
          · simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.2, ih rest₁ rest₂ rs h2, openOneBip_rest_mchg S L tree ci p body rest₁ row h1,
              List.drop_drop, List.length_cons]
            congr 1; ring

end TrunBip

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

/-! ## 2. Shape-B MCHG-Merkle history (`sepChainIdx`, `rowsBMchg`, `front_histB_mchg`) -/

/-- Exact FS chain position of the bind (`.smp`) query immediately following commitment `i ∈ {0, 1, 2}`
at Step-16 `1-SP` (`T0-3L-S6D4-Mid`, `M_32 = 21`, `nChB = 324`). -/
def sepChainIdx : ℕ → ℕ
  | 0 => 2
  | 1 => 237
  | _ => 283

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

/-- Every `.cap` in `os` is followed by `.smp` or `.rd :: .smp` (the latter for `commitB`). -/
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
    capSepOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) XB.tPB [] (V.widths (sched6B P17B)) 840 1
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
      have hrest := openAllBip_rest_mchg S L i ci ps body rest rows ho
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

variable (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

theorem capEntB_mchg (x : List UInt8) (L : Log) (π : Proof) {i : ℕ} (hi : i < 3) :
    capEntMchg ((schemeB16 vk P₂ ok₂).atS x) L π
        (XB.htB i, XB.zpB i + XB.occB i, 8 * (XB.capWB i - 5), sepChainIdx i, i) =
      (XB.htB i, XB.zpB i + XB.occB i,
        fun p => List.replicate (XB.zpB i) 0 ++
          rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB π) zeroDL L (sepChainIdx i)).getD default)))
            (XB.capB π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := XB.levDB hi
  have hcO' : ((schemeB16 vk P₂ ok₂).atS x).capOf (XB.htB i) (XB.zpB i + XB.occB i) = 0 := hcO
  have hoc' : ((schemeB16 vk P₂ ok₂).atS x).occ (XB.htB i) (XB.zpB i + XB.occB i) = XB.occB i := hoc
  have hH : XB.htB i = mchgTreeHt i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
  have hHpos : 0 < XB.htB i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
  have hci : ((schemeB16 vk P₂ ok₂).atS x).capI (XB.htB i) (XB.zpB i + XB.occB i)
      (π.data.toList.drop (8 * (XB.capWB i - 5))) = ⟨XB.htB i, XB.zpB i + XB.occB i, 0, XB.capB π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [XB.digestsOf_capOf6B]; rfl
  simp only [capEntMchg, hci]
  congr 2
  funext p
  have hdec : ∀ b : List UInt8, ((schemeB16 vk P₂ ok₂).atS x).decK (b.take 8) = decLE (b.take 8) := fun b => by
    show Lvm.FS.kOfBytes (b.take 8) = decLE (b.take 8)
    rw [kOfBytes_decLE_b, List.take_take, Nat.min_self]
  rw [← projectedRowMchg_eq_wordOfMchg ((schemeB16 vk P₂ ok₂).atS x) hi hH hHpos hdec hoc',
    rowsBMchg, projectedRowMchg, projectedRowMchg, List.replicate_zero, List.nil_append]

theorem exBip_runB {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExBip (schemeB16 vk P₂ ok₂) (fun _ => .mchg) (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take 840 ∧ ∃ a₁, fmAns (XB.fsQB π) zeroDL L 1 = some a₁ ∧
      trunBip ((schemeB16 vk P₂ ok₂).atS x) .mchg L (P₂ x) a₁ [] []
        (π.data.toList.drop 840) [] = some (true, h) := by
  unfold ExBip at hE
  have hh : (schemeB16 vk P₂ ok₂).hdr π = if Lvm6.Cert.isB π then V.hdr6 (toVB P17B) π else none := rfl
  rw [hh] at hE
  split_ifs at hE with hbis
  by_cases hs : V.hdrLen (toVB P17B) ≤ π.size
  · rw [V.hdr6, ite_eq_left hs] at hE
    dsimp only at hE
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
    have h1' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ (e₀.2.toList ++ π.data.toList.take 840))) = some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, ite_eq_right hs] at hE; cases hE

theorem segLens_P17B_levsB_ok :
    (segLensOp (V.capOfL (levsB P17B)) (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  decide +kernel

theorem front_histB_mchg {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hnd : (L.map Prod.snd).Nodup)
    (hF : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen XB.tPB (P₂ x))
    (hE : ExBip (schemeB16 vk P₂ ok₂) (fun _ => .mchg) (fun _ x h => (x, h)) c π L = some (x, h)) :
    (∀ i < 3, ∃ aSep, fmAns (XB.fsQB π) zeroDL L (sepChainIdx i) = some aSep ∧
      L.findIdx? (fun e => decide (qTag e.1 = 3 ∧ e.2 = aSep)) = some (sepIdxOf L aSep) ∧
      sepIdxOf L aSep < L.length) ∧
    XB.ChainHistB π L h ∧
      commits h = (List.range 3).map (fun i =>
        (XB.htB i, XB.zpB i + XB.occB i,
          fun p => List.replicate (XB.zpB i) 0 ++
            rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB π) zeroDL L (sepChainIdx i)).getD default)))
              (XB.capB π i) p)) ∧
      List.Forall₂ (XB.EvSrcB ((schemeB16 vk P₂ ok₂).atS x) π L) XB.srcsB h := by
  obtain ⟨-, a₁, hfm, hT⟩ := exBip_runB vk P₂ ok₂ hE
  have hR : XB.RSB π L 1 840 0 a₁ [] (π.data.toList.drop 840) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨hm, hct, -, -⟩ := XB.frontDB
  have hw : ∀ k, ((schemeB16 vk P₂ ok₂).atS x).rw (Lvm.FS.nReads [] + k) =
      (V.widths (sched6B P17B)).getD k 8 := fun k => by
    rw [atS_schemeB16, Lvm.FS.nReads_nil, Nat.zero_add]; rfl
  obtain ⟨hc, esep, hcm, evs, he1, he2⟩ := trunBip_frontB_mchg ((schemeB16 vk P₂ ok₂).atS x) (fun _ => rfl)
    π L hnd XB.tPB (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) (V.widths (sched6B P17B))
    1 840 0 a₁ [] [] _ [] h hF hQ hw hR (by simp [XB.msgsB]) hm hct capNextSmp_P17B_ok segLens_P17B_levsB_ok hT
  have hcaps' : capSepOp ((schemeB16 vk P₂ ok₂).atS x).capOf ((schemeB16 vk P₂ ok₂).atS x).occ XB.tPB
      (([] : List CapI).map shp) (V.widths (sched6B P17B)) 840 1 (opsOf (levsB P17B) (sched6B P17B)) =
      (List.range 3).map (fun i => (XB.htB i, XB.zpB i + XB.occB i, 8 * (XB.capWB i - 5), sepChainIdx i, i)) :=
    capSepB_ok
  refine ⟨fun i hi => ?_, hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  · have hmem : (XB.htB i, XB.zpB i + XB.occB i, 8 * (XB.capWB i - 5), sepChainIdx i, i) ∈
        capSepOp ((schemeB16 vk P₂ ok₂).atS x).capOf ((schemeB16 vk P₂ ok₂).atS x).occ XB.tPB
          (([] : List CapI).map shp) (V.widths (sched6B P17B)) 840 1 (opsOf (levsB P17B) (sched6B P17B)) := by
      rw [hcaps']; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    exact esep _ hmem
  · rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append, hcaps', List.map_map]
    refine List.map_congr_left fun i hi => ?_
    exact capEntB_mchg vk P₂ ok₂ x L π (List.mem_range.1 hi)

end ShapeBMchg

/-! ## 3. Static FS-vs-Merkle disjointness (`noMerkleFS_schemeB16`) -/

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

theorem hdr6B_length {π : Proof} {x body : List UInt8} (e : V.hdr6 (toVB P17B) π = some (x, body)) :
    x.length = 840 := by
  unfold V.hdr6 at e
  split at e
  · rename_i hs
    have h1 := (Prod.mk.inj (Option.some.inj e)).1
    rw [← h1, List.length_take]
    change min 840 π.data.size = 840
    have hsz : π.size = π.data.size := rfl
    have hlen : V.hdrLen (toVB P17B) = 840 := rfl
    omega
  · cases e

/-- **Exact FS-vs-Merkle query-length disjointness** for `schemeB16` under `fun _ => .mchg`. -/
theorem noMerkleFS_schemeB16 (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hF2 : ∀ x, Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) :
    NoMerkleFS (schemeB16 vk P₂ ok₂) (fun _ => .mchg) := by
  set S := schemeB16 vk P₂ ok₂
  have hInit : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true := fun x _ =>
    ⟨opsOf (levsB P17B) (sched6B P17B), V.widths (sched6B P17B), hF2 x,
      fun k => by rw [show (S.atS x) = S from atS_schemeB16 vk P₂ ok₂ x]; rfl,
      segLens_P17B_levsB_ok⟩
  intro L q hqtag
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, ⟨-, hm, -⟩⟩; cases hm
  · rintro ⟨i, I₀, msg, k, hs, hb, caps, ⟨hI, -⟩⟩
    exact absurd (isNodeP17_mode hI).2 (by decide)
  · rintro ⟨x, ⟨⟨π, body, hhdr⟩, -, r, a₀, -, rfl, -⟩⟩
    have hxlen : x.length = 840 := (Lvm6.Subfield32.Snd.isBH_of_hdr_schemeB16 hhdr).2
    have hsz : (S.seedQ a₀ x).size = 872 := by rw [Scheme.seedQ_size]; show 32 + x.length = 872; omega
    exact hqtag (by unfold qTag; rw [hsz]; decide)
  · rintro ⟨i, I₀, msg, k', h', caps', jcs', ⟨hI, ⟨qi, ai, -, rfl⟩, -, hb⟩⟩
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := isNodeMchg_follow_seg S (fun _ => .mchg) hInit hI
    obtain ⟨_, _, _, _, hseg⟩ := mchgBridge_follow_seg S L L.length hb hF₁ hrw₁
    rw [hseg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall₁
    have hsz : (toQ (ai.toList ++ msg)).size = 32 + msg.length := by simp [size_toQ]
    exact hqtag (by unfold qTag; rw [hsz]; exact hall₁.1)

/-- Vacuous `CommitsTagOK0` for pure-MCHG `schemeB16` (`mode = fun _ => .mchg`). -/
theorem commitsTagOK0_schemeB16 (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    ∀ x, ValidStmt (schemeB16 vk P₂ ok₂) x → (fun _ => BipMode.mchg) x = .tag228 →
      CommitsTagOK0 (schemeB16 vk P₂ ok₂) ((schemeB16 vk P₂ ok₂).P x) :=
  fun _ _ h => nomatch h

/-- Vacuous `CapCommitOK0` for pure-MCHG `schemeB16` (`mode = fun _ => .mchg`). -/
theorem capCommitOK0_schemeB16 (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    ∀ x, ValidStmt (schemeB16 vk P₂ ok₂) x → (fun _ => BipMode.mchg) x = .tag228 →
      ∀ h ht w k, ((schemeB16 vk P₂ ok₂).P x).Reachable h →
        ((schemeB16 vk P₂ ok₂).P x).after h = some (.commit ht w k) →
        ((schemeB16 vk P₂ ok₂).atS x).CapStepOK ht w k h :=
  fun _ _ h => nomatch h

/-! ## 4. Structural `MchgProgOK` proof for `Subfield32.Snd.P₂` (`schemeB16`) -/

section MchgProgOKProof

/-- Static check that every `.cap` followed by `.smp` occurs at a head-relative offset in `msgHeadOffsets`. -/
def capOffSmpOk (cO : ℕ → ℕ → ℕ) : List ℕ → ℕ → List Op → Bool
  | _, _, [] => true
  | ws, acc, .rd :: os => capOffSmpOk cO ws.tail (acc + ws.getD 0 8) os
  | ws, _, .smp :: os => capOffSmpOk cO ws 0 os
  | ws, acc, .cap ht w :: .smp :: os =>
      decide (acc ∈ Scheme.msgHeadOffsets) && capOffSmpOk cO ws (acc + 32 * 2 ^ cO ht w) (.smp :: os)
  | ws, acc, .cap ht w :: .rd :: .smp :: os =>
      capOffSmpOk cO ws (acc + 32 * 2 ^ cO ht w) (.rd :: .smp :: os)
  | _, _, .cap _ _ :: _ => false
  | ws, acc, .opn _ :: os => capOffSmpOk cO ws acc os

theorem capOffSmp_P17B_ok :
    capOffSmpOk (V.capOfL (levsB P17B)) (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B)) = true := by
  decide +kernel

private theorem msgOff_commit_mem_headOffsets {S : Scheme} :
    ∀ {p : VerifierProgram Bool} {os : List Op} {ws : List ℕ} {h : List Ev} {nr acc : ℕ}
      {ht w : ℕ} {k' : E → VerifierProgram Bool},
      Follows p os →
      (∀ j, S.rw (nr + j) = ws.getD j 8) →
      capOffSmpOk S.capOf ws acc os = true →
      p.after h = some (.commit ht w (.sample k')) →
      Scheme.msgOffsetSinceSample S.rw S.capBytes h nr acc ∈ Scheme.msgHeadOffsets := by
  intro p os ws h
  induction h generalizing p os ws with
  | nil =>
    intro nr acc ht w k' hF _ hok ha
    simp only [VerifierProgram.after, Option.some.injEq] at ha
    subst ha
    cases os with
    | nil => simp [Follows] at hF
    | cons o os =>
      have ho : o = .cap ht w := by simpa [Follows] using hF.1
      subst ho
      cases os with
      | nil => simp [Follows] at hF
      | cons o2 os2 =>
        have ho2 : o2 = .smp := by simpa [Follows] using hF.2.1
        subst ho2
        simp only [capOffSmpOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok.1
  | cons e rest ih =>
    intro nr acc ht w k' hF hrw hok ha
    cases p with
    | ret _ | fail => simp [VerifierProgram.after] at ha
    | grind _ _ => exact hF.elim
    | read kr =>
      cases e <;> simp [VerifierProgram.after] at ha
      cases os with
      | nil => simp [Follows] at hF
      | cons o os =>
        have ho : o = .rd := by simpa using hF.1
        subst ho
        simp only [capOffSmpOk] at hok
        have h0 : S.rw nr = ws.getD 0 8 := by simpa using hrw 0
        rw [Scheme.msgOffsetSinceSample, h0]
        refine ih (hF.2 _) (fun j => ?_) hok ha
        rw [Len.getD_tail, ← hrw (j + 1), Nat.add_assoc, Nat.add_comm 1 j]
    | sample ks =>
      cases e <;> simp [VerifierProgram.after] at ha
      cases os with
      | nil => simp [Follows] at hF
      | cons o os =>
        have ho : o = .smp := by simpa using hF.1
        subst ho
        simp only [capOffSmpOk] at hok
        rw [Scheme.msgOffsetSinceSample]
        exact ih (hF.2 _) hrw hok ha
    | commit ht0 w0 kc =>
      cases e <;> simp [VerifierProgram.after] at ha
      obtain ⟨⟨rfl, rfl⟩, ha⟩ := ha
      cases os with
      | nil => simp [Follows] at hF
      | cons o os =>
        have ho : o = .cap ht0 w0 := by simpa using hF.1
        subst ho
        have hcb : S.capBytes ht0 w0 = 32 * 2 ^ S.capOf ht0 w0 := rfl
        rw [Scheme.msgOffsetSinceSample, hcb]
        cases os with
        | nil => simp [capOffSmpOk] at hok
        | cons o2 os2 =>
          cases o2 with
          | smp =>
            simp only [capOffSmpOk, Bool.and_eq_true] at hok
            exact ih hF.2 hrw hok.2 ha
          | rd =>
            cases os2 with
            | nil => simp [capOffSmpOk] at hok
            | cons o3 os3 =>
              cases o3 with
              | smp =>
                simp only [capOffSmpOk] at hok
                exact ih hF.2 hrw hok ha
              | rd | cap _ _ | opn _ => simp [capOffSmpOk] at hok
          | cap _ _ | opn _ => simp [capOffSmpOk] at hok
    | query i ps kq =>
      cases e <;> simp [VerifierProgram.after] at ha
      cases os with
      | nil => simp [Follows] at hF
      | cons o os =>
        have ho : o = .opn i := by simpa using hF.1
        subst ho
        simp only [capOffSmpOk] at hok
        rw [Scheme.msgOffsetSinceSample]
        exact ih (hF.2 _) hrw hok ha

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

private theorem follows_drawN_ret {α : Type} :
    ∀ (k : ℕ) (f : List E → α), Follows (drawN k fun cs => .ret (f cs)) (List.replicate k .smp) := by
  intro k
  induction k with
  | zero => intro f; rfl
  | succ k ih => intro f; exact ⟨rfl, fun c => ih (fun cs => f (c :: cs))⟩

private theorem noCapOpn_sample {α : Type} {k : E → VerifierProgram α} (hk : ∀ c, NoCapOpn (k c)) :
    NoCapOpn (.sample k) :=
  ⟨fun l ht w kc h => by
    cases l with
    | nil => simp [VerifierProgram.after] at h
    | cons e l' => cases e <;> simp [VerifierProgram.after] at h; exact (hk _).noCommit l' ht w kc h,
   fun l i ps kc h => by
    cases l with
    | nil => simp [VerifierProgram.after] at h
    | cons e l' => cases e <;> simp [VerifierProgram.after] at h; exact (hk _).noQuery l' i ps kc h,
   fun l a h => by
    cases l with
    | nil => simp [VerifierProgram.after] at h
    | cons e l' => cases e <;> simp [VerifierProgram.after] at h; exact (hk _).retNC l' a h⟩

private theorem noCapOpn_read {α : Type} {k : E → VerifierProgram α} (hk : ∀ x, NoCapOpn (k x)) :
    NoCapOpn (.read k) :=
  ⟨fun l ht w kc h => by
    cases l with
    | nil => simp [VerifierProgram.after] at h
    | cons e l' => cases e <;> simp [VerifierProgram.after] at h; exact (hk _).noCommit l' ht w kc h,
   fun l i ps kc h => by
    cases l with
    | nil => simp [VerifierProgram.after] at h
    | cons e l' => cases e <;> simp [VerifierProgram.after] at h; exact (hk _).noQuery l' i ps kc h,
   fun l a h => by
    cases l with
    | nil => simp [VerifierProgram.after] at h
    | cons e l' => cases e <;> simp [VerifierProgram.after] at h; exact (hk _).retNC l' a h⟩

private theorem noCapOpn_grpT (T k : ℕ) : NoCapOpn (Lvm6.Whir.chalE2T.grpT T k) := by
  refine noCapOpn_bind (noCapOpn_read fun x => noCapOpn_ret x) fun _ => noCapOpn_sample fun c0 => ?_
  split_ifs
  · exact noCapOpn_of_follows (follows_drawN_ret k _) (by simp [noCapOpnB, List.all_replicate])
  · exact noCapOpn_fail

private theorem noCapOpn_roundsPT (T : ℕ) : ∀ j : ℕ, NoCapOpn (Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T T j)
  | 0 => noCapOpn_ret []
  | j + 1 =>
    noCapOpn_bind (noCapOpn_bind noCapOpn_readF fun _ => noCapOpn_bind noCapOpn_readF fun _ =>
      noCapOpn_bind noCapOpn_readF fun _ => noCapOpn_bind noCapOpn_readF fun _ =>
        noCapOpn_bind (noCapOpn_grpT T 1) fun _ => noCapOpn_ret _) fun _ =>
      noCapOpn_bind (noCapOpn_roundsPT T j) fun _ => noCapOpn_ret _

private theorem trailingSamples_append_nonSample (h₁ l₂ : List Ev)
    (hne : ∃ e ∈ l₂, ∀ c, e ≠ Ev.sample c) :
    trailingSamples (h₁ ++ l₂) = trailingSamples l₂ := by
  induction h₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | sample c =>
      simp only [List.cons_append, trailingSamples]
      rw [ite_eq_right]
      · exact ih
      · rw [List.all_eq_true]; push Not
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
  hCommit : ∀ h_pre l ht w k, (commits h_pre).length = n0 → (n0 = 0 → nReads h_pre = 0) →
    p.after l = some (.commit ht w k) →
    let i := (commits (h_pre ++ l)).length
    i < 3 ∧ ht = mchgTreeHt i ∧ V.capOfL (levsB P17B) ht w = 0 ∧
      8 * min (V.occL (levsB P17B) ht w) w = mchgLeafBytes i ∧
      ((∃ k', k = .sample k') ∨ (∃ k₁, k = .read k₁ ∧ nReads (h_pre ++ l) = 0 ∧ ∀ v, ∃ k₂, k₁ v = .sample k₂))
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
    {n0 : ℕ} (hp : NoCapOpn p) (hf : ∀ a, MchgSubOK (f a) n0) (hn0_pos : 0 < n0 := by omega) : MchgSubOK (p >>= f) n0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht w k hn0 _ ha
    rcases VerifierProgram.after_bind_cases f ha with ⟨q, hq, heq⟩ | ⟨a, l₁, l₂, rfl, h1, _, h2⟩
    · cases q with
      | ret a =>
        have hlen : (commits (h_pre ++ l)).length = n0 := by
          rw [VerifierProgram.commits_app, hp.retNC l a hq, List.append_nil]; exact hn0
        simpa using (hf a).hCommit (h_pre ++ l) [] ht w k hlen (fun h0 => by omega) (by simpa [VerifierProgram.after] using heq.symm)
      | commit ht' w' k' => exact absurd hq (hp.noCommit l ht' w' k')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · have hlen : (commits (h_pre ++ l₁)).length = n0 := by
        rw [VerifierProgram.commits_app, hp.retNC l₁ a h1, List.append_nil]; exact hn0
      simpa [List.append_assoc] using (hf a).hCommit (h_pre ++ l₁) l₂ ht w k hlen (fun h0 => by omega) h2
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
    (hsh : n0 < 3 ∧ ht = mchgTreeHt n0 ∧ V.capOfL (levsB P17B) ht wd = 0 ∧
      8 * min (V.occL (levsB P17B) ht wd) wd = mchgLeafBytes n0)
    (hf : ∀ u, MchgSubOK (f u) (n0 + 1)) :
    MchgSubOK (VerifierProgram.readCommitment ht wd >>= fun _ => Lvm6.Whir.chalE2T.sep >>= f) n0 := by
  have hProgEq : (VerifierProgram.readCommitment ht wd >>= fun _ => Lvm6.Whir.chalE2T.sep >>= f) =
      .commit ht wd (.sample fun _ => f ()) := by
    simp only [VerifierProgram.readCommitment, Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2, Lvm.E2V.e2Sep,
      VerifierProgram.sampleChallenge, Bind.bind, Pure.pure, VerifierProgram.bind]
  rw [hProgEq]
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k hn0 _ ha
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
            simpa [List.append_assoc] using (hf ()).hCommit (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c]) l'' ht' w' k hlen (fun h0 => by omega) ha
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

private theorem mchgSubOK_commit_grp {β : Type} (ht wd g k : ℕ)
    (f : List E2 → VerifierProgram β)
    (hsh : 0 < 3 ∧ ht = mchgTreeHt 0 ∧ V.capOfL (levsB P17B) ht wd = 0 ∧
      8 * min (V.occL (levsB P17B) ht wd) wd = mchgLeafBytes 0)
    (hf : ∀ z, MchgSubOK (f z) 1) :
    MchgSubOK (VerifierProgram.readCommitment ht wd >>= fun _ => grp6 g k >>= f) 0 := by
  let restOf : E → VerifierProgram β := fun c0 =>
    (if LeanVM.Protocol.Verifier.powOK g c0 then drawN k (fun cs => .ret (e2OfE c0 :: cs.map e2OfE)) else .fail) >>= f
  have hProgEq : (VerifierProgram.readCommitment ht wd >>= fun _ => grp6 g k >>= f) =
      .commit ht wd (.read fun _ => .sample restOf) := by
    simp only [VerifierProgram.readCommitment, grp6, draws6, VerifierProgram.readScalar,
      Bind.bind, VerifierProgram.bind, restOf]
  have hRestSub : ∀ c0, MchgSubOK (restOf c0) 1 := fun c0 => by
    refine mchgSubOK_bind_noCapOpn ?_ hf
    split_ifs
    · exact noCapOpn_of_follows (follows_drawN_ret k _) (by simp [noCapOpnB, List.all_replicate])
    · exact noCapOpn_fail
  rw [hProgEq]
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k' hn0 hz0 ha
    cases l with
    | nil =>
      simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.commit.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      rw [List.append_nil, hn0]
      exact ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2, Or.inr ⟨_, rfl, hz0 rfl, fun _ => ⟨restOf, rfl⟩⟩⟩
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
                have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.read x, Ev.sample c0])).length = 1 := by
                  rw [VerifierProgram.commits_app]; simp [commits, hn0]
                simpa [List.append_assoc] using (hRestSub c0).hCommit
                  (h_pre ++ [Ev.commit ht'' w'' W'', Ev.read x, Ev.sample c0]) l''' ht' w' k' hlen (fun h0 => by omega) ha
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
                have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.read x, Ev.sample c0])).length = 1 := by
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
  rw [ite_eq_left (by simp)]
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
  let Fv := Lvm6.Subfield32.Deployed.finB.Fv
  let cont : List E2 → VerifierProgram Bool := fun qv =>
    VerifierProgram.queryOpenings 2 (List.ofFn fun k : Fin 13 => (Lvm6.Whir.fPos Fv qv k : ℕ)) >>= fun rows =>
      if ∀ k, Lvm6.Subfield32.Deployed.finB.fv rs (Lvm6.Whir.fPos Fv qv) rows k =
          (Fv.fpoly s Lvm6.Whir.lane0).eval (Fv.dom (Lvm6.Whir.fPos Fv qv k)) then
        Lvm6.Subfield32.Deployed.finB.chk (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE 4 rs w)
          (Lvm6.Whir.foldsC 4 rs σ) s
      else VerifierProgram.fail
  change MchgSubOK (Lvm6.Whir.chalE2T.grpT (Lvm6.Params17BS.queryT.getD 2 0) 2 >>= cont) 3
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
  · intro h_pre l ht w' k _ _ ha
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
        obtain ⟨hc, x, c0, cs, hlen, hpow, rfl, rfl⟩ := grp6T_after_ret (Lvm6.Params17BS.queryT.getD 2 0) 2 hq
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
    (hsh : M.ht = mchgTreeHt (i + 1) ∧ V.capOfL (levsB P17B) M.ht M.wd = 0 ∧
      8 * min (V.occL (levsB P17B) M.ht M.wd) M.wd = mchgLeafBytes (i + 1))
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
  · intro h_pre l ht' w' k hn0 _ ha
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
          simpa [List.append_assoc] using (hAfterSub qv rows).hCommit (h_pre ++ l₁ ++ [Ev.query rows]) l₂' ht' w' k hlen (fun h0 => by omega) h2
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
  have hNoFrob : ∀ sp o, NoCapOpn (Lvm6.ProgB.frobEndB sp o) := fun sp o =>
    noCapOpn_bind
      (noCapOpn_bind (noCapOpn_read fun x => noCapOpn_ret x) fun _ =>
        noCapOpn_bind (noCapOpn_sample fun c => noCapOpn_ret c) fun c =>
          noCapOpn_bind (noCapOpn_require _) fun _ => noCapOpn_ret _) fun _ =>
      noCapOpn_bind (noCapOpn_readFs 31) fun _ => noCapOpn_ret _
  have hNoRg : ∀ fb cs, NoCapOpn (Lvm6.ProgB.ringPhaseB P17B fb cs) := fun fb cs =>
    noCapOpn_of_follows (Lvm6.ringPhaseB_follows P17B (levsB P17B) fb cs) (by decide +kernel)
  have hNoE2R : NoCapOpn Lvm.E2V.e2Read := noCapOpn_readF
  have hComEq : (Lvm6.ProgB.commitB >>= fun c =>
      Lvm6.SPB.spongeBodyB >>= fun sp =>
      Lvm6.PhB.typedProgB (V.iBdep (hdrView P17B x)).Ti0 (V.iBdep (hdrView P17B x)).Ti1
        (V.iBdep (hdrView P17B x)).pwA (V.iBdep (hdrView P17B x)).pwB (V.iBdep (hdrView P17B x)).acc >>= fun o =>
      Lvm6.ProgB.frobEndB sp o >>= fun fb =>
      VerifierProgram.require (1 + (c.1 :: c.2 :: Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o).length ≤ P17B.J₀) >>= fun _ =>
      Lvm6.ProgB.ringPhaseB P17B fb (c.1 :: c.2 :: Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o) >>= fun cl =>
      Lvm6.Subfield32.Deployed.whirPB cl) =
      (VerifierProgram.readCommitment 25 32 >>= fun _ =>
        grp6 (P17B.lvl 0).gOod (2 * P17B.M - 1) >>= fun z =>
        Lvm.E2V.e2Read >>= fun y => Lvm.E2V.e2Read >>= fun y' =>
        Lvm6.SPB.spongeBodyB >>= fun sp =>
        Lvm6.PhB.typedProgB (V.iBdep (hdrView P17B x)).Ti0 (V.iBdep (hdrView P17B x)).Ti1
          (V.iBdep (hdrView P17B x)).pwA (V.iBdep (hdrView P17B x)).pwB (V.iBdep (hdrView P17B x)).acc >>= fun o =>
        Lvm6.ProgB.frobEndB sp o >>= fun fb =>
        VerifierProgram.require (1 + (((fun pt => eqPt (z.take P17B.M) pt, y) ::
          (fun pt => eqPt (z.drop P17B.M) pt, y') ::
          Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o)).length ≤ P17B.J₀) >>= fun _ =>
        Lvm6.ProgB.ringPhaseB P17B fb
          ((fun pt => eqPt (z.take P17B.M) pt, y) ::
           (fun pt => eqPt (z.drop P17B.M) pt, y') ::
           Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o) >>= fun cl =>
        Lvm6.Subfield32.Deployed.whirPB cl) := by
    unfold Lvm6.ProgB.commitB
    have hRetBind : ∀ {α β : Type} (a : α) (f : α → VerifierProgram β),
        VerifierProgram.bind (.ret a) f = f a := fun _ _ => rfl
    simp only [Bind.bind, Pure.pure, VerifierProgram.bind_assoc, hRetBind]
    rfl
  rw [hComEq]
  refine mchgSubOK_commit_grp 25 32 (P17B.lvl 0).gOod (2 * P17B.M - 1) _
    ⟨by decide, rfl, by decide +kernel, by decide +kernel⟩ fun _ =>
      mchgSubOK_bind_noCapOpn hNoE2R fun _ =>
        mchgSubOK_bind_noCapOpn hNoE2R fun _ =>
          mchgSubOK_bind_noCapOpn hNoSp fun _ =>
            mchgSubOK_bind_noCapOpn hNoTy fun _ =>
              mchgSubOK_bind_noCapOpn (hNoFrob _ _) fun _ =>
                mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ =>
                  mchgSubOK_bind_noCapOpn (hNoRg _ _) fun cl => whirPB_subOK cl

end MchgProgOKProof

/-- **Full `MchgProgOK` structural certificate** for Step-16 `1-SP` (`schemeB16` with `Subfield32.Snd.P₂`). -/
theorem mchgProgOK_schemeB16 (vk : Digest) (ok₂ : Digest → List UInt8 → Bool) :
    MchgProgOK (schemeB16 vk Lvm6.Subfield32.Snd.P₂ ok₂) (fun _ => .mchg) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro x _ _ l b k h
    exact Lvm6.Whir.noGrind_after (@Follows.noGrind Bool (Lvm6.Subfield32.Snd.P₂ x) _ (Lvm6.Subfield32.Snd.followsP₂ x)) h
  · intro x _ _ h _ ht w k _ ha
    obtain ⟨h1, h2, h3, h4, h5⟩ := (P2_subOK x).hCommit [] h ht w k rfl (fun _ => rfl) ha
    simp only [List.nil_append] at h1 h2 h3 h4 h5
    refine ⟨h1, h2, h3, h4, ?_⟩
    rcases h5 with ⟨k', rfl⟩ | ⟨k₁, hk₁, hnr0, hnext⟩
    · refine Or.inl ⟨⟨k', rfl⟩, ?_⟩
      exact msgOff_commit_mem_headOffsets (S := (schemeB16 vk Lvm6.Subfield32.Snd.P₂ ok₂).atS x)
        (Lvm6.Subfield32.Snd.followsP₂ x)
        (fun j => by rw [atS_schemeB16 vk Lvm6.Subfield32.Snd.P₂ ok₂ x, Nat.zero_add]; rfl)
        capOffSmp_P17B_ok ha
    · refine Or.inr ⟨k₁, hk₁, ?_, hnext⟩
      rw [hnr0, atS_schemeB16 vk Lvm6.Subfield32.Snd.P₂ ok₂ x]
      show V.rwOf (sched6B P17B) 0 = 8
      decide
  · intro x _ _ h _ i ps k _ ha
    simpa using (P2_subOK x).hQuery [] h i ps k rfl ha
  · intro x _ _ h _ i ps k _ ha
    exact (P2_subOK x).hAfterQ h i ps k ha

/-! ## 5. `SameNQ` transport lemmas for Shape-B extraction & descent -/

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
    all_goals first | (subst he; exact ⟨rfl, ih⟩) | exact ih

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
  have hget : h₁[Lvm6.Whir.firstCommit h₂ + 44]?.map Lvm6.Whir.evVal =
      h₂[Lvm6.Whir.firstCommit h₂ + 44]?.map Lvm6.Whir.evVal := by
    rw [← List.getElem?_map, hm, List.getElem?_map]
  rw [hget]

theorem SameNQ.claim1B_eq {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Whir.claim1B h₁ = Lvm6.Whir.claim1B h₂ := by
  have hm := SameNQ.map_evVal hs
  have hf := SameNQ.firstCommit_eq hs
  unfold Lvm6.Whir.claim1B Lvm6.Whir.oodZB1 Lvm6.Whir.oodYB1
  rw [hf, List.map_take, List.map_drop, hm, ← List.map_drop, ← List.map_take]
  have hget : h₁[Lvm6.Whir.firstCommit h₂ + 45]?.map Lvm6.Whir.evVal =
      h₂[Lvm6.Whir.firstCommit h₂ + 45]?.map Lvm6.Whir.evVal := by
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

end Lvm6.BipBridge
