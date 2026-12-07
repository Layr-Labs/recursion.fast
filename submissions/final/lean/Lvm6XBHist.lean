-- New for H6 (L2, shape B): the replayed history of an accepting shape-B replay (`schemeBU`): its challenges are the
-- chain's over `msgsB`, its four commitments are the padded rows the front reads (`readRowG` at the caps π carries),
-- and every event is its source's. The twin of `Lvm6FXGFront`'s `ex_run`/`capEnt6`/`front6_hist` over shape B's
-- schedule, for any shape-B program that follows `sched6B P17B`'s operations with `tPB` openings.
import Lvm6XBRun
import Lvm6UnionBSnd

/-!
# The history at shape B

* `capB`, `rowsB` (level `i`'s cap and rows at shape B), **`levDB`**, **`capEntB`**.
* `fsQB_one`, `fmAnsB_one`, `fmAnsB_zero`, **`ex_runB`**: `Ex` returns `(x, h)` after an accepting replay from the
  seed's answer (chain position 1) on the body.
* `srcsB`, **`front_histB`**: `ChainHistB`, `commits h` = the four padded rows, `Forall₂ EvSrcB srcsB h`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open Lvm6.X
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open Lvm6.Cert (schemeBU schemeU1)

/-! ## The commitments -/

/-- Level `i`'s cap as π carries it at shape B. -/
def capB (π : Proof) (i : ℕ) : List Digest := capOf6 π (8 * (capWB i - 5)) (lvG i)

/-- Level `i`'s rows at shape B under the cap `cap`. -/
def rowsB (i : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List LeanVM.Parameters.K :=
  readRowG (htB i) (lvG i) 0 (occB i) L cap p

/-- Level `i`'s shape at shape B: cap level `lvG i`, `occB i` occupied words. -/
theorem levDB {i : ℕ} (hi : i < 4) : V.capOfL (levsB P17B) (htB i) (zpB i + occB i) = lvG i ∧
    V.occL (levsB P17B) (htB i) (zpB i + occB i) = occB i ∧ 5 ≤ capWB i := by
  have h := List.all_eq_true.1 frontDB.2.2.2 i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

section Sch

variable (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

/-- **The history's record of commitment `i`** at shape B: the leaf's words `rowsB` after `zpB i` zeros. -/
theorem capEntB (x : List UInt8) (L : Log) (π : Proof) {i : ℕ} (hi : i < 4) :
    capEnt ((schemeBU Φ vk P₂ ok₂).atS x) L π (htB i, zpB i + occB i, 8 * (capWB i - 5)) =
      (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsB i L (capB π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := levDB hi
  have hcO' : ((schemeBU Φ vk P₂ ok₂).atS x).capOf (htB i) (zpB i + occB i) = lvG i := hcO
  have hoc' : ((schemeBU Φ vk P₂ ok₂).atS x).occ (htB i) (zpB i + occB i) = occB i := hoc
  have hci : ((schemeBU Φ vk P₂ ok₂).atS x).capI (htB i) (zpB i + occB i)
      (π.data.toList.drop (8 * (capWB i - 5))) = ⟨htB i, zpB i + occB i, lvG i, capB π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]
    rfl
  simp only [capEnt, hci]
  congr 2
  funext p
  rw [← readRowG_wordOf6 _ rfl hoc', rowsB, readRowG, readRowG, List.replicate_zero, List.nil_append]

/-! ## The replay `Ex` returns -/

theorem fmAnsB_zero (π : Proof) (L : Log) :
    fmAns (fsQB π) zeroDL L 0 = (L.find? fun e => e.1 = Lvm.FS.toQ V.q06).map Prod.snd := by
  simp only [fmAns, fsQB, if_pos]

/-- **The seed query**: the previous answer, then the header `π[0, 824)`. -/
theorem fsQB_one (π : Proof) (a : Digest) :
    fsQB π 1 a = Lvm.FS.toQ (a.toList ++ π.data.toList.take 824) := by
  have hm : msgB 1 = (0, 824) := rfl
  rw [fsQB, if_neg (by decide), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, Lvm.FS.toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  rfl

/-- **`Ex` returns `(x, h)` after an accepting replay** from the seed's answer (chain position 1) on the body. -/
theorem ex_runB {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeBU Φ vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take 824 ∧ ∃ a₁, fmAns (fsQB π) zeroDL L 1 = some a₁ ∧
      ((schemeBU Φ vk P₂ ok₂).atS x).trun L (P₂ x) a₁ [] [] (π.data.toList.drop 824) [] = some (true, h) := by
  unfold Scheme.Ex at hE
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
    show ((fmAns (fsQB π) zeroDL L 0).bind fun st => (L.find? fun e => e.1 = fsQB π 1 st).map Prod.snd) = _
    rw [fmAnsB_zero]
    have h0' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ V.q06)) = some e₀ := h0
    rw [h0', Option.map_some, Option.bind_some, fsQB_one]
    have h1' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ (e₀.2.toList ++ π.data.toList.take 824))) =
        some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, if_neg hs] at hE
    cases hE

/-! ## The history -/

/-- **The sources of the shape-B replay's events**, from π offset `824` and chain position 1. -/
def srcsB : List Src :=
  srcsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B)) 824 1
    (opsOf (levsB P17B) (sched6B P17B))

/-- **The replayed history at shape B**: its challenges are the chain's, its four commitments are the padded rows of
the four caps π carries, and every event is its source's (`srcsB`), for a program following `sched6B P17B`'s
operations with `tPB` openings. -/
theorem front_histB {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂ x))
    (hE : (schemeBU Φ vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ChainHistB π L h ∧
      commits h = (List.range 4).map (fun i =>
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsB i L (capB π i) p)) ∧
      List.Forall₂ (EvSrcB ((schemeBU Φ vk P₂ ok₂).atS x) π L) srcsB h := by
  obtain ⟨-, a₁, hfm, hT⟩ := ex_runB Φ vk P₂ ok₂ hE
  have hR : RSB π L 1 824 0 a₁ [] (π.data.toList.drop 824) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨hm, hct, hcaps, -⟩ := frontDB
  have hw : ∀ k, ((schemeBU Φ vk P₂ ok₂).atS x).rw (Lvm.FS.nReads [] + k) =
      (V.widths (sched6B P17B)).getD k 8 := fun k => by
    show max 1 (V.rwOf (sched6B P17B) (Lvm.FS.nReads [] + k)) = _
    rw [Nat.max_eq_right (V.rwOf_pos _ _), V.rwOf, Lvm.FS.nReads_nil, Nat.zero_add]
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trun_frontB ((schemeBU Φ vk P₂ ok₂).atS x) (fun _ => rfl) π L tPB
    (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) (V.widths (sched6B P17B)) 1 824 0 a₁ [] [] _ [] h hF hQ hw hR
    (by simp [msgsB]) hm hct hT
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp ((schemeBU Φ vk P₂ ok₂).atS x).capOf ((schemeBU Φ vk P₂ ok₂).atS x).occ tPB
      (([] : List CapI).map shp) (V.widths (sched6B P17B)) 824 (opsOf (levsB P17B) (sched6B P17B)) =
      (List.range 4).map (fun i => (htB i, zpB i + occB i, 8 * (capWB i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => ?_
  exact capEntB Φ vk P₂ ok₂ x L π (List.mem_range.1 hi)

end Sch

end Lvm6.XB
