-- Shape B (`M_32 = 21`, `T0-3L-S6D4-Mid`): the replayed history of an accepting shape-B replay (`schemeB16`)
-- over unified 228-bit `Lvm.FS.Scheme`: its challenges are the chain's over `msgsB`, its three commitments
-- are the padded rows (`Multiproof.TruncatedMerkle.projectedRow`) at the caps `π` carries, and every event
-- is its source's.
import Lvm6XBRun
import PackedBundle0123
import Lvm6XFront
import ProjectedReadScheme
import CombinedEnd

/-!
# The history at shape B (unified 228-bit `TruncatedMerkle`)

* `capB`, `rowsB` (`projectedRow`), **`levDB`**, **`capEntB`** (via `projectedRow_wordOf6`).
* `fmAnsB_zero`, `fsQB_one`, **`ex_runB`**.
* `srcsB`, **`front_histB`**: `ChainHistB`, `commits h` = the three padded rows, `Forall₂ EvSrcB srcsB h`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open Lvm6.X
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open Lvm6.Subfield32.Snd (schemeB16 atS_schemeB16)
open Multiproof.TruncatedMerkle

private theorem kOfBytes_decLE_h (b : List UInt8) : Lvm.FS.kOfBytes b = decLE (b.take 8) := by
  have hlt : ofLE (b.take 8) < 2 ^ 64 := (RecursionFast.ofLE_lt _).trans_le (by
    rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by simp))
  unfold Lvm.FS.kOfBytes decLE
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toWord hlt, Lvm6.X.ofLE_take, ← Fin.sum_univ_eq_sum_range (fun i => (b.getD i 0).toNat * 256 ^ i)]
  simp only [BitVec.toNat_ofFin, Fin.val_cast, finFunctionFinEquiv_apply]
  rfl

theorem projectedRow_wordOf6B (S : Scheme) (hK : S.decK = Lvm.FS.kOfBytes) {ht lv z occ : ℕ}
    (hO : S.occ ht (z + occ) = occ) (L : Log) (cap : List Digest) (p : ℕ) :
    projectedRow ht lv z occ L cap p = S.wordOf L ⟨ht, z + occ, lv, cap⟩ p := by
  have hl : projectedRead (ht - lv) L cap (p % 2 ^ ht) = Scheme.leafBytes L ⟨ht, z + occ, lv, cap⟩ p := by
    simp only [projectedRead, Scheme.leafBytes, followPath_root, readFind]
    by_cases hz : ht - lv = 0
    · simp [hz, readFind, xFindA, Scheme.findA, xQb, Lvm.FS.qb, Option.map_bind]
    · have hp : 0 < ht - lv := Nat.pos_of_ne_zero hz
      simp [hz, hp, readFind, Scheme.findProjected, xQb, Lvm.FS.qb, Option.map_bind]
  rw [projectedRow, Scheme.wordOf, Scheme.padRow, hl, hK]
  show _ = padRowOf Lvm.FS.kOfBytes (z + occ) (S.occ ht (z + occ)) _
  rw [hO, padRowOf, Nat.min_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]
  simp only [xRowOf, rowOf, kOfBytes_decLE_h, List.take_take, Nat.min_self]

theorem digestsOf_capOf6B (π : Proof) (off lv : ℕ) :
    digestsOf ((π.data.toList.drop off).take (32 * 2 ^ lv)) (2 ^ lv) = capOf6 π off lv := by
  unfold digestsOf capOf6
  refine List.map_congr_left fun e he => ?_
  rw [List.mem_range] at he
  apply Vector.ext
  intro i hi
  simp only [dg, xWin, xDg, xQb, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_take]
  rw [ite_eq_left (by omega), Nat.add_assoc]

/-! ## The commitments -/

/-- Level `i`'s cap as π carries it at shape B. -/
def capB (π : Proof) (i : ℕ) : List Digest := capOf6 π (8 * (capWB i - 5)) (lvB i)

/-- Level `i`'s rows at shape B under the cap `cap` (unified 228-bit `projectedRow`). -/
def rowsB (i : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List LeanVM.Parameters.K :=
  projectedRow (htB i) (lvB i) 0 (occB i) L cap p

/-- Level `i`'s shape at shape B: cap level `lvB i`, `occB i` occupied words. -/
theorem levDB {i : ℕ} (hi : i < 3) : V.capOfL (levsB P17B) (htB i) (zpB i + occB i) = lvB i ∧
    V.occL (levsB P17B) (htB i) (zpB i + occB i) = occB i ∧ 5 ≤ capWB i := by
  have h := List.all_eq_true.1 frontDB.2.2.2 i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

section Sch

variable (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

/-- **The history's record of commitment `i`** at shape B: the leaf's words `rowsB` after `zpB i` zeros. -/
theorem capEntB (x : List UInt8) (L : Log) (π : Proof) {i : ℕ} (hi : i < 3) :
    capEnt ((schemeB16 vk P₂ ok₂).atS x) L π (htB i, zpB i + occB i, 8 * (capWB i - 5)) =
      (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsB i L (capB π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := levDB hi
  have hcO' : ((schemeB16 vk P₂ ok₂).atS x).capOf (htB i) (zpB i + occB i) = lvB i := hcO
  have hoc' : ((schemeB16 vk P₂ ok₂).atS x).occ (htB i) (zpB i + occB i) = occB i := hoc
  have hci : ((schemeB16 vk P₂ ok₂).atS x).capI (htB i) (zpB i + occB i)
      (π.data.toList.drop (8 * (capWB i - 5))) = ⟨htB i, zpB i + occB i, lvB i, capB π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6B]
    rfl
  simp only [capEnt, hci]
  congr 2
  funext p
  rw [← projectedRow_wordOf6B _ rfl hoc', rowsB, projectedRow, projectedRow, List.replicate_zero, List.nil_append]

/-! ## The replay `Ex` returns -/

theorem fmAnsB_zero (π : Proof) (L : Log) :
    fmAns (fsQB π) zeroDL L 0 = (L.find? fun e => e.1 = Lvm.FS.toQ V.q06).map Prod.snd := by
  simp only [fmAns, fsQB, ite_true]

/-- **The seed query**: the previous answer, then the header `π[0, 840)`. -/
theorem fsQB_one (π : Proof) (a : Digest) :
    fsQB π 1 a = Lvm.FS.toQ (a.toList ++ π.data.toList.take 840) := by
  have hm : msgB 1 = (0, 840) := rfl
  rw [fsQB, ite_eq_right (by decide), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, Lvm.FS.toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  rfl

/-- **`Ex` returns `(x, h)` after an accepting replay** from the seed's answer (chain position 1) on the body. -/
theorem ex_runB {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeB16 vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take 840 ∧ ∃ a₁, fmAns (fsQB π) zeroDL L 1 = some a₁ ∧
      ((schemeB16 vk P₂ ok₂).atS x).trun L (P₂ x) a₁ [] [] (π.data.toList.drop 840) [] = some (true, h) := by
  unfold Scheme.Ex at hE
  have hh : (schemeB16 vk P₂ ok₂).hdr π = if Cert.isB π then V.hdr6 (toVB P17B) π else none := rfl
  rw [hh] at hE
  split_ifs at hE with hB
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
    show ((fmAns (fsQB π) zeroDL L 0).bind fun st => (L.find? fun e => e.1 = fsQB π 1 st).map Prod.snd) = _
    rw [fmAnsB_zero]
    have h0' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ V.q06)) = some e₀ := h0
    rw [h0', Option.map_some, Option.bind_some, fsQB_one]
    have h1' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ (e₀.2.toList ++ π.data.toList.take 840))) =
        some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, ite_eq_right hs] at hE
    cases hE

/-! ## The history -/

/-- **The sources of the shape-B replay's events**, from π offset `840` and chain position 1. -/
def srcsB : List Src :=
  srcsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B)) 840 1
    (opsOf (levsB P17B) (sched6B P17B))

/-- **The replayed history at shape B**: its challenges are the chain's, its three commitments are the padded rows of
the three caps `π` carries, and every event is its source's (`srcsB`). -/
theorem front_histB {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂ x))
    (hE : (schemeB16 vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ChainHistB π L h ∧
      commits h = (List.range 3).map (fun i =>
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsB i L (capB π i) p)) ∧
      List.Forall₂ (EvSrcB ((schemeB16 vk P₂ ok₂).atS x) π L) srcsB h := by
  obtain ⟨-, a₁, hfm, hT⟩ := ex_runB vk P₂ ok₂ hE
  have hR : RSB π L 1 840 0 a₁ [] (π.data.toList.drop 840) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨hm, hct, hcaps, -⟩ := frontDB
  have hw : ∀ k, ((schemeB16 vk P₂ ok₂).atS x).rw (Lvm.FS.nReads [] + k) =
      (V.widths (sched6B P17B)).getD k 8 := fun k => by
    rw [atS_schemeB16, Lvm.FS.nReads_nil, Nat.zero_add]; rfl
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trun_frontB ((schemeB16 vk P₂ ok₂).atS x) (fun _ => rfl) π L tPB
    (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) (V.widths (sched6B P17B)) 1 840 0 a₁ [] [] _ [] h hF hQ hw hR
    (by simp [msgsB]) hm hct hT
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp ((schemeB16 vk P₂ ok₂).atS x).capOf ((schemeB16 vk P₂ ok₂).atS x).occ tPB
      (([] : List CapI).map shp) (V.widths (sched6B P17B)) 840 (opsOf (levsB P17B) (sched6B P17B)) =
      (List.range 3).map (fun i => (htB i, zpB i + occB i, 8 * (capWB i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => ?_
  exact capEntB vk P₂ ok₂ x L π (List.mem_range.1 hi)

end Sch

end Lvm6.XB
