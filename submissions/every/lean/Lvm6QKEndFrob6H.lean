/-
  Submodule 2A (`EV-HPQ2 + FROB6`): Frobenius-compatible Keccak input ends (`treeEndFrob6`,
  `spongeEndFrob6Multi`) and factored LoopIR `Q` slice-weight gadgets (`treeWtG`, `spWtMultiG`,
  `treeEndFrobG`, `spEndMultiFrobG`) with complete HAR proofs.

  Eliminates both `E(64)` slice openings (`-2,048 B` wire) and both `rotTabsG` (`8,192` E2 products)
  by contracting outer lane coefficients with `B` into sparse shift tables `D_hi / D_lo / D_S`
  before convolving with `A = eq(pos₀..₅)`, then handing `(pt, om, v)` directly to `Lvm6QCFrob6`.
-/
import Lvm6QKTreeH
import Lvm6FrobK

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Lvm6.QK.En.Frob6

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm.Q1 Lvm6.QK Lvm6.QK.En
open Lvm6 (Item rep rnd)
open Finset

variable {c : Ctx} {M : Mem}

/-! ## Frobenius input-end outputs and oracle programs (no `E(64)` reads!) -/

/-- Output of a Frobenius-mode Keccak input end: challenges `ϱ`, stack point `pt`,
64 slice weights `om`, and claim value `v` (fed directly into `Lvm6.FrobK.sliceB`). -/
structure EndFrobOut where
  ϱ : List E2
  pt : List E2
  om : List E2
  v : E2

/-- Cell tuple emitted by the Frobenius-mode input-end LoopIR gadgets. -/
structure EndFrobC where
  ϱ : List C2
  pt : List C2
  om : List C2
  v : C2

/-- Stream items of the tree input end under `FROB6`: 8 plain rounds ONLY (drops `[.E 64]`). -/
def treeEndFrobItems : List Item := rep 4 (rnd 2 2)

/-- Stream items of the multi-segment sponge input end under `FROB6`: 8 plain rounds ONLY (drops `[.E 64]`). -/
def spEndFrobItemsMulti : List Item := rep 8 (rnd 2 2)

/-- **Frobenius-mode tree input end** (zero-midstate no-RMFE `H(0)` §6.2 without `E(64)`):
runs 4 plain sumcheck rounds and outputs `(ϱ, pt, om, v)` where
`om[z] = treeWt (claim.point.getD (κ - 1) 0) (ϱ.getD 0 0) claim.weights (ϱ.drop 1) z`. -/
def treeEndFrob6 (κ : ℕ) (claim : KClaim E2) : VerifierProgram EndFrobOut :=
  sumcheckE2 gC2 (treeV' κ claim) 3 (List.replicate 4 none) >>= fun lv ↦
  let om := (List.range 64).map fun z ↦
    treeWt (claim.point.getD (κ - 1) 0) (lv.1.getD 0 0) claim.weights (lv.1.drop 1) z
  pure ⟨lv.1, claim.point.take (κ - 1) ++ lv.1 ++ [0], om, lv.2⟩

/-- **Frobenius-mode multi-segment sponge input end** (`D = 6, S = 4` without `E(64)`):
runs 8 plain sumcheck rounds and outputs `(ϱ, pt, om, v)` where `om[z] = spWtB(...) z`. -/
def spongeEndFrob6Multi (h : ℕ) (claim : KClaim E2) : VerifierProgram EndFrobOut :=
  sumcheckE2 gC2 claim.value 3 (List.replicate 8 none) >>= fun lv ↦
  let om := (List.range 64).map fun z ↦
    Lvm6.KB.spWtB (claim.point.drop h) claim.weights lv.1 z
  pure ⟨lv.1, claim.point.take h ++ lv.1, om, lv.2⟩

/-- Exact bridge to `Lvm6.FrobK.sliceB`: the slice bundle holds iff the weighted slice sum equals `en.v`. -/
theorem sliceB_holds_endFrob (M' : ℕ) (en : EndFrobOut) (q : Lvm6.Stack) :
    (Lvm6.FrobK.sliceB en.pt (fun z ↦ en.om.getD z 0) en.v).Holds M' q ↔
      ∑ z ∈ range 64, en.om.getD z 0 *
        (∑ x : Fin (2 ^ M'), Lvm6.eqPt en.pt (Lvm6.boolPt M' x) * Lvm6.bitE (q x) z) = en.v :=
  Lvm6.FrobK.sliceB_holds_iff M' en.pt (fun z ↦ en.om.getD z 0) en.v q

/-! ## Pure basis-vector & shift-table factorization algebra -/

/-- Standard basis vector `e_z` of length 64 over `E2`. -/
private def basis64 (z : ℕ) : List E2 :=
  (List.range 64).map fun j ↦ if j = z then (1 : E2) else 0

private theorem basis64_getD {z j : ℕ} (hj : j < 64) :
    (basis64 z).getD j 0 = if j = z then (1 : E2) else 0 := by
  simp [basis64, List.getD_eq_getElem?_getD, hj]

private theorem sum_basis64 (f : ℕ → E2) {z : ℕ} (hz : z < 64) :
    ∑ j ∈ range 64, f j * (basis64 z).getD j 0 = f z := by
  rw [Finset.sum_eq_single z]
  · rw [basis64_getD hz]; simp
  · intro j hj hne
    rw [basis64_getD (Finset.mem_range.mp hj)]; simp [hne]
  · intro h; exact (h (Finset.mem_range.mpr hz)).elim

private theorem rot_hi_basis64 (A : ℕ → E2) {z : ℕ} (hz : z < 64) (t : ℕ) :
    rotSumG (uHi (basis64 z)) A t = if z < 56 then A ((z + 8 + t) % 64) else 0 := by
  rw [rot_hi]
  by_cases h56 : z < 56
  · simp only [h56, ↓reduceIte]
    rw [Finset.sum_eq_single z]
    · rw [basis64_getD hz]; simp
    · intro i hi hne
      rw [basis64_getD (by have := Finset.mem_range.mp hi; omega)]; simp [hne]
    · intro h; exact (h (Finset.mem_range.mpr h56)).elim
  · simp only [h56, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hi56 := Finset.mem_range.mp hi
      have hne : i ≠ z := by omega
      rw [basis64_getD (by omega)]; simp [hne]

private theorem rot_lo_basis64 (A : ℕ → E2) {z : ℕ} (hz : z < 64) (t : ℕ) :
    rotSumG (uLo (basis64 z)) A t = if 56 ≤ z then A ((z - 56 + t) % 64) else 0 := by
  rw [rot_lo]
  by_cases h56 : 56 ≤ z
  · simp only [h56, ↓reduceIte]
    rw [Finset.sum_eq_single (z - 56)]
    · rw [show 56 + (z - 56) = z by omega, basis64_getD hz]; simp
    · intro i hi hne
      have hi8 := Finset.mem_range.mp hi
      have hne' : 56 + i ≠ z := by omega
      rw [basis64_getD (by omega)]; simp [hne']
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  · simp only [h56, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hi8 := Finset.mem_range.mp hi
      have hne' : 56 + i ≠ z := by omega
      rw [basis64_getD (by omega)]; simp [hne']

private theorem rot_s_basis64 (A : ℕ → E2) {z : ℕ} (hz : z < 64) (t : ℕ) :
    rotSumG (uS (basis64 z)) A t = A ((z + t) % 64) := by
  rw [rotSumG, sumF_map_range, Finset.sum_eq_single z]
  · rw [uS, basis64_getD hz]; simp
  · intro j hj hne
    rw [uS, basis64_getD (Finset.mem_range.mp hj)]; simp [hne]
  · intro h; exact (h (Finset.mem_range.mpr hz)).elim

private theorem laneForm_zero (B : List E2) (l : ℕ) : laneFormF B (fun _ ↦ (0 : E2)) l = 0 := by
  rw [laneForm_pairs]
  simp

private theorem lanePairs_snd_lt : ∀ l < 25, ∀ p ∈ lanePairs l, p.2 < 64 := by
  decide

/-- All `(laneIdx, BIdx)` pairs whose shift equals `t`, over the list of `(laneIdx, laneNum)` entries. -/
def shiftTerms (entries : List (ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) :=
  entries.flatMap fun e ↦
    ((lanePairs e.2).filter fun p ↦ p.2 == t).map fun p ↦ (e.1, p.1)

/-- The distinct shifts `t ∈ [0..63]` that actually appear in `entries`. -/
def activeShifts (entries : List (ℕ × ℕ)) : List ℕ :=
  (List.range 64).filter fun t ↦ !(shiftTerms entries t).isEmpty

private theorem sum_filter_shift (f : ℕ → E2) (B : List E2) (l : ℕ) (hl : l < 25) :
    (∑ t ∈ range 64, (((lanePairs l).filter fun p ↦ p.2 == t).map fun p ↦ B.getD p.1 0).sum * f t) =
      laneFormF B f l := by
  rw [laneForm_pairs]
  have hgen : ∀ (ps : List (ℕ × ℕ)), (∀ p ∈ ps, p.2 < 64) →
      ∑ t ∈ range 64, ((ps.filter fun p ↦ p.2 == t).map fun p ↦ B.getD p.1 0).sum * f t =
        (ps.map fun p ↦ B.getD p.1 0 * f p.2).sum := by
    intro ps hps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp : p.2 < 64 := hps p (by simp)
      have htail : ∀ q ∈ ps, q.2 < 64 := fun q hq ↦ hps q (by simp [hq])
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      have hsplit : ∀ t ∈ range 64,
          ((if (p.2 == t) = true then p :: ps.filter fun q ↦ q.2 == t
            else ps.filter fun q ↦ q.2 == t).map fun q ↦ B.getD q.1 0).sum * f t =
          (if p.2 = t then B.getD p.1 0 * f t else 0) +
          ((ps.filter fun q ↦ q.2 == t).map fun q ↦ B.getD q.1 0).sum * f t := fun t _ ↦ by
        by_cases h : p.2 = t
        · simp [h, add_mul]
        · simp [h]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih htail]
      congr 1
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_range.mpr hp)).elim
  exact hgen (lanePairs l) (lanePairs_snd_lt l hl)

private theorem sum_range64_shiftTerms (entries : List (ℕ × ℕ)) (hent : ∀ e ∈ entries, e.2 < 25)
    (cv : ℕ → E2) (B : List E2) (f : ℕ → E2) :
    (∑ t ∈ range 64, ((shiftTerms entries t).map fun p ↦ cv p.1 * B.getD p.2 0).sum * f t) =
      (entries.map fun e ↦ cv e.1 * laneFormF B f e.2).sum := by
  induction entries with
  | nil => simp [shiftTerms]
  | cons e es ih =>
    have he : e.2 < 25 := hent e (by simp)
    have hes : ∀ x ∈ es, x.2 < 25 := fun x hx ↦ hent x (by simp [hx])
    have hsplit : ∀ t ∈ range 64,
        ((shiftTerms (e :: es) t).map fun p ↦ cv p.1 * B.getD p.2 0).sum * f t =
        ((((lanePairs e.2).filter fun p ↦ p.2 == t).map fun p ↦ (e.1, p.1)).map
          fun p ↦ cv p.1 * B.getD p.2 0).sum * f t +
        ((shiftTerms es t).map fun p ↦ cv p.1 * B.getD p.2 0).sum * f t := fun t _ ↦ by
      simp only [shiftTerms, List.flatMap_cons, List.map_append, List.sum_append, add_mul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih hes, List.map_cons, List.sum_cons]
    congr 1
    have hl : ∀ t ∈ range 64,
        ((((lanePairs e.2).filter fun p ↦ p.2 == t).map fun p ↦ (e.1, p.1)).map
          fun p ↦ cv p.1 * B.getD p.2 0).sum * f t =
        cv e.1 * ((((lanePairs e.2).filter fun p ↦ p.2 == t).map fun p ↦ B.getD p.1 0).sum * f t) := by
      intro t _
      rw [List.map_map]
      have hmul : ∀ (ps : List (ℕ × ℕ)),
          (ps.map (fun p ↦ cv e.1 * B.getD p.1 0)).sum = cv e.1 * (ps.map fun p ↦ B.getD p.1 0).sum := by
        intro ps; induction ps with
        | nil => simp
        | cons p ps ihp => simp only [List.map_cons, List.sum_cons, ihp, mul_add]
      rw [show (fun x : ℕ × ℕ ↦ cv x.1 * B.getD x.2 0) ∘ (fun p : ℕ × ℕ ↦ (e.1, p.1)) =
            fun p : ℕ × ℕ ↦ cv e.1 * B.getD p.1 0 by rfl, hmul, mul_assoc]
    rw [Finset.sum_congr rfl hl, ← Finset.mul_sum, sum_filter_shift f B e.2 he]

/-- Core algebraic identity for shift-table contraction: contracting `c[e.1] * B[p1]` per active shift `t`
and then dotting with `f t` equals `Σ_{e ∈ entries} c[e.1] * laneFormF B f e.2`. -/
theorem sum_activeShifts (entries : List (ℕ × ℕ)) (hent : ∀ e ∈ entries, e.2 < 25)
    (cv : ℕ → E2) (B : List E2) (f : ℕ → E2) :
    ((activeShifts entries).map fun t ↦
        ((shiftTerms entries t).map fun p ↦ cv p.1 * B.getD p.2 0).sum * f t).sum =
      (entries.map fun e ↦ cv e.1 * laneFormF B f e.2).sum := by
  have hact : ((activeShifts entries).map fun t ↦
        ((shiftTerms entries t).map fun p ↦ cv p.1 * B.getD p.2 0).sum * f t).sum =
      ∑ t ∈ range 64, ((shiftTerms entries t).map fun p ↦ cv p.1 * B.getD p.2 0).sum * f t := by
    unfold activeShifts
    have hgen : ∀ (ts : List ℕ) (g : ℕ → E2),
        ((ts.filter fun t ↦ !(shiftTerms entries t).isEmpty).map g).sum =
          (ts.map fun t ↦ if (shiftTerms entries t).isEmpty then 0 else g t).sum := by
      intro ts g
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases h : (shiftTerms entries t).isEmpty <;> simp [ih]
    rw [hgen, lsum_range' (fun t : ℕ ↦ if (shiftTerms entries t).isEmpty then (0 : E2) else
      ((shiftTerms entries t).map fun p ↦ cv p.1 * B.getD p.2 0).sum * f t) 64]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    cases h : (shiftTerms entries t).isEmpty
    · simp
    · simp [List.isEmpty_iff.mp h]
  rw [hact, sum_range64_shiftTerms entries hent cv B f]

/-- Static entry lists for tree high (`o ∈ 0..7`, lane `o`), tree low (`o ∈ 0..7`, lane `o+1`),
and sponge (`l ∈ 0..24`, lane `l`). -/
def treeHiEntries : List (ℕ × ℕ) := (List.range 8).map fun o ↦ (o, o)
def treeLoEntries : List (ℕ × ℕ) := (List.range 8).map fun o ↦ (o, o + 1)
def spEntries : List (ℕ × ℕ) := (List.range 25).map fun l ↦ (l, l)

private theorem treeHiEntries_lt : ∀ e ∈ treeHiEntries, e.2 < 25 := by decide
private theorem treeLoEntries_lt : ∀ e ∈ treeLoEntries, e.2 < 25 := by decide
private theorem spEntries_lt : ∀ e ∈ spEntries, e.2 < 25 := by decide
private theorem shiftTerms_fst_lt {entries : List (ℕ × ℕ)} {N : ℕ}
    (hN : ∀ e ∈ entries, e.1 < N) (t : ℕ) {p : ℕ × ℕ} (hp : p ∈ shiftTerms entries t) : p.1 < N := by
  simp only [shiftTerms, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
  rcases hp with ⟨e, he, _, _, rfl⟩
  exact hN e he

private theorem treeHiEntries_fst : ∀ e ∈ treeHiEntries, e.1 < 8 := by decide
private theorem treeLoEntries_fst : ∀ e ∈ treeLoEntries, e.1 < 8 := by decide
private theorem spEntries_fst : ∀ e ∈ spEntries, e.1 < 25 := by decide

/-! ## LoopIR `BM` slice-weight gadgets (zero `rotTabsG`, zero `E(64)`) -/

/-- Build the sparse shift-coefficient table `D[t]` for each `t ∈ activeShifts entries`. -/
def buildShiftTabG (z : C2) (entries : List (ℕ × ℕ)) (cs bc : List C2) : BM (List (ℕ × C2)) :=
  mapB (fun t ↦
    g2Dot z ((shiftTerms entries t).map fun p ↦ (cs.getD p.1 z, bc.getD p.2 z)))
    (activeShifts entries) >>= fun ds ↦
  pure (List.zip (activeShifts entries) ds)

theorem hs_buildShiftTabG {z : C2} (hz : ev2 M z = 0) (entries : List (ℕ × ℕ))
    (cs bc : List C2) :
    Hs c M (buildShiftTabG z entries cs bc) fun tab ↦
      tab.map Prod.fst = activeShifts entries ∧
      tab.map (fun p ↦ ev2 M p.2) = (activeShifts entries).map fun t ↦
        ((shiftTerms entries t).map fun p ↦
          (cs.map (ev2 M)).getD p.1 0 * (bc.map (ev2 M)).getD p.2 0).sum := by
  unfold buildShiftTabG
  refine hs_bind (hsE_mapB
    (fun t ↦ g2Dot z ((shiftTerms entries t).map fun p ↦ (cs.getD p.1 z, bc.getD p.2 z)))
    (fun t ↦ ((shiftTerms entries t).map fun p ↦
      (cs.map (ev2 M)).getD p.1 0 * (bc.map (ev2 M)).getD p.2 0).sum)
    (activeShifts entries) fun t _ ↦ hs_mono (hsE_dot z _) fun r hr ↦ by
      rw [hr, hz, zero_add, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun p _ ↦ by
        simp only [Function.comp_apply, ev2_getDz hz])) fun ds hds ↦ hs_pure ?_
  have hlen : (activeShifts entries).length = ds.length := by
    have := congrArg List.length hds
    simp only [List.length_map] at this
    exact this.symm
  refine ⟨List.map_fst_zip (by omega), ?_⟩
  rw [show (fun p : ℕ × C2 ↦ ev2 M p.2) = ev2 M ∘ Prod.snd from rfl, ← List.map_map,
    List.map_snd_zip (by omega), hds]

private theorem ev2_dot_tab {z : C2} (_hz : ev2 M z = 0) (tab : List (ℕ × C2)) (ts : List ℕ)
    (dv : ℕ → E2) (ta : List C2) (A : ℕ → E2) (shift : ℕ → ℕ)
    (h1 : tab.map Prod.fst = ts) (h2 : tab.map (fun p ↦ ev2 M p.2) = ts.map dv)
    (hA : ∀ k, ev2 M (ta.getD k z) = A k) :
    ((tab.map fun p ↦ (p.2, ta.getD (shift p.1) z)).map fun e ↦ ev2 M e.1 * ev2 M e.2).sum =
      (ts.map fun t ↦ dv t * A (shift t)).sum := by
  induction tab generalizing ts with
  | nil => cases ts <;> simp at h1 ⊢
  | cons p ps ih =>
    cases ts with
    | nil => simp at h1
    | cons t ts =>
      simp only [List.map_cons, List.cons.injEq] at h1 h2
      simp only [List.map_cons, List.sum_cons, h1.1, h2.1, hA]
      rw [ih ts h1.2 h2.2]

/-- **Factored tree slice-weight gadget** (`omT[0..63]`): computes
`omT[z] = ml · treeWt rtop ϱtop (Lᵀ(prodWG A B)) (ϱ.drop 1) z` without reading `s` or running `rotTabsG`. -/
def treeWtG (z one : C2) (ta bc : List C2) (ml rtop : C2) (ϱ : List C2) : BM (List C2) :=
  g2EqTab z [one] (ϱ.drop 1) >>= fun te ↦
  g2One rtop >>= fun rtop1 ↦
  g2One (ϱ.getD 0 z) >>= fun ϱtop1 ↦
  g2Mul rtop1 ϱtop1 z >>= fun cP0 ↦
  g2Mul rtop (ϱ.getD 0 z) z >>= fun cL0 ↦
  g2Mul ml cP0 z >>= fun cP ↦
  g2Mul ml cL0 z >>= fun cL ↦
  g2Add cP cL >>= fun cPL ↦
  mapB (fun o ↦ g2Mul (if o < 4 then cPL else cP) (te.getD o z) z) (List.range 8) >>= fun co ↦
  buildShiftTabG z treeHiEntries co bc >>= fun tabHi ↦
  buildShiftTabG z treeLoEntries co bc >>= fun tabLo ↦
  mapB (fun zIdx ↦
    if zIdx < 56 then
      g2Dot z (tabHi.map fun p ↦ (p.2, ta.getD ((zIdx + 8 + p.1) % 64) z))
    else
      g2Dot z (tabLo.map fun p ↦ (p.2, ta.getD ((zIdx - 56 + p.1) % 64) z)))
    (List.range 64)

theorem hs_treeWtG {z one : C2} (hz0 : z.val M = 0) (hone : one.val M = 1)
    (ta bc : List C2) (a B : List E2)
    (hta : ta.map (ev2 M) = eqKernelF a) (hbc : bc.map (ev2 M) = B)
    (ml rtop : C2) (ϱ : List C2) (hϱ : ϱ.length = 4) :
    Hs c M (treeWtG z one ta bc ml rtop ϱ) fun om ↦
      om.map (ev2 M) = (List.range 64).map fun zIdx ↦
        ev2 M ml * treeWt (ev2 M rtop) (ev2 M (ϱ.getD 0 z))
          (linearTransposeF (prodWG (eqAtG a) B)) ((ϱ.map (ev2 M)).drop 1) zIdx := by
  have hz := ev2_of_zero hz0
  have hA : ∀ k, ev2 M (ta.getD k z) = eqAtG a k := fun k ↦ by rw [ev2_getDz hz, hta]; rfl
  have hϱs : ((ϱ.map (ev2 M)).drop 1).length = 3 := by simp [hϱ]
  unfold treeWtG
  refine hs_bind (hsE_eqTab hz0 hone _) fun te hte ↦
    hs_bind (hsE_one rtop) fun rtop1 hrtop1 ↦
    hs_bind (hsE_one (ϱ.getD 0 z)) fun ϱtop1 hϱtop1 ↦
    hs_bind (hsE_mul rtop1 ϱtop1 z) fun cP0 hcP0 ↦
    hs_bind (hsE_mul rtop (ϱ.getD 0 z) z) fun cL0 hcL0 ↦
    hs_bind (hsE_mul ml cP0 z) fun cP hcP ↦
    hs_bind (hsE_mul ml cL0 z) fun cL hcL ↦
    hs_bind (hsE_add cP cL) fun cPL hcPL ↦ ?_
  have hcP_eq : ev2 M cP = ev2 M ml * ((1 + ev2 M rtop) * (1 + ev2 M (ϱ.getD 0 z))) := by
    rw [hcP, hz, add_zero, hcP0, hz, add_zero, hrtop1, hϱtop1]
  have hcL_eq : ev2 M cL = ev2 M ml * (ev2 M rtop * ev2 M (ϱ.getD 0 z)) := by
    rw [hcL, hz, add_zero, hcL0, hz, add_zero]
  have hcPL_eq : ev2 M cPL = ev2 M cP + ev2 M cL := hcPL
  let cv : ℕ → E2 := fun o ↦
    (if o < 4 then ev2 M cP + ev2 M cL else ev2 M cP) *
      (eqKernelF ((ϱ.map (ev2 M)).drop 1)).getD o 0
  refine hs_bind (hsE_mapB _ cv (List.range 8) fun o _ ↦
    hs_mono (hsE_mul _ _ z) fun r hr ↦ by
      rw [hr, hz, add_zero, ev2_getDz hz, hte, List.map_drop]
      by_cases h4 : o < 4
      · simp only [h4, ↓reduceIte, cv, hcPL_eq]
      · simp only [h4, ↓reduceIte, cv]) fun co hco ↦
    hs_bind (hs_buildShiftTabG hz treeHiEntries co bc) fun tabHi ⟨hHi1, hHi2⟩ ↦
    hs_bind (hs_buildShiftTabG hz treeLoEntries co bc) fun tabLo ⟨hLo1, hLo2⟩ ↦ ?_
  have hco_getD : ∀ o < 8, (co.map (ev2 M)).getD o 0 = cv o := fun o ho ↦ by
    rw [hco, getD_range_map cv 0 ho]
  refine hsE_mapB _ _ (List.range 64) fun zIdx hzIdx ↦ ?_
  have hz64 : zIdx < 64 := List.mem_range.mp hzIdx
  have htsum := treeSum (eqAtG a) B (ev2 M rtop) (ev2 M (ϱ.getD 0 z))
    ((ϱ.map (ev2 M)).drop 1) (basis64 zIdx) hϱs
  rw [sum_basis64 _ hz64] at htsum
  have hcv_sum : ∀ (f : ℕ → E2),
      ((List.range 8).map fun o ↦ cv o * f o).sum =
      ev2 M ml * ((1 + ev2 M rtop) * (1 + ev2 M (ϱ.getD 0 z)) *
          ∑ o ∈ range 8, (eqKernelF ((ϱ.map (ev2 M)).drop 1)).getD o 0 * f o +
        ev2 M rtop * ev2 M (ϱ.getD 0 z) *
          ∑ o ∈ range 4, (eqKernelF ((ϱ.map (ev2 M)).drop 1)).getD o 0 * f o) := fun f ↦ by
    rw [lsum_range', ← sum_ite_lt (fun o ↦ (eqKernelF ((ϱ.map (ev2 M)).drop 1)).getD o 0 * f o)
      (show 4 ≤ 8 by omega)]
    rw [mul_add]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    simp only [cv, hcP_eq, hcL_eq]
    by_cases h4 : o < 4 <;> simp only [h4, ↓reduceIte] <;> ring
  by_cases h56 : zIdx < 56
  · simp only [h56, ↓reduceIte]
    refine hs_mono (hsE_dot z _) fun r hr ↦ ?_
    rw [hr, hz, zero_add]
    have hdot := ev2_dot_tab hz tabHi (activeShifts treeHiEntries) _ ta (eqAtG a)
      (fun t ↦ (zIdx + 8 + t) % 64) hHi1 hHi2 hA
    rw [hdot]
    have hcongr : ((activeShifts treeHiEntries).map fun t ↦
        ((shiftTerms treeHiEntries t).map fun p ↦
          (co.map (ev2 M)).getD p.1 0 * (bc.map (ev2 M)).getD p.2 0).sum *
          eqAtG a ((zIdx + 8 + t) % 64)).sum =
      ((activeShifts treeHiEntries).map fun t ↦
        ((shiftTerms treeHiEntries t).map fun p ↦ cv p.1 * B.getD p.2 0).sum *
          eqAtG a ((zIdx + 8 + t) % 64)).sum := by
      refine congrArg List.sum (List.map_congr_left fun t _ ↦ congrArg (· * _) (congrArg List.sum ?_))
      refine List.map_congr_left fun p hp ↦ ?_
      rw [hco_getD p.1 (shiftTerms_fst_lt treeHiEntries_fst t hp), hbc]
    rw [hcongr, sum_activeShifts treeHiEntries treeHiEntries_lt cv B (fun t ↦ eqAtG a ((zIdx + 8 + t) % 64))]
    have hxf : ∀ o, XF (eqAtG a) B (basis64 zIdx) o =
        laneFormF B (fun t ↦ eqAtG a ((zIdx + 8 + t) % 64)) o := fun o ↦ by
      unfold XF
      have h1 : rotSumG (uHi (basis64 zIdx)) (eqAtG a) = fun t ↦ eqAtG a ((zIdx + 8 + t) % 64) :=
        funext fun t ↦ by rw [rot_hi_basis64 _ hz64]; simp [h56]
      have h2 : rotSumG (uLo (basis64 zIdx)) (eqAtG a) = fun _ ↦ 0 :=
        funext fun t ↦ by rw [rot_lo_basis64 _ hz64]; simp [show ¬(56 ≤ zIdx) by omega]
      rw [h1, h2, laneForm_zero, add_zero]
    simp_rw [hxf] at htsum
    rw [htsum, ← hcv_sum (fun o ↦ laneFormF B (fun t ↦ eqAtG a ((zIdx + 8 + t) % 64)) o)]
    simp only [treeHiEntries, List.map_map, Function.comp_def]
  · simp only [h56, ↓reduceIte]
    refine hs_mono (hsE_dot z _) fun r hr ↦ ?_
    rw [hr, hz, zero_add]
    have hdot := ev2_dot_tab hz tabLo (activeShifts treeLoEntries) _ ta (eqAtG a)
      (fun t ↦ (zIdx - 56 + t) % 64) hLo1 hLo2 hA
    rw [hdot]
    have hcongr : ((activeShifts treeLoEntries).map fun t ↦
        ((shiftTerms treeLoEntries t).map fun p ↦
          (co.map (ev2 M)).getD p.1 0 * (bc.map (ev2 M)).getD p.2 0).sum *
          eqAtG a ((zIdx - 56 + t) % 64)).sum =
      ((activeShifts treeLoEntries).map fun t ↦
        ((shiftTerms treeLoEntries t).map fun p ↦ cv p.1 * B.getD p.2 0).sum *
          eqAtG a ((zIdx - 56 + t) % 64)).sum := by
      refine congrArg List.sum (List.map_congr_left fun t _ ↦ congrArg (· * _) (congrArg List.sum ?_))
      refine List.map_congr_left fun p hp ↦ ?_
      rw [hco_getD p.1 (shiftTerms_fst_lt treeLoEntries_fst t hp), hbc]
    rw [hcongr, sum_activeShifts treeLoEntries treeLoEntries_lt cv B (fun t ↦ eqAtG a ((zIdx - 56 + t) % 64))]
    have hxf : ∀ o, XF (eqAtG a) B (basis64 zIdx) o =
        laneFormF B (fun t ↦ eqAtG a ((zIdx - 56 + t) % 64)) (o + 1) := fun o ↦ by
      unfold XF
      have h1 : rotSumG (uHi (basis64 zIdx)) (eqAtG a) = fun _ ↦ 0 :=
        funext fun t ↦ by rw [rot_hi_basis64 _ hz64]; simp [h56]
      have h2 : rotSumG (uLo (basis64 zIdx)) (eqAtG a) = fun t ↦ eqAtG a ((zIdx - 56 + t) % 64) :=
        funext fun t ↦ by rw [rot_lo_basis64 _ hz64]; simp [show 56 ≤ zIdx by omega]
      rw [h1, h2, laneForm_zero, zero_add]
    simp_rw [hxf] at htsum
    rw [htsum, ← hcv_sum (fun o ↦ laneFormF B (fun t ↦ eqAtG a ((zIdx - 56 + t) % 64)) (o + 1))]
    simp only [treeLoEntries, List.map_map, Function.comp_def]

/-- **Factored multi-segment sponge slice-weight gadget** (`omS[0..63]`): computes
`omS[z] = Lvm6.KB.spWtB rseg (Lᵀ(prodWG A B)) ϱ z` without reading `s` or running `rotTabsG`. -/
def spWtMultiG (z one : C2) (ta bc : List C2) (rseg ϱ : List C2) : BM (List C2) :=
  g2EqTab z [one] ϱ >>= fun te ↦
  g2EqTab z [one] rseg >>= fun segs ↦
  mapB (fun l ↦ g2Dot z ((List.range 8).map fun m ↦ (segs.getD m z, te.getD (25 * m + l) z)))
    (List.range 25) >>= fun laneC ↦
  buildShiftTabG z spEntries laneC bc >>= fun tabS ↦
  mapB (fun zIdx ↦
    g2Dot z (tabS.map fun p ↦ (p.2, ta.getD ((zIdx + p.1) % 64) z)))
    (List.range 64)

theorem hs_spWtMultiG {z one : C2} (hz0 : z.val M = 0) (hone : one.val M = 1)
    (ta bc : List C2) (a B : List E2)
    (hta : ta.map (ev2 M) = eqKernelF a) (hbc : bc.map (ev2 M) = B)
    (rseg ϱ : List C2) (hr : rseg.length = 3) (hϱ : ϱ.length = 8) :
    Hs c M (spWtMultiG z one ta bc rseg ϱ) fun om ↦
      om.map (ev2 M) = (List.range 64).map fun zIdx ↦
        Lvm6.KB.spWtB (rseg.map (ev2 M)) (linearTransposeF (prodWG (eqAtG a) B))
          (ϱ.map (ev2 M)) zIdx := by
  have hz := ev2_of_zero hz0
  have hA : ∀ k, ev2 M (ta.getD k z) = eqAtG a k := fun k ↦ by rw [ev2_getDz hz, hta]; rfl
  have hr' : (rseg.map (ev2 M)).length = 3 := by simp [hr]
  have hϱs : (ϱ.map (ev2 M)).length = 8 := by simp [hϱ]
  unfold spWtMultiG
  refine hs_bind (hsE_eqTab hz0 hone ϱ) fun te hte ↦
    hs_bind (hsE_eqTab hz0 hone rseg) fun segs hsegs ↦ ?_
  let cv : ℕ → E2 := fun l ↦
    ∑ m ∈ range 8, (eqKernelF (rseg.map (ev2 M))).getD m 0 *
      (eqKernelF (ϱ.map (ev2 M))).getD (25 * m + l) 0
  refine hs_bind (hsE_mapB _ cv (List.range 25) fun l _ ↦
    hs_mono (hsE_dot z _) fun r hr' ↦ by
      rw [hr', hz, zero_add, ev2_dot_range]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [ev2_getDz hz, ev2_getDz hz, hsegs, hte]) fun laneC hlaneC ↦
    hs_bind (hs_buildShiftTabG hz spEntries laneC bc) fun tabS ⟨hS1, hS2⟩ ↦ ?_
  have hlane_getD : ∀ l < 25, (laneC.map (ev2 M)).getD l 0 = cv l := fun l hl ↦ by
    rw [hlaneC, getD_range_map cv 0 hl]
  refine hsE_mapB _ _ (List.range 64) fun zIdx hzIdx ↦ ?_
  have hz64 : zIdx < 64 := List.mem_range.mp hzIdx
  refine hs_mono (hsE_dot z _) fun r hr'' ↦ ?_
  rw [hr'', hz, zero_add]
  have hdot := ev2_dot_tab hz tabS (activeShifts spEntries) _ ta (eqAtG a)
    (fun t ↦ (zIdx + t) % 64) hS1 hS2 hA
  rw [hdot]
  have hcongr : ((activeShifts spEntries).map fun t ↦
      ((shiftTerms spEntries t).map fun p ↦
        (laneC.map (ev2 M)).getD p.1 0 * (bc.map (ev2 M)).getD p.2 0).sum *
        eqAtG a ((zIdx + t) % 64)).sum =
    ((activeShifts spEntries).map fun t ↦
      ((shiftTerms spEntries t).map fun p ↦ cv p.1 * B.getD p.2 0).sum *
        eqAtG a ((zIdx + t) % 64)).sum := by
    refine congrArg List.sum (List.map_congr_left fun t _ ↦ congrArg (· * _) (congrArg List.sum ?_))
    refine List.map_congr_left fun p hp ↦ ?_
    rw [hlane_getD p.1 (shiftTerms_fst_lt spEntries_fst t hp), hbc]
  rw [hcongr, sum_activeShifts spEntries spEntries_lt cv B (fun t ↦ eqAtG a ((zIdx + t) % 64))]
  have hspsum := spSumMulti (eqAtG a) B (rseg.map (ev2 M)) (ϱ.map (ev2 M)) (basis64 zIdx) hr' hϱs
  rw [sum_basis64 _ hz64] at hspsum
  rw [hspsum]
  have hrot : rotSumG (uS (basis64 zIdx)) (eqAtG a) = fun t ↦ eqAtG a ((zIdx + t) % 64) :=
    funext fun t ↦ rot_s_basis64 _ hz64 t
  rw [hrot, spEntries, List.map_map, lsum_range']
  simp only [Function.comp_apply, cv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-! ## Complete Frobenius-mode input-end LoopIR gadgets & HAR theorems -/

/-- **Frobenius-mode unpacked tree input-end gadget on given weight factors** (4 plain rounds, no `E(64)`). -/
def treeEndFrobCoreW (κ q : ℕ) (claim : ClaimC) (z one : C2) (ta bc : List C2) (_gate : Cell) :
    BM EndFrobC :=
  cwG z ta bc cPbits >>= fun cwp ↦ cwG z ta bc cLbits >>= fun cwl ↦
  vG κ z claim cwp cwl >>= fun v' ↦
  sc2 4 q v' >>= fun lv ↦
  treeWtG z one ta bc one (claim.point.getD (κ - 1) z) lv.1 >>= fun om ↦
  pure ⟨lv.1, claim.point.take (κ - 1) ++ lv.1 ++ [z], om, lv.2⟩

/-- **Unpacked tree input-end HAR under `FROB6` on given weight factors** (complete proof). -/
theorem treeEndFrobCoreW_har {κ : ℕ} (q : ℕ) (claim : ClaimC) {z one : C2} (hz0 : z.val M = 0)
    (hone : one.val M = 1) (ta bc : List C2) (a B : List E2) (hta : ta.map (ev2 M) = eqKernelF a)
    (hbc : bc.map (ev2 M) = B) (gate : Cell) (cl : KClaim E2)
    (hv : ev2 M claim.value = cl.value)
    (hpoint : claim.point.map (ev2 M) = cl.point)
    (hwts : cl.weights = linearTransposeF (prodWG (eqAtG a) B)) :
    HsA c M (treeEndFrobCoreW κ q claim z one ta bc gate) fun o ↦
      Runs M (layItems treeEndFrobItems q) (treeEndFrob6 κ cl)
        (fun en ↦ o.ϱ.map (ev2 M) = en.ϱ ∧ o.pt.map (ev2 M) = en.pt ∧
          o.om.map (ev2 M) = en.om ∧ ev2 M o.v = en.v) := by
  have hz := ev2_of_zero hz0
  have h1 : ev2 M one = 1 := by
    simp only [ev2, hone, FE2.toE2_one]
  unfold treeEndFrobCoreW
  refine hsA_bind (hsA_of_hs (hs_cwG hz ta bc _ _ hta hbc cPbits (by simp [cPbits]))) fun cwp hcwp ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_cwG hz ta bc _ _ hta hbc cLbits (by simp [cLbits]))) fun cwl hcwl ↦ ?_
  rw [← hwts] at hcwp hcwl
  refine hsA_bind (hsA_of_hs (hs_vG κ hz claim cl hv hpoint cwp cwl hcwp hcwl)) fun v' hv' ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) 2 (by norm_num) 4 q v') (hs_sc2 4 q v')))
    fun lv ⟨hom, homs, _⟩ ↦ ?_
  have hlen : lv.1.length = 4 := by rw [homs, List.length_map, sc2Ans_length]
  refine hsA_bind (hsA_of_hs (hs_treeWtG hz0 hone ta bc _ _ hta hbc one
    (claim.point.getD (κ - 1) z) lv.1 hlen)) fun om homWt ↦ hsA_pure ?_
  intro hpw evs hev
  rw [treeEndFrobItems] at hpw hev
  rw [hv'] at hom
  unfold treeEndFrob6
  refine runs_bind hom (fun lvv ⟨h1', h2'⟩ ↦ runs_pure ⟨h1'.symm, ?_, ?_, h2'.symm⟩) hpw evs hev
  · simp only [List.map_append, List.map_take, List.map_cons, List.map_nil, hpoint, h1', hz]
  · rw [homWt, h1, ev2_getDz hz, hpoint, ← hwts]
    have hgd0 : ev2 M (lv.1.getD 0 z) = lvv.1.getD 0 0 := by
      rw [ev2_getDz hz, ← h1']
    rw [hgd0, ← h1']
    simp only [one_mul]

/-- **Frobenius-mode tree input-end gadget on an H(0) claim** (`ta = eq(pHi)`, `bc = Y`). -/
def treeEndFrobGH (κ q : ℕ) (claim : ClaimCH) (gate : Cell) : BM EndFrobC :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] claim.pHi >>= fun ta ↦
  treeEndFrobCoreW κ q ⟨claim.value, claim.mu, claim.point, .first []⟩ z one ta claim.Y gate

/-- **H(0) tree input-end HAR under `FROB6`** (complete proof). -/
theorem treeEndFrobGH_har (κ q : ℕ) (claim : ClaimCH) (gate : Cell) (cl : KClaim E2)
    (hrep : ClaimRepH M claim cl) :
    HsA c M (treeEndFrobGH κ q claim gate) fun o ↦
      Runs M (layItems treeEndFrobItems q) (treeEndFrob6 κ cl)
        (fun en ↦ o.ϱ.map (ev2 M) = en.ϱ ∧ o.pt.map (ev2 M) = en.pt ∧
          o.om.map (ev2 M) = en.om ∧ ev2 M o.v = en.v) := by
  obtain ⟨hv, -, hpoint, hwts⟩ := hrep
  unfold treeEndFrobGH
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hsE_eqTab hz0 hone claim.pHi)) fun ta hta ↦ ?_
  exact treeEndFrobCoreW_har q _ hz0 hone ta claim.Y _ _ hta rfl gate cl hv hpoint hwts.symm

/-- **Frobenius-mode multi-segment sponge input-end gadget (`D = 3, S = 8`)** (without `E(64)`). -/
def spEndMultiFrobCore (h q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (_gate : Cell) : BM EndFrobC :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  wDataG z one pos β >>= fun wd ↦
  sc2 8 q claim.value >>= fun lv ↦
  spWtMultiG z one wd.1 wd.2 (claim.point.drop h) lv.1 >>= fun om ↦
  pure ⟨lv.1, claim.point.take h ++ lv.1, om, lv.2⟩

/-- **Multi-segment (`D = 3, S = 8`) sponge input-end HAR under `FROB6`** (complete proof). -/
theorem spEndMultiFrobCore_har {h : ℕ} (q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2)
    (gate : Cell) (hpt : claim.point.length = h + 3) (hw : claim.w = .lt pos β)
    (hpl : pos.length = 11) (cl : KClaim E2) (hrep : ClaimRep M claim cl) :
    HsA c M (spEndMultiFrobCore h q claim pos β gate) fun o ↦
      Runs M (layItems spEndFrobItemsMulti q) (spongeEndFrob6Multi h cl)
        (fun en ↦ o.ϱ.map (ev2 M) = en.ϱ ∧ o.pt.map (ev2 M) = en.pt ∧
          o.om.map (ev2 M) = en.om ∧ ev2 M o.v = en.v) := by
  obtain ⟨hv, -, hpoint, hwts⟩ := hrep
  rw [hw, wOf, batchW_eq (by rw [List.length_map, hpl])] at hwts
  have hrseg : (claim.point.drop h).length = 3 := by simp [hpt]
  unfold spEndMultiFrobCore
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hs_wDataG hz0 hone pos β)) fun wd ⟨hta, hbc⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) 2 (by norm_num) 8 q claim.value)
    (hs_sc2 8 q claim.value))) fun lv ⟨hom, homs, _⟩ ↦ ?_
  have hlen : lv.1.length = 8 := by rw [homs, List.length_map, sc2Ans_length]
  refine hsA_bind (hsA_of_hs (hs_spWtMultiG hz0 hone wd.1 wd.2 _ _ hta hbc (claim.point.drop h) lv.1
    hrseg hlen)) fun om homWt ↦ hsA_pure ?_
  intro hpw evs hev
  rw [spEndFrobItemsMulti] at hpw hev
  rw [hv] at hom
  unfold spongeEndFrob6Multi
  refine runs_bind hom (fun lvv ⟨h1, h2⟩ ↦ runs_pure ⟨h1.symm, ?_, ?_, h2.symm⟩) hpw evs hev
  · simp only [List.map_append, List.map_take, hpoint, h1]
  · rw [homWt, List.map_drop, hpoint, hwts, h1]

/-- **Riding sponge input-end slice-weight gadget (`D = 3, S = 8`, `FROB6`)**: given the 8 ridden
challenges `ϱ` and the single final claim scalar `vSp` read at the end of `spEnd`, computes
`om = spWtMultiG` and emits `EndFrobC` without reading `E(64)` or running separate sumcheck rounds. -/
def spEndRideFrobG (h : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (ϱ : List C2) (vSp : C2) :
    BM EndFrobC :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  wDataG z one pos β >>= fun wd ↦
  spWtMultiG z one wd.1 wd.2 (claim.point.drop h) ϱ >>= fun om ↦
  pure ⟨ϱ, claim.point.take h ++ ϱ, om, vSp⟩

theorem hs_spEndRideFrobG {h : ℕ} (claim : ClaimC) (pos : List C2) (β : C2) (ϱ : List C2) (vSp : C2)
    (hpt : claim.point.length = h + 3) (hϱ : ϱ.length = 8) (hw : claim.w = .lt pos β)
    (hpl : pos.length = 11) (cl : KClaim E2) (hrep : ClaimRep M claim cl) :
    Hs c M (spEndRideFrobG h claim pos β ϱ vSp) fun o ↦
      o.ϱ.map (ev2 M) = ϱ.map (ev2 M) ∧
      o.pt.map (ev2 M) = cl.point.take h ++ ϱ.map (ev2 M) ∧
      o.om.map (ev2 M) = (List.range 64).map (fun zIdx ↦
        Lvm6.KB.spWtB (cl.point.drop h) cl.weights (ϱ.map (ev2 M)) zIdx) ∧
      ev2 M o.v = ev2 M vSp := by
  obtain ⟨-, -, hpoint, hwts⟩ := hrep
  rw [hw, wOf, batchW_eq (by rw [List.length_map, hpl])] at hwts
  have hrseg : (claim.point.drop h).length = 3 := by simp [hpt]
  unfold spEndRideFrobG
  refine hs_bind (hs_g2Zero _) fun z hz0 ↦ ?_
  refine hs_bind (hs_g2One z) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hs_bind (hs_wDataG hz0 hone pos β) fun wd ⟨hta, hbc⟩ ↦ ?_
  refine hs_bind (hs_spWtMultiG hz0 hone wd.1 wd.2 _ _ hta hbc (claim.point.drop h) ϱ hrseg hϱ)
    fun om homWt ↦ hs_pure ⟨rfl, ?_, ?_, rfl⟩
  · simp only [List.map_append, List.map_take, hpoint]
  · rw [homWt, List.map_drop, hpoint, hwts]

end Lvm6.QK.En.Frob6
