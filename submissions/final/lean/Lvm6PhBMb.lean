-- New for H6 (shape B): the mini-bus at depth 13 with the fingerprint group at grind 17 (SPEC-B v1 change 2): the
-- `miniDepth`/`gAB`-dependent part of `Lvm6MbMid` (its last part, `Lvm6MbMid` proper) restated at `miniDepthB = 13`,
-- `gABB = 17` with the bus program `lvmBusProgGB` (`lvmBusProgG` with `G(17)`); everything else (`MbBus`, `MbLin`,
-- the GKR walk `gkrLayersSpecG`, generic in the depth, including the odd binary root step) is `Lvm6MbMid`'s.
import Lvm6MbMid

set_option autoImplicit false

namespace Lvm6.MbB

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm.M3 Lvm6.Mb
open scoped ENNReal

/-- Shape B's mini-bus depth (doubled tables, `⌈log₂ Σ (reads + seeds)·2^τ⌉ = 13`). -/
abbrev miniDepthB : ℕ := 13

/-- Shape B's fingerprint grind (`4·2^13` admits at 17 under the ledger row `(65536, 17)`). -/
abbrev gABB : ℕ := 17

/-- **The bus phase at depth `μ` with the fingerprint at `G(17)`** (`lvmBusProgG` with `gABB`). -/
def lvmBusProgGB (μ : ℕ) : VerifierProgram LBusG :=
  e2SampleN gABB 5 >>= fun ab ↦ verifyGkrGrandProductsG μ >>= fun r ↦
    VerifierProgram.require (r.1 ≠ 0) >>= fun _ ↦ pure ⟨ab.take 4, ab.getD 4 0, r.2.1, r.2.2⟩

/-- **The mini-bus program of shape B.** -/
noncomputable def miniBusLProgB (L : Lvm.M3.Lay) (tabs : List Lvm.M3.Tab) : VerifierProgram (List ClaimE) :=
  lvmBusProgGB miniDepthB >>= fun b ↦ pure ((mbClaimsG L.nuMain tabs b).map (·.onStack))

/-- The frozen statement of the mini-bus at shape B (`MiniSpecL6Stmt` at depth 13, `G(17)`). -/
def MiniSpecL6StmtB : Prop :=
  ∀ (L : Lvm.M3.Lay) (tabs : List Lvm.M3.Tab) (hτL : ∀ t ∈ tabs, t.τ ≤ L.μ)
    (S : Set (Column L.nuMain × Column L.nuRec)) (aRm : Column L.nuMain × Column L.nuRec → Prop) {L₀ : ℕ}
    {εmax T : ENNReal},
    S.Finite → S.ncard ≤ L₀ → Lvm.M3.AllSc tabs → Lvm.M3.LayOk L tabs → Lvm.M3.KeysOk tabs → Lvm.M3.FixOk tabs →
    mbLinB6 tabs = true → (Lvm.M3.inst L tabs hτL).μBus = miniDepthB → εmax < 1 →
    (L₀ : ENNReal) * errG gABB (4 * 2 ^ miniDepthB) + T ≤ εmax → (L₀ : ENNReal) * errG gLam 2 + T ≤ εmax →
    (L₀ : ENNReal) * errG gRd 5 + T ≤ εmax → (L₀ : ENNReal) * errG gY 2 + T ≤ εmax →
    (L₀ : ENNReal) * errG gYl 4 + T ≤ εmax →
    Nonempty (Spec (miniBusLProgB L tabs)
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        LeanVM.Protocol.EndToEnd.Front.Doomed (fun _ ↦ S)
          (fun q ↦ M3Holds (Lvm.M3.inst L tabs hτL) () (stackOf L q.1 q.2) ∧ aRm q) h)
      (fun cl h ↦ cl.length = 3 ∧ LeanVM.Protocol.EndToEnd.Front.Doomed (fun _ ↦ S)
        (fun q ↦ (∀ c ∈ cl, ClaimE.Holds L.nuMain c q.1) ∧ aRm q) h) εmax 0 T)

end Lvm6.MbB

section

/-!
# The mini-bus at `E2`: `miniSpecL6B`

The candidates are the stacks `stackOf qm qr` of the pairs of `S` meeting `aRm` (`Lvm.M3.candSet`, season 1's
`miniSpecL`), the one oracle of the lvm instance. Doom is carried on relations over that oracle (`HDoom`):

* **`Seam.commit`** (`M3Holds`) → **`afterAB`** at the drawn `(α, β)`: the push and pull leaf products agree and the
  count product is nonzero. On tableless tables `M3Holds` is `Balanced ∧ CountsNonzero`; a stack breaking
  `CountsNonzero` has a zero count product, one breaking `Balanced` has push and pull tuple multisets that differ, so
  their grand product polynomials differ (`grandProduct_difference_ne_zero`), of total degree `≤ 4·2^12` in the five
  draws: `szN_escape_grind` prices the group at `errG gABB (4·2^12)` (**`ab_escape`**).
* `afterAB` → `Gkr.relIn` at the roots (a nonzero count root), the walk (`gkrSpecG`), the count root checked nonzero:
  doom on `Gkr.relOut` at the point and the three values (**`lvmBusSpecG`**).
* `Gkr.relOut` → the three claims: claims that hold make the leaves' extensions the values (`mle_of_claims`).
-/

set_option autoImplicit false

namespace Lvm6.MbB

open Lvm6.Mb

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm.M3 CompPoly CMlPolynomialEval
open Finset
open scoped ENNReal

/-! ## Multilinear extensions as equality-weighted sums -/

theorem evalMle_eq_eqAtF {n : ℕ} (t : CMlPolynomialEval E2 n) (x : Vector E2 n) :
    evalMle t x = ∑ w ∈ range (2 ^ n), eqAtF x.toList w * (if h : w < 2 ^ n then t[w] else 0) := by
  rw [evalMle_eq_sum, ← Fin.sum_univ_eq_sum_range (fun w ↦ eqAtF x.toList w * (if h : w < 2 ^ n then t[w] else 0))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dif_pos i.isLt, mul_comm, eqAtF_prod, Vector.length_toList, Fin.getElem_fin, lagrangeBasis_getElem_nat _ i.isLt,
    ← Fin.prod_univ_eq_prod_range (fun b ↦ if i.val.testBit b then x.toList.getD b 0 else 1 - x.toList.getD b 0) n]
  congr 1
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp

/-! ## The relations -/

section Rel

variable (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ)

/-- **After the fingerprint group**: the push and pull leaf products agree, the count product is nonzero. -/
def AfterAB (x : List E2 × E2) (st : Column L.μ) : Prop :=
  (∏ w ∈ range (2 ^ miniDepthB), leafG L tabs hτ x.1 x.2 st 0 w) =
      ∏ w ∈ range (2 ^ miniDepthB), leafG L tabs hτ x.1 x.2 st 1 w ∧
    ∏ w ∈ range (2 ^ miniDepthB), leafG L tabs hτ x.1 x.2 st 2 w ≠ 0

/-- `AfterAB` as a relation over the instance's one oracle. -/
def relAB : Set (((List E2 × E2) × ∀ i, TheOracle (inst L tabs hτ) i) × Unit) :=
  {p | AfterAB L tabs hτ p.1.1 (p.1.2 0)}

/-- **The leaves of the GKR walk at `E2`**: side `k`'s leaf stack at `(α, β)` on the oracle's stack. -/
noncomputable def leavesG (x : List E2 × E2) (o : ∀ i, TheOracle (inst L tabs hτ) i) (k : Fin 3) :
    CMlPolynomialEval E2 miniDepthB :=
  Vector.ofFn fun w : Fin (2 ^ miniDepthB) ↦ leafG L tabs hτ x.1 x.2 (o 0) k w

/-- No rider: the tables have no constraint. -/
def ridersG (_x : List E2 × E2) (_o : ∀ i, TheOracle (inst L tabs hτ) i) :
    List (Σ τ : Fin (miniDepthB + 1), CMlPolynomialEval E2 τ) := []

/-- The draws of the fingerprint group as `(α, β)`. -/
def abOf (ys : List E2) : List E2 × E2 := (ys.take 4, ys.getD 4 0)

theorem prod_leavesG (x : List E2 × E2) (o : ∀ i, TheOracle (inst L tabs hτ) i) (k : Fin 3) :
    ∏ i : Fin (2 ^ miniDepthB), (leavesG L tabs hτ x o k)[i] =
      ∏ w ∈ range (2 ^ miniDepthB), leafG L tabs hτ x.1 x.2 (o 0) k w := by
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [leavesG]

/-- **A nonzero count root in the grand product's input relation reflects into `AfterAB`.** -/
theorem roots_reflectG (x : List E2 × E2) (o : ∀ i, TheOracle (inst L tabs hτ) i) (shared count : E2)
    (hc : count ≠ 0)
    (hin : (((x, ![shared, shared, count]), o), ()) ∈ Gkr.relIn 3 miniDepthB (leavesG L tabs hτ) (ridersG L tabs hτ)) :
    (((x, o), ()) : ((List E2 × E2) × ∀ i, TheOracle (inst L tabs hτ) i) × Unit) ∈ relAB L tabs hτ := by
  obtain ⟨-, hr⟩ := hin
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, prod_leavesG] at h0 h1 h2
  exact ⟨h0.symm.trans h1, h2 ▸ hc⟩

end Rel

/-! ## The fingerprint group's escape (Theorem 5.1 at `E2`, with grinding) -/

section Escape

variable (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ)

/-- The five draws' variables: `β` is the fifth. -/
def eAB : Option (Fin 4) → Fin 5 := fun i ↦ i.elim 4 Fin.castSucc

theorem eAB_injective : Function.Injective eAB := by
  intro a b h
  cases a <;> cases b <;> simp [eAB, Fin.ext_iff] at h ⊢ <;> omega

/-- On tableless tables `M3Holds` is `Balanced ∧ CountsNonzero`. -/
theorem m3Holds_of (hlin : mbLinB6 tabs = true) (st : Column L.μ) (hb : (inst L tabs hτ).Balanced st)
    (hc : (inst L tabs hτ).CountsNonzero st) : M3Holds (inst L tabs hτ) () st := by
  refine ⟨fun j C hC ↦ ?_, hb, hc, publicLines_lvm L tabs hτ st, fun r hr ↦ by simp [inst] at hr⟩
  have h := List.all_eq_true.mp hlin _ (List.get_mem tabs j)
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  have hC' : C ∈ (tabs.get j).cons.map (CPoly.toMv _) := hC
  rw [h.1.1] at hC'
  exact absurd hC' List.not_mem_nil

/-- A side's tuples are at most the leaf stacks' size. -/
theorem card_tuples_le (hsc : AllSc tabs) (hμ : (inst L tabs hτ).μBus = miniDepthB) (st : Column L.μ) (k : Fin 3)
    (s : Side) (hk : Bus.sources (inst L tabs hτ) k = Bus.sideSources _ s) :
    ((inst L tabs hτ).tuples st s).length ≤ 2 ^ miniDepthB := by
  have h1 := Bus.length_side hk st
  have h2 := (condOf L tabs hτ hsc).fits k
  rw [Bus.blocks_total, hμ] at h2
  omega

/-- **The fingerprint group's escape**: a stack outside `M3Holds` meets `AfterAB` at an accepted tuple of the five
draws with probability `≤ errG gABB (4·2^12)`. -/
theorem ab_escape (hsc : AllSc tabs) (hkey : KeysOk tabs) (hlin : mbLinB6 tabs = true)
    (hμ : (inst L tabs hτ).μBus = miniDepthB) (st : Column L.μ) (hno : ¬ M3Holds (inst L tabs hτ) () st) :
    avgEN 5 (fun c ↦ indE (powOK gABB (c 0) ∧ AfterAB L tabs hτ (abOf ((List.ofFn c).map e2OfE)) st)) ≤
      errG gABB (4 * 2 ^ miniDepthB) := by
  classical
  by_cases hcnt : (inst L tabs hτ).CountsNonzero st
  swap
  · refine le_of_eq_of_le ?_ zero_le
    have : ∀ c : Fin 5 → E, ¬ (powOK gABB (c 0) ∧ AfterAB L tabs hτ (abOf ((List.ofFn c).map e2OfE)) st) := by
      rintro c ⟨-, -, hnz⟩
      refine hcnt (countsNonzero_of_leafG L tabs hτ hsc (abOf ((List.ofFn c).map e2OfE)).1
        (abOf ((List.ofFn c).map e2OfE)).2 st ?_)
      rwa [hμ]
    rw [show (fun c ↦ indE (powOK gABB (c 0) ∧ AfterAB L tabs hτ (abOf ((List.ofFn c).map e2OfE)) st)) =
      fun _ ↦ 0 from funext fun c ↦ indE_of_not (this c)]
    simp [avgEN]
  have hbal : ¬ (inst L tabs hτ).Balanced st := fun hb ↦ hno (m3Holds_of L tabs hτ hlin st hb hcnt)
  set φ := algebraMap K E2
  set M : Multiset (CMlPolynomialEval E2 4) :=
    ((((inst L tabs hτ).tuples st .push : List (Vector K 16)) : Multiset _).map (CMlPolynomialEval.map (n := 4) φ))
  set N : Multiset (CMlPolynomialEval E2 4) :=
    ((((inst L tabs hτ).tuples st .pull : List (Vector K 16)) : Multiset _).map (CMlPolynomialEval.map (n := 4) φ))
  have hne : M ≠ N := fun h ↦ hbal (Multiset.coe_eq_coe.mp (map_tupleMultiset_injective φ φ.injective h))
  have hM : M.card ≤ 2 ^ miniDepthB := by
    simp only [M, Multiset.card_map, Multiset.coe_card]; exact card_tuples_le L tabs hτ hsc hμ st 0 .push rfl
  have hN : N.card ≤ 2 ^ miniDepthB := by
    simp only [N, Multiset.card_map, Multiset.coe_card]; exact card_tuples_le L tabs hτ hsc hμ st 1 .pull rfl
  set P := MvPolynomial.rename eAB (grandProductPoly M - grandProductPoly N)
  have hP : P ≠ 0 := fun h ↦ grandProduct_difference_ne_zero hne
    (MvPolynomial.rename_injective _ eAB_injective (h.trans (map_zero _).symm))
  have hd : P.totalDegree ≤ 4 * 2 ^ miniDepthB :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_grandProduct_difference_le M N hM hN)
  refine (avgEN_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans (szN_escape_grind (by norm_num) hP hd)
  obtain ⟨-, hprod, -⟩ := hc
  have hlen : (abOf ((List.ofFn c).map e2OfE)).1.length = 4 := by simp [abOf]
  set x := abOf ((List.ofFn c).map e2OfE) with hx
  have e0 : (∏ w ∈ range (2 ^ miniDepthB), leafG L tabs hτ x.1 x.2 st 0 w) =
      ((((inst L tabs hτ).tuples st .push : List (Vector K 16)) : Multiset (Vector K 16)).map fun t ↦
        x.2 - eval₂Mle (n := 4) t (algebraMap K E2) (a4 x.1)).prod := by
    rw [← hμ]; exact prod_leafG_side L tabs hτ hsc hkey hlen x.2 st 0 .push rfl
  have e1 : (∏ w ∈ range (2 ^ miniDepthB), leafG L tabs hτ x.1 x.2 st 1 w) =
      ((((inst L tabs hτ).tuples st .pull : List (Vector K 16)) : Multiset (Vector K 16)).map fun t ↦
        x.2 - eval₂Mle (n := 4) t (algebraMap K E2) (a4 x.1)).prod := by
    rw [← hμ]; exact prod_leafG_side L tabs hτ hsc hkey hlen x.2 st 1 .pull rfl
  rw [e0, e1, prod_tuples_eq_eval₂, prod_tuples_eq_eval₂,
    ← MvPolynomial.eval_map, ← MvPolynomial.eval_map, map_grandProductPoly, map_grandProductPoly] at hprod
  have hpt : (fun i ↦ e2OfE (c i)) ∘ eAB = fun i ↦ i.elim x.2 fun j ↦ (a4 x.1)[j] := by
    funext i
    cases i with
    | none => simp [x, eAB, abOf]
    | some j => fin_cases j <;> rfl
  rw [MvPolynomial.eval_rename, map_sub, sub_eq_zero, hpt]
  exact hprod

end Escape

/-! ## The bus phase -/

section Bus

variable (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ)
  (cands : Word → Set (∀ i, TheOracle (inst L tabs hτ) i)) {εmax T : ℝ≥0∞}

/-- The bus phase's output relation: the point and values have their lengths, and doom on the GKR's output relation. -/
def BusPostG (b : LBusG) (h : List Ev) : Prop :=
  b.point.length = miniDepthB ∧ b.values.length = 3 ∧
    HDoom cands (Gkr.relOut 3 miniDepthB (leavesG L tabs hτ) (ridersG L tabs hτ))
      (layerStmtOfG (b.alphas, b.beta) miniDepthB ⟨b.values, b.point⟩) h

/-- **The bus phase at `E2`** (`lvmBusSpec4`'s twin): from doom on `M3Holds` to doom on the GKR's output relation at
what was read. Lead `0`; every group's error plus the follower's lead `T` within `εmax < 1`. -/
noncomputable def lvmBusSpecG (hsc : AllSc tabs) (hkey : KeysOk tabs) (hlin : mbLinB6 tabs = true)
    (hμ : (inst L tabs hτ).μBus = miniDepthB) {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hε : εmax < 1)
    (hab : (L₀ : ℝ≥0∞) * errG gABB (4 * 2 ^ miniDepthB) + T ≤ εmax) (hlam : (L₀ : ℝ≥0∞) * errG gLam 2 + T ≤ εmax)
    (hrd : (L₀ : ℝ≥0∞) * errG gRd 5 + T ≤ εmax) (hY : (L₀ : ℝ≥0∞) * errG gY 2 + T ≤ εmax)
    (hYl : (L₀ : ℝ≥0∞) * errG gYl 4 + T ≤ εmax) :
    Spec (lvmBusProgGB miniDepthB) (HDoom cands (Seam.commit (inst L tabs hτ)) ())
      (BusPostG L tabs hτ cands) εmax 0 T :=
  (e2SampleNSpecH hfin hcard (Seam.commit (inst L tabs hτ)) () (relAB L tabs hτ) abOf (n := 4) (g := gABB)
    (errG gABB (4 * 2 ^ miniDepthB))
    (fun o ho ↦ ab_escape L tabs hτ hsc hkey hlin hμ (o 0) ho)
    (le_trans (add_le_add le_rfl zero_le) hab) hε).bind' fun ab ↦
  ((gkrSpecG (leavesG L tabs hτ) (ridersG L tabs hτ) cands (abOf ab) (relAB L tabs hτ) (abOf ab)
      (fun o shared count hc hin ↦ roots_reflectG L tabs hτ _ o shared count hc hin) hfin hcard (by decide)
      hlam hrd hY hYl hε).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦
  (Spec.require (Post := fun _ h ↦ r.2.1.length = miniDepthB ∧ r.2.2.length = 3 ∧
      HDoom cands (Gkr.relOut 3 miniDepthB (leavesG L tabs hτ) (ridersG L tabs hτ))
        (layerStmtOfG (abOf ab) miniDepthB ⟨r.2.2, r.2.1⟩) h)
    fun _ hp hc ↦ hp.resolve_left hc).bind' fun _ ↦
  Spec.ret (Post := BusPostG L tabs hτ cands) _

end Bus

/-! ## `miniSpecL6B` -/

section Mid

/-- **`miniSpecL6B`** (the frozen `MiniSpecL6StmtB`): the mini-bus at `E2`, from doom of the mini-bus relation to doom
of the three claims on `C_main`, on a fixed candidate set, every group's error as the hypotheses state. -/
theorem miniSpecL6B : MiniSpecL6StmtB := by
  intro L tabs hτ S aRm L₀ εmax T hfin hS hsc hlay hkey _hfix hlin hμ hε hab hlam hrd hY hYl
  let cands : Word → Set (∀ i, TheOracle (inst L tabs hτ) i) := fun _ ↦
    candSet L tabs hτ (fun _ ↦ S) (fun p ↦ stackOf L p.1 p.2) aRm []
  have hcf : ∀ W, (cands W).Finite := fun _ ↦ candSet_finite L tabs hτ _ _ _ hfin
  have hcc : ∀ W, (cands W).ncard ≤ L₀ := fun _ ↦ (candSet_ncard L tabs hτ _ _ _ hfin).trans hS
  refine ⟨Spec.congr (p := lvmBusProgGB miniDepthB >>= fun b ↦ pure ((mbClaimsG L.nuMain tabs b).map (·.onStack)))
    rfl ?_⟩
  refine ((lvmBusSpecG L tabs hτ cands hsc hkey hlin hμ hcf hcc hε hab hlam hrd hY hYl).bind' fun b ↦
    (Spec.ret (Post := fun cl h ↦ cl.length = 3 ∧ Doomed (fun _ ↦ S) (fun q ↦
      (∀ c ∈ cl, ClaimE.Holds L.nuMain c q.1) ∧ aRm q) h) _).mono ?_ (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
    ?_ (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · intro h hp
    obtain ⟨hpl, hvl, W, hW, hR⟩ := hp
    refine ⟨by simp [mbClaimsG], fun q hqS ⟨hcl, hq⟩ ↦ hR _ ⟨q, ⟨hqS, hq⟩, rfl⟩ ⟨fun s ↦ ?_, fun r hr ↦ by
      simp [ridersG] at hr⟩⟩
    have hp' : b.point.length = (inst L tabs hτ).μBus := hpl.trans hμ.symm
    have hm := mle_of_claims L tabs hτ hsc hlay hlin b hp' q.1 q.2
      (fun c hc ↦ hcl _ (List.mem_map_of_mem hc)) s
    rw [hpl] at hm
    simp only [layerStmtOfG, leavesG, evalMle_eq_eqAtF, toList_vecOfG _ hpl, valuesFnG]
    rw [← hm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [dif_pos (Finset.mem_range.mp hw)]
    simp [oraOf]
  · intro h hp
    obtain ⟨⟨W, hW⟩, hD⟩ := hp
    exact ⟨W, hW, fun o ho hR ↦ by
      obtain ⟨p, ⟨hpS, hpR⟩, rfl⟩ := ho
      exact hD p hpS ⟨hR, hpR⟩⟩

end Mid

end Lvm6.MbB
end -- part Lvm6MbMid
