import PackedBundle0128Part1
import PackedBundle0181
import PackedBundle0172Part2
import LvmQAsmArith2Tab
import PackedBundle0138Part1
import PackedBundle0129Part1
import PackedBundle0156Part1
import LvmFrontMech
import Lvm6KPack
import LvmBusILookup
import Lvm6VMulB
import LvmSelfEval
import PackedBundle0121Part1

section ScopeLvmE2VGkrSpec
-- New for lvm2 S1 (E2-F, E2F-V): the tape's `24 × 1` Keccak GKR at `E2` in the doom calculus (the twins of
-- `LvmKeccakLayer.layerSpec`/`LvmKeccakCandidate.layerSpecS`, `LvmKeccakGkr.layersSpecS`/`tapeGkrSpec`) with
-- ground challenges (`doomE2Sample`, `sumcheckGSpec`, `packGSpec`) at one candidate and `εS`.

/-!
# The tape's GKR at `E2`

* the groups at `εS` (S2GF's `(c, g)`): `errG_c1`, `errG_c2`, `errG_c3`, `errG_c46`;
* `product_checkF`, `s_escapeG`, `quad_escapeG`, `final_checkF`: a layer's checks and escapes;
* **`layerSpecE2`**: one layer, from doom of the claim after the round to doom of the next claim;
* **`layersSpecE2`**: the 24 layers; **`tapeGkrSpecE2W`**: the lanes' zero test and the layers.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States stAt Lb sbit Shape layerRCS afterRoundS statesOfS
  statesOfS_round segStateS laneWord tapeStates)
open Lvm.ASM (εS)
open Finset Polynomial
open scoped ENNReal

/-! ## The groups at `εS` (S2GF's grinding) -/

/-- One candidate, a ground group of numerator `c` at `g` bits, within `εS`. -/
theorem errG_le_εS {c g : ℕ} (h : grpEps 1 c g ≤ epsS) : ((1 : ℕ) : ℝ≥0∞) * errG g c + 0 ≤ εS := by
  rw [add_zero, errG_grpEpsE, grpEpsE_eq, εS, epsS_eq]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h)

theorem errG_c1 : ((1 : ℕ) : ℝ≥0∞) * errG gC1 1 + 0 ≤ εS := errG_le_εS table_min.2.1.1
theorem errG_c2 : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + 0 ≤ εS := errG_le_εS table_min.2.1.2.1
theorem errG_c3 : ((1 : ℕ) : ℝ≥0∞) * errG gC3 3 + 0 ≤ εS := errG_le_εS table_min.2.1.2.2.1
theorem errG_c46 : ((1 : ℕ) : ℝ≥0∞) * errG gC46 46 + 0 ≤ εS := errG_le_εS table_min.2.1.2.2.2

/-! ## Claims -/

theorem sumF_mu {mu : List E2} (h : mu.length = 16) : sumF mu = ∑ i ∈ range 16, mu.getD i 0 := by
  rw [sumF_eq_sum, list_sum_getDF, h]

/-- **The product check** at a shape. -/
theorem product_checkF {sh : Shape} (hsh : sh.Ok) (T : States) (step P : ℕ) (claim : KClaim E2)
    (hshape : ClaimShapeF P claim) (product : List E2)
    (hG : ∀ c < 47, product.getD c 0 = (GpolyF T P claim.point claim.weights).coeff c)
    (hc : projectedF claim product + iotaSF sh (sh.logSteps P) step claim * sumF claim.mu =
      claim.value) :
    ClaimTrueF (afterRoundS sh T step) P claim := by
  rw [ClaimTrueF, claimSumF_roundS sh T step P _ _ _ hshape.2.1, ← hc, projectedF,
    projected_eqF claim.mu product hshape.1 _ hG, iota_eqSF hsh step P claim hshape.2.1,
    sumF_mu hshape.1]

/-- **The evaluation point's escape** at `E2`. -/
theorem s_escapeG {g : ℕ} (hg : g ≤ 64) {product : List E2} (hlen : product.length = 47)
    {G : E2[X]} (hG : G.natDegree ≤ 46) (h : ¬ ∀ c < 47, product.getD c 0 = G.coeff c) :
    avgE (fun c ↦ indE (powOK g c ∧ polyEvalF product (e2OfE c) = G.eval (e2OfE c))) ≤
      errG g 46 := by
  have hne : listPolyF product ≠ G := by
    intro he
    refine h fun c hc ↦ ?_
    rw [← he, listPolyF, finsetSum_coeff, Finset.sum_eq_single c]
    · simp
    · intro b _ hb; simp [coeff_C_mul, coeff_X_pow, Ne.symm hb]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  refine (avgE_mono fun s ↦ indE_mono fun hs ↦ ⟨hs.1, ?_⟩).trans
    (sampleG_escape hg hne ((natDegree_listPolyF product).trans (by omega)) hG)
  rw [eval_listPolyF]; exact hs.2

/-- **β's escape** at `E2`: distinct triples give distinct quadratics. -/
theorem quad_escapeG {g : ℕ} (hg : g ≤ 64) {t0 t1 t2 a0 a1 a2 : E2}
    (h : ¬ (t0 = a0 ∧ t1 = a1 ∧ t2 = a2)) :
    avgE (fun c ↦ indE (powOK g c ∧ t0 + e2OfE c * (t1 + e2OfE c * t2) =
      a0 + e2OfE c * (a1 + e2OfE c * a2))) ≤ errG g 2 := by
  let p : E2[X] := C t0 + C t1 * X + C t2 * X ^ 2
  let q : E2[X] := C a0 + C a1 * X + C a2 * X ^ 2
  have hdeg : ∀ x y z : E2, (C x + C y * X + C z * X ^ 2 : E2[X]).natDegree ≤ 2 := fun x y z ↦
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      ((natDegree_C _).trans_le (by norm_num)) ((natDegree_C_mul_le _ _).trans (by simp)))
      ((natDegree_C_mul_le _ _).trans (by simp))
  have hne : p ≠ q := by
    intro he
    refine h ⟨?_, ?_, ?_⟩
    · have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa [p, q] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 1) he; simpa [p, q, coeff_X] using this
    · have := congrArg (AddMonoidAlgebra.coeff · 2) he; simpa [p, q, coeff_X] using this
  refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, ?_⟩).trans
    (sampleG_escape hg hne (hdeg _ _ _) (hdeg _ _ _))
  simp only [p, q, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  linear_combination hb.2

/-- **The final check**. -/
theorem final_checkF (T : States) (P : ℕ) (s : E2) (w c L : List E2) (scale value : E2)
    (t : List E2) (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = TkF T P s c 0 L ∧ t.getD 1 0 = TkF T P s c 1 L ∧
      t.getD 2 0 = TkF T P s c 2 L)
    (hc : scale * dotF ((eqKernelF L).take keccakBits) w *
      (sumF (instWeightsF s) * t.getD 0 0 +
        (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) = value) :
    value = scale * phiF T P s w c L := by
  rw [← hc, dot_weightsF w L hL hw, kappa_eqF, ht.1, ht.2.1, ht.2.2, phiF]
  ring

/-! ## The specifications -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

theorem claimTrue_roundSF {sh : Shape} (hsh : sh.Ok) (P : ℕ) (I : ℕ → ℕ → KeccakState) {d : ℕ}
    (hd : d < sh.depth) (c : KClaim E2) :
    ClaimTrueF (statesOfS sh P I d) P c ↔
      ClaimTrueF (afterRoundS sh (statesOfS sh P I (d + 1)) d) P c := by
  unfold ClaimTrueF
  rw [claimSumF_congr P (fun m x j hm hj ↦ statesOfS_round hsh P I hd m x j hm hj)]

end Lvm.E2V

end ScopeLvmE2VGkrSpec

section ScopeLvm6KPackLayer
-- New for lvm6 K0: roll #34's Keccak GKR layer at `E2` (`LvmE2VProg.verifyKeccakLayerE2`,
-- `LvmE2VGkrSpec.layerSpecE2`/`layersSpecE2`) with the normalized pack rounds of leanVM #767 (`Lvm6KPack`), as
-- leanVM formal's `verifyKeccakLayerPacked` (`Protocol/Verifier/KeccakPack.lean`, `fdb317982`) reads it.

/-!
# The normalized Keccak layer at `E2`

`verifyKeccakLayerE2N` is `crates/verifier/src/keccak.rs:120-207` (`verify_keccak_layer`) on season 1's `E2`
transcript (ground challenges with their nonces, the separator after `U`): the product polynomial and its check,
`s`, the pack and segment rounds **normalized** (`packRoundsN`), the eleven position rounds, `t`, the final check
`dot(eq, w) · (κ t0 + (κ + t1) t2) = value` with **no scale factor**, `β`, the next claim. It differs from #34's
`verifyKeccakLayerE2` only in those two places.

* **`layerSpecE2N`**: from doom of "the claim holds of the states after the round" to doom of "the next claim
  holds of the states before it", the groups of #34's `layerSpecE2` (`(46, 6)`, `(3, 2)` per round, `(2, 2)`);
  the pack rounds through `packGNSpec` on `FPF_eqFamily` (unchanged: `FPF` is the normalized family), the
  position rounds on `FXF … 1`;
* **`layersSpecE2N`**: the layers of a shape from depth `d` (the twin of `layersSpecE2`).
-/

set_option autoImplicit false

namespace Lvm6.KPack

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)
open Lvm.E2V
open Lvm.ASM (εS)
open scoped ENNReal

/-! ## The programs -/

/-- A normalized layer's tail: `t`, the final check (no scale), `β`, the next claim. -/
def layerTailE2N (claim : KClaim E2) (s : E2) (point : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 3 >>= fun t ↦
  VerifierProgram.require (dotF ((eqKernelF lv.1).take keccakBits) claim.weights *
    (sumF (instWeightsF s) * t.getD 0 0 + (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) =
      lv.2) >>= fun _ ↦
  e2Sample gC2 >>= fun beta ↦
  pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), instWeightsF s, point,
    linearTransposeF (batchWF lv.1 beta)⟩

/-! ## The specifications -/

/-- **The final check, normalized**. -/
theorem final_checkFN (T : States) (P : ℕ) (s : E2) (w c L : List E2) (value : E2)
    (t : List E2) (hL : L.length = 11) (hw : w.length = 1600)
    (ht : t.getD 0 0 = TkF T P s c 0 L ∧ t.getD 1 0 = TkF T P s c 1 L ∧
      t.getD 2 0 = TkF T P s c 2 L)
    (hc : dotF ((eqKernelF L).take keccakBits) w *
      (sumF (instWeightsF s) * t.getD 0 0 +
        (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) = value) :
    value = 1 * phiF T P s w c L :=
  final_checkF T P s w c L 1 value t hL hw ht (by rw [one_mul]; exact hc)

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

open Classical in
/-- The tail of a normalized layer at `E2`. -/
noncomputable def tailSpecE2N (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF P claim) (s : E2)
    (point : List E2) (hpoint : point.length = P + 1) (res2 : List E2 × E2)
    (hres2 : res2.1.length = 11) (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) :
    Spec (layerTailE2N claim s point res2)
      (Doomed C (fun q ↦ res2.2 = 1 * phiF (Tq q) P s claim.weights point res2.1 ∧ R q))
      (fun c h ↦ ClaimShapeF P c ∧ Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 2).bind' fun t ↦
    (Spec.require (Pre := fun h ↦ t.length = 2 + 1 ∧ Doomed C (fun q ↦ res2.2 =
        1 * phiF (Tq q) P s claim.weights point res2.1 ∧ R q) h)
      (Post := fun _ h ↦ Doomed C (fun q ↦ (t.getD 0 0 = TkF (Tq q) P s point 0 res2.1 ∧
        t.getD 1 0 = TkF (Tq q) P s point 1 res2.1 ∧
        t.getD 2 0 = TkF (Tq q) P s point 2 res2.1) ∧ R q) h)
      fun _ hpre hc ↦ Doomed.mono hpre.2 fun q ⟨ht, hR⟩ ↦
        ⟨final_checkFN (Tq q) P s claim.weights point res2.1 res2.2 t hres2
          hshape.2.2 ht hc, hR⟩).bind' fun _ ↦
      (doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
        (fun b q ↦ t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
          TkF (Tq q) P s point 0 res2.1 + b * (TkF (Tq q) P s point 1 res2.1 +
            b * TkF (Tq q) P s point 2 res2.1) ∧ R q) (errG gC2 2)
        (fun q hq ↦ by
          by_cases hR : R q
          · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
              (quad_escapeG (by norm_num) fun h ↦ hq ⟨h, hR⟩)
          · exact (avgE_mono fun b ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).bind' fun b ↦
        (Spec.ret (Post := fun c h ↦ ClaimShapeF P c ∧
            Doomed C (fun q ↦ ClaimTrueF (Tq q) P c ∧ R q) h)
          (⟨t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0), instWeightsF s, point,
            linearTransposeF (batchWF res2.1 b)⟩ : KClaim E2)).mono
          (fun h hd ↦ ⟨⟨instWeightsF_length s, hpoint, linearTransposeF_length _⟩,
            Doomed.mono hd fun q ⟨htrue, hR⟩ ↦
              ⟨htrue.trans (batch_eqF (Tq q) P s point res2.1 hres2 b).symm, hR⟩⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.KPack

end ScopeLvm6KPackLayer
