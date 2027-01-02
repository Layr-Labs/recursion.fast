import PackedBundle0128Part1
import PackedBundle0181
import LvmKeccakCallerTape
import PackedBundle0138Part1
import PackedBundle0156Part1
import LvmFrontMech
import Lvm6KPack
import LvmBusILookup
import Lvm6VMulB
import LvmSelfEval
import PackedBundle0121Part1
import PackedBundle0178Part1
import LvmE2VFastK
import PackedBundle0149
section
section ScopeLvmE2VGkrSpec
set_option autoImplicit false
namespace Lvm.E2V
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States stAt Lb sbit Shape layerRCS afterRoundS statesOfS
  statesOfS_round segStateS laneWord tapeStates)
open Lvm.ASM (εS)
open Finset Polynomial
open scoped ENNReal
theorem errG_le_εS {c g : ℕ} (h : grpEps 1 c g ≤ epsS) : ((1 : ℕ) : ℝ≥0∞) * errG g c + 0 ≤ εS := by
  rw [add_zero, errG_grpEpsE, grpEpsE_eq, εS, epsS_eq]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem errG_c1 : ((1 : ℕ) : ℝ≥0∞) * errG gC1 1 + 0 ≤ εS := errG_le_εS table_min.2.1.1
theorem errG_c2 : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + 0 ≤ εS := errG_le_εS table_min.2.1.2.1
theorem errG_c3 : ((1 : ℕ) : ℝ≥0∞) * errG gC3 3 + 0 ≤ εS := errG_le_εS table_min.2.1.2.2.1
theorem errG_c46 : ((1 : ℕ) : ℝ≥0∞) * errG gC46 46 + 0 ≤ εS := errG_le_εS table_min.2.1.2.2.2
theorem sumF_mu {mu : List E2} (h : mu.length = 16) : sumF mu = ∑ i ∈ range 16, mu.getD i 0 := by
  rw [sumF_eq_sum, list_sum_getDF, h]
theorem product_checkF {sh : Shape} (hsh : sh.Ok) (T : States) (step P : ℕ) (claim : KClaim E2)
    (hshape : ClaimShapeF P claim) (product : List E2)
    (hG : ∀ c < 47, product.getD c 0 = (GpolyF T P claim.point claim.weights).coeff c)
    (hc : projectedF claim product + iotaSF sh (sh.logSteps P) step claim * sumF claim.mu =
      claim.value) :
    ClaimTrueF (afterRoundS sh T step) P claim := by
  rw [ClaimTrueF, claimSumF_roundS sh T step P _ _ _ hshape.2.1, ← hc, projectedF,
    projected_eqF claim.mu product hshape.1 _ hG, iota_eqSF hsh step P claim hshape.2.1,
    sumF_mu hshape.1]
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
set_option autoImplicit false
namespace Lvm6.KPack
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)
open Lvm.E2V
open Lvm.ASM (εS)
open scoped ENNReal
def layerTailE2N (claim : KClaim E2) (s : E2) (point : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 3 >>= fun t ↦
  VerifierProgram.require (dotF ((eqKernelF lv.1).take keccakBits) claim.weights *
    (sumF (instWeightsF s) * t.getD 0 0 + (sumF (instWeightsF s) + t.getD 1 0) * t.getD 2 0) =
      lv.2) >>= fun _ ↦
  e2Sample gC2 >>= fun beta ↦
  pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), instWeightsF s, point,
    linearTransposeF (batchWF lv.1 beta)⟩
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
end
section
section ScopeLvmE2VKec
set_option autoImplicit false
namespace Lvm.E2V
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (States stAt sbit laneWord Shape statesOfS segStateS inState
  roundsFrom RegionValid keccakF_eq sbit_lane lane_inState word_eq_sum)
open Finset Polynomial
section Slot
variable {F : Type} [Field F]
theorem foldPairsF_length (r : F) : ∀ l : List F, (foldPairsF r l).length = l.length / 2
  | a :: b :: rest => by
    simp only [foldPairsF, List.length_cons, foldPairsF_length r rest]; omega
  | [] => by simp [foldPairsF]
  | [_] => by simp [foldPairsF]
theorem foldPairsF_getD (r : F) : ∀ (l : List F) (w : ℕ), 2 * w + 1 < l.length →
    (foldPairsF r l).getD w 0 = l.getD (2 * w) 0 * (1 + r) + l.getD (2 * w + 1) 0 * r
  | a :: b :: rest, 0, _ => by simp [foldPairsF]
  | a :: b :: rest, w + 1, h => by
    simp only [List.length_cons] at h
    have := foldPairsF_getD r rest w (by omega)
    have e1 : 2 * (w + 1) = 2 * w + 1 + 1 := by ring
    have e2 : 2 * (w + 1) + 1 = 2 * w + 1 + 1 + 1 := by ring
    simp only [foldPairsF, List.getD_cons_succ, e1]
    exact this
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
theorem multilinearEvalF_eq : ∀ (pt mle : List F), mle.length = 2 ^ pt.length →
    multilinearEvalF mle pt = ∑ w ∈ range (2 ^ pt.length), eqAtF pt w * mle.getD w 0
  | [], mle, h => by
    rcases mle with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at h
    · simp [multilinearEvalF]
    · simp at h
  | r :: rs, mle, h => by
    have hl : (foldPairsF r mle).length = 2 ^ rs.length := by
      rw [foldPairsF_length, h, List.length_cons, pow_succ]; omega
    have step : multilinearEvalF mle (r :: rs) = multilinearEvalF (foldPairsF r mle) rs := rfl
    rw [step, multilinearEvalF_eq rs _ hl, List.length_cons, sum_cube_succW]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    rw [foldPairsF_getD r mle w (by rw [h, List.length_cons, pow_succ]; omega), eqAtF_succ,
      eqAtF_succ]
    have h1 : 2 * w % 2 = 0 := by omega
    have h2 : (2 * w + 1) % 2 = 1 := by omega
    have h3 : 2 * w / 2 = w := by omega
    have h4 : (2 * w + 1) / 2 = w := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false]
    ring
end Slot
section Start
def stepMleK {F : Type} [Field F] [Algebra K F] (w : ℕ) (pt : List F) (f : ℕ → K) : F :=
  ∑ x ∈ range (2 ^ w), eqAtF pt x * kF (f x)
theorem sum_range_mulK {M : Type*} [AddCommMonoid M] (a b : ℕ) (G : ℕ → M) :
    ∑ p ∈ range (a * b), G p = ∑ i ∈ range a, ∑ k ∈ range b, G (b * i + k) := by
  rw [mul_comm, sum_range_mulW]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
variable {F : Type} [Field F] [Algebra K F] [CharP F 2]
omit [CharP F 2] in
theorem kF_ofLaneK (w : UInt64) :
    (kF (K.ofLane w) : F) = ∑ z ∈ range 64, bitF (w.toBitVec.getLsbD z) * nF (2 ^ z) := by
  rw [K.ofLane, word_eq_sum]
  show algebraMap K F _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  cases w.toBitVec.getLsbD z <;> simp [bitF, nF]
omit [CharP F 2] in
theorem sum_firstWeightsK {lanesPt : List F} (hl : lanesPt.length = 5) (a : KeccakState) :
    ∑ j ∈ range 1600, (firstWeightsF lanesPt).getD j 0 * bitF (sbit a j) =
      ∑ l ∈ range 25, eqAtF lanesPt l * kF (laneWord a l) := by
  rw [show 1600 = 25 * 64 from rfl, sum_range_mulK]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl'' := Finset.mem_range.1 hl'
  rw [laneWord, kF_ofLaneK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have hj : 64 * l + z < 1600 := by omega
  rw [firstWeightsF, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some, Option.getD_some]
  have e1 : (64 * l + z) / 64 = l := by omega
  have e2 : (64 * l + z) % 64 = z := by omega
  rw [e1, e2, eqKernelF_getD, hl, ite_eq_left (by omega), sbit_lane a l hz']
  ring
variable (h : ℕ)
omit [Algebra K F] in
theorem addF_eq_zero_iff {a b : F} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
end Start
section OpenOut
variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (h : ℕ)
end OpenOut
section OpenIn
variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (P : ℕ)
def MuTF (mu pt : List F) : F := ∑ i ∈ range (2 ^ 4), eqAtF pt i * mu.getD i 0
omit [Algebra K F] [CharP F 2] in
theorem multilinearEvalF_mu {mu low : List F} (hmu : mu.length = 16) (hlow : low.length = 4) :
    multilinearEvalF mu low = MuTF mu low := by
  rw [multilinearEvalF_eq low mu (by rw [hmu, hlow]; rfl), MuTF, hlow]
end OpenIn
section Caller
variable {F : Type} [Field F] [Algebra K F] [CharP F 2] (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)
end Caller
section Specs
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (errE)
open Lvm.ASM (εS)
open scoped ENNReal
theorem errG_c2' : errG gC2 2 + 0 ≤ εS := by
  have := errG_c2
  rwa [Nat.cast_one, one_mul] at this
variable {β : Type} {C : List Ev → Set β} [Finite β]
end Specs
end Lvm.E2V
end ScopeLvmE2VKec
section ScopeLvmE2VSpecTape
set_option autoImplicit false
namespace Lvm.E2V
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (States stAt laneWord tapeStates sbit errE Shape)
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.KG (TapeOut dOf chainIn)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal
section Claims
variable {F : Type} [Field F] [Algebra K F]
def stepMleF (w : ℕ) (pt : List F) (f : ℕ → K) : F := ∑ x ∈ range (2 ^ w), eqAtF pt x * kF (f x)
end Claims
section SlotAlg
variable {F : Type} [Field F]
variable [CharP F 2]
end SlotAlg
section WireAlg
variable {F : Type} [Field F]
variable [CharP F 2]
end WireAlg
variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}
section FirstClaim
end FirstClaim
end Lvm.E2V
end ScopeLvmE2VSpecTape
end
