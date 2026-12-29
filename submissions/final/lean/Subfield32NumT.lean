import Subfield32Code
import Lvm6WhirNum
import Subfield32Wok
import Lvm6WhirOpen
import Lvm6StmtPhase
import Lvm6WhirNumT
import Subfield32Lanes

-- Subfield32Num2.lean
section
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
open LeanVM.Parameters
open scoped ENNReal NNReal
theorem adm_le {c g:ℕ} (h:Lvm6.Params.admits c g=true) :
    (2:ℝ≥0∞)⁻¹ ^ g * (c:ℝ≥0∞) / ((2 ^ 128:ℕ):ℝ≥0∞)≤25 * (2:ℝ≥0∞)⁻¹ ^ 133:=by
  have hn:=Lvm6.Params.group_le_εI h
  have hc:((((c:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ (128 + g):ℝ≥0)):ℝ≥0∞) ≤
      (((25 * (2:ℝ≥0)⁻¹ ^ 133:ℝ≥0)):ℝ≥0∞):=ENNReal.coe_le_coe.mpr hn
  simp only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_inv_two,ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc
  refine le_of_eq_of_le ?_ hc
  rw [div_eq_mul_inv,show ((2 ^ 128:ℕ):ℝ≥0∞)=2 ^ 128 by norm_num,ENNReal.inv_pow,pow_add]
  ring
set_option maxRecDepth 4000 in
theorem qry_le {n w ℓ' B g:ℕ} (hn:0 < n)
    (h:32 * B ^ w * 2 ^ 128 + 32 * (w + 1) * ℓ' * n ^ w≤25 * 2 ^ g * n ^ w) :
    (2:ℝ≥0∞)⁻¹ ^ g * ((((w + 1) * ℓ':ℕ):ℝ≥0∞) / ((2 ^ 128:ℕ):ℝ≥0∞) +
      ((B:ℝ≥0∞) / n) ^ w)≤25 * (2:ℝ≥0∞)⁻¹ ^ 133:=by
  set a:ℕ:=(w + 1) * ℓ'
  have hcast:(32:ℝ) * (B:ℝ) ^ w * (2:ℝ) ^ 128 + 32 * (a:ℝ) * (n:ℝ) ^ w ≤
      25 * (2:ℝ) ^ g * (n:ℝ) ^ w:=by
    have:((32 * B ^ w * 2 ^ 128 + 32 * a * n ^ w:ℕ):ℝ)≤((25 * 2 ^ g * n ^ w:ℕ):ℝ):=by
      exact_mod_cast (show 32 * B ^ w * 2 ^ 128 + 32 * a * n ^ w≤25 * 2 ^ g * n ^ w by
        simpa [a,mul_assoc] using h)
    push_cast at this
    linarith
  have hnR:(0:ℝ) < n:=by exact_mod_cast hn
  have hN:(0:ℝ) < (n:ℝ) ^ w:=pow_pos hnR w
  have hQ:(0:ℝ) < (2:ℝ) ^ 128:=by positivity
  have hP:(0:ℝ) < (2:ℝ) ^ g:=by positivity
  have key:(2:ℝ)⁻¹ ^ g * ((a:ℝ) / 2 ^ 128 + ((B:ℝ) / n) ^ w)≤25 * (2:ℝ)⁻¹ ^ 133:=by
    rw [div_pow,div_add_div _ _ hQ.ne' hN.ne',inv_pow,inv_pow,← div_eq_inv_mul,
      div_div,div_le_iff₀ (by positivity)]
    have e:(2:ℝ) ^ 133=32 * 2 ^ 128:=by norm_num
    rw [e]
    have hmul:=mul_le_mul_of_nonneg_right hcast hQ.le
    calc (a:ℝ) * (n:ℝ) ^ w + 2 ^ 128 * (B:ℝ) ^ w
        = ((32 * (B:ℝ) ^ w * 2 ^ 128 + 32 * (a:ℝ) * (n:ℝ) ^ w) * 2 ^ 128) /
            (32 * 2 ^ 128):=by field_simp; ring
      _≤(25 * (2:ℝ) ^ g * (n:ℝ) ^ w * 2 ^ 128) / (32 * 2 ^ 128):=by gcongr
      _=25 * (32 * 2 ^ 128)⁻¹ * (2 ^ 128 * (n:ℝ) ^ w * 2 ^ g):=by field_simp
  have hn0:(n:ℝ≥0∞)≠0:=by exact_mod_cast hn.ne'
  have hfin:(2:ℝ≥0∞)⁻¹ ^ g * (((a:ℕ):ℝ≥0∞) / ((2 ^ 128:ℕ):ℝ≥0∞) +
      ((B:ℝ≥0∞) / n) ^ w) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨?_,?_⟩)
    · exact ENNReal.div_ne_top (by simp) (by simp)
    · exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0)
  rw [← ENNReal.toReal_le_toReal hfin
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))))]
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    ENNReal.toReal_div,ENNReal.toReal_natCast]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  exact key
theorem eOod_tailE2_le {ko ℓ h κ' ℓ' h' kq t c:ℕ} {hκ:0 + ℓ' + κ'=ko + 1}
    {hko:ko + 1 < 64} {hℓ:1≤ℓ} {hℓ':ℓ≤64} {hh:h≤64} {hh':h'≤64} {hc:0 < c}
    {hch:c * h≤128} {ht:t≤(kq + 1) * c} (g Lst:ℕ)
    (hadm:Lvm6.Params.admits (Lst.choose 2 * (ko + 1)) g=true) :
    eOod (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) g Lst ≤
      25 * (2:ℝ≥0∞)⁻¹ ^ 133:=by
  unfold eOod
  rw [card_E2]
  exact adm_le hadm
theorem eQry_tailE2_le {ko ℓ h κ' ℓ' h' kq t c:ℕ} {hκ:0 + ℓ' + κ'=ko + 1}
    {hko:ko + 1 < 64} {hℓ:1≤ℓ} {hℓ':ℓ≤64} {hh:h≤64} {hh':h'≤64} {hc:0 < c}
    {hch:c * h≤128} {ht:t≤(kq + 1) * c} (g Lst A:ℕ)
    (hq:32 * (A - 1) ^ t * 2 ^ 128 + 32 * (t + 1) * Lst * (2 ^ h) ^ t≤25 * 2 ^ g * (2 ^ h) ^ t) :
    eQry (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) g Lst A ≤
      25 * (2:ℝ≥0∞)⁻¹ ^ 133:=by
  unfold eQry
  rw [card_E2]
  exact qry_le (by positivity) hq
theorem eFin_finE2_le {κ ℓ h kq t c:ℕ} {hκ:κ < 64} {hℓ:1≤ℓ} {hℓ':ℓ≤64} {hh:h≤64}
    {hc:0 < c} {hch:c * h≤128} {ht:t≤(kq + 1) * c} (g A:ℕ)
    (hq:32 * (A - 1) ^ t * 2 ^ 128 + 32 * (t + 1) * 0 * (2 ^ h) ^ t≤25 * 2 ^ g * (2 ^ h) ^ t) :
    eFin (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) g A≤25 * (2:ℝ≥0∞)⁻¹ ^ 133:=by
  have:=qry_le (n:=2 ^ h) (by positivity) hq
  simp only [mul_zero,Nat.cast_zero,ENNReal.zero_div,zero_add] at this
  exact this
end Lvm6.Subfield32.Deployed
end

-- Subfield32Open.lean
section
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Polynomial Finset
open scoped ENNReal
noncomputable def imPoly (P:E2[X]):K[X] := ∑ j∈range (P.natDegree + 1),C (P.coeff j).im * X ^ j
theorem im_eval_algebraMap (P:E2[X]) (x:K) :
    (P.eval (algebraMap K E2 x)).im=(imPoly P).eval x:=by
  rw [eval_eq_sum_range,imPoly,eval_finsetSum]
  rw [show (∑ i∈range (P.natDegree + 1),P.coeff i * (algebraMap K E2 x) ^ i).im =
      ∑ i∈range (P.natDegree + 1),(P.coeff i * (algebraMap K E2 x) ^ i).im from
    map_sum (QuadraticAlgebra.imₗ _ _:E2 →ₗ[K] K) _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_pow,QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im]
  simp
theorem natDegree_imPoly_le (P:E2[X]):(imPoly P).natDegree≤P.natDegree:=by
  unfold imPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
theorem coeff_mem_range_of_agree {n d:ℕ} (P:E2[X]) (hP:P.natDegree≤d) (pts:Fin n→K)
    (hinj:Function.Injective pts) (S:Finset (Fin n)) (hS:d < S.card)
    (hval : ∀ x∈S,(P.eval (algebraMap K E2 (pts x))).im=0) (j:ℕ) :
    P.coeff j∈Set.range (algebraMap K E2):=by
  have h0:imPoly P=0:=by
    by_contra hne
    have hroots:S.card≤(imPoly P).roots.toFinset.card:=by
      refine Finset.card_le_card_of_injOn pts (fun x hx ↦ ?_) hinj.injOn
      rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hne,IsRoot,← im_eval_algebraMap]
      exact hval x hx
    have:=(hroots.trans (Multiset.toFinset_card_le _)).trans (card_roots' _)
    have:=this.trans ((natDegree_imPoly_le P).trans hP)
    omega
  refine ⟨(P.coeff j).re,QuadraticAlgebra.ext rfl ?_⟩
  rw [QuadraticAlgebra.algebraMap_im]
  by_cases hj:j≤P.natDegree
  · have:=congrArg (fun Q ↦ Q.coeff j) h0
    simp only [imPoly,finsetSum_coeff,coeff_C_mul,coeff_X_pow,coeff_zero] at this
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Ne.symm hb]) (fun h ↦ absurd
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h)] at this
    simpa using this.symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl
theorem msgPolyF_map {κ:ℕ} (g:(Fin κ→Bool)→K) :
    msgPolyF (F:=E2) κ (fun u ↦ algebraMap K E2 (g u))=(msgPolyF (F:=K) κ g).map (algebraMap K E2):=by
  simp only [msgPolyF,LinearMap.coe_mk,AddHom.coe_mk,Polynomial.map_sum,
    Polynomial.smul_eq_C_mul,Polynomial.map_mul,Polynomial.map_C,novelF,Polynomial.map_map,
    Algebra.algebraMap_self,RingHom.comp_id]
theorem lowMsgF_map {κ:ℕ} (hκ:κ≤64) (P:K[X]) :
    lowMsgF (F:=E2) κ (P.map (algebraMap K E2))=fun u ↦ algebraMap K E2 (lowMsgF (F:=K) κ P u):=by
  apply msgPolyF_injective (F:=E2) hκ
  rw [msgPolyF_lowMsgF hκ,msgPolyF_map,msgPolyF_lowMsgF hκ,vanF,vanF,Algebra.algebraMap_self,
    Polynomial.map_id]
  exact (map_modByMonic (algebraMap K E2)
    (show (vanishing κ).Monic from monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _)).symm
end Lvm6.Subfield32.Deployed
end

-- Subfield32NumT.lean
section
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner Finset
open scoped ENNReal NNReal
theorem eOod2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c:ℕ} {hκ:0 + ℓ' + κ'=ko + 1}
    {hko:ko + 1 < 64} {hℓ:1≤ℓ} {hℓ':ℓ≤64} {hh:h≤64} {hh':h'≤64} {hc:0 < c}
    {hch:c * h≤128} {ht:t≤(kq + 1) * c} (T Lst:ℕ)
    (hadm:Params17BS.oodPairOK Lst (ko + 1) T=true) :
    eOod2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤
      Params17BS.εIB_enn:=by
  have hn:=Params17BS.oodPair_le_εI hadm
  have hc':((((Lst.choose 2 * (ko + 1) ^ 2 * T:ℕ):ℝ≥0) * (2:ℝ≥0)⁻¹ ^ 320:ℝ≥0):ℝ≥0∞) ≤
      ((Params17BS.εIB:ℝ≥0):ℝ≥0∞):=ENNReal.coe_le_coe.mpr hn
  rw [Params17BS.εIB_coe] at hc'
  simp only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_inv_two,ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc'
  refine le_of_eq_of_le ?_ hc'
  show thrP T * ((Lst.choose 2 * (ko + 1) ^ 2:ℕ):ℝ≥0∞) / (Fintype.card E2:ℝ≥0∞) ^ 2=_
  simp only [card_E2,thrP_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  rw [div_eq_mul_inv,← pow_mul,ENNReal.inv_pow]
  ring
theorem eQry2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c:ℕ} {hκ:0 + ℓ' + κ'=ko + 1}
    {hko:ko + 1 < 64} {hℓ:1≤ℓ} {hℓ':ℓ≤64} {hh:h≤64} {hh':h'≤64} {hc:0 < c}
    {hch:c * h≤128} {ht:t≤(kq + 1) * c} (T Lst A:ℕ)
    (hq:2048 * T * ((A - 1) ^ t * 2 ^ 128 + (t + 2) * Lst * (2 ^ h) ^ t)≤Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    eQry2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst A ≤
      Params17BS.εIB_enn:=by
  have:=qryT_le (n:=2 ^ h) (a:=(t + 2) * Lst) (by positivity) hq
  unfold eQry2T
  rw [card_E2]
  exact this
theorem eFinT_finE2_le {κ ℓ h kq t c:ℕ} {hκ:κ < 64} {hℓ:1≤ℓ} {hℓ':ℓ≤64} {hh:h≤64}
    {hc:0 < c} {hch:c * h≤128} {ht:t≤(kq + 1) * c} (T A:ℕ)
    (hq:2048 * T * ((A - 1) ^ t * 2 ^ 128)≤Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    eFinT (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) T A≤Params17BS.εIB_enn:=by
  have:=qryT_le (n:=2 ^ h) (a:=0) (by positivity) (by simpa only [zero_mul,add_zero] using hq)
  simp only [Nat.cast_zero,ENNReal.zero_div,zero_add] at this
  exact this
end Lvm6.Subfield32.Deployed
end
