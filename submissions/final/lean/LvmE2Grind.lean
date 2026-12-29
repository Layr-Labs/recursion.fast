import LvmFieldE2
import LvmWhirLevelMidSpec
import LvmFrontMech
set_option autoImplicit false
namespace LeanVM.Parameters
open Finset LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
def e2OfE (c:E):E2:=⟨c.limb 0,c.limb 1⟩
def eSplit:E ≃ E2 × K where
  toFun c:=(e2OfE c,c.limb 2)
  invFun p:=E.ofLimbs p.1.re p.1.im p.2
  left_inv c:=E.ext fun i ↦ by fin_cases i <;> simp [e2OfE]
  right_inv p:=by
    obtain ⟨⟨a,b⟩,c⟩:=p
    simp [e2OfE]
theorem kToNat_lt (a:K):kToNat a < 2 ^ 64:=a.toBitVec.isLt
theorem powOK_iff_lane2 {g:ℕ} (hg:g≤64) (c:E) :
    powOK g c↔kToNat (c.limb 2) < 2 ^ (64 - g):=by
  have hlow:kToNat (c.limb 0) + 2 ^ 64 * kToNat (c.limb 1) < 2 ^ 128:=by
    have h0:=kToNat_lt (c.limb 0)
    have h1:=kToNat_lt (c.limb 1)
    have:2 ^ 64 * kToNat (c.limb 1)≤2 ^ 64 * (2 ^ 64 - 1):=Nat.mul_le_mul_left _ (by (clear * - c g h1; omega))
    (clear * - c g h0 h1; omega)
  have hsplit:2 ^ (192 - g)=2 ^ 128 * 2 ^ (64 - g):=by
    rw [← pow_add]
    congr 1
    (clear * - g hg c; omega)
  rw [powOK,eToNat,hsplit]
  set L:=kToNat (c.limb 0) + 2 ^ 64 * kToNat (c.limb 1)
  set h:=kToNat (c.limb 2)
  constructor
  · intro hl
    by_contra hh
    have:2 ^ 128 * 2 ^ (64 - g)≤2 ^ 128 * h:=Nat.mul_le_mul_left _ (not_lt.mp hh)
    (clear * - g c hlow hl hh; omega)
  · intro hh
    have:2 ^ 128 * (h + 1)≤2 ^ 128 * 2 ^ (64 - g):=Nat.mul_le_mul_left _ hh
    rw [Nat.mul_succ] at this
    (clear * - L h g c hlow hh; omega)
theorem card_kToNat_lt {k:ℕ} (hk:k≤64) :
    (univ.filter fun a:K ↦ kToNat a < 2 ^ k).card=2 ^ k:=by
  have h1:(univ.filter fun a:K ↦ kToNat a < 2 ^ k).card =
      (univ.filter fun x:Fin (2 ^ 64) ↦ (x:ℕ) < 2 ^ k).card:=by
    rw [← Finset.card_map BF64.equivFin.toEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map_equiv,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  rw [h1,Fin.card_filter_val_lt]
  exact min_eq_right (Nat.pow_le_pow_right (by norm_num) hk)
theorem card_powOK_prod {g:ℕ} (hg:g≤64) (P:E2→Prop) [DecidablePred P] :
    (univ.filter fun c:E ↦ powOK g c∧P (e2OfE c)).card =
      (univ.filter P).card * 2 ^ (64 - g):=by
  rw [← card_kToNat_lt (k:=64 - g) (by (clear * - g hg; omega)),← Finset.card_product,← Finset.card_map eSplit.toEmbedding]
  congr 1
  ext ⟨y,a⟩
  simp only [Finset.mem_map_equiv,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product]
  rw [powOK_iff_lane2 hg]
  simp only [eSplit,Equiv.coe_fn_symm_mk]
  have h0:(E.ofLimbs y.re y.im a).limb 2=a:=by simp
  have h1:e2OfE (E.ofLimbs y.re y.im a)=y:=by
    simp only [e2OfE,limb_ofLimbs]
    rfl
  rw [h0,h1,and_comm]
theorem avgE_powOK_prod {g:ℕ} (hg:g≤64) (P:E2→Prop) [DecidablePred P] :
    avgE (fun c ↦ indE (powOK g c∧P (e2OfE c))) =
      (2:ℝ≥0∞)⁻¹ ^ g * ((univ.filter P).card * ((2:ℝ≥0∞) ^ 128)⁻¹):=by
  have h:(2:ℝ≥0∞) ^ 192=2 ^ g * 2 ^ 128 * 2 ^ (64 - g):=by
    rw [← pow_add,← pow_add]
    congr 1
    (clear * - g hg; omega)
  rw [← card_filter_eq_avgE,card_powOK_prod hg,card_E,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,h,ENNReal.mul_inv (by simp) (by simp),ENNReal.mul_inv (by simp) (by simp),
    ENNReal.inv_pow]
  have h2:((2:ℝ≥0∞) ^ (64 - g))⁻¹ * 2 ^ (64 - g)=1 :=
    ENNReal.inv_mul_cancel (by simp) (by simp)
  calc (2:ℝ≥0∞)⁻¹ ^ g * (2 ^ 128)⁻¹ * (2 ^ (64 - g))⁻¹ * ((univ.filter P).card * 2 ^ (64 - g))
      = (2:ℝ≥0∞)⁻¹ ^ g * (2 ^ 128)⁻¹ * (univ.filter P).card *
          ((2 ^ (64 - g))⁻¹ * 2 ^ (64 - g)):=by ring
    _=_:=by rw [h2]; ring
open Polynomial in
theorem sz_escape_grind {g:ℕ} (hg:g≤64) {p:E2[X]} (hp:p≠0) {d:ℕ}
    (hd:p.natDegree≤d) :
    avgE (fun c ↦ indE (powOK g c∧p.eval (e2OfE c)=0)) ≤
      (2:ℝ≥0∞)⁻¹ ^ g * (d * ((2:ℝ≥0∞) ^ 128)⁻¹):=by
  classical
  rw [avgE_powOK_prod hg (fun y ↦ p.eval y=0)]
  gcongr
  have hsub:(univ.filter fun y:E2 ↦ p.eval y=0) ⊆ p.roots.toFinset:=by
    intro y hy
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hy)
  exact_mod_cast ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
    ((card_roots' p).trans hd)
def grpEps (L₀ c g:ℕ):ℚ:=L₀ * c / 2 ^ (128 + g)
def epsS:ℚ:=25 / 2 ^ 133
theorem table_arch7 :
    grpEps 1 1 1≤1 / 2 ^ 129∧grpEps 1 2 2≤1 / 2 ^ 129∧grpEps 1 3 3≤1 / 2 ^ 129 ∧
      grpEps 1 46 7≤1 / 2 ^ 129:=by
  unfold grpEps
  norm_num
theorem table_min :
    (grpEps 1 1 1≤epsS∧grpEps 1 2 2≤epsS∧grpEps 1 3 3≤epsS∧grpEps 1 46 7≤epsS) ∧
    (grpEps 1 1 1≤epsS∧grpEps 1 2 2≤epsS∧grpEps 1 3 2≤epsS∧grpEps 1 46 6≤epsS) ∧
    (¬ grpEps 1 3 2≤1 / 2 ^ 129 ∧ ¬ grpEps 1 46 6≤1 / 2 ^ 129):=by
  unfold grpEps epsS
  norm_num
theorem table_cand_fails :
    ¬ grpEps 29792 1 1≤epsS ∧ ¬ grpEps 29792 2 2≤epsS ∧ ¬ grpEps 29792 3 3≤epsS ∧
      ¬ grpEps 29792 46 7≤epsS:=by
  unfold grpEps epsS
  norm_num
theorem table_cand_least :
    (grpEps 29792 1 16≤epsS ∧ ¬ grpEps 29792 1 15≤epsS) ∧
    (grpEps 29792 2 17≤epsS ∧ ¬ grpEps 29792 2 16≤epsS) ∧
    (grpEps 29792 3 17≤epsS ∧ ¬ grpEps 29792 3 16≤epsS) ∧
    (grpEps 29792 46 21≤epsS ∧ ¬ grpEps 29792 46 20≤epsS):=by
  unfold grpEps epsS
  norm_num
noncomputable def grpEpsE (L₀ c g:ℕ):ℝ≥0∞ := L₀ * ((2:ℝ≥0∞)⁻¹ ^ g * (c * ((2:ℝ≥0∞) ^ 128)⁻¹))
theorem grpEpsE_eq (L₀ c g:ℕ) :
    grpEpsE L₀ c g=ENNReal.ofReal (grpEps L₀ c g):=by
  rw [grpEpsE,grpEps]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,pow_add,div_eq_mul_inv,
    ENNReal.mul_inv (by simp) (by simp),ENNReal.inv_pow,ENNReal.inv_pow]
  ring
theorem epsS_eq:(25:ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 133=ENNReal.ofReal epsS:=by
  rw [epsS]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,div_eq_mul_inv,ENNReal.inv_pow]
theorem table_arch7_εS :
    grpEpsE 1 1 1≤25 * (2:ℝ≥0∞)⁻¹ ^ 133∧grpEpsE 1 2 2≤25 * (2:ℝ≥0∞)⁻¹ ^ 133 ∧
      grpEpsE 1 3 3≤25 * (2:ℝ≥0∞)⁻¹ ^ 133∧grpEpsE 1 46 7≤25 * (2:ℝ≥0∞)⁻¹ ^ 133:=by
  simp only [grpEpsE_eq,epsS_eq]
  obtain ⟨h1,h2,h3,h4⟩:=(table_min).1
  exact ⟨ENNReal.ofReal_le_ofReal (by exact_mod_cast h1),ENNReal.ofReal_le_ofReal (by exact_mod_cast h2),
    ENNReal.ofReal_le_ofReal (by exact_mod_cast h3),ENNReal.ofReal_le_ofReal (by exact_mod_cast h4)⟩
end LeanVM.Parameters
