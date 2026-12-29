import HPQ2P1
import Subfield32Code
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Subfield32GlueXBInd
import CombinedCert
import Lvm6WhirST
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Lvm6.Whir.PQ.Gauss
open Finset
variable {F:Type} [Field F] [DecidableEq F]
structure GS (F:Type) where
  piv:ℕ→Bool
  T:ℕ→ℕ→F
def dot (N:ℕ) (u v:ℕ→F):F := ∑ j∈range N,u j * v j
def pivs (N:ℕ) (st:GS F):Finset ℕ:=(range N).filter fun p ↦ st.piv p=true
def gred (N:ℕ) (st:GS F) (v:ℕ→F):ℕ→F:=fun q ↦ v q - ∑ p∈pivs N st,v p * st.T p q
def firstNZ (N:ℕ) (w:ℕ→F):Option ℕ:=(List.range N).find? fun j ↦ decide (w j≠0)
def gstep (N:ℕ) (st:GS F) (v:ℕ→F):GS F :=
  match firstNZ N (gred N st v) with
  | none => st
  | some j =>
    ⟨Function.update st.piv j true,fun p q ↦
      if p=j then (gred N st v j)⁻¹ * gred N st v q
      else st.T p q - st.T p j * ((gred N st v j)⁻¹ * gred N st v q)⟩
def gauss (N:ℕ) (A:ℕ→ℕ→F):ℕ→GS F
  | 0 => ⟨fun _ ↦ false,fun _ _ ↦ 0⟩
  | k + 1 => gstep N (gauss N A k) (A k)
def firstFree (N:ℕ) (st:GS F):Option ℕ:=(List.range N).find? fun j ↦ !st.piv j
def kerVec (N:ℕ) (st:GS F) (j₀:ℕ):ℕ→F:=fun q ↦
  if q=j₀ then 1 else if q < N∧st.piv q=true then - st.T q j₀ else 0
def Red (N:ℕ) (st:GS F):Prop :=
  ∀ p∈pivs N st,st.T p p=1 ∧ ∀ p'∈pivs N st,p'≠p→st.T p p'=0
theorem mem_pivs {N:ℕ} {st:GS F} {p:ℕ}:p∈pivs N st↔p < N∧st.piv p=true:=by
  simp [pivs]
theorem gred_piv {N:ℕ} {st:GS F} (hR:Red N st) (v:ℕ→F) {p:ℕ} (hp:p∈pivs N st) :
    gred N st v p=0:=by
  simp only [gred]
  rw [Finset.sum_eq_single p (fun p' hp' hne ↦ by rw [(hR p' hp').2 p hp (Ne.symm hne),mul_zero])
    (fun h ↦ absurd hp h),(hR p hp).1,mul_one,sub_self]
theorem dot_sub_sum (N:ℕ) (st:GS F) (v c:ℕ→F) :
    dot N (gred N st v) c=dot N v c - ∑ p∈pivs N st,v p * dot N (st.T p) c:=by
  simp only [dot,gred,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
theorem firstNZ_none {N:ℕ} {w:ℕ→F} (h:firstNZ N w=none) : ∀ j < N,w j=0:=by
  intro j hj
  have:=List.find?_eq_none.1 h j (List.mem_range.2 hj)
  simpa using this
theorem firstNZ_some {N:ℕ} {w:ℕ→F} {j:ℕ} (h:firstNZ N w=some j):j < N∧w j≠0:=by
  have h1:=List.find?_some h
  have h2:=List.mem_range.1 (List.mem_of_find?_eq_some h)
  exact ⟨h2,by simpa using h1⟩
theorem red_gstep {N:ℕ} {st:GS F} (hR:Red N st) (v:ℕ→F):Red N (gstep N st v):=by
  unfold gstep
  split
  · exact hR
  · rename_i j hj
    obtain ⟨hjN,hw⟩:=firstNZ_some hj
    set w:=gred N st v
    have hjp:j∉pivs N st:=fun h ↦ hw (gred_piv hR v h)
    have hmem : ∀ p,p∈pivs N ⟨Function.update st.piv j true,fun p q ↦ if p=j then (w j)⁻¹ * w q
        else st.T p q - st.T p j * ((w j)⁻¹ * w q)⟩↔p=j∨p∈pivs N st:=by
      intro p
      simp only [mem_pivs,Function.update_apply]
      by_cases hpj:p=j
      · subst hpj; simp [hjN]
      · simp [hpj]
    intro p hp
    rw [hmem] at hp
    simp only
    rcases hp with rfl | hp
    · refine ⟨by simp [inv_mul_cancel₀ hw],fun p' hp' hne ↦ ?_⟩
      rw [hmem] at hp'
      rcases hp' with rfl | hp'
      · exact absurd rfl hne
      · simp [show w p'=0 from gred_piv hR v hp']
    · have hpj:p≠j:=fun h ↦ hjp (h ▸ hp)
      refine ⟨?_,fun p' hp' hne ↦ ?_⟩
      · simp [hpj,(hR p hp).1,show w p=0 from gred_piv hR v hp]
      · rw [hmem] at hp'
        rcases hp' with rfl | hp'
        · simp [hpj,inv_mul_cancel₀ hw]
        · simp [hpj,(hR p hp).2 p' hp' hne,show w p'=0 from gred_piv hR v hp']
theorem ker_gstep {N:ℕ} {st:GS F} (hR:Red N st) (v c:ℕ→F) :
    (∀ p∈pivs N (gstep N st v),dot N ((gstep N st v).T p) c=0) ↔
      dot N v c=0 ∧ ∀ p∈pivs N st,dot N (st.T p) c=0:=by
  unfold gstep
  split
  · rename_i hn
    have h0:dot N (gred N st v) c=0:=by
      simp only [dot]
      exact Finset.sum_eq_zero fun j hj ↦ by rw [firstNZ_none hn j (Finset.mem_range.1 hj),zero_mul]
    constructor
    · intro h
      refine ⟨?_,h⟩
      rw [dot_sub_sum] at h0
      rw [Finset.sum_eq_zero fun p hp ↦ by rw [h p hp,mul_zero],sub_zero] at h0
      exact h0
    · exact fun h ↦ h.2
  · rename_i j hj
    obtain ⟨hjN,hw⟩:=firstNZ_some hj
    set w:=gred N st v
    have hjp:j∉pivs N st:=fun h ↦ hw (gred_piv hR v h)
    have hmem : ∀ p,p∈pivs N ⟨Function.update st.piv j true,fun p q ↦ if p=j then (w j)⁻¹ * w q
        else st.T p q - st.T p j * ((w j)⁻¹ * w q)⟩↔p=j∨p∈pivs N st:=by
      intro p
      simp only [mem_pivs,Function.update_apply]
      by_cases hpj:p=j
      · subst hpj; simp [hjN]
      · simp [hpj]
    have dw:dot N (fun q ↦ (w j)⁻¹ * w q) c=(w j)⁻¹ * dot N w c:=by
      simp only [dot,Finset.mul_sum,mul_assoc]
    have dT : ∀ p,p≠j→dot N (fun q ↦ st.T p q - st.T p j * ((w j)⁻¹ * w q)) c =
        dot N (st.T p) c - st.T p j * ((w j)⁻¹ * dot N w c):=by
      intro p _
      simp only [dot,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
    have hwinv:(w j)⁻¹≠0:=inv_ne_zero hw
    simp only
    constructor
    · intro h
      have hwj:=h j ((hmem j).2 (Or.inl rfl))
      simp only [ite_true] at hwj
      rw [dw] at hwj
      have hw0:dot N w c=0:=(mul_eq_zero.1 hwj).resolve_left hwinv
      have hT : ∀ p∈pivs N st,dot N (st.T p) c=0:=by
        intro p hp
        have hpj:p≠j:=fun e ↦ hjp (e ▸ hp)
        have:=h p ((hmem p).2 (Or.inr hp))
        simp only [hpj,ite_false] at this
        rw [dT p hpj,hw0,mul_zero,mul_zero,sub_zero] at this
        exact this
      refine ⟨?_,hT⟩
      have:=dot_sub_sum N st v c
      rw [Finset.sum_eq_zero fun p hp ↦ by rw [hT p hp,mul_zero],sub_zero] at this
      rw [← this]; exact hw0
    · rintro ⟨hv,hT⟩ p hp
      have hw0:dot N w c=0:=by
        rw [dot_sub_sum,hv,Finset.sum_eq_zero fun p hp ↦ by rw [hT p hp,mul_zero],sub_zero]
      rw [hmem] at hp
      by_cases hpj:p=j
      · subst hpj; simp only [ite_true]; rw [dw,hw0,mul_zero]
      · simp only [hpj,ite_false]
        rw [dT p hpj,hw0,mul_zero,mul_zero,sub_zero]
        exact hT p (hp.resolve_left hpj)
theorem red_gauss (N:ℕ) (A:ℕ→ℕ→F) : ∀ k,Red N (gauss N A k)
  | 0 => fun p hp ↦ by simp [mem_pivs,gauss] at hp
  | k + 1 => red_gstep (red_gauss N A k) (A k)
theorem ker_gauss (N:ℕ) (A:ℕ→ℕ→F) (c:ℕ→F) : ∀ k,
    (∀ p∈pivs N (gauss N A k),dot N ((gauss N A k).T p) c=0) ↔ ∀ i < k,dot N (A i) c=0
  | 0 => by simp [mem_pivs,gauss]
  | k + 1 => by
    show (∀ p∈pivs N (gstep N (gauss N A k) (A k)),dot N ((gstep N (gauss N A k) (A k)).T p) c=0)↔_
    rw [ker_gstep (red_gauss N A k),ker_gauss N A c k]
    constructor
    · rintro ⟨h1,h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 i hi
      · exact h1
    · exact fun h ↦ ⟨h k (Nat.lt_succ_self k),fun i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩
theorem dot_kerVec {N:ℕ} {st:GS F} (hR:Red N st) {j₀:ℕ} (hj₀:j₀ < N) (hf:st.piv j₀=false)
    {p:ℕ} (hp:p∈pivs N st):dot N (st.T p) (kerVec N st j₀)=0:=by
  have hpj:p≠j₀:=fun e ↦ by rw [mem_pivs,e,hf] at hp; simp at hp
  simp only [dot,kerVec]
  rw [← Finset.sum_filter_add_sum_filter_not (range N) (fun q ↦ q=j₀)]
  have e1:(range N).filter (fun q ↦ q=j₀)={j₀}:=by
    ext q; simp only [mem_filter,mem_range,mem_singleton]; constructor
    · exact fun h ↦ h.2
    · rintro rfl; exact ⟨hj₀,rfl⟩
  rw [e1,Finset.sum_singleton,if_pos rfl,mul_one]
  rw [Finset.sum_eq_single_of_mem p (by simp [hpj,(mem_pivs.1 hp).1])]
  · rw [if_neg hpj,if_pos (mem_pivs.1 hp),(hR p hp).1]; ring
  · intro q hq hqp
    simp only [mem_filter,mem_range] at hq
    rw [if_neg hq.2]
    split_ifs with h
    · rw [(hR p hp).2 q (mem_pivs.2 h) hqp]; ring
    · ring
theorem gauss_ker (N nr:ℕ) (A:ℕ→ℕ→F) (h : ∃ c:ℕ→F,(∃ j < N,c j≠0) ∧ ∀ i < nr,dot N (A i) c=0) :
    ∃ j₀,firstFree N (gauss N A nr)=some j₀∧j₀ < N ∧
      kerVec N (gauss N A nr) j₀ j₀=1 ∧ ∀ i < nr,dot N (A i) (kerVec N (gauss N A nr) j₀)=0:=by
  set st:=gauss N A nr
  have hR:=red_gauss N A nr
  obtain ⟨c,⟨j,hjN,hcj⟩,hc⟩:=h
  have hcT:=(ker_gauss N A c nr).2 hc
  cases hff:firstFree N st with
  | none =>
    exfalso
    have hall : ∀ q < N,st.piv q=true:=fun q hq ↦ by
      have:=List.find?_eq_none.1 hff q (List.mem_range.2 hq)
      simpa using this
    apply hcj
    have:=hcT j (mem_pivs.2 ⟨hjN,hall j hjN⟩)
    simp only [dot] at this
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hjN) (fun q hq hqj ↦ by
      rw [(hR j (mem_pivs.2 ⟨hjN,hall j hjN⟩)).2 q (mem_pivs.2 ⟨Finset.mem_range.1 hq,
        hall q (Finset.mem_range.1 hq)⟩) hqj,zero_mul]),(hR j (mem_pivs.2 ⟨hjN,hall j hjN⟩)).1,
      one_mul] at this
    exact this
  | some j₀ =>
    have h1:=List.find?_some hff
    have h2:=List.mem_range.1 (List.mem_of_find?_eq_some hff)
    have hf:st.piv j₀=false:=by simpa using h1
    refine ⟨j₀,rfl,h2,by simp [kerVec],?_⟩
    exact (ker_gauss N A _ nr).1 fun p hp ↦ dot_kerVec hR h2 hf hp
def Ech (N:ℕ) (st:GS F):Prop := ∀ p∈pivs N st,∀ q < p,st.T p q=0
theorem firstNZ_before {N:ℕ} {w:ℕ→F} {j:ℕ} (h:firstNZ N w=some j) : ∀ q < j,w q=0:=by
  intro q hq
  have:=(List.find?_range_eq_some.1 h).2.2 q hq
  simpa using this
theorem ech_gstep {N:ℕ} {st:GS F} (hR:Red N st) (hE:Ech N st) (v:ℕ→F):Ech N (gstep N st v):=by
  unfold gstep
  split
  · exact hE
  · rename_i j hj
    obtain ⟨hjN,hw⟩:=firstNZ_some hj
    have hb:=firstNZ_before hj
    set w:=gred N st v
    have hmem : ∀ p,p∈pivs N ⟨Function.update st.piv j true,fun p q ↦ if p=j then (w j)⁻¹ * w q
        else st.T p q - st.T p j * ((w j)⁻¹ * w q)⟩↔p=j∨p∈pivs N st:=by
      intro p
      simp only [mem_pivs,Function.update_apply]
      by_cases hpj:p=j
      · subst hpj; simp [hjN]
      · simp [hpj]
    intro p hp q hq
    rw [hmem] at hp
    simp only
    rcases hp with rfl | hp
    · simp [hb q hq]
    · have hjp:p≠j:=fun e ↦ hw (by rw [← e]; exact gred_piv hR v hp)
      rw [if_neg hjp,hE p hp q hq]
      rcases lt_or_gt_of_ne hjp with h | h
      · rw [hb q (by omega)]; ring
      · rw [hE p hp j h]; ring
theorem ech_gauss (N:ℕ) (A:ℕ→ℕ→F) : ∀ k,Ech N (gauss N A k)
  | 0 => fun p hp ↦ by simp [mem_pivs,gauss] at hp
  | k + 1 => ech_gstep (red_gauss N A k) (ech_gauss N A k) (A k)
theorem kerVec_above {N:ℕ} {st:GS F} (hE:Ech N st) {j₀ q:ℕ} (hq:j₀ < q) :
    kerVec N st j₀ q=0:=by
  simp only [kerVec,if_neg (Nat.ne_of_gt hq)]
  split_ifs with h
  · rw [hE q (mem_pivs.2 h) j₀ hq,neg_zero]
  · rfl
open Polynomial in
noncomputable def polyOf (N:ℕ) (c:ℕ→F):F[X] := ∑ j∈range N,C (c j) * X ^ j
open Polynomial in
theorem coeff_polyOf (N:ℕ) (c:ℕ→F) (j:ℕ):(polyOf N c).coeff j=if j < N then c j else 0:=by
  simp [polyOf,coeff_C_mul_X_pow,Finset.sum_ite_eq']
open Polynomial in
theorem kerPoly_monic {N:ℕ} {st:GS F} (hE:Ech N st) {j₀:ℕ} (hj₀:j₀ < N) :
    (polyOf N (kerVec N st j₀)).Monic∧(polyOf N (kerVec N st j₀)).natDegree=j₀:=by
  have hc : ∀ j,(polyOf N (kerVec N st j₀)).coeff j=if j < N then kerVec N st j₀ j else 0 :=
    coeff_polyOf N _
  have h1:(polyOf N (kerVec N st j₀)).coeff j₀=1:=by rw [hc,if_pos hj₀]; simp [kerVec]
  have h0 : ∀ q,j₀ < q→(polyOf N (kerVec N st j₀)).coeff q=0:=fun q hq ↦ by
    rw [hc]; split_ifs
    · exact kerVec_above hE hq
    · rfl
  have hd:(polyOf N (kerVec N st j₀)).natDegree=j₀:=by
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.2 fun q hq ↦ h0 q (by exact_mod_cast hq)
    · exact le_natDegree_of_ne_zero (by rw [h1]; exact one_ne_zero)
  exact ⟨by rw [Monic,leadingCoeff,hd,h1],hd⟩
end Lvm6.Whir.PQ.Gauss
end
section
/-!
# N1: `B = GF(2^32) ⊂ E2 = GF(2^128)`, the L2 domain in `B`, and the B-row re-reading
crypto-notes' PQ Lean (`ProjectedQuotients/*`) works over `{B K : Type} [Field B] [Fintype B]
[Field K] [Algebra B K] [Fintype K]` with `c = finrank B K`, a sample generator
`IsGenerator B ξ := IntermediateField.adjoin B {ξ} = ⊤` (`PolyMultLevels.IsGenerator`), points
`x : ι → B` (or `Dom : Finset B`) and a `B`-valued word `U : ι → W → B`. This file supplies those
objects for the leader's L2 (shape B):
* **`B32`**: `{x ∈ E2 | x^(2^32) = x}` as a `Subfield E2`; `card_B32 : |B32| = 2^32`,
  **`finrank_B32 : finrank B32 E2 = 4`**.
* **`isGen_B32_iff`**: `adjoin B32 {ξ} = ⊤ ↔ ξ.im ≠ 0` (`ξ ∉ K`), **`isGen_B32_omega`** (the
  generator `ω` of `E2 = K[ω]`), `card_gens_B32 : #{ξ | adjoin B32 {ξ} = ⊤} = 2^128 − 2^64`.
* **Domain inclusion**: `point_mem_B32 : v < 2^32 → algebraMap K E2 (point v) ∈ B32`; the leader's
  L2 positions `domE h` (`h ≤ 32`, deployed `h = 22`) factor through **`domB h : Fin (2^h) ↪ B32`**
  (`domE_eq_domB`). Distinctness of the `2^22` symbol points is the embedding `domB 22`
  (`domB_injective`, `card_DomB`); it is proved from `point_injOn`, not by enumeration.
* **The leaf-to-row transform (Prop. E)**, generic over a tower `B ⊆ F` and a `B`-basis `b` of `F`:
  `coordPoly b g t` (coordinate `t` of every coefficient of `g`); `eval_coordPoly`:
  `coordPoly b g t (c) = b.repr (g (c)) t` for `c ∈ B`; `coordTuple`, `rereadW`; **`agree_reread`**:
  the agreement set of an `F`-tuple with an `F`-word equals the agreement set of its coordinate
  tuple with the re-read `B`-word; `degLE_coordTuple`; `coordTuple_injective`; `leaf_eq_sum`
  (a leaf is recovered from its `B`-row).
* **Fallback `B = K = GF(2^64)`, `c = 2`**: `finrank_K_E2 : finrank K E2 = 2`, `isGen_K_iff`,
  `isGen_K_omega`; the domain is `point` itself.
-/
set_option autoImplicit false
namespace Lvm6.PQFields
open LeanVM.Parameters Polynomial Module Finset
open LeanVM.Protocol.Whir.AffineCombiner (agree mem_agree DegLE)
instance charP_E2:CharP E2 2:=charP_of_injective_algebraMap (algebraMap K E2).injective 2
theorem card_K:Fintype.card K=2 ^ 64:=BF64.card_bf64
def fix (n:ℕ):Subfield E2:=(iterateFrobenius E2 2 n).eqLocusField (RingHom.id E2)
theorem mem_fix {n:ℕ} {x:E2}:x∈fix n↔x ^ 2 ^ n=x:=by
  simp [fix,RingHom.eqLocusField,iterateFrobenius_def]
theorem pow_two_pow_add (n:ℕ) (x:E2) (m:ℕ):x ^ 2 ^ (n + m)=(x ^ 2 ^ n) ^ 2 ^ m:=by
  rw [pow_add,pow_mul]
theorem card_fix_le {n:ℕ} (hn:1≤n) :
    (univ.filter fun x:E2 ↦ x ^ 2 ^ n=x).card≤2 ^ n:=by
  have h1:1 < 2 ^ n:=Nat.one_lt_two_pow (by omega)
  have hne:(X ^ 2 ^ n - X:E2[X])≠0:=X_pow_sub_X_ne_zero h1
  calc (univ.filter fun x:E2 ↦ x ^ 2 ^ n=x).card
      ≤ (X ^ 2 ^ n - X:E2[X]).roots.toFinset.card:=by
        refine card_le_card fun x hx ↦ ?_
        rw [mem_filter] at hx
        rw [Multiset.mem_toFinset,mem_roots hne,IsRoot,eval_sub,eval_pow,eval_X,hx.2,sub_self]
    _≤(X ^ 2 ^ n - X:E2[X]).roots.card:=Multiset.toFinset_card_le _
    _≤(X ^ 2 ^ n - X:E2[X]).natDegree:=card_roots' _
    _=2 ^ n:=natDegree_X_pow_sub_X h1
theorem algebraMap_K_pow (a:K):(algebraMap K E2 a) ^ 2 ^ 64=algebraMap K E2 a:=by
  rw [← map_pow,← card_K,FiniteField.pow_card]
theorem algebraMap_K_im (a:K):(algebraMap K E2 a).im=0:=rfl
theorem eq_algebraMap_of_im {x:E2} (h:x.im=0):x=algebraMap K E2 x.re :=
  QuadraticAlgebra.ext rfl h
theorem pow64_iff {x:E2}:x ^ 2 ^ 64=x↔x.im=0:=by
  classical
  refine ⟨fun hx ↦ ?_,fun h ↦ by rw [eq_algebraMap_of_im h]; exact algebraMap_K_pow _⟩
  have hsub:univ.image (algebraMap K E2) ⊆ univ.filter fun x:E2 ↦ x ^ 2 ^ 64=x :=
    fun y hy ↦ by
      obtain ⟨a,-,rfl⟩:=mem_image.1 hy
      exact mem_filter.2 ⟨mem_univ _,algebraMap_K_pow a⟩
  have hcard:(univ.image (algebraMap K E2)).card=2 ^ 64:=by
    rw [card_image_of_injective _ (algebraMap K E2).injective,card_univ,card_K]
  have heq:=eq_of_subset_of_card_le hsub (by rw [hcard]; exact card_fix_le (by norm_num))
  have hmem:x∈univ.image (algebraMap K E2):=heq ▸ mem_filter.2 ⟨mem_univ _,hx⟩
  obtain ⟨a,-,rfl⟩:=mem_image.1 hmem
  rfl
private theorem frob_fold (n a : Nat) :
    Lvm.FK.frobN n a =
    let sh := fun x i => Nat.mod (Nat.shiftLeft x i) 18446744073709551616
    let widen := fun x i m => Nat.land (Nat.lor x (sh x i)) m
    let spread := fun x =>
      let x := Nat.land x 0x00000000FFFFFFFF
      let x := widen x 16 0x0000FFFF0000FFFF
      let x := widen x 8 0x00FF00FF00FF00FF
      let x := widen x 4 0x0F0F0F0F0F0F0F0F
      let x := widen x 2 0x3333333333333333
      widen x 1 0x5555555555555555
    let reduce := fun lo hi =>
      let d := Nat.xor (Nat.xor (Nat.xor hi (Nat.shiftRight hi 63))
        (Nat.shiftRight hi 61)) (Nat.shiftRight hi 60)
      Nat.xor (Nat.xor (Nat.xor (Nat.xor lo d) (sh d 1)) (sh d 3)) (sh d 4)
    Nat.rec (motive := fun _ => Nat → Nat) id
      (fun _ next x => next (reduce (spread x) (spread (Nat.shiftRight x 32)))) n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Lvm.FK.frobN,ih] <;> rfl
private theorem frobN_coordinates :
    ∀ i:Fin 32,Lvm.FK.frobN 32 (Lvm6.Subfield32.coordinates[i.val]!) =
      Lvm6.Subfield32.coordinates[i.val]! := by
  simp only [frob_fold]
  decide +kernel
private theorem coordinates_lt : ∀ i:Fin 32,Lvm6.Subfield32.coordinates[i.val]! < 2 ^ 64:=by
  decide +kernel
private theorem ofBits_pow32 {c:ℕ} (hc:c < 2 ^ 64) (h:Lvm.FK.frobN 32 c=c) :
    K.ofBits c ^ 2 ^ 32=K.ofBits c:=by
  have e:K.ofBits c=Lvm.FK.toBF64 ⟨c.toUInt64⟩:=rfl
  have hv:(⟨c.toUInt64⟩:Lvm.FK).val.toNat=c:=by
    show c.toUInt64.toNat=c
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hc]
  have hf:Lvm.FK.frob 32 ⟨c.toUInt64⟩=⟨c.toUInt64⟩:=by
    rw [Lvm.FK.eq_iff_toNat,Lvm.FK.frob_toNat,hv,h]
  rw [e,← Lvm.FK.toBF64_npow,← Lvm.FK.frob_eq_pow,hf]
private theorem pow32_add {a b:K} (ha:a ^ 2 ^ 32=a) (hb:b ^ 2 ^ 32=b) :
    (a + b) ^ 2 ^ 32=a + b:=by
  rw [add_pow_char_pow,ha,hb]
theorem point_pow32 : ∀ {v:ℕ},v < 2 ^ 32→Lvm6.Subfield32.point v ^ 2 ^ 32 =
    Lvm6.Subfield32.point v:=by
  suffices h : ∀ n≤32,∀ v < 2 ^ n,Lvm6.Subfield32.point v ^ 2 ^ 32=Lvm6.Subfield32.point v from
    fun {v} hv ↦ h 32 le_rfl v hv
  intro n
  induction n with
  | zero =>
    intro _ v hv
    obtain rfl:v=0:=by simpa using hv
    rw [Lvm6.Subfield32.point_zero,zero_pow (by positivity)]
  | succ n ih =>
    intro hn v hv
    by_cases hlt:v < 2 ^ n
    · exact ih (by omega) v hlt
    obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le (not_lt.1 hlt)
    have hu:u < 2 ^ n:=by rw [pow_succ] at hv; omega
    rw [LeanVM.Protocol.Whir.two_pow_add_eq_xor hu,Lvm6.Subfield32.point_xor]
    refine pow32_add ?_ (ih (by omega) u hu)
    have hi:n < 32:=by omega
    have e:Lvm6.Subfield32.point (2 ^ n) =
        K.ofBits (Lvm6.Subfield32.coordinates[(⟨n,hi⟩:Fin 32).val]!):=by
      rw [Lvm6.Subfield32.point,Lvm6.Subfield32.coordinates_exact ⟨n,by omega⟩]
    rw [e]
    exact ofBits_pow32 (coordinates_lt ⟨n,hi⟩) (frobN_coordinates ⟨n,hi⟩)
def B32:Subfield E2:=fix 32
theorem mem_B32 {x:E2}:x∈B32↔x ^ 2 ^ 32=x:=mem_fix
theorem point_mem_B32 {v:ℕ} (hv:v < 2 ^ 32) :
    algebraMap K E2 (Lvm6.Subfield32.point v)∈B32:=by
  rw [mem_B32,← map_pow,point_pow32 hv]
theorem pow64_of_mem_B32 {x:E2} (hx:x∈B32):x ^ 2 ^ 64=x:=by
  rw [mem_B32] at hx
  rw [show 64=32 + 32 from rfl,pow_two_pow_add,hx,hx]
theorem im_of_mem_B32 {x:E2} (hx:x∈B32):x.im=0:=pow64_iff.1 (pow64_of_mem_B32 hx)
noncomputable instance:Fintype B32:=Fintype.ofFinite _
noncomputable def domB (h:ℕ) (hh:h≤32):Fin (2 ^ h) ↪ B32 where
  toFun p:=⟨algebraMap K E2 (Lvm6.Subfield32.point p),
    point_mem_B32 (lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by norm_num) hh))⟩
  inj' p q hpq:=by
    have hb : ∀ r:Fin (2 ^ h),(r:ℕ) < 2 ^ 64:=fun r ↦
      lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact Fin.ext (Lvm6.Subfield32.point_injOn (hb p) (hb q)
      ((algebraMap K E2).injective (congrArg Subtype.val hpq)))
@[simp] theorem domB_coe (h:ℕ) (hh:h≤32) (p:Fin (2 ^ h)) :
    ((domB h hh p:B32):E2)=algebraMap K E2 (Lvm6.Subfield32.point p):=rfl
theorem domE_eq_domB (h:ℕ) (hh:h≤32) (p:Fin (2 ^ h)) :
    Lvm6.Subfield32.Deployed.domE h (by omega) p=algebraMap B32 E2 (domB h hh p):=rfl
theorem domB_injective (h:ℕ) (hh:h≤32):Function.Injective (domB h hh) :=
  (domB h hh).injective
noncomputable def DomB (h:ℕ) (hh:h≤32):Finset B32:=univ.map (domB h hh)
theorem card_DomB (h:ℕ) (hh:h≤32):(DomB h hh).card=2 ^ h:=by
  simp [DomB]
noncomputable def domBEquiv (h:ℕ) (hh:h≤32):Fin (2 ^ h) ≃ DomB h hh :=
  Equiv.ofBijective (fun p ↦ ⟨domB h hh p,mem_map_of_mem _ (mem_univ p)⟩)
    ⟨fun p q hpq ↦ domB_injective h hh (congrArg Subtype.val hpq),fun ⟨y,hy⟩ ↦ by
      obtain ⟨p,-,rfl⟩:=mem_map.1 hy
      exact ⟨p,rfl⟩⟩
@[simp] theorem domBEquiv_apply (h:ℕ) (hh:h≤32) (p:Fin (2 ^ h)) :
    ((domBEquiv h hh p:DomB h hh):B32)=domB h hh p:=rfl
theorem card_B32:Fintype.card B32=2 ^ 32:=by
  classical
  apply le_antisymm
  · have:Fintype.card B32=(univ.filter fun x:E2 ↦ x ^ 2 ^ 32=x).card:=by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ mem_B32)
    rw [this]
    exact card_fix_le (by norm_num)
  · simpa using Fintype.card_le_of_injective _ (domB_injective 32 le_rfl)
theorem finrank_B32:finrank B32 E2=4:=by
  have h:=Module.card_eq_pow_finrank (K:=B32) (V:=E2)
  rw [card_E2,card_B32,← pow_mul] at h
  have:=Nat.pow_right_injective (le_refl 2) h
  omega
noncomputable def basisB32:Basis (Fin 4) B32 E2:=Module.finBasisOfFinrankEq B32 E2 finrank_B32
def omega:E2:=QuadraticAlgebra.omega
theorem omega_im:omega.im=1:=rfl
theorem eq_re_add_im (x:E2):x=algebraMap K E2 x.re + algebraMap K E2 x.im * omega:=by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [omega]
def fix64B:IntermediateField B32 E2 :=
  (fix 64).toIntermediateField fun x ↦ mem_fix.2 (pow64_of_mem_B32 x.2)
theorem isGen_B32_iff (ξ:E2):IntermediateField.adjoin B32 {ξ} = ⊤ ↔ ξ.im≠0:=by
  classical
  constructor
  · intro h hξ
    have hle:IntermediateField.adjoin B32 {ξ}≤fix64B :=
      IntermediateField.adjoin_simple_le_iff.2 (mem_fix.2 (pow64_iff.2 hξ))
    have hω:omega∈fix64B:=hle (h ▸ IntermediateField.mem_top)
    have:=pow64_iff.1 (mem_fix.1 hω)
    rw [omega_im] at this
    exact one_ne_zero this
  · intro hξ
    by_contra hne
    set L:=IntermediateField.adjoin B32 {ξ}
    have hξL:ξ∈L:=IntermediateField.mem_adjoin_simple_self B32 ξ
    have hcardL:=Module.card_eq_pow_finrank (K:=B32) (V:=L)
    rw [card_B32,← pow_mul] at hcardL
    set f:=finrank B32 L
    have hlo:2 ^ 32≤Fintype.card L:=by
      rw [← card_B32]
      exact Fintype.card_le_of_injective (algebraMap B32 L) (algebraMap B32 L).injective
    have hhi:Fintype.card L < 2 ^ 128:=by
      obtain ⟨z,hz⟩ : ∃ z,z∉L:=by
        by_contra hall
        push Not at hall
        exact hne (eq_top_iff.2 fun z _ ↦ hall z)
      rw [← card_E2]
      exact Fintype.card_subtype_lt hz
    rw [hcardL] at hlo hhi
    have h1:1≤f:=by
      by_contra h0
      have:f=0:=by omega
      rw [this] at hlo
      norm_num at hlo
    have h3:f≤3:=by
      by_contra h4
      have:2 ^ 128≤2 ^ (32 * f):=Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hpow:ξ ^ 2 ^ (32 * f)=ξ:=by
      have:=FiniteField.pow_card (⟨ξ,hξL⟩:L)
      rw [hcardL] at this
      exact congrArg Subtype.val this
    have h128:ξ ^ 2 ^ 128=ξ:=by rw [← card_E2]; exact FiniteField.pow_card ξ
    have h64:ξ ^ 2 ^ 64=ξ:=by
      interval_cases f
      · rw [show 64=32 + 32 from rfl,pow_two_pow_add,hpow,hpow]
      · exact hpow
      · have e:ξ ^ 2 ^ 32=ξ:=by
          calc ξ ^ 2 ^ 32=(ξ ^ 2 ^ 96) ^ 2 ^ 32:=by rw [show 96=32 * 3 from rfl,hpow]
            _=ξ ^ 2 ^ 128:=by rw [← pow_two_pow_add]
            _=ξ:=h128
        rw [show 64=32 + 32 from rfl,pow_two_pow_add,e,e]
    exact hξ (pow64_iff.1 h64)
theorem isGen_B32_omega:IntermediateField.adjoin B32 {omega} = ⊤ :=
  (isGen_B32_iff omega).2 (by rw [omega_im]; exact one_ne_zero)
theorem card_im_zero:(univ.filter fun x:E2 ↦ x.im=0).card=2 ^ 64:=by
  classical
  have:univ.filter (fun x:E2 ↦ x.im=0)=univ.image (algebraMap K E2):=by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨fun h ↦ ⟨x.re,(eq_algebraMap_of_im h).symm⟩,fun ⟨a,ha⟩ ↦ ha ▸ algebraMap_K_im a⟩
  rw [this,card_image_of_injective _ (algebraMap K E2).injective,card_univ,card_K]
open Classical in
theorem card_gens_B32 :
    (univ.filter fun ξ:E2 ↦ IntermediateField.adjoin B32 {ξ} = ⊤).card=2 ^ 128 - 2 ^ 64:=by
  classical
  have e:univ.filter (fun ξ:E2 ↦ IntermediateField.adjoin B32 {ξ} = ⊤) =
      univ.filter fun ξ:E2 ↦ ¬ ξ.im=0:=filter_congr fun ξ _ ↦ isGen_B32_iff ξ
  rw [e,filter_not,card_sdiff_of_subset (filter_subset _ _),card_univ,card_E2,card_im_zero]
section Reread
variable {B F:Type*} [Field B] [Field F] [Algebra B F] {ι:Type*} (b:Basis ι B F)
noncomputable def coordPoly (g:F[X]) (t:ι):B[X] :=
  ∑ i∈range (g.natDegree + 1),monomial i (b.repr (g.coeff i) t)
theorem coeff_coordPoly (g:F[X]) (t:ι) (i:ℕ) :
    (coordPoly b g t).coeff i=b.repr (g.coeff i) t:=by
  rw [coordPoly,finsetSum_coeff]
  simp only [Polynomial.coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with hi
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero,Finsupp.zero_apply]
theorem natDegree_coordPoly_le (g:F[X]) (t:ι):(coordPoly b g t).natDegree≤g.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ by
    rw [coeff_coordPoly,coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi),map_zero,
      Finsupp.zero_apply]
theorem eval_coordPoly (g:F[X]) (t:ι) (c:B) :
    (coordPoly b g t).eval c=b.repr (g.eval (algebraMap B F c)) t:=by
  have hd:=natDegree_coordPoly_le b g t
  rw [eval_eq_sum_range' (n:=g.natDegree + 1) (by omega),
    eval_eq_sum_range' (n:=g.natDegree + 1) (by omega),map_sum,Finsupp.finsetSum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [coeff_coordPoly,← map_pow,← Algebra.commutes,← Algebra.smul_def,map_smul,
    Finsupp.smul_apply,smul_eq_mul,mul_comm]
theorem sum_coordPoly [Fintype ι] (g:F[X]) :
    ∑ t,C (b t) * (coordPoly b g t).map (algebraMap B F)=g:=by
  ext i
  rw [finsetSum_coeff]
  simp only [coeff_C_mul,coeff_map,coeff_coordPoly]
  conv_rhs => rw [← b.sum_repr (g.coeff i)]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Algebra.smul_def,mul_comm]
variable {ρ:Type*}
noncomputable def coordTuple (T:ρ→F[X]):ρ × ι→B[X]:=fun rt ↦ coordPoly b (T rt.1) rt.2
noncomputable def rereadW {n:Type*} (Q:ρ→n→F):ρ × ι→n→B :=
  fun rt j ↦ b.repr (Q rt.1 j) rt.2
noncomputable def liftT [Fintype ι] (V:ρ × ι→B[X]):ρ→F[X] :=
  fun r ↦ ∑ t,C (b t) * (V (r,t)).map (algebraMap B F)
theorem coordTuple_liftT [Fintype ι] (V:ρ × ι→B[X]):coordTuple b (liftT b V)=V:=by
  funext rt
  ext i
  rw [coordTuple,coeff_coordPoly,liftT,finsetSum_coeff]
  simp only [coeff_C_mul,coeff_map]
  have e : ∑ t,b t * algebraMap B F ((V (rt.1,t)).coeff i) =
      b.equivFun.symm fun t ↦ (V (rt.1,t)).coeff i:=by
    rw [Basis.equivFun_symm_apply]
    exact sum_congr rfl fun t _ ↦ by rw [Algebra.smul_def,mul_comm]
  rw [e,← Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
theorem liftT_coordTuple [Fintype ι] (T:ρ→F[X]):liftT b (coordTuple b T)=T :=
  funext fun r ↦ sum_coordPoly b (T r)
theorem degLE_liftT [Fintype ι] {d:ℕ} {V:ρ × ι→B[X]} (h:DegLE d V) :
    DegLE d (liftT (ρ:=ρ) b V):=fun r ↦
  natDegree_sum_le_of_forall_le _ _ fun t _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans (h (r,t)))
noncomputable def rereadU {n:Type*} (Q:ρ→n→F):n→ρ × ι→B:=fun j rt ↦ rereadW b Q rt j
theorem degLE_coordTuple {d:ℕ} {T:ρ→F[X]} (h:DegLE d T):DegLE d (coordTuple b T) :=
  fun rt ↦ (natDegree_coordPoly_le b _ _).trans (h rt.1)
theorem coordTuple_injective [Fintype ι]:Function.Injective (coordTuple (ρ:=ρ) b) :=
  fun T T' h ↦ funext fun r ↦ by
    rw [← sum_coordPoly b (T r),← sum_coordPoly b (T' r)]
    exact sum_congr rfl fun t _ ↦ by rw [show coordPoly b (T r) t=coordPoly b (T' r) t from
      congrFun h (r,t)]
theorem leaf_eq_sum [Fintype ι] {n:Type*} (Q:ρ→n→F) (r:ρ) (j:n) :
    Q r j = ∑ t,rereadW b Q (r,t) j • b t :=
  (b.sum_repr (Q r j)).symm
theorem rereadW_col_eq_iff {n:Type*} (Q Q':ρ→n→F) (j:n) :
    (∀ rt,rereadW b Q rt j=rereadW b Q' rt j) ↔ ∀ r,Q r j=Q' r j:=by
  constructor
  · intro h r
    exact b.repr.injective (Finsupp.ext fun t ↦ h (r,t))
  · intro h rt
    simp only [rereadW,h rt.1]
theorem rereadW_codeword {n:Type*} (domB:n→B) (T:ρ→F[X]) (rt:ρ × ι) (j:n) :
    rereadW b (fun r j ↦ (T r).eval (algebraMap B F (domB j))) rt j =
      (coordTuple b T rt).eval (domB j) :=
  (eval_coordPoly b _ _ _).symm
theorem agree_reread [Fintype ρ] [Fintype ι] {n:Type*} [Fintype n] [DecidableEq n]
    (domF:n ↪ F) (domB:n ↪ B) (hdom : ∀ j,domF j=algebraMap B F (domB j))
    (T:ρ→F[X]) (Q:ρ→n→F) :
    agree domF T Q=agree domB (coordTuple b T) (rereadW b Q):=by
  ext j
  rw [mem_agree,mem_agree]
  have e : ∀ rt:ρ × ι,(coordTuple b T rt).eval (domB j) =
      rereadW b (fun r j ↦ (T r).eval (domF j)) rt j:=fun rt ↦ by
    rw [rereadW,coordTuple,eval_coordPoly,hdom]
  simp only [e]
  exact (rereadW_col_eq_iff b (fun r j ↦ (T r).eval (domF j)) Q j).symm
end Reread
theorem agree_reread_L2 {m:ℕ} (h:ℕ) (hh:h≤32) (b:Basis (Fin 4) B32 E2)
    (T:Lvm6.Whir.Tup E2 m) (Q:Lvm6.Whir.Wd E2 (2 ^ h) m) :
    agree (Lvm6.Subfield32.Deployed.domE h (by omega)) T Q =
      agree (domB h hh) (coordTuple b T) (rereadW b Q) :=
  agree_reread b _ _ (domE_eq_domB h hh) T Q
theorem finrank_K_E2:finrank K E2=2:=by
  have h:=Module.card_eq_pow_finrank (K:=K) (V:=E2)
  rw [card_E2,card_K,← pow_mul] at h
  have:=Nat.pow_right_injective (le_refl 2) h
  omega
theorem isGen_K_iff (ξ:E2):IntermediateField.adjoin K {ξ} = ⊤ ↔ ξ.im≠0:=by
  constructor
  · intro h hξ
    have hle:IntermediateField.adjoin K {ξ} ≤ ⊥ := by
      rw [IntermediateField.adjoin_simple_le_iff,eq_algebraMap_of_im hξ]
      exact IntermediateField.algebraMap_mem _ _
    have hω:omega∈(⊥ : IntermediateField K E2):=hle (h ▸ IntermediateField.mem_top)
    obtain ⟨a,ha⟩:=IntermediateField.mem_bot.1 hω
    have:=congrArg QuadraticAlgebra.im ha
    rw [algebraMap_K_im,omega_im] at this
    exact zero_ne_one this
  · intro hξ
    have hξL:ξ∈IntermediateField.adjoin K {ξ}:=IntermediateField.mem_adjoin_simple_self K ξ
    set L:=IntermediateField.adjoin K {ξ}
    have hω:omega∈L:=by
      have e:omega=(algebraMap K E2 ξ.im)⁻¹ * (ξ - algebraMap K E2 ξ.re):=by
        have hne:algebraMap K E2 ξ.im≠0:=by
          rw [Ne,map_eq_zero_iff _ (algebraMap K E2).injective]; exact hξ
        rw [eq_comm,inv_mul_eq_iff_eq_mul₀ hne,sub_eq_iff_eq_add']
        exact eq_re_add_im ξ
      rw [e]
      exact L.mul_mem (L.inv_mem (L.algebraMap_mem _)) (L.sub_mem hξL (L.algebraMap_mem _))
    refine eq_top_iff.2 fun z _ ↦ ?_
    rw [eq_re_add_im z]
    exact L.add_mem (L.algebraMap_mem _) (L.mul_mem (L.algebraMap_mem _) hω)
theorem isGen_K_omega:IntermediateField.adjoin K {omega} = ⊤ :=
  (isGen_K_iff omega).2 (by rw [omega_im]; exact one_ne_zero)
open Classical in
theorem card_gens_K :
    (univ.filter fun ξ:E2 ↦ IntermediateField.adjoin K {ξ} = ⊤).card=2 ^ 128 - 2 ^ 64:=by
  have e:univ.filter (fun ξ:E2 ↦ IntermediateField.adjoin K {ξ} = ⊤) =
      univ.filter fun ξ:E2 ↦ ¬ ξ.im=0:=filter_congr fun ξ _ ↦ isGen_K_iff ξ
  rw [e,filter_not,card_sdiff_of_subset (filter_subset _ _),card_univ,card_E2,card_im_zero]
noncomputable def domK (h:ℕ) (hh:h≤64):Fin (2 ^ h) ↪ K where
  toFun p:=Lvm6.Subfield32.point p
  inj' p q hpq:=by
    have hb : ∀ r:Fin (2 ^ h),(r:ℕ) < 2 ^ 64:=fun r ↦
      lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    exact Fin.ext (Lvm6.Subfield32.point_injOn (hb p) (hb q) hpq)
theorem domE_eq_domK (h:ℕ) (hh:h≤64) (p:Fin (2 ^ h)) :
    Lvm6.Subfield32.Deployed.domE h hh p=algebraMap K E2 (domK h hh p):=rfl
theorem agree_reread_L2K {m:ℕ} (h:ℕ) (hh:h≤64) (b:Basis (Fin 2) K E2)
    (T:Lvm6.Whir.Tup E2 m) (Q:Lvm6.Whir.Wd E2 (2 ^ h) m) :
    agree (Lvm6.Subfield32.Deployed.domE h hh) T Q =
      agree (domK h hh) (coordTuple b T) (rereadW b Q) :=
  agree_reread b _ _ (domE_eq_domK h hh) T Q
end Lvm6.PQFields
end
section
/-!
# H-PQ2 interface: a named-array last level for the S leader (statements only)
Interface for the parallel provers of the H-PQ2 build (CN-SHIP, `campaign/cn-ship/PLAN.md`), against the
final S leader (`submissions/final/lean/` of the leader's entry). It replaces the leader's last level `finB`
(`FinOKS`/`FinOKSMchg`, `Subfield32Ladder.lean`), the level-1 → level-2 transition of `midB1` (`MidOKS`'s
`hgap`, `heO`/`heOT`, the list-weighted `heQ`/`heQT`, `glued2`, `den_wGlue`, `hglue`, `tailP2`, `TailFacts2`,
`card_qryBad2_le`), and level 2's descent (`fin_step`, `FinIn`, `RunFinS`, `descD`/`GoodL`), by:
* **N3** the level-2 record `FinPQ` (inner protocol + projection + response + queries), the level-1 record
  `MidLvPQ` (sample and answer in its tail), the ladder `LadPQ` with the constructor `LadPQ.last2` for the last
  two levels, the programs `tailPQ`, `termPQ`, `finPQP`, `ladPQP`, the hypotheses `FinOKPQ`, `LadOKPQ`, the
  extractor facts `FinSemPQ`, `OpenSemPQ`, and the specs `FinASpecPQ`, `FinASpecUPQ`, `LadASpecPQ`,
  `LadASpecUPQ`. Everything is generic over a **named array** `NamedIface` (the map `nm` from the level-2 word,
  a sample and an answer to the named fraction) and its success events `GammaGood`, `SmpGood`, `SmpCount`.
  H-PQ2 instantiates it with crypto-notes Thm 1G + Thm 4 + Lemma 6 (short samples in `E2 ⊃ B32`); split PM with
  RS-PM Thm 1 and the second polynomial (`post` = `mod σ^16`).
* **N0** the 1 → 2 composition, list-free (`ℓ' = 1`): `CardQryBadPQ`, `CardTBadPQ`, `TailASpecPQ`,
  `TailASpecUPQ`; escape `eQry2T L TQ 1 A = thrP TQ·((t + 2)/q + ((A − 1)/n)^t)`.
* **N4** `MidOKPQ` (the list-free `MidOKS` for level 1, MCHG fields included), `glued0`, `gluedCSum0`, the
  level-1 extractor step `MidStepPQ`.
* **N5** the level-2 extractor: `X2Step` (the machine step: crypto-notes Thm 2's extractor, a nonzero element of
  the kernel `𝒩(S)` on `Θ` agreeing columns, made monic and read), `FinSemRead`, the fuel `X2Fuel`.
* **The crossing from crypto-notes** (P1's port, `import Statements`): the deployed hypothesis is `Names` itself
  (`NamesAll`, from `row_unpacked` by `namesAll_of_row`, proved), carried to the ladder's counts by `NamesBridge`.
* The composition into the leader's top-level theorem: the seams `SeamDoom`, `SeamGood` (with leader controls
  `seamDoom_leader`, `seamGood_leader`), `ChainPQ`, and `ComposeLast2`, `ComposeDoom`, `ComposeGood`, which say
  that the level specs give the seams for `whirPQ` (statements; the proofs are `ladASpecS`'s mid case,
  `openASpecLS`'s and `openGoodA_B`'s with `ladPQP` for `ladPS`).
Field facts from CN-N1 (`PQFields.lean`, proved): `B32 ⊂ E2` (`card_B32 = 2^32`, `finrank_B32 = 4`), `domB`,
`domE_eq_domB`, `coordTuple`/`rereadW`/`liftT`, `agree_reread_L2`. The deployed named array is stated on the
`E2` side, at the leader's points `Deployed.domE 22`; crypto-notes' theorems are on the `B32` side, at `domB 22`.
`BridgePin` states the crossing (B-linear only; every `E2`-linear step stays on the `E2` side).
Every unproved fact is an explicit `def … : Prop`; nothing here is a `sorry` or an axiom. The level-2 escapes:
sample `eSmpT Ts ks N₁`, projection `eSmpT Tγ kg Nγ`, queries `eTermθ Tq t n Θ x`; the inner protocol's are inside
`InnerASpec` (each group `≤ εmax`); at the deployed ladder `εmax = εIB_enn = 2023·2^-139`.
Sources: CN-B `results/R1-*.md`, `R1-v2-box.md`, `R1-lean-plan.md`, `exp/critic-R1/VERDICT.md`; CN-A
`results/R1-*.md` §3-4, `R2-*.md`, `lean/PinnedLevel.lean` (`Pinned`, `readT` bodies copied),
`critic/AffineFold.lean`; crypto-notes `notes/000012-pq-zcash/notes/short-proofs/projected-quotient-testing.md`
(commit a9d52cd5) §1 (Thm 1 with `s`), §4 (Thm 2, Lemma "earlier oracles, later rounds", block fold readings),
§5 (Thm 1G).
-/
set_option autoImplicit false
namespace Lvm6.Whir.PQ
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal
section Generic
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
/-- **A pin** of the word `Q` on the column set `S`: a monic `D` with `D(x)·Q u x = P u (x)` on `S`, every lane.
The rows are the fractions `P/D` on `S` (crypto-notes Thm 1: the named `P/D` "equals `U` on `A − r` points"). -/
def Pinned {n m:ℕ} (dom:Fin n ↪ F) (Q:Wd F n m) (S:Finset (Fin n)) (D:F[X]) (P:Tup F m):Prop :=
  D.Monic ∧ ∀ x∈S,∀ u,D.eval (dom x) * Q u x=(P u).eval (dom x)
noncomputable def readT {m:ℕ} (D:F[X]) (P:Tup F m):Tup F m:=fun u ↦ P u /ₘ D
/-- **The norm bound** `max(deg D, deg P − d) ≤ r₀` of a fraction at row degree `d` (crypto-notes `nrm d φ ≤ r₀`). -/
def PinBounds {m:ℕ} (d r₀:ℕ) (D:F[X]) (P:Tup F m):Prop :=
  D.natDegree≤r₀ ∧ ∀ u,(P u).natDegree≤d + r₀
/-- `D(x)·Q_u(x) = P_u(x)` on every lane at column `x` (crypto-notes `Fits`). -/
def FitsAt {n m:ℕ} (dom:Fin n ↪ F) (Q:Wd F n m) (D:F[X]) (P:Tup F m) (x:Fin n):Prop :=
  ∀ u,D.eval (dom x) * Q u x=(P u).eval (dom x)
/-- A multiple `f·(D, P)` of a fraction (crypto-notes `f • φ` in `B[X]^(1+w)`). -/
def IsMul {m:ℕ} (χ:F[X] × Tup F m) (D:F[X]) (P:Tup F m):Prop :=
  ∃ f:F[X],χ=(f * D,fun u ↦ f * P u)
def agreeSet {n:ℕ} (dom:Fin n ↪ F) (R:F[X]) (q:Fin n→F):Finset (Fin n) :=
  univ.filter fun x ↦ R.eval (dom x)=q x
/-- **A named array** at a last level (`n` columns, `m` lane variables, a sample of `ks + 1` field values, an
inner-protocol output `β`): the generic interface that H-PQ2 (crypto-notes Thm 1G, `ProjQuotientTest.Names`) and
split PM (RS-PM Thm 1) instantiate. `nm g s v` is the fraction the answer names (fixed before every later
challenge); its reading is `post (readT D P)`; `ker … S` is the extractor's kernel `𝒩(S)`. -/
structure NamedIface (F:Type) [Field F] [Fintype F] [DecidableEq F] (n m ks:ℕ) (β:Type) where
  dom:Fin n ↪ F
  /-- Row degree bound (crypto-notes `d`; deployed `255`: L2 commits only `lowMsgF`, whereas the leader's lanes
  have degree `≤ 259` with the high part), norm bound `r₀` (deployed 3), miss bound `m` (crypto-notes `m = r`,
  deployed 209), query threshold `Θ` (crypto-notes `A`, deployed 512), degree of a reading (`d + r₀`). -/
  dc:ℕ
  r₀:ℕ
  ms:ℕ
  Θ:ℕ
  d:ℕ
  na:ℕ
  kg:ℕ
  nr:ℕ
  /-- The map after the polynomial part (H-PQ2: crypto-notes' polynomial-part reading `trunc_H ∘ (P /ₘ D)`,
  i.e. the low part in the novel basis; `id` is also admissible since `φ` factors through `key`. The fixed-modulus
  reading is not of this form). -/
  post:Tup F m→Tup F m
  rd_deg : ∀ D P,PinBounds dc r₀ D P→DegLE d (post (readT D P))
  smpOK:(Fin (ks + 1)→F)→Bool
  /-- The inner outputs whose final claim is admissible (crypto-notes: a final claim of gap `c'`). -/
  adm:β→Prop
  nm:Wd F n m→(Fin (ks + 1)→F)→List F→Option (F[X] × Tup F m)
  /-- A named fraction has a monic denominator and is within the norm bound (crypto-notes `Cand`; `IsFrac`'s
  coprimality is not asked: it need not survive the lift to `E2`, and `readT` does not need it). -/
  nm_bd : ∀ g s v D P,nm g s v=some (D,P)→D.Monic∧PinBounds dc r₀ D P
  ClF:β→F[X]→Tup F m→Prop
  qw:Wd F n m→(Fin (ks + 1)→F)→List F→β→(Fin (kg + 1)→F)→Fin n→F
  /-- The extractor's kernel `𝒩(S)` on a set of columns (crypto-notes `NS`, lifted to `E2` lanes). -/
  ker:Wd F n m→(Fin (ks + 1)→F)→List F→β→(Fin (kg + 1)→F)→Finset (Fin n) →
    Set (F[X] × Tup F m)
  Resp:List F→F[X]
  N₁:ℝ≥0∞
  Nγ:ℝ≥0∞
variable {n m ks:ℕ} {β:Type}
noncomputable def NamedIface.rd (N:NamedIface F n m ks β) (D:F[X]) (P:Tup F m):Tup F m :=
  N.post (readT D P)
open Classical in
/-- **A good projection** (crypto-notes `Found`, for a fixed sample, answer and final claim): whenever the response
agrees with the projected quotient word on a set `S` of `Θ` columns, the named fraction exists, fails to fit at
most `ms` columns of `S`, meets the final claim, and `𝒩(S)` is nonzero and consists of its multiples. -/
def GammaGood (N:NamedIface F n m ks β) (g:Wd F n m) (s:Fin (ks + 1)→F) (v:List F) (b:β)
    (γ:Fin (N.kg + 1)→F):Prop :=
  ∀ rv (S:Finset (Fin n)),S ⊆ agreeSet N.dom (N.Resp rv) (N.qw g s v b γ)→S.card=N.Θ →
    ∃ D P,N.nm g s v=some (D,P)∧(S.filter fun x ↦ ¬ FitsAt N.dom g D P x).card≤N.ms ∧
      N.ClF b D P∧(∃ χ∈N.ker g s v b γ S,χ≠0) ∧ ∀ χ∈N.ker g s v b γ S,IsMul χ D P
open Classical in
def SmpGood (N:NamedIface F n m ks β) (g:Wd F n m) (s:Fin (ks + 1)→F):Prop :=
  ∀ v b,N.adm b→((univ.filter fun γ:Fin (N.kg + 1)→F ↦ ¬ GammaGood N g s v b γ).card:ℝ≥0∞)≤N.Nγ
open Classical in
/-- **The sample count** (the named-array theorem; H-PQ2: crypto-notes Thm 1G + Thm 4 + Lemma 6 with the
deployed law; split PM: RS-PM Thm 1): for every word, at most `N₁` accepted samples are not good. -/
def SmpCount (N:NamedIface F n m ks β):Prop :=
  ∀ g:Wd F n m,
    ((univ.filter fun s:Fin (ks + 1)→F ↦ N.smpOK s=true ∧ ¬ SmpGood N g s).card:ℝ≥0∞)≤N.N₁
def PinViol (N:NamedIface F n m ks β) (g:Wd F n m) (s:Fin (ks + 1)→F) (v:List F)
    (W:Tup F m →ₗ[F] F) (σ:F):Prop :=
  ∀ D P,N.nm g s v=some (D,P)→W (N.rd D P)≠σ
noncomputable def eSmpT (F:Type) [Fintype F] (T k:ℕ) (Nb:ℝ≥0∞):ℝ≥0∞ :=
  thrP T * (Nb / (Fintype.card F:ℝ≥0∞) ^ (k + 1))
noncomputable def eTermθ (T t n Θ x:ℕ):ℝ≥0∞ :=
  thrP T * (((Θ - 1 + x:ℕ):ℝ≥0∞) / n) ^ t
section Trans
variable {n n' m':ℕ} (L:TailIface F n n' m')
noncomputable def glued0 (W:Tup F 0 →ₗ[F] F) (lam:F) (ps:Fin L.t→Fin n):Tup F m' →ₗ[F] F :=
  W ∘ₗ L.φ + ∑ k:Fin L.t,lam ^ ((k:ℕ) + 1) • (evx L.dom (ps k) ∘ₗ L.φ)
def gluedC0 {t:ℕ} (σ lam:F) (c:Fin t→F):F :=
  σ + ∑ k:Fin t,lam ^ ((k:ℕ) + 1) * c k
def gluedCSum0 (σ cSum:F):F:=σ + cSum
def QBadPQ (f:Wd F n 0) (W:Tup F 0 →ₗ[F] F) (σ:F) (hi:List F) (U:Tup F m')
    (v:Fin (L.kq + 1)→F) (lam:F):Prop :=
  glued0 L W lam (L.pos v) U=gluedC0 σ lam (qVals L f hi (L.pos v))
open Classical in
def CardQryBadPQ (F:Type) [Field F] [Fintype F] [DecidableEq F]:Prop :=
  ∀ {n n' m':ℕ} (L:TailIface F n n' m') (f:Wd F n 0) (W:Tup F 0 →ₗ[F] F),
    (∀ hi,W (L.hp hi)=0) → ∀ (σ:F) (A:ℕ) (hi:List F) (U:Tup F m'),DegLE L.d' U →
      TViol L.dom f W σ A L.d (fun _ ↦ True) →
      ((univ.filter fun u:Fin (L.kq + 2)→F ↦ QBadPQ L f W σ hi U (Fin.init u) (u (Fin.last _))).card :
          ℝ≥0∞) ≤
        (Fintype.card F:ℝ≥0∞) ^ (L.kq + 1) * ((L.t + 2:ℕ):ℝ≥0∞) +
          Fintype.card F * ((Fintype.card F:ℝ≥0∞) ^ (L.kq + 1) * (((A - 1:ℕ):ℝ≥0∞) / n) ^ L.t)
def TailBackPQ (f:Wd F n 0) (W:Tup F 0 →ₗ[F] F) (σ:F) (A:ℕ) (hi:List F) (U:Tup F m')
    (ps:Fin L.t→Fin n) (lam cSum:F):Prop :=
  glued0 L W lam ps U=gluedCSum0 σ cSum→W (L.φ U)=σ∧A≤(agree L.dom (L.cand hi U) f).card
open Classical in
def CardTBadPQ (F:Type) [Field F] [Fintype F] [DecidableEq F]:Prop :=
  ∀ {n n' m':ℕ} (L:TailIface F n n' m') (f:Wd F n 0) (W:Tup F 0 →ₗ[F] F) (σ:F) (A:ℕ)
    (hi:List F) (U:Tup F m'),
    ((univ.filter fun u:Fin (L.kq + 2)→F ↦ ¬ TailBackPQ L f W σ A hi U (L.pos (Fin.init u))
        (u (Fin.last _)) (∑ k:Fin L.t,(u (Fin.last _)) ^ ((k:ℕ) + 1) *
          qVals L f hi (L.pos (Fin.init u)) k)).card:ℝ≥0∞) ≤
      (Fintype.card F:ℝ≥0∞) ^ (L.kq + 1) * ((L.t + 2:ℕ):ℝ≥0∞) +
        Fintype.card F * ((Fintype.card F:ℝ≥0∞) ^ (L.kq + 1) * (((A - 1:ℕ):ℝ≥0∞) / n) ^ L.t)
end Trans
end Generic
section Lad
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
structure TailOutPQ (F:Type) (ks t n:ℕ) where
  hi:List F
  s:Fin (ks + 1)→F
  v:List F
  ps:Fin t→Fin n
  lam:F
  cSum:F
def tailPQ {n n' m':ℕ} (L:TailIface F n n' m') (I:ChalIfaceT F) (ks na ht wd i Ts TQ:ℕ)
    (ok:(Fin (ks + 1)→F)→Bool) (vals:List F→(Fin L.t→Fin n)→List (List K)→Fin L.t→F) :
    VerifierProgram (TailOutPQ F ks L.t n) :=
  readFs I.toChalIface L.nh >>= fun hi ↦ VerifierProgram.readCommitment ht wd >>= fun _ ↦ I.sep >>= fun _ ↦
  I.grpT Ts ks >>= fun sv ↦ VerifierProgram.require (ok (gv sv)=true) >>= fun _ ↦
  readFs I.toChalIface na >>= fun v ↦ I.sep >>= fun _ ↦
  (I.grpT TQ (L.kq + 1) >>= fun qv ↦
    queryOpenings i (List.ofFn fun k ↦ (qPos L qv k:ℕ)) >>= fun rows ↦ pure (qv,rows)) >>= fun qr ↦
  readF I.toChalIface >>= fun cSum ↦
  VerifierProgram.require (cSum = ∑ k:Fin L.t,(qLam L qr.1) ^ ((k:ℕ) + 1) * vals hi (qPos L qr.1) qr.2 k)
    >>= fun _ ↦ pure ⟨hi,gv sv,v,qPos L qr.1,qLam L qr.1,cSum⟩
variable (WI:WtIface F)
structure FinPQ (n ℓ ks:ℕ) where
  β:Type
  N:NamedIface F n (0 + ℓ) ks β
  Tγ:ℕ
  Tq:ℕ
  i:ℕ
  inner:WI.Wt (0 + ℓ)→F→(Fin (ks + 1)→F)→List F→VerifierProgram β
  kq:ℕ
  t:ℕ
  pos:(Fin (kq + 1)→F)→Fin t→Fin n
  pv:(Fin (ks + 1)→F)→List F→β→(Fin (N.kg + 1)→F)→(Fin t→Fin n)→List (List K)→Fin t→F
  word:List (ℕ × ℕ × Word)→Wd F n (0 + ℓ)
  WOK:WI.Wt (0 + ℓ)→Prop
variable {WI}
def termPQ (I:ChalIfaceT F) {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks) (s:Fin (ks + 1)→F) (v:List F)
    (b:V.β):VerifierProgram Bool :=
  I.grpT V.Tγ V.N.kg >>= fun γv ↦ readFs I.toChalIface V.N.nr >>= fun rv ↦ I.sep >>= fun _ ↦
  I.grpT V.Tq V.kq >>= fun qv ↦
  queryOpenings V.i (List.ofFn fun k ↦ (V.pos (gv qv) k:ℕ)) >>= fun rows ↦
  if ∀ k,V.pv s v b (gv γv) (V.pos (gv qv)) rows k=(V.N.Resp rv).eval (V.N.dom (V.pos (gv qv) k)) then
    pure true
  else VerifierProgram.fail
def finPQP (I:ChalIfaceT F) {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks) (w:WI.Wt (0 + ℓ)) (σ:F)
    (s:Fin (ks + 1)→F) (v:List F):VerifierProgram Bool :=
  V.inner w σ s v >>= fun b ↦ termPQ I V s v b
variable (WI) in
structure MidLvPQ (n ℓ n' ℓ' ks:ℕ) where
  L:TailIface F n n' (0 + ℓ')
  Tf:ℕ
  Ts:ℕ
  TQ:ℕ
  ht:ℕ
  wd:ℕ
  i:ℕ
  t₀:ℕ
  par:ℕ→RoundPar
  vals:List (Rnd F)→List F→(Fin L.t→Fin n)→List (List K)→Fin L.t→F
  wGlue:WI.Wt 0→TailOutPQ F ks L.t n→WI.Wt (0 + ℓ')
  word:List (ℕ × ℕ × Word)→Wd F n (0 + ℓ)
  WOK:WI.Wt (0 + ℓ)→Prop
inductive LadPQ (F:Type) [Field F] [Fintype F] [DecidableEq F] (WI:WtIface F):ℕ→ℕ→Type 1 where
  | last2 {n ℓ n' ℓ' ks:ℕ} (M:MidLvPQ WI n ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks):LadPQ F WI n ℓ
  | mid {n ℓ n' ℓ':ℕ} (M:MidLvS F WI n ℓ n' ℓ') (rest:LadPQ F WI n' ℓ'):LadPQ F WI n ℓ
namespace LadPQ
variable {n ℓ:ℕ}
def dom:LadPQ F WI n ℓ→(Fin n ↪ F)
  | .last2 M _ => M.L.dom
  | .mid M _ => M.L.dom
def d:LadPQ F WI n ℓ→ℕ
  | .last2 M _ => M.L.d
  | .mid M _ => M.L.d
def i:LadPQ F WI n ℓ→ℕ
  | .last2 M _ => M.i
  | .mid M _ => M.i
def word:LadPQ F WI n ℓ→List (ℕ × ℕ × Word)→Wd F n (0 + ℓ)
  | .last2 M _ => M.word
  | .mid M _ => M.word
def WOK:LadPQ F WI n ℓ→WI.Wt (0 + ℓ)→Prop
  | .last2 M _ => M.WOK
  | .mid M _ => M.WOK
end LadPQ
variable (WI) in
def ladPQP (I:ChalIfaceT F):{n ℓ:ℕ}→LadPQ F WI n ℓ→WI.Wt (0 + ℓ)→F→VerifierProgram Bool
  | _,ℓ,.last2 M V,w,σ =>
    roundsPT I M.Tf ℓ >>= fun rs ↦ tailPQ M.L I _ V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs) >>= fun o ↦
      finPQP I V (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum0 (foldsC ℓ rs σ) o.cSum) o.s o.v
  | _,ℓ,.mid M rest,w,σ =>
    roundsPT I M.Tf ℓ >>= fun rs ↦ tailP2 M.L I M.ht M.wd M.i M.TO M.TQ (M.vals rs) >>= fun o ↦
      ladPQP I rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)
end Lad
/-! ## Part III. Hypotheses and specifications over `E2` (adaptive, MCHG-Merkle) -/
section Hyp
open Lvm6.Params17BS
open scoped NNReal
variable {WI:WtIface E2} (εmax:ℝ≥0∞)
def InnerASpec {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks) (h2:ℕ):Prop :=
  ∀ w σ s v,V.WOK w→Nonempty (ASpecFam (V.inner w σ s v)
    (fun h₀ ↦ (commits h₀).length=V.i + 1∧(∃ wd0 Wc,(commits h₀)[V.i]? = some (h2,wd0,Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) s∧PinViol V.N (V.word (commits h₀)) s v (WI.den w) σ)
    (fun b h₀ ↦ (commits h₀).length=V.i + 1∧(∃ wd0 Wc,(commits h₀)[V.i]? = some (h2,wd0,Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) s∧V.N.adm b ∧
      ∀ D P,V.N.nm (V.word (commits h₀)) s v=some (D,P) → ¬ V.N.ClF b D P) εmax)
def InnerASpecU {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks) (h2:ℕ):Prop :=
  ∀ w σ s v (Nl:ℕ),Nonempty (ASpecFam (V.inner w σ s v)
    (fun h₀ ↦ (commits h₀).length=V.i + 1∧(∃ wd0 Wc,(commits h₀)[V.i]? = some (h2,wd0,Wc)) ∧
      h₀.length=Nl)
    (fun b h₀ ↦ (commits h₀).length=V.i + 1∧(∃ wd0 Wc,(commits h₀)[V.i]? = some (h2,wd0,Wc)) ∧
      Nl≤h₀.length∧V.N.adm b∧(V.WOK w → ∀ D P,V.N.nm (V.word (commits h₀)) s v=some (D,P) →
        V.N.ClF b D P→WI.den w (V.N.rd D P)=σ)) εmax)
structure FinOKPQ {h ℓ ks:ℕ} (V:FinPQ WI (2 ^ h) ℓ ks):Prop where
  hTγ:V.Tγ≤2 ^ 64
  hTq:V.Tq≤2 ^ 64
  /-- The named-array theorem (deployed: crypto-notes Thm 1G + Thm 4 + Lemma 6 through `BridgePin`). -/
  hsmp:SmpCount V.N
  heγ:eSmpT E2 V.Tγ V.N.kg V.N.Nγ < 1
  heγT:eSmpT E2 V.Tγ V.N.kg V.N.Nγ≤εmax
  hinner:InnerASpec εmax V h
  hinnerU:InnerASpecU εmax V h
  hc:0 < mchgDrawC V.i
  hch:mchgDrawC V.i * h≤128
  ht:V.t≤(V.kq + 1) * mchgDrawC V.i
  hpos_eq:V.pos=posE2 h (mchgDrawC V.i) (V.kq + 1) V.t hc ht
  hA:2≤V.N.Θ
  heq:eTermθ V.Tq V.t (2 ^ h) V.N.Θ 0 < 1
  heqT:eTermθ V.Tq V.t (2 ^ h) V.N.Θ 0≤εmax
  hX : ∀ x,eTermθ V.Tq V.t (2 ^ h) V.N.Θ x≤eTermθ V.Tq V.t (2 ^ h) V.N.Θ 0 +
    mchgX (Function.update (fun _ => (0,0)) V.i (x,0))
  hM1 : ∀ θ θ':Amb,θ≤θ'→mchgM θ * ((V.N.Θ - 1 + (θ' V.i).1:ℕ):ℝ≥0∞) ^ V.t ≤
    mchgM θ' * ((V.N.Θ - 1 + (θ V.i).1:ℕ):ℝ≥0∞) ^ V.t
  hcom : ∀ cs wd0 Wc,cs.length=V.i + 1→cs[V.i]? = some (h,wd0,Wc) →
    ∀ s v b γ ps rows (r:Fin V.t),rows.length=V.t→ rows.getD r.val []=Wc (ps r).val →
      V.pv s v b γ ps rows r=V.N.qw (V.word cs) s v b γ (ps r)
  hdom : ∀ j,V.N.dom j=algebraMap BF64 E2 (Lvm6.Subfield32.point j)
def FinASpecPQ {h ℓ ks:ℕ} (V:FinPQ WI (2 ^ h) ℓ ks):Prop :=
  FinOKPQ εmax V → ∀ w σ s v,V.WOK w→Nonempty (ASpecFam (finPQP chalE2T V w σ s v)
    (fun h₀ ↦ (commits h₀).length=V.i + 1∧(∃ wd0 Wc,(commits h₀)[V.i]? = some (h,wd0,Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) s∧PinViol V.N (V.word (commits h₀)) s v (WI.den w) σ)
    (fun b _ ↦ b=false) εmax)
def FinSemPQ {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks) (w:WI.Wt (0 + ℓ)) (σ:E2) (s:Fin (ks + 1)→E2)
    (v:List E2) (cs:List (ℕ × ℕ × Word)) (l:List Ev):Prop :=
  ∃ b l₁ l₂,l=l₁ ++ l₂∧(V.inner w σ s v).after l₁=some (.ret b)∧V.N.adm b ∧
    (V.WOK w → ∀ D P,V.N.nm (V.word (cs.take (V.i + 1))) s v=some (D,P)→V.N.ClF b D P →
      WI.den w (V.N.rd D P)=σ) ∧
    ∃ γv rv l₃ l₄ l₅,l₂=l₃ ++ (l₄ ++ l₅)∧(chalE2T.grpT V.Tγ V.N.kg).after l₃=some (.ret γv) ∧
      (readFs chalE2T.toChalIface V.N.nr).after l₄=some (.ret rv) ∧
      GammaGood V.N (V.word (cs.take (V.i + 1))) s v b (gv γv) ∧
      V.N.Θ≤(agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv))).card
def FinASpecUPQ {h ℓ ks:ℕ} (V:FinPQ WI (2 ^ h) ℓ ks):Prop :=
  FinOKPQ εmax V → ∀ w σ s v (Nl:ℕ),Nonempty (ASpecFam (finPQP chalE2T V w σ s v)
    (fun h₀ ↦ (commits h₀).length=V.i + 1∧(∃ wd0 Wc,(commits h₀)[V.i]? = some (h,wd0,Wc)) ∧
      h₀.length=Nl∧SmpGood V.N (V.word (commits h₀)) s)
    (fun b h₀ ↦ b=true→FinSemPQ V w σ s v (commits h₀) (h₀.drop Nl)) εmax)
structure MidOKPQ {h ℓ n' ℓ' ks:ℕ} (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks)
    (a:ℕ):Prop where
  hTf:M.Tf≤2 ^ 64
  hTs:M.Ts≤2 ^ 64
  hTQ:M.TQ≤2 ^ 64
  hpar : ∀ s,M.t₀≤s→s < M.t₀ + ℓ→RoundOK (Fintype.card E2) (2 ^ h) M.L.d (M.par s)
  he : ∀ s,M.t₀≤s→s < M.t₀ + ℓ→eRoundT E2 M.Tf (M.par s) < 1
  heT : ∀ s,M.t₀≤s→s < M.t₀ + ℓ→eRoundT E2 M.Tf (M.par s)≤εmax
  hchain : ∀ s,M.t₀≤s→s + 1 < M.t₀ + ℓ→(M.par s).A≤(M.par (s + 1)).A - 1
  ha:0 < ℓ→a≤(M.par M.t₀).A - 1
  hstab : ∀ cs c,cs.length=M.i + 1→M.word (cs ++ [c])=M.word cs
  heS:eSmpT E2 M.Ts ks V.N.N₁ < 1
  heST:eSmpT E2 M.Ts ks V.N.N₁≤εmax
  heQ:eQry2T M.L M.TQ 1 (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) < 1
  heQT:eQry2T M.L M.TQ 1 (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ)≤εmax
  hi':V.i=M.i + 1
  hdom':V.N.dom=M.L.dom'
  hd':V.N.d≤M.L.d'
  hWH : ∀ w,M.WOK w → ∀ rs hi,WI.den (wFolds WI ℓ rs w) (M.L.hp hi)=0
  hglue : ∀ w,M.WOK w → ∀ rs (o:TailOutPQ E2 ks M.L.t (2 ^ h)),V.WOK (M.wGlue (wFolds WI ℓ rs w) o)
  den_wGlue : ∀ w,M.WOK w → ∀ rs (o:TailOutPQ E2 ks M.L.t (2 ^ h)),
    WI.den (M.wGlue (wFolds WI ℓ rs w) o)=glued0 M.L (WI.den (wFolds WI ℓ rs w)) o.lam o.ps
  hc:0 < mchgDrawC M.i
  hch:mchgDrawC M.i * h≤128
  ht:M.L.t≤(M.L.kq + 1) * mchgDrawC M.i
  hpos_eq:M.L.pos=posE2 h (mchgDrawC M.i) (M.L.kq + 1) M.L.t hc ht
  hA:2≤aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ
  hX : ∀ x y,eQry2Tθ M.L M.TQ 1 (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) x y ≤
    eQry2Tθ M.L M.TQ 1 (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) 0 0 +
      mchgX (Function.update (fun _ => (0,0)) M.i (x,y))
  hM1 : ∀ θ θ':Amb,θ≤θ'→mchgM θ * ((aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ - 1 + (θ' M.i).1:ℕ) :
    ℝ≥0∞) ^ M.L.t≤mchgM θ' * ((aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ - 1 + (θ M.i).1:ℕ):ℝ≥0∞) ^ M.L.t
  hM2 : ∀ θ θ':Amb,θ≤θ'→mchgM θ * ((2 ^ h + (θ' M.i).2:ℕ):ℝ≥0∞) ^ M.L.t ≤
    mchgM θ' * ((2 ^ h + (θ M.i).2:ℕ):ℝ≥0∞) ^ M.L.t
  hcom : ∀ rs cs wd0 Wc,cs.length=M.i + 2→cs[M.i]? = some (h,wd0,Wc) →
    ∀ hi ps rows (r:Fin M.L.t),rows.length=M.L.t→ rows.getD r.val []=Wc (ps r).val →
      M.vals rs hi ps rows r=qVals M.L (foldsQ M.L.dom ℓ rs (M.word cs)) hi ps r
def LadOKPQ:{n ℓ:ℕ}→LadPQ E2 WI n ℓ→ℕ→ℕ→Prop
  | n,_,.last2 (n':=n') M V,h,a =>
      (n=2 ^ h ∧ ∀ hn:n=2 ^ h,MidOKPQ εmax (hn ▸ M) V a) ∧
        (n'=2 ^ M.ht ∧ ∀ hn':n'=2 ^ M.ht,FinOKPQ εmax (hn' ▸ V))
  | n,_,.mid M rest,h,a =>
      (n=2 ^ h ∧ ∀ hn:n=2 ^ h,MidOKSMchg εmax (hn ▸ M) a rest.i rest.dom rest.d rest.WOK) ∧
        LadOKPQ rest M.ht M.A'
def TailFactsPQ {n n' ℓ' ks:ℕ} (L:TailIface E2 n n' (0 + ℓ')) (V:FinPQ WI n' ℓ' ks) (f:Wd E2 n 0)
    (g:Wd E2 n' (0 + ℓ')) (W:Tup E2 0 →ₗ[E2] E2) (σ:E2) (A:ℕ) (o:TailOutPQ E2 ks L.t n):Prop :=
  SmpGood V.N g o.s ∧
    ∀ D P,V.N.nm g o.s o.v=some (D,P)→TailBackPQ L f W σ A o.hi (V.N.rd D P) o.ps o.lam o.cSum
def TailASpecPQ {h ℓ n' ℓ' ks:ℕ} (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks)
    (a:ℕ):Prop :=
  MidOKPQ εmax M V a→SmpCount V.N → ∀ w,M.WOK w → ∀ rs σ,Nonempty (ASpecFam
    (tailPQ M.L chalE2T ks V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs))
    (fun h₀ ↦ ((commits h₀).length=M.i + 1 ∧ ∃ wd0 Wc,(commits h₀)[M.i]? = some (h,wd0,Wc)) ∧
      TViol M.L.dom (foldsQ M.L.dom ℓ rs (M.word (commits h₀))) (WI.den (wFolds WI ℓ rs w))
        (foldsC ℓ rs σ) (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) M.L.d (fun _ ↦ True))
    (fun o h₀ ↦ ((commits h₀).length=V.i + 1 ∧ ∃ wd0 Wc,(commits h₀)[V.i]? = some (M.ht,wd0,Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) o.s ∧
      PinViol V.N (V.word (commits h₀)) o.s o.v (WI.den (M.wGlue (wFolds WI ℓ rs w) o))
        (gluedCSum0 (foldsC ℓ rs σ) o.cSum)) εmax)
def TailASpecUPQ {h ℓ n' ℓ' ks:ℕ} (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks)
    (a:ℕ):Prop :=
  MidOKPQ εmax M V a→SmpCount V.N → ∀ w rs σ (Nl:ℕ),Nonempty (ASpecFam
    (tailPQ M.L chalE2T ks V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs))
    (fun h₀ ↦ ((commits h₀).length=M.i + 1 ∧ ∃ wd0 Wc,(commits h₀)[M.i]? = some (h,wd0,Wc)) ∧
      h₀.length=Nl)
    (fun o h₀ ↦ ((commits h₀).length=V.i + 1 ∧ ∃ wd0 Wc,(commits h₀)[V.i]? = some (M.ht,wd0,Wc)) ∧
      Nl≤h₀.length ∧
      TailFactsPQ M.L V (foldsQ M.L.dom ℓ rs (M.word ((commits h₀).take (M.i + 1))))
        (V.word ((commits h₀).take (V.i + 1))) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ)
        (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) o) εmax)
variable (WI) in
def OpenSemPQ:{n ℓ:ℕ}→LadPQ E2 WI n ℓ→WI.Wt (0 + ℓ)→E2→ℕ→List (ℕ × ℕ × Word)→List Ev→Prop
  | _,ℓ,.last2 M V,w,σ,a,cs,l =>
    ∃ rs l₁ l₂,l=l₁ ++ l₂∧(roundsPT chalE2T M.Tf ℓ).after l₁=some (.ret rs) ∧
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ ∧
      ∃ o l₃ l₄,l₂=l₃ ++ l₄ ∧
        (tailPQ M.L chalE2T _ V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs)).after l₃=some (.ret o) ∧
        TailFactsPQ M.L V (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (V.word (cs.take (V.i + 1)))
          (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) o ∧
        FinSemPQ V (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum0 (foldsC ℓ rs σ) o.cSum) o.s o.v cs l₄
  | _,ℓ,.mid M rest,w,σ,a,cs,l =>
    ∃ rs l₁ l₂,l=l₁ ++ l₂∧(roundsPT chalE2T M.Tf ℓ).after l₁=some (.ret rs) ∧
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ ∧
      ∃ o l₃ l₄,l₂=l₃ ++ l₄ ∧
        (tailP2 M.L chalE2T M.ht M.wd M.i M.TO M.TQ (M.vals rs)).after l₃=some (.ret o) ∧
        TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
          (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o ∧
        OpenSemPQ rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)
          M.A' cs l₄
def LadASpecPQ {n ℓ:ℕ} (lad:LadPQ E2 WI n ℓ) (h a:ℕ):Prop :=
  LadOKPQ εmax lad h a → ∀ w σ,lad.WOK w→Nonempty (ASpecFam (ladPQP WI chalE2T lad w σ)
    (fun h₀ ↦ (commits h₀).length=lad.i + 1∧(∃ wd0 Wc,(commits h₀)[lad.i]? = some (h,wd0,Wc)) ∧
      TViol lad.dom (lad.word (commits h₀)) (WI.den w) σ a lad.d (fun _ ↦ True))
    (fun b _ ↦ b=false) εmax)
def LadASpecUPQ {n ℓ:ℕ} (lad:LadPQ E2 WI n ℓ) (h a:ℕ):Prop :=
  LadOKPQ εmax lad h a → ∀ w σ (Nl:ℕ),Nonempty (ASpecFam (ladPQP WI chalE2T lad w σ)
    (fun h₀ ↦ (commits h₀).length=lad.i + 1∧(∃ wd0 Wc,(commits h₀)[lad.i]? = some (h,wd0,Wc)) ∧
      h₀.length=Nl)
    (fun b h₀ ↦ b=true→OpenSemPQ WI lad w σ a (commits h₀) (h₀.drop Nl)) εmax)
def ComposeLast2 {h ℓ n' ℓ' ks:ℕ} (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks):Prop :=
  ∀ a (hn':n'=2 ^ M.ht),TailASpecPQ εmax M V a→FinASpecPQ εmax (hn' ▸ V) →
    LadASpecPQ εmax (.last2 M V:LadPQ E2 WI (2 ^ h) ℓ) h a
def ComposeLast2U {h ℓ n' ℓ' ks:ℕ} (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks) :
    Prop :=
  ∀ a (hn':n'=2 ^ M.ht),TailASpecUPQ εmax M V a→FinASpecUPQ εmax (hn' ▸ V) →
    LadASpecUPQ εmax (.last2 M V:LadPQ E2 WI (2 ^ h) ℓ) h a
end Hyp
section Ext
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
variable {WI:WtIface E2} {εmax:ℝ≥0∞}
def MidStepPQ (I:Array RecursionFast.Word) (i:ℕ) (L:LevelX) (s:St) {h ℓ n' ℓ' ks:ℕ} (nO lo:ℕ)
    (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks) (a:ℕ):Prop :=
  MidOKPQ εmax M V a→(∀ j,M.L.dom j=algebraMap BF64 E2 (Lvm6.Subfield32.point j))→1≤M.L.d →
  ∀ (w:WI.Wt (0 + ℓ)) (σ:E2) (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)),M.WOK w →
  ∀ (rs:List (Rnd E2)) (o:TailOutPQ E2 ks M.L.t (2 ^ h)),
    GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ →
    TailFactsPQ M.L V (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (V.word (cs.take (V.i + 1)))
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) o →
    ∀ D P,V.N.nm (V.word (cs.take (V.i + 1))) o.s o.v=some (D,P) →
    WI.den (M.wGlue (wFolds WI ℓ rs w) o) (V.N.rd D P)=gluedCSum0 (foldsC ℓ rs σ) o.cSum →
    (∃ tb tS nc Tc,Lvm6.Subfield32.X.RepT M.L.d Tc (M.L.cand o.hi (V.N.rd D P)) ∧
      Lvm6.Subfield32.XGB.LvRun I i L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc) →
    ∃ U₀:Tup E2 (0 + ℓ),DegLE M.L.d U₀∧a≤(agree M.L.dom U₀ (M.word (cs.take (M.i + 1)))).card ∧
      WI.den w U₀=σ∧Lvm6.Subfield32.X.RepAt (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M L M.L.d nO U₀∧Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o=s.o ∧
      ∀ x,regs≤x→x < lo→ rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x=rd s.M x
/-- **N5, the level-2 machine step** (statement; replaces `fin_step`/`levelX 2`): the extractor program `x2`, from
a state laid out (`In2`, N5's layout) for the level-2 word `g`, a set `S` of `Θ` columns where the response agrees,
and the kernel `K = 𝒩(S)` it solves, outputs `post (readT D P)` for the fraction `(D, P)` of which every element of
`K` is a multiple, whenever `K ≠ 0` (crypto-notes Thm 2's extractor: a nonzero kernel element, made monic, then
read; the polynomial part is the same for every monic representative);
it keeps `Inv` and the output and leaves registers `[regs, lo)`. -/
def X2Step {n ℓ ks:ℕ} (I:Array RecursionFast.Word) (x2:XIR) (L:LevelX) (d nO lo:ℕ)
    (V:FinPQ WI n ℓ ks)
    (In2:St→Wd E2 n (0 + ℓ)→Finset (Fin n)→Set (Polynomial E2 × Tup E2 (0 + ℓ))→Prop):Prop :=
  ∀ s g S K,In2 s g S K→Inv s.M→S.card=V.N.Θ→(∃ χ∈K,χ≠0) →
    ∀ D P,D.Monic→(∀ χ∈K,IsMul χ D P) →
      Lvm6.Subfield32.X.RepAt (semXIR I x2 s).M L d nO (V.N.post (readT D P))∧Inv (semXIR I x2 s).M ∧
      (semXIR I x2 s).o=s.o ∧ ∀ x,regs≤x→x < lo→ rd (semXIR I x2 s).M x=rd s.M x
def FinSemRead {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks):Prop :=
  ∀ w σ s v cs l,V.WOK w→FinSemPQ V w σ s v cs l →
    ∃ b γv rv,V.N.Θ≤(agreeSet V.N.dom (V.N.Resp rv)
        (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv))).card ∧
      ∀ S,S ⊆ agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v b (gv γv)) →
      S.card=V.N.Θ → ∃ D P,V.N.nm (V.word (cs.take (V.i + 1))) s v=some (D,P)∧D.Monic ∧
        WI.den w (V.N.rd D P)=σ ∧
        (∃ χ∈V.N.ker (V.word (cs.take (V.i + 1))) s v b (gv γv) S,χ≠0) ∧
        ∀ χ∈V.N.ker (V.word (cs.take (V.i + 1))) s v b (gv γv) S,IsMul χ D P
def lvRunPQ (I:Array RecursionFast.Word) (x2:XIR) (Lv:ℕ→LevelX) (s₀:St):ℕ→St
  | 0 => s₀
  | 1 => semXIR I x2 s₀
  | j + 2 => semXIR I (Lvm6.Subfield32.Desc.levelX (1 - j) (Lv (1 - j))) (lvRunPQ I x2 Lv s₀ (j + 1))
def descPQ (x2:XIR) (Lv:ℕ→LevelX) (fin:XIR):XIR :=
  .seq x2 (.seq (Lvm6.Subfield32.Desc.levelX 1 (Lv 1)) (.seq (Lvm6.Subfield32.Desc.levelX 0 (Lv 0)) fin))
def X2Fuel (x2 fill:XIR) (Lv:ℕ→LevelX):Prop :=
  Lvm6.Subfield32.Static.wellFormed (.seq fill (descPQ x2 Lv Lvm6.XB.finXB))=true ∧
    Lvm6.Subfield32.Static.fixed (.seq fill (descPQ x2 Lv Lvm6.XB.finXB))=true ∧
    Lvm6.FD.hasOutF (.seq fill (descPQ x2 Lv Lvm6.XB.finXB))=false ∧
    cost (.seq fill (descPQ x2 Lv Lvm6.XB.finXB)) 0≤200000000000000 ∧
    sizeIR (.seq fill (descPQ x2 Lv Lvm6.XB.finXB))≤345000
theorem x2Fuel_leader :
    X2Fuel (Lvm6.Subfield32.Desc.levelX 2 (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2))
      Lvm6.CompactB.fillIRBC (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep):=by
  have e:(XIR.seq Lvm6.CompactB.fillIRBC
      (descPQ (Lvm6.Subfield32.Desc.levelX 2 (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2))
        (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep) Lvm6.XB.finXB))=Lvm6.Subfield32.Desc.descBcC:=rfl
  unfold X2Fuel
  rw [e]
  exact Lvm6.Subfield32.descent_checked
end Ext
section Deployed
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
open Lvm6.Subfield32.Deployed
open Lvm6.Params17BS
open Lvm6.PQFields
/-- **The pin crossing from crypto-notes' `B32` side** (statement; from N1's `liftT`, `coordTuple_liftT`,
`domE_eq_domB`): a fraction `(D, P)` over `B32` fitting the 64 `B32`-rows `rereadU b g` at `domB 22` on `S` lifts
to `(D.map, liftT b P)` fitting the 16 `E2`-lanes of `g` at `Deployed.domE 22` on `S`, within the same norm bound,
and the polynomial part commutes with the lift. -/
def BridgePin:Prop :=
  ∀ {m:ℕ} (b:Module.Basis (Fin 4) B32 E2) (g:Wd E2 (2 ^ 22) m) (S:Finset (Fin (2 ^ 22)))
    (D:Polynomial B32) (P:(Fin m→Bool) × Fin 4→Polynomial B32) (dc r₀:ℕ),
    D.Monic→(∀ x∈S,∀ u,D.eval (domB 22 (by norm_num) x) * rereadU b g x u =
      (P u).eval (domB 22 (by norm_num) x)) →
    (D.natDegree≤r₀ ∧ ∀ u,(P u).natDegree≤dc + r₀) →
      Pinned (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g S (D.map (algebraMap B32 E2)) (liftT b P) ∧
        PinBounds dc r₀ (D.map (algebraMap B32 E2)) (liftT b P) ∧
        readT (D.map (algebraMap B32 E2)) (liftT b P)=liftT b (fun u ↦ P u /ₘ D)
def SeamDoom (Pw:StackClaim6→VerifierProgram Bool):Prop :=
  ∀ cl:StackClaim6,MA 22 (w₀B cl).2→Nonempty (ASpecFam (Pw cl)
    (fun h ↦ (commits h).length=1∧(∃ wd0 Wc,(commits h)[0]? = some (23,wd0,Wc)) ∧
      LeanVM.Protocol.EndToEnd.Front.Doomed ballDB (fun q ↦ cl.Holds 22 q) h)
    (fun b _ ↦ b=false) εIB_enn)
def SeamGood (Pw:StackClaim6→VerifierProgram Bool) (G:StackClaim6→List Ev→Prop):Prop :=
  ∀ cl:StackClaim6,Nonempty (ASpecFam (Pw cl)
    (fun h ↦ (commits h).length=1 ∧ ∃ wd0 Wc,(commits h)[0]? = some (23,wd0,Wc))
    (fun b h ↦ b=true→G cl h) εIB_enn)
theorem seamDoom_leader (hL:LadBOkMchg):SeamDoom whirPB:=fun cl hma ↦ openASpecDB hL cl hma
theorem seamGood_leader (hL:LadBOkMchg):SeamGood whirPB GWB:=fun cl ↦ openGoodA_B hL cl
noncomputable def whirPQ (lad:LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6)) (cl:StackClaim6):VerifierProgram Bool :=
  ladPQP Lvm6.Subfield32.Deployed.WtE chalE2T lad (w₀B cl) cl.2
def GWPQ (lad:LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6)) (cl:StackClaim6) (h:List Ev):Prop :=
  ∃ N₀,(commits (h.take N₀)).length=1∧(whirPQ lad cl).after (h.drop N₀)=some (.ret true) ∧
    OpenSemPQ Lvm6.Subfield32.Deployed.WtE lad (w₀B cl) cl.2 (745553 - 6) (commits h) (h.drop N₀)
def SameTop (lad:LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6)):Prop :=
  lad.i=ladB.i∧lad.dom=ladB.dom∧lad.d=ladB.d∧lad.word=ladB.word∧lad.WOK=ladB.WOK
def ComposeDoom (lad:LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6)):Prop :=
  LadASpecPQ εIB_enn lad 23 (745553 - 6)→LadOKPQ εIB_enn lad 23 (745553 - 6)→SameTop lad →
    SeamDoom (whirPQ lad)
def ComposeGood (lad:LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6)):Prop :=
  LadASpecUPQ εIB_enn lad 23 (745553 - 6)→LadOKPQ εIB_enn lad 23 (745553 - 6)→SameTop lad →
    SeamGood (whirPQ lad) (GWPQ lad)
def ChainPQ (lad:LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6)) (x2:XIR)
    (Mach:Array RecursionFast.Word→(ℕ→LevelX)→ℕ→ℕ→St→List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)→List Ev→Prop):Prop :=
  ∀ (I:Array RecursionFast.Word) (Lv:ℕ→LevelX) (n₀ b:ℕ) (s₀:St) (cl:StackClaim6),cl.Multiaffine 22 →
    ∀ cs l,OpenSemPQ Lvm6.Subfield32.Deployed.WtE lad (w₀B cl) cl.2 (745553 - 6) cs l→Mach I Lv n₀ b s₀ cs l →
      ∃ U:Tup E2 (0 + 6),DegLE (2 ^ 16 - 1 + 6) U ∧
        745553 - 6≤(agree (Lvm6.Subfield32.Deployed.domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)).card ∧
        Lvm6.Subfield32.Deployed.WtE.den (w₀B cl) U=cl.2 ∧
        Lvm6.Subfield32.X.RepAt (lvRunPQ I x2 Lv s₀ 3).M (Lv 0) (2 ^ 16 - 1 + 6) n₀ U ∧
        Inv (lvRunPQ I x2 Lv s₀ 3).M∧(lvRunPQ I x2 Lv s₀ 3).o=s₀.o
end Deployed
/-! ## Part VI. The crossing from crypto-notes' `Names` (P1 port, `ProjQuotientTest`) -/
section Crossing
open ProjQuotientTest Lvm6.PQFields
abbrev Row64:Type:=(Fin (0 + 4)→Bool) × Fin 4
variable {ℓ w':ℕ}
/-- **crypto-notes' Theorem 1G for every level-2 word** (the deployed hypothesis, not restated): `Names` for the
64 `B32`-rows `rereadU b g` at the points `domB 22`, with the short sample `𝒮` and the row `ρ`'s parameters and
certified errors `ε₁ = dy ρ.t₁`, `εγ = dy ρ.tγ`. -/
def NamesAll (b:Module.Basis (Fin 4) B32 E2) (𝒮:Short B32 E2 Row64 ℓ w') (ρ:Row) (O:Finset Row64) :
    Prop :=
  ∀ g:Wd E2 (2 ^ 22) (0 + 4),Names ρ.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) 𝒮.psi ρ.s ρ.A ρ.r
    ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ)
theorem namesAll_of_row (b:Module.Basis (Fin 4) B32 E2) (𝒮:Short B32 E2 Row64 ℓ w') {ρ:Row}
    (O:Finset Row64) (h:ρ.Holds) (hQ:ρ.Q=2 ^ 32) (hn:2 ^ 22≤ρ.n) (hK:ρ.c=4) {tot prod:ℕ}
    (hl:ρ.law = .unpacked ℓ w' tot prod) (hw:0 < w') (hc:𝒮.Classes) (hu:𝒮.Unpacked)
    (h1 : ∑ l,(𝒮.A l).card≤tot) (h2:prod ≤ ∏ l,(𝒮.A l).card):NamesAll b 𝒮 ρ O:=fun _ ↦
  row_unpacked h (by rw [hQ]; convert card_B32) (by simpa using hn) O (by rw [hK]; exact finrank_B32) 𝒮 hl hw hc
    hu h1 h2
/-- **A final claim of gap `c'`** over `B32` (crypto-notes: `ℛ'` with `Gap B ℛ' c'`, `ψ'`, `v'`), the object
Theorems 1/1G quantify over; an admissible inner output encodes one. -/
structure FClaim (c':ℕ):Type 1 where
  R:Type
  [acg:AddCommGroup R]
  [modB:Module B32 R]
  [modX:Module (Polynomial B32) R]
  [tower:IsScalarTower B32 (Polynomial B32) R]
  [fin:Finite R]
  gap:Gap B32 R c'
  ψ':Row64→R
  v':R
attribute [instance] FClaim.acg FClaim.modB FClaim.modX FClaim.tower FClaim.fin
noncomputable def liftV (b:Module.Basis (Fin 4) B32 E2) (χ:Vec B32 Row64) :
    Polynomial E2 × Tup E2 (0 + 4) :=
  (χ.1.map (algebraMap B32 E2),liftT b χ.2)
open Classical in
/-- **The bridge from `Names` to the ladder's counts** (statement; P17b). The premises pin the deployed named
array `N` to crypto-notes' objects: the points and parameters of the row `ρ`; the sample encoding `coin` and the
answer encoding `ans`; one response polynomial (`ρ.s = 1`); `coin` has uniform fibres on the accepted
samples; admissible inner outputs encode final claims `fc` of gap `ρ.c'`; `N.ClF` is `∂' = 0` (crypto-notes `defect`) on lifted vectors; `N.ker` is the lift of `NS`; the counts are `ε₁·|E2|^(ks+1)` and
`εγ·|E2|^(kg+1)`. Still to pin inside P17b: `qw` is Lemma 5's residue form (crypto-notes `Agrees`) with values in
`B32`, `Resp` reads `B32`-polynomials of degree `< d`, `γ`'s encoding is a uniform `B32`-linear map, and `coin` maps
accepted samples (`smpOK`) onto `𝒮.Coins` under the one-set law. Conclusion: `SmpCount N`. -/
def NamesBridge {ks:ℕ} {β:Type} (b:Module.Basis (Fin 4) B32 E2) (𝒮:Short B32 E2 Row64 ℓ w') (ρ:Row)
    (O:Finset Row64) (N:NamedIface E2 (2 ^ 22) (0 + 4) ks β)
    (coin:(Fin (ks + 1)→E2)→𝒮.Coins) (ans : ∀ s,List E2→𝒮.Mod (coin s))
    (fc : ∀ bo:β,N.adm bo→FClaim ρ.c'):Prop :=
  NamesAll b 𝒮 ρ O→ρ.s=1 →
    (∃ c₀:ℕ,∀ o:𝒮.Coins,(univ.filter fun s ↦ N.smpOK s=true∧coin s=o).card=c₀) →
    N.dom=Lvm6.Subfield32.Deployed.domE 22 (by norm_num)→N.Θ=ρ.A→N.ms=ρ.r →
    N.r₀=ρ.r₀→N.dc=ρ.d →
    (∀ bo (ha:N.adm bo) (χ:Vec B32 Row64),
      N.ClF bo (liftV b χ).1 (liftV b χ).2↔defect (fc bo ha).ψ' (fc bo ha).v' χ=0) →
    (∀ g s v bo (ha:N.adm bo) γ S,N.ker g s v bo γ S =
      liftV b '' (NS ρ.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) O
        (fun i ↦ (𝒮.psi (coin s) i,(fc bo ha).ψ' i)) (ans s v,(fc bo ha).v') S:Set (Vec B32 Row64))) →
    N.N₁=ENNReal.ofReal (dy ρ.t₁) * (Fintype.card E2:ℝ≥0∞) ^ (ks + 1) →
    N.Nγ=ENNReal.ofReal (dy ρ.tγ) * (Fintype.card E2:ℝ≥0∞) ^ (N.kg + 1)→SmpCount N
end Crossing
section Chain
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
open Lvm6.Subfield32.Deployed
open Lvm6.Params17BS
structure X2Lay where
  mA:ℕ
  nr:ℕ
  dD:ℕ
  mX:ℕ
  mY:ℕ
  L2:LevelX
  lo:ℕ
def SysSet {n m:ℕ} (dom:Fin n ↪ E2) (g:Wd E2 n m) (S:Finset (Fin n)) (nr dD:ℕ) (A:ℕ→ℕ→E2) :
    Set (Polynomial E2 × Tup E2 m) :=
  {χ | χ.1.natDegree≤dD∧(∀ i < nr,∑ j∈range (dD + 1),A i j * χ.1.coeff j=0) ∧
    ∀ u,(χ.2 u).degree < S.card ∧ ∀ x∈S,(χ.2 u).eval (dom x)=χ.1.eval (dom x) * g u x}
variable {WI:WtIface E2}
/-- **N5's layout** `In2` (P14): the state lays out a linear system on `S` with `K = BF64` entries whose
solutions are the `E2`-span of `K` (for crypto-notes' `𝒩(S)`: `P` is fixed by `D` on `S`; `∂ = ∂' = 0` and the
mask degrees are `B32`-linear in `D`, and `B32 ⊂ K`), the points of `S` (in `K`) and the `K` coordinates of the
word's lane values there (coordinate `2⟨u⟩ + i` is component `i` of lane `u`, as in `ColsRepN`). No degree bound on
`K`: at a bad projection `𝒩(S)` has elements with `deg P_u > deg D + dc + r₀`; `X2StepF` takes the named
fraction's `PinBounds` instead. -/
def In2PQ {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks) (lay:X2Lay) (s:St) (g:Wd E2 n (0 + ℓ))
    (S:Finset (Fin n)) (K:Set (Polynomial E2 × Tup E2 (0 + ℓ))):Prop :=
  Inv s.M∧2 ^ 34≤s.M.size ∧
    ∃ (A:ℕ→ℕ→BF64) (xs:ℕ→Fin n),
      (∀ i < lay.nr,∀ j≤lay.dD,rdK s.M (lay.mA + (lay.dD + 1) * i + j)=A i j) ∧
      S=(range V.N.Θ).image xs ∧
      (∀ k < V.N.Θ,algebraMap BF64 E2 (rdK s.M (lay.mX + k))=V.N.dom (xs k)) ∧
      (∀ k < V.N.Θ,∀ u (i:Fin 2),
        rdK s.M (lay.mY + V.N.Θ * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) + k) =
          basisE2.coord i (g u (xs k))) ∧
      ((Submodule.span E2 K:Set (Polynomial E2 × Tup E2 (0 + ℓ))) =
        SysSet V.N.dom g S lay.nr lay.dD (fun i j ↦ algebraMap BF64 E2 (A i j)))
def RunFinPQ {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks) (w:WI.Wt (0 + ℓ)) (σ:E2) (s:Fin (ks + 1)→E2)
    (v:List E2) (l:List Ev) (b:V.β) (γv rv:List E2):Prop :=
  ∃ l₁ l₃ l₄ l₅,l=l₁ ++ (l₃ ++ (l₄ ++ l₅))∧(V.inner w σ s v).after l₁=some (.ret b) ∧
    (chalE2T.grpT V.Tγ V.N.kg).after l₃=some (.ret γv) ∧
    (readFs chalE2T.toChalIface V.N.nr).after l₄=some (.ret rv)
def RunMidPQ {n ℓ n' ℓ' ks:ℕ} (M:MidLvPQ WI n ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks) (l:List Ev)
    (rs:List (Rnd E2)) (o:TailOutPQ E2 ks M.L.t n) (l':List Ev):Prop :=
  ∃ l₁ l₃,l=l₁ ++ (l₃ ++ l')∧(roundsPT chalE2T M.Tf ℓ).after l₁=some (.ret rs) ∧
    (tailPQ M.L chalE2T ks V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs)).after l₃=some (.ret o)
def GlueInPQ (I:Array RecursionFast.Word) (k:ℕ) (L Lp:LevelX) (s₀:St) (b lo:ℕ) (s:St)
    {h ℓ n' ℓ' ks:ℕ} (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (d' nP nO:ℕ)
    (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (rs:List (Rnd E2)) (o:TailOutPQ E2 ks M.L.t (2 ^ h)) :
    Prop :=
  ∀ U:Tup E2 (0 + ℓ'),Lvm6.Subfield32.X.RepAt s.M Lp d' nP U→Agree s₀ s b→Inv s.M →
    ∃ tb tS nc Tc,Lvm6.Subfield32.X.RepT M.L.d Tc (M.L.cand o.hi U) ∧
      Lvm6.Subfield32.XGB.LvRun I k L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc
def SysOKPQ {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks) (lay:X2Lay) (s₀:St)
    (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (s:Fin (ks + 1)→E2) (v:List E2) (l:List Ev) :
    Prop :=
  ∀ w σ bo γv rv,RunFinPQ V w σ s v l bo γv rv →
    V.N.Θ≤(agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v bo (gv γv))).card →
    ∃ S,S ⊆ agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (cs.take (V.i + 1))) s v bo (gv γv)) ∧
      S.card=V.N.Θ∧In2PQ V lay s₀ (V.word (cs.take (V.i + 1))) S
        (V.N.ker (V.word (cs.take (V.i + 1))) s v bo (gv γv) S)
def MachPQ {n' ℓ' ks:ℕ} (M1:MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n' ℓ' ks) (V2:FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (x2:XIR)
    (lay:X2Lay) (d2:ℕ) (I:Array RecursionFast.Word) (Lv:ℕ→LevelX) (n₀ b:ℕ) (s₀:St)
    (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l:List Ev):Prop :=
  b≤lay.lo ∧ ∀ rs0 o0 l1 rs1 o1 l2,Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 l rs0 o0 l1 →
    RunMidPQ M1 V2 l1 rs1 o1 l2 →
    SysOKPQ V2 lay s₀ cs o1.s o1.v l2 ∧
    GlueInPQ I 1 (Lv 1) lay.L2 s₀ b b (lvRunPQ I x2 Lv s₀ 1) M1 d2 (2 * 2 ^ ℓ') (2 * 2 ^ 4) cs rs1 o1 ∧
    Lvm6.Subfield32.XGB.GlueIn I 0 (Lv 0) (Lv 1) s₀ b 0 (lvRunPQ I x2 Lv s₀ 2) Lvm6.Subfield32.XB.midB0
      M1.L.d (2 * 2 ^ 4) n₀ cs rs0 o0
structure FrontHeapPQ {n' ℓ' ks:ℕ} (M1:MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n' ℓ' ks) (V2:FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks)
    (lay:X2Lay) (F:Lvm6.X.FrontA) (s₀:St) (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs0:List (Rnd E2))
    (o0:TailOut2 E2 Lvm6.Subfield32.XB.midB0.L.ko Lvm6.Subfield32.XB.midB0.L.t (2 ^ 23))
    (rs1:List (Rnd E2)) (o1:TailOutPQ E2 ks M1.L.t (2 ^ 22)) (l2:List Ev):Prop where
  rows0 : ∃ (row:ℕ→List BF64) (c:ℕ × ℕ × LeanVM.Protocol.Compile.Word),c.1=23 ∧
    (∀ p < 2 ^ 23,c.2.2 p=List.replicate 21 0 ++ row p) ∧
    Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 [c]=Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 cs ∧
    ∀ p < 2 ^ 23,∀ t < 43,rdK s₀.M (Lvm6.XGB.wB6 0 + 43 * p + t)=(row p).getD t 0
  w1:HoldsW s₀.M (Lvm6.XGB.wB6 1) 22 (0 + 4) (M1.word (cs.take (M1.i + 1)))
  ch0:Lvm6.XGB.ChOK s₀.M (F.ch 0) 6 rs0
  ch1:Lvm6.XGB.ChOK s₀.M (F.ch 1) 4 rs1
  hi0:SclOK s₀.M (F.hi 0) 6 o0.hi
  hi1:SclOK s₀.M (F.hi 1) 4 o1.hi
  sys:SysOKPQ V2 lay s₀ cs o1.s o1.v l2
def MachOfPQ {n' ℓ' ks:ℕ} (M1:MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n' ℓ' ks) (V2:FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (x2:XIR)
    (lay:X2Lay) (F:Lvm6.X.FrontA):Prop :=
  Lvm6.XGB.CellsOK F→lay.L2=Lvm6.Subfield32.Desc.LvB F 2→Lvm6.XGB.bDep≤lay.lo → ∀ (I:Array RecursionFast.Word) (s₀:St),Inv s₀.M→2 ^ 34≤s₀.M.size →
    ∀ cs l,(∀ rs0 o0 l1 rs1 o1 l2,Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 l rs0 o0 l1 →
      RunMidPQ M1 V2 l1 rs1 o1 l2→FrontHeapPQ M1 V2 lay F s₀ cs rs0 o0 rs1 o1 l2) →
    MachPQ M1 V2 x2 lay (2 ^ 8 - 1 + 4) I (Lvm6.Subfield32.Desc.LvB F) 86 Lvm6.XGB.bDep s₀ cs l
def X2StepF {n ℓ ks:ℕ} (I:Array RecursionFast.Word) (x2:XIR) (L:LevelX) (d nO lo:ℕ)
    (V:FinPQ WI n ℓ ks)
    (In2:St→Wd E2 n (0 + ℓ)→Finset (Fin n)→Set (Polynomial E2 × Tup E2 (0 + ℓ))→Prop):Prop :=
  ∀ s g S K,In2 s g S K→Inv s.M→S.card=V.N.Θ→(∃ χ∈K,χ≠0) →
    ∀ D P,D.Monic→PinBounds V.N.dc V.N.r₀ D P→(∀ χ∈K,IsMul χ D P) →
      Lvm6.Subfield32.X.RepAt (semXIR I x2 s).M L d nO (V.N.post (readT D P))∧Inv (semXIR I x2 s).M ∧
      (semXIR I x2 s).o=s.o ∧ ∀ x,regs≤x→x < lo→ rd (semXIR I x2 s).M x=rd s.M x
def ChainPQF (lad:LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6)) (x2:XIR)
    (Mach:Array RecursionFast.Word→(ℕ→LevelX)→ℕ→ℕ→St →
      List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)→List Ev→Prop):Prop :=
  ∀ (I:Array RecursionFast.Word) (Lv:ℕ→LevelX) (n₀ b:ℕ) (s₀:St) (cl:StackClaim6),cl.Multiaffine 22 →
    ∀ cs l,OpenSemPQ Lvm6.Subfield32.Deployed.WtE lad (w₀B cl) cl.2 (745553 - 6) cs l→Mach I Lv n₀ b s₀ cs l →
      ∃ U:Tup E2 (0 + 6),DegLE (2 ^ 16 - 1 + 6) U ∧
        745553 - 6≤(agree (Lvm6.Subfield32.Deployed.domE 23 (by norm_num)) U
          (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 cs)).card ∧
        Lvm6.Subfield32.Deployed.WtE.den (w₀B cl) U=cl.2 ∧
        Lvm6.Subfield32.X.RepAt (lvRunPQ I x2 Lv s₀ 3).M (Lv 0) (2 ^ 16 - 1 + 6) n₀ U ∧
        Inv (lvRunPQ I x2 Lv s₀ 3).M∧(lvRunPQ I x2 Lv s₀ 3).o=s₀.o
def RunDetPQ {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks):Prop :=
  ∀ s v l w σ b γv rv w' σ' b' γv' rv',RunFinPQ V w σ s v l b γv rv→RunFinPQ V w' σ' s v l b' γv' rv' →
    b=b'∧γv=γv'∧rv=rv'
def ChainComposePQ {n' ℓ' ks:ℕ} (M1:MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n' ℓ' ks) (V2:FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (x2:XIR)
    (lay:X2Lay) (d2:ℕ):Prop :=
  LadOKPQ εIB_enn (LadPQ.mid Lvm6.Subfield32.XB.midB0 (LadPQ.last2 M1 V2):LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6)) 23 (745553 - 6) →
    (∀ j,M1.L.dom j=algebraMap BF64 E2 (Lvm6.Subfield32.point j))→1≤M1.L.d →
    (∀ I L s lo,MidStepPQ (εmax:=εIB_enn) I 1 L s (2 * 2 ^ 4) lo M1 V2 Lvm6.Subfield32.XB.midB0.A') →
    (∀ I,X2StepF I x2 lay.L2 d2 (2 * 2 ^ ℓ') lay.lo V2 (In2PQ V2 lay)) →
    ChainPQF (LadPQ.mid Lvm6.Subfield32.XB.midB0 (LadPQ.last2 M1 V2):LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6)) x2
      (MachPQ M1 V2 x2 lay d2)
end Chain
section Controls
variable {F:Type} [Field F] [Fintype F] [DecidableEq F] {n m ks:ℕ} {β:Type}
theorem not_gammaGood_of_none (N:NamedIface F n m ks β) (g:Wd F n m) (s:Fin (ks + 1)→F) (v:List F)
    (b:β) (γ:Fin (N.kg + 1)→F) (hn:N.nm g s v=none) (hΘ:N.Θ=0) (rv:List F) :
    ¬ GammaGood N g s v b γ:=by
  intro hG
  obtain ⟨D,P,hsome,-⟩:=hG rv ∅ (Finset.empty_subset _) (by simp [hΘ])
  rw [hn] at hsome
  simp at hsome
theorem gammaGood_of_lt (N:NamedIface F n m ks β) (g:Wd F n m) (s:Fin (ks + 1)→F) (v:List F)
    (b:β) (γ:Fin (N.kg + 1)→F) (hΘ:n < N.Θ):GammaGood N g s v b γ:=by
  intro rv S _ hS
  have:=Finset.card_le_univ S
  simp only [Fintype.card_fin] at this
  omega
theorem smpCount_of_top (N:NamedIface F n m ks β) (h:N.N₁ = ⊤):SmpCount N:=fun _ ↦ h ▸ le_top
theorem pinViol_of_none (N:NamedIface F n m ks β) (g:Wd F n m) (s:Fin (ks + 1)→F) (v:List F)
    (W:Tup F m →ₗ[F] F) (σ:F) (hn:N.nm g s v=none):PinViol N g s v W σ:=by
  intro D P h
  rw [hn] at h
  simp at h
theorem eTermθ_eq_eFinTθ {n:ℕ} (Fv:FinIface F n) (T Θ x:ℕ) :
    eTermθ T Fv.t n Θ x=eFinTθ Fv T Θ x:=rfl
end Controls
end Lvm6.Whir.PQ
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ
open Polynomial Finset
section Alg
variable {F:Type} [Field F] {m:ℕ}
def mulSub (D:F[X]) (P:Lvm6.Whir.Tup F m):Submodule F (F[X] × Lvm6.Whir.Tup F m) where
  carrier:={χ | IsMul χ D P}
  zero_mem':=⟨0,by ext <;> simp⟩
  add_mem':=by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f + g,by ext <;> simp [add_mul]⟩
  smul_mem':=by
    rintro c _ ⟨f,rfl⟩
    refine ⟨C c * f,?_⟩
    ext u <;> simp [smul_eq_C_mul,mul_assoc]
theorem isMul_of_mem_span {K:Set (F[X] × Lvm6.Whir.Tup F m)} {D:F[X]} {P:Lvm6.Whir.Tup F m}
    (h : ∀ χ∈K,IsMul χ D P) {χ:F[X] × Lvm6.Whir.Tup F m} (hχ:χ∈Submodule.span F K):IsMul χ D P :=
  (Submodule.span_le (p:=mulSub D P)).2 (fun χ hχ ↦ h χ hχ) hχ
/-- **P2** (copied from CN-PRV-A's `readT_monic_rep`, `proofs/ProofsA.lean`). `(f·P_u) /ₘ (f·D) = P_u /ₘ D` when `D` and `f·D` are monic. -/
theorem readT_monic_rep₂ {m:ℕ} (D f:F[X]) (P:Lvm6.Whir.Tup F m) (hD:D.Monic)
    (hfD:(f * D).Monic):readT (f * D) (fun u ↦ f * P u)=readT D P:=by
  funext u
  simp only [readT]
  have hf:f≠0:=by rintro rfl; simp at hfD
  refine (div_modByMonic_unique (P u /ₘ D) (f * (P u %ₘ D)) hfD ⟨?_,?_⟩).1
  · conv_rhs => rw [← modByMonic_add_div (P u) D]
    ring
  · rw [degree_mul,degree_mul]
    by_cases hr:P u %ₘ D=0
    · rw [hr,degree_zero,WithBot.add_bot]
      exact WithBot.bot_lt_iff_ne_bot.2 (by
        rw [← degree_mul]; exact degree_ne_bot.2 hfD.ne_zero)
    · have:=degree_modByMonic_lt (P u) hD
      have hfb:f.degree ≠ ⊥ := degree_ne_bot.2 hf
      obtain ⟨a,ha⟩:=WithBot.ne_bot_iff_exists.1 hfb
      rw [← ha]
      exact WithBot.add_lt_add_left (WithBot.coe_ne_bot) this
theorem readT_normalize {χ:F[X] × Lvm6.Whir.Tup F m} {D:F[X]} {P:Lvm6.Whir.Tup F m}
    (h:IsMul χ D P) (hD:D.Monic) (h0:χ.1≠0) :
    readT (C χ.1.leadingCoeff⁻¹ * χ.1) (fun u ↦ C χ.1.leadingCoeff⁻¹ * χ.2 u)=readT D P:=by
  obtain ⟨f,hf⟩:=h
  have hχ1:χ.1=f * D:=by rw [hf]
  have hχ2:χ.2=fun u ↦ f * P u:=by rw [hf]
  have hmon:(C χ.1.leadingCoeff⁻¹ * χ.1).Monic:=monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 h0))
  have e1:C χ.1.leadingCoeff⁻¹ * χ.1=(C χ.1.leadingCoeff⁻¹ * f) * D:=by rw [hχ1,mul_assoc]
  have e2:(fun u ↦ C χ.1.leadingCoeff⁻¹ * χ.2 u)=fun u ↦ (C χ.1.leadingCoeff⁻¹ * f) * P u:=by
    rw [hχ2]; funext u; rw [mul_assoc]
  rw [e2,e1]
  rw [e1] at hmon
  exact readT_monic_rep₂ D _ P hD hmon
theorem readT_deg_of_mul {χ:F[X] × Lvm6.Whir.Tup F m} {D:F[X]} {P:Lvm6.Whir.Tup F m}
    (h:IsMul χ D P) (hD:D.Monic) (h0:χ≠0) {d:ℕ} (hd : ∀ u,(χ.2 u).natDegree≤χ.1.natDegree + d) :
    ∀ u,(readT D P u).natDegree≤d:=by
  obtain ⟨f,rfl⟩:=h
  have hf:f≠0:=by rintro rfl; exact h0 (by ext <;> simp)
  intro u
  have hu:=hd u
  simp only [readT]
  rw [natDegree_divByMonic _ hD]
  by_cases hP:P u=0
  · simp [hP]
  · simp only at hu
    rw [natDegree_mul hf hP,natDegree_mul hf hD.ne_zero] at hu
    omega
end Alg
section Sys
open Lvm6.Whir RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
theorem sys_fst_ne_zero {n m:ℕ} {dom:Fin n ↪ E2} {g:Wd E2 n m} {S:Finset (Fin n)} {nr dD:ℕ}
    {A:ℕ→ℕ→E2} {χ:Polynomial E2 × Tup E2 m} (hχ:χ∈SysSet dom g S nr dD A) (h0:χ≠0) :
    χ.1≠0:=by
  intro hD
  apply h0
  obtain ⟨-,-,hP⟩:=hχ
  refine Prod.ext hD (funext fun u ↦ ?_)
  obtain ⟨hdeg,hev⟩:=hP u
  show χ.2 u=0
  by_cases hp:χ.2 u=0
  · exact hp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (χ.2 u) (S.map dom) (fun y hy ↦ ?_) ?_
  · obtain ⟨x,hx,rfl⟩:=Finset.mem_map.1 hy
    rw [hev x hx,hD]; simp
  · rw [Finset.card_map]
    exact (natDegree_lt_iff_degree_lt hp).2 hdeg
end Sys
end Lvm6.Whir.PQ
end
