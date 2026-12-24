import PackedBundle0333

-- Adapted from the #901 BEEP proofs (3d5149f), using the packed verifier sample.
namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)

/-- The witness is a folded tuple, with no choice of predecessor required. -/
def Pretends (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData) (t : E2 × E2) (P : Tup E2 m) : Prop :=
  DegLE d P ∧ A ≤ (agree dom P (foldQ dom t.1 t.2 Q)).card ∧
  (pullT dom Q A d t.1 t.2 B P ∧ Updated (sampleAt m r.cs r.advice) t P) ∧
  foldFn W t.1 P = r.next σ t

variable (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData)

theorem loss_witness {t : E2 × E2} (h : t ∈ roundLoss dom Q W σ A d B r) :
    invariant dom Q W σ (A-1) d B r.cs ∧ ∃ P, Pretends dom Q W σ A d B r t P := by
  unfold roundLoss at h
  split at h
  next hv =>
    have hh := (mem_filter.mp h).2
    simp only [Escapes,TViol,not_forall,not_not,exists_prop] at hh
    exact ⟨hv,hh⟩
  next => simp at h

theorem near_floor {S : Finset (Fin n)} {T : Tup E2 (m+1)}
    (enough : A ≤ S.card) (near : NearT dom Q d S T) :
    A - 1 ≤ (agree dom T Q).card := by
  have loss := Locate.one_more dom (S := S) (r := 0) (by simp) near
  have sub : S ⊆ (S \ agree dom T Q) ∪ agree dom T Q := by
    intro i hi
    by_cases h : i ∈ agree dom T Q
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  omega

private theorem in_filter {α : Type} {s : Finset α} {p : α → Prop} {dec : DecidablePred p} {a : α}
    (h : a ∈ s ∧ p a) : a ∈ @Finset.filter α p dec s := by
  let _ := dec
  exact mem_filter.mpr h

/-- If the fixed extension fails any incoming equation, one failed equation
bounds every consistent challenge, independently of the size of the list. -/
theorem false_stack (F H : Tup E2 m) (S : Finset (E2 × E2))
    (bad : ¬ (W (joinT F H) = σ ∧ passes r.cs (joinT F H)))
    (consistent : ∀ t ∈ S, Pretends dom Q W σ A d B r t
      (fun j => H j + lin t.1 t.2 * F j)) :
    S.card ≤ 2 * Fintype.card E2 := by
  have bound := stack_le {(F,H)} (sampleAt m r.cs r.advice)
    (W ∘ₗ inlT) (W ∘ₗ inrT) σ r.u r.v r.x r.y (by
      intro p hp h
      obtain rfl := mem_singleton.mp hp
      apply bad
      constructor
      · rw [map_joinT]
        exact h.1
      · apply (incoming_iff _ r.advice _).mp
        simpa only [Incoming,joinT_false,joinT_true] using h.2)
  rw [card_singleton,one_mul] at bound
  refine le_trans (card_le_card ?_) bound
  intro t ht
  obtain ⟨_,_,⟨_,hs⟩,hc⟩ := consistent t ht
  apply in_filter
  refine ⟨mem_univ _,(F,H),mem_singleton_self _,?_,hs⟩
  unfold RoundData.next at hc
  rw [ClaimHolds,← foldClaim,← hc,foldFn_apply]
  rfl

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]

/-- The first two challenges reconstruct a erased word. The third is
outside the challenges consistent with that word. -/
def outsideTriples (S : Finset α) (consistent : α → α → Finset α) :
    Finset (α × α × α) :=
  (S ×ˢ S ×ˢ S).filter fun t => t.1 ≠ t.2.1 ∧ t.2.2 ∉ consistent t.1 t.2.1

theorem mem_outsideTriples {S : Finset α} {consistent : α → α → Finset α}
    {a c d : α} : (a,c,d) ∈ outsideTriples S consistent ↔
      (a ∈ S ∧ c ∈ S ∧ d ∈ S) ∧ a ≠ c ∧ d ∉ consistent a c := by
  simp only [outsideTriples,mem_filter,mem_product]

theorem outside_distinct {S : Finset α} {consistent : α → α → Finset α}
    (ends : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → a ∈ consistent a c ∧ c ∈ consistent a c)
    {a c d : α} (h : (a,c,d) ∈ outsideTriples S consistent) :
    a ≠ c ∧ a ≠ d ∧ c ≠ d := by
  obtain ⟨⟨ha,hc,_⟩,hne,hd⟩ := mem_outsideTriples.mp h
  obtain ⟨left,right⟩ := ends a ha c hc hne
  exact ⟨hne,fun e => hd (by rw [← e]; exact left),fun e => hd (by rw [← e]; exact right)⟩

/-- Count ordered triples without losing the two reconstructing challenges
a second time. Truncated subtraction also covers empty and singleton sets. -/
theorem triple_lower (S : Finset α) (consistent : α → α → Finset α) (b : Nat)
    (cap : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → (consistent a c).card ≤ b) :
    S.card * (S.card - 1) * (S.card - b) ≤ (outsideTriples S consistent).card := by
  have count : (outsideTriples S consistent).card =
      ∑ a ∈ S, ∑ c ∈ S, (S.filter fun d => a ≠ c ∧ d ∉ consistent a c).card := by
    simp only [outsideTriples,card_filter,sum_product]
  rw [count]
  calc
    _ = ∑ _a ∈ S, (S.card - 1) * (S.card - b) := by
      rw [sum_const,smul_eq_mul,mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun a ha => ?_
      calc
        _ = ∑ _c ∈ S.erase a, (S.card - b) := by
          rw [sum_const,smul_eq_mul,card_erase_of_mem ha]
        _ ≤ ∑ c ∈ S.erase a, (S.filter fun d => a ≠ c ∧ d ∉ consistent a c).card := by
          refine sum_le_sum fun c hc => ?_
          have ne := (ne_of_mem_erase hc).symm
          have bound := cap a ha c (mem_of_mem_erase hc) ne
          refine (Nat.sub_le_sub_left bound S.card).trans
            ((le_card_sdiff (consistent a c) S).trans (card_le_card ?_))
          intro d hd
          exact mem_filter.mpr ⟨(mem_sdiff.mp hd).1,ne,(mem_sdiff.mp hd).2⟩
        _ ≤ _ := sum_le_sum_of_subset (erase_subset a S)

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F : Type} [Field F] {m n : Nat}

/-- A gained column was wrong in at least one original lane. -/
def gainedAt (dom : Fin n ↪ F) (Q : Wd F n (m+1)) (P G : Tup F m)
    (t : F × F) (i : Fin n) : Prop :=
  i ∈ agree dom (fun j => G j + lin t.1 t.2 * P j) (foldQ dom t.1 t.2 Q) ∧
  ∃ v, (joinT P G v).eval (dom i) ≠ Q v i

/-- Two folds gaining the same column have the same scalar at that column. -/
theorem gain_scalar {dom : Fin n ↪ F} {Q : Wd F n (m+1)} {P G : Tup F m}
    {s t : F × F} {i : Fin n}
    (hs : gainedAt dom Q P G s i) (ht : gainedAt dom Q P G t i) :
    s.1 + s.2 * dom i = t.1 + t.2 * dom i := by
  by_contra ne
  have both (u : Fin m → Bool) :
      (P u).eval (dom i) = Q (Fin.cons false u) i ∧
      (G u).eval (dom i) = Q (Fin.cons true u) i := by
    have a := (mem_agree _ _ _ _).mp hs.1 u
    have b := (mem_agree _ _ _ _).mp ht.1 u
    simp only [foldQ,eval_add,eval_mul,eval_lin] at a b
    have z : ((s.1 + s.2 * dom i) - (t.1 + t.2 * dom i)) *
        ((P u).eval (dom i) - Q (Fin.cons false u) i) = 0 := by
      linear_combination a - b
    have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne))
    rw [e] at a
    exact ⟨e,add_right_cancel a⟩
  obtain ⟨v,hv⟩ := hs.2
  apply hv
  have orig : ∀ w, (joinT P G w).eval (dom i) = Q w i := by
    rw [forall_cube_succ]
    exact ⟨fun u => by rw [joinT_false]; exact (both u).1,
      fun u => by rw [joinT_true]; exact (both u).2⟩
  exact orig v

theorem two_gain_unique {dom : Fin n ↪ F} {Q : Wd F n (m+1)} {P G : Tup F m}
    {s t : F × F} {i j : Fin n} (ne : i ≠ j)
    (si : gainedAt dom Q P G s i) (ti : gainedAt dom Q P G t i)
    (sj : gainedAt dom Q P G s j) (tj : gainedAt dom Q P G t j) : s = t := by
  have a := gain_scalar si ti
  have b := gain_scalar sj tj
  have z : (s.2 - t.2) * (dom i - dom j) = 0 := by linear_combination a - b
  have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
    (sub_ne_zero.mpr (fun h => ne (dom.injective h))))
  rw [e] at a
  exact Prod.ext (add_right_cancel a) e

/-- For a fixed extension, two newly agreeing coordinates determine the
entire affine challenge. This counts challenges once over all lanes. -/
theorem two_mismatch_raw [Fintype F] (dom : Fin n ↪ F) (Q : Wd F n (m+1))
    (P G : Tup F m) (d : Nat) (deg : DegLE d (joinT P G)) :
    (univ.filter fun t : F × F => ¬ NearT dom Q d
      (agree dom (fun j => G j + lin t.1 t.2 * P j) (foldQ dom t.1 t.2 Q))
      (joinT P G)).card ≤ n*n := by
  let S := univ.filter fun t : F × F => ¬ NearT dom Q d
    (agree dom (fun j => G j + lin t.1 t.2 * P j) (foldQ dom t.1 t.2 Q))
    (joinT P G)
  have pick (t : ↥S) : ∃ ij : Fin n × Fin n, ij.1 ≠ ij.2 ∧
      gainedAt dom Q P G t.val ij.1 ∧ gainedAt dom Q P G t.val ij.2 := by
    by_contra h
    apply (mem_filter.mp t.property).2
    refine ⟨deg,card_le_one.mpr ?_⟩
    intro i hi j hj
    by_contra ne
    exact h ⟨(i,j),ne,mem_filter.mp hi,mem_filter.mp hj⟩
  choose pair hp using pick
  have inj : Function.Injective pair := by
    intro s t e
    have hs := hp s
    rw [e] at hs
    exact Subtype.ext (two_gain_unique hs.1 hs.2.1 (hp t).2.1 hs.2.2 (hp t).2.2)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,S] using
    Fintype.card_le_of_injective pair inj

theorem two_mismatch (dom : Fin n ↪ E2) (Q : Wd E2 n (m+1)) (P G : Tup E2 m)
    (d : Nat) (deg : DegLE d (joinT P G)) (size : n*n ≤ 2 * Fintype.card E2) :
    (univ.filter fun t : E2 × E2 => ¬ NearT dom Q d
      (agree dom (fun j => G j + lin t.1 t.2 * P j) (foldQ dom t.1 t.2 Q))
      (joinT P G)).card ≤ 2 * Fintype.card E2 :=
  (two_mismatch_raw dom Q P G d deg).trans size

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat}

/-- More than q challenges force a common extension. Two equal second
coordinates recover the first half F. Two equal first coordinates recover
the evaluations of X F, so subtracting both contributions preserves the
degree bound on the other half. No extension is needed off G. -/
theorem partial_extension (dom : Fin n ↪ E2) (U : Wd E2 n (m+1))
    (G : Finset (Fin n)) (d : Nat) (S : Finset (E2 × E2))
    (size : Fintype.card E2 < S.card)
    (fits : ∀ t ∈ S, ∃ P : Tup E2 m, DegLE d P ∧ G ⊆ agree dom P (foldQ dom t.1 t.2 U)) :
    ∃ F H : Tup E2 m, DegLE d (joinT F H) ∧ G ⊆ agree dom (joinT F H) U := by
  have large : (univ : Finset E2).card < S.card := by rwa [card_univ]
  obtain ⟨a,ha,b,hb,ab,same⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to large (f := Prod.snd) (fun _ _ => mem_univ _)
  obtain ⟨c,hc,e,he,ce,equal⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to large (f := Prod.fst) (fun _ _ => mem_univ _)
  have da : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr (fun h => ab (Prod.ext h same))
  have dc : c.2 - e.2 ≠ 0 := sub_ne_zero.mpr (fun h => ce (Prod.ext equal h))
  obtain ⟨A,hA,hag⟩ := fits a ha
  obtain ⟨B,hB,hbg⟩ := fits b hb
  obtain ⟨D,hD,hdg⟩ := fits c hc
  obtain ⟨R,hR,hrg⟩ := fits e he
  let F : Tup E2 m := fun j => C ((a.1 - b.1)⁻¹) * (A j - B j)
  let Y : Tup E2 m := fun j => C ((c.2 - e.2)⁻¹) * (D j - R j)
  let H : Tup E2 m := fun j => A j - C a.1 * F j - C a.2 * Y j
  have fd : DegLE d F := fun j => (natDegree_C_mul_le _ _).trans
    ((natDegree_sub_le _ _).trans (max_le (hA j) (hB j)))
  have yd : DegLE d Y := fun j => (natDegree_C_mul_le _ _).trans
    ((natDegree_sub_le _ _).trans (max_le (hD j) (hR j)))
  have hd : DegLE d H := fun j => (natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans
      (max_le (hA j) ((natDegree_C_mul_le _ _).trans (fd j))))
      ((natDegree_C_mul_le _ _).trans (yd j)))
  refine ⟨F,H,degLE_joinT fd hd,?_⟩
  intro i hi
  have ea := (mem_agree _ _ _ _).mp (hag hi)
  have eb := (mem_agree _ _ _ _).mp (hbg hi)
  have ed := (mem_agree _ _ _ _).mp (hdg hi)
  have er := (mem_agree _ _ _ _).mp (hrg hi)
  have ff (j : Fin m → Bool) : (F j).eval (dom i) = U (Fin.cons false j) i := by
    simp only [F,eval_mul,eval_C,eval_sub,ea,eb,foldQ,same]
    rw [show (U (Fin.cons true j) i + (a.1 + b.2 * dom i) * U (Fin.cons false j) i) -
      (U (Fin.cons true j) i + (b.1 + b.2 * dom i) * U (Fin.cons false j) i) =
      (a.1 - b.1) * U (Fin.cons false j) i by ring,← mul_assoc,inv_mul_cancel₀ da,one_mul]
  have yy (j : Fin m → Bool) : (Y j).eval (dom i) = dom i * U (Fin.cons false j) i := by
    simp only [Y,eval_mul,eval_C,eval_sub,ed,er,foldQ,equal]
    rw [show (U (Fin.cons true j) i + (e.1 + c.2 * dom i) * U (Fin.cons false j) i) -
      (U (Fin.cons true j) i + (e.1 + e.2 * dom i) * U (Fin.cons false j) i) =
      (c.2 - e.2) * (dom i * U (Fin.cons false j) i) by ring,← mul_assoc,inv_mul_cancel₀ dc,one_mul]
  rw [agree_joinT,mem_inter,mem_agree,mem_agree]
  refine ⟨ff,?_⟩
  intro j
  simp only [H,eval_sub,eval_mul,eval_C,ea,foldQ,ff,yy]
  ring

/-- Agreement on d+2 columns identifies the whole folded tuple, including
the extra degree introduced by multiplication by the affine polynomial. -/
theorem partial_unique (dom : Fin n ↪ E2) (U : Wd E2 n (m+1))
    (G : Finset (Fin n)) (d : Nat) (big : d+2 ≤ G.card)
    (F H P : Tup E2 m) (t : E2 × E2) (deg : DegLE d (joinT F H))
    (orig : G ⊆ agree dom (joinT F H) U) (out : DegLE d P)
    (fits : G ⊆ agree dom P (foldQ dom t.1 t.2 U)) :
    P = fun j => H j + lin t.1 t.2 * F j := by
  let T : Tup E2 m := fun j => H j + lin t.1 t.2 * F j
  have ld : (lin t.1 t.2).natDegree ≤ 1 := by
    unfold lin
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  have td : DegLE (d+1) T := by
    intro j
    have fd : (F j).natDegree ≤ d := by simpa only [joinT_false] using deg (Fin.cons false j)
    have hd : (H j).natDegree ≤ d := by simpa only [joinT_true] using deg (Fin.cons true j)
    exact (natDegree_add_le _ _).trans (max_le (hd.trans (by omega))
      (natDegree_mul_le.trans ((Nat.add_le_add ld fd).trans (by omega))))
  have tg : G ⊆ agree dom T (foldQ dom t.1 t.2 U) := by
    rw [agree_joinT] at orig
    intro i hi
    obtain ⟨hf,hh⟩ := mem_inter.mp (orig hi)
    apply (mem_agree _ _ _ _).mpr
    intro j
    simp only [T,eval_add,eval_mul,eval_lin,(mem_agree _ _ _ _).mp hf,
      (mem_agree _ _ _ _).mp hh,foldQ]
  change P = T
  by_contra ne
  have h := (card_le_card (subset_inter fits tg)).trans
    (card_agree_inter_le dom (fun j => (out j).trans (Nat.le_succ d)) td ne _)
  omega

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat} (dom : Fin n ↪ E2)

variable (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData)

/-- A single erased word bounds all consistent pretenders. The list
size never enters this count, even when witnesses vary with the challenge. -/
theorem partial_word (U : Wd E2 n (m+1)) (G : Finset (Fin n)) (S : Finset (E2 × E2))
    (big : d+2 ≤ G.card) (size : n*n ≤ 2 * Fintype.card E2)
    (hv : invariant dom Q W σ (A-1) d B r.cs)
    (fits : ∀ t ∈ S, ∃ P, Pretends dom Q W σ A d B r t P ∧
      G ⊆ agree dom P (foldQ dom t.1 t.2 U)) :
    S.card ≤ 2 * Fintype.card E2 := by
  by_cases small : S.card ≤ Fintype.card E2
  · omega
  obtain ⟨F,H,deg,orig⟩ := partial_extension dom U G d S (lt_of_not_ge small) (by
    intro t ht
    obtain ⟨P,hP,hG⟩ := fits t ht
    exact ⟨P,hP.1,hG⟩)
  have consistent (t) (ht : t ∈ S) : Pretends dom Q W σ A d B r t
      (fun j => H j + lin t.1 t.2 * F j) := by
    obtain ⟨P,hP,hG⟩ := fits t ht
    rw [← partial_unique dom U G d big F H P t deg orig hP.1 hG]
    exact hP
  by_cases valid : W (joinT F H) = σ ∧ passes r.cs (joinT F H)
  · refine le_trans (card_le_card ?_) (two_mismatch dom Q F H d deg size)
    intro t ht
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    intro near
    obtain ⟨_,enough,⟨pull,_⟩,_⟩ := consistent t ht
    exact hv _ deg (near_floor dom Q A d enough near)
      ⟨pull enough _ near,valid.2⟩ valid.1
  · exact false_stack dom Q W σ A d B r F H S valid consistent

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]

def distinctThree (S : Finset α) : Finset (α × α × α) :=
  (S ×ˢ S ×ˢ S).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

theorem distinct_three_card (S : Finset α) :
    (distinctThree S).card = S.card * (S.card-1) * (S.card-2) := by
  have count : (distinctThree S).card =
      ∑ a ∈ S, ∑ b ∈ S, (S.filter fun c => a ≠ b ∧ a ≠ c ∧ b ≠ c).card := by
    simp only [distinctThree,card_filter,sum_product]
  rw [count]
  have inner (a : α) (ha : a ∈ S) :
      (∑ b ∈ S, (S.filter fun c => a ≠ b ∧ a ≠ c ∧ b ≠ c).card) =
        (S.card-1) * (S.card-2) := by
    rw [← add_sum_erase _ _ ha]
    simp only [ne_eq,not_true_eq_false,false_and,filter_false,card_empty,zero_add]
    change (∑ b ∈ S.erase a, (S.filter fun c => a ≠ b ∧ a ≠ c ∧ b ≠ c).card) = _
    calc
      _ = ∑ _b ∈ S.erase a, (S.card-2) := by
        refine sum_congr rfl fun b hb => ?_
        have ne := (ne_of_mem_erase hb).symm
        have eq : (S.filter fun c => a ≠ b ∧ a ≠ c ∧ b ≠ c) = (S.erase a).erase b := by
          ext c
          simp only [mem_filter,mem_erase]
          grind
        rw [eq,card_erase_of_mem hb,card_erase_of_mem ha]
        omega
      _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem ha]
  rw [sum_congr rfl inner,sum_const,smul_eq_mul,mul_assoc]

omit [DecidableEq α] in
/-- Double-count incidences without selecting a random triple after
observing the probes. The relation may depend on the entire probe vector. -/
theorem incidence_bound {β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (hits : α → Finset β) (lo hi : Nat)
    (cover : ∀ a ∈ S, hits a ⊆ T)
    (lower : ∀ a ∈ S, lo ≤ (hits a).card)
    (upper : ∀ b ∈ T, (S.filter fun a => b ∈ hits a).card ≤ hi) :
    S.card * lo ≤ T.card * hi := by
  calc
    _ = ∑ _a ∈ S, lo := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ a ∈ S, (hits a).card := sum_le_sum lower
    _ = ∑ a ∈ S, ∑ b ∈ T, if b ∈ hits a then 1 else 0 := by
      refine sum_congr rfl fun a ha => ?_
      have eq : (T.filter fun b => b ∈ hits a) = hits a := by
        ext b
        rw [mem_filter,and_iff_right_of_imp (fun h => cover a ha h)]
      rw [← card_filter,eq]
    _ = ∑ b ∈ T, (S.filter fun a => b ∈ hits a).card := by
      rw [sum_comm]
      simp only [card_filter]
    _ ≤ ∑ _b ∈ T, hi := sum_le_sum upper
    _ = _ := by rw [sum_const,smul_eq_mul]

end Lvm6.Balanced.Adaptive
