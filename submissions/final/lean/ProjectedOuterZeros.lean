import ProjectedCode
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.Positivity

-- ProjectedCost.lean
section
namespace Lvm6.ProjectedCode
open Finset
namespace Boundary
private theorem blocks {a b n p q r s m u:ℕ}
    (hp:a^p≤b^p * 2^q) (hr:a^r≤b^r * 2^s)
    (hn:n=p*m+r) (h:u=q*m+s):a^n≤b^n * 2^u:=by
  subst n u
  rw [pow_add,pow_mul]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hp m) hr).trans_eq
  rw [mul_pow,←pow_mul,←pow_mul,pow_add,pow_add]
  ac_rfl
private theorem choose_cost {n t a b:ℕ}
    (ht:t≤n) (ha:50^n≤49^n * 2^a) (hb:49^t≤1^t * 2^b) :
    n.choose t≤2^(a+b):=by
  rw [one_pow,one_mul] at hb
  have h:n.choose t * 49^(n-t)≤50^n:=by
    rw [show (50:ℕ)=1+49 by decide,add_pow]
    have h:=single_le_sum (f:=fun i => (1:ℕ)^i * 49^(n-i) * n.choose i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le ht))
    simpa only [one_pow,one_mul,Nat.cast_id,mul_comm] using h
  apply Nat.le_of_mul_le_mul_right _ (by positivity:0 < 49^(n-t))
  refine (h.trans ha).trans ?_
  calc
    _=2^a * 49^t * 49^(n-t):=by
      rw [mul_assoc,←pow_add,Nat.add_sub_of_le ht,mul_comm]
    _≤_:=by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
theorem choose_outer:(2^22).choose 84122≤2^594570:=by
  apply choose_cost (a:=122249) (b:=472321) (by decide)
  · exact blocks (p:=1441) (q:=42) (r:=994) (s:=29) (m:=2910)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact blocks (p:=571) (q:=3206) (r:=185) (s:=1039) (m:=147)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide)
theorem markers_outer:(1+65536:ℕ)^(2*84122)≤65536^(2*84122) * 2^4:=by
  exact blocks (p:=42061) (q:=1) (r:=0) (s:=0) (m:=4)
    (by decide +kernel) (by decide) (by decide) (by decide)
private theorem rearrange (a b c d e:ℕ):a*(b*(c*d))*e=b*c*(a*d*e):=by
  ac_rfl
theorem cost {n k t m q:ℕ} (h:n.choose t≤2^594570)
    (hm:(1+m)^(2*t)≤m^(2*t) * 2^4)
    (hq:m^2=q) (hQ:q=2^32) (ht:t=k + 18586) :
    n.choose t * (q^k * (1+m)^(2*t)) * 2^178≤q^(2*t):=by
  refine (Nat.mul_le_mul_right _
    (Nat.mul_le_mul h (Nat.mul_le_mul_left _ hm))).trans_eq ?_
  have he:2*t=k+t+18586:=by omega
  rw [pow_mul m 2,hq,he,pow_add _ (k+t),pow_add _ k,hQ]
  have hc:2^594570 * (2:ℕ)^4 * 2^178=(2^32)^18586:=by
    rw [←pow_add,←pow_add,←pow_mul]
  rw [rearrange,hc]
end Boundary
end Lvm6.ProjectedCode
end

-- ProjectedBoundary.lean
section
namespace Lvm6.ProjectedCode
open Finset
open scoped symmDiff
namespace Boundary
variable {n:ℕ}
def shifts (Z:Finset (Fin n)):=Z.image (finRotate n)
def sites (Z:Finset (Fin n)):=Z∪shifts Z
def marks (Z:Finset (Fin n)):=Z ∆ shifts Z
theorem moves (Z:Finset (Fin n)):(shifts Z).card=Z.card :=
  card_image_of_injective _ (finRotate n).injective
theorem markers (Z:Finset (Fin n)) :
    (marks Z).card + 2 * Z.card=2 * (sites Z).card:=by
  have h₁:=card_sdiff_add_card_inter Z (shifts Z)
  have h₂:=card_sdiff_add_card_inter (shifts Z) Z
  rw [inter_comm] at h₂
  have h₃:=card_union_add_card_inter Z (shifts Z)
  have h₄:Disjoint (Z \ shifts Z) (shifts Z \ Z):=by
    rw [disjoint_left]
    intro i hi he
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp he).1
  rw [marks,Finset.symmDiff_def,card_union_of_disjoint h₄,sites]
  have:=moves Z
  omega
theorem included {Z S:Finset (Fin n)} (hZ:Z ⊆ S):marks Z ⊆ sites S :=
  symmDiff_subset_union.trans (union_subset_union hZ (image_mono _ hZ))
theorem recover (S:Finset (Fin n)) (hS:S.card < n) :
    Set.InjOn (marks (n:=n)) (S.powerset:Set _):=by
  intro U hU V hV hm
  have hu:U ⊆ S:=mem_powerset.mp hU
  have hv:V ⊆ S:=mem_powerset.mp hV
  have he (i:Fin n):(i∈U↔i∈V) →
      (finRotate n i∈U↔finRotate n i∈V):=by
    have hh:=Finset.ext_iff.mp hm (finRotate n i)
    simp only [marks,mem_symmDiff,shifts,mem_image,(finRotate n).injective.eq_iff,exists_eq_right] at hh
    tauto
  obtain ⟨a,_,ha⟩:=exists_mem_notMem_of_card_lt_card
    (show S.card < (univ:Finset (Fin n)).card by simpa)
  have:=a.neZero
  have hi (k:ℕ):((finRotate n)^[k]) a∈U↔((finRotate n)^[k]) a∈V:=by
    induction k with
    | zero => exact iff_of_false (fun hh => ha (hu hh)) (fun hh => ha (hv hh))
    | succ k ih =>
      rw [Function.iterate_succ',Function.comp_apply]
      exact he _ ih
  ext i
  have h:=hi (i - a).val
  rw [← finCycle_eq_finRotate_iterate,finCycle_apply,add_sub_cancel] at h
  exact h
theorem weight (S:Finset (Fin n)) (hS:S.card < n) (m:ℕ) :
    ∑ Z∈S.powerset,m^(2*S.card - (marks Z).card)≤(1+m)^(2*S.card):=by
  let U:=sites S
  have hu:U.card≤2*S.card:=(card_union_le S (shifts S)).trans_eq
    (by rw [moves,two_mul])
  have hs (Z:Finset (Fin n)) (hZ:Z∈S.powerset):marks Z∈U.powerset :=
    mem_powerset.mpr (included (mem_powerset.mp hZ))
  let f:=fun Y:Finset (Fin n) => m^(U \ Y).card
  have hf : ∑ Y∈U.powerset,f Y=(1+m)^U.card:=by
    simpa only [prod_const,one_pow,one_mul,f] using
      (prod_add (fun _ => (1:ℕ)) (fun _ => m) U).symm
  have hY : ∑ Z∈S.powerset,f (marks Z)≤(1+m)^U.card:=by
    rw [←hf,←sum_image (recover S hS)]
    exact sum_le_sum_of_subset (image_subset_iff.mpr hs)
  calc
    _ = ∑ Z∈S.powerset,f (marks Z) * m^(2*S.card-U.card):=by
      apply sum_congr rfl
      intro Z hZ
      unfold f
      rw [←pow_add]
      congr 1
      have:=card_sdiff_add_card_eq_card (mem_powerset.mp (hs Z hZ))
      omega
    _≤(1+m)^U.card * (1+m)^(2*S.card-U.card):=by
      rw [← sum_mul]
      exact Nat.mul_le_mul hY (Nat.pow_le_pow_left (by omega) _)
    _=_:=by rw [←pow_add,Nat.add_sub_of_le hu]
end Boundary
end Lvm6.ProjectedCode
end

-- ProjectedOuterZeros.lean
section
/- The distance estimate below uses the leading value and its immediate
   successor. The interpolation and product counts adapt Quad.Setup.message_bound
   and choices_bound from QuadClaim in the earlier 111680622 profile. -/
namespace Lvm6.ProjectedCode.Outer
open Finset Boundary
noncomputable section
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] {n k:ℕ}
abbrev Weights (H:Type):=Fin 24→H
abbrev Tape (H:Type) (n:ℕ):=Fin n→Weights H
def interp (P:Rows H n k):Prop :=
  ∀ S:Finset (Fin n),S.card=k → ∀ x y,(∀ i∈S,P i x=P i y)→x=y
def rows (P:Rows H n k) (w:Tape H n):Rows H n k :=
  fun j => P j + ∑ a:Fin 24,w j a • P (((finRotate n)^[a.val+1]) j)
def tail (P:Rows H n k) (x:Fin k→H) (i:Fin n):Weights H →ₗ[H] H :=
  ∑ a:Fin 24,P (((finRotate n)^[a.val+1]) i) x • LinearMap.proj a
omit [Fintype H] [DecidableEq H] in
theorem eval (P:Rows H n k) (w:Tape H n) (x:Fin k→H) (i:Fin n) :
    rows P w i x=P i x + tail P x i (w i):=by
  simp only [rows,tail,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul,mul_comm]
omit [Fintype H] [DecidableEq H] in
theorem first (P:Rows H n k) (x:Fin k→H) (i:Fin n) :
    tail P x i (Pi.single 0 1)=P (finRotate n i) x:=by
  simp [tail,Pi.single_apply,mul_ite]
def one (a:H) (L:Weights H →ₗ[H] H) :=
  univ.filter fun w => a + L w=0
theorem one_bound {a:H} {L:Weights H →ₗ[H] H} (ha:a≠0∨L (Pi.single 0 1)≠0) :
    (one a L).card * Fintype.card H≤Fintype.card (Weights H):=by
  by_cases he:(one a L).Nonempty
  · obtain ⟨w,hw⟩:=he
    have hg : ∃ v,L v≠0:=by
      rcases ha with hn|hn
      · exact ⟨w,fun h => hn (by simpa only [h,add_zero] using (mem_filter.mp hw).2)⟩
      exact ⟨_,hn⟩
    obtain ⟨v,hv⟩:=hg
    let f:=fun x:Weights H × H => x.1 + x.2 • v
    have hin:Set.InjOn f ↑(one a L ×ˢ (univ:Finset H)):=by
      rintro ⟨b,x⟩ hx ⟨c,y⟩ hy hh
      have hb:=(mem_filter.mp (mem_product.mp hx).1).2
      have hc:=(mem_filter.mp (mem_product.mp hy).1).2
      change b + x • v=c + y • v at hh
      have he:=congrArg L hh
      rw [map_add,map_add,map_smul,map_smul,add_left_cancel (hb.trans hc.symm)] at he
      have hxy:x=y:=smul_left_injective H hv (add_left_cancel he)
      subst y
      exact Prod.ext (add_right_cancel hh) rfl
    have hh:=card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) hin
    simpa only [card_product,card_univ] using hh
  · simp [not_nonempty_iff_eq_empty.mp he]
variable (P:Rows H n k)
def messages (S Z:Finset (Fin n)):Finset (Fin k→H) :=
  univ.filter fun x => x≠0∧(∀ i∈sites Z,P i x=0) ∧
    (∀ i∈S \ Z,P i x≠0∨P (finRotate n i) x≠0)
theorem message_bound (hi:interp P) (hk:k≤n) (S Z:Finset (Fin n)) :
    (messages P S Z).card * Fintype.card H ^ (sites Z).card≤Fintype.card H ^ k:=by
  have ha : ∀ m∈messages P S Z,∀ i∈sites Z,P i m=0 :=
    fun _ hm => (mem_filter.mp hm).2.2.1
  by_cases he:(messages P S Z).Nonempty
  · have hl:(sites Z).card < k:=by
      by_contra! h
      obtain ⟨U,_,hu,hc⟩:=exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le k) h
      obtain ⟨m,hm⟩:=he
      exact (mem_filter.mp hm).2.1 (hi U hc m 0 (fun i h => (ha m hm i (hu h)).trans (map_zero _).symm))
    obtain ⟨V,hv,_,hc⟩:=exists_subsuperset_card_eq (subset_univ (sites Z)) hl.le (by simpa using hk)
    let f:=fun (m:Fin k→H) (i : ↥(V \ sites Z)) => P i m
    have hf:Set.InjOn f ↑(messages P S Z):=by
      intro x hx y hy h
      apply hi V hc
      intro i hV
      by_cases h₀:i∈sites Z
      · exact (ha x hx i h₀).trans (ha y hy i h₀).symm
      · exact congrFun h ⟨i,mem_sdiff.mpr ⟨hV,h₀⟩⟩
    have hh:=card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) hf
    rw [card_univ,Fintype.card_fun,Fintype.card_coe] at hh
    apply (Nat.mul_le_mul_right _ hh).trans
    rw [← pow_add,card_sdiff_add_card_eq_card hv,hc]
  · simp [not_nonempty_iff_eq_empty.mp he]
def choices (S:Finset (Fin n)) (x:Fin k→H):Finset (Tape H n) :=
  Fintype.piFinset fun i => if i∈S then one (P i x) (tail P x i) else univ
theorem choices_bound (S Z:Finset (Fin n)) (x:Fin k→H) (hx:x∈messages P S Z) :
    (choices P S x).card * Fintype.card H ^ (S \ Z).card≤Fintype.card (Tape H n):=by
  have he:(∏ i:Fin n,if i∈S \ Z then Fintype.card H else 1) =
      Fintype.card H ^ (S \ Z).card:=by
    rw [prod_ite_mem,univ_inter,prod_const]
  rw [choices,Fintype.card_piFinset,← he,← prod_mul_distrib,Fintype.card_pi]
  apply prod_le_prod
  intro i _
  by_cases hi:i∈S \ Z
  · obtain ⟨hs,_⟩:=mem_sdiff.mp hi
    have hn:=(mem_filter.mp hx).2.2.2 i hi
    simp only [hi,hs,ite_true]
    exact one_bound (by rw [first]; exact hn)
  · simp only [hi,ite_false,mul_one]
    exact card_le_univ _
def byZeros (S Z:Finset (Fin n)):=(messages P S Z).biUnion (choices P S)
theorem zero_bound (hi:interp P) (hk:k≤n) {m:ℕ} (hm:m^2=Fintype.card H)
    (S Z:Finset (Fin n)) (hz:Z ⊆ S) :
    (byZeros P S Z).card * Fintype.card H ^ (2*S.card) ≤
      (Fintype.card H ^ k * Fintype.card (Tape H n)) * m^(2*S.card-(marks Z).card):=by
  have hh:=sum_bound (messages P S Z) (choices P S)
    (Fintype.card H ^ (S \ Z).card) (Fintype.card (Tape H n)) (choices_bound P S Z)
  have hh':=Nat.mul_le_mul_right (Fintype.card H ^ (sites Z).card) hh
  rw [mul_assoc,← pow_add,mul_right_comm _ (Fintype.card (Tape H n))] at hh'
  have hj:=hh'.trans (Nat.mul_le_mul_right _ (message_bound P hi hk S Z))
  have hY:(marks Z).card≤2*S.card :=
    (card_le_card (included hz)).trans ((card_union_le S (shifts S)).trans_eq
      (by rw [moves,two_mul]))
  have he:Fintype.card H ^ (2*S.card) =
      Fintype.card H ^ ((S \ Z).card + (sites Z).card) * m^(2*S.card-(marks Z).card):=by
    rw [←hm,←pow_mul,←pow_mul,←pow_add]
    congr 1
    have:=markers Z
    have:=card_sdiff_add_card_eq_card hz
    omega
  rw [he,←mul_assoc]
  exact Nat.mul_le_mul_right _ hj
def badAt (S:Finset (Fin n)):=S.powerset.biUnion (byZeros P S)
theorem badAt_count (hi:interp P) (hk:k≤n) {m:ℕ} (hm:m^2=Fintype.card H)
    (S:Finset (Fin n)) (hs:S.card < n) :
    (badAt P S).card * Fintype.card H ^ (2*S.card) ≤
      (Fintype.card H ^ k * Fintype.card (Tape H n)) * (1+m)^(2*S.card):=by
  unfold badAt
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  have h:=sum_le_sum (fun Z hZ => zero_bound P hi hk hm S Z (mem_powerset.mp hZ))
  rw [←mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left _ (weight S hs m))
def bad (t:ℕ):=((univ:Finset (Fin n)).powersetCard t).biUnion (badAt P)
theorem count (hi:interp P) (hk:k≤n) {m:ℕ} (hm:m^2=Fintype.card H)
    {t:ℕ} (ht:t < n) :
    (bad P t).card * Fintype.card H ^ (2*t) ≤
      n.choose t * (Fintype.card H ^ k * (1+m)^(2*t)) * Fintype.card (Tape H n):=by
  unfold bad
  have h:=sum_bound ((univ:Finset (Fin n)).powersetCard t) (badAt P)
    (Fintype.card H ^ (2*t)) ((Fintype.card H ^ k * Fintype.card (Tape H n)) * (1+m)^(2*t))
    (by
      intro S hS
      have h:=(mem_powersetCard.mp hS).2
      rw [←h]
      exact badAt_count P hi hk hm S (h.trans_lt ht))
  rw [card_powersetCard,card_univ,Fintype.card_fin,mul_right_comm _ (Fintype.card (Tape H n)),
    ←mul_assoc (n.choose t)] at h
  exact h
theorem distance {t:ℕ} {w:Tape H n} (hw:w∉bad P t) {x:Fin k→H} (hx:x≠0) :
    (univ.filter fun j => rows P w j x=0).card < t:=by
  by_contra! ht
  obtain ⟨S,_,hs,hc⟩:=exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le t) ht
  let Z:=S.filter fun j => P j x=0∧P (finRotate n j) x=0
  have hz:x∈messages P S Z:=by
    refine mem_filter.mpr ⟨mem_univ _,hx,?_,?_⟩
    · intro i hi
      rcases mem_union.mp hi with h|h
      · exact (mem_filter.mp h).2.1
      obtain ⟨j,hj,rfl⟩:=mem_image.mp h
      exact (mem_filter.mp hj).2.2
    · intro i hi
      have hh:=mem_sdiff.mp hi
      exact not_and_or.mp (fun he => hh.2 (mem_filter.mpr ⟨hh.1,he⟩))
  apply hw
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
  refine mem_biUnion.mpr ⟨Z,mem_powerset.mpr (filter_subset _ _),?_⟩
  refine mem_biUnion.mpr ⟨x,hz,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi:i∈S
  · rw [ite_eq_left hi]
    exact mem_filter.mpr ⟨mem_univ _,(eval P w x i).symm.trans (mem_filter.mp (hs hi)).2⟩
  · rw [ite_eq_right hi]
    exact mem_univ _
theorem setup (Q:Rows H (2^22) 65536) (hi:interp Q) (hq:Fintype.card H=2^32) :
    ∃ B:Finset (Tape H (2^22)),B.card * 2^178≤Fintype.card (Tape H (2^22)) ∧
      ∀ w∉B,∀ x,x≠0→(univ.filter fun j => rows Q w j x=0).card≤84121:=by
  have hm:(65536:ℕ)^2=Fintype.card H:=by rw [hq]; decide
  have hc:=cost (k:=65536) choose_outer markers_outer hm hq (by decide)
  have h:=count Q hi (by decide) hm (by decide:84122 < 2^22)
  refine ⟨bad Q 84122,?_,fun _ hw _ hx => Nat.le_of_lt_succ (distance Q hw hx)⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos:0 < Fintype.card H) (2*84122))
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [mul_right_comm _ (Fintype.card (Tape H (2^22))),mul_comm (Fintype.card (Tape H (2^22)))]
  exact Nat.mul_le_mul_right _ hc
end
end Lvm6.ProjectedCode.Outer
end
