import QuadTaskNumbers
import QuadTaskDepth
import QuadPair
import QuadClaim
import Mathlib.Algebra.Polynomial.Eval.SMul
import RecursionFast.Contract
import QuadQuery
import RecursionFast.Library.Words
import QuadTaskLocationScalar
section SourceQuadTaskChallengeScalar
namespace Quad.Tasks.Pay.Challenge
open RecursionFast Pending Draw Descent Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
inductive Kind where
  | fold (j:Stage) (i:Fin (rounds j))
  | batch (j:Stage) (i:Fin (rounds j))
  | firstCarry
  | secondCarry
  | packing
  | front
  | group (g c:Nat) (positive:1≤g) (small:g≤32) (admit:8*c≤7*2^g)
def Kind.bound:Kind→Nat
  | .fold j i => cut j i.val + 2
  | .batch j i => limit j * arity i.val
  | .firstCarry => limit .middle * Stage.first.blocks.sum
  | .secondCarry => limit .last * Stage.middle.blocks.sum
  | .packing => limit .first
  | .front => 5 * limit .first
  | .group _ c _ _ _ => c
def Kind.cutoff:Kind→Nat
  | .fold .first i => Mark.cutoff i
  | .fold .middle i => ![39758107502718,39758202879981,39758298257702,39758298257702] i
  | .fold .last i => ![94926666067491,94927209782537,94927753503810,94928297231313] i
  | .batch .first i => if i.val % 2=0 then 1657324662872341 else 1325859730297873
  | .batch .middle i => if i.val % 2=0 then 1230564792747506 else 984451834198005
  | .batch .last i => if i.val % 2=0 then 672724737324379 else 538179789859503
  | .firstCarry => 182305895221852
  | .secondCarry => 179393263286501
  | .packing => 6629298651489369
  | .front => 2926067554506253
  | .group g _ _ _ _ => 2^(64-g)
def Kind.fs:Kind→Bool
  | .front | .group .. => true
  | _ => false
theorem Kind.budget (k:Kind) :
    k.cutoff < 2^64∧2048 * k.bound * k.cutoff≤1856 * 2^64:=by
  cases k with
  | fold j i | batch j i => cases j <;> simp only [rounds] at i <;> fin_cases i <;> decide +kernel
  | front => exact ⟨by decide,OuterSetup.front_cost⟩
  | group g c hp hs ha =>
    change 2^(64-g) < 2^64∧2048 * c * 2^(64-g)≤1856 * 2^64
    refine ⟨Nat.pow_lt_pow_right (by decide) (by omega),?_⟩
    have h:2048*c≤1856*2^g:=by omega
    apply (Nat.mul_le_mul_right (2^(64-g)) h).trans
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le (by omega:g≤64)]
  | _ => decide +kernel
variable {F:Type}
def fsParts (e:Mark.Bits ≃ F):Digest ≃ (Mark.Limb × Mark.Limb) × F :=
  let lo:=word.trans ((finCongr
    (by decide:2^256=(2^64 * 2^64) * 2^128)).trans finProdFinEquiv.symm)
  lo.trans (Equiv.prodCongr finProdFinEquiv.symm e)
def fsScalar (e:Mark.Bits ≃ F) (d:Digest):=(fsParts e d).2
theorem fs_scalar_bits (e:Mark.Bits ≃ F) (d:Digest) :
    (e.symm (fsScalar e d)).val=(word d).val % 2^128:=by
  change (e.symm (e _)).val=_
  rw [Equiv.symm_apply_apply]
  rfl
def fsLane (d:Digest):=((word d).val / 2^128) % 2^64
theorem fs_lane_bits (e:Mark.Bits ≃ F) (d:Digest) :
    (fsParts e d).1.2.val=fsLane d:=rfl
def Kind.value (k:Kind) (e:Mark.Bits ≃ F) (d:Digest) :=
  if k.fs then fsScalar e d else Mark.scalar e d
def Kind.lane (k:Kind) (d:Digest) :=
  if k.fs then fsLane d else (word d).val % 2^64
variable [DecidableEq F]
def bad (e:Mark.Bits ≃ F) (k:Kind) (S:Finset F) (d:Digest) :=
  decide (k.lane d < k.cutoff∧k.value e d∈S)
theorem bad_card (e:Mark.Bits ≃ F) (k:Kind) (S:Finset F) :
    (∑ d:Digest,bit (bad e k S d))=((2^64 * S.card * k.cutoff:Nat):ℝ≥0):=by
  have:Fintype F:=Fintype.ofEquiv Mark.Bits e
  have hc:=k.budget.1
  by_cases h:k.fs=true
  · let b:Mark.Limb:=⟨k.cutoff,hc⟩
    let A:=((univ:Finset Mark.Limb) ×ˢ Iio b) ×ˢ S
    have he : ∀ d,(if k.lane d < k.cutoff∧k.value e d∈S then (1:ℝ≥0) else 0) =
        if fsParts e d∈A then (1:ℝ≥0) else 0:=by
      intro d
      have hh:(fsParts e d).1.2 < b↔fsLane d < k.cutoff:=Iff.rfl
      simp only [Kind.lane,Kind.value,h,ite_true,A,fsScalar,hh,mem_product,mem_univ,
        true_and,mem_Iio]
    simp only [bad,bit,decide_eq_true_eq,he]
    rw [Equiv.sum_comp (fsParts e) (fun u => if u∈A then (1:ℝ≥0) else 0),
      sum_boole,filter_mem_eq_inter,univ_inter]
    simp only [A,card_product,card_univ,Mark.Limb,Fintype.card_fin,Fin.card_Iio]
    rw [mul_right_comm]
  · have hb:=Mark.ticket_mass e k.cutoff hc S
    simpa only [Mark.ticket,bad,Kind.lane,Kind.value,h,Bool.false_eq_true,ite_false] using hb
theorem bad_mass (e:Mark.Bits ≃ F) (k:Kind) (S:Finset F)
    (hs:S.card≤k.bound) :
    (∑ d:Digest,bit (bad e k S d))≤allowance * Q:=by
  rw [bad_card]
  have h:2048 * S.card * k.cutoff≤1856 * 2^64 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2048 hs)).trans k.budget.2
  have hh:2^64 * S.card * k.cutoff≤1856 * 2^117:=by
    have:=Nat.mul_le_mul_left (2^53) h
    simp only [← mul_assoc] at this
    exact this.trans (by decide +kernel)
  apply (Nat.cast_le.mpr hh).trans
  unfold allowance Q
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num
end
end Quad.Tasks.Pay.Challenge
end SourceQuadTaskChallengeScalar
section SourceQuadTaskInnerSeed
namespace Quad.Tasks.Inner
open MvPolynomial Finset
open scoped NNRat Classical
noncomputable section
variable {K:Type} [Field K] {a k u d:Nat}
structure Parent (K:Type) [Field K] (a k:Nat) extends Window.Parent K a k where
  scale:Fin a→K
  nz : ∀ i,scale i≠0
def Parent.read (P:Parent K a k) (i:Fin a):(Fin k→K) →ₗ[K] K :=
  P.scale i • (Polynomial.leval (P.point i)).comp P.poly
theorem parent_zeros [DecidableEq K] (P:Parent K a k)
    {x:Fin k→K} (hx:x≠0) :
    (univ.filter fun i => P.read i x=0).card≤k - 1:=by
  let S:=univ.filter fun i => P.read i x=0
  suffices h:S.card < k from Nat.le_sub_one_of_lt h
  by_contra! hc
  apply hx
  apply P.inj
  rw [map_zero]
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (f:=fun i : ↥S => P.point i)
  · exact fun _ _ h => Subtype.ext (P.point.injective h)
  · intro i
    have h:P.scale i * Polynomial.eval (P.point i) (P.poly x)=0 :=
      (mem_filter.mp i.property).2
    rw [Polynomial.eval_zero]
    exact (mul_eq_zero.mp h).resolve_left (P.nz i)
  rw [Fintype.card_coe,Polynomial.natDegree_zero,max_eq_left (Nat.zero_le _)]
  exact lt_of_lt_of_le (P.deg x) hc
structure Taps (u d:Nat) where
  powers:Fin 8→Fin u→Nat
  distinct : ∀ i j,powers i=powers j→i=j
  degree : ∀ i,∑ j,powers i j≤d
def middleTaps:Taps 1 8 where
  powers i _:=i.val + 1
  distinct i j h:=Fin.ext (Nat.succ.inj (congrFun h 0))
  degree i:=by simp
def lastTaps:Taps 2 3 where
  powers := ![![1,0],![0,1],![2,0],![1,1],![0,2],![3,0],![2,1],![0,3]]
  distinct:=by decide +kernel
  degree:=by decide +kernel
def Taps.weight (T:Taps u d) (z:Fin u→K) (i:Fin 8) :=
  ∏ j,z j ^ T.powers i j
theorem middle_weight (z:Fin 1→K) (i:Fin 8) :
    middleTaps.weight z i=z 0 ^ (i.val + 1):=by simp [Taps.weight,middleTaps]
theorem last_weight (z:Fin 2→K) :
    lastTaps.weight z =
    ![z 0,z 1,z 0^2,z 0*z 1,z 1^2,z 0^3,z 0^2*z 1,z 1^3]:=by
  funext i
  fin_cases i <;> simp [Taps.weight,lastTaps,Fin.prod_univ_two]
def Taps.exps (T:Taps u d) (i:Fin 8):Fin u →₀ Nat :=
  Finsupp.equivFunOnFinite.symm (T.powers i)
def Taps.poly (T:Taps u d) (v:Fin 8→K) :=
  ∑ i,monomial (T.exps i) (v i)
theorem Taps.eval (T:Taps u d) (v:Fin 8→K) (z:Fin u→K) :
    MvPolynomial.eval z (T.poly v) = ∑ i,T.weight z i * v i:=by
  rw [poly,map_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),mul_comm]
  rfl
theorem Taps.nonzero (T:Taps u d) {v:Fin 8→K} (hv : ∃ i,v i≠0) :
    T.poly v≠0:=by
  obtain ⟨i,hi⟩:=hv
  intro h
  apply hi
  have he:=congrArg (fun p:MvPolynomial (Fin u) K => p.coeff (T.exps i)) h
  simp only [poly,coeff_sum] at he
  rw [sum_eq_single i] at he
  · simpa using he
  · intro j _ hn
    have hne:T.exps j≠T.exps i:=fun e =>
      hn (T.distinct j i (Finsupp.equivFunOnFinite.symm.injective e))
    simp [coeff_monomial,hne]
  simp
theorem Taps.deg (T:Taps u d) (v:Fin 8→K):(T.poly v).totalDegree≤d:=by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  apply (totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact T.degree i
theorem seed_zeros [DecidableEq K] [Fintype K] (T:Taps u d)
    {v:Fin 8→K} (hv : ∃ i,v i≠0) :
    (univ.filter fun z:Fin u→K => ∑ i,T.weight z i * v i=0).card *
      Fintype.card K≤d * Fintype.card (Fin u→K):=by
  have h:=schwartz_zippel_totalDegree (T.nonzero hv) (univ:Finset K)
  rw [Fintype.piFinset_univ,card_univ] at h
  have hq:(0:ℚ≥0) < Fintype.card K:=by exact_mod_cast Fintype.card_pos
  have he:=(div_le_div_iff₀ (pow_pos hq u) hq).mp h
  rw [Fintype.card_fun,Fintype.card_fin]
  apply le_trans _ (Nat.mul_le_mul_right _ (T.deg v))
  simp only [T.eval] at he
  exact_mod_cast he
end
end Quad.Tasks.Inner
end SourceQuadTaskInnerSeed
section SourceQuadTaskInnerCount
namespace Quad.Tasks.Inner
open Finset RecursionFast
noncomputable section
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem choose_cost (z b u t m p:Nat) (hz:0 < z) (ht:t≤b*u)
    (h:(1+z)^b≤2^m * z^b) :
    (b*u).choose t * p^t≤2^(m*u) * (z*p)^t:=by
  have hc:=single_le_sum (s:=range (b*u+1))
    (f:=fun i => (1:Nat)^i * z^(b*u-i) * (Nat.choose (b*u) i:Nat))
    (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le ht))
  have hh:=Nat.pow_le_pow_left h u
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at hh
  have he:Nat.choose (b*u) t * z^(b*u-t)≤2^(m*u) * z^(b*u):=by
    simpa only [one_pow,one_mul,Nat.cast_id,Nat.mul_comm (Nat.choose _ _)]
      using (hc.trans_eq (add_pow (1:Nat) z (b*u)).symm).trans hh
  rw [mul_pow,← mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hz (b*u-t))
  rw [mul_assoc _ (z^t),← pow_add,Nat.add_sub_of_le ht]
  exact he
def cost (n k t p:Nat):Prop :=
  n.choose t * p^t * (2^64)^k * 2^197≤(2^64)^t
set_option exponentiation.threshold 335000 in
theorem middle_cost:cost (2^21) 4096 5172 9:=by
  have hm:388^16384≤2^61 * 387^16384:=by decide +kernel
  have ht:(387*9)^5172≤2^60855:=by decide +kernel
  have hh:=(choose_cost 387 16384 128 5172 61 9 (by decide) (by decide) hm).trans
    (Nat.mul_le_mul_left _ ht)
  rw [show 16384*128=2^21 by decide] at hh
  unfold cost
  refine (Nat.mul_le_mul_right (2^197) (Nat.mul_le_mul_right ((2^64)^4096) hh)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by decide)
set_option exponentiation.threshold 24000 in
theorem last_cost:cost (2^20) 256 339 4:=by
  have hm:2956^2048≤2^1 * 2955^2048:=by decide +kernel
  have ht:(2955*4)^339≤2^4587:=by decide +kernel
  have hh:=(choose_cost 2955 2048 512 339 1 4 (by decide) (by decide) hm).trans
    (Nat.mul_le_mul_left _ ht)
  rw [show 2048*512=2^20 by decide] at hh
  unfold cost
  refine (Nat.mul_le_mul_right (2^197) (Nat.mul_le_mul_right ((2^64)^256) hh)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by decide)
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
  {n k:Nat} {B:Type} [Fintype B] [DecidableEq B]
abbrev Row (B K:Type) [Field K] (k:Nat):=B→(Fin k→K) →ₗ[K] K
def ZeroRate (r:Row B K k) (p:Nat) :=
  ∀ x,x≠0→(univ.filter fun d => r d x=0).card * 2^64≤p * Fintype.card B
def onSites (r:Row B K k) (S:Finset (Fin n)) (x:Fin k→K) :=
  Fintype.piFinset fun i => if i∈S then univ.filter (fun d => r d x=0) else univ
omit [Fintype K] [DecidableEq B] in
theorem onSites_count {p:Nat} {r:Row B K k} (hp:ZeroRate r p)
    (S:Finset (Fin n)) (x:Fin k→K) (hx:x≠0) :
    (onSites r S x).card * (2^64)^S.card≤p^S.card * Fintype.card (Fin n→B):=by
  have he : ∀ a:Nat,(∏ i:Fin n,if i∈S then a else 1)=a^S.card :=
    fun a => by rw [prod_ite_mem,univ_inter,prod_const]
  rw [onSites,Fintype.card_piFinset,← he,← he,Fintype.card_pi,← prod_mul_distrib,
    ← prod_mul_distrib]
  apply prod_le_prod
  intro i _
  by_cases hi:i∈S
  · simp only [hi,ite_true]
    exact hp x hx
  simp [hi]
def exceptions (r:Row B K k) (n t:Nat) :=
  ((univ:Finset (Fin n)).powersetCard t).biUnion fun S =>
    (univ.erase (0:Fin k→K)).biUnion (onSites r S)
theorem rare {p t:Nat} {r:Row B K k} (hq:Fintype.card K=2^64)
    (hp:ZeroRate r p) (hc:cost n k t p) :
    (exceptions r n t).card * 2^197≤Fintype.card (Fin n→B):=by
  have h : ∀ S∈(univ:Finset (Fin n)).powersetCard t,
      ((univ.erase (0:Fin k→K)).biUnion (onSites r S)).card * (2^64)^t ≤
        (2^64)^k * (p^t * Fintype.card (Fin n→B)):=by
    intro S hS
    rw [← (mem_powersetCard.mp hS).2]
    apply (Setup.sum_bound _ _ _ _ (fun x hx =>
      onSites_count hp S x (mem_erase.mp hx).1)).trans
    apply Nat.mul_le_mul_right
    simpa only [Fintype.card_fun,Fintype.card_fin,hq] using card_le_univ (univ.erase (0:Fin k→K))
  have hh:=Setup.sum_bound _ _ _ _ h
  rw [card_powersetCard,card_univ,Fintype.card_fin] at hh
  let T:=Fintype.card (Fin n→B)
  apply Nat.le_of_mul_le_mul_right _ (by positivity:0 < (2^64)^t)
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right _ hh).trans
  calc
    _=n.choose t * p^t * (2^64)^k * 2^197 * T:=by dsimp [T]; ac_rfl
    _≤_:=by rw [mul_comm T]; exact Nat.mul_le_mul_right T hc
theorem distance {t:Nat} {r:Row B K k} {w:Fin n→B}
    (hw:w∉exceptions r n t) {x:Fin k→K} (hx:x≠0) :
    (univ.filter fun i => r (w i) x=0).card < t:=by
  by_contra! ht
  obtain ⟨S,_,hs,hc⟩:=exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le t) ht
  apply hw
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
  refine mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨hx,mem_univ _⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi:i∈S
  · simp only [hi,ite_true]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hs hi)).2⟩
  simp [hi]
end
end Quad.Tasks.Inner
end SourceQuadTaskInnerCount
section SourceQuadTaskInnerSampler
namespace Quad.Tasks.Inner
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
theorem split_count {A Z R B:Type} [Fintype A] [Fintype Z] [Fintype R] [Fintype B]
    [DecidableEq A] [DecidableEq Z] [DecidableEq R] (e:B ≃ A × (Z × R))
    (S:Finset A) (W:A→Finset Z) {q d:Nat} (P:B→Prop) [DecidablePred P]
    (h : ∀ b,P b→(e b).1∈S∨(e b).2.1∈W (e b).1)
    (hz : ∀ a∉S,(W a).card * q≤d * Fintype.card Z) :
    (univ.filter P).card * q * Fintype.card A ≤
      (S.card * q + Fintype.card A * d) * Fintype.card B:=by
  let X:=S ×ˢ (univ:Finset (Z × R))
  let Y:=fun a:A => ({a}:Finset A) ×ˢ (W a ×ˢ (univ:Finset R))
  have hc:(univ.filter P).card≤X.card + ((univ \ S).biUnion Y).card:=by
    refine (card_le_card_of_injOn (t:=X∪((univ \ S).biUnion Y)) e ?_
      e.injective.injOn).trans (card_union_le _ _)
    intro b hb
    have he:=h b (mem_filter.mp hb).2
    by_cases ha:(e b).1∈S
    · exact mem_union.mpr (.inl (mem_product.mpr ⟨ha,mem_univ _⟩))
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨mem_univ _,ha⟩,
      mem_product.mpr ⟨mem_singleton.mpr rfl,
        mem_product.mpr ⟨he.resolve_left ha,mem_univ _⟩⟩⟩))
  have hy:((univ \ S).biUnion Y).card * q ≤
      Fintype.card A * (d * Fintype.card Z * Fintype.card R):=by
    refine (Setup.sum_bound _ _ _ _ ?_).trans (Nat.mul_le_mul_right _ (card_le_univ _))
    intro a ha
    rw [show (Y a).card=(W a).card * Fintype.card R by simp [Y],mul_right_comm]
    exact Nat.mul_le_mul_right _ (hz a (mem_sdiff.mp ha).2)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans ?_
  rw [add_mul,show X.card=S.card * (Fintype.card Z * Fintype.card R) by simp [X]]
  refine (Nat.mul_le_mul_right _ (Nat.add_le_add_left hy _)).trans ?_
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod]
  exact le_of_eq (by ring)
abbrev Addresses (a:Nat):=Fin 8→Fin a
abbrev Block (K:Type) (a u r:Nat):=Addresses a × ((Fin u→K) × Fin r)
variable {K:Type} [Field K] {a k u d r:Nat}
def parse (val:Fin (2^64) ≃ K) (a u r:Nat)
    (h:2^256=(2^64)^u * (r * a^8)):Digest ≃ Block K a u r :=
  let parts:=Pending.word.trans ((finCongr h).trans finProdFinEquiv.symm)
  let seed:=(finFunctionFinEquiv (m:=2^64) (n:=u)).symm.trans
      (Equiv.piCongrRight fun _ => val)
  let addr:=(finProdFinEquiv (m:=r) (n:=a^8)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv.symm)
  (parts.trans (Equiv.prodCongr seed addr)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _))
def middleBlock (val:Fin (2^64) ≃ K):Digest ≃ Block K (2^20) 1 (2^32) :=
  parse val _ _ _ (by decide)
def lastBlock (val:Fin (2^64) ≃ K):Digest ≃ Block K (2^16) 2 1 :=
  parse val _ _ _ (by decide)
variable {B:Type}
def row (P:Parent K a k) (T:Taps u d) (e:B ≃ Block K a u r):Row B K k :=
  fun b => ∑ i,T.weight (e b).2.1 i • P.read ((e b).1 i)
variable [DecidableEq K] [Fintype K] [Fintype B]
def vanishing (P:Parent K a k) (x:Fin k→K):Finset (Addresses a) :=
  Fintype.piFinset fun _ => univ.filter fun i => P.read i x=0
omit [Fintype K] in
theorem vanishing_card (P:Parent K a k) {x:Fin k→K} (hx:x≠0) :
    (vanishing P x).card≤(k - 1)^8:=by
  rw [vanishing,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact Nat.pow_le_pow_left (parent_zeros P hx) _
theorem zero_count (P:Parent K a k) (T:Taps u d) (e:B ≃ Block K a u r)
    {x:Fin k→K} (hx:x≠0) :
    (univ.filter fun b => row P T e b x=0).card * Fintype.card K * a^8 ≤
      ((k-1)^8 * Fintype.card K + a^8 * d) * Fintype.card B:=by
  let W:=fun t:Addresses a => univ.filter fun z:Fin u→K =>
      ∑ i,T.weight z i * P.read (t i) x=0
  have hc:=split_count e (vanishing P x) W (d:=d) (q:=Fintype.card K)
      (fun b => row P T e b x=0) (by
        intro b hb
        right
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        simpa only [row,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using hb)
      (by
        intro t ht
        apply seed_zeros T (v:=fun i => P.read (t i) x)
        by_contra! hn
        exact ht (Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,hn i⟩))
  rw [show Fintype.card (Addresses a)=a^8 by
    unfold Addresses
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (vanishing_card P hx)) _))
theorem zero_rate (P:Parent K a k) (T:Taps u d) (e:B ≃ Block K a u r)
    (hq:Fintype.card K=2^64) (ha:0 < a) (hk:(k-1)^8 * 2^64≤a^8) :
    ZeroRate (row P T e) (1+d):=by
  intro x hx
  have hc:=zero_count P T e hx
  rw [hq] at hc
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ha 8)
  apply hc.trans
  apply (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _)).trans
  exact le_of_eq (by ring)
def middleRow (P:Parent K (2^20) 4096) (val:Fin (2^64) ≃ K) :=
  row P middleTaps (middleBlock val)
def lastRow (P:Parent K (2^16) 256) (val:Fin (2^64) ≃ K) :=
  row P lastTaps (lastBlock val)
omit [Field K] [DecidableEq K] in
theorem card_field (val:Fin (2^64) ≃ K):Fintype.card K=2^64 :=
  (Fintype.card_congr val.symm).trans (Fintype.card_fin _)
theorem middle_rate (P:Parent K (2^20) 4096) (val:Fin (2^64) ≃ K) :
    ZeroRate (middleRow P val) 9 :=
  zero_rate P middleTaps (middleBlock val) (card_field val) (by decide) (by decide)
theorem last_rate (P:Parent K (2^16) 256) (val:Fin (2^64) ≃ K) :
    ZeroRate (lastRow P val) 4 :=
  zero_rate P lastTaps (lastBlock val) (card_field val) (by decide) (by decide)
end
end Quad.Tasks.Inner
end SourceQuadTaskInnerSampler
section SourceQuadTaskInnerLayer
namespace Quad.Tasks.Inner
open Finset RecursionFast Quad.Draw
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
def request (tag i:Nat):ByteArray:=⟨(enc64 tag ++ enc64 i ++ [0x43]).toArray⟩
def keys (s:Stage) (tag:Nat):Fin s.rows ↪ ByteArray where
  toFun i:=request tag i
  inj':=by
    intro i j he
    have h:=List.toArray_inj (congrArg ByteArray.data he)
    have hs:s.rows≤2^64:=by cases s <;> decide
    exact Fin.ext (enc64_inj (lt_of_lt_of_le i.isLt hs) (lt_of_lt_of_le j.isLt hs)
      (List.append_cancel_left (List.append_cancel_right h)))
structure Parameters (K:Type) [Field K] where
  val:Fin (2^64) ≃ K
  middle:Parent K (2^20) 4096
  last:Parent K (2^16) 256
variable {K:Type} [Field K] {k n:Nat}
def layer (s:Stage) (tag:Nat) (r:Row Digest K k):Layer s where
  Key:=Fin s.rows
  keys:=inferInstance
  address:=keys s tag
  Message:=Fin 32→Fin k→K
  Symbol:=Fin 32→K
  enc w x i j:=r (w i) (x j)
def innerLayer (s:Stage) (P:Parameters K):s ≠ .first→Layer s :=
  match s with
  | .first => fun h => False.elim (h rfl)
  | .middle => fun _ => layer .middle 0x7273700010001408 (middleRow P.middle P.val)
  | .last => fun _ => layer .last 0x7273700001001008 (lastRow P.last P.val)
variable [Fintype K] [DecidableEq K]
def hits (r:Row Digest K k) (w:Fin n→Digest) (y:Fin n→K)
    (C:Finset (Fin k→K)) (i:Fin n):=C.filter fun x => r (w i) x=y i
def excess (r:Row Digest K k) (w:Fin n→Digest) (y:Fin n→K)
    (C:Finset (Fin k→K)) := ∑ i,((hits r w y C i).card - 1)
def ScalarEstimate (r:Row Digest K k) (n m U units:Nat):Prop :=
  ∃ E:Finset (Fin n→Digest),E.card * 2^197≤units * Fintype.card (Fin n→Digest) ∧
    ∀ w∉E,∀ (y:Fin n→K) (C:Finset (Fin k→K)),C.card=m→excess r w y C≤U
omit [Fintype K] in
theorem count_hits (r:Row Digest K k) (w:Fin n→Digest) (y:Fin n→K)
    (C:Finset (Fin k→K)) :
    ∑ x∈C,(univ.filter fun i => r (w i) x=y i).card≤n + excess r w y C:=by
  simp only [card_filter]
  rw [sum_comm]
  have he:n = ∑ _:Fin n,(1:Nat):=by simp
  conv_rhs => lhs; rw [he]
  rw [excess,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← card_filter]
  unfold hits
  omega
theorem pair {s:Stage} {tag:Nat} {r:Row Digest K k} {w:Fin s.rows→Digest}
    (hw:w∉exceptions r s.rows (zeroCap s + 1)) :
    ∀ x x':(layer s tag r).Message,x≠x' →
      agreements (layer s tag r) w x ((layer s tag r).enc w x')≤zeroCap s:=by
  intro x x' hn
  change (Fin 32→Fin k→K) at x x'
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hn
  refine le_trans ?_ (Nat.le_of_lt_succ (distance hw (sub_ne_zero.mpr hj)))
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun (mem_filter.mp hi).2 j)
theorem lists {s:Stage} {tag U:Nat} {r:Row Digest K k} {w:Fin s.rows→Digest}
    (hm:(limit s + 1) * (limit s + 1) < Fintype.card K)
    (hu:s.rows + U < (limit s + 1) * agree s)
    (hw : ∀ (y:Fin s.rows→K) (C:Finset (Fin k→K)),
      C.card=limit s + 1→excess r w y C≤U) :
    ∀ y:Fin s.rows→(layer s tag r).Symbol,∀ f:Fin (limit s + 1)→(layer s tag r).Message,
      Function.Injective f → ¬ ∀ i,agree s≤agreements (layer s tag r) w (f i) y:=by
  intro y f hf ha
  change Fin (limit s + 1)→Fin 32→Fin k→K at f
  change Fin s.rows→Fin 32→K at y
  obtain ⟨z,hz⟩:=Mixing.preserve hm f hf
  let C:=univ.image (fun i => Mixing.mix (f i) z)
  let Y:=fun i => ∑ j,z j * y i j
  have hc:C.card=limit s + 1:=by
    unfold C
    rw [card_image_of_injective _ hz,card_univ,Fintype.card_fin]
  have hlow : ∀ x∈C,agree s≤(univ.filter fun i => r (w i) x=Y i).card:=by
    intro x hx
    obtain ⟨a,_,rfl⟩:=mem_image.mp hx
    refine (ha a).trans (card_le_card ?_)
    intro i hi
    have he:(fun j => r (w i) (f a j))=y i:=(mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change r (w i) (∑ j,z j • f a j)=_
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul]
    exact congrArg (z j * ·) (congrFun he j)
  have hh:=(sum_le_sum hlow).trans ((count_hits r w Y C).trans
    (Nat.add_le_add_left (hw Y C hc) _))
  rw [sum_const,smul_eq_mul,hc] at hh
  exact hu.not_ge hh
private theorem via_equiv {s:Stage} (c:Layer s) {α:Type} [Fintype α]
    (e:Tape c ≃ α) (D:Finset α)
    (h:D.card * 2^160≤Fintype.card α) (hD : ∀ w,¬ good c w→e w∈D):Bound c:=by
  unfold Bound
  rw [Fintype.card_congr e]
  refine (Nat.mul_le_mul_right _ (card_le_card_of_injOn e ?_ e.injective.injOn)).trans h
  intro w hw
  exact hD w (mem_filter.mp hw).2
theorem failure {s:Stage} {tag p U units:Nat} {r:Row Digest K k}
    (hq:Fintype.card K=2^64)
    (hm:(limit s + 1) * (limit s + 1) < 2^64)
    (hu:s.rows + U < (limit s + 1) * agree s) (hn:units + 1≤2^37)
    (hp:ZeroRate r p) (hc:cost s.rows k (zeroCap s + 1) p)
    (he:ScalarEstimate r s.rows (limit s + 1) U units) :
    Bound (layer s tag r):=by
  obtain ⟨E,hE,he⟩:=he
  let D:=exceptions r s.rows (zeroCap s + 1)
  let B:=univ.filter fun w:Fin s.rows→Digest => ¬good (layer s tag r) w
  have hB:B ⊆ E∪D:=by
    intro w hw
    by_contra hh
    obtain ⟨h₁,h₂⟩:=not_or.mp (mt mem_union.mpr hh)
    exact (mem_filter.mp hw).2 ⟨lists (hq.symm ▸ hm) hu (he w h₁),pair h₂⟩
  have h:=Nat.mul_le_mul_right (2^197) ((card_le_card hB).trans (card_union_le _ _))
  rw [add_mul] at h
  have h':=h.trans (Nat.add_le_add hE (rare hq hp hc))
  rw [← Nat.succ_mul] at h'
  have h'':=h'.trans (Nat.mul_le_mul_right _ hn)
  have hd:B.card * 2^160≤Fintype.card (Fin s.rows→Digest):=by
    apply Nat.le_of_mul_le_mul_left _ (by positivity:0 < 2^37)
    rw [mul_left_comm,← pow_add]
    exact h''
  exact via_equiv (layer s tag r) (Equiv.refl (Fin s.rows→Digest)) B hd
    (fun _ hw => mem_filter.mpr ⟨mem_univ _,hw⟩)
end
end Quad.Tasks.Inner
end SourceQuadTaskInnerLayer
section SourceQuadTaskInner
namespace Quad.Tasks.Inner
open RecursionFast Quad.Draw
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
private theorem digit (x a r:Nat) (i:Fin 8) :
    ((x % (r * a^8) % (a^8)) / a^i.val % a)=x / a^i.val % a:=by
  rw [Nat.mod_mul_left_mod,show a^8=a^(8-i.val) * a^i.val by
    rw [← pow_add,Nat.sub_add_cancel i.isLt.le],Nat.mod_mul_left_div_self]
  exact Nat.mod_mod_of_dvd _ (by
    simpa only [pow_one] using (Nat.pow_dvd_pow a (by omega:1≤8-i.val)))
section
variable {K:Type} (val:Fin (2^64) ≃ K) (b:Digest)
theorem middle_addr (i:Fin 8) :
    ((middleBlock val b).1 i).val=(Pending.word b).val / 2^(20*i.val) % 2^20:=by
  rw [pow_mul]
  exact digit _ (2^20) (2^32) i
theorem last_addr (i:Fin 8) :
    ((lastBlock val b).1 i).val=(Pending.word b).val / 2^(16*i.val) % 2^16:=by
  rw [pow_mul]
  exact digit _ (2^16) 1 i
theorem middle_seed :
    (middleBlock val b).2.1 0 =
      val ⟨(Pending.word b).val / 2^192 % 2^64,Nat.mod_lt _ (by decide)⟩:=by
  change val ⟨(Pending.word b).val / ((2^32)*(2^20)^8) / (2^64)^0 % (2^64),_⟩=_
  apply congrArg val
  apply Fin.ext
  change (Pending.word b).val / ((2^32)*(2^20)^8) / (2^64)^0 % (2^64)=_
  rw [Nat.div_div_eq_div_mul,show (2^32)*(2^20)^8 * (2^64)^0=2^192 by decide]
theorem last_seed (i:Fin 2) :
    (lastBlock val b).2.1 i =
      val ⟨(Pending.word b).val / 2^(128+64*i.val) % 2^64,Nat.mod_lt _ (by decide)⟩:=by
  change val ⟨(Pending.word b).val / (1*(2^16)^8) / (2^64)^i.val % (2^64),_⟩=_
  apply congrArg val
  apply Fin.ext
  change (Pending.word b).val / (1*(2^16)^8) / (2^64)^i.val % (2^64) =
    (Pending.word b).val / 2^(128+64*i.val) % 2^64
  rw [Nat.div_div_eq_div_mul,pow_add,pow_mul,show (1:Nat)*(2^16)^8=2^128 by decide]
end
variable {K:Type} [Field K] [DecidableEq K] [Fintype K]
theorem middle_distance (P:Parameters K) :
    ∃ E:Finset (Fin (2^21)→Digest),
      E.card * 2^197≤Fintype.card (Fin (2^21)→Digest) ∧
      ∀ w∉E,∀ x x',x≠x' →
        agreements (innerLayer .middle P (by decide)) w x
          ((innerLayer .middle P (by decide)).enc w x')≤5171 :=
  ⟨_,rare (card_field P.val) (middle_rate P.middle P.val) middle_cost,
   fun _ hw => pair (s := .middle) (tag:=0x7273700010001408) hw⟩
theorem last_distance (P:Parameters K) :
    ∃ E:Finset (Fin (2^20)→Digest),
      E.card * 2^197≤Fintype.card (Fin (2^20)→Digest) ∧
      ∀ w∉E,∀ x x',x≠x' →
        agreements (innerLayer .last P (by decide)) w x
          ((innerLayer .last P (by decide)).enc w x')≤338 :=
  ⟨_,rare (card_field P.val) (last_rate P.last P.val) last_cost,
   fun _ hw => pair (s := .last) (tag:=0x7273700001001008) hw⟩
def MiddleEstimate (P:Parameters K):Prop :=
  ScalarEstimate (middleRow P.middle P.val) (2^21) 3368 41366763 101084
def LastEstimate (P:Parameters K):Prop :=
  ScalarEstimate (lastRow P.last P.val) (2^20) 6160 5431661 94462
theorem bound_of_excess (P:Parameters K) (h₁:MiddleEstimate P) (h₂:LastEstimate P) :
    ∀ (s:Stage) (hs:s ≠ .first),Bound (innerLayer s P hs):=by
  intro s hs
  cases s with
  | first => exact False.elim (hs rfl)
  | middle =>
    exact failure (s := .middle) (tag:=0x7273700010001408) (U:=41366763) (units:=101084)
      (card_field P.val) (by decide) (by decide) (by decide)
      (middle_rate P.middle P.val) middle_cost h₁
  | last =>
    exact failure (s := .last) (tag:=0x7273700001001008) (U:=5431661) (units:=94462)
      (card_field P.val) (by decide) (by decide) (by decide)
      (last_rate P.last P.val) last_cost h₂
end
end Quad.Tasks.Inner
end SourceQuadTaskInner
section SourceQuadTaskMarkHistory
namespace Quad.Tasks.Mark
open RecursionFast Pending Draw
open scoped Classical
noncomputable section
def label (j kind:Nat):=0x7072730000000000 + j * 256 + kind
def payloadSize (j:Nat):=if j % 2=0 then 160 else 128
def probesBefore (j:Nat):List (Nat × Nat) :=
  if j % 2=0 then [(label j 1,0)] else []
def before (i:Nat):List (Nat × Nat) :=
  [(label 0 6,16)] ++ ((List.range i).flatMap fun j =>
    probesBefore j ++ [(label j 2,payloadSize j),(label j 3,0)]) ++ probesBefore i
structure Slot where
  payload:ByteArray
  seed:Digest
  nonce:Fin (2^32)
def Slot.key (t:Slot):=Nonce.requestKey t.seed t.nonce.val
def Slot.header (t:Slot) (claim:ByteArray) (prev:Digest) (tag:Nat) :=
  Nonce.prefixInput claim ⟨prev.toArray⟩ tag t.payload
structure Old extends Slot where
  tag:Nat
  answer:Digest
def Old.shape (s:Old):=(s.tag,s.payload.size)
def prior (claim:ByteArray) (prev:Digest):List Old→Log
  | [] => []
  | t :: ts => (t.header claim prev t.tag,t.seed) :: (t.key,t.answer) ::
      prior claim t.answer ts
def previous (prev:Digest):List Old→Digest
  | [] => prev
  | t :: ts => previous t.answer ts
structure History where
  index:Fin 5
  front:ByteArray
  last:Digest
  binding:Digest
  claim:ByteArray
  old:List Old
  current:Slot
namespace History
def header (h:History) :=
  h.current.header h.claim (previous h.binding h.old) (label h.index.val 2)
def chain (h:History):Log :=
  (Front.bindInput h.last h.front,h.binding) ::
    (prior h.claim h.binding h.old ++ [(h.header,h.current.seed)])
structure Eligible (h:History) (P:Log) (q:ByteArray):Prop where
  logical:h.front.size=6032
  width:h.claim.size=16
  schedule:h.old.map Old.shape=before h.index.val
  size:h.current.payload.size=payloadSize h.index.val
  physical:h.chain.Sublist P
  address:q=h.current.key
  fresh:q∉P.map Prod.fst
theorem prefix_mem {P:Log} {q:ByteArray} {h:History} (he:h.Eligible P q) :
    (h.header,h.current.seed)∈P∧(Front.bindInput h.last h.front,h.binding)∈P :=
  ⟨he.physical.subset (by simp [chain]),he.physical.subset (by simp [chain])⟩
theorem earlier (claim:ByteArray) (prev:Digest) (ts:List Old) (s:Old)
    (hs:s∈ts):(s.key,s.answer)∈prior claim prev ts:=by
  induction ts generalizing prev with
  | nil => simp at hs
  | cons t ts ih =>
    rcases List.mem_cons.mp hs with rfl|hm
    · simp [prior]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih _ hm))
def recorded (h:History) (j:Nat) :=
  h.old.find? (fun t => decide (t.tag=label j 2))
variable {F:Type} [Zero F]
def challenge (e:Bits ≃ F) (h:History) (j:Nat) :=
  ((h.recorded j).map fun t => scalar e t.answer).getD 0
theorem challenge_before (e:Bits ≃ F) {P:Log} {q:ByteArray} {h:History}
    (he:h.Eligible P q) (j:Nat) (hj:j < h.index.val) :
    ∃ t:Old,h.recorded j=some t∧t.tag=label j 2∧(t.key,t.answer)∈P ∧
      h.challenge e j=scalar e t.answer:=by
  have hmem:(label j 2,payloadSize j)∈h.old.map Old.shape:=by
    rw [he.schedule,before]
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,by simp⟩
  obtain ⟨t,ht,hshape⟩:=List.mem_map.mp hmem
  have htag:t.tag=label j 2:=congrArg Prod.fst hshape
  cases hrec:h.recorded j with
  | none =>
    have hnot:=List.find?_eq_none.mp hrec t ht
    simp [htag] at hnot
  | some s =>
    have hs:=List.find?_some hrec
    refine ⟨s,rfl,of_decide_eq_true hs,?_,by simp [challenge,hrec]⟩
    apply he.physical.subset
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (earlier _ _ _ _ (List.mem_of_find?_eq_some hrec)))
end History
def parse (P:Log) (q:ByteArray):Option History :=
  if he : ∃! h,History.Eligible h P q then some he.exists.choose else none
theorem parsed {P:Log} {q:ByteArray} {h:History} (he:parse P q=some h) :
    h.Eligible P q:=by
  rw [parse] at he
  split at he
  · rename_i ha
    exact (Option.some.inj he) ▸ ha.exists.choose_spec
  contradiction
theorem parse_of_unique {P:Log} {q:ByteArray} {h:History}
    (he:h.Eligible P q) (hu : ∀ t:History,t.Eligible P q→t=h) :
    parse P q=some h:=by
  have ha : ∃! t,History.Eligible t P q:=⟨h,he,hu⟩
  rw [parse,dite_eq_left ha,hu _ ha.exists.choose_spec]
theorem scan_mem (m:Marks.Mark) (P init tail:Log) (q:ByteArray) (d:Digest)
    (hm:m (init ++ P) q d=true) :
    q∈Marks.scan m init (P ++ (q,d)::tail):=by
  induction P generalizing init with
  | nil =>
    simp only [List.append_nil] at hm
    simp [Marks.scan,hm]
  | cons z zs ih =>
    obtain ⟨k,a⟩:=z
    rw [List.cons_append,Marks.scan]
    exact List.mem_append_right _ (ih (init ++ [(k,a)]) (by simpa using hm))
theorem scanned {m:Marks.Mark} {L P:Log} {q:ByteArray} {d:Digest}
    (hf:firstAt L P q d) (hm:m P q d=true):q∈Marks.scan m [] L:=by
  obtain ⟨⟨tail,rfl⟩,_⟩:=hf
  exact scan_mem m P [] tail q d hm
end
end Quad.Tasks.Mark
end SourceQuadTaskMarkHistory
