import QuadInnerPhysicalParameters
import QuadTaskLocationScalar
import QuadRepair
import Mathlib.Algebra.Polynomial.SpecificDegree
section SourceQuadECChallenge
namespace Quad.Tasks.Inner.Physical
open Quad.Tasks.OuterSetup.Geometry.EC Binary Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
def muWord:Nat:=0xc00000000000000b
def mu:=word x muWord
def muSquares:List Nat :=
  [
    0x7000000000000004,0xc70000000000000b,0x71c7000000000004,0xc71c71c70000000b,
    0x71c71c71c71c71c3,0x9709709709709705,0xda8613da8613da8c,0x2dbec0d94a342dbd,
    0x7b29b50b7456288a,0xd4a77bc9b2eb46e8,0x2fb2f983d1a422da,0x3a00f37b05d99133,
    0x71bd51464677c4b2,0xd709a57ffb0af4c3,0x3f820699f8ba9043,0x2541852840dacdde,
    0x7daae15991fa3b94,0x816cffef195fecd0,0xc15bca2254504a5d,0x610abcb066e87d7c,
    0xc80f52eaa527a24b,0x32d10313ef6f0aa8,0x233e7f4e00335f37,0x6c777518d153b209,
    0x8a70d7c383af1d9a,0x86a883526b913169,0xd59febc7c577bf77,0x3abcc9155fe56493,
    0x60ffe46662cb5bae,0xc80350450cf49993,0x76905566ea40f0ef,0x929ecb01ffaa8992,
    0x8e3f985f36f64145,0xc2082515cdc0bc4c,0x203d56c028fb0aba,0x6840252faa9f3544,
    0x9e85f15568ba7b0c,0xc85a84e8125faaa1,0x77c5bcff85f35e80,0x86d124a8a123401c,
    0x85da6f1e7db6abca,0xd4fd28b99f424c02,0x2be2106f7a96b19e,0x7ff45d785e009a53,
    0xd15406b1ed2ed0de,0x3f4baee450dae60e,0x6106e7f5ff0f1de4,0x894e018e1c9152a0,
    0xc78af61d11198346,0x70c0c7ea46d90c3e,0xd713214671901fe3,0x7fc65a776d4fe598,
    0xd4516188f9bc879c,0x3ff0ee4a9c0887d1,0x315007475b08e7ad,0x665fab4055d3f596,
    0xccccfd04ffa7f10f,0x22223362556a01a4,0x7d7d78287777987c,0xd57fd57f80807f8b,
    0x2aaa80007fff8003,0x7fffffff80000005,0x800000000000000d,0xc00000000000000b ]
set_option maxHeartbeats 1500000 in
theorem mu_powers:powers muWord muWord muSquares=true:=powers_checked (by decide +kernel)
theorem mu_xor:muSquares.foldr Nat.xor 0=1:=by decide
theorem mu_square:mu=word x 0x800000000000000d ^ 2:=by
  rw [pow_two,← word_mul modulus_zero 64 _ _ (by decide)]
  rfl
theorem mu_inverse:x^2 * mu=1:=by
  have h:word x 4=x^2:=by
    have he:=word_shift x 2
    rw [show word x 2=x by simpa [word_one] using word_shift x 1] at he
    exact he.trans (pow_two x).symm
  rw [← h,mu,← word_mul modulus_zero 64 _ _ (by decide),
    show product 64 4 muWord=1 by decide,word_one]
private theorem trace_relation (s:List Nat) (a b:Nat)
    (h:powers a b s=true) (u:K) (hu:u^2+u=word x a) :
    word x (s.foldr Nat.xor 0)=(u^2)^(2^s.length)+u^2:=by
  induction s generalizing a u with
  | nil => simp [word_zero,twice]
  | cons v s ih =>
    simp only [powers,Bool.and_eq_true,decide_eq_true_eq] at h
    have hv:(u^2)^2 + u^2=word x v:=by
      rw [← square_add,hu,pow_two,← word_mul modulus_zero _ _ _ h.1.1,h.1.2]
    change word x (v ^^^ s.foldr Nat.xor 0)=_
    rw [word_xor,ih v h.2 _ hv,← hv,List.length_cons,pow_succ' (2:Nat),pow_mul]
    rw [show ∀ w y z:K,(w+y)+(z+w)=(w+w)+(z+y) by intros; ring,twice,zero_add]
theorem trace_one (u:K):u^2 + u≠mu:=by
  intro he
  have h:=trace_relation _ _ _ mu_powers u he
  rw [mu_xor,word_one,show muSquares.length=64 by decide,← card,fermat,twice] at h
  exact one_ne_zero h
def quadratic:K[X]:=X^2 + X + C mu
theorem quadratic_degree:quadratic.natDegree=2:=by
  have h:((X:K[X])^2+X).natDegree=2 :=
    (natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow]; decide)).trans
      (natDegree_X_pow _)
  exact (natDegree_add_eq_left_of_natDegree_lt (p:=X^2+X) (q:=C mu)
    (by rw [h,natDegree_C]; decide)).trans h
theorem quadratic_irreducible:Irreducible quadratic:=by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [quadratic_degree]; decide
  intro u h
  rw [IsRoot.def,quadratic,eval_add,eval_C,eval_add,eval_pow,eval_X] at h
  exact trace_one u (add_right_cancel (h.trans (twice mu).symm))
instance:Fact (Irreducible quadratic):=⟨quadratic_irreducible⟩
abbrev F:=AdjoinRoot quadratic
def alpha:F:=AdjoinRoot.root quadratic
def inclusion:K →+* F:=AdjoinRoot.of quadratic
instance:CharP F 2 where
  cast_eq_zero_iff a:=by
    rw [← map_natCast inclusion a,← map_zero inclusion,inclusion.injective.eq_iff]
    exact CharP.cast_eq_zero_iff K 2 a
def towerBasis:=AdjoinRoot.powerBasis quadratic_irreducible.ne_zero
instance:Fintype F :=
  Fintype.ofEquiv (Fin towerBasis.dim→K) towerBasis.basis.equivFun.symm.toEquiv
theorem cardF:Fintype.card F=2^128:=by
  rw [Fintype.card_congr towerBasis.basis.equivFun.toEquiv,Fintype.card_fun,Fintype.card_fin,
    card,towerBasis,AdjoinRoot.powerBasis_dim,quadratic_degree]
  decide
theorem alpha_relation:alpha^2=alpha + inclusion mu:=by
  have h:AdjoinRoot.mk quadratic quadratic=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  change AdjoinRoot.mk quadratic (X^2+X+C mu)=0 at h
  rw [_root_.map_add,_root_.map_add,_root_.map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,add_assoc] at h
  exact add_right_cancel (h.trans (twice _).symm)
end
end Quad.Tasks.Inner.Physical
end SourceQuadECChallenge
section SourceQuadECCodec
namespace Quad.Tasks.Inner.Physical
open RecursionFast Quad.Tasks.OuterSetup.Geometry.EC Binary
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
theorem x_ne:x≠0:=by
  intro he
  have h:=mu_inverse
  rw [he,zero_pow (by decide:2≠0),zero_mul] at h
  exact zero_ne_one h
theorem alpha_outside (c:K):alpha≠inclusion c:=by
  intro hc
  have h:=alpha_relation
  rw [hc,← map_pow,← map_add,inclusion.injective.eq_iff] at h
  exact trace_one c (by rw [h,add_right_comm,twice,zero_add])
def nativeRoot:F:=inclusion x * alpha
theorem native_relation:nativeRoot^2=inclusion x * nativeRoot + 1:=by
  have he:inclusion x ^ 2 * inclusion mu=1:=by
    rw [← map_pow,← map_mul,mu_inverse,map_one]
  rw [nativeRoot,mul_pow,alpha_relation,mul_add,he,pow_two,mul_assoc]
def join (a b:K):F:=inclusion a + alpha * inclusion b
theorem join_injective {a b c d:K} (h:join a b=join c d):a=c∧b=d:=by
  unfold join at h
  have hb:b=d:=by
    by_contra hn
    apply alpha_outside ((c-a)/(b-d))
    rw [map_div₀,map_sub,map_sub,eq_div_iff (sub_ne_zero.mpr (inclusion.injective.ne hn)),
      mul_sub,sub_eq_sub_iff_add_eq_add]
    exact (add_comm _ _).trans h
  rw [hb] at h
  exact ⟨inclusion.injective (add_right_cancel h),hb⟩
def pair:K × K ≃ F:=Equiv.ofBijective (fun p => join p.1 p.2)
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
    fun _ _ h => Prod.ext (join_injective h).1 (join_injective h).2,
    by rw [Fintype.card_prod,card,cardF]; decide⟩)
def limbs:Fin (2^128) ≃ Fin (2^64) × Fin (2^64) :=
  (finCongr (by decide:2^128=2^64*2^64)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))
theorem low (a:Fin (2^128)):(limbs a).1.val=a.val % 2^64:=rfl
theorem high (a:Fin (2^128)):(limbs a).2.val=a.val / 2^64:=rfl
def elem:Fin (2^128) ≃ F:=limbs.trans ((Equiv.prodCongr val val).trans pair)
def nativeElem:Fin (2^128) ≃ F :=
  limbs.trans ((Equiv.prodCongr val (val.trans (Equiv.mulLeft₀ x x_ne))).trans pair)
theorem elem_limbs (a:Fin (2^128)) :
    elem a=inclusion (val (limbs a).1) + alpha * inclusion (val (limbs a).2):=rfl
theorem nativeElem_limbs (a:Fin (2^128)) :
    nativeElem a=inclusion (val (limbs a).1) + nativeRoot * inclusion (val (limbs a).2):=by
  change join (val (limbs a).1) (x * val (limbs a).2)=_
  rw [join,map_mul,nativeRoot,mul_comm (inclusion x) alpha,mul_assoc]
end
end Quad.Tasks.Inner.Physical
end SourceQuadECCodec
namespace Quad.Tasks.Inner.Physical
open Quad.Tasks.OuterSetup.Geometry.EC
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
theorem join_add (a b c d:K):join a b + join c d=join (a+c) (b+d):=by
  simp only [join,map_add,mul_add]
  ac_rfl
theorem join_scale (a b c:K):join a b * inclusion c=join (a*c) (b*c):=by
  simp only [join,map_mul,add_mul,mul_assoc]
theorem join_mul (a b c d:K) :
    join a b * join c d=join (a*c+b*d*mu) ((a+b)*(c+d)+a*c):=by
  have h:(a+b)*(c+d)+a*c=a*d+b*c+b*d:=by
    rw [show (a+b)*(c+d)+a*c=(a*c+a*c)+(a*d+b*c+b*d) by ring,twice,zero_add]
  rw [h]
  simp only [join,map_add,map_mul]
  rw [show ∀ a b c d:F,(a+alpha*b)*(c+alpha*d) =
    a*c + alpha*(a*d+b*c) + alpha^2*(b*d) by intros; ring,alpha_relation]
  ring
theorem conjugate_alpha:alpha^(2^64)=alpha + 1:=by
  have hf (a:K):(inclusion a)^(2^64)=inclusion a:=by
    rw [← map_pow,← card,fermat]
  have h:=congrArg (fun z:F => z^(2^64)) alpha_relation
  rw [power_add,hf,← pow_mul,mul_comm,pow_mul] at h
  let z:=alpha^(2^64) + alpha
  have hz:z^2=z:=by
    unfold z
    rw [square_add,h,alpha_relation,add_add_add_comm,twice,add_zero]
  have hn:z≠0:=by
    intro h₀
    have ht:alpha^(2^64)=alpha:=add_right_cancel (h₀.trans (twice alpha).symm)
    obtain ⟨a,ha⟩:=fixed_preimage inclusion alpha (by rwa [card])
    exact alpha_outside _ ha.symm
  have he:z=1:=mul_left_cancel₀ hn (by rw [← pow_two,hz,mul_one])
  apply add_right_cancel (b:=alpha)
  rw [show alpha^(2^64)+alpha=z by rfl,he,add_right_comm,twice,zero_add]
theorem join_conjugate (a b:K):(join a b)^(2^64)=join (a+b) b:=by
  rw [join,power_add,mul_pow,conjugate_alpha,← map_pow,← map_pow,← card,fermat,fermat,
    join,map_add,add_mul,one_mul]
  ac_rfl
end
end Quad.Tasks.Inner.Physical
namespace Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
local instance tower:Algebra H F:=(inclusion.comp embed).toAlgebra
local instance:Module H F:=tower.toModule
theorem map_ground (a:H):algebraMap H F a=inclusion (embed a):=rfl
def joinBase (a b:H):K:=embed a + x * embed b
theorem x_outside (a:H):x≠embed a :=
  fun he => half_ne (he.symm ▸ (show (embed a)^(2^32)=embed a from a.property))
theorem base_injective {a b c d:H} (h:joinBase a b=joinBase c d):a=c∧b=d:=by
  unfold joinBase at h
  have hb:b=d:=by
    by_contra hn
    apply x_outside ((c-a)/(b-d))
    rw [map_div₀,map_sub,map_sub,eq_div_iff (sub_ne_zero.mpr (embed.injective.ne hn)),
      mul_sub,sub_eq_sub_iff_add_eq_add]
    exact (add_comm _ _).trans h
  rw [hb] at h
  exact ⟨embed.injective (add_right_cancel h),hb⟩
def combine:Outer.Col H 4 →ₗ[H] F where
  toFun v:=join (joinBase (v 0) (v 1)) (joinBase (v 2) (v 3))
  map_add':=by
    intro a b
    rw [join_add]
    simp only [Pi.add_apply,joinBase,map_add,mul_add]
    ac_rfl
  map_smul':=by
    intro a v
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      Algebra.smul_def,map_ground,
      joinBase,map_mul]
    rw [mul_comm (inclusion _),join_scale]
    congr 1 <;> ring
theorem combine_injective:Function.Injective combine:=by
  intro a b h
  obtain ⟨h₁,h₂⟩:=join_injective h
  obtain ⟨h₃,h₄⟩:=base_injective h₁
  obtain ⟨h₅,h₆⟩:=base_injective h₂
  funext i
  fin_cases i
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
def coordinates:Outer.Col H 4 ≃ₗ[H] F :=
  LinearEquiv.ofBijective combine
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨combine_injective,by
      change Fintype.card (Fin 4→H)=Fintype.card F
      rw [Fintype.card_fun,Fintype.card_fin,cardH,cardF]; decide⟩)
def split:F →ₗ[H] Outer.Col H 4:=coordinates.symm.toLinearMap
theorem split_injective:Function.Injective split:=coordinates.symm.injective
theorem split_combine (v:Outer.Col H 4):split (combine v)=v :=
  coordinates.symm_apply_apply v
theorem combine_split (v:F):combine (split v)=v:=coordinates.apply_symm_apply v
end
end Quad.Tasks.Inner.Physical
namespace Quad.Tasks.Inner.Physical.Bit
noncomputable section
def index (d:Nat):Fin (2^d) ≃ (Fin d→Bool) :=
  Equiv.ofBijective (fun i k => i.val.testBit k.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      refine ⟨?_,by simp⟩
      intro i j h
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk:k < d
      · exact congrFun h ⟨k,hk⟩
      · have hb:(2:Nat)^d≤2^k:=Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hb),Nat.testBit_lt_two_pow (j.isLt.trans_le hb)]))
end
end Quad.Tasks.Inner.Physical.Bit
section SourceQuadOuterPhysicalFit
namespace Quad.Eliminate
open Finset
variable {E:Type} [Field E] {k n d:Nat}
def coeffs (e:(Fin k→E) →ₗ[E] E):Fin k→E:=fun i => e (Pi.single i 1)
theorem dot_sum (a v:Vec E k):dot a v = ∑ i,a i * v i:=by
  induction k with
  | zero => simp [dot]
  | succ k ih => rw [dot,Fin.sum_univ_succ,ih]
theorem dot_coeffs (e:(Fin k→E) →ₗ[E] E) (v:Fin k→E) :
    dot (coeffs e) v=e v:=by
  have h : ∑ i,v i • (Pi.single i 1:Fin k→E)=v:=by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [dot_sum,← congrArg e h,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
abbrev Matrix (E:Type) [Field E] (k n:Nat):=(Fin k→E) →ₗ[E] (Fin n→E)
def equations (M:Matrix E k n) (y:Vec E n):List (Row E k) :=
  List.ofFn fun i => ⟨coeffs ((LinearMap.proj i).comp M),y i⟩
theorem solves_iff (M:Matrix E k n) (y:Vec E n) (x:Vec E k) :
    solves (equations M y) x↔M x=y:=by
  constructor
  · intro h
    funext i
    have he:=h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact (dot_coeffs ((LinearMap.proj i).comp M) x).symm.trans he
  · intro h r hr
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr
    exact (dot_coeffs ((LinearMap.proj i).comp M) x).trans (congrFun h i)
variable [DecidableEq E]
def fit (M:Matrix E k n) (y:Vec E n):Option (Vec E k) :=
  solve (equations M y)
theorem fit_unique (M:Matrix E k n) (hM:Function.Injective M)
    (x:Vec E k) (y:Vec E n) (h:M x=y):fit M y=some x:=by
  have hs:=correct (equations M y)
  unfold fit
  cases he:solve (equations M y) with
  | none =>
    rw [he] at hs
    exact (hs x ((solves_iff _ _ _).mpr h)).elim
  | some u =>
    rw [he] at hs
    exact congrArg some (hM (((solves_iff _ _ _).mp hs).trans h.symm))
def square (P:Parity.Plan E k n d):Matrix E k k :=
  LinearMap.pi fun i => (LinearMap.proj (P.row i)).comp P.enc
theorem square_injective (P:Parity.Plan E k n d) :
    Function.Injective (square P) :=
  fun x y h => (P.left x).symm.trans ((congrArg P.inv h).trans (P.left y))
theorem fit_square (P:Parity.Plan E k n d) (y:Vec E n) :
    fit (square P) (fun i => y (P.row i))=some (Parity.unpack P y) :=
  fit_unique _ (square_injective P) _ _ (funext (P.right _))
end Quad.Eliminate
end SourceQuadOuterPhysicalFit
section SourceSuffixCheckBasis
namespace Quad.Eliminate
open Finset
variable {E:Type} [Field E] [DecidableEq E] {n k:Nat}
-- Expose the first index without reducing the whole list of rows.
private def rowIndices : (n:Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (List.finRange n).map Fin.succ
def mark (r:Fin n→Row E (k+1)):Option (Fin n) :=
  (rowIndices n).find? fun i => decide ((r i).a 0≠0)
theorem mark_eq (r:Fin n→Row E (k+1)) :
    mark r=(List.finRange n).find? (fun i => decide ((r i).a 0≠0)):=by
  have h : rowIndices n=List.finRange n:=by
    cases n with
    | zero => rfl
    | succ m => exact List.finRange_succ.symm
  rw [mark,h]
theorem mark_none {r:Fin n→Row E (k+1)} (hm:mark r=none) (i:Fin n) :
    (r i).a 0=0:=by
  rw [mark_eq] at hm
  simpa using List.find?_eq_none.mp hm i (List.mem_finRange i)
theorem mark_some {r:Fin n→Row E (k+1)} {i:Fin n} (hm:mark r=some i) :
    (r i).a 0≠0:=by
  rw [mark_eq] at hm
  have h:=List.find?_some hm
  exact of_decide_eq_true h
def leading (r:Fin n→Row E (k+1)):Row E (k+1) :=
  ((mark r).map r).getD (free E k)
theorem leading_spec (r:Fin n→Row E (k+1)) :
    (leading r).a 0≠0 ∧
    ((∃ i∈(mark r).toFinset,leading r=r i) ∨ ∀ i,(r i).a 0=0):=by
  unfold leading
  cases he:mark r with
  | none =>
    refine ⟨by simp [free],.inr fun i => ?_⟩
    exact mark_none he i
  | some i =>
    exact ⟨mark_some he,.inl ⟨i,by simp,rfl⟩⟩
def pivots:{k:Nat}→(Fin n→Row E k)→Finset (Fin n)
  | 0,_ => ∅
  | _+1,r => (mark r).toFinset∪pivots (fun i => substitute (leading r) (r i))
theorem pivots_size (r:Fin n→Row E k):(pivots r).card≤k:=by
  induction k with
  | zero => simp [pivots]
  | succ k ih =>
    rw [pivots]
    refine (card_union_le _ _).trans ?_
    rw [add_comm]
    exact Nat.add_le_add (ih _) (by cases mark r <;> simp)
theorem pivots_solve (r:Fin n→Row E k) (x:Vec E k)
    (hb : ∀ i,(r i).b=0) (h : ∀ i∈pivots r,holds (r i) x) :
    ∀ i,holds (r i) x:=by
  induction k with
  | zero =>
    intro i
    exact (hb i).symm
  | succ k ih =>
    rw [pivots] at h
    obtain ⟨hn,hp⟩:=leading_spec r
    have hp₀:(leading r).b=0:=by
      unfold leading
      cases mark r <;> simp [free,hb]
    have hv (i):holds (leading r) x∨(r i).a 0=0:=by
      rcases hp with ⟨j,hj,he⟩|hz
      · exact .inl (he.symm ▸ h j (mem_union_left _ hj))
      exact .inr (hz i)
    have hr (i):=residual (leading r) (r i) hn x (hv i)
    intro i
    apply (hr i).mp
    apply ih (fun j => substitute (leading r) (r j)) (tail x) _ _ i
    · intro j
      simp [substitute,hb,hp₀]
    · exact fun j hj => (hr j).mpr (h j (mem_union_right _ hj))
def homogeneous (M:Matrix E k n) (i:Fin n):Row E k :=
  ⟨coeffs ((LinearMap.proj i).comp M),0⟩
def basisSet (M:Matrix E k n):=pivots (homogeneous M)
theorem determines (M:Matrix E k n) (hM:Function.Injective M) :
    Basis.determines M (basisSet M):=by
  intro x hx
  have hd (i):holds (homogeneous M i) x↔M x i=0:=by
    rw [holds,homogeneous,dot_coeffs]; rfl
  apply hM
  rw [map_zero]
  exact funext fun i => (hd i).mp (pivots_solve (homogeneous M) x (fun _ => rfl)
    (fun j hj => (hd j).mpr (hx j hj)) i)
end Quad.Eliminate
namespace Quad.Eliminate
open Finset Quad.Tasks.Inner.Physical
noncomputable section
variable {E:Type} [Field E] [DecidableEq E] [Fintype E] {k n d:Nat}
set_option maxHeartbeats 500000
theorem basis_size (M:Matrix E k n) (hM:Function.Injective M) :
    (basisSet M).card=k:=by
  refine le_antisymm (pivots_size _) ?_
  have hi:Function.Injective (Basis.cut M (basisSet M)):=by
    intro x y h
    apply sub_eq_zero.mp
    apply determines M hM
    intro i hi
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    exact congrFun h ⟨i,hi⟩
  have hc:=Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hc
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hc
def rowMap (M:Matrix E k n) (hM:Function.Injective M) :=
  (basisSet M).orderIsoOfFin (basis_size M hM)
def restricted (M:Matrix E k n) (hM:Function.Injective M):Matrix E k k :=
  LinearMap.pi fun i => (LinearMap.proj ((rowMap M hM i).val)).comp M
theorem bijective (M:Matrix E k n) (hM:Function.Injective M) :
    Function.Bijective (restricted M hM):=by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y h
  apply sub_eq_zero.mp
  apply determines M hM
  intro j hj
  obtain ⟨i,hi⟩:=(rowMap M hM).surjective ⟨j,hj⟩
  rw [map_sub,Pi.sub_apply,sub_eq_zero,← show (rowMap M hM i).val=j from congrArg Subtype.val hi]
  exact congrFun h i
def inverseFn (M:Matrix E k k) (v:Vec E k):Vec E k :=
  (fit M v).getD 0
theorem inverseFn_spec (M:Matrix E k k) (hM:Function.Bijective M) (v:Vec E k) :
    M (inverseFn M v)=v:=by
  obtain ⟨x,hx⟩:=hM.2 v
  rw [inverseFn,fit_unique M hM.1 x v hx,Option.getD_some,hx]
def inverse (M:Matrix E k k) (hM:Function.Bijective M):Matrix E k k where
  toFun:=inverseFn M
  map_add':=by
    intro x y
    apply hM.1
    rw [inverseFn_spec M hM,map_add,inverseFn_spec M hM,inverseFn_spec M hM]
  map_smul':=by
    intro c x
    apply hM.1
    rw [inverseFn_spec M hM,map_smul,inverseFn_spec M hM,RingHom.id_apply]
def slot (S:Finset (Fin n)) (b:Fin d→Bool):Option (Fin n) :=
  let t:=((Bit.index d).symm b).val
  if ht:t < Sᶜ.card then some (Sᶜ.orderEmbOfFin rfl ⟨t,ht⟩) else none
theorem slot_mem (S:Finset (Fin n)) (hd:Sᶜ.card≤2^d) (j:Fin n) (hj:j∉S) :
    ∃ b:Fin d→Bool,slot S b=some j:=by
  obtain ⟨i,hi⟩:=(Sᶜ.orderIsoOfFin rfl).surjective ⟨j,mem_compl.mpr hj⟩
  refine ⟨Bit.index d (Fin.castLE hd i),?_⟩
  simp only [slot,Equiv.symm_apply_apply,Fin.val_castLE,dite_eq_left i.isLt]
  exact congrArg some (congrArg Subtype.val hi)
def plan (M:Matrix E k n) (hM:Function.Injective M) (hd:n-k≤2^d) :
    Parity.Plan E k n d where
  enc:=M
  row i:=(rowMap M hM i).val
  inv:=inverse (restricted M hM) (bijective M hM)
  left x:=(bijective M hM).1
    (inverseFn_spec (restricted M hM) (bijective M hM) (restricted M hM x))
  right y i:=congrFun (inverseFn_spec (restricted M hM) (bijective M hM) y) i
  slot:=slot (basisSet M)
  covers:=by
    intro j
    by_cases hj:j∈basisSet M
    · obtain ⟨i,hi⟩:=(rowMap M hM).surjective ⟨j,hj⟩
      exact .inl ⟨i,congrArg Subtype.val hi⟩
    exact .inr (slot_mem _ (by rw [card_compl,Fintype.card_fin,basis_size M hM]; exact hd) _ hj)
end
end Quad.Eliminate
end SourceSuffixCheckBasis
