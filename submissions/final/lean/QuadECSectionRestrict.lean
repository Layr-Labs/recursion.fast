import QuadECNormalize

-- QuadECWords.lean
section
section SourceQuadECBundle
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {k:Nat} {E:Type} [Field E] {Q:OuterEnd.Domain E}
theorem scaled_det {R:Type} [CommRing R] (A:Fin k→Fin k→R) (c:R) :
    det (fun i l => c * A i l)=c^k * det A:=by
  simp only [det,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_sum]
def messages (Q:OuterEnd.Domain E) (d:Tuple E k):=fun i => Q.poly (d i)
def units (Q:OuterEnd.Domain E) (s:Fin 65536) (t:Fin 65536) :=
  C ((Q.poly (Pi.single s 1)).coeff t.val)
theorem poly_units {n:Nat} (p:(Fin n→E) →ₗ[E] E[X]) (x:Fin n→E) (t:Nat) :
    C ((p x).coeff t) = ∑ s,C (x s) * C ((p (Pi.single s 1)).coeff t):=by
  have he:x = ∑ s,x s • (Pi.single s (1:E):Fin n→E):=by
    funext l
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he,map_sum,finsetSum_coeff,_root_.map_sum]
  exact sum_congr rfl fun s _ => by
    rw [map_smul,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,_root_.map_mul]
theorem head_linear (Q:OuterEnd.Domain E) (d:Tuple E k) :
    headRows (messages Q d)=fun i t => ∑ s,C (d i s) * units Q s t :=
  funext fun i => funext fun t => poly_units Q.poly (d i) t.val
namespace Orbit
variable (O:Orbit Q)
theorem augmented_eq (d:Tuple E k) :
    O.augmented d=bordered (headRows (messages Q d)) (lowerRows k (O.blockPoly k)):=by
  let e:=Equiv.sumArrowEquivProdArrow (Fin k) (Fin (65536-k)) (Fin 65536)
  have he (f:Index k→Fin 65536):Sum.elim (e f).1 (e f).2=f:=by
    funext i; cases i <;> rfl
  symm
  apply sum_bij (fun f _ => e f)
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,by rw [he]; exact (inj_mem _).mp hf⟩
  · intro f _ g _ hh
    exact e.injective hh
  · intro p hp
    obtain ⟨f,rfl⟩:=e.surjective p
    exact ⟨f,(inj_mem _).mpr (by rw [← he f]; exact (mem_filter.mp hp).2),rfl⟩
  · intro f _
    rw [Fintype.prod_sum_type,minorTerm,_root_.map_prod]
    rfl
def functional (k:Nat) (j:Row) (n:Nat):Coordinates E k →ₗ[E] E :=
  sectionMap (Fin k) (units Q) (lowerRows k (O.blockPoly k)) (O.midpoint k j) n
theorem functional_eq [CharP E 2] (d:Tuple E k) (j:Row) (n:Nat) :
    O.functional k j n (plucker (alternating E k) d) =
      taylor (O.augmented d) (O.midpoint k j) n:=by
  rw [augmented_eq,head_linear]
  exact linear_taylor d _ _ _ _
def denom (hk:k≤38) (j:Row):=ref (sites Q hk j) (O.blockPoly k)
def inv (hk:k≤38) (j:Row):=C (((O.denom hk j).eval (O.midpoint k j))⁻¹)
def factor (hk:k≤38) (j:Row):=(O.inv hk j)^k * (O.denom hk j)^(k-1)
def matrix (hk:k≤38) (d:Tuple E k) (j:Row) (l i:Fin k) :=
  O.inv hk j * replace (headRows (messages Q d)) (headRows (lag (sites Q hk j)))
    (lowerRows k (O.blockPoly k)) i l
variable [Fintype E] [CharP E 2]
theorem factor_unit (hk:k≤38) (j:Row) :
    taylor (O.factor hk j) (O.midpoint k j) 0≠0:=by
  have hn:(O.denom hk j).eval (O.midpoint k j)≠0:=O.sampled_unit hk j
  rw [constant_jet,factor,eval_mul,eval_pow,eval_pow,inv,eval_C]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hn)) (pow_ne_zero _ hn)
theorem matrix_det (hk:k≤38) (hp:0 < k) (d:Tuple E k) (j:Row) :
    det (O.matrix hk d j)=O.augmented d * O.factor hk j:=by
  have hn:O.denom hk j≠0:=fun he =>
    O.sampled_unit hk j (by change (O.denom hk j).eval _=0; rw [he,eval_zero])
  unfold matrix
  rw [scaled_det,det_transpose _ rfl,
    replace_det _ _ _ (index_card hk) (by rwa [Fintype.card_fin]) hn,
    augmented_eq,factor,denom,ref,Fintype.card_fin]
  ac_rfl
theorem matrix_constant (hk:k≤38) (d:Tuple E k) (j:Row) :
    jets (O.matrix hk d j) (O.midpoint k j) 0=columns Q hk d j:=by
  obtain ⟨u,hu,hg⟩:=O.sampled_factor hk j
  funext l i
  rw [jets,constant_jet,matrix,eval_mul,inv,eval_C,
    eval_replacement hk _ (sites_injective Q hk j) _ _ hu hg (messages Q d) (fun i => Q.deg (d i)),
    ← mul_assoc,denom,inv_mul_cancel₀ (O.sampled_unit hk j),one_mul]
  rfl
end Orbit
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECBundle
section SourceQuadECSeries
namespace Quad.Tasks.OuterSetup.Geometry.EC.Orbit
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {k:Nat} {E:Type} [Field E] [Fintype E] [CharP E 2]
variable {Q:OuterEnd.Domain E} (O:Orbit Q)
def series (hk:k≤38) (hp:0 < k):Series Q hk where
  D:=alternating E k
  columnsAt:=fun d j => jets (O.matrix hk d j) (O.midpoint k j)
  constant:=O.matrix_constant hk
  v:=fun j => taylor (O.factor hk j) (O.midpoint k j)
  unit:=O.factor_unit hk
  coeff:=O.functional k
  expansion:=by
    intro d j m
    rw [coefficient_det,O.matrix_det hk hp,taylor_mul]
    exact sum_congr rfl fun i _ => congrArg (· * _) (O.functional_eq d j i).symm
theorem series_represents (hk:k≤38) (hp:0 < k):O.represents (O.series hk hp) :=
  fun d j n => O.functional_eq d j n
theorem series_zero {L G:Type} [Field L] [Fintype L] [CharP L 2]
    [AddCommGroup G] [Fintype G] {e:E →+* L} (U:Lift O e G) (hG:2^57≤Fintype.card G)
    (hk:k≤38) (hp:0 < k):(O.series hk hp).zeroBound :=
  U.zero_bound hG hp _ (O.series_represents hk hp)
end
end Quad.Tasks.OuterSetup.Geometry.EC.Orbit
end SourceQuadECSeries
section SourceQuadECOrder
namespace Quad.Tasks.OuterSetup.Geometry.EC
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {G:Type} [AddCommGroup G]
theorem even_nsmul (P:G) (hp:2 • P=0) (hn:P≠0)
    (m:Nat) (hm:m • P=0):m % 2=0:=by
  have h:=congrArg (fun t:Nat => t • P) (Nat.mod_add_div m 2)
  rw [add_nsmul,mul_nsmul,hp,smul_zero,add_zero,hm] at h
  by_contra hh
  rw [show m%2=1 by lia,one_smul] at h
  exact hn h
theorem order_pow (n:Nat) (P:G) (hp:(2^(n+1):Nat) • P=0)
    (hn:(2^n:Nat) • P≠0) (m:Nat) (hm:m • P=0):(2^(n+1):Nat)∣m:=by
  induction n generalizing P m with
  | zero =>
    rw [pow_one] at hp ⊢
    rw [pow_zero,one_smul] at hn
    exact Nat.dvd_of_mod_eq_zero (even_nsmul P hp hn m hm)
  | succ n ih =>
    have he:m % 2=0:=by
      apply even_nsmul _ _ hn
      · rw [← mul_nsmul,mul_comm,mul_nsmul,hm,smul_zero]
      · rwa [← mul_nsmul,← pow_succ]
    have hh:m=2*(m/2):=by lia
    have h₁:(2^(n+1):Nat) • (2 • P)=0:=by
      rwa [← mul_nsmul,mul_comm,← pow_succ]
    have h₂:(2^n:Nat) • (2 • P)≠0:=by
      rwa [← mul_nsmul,mul_comm,← pow_succ]
    have h₃:(m/2) • (2 • P)=0:=by rwa [← mul_nsmul,← hh]
    obtain ⟨c,hc⟩:=ih _ h₁ h₂ _ h₃
    exact ⟨c,by rw [hh,hc,pow_succ _ (n+1),mul_comm _ 2,mul_assoc]⟩
structure FullOrder (P:G):Prop where
  full:(4294967296:Nat) • P=0
  half:(2147483648:Nat) • P≠0
namespace FullOrder
variable {P:G} (h:FullOrder P)
include h
theorem reduce (a:Nat):(a%4294967296) • P=a • P:=by
  have he:=congrArg (fun t:Nat => t • P) (Nat.mod_add_div a 4294967296)
  rwa [add_nsmul,mul_nsmul,h.full,smul_zero,add_zero] at he
theorem modulus (a:Nat) (ha:a • P=0):a % 4294967296=0 :=
  Nat.mod_eq_zero_of_dvd (order_pow 31 P h.full h.half a ha)
theorem nonzero (a:Nat) (ha:a % 4294967296≠0) :
    (a%4294967296) • P≠0:=by
  rw [h.reduce]
  exact fun he => ha (h.modulus a he)
theorem eq (a b:Nat) (he:a • P=b • P):a%4294967296=b%4294967296:=by
  rcases le_total a b with hab|hab
  · have h₁:(b-a) • P=0:=by rw [sub_nsmul _ hab,he,add_neg_cancel]
    have:=h.modulus _ h₁
    lia
  · have h₁:(a-b) • P=0:=by rw [sub_nsmul _ hab,he,add_neg_cancel]
    have:=h.modulus _ h₁
    lia
theorem separated (i:Nat) (hi:i < 140000) (j:Nat) (hj:j < 140000)
    (he:i • ((1024:Nat) • P)=j • ((1024:Nat) • P)):i=j:=by
  rw [← mul_nsmul,← mul_nsmul] at he
  have:=h.eq _ _ he
  lia
end FullOrder
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECOrder
section SourceQuadECCyclic
namespace Quad.Tasks.OuterSetup.Geometry.EC
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E G:Type} [Field E] [CharP E 2] [AddCommGroup G]
variable {β:E} {Q:OuterEnd.Domain E} {P:G}
namespace Curve
variable (D:Curve G β) (h:FullOrder P) (hs : ∀ j,Q.point j=D.x (site j • P))
def orbit (h:FullOrder P) (hs : ∀ j,Q.point j=D.x (site j • P)):Orbit Q where
  β:=β
  x:=fun n => D.x (n • P)
  y:=fun n => D.y (n • P)
  sample:=hs
  curve:=fun a ha => D.curve _ (h.nonzero a ha)
  equal:=by
    intro a b ha hb he
    have he':=D.equal _ _ (h.nonzero a ha) (h.nonzero b hb) he
    rw [h.reduce,h.reduce] at he'
    rcases he' with hx|hx
    · exact Or.inl (h.eq a b hx)
    · exact Or.inr (h.modulus _ (by rw [add_nsmul,hx,neg_add_cancel]))
  add:=by
    intro a b hba ha hb he
    have h₁:=h.nonzero a ha
    have h₂:=h.nonzero b hb
    dsimp only at *
    rw [h.reduce] at h₁ h₂
    rw [h.reduce,h.reduce] at he
    have hn:=D.neg _ h₂
    have hl:=D.add _ _ h₁ (neg_ne_zero.mpr h₂) (by rwa [hn.1])
    rw [hn.1,hn.2] at hl
    simp only [h.reduce,add_nsmul,sub_nsmul _ hba.le]
    exact ⟨D.add _ _ h₁ h₂ he,hl⟩
def halfStep:Orbit.Lift (D.orbit h hs) (RingHom.id E) G where
  D:=D
  T:=(1024:Nat) • P
  separated:=h.separated
  agrees:=by
    intro n _ _
    change D.x (n • ((1024:Nat) • P))=D.x ((1024*n%4294967296) • P)
    rw [h.reduce,mul_nsmul]
theorem zero_bound [Fintype E] [Fintype G] (hG:2^57≤Fintype.card G)
    {k:Nat} (hk:k≤38) (hp:0 < k):((D.orbit h hs).series hk hp).zeroBound :=
  (D.orbit h hs).series_zero (D.halfStep h hs) hG hk hp
end Curve
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECCyclic
section SourceQuadECFrobenius
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E:Type} [Field E] [Fintype E]
theorem fermat (x:E):x ^ Fintype.card E=x:=by
  have hc:0 < Fintype.card E:=Fintype.card_pos
  by_cases hx:x=0
  · rw [hx,zero_pow hc.ne']
  let S:=univ.erase (0:E)
  have hm : ∀ a:E,a∈S↔a≠0:=fun _ => by simp [S]
  have he : ∏ a∈S,x*a = ∏ a∈S,a:=by
    apply prod_bij (fun a _ => x*a)
    · exact fun a ha => (hm _).mpr (mul_ne_zero hx ((hm _).mp ha))
    · exact fun _ _ _ _ he => mul_left_cancel₀ hx he
    · intro a ha
      exact ⟨a/x,(hm _).mpr (div_ne_zero ((hm _).mp ha) hx),mul_div_cancel₀ _ hx⟩
    · exact fun _ _ => rfl
  have hn:(∏ a∈S,a)≠0:=prod_ne_zero_iff.mpr (fun a ha => (hm _).mp ha)
  rw [prod_mul_distrib,prod_const] at he
  have hp:x ^ S.card=1:=mul_right_cancel₀ hn (he.trans (one_mul _).symm)
  have hS:S.card + 1=Fintype.card E:=(card_erase_add_one (mem_univ (0:E))).trans card_univ
  rw [← hS,pow_succ,hp,one_mul]
variable [CharP E 2]
omit [Fintype E] in
theorem square_add (a b:E):(a+b)^2=a^2 + b^2:=by
  rw [add_sq,twice_zero,zero_mul,zero_mul,add_zero]
omit [Fintype E] in
theorem power_add (n:Nat) (a b:E):(a+b)^(2^n)=a^(2^n) + b^(2^n):=by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_mul,ih,square_add,pow_mul,pow_mul]
omit [Fintype E] in
theorem artin_schreier (n:Nat) (a:E) : ∃ b:E,b^2+b=a^(2^n)+a:=by
  induction n with
  | zero => exact ⟨0,by simp [twice]⟩
  | succ n ih =>
    obtain ⟨b,hb⟩:=ih
    refine ⟨b+a^(2^n),?_⟩
    rw [square_add,add_add_add_comm,hb,pow_succ (2:Nat),pow_mul,
      show ∀ x y z:E,(x+y)+(z+x)=(x+x)+(z+y) by intros; ring,twice,zero_add]
variable {n:Nat}
theorem trace_one (hn:1 < 2^n) (hE:Fintype.card E=2^n * 2^n) :
    ∃ r:E,r^(2^n) + r=1:=by
  have he : ∃ x:E,x^(2^n)≠x:=by
    by_contra! hh
    apply X_pow_sub_X_ne_zero (R:=E) hn
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
    · intro i
      rw [eval_sub,eval_pow,eval_X,id,hh,sub_self]
    · rw [natDegree_X_pow_sub_X hn,hE]
      simpa using Nat.mul_lt_mul_of_pos_left hn (by lia:0 < 2^n)
  obtain ⟨x,hx⟩:=he
  have hz:x^(2^n)+x≠0:=fun he => hx (add_right_cancel (he.trans (twice _).symm))
  have hp:(x^(2^n)+x)^(2^n)=x^(2^n)+x:=by
    rw [power_add,← pow_mul,← hE,fermat,add_comm]
  exact ⟨x / (x^(2^n)+x),by rw [div_pow,hp,← add_div,div_self hz]⟩
abbrev fixed (E:Type) [Field E] (n:Nat):={a:E // a^(2^n)=a}
omit [Fintype E] in
theorem solve_fixed (r:E) (hr:r^(2^n)+r=1) (a:E) (ha:a^(2^n)=a) :
    ∃ z:E,z^2+z=a:=by
  obtain ⟨z,hz⟩:=artin_schreier n (r*a)
  rw [mul_pow,ha,← add_mul,hr,one_mul] at hz
  exact ⟨z,hz⟩
theorem fixed_card (hE:Fintype.card E=2^n * 2^n) (r:E) (hr:r^(2^n)+r=1) :
    2^n≤Fintype.card (fixed E n):=by
  let u (x:E):=x^(2^n)+x
  have hu (x:E):(u x)^(2^n)=u x:=by
    dsimp [u]
    rw [power_add,← pow_mul,← hE,fermat,add_comm]
  have hv (x:E):(x+r*u x)^(2^n)=x+r*u x:=by
    rw [power_add,mul_pow,hu]
    have hh:=congrArg (· * u x) hr
    rw [add_mul,one_mul] at hh
    have ht:r^(2^n)*u x=u x + r*u x:=by
      exact (show r^(2^n)*u x=(r^(2^n)*u x + r*u x) + r*u x by
        rw [add_assoc,twice,add_zero]).trans (congrArg (· + r*u x) hh)
    rw [ht,← add_assoc,show x^(2^n)+u x=x by dsimp [u]; rw [← add_assoc,twice,zero_add]]
  let f:E→fixed E n × fixed E n:=fun x => (⟨u x,hu x⟩,⟨x+r*u x,hv x⟩)
  have hi:Function.Injective f:=by
    intro x y he
    have hu':u x=u y:=congrArg (fun p => p.1.val) he
    have hv':x+r*u x=y+r*u y:=congrArg (fun p => p.2.val) he
    rw [hu'] at hv'
    exact add_right_cancel hv'
  have hc:=Fintype.card_le_of_injective f hi
  rw [hE,Fintype.card_prod] at hc
  exact Nat.mul_self_le_mul_self_iff.mp hc
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECFrobenius
section SourceQuadECCard
namespace Quad.Tasks.OuterSetup.Geometry.EC
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E G:Type} [Field E] [CharP E 2] [AddCommGroup G]
variable {β:E} {n:Nat}
omit [CharP E 2] in
theorem fixed_beta {H:Type} [Field H] [Fintype H] (hH:Fintype.card H=2^32)
    (e:H →+* E) (b:H) (hn:32∣n):(e b)^(2^n)=e b:=by
  obtain ⟨t,rfl⟩:=hn
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,pow_add,pow_mul,ih,← hH,← map_pow,fermat]
theorem curve_lift (r:E) (hr:r^(2^n)+r=1) (hb:β^(2^n)=β)
    (x:E) (hx:x^(2^n)=x) (hn:x≠0) : ∃ y,onCurve β x y:=by
  have h:((x^3+β)/x^2)^(2^n)=(x^3+β)/x^2:=by
    rw [div_pow,power_add,← pow_mul,mul_comm,pow_mul,hx,hb,← pow_mul,mul_comm,pow_mul,hx]
  obtain ⟨z,hz⟩:=solve_fixed r hr _ h
  refine ⟨x*z,?_⟩
  unfold onCurve
  rw [mul_pow,← mul_assoc,← pow_two,← mul_add,hz,mul_div_cancel₀ _ (pow_ne_zero _ hn)]
namespace Curve
variable (D:Curve G β)
def complete:Prop := ∀ x y,onCurve β x y → ∃ a,a≠0∧D.x a=x∧D.y a=y
theorem card_lower [Fintype E] [Fintype G] (hc:D.complete)
    (hn:57≤n) (hE:Fintype.card E=2^n * 2^n) (hb:β^(2^n)=β) :
    2^57≤Fintype.card G:=by
  have hn':2^57≤(2:Nat)^n:=Nat.pow_le_pow_right (by decide) hn
  obtain ⟨r,hr⟩:=trace_one (by lia:1 < 2^n) hE
  let read (a:G):=if a=0 then 0 else D.x a
  have ht (x:fixed E n) : ∃ a,read a=x.val:=by
    by_cases hx:x.val=0
    · exact ⟨0,by simp [read,hx]⟩
    obtain ⟨y,hy⟩:=curve_lift r hr hb _ x.property hx
    obtain ⟨a,ha,he,_⟩:=hc _ _ hy
    exact ⟨a,by simp [read,ha,he]⟩
  choose f hf using ht
  exact (hn'.trans (fixed_card hE r hr)).trans (Fintype.card_le_of_injective f
    (fun x y he => Subtype.ext (by rw [← hf x,he,hf y])))
theorem zero_bound_of_complete [Fintype E] [Fintype G] {Q:OuterEnd.Domain E} {P:G}
    (h:FullOrder P) (hs : ∀ j,Q.point j=D.x (site j • P)) (hc:D.complete)
    (hn:57≤n) (hE:Fintype.card E=2^n * 2^n) (hb:β^(2^n)=β)
    {k:Nat} (hk:k≤38) (hp:0 < k):((D.orbit h hs).series hk hp).zeroBound :=
  D.zero_bound h hs (D.card_lower hc hn hE hb) hk hp
end Curve
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECCard
section SourceQuadECWords
namespace Quad.Tasks.OuterSetup.Geometry.EC.Binary
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E:Type} [Field E]
def word (x:E):Nat→E :=
  Nat.binaryRec (motive:=fun _ => E) 0 (fun b _ t => (if b then 1 else 0) + x*t)
theorem word_bit (x:E) (b:Bool) (n:Nat) :
    word x (Nat.bit b n)=(if b then 1 else 0) + x*word x n:=by
  unfold word
  rw [Nat.binaryRec_eq _ _ (Or.inl (by simp))]
theorem word_zero (x:E):word x 0=0:=Nat.binaryRec_zero _ _
theorem word_one (x:E):word x 1=1:=by
  simpa [Nat.bit_true,word_zero] using word_bit x true 0
theorem word_shift (x:E) (n:Nat):word x (2*n)=x * word x n:=by
  simpa [Nat.bit_false] using word_bit x false n
theorem word_step (x:E) (n:Nat) :
    word x n=(if n.testBit 0 then (1:E) else 0) + x*word x (n >>> 1):=by
  simpa only [Nat.bit_testBit_zero_shiftRight_one] using word_bit x (n.testBit 0) (n >>> 1)
variable [CharP E 2]
theorem word_xor (x:E) (a b:Nat):word x (a ^^^ b)=word x a + word x b:=by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases h:a=0
    · rw [h,Nat.zero_xor,word_zero,zero_add]
    have hs:(a ^^^ b) >>> 1=(a >>> 1) ^^^ (b >>> 1):=by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_shiftRight,Nat.testBit_xor]
    have hx:a >>> 1 < a:=by rw [Nat.shiftRight_eq_div_pow,pow_one]; lia
    rw [word_step x (a ^^^ b),word_step x a,word_step x b,hs,ih _ hx,
      Nat.testBit_xor,mul_add,add_add_add_comm _ (x*word x (a >>> 1)) _ (x*word x (b >>> 1))]
    cases a.testBit 0 <;> cases b.testBit 0 <;> simp [twice]
def modulus:Nat:=0x1000000000000001b
def step (a:Nat):=2*a ^^^ (if a < 0x8000000000000000 then 0 else modulus)
def product:Nat→Nat→Nat→Nat
  | 0,_,_ => 0
  | n+1,a,b => (if b.testBit 0 then a else 0) ^^^ product n (step a) (b >>> 1)
private def directProduct (n a b:Nat):Nat :=
  Nat.rec (motive:=fun _ => Nat → Nat → Nat)
    (fun _ _ => 0)
    (fun _ prev a b =>
      Nat.xor (Nat.mul (Nat.mod b 2) a)
        (prev (Nat.xor (Nat.mul 2 a) (cond (Nat.ble 0x8000000000000000 a) modulus 0))
          (Nat.shiftRight b 1))) n a b
private theorem product_direct (n a b:Nat) : product n a b = directProduct n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [product, ih, step]
    have bit : (if b.testBit 0 then a else 0) = Nat.mul (Nat.mod b 2) a := by
      change (if b.testBit 0 then a else 0) = b % 2 * a
      rcases Nat.mod_two_eq_zero_or_one b with h|h <;> simp [Nat.testBit_zero,h]
    have cut : (if a < 0x8000000000000000 then 0 else modulus) =
        cond (Nat.ble 0x8000000000000000 a) modulus 0 := by
      have ht:Nat.ble 0x8000000000000000 a = decide (¬ a < 0x8000000000000000) := by
        apply Bool.eq_iff_iff.mpr
        rw [Nat.ble_eq, decide_eq_true_eq, Nat.not_lt]
      by_cases ha:a < 0x8000000000000000 <;> simp [ht,ha]
    rw [bit,cut]
    rfl

theorem word_modulus (x:E):word x modulus=x^64 + x^4 + x^3 + x + 1:=by
  have he:modulus=2^64 ^^^ 2^4 ^^^ 2^3 ^^^ 2 ^^^ 1:=by decide
  have hp (n:Nat):word x (2^n)=x^n:=by
    induction n with
    | zero => rw [pow_zero,pow_zero,word_one]
    | succ n ih => rw [pow_succ',word_shift,ih,pow_succ']
  rw [he,word_xor,word_xor,word_xor,word_xor,hp,hp,hp,word_one,
    show word x 2=x by simpa using hp 1]
theorem word_step_mul {x:E} (hx:word x modulus=0) (a:Nat) :
    word x (step a)=x * word x a:=by
  rw [step,word_xor,word_shift]
  split <;> simp [word_zero,hx]
theorem word_mul {x:E} (hx:word x modulus=0) (n a b:Nat) (hb:b < 2^n) :
    word x (product n a b)=word x a * word x b:=by
  induction n generalizing a b with
  | zero =>
    rw [show b=0 by rw [pow_zero] at hb; lia,product,word_zero,mul_zero]
  | succ n ih =>
    have h:b >>> 1 < 2^n:=by
      rw [Nat.shiftRight_eq_div_pow,pow_one,Nat.div_lt_iff_lt_mul (by decide)]
      rwa [pow_succ] at hb
    rw [product,word_xor,ih _ _ h,word_step_mul hx,word_step x b,mul_add,
      mul_assoc,mul_left_comm x]
    cases b.testBit 0 <;> simp [word_zero]
end
end Quad.Tasks.OuterSetup.Geometry.EC.Binary
end SourceQuadECWords
end

-- QuadECSectionRestrict.lean
section
section SourceQuadECDoubling
namespace Quad.Tasks.OuterSetup.Geometry.EC
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E G:Type} [Field E] [CharP E 2] [AddCommGroup G] {β:E}
theorem tangent_eq {x y:E} (h:onCurve β x y) (hx:x≠0) :
    let l:=(x^2+y)/x
    x^2 * (l^2 + l)=x^4 + β:=by
  let l:=(x^2+y)/x
  have hl:x*l=x^2+y:=mul_div_cancel₀ _ hx
  change x^2*(l^2+l)=_
  rw [show x^2*(l^2+l)=(x*l)^2 + x*(x*l) by ring,hl,square_add]
  unfold onCurve at h
  rw [show (x^2)^2 + y^2 + x*(x^2+y)=x^4 + (y^2+x*y) + x^3 by ring,h,
    show x^4 + (x^3+β) + x^3=x^4 + β + (x^3+x^3) by ring,twice,add_zero]
namespace Curve
def tangent (D:Curve G β):Prop :=
  ∀ a,a≠0→D.x a≠0→D.x a ^ 2 * D.x (a+a)=D.x a ^ 4 + β
omit [CharP E 2] in
theorem double_zero (D:Curve G β) (P:G) (hp:P≠0) (hx:D.x P=0) :
    P+P=0:=by
  obtain ⟨h,g⟩:=D.neg P hp
  rw [hx,add_zero] at g
  exact add_eq_zero_iff_eq_neg.mpr (D.inj _ _ (neg_ne_zero.mpr hp) hp h g).symm
end Curve
namespace Binary
def pointX:Nat:=0x1900b9493c6ad44c
def pointY:Nat:=0xb7f337f2cee54221
def beta:Nat:=0xb796ef58ba7fca5c
def link (a i b:Nat):Bool :=
  let s:=product 64 a a
  decide (a < 2^64∧i < 2^64∧b < 2^64∧s < 2^64 ∧
    product 64 a i=1∧product 64 s b=product 64 s s ^^^ beta)
def chain (a:Nat):List (Nat × Nat)→Bool
  | [] => a == 0
  | (i,b)::t => link a i b && chain b t
variable {x:E} (hx:word x modulus=0)
include hx
theorem sound (a i b:Nat) (h:link a i b=true) :
    word x a≠0∧word x a ^ 2 * word x b=word x a ^ 4 + word x beta:=by
  simp only [link,decide_eq_true_eq] at h
  obtain ⟨ha,hi,hb,hs,hu,he⟩:=h
  constructor
  · intro hh
    have ht:=congrArg (word x) hu
    rw [word_mul hx _ _ _ hi,hh,zero_mul,word_one] at ht
    exact zero_ne_one ht
  · have ht:=congrArg (word x) he
    rw [word_mul hx _ _ _ hb,word_xor,word_mul hx _ _ _ hs,word_mul hx _ _ _ ha] at ht
    rw [pow_two,ht]
    ring
theorem chain_sound (D:Curve G (word x beta)) (ht:D.tangent)
    (s:List (Nat × Nat)) (a:Nat) (hc:chain a s=true)
    (P:G) (hp:P≠0) (ha:D.x P=word x a) :
    (2^s.length:Nat) • P≠0∧D.x ((2^s.length:Nat) • P)=0:=by
  induction s generalizing a P with
  | nil =>
    simp only [chain,beq_iff_eq] at hc
    simp [hp,ha,hc,word_zero]
  | cons t s ih =>
    obtain ⟨i,b⟩:=t
    rw [chain,Bool.and_eq_true] at hc
    obtain ⟨hn,he⟩:=sound hx _ _ _ hc.1
    rw [← ha] at hn he
    have hg:D.x (P+P)=word x b :=
      mul_left_cancel₀ (pow_ne_zero _ hn) ((ht P hp hn).trans he.symm)
    have hw:P+P≠0:=fun hz => hn (D.torsion P hp hz)
    rw [List.length_cons,pow_succ',mul_nsmul,two_smul]
    exact ih b hc.2 _ hw hg
end Binary
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECDoubling
section SourceQuadECPublic
namespace Quad.Tasks.OuterSetup.Geometry.EC.Binary
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
def doubles:List (Nat × Nat) :=
  [
    (0x4ae13983b9d0e85f,0x194b08c70d8181a4),
    (0xb73c237cee935e10,0x1e6f9b6eaf1c6baa),
    (0xa5f039b5e4695476,0xa3a5a550cffb1490),
    (0xfe8f6e280b78fae9,0xb057389fee85c760),
    (0x44909fa02b585f85,0x4ba149de7a21c90),
    (0x5b0c4fa8c948521f,0x5c8769e375e1e387),
    (0xe2b2c242d957dd92,0x1cdca973a881750e),
    (0xa141774b4c679018,0x12061f2f0f06e9f6),
    (0xfdcd8241368c3220,0xea89f8c2bc132cc),
    (0x195f992a4116d036,0xf50e99487036fac2),
    (0xbaa834c447456d35,0xfad753e46043102c),
    (0xafac3fef4d822ae4,0xfc9a90a927e76337),
    (0xb1abc563e12d826d,0x5f139e872574353c),
    (0x467c5cc4d0a275d5,0x593a6288debcbe31),
    (0x9e12f8f802a1380,0x1d997109be01c53e),
    (0xf7c33db9a91ca489,0xffd89ebe37e67440),
    (0x11cff46a2f54d332,0xe431ab83136581dd),
    (0xb12d30af2c8426b7,0xb93b704bcaf80342),
    (0xb694401522e5abcc,0xa14515bcba4a5a0d),
    (0x42dfaea6e84d125b,0x590b7c3242a4c734),
    (0xe4c7095921d6ef58,0xeefac8eac9c75288),
    (0x56dc264b71eced4b,0xbd453861714a28b9),
    (0x4fc612702a48f6cd,0x4d0a350ef40502bf),
    (0xe1e9115f11243850,0xfd461892e19de92),
    (0xb4535ddf037bf462,0xb79eb9db36e653b7),
    (0xef8ade6524505cff,0xbcb6b4a9ec340791),
    (0x5151eb98a5d01c1d,0xe2fd9b11082a69bc),
    (0xbdf6348c94f47465,0x421bb1ce0c92d0a0),
    (0x45fc0d2c142998e,0x4c3a77aee4e03a9d),
    (0xe2427bbe8d670f38,0xb05d1af10c1210c4),
    (0x45a275bafeadeb3b,0x0)]
private theorem chain_direct (a:Nat) (L:List (Nat × Nat)) :
    chain a L = List.rec (motive:=fun _ => Nat → Bool) (fun a => a == 0)
      (fun p _ prev a => link a p.1 p.2 && prev p.2) L a := by
  induction L generalizing a with
  | nil => rfl
  | cons p L ih =>
    cases p
    rw [chain, ih]
set_option maxHeartbeats 3000000 in
theorem chain_valid:chain pointX doubles=true:=by
  simp only [chain_direct,link,product_direct]
  decide +kernel
variable {E G:Type} [Field E] [CharP E 2] [AddCommGroup G]
variable {x:E} (hx:word x modulus=0)
include hx
theorem nonsingular:word x beta≠0:=by
  have he:product 64 beta 0x5cb3559c5fd02535=1:=by decide
  have ht:=congrArg (word x) he
  rw [word_mul hx _ _ _ (by decide),word_one] at ht
  exact fun hb => zero_ne_one (by rw [hb,zero_mul] at ht; exact ht)
theorem on_public_curve:onCurve (word x beta) (word x pointX) (word x pointY):=by
  have he:product 64 pointY pointY ^^^ product 64 pointX pointY =
      product 64 (product 64 pointX pointX) pointX ^^^ beta:=by decide
  have ht:=congrArg (word x) he
  rw [word_xor,word_xor,word_mul hx _ _ _ (by decide),word_mul hx _ _ _ (by decide),
    word_mul hx _ _ _ (by decide),word_mul hx _ _ _ (by decide)] at ht
  unfold onCurve
  rw [pow_succ _ 2,pow_two,pow_two]
  exact ht
theorem full_order (D:Curve G (word x beta)) (ht:D.tangent)
    (P:G) (hp:P≠0) (ha:D.x P=word x pointX):FullOrder P:=by
  obtain ⟨hn,he⟩:=chain_sound hx D ht _ _ chain_valid P hp ha
  have hh:=D.double_zero _ hn he
  rw [← add_nsmul] at hh
  exact ⟨hh,hn⟩
theorem exists_public (D:Curve G (word x beta)) (ht:D.tangent) (hc:D.complete) :
    ∃ P:G,FullOrder P∧D.x P=word x pointX∧D.y P=word x pointY:=by
  obtain ⟨P,hp,ha,hb⟩:=hc _ _ (on_public_curve hx)
  exact ⟨P,full_order hx D ht P hp ha,ha,hb⟩
end
end Quad.Tasks.OuterSetup.Geometry.EC.Binary
end SourceQuadECPublic
section SourceQuadECFixed
namespace Quad.Tasks.OuterSetup.Geometry.EC.Binary
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
def powers (a b:Nat):List Nat→Bool
  | [] => a == b
  | t::l => decide (a < 2^64∧product 64 a a=t) && powers t b l
private theorem powers_direct (a b:Nat) (L:List Nat) :
    powers a b L = List.rec (motive:=fun _ => Nat → Bool) (fun a => a == b)
      (fun t _ prev a => decide (a < 2^64 ∧ directProduct 64 a a=t) && prev t) L a := by
  induction L generalizing a with
  | nil => rfl
  | cons t L ih => rw [powers, product_direct, ih]
-- Discharge an entire table by checking successive squarings.
theorem powers_checked {a b:Nat} {L:List Nat}
    (h:List.rec (motive:=fun _ => Nat → Bool) (fun a => Nat.beq a b)
      (fun t _ prev a => Nat.ble a 18446744073709551615 &&
        Nat.beq (directProduct 64 a a) t && prev t) L a=true) :
    powers a b L=true := by
  induction L generalizing a with
  | nil =>
    change Nat.beq a b = true at h
    rw [powers, Nat.beq_eq.mp h,beq_self_eq_true]
  | cons t L ih =>
    change (Nat.ble a 18446744073709551615 && Nat.beq (directProduct 64 a a) t && _) = true at h
    rw [Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    rw [powers,Bool.and_eq_true,decide_eq_true_eq,product_direct]
    exact ⟨⟨Nat.lt_succ_of_le h.1.1,h.1.2⟩,ih h.2⟩
def basisPowers:List Nat :=
  [ 0x4,0x10,0x100,0x10000,
    0x100000000,0x1b,0x145,0x11011,
    0x101000101,0x100000001001a,0x1a00000144,0x10dbc,
    0x100514550,0x11011011111b,0x10001011a1a015e,0x15f0144001a114f,
    0x1aad43011ba1e5,0x11cefef6be466,0x5455145e48670f13,0xbaf1bebe1ae4ad02,
    0xb0ef530df44bb042,0xe2170b43ee771735,0x48380fd207a3b527,0xb6d535c542116f62,
    0xa6df6baa62f965f5,0xb9df3947cea0ffe7,0xe1882807248fe588,0x180d86953ed141c6,
    0x1894566cd1db8abf,0x4cc78bf4ea999e25,0xe333308087e402ba,0x5c62236777028505,
    0xb964dc682c67ddcd,0xb58ac9a23d208acb,0xb3fcc2ab3699fc73,0xb2644136253abfe8,
    0xb37cd8f5f54e22c6,0xe267d02369c356e5,0x82c8dc57a143827,0x13846a66c22c75be,
    0x4b75c5e1cfbc9888,0xe6e383fc30ec5c40,0x18db4821d1201031,0x4cc669b6b7c0691a,
    0xf26221ddce9cb783,0x57399d3c29092c2f,0xae86719cd83b743e,0xfa5ac498d20dd97e,
    0x50a9adfa20f7c8d5,0xaf06ffc8fb2c50a6,0xfe42058b1100328e,0x11cb06c04a986a2,
    0xb5837f7159f74,0x551507a7ec9563d7,0xfefb5bba15c4fcc9,0x10a51a6f8e1e1ac,
    0x555b52acff1ce98c,0xfffface6ff2beb3b,0x55550444ff3218d8,0xffffafaf00f1e0eb,
    0x5500ff01ff03,0x55550000fffe0005,0xffffffff0000000a,0x2 ]
set_option maxHeartbeats 1500000 in
theorem basis_powers:powers 2 2 basisPowers=true:=powers_checked (by decide +kernel)
def pointXPowers:List Nat :=
  [ 0x188b1442e0caa68b,0x49c696f35ea5f029,0xa78835cb8fdb032d,0xed94978576a972bc,
    0xe799ef7cfc584ba,0x574891cc9c0b4383,0xeb96b683cb19376e,0x4af4db9bb3cfd462,
    0xf3ae56e23ca1c9a8,0x221ef1cfa9a586d,0x55282d580a470821,0xaaef7ad56b2aa9da,
    0xbeee1f4285ea3bb5,0xf00a4f581943f527,0x64116a8e217a994,0x55d9b10e5e9bebd0,
    0xbbf82c98e35e5607,0xe5b510947a62dd8f,0x8e9a2af4a579aa4,0x16830bc8ed2eef17,
    0x4e8bc42352e577d5,0xa61e92a164a53d7d,0xb9cc580bde3bb910,0xe0887234e88107ed,
    0x484686c0c77922a0,0xe6d4a49bc5df341b,0x4dca3be3a8a6dcb3,0xf32c32b820e05969,
    0x3773f70662ba5c0,0x1462c28234179700,0x1fa1dd7e317fc06c,0x1900b9493c6ad44c ]
set_option maxHeartbeats 1500000 in
theorem pointX_powers:powers pointX pointX pointXPowers=true:=powers_checked (by decide +kernel)
def pointYPowers:List Nat :=
  [ 0xe694536666c40337,0x9ce8aa1ab73d888,0x4299621f97eaec5b,0xf17f899e883c0d59,
    0x475ac551c68ccd1c,0xe1d2edfb21fbaa50,0x181d3e2e5f2810f6,0xc95182b711c3e08,
    0x1277dbfb18946af7,0x1a2d87d079f454a2,0x8ed3e7dd0d02f04,0x57c74a6b7448c07b,
    0xbfd06186e6adcfe9,0xe4142f508c4895c7,0x5de00af02a17fb54,0xa8281d1553ee160b,
    0xbbc53e941d7f1ab4,0xb0e164fe715e9ffa,0xa2060d4e9ce25502,0xed3c55d8167bb742,
    0x1a7f6534efb97d85,0x49f88547c8fa36a1,0xe69c5482c4bef5dd,0x4dca9925ffa7917c,
    0xe23932bf9cda78e0,0x5d3c209f622ae446,0xb86f74343816cc08,0xb481da1296e076aa,
    0xf7a2941c78b85f72,0x1381e92acbe50935,0x4b34940d1a9a6fbd,0xb7f337f2cee54221 ]
set_option maxHeartbeats 1500000 in
theorem pointY_powers:powers pointY pointY pointYPowers=true:=powers_checked (by decide +kernel)
def betaPowers:List Nat :=
  [ 0xf385cf8e4b42bcca,0x1734d1a832519719,0x1fc367b62a08ab81,0x184470369984f6dd,
    0x5c80f1a19214278d,0xed72c1170308ec51,0x1b6fc72b244b0b87,0x19a6cb4571822aa2,
    0x8dceddf72f2f5af,0x13c339734e7d2852,0xb246526759ad673,0x13a62cf58cbf78d9,
    0x5b21e8897e3757ea,0xb8e369090bd39284,0xb1824d739bdf4691,0xf6589138a77e862c,
    0x42c8b8929b0f75d1,0xf12e7693a4d78a76,0x430b3a08869ece22,0xf06347e321f802df,
    0x3008936b1c44d63,0x45765016d68a62d9,0xe0be8699bf044b86,0x5953b00ad19f9d8e,
    0xfcdbea24f65146e3,0x55637cb10ab839f4,0xaaee9936c537e210,0xfaba1e0f89df7786,
    0x41ebe0f909094752,0xb05d1af10c1210c4,0xb751ad6f1cab5751,0xb796ef58ba7fca5c ]
set_option maxHeartbeats 1500000 in
theorem beta_powers:powers beta beta betaPowers=true:=powers_checked (by decide +kernel)
variable {E:Type} [Field E] [CharP E 2]
variable {x:E} (hx:word x modulus=0)
include hx
theorem powers_sound (a b:Nat) (l:List Nat) (h:powers a b l=true) :
    (word x a)^(2^l.length)=word x b:=by
  induction l generalizing a with
  | nil =>
    simp only [powers,beq_iff_eq] at h
    simp [h]
  | cons t l ih =>
    simp only [powers,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.length_cons,pow_succ',pow_mul,pow_two,← word_mul hx _ _ _ h.1.1,h.1.2]
    exact ih t h.2
theorem basis_fixed:x^(2^64)=x:=by
  have h:=powers_sound hx _ _ _ basis_powers
  rw [show word x 2=x by simpa [word_one] using word_shift x 1] at h
  exact h
theorem pointX_fixed:(word x pointX)^(2^32)=word x pointX :=
  powers_sound hx _ _ _ pointX_powers
theorem pointY_fixed:(word x pointY)^(2^32)=word x pointY :=
  powers_sound hx _ _ _ pointY_powers
theorem beta_fixed:(word x beta)^(2^32)=word x beta :=
  powers_sound hx _ _ _ beta_powers
omit hx [CharP E 2] in
theorem fixed_multiple {n:Nat} (a:E) (h:a^(2^n)=a) (t:Nat) :
    a^(2^(n*t))=a:=by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,h]
end
end Quad.Tasks.OuterSetup.Geometry.EC.Binary
end SourceQuadECFixed
section SourceQuadECExtend
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H E:Type} [Field H] [Field E] [Fintype H]
theorem fixed_preimage (e:H →+* E) (x:E) (hx:x ^ Fintype.card H=x) :
    ∃ y,e y=x:=by
  by_contra! hn
  let f:Option H→E:=fun t => t.elim x e
  have hi:Function.Injective f:=by
    rintro (_|a) (_|b) he
    · rfl
    · exact False.elim (hn b he.symm)
    · exact False.elim (hn a he)
    · exact congrArg some (e.injective he)
  apply X_pow_sub_X_ne_zero (R:=E) (Fintype.one_lt_card (α:=H))
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro a
    rw [eval_sub,eval_pow,eval_X,sub_eq_zero]
    cases a with
    | none => exact hx
    | some t =>
      change (e t)^Fintype.card H=e t
      rw [← _root_.map_pow,fermat]
  · rw [natDegree_X_pow_sub_X Fintype.one_lt_card,Fintype.card_option]
    lia
namespace Domain
omit [Fintype H]
variable (P:OuterEnd.Domain H) (e:H →+* E)
def coord {n:Nat} (H:Type) [Field H] (s:Fin n):Fin n→H:=Pi.single s 1
theorem coord_independent (H:Type) [Field H] (n:Nat) :
    LinearIndependent H (coord (n:=n) H):=by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  simpa [coord,Finset.sum_apply,Pi.single_apply] using congrFun ha i
def poly {n:Nat} (p:(Fin n→H) →ₗ[H] H[X]):(Fin n→E) →ₗ[E] E[X] where
  toFun x := ∑ s,x s • (p (coord H s)).map e
  map_add':=by
    intro a b
    simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul':=by
    intro c x
    simp only [Pi.smul_apply,smul_assoc,smul_sum,RingHom.id_apply]
theorem independent_inj {n:Nat} (p:(Fin n→H) →ₗ[H] H[X])
    (hi:LinearIndependent E (fun i => (p (coord H i)).map e)) :
    Function.Injective (poly e p) :=
  fun a b h => funext (Fintype.linearIndependent_iffₛ.mp hi a b h)
theorem poly_inj [Fintype E]:Function.Injective (poly e P.poly) :=
  independent_inj e P.poly (extension_independent P e (coord H) (coord_independent H 65536))
theorem poly_deg {n:Nat} (p:(Fin n→H) →ₗ[H] H[X])
    (h : ∀ a,(p a).natDegree < 65536) (a:Fin n→E):(poly e p a).natDegree < 65536 :=
  degree_combination (fun i => (p (coord H i)).map e)
    (fun i => natDegree_map_le.trans_lt (h (coord H i))) a
theorem poly_map {n:Nat} (p:(Fin n→H) →ₗ[H] H[X]) (a:Fin n→H) :
    poly e p (fun i => e (a i))=(p a).map e:=by
  ext t
  have he:=poly_units p a t
  have hu:(p a).coeff t = ∑ s,a s * (p (coord H s)).coeff t:=by
    apply C_injective
    rw [_root_.map_sum]
    exact he.trans (sum_congr rfl fun s _ => (_root_.map_mul _ _ _).symm)
  change (∑ s,e (a s) • (p (coord H s)).map e).coeff t=_
  simp only [finsetSum_coeff,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,
    coeff_map,hu,_root_.map_sum,_root_.map_mul]
def extend [Fintype E]:OuterEnd.Domain E where
  point:=⟨fun j => e (P.point j),e.injective.comp P.point.injective⟩
  poly:=poly e P.poly
  inj:=poly_inj P e
  deg:=poly_deg e P.poly P.deg
theorem value [Fintype E] (a:Scalar H) (j:Row) :
    Window.value (extend P e) (fun i => e (a i)) j=e (Window.value P a j):=by
  change eval (e (P.point j)) (poly e P.poly _)=e (eval (P.point j) (P.poly a))
  rw [poly_map,eval_map_apply]
end Domain
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECExtend
section SourceQuadECProgression
namespace Quad.Tasks.OuterSetup.Geometry.EC
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E G:Type} [Field E] [CharP E 2] [AddCommGroup G]
variable {β:E} {P:G}
theorem FullOrder.finite (h:FullOrder P) {n:Nat} (hn:0 < n) (hm:n < 4294967296) :
    n • P≠0:=fun he => hn.ne' (by simpa only [Nat.mod_eq_of_lt hm] using h.modulus _ he)
theorem FullOrder.ne_zero (h:FullOrder P):P≠0:=by
  simpa using h.finite (by decide:0 < 1) (by decide)
namespace Curve
variable (D:Curve G β) (h:FullOrder P)
omit [CharP E 2] in
include h in
theorem nonzero_x:D.x P≠0:=by
  intro hx
  have he:(2:Nat) • P=0:=by rw [two_smul,D.double_zero P h.ne_zero hx]
  exact h.finite (by decide) (by decide) he
omit [CharP E 2] in
include h in
theorem double_x (ht:D.tangent) :
    D.x ((2:Nat) • P)=(D.x P^4+β) / D.x P^2:=by
  rw [two_smul,eq_div_iff (pow_ne_zero _ (D.nonzero_x h)),mul_comm]
  exact ht P h.ne_zero (D.nonzero_x h)
include h in
theorem differential (n:Nat) (hn:2≤n) (hm:n+1 < 4294967296) :
    D.x ((n+1) • P) + D.x ((n-1) • P)=D.x (n • P) * D.x P / (D.x (n • P)+D.x P)^2:=by
  have hp:=h.ne_zero
  have ht:n • P≠0:=h.finite (by lia) (by lia)
  have hx:D.x (n • P)≠D.x P:=by
    intro he
    rcases D.equal _ _ ht hp he with ha|ha
    · have:=h.eq n 1 (by rwa [one_smul])
      lia
    · have:=h.modulus (n+1) (by rw [add_nsmul,one_smul,ha,neg_add_cancel])
      lia
  have hz:D.x (n • P) + D.x P≠0:=fun he => hx (add_right_cancel (he.trans (twice _).symm))
  have hh:=(chord_pair (D.curve _ ht) (D.curve _ hp) hz).1
  obtain ⟨h₁,h₂⟩:=D.neg P hp
  have hl:=D.add _ _ ht (neg_ne_zero.mpr hp) (by rwa [h₁])
  rw [h₁,h₂] at hl
  rw [add_nsmul,one_smul,sub_nsmul _ (by lia:1≤n),one_smul,D.add _ _ ht hp hx,hl,
    eq_div_iff (pow_ne_zero _ hz),mul_comm]
  exact hh
include h in
theorem sample_inj:Function.Injective (fun j => D.x (site j • P)):=by
  intro i j he
  have hs (j:Row):site j • P≠0 :=
    h.finite (by unfold site; lia) (by unfold site; lia)
  rcases D.equal _ _ (hs i) (hs j) he with hh|hh
  · have:=h.eq _ _ hh
    unfold site at this
    exact Fin.ext (by lia)
  · have:=h.modulus (site i + site j) (by rw [add_nsmul,hh,neg_add_cancel])
    unfold site at this
    lia
def domain (h:FullOrder P) (p:Scalar E →ₗ[E] Polynomial E)
    (hi:Function.Injective p) (hd : ∀ a,(p a).natDegree < 65536):OuterEnd.Domain E where
  point:=⟨_,D.sample_inj h⟩
  poly:=p
  inj:=hi
  deg:=hd
variable {F A:Type} [Field F] [CharP F 2] [AddCommGroup A] {T:A}
include h in
theorem transfer (e:E →+* F) (C:Curve A (e β)) (hc:FullOrder T)
    (ht:D.tangent) (ht':C.tangent) (he:C.x T=e (D.x P))
    (n:Nat) (hn:0 < n) (hm:n < 4294967296) :
    C.x (n • T)=e (D.x (n • P)):=by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₁:n=1
    · rwa [h₁,one_smul,one_smul]
    by_cases h₂:n=2
    · rw [h₂,C.double_x hc ht',D.double_x h ht,he,map_div₀,map_add,map_pow,map_pow]
    let m:=n-1
    have h₃:C.x (m • T)=e (D.x (m • P)):=ih _ (by unfold m; lia) (by unfold m; lia)
      (by unfold m; lia)
    have h₄:C.x ((m-1) • T)=e (D.x ((m-1) • P)) :=
      ih _ (by unfold m; lia) (by unfold m; lia) (by unfold m; lia)
    have ha:2≤m:=by unfold m; lia
    have hb:m+1 < 4294967296:=by unfold m; lia
    have he':m+1=n:=by unfold m; lia
    apply add_right_cancel (b:=C.x ((m-1) • T))
    rw [← he',C.differential hc _ ha hb,h₄,← map_add,D.differential h _ ha hb,
      map_div₀,map_mul,map_pow,map_add,h₃,he]
end Curve
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECProgression
section SourceQuadECSectionCoefficients
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Descent
open Polynomial
variable {K:Type} [Field K] (i:H →+* E)
theorem quadratic_map (β t:H) :
    (quad β t).map (mapRingHom i)=quad (i β) (i t):=by
  have h (p:H[X]):mapRingHom i p=p.map i:=rfl
  simp only [quad,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,map_X,map_C,h]
theorem taylor_map (x:H) (p:H[X]) (m:Nat) :
    Orbit.taylor (p.map i) (i x) m=i (Orbit.taylor p x m):=by
  rw [Orbit.taylor,Orbit.taylor,← coeff_map,map_comp,Polynomial.map_add,map_X,map_C]
theorem section_map {A B C D:Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Inhabited B] (P:B→C→H[X]) (R:D→C→H[X]) (t:Finset B) :
    sectionPoly A (fun b c => (P b c).map i) (fun b c => (R b c).map i) t =
      (sectionPoly A P R t).map i:=by
  change _=mapRingHom i _
  rw [sectionPoly,sectionPoly,bordered,bordered,det_map]
  congr 1
  funext a c
  cases a <;> rfl
theorem functional_map {A B C D:Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Inhabited B] (P:B→C→H[X]) (R:D→C→H[X]) (x:H) (m:Nat)
    (y:(A→B)→H) :
    sectionMap A (fun b c => (P b c).map i) (fun b c => (R b c).map i) (i x) m
        (fun a => i (y a))=i (sectionMap A P R x m y):=by
  simp only [sectionMap,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,section_map,taylor_map,_root_.map_sum,_root_.map_mul]
variable [Fintype E] {P:OuterEnd.Domain H}
variable (O:Orbit P) (O':Orbit (Domain.extend P i))
variable (hb:O'.β=i O.β)
variable (hx : ∀ n,0 < n→n < 4294967296→O'.x n=i (O.x n))
theorem units_map (P:OuterEnd.Domain H) :
    units (Domain.extend P i)=fun s t => (units P s t).map i:=by
  funext s t
  have hs:(Pi.single s (1:E):Scalar E)=(fun l => i ((Pi.single s (1:H):Scalar H) l)):=by
    funext l
    simp [Pi.single_apply,apply_ite i]
  have hu:(Domain.extend P i).poly (Pi.single s 1)=(P.poly (Pi.single s 1)).map i:=by
    rw [hs]
    exact Domain.poly_map i P.poly _
  rw [units,units,hu,coeff_map,map_C]
include hb hx in
theorem block_map (hk:k≤38) :
    O'.blockPoly k=(O.blockPoly k).map (mapRingHom i):=by
  have hs (l:Fin (k/2)):O'.shift k l=i (O.shift k l) :=
    hx _ (Nat.pos_of_ne_zero (offset_mod hk l)) (Nat.mod_lt _ (by decide))
  have hi:(if k%2=1 then X-C X else 1:H[X][X]).map (mapRingHom i) =
      (if k%2=1 then X-C X else 1:E[X][X]):=by
    split
    · rw [Polynomial.map_sub,map_X,map_C]
      have h:mapRingHom i X=X:=map_X i
      rw [h]
    · exact Polynomial.map_one _
  rw [Orbit.blockPoly,Orbit.blockPoly,Polynomial.map_mul,hi,Polynomial.map_prod]
  simp only [hb,hs,quadratic_map]
include hb hx in
theorem rows_map (hk:k≤38) :
    lowerRows k (O'.blockPoly k)=fun l t => (lowerRows k (O.blockPoly k) l t).map i:=by
  funext l t
  rw [lowerRows,lowerRows,block_map i O O' hb hx hk]
  change _=mapRingHom i _
  rw [← coeff_map,Polynomial.map_mul,Polynomial.map_pow,map_X]
include hb hx in
theorem orbit_map (hk:k≤38) (j:Row) (m:Nat) (y:Coordinates H k) :
    O'.functional k j m (fun a => i (y a))=i (O.functional k j m y):=by
  have hm:O'.midpoint k j=i (O.midpoint k j) :=
    hx _ (Nat.pos_of_ne_zero (center_mod k j)) (Nat.mod_lt _ (by decide))
  rw [Orbit.functional,Orbit.functional,units_map,rows_map i O O' hb hx hk,hm]
  exact functional_map _ _ _ _ _ _
omit [Fintype E] in
theorem apply_linear' {I:Type} [Fintype I] [DecidableEq I]
    (L:(I→E) →ₗ[E] E) (x:I→E) : ∑ s,x s * L (Pi.single s 1)=L x:=by
  have he:(∑ s,x s • Pi.single s (1:E))=x:=by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [_root_.map_sum,map_smul,smul_eq_mul] using congrArg L he
def ground (j:H →+* K) (k:Nat):Forms K k (Coordinates H k) :=
  fun y => ∑ a,j (y a) • (LinearMap.proj a:Coordinates K k →ₗ[K] K)
include hb hx in
theorem series_compatible [CharP E 2] (hk:k≤38) (hp:0 < k)
    (e:E →+* K) (j:H →+* K) (he:e.comp i=j) :
    compatible e (O'.series hk hp) (ground j k):=by
  intro s m
  refine ⟨fun a => O.functional k s m (Pi.single a 1),?_⟩
  intro y
  have h (a:Axis k):O'.functional k s m (Pi.single a 1) =
      i (O.functional k s m (Pi.single a 1)):=by
    rw [← orbit_map i O O' hb hx hk]
    congr 1
    funext l
    simp [Pi.single_apply,apply_ite i]
  change _=e (O'.functional k s m y)
  rw [← apply_linear' (O'.functional k s m) y,← he]
  simp only [ground,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,RingHom.comp_apply,_root_.map_sum,_root_.map_mul]
  apply sum_congr rfl
  intro a _
  rw [h a,mul_comm]
end Descent
end SectionCuts
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECSectionCoefficients
section SourceQuadECSectionRestrict
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Descent
variable {A K:Type} [Field K] {D:Data A} {j:H →+* K} (L:Components k j D)
theorem evaluate (i:H →+* E) (e:E →+* K) (he:e.comp i=j)
    (x:Tuple E k) (p:Equation H k) :
    run j (lift e x) p=e (run i x p):=by
  subst j
  induction p using MvPolynomial.induction_on with
  | C a => rw [run_C,run_C]; rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p t hp =>
    rcases t with ⟨l,r⟩
    rw [map_mul,map_mul,map_mul,hp,run_X,run_X]
    rfl
theorem evaluate_zero (i:H →+* E) (e:E →+* K) (he:e.comp i=j)
    (x:Tuple E k) (p:Equation H k) :
    run j (lift e x) p=0↔run i x p=0:=by
  rw [evaluate i e he]
  exact ⟨fun h => e.injective (h.trans (map_zero e).symm),fun h => by rw [h,map_zero]⟩
theorem distinct (c:A) :
    ∃ S:Finset (Tuple K k),∀ {E:Type} [Field E] (e:E →+* K),
      available e S→((restricted e (L.U c)).Subsingleton↔(L.U c).Subsingleton):=by
  by_cases hs:(L.U c).Subsingleton
  · refine ⟨∅,fun e _ => ⟨fun _ => hs,fun _ => ?_⟩⟩
    exact fun _ hx _ hy => lift_injective (e:=e) (hs hx hy)
  obtain ⟨x,hx,y,hy,hne⟩:=Set.not_subsingleton_iff.mp hs
  refine ⟨{x,y},fun e hS => ⟨?_,fun h => False.elim (hs h)⟩⟩
  intro h
  obtain ⟨u,hu⟩:=hS x (mem_insert_self _ _)
  obtain ⟨v,hv⟩:=hS y (mem_insert_of_mem (mem_singleton_self _))
  have he:u=v:=h (show lift e u∈L.U c by rwa [hu]) (show lift e v∈L.U c by rwa [hv])
  exact False.elim (hne (hu.symm.trans ((congrArg (lift e) he).trans hv)))
def restrict [CharP K 2] [Fintype E] [CharP E 2] (i:H →+* E) (e:E →+* K)
    (he:e.comp i=j) (hs : ∀ c,(restricted e (L.U c)).Subsingleton↔(L.U c).Subsingleton) :
    Components k i D where
  U:=fun c => restricted e (L.U c)
  root:=L.root
  top:=by
    intro x
    change lift e x∈L.U L.root↔_
    rw [L.top]
    exact ⟨descend_independent e x,mapped_tuple e x⟩
  affine:=L.affine
  positive:=L.positive
  simple:=fun c => (L.simple c).trans (hs c).symm
  intersect:=by
    rintro c p d hd hk hp ⟨x,hx,hp'⟩
    obtain ⟨T,ht,hv⟩:=L.intersect c p d hd hk hp
      ⟨lift e x,hx,fun h => hp' ((evaluate_zero i e he x p).mp h)⟩
    refine ⟨T,ht,fun y => ?_⟩
    simpa only [restricted,Set.mem_ofPred_eq,evaluate_zero i e he] using hv (lift e y)
variable [Fintype A] [CharP K 2] {I:Type} [Fintype I] (Γ:Forms K k I)
theorem simultaneous (h : ∀ c,meets Γ (L.U c) (D.dim c)) :
    ∃ S:Finset (Tuple K k),
    ∀ {E:Type} [Field E] [Fintype E] [CharP E 2] (i:H →+* E) (e:E →+* K),
      e.comp i=j→available e S →
      ∀ {Q:OuterEnd.Domain E} {hk:k≤38} (W:Series Q hk),
        W.D=alternating E k→compatible e W Γ →
        ∃ M:Components k i D,∀ c,W.meets (M.U c) (D.dim c):=by
  choose s hs using fun c => distinct L c
  choose t ht using fun c => finite_witnesses Γ _ _ (h c)
  refine ⟨univ.biUnion (fun c => s c∪t c),?_⟩
  intro E fE tE cE i e he hS Q hk W hW hΓ
  have h₁ (c:A):available e (s c) :=
    fun z hz => hS z (mem_biUnion.mpr ⟨c,mem_univ _,mem_union_left _ hz⟩)
  have h₂ (c:A):available e (t c) :=
    fun z hz => hS z (mem_biUnion.mpr ⟨c,mem_univ _,mem_union_right _ hz⟩)
  exact ⟨restrict L i e he (fun c => hs c e (h₁ c)),fun c => ht c e (h₂ c) W hW hΓ⟩
end Descent
end SectionCuts
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECSectionRestrict
end
