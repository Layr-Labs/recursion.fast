import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import LvmFieldFacts
import LvmFieldKCorrect

-- LvmQuad.lean
section
set_option autoImplicit false
namespace Lvm
abbrev Quad (R:Type*) [One R] (t:R):Type _:=QuadraticAlgebra R 1 t
namespace Quad
open scoped QuadraticAlgebra
section Ring
variable {R:Type*} [CommRing R] {t:R}
theorem re_mul (z w:Quad R t):(z * w).re=z.re * w.re + z.im * w.im:=by
  simp only [QuadraticAlgebra.re_mul,one_mul]
theorem im_mul (z w:Quad R t):(z * w).im=z.re * w.im + z.im * w.re + t * z.im * w.im :=
  QuadraticAlgebra.im_mul z w
theorem karatsuba [CharP R 2] (z w:Quad R t) :
    z * w=⟨z.re * w.re + z.im * w.im,
      (z.re + z.im) * (w.re + w.im) + z.re * w.re + z.im * w.im + t * (z.im * w.im)⟩:=by
  have h2:(2:R)=0:=CharP.cast_eq_zero R 2
  ext
  · exact re_mul z w
  · rw [im_mul]
    linear_combination (-(z.re * w.re) - z.im * w.im) * h2
theorem omega_sq:(QuadraticAlgebra.omega:Quad R t) * QuadraticAlgebra.omega=⟨1,t⟩ :=
  QuadraticAlgebra.omega_mul_omega_eq_mk
abbrev C (r:R):Quad R t:=QuadraticAlgebra.C r
theorem C_eq_algebraMap (r:R):(C r:Quad R t)=algebraMap R (Quad R t) r:=rfl
theorem re_mul_C (z:Quad R t) (s:R):(z * C s).re=z.re * s:=by
  simp [QuadraticAlgebra.re_C,QuadraticAlgebra.im_C]
theorem im_mul_C (z:Quad R t) (s:R):(z * C s).im=z.im * s:=by
  simp [QuadraticAlgebra.re_C,QuadraticAlgebra.im_C]
def map {S:Type*} [CommRing S] (φ:R →+* S) (t':S) (h:φ t=t'):Quad R t →+* Quad S t' where
  toFun z:=⟨φ z.re,φ z.im⟩
  map_one':=by ext <;> simp
  map_mul' z w:=by
    ext
    · simp only [re_mul,map_add,map_mul]
    · simp only [im_mul,map_add,map_mul,h]
  map_zero':=by ext <;> simp
  map_add' z w:=by ext <;> simp
@[simp] theorem map_re {S:Type*} [CommRing S] (φ:R →+* S) (t':S) (h:φ t=t') (z:Quad R t) :
    (map φ t' h z).re=φ z.re:=rfl
@[simp] theorem map_im {S:Type*} [CommRing S] (φ:R →+* S) (t':S) (h:φ t=t') (z:Quad R t) :
    (map φ t' h z).im=φ z.im:=rfl
end Ring
instance instDecidableEq {R:Type*} [One R] [DecidableEq R] {t:R}:DecidableEq (Quad R t) :=
  fun z w ↦ decidable_of_iff (z.re=w.re∧z.im=w.im) (QuadraticAlgebra.ext_iff (x:=z) (y:=w)).symm
instance instFintype {R:Type*} [One R] [Fintype R] {t:R}:Fintype (Quad R t) :=
  Fintype.ofEquiv (R × R) (QuadraticAlgebra.equivProd 1 t).symm
theorem card_quad {R:Type*} [One R] [Fintype R] {t:R} :
    Fintype.card (Quad R t)=Fintype.card R ^ 2:=by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd 1 t),Fintype.card_prod,sq]
end Quad
end Lvm
end

-- LvmFieldE2.lean
section
set_option autoImplicit false
namespace LeanVM.Parameters
open Lvm
noncomputable def trK (a:K):K := ∑ i∈Finset.range 64,a ^ 2 ^ i
private theorem K_two:(2:K)=0:=CharP.cast_eq_zero K 2
private theorem K_pow_card (a:K):a ^ 2 ^ 64=a:=by
  have h:=FiniteField.pow_card a
  simp only [BF64.card_bf64] at h
  exact h
theorem trK_sq_add (w:K):trK (w ^ 2 + w)=0:=by
  have hf : ∀ i:ℕ,(w ^ 2 + w) ^ 2 ^ i=w ^ 2 ^ (i + 1) - w ^ 2 ^ i:=by
    intro i
    rw [add_pow_char_pow,← pow_mul,← pow_succ',CharTwo.sub_eq_add]
  rw [trK,Finset.sum_congr rfl fun i _ ↦ hf i,Finset.sum_range_sub (fun i ↦ w ^ 2 ^ i) 64,
    K_pow_card,pow_zero,pow_one,sub_self]
private def trChain:ℕ→FK→FK→FK
  | 0,_,acc => acc
  | n + 1,a,acc => trChain n (a * a) (acc + a)
private theorem trChain_spec : ∀ (n:ℕ) (a acc:FK),
    FK.toBF64 (trChain n a acc)=FK.toBF64 acc + ∑ i∈Finset.range n,FK.toBF64 a ^ 2 ^ i
  | 0,_,_ => by simp [trChain]
  | n + 1,a,acc => by
    rw [trChain,trChain_spec n,FK.toBF64_add,FK.toBF64_mul,Finset.sum_range_succ']
    have e : ∀ i∈Finset.range n,
        (FK.toBF64 a * FK.toBF64 a) ^ 2 ^ i=FK.toBF64 a ^ 2 ^ (i + 1):=fun i _ ↦ by
      rw [← sq,← pow_mul,pow_succ']
    rw [Finset.sum_congr rfl e]
    ring
private def cFK:FK:=⟨0xc00000000000000b⟩
private theorem hx:FK.toBF64 FK.x=g:=rfl
private theorem cFK_mul:cFK * (FK.x * FK.x)=1:=by decide +kernel
private def trN:ℕ→ℕ→ℕ→ℕ
  | 0,_,acc => acc
  | n + 1,a,acc => trN n (FK.sqN a) (acc ^^^ a)
private theorem trChain_toNat : ∀ (n:ℕ) (a acc:FK),
    (trChain n a acc).val.toNat=trN n a.val.toNat acc.val.toNat
  | 0,_,_ => rfl
  | n + 1,a,acc => by rw [trChain,trN,trChain_toNat n,FK.mul_self_toNat,FK.add_toNat]
private theorem cFK_tr:trChain 64 cFK 0=1:=by
  rw [FK.eq_iff_toNat,trChain_toNat]; decide +kernel
private theorem c_mul:FK.toBF64 cFK * (g * g)=1:=by
  rw [← hx,← FK.toBF64_mul,← FK.toBF64_mul,cFK_mul,FK.toBF64_one]
theorem trK_c:trK (FK.toBF64 cFK)=1:=by
  have h:=trChain_spec 64 cFK 0
  rw [FK.toBF64_zero,zero_add] at h
  rw [trK,← h,cFK_tr,FK.toBF64_one]
theorem no_root (r:K):r ^ 2≠1 + g * r:=by
  intro h
  set c:=FK.toBF64 cFK
  have hc:=c_mul
  have hw:(r * g * c) ^ 2 + r * g * c=c:=by
    linear_combination (g ^ 2 * c ^ 2) * h + (c * (1 + g * r)) * hc + (g * r * c) * K_two
  have:=trK_sq_add (r * g * c)
  rw [hw,trK_c] at this
  exact one_ne_zero this
instance fact_no_root:Fact (∀ r:K,r ^ 2≠1 + g * r):=⟨no_root⟩
abbrev E2:Type:=Quad K g
example:Field E2:=inferInstance
theorem card_E2:Fintype.card E2=2 ^ 128:=by
  rw [Quad.card_quad,BF64.card_bf64]
  norm_num
abbrev E6:Type:=Quad E (ofK g)
def e2ToE6:E2 →+* E6:=Quad.map (algebraMap K E) (ofK g) rfl
theorem e2ToE6_injective:Function.Injective e2ToE6:=by
  intro z w h
  have h0:=congrArg QuadraticAlgebra.re h
  have h1:=congrArg QuadraticAlgebra.im h
  simp only [e2ToE6] at h0 h1
  exact QuadraticAlgebra.ext ((algebraMap K E).injective h0) ((algebraMap K E).injective h1)
end LeanVM.Parameters
end
