import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Ring
-- Vendored for lvm2 (WP JB-L) from Flock `submissions/flock-recursive/lean/JBHeight.lean` @ 1b74a2a2 (archive/pcs/S1P), Flock's port (PJB) of
-- longfellow-zk `formal/ligero` @ 1c06629 (Copyright Google LLC; Apache License 2.0, see
-- `LICENSE-longfellow`). Changed: imports `JB*` renamed `LvmJB*`; nothing else.


section
-- Vendored for lvm2 (WP JB-L) from Flock `submissions/flock-recursive/lean/JBResultant.lean` @ 1b74a2a2 (archive/pcs/S1P), Flock's port (PJB) of
-- longfellow-zk `formal/ligero` @ 1c06629 (Copyright Google LLC; Apache License 2.0, see
-- `LICENSE-longfellow`). Changed: imports `JB*` renamed `LvmJB*`; nothing else.
namespace JBAgreement
open Polynomial
variable {F:Type*}
noncomputable def spec [CommSemiring F] (z t:F):F[X][X] →+* F :=
  eval₂RingHom (evalRingHom z) t
@[simp] lemma spec_apply [CommSemiring F] (z t:F) (f:F[X][X]) :
    spec z t f=eval₂ (evalRingHom z) t f:=rfl
theorem eval_resultant_eq_zero_of_common_root [CommRing F]
    (H g:F[X][X]) {m n:ℕ} (hH:H.natDegree≤m) (hg:g.natDegree≤n)
    (hmn:m≠0∨n≠0) (z t:F)
    (hHz:eval₂ (evalRingHom z) t H=0)
    (hgz:eval₂ (evalRingHom z) t g=0) :
    eval z (resultant H g m n)=0:=by
  obtain ⟨p,q,-,-,hbez⟩:=exists_mul_add_mul_eq_C_resultant H g hH hg hmn
  have hmap:=congrArg (spec z t) hbez
  rw [map_add,map_mul,map_mul] at hmap
  simp only [spec_apply,hHz,hgz,zero_mul,add_zero,eval₂_C,coe_evalRingHom] at hmap
  exact hmap.symm
variable [Field F] [Fintype F] [DecidableEq F]
noncomputable def badSpecializations (H g:F[X][X]):Finset F :=
  Finset.univ.filter fun z => ∃ t:F,
    eval₂ (evalRingHom z) t H=0∧eval₂ (evalRingHom z) t g=0
theorem card_badSpecializations_le (H g:F[X][X]) {m n:ℕ}
    (hH:H.natDegree≤m) (hg:g.natDegree≤n) (hmn:m≠0∨n≠0)
    (hres:resultant H g m n≠0) :
    (badSpecializations H g).card≤(resultant H g m n).natDegree:=by
  set r:=resultant H g m n with hr
  have hsub:badSpecializations H g ⊆ r.roots.toFinset:=by
    intro z hz
    simp only [badSpecializations,Finset.mem_filter,Finset.mem_univ,true_and] at hz
    obtain ⟨t,hHz,hgz⟩:=hz
    have hroot:eval z r=0 :=
      eval_resultant_eq_zero_of_common_root H g hH hg hmn z t hHz hgz
    simpa [Multiset.mem_toFinset,mem_roots,hres] using hroot
  calc (badSpecializations H g).card≤r.roots.toFinset.card:=Finset.card_le_card hsub
    _≤Multiset.card r.roots:=r.roots.toFinset_card_le
    _≤r.natDegree:=card_roots' r
theorem resultant_eq_zero_of_card_badSpecializations_gt (H g:F[X][X]) {m n:ℕ}
    (hH:H.natDegree≤m) (hg:g.natDegree≤n) (hmn:m≠0∨n≠0)
    (hcard:(resultant H g m n).natDegree < (badSpecializations H g).card) :
    resultant H g m n=0:=by
  rw [← not_ne_iff]
  intro hres
  exact absurd (card_badSpecializations_le H g hH hg hmn hres) (not_le.mpr hcard)
theorem natDegree_resultant_le {F:Type*} [CommRing F] (H g:F[X][X]) {a b:ℕ}
    (m n:ℕ) (hH : ∀ i,(H.coeff i).natDegree≤a)
    (hg : ∀ i,(g.coeff i).natDegree≤b) :
    (resultant H g m n).natDegree≤n * a + m * b:=by
  rw [resultant,Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine le_trans (natDegree_smul_le _ _) (le_trans (natDegree_prod_le _ _) ?_)
  have hleft : ∀ i:Fin m,
      (sylvester H g m n (σ (Fin.castAdd n i)) (Fin.castAdd n i)).natDegree≤b:=by
    intro i
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
    split_ifs with h
    · exact hg _
    · simp
  have hright : ∀ i:Fin n,
      (sylvester H g m n (σ (Fin.natAdd m i)) (Fin.natAdd m i)).natDegree≤a:=by
    intro i
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
    split_ifs with h
    · exact hH _
    · simp
  calc ∑ i,(sylvester H g m n (σ i) i).natDegree
      = (∑ i:Fin m,(sylvester H g m n (σ (Fin.castAdd n i)) (Fin.castAdd n i)).natDegree)
        + ∑ i:Fin n,(sylvester H g m n (σ (Fin.natAdd m i)) (Fin.natAdd m i)).natDegree :=
        Fin.sum_univ_add _
    _≤(∑ _i:Fin m,b) + ∑ _i:Fin n,a :=
        add_le_add (Finset.sum_le_sum fun i _ => hleft i) (Finset.sum_le_sum fun i _ => hright i)
    _=m * b + n * a:=by simp [Finset.sum_const,mul_comm]
    _=n * a + m * b:=by ring
end JBAgreement
end
namespace JBAgreement
open Polynomial
variable {F:Type*}
def IsHeightLE [Semiring F] (p:F[X][X]) (a:ℕ):Prop :=
  ∀ i,(p.coeff i).natDegree≤a
namespace IsHeightLE
variable [CommSemiring F] {p q:F[X][X]} {a b:ℕ}
theorem mono (h:IsHeightLE p a) (hab:a≤b):IsHeightLE p b:=fun i => (h i).trans hab
@[simp] theorem zero:IsHeightLE (0:F[X][X]) a:=by intro i; simp
theorem add (hp:IsHeightLE p a) (hq:IsHeightLE q a):IsHeightLE (p + q) a:=by
  intro i
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp i) (hq i)
theorem mul (hp:IsHeightLE p a) (hq:IsHeightLE q b):IsHeightLE (p * q) (a + b):=by
  intro n
  rw [coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  exact natDegree_mul_le_of_le (hp x.1) (hq x.2)
theorem pow (hp:IsHeightLE p a) : ∀ n:ℕ,IsHeightLE (p ^ n) (n * a)
  | 0 => by
      intro i
      rw [pow_zero,coeff_one]
      split_ifs <;> simp
  | (n + 1) => by
      have:=(pow hp n).mul hp
      refine this.mono ?_
      ring_nf
      omega
theorem sum {ι:Type*} [DecidableEq ι] (s:Finset ι) (f:ι→F[X][X])
    (hf : ∀ i∈s,IsHeightLE (f i) a):IsHeightLE (∑ i∈s,f i) a:=by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
end IsHeightLE
variable [Field F] [Fintype F] [DecidableEq F]
theorem card_badSpecializations_le_of_height (H g:F[X][X]) {dH dg hH hg:ℕ}
    (hHdeg:H.natDegree≤dH) (hgdeg:g.natDegree≤dg)
    (hHht:IsHeightLE H hH) (hght:IsHeightLE g hg)
    (hmn:dH≠0∨dg≠0)
    (hres:resultant H g dH dg≠0) :
    (badSpecializations H g).card≤dg * hH + dH * hg :=
  le_trans (card_badSpecializations_le H g hHdeg hgdeg hmn hres)
    (natDegree_resultant_le H g dH dg hHht hght)
end JBAgreement
