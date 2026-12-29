import OuterLanes
import ProjectedMiddle
import ProjectedSwitch
namespace Lvm6.ProjectedCode.Transport
open Finset RecursionFast LeanVM.Parameters ProjectedMatrix.Puncture
open ProjectedOuterRecovery.Lanes Quad.Tasks.Inner
open scoped Classical
noncomputable section
set_option maxHeartbeats 210000
set_option maxRecDepth 3200
attribute [local irreducible] Fintype.card Finset.univ
abbrev MiddleSetup:=Fin (2^21)→Digest
section
variable {U V:Type} [Field U] [Field V] {n k A L z:ℕ}
variable (e:U ≃+* V) (r:Rows V n k)
def reindex:Rows U n k:=fun j =>
  { toFun:=fun x => e.symm (r j (fun i => e (x i)))
    map_add':=by
      intro x y
      have he:(fun i => e ((x+y) i))=(fun i => e (x i)) + (fun i => e (y i)) :=
        funext fun _ => map_add _ _ _
      rw [he,map_add,map_add]
    map_smul':=by
      intro c x
      have he:(fun i => e ((c • x) i))=e c • (fun i => e (x i)) :=
        funext fun _ => map_mul _ _ _
      rw [he,map_smul,smul_eq_mul,map_mul,RingEquiv.symm_apply_apply]
      rfl }
theorem reindex_eq (j:Fin n) (x:Fin k→U) :
    e (reindex e r j x)=r j (fun i => e (x i)) :=
  e.apply_symm_apply _
theorem valid_reindex [DecidableEq U] [DecidableEq V]
    (h:Scalar r A L z):Scalar (reindex e r) A L z:=by
  let t:=fun (x:Fin k→U) i => e (x i)
  have hi:Function.Injective t:=fun x y he => funext fun i => e.injective (congrFun he i)
  constructor
  · intro x hx
    have h₀:t x≠0:=by
      intro hz
      apply hx
      apply hi
      rw [hz]
      exact funext fun i => (map_zero e).symm
    refine le_trans (card_le_card ?_) (h.zeros _ h₀)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(reindex_eq e r j x).symm.trans
      ((congrArg e (mem_filter.mp hj).2).trans (map_zero e))⟩
  · intro y S hc hs
    apply h.list (fun j => e (y j)) (S.image t) (by rw [card_image_of_injective _ hi,hc])
    intro v hv
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
    refine (hs x hx).trans (card_le_card ?_)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(reindex_eq e r j x).symm.trans
      (congrArg e (mem_filter.mp hj).2)⟩
end
def middleRows64 (ω:MiddleSetup):ProjectedSwitch.Middle :=
  reindex whole (middleRows Physical.parameters ω)
theorem converted (ω:MiddleSetup) (j:Fin (2^21)) (x:Fin 4096→K) :
    whole (middleRows64 ω j x)=middleRows Physical.parameters ω j (fun i => whole (x i)) :=
  reindex_eq _ _ _ _
theorem middleValid (ω:MiddleSetup)
    (h:Scalar (middleRows Physical.parameters ω) 12905 3367 5171) :
    ProjectedSwitch.Valid (middleRows64 ω):=valid_reindex whole _ h
private theorem roundMiddle {a b:Nat} (h:a * 2^197≤101085 * b) :
    a * 2^180≤b:=by
  apply Nat.le_of_mul_le_mul_left _ (by decide:0 < 2^17)
  rw [mul_left_comm,←pow_add]
  exact h.trans (Nat.mul_le_mul_right _ (by decide:101085≤2^17))
def middleGood (ω:MiddleSetup):Prop :=
  let r:=middleRows64 ω
  Scalar (middleRows Physical.parameters ω) 12905 3367 5171∧ProjectedSwitch.Valid r ∧
  listBound (ProjectedSwitch.code r) 12905 3367∧determines (ProjectedSwitch.code r) 12905 ∧
    ∃ D:ProjectedSwitch.Decoder,Function.LeftInverse D (ProjectedSwitch.linear r)
theorem middleGood_of (ω:MiddleSetup)
    (h:Scalar (middleRows Physical.parameters ω) 12905 3367 5171):middleGood ω :=
  And.intro h (And.intro (middleValid ω h)
    (@ProjectedSwitch.stage_certificate (middleRows64 ω) (middleValid ω h)))
private theorem transfer {Ω:Type} [Fintype Ω] {A B:Ω→Prop}
    (h : ∀ ω,A ω→B ω)
    (hr : ∃ E:Finset Ω,E.card * 2^197≤101085 * Fintype.card Ω ∧ ∀ ω∉E,A ω) :
    ∃ E:Finset Ω,E.card * 2^180≤Fintype.card Ω ∧ ∀ ω∉E,B ω :=
  hr.elim fun E p => ⟨E,roundMiddle p.1,fun ω hw => h ω (p.2 ω hw)⟩
theorem middleStage :
    ∃ E:Finset MiddleSetup,E.card * 2^180≤Fintype.card MiddleSetup ∧
      ∀ ω∉E,middleGood ω :=
  transfer (A:=fun ω => Scalar (middleRows Physical.parameters ω) 12905 3367 5171)
    (B:=middleGood) middleGood_of (middleScalar Physical.parameters)
end
end Lvm6.ProjectedCode.Transport
