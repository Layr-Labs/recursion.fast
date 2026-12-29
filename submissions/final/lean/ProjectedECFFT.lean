import ProjectedMiddle
import ProjectedOuterZeros
/- Adapted from QuadECSectionRestrict.Curve.sample_inj and
   QuadInnerPhysicalParameters. The outer coset advances by 1024
   multiples of the base point because it has 2^22 entries. -/
namespace Lvm6.ProjectedCode.Outer
open RecursionFast Finset Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open Quad.Tasks.OuterSetup.Geometry.EC
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
abbrev Index:=Fin (2^22)
def site (j:Index):=1+1024*j.val
theorem inject {E G:Type} [Field E] [CharP E 2] [AddCommGroup G] {a:E}
    (C:Curve G a) {P:G} (h:FullOrder P) :
    Function.Injective (fun j => C.x (site j • P)):=by
  intro i j he
  have hs (j:Index):site j • P≠0 :=
    h.finite (by unfold site; omega) (by unfold site; omega)
  rcases C.equal _ _ (hs i) (hs j) he with hh|hh
  · have:=h.eq _ _ hh
    unfold site at this
    exact Fin.ext (by omega)
  · have:=h.modulus (site i + site j) (by rw [add_nsmul,hh,neg_add_cancel])
    unfold site at this
    omega
def point:Index ↪ H:=by
  let _:DecidableEq H:=Classical.typeDecidableEq _
  exact ⟨_,inject (groundCurve embed cardH) (groundOrder embed cardH)⟩
abbrev shifts16:=FFT.shifts (groundBeta embed cardH) 16
theorem regular (j:Index):FFT.Regular shifts16 16 (point j):=by
  let _:DecidableEq H:=Classical.typeDecidableEq _
  have hh:(groundBeta embed cardH)^(2^32)=groundBeta embed cardH:=by
    rw [← cardH]; exact fermat _
  have ho:FullOrder (site j • groundBase embed cardH):=by
    rw [site,show 1024*j.val=2*(512*j.val) by omega]
    exact FFT.odd_order (groundOrder embed cardH) _
  exact FFT.regular (groundCurve embed cardH) (groundTangent embed cardH) ho hh (by decide:16≤30)
def parent:Parent H (2^22) (2^16) where
  point:=point
  poly:=FFT.numerator shifts16 16
  inj:=FFT.numerator_inj _ _ (fun i _ => FFT.shift_ne (groundBeta_ne embed cardH) _ i)
  deg:=FFT.numerator_degree shifts16 16
  scale j:=FFT.scale shifts16 16 (point j)
  nz j:=FFT.scale_ne (regular j)
theorem value (m:FFT.VectorAt H 16) (j:Index) :
    parent.read j m=FFT.transform shifts16 16 m (point j) :=
  (FFT.transform_eq (regular j) m).symm
theorem interpolation {T:Type} [Field T] {n k:ℕ} (P:Parent T n k):interp P.read:=by
  intro S hc x y he
  apply P.inj
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (f:=fun i : ↥S => P.point i)
  · intro a b h
    exact Subtype.ext (P.point.injective h)
  · intro i
    exact mul_left_cancel₀ (P.nz i) (he i i.property)
  rw [Fintype.card_coe,hc]
  exact max_lt (P.deg x) (P.deg y)
abbrev Raw:=Index × Fin 3→Digest
def decode:Raw ≃ Tape H (2^22) :=
  (Equiv.curry Index (Fin 3) Digest).trans
    (Equiv.arrowCongr (Equiv.refl _) ((Equiv.arrowCongr (Equiv.refl _)
      (Quad.Tasks.OuterSetup.unpack Physical.lift)).trans
       ((Equiv.curry (Fin 3) (Fin 8) H).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)))))
theorem decode_limb (w:Raw) (j:Index) (i:Fin 3) (l:Fin 8) :
    decode w j (finProdFinEquiv (i,l)) =
      Quad.Tasks.OuterSetup.unpack Physical.lift (w (j,i)) l:=by
  change Quad.Tasks.OuterSetup.unpack Physical.lift (w (j,
    (finProdFinEquiv.symm (finProdFinEquiv (i,l))).1))
      (finProdFinEquiv.symm (finProdFinEquiv (i,l))).2=_
  rw [Equiv.symm_apply_apply]
theorem physicalOuterDistance :
    ∃ E:Finset Raw,E.card * 2^178≤Fintype.card Raw ∧
      ∀ w∉E,∀ x,x≠0 →
       (univ.filter fun j => rows parent.read (decode w) j x=0).card≤84121:=by
  obtain ⟨B,hB,h⟩:=setup parent.read (interpolation parent) cardH
  refine ⟨B.image decode.symm,?_,?_⟩
  · rw [card_image_of_injective _ decode.symm.injective,Fintype.card_congr decode]
    exact hB
  intro w hw x hx
  exact h _ (fun hh => hw (mem_image.mpr ⟨decode w,hh,decode.symm_apply_apply w⟩)) x hx
end
end Lvm6.ProjectedCode.Outer
