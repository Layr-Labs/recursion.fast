import ProjectedSample
import ProjectedECFFT
import ProjectedScales
import ProjectedCurvePhysical
import ProjectedCurveSectionBoxes
import ProjectedCrossingSumFinish

-- ProjectedSetup.lean
section
namespace Lvm6.ProjectedCode.Width25
open Finset Outer RecursionFast Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
variable {T:Type} [Field T] [Fintype T] [DecidableEq T]
private theorem avoid {α:Type} (A B:Finset α) (w:α) (hw:w∉B) (hs:A ⊆ B):w∉A :=
  fun h => hw (hs h)
theorem covered (P:Domain T) (w:Table T) (hw:w∉lowRank P∪highScore P)
    (y:Row→T) (S:Finset (Scalar T)) (hS:S.card=941) :
    ¬ ∀ x∈S,211977≤(univ.filter fun j => rows P w j x=y j).card:=by
  intro hx
  let e:Label ≃ ↥S:=(finCongr hS.symm).trans (Fintype.equivFinOfCardEq
    (Fintype.card_coe S)).symm
  have hs:failedList P ⊆ lowRank P∪highScore P:=split_list P (Width25.sample (H:=T))
  apply avoid (failedList P) (lowRank P∪highScore P) w hw hs
  rw [failedList,mem_filter_univ]
  refine ⟨y,fun i => (e i).val,
    Subtype.val_injective.comp e.injective,?_⟩
  exact fun i => hx _ (e i).property
private theorem budget {a b c d:ℕ} (ha:a * 2^174≤71*d)
    (hb:b * 2^197≤d) (hc:c * 2^178≤d) :
    (a+b+c) * 2^160≤d:=by
  have h₀:=(Nat.mul_le_mul_left a (show 2^160 * 73≤2^174 by decide)).trans ha
  have h₁:=(Nat.mul_le_mul_left b (show 2^160 * 73≤2^197 by decide)).trans hb
  have h₂:=(Nat.mul_le_mul_left c (show 2^160 * 73≤2^178 by decide)).trans hc
  rw [← mul_assoc] at h₀ h₁ h₂
  have hs (x y w z:Nat) (hx:x * 73≤71*z) (hy:y * 73≤z) (hw:w * 73≤z) :
      x + y + w≤z:=by omega
  rw [add_mul,add_mul]
  exact hs _ _ _ _ h₀ h₁ h₂
theorem reduce (P:Domain T) (hi:interp P) (hq:Fintype.card T=2^32)
    (hlow:(lowRank P).card * 2^174≤71 * Fintype.card (Table T))
    (hhigh:(highScore P).card * 2^197≤Fintype.card (Table T)) :
    ∃ E:Finset (Table T),E.card * 2^160≤Fintype.card (Table T) ∧
      ∀ w∉E,ProjectedCode.Scalar (rows P w) 211977 940 84121:=by
  obtain ⟨B,hB,h⟩:=setup P hi hq
  refine ⟨lowRank P∪highScore P∪B,?_,?_⟩
  · have he:=(card_union_le (lowRank P∪highScore P) B).trans
      (Nat.add_le_add_right (card_union_le _ _) _)
    exact (Nat.mul_le_mul_right _ he).trans (budget hlow hhigh hB)
  intro w hw
  obtain ⟨hwL,hwB⟩:=not_or.mp (mt mem_union.mpr hw)
  exact ⟨h _ hwB,covered P w hwL⟩
theorem reduceRaw
    (hlow:(lowRank parent.read).card * 2^174≤71 * Fintype.card (Table H))
    (hhigh:(highScore parent.read).card * 2^197≤Fintype.card (Table H)) :
    ∃ E:Finset Raw,E.card * 2^160≤Fintype.card Raw ∧
      ∀ w∉E,ProjectedCode.Scalar (rows parent.read (decode w)) 211977 940 84121:=by
  obtain ⟨B,hB,h⟩:=reduce parent.read (interpolation parent) cardH hlow hhigh
  refine ⟨B.image decode.symm,?_,?_⟩
  · rw [card_image_of_injective _ decode.symm.injective,Fintype.card_congr decode]
    exact hB
  exact fun w hw => h _ (fun hh => hw (mem_image.mpr ⟨decode w,hh,decode.symm_apply_apply w⟩))
end
end Lvm6.ProjectedCode.Width25
end

-- ProjectedPhysicalSetup.lean
section
namespace Lvm6.ProjectedCode.Width25
open Finset Quad.Tasks.Inner.Physical Outer
open scoped Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
open Quad.Tasks.OuterSetup.Geometry.EC in
private def curve {T G:Type} [Field T] [AddCommGroup G] {β:T}
    (C:Curve G β):Geometry.EC.Curve G β :=
  ⟨C.x,C.y,C.curve,C.inj,C.neg,C.add⟩
open Quad.Tasks.OuterSetup.Geometry.EC in
private theorem order {G:Type} [AddCommGroup G] {p:G}
    (ho:FullOrder p):Geometry.EC.FullOrder p :=
  ⟨ho.full,ho.half⟩
open Geometry.EC.SectionCuts in
private theorem affine:Affine H :=
  affine_of_prime_degree (fun k _ _ => prime_degree (AlgebraicClosure H) k)
open Quad.Tasks.OuterSetup.Geometry.EC in
private theorem unscaled:Geometry.estimate (OuterEnd.entry parent.toParent):=by
  letI:AddCommGroup (GroundGroup embed cardH) :=
    @WeierstrassCurve.Affine.Point.instAddCommGroup H _ (Binary.model (groundBeta embed cardH))
      (fun a b => Classical.propDecidable (a=b))
  exact @Geometry.EC.SectionCuts.estimate_of_affine H _ (GroundGroup embed cardH) _ _ _
    (@WeierstrassCurve.Affine.Point.instAddCommGroup H _ (Binary.model (groundBeta embed cardH))
      (fun a b => Classical.propDecidable (a=b))) _ _ _
    (curve (groundCurve embed cardH)) (order (groundOrder embed cardH))
    (groundTangent embed cardH) (groundBeta_ne embed cardH) cardH (fun _ => rfl) affine
theorem geometry:Geometry.estimate parent.read :=
  estimateScale parent.scale parent.nz (fun _ _ => rfl) unscaled
theorem independentRare :
    (highScore parent.read).card * 2^197≤Fintype.card (Table H) :=
  High.highScore_of_incidence _ (Geometry.high _ cardH geometry)
attribute [local irreducible] Fintype.card Finset.univ
theorem physicalRank :
    ∃ E:Finset Raw,E.card * 2^180≤Fintype.card Raw ∧
      ∀ ω∉E,∀ P:Fin 68090 ↪ Index,
        ¬ ∃ d:Fin 7→(Fin 65536→H),LinearIndependent H d ∧
          ∀ i j,rows parent.read (decode ω) (P j) (d i)=0:=by
  let T:=Short.bad parent.read
  refine ⟨T.image decode.symm,?_,?_⟩
  · rw [card_image_of_injective _ decode.symm.injective,Fintype.card_congr decode]
    exact Short.rare parent.read cardH geometry
  intro ω hw P hbad
  have hmem:decode ω∈T:=mem_filter.mpr ⟨mem_univ _,P,hbad⟩
  exact hw (mem_image.mpr ⟨_,hmem,decode.symm_apply_apply ω⟩)
end
end Lvm6.ProjectedCode.Width25
end

-- ProjectedCertificates.lean
section
namespace Lvm6.ProjectedCode.Width25
open Finset Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 3200
set_option maxHeartbeats 210000
attribute [local irreducible] Fintype.card Finset.univ
theorem lowRare :
    (lowRank parent.read).card * 2^174≤59 * Fintype.card (Table H) :=
  Low.lowRank_of_estimate _ Quad.Tasks.Inner.Physical.lift (interpolation parent) geometry
private theorem budgetFour {x y z w t:Nat} (hx:x * 2^174≤59*t)
    (hy:y * 2^197≤t) (hz:z * 2^178≤t) (hw:w * 2^180≤t) :
    (x+y+z+w)*2^168≤t:=by
  apply Nat.le_of_mul_le_mul_right _ (by decide:0 < 64)
  rw [mul_assoc,show 2^168 * 64=2^174 by decide,add_mul,add_mul,add_mul]
  have h (a:Nat) {b:Nat} (e:2^174≤2^b) (g:a*2^b≤t) :
      a*2^174≤t:=(Nat.mul_le_mul_left a e).trans g
  have hc:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx (h y (by decide) hy))
    (h z (by decide) hz)) (h w (by decide) hw)
  exact hc.trans (by omega)
def retained {T:Type} [Field T] (R:Rows T (2^22) 65536):Prop :=
  ∀ P:Fin 68090 ↪ Index,
    ¬ ∃ d:Fin 7→(Fin 65536→T),LinearIndependent T d ∧
      ∀ i j,R (P j) (d i)=0
private theorem combine {T:Type} [Field T] [Fintype T] [DecidableEq T]
    (P:Domain T) (hi:interp P) (hq:Fintype.card T=2^32) (hg:Geometry.estimate P)
    (hlow:(lowRank P).card * 2^174≤59 * Fintype.card (Table T))
    (hhigh:(highScore P).card * 2^197≤Fintype.card (Table T)) :
    ∃ A:Finset (Table T),A.card * 2^168≤Fintype.card (Table T) ∧
      ∀ u∉A,ProjectedCode.Scalar (rows P u) 211977 940 84121∧retained (rows P u):=by
  let L:=lowRank P
  let I:=highScore P
  let Z:=Short.bad P
  obtain ⟨B,hB,h⟩:=setup P hi hq
  let A:=L∪I∪B∪Z
  refine ⟨A,?_,?_⟩
  · have he:A.card≤L.card + I.card + B.card + Z.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right
       ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
    exact (Nat.mul_le_mul_right _ he).trans
      (budgetFour hlow hhigh hB (Short.rare _ hq hg))
  intro ω hv
  obtain ⟨hu,ht⟩:=not_or.mp (mt mem_union.mpr hv)
  obtain ⟨hl,hb⟩:=not_or.mp (mt mem_union.mpr hu)
  refine ⟨⟨h _ hb,covered _ _ hl⟩,?_⟩
  exact fun P hh => ht (mem_filter.mpr ⟨mem_univ _,P,hh⟩)
theorem physicalScalar :
    ∃ E:Finset Raw,E.card * 2^168≤Fintype.card Raw ∧
      ∀ ω∉E,ProjectedCode.Scalar (rows parent.read (decode ω)) 211977 940 84121 ∧
        retained (rows parent.read (decode ω)):=by
  obtain ⟨A,hA,h⟩:=combine parent.read (interpolation parent) cardH geometry lowRare independentRare
  refine ⟨A.image decode.symm,?_,?_⟩
  · rw [card_image_of_injective _ decode.symm.injective,Fintype.card_congr decode]
    exact hA
  exact fun ω hw => h _ (fun hh => hw (mem_image.mpr ⟨decode ω,hh,decode.symm_apply_apply ω⟩))
theorem physicalOuter :
    ∃ E:Finset Raw,E.card * 2^168≤Fintype.card Raw ∧
      ∀ ω∉E,retained (rows parent.read (decode ω)) ∧
        ∀ {F:Type} [DecidableEq F],∀ (b:F ≃ (Fin 4→H)) (s:ℕ),
          Whole (extend (rows parent.read (decode ω)) b s) 211977 940 84121:=by
  obtain ⟨E,hE,h⟩:=physicalScalar
  exact ⟨E,hE,fun ω hw => ⟨(h ω hw).2,fun b s => outer cardH (h ω hw).1 b s⟩⟩
end
end Lvm6.ProjectedCode.Width25
end
