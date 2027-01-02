import TensorFamily
import UnifiedGridSpec
import HiddenWire
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States inState)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
open scoped ENNReal
open Packed674.Compact.Matrix Lvm6.PhB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section
open Packed674.Columns14.Internal.Algebra
theorem guard_scale (r : List E2) (h : ∀ x ∈ r, x ≠ 0 ∧ x ≠ 1) : wireScale r ≠ 0 := by
  induction r with
  | nil => simp [wireScale]
  | cons x r ih =>
    obtain ⟨nz,one⟩ := h x (by simp)
    have ne : 1 + x ≠ 0 := fun e => one ((cancelTail _ _ _ (by rw [add_comm]; exact e :
      x + 1 = 0)).trans (zero_add _))
    exact mul_ne_zero (mul_ne_zero nz ne) (ih (fun u hu => h u (by simp [hu])))
attribute [local irreducible] functional Packed674.Columns14.Internal.Algebra.tensor
variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (cols : β → RawColumns) (es : List EntT) (fit : ∀ e ∈ es, e.x < 2^xVars)
variable (z : β → ℕ → K)
variable (wire : ∀ q g rx r, rx.length = xVars →
    eqCubeSumF r yVars (wireTerm es g rx r (z q)) [] =
      wireScale r * wBatchE g (rawValues (cols q) rx))
variable (a₁ a₂ : β → Weights) (F : β → List E2 → E2) (y : β → E2)
variable (linear : ∀ q, Linear (F q))
def finalRelation (p : HiddenEnd) (q : β) :=
  ∀ x b d : List E2, x.length = 23 → b.length = 15 → d.length = 15 →
    p.point = x ++ p.ry → p.weights = b ++ d →
    p.last = mixed 21 (a₂ q) d
      (fun t => Packed674.Columns14.Internal.Algebra.tensor (a₁ q) b x * F q (x++t))
      (Packed674.Columns14.Internal.Algebra.factor (bitsF 0 23) b x * y q) p.ry
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
include hst hcard fit wire linear
open Classical in
def hiddenJoinedSpec (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) :
    Spec (hiddenJoined es)
      (Doomed C fun q => RegionValidB 12 (col q) ∧ OutRel29 12 25 (col q) (Y q) ∧
        ZeroOnF (rawDelta (cols q)) [] xVars ∧ functional 23 (a₁ q) (fun r => functional 21 (a₂ q) (fun u => F q (r++u))) = y q ∧ R q)
      (fun p h => SpongeShapeB 12 p.sp ∧ p.ry.length = yVars ∧ p.groups.length = 6 ∧
        p.point.length = 44 ∧ p.weights.length = 30 ∧ p.point.drop 23 = p.ry ∧
        Doomed C (fun q => SpongeClaimsB 12 25 (col q) (Y q) p.sp ∧
          p.full = mleYE p.ry (embed (z q)) ∧ finalRelation a₁ a₂ F y p q ∧ R q) h) εS 0 0 := by
  let D := fun q => mitmDeltaB 12 (col q) (Y q)
  let G := fun q => rawDelta (cols q)
  let I := fun q => inState 12 (col q)
  let S := fun q => topStateOf 12 (col q) (Y q)
  unfold hiddenJoined
  let P := fun q => functional 23 (a₁ q) (fun r => functional 21 (a₂ q) (fun u => F q (r++u))) = y q ∧ R q
  refine ((startSpec D G P hst hcard).mono ?_
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun r => ?_
  · intro _ hd q hq h
    obtain ⟨v,m⟩ := valid_of_mitmDeltaB_zero 12 25 (col q) (Y q) (by decide) (by decide) h.1.2.1
    exact hd q hq ⟨v,m,h.2.2.1,h.1.2.2⟩
  by_cases hr : r.length = 27
  case neg => exact Spec.dead.mono (fun _ hp => hr hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  refine ((fiveSpec D G P hst hcard r).mono (fun _ hp => hp.2)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun tau => ?_
  by_cases ht : tau.length = 5
  case neg => exact Spec.dead.mono (fun _ hp => ht hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  have ha : (r.take 15).length = 15 := by simp [hr]
  have hy : ((r.drop 15).take 9).length = 9 := by simp [hr]
  have hτ : (r.take 15 ++ tau).length = xVars := by rw [List.length_append,ha,ht]
  let F₁ := fun q r => functional 21 (a₂ q) (fun u => F q (r++u))
  have l₁ : ∀ q, Linear (F₁ q) := fun q => conditional_linear _ (linear q) _ _
  refine ((hiddenGateStageSpec cols hst hcard R a₁ F₁ y l₁ (fun q => statesOfB (I q) 2) S
    (r.take 15) tau ((r.drop 15).take 9) (r.drop 24) ha ht hy).mono ?_
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun t => ?_
  · intro _ hp q hq h
    have ep := mixed_start 23 (a₁ q) (r.take 15) (F₁ q) (y q) (by rw [ha]; decide)
    rw [← h.2.2.1] at ep
    have nz := guard_scale _ h.2.2.2.1
    have ey := (cancelTail _ _ _ ((mul_eq_zero.mp ep.symm).resolve_left nz)).trans (zero_add _)
    refine hp.2 q hq ⟨hτ.le,?_,hr.le,mitmDeltaB_zeroOn 12 (by decide) (col q) (Y q) hr h.1,ey,h.2.2.2.2⟩
    intro i hi
    rw [hτ,Nat.sub_self,pow_zero,Nat.lt_one_iff] at hi
    rw [hi]
    unfold G
    rw [← rawCube (cols q) hτ]
    exact h.2.1.symm
  by_cases hs : ClaimShapeB 12 t.layer
  case neg => exact Spec.dead.mono (fun _ hp => hs hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases he : ClaimShapeB 12 t.endpoint
  case neg => exact Spec.dead.mono (fun _ hp => he hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases hx : t.rx.length = xVars
  case neg => exact Spec.dead.mono (fun _ hp => hx hp.2.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases hv : t.abc.length = 3
  case neg => exact Spec.dead.mono (fun _ hp => hv hp.2.2.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases hn : t.firstPoint.length = 23
  case neg => exact Spec.dead.mono (fun _ hp => hn hp.2.2.2.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  let F₂ := fun q u => Packed674.Columns14.Internal.Algebra.tensor (a₁ q) (r.take 15) t.firstPoint * F q (t.firstPoint++u)
  let y₂ := fun q => Packed674.Columns14.Internal.Algebra.factor (bitsF 0 23) (r.take 15) t.firstPoint * y q
  have l₂ : ∀ q, Linear (F₂ q) := by
    intro q pre post
    simpa only [F₂,List.append_assoc] using (linear q (t.firstPoint++pre) post).const_mul
      (Packed674.Columns14.Internal.Algebra.tensor (a₁ q) (r.take 15) t.firstPoint)
  let B := fun q => ClaimTrueB (S q) 12 t.endpoint ∧ R q
  let A := fun q => ClaimTrueB (statesOfB (I q) 2) 12 t.layer ∧ t.partialValue = functional 21 (a₂ q) (F₂ q) + y₂ q ∧ B q
  refine ((gammaSpec (keepStable hst A) (keepBound hcard A) t.abc
    (fun q => rawValues (cols q) t.rx) hv (fun q => by simp [rawValues])).mono
    (fun _ hp q hq h => hp.2.2.2.2.2.2 q hq.1 ⟨hq.2.1,hq.2.2.2.1,h,by
      have e := hq.2.2.1
      have val : functional 21 (a₂ q) (F₂ q) =
          Packed674.Columns14.Internal.Algebra.tensor (a₁ q) (r.take 15) t.firstPoint * F₁ q t.firstPoint :=
        scale_functional 21 (a₂ q) _ (fun u => F q (t.firstPoint++u))
      rw [val] at e
      exact e,hq.2.2.2.2⟩)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun g => ?_
  refine ((hiddenMatrixStageSpec es fit z a₂ F₂ y₂ l₂ hst hcard B
    (fun q => statesOfB (I q) 3) t g hs hx).mono
    (fun _ hp q hq h => hp q ⟨hq,(claimTrueB_round (I q) (d := 2) (by decide) 12 t.layer).2 h.1,
      h.2.2.1,h.2.2.2.2⟩ (mul_left_cancel₀ h.2.2.2.1 (h.2.1.trans (wire q g t.rx t.layer.point hx))))
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun m => ?_
  by_cases hm : ClaimShapeB 12 m.layer
  case neg => exact Spec.dead.mono (fun _ hp => hm hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases hry : m.ry.length = yVars
  case neg => exact Spec.dead.mono (fun _ hp => hry hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases hg : m.groups.length = 6
  case neg => exact Spec.dead.mono (fun _ hp => hg hp.2.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  let U := fun q => m.full = mleYE m.ry (embed (z q)) ∧
    m.finalValue = mixed 21 (a₂ q) t.layer.point (F₂ q) (y₂ q) m.ry ∧ B q
  refine ((layerSpecMulti (T := 0) hst hcard U (fun q => statesOfB (I q) 4)
      3 12 (by decide) m.layer hm errG_c4B).mono
    (fun _ hp => Doomed.mono hp.2.2.2 fun q h =>
      ⟨(claimTrueB_round (I q) (d := 3) (by decide) 12 m.layer).2 h.1,h.2⟩)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun bot => ?_
  by_cases hb : ClaimShapeB 12 bot
  case neg => exact Spec.dead.mono (fun _ hp => hb hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  refine ((e2ReadSpec (T := 0) hst
    (fun q => ClaimTrueB (statesOfB (I q) 4) 12 bot ∧ U q) zero_le).mono
    (fun _ hp => hp.2) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun bits => ?_
  refine (Spec.ret _).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  intro _ hd
  have sz : t.layer.point.length = 15 := hs.1
  refine ⟨⟨hb,he⟩,hry,hg,?_,?_,?_,Doomed.mono hd fun q h =>
    ⟨h.1.1,h.2.1,h.2.2.1 t.firstPoint (r.take 15) t.layer.point hn ha sz rfl rfl,h.1.2,h.2.2.2⟩⟩
  · change (t.firstPoint ++ m.ry).length = 44
    rw [List.length_append,hn,hry]; rfl
  · change (r.take 15 ++ t.layer.point).length = 30
    rw [List.length_append,ha,sz]
  · change (t.firstPoint ++ m.ry).drop 23 = m.ry
    rw [← hn,List.drop_left]
end
end Packed674.Shared
end
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States inState)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
open scoped ENNReal
open Packed674.Compact.Matrix Lvm6.PhB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section
open Packed674.Columns14.Internal.Algebra
variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (es : List EntT) (fit : Fits es) (z : β → ℕ → K)
variable (a₁ a₂ : β → Weights) (F : β → List E2 → E2) (y : β → E2)
variable (linear : ∀ q, Linear (F q))
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
include hst hcard fit linear
open Classical in
def tableSpec (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) :
    Spec (hiddenJoined es)
      (Doomed C fun q => RegionValidB 12 (col q) ∧ OutRel29 12 25 (col q) (Y q) ∧
        ZeroOnF (rawDelta (table es (z q))) [] xVars ∧ functional 23 (a₁ q) (fun r => functional 21 (a₂ q) (fun u => F q (r++u))) = y q ∧ R q)
      (fun p h => SpongeShapeB 12 p.sp ∧ p.ry.length = yVars ∧ p.groups.length = 6 ∧
        p.point.length = 44 ∧ p.weights.length = 30 ∧ p.point.drop 23 = p.ry ∧
        Doomed C (fun q => SpongeClaimsB 12 25 (col q) (Y q) p.sp ∧
          p.full = mleYE p.ry (embed (z q)) ∧ finalRelation a₁ a₂ F y p q ∧ R q) h) εS 0 0 := by
  exact hiddenJoinedSpec (fun q => table es (z q)) es (fun e he => (fit e he).2.1)
    z (fun q => table_wire fit (z q)) a₁ a₂ F y linear hst hcard R col Y
end
end Packed674.Shared
end
