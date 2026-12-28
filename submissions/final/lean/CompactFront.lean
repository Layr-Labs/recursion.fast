import CompactBatch
import UnifiedGridSpec
import Batteries.Tactic.OpenPrivate

namespace Packed674.Unified.Terminal.Grid.Compact
open Lvm.Typed Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Placement Batch Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Finset
open Packed674.Compact.Matrix
open Packed674.Halving Packed674.Compact.Batch
open scoped ENNReal Classical
open private Packed674.Unified.Terminal.Batch.frobMu_escape from SparsePack010
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 50000

variable (sp : KClaim E2 × KClaim E2) (o : Wire.Result) (μ : E2)

def incoming := target false sp.1 + μ * target true sp.2 + (μ*μ) * o.eval.wEval

def weight (k : Fin 32) (pt : List E2) :=
  physicalWeight false sp.1 k pt + invFrobE2 k.val μ * physicalWeight true sp.2 k pt +
    invFrobE2 k.val (μ*μ) * planeWeight (2^21) o.eval.ry k pt

def terms (s : Stack) (k : Fin 32) :=
  ∑ j : Fin (2^21), weight sp o μ k (boolPt 21 j) * ofK2 (s j)

theorem terms_eq (s : Stack) (low : ∀ i < 2^21, s i ∈ Lvm6.Subfield32.low)
    (hs : KBB.SpongeShapeB 12 sp) :
    value σ (terms sp o μ s) (2^5) (initial (incoming sp o μ)) =
      actual false sp.1 s + μ * actual true sp.2 s +
        (μ*μ) * atPoint (2^21) o.eval.ry (bits s) := by
  rw [show (2:Nat)^5 = 32 by decide,start,← weight_sum _ _ hs.1 s low,
    ← weight_sum _ _ hs.2 s low,← plane_sum s low, mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  unfold claim
  apply sum_congr rfl
  intro k _
  change frobE2 k.val (terms sp o μ s k) = _
  unfold terms weight
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,frobE2_add,frobE2_mul,frobE2_invFrobE2]

def combine (x : Hdr) (a : State E2) : StackClaim6 :=
  (fun pt => (∑ k, a.weights k * weight sp o μ k pt) + (scalar x o).1 pt,
   a.target + (scalar x o).2)

theorem combine_closed (x : Hdr) (a : State E2) (s : Stack)
    (ok : (combine sp o μ x a).Holds 21 s) :
    closed (fun _ : Unit => terms sp o μ s) (fun _ => sdef 21 (scalar x o) s) a () := by
  unfold StackClaim6.Holds combine at ok
  simp only [add_mul,sum_mul,sum_add_distrib] at ok
  rw [sum_comm] at ok
  unfold closed terms sdef
  simp only [mul_sum,ofK2,mul_assoc] at ok ⊢
  rw [← add_sub_assoc,ok,add_sub_cancel_right]

def finish (x : Hdr) : VerifierProgram StackClaim6 :=
  e2Sample 2 >>= fun r =>
    Packed674.Compact.Batch.program 5 (initial (incoming sp o r)) >>= fun a =>
      pure (combine sp o r x a)

theorem coin : ((1 : ℕ) : ℝ≥0∞) * errG 1 1 + 0 ≤ Lvm.ASM.εS :=
  errG_le_εS (by unfold grpEps epsS; norm_num)

attribute [local irreducible] actual atPoint scalar terms in
def finishSpec (x : Hdr) (s : Stack) (low : ∀ i < 2^21, s i ∈ Lvm6.Subfield32.low)
    (hs : KBB.SpongeShapeB 12 sp) :
    Spec (finish sp o x)
      (fun _ => ¬ (o.valid (publicWords x) s ∧ claims s sp))
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 := by
  let C := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable C := fun _ _ _ => rfl
  have card : ∀ h, (C h).ncard ≤ 1 := fun _ => by simp [C]
  let R := fun _ : Unit => (scalar x o).Holds 21 s
  let stk := fun _ : Unit => s
  unfold finish
  refine ((doomE2SampleSpec (εmax := Lvm.ASM.εS) (T := 0) st card (g := 2)
    (fun q => (actual false sp.1 s = target false sp.1 ∧
      actual true sp.2 s = target true sp.2 ∧
      atPoint (2^21) o.eval.ry (bits s) = o.eval.wEval) ∧ R q)
    (fun r q => (actual false sp.1 s + r * actual true sp.2 s +
      (r*r) * atPoint (2^21) o.eval.ry (bits s) = incoming sp o r) ∧ R q)
    (errG 2 2) (Packed674.Unified.Terminal.Batch.frobMu_escape sp o.eval stk R)
    (errG_le_εS (by unfold grpEps epsS; norm_num))).mono
    (fun _ hp _ _ h => ?_) (fun _ _ h => h) Params17BS.eps25_le_εIB le_rfl le_rfl).bind' fun r => ?_
  · obtain ⟨⟨b,t,w⟩,ty⟩ := h
    apply hp
    refine ⟨scalar_sound x o s w ty,?_⟩
    unfold actual target at b t
    exact ⟨(sub_left_inj.mp b).symm,(sub_left_inj.mp t).symm⟩
  refine ((Packed674.Compact.Batch.spec st card coin (fun _ => terms sp o r s)
    (fun _ => sdef 21 (scalar x o) s) 5 (initial (incoming sp o r))).mono
    (fun _ hp q hq h => hp q hq ?_) (fun _ _ h => h) Params17BS.eps25_le_εIB le_rfl le_rfl).bind'
      fun a => ?_
  · exact (Spec.ret (Post := fun out _ => ¬ out.Holds 21 s) (combine sp o r x a)).mono
      (fun _ h ok => h () (Set.mem_univ _) (combine_closed sp o r x a s ok))
      (fun _ _ h => h) le_rfl le_rfl le_rfl
  · change value σ (terms sp o r s) (2^5) (initial (incoming sp o r)) = incoming sp o r ∧ sdef 21 (scalar x o) s = 0 at h
    rw [terms_eq sp o r s low hs] at h
    simp only [R]
    constructor
    · exact h.1
    · exact (holds_iff_sdef 21 (scalar x o) s).mpr h.2

variable (cols : Columns)
def good (ly : Lay) (x : Hdr) (s : Stack) :=
  matrix x ∧ Placement.Sponge s ∧ Ty.WiringRelE Packed674.Unified.Terminal.program ly (restore cols (Placement.view s (publicWords x)))

def sponge (ly : Lay) (x : Hdr) (s : Stack) :
    Spec SPB.spongeBodyB (fun _ => ¬ good cols ly x s)
      (fun sp _ => KBB.SpongeShapeB 12 sp ∧ ¬ (claims s sp ∧
        Ty.WiringRelE Packed674.Unified.Terminal.program ly (restore cols (Placement.view s (publicWords x))) ∧ matrix x))
      Params17BS.εIB_enn 0 0 :=
  (KBB.spongeSpecMulti 12 25 (by decide) (by decide) (by decide)
    (fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl) (fun _ => by simp)
    (fun _ => Placement.column s) (fun _ => Placement.output s)
    (fun _ => Ty.WiringRelE Packed674.Unified.Terminal.program ly (restore cols (Placement.view s (publicWords x))) ∧ matrix x)).some.mono
    (fun _ hp _ _ ⟨mid,out,t,m⟩ => hp ⟨m,⟨mid,out⟩,t⟩)
    (fun _ _ hp => ⟨hp.1, hp.2 () (Set.mem_univ _)⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

def typed (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars) (ly : Lay) (ok : ly.Ok Packed674.Unified.Terminal.program) (x : Hdr) (s : Stack) (sp : KClaim E2 × KClaim E2) :
    Spec (Wire.phaseOn (substitute cols (Ty.entsE Packed674.Unified.Terminal.program ly)))
      (fun _ => KBB.SpongeShapeB 12 sp ∧ ¬ (claims s sp ∧
        Ty.WiringRelE Packed674.Unified.Terminal.program ly (restore cols (Placement.view s (publicWords x))) ∧ matrix x))
      (fun o _ => ¬ (o.valid (publicWords x) s ∧ claims s sp ∧ matrix x))
      Params17BS.εIB_enn 0 0 :=
  (Wire.phaseSpecOn cols bound (C := fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl)
    (fun _ => by simp) (fun _ => s) (fun _ => claims s sp ∧ matrix x) ly ok (publicWords x)).mono
    (fun _ hp _ _ ⟨t,c,m⟩ => hp.2 ⟨c,t,m⟩)
    (fun _ _ hp => hp.2 () (Set.mem_univ _))
    Params17BS.eps25_le_εIB le_rfl le_rfl

def front (ly : Lay) (x : Hdr) : VerifierProgram StackClaim6 :=
  SPB.spongeBodyB >>= fun spongeClaims =>
  Wire.phaseOn (substitute cols (Ty.entsE Packed674.Unified.Terminal.program ly)) >>= fun result =>
  PhB.accProgBoth (iBdep x).Ti0.Q (iBdep x).Ti0.lay (iBdep x).Ti1.Q (iBdep x).Ti1.lay x.accIn >>= fun _ =>
  finish spongeClaims result x

def frontSpec (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
    (ly : Lay) (ok : ly.Ok Packed674.Unified.Terminal.program) (x : Hdr) (s : Stack)
    (low : ∀ i < 2^21, s i ∈ Lvm6.Subfield32.low) :
    Spec (front cols ly x) (fun _ => ¬ good cols ly x s)
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 :=
  (sponge cols ly x s).bind' fun sp =>
  if hs : KBB.SpongeShapeB 12 sp then
    (typed cols bound ly ok x s sp).bind' fun o =>
    (accumulator x s sp o).bind' fun _ =>
    finishSpec sp o x s low hs
  else Spec.dead.mono (fun _ hp => hs hp.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Packed674.Unified.Terminal.Grid.Compact
