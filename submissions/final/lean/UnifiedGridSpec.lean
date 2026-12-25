import SparsePack010

namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm.Typed
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable (x : Hdr) (s : Stack) (low : ∀ i < 2^21, s i ∈ Lvm6.Subfield32.low)

def accumulator (sp : KClaim E2 × KClaim E2) (o : Wire.Result) :
    Spec (PhB.accProgBoth (iBdep x).Ti0.Q (iBdep x).Ti0.lay (iBdep x).Ti1.Q (iBdep x).Ti1.lay x.accIn)
      (fun _ => ¬ (o.valid (publicWords x) s ∧ claims s sp ∧ matrix x))
      (fun _ _ => ¬ (o.valid (publicWords x) s ∧ claims s sp)) Params17BS.εIB_enn 0 0 :=
  (PhB.accSpecBoth (εmax := Params17BS.εIB_enn) (fun _ => ¬ (o.valid (publicWords x) s ∧ claims s sp))).mono
    (fun _ hp => or_iff_not_imp_left.mpr fun h h' => hp ⟨h'.1,h'.2,not_not.mp h⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl

include low in
def batch (sp : KClaim E2 × KClaim E2) (hs : KBB.SpongeShapeB 12 sp) (o : Wire.Result) :
    Spec (Batch.frobEndB sp o.eval)
      (fun _ => ¬ (o.valid (publicWords x) s ∧ claims s sp))
      (fun fb _ => (¬ (fb.Holds 21 s ∧ (scalar x o).Holds 21 s)) ∧ fb.Multiaffine 21)
      Params17BS.εIB_enn 0 0 :=
  ((Batch.frobEndSpecB (C := fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl)
    (fun _ => by simp) sp hs o.eval (fun _ => s) (fun _ => (scalar x o).Holds 21 s)
    (fun _ _ => low)).retInv (fun fb => fb.Multiaffine 21) (Batch.frobEndB_ma sp o.eval).ret).mono
    (fun _ hp _ _ ⟨⟨b,t,w⟩,ty⟩ => hp ⟨scalar_sound x o s w ty, by
      unfold Batch.actual Batch.target at b t
      exact ⟨(sub_left_inj.mp b).symm,(sub_left_inj.mp t).symm⟩⟩)
    (fun _ _ hp => ⟨hp.1 () (Set.mem_univ _),hp.2⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

include low in
def ring (o : Wire.Result) (fb : FrobBundle32) (ok : fb.Multiaffine 21) :
    Spec (ProgB.ringPhaseB P17B fb [scalar x o])
      (fun _ => (¬ (fb.Holds 21 s ∧ (scalar x o).Holds 21 s)) ∧ fb.Multiaffine 21)
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 :=
  (ringSpecBH P17B fb [scalar x o] (by exact (show 2 ≤ 4 by decide)) ok
    (fun c hc => (List.mem_singleton.mp hc).symm ▸ scalar_ma x o)
    (fun _ => {s}) (fun _ => True) (fun _ _ _ => rfl)
    (fun _ _ => ⟨Set.finite_singleton _,by rw [Set.ncard_singleton]; exact (show 1 ≤ 2527 by decide)⟩)).some.mono
    (fun _ hp => ⟨trivial,fun t ht ⟨⟨hb,hty⟩,_⟩ => hp.1 (by
      have : t = s := ht
      subst t
      exact ⟨hb,hty _ (List.mem_singleton_self _)⟩)⟩)
    (fun _ _ hp hx => hp.2 s (Set.mem_singleton _) ⟨hx,fun j => low _ j.isLt⟩)
    le_rfl le_rfl le_rfl

include low in
def frontSpec (ly : Lay) (ok : ly.Ok program) :
    Spec (front ly x)
      (fun _ => ¬ good ly x s)
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 :=
  (sponge ly x s).bind' fun sp =>
  if hs : KBB.SpongeShapeB 12 sp then
    (typed ly ok x s sp).bind' fun o =>
    (accumulator x s sp o).bind' fun _ =>
    (batch x s low sp hs o).bind' fun fb =>
    if hfb : fb.Multiaffine 21 then ring x s low o fb hfb
    else Spec.dead.mono (fun _ hp => hfb hp.2) (fun _ _ h => h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp => hs hp.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Packed674.Unified.Terminal.Grid
