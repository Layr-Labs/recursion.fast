import LinkBatch76
import Sponge76Execution
namespace Trial.Entry.Capture
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
open Lvm.KSponge Lvm6.Inner4Ary.Ty2
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Lvm.ASM
open scoped ENNReal Classical
namespace LinkFold
variable (z : Idx → E2) (f : ByteArray) (c : Digest) (r : Result)
def residual := column z c r.link (scalarDefect z f r)
def ready : Prop :=
  point r.core.wire.ry (view z f) = r.core.wire.value.toE2 ∧
  (linkEndpoint r.link).toE2 = endpoint z r.link ∧
  (∀ i < 6, (r.link.groups.getD i 0).toE2 =
    (linkConstant r.link (linkBlock i)).toE2 + row z r.link i) ∧
  c = stDigest (Sponge.rowState z 2487) ∧
  SpongeClaimsB 12 25 (Sponge.spongeColumn z) (Sponge.outWord z) (r.core.sp.1.dec,r.core.sp.2.dec)
private theorem cancel {x y : E2} (h : x+y=0) : x=y := by
  exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero y).symm)
theorem ready_of_zero (len : r.core.wire.ry.length = 21)
    (h : ∀ i < 12, residual z f c r i = 0)
    (sp : SpongeClaimsB 12 25 (Sponge.spongeColumn z) (Sponge.outWord z)
      (r.core.sp.1.dec,r.core.sp.2.dec))
    (bits_ok : Sponge.actualBits z r.core.wire.ry = r.core.wire.wEval.toE2) :
    ready z f c r := by
  refine ⟨scalar_sound z f r len bits_ok (h 0 (by decide)),cancel (h 1 (by decide)),?_,
    Sponge.digest_eq z c ?_,sp⟩
  · intro i hi
    have e := h (i+2) (by omega)
    simp only [residual,column,ite_eq_right (show i+2 ≠ 0 by omega),
      ite_eq_right (show i+2 ≠ 1 by omega),ite_eq_left (show i+2 < 8 by omega),
      Nat.add_sub_cancel,FE2.toE2_add,add_assoc] at e
    exact cancel e
  · intro i hi
    have e := h (i+8) (by omega)
    simp only [residual,column,ite_eq_right (show i+8 ≠ 0 by omega),
      ite_eq_right (show i+8 ≠ 1 by omega),ite_eq_right (show ¬i+8 < 8 by omega),
      Nat.add_sub_cancel,FE2.toE2_ofK,laneValue] at e
    exact (algebraMap K E2).injective (cancel e).symm
def fixedClaims :=
  SpongeClaimsB 12 25 (Sponge.spongeColumn z) (Sponge.outWord z) (r.core.sp.1.dec,r.core.sp.2.dec) ∧
  Sponge.actualBits z r.core.wire.ry = r.core.wire.wEval.toE2
def mixSpec (len : r.core.wire.ry.length = 21) :
    Spec (e2Sample 4)
      (fun _ => ¬ ready z f c r)
      (fun rho _ => ¬ (Columns14.Internal.batch (residual z f c r) rho = 0 ∧ fixedClaims z r))
      Params17BS.εIB_enn 0 0 := by
  let v := residual z f c r
  let C := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable C := fun _ _ _ => rfl
  have card : ∀ h, (C h).ncard ≤ 1 := fun _ => by simp [C]
  refine (doomE2SampleSpec (εmax := εS) (T := 0) st card (g := 4)
    (fun _ => (∀ i < 12, v i = 0) ∧ fixedClaims z r)
    (fun ρ _ => Packed674.Columns14.Internal.batch v ρ = 0 ∧ fixedClaims z r)
    (errG 4 11) ?_ batch_price).mono ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ h
    by_cases f : fixedClaims z r
    · exact (avgE_mono fun _ => indE_mono fun a => ⟨a.1,a.2.1⟩).trans
        (batch_escape v fun b => h ⟨b,f⟩)
    · simp [indE,f,avgE]
  · intro _ hd _ _ h
    exact hd (ready_of_zero z f c r len h.1 h.2.1 h.2.2)
  · intro _ _ hd h
    exact hd () (Set.mem_univ _) h
end LinkFold
end
end Trial.Entry.Capture
