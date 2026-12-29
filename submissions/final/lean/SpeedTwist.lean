import PrivateVerifier
open private Packed674.Unified.Terminal.Grid.tables Packed674.Unified.Terminal.Grid.tabRun
  Packed674.Unified.Terminal.Grid.tabRun_eq from SparseBank

namespace Packed674.Unified.Terminal.Grid.FaceTwist
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.Ring32 Lvm6.Ring
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

-- Split the additive 32-square map into sixteen independent byte lookups.
private def partR (x : UInt64) : FE2 := ⟨⟨x⟩,0⟩
private def partI (x : UInt64) : FE2 := ⟨0,⟨x⟩⟩
private def tableR := Packed674.Unified.Terminal.Grid.tables (fun x => frobFE2 32 (partR x))
private def tableI := Packed674.Unified.Terminal.Grid.tables (fun x => frobFE2 32 (partI x))
private def firstPower (x : FE2) := Packed674.Unified.Terminal.Grid.tabRun tableR x.re.val + Packed674.Unified.Terminal.Grid.tabRun tableI x.im.val

private theorem frobAdd (a b : FE2) : frobFE2 32 (a + b) = frobFE2 32 a + frobFE2 32 b := by
  apply FE2.toE2_injective
  rw [toE2_frobFE2,FE2.toE2_add,frobE2_add,FE2.toE2_add,toE2_frobFE2,toE2_frobFE2]

private theorem firstPower_eq : firstPower = frobFE2 32 := by
  have r (a b : UInt64) : partR (a ^^^ b) = partR a + partR b := by
    apply fe2_ext_val <;> simp [fe2_add_re_val,fe2_add_im_val,partR]
    rfl
  have i (a b : UInt64) : partI (a ^^^ b) = partI a + partI b := by
    apply fe2_ext_val <;> simp [fe2_add_re_val,fe2_add_im_val,partI]
    rfl
  funext x
  simp only [firstPower,tableR,tableI,Packed674.Unified.Terminal.Grid.tabRun_eq (fun z => frobFE2 32 (partR z)) (by intros; rw [r,frobAdd]),
    Packed674.Unified.Terminal.Grid.tabRun_eq (fun z => frobFE2 32 (partI z)) (by intros; rw [i,frobAdd]),← frobAdd]
  congr 1
  apply fe2_ext_val <;> simp [fe2_add_re_val,fe2_add_im_val,partR,partI,show (0 : FK).val = 0 by rfl]

def applyTwist (k : Nat) (x : FE2) := Nat.repeat firstPower k x

theorem applyTwist_eq : applyTwist = Packed674.twist := by
  unfold applyTwist Packed674.twist
  rw [firstPower_eq]
  rfl

end Packed674.Unified.Terminal.Grid.FaceTwist
