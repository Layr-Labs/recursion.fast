import UnifiedSponge
import Lvm6NodeBThm
namespace Packed674.Unified.Terminal.Placement
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm.Bits Lvm.BitsTab Lvm.Wots Lvm.KSponge
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Ty (TInst6 WiringRelE NoE3 wiringRelE_iff)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext
open Lvm6.SPB Lvm6.Tower32 Lvm6.Inner4Ary.Node Lvm6.NodeB
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000


structure SignatureCells (q : Stack) (v : Nat → FK) : Prop where
  x : ∀ r < 449, ∀ l < 17,
    v (sigI4.xs + 17*r+l) = FK.ofBF64 (msg q (2052+r) l)
  y : ∀ r < 449, ∀ l < 4,
    v (sigI4.ys + 4*r+l) = FK.ofBF64 (unpackStack32 q (yAddr (2052+r) l))
  md : ∀ l < 4, v (sigI4.md+l) = FK.ofBF64 (unpackStack32 q (yAddr 2051 l))

variable {q : Stack} {v : Nat → FK}

theorem md_eq (h : SignatureCells q v) :
    digAt v sigI4.md = stDigest (st q 2051) := by
  apply Lvm6.QK.W.digAt_of_cells6 (Yt := Y q) (i := 2051)
  exact h.md

theorem sig_inputs (s : Sponge q) (h : SignatureCells q v) :
    SigKSin sigI4 v := by
  have hx : ∀ a r, r < 449 →
      xorMsg a (laneByte (lanesW v fun l => sigI4.xs + 17*r+l)) =
        xorMsg a (Lvm.KG.msgBytes (msg q) (2052 + r)) := by
    intro a r hr
    have e : rateArr (laneByte (lanesW v fun l => sigI4.xs + 17*r+l)) =
        rateArr (Lvm.KG.msgBytes (msg q) (2052 + r)) := by
      unfold rateArr
      refine congrArg Array.ofFn (funext fun j => ?_)
      have hj : j.val < 136 := j.2
      simp only [laneByte, lanesW, Lvm.KG.msgBytes, h.x r hr (j.val / 8) (by omega)]
      rfl
    simp only [xorMsg, e]
  have dy : ∀ r < 449, digAt v (sigI4.ys + 4*r) = stDigest (st q (2052 + r)) := by
    intro r hr
    apply Lvm6.QK.W.digAt_of_cells6 (Yt := Y q) (i := 2052 + r)
    simpa only [Y, show 2052 + r < 2560 by omega, ↓reduceIte] using h.y r hr
  have single : ∀ r < 449, ¬ (400 ≤ r ∧ r < 431) →
      OneHash v (fun l => sigI4.xs + 17*r+l) (sigI4.ys + 4*r) := by
    intro r hr hn
    have hw := sig_row s r hr
    rw [ite_eq_right hn] at hw
    exact ⟨_, by rw [hx _ _ hr]; exact hw, dy r hr⟩
  refine ⟨fun r hr => single r (by omega) (by omega), ?_, fun t ht => ?_,
    single 447 (by decide) (by decide), single 448 (by decide) (by decide)⟩
  · refine ⟨fun u => if u = 0 then zeroSt else st q (2052 + (399+u) - 1),
      fun u => st q (2052 + (399+u)), rfl, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · have hw := sig_row s (399+u) (by omega)
      rw [hx _ _ (by omega)]
      dsimp only
      by_cases h0 : u = 0
      · rw [ite_eq_left h0]
        rwa [ite_eq_right (by omega)] at hw
      · rw [ite_eq_right h0]
        rwa [ite_eq_left (by omega)] at hw
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact congrArg (st q) (by omega)
    · exact dy 430 (by decide)
  · rw [show sigI4.yc + 4*(t+1) = sigI4.ys + 4*(431+t) by simp only [sigI4]; omega]
    exact single _ (by omega) (by omega)

end Packed674.Unified.Terminal.Placement
