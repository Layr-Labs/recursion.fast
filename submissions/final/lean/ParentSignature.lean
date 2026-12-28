import ParentSponge

-- Specialize the UnifiedSignature and SparsePack009 packet checks to the
-- additional terminal Keccak row. Earlier input rows are unchanged.
namespace Packed674.Shared.PrivateGrid
open Packed674.Unified Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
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


variable {q : Stack} {v : Nat → FK}

theorem prior_message (q : Stack) (r : Nat) (hr : r < 2501) :
    message q r = msg q r := by
  funext l
  simp only [message,ite_eq_right (show r ≠ 2501 by omega)]

theorem prior_row (s : parentSponge q) (r : Nat) (hr : r < 449) :
    BlockPerm (xorMsg (if 400 ≤ r ∧ r < 431 then st q (2052+r-1) else zeroSt)
      (Lvm.KG.msgBytes (msg q) (2052+r))) (st q (2052+r)) := by
  have h := Lvm.KG.row_perm 12 _ _ _ _ (relation s) (i := 2052+r) (by omega)
  have hc : cont (2052+r) = true ↔ 400 ≤ r ∧ r < 431 := by
    simp only [cont,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have eq : Lvm.KG.msgBytes (message q) (2052+r) = Lvm.KG.msgBytes (msg q) (2052+r) := by
    funext j
    rw [Lvm.KG.msgBytes,prior_message q _ (by omega)]
    rfl
  simpa only [Lvm.KG.prevState,hc,st,eq] using h

theorem parent_sig_inputs (s : parentSponge q) (h : SignatureCells q v) :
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
    apply Lvm6.QK.W.digAt_of_cells6 (Yt := Placement.Y q) (i := 2052 + r)
    simpa only [Placement.Y, show 2052 + r < 2560 by omega, ↓reduceIte] using h.y r hr
  have single : ∀ r < 449, ¬ (400 ≤ r ∧ r < 431) →
      OneHash v (fun l => sigI4.xs + 17*r+l) (sigI4.ys + 4*r) := by
    intro r hr hn
    have hw := prior_row s r hr
    rw [ite_eq_right hn] at hw
    exact ⟨_, by rw [hx _ _ hr]; exact hw, dy r hr⟩
  refine ⟨fun r hr => single r (by omega) (by omega), ?_, fun t ht => ?_,
    single 447 (by decide) (by decide), single 448 (by decide) (by decide)⟩
  · refine ⟨fun u => if u = 0 then zeroSt else st q (2052 + (399+u) - 1),
      fun u => st q (2052 + (399+u)), rfl, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · have hw := prior_row s (399+u) (by omega)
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


open Lvm.KG
open Emit (plan)
variable {M : Mem} {pub : Nat → K}
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

theorem prior_byte (c : Cells M q pub) {p : Nat} (hp : p < 279072) :
    msgBytes (message q) (p/136) (p%136) = (wordsBytes (wsOf M)).getD p 0 := by
  rw [← message_byte c hp,msgBytes,prior_message q _ (by omega)]
  rfl

theorem parent_trace_digest (s : parentSponge q) (c : Cells M q pub) (facts : TraceFacts (wsOf M)) :
    Lvm.KSponge.stDigest (st q 2051) = traceDigest (decode6 plan (wsOf M)) := by
  have hin : ∀ i, 0 < i → i < Lvm.KSponge.nBlk 279000 → cont i = true := by
    intro i hi hu
    change i < 2052 at hu
    simp [cont, show 1 ≤ i by omega, hu]
  refine traceDigest_of_KS 12 (parentColumn q) _ _ _ (relation s) 279000 (by decide) hin ?_ _ ?_
  · intro p h1 h2
    change p < 279072 at h2
    rw [show p / RecursionFast.Keccak.rate = p / 136 from rfl,
        show p % RecursionFast.Keccak.rate = p % 136 from rfl, prior_byte c h2]
    exact facts.pad p h1 h2
  · rw [← facts.encoded]
    have hsz : 279000 ≤ (wordsBytes (wsOf M)).length := by
      rw [wordsBytes_length, wsOf_length]
      decide
    refine List.ext_getElem (by rw [Lvm.KSponge.streamOf_length, List.length_take]; omega) fun p h1 h2 ↦ ?_
    have hp : p < 279000 := by rw [Lvm.KSponge.streamOf_length] at h1; exact h1
    simp only [Lvm.KSponge.streamOf, List.getElem_ofFn, List.getElem_take]
    rw [show p / RecursionFast.Keccak.rate = p / 136 from rfl,
      show p % RecursionFast.Keccak.rate = p % 136 from rfl, prior_byte c (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem parent_signature_inputs (s : parentSponge q) (c : Cells M q pub) (facts : TraceFacts (wsOf M)) :
    SigKSin sigI4 M.k ∧ digAt M.k sigI4.md = traceDigest (decode6 plan (wsOf M)) := by
  have h : SignatureCells q M.k := ⟨c.x,c.y,c.md⟩
  exact ⟨parent_sig_inputs s h, (md_eq h).trans (parent_trace_digest s c facts)⟩

end Packed674.Shared.PrivateGrid
