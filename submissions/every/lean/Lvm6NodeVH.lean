-- New for every H(0) (Δ6 step 4): `node6V` on the deployed H(0) circuit from `NodeFacts6H` (`node6V_QH`, the twin of
-- `Lvm6NodeV`'s `node6V_Q`) and its child step (`node6V_layered_of_childH`, `SmallCapsSignedChild`'s at H(0)).
import Lvm6NodeFinDH
import Lvm6NodeV

/-!
# `node6VH` from the deployed H(0) circuit (Δ6 step 4, route D)

* **`childFromPhysicalH_layered`**: the H(0) child read off its physical trace is `layeredChildH`.
* **`node6V_layered_of_childH`** (`node6V_layered_of_child` at H(0)): if in node mode the tree relation and `rest`
  give an H(0) child on a signed stream (`LayerChildOkH`) whose physical trace the reader returns, and `σ_leaf`
  signs `traceDigest []`, then `Stmt.node6VH (fun _ ↦ layeredVSH typed ring whir) rest …`. The child's acceptance
  is S8′ (`Stmt.layeredChild_accH`), taken as a hypothesis: the leader's `layeredChild_acc` is proved, its H(0)
  statement is not yet.
* **`node6V_QH`** (`node6V_Q` at H(0)): `NodeFacts6H` gives the hypothesis of `node6V_layered_of_childH`
  (`famQ6H_link`, `signedChildDigestH`, `powLanes6H_of_rows`, `signedPowOKH`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

local notation "PH" => Lvm6.Q.planOfH Lvm6.P17H

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T

/-- **The H(0) child from its physical trace is the layered H(0) child** (`childFromPhysical_eq` at H(0)). -/
theorem childFromPhysicalH_layered (ws : List Word) (σ : Sig) :
    childFromPhysicalH (physicalTraceH ws) σ = layeredChildH ws σ := rfl

/-- **`node6VH` from the H(0) child** (`node6V_layered_of_child` at H(0)), given S8′. -/
theorem node6V_layered_of_childH (typed : Shape → Hdr → LeanVM.Protocol.Compile.VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → LeanVM.Protocol.Compile.VerifierProgram Bool)
    (rest : Hdr → Stack → Prop) (trOf : Stack → Trace) (σOf σlOf : Stack → Sig)
    (hacc : Stmt.layeredChild_accH)
    (h : ∀ x q, x.b = 1 → TreeOk q x.h → rest x q →
      (∃ ws, trOf q = physicalTraceH ws ∧ LayerChildOkH typed ring whir x.vk x.c' ws (σOf q)) ∧
        SigOk x.vk (traceDigest []) (σlOf q) = true) :
    Stmt.node6VH (fun _ => layeredVSH typed ring whir) rest (fun q => childFromPhysicalH (trOf q) (σOf q)) σlOf := by
  intro vk c x q hwf hok hvk hg
  rcases hwf.b_le with hb | hb
  · exact node6_leaf (layeredVSH typed ring whir) vk rest (fun q => childFromPhysicalH (trOf q) (σOf q)) σlOf
      ⟨hwf.1, hwf.2, hwf.3, hwf.4⟩ hok hb hg
  obtain ⟨⟨ws, traceEq, hchild⟩, hsl⟩ := h x q hb hg.1 hg.2
  subst hvk
  have hc : c = stmtOf x := of_decide_eq_true hok
  have hb0 : x.b ≠ 0 := by rw [hb]; decide
  rw [witOf6, if_neg hb0]
  have hR : Rel (accV (layeredVSH typed ring whir) x.vk) (leafStmt x.h x.n.toNat) (.leaf (blocksOf q)) := by
    refine ⟨by simp [length_blocksOfAt, leafCap], ?_⟩
    rw [length_blocksOfAt, treeOk_sound hg.1, hwf.n_eq]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, stmtOf, if_neg hb0, leafStmtF_eq, nodeStmtF_eq]
  · change accV (layeredVSH typed ring whir) x.vk x.c' (childFromPhysicalH (trOf q) (σOf q)) = true
    rw [traceEq, childFromPhysicalH_layered]
    exact hacc typed ring whir x.vk x.c' ws (σOf q) hchild
  · simp only [accV, accWith, Bool.and_eq_true, decide_eq_true_eq, SigOkF_eq, traceDigestF_eq]
    refine ⟨⟨⟨⟨?_, by simp⟩, by simp⟩, hsl⟩, ?_⟩
    · rw [WitnessSending.size_encode_leaf, length_blocksOfAt]
      norm_num
    · rw [V_encode _ hR]
      rfl

end Multiproof.SmallCaps

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.Node.Split
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

/-- **`node6VH` on the deployed H(0) circuit** (`node6V_Q` at H(0)), given S8′ (`Stmt.layeredChild_accH`). -/
theorem node6V_QH (typed : Lvm6.Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Lvm6.Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Lvm6.Shape → StackClaim6 → VerifierProgram Bool)
    (rest : Hdr → Stack → Prop) (trOf : Stack → Trace) (σOf σlOf : Stack → Sig)
    (hacc : Stmt.layeredChild_accH)
    (h : ∀ x q, x.b = 1 → TreeOk q x.h → rest x q → NodeFacts6H typed ring whir trOf σOf σlOf x q) :
    Stmt.node6VH (fun _ ↦ layeredVSH typed ring whir) rest (fun q ↦ childFromPhysicalH (trOf q) (σOf q)) σlOf := by
  refine node6V_layered_of_childH typed ring whir rest trOf σOf σlOf hacc fun x q hb ht hr ↦ ?_
  obtain ⟨Ti, L, pw, p, ws, N, B, ks, Yl, Mx, X, hQ, hwf, htw, hE3, hok, hrd, hg, hin, hwl, hinj, hN, hNs,
    hinj', hfl, hks, hbits, hfl', hksL, hbitsL, hProj, hrows, hB, hout, hlink, hBL, hM, hmd, hdec, hvk, hcL, htr, hσ,
    hσl⟩ := h x q hb ht hr
  have hQ' : Ti.Q = Lvm.VF.toProgramF nK 0 (famQ6H Ti.lay) := hQ
  have hOk : OkAt (ctxOf Ti.Q) (memTi Ti L pw p) (famQ6H Ti.lay) ⟨nK, 0⟩ :=
    segs_of_tgoodE (famQ6H Ti.lay) nK 0 Ti L pw p hQ' hwf htw hE3 hok hrd hg
  have hl := famQ6H_link hOk hin hProj hwl.ge hinj hN hNs hinj' hfl hks hbits hfl' hksL hbitsL
  have size : hashedLen6 PH ≤ 8*ws.length := by rw [rawStreamSizeH, hwl]; decide
  have physSize : hashedLen6 signedPlanH ≤ 8*ws.length := by
    rw [signedGeometryH, ← rawStreamSizeH]; exact size
  have hpow := powLanes6H_of_rows hrows (fun j hj ↦ hin.stream j hj) size hwl.le
  have geom : B = Lvm.KSponge.nBlk (hashedLen6 signedPlanH) := by
    rw [signedGeometryH, ← rawStreamSizeH]; exact hBL
  have hd := signedChildDigestH (I := sigI) hl.1 (by simpa [wordsBytes_length] using physSize)
    hB hout hlink geom hM hmd
  have hs := hl.2.2.1
  rw [hd, hvk, ← hσ] at hs
  have hh := hl.2.1
  rw [physicalPlanH_eq, ← physicalTraceH, ← signedChildHeaderH, hvk, hcL] at hh
  have hhLink := hl.1.2.1
  rw [hcL] at hhLink
  have logical : LinkOk6 PH x.c' (semanticTraceH ws) := by
    rw [planOfH_P17H_eq]; exact hhLink
  rw [hvk] at hdec
  refine ⟨⟨ws, htr, ⟨physSize, logical, hh, signedPowOKH physSize hpow, hdec, hs⟩⟩, ?_⟩
  have hRight := hl.2.2.2
  rw [hσl, ← hvk]
  exact hRight

end Lvm6.Node.Dep
