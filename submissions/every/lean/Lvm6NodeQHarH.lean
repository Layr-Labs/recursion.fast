-- New for every H(0) (Δ6 step 3): the node circuit's families over an H(0) child re-execute the child's phases
-- (`node6EH_har`, the twin of `node6E_har`), and one build of the deployed H(0) circuit with its outputs
-- (`famQ6Ho`, the twin of `Lvm6NodeRun`'s `famQ6o`).
import Lvm6QKTreeHarH
import Lvm6NodeSlotsH
import Lvm6NodeRun

/-!
# The H(0) node families' HAR and one build of the H(0) circuit (DESIGN-D5 §8 step 3)

* **`node6EH_har`**: `node6E_har` at H(0): the tree gadget `treeG6H 18` at `aTreeH` re-executes `treeProgH 18` on
  `treeItemsH 18` (`treeHarH`, S4); the sponge caller at `aSpH` (`spHarMulti`); the link over the H(0) trace's
  `Bh = 2,967` blocks at `aLinkH` (`linkHar`, `Bh − 1 < 2^12` from `blocks_P17H`); the typed phases at `aTyH`
  (`ty6_har`).
* **`famQ6Ho lay`** (proof helper): `famQ6H lay`'s families in the same order with a `getPtr` before `Q_sig` and
  the outputs returned. `famQ6Ho_segs`: its segments are `famQ6H lay`'s; `progQ6H_eq_o`: `progQ6H lay` is
  `toProgramF nK 0 (famQ6Ho lay)`; `famQ6Ho_o`, `famQ6Ho_ps`, `famQ6Ho_so`: the outputs are `n6H lay p`'s,
  `pSH lay p` and `qsig6`'s at `pSH lay p`.
* **`famQ6H_parts`**: the H(0) families at their pointers (`famQ6_parts` at H(0)).
-/

set_option autoImplicit false

namespace Lvm6.Node

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK
open Lvm6.QD
open Lvm6.Ty (TInst6 typedProgE typedClaimsE phiVarsE PhiQE)
open Lvm6.K (treeProgH)
open Lvm6.KB (spCaller6Multi spItemsB)

variable {c : Ctx} {M : Mem}

/-- The H(0) link's block bound: `Bh − 1 = 2,966 < 2^12`. -/
theorem Bh_lt : Bh - 1 < 2 ^ 12 := by
  unfold Bh
  rw [Lvm6.Q.blocks_P17H.2.2]
  norm_num

/-- **The H(0) families re-execute the H(0) child's phases** (`node6E_har` at H(0)): with the gate on, where the
rows and gated assertions hold, the H(0) tree program, the sponge caller and the link over `Bh` blocks return on
every matching event list with grinds passing (outputs = the gadgets' cells), and `ty6_har`'s conclusion holds at
`aTyH`. -/
theorem node6EH_har (Ti : TInst6) (hok : Ti.Ok) (hlay : TyLayOk Ti) (L : Lvm.M3.Lay) (pubC : ℕ → Cell)
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (hain : ain.length = phiVarsE)
    (hown : own.length = phiVarsE) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (node6EH Ti pubC ain yIn own ownY gate) fun o ↦
      Runs M (layItems (treeItemsH 18) aTreeH) (treeProgH 18) (TreeRep M o.tree) ∧
      Runs M (layItems (spItemsB 12) aSpH) (spCaller6Multi 12) (SpRep M o.sp) ∧
      Runs M (layItems (linkItems 12) aLinkH) (ksLinkProgE2 12 10 (rowsBK2 Bh 3471 3936)) (LinkRep M o.link) ∧
      (accOut6 (ain.map (ev2 M), ev2 M yIn) (gdraws M (aA aTyH) 2) ((o.ty.zero.rx ++ o.ty.wire.ry).map (ev2 M))
          (scal M (aA aTyH + 20) (phiVarsE + 1)) (ev2 M (ld2 (aA aTyH + 20 + 2 * (phiVarsE + 1) + 1))) =
        (own.map (ev2 M), ev2 M ownY) ∧
      (PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY →
        Runs M (layItems tyItems aTyH)
          (typedProgE Ti L (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn))
          (fun out ↦ out = typedClaimsE Ti (o.ty.wire.ry.map (ev2 M)) (o.ty.wire.rv.map (ev2 M))))) := by
  unfold node6EH
  refine hsA_bind (treeHarH 18 (by norm_num) aTreeH gate c M hg) fun t ht ↦ ?_
  refine hsA_bind (spHarMulti 12 (by norm_num) aSpH gate c M hg) fun s hs ↦ ?_
  refine hsA_bind (linkHar 12 10 Bh 3471 3936 Bh_lt (by norm_num) (by norm_num) aLinkH gate c M hg)
    fun l hl ↦ ?_
  refine hsA_bind (ty6_har Ti hok hlay L pubC ain yIn own ownY hain hown aTyH gate hg) fun y hy ↦ ?_
  exact hsA_pure ⟨ht, hs, hl, hy⟩

end Lvm6.Node

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (qsig6)

/-- **The deployed H(0) circuit with its outputs** (proof helper; `famQ6H`'s families, same order, a `getPtr` before
`Q_sig`): `node6EH`'s cells, `Q_sig`'s pointer, `qsig6`'s outputs. -/
def famQ6Ho (lay : Lay) : BM FamOut :=
  node6EH (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC >>= fun o ↦
    layerLinkH >>= fun _ ↦ getPtr >>= fun ps ↦ qsig6 sigI sigIl sbC >>= fun so ↦
      sigLeafCopy6 dstC (sgC + 597) (pbC + 1) >>= fun _ ↦ ccGoH o lay ccbC gateC >>= fun _ ↦ pure ⟨o, ps, so⟩

/-- **`famQ6Ho` with its outputs dropped is `famQ6H`.** -/
theorem famQ6Ho_unit (lay : Lay) : (famQ6Ho lay >>= fun _ ↦ (pure () : BM Unit)) = famQ6H lay := by
  simp only [famQ6Ho, famQ6H, famRH, bm_bind_assoc, bm_pure_bind, bm_getPtr_bind, bm_bind_pure_unit]

theorem famQ6Ho_segs (lay : Lay) (p : Ptr) : (famQ6Ho lay p).2 = (famQ6H lay p).2 := by
  rw [← famQ6Ho_unit lay, bind_apply]
  simp only [pure_apply, List.append_nil]

/-- **The same H(0) program** (and blob). -/
theorem progQ6H_eq_o (lay : Lay) : progQ6H lay = Lvm.VF.toProgramF nK 0 (famQ6Ho lay) := by
  unfold progQ6H Lvm.VF.toProgramF
  rw [famQ6Ho_segs]

/-- `famQ6Ho`'s output, by steps along its binds (no evaluation of the families). -/
theorem famQ6Ho_out (lay : Lay) (p : Ptr) :
    (famQ6Ho lay p).1 = ⟨(n6H lay p).1, pSH lay p, (qsig6 sigI sigIl sbC (pSH lay p)).1⟩ := by
  unfold famQ6Ho
  rw [fst_bind, fst_bind, fst_bind]
  dsimp only [getPtr]
  rw [fst_bind, fst_bind, fst_bind]
  dsimp only [pure_apply]
  simp only [pSH, pLH, n6H, Ptr.adv_nil]

theorem famQ6Ho_ps (lay : Lay) (p : Ptr) : (famQ6Ho lay p).1.ps = pSH lay p := by
  rw [famQ6Ho_out]

theorem famQ6Ho_so (lay : Lay) (p : Ptr) : (famQ6Ho lay p).1.so = (qsig6 sigI sigIl sbC (pSH lay p)).1 := by
  rw [famQ6Ho_out]

theorem famQ6Ho_o (lay : Lay) (p : Ptr) : (famQ6Ho lay p).1.o = (n6H lay p).1 := by
  rw [famQ6Ho_out]

/-- **The H(0) families of the deployed circuit at their pointers** (`famQ6_parts` at H(0)). -/
theorem famQ6H_parts {c : Ctx} {M : Mem} {lay : Lay} {p : Ptr} (h : OkAt c M (famQ6H lay) p) :
    OkAt c M (n6H lay) p ∧ OkAt c M layerLinkH (pLH lay p) ∧
      OkAt c M (qsig6 sigI sigIl sbC) (pSH lay p) ∧ OkAt c M (sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) (pYH lay p) ∧
      OkAt c M (ccGoH (n6H lay p).1 lay ccbC gateC) (pCH lay p) := by
  obtain ⟨h1, h2⟩ := ok_bind' (m := n6H lay) (f := fun o ↦ famRH >>= fun _ ↦ ccGoH o lay ccbC gateC) h
  obtain ⟨h3, h4⟩ := ok_bind' (m := famRH) (f := fun _ ↦ ccGoH (n6H lay p).1 lay ccbC gateC) h2
  obtain ⟨h5, h6⟩ := ok_bind' (m := layerLinkH) (f := fun _ ↦
    (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h3
  obtain ⟨h7, h8⟩ := ok_bind' (m := qsig6 sigI sigIl sbC >>= fun _ ↦ pure ())
    (f := fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h6
  obtain ⟨h9, -⟩ := ok_bind' (m := qsig6 sigI sigIl sbC) (f := fun _ ↦ (pure () : BM Unit)) h7
  exact ⟨h1, h5, h9, h8, h4⟩

end Lvm6.Node.Dep
