-- New for every H(0) (Δ6 step 4, route D): the H(0) node's decision from its phase runs. `dec_of_runs` and
-- `dec_of_split` at H(0): the H(0) tree program `treeProgH 18`, the sponge link over `Bh` blocks, the shape `P17H`
-- and its header view `hdrOf6H`. The generic `afterV` lemmas and `replay_prog6` are the leader module's.
import Lvm6NodeChildOk
import Lvm6NodeSplitH

/-!
# The H(0) decision from the phase runs (Δ6 step 4)

A copy of `Lvm6NodeChildOk`'s decision part and of `Lvm6NodeSplit`'s `dec_of_split` with the H(0) renames
(`P17` → `P17H`, `treeItems` → `treeItemsH`, `K.treeProg` → `K.treeProgH`, `aTree`/`aSp`/`aLink`/`aTy` → their `H`
forms, `3021` → `Bh`, `SP.spongePhase6` → `SP.spongePhaseH`, `toV` → `toVH`, `F6 (phases6 …)` → `F6H …`).

* **`treeProgS6H_P17H`**, **`spongePhaseH_atP17H`**: at `P17H` the H(0) tree and sponge phases are their bodies.
* **`tree_afterVH`**, **`sponge_afterVH`**, **`typed_afterVH`**: a phase that `Runs` on its H(0) slots returns on
  the matching values.
* **`hdrOf6H`**: the header view `F6H` replays `prog6H` at.
* **`dec_of_runsH`**: the decision `F6H … P17H vk π acc` from the runs of `node6EH_har`, with the same named
  hypotheses as `dec_of_runs` (the value split, the commitment phase, CC's tail).
* **`dec_of_splitH`**: with the split and the commitment discharged (`split_accH`, `split6H`, `hc6H`).
-/

set_option autoImplicit false

namespace Lvm6.Node

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK Lvm6.QK.W Lvm.QSig Lvm.QLink

/-! ## The H(0) phases at `P17H` -/

theorem treeShape_P17H : K.TreeShapeOK P17H := by unfold K.TreeShapeOK; decide

/-- At `P17H` the H(0) tree phase is `treeProgH 18`, its output mapped by `toS`. -/
theorem treeProgS6H_P17H (x : Hdr) :
    K.treeProgS6H P17H x = K.treeProgH 18 >>= fun out ↦ pure (K.toS 18 x.h out) := by
  rw [K.treeProgS6H, if_pos treeShape_P17H, if_pos (by decide)]
  rfl

/-- At `P17H` the H(0) sponge phase is its body. -/
theorem spongePhaseH_atP17H (x : Hdr) : SP.spongePhaseH P17H x = SP.spongeBodyH := by
  unfold SP.spongePhaseH
  exact ite_eq_left_of_eq_true _ _ (eq_true (by decide +kernel))

/-- The H(0) link's rows are the H(0) sponge rows over `Bh` blocks. -/
theorem contRows6H_Bh : SP.contRows6H = rowsBK2 Bh 3471 3936 :=
  Lvm6.Q.contRows6H_derived

variable {M : Mem}

theorem tree_afterVH {x : Hdr} {P : K.TreeOut → Prop}
    (h : Runs M (layItems (treeItemsH 18) aTreeH) (K.treeProgH 18) P)
    (hp : PowLay M (layItems (treeItemsH 18) aTreeH)) {vt : List V.Val} (hn : NoRows vt)
    (he : EvMatch M (layItems (treeItemsH 18) aTreeH) (vt.map toEv)) :
    ∃ t, afterV (K.treeProgS6H P17H x) vt = some (.ret t) ∧ ∃ o, P o ∧ t = K.toS 18 x.h o := by
  have hR : Runs M (layItems (treeItemsH 18) aTreeH ++ []) (K.treeProgS6H P17H x)
      fun t ↦ ∃ o, P o ∧ t = K.toS 18 x.h o := by
    rw [treeProgS6H_P17H]
    exact runs_bind h fun o ho ↦ runs_pure ⟨o, ho, rfl⟩
  rw [List.append_nil] at hR
  exact afterV_of_runs hR hp hn he

theorem sponge_afterVH {x : Hdr} {P : K.SpOut → Prop} {Q : SP.LinkOut → Prop}
    (hs : Runs M (layItems (KB.spItemsB 12) aSpH) (KB.spCaller6Multi 12) P)
    (hl : Runs M (layItems (linkItems 12) aLinkH) (ksLinkProgE2 12 10 (rowsBK2 Bh 3471 3936)) Q)
    (hp : PowLay M (layItems (KB.spItemsB 12 ++ linkItems 12) aSpH)) {vs : List V.Val} (hn : NoRows vs)
    (he : EvMatch M (layItems (KB.spItemsB 12 ++ linkItems 12) aSpH) (vs.map toEv)) :
    ∃ s, afterV (SP.spongePhaseH P17H x) vs = some (.ret s) ∧ ∃ o lk, P o ∧ Q lk ∧ s = SP.spS o lk := by
  have hlay : layItems (KB.spItemsB 12 ++ linkItems 12) aSpH =
      layItems (KB.spItemsB 12) aSpH ++ (layItems (linkItems 12) aLinkH ++ []) := by
    rw [layItems_append, List.append_nil]
    rfl
  have hR : Runs M (layItems (KB.spItemsB 12 ++ linkItems 12) aSpH) (SP.spongePhaseH P17H x)
      fun s ↦ ∃ o lk, P o ∧ Q lk ∧ s = SP.spS o lk := by
    rw [spongePhaseH_atP17H, SP.spongeBodyH, hlay, contRows6H_Bh]
    exact runs_bind hs fun o ho ↦ runs_bind hl fun lk hlk ↦ runs_pure ⟨o, lk, ho, hlk, rfl⟩
  exact afterV_of_runs hR hp hn he

theorem typed_afterVH {i : Lvm6.Ty.TyInst6} {L : Lvm.M3.Lay} {P : Lvm6.Ty.OpenClaimsE → Prop}
    {lay : List LEv} (hL : L = Lvm6.Ty.L6) (h : Runs M lay (Lvm6.Ty.typedProgE i.Ti L i.pw i.acc) P)
    (hp : PowLay M lay) {vy : List V.Val} (hn : NoRows vy) (he : EvMatch M lay (vy.map toEv)) :
    ∃ ty, afterV (Lvm6.Ty.typedPhase6 P17H i) vy = some (.ret ty) ∧
      ∃ o, P o ∧ ty = Lvm6.Ty.claimsOnStack o := by
  subst hL
  have hR : Runs M (lay ++ []) (Lvm6.Ty.typedPhase6 P17H i)
      fun ty ↦ ∃ o, P o ∧ ty = Lvm6.Ty.claimsOnStack o := by
    rw [Lvm6.Ty.typedPhase6, if_pos (by decide)]
    exact runs_bind h fun o ho ↦ runs_pure ⟨o, ho, rfl⟩
  rw [List.append_nil] at hR
  exact afterV_of_runs hR hp hn he

/-! ## The decision -/

theorem phases6H_commit {ty : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {r : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} : (phases6H ty r w).commit = commit6 := rfl

theorem phases6H_tree {ty : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {r : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} : (phases6H ty r w).tree = K.treeProgS6H := rfl

theorem phases6H_sponge {ty : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {r : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} : (phases6H ty r w).sponge = SP.spongePhaseH := rfl

theorem phases6H_typed {ty : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {r : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} : (phases6H ty r w).typed = ty := rfl

/-- The header view `F6H` replays `prog6H` at: `hdrView` of the proof's first `hdrLen` bytes at `P17H`. -/
def hdrOf6H (π : ByteArray) : Hdr := hdrView P17H ((Lvm.Replay.bl π).take (V.hdrLen (toVH P17H)))

/-- **The H(0) `dec` field from the phase runs** (`dec_of_runs` at H(0); `node6EH_har`'s conclusions at the H(0)
node's lanes). The value split `hsplit` with its `EvMatch`/`NoRows`/`PowLay` facts, the commitment phase `hc` and
CC's tail `htail` are named, as in `dec_of_runs`. -/
theorem dec_of_runsH {tyOf : Hdr → Lvm6.Ty.TyInst6}
    {ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {vk : Digest} {π : ByteArray} {acc : List V.NV}
    {L : Lvm.M3.Lay} (hL : L = Lvm6.Ty.L6)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    {layY : List LEv}
    (hT : Runs M (layItems (treeItemsH 18) aTreeH) (K.treeProgH 18) Pt)
    (hS : Runs M (layItems (KB.spItemsB 12) aSpH) (KB.spCaller6Multi 12) Ps)
    (hK : Runs M (layItems (linkItems 12) aLinkH) (ksLinkProgE2 12 10 (rowsBK2 Bh 3471 3936)) Pl)
    (hY : Runs M layY
      (Lvm6.Ty.typedProgE (tyOf (hdrOf6H π)).Ti L (tyOf (hdrOf6H π)).pw (tyOf (hdrOf6H π)).acc) Py)
    {vc vt vs vy vr vo : List V.Val}
    (hsplit : (acc.map (V.NV.val π)).reverse = vc ++ (vt ++ (vs ++ (vy ++ (vr ++ vo)))))
    (hpT : PowLay M (layItems (treeItemsH 18) aTreeH)) (hnT : NoRows vt)
    (heT : EvMatch M (layItems (treeItemsH 18) aTreeH) (vt.map toEv))
    (hpS : PowLay M (layItems (KB.spItemsB 12 ++ linkItems 12) aSpH)) (hnS : NoRows vs)
    (heS : EvMatch M (layItems (KB.spItemsB 12 ++ linkItems 12) aSpH) (vs.map toEv))
    (hpY : PowLay M layY) (hnY : NoRows vy) (heY : EvMatch M layY (vy.map toEv))
    {c0 : StackClaim6} (hc : afterV (commit6 P17H) vc = some (.ret c0))
    (htail : ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := K.toS 18 (hdrOf6H π).h ot; let s := SP.spS os lk; let ty := Lvm6.Ty.claimsOnStack oy
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17H.J₀ ∧
      ∃ cl, afterV (ring P17H [t.slices, s.slices] (stackedOf c0 t s ty)) vr = some (.ret cl) ∧
        afterV (whir P17H cl) vo = some (.ret true)) :
    F6H (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ring whir P17H vk π acc = true := by
  unfold F6H prog6H
  rw [hsplit]
  have ex : hdrOf6H π = hdrView P17H ((Lvm.Replay.bl π).take (V.hdrLen (toVH P17H))) := rfl
  rw [ex] at hY htail
  generalize (Lvm.Replay.bl π).take (V.hdrLen (toVH P17H)) = xb at hY htail ⊢
  obtain ⟨t, ht, ot, hot, rfl⟩ := tree_afterVH (x := hdrView P17H xb) hT hpT hnT heT
  obtain ⟨s, hs, os, lk, hos, hlk, rfl⟩ := sponge_afterVH (x := hdrView P17H xb) hS hK hpS hnS heS
  obtain ⟨ty, hy, oy, hoy, rfl⟩ := typed_afterVH (i := tyOf (hdrView P17H xb)) hL hY hpY hnY heY
  obtain ⟨hJ, cl, hr, hw⟩ := htail ot os lk oy hot hos hlk hoy
  refine replay_prog6 (phases6H (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ring whir) P17H vk xb
    (vc := vc) (vt := vt) (vs := vs) (vy := vy) ?_ ?_ ?_ ?_ hJ hr hw
  · rw [phases6H_commit]
    exact hc
  · rw [phases6H_tree]
    exact ht
  · rw [phases6H_sponge]
    exact hs
  · rw [phases6H_typed]
    exact hy

end Lvm6.Node

namespace Lvm6.Node.Split

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters

section H

variable {ws : List Word} (hw : hashedLen6 (planOfH P17H) ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 (planOfH P17H) ws)

local notation "τWH" => decode6 (planOfH P17H) ws
local notation "πWH" => reassemble6 (planOfH P17H) (decode6 (planOfH P17H) ws)

include hw hM hpow in
/-- **`dec_of_runsH` with the split and the commitment discharged** (`dec_of_split` at H(0)): what is left is the
H(0) phase runs (`node6EH_har`) and CC's tail on the H(0) ring and opening segments `segRH`, `segOH`. -/
theorem dec_of_splitH {tyOf : Hdr → Lvm6.Ty.TyInst6}
    {ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {vk : Digest}
    {L : Lvm.M3.Lay} (hL : L = Lvm6.Ty.L6)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    (hT : Runs M (layItems (treeItemsH 18) aTreeH) (K.treeProgH 18) Pt)
    (hS : Runs M (layItems (KB.spItemsB 12) aSpH) (KB.spCaller6Multi 12) Ps)
    (hK : Runs M (layItems (linkItems 12) aLinkH) (ksLinkProgE2 12 10 (rowsBK2 Bh 3471 3936)) Pl)
    (hY : Runs M (layItems Lvm6.QD.tyItems aTyH)
      (Lvm6.Ty.typedProgE (tyOf (hdrOf6H πWH)).Ti L (tyOf (hdrOf6H πWH)).pw (tyOf (hdrOf6H πWH)).acc) Py)
    (htail : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) →
      ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := K.toS 18 (hdrOf6H πWH).h ot; let s := SP.spS os lk; let ty := Lvm6.Ty.claimsOnStack oy
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17H.J₀ ∧
      ∃ cl, afterV (ring P17H [t.slices, s.slices] (stackedOf c0 t s ty)) (segRH ws) = some (.ret cl) ∧
        afterV (whir P17H cl) (segOH ws) = some (.ret true)) :
    F6H (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ring whir P17H vk πWH (accOfH P17H πWH τWH) = true := by
  obtain ⟨⟨pT, nT, eT⟩, ⟨pS, nS, eS⟩, ⟨pY, nY, eY⟩, -⟩ := split6H hw hM hpow
  obtain ⟨c0, hc⟩ := hc6H hw hM hpow
  exact dec_of_runsH hL hT hS hK hY (split_accH ws) pT nT eT pS nS eS pY nY eY hc (htail c0 hc)

end H

end Lvm6.Node.Split
