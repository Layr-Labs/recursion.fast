import Lvm6NodeSignedSlots
-- New for lvm6 (WP NODE5a). `htail_split`/`dec_of_node` (N4-tail) for any CC input record `I` whose stream lanes
-- are `inpD`'s (the deployed `inpReal` keeps them), with the per-tuple facts asked only at the commitment's claim.
import Lvm6NodeTailHS
import Lvm6NodeFinMA
import Lvm6NodeTailR

/-!
# V1's decision from the node's CC part at any inputs (WP NODE5a)

N4-tail's `htail_split`/`dec_of_node` are stated at `Dep.inpD` (LAY3's representative claim data), and their
per-tuple hypotheses `hval`, `hcl` quantify over every `c0`. The deployed circuit runs `ccGI` on `inpReal o lay
…` (NODE3 B1, MBT's `mbPre`), and claim 0 is the commitment's output only. Here:
* **`LanesOf I`**: `I`'s ring and level lanes are `inpD`'s; **`lanesOf_inpReal`** (by unfolding `inpReal`, a
  record update of `inpD`).
* **`ClaimsAt I M rp sl st`**: `ClaimsOk` with `I`'s claim gadgets and `Pre := (· = M)`: `gad` (`ClaimAt` per
  claim) and `ma` (the batch's `MA 24`).
* **`htail_fin`**, **`dec_fin`**: `htail_split`, `dec_of_node` at `I`; `hval`, `hcl` under
  `afterV (commit6 P17) (segC ws) = some (.ret c0)` (weaker hypotheses: the statements are stronger).
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Fin

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters

/-- **CC's stream lanes are `inpD`'s** (the ring phase's lane, every level's lane). -/
structure LanesOf (I : Dep.Inp) : Prop where
  ring : I.aRing = Dep.inpD.aRing
  lev : ∀ j, I.aL j = Dep.inpD.aL j

/-- **The deployed inputs keep `inpD`'s lanes** (`inpReal` is a record update of `inpD`). -/
theorem lanesOf_inpReal (o : NodeOutE) (lay : Lvm.Typed.Lay) (z one : C2) (tv : List C2) :
    LanesOf (Dep.inpReal o lay z one tv) :=
  ⟨by simp only [Dep.inpReal], fun _ ↦ by simp only [Dep.Inp.aL, Dep.inpReal]⟩

/-- **CC's claim gadgets at `I` compute the placed claims at `M`**, and the batch at `M`'s `λ₀` is affine in its 24
variables (`ccG_tail`'s last hypotheses, `Pre := (· = M)`). -/
structure ClaimsAt (I : Dep.Inp) (M : Mem) (rp : QC.RingPhC) (sl : List SliceClaim) (st : List StackClaim6) :
    Prop where
  gad : List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (Dep.claimGs I rp) (csOf M rp sl st)
  ma : Whir.MA 22 (fun y ↦ (Ring.batch (ev2 M rp.lam) (csOf M rp sl st)).1 (y.drop 5 ++ y.take 5))

section P18t

variable {ws : List Word} (hw : hashedLen6 P6 ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, (Multiproof.SmallCaps.logicalMem M).k j = Lvm.QLink.laneK ws j) (hpow : PowLanes6 P6 ws)

local notation "πW" => reassemble6 P6 (decode6 P6 ws)

set_option hygiene false in
local notation "hW2" => hdrOfV Multiproof.SmallCaps2.vS2 (reassemble6 P6 (decode6 P6 ws))

include hw hM hpow in
/-- **`dec_of_split`'s `htail`** (stage 2: over the ride's outputs `r`) from the CC part at inputs `I` with
`inpD`'s lanes, the per-tuple facts at the commitment's claim `c0` only. -/
theorem htail_fin {I : Dep.Inp} (hI : LanesOf I) {c : Ctx} {pc : Ptr}
    (hcc : Dep.OkAt c M (terminalCc I Dep.ccbC Dep.gateC) pc) (hg : Dep.gateC.val M = 1)
    {Pr : K.TreeOut × Lvm6.TreeOut × List StackClaim6 → Prop}
    (hsh : ∀ r, Pr r → (K.toS 18 (hW2).h r.1).slices.pt.length = 22 ∧ r.2.1.slices.pt.length = 22 ∧
      r.2.1.claims.length + r.2.2.length ≤ 49)
    (hval : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → ∀ r, Pr r →
      [List.ofFn (K.toS 18 (hW2).h r.1).slices.s, List.ofFn r.2.1.slices.s] =
          [I.svT.map (ev2 M), I.svS.map (ev2 M)] ∧
        (stackedOf c0 (K.toS 18 (hW2).h r.1) r.2.1 r.2.2).map (·.2) = I.vs.map (ev2 M))
    (hcl : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → ∀ r, Pr r → ∀ rp : QC.RingPhC,
      ClaimsAt I M rp [(K.toS 18 (hW2).h r.1).slices, r.2.1.slices]
        (stackedOf c0 (K.toS 18 (hW2).h r.1) r.2.1 r.2.2)) :
    ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → ∀ r, Pr r →
      let t := K.toS 18 (hW2).h r.1; let s := r.2.1; let ty := r.2.2
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀ ∧
      ∃ cl, afterV (ringPhase6 P17 [t.slices, s.slices] (stackedOf c0 t s ty)) (segR ws) = some (.ret cl) ∧
        afterV (Whir.whirP cl) (segO ws) = some (.ret true) := by
  intro c0 hc0 r hr
  obtain ⟨rp, l0, l1, s1, s2, hR, h0, n0, h1, n1, g1, g2, hF⟩ :=
    ccG_tail I Dep.ccbC Dep.gateC hg pc hcc.1 hcc.2
  obtain ⟨pR, nR, eR⟩ := ringSlots_layered hw hM hpow
  obtain ⟨pW, eW⟩ := openingSlots_layered hw hM hpow
  have hring : I.aRing = aRing := hI.ring.trans inpD_lanes.ring
  rw [← hring] at pR eR
  rw [layO_eq, ← hI.lev 0, ← hI.lev 1, ← hI.lev 2] at pW eW
  refine htail_of_ccR hR pR nR eR pW eW (rowsF_segO ws) hsh
    (fun r a ↦ hval c0 hc0 r a) (fun r a cl hrep ↦ ?_) r hr
  have hC := hcl c0 hc0 r a rp
  exact whir_of_ring hrep (· = M) rfl l0.1 l1.1 l0.2.1 l1.2.1 l0.2.2 l1.2.2
    n0 n1 _ _ _ h0 h1 s1 s2 g1 g2
    (hF _ (· = M) (ev2 M rp.lam) hC.gad (fun _ h ↦ h ▸ rfl) hC.ma)

include hw hM hpow in
/-- **V1's decision from the node at inputs `I`** (stage 2: `F6RV vS2 Φ`, `accOfV vS2`): `dec_of_split_layered`
with `htail_fin`. `Φ` is any `PhasesR` whose ride, commitment, ring and opening phases at `P17` are the ride
program's, `commit6`, `ringPhase6` and `whirP` (all `rfl` at `RideP.phasesRW (V.inst6 B hB)`). -/
theorem dec_fin {I : Dep.Inp} (hI : LanesOf I) {Φ : PhasesR} {inst : Hdr → Lvm6.Ty.TyInst6} {vk : Digest}
    (hride : Φ.ride P17 = K.RideP.rideProgS inst P17) (hcommit : Φ.commit P17 = commit6 P17)
    (hring : Φ.ring P17 = ringPhase6 P17) (hwhir : Φ.whir P17 = fun cl ↦ Whir.whirP cl)
    {Pr : K.TreeOut × Lvm6.TreeOut × List StackClaim6 → Prop}
    (hRide : Runs M (layItems rideItems2 aTree)
      (K.RideP.rideProg (inst hW2).Ti (inst hW2).pw (inst hW2).acc 18) Pr)
    {c : Ctx} {pc : Ptr} (hcc : Dep.OkAt c M (terminalCc I Dep.ccbC Dep.gateC) pc)
    (hg : Dep.gateC.val M = 1)
    (hsh : ∀ r, Pr r → (K.toS 18 (hW2).h r.1).slices.pt.length = 22 ∧ r.2.1.slices.pt.length = 22 ∧
      r.2.1.claims.length + r.2.2.length ≤ 49)
    (hval : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → ∀ r, Pr r →
      [List.ofFn (K.toS 18 (hW2).h r.1).slices.s, List.ofFn r.2.1.slices.s] =
          [I.svT.map (ev2 M), I.svS.map (ev2 M)] ∧
        (stackedOf c0 (K.toS 18 (hW2).h r.1) r.2.1 r.2.2).map (·.2) = I.vs.map (ev2 M))
    (hcl : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → ∀ r, Pr r → ∀ rp : QC.RingPhC,
      ClaimsAt I M rp [(K.toS 18 (hW2).h r.1).slices, r.2.1.slices]
        (stackedOf c0 (K.toS 18 (hW2).h r.1) r.2.1 r.2.2)) :
    F6RV Multiproof.SmallCaps2.vS2 Φ P17 vk πW (accOfV Multiproof.SmallCaps2.vS2 πW (decode6 P6 ws)) = true := by
  refine dec_of_split_layered hw hM hpow hride hcommit hRide ?_
  intro c0 hc0 r hr
  rw [hring, hwhir]
  exact htail_fin hw hM hpow hI hcc hg hsh hval hcl c0 hc0 r hr

end P18t

#print axioms Lvm6.Node.Fin.dec_fin

end Lvm6.Node.Fin
#print axioms Lvm6.Node.Split.ccLanesB_true
#print axioms Lvm6.Node.Split.rowLayO_physical
#print axioms Lvm6.Node.Fin.htail_fin
#print axioms Lvm6.Node.htail_of_ccR
#print axioms Lvm6.Node.Split.rowsF_segO
#print axioms Lvm6.Node.Split.layO_eq
