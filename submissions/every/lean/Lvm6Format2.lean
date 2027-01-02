-- New for M-c7d (C7 stage 2, final assembly item B, DESIGN layer 1): the stage-2 transcript shape's driver
-- transcript `accOfV`, the decision `F6RV` (`F6RT` at one shape, below the node chain), and CA2's link
-- (`vs6_of_drive6`, `accV_of_link`) over a schedule `S` in place of `sched6 sh`.
import Lvm6QAccept
import Lvm6RideJoint
import SmallCapsDerive2

/-!
# The stage-2 transcript shape below the node chain

* **`vOfS sh S`**: `toV sh` with the schedule `S` (`vS2 = vOfS P17 its2S` by `rfl`).
* **`accOfV v π tr`**: `accOf` with `v.levs`, `v.sched` and the cursor at `V.hdrLen v`.
* **`F6RV v Φ sh`**: V1's decision for `prog6R Φ sh` with the header read at `V.hdrLen v`;
  `F6RT tv Φ sh = F6RV (tv sh) Φ sh` by `rfl` (`F6RT` sits above the node chain, `Lvm6RideChainT`).
* **`planOfS sh S`**, **`simOKS sh S`**: `planOf`, `simOK` with `S` for `sched6 sh`; `planOfS P17 its2S = P6` by `rfl`.
* **`vs6_of_drive6S`**, **`accV_of_linkS`**: CA2's link at `vOfS sh S` (copies of `vs6_of_drive6`,
  `accV_of_link`; the simulation `sim_walk` is schedule-generic).
* **`simOKS_P2`**, **`refsOK_P2`**: the static facts at stage 2 (kernel).
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay Lvm.T

/-- `toV sh` with the schedule `S`. -/
def vOfS (sh : Lvm6.Shape) (S : List Lvm6.Item) : V.VShape := ⟨2 ^ sh.logN, sh.phiVars, sh.levs, S⟩

theorem vS2_eq : Multiproof.SmallCaps2.vS2 = vOfS Lvm6.PQ2Params17.P17EV Lvm6.Plan2.its2S := rfl

/-- **V1's driver transcript at a transcript shape** (`accOf` with `v`'s levels, schedule and header length). -/
def accOfV (v : V.VShape) (π : ByteArray) (tr : Trace) : List V.NV :=
  ((PA π v.levs tr).walk v.levs v.sched (⟨V.hdrLen v, ByteArray.empty, aOf tr 1, [], [], [], 0⟩, 2)).1.acc

theorem accOfV_toV (sh : Lvm6.Shape) : accOfV (Lvm6.toV sh) = accOf sh := rfl

/-- **V1's decision for `prog6R`** with the header read at `V.hdrLen v` (`F6RT` at one shape). -/
def F6RV (v : V.VShape) (Φ : Lvm6.PhasesR) (sh : Lvm6.Shape) (vk : Digest) (π : ByteArray) (acc : List V.NV) :
    Bool :=
  V.replay (Lvm6.prog6R Φ sh vk ((Lvm.Replay.bl π).take (V.hdrLen v))) (acc.map (V.NV.val π)).reverse

/-- `planOf` with the schedule `S`. -/
def planOfS (sh : Lvm6.Shape) (S : List Lvm6.Item) : List PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen sh⟩ :: (walk (lvOf sh) w06 (S.flatMap (itOfs (lvOf sh)))).1

private theorem checkedPlanWalk :
    planOfS Lvm6.PQ2Params17.P17EV Lvm6.Plan2.its2S = Lvm6.Plan2.plan2S ∧
    (walkOK (lvOf Lvm6.PQ2Params17.P17EV)
        (Lvm6.Plan2.its2S.flatMap (itOfs (lvOf Lvm6.PQ2Params17.P17EV))) &&
      sOK (lvOf Lvm6.PQ2Params17.P17EV) Lvm6.PQ2Params17.P17EV.levels.length (w06, none)
        Lvm6.Plan2.its2S && levOK Lvm6.PQ2Params17.P17EV) = true := by
  decide +kernel

theorem planOfS_P2 : planOfS Lvm6.PQ2Params17.P17EV Lvm6.Plan2.its2S = Lvm6.Plan2.plan2S :=
  checkedPlanWalk.1

/-- `simOK` with the schedule `S`. -/
def simOKS (sh : Lvm6.Shape) (S : List Lvm6.Item) : Bool :=
  walkOK (lvOf sh) (S.flatMap (itOfs (lvOf sh))) && sOK (lvOf sh) sh.levels.length (w06, none) S && levOK sh &&
    (planOfS sh S).all (fun e => decide (e.len ≤ queryCap))

/-- **CA2's link at the schedule `S`** (`vs6_of_drive6`'s copy). -/
theorem vs6_of_drive6S (sh : Lvm6.Shape) (S : List Lvm6.Item) (hS : simOKS sh S = true) {F' : Trace → Bool}
    {F : ByteArray → List V.NV → Bool} {vk c : Digest} {π : ByteArray} {tr : Trace}
    (hD : OProg.runSeq tr (drive6 (planOfS sh S) c π F') = some true)
    (hF : F' tr = true → V.hdrOkWith leafStmtF nodeStmtF (2 ^ sh.logN) vk c (π.extract 0 (Lvm6.hdrLen sh)) = true ∧
      PowOK6 (planOfS sh S) tr ∧ F π (accOfV (vOfS sh S) π tr) = true) :
    OProg.runSeq tr (V.VS6 (vOfS sh S) F vk c π) = some true := by
  simp only [simOKS, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨hW, hsok⟩, hl⟩, hcap⟩ := hS
  have hA : DAcc c π F' tr (planOfS sh S) 0 0 := by simpa [DAcc, drive6] using hD
  obtain ⟨hH, hP, hFa⟩ := hF (dacc_F hA)
  have hFut : DFut c π F' tr (planOfS sh S) 0 0 :=
    ⟨hA, fun j hj st g he => by simpa using hP j hj st g he, hcap⟩
  unfold planOfS at hFut
  obtain ⟨h0, hq0, -, -, -, -, hF1⟩ := fut_cons hFut
  obtain ⟨h1, hq1, -, -, hc1, hb1, hF2⟩ := fut_cons hF1
  simp only [advE, Lvm6.seedLen, Nat.add_sub_cancel_left, Nat.zero_add] at hc1 hb1 hF2 hq1
  simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hW
  obtain ⟨⟨hok, hpend⟩, -⟩ := hW
  have hpt : QPt sh c π F' tr w06 none (Lvm6.hdrLen sh) (ns0 sh (aOf tr 1)) S :=
    ⟨⟨rfl, by decide, fun h => absurd h (by decide), rfl, rfl, rfl, fun _ _ _ _ h => by simp [w06] at h,
      fun _ _ _ h => by simp [w06] at h, fun _ _ h => by simp at h⟩, hF2, hok, hpend, hsok⟩
  obtain ⟨w', gh', off', heq, -, hpt'⟩ := sim_walk hl _ _ _ _ _ hpt
  have hfut' := hpt'.fut
  simp only [List.flatMap_nil, walk] at hfut'
  obtain ⟨hlen, hoff, -⟩ := dacc_nil hfut'.acc
  have hp' := hpt'.pend
  simp only [List.flatMap_nil, walk] at hp'
  have hoffV := hpt'.rel.offE
  unfold V.VS6
  rw [if_pos (show V.hdrLen (vOfS sh S) ≤ π.size by simpa [V.hdrLen, Lvm6.hdrLen, vOfS] using hb1)]
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hH, hc1⟩)]
  have htr : tr = tr.drop 0 := rfl
  rw [htr, drop_eq_cons tr h0]
  simp only [OProg.runSeq]
  rw [if_pos (by rw [hq0]; rfl), drop_eq_cons tr h1]
  simp only [OProg.runSeq]
  rw [if_pos (by rw [hq1]; simp [mkQ, aOf_take tr (show 0 < 1 by omega), V.hdrLen, Lvm6.hdrLen, vOfS])]
  refine (heq (fun ns => OProg.ret (F π ns.acc && decide (π.size ≤ ns.off)))).trans ?_
  rw [List.drop_eq_nil_of_le hlen]
  simp only [OProg.runSeq, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hFa, by rw [hoffV, hp', hoff]; omega⟩

/-- **The child is accepted at the schedule `S`** (`accV_of_link`'s copy). -/
theorem accV_of_linkS (sh : Lvm6.Shape) (S : List Lvm6.Item) (hSim : simOKS sh S = true)
    (hR : refsOK (planOfS sh S) = true)
    {F : ByteArray → List V.NV → Bool} {vk c : Digest} {tr : Trace} {σ : Sig}
    (hS : isS (reassemble6 (planOfS sh S) tr) = true) (hL : LinkOk6 (planOfS sh S) c tr)
    (hH : V.hdrOkWith leafStmtF nodeStmtF (2 ^ sh.logN) vk c
      ((reassemble6 (planOfS sh S) tr).extract 0 (Lvm6.hdrLen sh)) = true)
    (hPow : PowOK6 (planOfS sh S) tr)
    (hF : F (reassemble6 (planOfS sh S) tr) (accOfV (vOfS sh S) (reassemble6 (planOfS sh S) tr) tr) = true)
    (hq : (planOfS sh S).length ≤ qVlvm) (hcap : ∀ e ∈ planOfS sh S, e.len ≤ queryCap)
    (hπ : (reassemble6 (planOfS sh S) tr).size < 2 ^ 64) (hsig : SigOk vk (traceDigest tr) σ = true) :
    accV (V.VS6 (vOfS sh S) F) vk c ⟨reassemble6 (planOfS sh S) tr, tr, σ⟩ = true := by
  simp only [accV, accWith, Bool.and_eq_true, decide_eq_true_eq, SigOkF_eq, traceDigestF_eq]
  refine ⟨⟨⟨⟨hπ, hL.1 ▸ hq⟩, size_of_link hL hcap⟩, hsig⟩, ?_⟩
  rw [Vwith, if_pos hS]
  exact vs6_of_drive6S sh S hSim (F' := fun _ => true) (replay6 hR hL _) fun _ => ⟨hH, hPow, hF⟩

/-! ## The static facts at stage 2 (kernel) -/

/-- **The simulation's static facts at stage 2.** -/
theorem simOKS_P2 : simOKS Lvm6.PQ2Params17.P17EV Lvm6.Plan2.its2S = true := by
  unfold simOKS
  rw [Bool.and_eq_true]
  refine ⟨checkedPlanWalk.2, ?_⟩
  rw [planOfS_P2, Lvm6.Plan2.plan2S_eq]
  decide +kernel

/-- **Stage 2's plan points backwards.** -/
theorem refsOK_P2 : refsOK Lvm6.Plan2.plan2S = true := by
  rw [Lvm6.Plan2.plan2S_eq]
  decide +kernel

end Lvm6.Q
