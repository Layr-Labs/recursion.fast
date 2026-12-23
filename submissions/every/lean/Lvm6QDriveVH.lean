-- New for every H(0) (Δ6 step 4b): CA2's link at H(0) (`vs6_of_drive6` of `Lvm6QDriveV` over `sched6H`, `itsOfH`,
-- `planOfH`, `toVH`, `accOfH`), and its static facts at `P17H`, each decided once by the kernel.
import Lvm6HeadH
import Lvm6P17MemoH

/-!
# CA's driver accepts ⇒ V1's H(0) `VS6` accepts (CA2 at H(0))

The leader's simulation `sim_walk` runs over any item list; only `vs6_of_drive6`'s entry and exit name `sched6`,
`planOf` and `toV`. **`vs6_of_drive6H`** is that theorem over the H(0) schedule, with `simOK`'s four facts as
hypotheses; **`simH_P17H`** gives them at `P17H` (CA's walk and the query cap from `planOfH_P17H`, the static step
checks `sOK` over `schedP17H`, and `levOK`).
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay

/-- **CA2's link at H(0)**: if `drive6 (planOfH sh) c π F'` accepts the trace and `F'` gives the header check,
the grinds and `F π (accOfH sh π tr)`, then V1's `VS6` over `toVH sh` accepts the trace, given the simulation's
static facts at `sh` (`simOK`'s, over `sched6H sh`). -/
theorem vs6_of_drive6H (sh : Lvm6.Shape) (hW : walkOK (lvOf sh) (itsOfH sh) = true)
    (hsok : sOK (lvOf sh) sh.levels.length (w06, none) (Lvm6.sched6H sh) = true) (hl : levOK sh = true)
    (hcap : ∀ e ∈ planOfH sh, e.len ≤ queryCap) {F' : Trace → Bool}
    {F : ByteArray → List V.NV → Bool} {vk c : Digest} {π : ByteArray} {tr : Trace}
    (hD : OProg.runSeq tr (drive6 (planOfH sh) c π F') = some true)
    (hF : F' tr = true → V.hdrOkWith leafStmtF nodeStmtF (2 ^ sh.logN) vk c (π.extract 0 (Lvm6.hdrLen sh)) = true ∧
      PowOK6 (planOfH sh) tr ∧ F π (accOfH sh π tr) = true) :
    OProg.runSeq tr (V.VS6 (Lvm6.toVH sh) F vk c π) = some true := by
  have hA : DAcc c π F' tr (planOfH sh) 0 0 := by simpa [DAcc, drive6] using hD
  obtain ⟨hH, hP, hFa⟩ := hF (dacc_F hA)
  have hFut : DFut c π F' tr (planOfH sh) 0 0 := ⟨hA, fun j hj st g he => by simpa using hP j hj st g he, hcap⟩
  unfold planOfH at hFut
  obtain ⟨h0, hq0, -, -, -, -, hF1⟩ := fut_cons hFut
  obtain ⟨h1, hq1, -, -, hc1, hb1, hF2⟩ := fut_cons hF1
  simp only [advE, Lvm6.seedLen, Nat.add_sub_cancel_left, Nat.zero_add] at hc1 hb1 hF2 hq1
  simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hW
  obtain ⟨⟨hok, hpend⟩, -⟩ := hW
  have hpt : QPt sh c π F' tr w06 none (Lvm6.hdrLen sh) (ns0 sh (aOf tr 1)) (Lvm6.sched6H sh) :=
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
  rw [if_pos (show V.hdrLen (Lvm6.toVH sh) ≤ π.size by simpa [V.hdrLen, Lvm6.hdrLen, Lvm6.toVH] using hb1)]
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hH, hc1⟩)]
  have htr : tr = tr.drop 0 := rfl
  rw [htr, drop_eq_cons tr h0]
  simp only [OProg.runSeq]
  rw [if_pos (by rw [hq0]; rfl), drop_eq_cons tr h1]
  simp only [OProg.runSeq]
  rw [if_pos (by rw [hq1]; simp [mkQ, aOf_take tr (show 0 < 1 by omega), V.hdrLen, Lvm6.hdrLen, Lvm6.toVH])]
  refine (heq (fun ns => OProg.ret (F π ns.acc && decide (π.size ≤ ns.off)))).trans ?_
  rw [List.drop_eq_nil_of_le hlen]
  simp only [OProg.runSeq, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hFa, by rw [hoffV, hp', hoff]; omega⟩

/-- **The simulation's static facts at `P17H`** (`simOK_P17` at H(0)): CA's walk is well formed, the static step
checks pass over the H(0) schedule, the levels agree, and every planned query fits `queryCap`. -/
theorem simH_P17H : walkOK (lvOf Lvm6.P17H) (itsOfH Lvm6.P17H) = true ∧
    sOK (lvOf Lvm6.P17H) Lvm6.P17H.levels.length (w06, none) (Lvm6.sched6H Lvm6.P17H) = true ∧
    levOK Lvm6.P17H = true ∧ ∀ e ∈ planOfH Lvm6.P17H, e.len ≤ queryCap := by
  refine ⟨planOfH_P17H.1, ?_, by decide +kernel, fun e he => ?_⟩
  · rw [Lvm6.sched6H_P17H_eq]
    decide +kernel
  · exact of_decide_eq_true (List.all_eq_true.mp planOfH_P17H.2.2.2.2 e he)

end Lvm6.Q
