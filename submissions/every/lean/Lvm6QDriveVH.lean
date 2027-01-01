-- Wave 1A: CA2's link at H(0) (`vs6_of_drive6H` and `simH_P17H`).
import Lvm6HeadH
import Lvm6P17MemoH

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay

/-- Generic `vs6_of_drive6` over any schedule `sc` (avoids unfolding `sched6H sh` inside `whnf`). -/
theorem vs6_of_drive6_sched (sh : Lvm6.Shape) (sc : List V.Item)
    (hW : walkOK (lvOf sh) (sc.flatMap (itOfs (lvOf sh))) = true)
    (hsok : sOK (lvOf sh) sh.levels.length (w06, none) sc = true) (hl : levOK sh = true)
    (hcap : ∀ e ∈ ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen sh⟩ :: (walk (lvOf sh) w06 (sc.flatMap (itOfs (lvOf sh)))).1,
      e.len ≤ queryCap)
    {F' : Trace → Bool} {F : ByteArray → List V.NV → Bool} {vk c : Digest} {π : ByteArray} {tr : Trace}
    (hD : OProg.runSeq tr (drive6 (⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen sh⟩ ::
      (walk (lvOf sh) w06 (sc.flatMap (itOfs (lvOf sh)))).1) c π F') = some true)
    (hF : F' tr = true → V.hdrOkWith leafStmtF nodeStmtF (2 ^ sh.logN) vk c (π.extract 0 (Lvm6.hdrLen sh)) = true ∧
      PowOK6 (⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen sh⟩ :: (walk (lvOf sh) w06 (sc.flatMap (itOfs (lvOf sh)))).1) tr ∧
      F π (((PA π sh.levs tr).walk sh.levs sc (ns0 sh (aOf tr 1), 2)).1.acc) = true) :
    OProg.runSeq tr (V.VS6 { Lvm6.toV sh with sched := sc } F vk c π) = some true := by
  have hA : DAcc c π F' tr (⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen sh⟩ ::
      (walk (lvOf sh) w06 (sc.flatMap (itOfs (lvOf sh)))).1) 0 0 := by
    simpa [DAcc, drive6] using hD
  obtain ⟨hH, hP, hFa⟩ := hF (dacc_F hA)
  have hFut : DFut c π F' tr (⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen sh⟩ ::
      (walk (lvOf sh) w06 (sc.flatMap (itOfs (lvOf sh)))).1) 0 0 :=
    ⟨hA, fun j hj st g he => by simpa using hP j hj st g he, hcap⟩
  obtain ⟨h0, hq0, -, -, -, -, hF1⟩ := fut_cons hFut
  obtain ⟨h1, hq1, -, -, hc1, hb1, hF2⟩ := fut_cons hF1
  simp only [advE, Lvm6.seedLen, Nat.add_sub_cancel_left, Nat.zero_add] at hc1 hb1 hF2 hq1
  simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hW
  obtain ⟨⟨hok, hpend⟩, -⟩ := hW
  have hpt : QPt sh c π F' tr w06 none (Lvm6.hdrLen sh) (ns0 sh (aOf tr 1)) sc :=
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
  rw [ite_eq_left (show V.hdrLen { Lvm6.toV sh with sched := sc } ≤ π.size from hb1)]
  rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hH, hc1⟩)]
  have htr : tr = tr.drop 0 := rfl
  rw [htr, drop_eq_cons tr h0]
  simp only [OProg.runSeq]
  rw [ite_eq_left (by rw [hq0]; rfl), drop_eq_cons tr h1]
  simp only [OProg.runSeq]
  rw [ite_eq_left (by rw [hq1]; simp [mkQ, aOf_take tr (show 0 < 1 by omega)]; rfl)]
  refine (heq (fun ns => OProg.ret (F π ns.acc && decide (π.size ≤ ns.off)))).trans ?_
  rw [List.drop_eq_nil_of_le hlen]
  simp only [OProg.runSeq, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hFa, by rw [hoffV, hp', hoff]; omega⟩

/-- **CA2's link at H(0)**. -/
theorem vs6_of_drive6H (sh : Lvm6.Shape) (hW : walkOK (lvOf sh) (itsOfH sh) = true)
    (hsok : sOK (lvOf sh) sh.levels.length (w06, none) (Lvm6.sched6H sh) = true) (hl : levOK sh = true)
    (hcap : ∀ e ∈ planOfH sh, e.len ≤ queryCap) {F' : Trace → Bool}
    {F : ByteArray → List V.NV → Bool} {vk c : Digest} {π : ByteArray} {tr : Trace}
    (hD : OProg.runSeq tr (drive6 (planOfH sh) c π F') = some true)
    (hF : F' tr = true → V.hdrOkWith leafStmtF nodeStmtF (2 ^ sh.logN) vk c (π.extract 0 (Lvm6.hdrLen sh)) = true ∧
      PowOK6 (planOfH sh) tr ∧ F π (accOfH sh π tr) = true) :
    OProg.runSeq tr (V.VS6 (Lvm6.toVH sh) F vk c π) = some true :=
  vs6_of_drive6_sched sh (Lvm6.sched6H sh) hW hsok hl hcap hD hF

/-- **The simulation's static facts at `P17H`**. -/
theorem simH_P17H : walkOK (lvOf Lvm6.P17H) (itsOfH Lvm6.P17H) = true ∧
    sOK (lvOf Lvm6.P17H) Lvm6.P17H.levels.length (w06, none) (Lvm6.sched6H Lvm6.P17H) = true ∧
    levOK Lvm6.P17H = true ∧ ∀ e ∈ planOfH Lvm6.P17H, e.len ≤ queryCap := by
  refine ⟨planOfH_P17H.1, ?_, by decide +kernel, fun e he => ?_⟩
  · rw [Lvm6.sched6H_P17H_eq]
    decide +kernel
  · exact of_decide_eq_true (List.all_eq_true.mp planOfH_P17H.2.2.2.2 e he)

end Lvm6.Q
