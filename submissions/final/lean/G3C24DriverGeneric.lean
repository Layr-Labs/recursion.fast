import Lvm6QAccept

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay Lvm.T

def planSchedule (sh : Lvm6.Shape) (os : List Lvm6.Item) : List PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, seedLen sh⟩ :: (walk (lvOf sh) w06 (os.flatMap (itOfs (lvOf sh)))).1

def vShapeSchedule (sh : Lvm6.Shape) (os : List Lvm6.Item) : V.VShape :=
  ⟨2 ^ sh.logN, sh.phiVars, sh.levs, os⟩

def accOfSchedule (sh : Lvm6.Shape) (os : List Lvm6.Item) (π : ByteArray) (tr : Trace) : List V.NV :=
  ((PA π sh.levs tr).walk sh.levs os (ns0 sh (aOf tr 1), 2)).1.acc

theorem vs6_of_driveSchedule (sh : Lvm6.Shape) (os : List Lvm6.Item)
    (hW : walkOK (lvOf sh) (os.flatMap (itOfs (lvOf sh))) = true)
    (hsok : sOK (lvOf sh) sh.levels.length (w06, none) os = true) (hl : levOK sh = true)
    (hcap : ∀ e ∈ planSchedule sh os, e.len ≤ queryCap) {F' : Trace → Bool}
    {F : ByteArray → List V.NV → Bool} {vk c : Digest} {π : ByteArray} {tr : Trace}
    (hD : OProg.runSeq tr (drive6 (planSchedule sh os) c π F') = some true)
    (hF : F' tr = true → V.hdrOkWith leafStmtF nodeStmtF (2 ^ sh.logN) vk c (π.extract 0 (Lvm6.hdrLen sh)) = true ∧
      PowOK6 (planSchedule sh os) tr ∧ F π (accOfSchedule sh os π tr) = true) :
    OProg.runSeq tr (V.VS6 (vShapeSchedule sh os) F vk c π) = some true := by
  have hA : DAcc c π F' tr (planSchedule sh os) 0 0 := by simpa [DAcc, drive6] using hD
  obtain ⟨hH, hP, hFa⟩ := hF (dacc_F hA)
  have hFut : DFut c π F' tr (planSchedule sh os) 0 0 := ⟨hA, fun j hj st g he => by simpa using hP j hj st g he, hcap⟩
  unfold planSchedule at hFut
  obtain ⟨h0, hq0, -, -, -, -, hF1⟩ := fut_cons hFut
  obtain ⟨h1, hq1, -, -, hc1, hb1, hF2⟩ := fut_cons hF1
  simp only [advE, Lvm6.seedLen, Nat.add_sub_cancel_left, Nat.zero_add] at hc1 hb1 hF2 hq1
  simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hW
  obtain ⟨⟨hok, hpend⟩, -⟩ := hW
  have hpt : QPt sh c π F' tr w06 none (Lvm6.hdrLen sh) (ns0 sh (aOf tr 1)) os :=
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
  rw [if_pos (show V.hdrLen (vShapeSchedule sh os) ≤ π.size by simpa [V.hdrLen, Lvm6.hdrLen, vShapeSchedule] using hb1)]
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hH, hc1⟩)]
  have htr : tr = tr.drop 0 := rfl
  rw [htr, drop_eq_cons tr h0]
  simp only [OProg.runSeq]
  rw [if_pos (by rw [hq0]; rfl), drop_eq_cons tr h1]
  simp only [OProg.runSeq]
  rw [if_pos (by rw [hq1]; simp [mkQ, aOf_take tr (show 0 < 1 by omega), V.hdrLen, Lvm6.hdrLen, vShapeSchedule])]
  refine (heq (fun ns => OProg.ret (F π ns.acc && decide (π.size ≤ ns.off)))).trans ?_
  rw [List.drop_eq_nil_of_le hlen]
  simp only [OProg.runSeq, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hFa, by rw [hoffV, hp', hoff]; omega⟩

end Lvm6.Q

#print axioms Lvm6.Q.vs6_of_driveSchedule
