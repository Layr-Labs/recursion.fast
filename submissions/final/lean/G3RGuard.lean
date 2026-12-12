import G3RPlan
import Lvm6QCFinC

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

namespace Lvm6.Node.T24

open Lvm Lvm.Typed Lvm6.V Lvm6.Node.Dep Lvm6.Node.Mb
open LeanVM.Parameters
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm6.QK Lvm6.QC

/-- Placement used to interpret the R10 child claims and link rows. -/
def placement24 : Place :=
  { place17 with
    lanes := 18
    used := 18
    recSlot := 14
    spOff := 6 * 2 ^ 19
    comOff := 2 * 2 ^ 20
    yBase := 15 * 2 ^ 18
    cnt0 := 16 * 2 ^ 18
    xBase := 17 * 2 ^ 18
    xGrp := 8
    B := lkB
    K₁ := lkK1
    K₂ := lkK2
    seeds := seedBlocks24.length
    reads := capTaus24.length
    readLeaves := (capTaus24.map (fun τ ↦ 2 ^ τ)).sum }

theorem contRowsP24_eq : SP.contRowsP placement24 = V.T24N.contRowsOf V.T24N.bT24 := rfl

theorem cY24_ok (Pre : Mem → Prop) (lk : SP.LinkOut) (lc pc : List C2)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lk.1.drop 13 ∧ pc.map (ev2 M) = lk.2.1.1) :
    ClaimAt Pre (SP.cYP placement24 lk) (laneSumG lc pc 25 (15 * 32) 5 11) :=
  laneClaim_ok Pre lc pc _ _ 11 _ (by decide) (by decide) h

theorem cIn24_ok (Pre : Mem → Prop) (lk : SP.LinkOut) (lc pc : List C2)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lk.1.drop 13 ∧ pc.map (ev2 M) = lk.2.1.1) :
    ClaimAt Pre (SP.cInP placement24 lk) (laneSumG lc pc 25 (6 * 64) 6 11) :=
  laneClaim_ok Pre lc pc _ _ 11 _ (by decide) (by decide) h

theorem cX24_ok (Pre : Mem → Prop) (lk : SP.LinkOut) (lc pc : List C2)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lk.1.drop 13 ∧ pc.map (ev2 M) = lk.2.1.1.take 10) :
    ClaimAt Pre (SP.cXP placement24 lk) (laneSumG lc pc 17 (17 * 2 ^ 8) 8 14) :=
  laneClaim_ok Pre lc pc _ _ 14 _ (by decide) (by decide) h

theorem ksW24_eq (lay : Lay) (pm : Lvm.Loop.Program × List Lvm.M3.Tab) :
    (tiOfLM24 lay pm).ksW = ksWOf24 lay := by
  funext y
  change ksP24.cellTgt (Gsp.cellOfWordT (Gsp.cowTbl lay) y) = ksP24.cellTgt (KSP.cellOfWord lay y)
  rw [Gsp.cellOfWordT_eq]

theorem powAuxInB24_sound {lay : Lay} (h : powAuxInB24 lay = true) :
    ∀ a ∈ powAnsOf P6T24, ∃ bw, Lvm.Q2.powBlk a.2 bw a.1 ∈ lay.aux := by
  intro a ha
  simp only [powAuxInB24, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, hb, hp⟩ := zip_all_exists h.1 h.2 a ha
  simp only [isPowBlkB, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨blkBw b, ablk_eq hp.1 hp.2 ▸ hb⟩

theorem mapsFitRB24_sound (lay : Lay) (pm : Lvm.Loop.Program × List Lvm.M3.Tab) (L : Lvm.M3.Lay)
    (h : mapsFitRB24 (tiOfLM24 lay pm) L = true) : (tiOfLM24 lay pm).MapsFit L := by
  let Ti := tiOfLM24 lay pm
  change mapsFitRB24 Ti L = true at h
  simp only [mapsFitRB24, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hd, hr⟩ := h
  refine mapsFitB_sound (List.all_eq_true.mpr fun r hrm ↦ List.all_eq_true.mpr fun j hj ↦ ?_)
  have hj' : j < 2 ^ r.log := List.mem_range.mp hj
  have hsrc := src?_of_mem hd hrm (y := r.base + j) ⟨by omega, by omega⟩
  have hR := hr r hrm
  unfold mapOkB
  rw [hsrc]
  rcases hs : r.src with _ | _ | _ | _ | _ | _ | _ <;> simp only [hs] at hR ⊢
  · have hw := regW6_affine (mbPar24 lay) (lay := lay) hd hrm hs hj'
    change decide (regW6 (mbPar24 lay) lay .com (r.base + j) < 2 ^ L.nuMain) = true
    rw [hw]
    change decide (regTgt24 lay r + 2 ^ r.log ≤ 2 ^ L.nuMain) = true at hR
    simp only [decide_eq_true_eq] at hR ⊢
    change regTgt24 lay r + j < 2 ^ L.nuMain
    omega
  · have hw := regW6_affine (mbPar24 lay) (lay := lay) hd hrm hs hj'
    change decide (regW6 (mbPar24 lay) lay .sflat (r.base + j) < 2 ^ L.nuRec) = true
    rw [hw]
    change decide (regTgt24 lay r + 2 ^ r.log ≤ 2 ^ L.nuRec) = true at hR
    simp only [decide_eq_true_eq] at hR ⊢
    change regTgt24 lay r + j < 2 ^ L.nuRec
    omega
  · have hw := regW6_affine (mbPar24 lay) (lay := lay) hd hrm hs hj'
    change decide (regW6 (mbPar24 lay) lay .sigma (r.base + j) < 2 ^ L.nuRec) = true
    rw [hw]
    change decide (regTgt24 lay r + 2 ^ r.log ≤ 2 ^ L.nuRec) = true at hR
    simp only [decide_eq_true_eq] at hR ⊢
    change regTgt24 lay r + j < 2 ^ L.nuRec
    omega
  · exact List.all_eq_true.mp hR j hj

theorem regsOk24_of_regsOkBH (lay : Lay) (pm : Lvm.Loop.Program × List Lvm.M3.Tab)
    (h : Gsp.regsOkBH (tiOfLM24 lay pm) = true) : regsOkB (tiOfLM24 lay pm) = true := by
  simp only [Gsp.regsOkBH, Bool.and_eq_true] at h
  obtain ⟨hd, hk⟩ := h
  let Ti := tiOfLM24 lay pm
  have hc := Gsp.regAffB_regW6 (mbPar24 lay) (Ti := Ti) hd .com
  have hs := Gsp.regAffB_regW6 (mbPar24 lay) (Ti := Ti) hd .sigma
  unfold regsOkB
  change V.regAffB Ti .com (regW6 (mbPar24 lay) lay .com) && V.regAffB Ti .ks Ti.ksW &&
    V.regAffB Ti .sigma (regW6 (mbPar24 lay) lay .sigma) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨hc, hk⟩, hs⟩

theorem tyLayOkRB24_sound (lay : Lay) (pm : Lvm.Loop.Program × List Lvm.M3.Tab) {bs bg : ℕ}
    (h : tyLayOkRB (tiOfLM24 lay pm) bs bg = true) : QD.TyLayOk (tiOfLM24 lay pm) := by
  simp only [tyLayOkRB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hd, h1⟩, h2⟩, h5⟩, h6⟩ := h
  have hr1 : (⟨bs, Ty.relayRounds, .sflat⟩ : YReg) ∈ lay.yregs :=
    (List.mem_filter.mp (h1 ▸ List.mem_singleton_self _)).1
  have hr2 : (⟨bg, QD.sigLog, .sigma⟩ : YReg) ∈ lay.yregs :=
    (List.mem_filter.mp (h2 ▸ List.mem_singleton_self _)).1
  refine ⟨⟨bs, bg, h1, h2, fun p hp ↦ ?_, fun j hj ↦ ?_⟩, h5, fun r hr ↦ h6 r hr⟩
  · exact (regW6_affine (mbPar24 lay) hd hr1 rfl hp).trans (Nat.zero_add p)
  · exact regW6_affine (mbPar24 lay) hd hr2 rfl hj

/-- Guard facts used by the T24 node proof. `nodeLayout` retains the exact plan-dependent predicate. -/
structure StaticFacts24 (Ti : Ty.TInst6) (P : PT) : Prop where
  layout : Ti.lay.okB Ti.Q = true
  aux : Gsp.auxN Ti.lay.aux = true
  regs : regsOkB Ti = true
  phi : phiChk Ti.Q Ti.lay P = true
  linear : Lvm6.Mb.mbLinB6 Ti.mbT = true
  tyLay : QD.TyLayOk Ti
  tyRegions : tyLayOkRB Ti (Node.Ti.regBase6 Ti.lay .sflat) (Node.Ti.regBase6 Ti.lay .sigma) = true
  one : Ti.src? Ti.lay.one = some .one
  maps : Ti.MapsFit Ty.L6
  nodeLayout : nodeLayB3T24 Ti = true
  grounded : grdB Ti (cellPar6 (Node.Ti.regBase6 Ti.lay .sflat) (Node.Ti.regBase6 Ti.lay .sigma)) = true
  ksAlias : ksAliasPB ksP24 Ti = true
  asm : Node.Asm.AsmOk6 Ti

theorem staticOkT24_sound (lay : Lay) (pm : Lvm.Loop.Program × List Lvm.M3.Tab) (P : PT)
    (h : V.T24N.staticOkT24 (tiOfLM24 lay pm) P = true) : StaticFacts24 (tiOfLM24 lay pm) P := by
  simp only [V.T24N.staticOkT24, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLayout, hRegs⟩, hPhi⟩, hLin⟩, hTy⟩, hOne⟩, hMaps⟩, hNode⟩, hGrd⟩, hKs⟩, hAsm⟩ := h
  rw [Gsp.okBX_eq, Bool.and_eq_true] at hLayout
  rw [phiChkG_eq] at hPhi
  rw [ksAliasBH24_eq] at hKs
  rw [Gsp.asmB6H_eq] at hAsm
  exact ⟨hLayout.1, hLayout.2, regsOk24_of_regsOkBH lay pm hRegs, hPhi, hLin, tyLayOkRB24_sound lay pm hTy, hTy,
    oneB_sound hOne, mapsFitRB24_sound lay pm Ty.L6 hMaps, hNode,
    Gsp.grdB_of_grdBX hLayout.2 hGrd, hKs, (Node.Asm.asmChk6 _).sound hAsm⟩

end Lvm6.Node.T24
