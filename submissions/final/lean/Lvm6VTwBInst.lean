-- Deployed two-circuit Step-16 `1-SP` instance (`Copy 0 = Pure4` (`tiPure4` / `phiFastPure4`),
-- `Copy 1 = Leaf4` (`tiLeaf4Copy1` / `phiFastLeaf4`), 44-var `Φ_both` acc, zero legacy 3L imports!).
import PackedBundle0273
import Lvm6VTwBClaims
import PackedBundle0266
import PackedBundle0252Part1

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm Lvm.E2V
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 tiPure4Of tiLeaf4Of tiLeaf4At layLeaf4 layPure4
  guardInner4All guardInner4All_ok tiPure4Of_ok tiLeaf4Of_ok regBase6
  StaticOkLeaf4At StaticOkPure4At)

private theorem tiPure4_eq_of : tiPure4 = tiPure4Of layLeaf4 layPure4 := rfl
private theorem tiLeaf4Copy1_lay : tiLeaf4Copy1.lay = (tiLeaf4Of layLeaf4).lay := rfl
private theorem tiLeaf4Copy1_Q : tiLeaf4Copy1.Q = (tiLeaf4Of layLeaf4).Q := rfl
private theorem pubBase_eq_of_lay {a b : Lvm6.Ty.TInst6} (h : a.lay = b.lay) :
    Lvm6.QD.pubBase a = Lvm6.QD.pubBase b := by
  unfold Lvm6.QD.pubBase; rw [h]
private theorem src?_eq_of_lay {a b : Lvm6.Ty.TInst6} (h : a.lay = b.lay) (y : ℕ) :
    a.src? y = b.src? y := by
  unfold Lvm6.Ty.TInst6.src?; rw [h]

/-- **The instance facts the fast Step-16 `1-SP` two-circuit typed phase needs** (`Ti0` + `Ti1`). -/
structure InstOkB (i : ProgB.InstB) (ev0 ev1 : List FE2 → FE2) : Prop where
  ok0 : i.Ti0.Ok
  lay0 : PubLayOk i.Ti0
  kc0 : ksConstChkB i.Ti0 = true
  phi0 : PhiOk ev0 i.Ti0.Q i.Ti0.lay
  ok1 : i.Ti1.Ok
  lay1 : PubLayOk i.Ti1
  kc1 : ksConstChkB i.Ti1 = true
  phi1 : PhiOk ev1 i.Ti1.Q i.Ti1.lay

/-- **The deployed Step-16 `1-SP` instance** of a parent header `x` (`tiPure4`, `tiLeaf4Copy1`, `x.accIn`). -/
def iBdep (x : Hdr) : ProgB.InstB :=
  ⟨tiPure4, tiLeaf4Copy1, PhB.pwAOf tiPure4 x, PhB.pwBOf tiLeaf4Copy1 x, x.accIn⟩

/-- The typed stack claims (`claimsOnStackB` lifted to `M_32 = 21`). -/
noncomputable def tyCdep (_x : Hdr) (o : PhB.OutB) : List StackClaim6 :=
  PhB.claimsOnStackB tiPure4 tiLeaf4Copy1 o

/-- Their fast twin. -/
def tyFdep (_x : Hdr) (o : OutBF) : List FClaim :=
  claimsBF tiPure4 tiLeaf4Copy1 o

theorem tyFdep_dec (x : Hdr) (o : OutBF) : (tyFdep x o).map FClaim.dec = tyCdep x (outBD o) :=
  claimsBF_dec _ _ _

/-- Runtime guard verifying `RegBoundsOkB copy Ti` on `.com`, `.sflat`, `.sigma`, `.ks` (zero hex unfolding!). -/
def regBoundsChkB (copy : ℕ) (Ti : Lvm6.Ty.TInst6) : Bool :=
  decide (Ti.lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 19, .com⟩]) &&
  (List.range (2 ^ 19)).all (fun y ↦ Ti.comW y == (if copy = 0 then 1 else 2) * 2 ^ 19 + y) &&
  Ti.lay.yregs.all (fun reg ↦
    reg.src != .sflat || (List.range (2 ^ reg.log)).all fun i ↦
      !(reg.base + i - regBase6 Ti.lay .sflat < 2 ^ 15) ||
        decide (75 * 2 ^ 12 ≤ Ti.sflatW (reg.base + i) ∧
          ¬ (1 * 2 ^ 19 ≤ Ti.sflatW (reg.base + i) ∧ Ti.sflatW (reg.base + i) < 3 * 2 ^ 19) ∧
          ¬ (96 * 2 ^ 12 ≤ Ti.sflatW (reg.base + i) ∧ Ti.sflatW (reg.base + i) < 121 * 2 ^ 12))) &&
  Ti.lay.yregs.all (fun reg ↦
    reg.src != .sigma || (List.range (2 ^ reg.log)).all fun i ↦
      decide (75 * 2 ^ 12 ≤ Ti.sigmaW (reg.base + i) ∧
        ¬ (1 * 2 ^ 19 ≤ Ti.sigmaW (reg.base + i) ∧ Ti.sigmaW (reg.base + i) < 3 * 2 ^ 19) ∧
        ¬ (96 * 2 ^ 12 ≤ Ti.sigmaW (reg.base + i) ∧ Ti.sigmaW (reg.base + i) < 121 * 2 ^ 12))) &&
  Ti.lay.yregs.all (fun reg ↦
    reg.src != .ks || (List.range (2 ^ reg.log)).all fun i ↦
      decide (75 * 2 ^ 12 ≤ Ti.ksW (reg.base + i) ∧
        ¬ (1 * 2 ^ 19 ≤ Ti.ksW (reg.base + i) ∧ Ti.ksW (reg.base + i) < 3 * 2 ^ 19)))

theorem regBoundsChkB_sound {copy : ℕ} {Ti : Lvm6.Ty.TInst6} (h : regBoundsChkB copy Ti = true) :
    PhB.RegBoundsOkB copy Ti := by
  simp only [regBoundsChkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨hcf, hcw⟩, hsf⟩, hsg⟩, hks⟩ := h
  refine ⟨hcf, hcw, ?_, ?_, ?_⟩
  · intro reg hr hS i hi hlt
    have hs : reg.src = .sflat := by simpa using hS
    exact ((hsf reg hr).resolve_left (not_not.mpr hs) i hi).resolve_left (not_not.mpr hlt)
  · intro reg hr hS i hi
    have hs : reg.src = .sigma := by simpa using hS
    exact (hsg reg hr).resolve_left (not_not.mpr hs) i hi
  · intro reg hr hS i hi
    have hs : reg.src = .ks := by simpa using hS
    exact (hks reg hr).resolve_left (not_not.mpr hs) i hi

/-- **Runtime guards (`guardInner4All`, `ksConstChkB`) discharge `InstOkB` for `(phiFastPure4, phiFastLeaf4)`!** -/
theorem instOkB_dep_fast (hG : guardInner4All = true)
    (hkc0 : ksConstChkB tiPure4 = true) (hkc1 : ksConstChkB tiLeaf4Copy1 = true) (x : Hdr) :
    InstOkB (iBdep x) phiFastPure4 phiFastLeaf4 := by
  have hSL := (guardInner4All_ok hG).1
  have hSP := (guardInner4All_ok hG).2.1
  have hOk0 : tiPure4.Ok := by rw [tiPure4_eq_of]; exact tiPure4Of_ok hSP
  have hLay0 : PubLayOk tiPure4 := by
    rw [tiPure4_eq_of]
    exact ⟨⟨regBase6 layPure4 .sflat, hSP.sflatReg⟩, ⟨regBase6 layPure4 .sigma, hSP.sigmaReg⟩, hSP.pubReg, hSP.noQlt⟩
  have hPhi0 : PhiOk phiFastPure4 tiPure4.Q tiPure4.lay := by
    rw [tiPure4_eq_of, phiFastPure4_eq]
    exact phiChk_ok hSP.lay hSP.phi
  have hOk1 : tiLeaf4Copy1.Ok := by
    refine ⟨?_, ?_⟩
    · rw [tiLeaf4Copy1_lay, tiLeaf4Copy1_Q]; exact hSL.lay
    · rw [src?_eq_of_lay tiLeaf4Copy1_lay, tiLeaf4Copy1_lay]; exact hSL.one
  have hLay1 : PubLayOk tiLeaf4Copy1 :=
    ⟨⟨regBase6 layLeaf4 .sflat, by rw [tiLeaf4Copy1_lay]; exact hSL.sflatReg⟩,
     ⟨regBase6 layLeaf4 .sigma, by rw [tiLeaf4Copy1_lay]; exact hSL.sigmaReg⟩,
     by rw [pubBase_eq_of_lay tiLeaf4Copy1_lay, tiLeaf4Copy1_lay]; exact hSL.pubReg,
     by rw [tiLeaf4Copy1_lay]; exact hSL.noQlt⟩
  have hPhi1 : PhiOk phiFastLeaf4 tiLeaf4Copy1.Q tiLeaf4Copy1.lay := by
    rw [tiLeaf4Copy1_Q, tiLeaf4Copy1_lay, phiFastLeaf4_eq]
    exact phiChk_ok hSL.lay hSL.phi
  exact ⟨hOk0, hLay0, hkc0, hPhi0, hOk1, hLay1, hkc1, hPhi1⟩

end Lvm6.V
