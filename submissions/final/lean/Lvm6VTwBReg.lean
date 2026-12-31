import CombinedFollow
import Lvm6VTwBClaims
import PackedBundle0266
import Lvm6Inner4Rel
import PackedBundle0224

section BroadLvm6VTwBInst
-- Deployed two-circuit Step-16 `1-SP` instance (`Copy 0 = Pure4` (`tiPure4` / `phiFastPure4`),
-- `Copy 1 = Leaf4` (`tiLeaf4Copy1` / `phiFastLeaf4`), 44-var `Φ_both` acc, zero legacy 3L imports!).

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
end BroadLvm6VTwBInst

section BroadLvm6VTwBReg
-- Factored two-circuit region claims at Step-16 `1-SP` (`M_K = 20` `K`-words / `M_32 = 21` `GF(2^32)`-words):
-- Copy 0 = `tiPure4` + Copy 1 = `tiLeaf4Copy1`, dyadic `B = 64` `com` repacking, dyadic `.sflat` & `.ks` splitting,
-- `2^10`-word `.sigma` pieces, `liftTowerF` on `regionTotalF`. Zero legacy 3L imports!

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 regSumW)
open Lvm6.Tower32 (liftTowerF)
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Finset

/-- The Step-16 `M_K = 20` `K`-stack word of region word `y` of source `s` (`0` off the view). -/
def wB (Ti : TInst6) (s : YSrc) (y : ℕ) : ℕ := ((PhB.pW Ti s y).bind NodeB.jointV).getD 0

/-- **A region's pieces**: aligned runs of `2^m` words (the region itself when `log ≤ m`). -/
def piecesW (m : ℕ) (reg : YReg) : List YReg :=
  if reg.log ≤ m then [reg] else (List.range (2 ^ (reg.log - m))).map fun k => ⟨reg.base + 2 ^ m * k, m, reg.src⟩

/-- Check whether `B = 64` pages `[p0, p0 + len)` of copy `t`'s `com` map are either all `none`
or a destination-aligned contiguous shift (`d0 % len = 0` and `comPage t (p0 + k) = some (d0 + k)`). -/
def pagesContigB (t p0 len : ℕ) : Bool :=
  match NodeB.comPage t p0 with
  | none => (List.range len).all fun k => (NodeB.comPage t (p0 + k)).isNone
  | some d0 => decide (d0 % len = 0) &&
      (List.range len).all fun k => NodeB.comPage t (p0 + k) == some (d0 + k)

/-- Dyadically split a `com` region down to `2^6 = 64`-word pages, stopping whenever
all pages in a piece form a single aligned shift or are all `none`. -/
def splitComB (t : ℕ) : ℕ → YReg → List YReg
  | 0, reg => [reg]
  | fuel + 1, reg =>
    if reg.log ≤ 6 ∨ reg.base % 64 ≠ 0 then [reg]
    else if pagesContigB t (reg.base / 64) (2 ^ (reg.log - 6)) then [reg]
    else
      splitComB t fuel ⟨reg.base, reg.log - 1, reg.src⟩ ++
        splitComB t fuel ⟨reg.base + 2 ^ (reg.log - 1), reg.log - 1, reg.src⟩

/-- **Start-up check of a piece**: `vB` on `pW Ti s` is `none` on all of it, or a contiguous shift `w0 + i`. -/
def pieceOkB (Ti : TInst6) (s : YSrc) (p : YReg) : Bool :=
  match (PhB.pW Ti s p.base).bind NodeB.jointV with
  | none => (List.range (2 ^ p.log)).all fun i => ((PhB.pW Ti s (p.base + i)).bind NodeB.jointV).isNone
  | some w0 => (List.range (2 ^ p.log)).all fun i => (PhB.pW Ti s (p.base + i)).bind NodeB.jointV == some (w0 + i)

/-- Dyadic aligned splitter for `.sflat`/`.ks`: splits down to `minLog`, stopping whenever `pieceOkB` AND
destination alignment (`w0 % 2^p.log = 0`) hold! -/
def splitAlignB (Ti : TInst6) (s : YSrc) (minLog : ℕ) : ℕ → YReg → List YReg
  | 0, reg => [reg]
  | fuel + 1, reg =>
    let aligned : Bool :=
      match (PhB.pW Ti s reg.base).bind NodeB.jointV with
      | none => true
      | some w0 => decide (w0 % 2 ^ reg.log = 0)
    if reg.log ≤ minLog ∨ (aligned && pieceOkB Ti s reg) then [reg]
    else
      splitAlignB Ti s minLog fuel ⟨reg.base, reg.log - 1, reg.src⟩ ++
      splitAlignB Ti s minLog fuel ⟨reg.base + 2 ^ (reg.log - 1), reg.log - 1, reg.src⟩

/-- **A region's pieces for Step-16 `1-SP`**:
* `.com`: dyadic `B = 64` `splitComB` (`101` Copy 0 + `190` Copy 1 moves);
* `.sflat`: dyadic `splitAlignB` (`STREAM_0/1` + embedded `SIG_0/1` at `+28672`);
* `.sigma`: `2^10`-word aligned pieces (`479 * 2^11` / `495 * 2^11`);
* `.ks`: dyadic `splitAlignB` down to `log = 1` (`54` / `60` active boundaries + `X`). -/
def regSplitB (Ti : TInst6) (s : YSrc) (t : ℕ) (reg : YReg) : List YReg :=
  match s with
  | .com   => splitComB t 15 reg
  | .sflat => splitAlignB Ti .sflat 0 16 reg
  | .sigma => piecesW 10 reg
  | .ks    => splitAlignB Ti .ks 0 12 reg
  | _      => piecesW 16 reg

/-- **Start-up check**: every piece of every region of source `s` passes `pieceOkB`. -/
def regPiecesB (Ti : TInst6) (s : YSrc) (t : ℕ) : Bool :=
  Ti.lay.yregs.all fun reg => reg.src != s || (regSplitB Ti s t reg).all (pieceOkB Ti s)

/-- **The start-up check** for Step-16 `1-SP` factored two-circuit region claims (all 4 sources!). -/
def regChkB (Ti0 Ti1 : TInst6) : Bool :=
  [YSrc.sigma, YSrc.com, YSrc.sflat, YSrc.ks].all fun s => regPiecesB Ti0 s 0 && regPiecesB Ti1 s 1

end Lvm6.V
end BroadLvm6VTwBReg
