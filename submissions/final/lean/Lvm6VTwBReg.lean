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

/-- Dyadically split a region of base `b0` into pieces either fully `< lim` or fully `≥ lim`
(used for `.sflat` at `lim = 19771` / `27072` and `.ks` at `60` / `128`). -/
def splitRangeB (b0 lim minLog : ℕ) : ℕ → YReg → List YReg
  | 0, reg => [reg]
  | fuel + 1, reg =>
    if reg.log ≤ minLog then [reg]
    else if reg.base + 2 ^ reg.log ≤ b0 + lim ∨ b0 + lim ≤ reg.base then [reg]
    else
      splitRangeB b0 lim minLog fuel ⟨reg.base, reg.log - 1, reg.src⟩ ++
      splitRangeB b0 lim minLog fuel ⟨reg.base + 2 ^ (reg.log - 1), reg.log - 1, reg.src⟩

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

/-- A piece's weight: `regTermF` when `vB` is defined at its first word, else `0`. -/
def pieceTermB (Ti : TInst6) (s : YSrc) (r X : List FE2) (p : YReg) : FE2 :=
  match (PhB.pW Ti s p.base).bind NodeB.jointV with
  | none => 0
  | some _ => regTermF r X (wB Ti s) p

/-- **The factored region weight of Step-16 `1-SP`**, copy `t`, source `s`: a term per piece. -/
def regSumFB (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) : FE2 :=
  (Ti.lay.yregs.map fun reg => if (reg.src == s) = true then
    ((regSplitB Ti s t reg).map (pieceTermB Ti s r X)).sum else 0).sum

/-- **A Step-16 `1-SP` two-circuit region claim on `20` `K`-vars, factored.** -/
def regClaimBFF (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List FE2) (c0 c1 v : FE2) : FClaim :=
  ⟨fun X => c0 * regSumFB Ti0 s 0 ry X + c1 * regSumFB Ti1 s 1 ry X, v⟩

theorem sum_range_mulL {M : Type} [AddCommMonoid M] (a : ℕ) (f : ℕ → M) :
    ∀ b, ((List.range (a * b)).map f).sum = ((List.range b).map fun k => ((List.range a).map fun i => f (a * k + i)).sum).sum
  | 0 => by simp
  | b + 1 => by
    rw [Nat.mul_succ, List.range_add, List.map_append, List.sum_append, sum_range_mulL a f b, List.range_succ,
      List.map_append, List.sum_append, List.map_map]
    simp [Function.comp_def]

theorem sum_piecesW {M : Type} [AddCommMonoid M] (m : ℕ) (reg : YReg) (g : ℕ → M) :
    ((List.range (2 ^ reg.log)).map fun i => g (reg.base + i)).sum =
      ((piecesW m reg).map fun p => ((List.range (2 ^ p.log)).map fun i => g (p.base + i)).sum).sum := by
  unfold piecesW
  split
  · simp
  · rename_i h
    have e : 2 ^ reg.log = 2 ^ m * 2 ^ (reg.log - m) := by rw [← pow_add]; congr 1; omega
    rw [e, sum_range_mulL, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
    simp only [Function.comp_apply]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    rw [Nat.add_assoc]

private theorem sum_dyadic_step {M : Type} [AddCommMonoid M] (g : ℕ → M) (reg : YReg) (hlog : 1 ≤ reg.log) :
    ((List.range (2 ^ reg.log)).map fun i => g (reg.base + i)).sum =
      ((List.range (2 ^ (reg.log - 1))).map fun i => g (reg.base + i)).sum +
      ((List.range (2 ^ (reg.log - 1))).map fun i => g (reg.base + 2 ^ (reg.log - 1) + i)).sum := by
  have hpow : 2 ^ reg.log = 2 ^ (reg.log - 1) + 2 ^ (reg.log - 1) := by
    generalize hk : reg.log - 1 = k
    have hsub : reg.log = k + 1 := by omega
    rw [hsub, pow_succ]; ring
  rw [hpow, List.range_add, List.map_append, List.sum_append, List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply]; exact congrArg g (by omega)

theorem sum_splitComB {M : Type} [AddCommMonoid M] (t : ℕ) (g : ℕ → M) :
    ∀ (fuel : ℕ) (reg : YReg),
      ((List.range (2 ^ reg.log)).map fun i => g (reg.base + i)).sum =
        ((splitComB t fuel reg).map fun p => ((List.range (2 ^ p.log)).map fun i => g (p.base + i)).sum).sum
  | 0, reg => by simp [splitComB]
  | fuel + 1, reg => by
    unfold splitComB
    split_ifs with h1 h2
    · simp
    · simp
    · rw [List.map_append, List.sum_append,
        ← sum_splitComB t g fuel ⟨reg.base, reg.log - 1, reg.src⟩,
        ← sum_splitComB t g fuel ⟨reg.base + 2 ^ (reg.log - 1), reg.log - 1, reg.src⟩]
      exact sum_dyadic_step g reg (by omega)

theorem sum_splitRangeB {M : Type} [AddCommMonoid M] (b0 lim minLog : ℕ) (g : ℕ → M) :
    ∀ (fuel : ℕ) (reg : YReg),
      ((List.range (2 ^ reg.log)).map fun i => g (reg.base + i)).sum =
        ((splitRangeB b0 lim minLog fuel reg).map fun p => ((List.range (2 ^ p.log)).map fun i => g (p.base + i)).sum).sum
  | 0, reg => by simp [splitRangeB]
  | fuel + 1, reg => by
    unfold splitRangeB
    split_ifs with h1 h2
    · simp
    · simp
    · rw [List.map_append, List.sum_append,
        ← sum_splitRangeB b0 lim minLog g fuel ⟨reg.base, reg.log - 1, reg.src⟩,
        ← sum_splitRangeB b0 lim minLog g fuel ⟨reg.base + 2 ^ (reg.log - 1), reg.log - 1, reg.src⟩]
      exact sum_dyadic_step g reg (by omega)

theorem sum_splitAlignB {M : Type} [AddCommMonoid M] (Ti : TInst6) (s : YSrc) (minLog : ℕ) (g : ℕ → M) :
    ∀ (fuel : ℕ) (reg : YReg),
      ((List.range (2 ^ reg.log)).map fun i => g (reg.base + i)).sum =
        ((splitAlignB Ti s minLog fuel reg).map fun p => ((List.range (2 ^ p.log)).map fun i => g (p.base + i)).sum).sum
  | 0, reg => by simp [splitAlignB]
  | fuel + 1, reg => by
    unfold splitAlignB
    dsimp only
    split_ifs with h1
    · simp
    · rw [List.map_append, List.sum_append,
        ← sum_splitAlignB Ti s minLog g fuel ⟨reg.base, reg.log - 1, reg.src⟩,
        ← sum_splitAlignB Ti s minLog g fuel ⟨reg.base + 2 ^ (reg.log - 1), reg.log - 1, reg.src⟩]
      exact sum_dyadic_step g reg (by omega)

theorem sum_regSplitB {M : Type} [AddCommMonoid M] (Ti : TInst6) (s : YSrc) (t : ℕ) (reg : YReg) (g : ℕ → M) :
    ((List.range (2 ^ reg.log)).map fun i => g (reg.base + i)).sum =
      ((regSplitB Ti s t reg).map fun p => ((List.range (2 ^ p.log)).map fun i => g (p.base + i)).sum).sum := by
  cases s with
  | com => exact sum_splitComB t g 15 reg
  | sflat => exact sum_splitAlignB Ti .sflat 0 g 16 reg
  | sigma => exact sum_piecesW 10 reg g
  | ks => exact sum_splitAlignB Ti .ks 0 g 12 reg
  | _ => exact sum_piecesW 16 reg g

theorem pieceTermB_eq (Ti : TInst6) (s : YSrc) (r X : List FE2) (p : YReg)
    (hp : pieceOkB Ti s p = true) :
    pieceTermB Ti s r X p = ((List.range (2 ^ p.log)).map fun i =>
      eqAtF r (p.base + i) * ((PhB.pW Ti s (p.base + i)).bind NodeB.jointV).elim 0 fun j => eqAtF X j).sum := by
  unfold pieceOkB at hp
  unfold pieceTermB
  cases h0 : (PhB.pW Ti s p.base).bind NodeB.jointV with
  | none =>
    rw [h0] at hp
    simp only [List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none] at hp
    symm
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [hp i (List.mem_range.mp hi)]
    simp [Option.elim]
  | some w0 =>
    rw [h0] at hp
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hp
    have hw : ∀ i < 2 ^ p.log, wB Ti s (p.base + i) = wB Ti s p.base + i := fun i hi => by
      simp only [wB, hp i hi, h0, Option.getD_some]
    rw [regTermF_eq r X (wB Ti s) p hw]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    rw [hp i hi', wB, hp i hi', Option.getD_some]
    rfl

theorem regSumFB_eq (Ti : TInst6) (s : YSrc) (t : ℕ) (h : regPiecesB Ti s t = true) (r X : List FE2) :
    regSumFB Ti s t r X = regSumW Ti (· == s)
      (fun y => eqAtF r y * ((PhB.pW Ti s y).bind NodeB.jointV).elim 0 fun i => eqAtF X i) := by
  unfold regSumFB regSumW
  simp only [regPiecesB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine congrArg List.sum (List.map_congr_left fun reg hreg => ?_)
  split
  · rename_i hs
    have hs' : reg.src = s := by simpa using hs
    have hp := (h reg hreg).resolve_left (not_not.mpr hs')
    rw [sum_regSplitB Ti s t reg (fun y => eqAtF r y * ((PhB.pW Ti s y).bind NodeB.jointV).elim 0 fun i => eqAtF X i)]
    refine congrArg List.sum (List.map_congr_left fun p hp' => ?_)
    exact pieceTermB_eq Ti s r X p (hp p hp')
  · rfl

theorem regClaimBFF_eq (Ti0 Ti1 : TInst6) (s : YSrc)
    (h0 : regPiecesB Ti0 s 0 = true) (h1 : regPiecesB Ti1 s 1 = true)
    (ry : List FE2) (c0 c1 v : FE2) : regClaimBFF Ti0 Ti1 s ry c0 c1 v = regClaimBF Ti0 Ti1 s ry c0 c1 v := by
  unfold regClaimBFF regClaimBF
  congr 1
  funext X
  rw [regSumFB_eq Ti0 s 0 h0, regSumFB_eq Ti1 s 1 h1]

/-- Step-16 `1-SP` factored typed claims on `M_32 = 21` (`liftTowerF` of `regionTotalF`). -/
def claimsBFF (Ti0 Ti1 : TInst6) (o : OutBF) : List FClaim :=
  [liftTowerF (regionTotalF (regClaimBFF Ti0 Ti1) o.ry o.c0 o.c1 (sumF o.rv))]

theorem claimsBFF_eq (Ti0 Ti1 : TInst6) (h : regChkB Ti0 Ti1 = true) (o : OutBF) :
    claimsBFF Ti0 Ti1 o = claimsBF Ti0 Ti1 o := by
  simp only [regChkB, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Bool.and_eq_true] at h
  obtain ⟨⟨hsg0, hsg1⟩, ⟨hcm0, hcm1⟩, ⟨hsf0, hsf1⟩, ⟨hks0, hks1⟩⟩ := h
  simp only [claimsBFF, claimsBF, regionTotalF,
    regClaimBFF_eq Ti0 Ti1 .com hcm0 hcm1,
    regClaimBFF_eq Ti0 Ti1 .sflat hsf0 hsf1,
    regClaimBFF_eq Ti0 Ti1 .sigma hsg0 hsg1,
    regClaimBFF_eq Ti0 Ti1 .ks hks0 hks1]

/-- The fast typed claims at the deployed two-circuit Step-16 `1-SP` base (`tiPure4`, `tiLeaf4Copy1`). -/
def tyFfast (_x : Hdr) (o : OutBF) : List FClaim := claimsBFF tiPure4 tiLeaf4Copy1 o

end Lvm6.V
end BroadLvm6VTwBReg
