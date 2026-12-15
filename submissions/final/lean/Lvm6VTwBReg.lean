-- Factored region claims at shape B (`M = 22`, zero `comRuns`, zero `SpongeTranspose`, zero Hotwire):
-- each result region splits into aligned 512-word pieces on which `vB t` is a pure shift
-- or `none`, so all four sources (`com`, `sflat`, `sigma`, `ks`) evaluate in microseconds via `regTermF`.
import Lvm6VTwBInst
import Lvm6VPhiReg
import Lvm6PhiStrF

/-!
# Factored region claims at shape B (`M = 22`)

* `wB Ti s t`, `piecesW (pieceLogB s) reg`, `pieceOkB Ti s t p`, `regPiecesB Ti s t`, `regChkB Ti`.
* `pieceTermB`, `regSumFB`, `regClaimBFF`, `claimsBFF`, **`claimsBFF_eq`**, `tyFfast`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 regSumW)
open Finset

/-- Copy `t`'s B-stack word of region word `y` of source `s` (`0` off the view). -/
def wB (Ti : TInst6) (s : YSrc) (t y : ℕ) : ℕ := (NodeB.vB t (PhB.pW Ti s y)).getD 0

/-- **A region's pieces**: aligned runs of `2^m` words (the region itself when `log ≤ m`). -/
def piecesW (m : ℕ) (reg : YReg) : List YReg :=
  if reg.log ≤ m then [reg] else (List.range (2 ^ (reg.log - m))).map fun k => ⟨reg.base + 2 ^ m * k, m, reg.src⟩

/-- **Start-up check of a piece**: copy `t`'s word map is undefined on all of it, or a shift on it. -/
def pieceOkB (Ti : TInst6) (s : YSrc) (t : ℕ) (p : YReg) : Bool :=
  match NodeB.vB t (PhB.pW Ti s p.base) with
  | none => (List.range (2 ^ p.log)).all fun i => (NodeB.vB t (PhB.pW Ti s (p.base + i))).isNone
  | some w0 => (List.range (2 ^ p.log)).all fun i => NodeB.vB t (PhB.pW Ti s (p.base + i)) == some (w0 + i)

/-- Only the committed result source moves in 512-word blocks. -/
def pieceLogB : YSrc → ℕ
  | .com => 9
  | _ => 16

/-- **Start-up check**: every aligned piece of every region of source `s` passes `pieceOkB` at copy `t`. -/
def regPiecesB (Ti : TInst6) (s : YSrc) (t : ℕ) : Bool :=
  Ti.lay.yregs.all fun reg => reg.src != s || (piecesW (pieceLogB s) reg).all (pieceOkB Ti s t)

/-- **The start-up check** for Shape B's factored region claims (`sigma`, `com`, `ks`; `sflat` is proved from
`StreamRegs6`). -/
def regChkB (Ti : TInst6) : Bool :=
  [YSrc.sigma, YSrc.com, YSrc.ks].all fun s => [0, 1].all fun t => regPiecesB Ti s t

/-- A piece's weight: `regTermF` when copy `t`'s map is defined at its first word, else `0`. -/
def pieceTermB (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) (p : YReg) : FE2 :=
  match NodeB.vB t (PhB.pW Ti s p.base) with
  | none => 0
  | some _ => regTermF r X (wB Ti s t) p

/-- **The factored region weight of shape B**, copy `t`, source `s`: a term per piece. -/
def regSumFB (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) : FE2 :=
  (Ti.lay.yregs.map fun reg => if (reg.src == s) = true then
    ((piecesW (pieceLogB s) reg).map (pieceTermB Ti s t r X)).sum else 0).sum

/-- Reuse the two high-bit tables and the common nine-bit low factor for every result block. -/
def fastPiece (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) (R P : Array FE2)
    (lo : FE2) (p : YReg) : FE2 :=
  match NodeB.vB t (PhB.pW Ti s p.base) with
  | none => 0
  | some w =>
    if p.log = 9 ∧ 9 ≤ r.length ∧ 9 ≤ X.length ∧ p.base % 512 = 0 ∧ w % 512 = 0 ∧
        p.base / 512 < 2 ^ (r.drop 9).length ∧ w / 512 < 2 ^ (X.drop 9).length then
      R.getD (p.base / 512) 0 * P.getD (w / 512) 0 * lo
    else regTermF r X (wB Ti s t) p

theorem fastPiece_eq (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) (p : YReg) :
    fastPiece Ti s t r X (kerF (r.drop 9)) (kerF (X.drop 9)) (wPre (r.take 9) (X.take 9) 512).1 p =
      pieceTermB Ti s t r X p := by
  unfold fastPiece pieceTermB
  cases h : NodeB.vB t (PhB.pW Ti s p.base) with
  | none => rfl
  | some w =>
    simp only
    split
    · rename_i hg
      obtain ⟨hl,hr,hX,hb,hw,hu,hv⟩ := hg
      have hwb : wB Ti s t p.base = w := by simp [wB,h]
      rw [kerF_getD _ _ hu, kerF_getD _ _ hv]
      simp only [regTermF, hl, hwb, show 2 ^ 9 = (512 : ℕ) by decide, hr, hX, hb, hw, and_self, ↓reduceIte]
    · rfl

def fastReg (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) : FE2 :=
  if s = .com ∧ r.length = 21 ∧ X.length = 22 then
    let R := kerF (r.drop 9)
    let P := kerF (X.drop 9)
    let lo := (wPre (r.take 9) (X.take 9) 512).1
    (Ti.lay.yregs.map fun reg => if (reg.src == s) = true then
      ((piecesW (pieceLogB s) reg).map (fastPiece Ti s t r X R P lo)).sum else 0).sum
  else regSumFB Ti s t r X

theorem fastReg_eq (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) :
    fastReg Ti s t r X = regSumFB Ti s t r X := by
  unfold fastReg
  split
  · have e := funext (fastPiece_eq Ti s t r X)
    dsimp only
    rw [e]
    rfl
  · rfl
/-- **A shape-B region claim, factored.** -/
def regClaimBFF (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) : FClaim :=
  ⟨fun X =>
    let rty := [ry2.getD yVars 0]
    let ry := ry2.take yVars
    eqAtF rty 0 * fastReg Ti s 0 ry X + eqAtF rty 1 * fastReg Ti s 1 ry X, v⟩

/-- A sum over `a·b` indices, by blocks of `a`. -/
theorem sum_range_mulL {M : Type} [AddCommMonoid M] (a : ℕ) (f : ℕ → M) :
    ∀ b, ((List.range (a * b)).map f).sum = ((List.range b).map fun k => ((List.range a).map fun i => f (a * k + i)).sum).sum
  | 0 => by simp
  | b + 1 => by
    rw [Nat.mul_succ, List.range_add, List.map_append, List.sum_append, sum_range_mulL a f b, List.range_succ,
      List.map_append, List.sum_append, List.map_map]
    simp [Function.comp_def]

/-- **A region's word sum is the sum of its pieces' word sums** (any piece size `2^m`). -/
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

theorem pieceTermB_eq (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) (p : YReg)
    (hp : pieceOkB Ti s t p = true) :
    pieceTermB Ti s t r X p = ((List.range (2 ^ p.log)).map fun i =>
      eqAtF r (p.base + i) * (NodeB.vB t (PhB.pW Ti s (p.base + i))).elim 0 fun j => eqAtF X j).sum := by
  unfold pieceOkB at hp
  unfold pieceTermB
  cases h0 : NodeB.vB t (PhB.pW Ti s p.base) with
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
    have hw : ∀ i < 2 ^ p.log, wB Ti s t (p.base + i) = wB Ti s t p.base + i := fun i hi => by
      simp only [wB, hp i hi, h0, Option.getD_some]
    rw [regTermF_eq r X (wB Ti s t) p hw]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    rw [hp i hi', wB, hp i hi', Option.getD_some]
    rfl

theorem regSumFB_eq (Ti : TInst6) (s : YSrc) (t : ℕ) (h : regPiecesB Ti s t = true) (r X : List FE2) :
    regSumFB Ti s t r X = regSumW Ti (· == s)
      (fun y => eqAtF r y * (NodeB.vB t (PhB.pW Ti s y)).elim 0 fun i => eqAtF X i) := by
  unfold regSumFB regSumW
  simp only [regPiecesB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine congrArg List.sum (List.map_congr_left fun reg hreg => ?_)
  split
  · rename_i hs
    have hs' : reg.src = s := by simpa using hs
    have hp := (h reg hreg).resolve_left (not_not.mpr hs')
    rw [sum_piecesW (pieceLogB s) reg (fun y => eqAtF r y * (NodeB.vB t (PhB.pW Ti s y)).elim 0 fun i => eqAtF X i)]
    refine congrArg List.sum (List.map_congr_left fun p hp' => ?_)
    exact pieceTermB_eq Ti s t r X p (hp p hp')
  · rfl

theorem regClaimBFF_eq (Ti : TInst6) (s : YSrc) (h0 : regPiecesB Ti s 0 = true) (h1 : regPiecesB Ti s 1 = true)
    (ry2 : List FE2) (v : FE2) : regClaimBFF Ti s ry2 v = regClaimBF Ti s ry2 v := by
  unfold regClaimBFF regClaimBF
  congr 1
  funext X
  dsimp only
  rw [fastReg_eq, fastReg_eq, Finset.sum_range_succ, Finset.sum_range_one, regSumFB_eq Ti s 0 h0, regSumFB_eq Ti s 1 h1]

/-- **`S_flat` passes `regPiecesB` directly from `StreamRegs6`** (one `2^16` piece, `vB_rec` + `stB_add`). -/
theorem sflat_pieces (Ti : TInst6) (hS : QD.StreamRegs6 Ti) (t : ℕ) : regPiecesB Ti .sflat t = true := by
  obtain ⟨bs, _, hsf, _, hsw, _⟩ := hS
  rw [regPiecesB, List.all_eq_true]
  intro reg hreg
  by_cases hs : reg.src = .sflat
  · have hmem : reg ∈ Ti.lay.yregs.filter (fun r => r.src == .sflat) :=
      List.mem_filter.mpr ⟨hreg, by simp [hs]⟩
    rw [hsf, List.mem_singleton] at hmem
    subst hmem
    have h16 : Ty.relayRounds = 16 := rfl
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, pieceLogB, piecesW, h16, le_refl, ↓reduceIte,
      List.all_cons, List.all_nil, Bool.and_true]
    right
    unfold pieceOkB
    have hp0 : PhB.pW Ti .sflat bs = Ty.recOff + 0 := by
      have := hsw 0 (by rw [h16]; norm_num)
      rw [Nat.add_zero] at this
      simp only [PhB.pW, this, show (0 : ℕ) < 2 ^ 16 by norm_num, ↓reduceIte]
    have hv0 : NodeB.vB t (PhB.pW Ti .sflat bs) = some (NodeB.stB t 0) := by
      rw [hp0]; exact NodeB.vB_rec t (by norm_num)
    rw [hv0, List.all_eq_true]
    intro i hi
    have hi' : i < 2 ^ 16 := List.mem_range.mp hi
    have hpi : PhB.pW Ti .sflat (bs + i) = Ty.recOff + i := by
      have := hsw i (by rw [h16]; exact hi')
      simp only [PhB.pW, this, hi', ↓reduceIte]
    rw [hpi, NodeB.vB_rec t hi', beq_iff_eq, Option.some.injEq,
      show i = 0 + i from (Nat.zero_add i).symm, NodeB.stB_add t 0 i, Nat.zero_add]
  · simp [hs]

/-- Shape B's factored typed claims. -/
def claimsBFF (Ti : TInst6) (o : OutBF) : List FClaim :=
  [regionTotalF (regClaimBFF Ti) o.ry2 (sumF o.rv)]

theorem claimsBFF_eq (Ti : TInst6) (hS : QD.StreamRegs6 Ti) (h : regChkB Ti = true) (o : OutBF) :
    claimsBFF Ti o = claimsBF Ti o := by
  simp only [regChkB, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h
  obtain ⟨⟨hsg0, hsg1⟩, ⟨hcm0, hcm1⟩, ⟨hks0, hks1⟩⟩ := h
  simp only [claimsBFF, claimsBF, regionTotalF,
    regClaimBFF_eq Ti .com hcm0 hcm1,
    regClaimBFF_eq Ti .sflat (sflat_pieces Ti hS 0) (sflat_pieces Ti hS 1),
    regClaimBFF_eq Ti .sigma hsg0 hsg1,
    regClaimBFF_eq Ti .ks hks0 hks1]

/-- The fast typed claims at the deployed base. -/
def tyFfast (_x : Hdr) (o : OutBF) : List FClaim := claimsBFF base6.Ti o

end Lvm6.V
