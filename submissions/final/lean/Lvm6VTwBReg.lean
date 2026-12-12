-- New for H6 (shape B, helper L3): shape B's region claims in factored form (as P17's `regClaimFF`, `Lvm6VPhiReg`).
-- w44 (moved result pieces): copy `t`'s word map `y ↦ vB t (pW s y)` is a shift on every aligned piece of `2^16` words (`2^15` for the flat stream; `2^10` inside `splitB`'s pieces, w43: `2^6` in `com` piece 1)
-- of a region, or undefined on the whole piece (start-up check `regPiecesB`), so each copy's region weight is a sum
-- over pieces of `eq(r_hi)·eq(X_hi)·wPre` (about `3·16` products each) instead of a sum over `2^l` words.
import Lvm6VTwBMA
import Lvm6VTwBInst
import Lvm6VPhiReg

/-!
# Factored region claims at shape B

* `wB Ti s t`; `piecesB reg` (a region's aligned pieces of `2^16` words (`2^15` for the flat stream), or the region itself when smaller;
  w44: `splitB`'s coarse pieces cut into `2^10`-word pieces, w43: `2^6` for `com` piece 1, `fineB`);
  `pieceOkB Ti s t p` (copy `t`'s word map is a shift on the piece, or undefined on all of it: those words have no B
  place and read `0`); `regPiecesB`, `regChkB Ti` (the start-up checks of the three sources at both copies).
* `sum_piecesB`: a region's word sum is the sum of its pieces' word sums.
* `regSumFB` (a factored term per defined piece, `0` per undefined piece), **`regSumFB_eq`** (`= regSumW … vB`
  under the check), `regClaimBFF`, **`regClaimBFF_eq`** (`= regClaimBF` under the checks), `claimsBFF`,
  **`claimsBFF_eq`**; `sflat_pieces` (the `S_flat` region's pieces from `StreamRegs6`, no start-up scan).
* **`VSBdep_spec : VSBdep = VSBdepSpec`**.
* **`VSBfast := VSBc (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep base6.P.eval8 tyFfast`**, **`VSBfast_eq : VSBfast =
  VSBspec (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep tyCdep`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 regSumW)
open Finset

/-- **The deployed computable shape-B runner is the specified one** (no hypothesis left). -/
theorem VSBdep_spec : VSBdep = VSBdepSpec := VSBdep_eq (maokB iBdep)

/-- Copy `t`'s B-stack word of region word `y` of source `s` (`0` off the view). -/
def wB (Ti : TInst6) (s : YSrc) (t y : ℕ) : ℕ := (NodeB.vB t (PhB.pW Ti s y)).getD 0

/-- **A region's pieces**: aligned runs of `2^16` words (`2^15` for the flat stream) (the region itself when it has at most `2^16` words). -/
def piecesW (m : ℕ) (reg : YReg) : List YReg :=
  if reg.log ≤ m then [reg] else (List.range (2 ^ (reg.log - m))).map fun k => ⟨reg.base + 2 ^ m * k, m, reg.src⟩

/-- The coarse piece size: `2^16` words (`2^15` for the flat stream). -/
def coarseB (reg : YReg) : ℕ := if reg.src == .sflat then 15 else 16

/-- w44: the coarse pieces cut into finer pieces: `com` pieces 0 and 7 (moved block by block), (w43) `com` piece 1
(moved by 64-word blocks) and the flat stream's piece 4 (its first `2^11` words hold the signature; the rest has no
place). The prover's `split_b`. -/
def splitB (s : YSrc) (k : ℕ) : Bool := (s == .com && (k == 0 || k == 1 || k == 7)) || (s == .sflat && k == 4)

/-- w43: the fine piece size of a split coarse piece: `2^6` words for `com` piece 1, `2^10` otherwise. -/
def fineB (s : YSrc) (k : ℕ) : ℕ := if (s == .com && k == 1) = true then 6 else 10

/-- Pieces of `2^16` words (`2^15` for the flat stream), `splitB`'s cut into pieces of `2^fineB`. -/
def piecesB (reg : YReg) : List YReg :=
  (piecesW (coarseB reg) reg).flatMap fun p =>
    if decide (coarseB reg < reg.log) && splitB reg.src ((p.base - reg.base) / 2 ^ coarseB reg) then
      piecesW (fineB reg.src ((p.base - reg.base) / 2 ^ coarseB reg)) p
    else [p]

/-- **Start-up check of a piece**: copy `t`'s word map is undefined on all of it, or a shift on it. -/
def pieceOkB (Ti : TInst6) (s : YSrc) (t : ℕ) (p : YReg) : Bool :=
  match NodeB.vB t (PhB.pW Ti s p.base) with
  | none => (List.range (2 ^ p.log)).all fun i => (NodeB.vB t (PhB.pW Ti s (p.base + i))).isNone
  | some w0 => (List.range (2 ^ p.log)).all fun i => NodeB.vB t (PhB.pW Ti s (p.base + i)) == some (w0 + i)

/-- **Start-up check**: every piece of every region of source `s` passes `pieceOkB` at copy `t`. -/
def regPiecesB (Ti : TInst6) (s : YSrc) (t : ℕ) : Bool :=
  Ti.lay.yregs.all fun reg => reg.src != s || (piecesB reg).all (pieceOkB Ti s t)

/-- **The start-up checks** of shape B's region claims (three sources, two copies). -/
def regChkB (Ti : TInst6) : Bool :=
  [YSrc.sigma, YSrc.com, YSrc.ks].all fun s => [0, 1].all fun t => regPiecesB Ti s t

/-- A piece's weight: `regTermFM` when copy `t`'s map is defined at its first word, else `0`. -/
def pieceTermB (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) (p : YReg) : FE2 :=
  match NodeB.vB t (PhB.pW Ti s p.base) with
  | none => 0
  | some _ => regTermFM r X (wB Ti s t) p

/-- **The factored region weight of shape B**, copy `t`, source `s`: a term per piece. -/
def regSumFB (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) : FE2 :=
  (Ti.lay.yregs.map fun reg => if (reg.src == s) = true then ((piecesB reg).map (pieceTermB Ti s t r X)).sum else 0).sum

/-- **A shape-B region claim, factored.** -/
def regClaimBFF (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) : FClaim :=
  ⟨fun X =>
    let rty := [ry2.getD yVars 0]
    let ry := ry2.take yVars
    eqAtF rty 0 * regSumFB Ti s 0 ry X + eqAtF rty 1 * regSumFB Ti s 1 ry X, v⟩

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

/-- A sum over a list refined piecewise is the sum over the list when each refinement keeps its piece's sum. -/
theorem sum_flatMap_eq {M : Type} [AddCommMonoid M] (l : List YReg) (h : YReg → List YReg) (F : YReg → M)
    (hF : ∀ p ∈ l, ((h p).map F).sum = F p) : ((l.flatMap h).map F).sum = (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [hF a (by simp), ih (fun p hp => hF p (by simp [hp]))]

theorem sum_piecesB {M : Type} [AddCommMonoid M] (reg : YReg) (g : ℕ → M) :
    ((List.range (2 ^ reg.log)).map fun i => g (reg.base + i)).sum =
      ((piecesB reg).map fun p => ((List.range (2 ^ p.log)).map fun i => g (p.base + i)).sum).sum := by
  rw [sum_piecesW (coarseB reg) reg g, piecesB, sum_flatMap_eq]
  intro p _
  split
  · exact (sum_piecesW _ p g).symm
  · simp

/-- **A checked piece's factored weight is its word sum.** -/
theorem pieceTermB_eq (Ti : TInst6) (s : YSrc) (t : ℕ) (p : YReg) (h : pieceOkB Ti s t p = true) (r X : List FE2) :
    pieceTermB Ti s t r X p = ((List.range (2 ^ p.log)).map fun i =>
      eqAtF r (p.base + i) * (NodeB.vB t (PhB.pW Ti s (p.base + i))).elim 0 fun j => eqAtF X j).sum := by
  cases h0 : NodeB.vB t (PhB.pW Ti s p.base) with
  | none =>
    simp only [pieceOkB, h0, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none] at h
    simp only [pieceTermB, h0]
    symm
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [h i (List.mem_range.mp hi)]
    simp
  | some w0 =>
    simp only [pieceOkB, h0, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    simp only [pieceTermB, h0]
    have hw : ∀ i < 2 ^ p.log, wB Ti s t (p.base + i) = wB Ti s t p.base + i := fun i hi => by
      simp only [wB, h i hi, h0, Option.getD_some]
    rw [regTermFM_eq, regTermF_eq r X (wB Ti s t) p hw]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    simp only [wB, h i (List.mem_range.mp hi), Option.getD_some, Option.elim]

/-- **The factored weight is the word sum** under the check. -/
theorem regSumFB_eq (Ti : TInst6) (s : YSrc) (t : ℕ) (h : regPiecesB Ti s t = true) (r X : List FE2) :
    regSumFB Ti s t r X =
      regSumW Ti (· == s) (fun y => eqAtF r y * (NodeB.vB t (PhB.pW Ti s y)).elim 0 fun i => eqAtF X i) := by
  unfold regSumFB regSumW
  simp only [regPiecesB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine congrArg List.sum (List.map_congr_left fun reg hreg => ?_)
  split
  · rename_i hs
    have hs' : reg.src = s := by simpa using hs
    rcases h reg hreg with h1 | h1
    · exact absurd hs' h1
    · refine Eq.trans ?_ (sum_piecesB reg (fun y => eqAtF r y * (NodeB.vB t (PhB.pW Ti s y)).elim 0 fun i => eqAtF X i)).symm
      exact congrArg List.sum (List.map_congr_left fun p hp => pieceTermB_eq Ti s t p (h1 p hp) r X)
  · rfl

theorem regClaimBFF_eq (Ti : TInst6) (s : YSrc) (h : ∀ t ∈ [0, 1], regPiecesB Ti s t = true)
    (ry2 : List FE2) (v : FE2) : regClaimBFF Ti s ry2 v = regClaimBF Ti s ry2 v := by
  unfold regClaimBFF regClaimBF
  congr 1
  funext X
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  dsimp only
  rw [regSumFB_eq Ti s 0 (h 0 (by simp)), regSumFB_eq Ti s 1 (h 1 (by simp))]

/-- `StreamRegs6` gives `regPiecesB` for `.sflat` at both copies without scanning `2^18` words at startup: the
`S_flat` region (`2^18` words) has eight coarse pieces: four shifts on `stB t` (the trace), piece 4 cut into 32 pieces
of `2^10` (two shifts onto the signature block, thirty unplaced), and three unplaced pieces (w44). -/
theorem sflat_pieces {Ti : TInst6} (hS : Lvm6.QD.StreamRegs6 Ti) (t : ℕ) : regPiecesB Ti .sflat t = true := by
  obtain ⟨bs, _, hsf, -, hsW, -⟩ := hS
  have hreg : ∀ reg ∈ Ti.lay.yregs, reg.src = .sflat → reg = ⟨bs, Lvm6.Ty.relayRounds, .sflat⟩ := by
    intro reg hmem hs
    have hf : reg ∈ Ti.lay.yregs.filter (fun r => r.src == .sflat) :=
      List.mem_filter.mpr ⟨hmem, by simp [hs]⟩
    rw [hsf] at hf
    simpa using hf
  have hpw : ∀ n < 2 ^ 18, PhB.pW Ti .sflat (bs + n) = 33 * 2 ^ 18 + n := by
    intro n hn
    have hsw : Ti.sflatW (bs + n) = n := hsW n hn
    simp only [PhB.pW, hsw, hn, ↓reduceIte, Lvm6.Ty.recOff]
  -- a run of stream words below `2^17 + 2^11` inside one aligned `2^16` piece is a shift on `stB t`
  have hshift : ∀ (p : YReg) (n0 : ℕ), p.base = bs + n0 → n0 + 2 ^ p.log ≤ 2 ^ 17 + 2 ^ 11 →
      n0 % 2 ^ 16 + 2 ^ p.log ≤ 2 ^ 16 → pieceOkB Ti .sflat t p = true := by
    intro p n0 hb h1 h2
    have hpos : 0 < 2 ^ p.log := Nat.two_pow_pos _
    have e : ∀ i < 2 ^ p.log, PhB.pW Ti .sflat (p.base + i) = 33 * 2 ^ 18 + (n0 + i) := fun i hi => by
      rw [hb, Nat.add_assoc]; exact hpw _ (by omega)
    have h0 : NodeB.vB t (PhB.pW Ti .sflat p.base) = some (NodeB.stB t n0) := by
      rw [show p.base = p.base + 0 by rfl, e 0 hpos, Nat.add_zero]
      exact NodeB.vB_rec t (by omega)
    simp only [pieceOkB, h0, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro i hi
    rw [e i hi, NodeB.vB_rec t (by omega), NodeB.stB_add t (by omega)]
  -- a run of stream words from `2^17 + 2^11` has no place
  have hnone : ∀ (p : YReg) (n0 : ℕ), p.base = bs + n0 → 2 ^ 17 + 2 ^ 11 ≤ n0 → n0 + 2 ^ p.log ≤ 2 ^ 18 →
      pieceOkB Ti .sflat t p = true := by
    intro p n0 hb h1 h2
    have hpos : 0 < 2 ^ p.log := Nat.two_pow_pos _
    have e : ∀ i < 2 ^ p.log, PhB.pW Ti .sflat (p.base + i) = 33 * 2 ^ 18 + (n0 + i) := fun i hi => by
      rw [hb, Nat.add_assoc]; exact hpw _ (by omega)
    have h0 : NodeB.vB t (PhB.pW Ti .sflat p.base) = none := by
      rw [show p.base = p.base + 0 by rfl, e 0 hpos, Nat.add_zero]
      exact NodeB.vB_rec_hi t (by omega) (by omega)
    simp only [pieceOkB, h0, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none]
    intro i hi
    rw [e i hi]
    exact NodeB.vB_rec_hi t (by omega) (by omega)
  simp only [regPiecesB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  intro reg hmem
  by_cases hs : reg.src = .sflat
  · right
    obtain rfl := hreg reg hmem hs
    intro p hp
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp
    have hc : coarseB ⟨bs, Lvm6.Ty.relayRounds, .sflat⟩ = 15 := rfl
    rw [hc] at hq hpq
    simp only [piecesW, Lvm6.Ty.relayRounds, show ¬ (18 ≤ 15) by omega, ↓reduceIte, List.mem_map,
      List.mem_range] at hq
    obtain ⟨k, hk, rfl⟩ := hq
    have hk8 : k < 8 := by simpa using hk
    have ek : (bs + 2 ^ 15 * k - bs) / 2 ^ 15 = k := by omega
    simp only [ek, Lvm6.Ty.relayRounds, show decide (15 < 18) = true by decide, Bool.true_and, splitB,
      show (YSrc.sflat == YSrc.com) = false by rfl, show (YSrc.sflat == YSrc.sflat) = true by rfl, Bool.false_and,
      Bool.false_or, Bool.true_and] at hpq
    by_cases hk4 : k = 4
    · subst hk4
      simp only [show (4 == 4) = true by rfl, ↓reduceIte, fineB, show (YSrc.sflat == YSrc.com) = false by rfl,
        Bool.false_and, Bool.false_eq_true, piecesW, show ¬ (15 ≤ 10) by omega, List.mem_map,
        List.mem_range] at hpq
      obtain ⟨j, hj, rfl⟩ := hpq
      have hj32 : j < 32 := by simpa using hj
      by_cases hj2 : j < 2
      · exact hshift _ (2 ^ 15 * 4 + 2 ^ 10 * j) (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))
      · exact hnone _ (2 ^ 15 * 4 + 2 ^ 10 * j) (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))
    · have hb : (k == 4) = false := by simpa using hk4
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hpq
      subst hpq
      by_cases hk3 : k < 4
      · exact hshift _ (2 ^ 15 * k) rfl (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))
      · exact hnone _ (2 ^ 15 * k) rfl (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))
  · exact Or.inl hs

/-- Shape B's typed claims with the factored region claims. -/
def claimsBFF (Ti : TInst6) (o : OutBF) : List FClaim :=
  regionTotalF (regClaimBFF Ti) o.ry2 (sumF o.rv) :: o.cl

theorem claimsBFF_eq (Ti : TInst6) (hS : Lvm6.QD.StreamRegs6 Ti) (h : regChkB Ti = true) (o : OutBF) :
    claimsBFF Ti o = claimsBF Ti o := by
  simp only [regChkB, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨hs, hc, hk⟩ := h
  have e : ∀ s : YSrc, (∀ t ∈ [0, 1], regPiecesB Ti s t = true) →
      ∀ ry2 v, regClaimBFF Ti s ry2 v = regClaimBF Ti s ry2 v := fun s hs ry2 v => regClaimBFF_eq Ti s hs ry2 v
  have hsf : ∀ t ∈ [0, 1], regPiecesB Ti .sflat t = true := fun t _ => sflat_pieces hS t
  simp only [claimsBFF, claimsBF, regionTotalF, e .sflat hsf,
    e .sigma (by simpa using hs), e .com (by simpa using hc), e .ks (by simpa using hk)]

/-- The fast typed claims at the deployed base. -/
def tyFfast (_x : Hdr) (o : OutBF) : List FClaim := claimsBFF base6.Ti o

/-- **The deployed computable shape-B runner with factored region claims.** -/
def VSBfast : Lvm.T.SProg := VSBc (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep base6.P.eval8 tyFfast

/-- **`VSBfast` is the specified runner** at the flag `guard6 && regChkB base6.Ti`. -/
theorem VSBfast_eq : VSBfast = VSBspec (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep tyCdep :=
  VSBc_eq _ _ _ _ _ fun h => by
    simp only [Bool.and_eq_true] at h
    exact ⟨maokB iBdep, instOkB_dep h.1.1, fun x o => by
      rw [tyFfast, claimsBFF_eq base6.Ti (instOkB_dep h.1.1 x).str h.2]
      exact tyFdep_dec x o⟩

end Lvm6.V
