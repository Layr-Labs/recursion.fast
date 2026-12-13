-- New for H6 (shape B, helper L3): shape B's region claims in factored form (as P17's `regClaimFF`, `Lvm6VPhiReg`).
-- l34 (the copy-bit swap): copy `t`'s word map `y ↦ vB t (pW s y)` is a shift on every aligned piece of `2^16` words
-- or smaller of a region, or undefined on the whole piece (start-up check `regPiecesB`), so each copy's region weight is a sum
-- over pieces of `eq(r_hi)·eq(X_hi)·wPre` (about `3·16` products each) instead of a sum over `2^l` words.
import Lvm6VTwBMA
import Lvm6VTwBInst
import Lvm6VPhiReg

/-!
# Factored region claims at shape B

* `wB Ti s t`; `piecesB reg` (a region's aligned pieces of at most `2^16` words);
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

/-- **A region's pieces**: aligned runs of `2^16` words (the region itself when it has at most `2^16` words). -/
def piecesW (m : ℕ) (reg : YReg) : List YReg :=
  if reg.log ≤ m then [reg] else (List.range (2 ^ (reg.log - m))).map fun k => ⟨reg.base + 2 ^ m * k, m, reg.src⟩

def resultPieces : ℕ → YReg → List YReg
  | 0, reg => [reg]
  | depth + 1, reg =>
    let width := (NodeB.comPages.getD (reg.base / 16) (16, 0, 0)).1
    if reg.log ≤ width then [reg]
    else (piecesW (reg.log - 1) reg).flatMap (resultPieces depth)

/-- C41 (from soispoke's C41): the pieces of the `S_flat` region (`2^18` words): the placed stream words
`[0, 69,632)` in two runs, the unplaced words up to `2^17` in four, the signature words `[2^17, 2^17 + 2^16)` in two
runs of `2^15` (their place `stB` is aligned to `2^15`), and the unplaced rest. -/
def piecesS (reg : YReg) : List YReg :=
  if reg.log = 18 then
    [⟨reg.base, 16, reg.src⟩, ⟨reg.base + 65536, 12, reg.src⟩, ⟨reg.base + 65536 + 4096, 12, reg.src⟩,
      ⟨reg.base + 65536 + 8192, 13, reg.src⟩, ⟨reg.base + 65536 + 16384, 14, reg.src⟩,
      ⟨reg.base + 65536 + 32768, 15, reg.src⟩, ⟨reg.base + 131072, 15, reg.src⟩,
      ⟨reg.base + 131072 + 32768, 15, reg.src⟩, ⟨reg.base + 131072 + 65536, 16, reg.src⟩]
  else piecesW 12 reg

def piecesB (reg : YReg) : List YReg :=
  if reg.src == .com then resultPieces 16 reg else if reg.src == .sflat then piecesS reg else piecesW 16 reg

/-- **Start-up check of a piece**: copy `t`'s word map is undefined on all of it, or a shift on it. -/
def pieceOkB (Ti : TInst6) (s : YSrc) (t : ℕ) (p : YReg) : Bool :=
  match NodeB.vB t (PhB.pW Ti s p.base) with
  | none => (List.range (2 ^ p.log)).all fun i => (NodeB.vB t (PhB.pW Ti s (p.base + i))).isNone
  | some w0 => (List.range (2 ^ p.log)).all fun i => NodeB.vB t (PhB.pW Ti s (p.base + i)) == some (w0 + i)

/-- **Start-up check**: every piece of every region of source `s` passes `pieceOkB` at copy `t`. -/
def regPiecesB (Ti : TInst6) (s : YSrc) (t : ℕ) : Bool :=
  Ti.lay.yregs.all fun reg => reg.src != s || (piecesB reg).all (pieceOkB Ti s t)

/-- **Start-up check of a piece's place** (C34): copy `t`'s word map sends the piece's first word to lane 28 or
above (stack word `28·2^17` on), or nowhere. -/
def pieceHighB (Ti : TInst6) (s : YSrc) (t : ℕ) (p : YReg) : Bool :=
  match NodeB.vB t (PhB.pW Ti s p.base) with
  | none => true
  | some w0 => decide (28 * 2 ^ 17 ≤ w0)

/-- **Start-up check** (C34): every piece of every region of source `s` lies in lanes 28 and above at copy `t`. -/
def regHighSB (Ti : TInst6) (s : YSrc) (t : ℕ) : Bool :=
  Ti.lay.yregs.all fun reg => reg.src != s || (piecesB reg).all (pieceHighB Ti s t)

/-- **Start-up check** (C34): the `com`, `S_flat` and `σ` regions of both copies lie in lanes 28 and above. -/
def regHighB (Ti : TInst6) : Bool :=
  [YSrc.com, YSrc.sflat, YSrc.sigma].all fun s => [0, 1].all fun t => regHighSB Ti s t

/-- **The start-up checks** of shape B's region claims (three sources, two copies), and (C34) the lanes of the
three sources whose weights `regClaimBFG` leaves out below lane 28. -/
def regChkB (Ti : TInst6) : Bool :=
  ([YSrc.sigma, YSrc.com, YSrc.ks].all fun s => [0, 1].all fun t => regPiecesB Ti s t) && regHighB Ti

/-- A piece's weight: `regTermFM` when copy `t`'s map is defined at its first word, else `0`. -/
def pieceTermB (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) (p : YReg) : FE2 :=
  match NodeB.vB t (PhB.pW Ti s p.base) with
  | none => 0
  | some _ => regTermFM r X (wB Ti s t) p

def lowFactorsB (s : YSrc) (src dst : List FE2) : Array FE2 :=
  (Array.range (if s == .com then 17 else 0)).map fun width =>
    (wPreH (hzip (src.take width) (dst.take width)) (1 <<< width)).1

def weightTableB (point : List FE2) : Array FE2 × ℕ := (kerF point, 1 <<< point.length)

@[inline] def readWeightB (table : Array FE2 × ℕ) (index : ℕ) : FE2 :=
  table.1.getD (index % table.2) 0

theorem readWeightB_eq (point : List FE2) (index : ℕ) :
    readWeightB (weightTableB point) index = eqAtF point index := by
  simp only [readWeightB, weightTableB, Nat.one_shiftLeft, kerF_eq, eqKernelAF_getD]
  rw [if_pos (Nat.mod_lt index (by positivity : 0 < 2 ^ point.length))]
  exact (eqAtF_mod point index).symm

/-- rf-l67: cached high factors of a piece's weight; the middle tables cover piece widths 4–13 (16-word minimum). -/
structure HighFactorsB where
  high : Array FE2 × ℕ
  middle : Array (Array FE2 × ℕ)

def highFactorsB (source : YSrc) (point : List FE2) : HighFactorsB :=
  if source == .com && decide (point.length ≤ 24) then
    ⟨weightTableB (point.drop 13), (Array.range 10).map fun offset =>
      weightTableB ((point.drop (4 + offset)).take (9 - offset))⟩
  else ⟨(#[], 1), #[]⟩

def HighFactorsB.weight (table : HighFactorsB) (point : List FE2) (width index : ℕ) : FE2 :=
  if bound : 4 ≤ width ∧ width - 4 < table.middle.size then
    let middle := table.middle[width - 4]
    mulE (readWeightB middle index) (readWeightB table.high (index / middle.2))
  else eqAtM (point.drop width) index

theorem highFactorsB_eq (source : YSrc) (point : List FE2) (width index : ℕ) :
    (highFactorsB source point).weight point width index = eqAtM (point.drop width) index := by
  unfold highFactorsB
  split
  · unfold HighFactorsB.weight
    split
    · rename_i bound
      simp only [Array.size_map, Array.size_range] at bound
      have lower : 4 + (width - 4) = width := by omega
      have upper : 9 - (width - 4) = 13 - width := by omega
      simp only [Array.getElem_map, Array.getElem_range, lower, upper, readWeightB_eq, mulE_eq, eqAtM_eq]
      conv_rhs => rw [← List.take_append_drop (13 - width) (point.drop width), eqAtF_append,
        List.drop_drop, show width + (13 - width) = 13 by omega]
      simp only [weightTableB, Nat.one_shiftLeft]
    · rfl
  · simp [HighFactorsB.weight]

def cachedPieceB (Ti : TInst6) (s : YSrc) (copy : ℕ) (src dst : List FE2)
    (factors : Array FE2) (left right : HighFactorsB) (piece : YReg) : FE2 :=
  match NodeB.vB copy (PhB.pW Ti s piece.base) with
  | none => 0
  | some start =>
    let width := piece.log
    let span := 1 <<< width
    if bound : width < factors.size then
      if width ≤ src.length ∧ width ≤ dst.length ∧ piece.base % span = 0 ∧ start % span = 0 then
        m2B (m2B (left.weight src width (piece.base / span)) (right.weight dst width (start / span))) factors[width]
      else regTermFM src dst (wB Ti s copy) piece
    else regTermFM src dst (wB Ti s copy) piece

theorem cachedPieceB_eq (Ti : TInst6) (s : YSrc) (copy : ℕ) (src dst : List FE2) :
    cachedPieceB Ti s copy src dst (lowFactorsB s src dst) (highFactorsB s src) (highFactorsB s dst) =
      pieceTermB Ti s copy src dst := by
  funext piece
  cases pos : NodeB.vB copy (PhB.pW Ti s piece.base) with
  | none => simp only [cachedPieceB, pieceTermB, pos]
  | some start =>
    simp only [cachedPieceB, pieceTermB, pos]
    split
    · split
      · rename_i aligned
        simp only [regTermFM, wB, pos, Option.getD_some, aligned, and_self, ite_true, lowFactorsB,
          Array.getElem_map, Array.getElem_range, highFactorsB_eq]
      · rfl
    · rfl

/-- **The factored region weight of shape B**, copy `t`, source `s`: a term per piece. -/
def regSumFB (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) : FE2 :=
  let factors := lowFactorsB s r X
  let left := highFactorsB s r
  let right := highFactorsB s X
  (Ti.lay.yregs.map fun reg => if (reg.src == s) = true then
    ((piecesB reg).map (cachedPieceB Ti s t r X factors left right)).sum else 0).sum

/-- The two copies use the same decomposition and the same low and high factors. -/
def regPairB (Ti : TInst6) (s : YSrc) (r X : List FE2) : ℕ → FE2 :=
  let factors := lowFactorsB s r X
  let left := highFactorsB s r
  let right := highFactorsB s X
  let groups := Ti.lay.yregs.map fun reg => if (reg.src == s) = true then piecesB reg else []
  fun t => (groups.map fun pieces =>
    (pieces.map (cachedPieceB Ti s t r X factors left right)).sum).sum

theorem regPairB_eq (Ti : TInst6) (s : YSrc) (r X : List FE2) (t : ℕ) :
    regPairB Ti s r X t = regSumFB Ti s t r X := by
  simp only [regPairB, regSumFB, List.map_map, Function.comp_def]
  refine congrArg List.sum (List.map_congr_left fun reg _ => ?_)
  split <;> simp

/-- **A shape-B region claim, factored.** -/
def regClaimBFF (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) : FClaim :=
  ⟨fun X =>
    let rty := [ry2.getD yVars 0]
    let pair := regPairB Ti s (ry2.take yVars) X
    eqAtF rty 0 * pair 0 + eqAtF rty 1 * pair 1, v⟩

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

private theorem sumParts {M : Type} [AddCommMonoid M] (parts : List YReg) (split : YReg → List YReg)
    (weight : YReg → M) : ((parts.flatMap split).map weight).sum =
      (parts.map fun part => ((split part).map weight).sum).sum := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem sum_resultPieces {M : Type} [AddCommMonoid M] (depth : ℕ) (reg : YReg) (g : ℕ → M) :
    ((List.range (2 ^ reg.log)).map fun i => g (reg.base + i)).sum =
      ((resultPieces depth reg).map fun p => ((List.range (2 ^ p.log)).map fun i => g (p.base + i)).sum).sum := by
  induction depth generalizing reg with
  | zero => simp [resultPieces]
  | succ depth ih =>
    rw [resultPieces]
    split
    · simp
    · rw [sumParts, sum_piecesW (reg.log - 1) reg g]
      exact congrArg List.sum (List.map_congr_left fun part _ => ih part)

/-- A run of `m + k` words is a run of `m` and a run of `k`. -/
theorem sum_split {M : Type} [AddCommMonoid M] (b n m k : ℕ) (h : n = m + k) (g : ℕ → M) :
    ((List.range n).map fun i => g (b + i)).sum =
      ((List.range m).map fun i => g (b + i)).sum + ((List.range k).map fun i => g (b + m + i)).sum := by
  subst h
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  simp only [Function.comp_def, Nat.add_assoc]

theorem sum_piecesS {M : Type} [AddCommMonoid M] (reg : YReg) (g : ℕ → M) :
    ((List.range (2 ^ reg.log)).map fun i => g (reg.base + i)).sum =
      ((piecesS reg).map fun p => ((List.range (2 ^ p.log)).map fun i => g (p.base + i)).sum).sum := by
  unfold piecesS
  split
  · rename_i h18
    rw [h18]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.reducePow]
    rw [sum_split reg.base 262144 131072 131072 rfl g,
      sum_split reg.base 131072 65536 65536 rfl g,
      sum_split (reg.base + 65536) 65536 32768 32768 rfl g,
      sum_split (reg.base + 65536) 32768 16384 16384 rfl g,
      sum_split (reg.base + 65536) 16384 8192 8192 rfl g,
      sum_split (reg.base + 65536) 8192 4096 4096 rfl g,
      sum_split (reg.base + 131072) 131072 65536 65536 rfl g,
      sum_split (reg.base + 131072) 65536 32768 32768 rfl g]
    abel
  · exact sum_piecesW 12 reg g

theorem sum_piecesB {M : Type} [AddCommMonoid M] (reg : YReg) (g : ℕ → M) :
    ((List.range (2 ^ reg.log)).map fun i => g (reg.base + i)).sum =
      ((piecesB reg).map fun p => ((List.range (2 ^ p.log)).map fun i => g (p.base + i)).sum).sum := by
  unfold piecesB
  split
  · exact sum_resultPieces 16 reg g
  · split
    · exact sum_piecesS reg g
    · exact sum_piecesW 16 reg g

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
  simp only [cachedPieceB_eq]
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
  simp only [regPairB_eq]
  rw [regSumFB_eq Ti s 0 (h 0 (by simp)), regSumFB_eq Ti s 1 (h 1 (by simp))]

/-- `StreamRegs6` gives `regPiecesB` for `.sflat` at both copies without scanning `2^18` words at startup: the
`S_flat` region (`2^18` words) has nine pieces (`piecesS`): four shifts on `stB t` (the stream words below
`69,632` in two runs, the signature words in two) and five unplaced pieces (C41: the words from `69,632` to `2^17`,
and those from `2^17 + 2^16`). -/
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
  -- a run of placed words inside one aligned piece of `2^16` stream words is a shift
  have shiftP : ∀ o m : ℕ, o % 2 ^ 16 + 2 ^ m ≤ 2 ^ 16 →
      (o + 2 ^ m ≤ 69632 ∨ (2 ^ 17 ≤ o ∧ o + 2 ^ m ≤ 2 ^ 17 + 2 ^ 16)) →
      pieceOkB Ti .sflat t ⟨bs + o, m, .sflat⟩ = true := by
    intro o m ho hin
    have hm : 0 < 2 ^ m := by positivity
    have h0 : NodeB.vB t (PhB.pW Ti .sflat (bs + o)) = some (NodeB.stB t o) := by
      generalize 2 ^ m = d at ho hin hm
      rw [hpw o (by omega)]
      exact NodeB.vB_rec t (by omega)
    simp only [pieceOkB, h0, List.all_eq_true, List.mem_range, beq_iff_eq]
    generalize 2 ^ m = d at ho hin hm ⊢
    intro i hi
    rw [Nat.add_assoc, hpw (o + i) (by omega), NodeB.vB_rec t (by omega), NodeB.stB_add t (by omega)]
  -- a run of unplaced words
  have noneP : ∀ o m : ℕ, ((69632 ≤ o ∧ o + 2 ^ m ≤ 2 ^ 17) ∨ 2 ^ 17 + 2 ^ 16 ≤ o) → o + 2 ^ m ≤ 2 ^ 18 →
      pieceOkB Ti .sflat t ⟨bs + o, m, .sflat⟩ = true := by
    intro o m hin hle
    have hm : 0 < 2 ^ m := by positivity
    have h0 : NodeB.vB t (PhB.pW Ti .sflat (bs + o)) = none := by
      generalize 2 ^ m = d at hin hle hm
      rw [hpw o (by omega)]
      exact NodeB.vB_rec_hi t (by omega) (by omega)
    simp only [pieceOkB, h0, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none]
    generalize 2 ^ m = d at hin hle hm ⊢
    intro i hi
    rw [Nat.add_assoc, hpw (o + i) (by omega)]
    exact NodeB.vB_rec_hi t (by omega) (by omega)
  simp only [regPiecesB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  intro reg hmem
  by_cases hs : reg.src = .sflat
  · right
    obtain rfl := hreg reg hmem hs
    intro p hp
    simp only [piecesB, piecesS, show (YSrc.sflat == YSrc.com) = false by decide, Bool.false_eq_true,
      Lvm6.Ty.relayRounds, show (YSrc.sflat == YSrc.sflat) = true by rfl, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using shiftP 0 16 (by norm_num) (Or.inl (by norm_num))
    · exact shiftP 65536 12 (by norm_num) (Or.inl (by norm_num))
    · simpa [Nat.add_assoc] using noneP 69632 12 (Or.inl (by norm_num)) (by norm_num)
    · simpa [Nat.add_assoc] using noneP 73728 13 (Or.inl (by norm_num)) (by norm_num)
    · simpa [Nat.add_assoc] using noneP 81920 14 (Or.inl (by norm_num)) (by norm_num)
    · simpa [Nat.add_assoc] using noneP 98304 15 (Or.inl (by norm_num)) (by norm_num)
    · exact shiftP 131072 15 (by norm_num) (Or.inr (by norm_num))
    · simpa [Nat.add_assoc] using shiftP 163840 15 (by norm_num) (Or.inr (by norm_num))
    · simpa [Nat.add_assoc] using noneP 196608 16 (Or.inr (by norm_num)) (by norm_num)
  · exact Or.inl hs

/-! ## C34: the weights of the high regions vanish below lane 28

The transposed opening weight (`Lvm6SpongeTranspose.transposeAt`) evaluates the batched weight at three points whose
coordinates 19..22 select lanes below 28. The `com`, `S_flat` and `σ` regions lie in lanes 28 and above (start-up
check `regHighB`), so their weights are `0` there, and `regClaimBFG` returns it without the sum. -/

/-- `eq(X, a)` vanishes when a coordinate of `X` is `0` at a one bit of `a`. -/
theorem eqAtF_eq_zero_of_bit {F : Type} [Field F] : ∀ (X : List F) (a k : ℕ) (hk : k < X.length),
    X[k] = 0 → a / 2 ^ k % 2 = 1 → E2V.eqAtF X a = 0
  | [], _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | r :: rs, a, 0, _, hx, hb => by
    have hr : r = 0 := hx
    have ha : a % 2 = 1 := by simpa using hb
    rw [E2V.eqAtF, if_pos ha, hr, zero_mul]
  | r :: rs, a, k + 1, hk, hx, hb => by
    have ih := eqAtF_eq_zero_of_bit rs (a / 2) k (by simpa using hk) (by simpa using hx)
      (by rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hb)
    rw [E2V.eqAtF, ih, mul_zero]

/-- **A point that selects no lane from 28 on**: coordinate 22 is `0` and one of the coordinates 19, 20, 21 is `0`
(a missing coordinate reads `1`). -/
def lowPatB (X : List FE2) : Bool :=
  decide (X.getD 22 1 = 0) &&
    (decide (X.getD 21 1 = 0) || decide (X.getD 20 1 = 0) || decide (X.getD 19 1 = 0))

/-- **At such a point `eq(X, a)` is `0` for every stack word `a` of lanes 28 and above.** -/
theorem eqAtF_lowPat {X : List FE2} (h : lowPatB X = true) {a : ℕ} (lo : 28 * 2 ^ 17 ≤ a) (hi : a < 2 ^ 23) :
    eqAtF X a = 0 := by
  simp only [lowPatB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h22, h⟩ := h
  have len (k : ℕ) (hz : X.getD k 1 = 0) : ∃ hk : k < X.length, X[k] = 0 := by
    by_cases hk : k < X.length
    · exact ⟨hk, by rwa [List.getD_eq_getElem _ _ hk] at hz⟩
    · rw [List.getD_eq_default _ _ (by omega)] at hz
      exact absurd hz one_ne_zero
  have e22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have e21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  have e20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have e19 : (2 : ℕ) ^ 19 = 524288 := by norm_num
  have lo' : 3670016 ≤ a := by norm_num at lo; exact lo
  have hi' : a < 8388608 := by norm_num at hi; exact hi
  by_cases top : a / 4194304 % 2 = 1
  · obtain ⟨hk, hx⟩ := len 22 h22
    exact eqAtF_eq_zero_of_bit X a 22 hk hx (by rw [e22]; exact top)
  · rcases h with (h | h) | h
    · obtain ⟨hk, hx⟩ := len 21 h
      exact eqAtF_eq_zero_of_bit X a 21 hk hx (by rw [e21]; omega)
    · obtain ⟨hk, hx⟩ := len 20 h
      exact eqAtF_eq_zero_of_bit X a 20 hk hx (by rw [e20]; omega)
    · obtain ⟨hk, hx⟩ := len 19 h
      exact eqAtF_eq_zero_of_bit X a 19 hk hx (by rw [e19]; omega)

/-- **A checked high region's word sum is `0` at such a point.** -/
theorem regSumW_lowPat (Ti : TInst6) (s : YSrc) (t : ℕ) (ht : t < 2) (hp : regPiecesB Ti s t = true)
    (hh : regHighSB Ti s t = true) (r : List FE2) {X : List FE2} (hX : lowPatB X = true) :
    regSumW Ti (· == s) (fun y => eqAtF r y * (NodeB.vB t (PhB.pW Ti s y)).elim 0 fun i => eqAtF X i) = 0 := by
  unfold regSumW
  simp only [regPiecesB, regHighSB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hp hh
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨reg, hreg, rfl⟩ := List.mem_map.mp hx
  split
  · rename_i hs
    have hs' : reg.src = s := by simpa using hs
    rw [sum_piecesB reg (fun y => eqAtF r y * (NodeB.vB t (PhB.pW Ti s y)).elim 0 fun i => eqAtF X i)]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hx
    have ok := (hp reg hreg).resolve_left (fun hne => hne hs') p hpm
    have high := (hh reg hreg).resolve_left (fun hne => hne hs') p hpm
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' : i < 2 ^ p.log := List.mem_range.mp hi
    cases h0 : NodeB.vB t (PhB.pW Ti s p.base) with
    | none =>
      simp only [pieceOkB, h0, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none] at ok
      rw [ok i hi']
      simp
    | some w0 =>
      simp only [pieceOkB, h0, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
      simp only [pieceHighB, h0, decide_eq_true_eq] at high
      rw [ok i hi']
      have bound := PhB.vB_lt ht (ok i hi')
      simp only [Option.elim]
      rw [eqAtF_lowPat hX (by omega) bound, mul_zero]
  · rfl

/-- **A high region's claim, left out below lane 28** (C34). -/
def regClaimBFG (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) : FClaim :=
  ⟨fun X => if lowPatB X then 0 else (regClaimBFF Ti s ry2 v).f X, v⟩

theorem regClaimBFG_eq (Ti : TInst6) (s : YSrc) (h : ∀ t ∈ [0, 1], regPiecesB Ti s t = true)
    (hh : ∀ t ∈ [0, 1], regHighSB Ti s t = true) (ry2 : List FE2) (v : FE2) :
    regClaimBFG Ti s ry2 v = regClaimBF Ti s ry2 v := by
  unfold regClaimBFG
  rw [regClaimBFF_eq Ti s h ry2 v]
  unfold regClaimBF
  congr 1
  funext X
  dsimp only
  split
  · rename_i hX
    rw [Finset.sum_range_succ, Finset.sum_range_one,
      regSumW_lowPat Ti s 0 (by norm_num) (h 0 (by simp)) (hh 0 (by simp)) _ hX,
      regSumW_lowPat Ti s 1 (by norm_num) (h 1 (by simp)) (hh 1 (by simp)) _ hX, mul_zero, mul_zero, add_zero]
  · rfl

/-- The region claims of the typed total: the `K_s` regions reach below lane 28 and keep `regClaimBFF`. -/
def regGuardB (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) : FClaim :=
  match s with
  | .ks => regClaimBFF Ti .ks ry2 v
  | s => regClaimBFG Ti s ry2 v

/-- Shape B's typed claims with the factored region claims. -/
def claimsBFF (Ti : TInst6) (o : OutBF) : List FClaim :=
  regionTotalF (regGuardB Ti) o.ry2 (sumF o.rv) :: o.cl

theorem claimsBFF_eq (Ti : TInst6) (hS : Lvm6.QD.StreamRegs6 Ti) (h : regChkB Ti = true) (o : OutBF) :
    claimsBFF Ti o = claimsBF Ti o := by
  rw [regChkB, Bool.and_eq_true] at h
  obtain ⟨h, hH⟩ := h
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  simp only [regHighB, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hH
  obtain ⟨hs, hc, hk⟩ := h
  obtain ⟨gc, gf, gs⟩ := hH
  have e : ∀ s : YSrc, (∀ t ∈ [0, 1], regPiecesB Ti s t = true) →
      ∀ ry2 v, regClaimBFF Ti s ry2 v = regClaimBF Ti s ry2 v := fun s hs ry2 v => regClaimBFF_eq Ti s hs ry2 v
  have g : ∀ s : YSrc, (∀ t ∈ [0, 1], regPiecesB Ti s t = true) → (∀ t ∈ [0, 1], regHighSB Ti s t = true) →
      ∀ ry2 v, regClaimBFG Ti s ry2 v = regClaimBF Ti s ry2 v :=
    fun s hs hh ry2 v => regClaimBFG_eq Ti s hs hh ry2 v
  have hsf : ∀ t ∈ [0, 1], regPiecesB Ti .sflat t = true := fun t _ => sflat_pieces hS t
  simp only [claimsBFF, claimsBF, regionTotalF, regGuardB, g .sflat hsf (by simpa using gf),
    g .sigma (by simpa using hs) (by simpa using gs), g .com (by simpa using hc) (by simpa using gc),
    e .ks (by simpa using hk)]

/-! ## C38: the deployed `com` weight with its point-independent parts computed once

`regPairB` recomputes, at every point, the piece list of a source, the copies' starts (`vB`) and the left factors.
None of them depends on the point `X`, and the first two depend only on the instance. `piecesT Ti s` lists the pieces
with both copies' starts; at the deployed base this is the closed term `comPiecesC`, computed once per process. A
claim's left factors (at `r`) are computed once per claim (`regClaimBFC`); only the right factors are evaluated per
point. Every term is the one `cachedPieceB` computes (`pieceT_eq`), so the sums are `regPairB`'s (`sumT_eq`) and the
claim is `regClaimBFG base6.Ti .com` (`regClaimBFC_eq`). -/

/-- The pieces of source `s` with both copies' starts. -/
def piecesT (Ti : TInst6) (s : YSrc) : List (YReg × Option ℕ × Option ℕ) :=
  (Ti.lay.yregs.map fun reg => if (reg.src == s) = true then piecesB reg else []).flatten.map
    fun p => (p, NodeB.vB 0 (PhB.pW Ti s p.base), NodeB.vB 1 (PhB.pW Ti s p.base))

/-- The stored left factor of a piece. -/
def leftT (left : HighFactorsB) (src : List FE2) (q : YReg × Option ℕ × Option ℕ) :
    (YReg × Option ℕ × Option ℕ) × FE2 :=
  (q, left.weight src q.1.log (q.1.base / (1 <<< q.1.log)))

/-- Carry the low-coordinate factor through each middle kernel once per width.
This saves a field product for each active piece in both copies. -/
def scaledTableB (point : List FE2) (c : FE2) : Array FE2 × ℕ :=
  (point.foldl kerStep #[c], 1 <<< point.length)

theorem scaledTableB_read (point : List FE2) (c : FE2) (i : ℕ) :
    readWeightB (scaledTableB point c) i = c * readWeightB (weightTableB point) i := by
  have aux (ys : List FE2) (out : Array FE2) :
      ys.foldl kerStep (out.map (c * ·)) = (ys.foldl kerStep out).map (c * ·) := by
    induction ys generalizing out with
    | nil => rfl
    | cons y ys ih =>
      have step : kerStep (out.map (c * ·)) y = (kerStep out y).map (c * ·) := by
        simp only [kerStep_eq, Array.map_append, Array.map_map, Function.comp_def, mul_assoc]
      rw [List.foldl_cons, List.foldl_cons, step, ih]
  have e : point.foldl kerStep #[c] = (kerF point).map (c * ·) := by
    simpa [kerF] using aux point #[1]
  simp only [readWeightB, scaledTableB, weightTableB, e]
  by_cases h : i % (1 <<< point.length) < (kerF point).size <;> simp [Array.getD, h]

def rightT (s : YSrc) (dst : List FE2) (factors : Array FE2) : HighFactorsB :=
  if s == .com && decide (dst.length ≤ 24) then
    ⟨weightTableB (dst.drop 13), (Array.range 10).map fun offset =>
      scaledTableB ((dst.drop (4 + offset)).take (9 - offset)) (factors.getD (4 + offset) 0)⟩
  else ⟨(#[], 1), #[]⟩

/-- An actual zero in the high table annihilates the entire product. -/
@[inline] def highTermB (left low : FE2) (right : HighFactorsB) (dst : List FE2) (width index : ℕ) : FE2 :=
  if h : 4 ≤ width ∧ width - 4 < right.middle.size then
    let middle := right.middle[width - 4]
    let hi := readWeightB right.high (index / middle.2)
    if hi = 0 then 0 else
      mulE left (mulE (readWeightB middle index) hi)
  else mulE (mulE left (eqAtM (dst.drop width) index)) low

theorem highTermB_eq (left : FE2) (s : YSrc) (dst : List FE2) (factors : Array FE2)
    (width index : ℕ) (bound : width < factors.size) :
    highTermB left factors[width] (rightT s dst factors) dst width index =
      m2B (m2B left ((highFactorsB s dst).weight dst width index)) factors[width] := by
  unfold highTermB rightT HighFactorsB.weight highFactorsB
  split
  · simp only [Array.size_map, Array.size_range]
    split
    · rename_i h
      have hw : 4 + (width - 4) = width := by omega
      simp only [Array.getElem_map, Array.getElem_range, hw, scaledTableB_read, mulE_eq, m2B_eq, KT.m2_eq]
      have e : factors.getD width 0 = factors[width] := by simp [Array.getD, bound]
      rw [e]
      simp only [scaledTableB, weightTableB]
      have prod (a b c d : FE2) :
          (if d = 0 then 0 else a * (c * b * d)) = a * (b * d) * c := by
        by_cases hd : d = 0
        · simp [hd]
        · rw [if_neg hd]; ring
      exact prod _ _ _ _
    · rfl
  · simp [mulE]

/-- A piece's term at copy `copy` from its stored starts and its stored left factor. -/
def pieceT (Ti : TInst6) (s : YSrc) (src dst : List FE2) (srcLen dstLen : ℕ) (factors : Array FE2)
    (right : HighFactorsB) (q : (YReg × Option ℕ × Option ℕ) × FE2) (copy : ℕ) : FE2 :=
  match (if copy = 0 then q.1.2.1 else q.1.2.2) with
  | none => 0
  | some start =>
    let width := q.1.1.log
    let span := 1 <<< width
    if bound : width < factors.size then
      if width ≤ srcLen ∧ width ≤ dstLen ∧ q.1.1.base % span = 0 ∧ start % span = 0 then
        highTermB q.2 factors[width] right dst width (start / span)
      else regTermFM src dst (wB Ti s copy) q.1.1
    else regTermFM src dst (wB Ti s copy) q.1.1

theorem pieceT_eq (Ti : TInst6) (s : YSrc) (src dst : List FE2) (factors : Array FE2) (left : HighFactorsB)
    (p : YReg) (copy : ℕ) (hc : copy = 0 ∨ copy = 1) :
    pieceT Ti s src dst src.length dst.length factors (rightT s dst factors)
      (leftT left src (p, NodeB.vB 0 (PhB.pW Ti s p.base), NodeB.vB 1 (PhB.pW Ti s p.base))) copy =
      cachedPieceB Ti s copy src dst factors left (highFactorsB s dst) p := by
  rcases hc with rfl | rfl <;>
    simp only [pieceT, leftT, cachedPieceB, highTermB_eq, ↓reduceIte, one_ne_zero]

/-- The sum of the stored terms of one copy. -/
def sumT (Ti : TInst6) (s : YSrc) (pre : List ((YReg × Option ℕ × Option ℕ) × FE2)) (src dst : List FE2)
    (srcLen dstLen : ℕ) (factors : Array FE2) (right : HighFactorsB) (copy : ℕ) : FE2 :=
  pre.foldl (fun acc q => acc + pieceT Ti s src dst srcLen dstLen factors right q copy) 0

theorem foldl_add_map {α : Type} (f : α → FE2) (l : List α) (a : FE2) :
    l.foldl (fun acc q => acc + f q) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

theorem sumT_eq (Ti : TInst6) (s : YSrc) (src dst : List FE2) (copy : ℕ) (hc : copy = 0 ∨ copy = 1) :
    sumT Ti s ((piecesT Ti s).map (leftT (highFactorsB s src) src)) src dst src.length dst.length
      (lowFactorsB s src dst) (rightT s dst (lowFactorsB s src dst)) copy = regPairB Ti s src dst copy := by
  unfold sumT
  rw [foldl_add_map, zero_add]
  unfold piecesT regPairB
  simp only [List.map_map, Function.comp_def, pieceT_eq Ti s src dst _ _ _ copy hc]
  rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  rfl

/-- A region claim (`regClaimBFG`) from a stored piece list, its left factors computed once per claim. -/
def regClaimT (Ti : TInst6) (s : YSrc) (pieces : List (YReg × Option ℕ × Option ℕ)) (ry2 : List FE2) (v : FE2) :
    FClaim :=
  let r := ry2.take yVars
  let rty := [ry2.getD yVars 0]
  let w0 := eqAtF rty 0
  let w1 := eqAtF rty 1
  let rLen := r.length
  let pre := pieces.map (leftT (highFactorsB s r) r)
  ⟨fun X => if lowPatB X then 0 else
    let xLen := X.length
    let factors := lowFactorsB s r X
    let right := rightT s X factors
    w0 * sumT Ti s pre r X rLen xLen factors right 0 + w1 * sumT Ti s pre r X rLen xLen factors right 1, v⟩

theorem regClaimT_eq (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) :
    regClaimT Ti s (piecesT Ti s) ry2 v = regClaimBFG Ti s ry2 v := by
  unfold regClaimT regClaimBFG regClaimBFF
  dsimp only
  congr 1
  funext X
  split
  · rfl
  · rw [sumT_eq Ti s _ X 0 (Or.inl rfl), sumT_eq Ti s _ X 1 (Or.inr rfl)]

/-- The `com` pieces of the deployed base with both copies' starts (computed once per process). -/
def comPiecesC : List (YReg × Option ℕ × Option ℕ) := piecesT base6.Ti .com

/-- **The deployed `com` claim.** -/
def regClaimBFC (ry2 : List FE2) (v : FE2) : FClaim := regClaimT base6.Ti .com comPiecesC ry2 v

theorem regClaimBFC_eq (ry2 : List FE2) (v : FE2) : regClaimBFC ry2 v = regClaimBFG base6.Ti .com ry2 v :=
  regClaimT_eq base6.Ti .com ry2 v

/-- The four region claims, each built once per claim. -/
def regionTotalC (ry2 : List FE2) (v : FE2) : FClaim :=
  let cc := regClaimBFC ry2 0
  let cf := regGuardB base6.Ti .sflat ry2 0
  let cs := regGuardB base6.Ti .sigma ry2 0
  let ck := regGuardB base6.Ti .ks ry2 0
  ⟨fun X => cc.f X + cf.f X + cs.f X + ck.f X, v⟩

theorem regionTotalC_eq (ry2 : List FE2) (v : FE2) :
    regionTotalC ry2 v = regionTotalF (regGuardB base6.Ti) ry2 v := by
  unfold regionTotalC regionTotalF
  rw [regClaimBFC_eq]
  rfl

/-- Shape B's typed claims at the deployed base (C38). -/
def claimsBFC (o : OutBF) : List FClaim := regionTotalC o.ry2 (sumF o.rv) :: o.cl

theorem claimsBFC_eq (o : OutBF) : claimsBFC o = claimsBFF base6.Ti o := by
  unfold claimsBFC claimsBFF
  rw [regionTotalC_eq]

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
