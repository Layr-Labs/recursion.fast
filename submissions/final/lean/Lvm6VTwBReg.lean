-- New for H6 (shape B, helper L3): shape B's region claims in factored form (as P17's `regClaimFF`, `Lvm6VPhiReg`).
-- l34 (the copy-bit swap): copy `t`'s word map `y ↦ vB t (pW s y)` is a shift on every aligned piece of `2^16` words
-- of a region, or undefined on the whole piece (start-up check `regPiecesB`), so each copy's region weight is a sum
-- over pieces of `eq(r_hi)·eq(X_hi)·wPre` (about `3·16` products each) instead of a sum over `2^l` words.
import Lvm6VTwBMA
import Lvm6VTwBInst
import Lvm6VPhiReg

/-!
# Factored region claims at shape B

* `wB Ti s t`; `piecesB reg` (a region's aligned pieces: `2^16` words or the region itself for `σ` and `K_s`, the
  page map's runs down to `2^4` words for `com`, the nine pieces `piecesS` for `S_flat`);
  `pieceOkB Ti s t p` (copy `t`'s word map is a shift on the piece, or undefined on all of it: those words have no B
  place and read `0`); `regPiecesB`, `regChkB Ti` (the start-up checks of the three sources at both copies).
* `sum_piecesB`: a region's word sum is the sum of its pieces' word sums.
* `regSumFB` (a factored term per defined piece, `0` per undefined piece), **`regSumFB_eq`** (`= regSumW … vB`
  under the check), `regClaimBFF`, **`regClaimBFF_eq`** (`= regClaimBF` under the checks), `claimsBFF`,
  **`claimsBFF_eq`**; `sflat_pieces` (the `S_flat` region's pieces from `StreamRegs6`, no start-up scan).
* C36: `pieceTabB`, `PieceFast`, `regClaimTabL` (a region claim from a table of its pieces, built once), `comTabB`,
  `regionTotalF6`, `claimsBFF6`, **`claimsBFF6_eq`** (`= claimsBFF base6.Ti` under the check).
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

/-- C36: the pieces of the `S_flat` region (`2^18` words): the placed stream words `[0, 69,632)` in two runs, the
unplaced words up to `2^17` in four, the signature words `[2^17, 2^17 + 2^16)` in two runs of `2^15` (their place
`stB` is aligned to `2^15`), and the unplaced rest. -/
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

/-- **Start-up check of a piece's place** (C36): the piece's first word is unplaced at copy `t`, or the interval
of `2^log` words from its place lies in lanes 24 to 31 (stack words `[24·2^17, 32·2^17)`). Together with `pieceOkB`
this bounds every placed word of the piece. -/
def pieceMidB (Ti : TInst6) (s : YSrc) (t : ℕ) (p : YReg) : Bool :=
  match NodeB.vB t (PhB.pW Ti s p.base) with
  | none => true
  | some w0 => decide (3145728 ≤ w0) && decide (w0 + 2 ^ p.log ≤ 4194304)

/-- **Start-up check** (C36): every piece of every region of source `s` lies in lanes 24 to 31 at copy `t`. -/
def regMidSB (Ti : TInst6) (s : YSrc) (t : ℕ) : Bool :=
  Ti.lay.yregs.all fun reg => reg.src != s || (piecesB reg).all (pieceMidB Ti s t)

/-- **Start-up check** (C36): the `K_s` regions of both copies lie in lanes 24 to 31 (they are words of `Y`). -/
def regMidB (Ti : TInst6) : Bool := [0, 1].all fun t => regMidSB Ti .ks t

/-- **The start-up checks** of shape B's region claims (three sources, two copies), (C34) the lanes of the
three sources whose weights `regClaimBFG` leaves out below lane 28, and (C36) the lanes of the `K_s` regions, whose
weight `regClaimBFK` leaves out outside lanes 24 to 31. -/
def regChkB (Ti : TInst6) : Bool :=
  ([YSrc.sigma, YSrc.com, YSrc.ks].all fun s => [0, 1].all fun t => regPiecesB Ti s t) && regHighB Ti && regMidB Ti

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

/-- C29: cached high factors of a piece's weight; the middle tables cover piece widths 4–16 (16-word pages). -/
structure HighFactorsB where
  high : Array FE2 × ℕ
  middle : Array (Array FE2 × ℕ)

def highFactorsB (source : YSrc) (point : List FE2) : HighFactorsB :=
  if source == .com && decide (point.length ≤ 24) then
    ⟨weightTableB (point.drop 16), (Array.range 13).map fun offset =>
      weightTableB ((point.drop (4 + offset)).take (12 - offset))⟩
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
      have upper : 12 - (width - 4) = 16 - width := by omega
      simp only [Array.getElem_map, Array.getElem_range, lower, upper, readWeightB_eq, mulE_eq, eqAtM_eq]
      conv_rhs => rw [← List.take_append_drop (16 - width) (point.drop width), eqAtF_append,
        List.drop_drop, show width + (16 - width) = 16 by omega]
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
`69,632` in two runs, the signature words in two) and five unplaced pieces (C36: the words from `69,632` to `2^17`,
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

/-! ### C36: the `K_s` weight vanishes outside lanes 24 to 31 -/

/-- `eq(X, a)` vanishes when a coordinate of `X` is `1` at a zero bit of `a` (characteristic 2). -/
theorem eqAtF_eq_zero_of_bit0 {F : Type} [Field F] [CharP F 2] : ∀ (X : List F) (a k : ℕ) (hk : k < X.length),
    X[k] = 1 → a / 2 ^ k % 2 = 0 → E2V.eqAtF X a = 0
  | [], _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | r :: rs, a, 0, _, hx, hb => by
    have hr : r = 1 := hx
    have ha : ¬ a % 2 = 1 := by
      have : a % 2 = 0 := by simpa using hb
      omega
    rw [E2V.eqAtF, if_neg ha, hr, CharTwo.add_self_eq_zero, zero_mul]
  | r :: rs, a, k + 1, hk, hx, hb => by
    have ih := eqAtF_eq_zero_of_bit0 rs (a / 2) k (by simpa using hk) (by simpa using hx)
      (by rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hb)
    rw [E2V.eqAtF, ih, mul_zero]

/-- **A point that selects no lane from 24 to 31**: coordinate 22 is `1`, or coordinate 21 or 20 is `0` (a missing
coordinate enables nothing). -/
def midPatB (X : List FE2) : Bool :=
  decide (X.getD 22 0 = 1) || decide (X.getD 21 1 = 0) || decide (X.getD 20 1 = 0)

/-- **At such a point `eq(X, a)` is `0` for every stack word `a` of lanes 24 to 31.** -/
theorem eqAtF_midPat {X : List FE2} (h : midPatB X = true) {a : ℕ} (lo : 3145728 ≤ a) (hi : a < 4194304) :
    eqAtF X a = 0 := by
  simp only [midPatB, Bool.or_eq_true, decide_eq_true_eq] at h
  have e22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have e21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  have e20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have len0 (k : ℕ) (hz : X.getD k 1 = 0) : ∃ hk : k < X.length, X[k] = 0 := by
    by_cases hk : k < X.length
    · exact ⟨hk, by rwa [List.getD_eq_getElem _ _ hk] at hz⟩
    · rw [List.getD_eq_default _ _ (by omega)] at hz
      exact absurd hz one_ne_zero
  rcases h with (h | h) | h
  · have hk : 22 < X.length := by
      by_contra hn
      rw [List.getD_eq_default _ _ (by omega)] at h
      exact zero_ne_one h
    rw [List.getD_eq_getElem _ _ hk] at h
    exact eqAtF_eq_zero_of_bit0 X a 22 hk h (by rw [e22]; omega)
  · obtain ⟨hk, hx⟩ := len0 21 h
    exact eqAtF_eq_zero_of_bit X a 21 hk hx (by rw [e21]; omega)
  · obtain ⟨hk, hx⟩ := len0 20 h
    exact eqAtF_eq_zero_of_bit X a 20 hk hx (by rw [e20]; omega)

/-- **A checked region of lanes 24 to 31 has word sum `0` at such a point.** -/
theorem regSumW_midPat (Ti : TInst6) (s : YSrc) (t : ℕ) (hp : regPiecesB Ti s t = true)
    (hh : regMidSB Ti s t = true) (r : List FE2) {X : List FE2} (hX : midPatB X = true) :
    regSumW Ti (· == s) (fun y => eqAtF r y * (NodeB.vB t (PhB.pW Ti s y)).elim 0 fun i => eqAtF X i) = 0 := by
  unfold regSumW
  simp only [regPiecesB, regMidSB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hp hh
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨reg, hreg, rfl⟩ := List.mem_map.mp hx
  split
  · rename_i hs
    have hs' : reg.src = s := by simpa using hs
    rw [sum_piecesB reg (fun y => eqAtF r y * (NodeB.vB t (PhB.pW Ti s y)).elim 0 fun i => eqAtF X i)]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hx
    have ok := (hp reg hreg).resolve_left (fun hne => hne hs') p hpm
    have mid := (hh reg hreg).resolve_left (fun hne => hne hs') p hpm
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
      simp only [pieceMidB, h0, Bool.and_eq_true, decide_eq_true_eq] at mid
      rw [ok i hi']
      simp only [Option.elim]
      generalize 2 ^ p.log = d at hi' mid
      rw [eqAtF_midPat hX (by omega) (by omega), mul_zero]
  · rfl

/-- **The `K_s` claim, left out outside lanes 24 to 31** (C36). -/
def regClaimBFK (Ti : TInst6) (ry2 : List FE2) (v : FE2) : FClaim :=
  ⟨fun X => if midPatB X then 0 else (regClaimBFF Ti .ks ry2 v).f X, v⟩

theorem regClaimBFK_eq (Ti : TInst6) (h : ∀ t ∈ [0, 1], regPiecesB Ti .ks t = true)
    (hh : ∀ t ∈ [0, 1], regMidSB Ti .ks t = true) (ry2 : List FE2) (v : FE2) :
    regClaimBFK Ti ry2 v = regClaimBF Ti .ks ry2 v := by
  unfold regClaimBFK
  rw [regClaimBFF_eq Ti .ks h ry2 v]
  unfold regClaimBF
  congr 1
  funext X
  dsimp only
  split
  · rename_i hX
    rw [Finset.sum_range_succ, Finset.sum_range_one,
      regSumW_midPat Ti .ks 0 (h 0 (by simp)) (hh 0 (by simp)) _ hX,
      regSumW_midPat Ti .ks 1 (h 1 (by simp)) (hh 1 (by simp)) _ hX, mul_zero, mul_zero, add_zero]
  · rfl

/-- The region claims of the typed total: `regClaimBFG` for the sources of lanes 28 and above, `regClaimBFK` for
the `K_s` regions (lanes 24 to 31). -/
def regGuardB (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) : FClaim :=
  match s with
  | .ks => regClaimBFK Ti ry2 v
  | s => regClaimBFG Ti s ry2 v

/-- Shape B's typed claims with the factored region claims. -/
def claimsBFF (Ti : TInst6) (o : OutBF) : List FClaim :=
  regionTotalF (regGuardB Ti) o.ry2 (sumF o.rv) :: o.cl

theorem claimsBFF_eq (Ti : TInst6) (hS : Lvm6.QD.StreamRegs6 Ti) (h : regChkB Ti = true) (o : OutBF) :
    claimsBFF Ti o = claimsBF Ti o := by
  rw [regChkB, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h, hH⟩, hM⟩ := h
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  simp only [regHighB, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hH
  simp only [regMidB, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hM
  obtain ⟨hs, hc, hk⟩ := h
  obtain ⟨gc, gf, gs⟩ := hH
  have e : (∀ t ∈ [0, 1], regPiecesB Ti .ks t = true) → (∀ t ∈ [0, 1], regMidSB Ti .ks t = true) →
      ∀ ry2 v, regClaimBFK Ti ry2 v = regClaimBF Ti .ks ry2 v := fun hs hm ry2 v => regClaimBFK_eq Ti hs hm ry2 v
  have g : ∀ s : YSrc, (∀ t ∈ [0, 1], regPiecesB Ti s t = true) → (∀ t ∈ [0, 1], regHighSB Ti s t = true) →
      ∀ ry2 v, regClaimBFG Ti s ry2 v = regClaimBF Ti s ry2 v :=
    fun s hs hh ry2 v => regClaimBFG_eq Ti s hs hh ry2 v
  have hsf : ∀ t ∈ [0, 1], regPiecesB Ti .sflat t = true := fun t _ => sflat_pieces hS t
  simp only [claimsBFF, claimsBF, regionTotalF, regGuardB, g .sflat hsf (by simpa using gf),
    g .sigma (by simpa using hs) (by simpa using gs), g .com (by simpa using hc) (by simpa using gc),
    e (by simpa using hk) (by simpa using hM)]

/-! ## C36: the `com` claim at the deployed base, from a table of its pieces

With 16-word pages the `com` region has 4,202 pieces. `comTabB` holds them with both copies' places, computed once.
A piece's weight is `0` at a point whose coordinate 22 is `0` when the piece lies in lanes 32 and above, and at a
point whose coordinate 22 is `1` when it lies below lane 32, so each of the two evaluations of the transposed weight
that reach the `com` region (`Lvm6SpongeTranspose.transposeAt`: lanes 28–31, and lanes 32 on) sums its own pieces. -/

/-- The factored region weight as one sum over the pieces of the source's regions. -/
theorem regSumFB_flat (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) :
    regSumFB Ti s t r X = (((Ti.lay.yregs.filter fun reg => reg.src == s).flatMap piecesB).map
      (cachedPieceB Ti s t r X (lowFactorsB s r X) (highFactorsB s r) (highFactorsB s X))).sum := by
  unfold regSumFB
  dsimp only
  induction Ti.lay.yregs with
  | nil => rfl
  | cons reg rest ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases hs : (reg.src == s) = true
    · rw [if_pos hs, if_pos hs, List.flatMap_cons, List.map_append, List.sum_append]
    · rw [if_neg hs, if_neg hs, zero_add]

/-- `cachedPieceB` at a piece whose place is known. -/
def cachedPieceS (src dst : List FE2) (factors : Array FE2) (left right : HighFactorsB)
    (rest : YReg → FE2) (piece : YReg) (start : ℕ) : FE2 :=
  let width := piece.log
  let span := 1 <<< width
  if bound : width < factors.size then
    if width ≤ src.length ∧ width ≤ dst.length ∧ piece.base % span = 0 ∧ start % span = 0 then
      m2B (m2B (left.weight src width (piece.base / span)) (right.weight dst width (start / span))) factors[width]
    else rest piece
  else rest piece

theorem cachedPieceB_some (Ti : TInst6) (s : YSrc) (copy : ℕ) (src dst : List FE2) (factors : Array FE2)
    (left right : HighFactorsB) (piece : YReg) {start : ℕ}
    (h : NodeB.vB copy (PhB.pW Ti s piece.base) = some start) :
    cachedPieceB Ti s copy src dst factors left right piece =
      cachedPieceS src dst factors left right (regTermFM src dst (wB Ti s copy)) piece start := by
  simp only [cachedPieceB, cachedPieceS, h]

/-- A source's pieces with copy 0's and copy 1's place of their first word. -/
def pieceTabB (Ti : TInst6) (s : YSrc) : List (YReg × Option ℕ × Option ℕ) :=
  ((Ti.lay.yregs.filter fun reg => reg.src == s).flatMap piecesB).map fun p =>
    (p, NodeB.vB 0 (PhB.pW Ti s p.base), NodeB.vB 1 (PhB.pW Ti s p.base))

/-- A table entry's weight at copy `t`: `0` without work when `z` (coordinate 22 of the point is `0`) and the piece
starts at lane 32 or above, or `o` (coordinate 22 is `1`) and the piece ends below lane 32. -/
def pieceTermG (t : ℕ) (r X : List FE2) (factors : Array FE2) (left right : HighFactorsB) (z o : Bool)
    (rest : YReg → FE2) (e : YReg × Option ℕ × Option ℕ) : FE2 :=
  match (if t = 0 then e.2.1 else e.2.2) with
  | none => 0
  | some start =>
    if (z && decide (4194304 ≤ start)) || (o && decide (start + 2 ^ e.1.log ≤ 4194304)) then 0
    else cachedPieceS r X factors left right rest e.1 start

theorem pieceTermG_eq (Ti : TInst6) (s : YSrc) (t : ℕ) (ht : t < 2) (hp : regPiecesB Ti s t = true)
    (r X : List FE2) {p : YReg} (hm : p ∈ (Ti.lay.yregs.filter fun reg => reg.src == s).flatMap piecesB) :
    pieceTermG t r X (lowFactorsB s r X) (highFactorsB s r) (highFactorsB s X)
        (decide (X.getD 22 1 = 0)) (decide (X.getD 22 0 = 1)) (regTermFM r X (wB Ti s t))
        (p, NodeB.vB 0 (PhB.pW Ti s p.base), NodeB.vB 1 (PhB.pW Ti s p.base)) =
      cachedPieceB Ti s t r X (lowFactorsB s r X) (highFactorsB s r) (highFactorsB s X) p := by
  have hst : (if t = 0 then NodeB.vB 0 (PhB.pW Ti s p.base) else NodeB.vB 1 (PhB.pW Ti s p.base)) =
      NodeB.vB t (PhB.pW Ti s p.base) := by
    rcases (by omega : t = 0 ∨ t = 1) with h | h
    · rw [if_pos h, h]
    · rw [if_neg (by omega), h]
  obtain ⟨reg, hreg, hpm⟩ := List.mem_flatMap.mp hm
  obtain ⟨hreg, hsrc⟩ := List.mem_filter.mp hreg
  have hsrc' : reg.src = s := by simpa using hsrc
  have ok : pieceOkB Ti s t p = true := by
    simp only [regPiecesB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hp
    exact (hp reg hreg).resolve_left (fun hne => hne hsrc') p hpm
  unfold pieceTermG
  dsimp only
  rw [hst]
  cases h0 : NodeB.vB t (PhB.pW Ti s p.base) with
  | none => simp only [cachedPieceB, h0]
  | some start =>
    dsimp only
    split
    · rename_i hg
      rw [show cachedPieceB Ti s t r X (lowFactorsB s r X) (highFactorsB s r) (highFactorsB s X) p =
          pieceTermB Ti s t r X p from congrFun (cachedPieceB_eq Ti s t r X) p, pieceTermB_eq Ti s t p ok r X]
      symm
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi' : i < 2 ^ p.log := List.mem_range.mp hi
      simp only [pieceOkB, h0, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
      rw [ok i hi']
      have bound := PhB.vB_lt ht (ok i hi')
      simp only [Option.elim]
      have e22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
      have e23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
      rw [e23] at bound
      have zero : eqAtF X (start + i) = 0 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
        rcases hg with ⟨hz, hlo⟩ | ⟨ho, hhi⟩
        · have hk : 22 < X.length := by
            by_contra hn
            rw [List.getD_eq_default _ _ (by omega)] at hz
            exact one_ne_zero hz
          rw [List.getD_eq_getElem _ _ hk] at hz
          exact eqAtF_eq_zero_of_bit X (start + i) 22 hk hz (by rw [e22]; omega)
        · have hk : 22 < X.length := by
            by_contra hn
            rw [List.getD_eq_default _ _ (by omega)] at ho
            exact zero_ne_one ho
          rw [List.getD_eq_getElem _ _ hk] at ho
          generalize 2 ^ p.log = d at hi' hhi
          exact eqAtF_eq_zero_of_bit0 X (start + i) 22 hk ho (by rw [e22]; omega)
      rw [zero, mul_zero]
    · exact (cachedPieceB_some Ti s t r X _ _ _ p h0).symm

/-- The region weight from a piece table. -/
def pieceSumG (tab : List (YReg × Option ℕ × Option ℕ)) (t : ℕ) (r X : List FE2) (factors : Array FE2)
    (left right : HighFactorsB) (z o : Bool) (rest : YReg → FE2) : FE2 :=
  (tab.map (pieceTermG t r X factors left right z o rest)).sum

theorem pieceSumG_eq (Ti : TInst6) (s : YSrc) (t : ℕ) (ht : t < 2) (hp : regPiecesB Ti s t = true)
    (r X : List FE2) :
    pieceSumG (pieceTabB Ti s) t r X (lowFactorsB s r X) (highFactorsB s r) (highFactorsB s X)
      (decide (X.getD 22 1 = 0)) (decide (X.getD 22 0 = 1)) (regTermFM r X (wB Ti s t)) =
      regSumFB Ti s t r X := by
  rw [regSumFB_flat, pieceSumG, pieceTabB, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p hm => pieceTermG_eq Ti s t ht hp r X hm)

/-- A high region's claim from a piece table `tab` (`pieceTabB Ti s`): `regClaimBFG`, the tables of `r` built once
per claim. -/
def regClaimTabG (Ti : TInst6) (s : YSrc) (tab : List (YReg × Option ℕ × Option ℕ)) (ry2 : List FE2) (v : FE2) :
    FClaim :=
  let rty := [ry2.getD yVars 0]
  let ry := ry2.take yVars
  let left := highFactorsB s ry
  let e0 := eqAtF rty 0
  let e1 := eqAtF rty 1
  ⟨fun X => if lowPatB X then 0 else
    let factors := lowFactorsB s ry X
    let right := highFactorsB s X
    let z := decide (X.getD 22 1 = 0)
    let o := decide (X.getD 22 0 = 1)
    e0 * pieceSumG tab 0 ry X factors left right z o (regTermFM ry X (wB Ti s 0)) +
      e1 * pieceSumG tab 1 ry X factors left right z o (regTermFM ry X (wB Ti s 1)), v⟩

theorem regClaimTabG_eq (Ti : TInst6) (s : YSrc) (h : ∀ t ∈ [0, 1], regPiecesB Ti s t = true) (ry2 : List FE2)
    (v : FE2) : regClaimTabG Ti s (pieceTabB Ti s) ry2 v = regClaimBFG Ti s ry2 v := by
  have body (x : List FE2) : (regClaimTabG Ti s (pieceTabB Ti s) ry2 v).f x = (regClaimBFG Ti s ry2 v).f x := by
    by_cases hx : lowPatB x = true
    · simp only [regClaimTabG, regClaimBFG, hx, ↓reduceIte]
    · simp only [regClaimTabG, regClaimBFG, regClaimBFF, hx, Bool.false_eq_true, ↓reduceIte, regPairB_eq,
        pieceSumG_eq Ti s 0 (by norm_num) (h 0 (by simp)), pieceSumG_eq Ti s 1 (by norm_num) (h 1 (by simp))]
  show (⟨(regClaimTabG Ti s (pieceTabB Ti s) ry2 v).f, v⟩ : FClaim) = ⟨(regClaimBFG Ti s ry2 v).f, v⟩
  exact congrArg (fun f => (⟨f, v⟩ : FClaim)) (funext body)

/-! ### The `r`-side weights of the pieces, once per claim

`regClaimTabL` is `regClaimTabG` with each piece's `r`-side weight computed when the claim is built (the claim's
weight is evaluated at several points with the same `r`), so an evaluation multiplies three factors per piece. -/

/-- `cachedPieceS` with the piece's `r`-side weight given. -/
def cachedPieceL (src dst : List FE2) (factors : Array FE2) (lw : FE2) (right : HighFactorsB)
    (rest : YReg → FE2) (piece : YReg) (start : ℕ) : FE2 :=
  let width := piece.log
  let span := 1 <<< width
  if bound : width < factors.size then
    if width ≤ src.length ∧ width ≤ dst.length ∧ piece.base % span = 0 ∧ start % span = 0 then
      m2B (m2B lw (right.weight dst width (start / span))) factors[width]
    else rest piece
  else rest piece

theorem cachedPieceL_eq (src dst : List FE2) (factors : Array FE2) (left right : HighFactorsB)
    (rest : YReg → FE2) (piece : YReg) (start : ℕ) :
    cachedPieceL src dst factors (left.weight src piece.log (piece.base / (1 <<< piece.log))) right rest piece
      start = cachedPieceS src dst factors left right rest piece start := by
  simp only [cachedPieceL, cachedPieceS]

/-- `pieceTermG` with the piece's `r`-side weight given. -/
def pieceTermL (t : ℕ) (r X : List FE2) (factors : Array FE2) (right : HighFactorsB) (z o : Bool)
    (rest : YReg → FE2) (e : YReg × Option ℕ × Option ℕ) (lw : FE2) : FE2 :=
  match (if t = 0 then e.2.1 else e.2.2) with
  | none => 0
  | some start =>
    if (z && decide (4194304 ≤ start)) || (o && decide (start + 2 ^ e.1.log ≤ 4194304)) then 0
    else cachedPieceL r X factors lw right rest e.1 start

theorem pieceTermL_eq (t : ℕ) (r X : List FE2) (factors : Array FE2) (left right : HighFactorsB) (z o : Bool)
    (rest : YReg → FE2) (e : YReg × Option ℕ × Option ℕ) :
    pieceTermL t r X factors right z o rest e (left.weight r e.1.log (e.1.base / (1 <<< e.1.log))) =
      pieceTermG t r X factors left right z o rest e := by
  simp only [pieceTermL, pieceTermG, cachedPieceL_eq]

theorem zipWith_map_self {α β γ : Type} (f : α → β → γ) (g : α → β) : ∀ l : List α,
    List.zipWith f l (l.map g) = l.map fun a => f a (g a)
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.zipWith_cons_cons, zipWith_map_self f g l, List.map_cons]

/-- The pieces' `r`-side weights, in the table's order. -/
def pieceLeftB (left : HighFactorsB) (r : List FE2) (tab : List (YReg × Option ℕ × Option ℕ)) : List FE2 :=
  tab.map fun e => left.weight r e.1.log (e.1.base / (1 <<< e.1.log))

def pieceSumL (tab : List (YReg × Option ℕ × Option ℕ)) (lws : List FE2) (t : ℕ) (r X : List FE2)
    (factors : Array FE2) (right : HighFactorsB) (z o : Bool) (rest : YReg → FE2) : FE2 :=
  (List.zipWith (pieceTermL t r X factors right z o rest) tab lws).sum

theorem pieceSumL_eq (tab : List (YReg × Option ℕ × Option ℕ)) (t : ℕ) (r X : List FE2) (factors : Array FE2)
    (left right : HighFactorsB) (z o : Bool) (rest : YReg → FE2) :
    pieceSumL tab (pieceLeftB left r tab) t r X factors right z o rest =
      pieceSumG tab t r X factors left right z o rest := by
  unfold pieceSumL pieceSumG pieceLeftB
  rw [zipWith_map_self]
  exact congrArg List.sum (List.map_congr_left fun e _ => pieceTermL_eq t r X factors left right z o rest e)

/-- `cachedPieceL` with the lengths of `src` and `dst` given. -/
def cachedPieceN (sl dl : ℕ) (factors : Array FE2) (lw : FE2) (right : HighFactorsB) (dst : List FE2)
    (rest : YReg → FE2) (piece : YReg) (start : ℕ) : FE2 :=
  let width := piece.log
  let span := 1 <<< width
  if bound : width < factors.size then
    if width ≤ sl ∧ width ≤ dl ∧ piece.base % span = 0 ∧ start % span = 0 then
      m2B (m2B lw (right.weight dst width (start / span))) factors[width]
    else rest piece
  else rest piece

theorem cachedPieceN_eq (src dst : List FE2) (factors : Array FE2) (lw : FE2) (right : HighFactorsB)
    (rest : YReg → FE2) (piece : YReg) (start : ℕ) :
    cachedPieceN src.length dst.length factors lw right dst rest piece start =
      cachedPieceL src dst factors lw right rest piece start := rfl

/-- A table entry's weight at copy `t`; `none` where `pieceTermL` is `0` without work. -/
def pieceTermO (t sl dl : ℕ) (X : List FE2) (factors : Array FE2) (right : HighFactorsB) (z o : Bool)
    (rest : YReg → FE2) (e : YReg × Option ℕ × Option ℕ) (lw : FE2) : Option FE2 :=
  match (if t = 0 then e.2.1 else e.2.2) with
  | none => none
  | some start =>
    if (z && decide (4194304 ≤ start)) || (o && decide (start + 2 ^ e.1.log ≤ 4194304)) then none
    else some (cachedPieceN sl dl factors lw right X rest e.1 start)

theorem pieceTermO_getD (t : ℕ) (r X : List FE2) (factors : Array FE2) (right : HighFactorsB) (z o : Bool)
    (rest : YReg → FE2) (e : YReg × Option ℕ × Option ℕ) (lw : FE2) :
    (pieceTermO t r.length X.length X factors right z o rest e lw).getD 0 =
      pieceTermL t r X factors right z o rest e lw := by
  simp only [pieceTermO, pieceTermL]
  cases (if t = 0 then e.2.1 else e.2.2) with
  | none => rfl
  | some start =>
    dsimp only
    by_cases hg : ((z && decide (4194304 ≤ start)) || (o && decide (start + 2 ^ e.1.log ≤ 4194304))) = true
    · rw [if_pos hg, if_pos hg]; rfl
    · rw [if_neg hg, if_neg hg]; rfl

/-- The sum of the entries' values, without the list of them: `none` adds nothing. -/
def pieceFoldO (f : YReg × Option ℕ × Option ℕ → FE2 → Option FE2) :
    List (YReg × Option ℕ × Option ℕ) → List FE2 → FE2 → FE2
  | [], _, acc => acc
  | _ :: _, [], acc => acc
  | e :: tab, lw :: lws, acc =>
    match f e lw with
    | none => pieceFoldO f tab lws acc
    | some v => pieceFoldO f tab lws (acc + v)

theorem pieceFoldO_eq (f : YReg × Option ℕ × Option ℕ → FE2 → Option FE2) :
    ∀ (tab : List (YReg × Option ℕ × Option ℕ)) (lws : List FE2) (acc : FE2),
      pieceFoldO f tab lws acc = acc + (List.zipWith (fun e lw => (f e lw).getD 0) tab lws).sum
  | [], _, acc => by simp [pieceFoldO]
  | _ :: _, [], acc => by simp [pieceFoldO]
  | e :: tab, lw :: lws, acc => by
    rw [pieceFoldO, List.zipWith_cons_cons, List.sum_cons]
    cases h : f e lw with
    | none =>
      dsimp only
      rw [pieceFoldO_eq f tab lws acc, Option.getD_none, zero_add]
    | some v =>
      dsimp only
      rw [pieceFoldO_eq f tab lws (acc + v), Option.getD_some, add_assoc]

def pieceSumO (tab : List (YReg × Option ℕ × Option ℕ)) (lws : List FE2) (t sl dl : ℕ) (X : List FE2)
    (factors : Array FE2) (right : HighFactorsB) (z o : Bool) (rest : YReg → FE2) : FE2 :=
  pieceFoldO (pieceTermO t sl dl X factors right z o rest) tab lws 0

theorem pieceSumO_eq (tab : List (YReg × Option ℕ × Option ℕ)) (lws : List FE2) (t : ℕ) (r X : List FE2)
    (factors : Array FE2) (right : HighFactorsB) (z o : Bool) (rest : YReg → FE2) :
    pieceSumO tab lws t r.length X.length X factors right z o rest =
      pieceSumL tab lws t r X factors right z o rest := by
  have hf : (fun e lw => (pieceTermO t r.length X.length X factors right z o rest e lw).getD 0) =
      pieceTermL t r X factors right z o rest :=
    funext fun e => funext fun lw => pieceTermO_getD t r X factors right z o rest e lw
  rw [pieceSumO, pieceFoldO_eq, zero_add, hf, pieceSumL]

/-! ### The table with every index computed once

`PieceFast` holds what an evaluation needs of a piece: its width, the index of its `r`-side weight, and for each
copy the index of its `X`-side weight with the two lane tests and the alignment test. `pieceFold2` sums both copies
in one pass over the table. -/

/-- A copy's place of a piece: `hi` (it starts at lane 32 or above), `lo` (it ends below lane 32), `ok` (the piece
and its place are aligned to its width), `idx` (the place in units of the width). -/
structure CopyFast where
  hi : Bool
  lo : Bool
  ok : Bool
  idx : ℕ

structure PieceFast where
  piece : YReg
  width : ℕ
  baseIdx : ℕ
  c0 : Option CopyFast
  c1 : Option CopyFast

def copyFastOf (p : YReg) (start : ℕ) : CopyFast :=
  ⟨decide (4194304 ≤ start), decide (start + 2 ^ p.log ≤ 4194304),
    decide (p.base % (1 <<< p.log) = 0 ∧ start % (1 <<< p.log) = 0), start / (1 <<< p.log)⟩

def pieceFastOf (e : YReg × Option ℕ × Option ℕ) : PieceFast :=
  ⟨e.1, e.1.log, e.1.base / (1 <<< e.1.log), e.2.1.map (copyFastOf e.1), e.2.2.map (copyFastOf e.1)⟩

/-- A copy's weight of a piece from the table (`pieceTermO` on `PieceFast`). -/
def copyTermF (sl dl : ℕ) (X : List FE2) (factors : Array FE2) (right : HighFactorsB) (z o : Bool)
    (rest : YReg → FE2) (p : PieceFast) (c : Option CopyFast) (lw : FE2) : Option FE2 :=
  match c with
  | none => none
  | some c =>
    if (z && c.hi) || (o && c.lo) then none
    else some (
      if bound : p.width < factors.size then
        if p.width ≤ sl ∧ p.width ≤ dl ∧ c.ok = true then
          m2B (m2B lw (right.weight X p.width c.idx)) factors[p.width]
        else rest p.piece
      else rest p.piece)

theorem copyTermF_eq (t sl dl : ℕ) (X : List FE2) (factors : Array FE2) (right : HighFactorsB) (z o : Bool)
    (rest : YReg → FE2) (e : YReg × Option ℕ × Option ℕ) (lw : FE2) :
    copyTermF sl dl X factors right z o rest (pieceFastOf e)
        (if t = 0 then (pieceFastOf e).c0 else (pieceFastOf e).c1) lw =
      pieceTermO t sl dl X factors right z o rest e lw := by
  have hc : (if t = 0 then (pieceFastOf e).c0 else (pieceFastOf e).c1) =
      (if t = 0 then e.2.1 else e.2.2).map (copyFastOf e.1) := by
    split <;> rfl
  rw [hc]
  simp only [copyTermF, pieceTermO]
  cases (if t = 0 then e.2.1 else e.2.2) with
  | none => rfl
  | some start =>
    simp only [Option.map_some, copyFastOf, pieceFastOf, cachedPieceN, decide_eq_true_eq]

/-- Both copies' sums in one pass: `e0·Σ f0 + e1·Σ f1`, a `none` adding nothing. -/
def pieceFold2 (f0 f1 : PieceFast → FE2 → Option FE2) (e0 e1 : FE2) :
    List PieceFast → List FE2 → FE2 → FE2 → FE2
  | [], _, a0, a1 => e0 * a0 + e1 * a1
  | _ :: _, [], a0, a1 => e0 * a0 + e1 * a1
  | p :: tab, lw :: lws, a0, a1 =>
    pieceFold2 f0 f1 e0 e1 tab lws (match f0 p lw with | none => a0 | some v => a0 + v)
      (match f1 p lw with | none => a1 | some v => a1 + v)

theorem pieceFoldO_cons (f : YReg × Option ℕ × Option ℕ → FE2 → Option FE2)
    (e : YReg × Option ℕ × Option ℕ) (tab : List (YReg × Option ℕ × Option ℕ)) (lw : FE2) (lws : List FE2)
    (acc : FE2) : pieceFoldO f (e :: tab) (lw :: lws) acc =
      pieceFoldO f tab lws (match f e lw with | none => acc | some v => acc + v) := by
  rw [pieceFoldO]
  cases f e lw <;> rfl

theorem pieceFold2_eq (h : YReg × Option ℕ × Option ℕ → PieceFast) (f0 f1 : PieceFast → FE2 → Option FE2)
    (e0 e1 : FE2) : ∀ (tab : List (YReg × Option ℕ × Option ℕ)) (lws : List FE2) (a0 a1 : FE2),
      pieceFold2 f0 f1 e0 e1 (tab.map h) lws a0 a1 =
        e0 * pieceFoldO (fun e lw => f0 (h e) lw) tab lws a0 + e1 * pieceFoldO (fun e lw => f1 (h e) lw) tab lws a1
  | [], _, a0, a1 => by simp [pieceFold2, pieceFoldO]
  | _ :: _, [], a0, a1 => by simp [pieceFold2, pieceFoldO]
  | e :: tab, lw :: lws, a0, a1 => by
    rw [List.map_cons, pieceFold2, pieceFold2_eq h f0 f1 e0 e1 tab lws, pieceFoldO_cons, pieceFoldO_cons]

/-- The pieces' `r`-side weights from the table's indices. -/
def pieceLeftF (left : HighFactorsB) (r : List FE2) (tab : List PieceFast) : List FE2 :=
  tab.map fun p => left.weight r p.width p.baseIdx

theorem pieceLeftF_eq (left : HighFactorsB) (r : List FE2) (tab : List (YReg × Option ℕ × Option ℕ)) :
    pieceLeftF left r (tab.map pieceFastOf) = pieceLeftB left r tab := by
  simp only [pieceLeftF, pieceLeftB, List.map_map]
  rfl

/-- `e0·Σ_pieces (copy 0) + e1·Σ_pieces (copy 1)` from the fast table. -/
def pieceSum2 (tab : List PieceFast) (lws : List FE2) (sl dl : ℕ) (X : List FE2) (factors : Array FE2)
    (right : HighFactorsB) (z o : Bool) (rest0 rest1 : YReg → FE2) (e0 e1 : FE2) : FE2 :=
  pieceFold2 (fun p lw => copyTermF sl dl X factors right z o rest0 p p.c0 lw)
    (fun p lw => copyTermF sl dl X factors right z o rest1 p p.c1 lw) e0 e1 tab lws 0 0

theorem pieceSum2_eq (tab : List (YReg × Option ℕ × Option ℕ)) (lws : List FE2) (sl dl : ℕ) (X : List FE2)
    (factors : Array FE2) (right : HighFactorsB) (z o : Bool) (rest0 rest1 : YReg → FE2) (e0 e1 : FE2) :
    pieceSum2 (tab.map pieceFastOf) lws sl dl X factors right z o rest0 rest1 e0 e1 =
      e0 * pieceSumO tab lws 0 sl dl X factors right z o rest0 +
        e1 * pieceSumO tab lws 1 sl dl X factors right z o rest1 := by
  have h0 : (fun (e : YReg × Option ℕ × Option ℕ) (lw : FE2) =>
      copyTermF sl dl X factors right z o rest0 (pieceFastOf e) (pieceFastOf e).c0 lw) =
      pieceTermO 0 sl dl X factors right z o rest0 :=
    funext fun e => funext fun lw => copyTermF_eq 0 sl dl X factors right z o rest0 e lw
  have h1 : (fun (e : YReg × Option ℕ × Option ℕ) (lw : FE2) =>
      copyTermF sl dl X factors right z o rest1 (pieceFastOf e) (pieceFastOf e).c1 lw) =
      pieceTermO 1 sl dl X factors right z o rest1 :=
    funext fun e => funext fun lw => copyTermF_eq 1 sl dl X factors right z o rest1 e lw
  rw [pieceSum2, pieceFold2_eq, h0, h1, pieceSumO, pieceSumO]

/-- `regClaimTabG` from the fast table `tabF` (`tab.map pieceFastOf`): the pieces' `r`-side weights are built
once per claim, and an evaluation is one pass over the table. -/
def regClaimTabL (Ti : TInst6) (s : YSrc) (tabF : List PieceFast) (ry2 : List FE2) (v : FE2) : FClaim :=
  let rty := [ry2.getD yVars 0]
  let ry := ry2.take yVars
  let lws := pieceLeftF (highFactorsB s ry) ry tabF
  let sl := ry.length
  let e0 := eqAtF rty 0
  let e1 := eqAtF rty 1
  ⟨fun X => if lowPatB X then 0 else
    pieceSum2 tabF lws sl X.length X (lowFactorsB s ry X) (highFactorsB s X) (decide (X.getD 22 1 = 0))
      (decide (X.getD 22 0 = 1)) (regTermFM ry X (wB Ti s 0)) (regTermFM ry X (wB Ti s 1)) e0 e1, v⟩

theorem regClaimTabL_eq (Ti : TInst6) (s : YSrc) (tab : List (YReg × Option ℕ × Option ℕ)) (ry2 : List FE2)
    (v : FE2) : regClaimTabL Ti s (tab.map pieceFastOf) ry2 v = regClaimTabG Ti s tab ry2 v := by
  simp only [regClaimTabL, regClaimTabG, pieceLeftF_eq, pieceSum2_eq, pieceSumO_eq, pieceSumL_eq]

/-- **The deployed `com` pieces** with both copies' places and indices (computed once). -/
def comTabB : List PieceFast := (pieceTabB base6.Ti .com).map pieceFastOf

/-- **The `com` claim at the deployed base** (C36), from `comTabB`. -/
def regClaimComG (ry2 : List FE2) (v : FE2) : FClaim := regClaimTabL base6.Ti .com comTabB ry2 v

theorem regClaimComG_eq (h : ∀ t ∈ [0, 1], regPiecesB base6.Ti .com t = true) (ry2 : List FE2) (v : FE2) :
    regClaimComG ry2 v = regClaimBFG base6.Ti .com ry2 v :=
  (regClaimTabL_eq base6.Ti .com (pieceTabB base6.Ti .com) ry2 v).trans (regClaimTabG_eq base6.Ti .com h ry2 v)

/-- **The typed region total at the deployed base**: the four source claims are built once (the `com` claim from
`comTabB`), then summed at each point. -/
def regionTotalF6 (ry2 : List FE2) (v : FE2) : FClaim :=
  let com := regClaimComG ry2 0
  let sflat := regGuardB base6.Ti .sflat ry2 0
  let sigma := regGuardB base6.Ti .sigma ry2 0
  let ks := regGuardB base6.Ti .ks ry2 0
  ⟨fun X => com.f X + sflat.f X + sigma.f X + ks.f X, v⟩

/-- Shape B's typed claims at the deployed base. -/
def claimsBFF6 (o : OutBF) : List FClaim :=
  regionTotalF6 o.ry2 (sumF o.rv) :: o.cl

theorem claimsBFF6_eq (h : regChkB base6.Ti = true) (o : OutBF) : claimsBFF6 o = claimsBFF base6.Ti o := by
  rw [regChkB, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h, -⟩, -⟩ := h
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨-, hc, -⟩ := h
  have hc' : ∀ t ∈ [0, 1], regPiecesB base6.Ti .com t = true := by simpa using hc
  simp only [claimsBFF6, claimsBFF, regionTotalF6, regionTotalF, regGuardB, regClaimComG_eq hc']

/-- The fast typed claims at the deployed base. -/
def tyFfast (_x : Hdr) (o : OutBF) : List FClaim := claimsBFF6 o

/-- **The deployed computable shape-B runner with factored region claims.** -/
def VSBfast : Lvm.T.SProg := VSBc (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep base6.P.eval8 tyFfast

/-- **`VSBfast` is the specified runner** at the flag `guard6 && PhBTab.capInB && regChkB base6.Ti`. -/
theorem VSBfast_eq : VSBfast = VSBspec (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep tyCdep :=
  VSBc_eq _ _ _ _ _ fun h => by
    simp only [Bool.and_eq_true] at h
    exact ⟨maokB iBdep, instOkB_dep h.1.1, fun x o => by
      rw [tyFfast, claimsBFF6_eq h.2, claimsBFF_eq base6.Ti (instOkB_dep h.1.1 x).str h.2]
      exact tyFdep_dec x o⟩

end Lvm6.V
