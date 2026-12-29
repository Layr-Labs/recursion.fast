import PackedBundle0245Part1
import PackedBundle0208
import PackedBundle0181Part1
import PackedBundle0240Part1
import PackedBundle0172Part2
import LvmQSigLeaf
import Lvm6XFillG
import PackedBundle0154
import PackedBundle0171Part2
import PackedBundle0237
import Lvm6VHdr
import PackedBundle0144Part1
import Lvm6VMulB
import PackedBundle0037

section BroadPackedBundle0248
section ScopeLvm6FXBDesc
-- Shape B (B1, 3-level rate-jump WHIR): the descent's height-dependent layer at heights `24, 22, 21` (C32),
-- fold 5 per level, caps `2^[0, 0, 0]`, in namespace `Lvm6.XGB`.

/-!
# The 3-level Shape-B descent layer (`Lvm6.XGB`)

Namespace `Lvm6.XGB` defines B1's 3-level parameters (`ht6`, `lv6`, `occ6`, `rds`, `lns`, `kapD`, `rndD`, `dD`,
`ncD`, `gCap`) and proves the descent's structural obligations, decoder cost, program size, level semantics
(`levelX_sem`, `levelX_sem_tr`, `levelX_cols`, `levelX_back`), and step lemmas (`levelX_run`, `fin_step`,
`mid_step`, `lvRun`).
-/

set_option autoImplicit false

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
open Lvm6.X

/-! ## Shape-B 3-level parameters -/

/-- Level `i`'s tree height at Shape B (`T0-3L-S6D4-Mid`, `[25, 24, 24]`): `2^ht` positions (`25, 24, 24`). -/
def ht6 : ℕ → ℕ
  | 0 => 25
  | 1 => 24
  | _ => 24

/-- Level `i`'s residual log-degree `κ` (`15, 11, 7`). -/
def kapD : ℕ → ℕ
  | 0 => 15
  | 1 => 11
  | _ => 7

/-- Level `i`'s fold rounds (`6, 4, 4`). -/
def rndD : ℕ → ℕ
  | 0 => 6
  | 1 => 4
  | _ => 4

/-- Level `i`'s polynomial degree `2^κ − 1 + ℓ`. -/
def dD (i : ℕ) : ℕ := 2 ^ kapD i - 1 + rndD i

/-! ## Descent program definitions -/

/-- A lane loader's budget. -/
def ldCap : ℕ := 2 ^ 29

section Steps

variable {WI : WtIface E2} {εmax : ℝ≥0∞}

end Steps

end Lvm6.XGB

end ScopeLvm6FXBDesc

section ScopeLvm6NodeCells
-- New for lvm6 (WP N4-cells). `NodeFacts6`'s input cells, sponge rows and readers on the deployed layout: what
-- follows from the memory read off a candidate pair (stream words, QLT constants, `PUB` lanes = header bytes,
-- `KS` aliases), and the reader definitions. What does not follow is named (module doc, `N4-cells.md`).

/-!
# Input cells, CB-4 sponge rows and readers of `node6V_Q` (WP N4-cells, targets 2–4)

Every fact here is about `memTi Ti L pw p` = `memOf Ti.lay (Ti.zOf …)`, whose `K` cell `n` is the constant
`Ti.lay.cst? n` if any, else the word `Ti.lay.wordK n` read through its source (`zOf`).

* **Stream** (`wsOf`): the stream words are *defined* as the cells `sbC + j`, `j < 2^18`; `QIn6.stream` and
  `ws.length = 2^18` hold by definition (`laneK_wsOf`, `wsOf_length`).
* **QLT** (`QltCst`, layout fact): the deployed `lay.cst` is the exporter's `[(zC, [0]), (qtC, qltData6 P6 lay6)]`;
  `qlt_of_cst` gives `QIn6.table`.
* **`PUB`** (`PubCells`, layout fact): cell `pbC + l` is `PUB` word `pubBase + l`. With CD's `pw = pwOf Ti (hdrBytes x)`
  (`TyRest6`), cell `pbC + l` is header lane `l` (`pub_lane`): **the flag** (lane 1 = `b`) is `1` in node mode
  (`flag_cell`), the key is at `pbC + 11` (`key_cells`), `c'` at `pbC + 7` (`cp_cells`). (NODE3 F1 moved the
  deployed `sigI.vk`, `sigI.cL` to these lanes; RV4 m3: the old `sigI_vk_cells`, `sigI_cL_cells` are removed.)
* **`KS` aliases** (`KSAlias`, layout fact on `ksW`): the alias cells hold the node's sponge rows `X`, `Yl`;
  with K1's `OutRel`/`SpongeLink` (relation facts of the node's own sponge table, `rest`), CB-4 gives `SigKSin`,
  `SigKSinC` (`sigKS_of_alias`) and `hmd` (`md_of_alias`); `B = 3390` (`blocks_P17`).
* **Readers** (`wsOf`, `trOfM`, `σOfM`, `σlOfM` of a memory map `mOf : Stack → Mem`): equal to the cells' values
  wherever `mOf q` agrees with the pair's memory on the stream and signature cells (`readers_of_agree`); `PUB`
  words do not matter there when those cells are not `PUB` (`memTi_pw`).
* **`nodeFacts6_of_cells`**: `NodeFacts6` from the guard, `TGoodE`, the layout facts, the `BITS` cells (not
  constrained by the deployed layout), the node's sponge relations, `hdec` and the readers.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink Lvm.Wots Lvm.Bits
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

/-! ## Stream words -/

/-- **The stream words of a memory**: its `K` cells `sbC + j`, `j < 2^16`. -/
def wsOf (M : Mem) : List Word := (List.range (2 ^ 16)).map fun j ↦ (M.k (sbC + j)).val.toBitVec

theorem wsOf_length (M : Mem) : (wsOf M).length = 2 ^ 16 := by simp [wsOf]

theorem laneK_wsOf (M : Mem) {j : ℕ} (hj : j < 2 ^ 16) : laneK (wsOf M) j = M.k (sbC + j) := by
  simp only [laneK, wsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]

/-! ## The QLT constants -/

/-- `qlt_of_cst` at any table `D` (KDN: the kernel checks it with `D` a variable, so it never evaluates
`qltData6 P6 lay6`). -/
theorem qlt_of_cst_aux {lay : Lay} {D : List FK} (h : lay.cst = [(zC, [0]), (qtC, D)]) (z : ℕ → FK) {x : ℕ}
    (hx : x < D.length) : (memOf lay z).k (qtC + x) = D.getD x 0 := by
  have h1 : ¬ (zC ≤ qtC + x ∧ qtC + x < zC + [(0 : FK)].length) := by
    simp only [zC, qtC, X0, List.length_singleton]; omega
  have h2 : qtC ≤ qtC + x ∧ qtC + x < qtC + D.length := ⟨by omega, by omega⟩
  show (lay.cst? (qtC + x)).getD _ = _
  rw [Lay.cst?, h, List.find?_cons_of_neg (by simpa only [decide_eq_true_eq] using h1),
    List.find?_cons_of_pos (by simpa only [decide_eq_true_eq] using h2)]
  simp

/-! ## `PUB` cells and the header -/

/-- **The deployed layout's `PUB` cells**: `K` cell `pbC + l` (`l < 2^10`) is no constant and holds `PUB` word
`pubBase + l`. -/
def PubCells (Ti : TInst6) : Prop :=
  ∀ l < 2 ^ 10, Ti.lay.cst? (pbC + l) = none ∧ Ti.lay.wordK (pbC + l) = pubBase Ti + l ∧
    Ti.src? (pubBase Ti + l) = some .pub

section Pub

variable {Ti : TInst6} (hP : PubCells Ti) (L : Lvm.M3.Lay) (x : Hdr) (p : Column L.nuMain × Column L.nuRec)
include hP

end Pub

section KS

variable {v : ℕ → FK} {ks : ℕ → K} {X Yl Mx : ℕ → ℕ → K}

end KS

end Lvm6.Node.Dep

end ScopeLvm6NodeCells

section ScopeLvm6FXBLv
-- Shape B (`081-43L-23`, `ht = [26, 25, 23]`): the concrete 3-level descent layout inside `mem6B = 2^35`,
-- `wB6`, `bfD`, `tbD`, `tSD`, `BD`, `colBD`, `strD`, `grpD`, `gsD`, `LvD`, `dD_le`, `layoutD`, `glueLay`, `grpsOK`.

set_option autoImplicit false

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X

/-! ## Rows and layout inside `2^36` -/

/-- Level `i`'s committed rows at `A3b` (`[26, 26, 25]`, `occ = [32, 32, 32]`): `occ6 i · 2^ht6 i` words from `wB6 i`. -/
def wB6 : ℕ → ℕ
  | 0 => 134217728
  | 1 => 2281701376
  | _ => 4429185024

/-- Buffer `k` of level `i` (`bsz (ht6 i) 0 (rndD i) k` words; levels 1–2 buffer `0` is the rows). -/
def bfD : ℕ → ℕ → ℕ
  | 0, k => [15000000000, 23589934592, 27884901888, 30032385536, 31106127360, 31642998272, 31911433728].getD k 0
  | 1, k => [2281701376, 9000000000, 10073741824, 10610612736, 10879048192].getD k 0
  | _, k => [4429185024, 5600000000, 6136870912, 6405306368, 6539524096].getD k 0

/-- The loaders' table. -/
def tbD : ℕ → ℕ
  | 0 => 32045651456
  | 1 => 11013265920
  | _ => 6606632960

/-- The builder's table. -/
def tSD (i : ℕ) : ℕ := tbD i + 16

/-- The decoder's scratch. -/
def BD : ℕ → ℕ
  | 0 => 32045651536
  | 1 => 11013266000
  | _ => 6606633040

/-- The columns. -/
def colBD : ℕ → ℕ
  | 0 => 33500000000
  | 1 => 12500000000
  | _ => 7500000000

/-- The column stride (`2^ht6 i`). -/
def strD (i : ℕ) : ℕ := 2 ^ ht6 i

end Lvm6.XGB

end ScopeLvm6FXBLv

section ScopeLvm6FXBParts
-- Shape B (B1, 3-level rate-jump WHIR): the descent's parts within their budgets at heights up to `24`.

/-!
# The parts at height `24` (`Lvm6.XGB`)

* **`ldF_part24`**: the loader within `ldCap = 2^28` (`ℓ ≤ 24`).
* **`laneBCost_le24`**, **`sbCost_le24`**: the builder within `2^30 + K · 2^(ℓ + 13)` (`ℓ ≤ 24`).
* **`trM_part28`**: a mid-level transition within `trCap = 2^39` (`h + ℓ ≤ 28`, covering B1 level 1 at `h = 23, ℓ = 5`).
-/

set_option autoImplicit false

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X

/-- **The loader is a part within `ldCap = 2^28`** (`ℓ ≤ 24`). -/
theorem ldF_part24 (tb B : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ 24) : PartOk (ldF tb B ℓ) ldCap where
  wf := wf_ldF ..
  noLoopT := noLoopT_ldF ..
  outs t := outs_ldF _ _ _ t
  cost t := by
    have hp : 2 ^ ℓ ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hℓ
    rw [cost_ldF _ _ _ t (lt_of_le_of_lt hp (by norm_num)), ldCap]
    omega

/-- One lane of the builder within `5200 * 2^ℓ` (`ℓ ≤ 24`). -/
theorem laneBCost_le24 {ℓ d : ℕ} (hℓ : ℓ ≤ 24) (hd : d + 1 ≤ 2 ^ ℓ) :
    laneBCost (ℓ + 1) ℓ d + 3 ≤ 5200 * 2 ^ ℓ := by
  by_cases h5 : ℓ < 5
  · interval_cases ℓ <;> (unfold laneBCost; norm_num at hd ⊢; omega)
  · have hP1 : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
      ring
    have hP : 5200 * 2 ^ ℓ = 10400 * 2 ^ (ℓ - 1) := by rw [hP1]; ring
    have hH16 : 16 ≤ 2 ^ (ℓ - 1) := by
      calc (16 : ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold laneBCost
    rw [hP, hP1]
    rw [hP1] at hd
    generalize 2 ^ (ℓ - 1) = H at hd hH16 ⊢
    have h1 : (67 + 14 * (ℓ + 1)) * H ≤ 417 * H := Nat.mul_le_mul_right H (by omega)
    have h2 : ℓ * ((67 + 14 * (ℓ + 1)) * H + 27) ≤ 24 * (417 * H + 27) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

/-- **The builder within `2^30 + K · (5200 · 2^ℓ)`** at heights up to `24`. -/
theorem sbCost_le24 {ℓ d K : ℕ} (hℓ : ℓ ≤ 24) (hd : d + 1 ≤ 2 ^ ℓ) :
    sbCost (ℓ + 1) ℓ d K ≤ 2 ^ 30 + K * (5200 * 2 ^ ℓ) := by
  have hL := laneBCost_le24 hℓ hd
  have hP : 2 ^ ℓ ≤ 16777216 := (Nat.pow_le_pow_right (by norm_num) hℓ).trans (by norm_num)
  have hF : (ℓ + 1 - 1) * (1077 + 45 * (ℓ + 1)) ≤ 24 * 2202 := Nat.mul_le_mul (by omega) (by omega)
  have := Nat.mul_le_mul_left K hL
  have e : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  unfold sbCost
  rw [e]
  omega

end Lvm6.XGB

end ScopeLvm6FXBParts

section ScopeLvm6NodeBits
-- New for lvm6 (WP NODE3 phase 3, F2). The deployed circuit's `BITS` classes as typed auxiliary rows (season 1's
-- `BSpec.ablks`): `Q_sig`'s six walk classes and the specialised leaf walk's three, and a new class per
-- (opening, answer lane) for `Q_link`'s position bits (`posSpec6`); the guard's Bool that the layout holds them.

/-!
# `BITS` classes of the deployed circuit (WP NODE3, F2)

Before F2 the `BITS` output cells (`Q_sig`'s `bi … bp`, `bn`, `bh`, `bcl`, `bls`, the leaf walk's, `Q_link`'s
position bits from `lay6.bb`) were free committed words: nothing constrained them. With F2 the exporter's layout
spec adds, per class `S`, the blocks `S.ablks bw` (booleanity of 64 bit words a row, the word read from `wc x`,
each output `oc j x` as the bits' combination; `LvmQTypedBits`), so `LvmBits.row_sound` gives the outputs.

* **`posSpec6 k l`**: opening `k` of `opensP17`, answer lane `l < 2`: one row per draw `q` of the opening's position
  group (entry `pd0 + q`), reading stream cell `sbC + ansLane6 P6 (pd0 + q) + l`. Output `z` is bit `z` of that
  lane (`BOut.bit z`). It goes to `Q_link`'s bit cell `bitBase6 opensP17 lay6 k + h·j + z'` for the position
  `j = q·per + n / h`, bit `z' = n % h` of answer bit `n = 64 l + z` (`QIn6.bits`), when `n < per·h`. The answer's
  unused bits go to a scratch region `lay6.bb + 5120 + 256 k` (unique cells, so no two bits share a cell:
  `Lvm6PlaceBits.posOut_nodup17`; at `P17` level 0 has `19·8 = 152 > 128` unused bits, so the stride is `256`).
* **`sigSpecs6 lay`**: season 1's `SigBits.sigSpecs sigI o` (six classes: the walk's `SigBits`) and
  `QSig.sigSpecsC sigIl sigIl.ys pa` (three: `SigBitsC`), at `qsig6`'s outputs at its pointer `pS lay ⟨nK, 0⟩`.
* **`boolBlk6 S w x`, `outBlk6 S w x`**: row `x` of class `S` (`rowRows6`, `S.chunkRows` at that row, bits from word
  `w`) as two one-iteration aux blocks: the 64 booleanity rows (exactly `2^6` slots), then the word and output rows.
  The exporter lays each as an instance of an aux class per `S` and kind (cost: the class templates plus the
  per-instance cells; one 67-row block padded to `2^7` overflowed the `2^20` slots, NODE3.md).
* **`bitsAuxInB lay`/`bitsAuxInB_sound`**: after the PoW blocks the layout's aux blocks are the rows `bitsRows6`, two
  a row, in order: `∀ S ∈ bitsSpecs6 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QSig
open Lvm6.Q (opensP17 bitBase6 ansLane6 qsig6)

/-- No bus placement (typed rows read none). -/
def noPl : ℕ → Bool × ℕ := fun _ ↦ (false, 0)

/-! ## CC's region claims (RV4 B1) -/

/-- **`RegAff` at run time** (CLG's `RegAff`: the source's regions are `regs`, aligned, `w` affine onto the targets). -/
def regAffB (Ti : Lvm6.Ty.TInst6) (s : YSrc) (w : ℕ → ℕ) (regs : List (YReg × ℕ)) : Bool :=
  decide ((Ti.lay.yregs.filter fun r ↦ r.src == s) = regs.map Prod.fst) &&
    regs.all fun p ↦ decide (p.1.base % 2 ^ p.1.log = 0) && decide (p.2 % 2 ^ p.1.log = 0) &&
      (List.range (2 ^ p.1.log)).all fun i ↦ decide (w (p.1.base + i) = p.2 + i)

theorem regAffB_sound {Ti : Lvm6.Ty.TInst6} {s : YSrc} {w : ℕ → ℕ} {regs : List (YReg × ℕ)}
    (h : regAffB Ti s w regs = true) : Lvm6.QC.RegAff Ti s w regs := by
  simp only [regAffB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun p hp ↦ ⟨(h.2 p hp).1.1, (h.2 p hp).1.2, (h.2 p hp).2⟩⟩

end Lvm6.Node.Dep

namespace Lvm6.Node.Dep

end Lvm6.Node.Dep

end ScopeLvm6NodeBits

section ScopeLvm6FXBInd
-- Shape B (B1, 3-level rate-jump WHIR): the descent's machine inputs at levels 1–2 from the front's heap facts
-- (heap `2^33`, 5 folds per level, `bDep = 1,719,664,640`).

/-!
# The 3-level descent's inputs (`Lvm6.XGB`)

* **`bDep = 5,600,000,000`** (levels 2–1 write nothing below it).
* **`CellsOK F`**, **`cellsOK`** (`CellsOK FDep`), **`ChOK`**, **`num`**, **`lvRun_post`**, **`lvRunD`**,
  **`glueD`**, **`lvRun_size`**, **`glueRun`**, **`semXIR_descX6`**.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm6.Whir LeanVM.Parameters

/-- Shared front-cell addresses in `[33554432, 67108864)` for the 3-level descent. -/
def FDep : FrontA := ⟨fun i k ↦ 33554432 + 32 * i + 4 * k, fun i ↦ 33554688 + 16 * i, 33554944⟩

/-- `n` `E2` scalars stored at `a + 2k`. -/
def SclOK (M : Mem) (a n : ℕ) (v : List E2) : Prop := ∀ k < n, rdE2 M (a + 2 * k) = v.getD k 0

end Lvm6.X

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X

end Lvm6.XGB

end ScopeLvm6FXBInd
end BroadPackedBundle0248

section BroadPackedBundle0250

section ScopeLvm6NodeBitsSound
-- New for lvm6 (WP NODE3 phase 3, RV4 m5). The deployed `BITS` rows' outputs from the guard (`bitsAuxInB`) and the
-- auxiliary rows: season 1's typed-`BITS` soundness (`chunk_sound`, `sigBits_of_outs`, copied from the parked
-- `LvmNodeSoundTBV`, unchanged) at one row (`rowBlk6`), then `SigBits`, `SigBitsC` and `Q_link`'s position bits.

/-!
# The `BITS` outputs of the deployed circuit (WP NODE3, RV4 m5)

The aux rows are not gated: the prover fills them at `b = 0` too. Copied from season 1 (`lean-s1-parked/
LvmNodeSoundTBV`): `lsum_succ`, `sum_range_ofK`, `sum_filter_eq`, `arow_bool`, `arow_D`, `chunk_sound`, and
`sigBits_of_outs`. New:
* **`rowBlk6_sound`**: a row's two blocks (`boolBlk6`, `outBlk6`) whose rows hold give the class row's word and outputs.
* **`bitsOuts6`**: with `bitsAuxInB lay` and every aux row holding (N4-cells' `blkRows_of_tgoodE`), every row of every
  class of `bitsSpecs6 lay`.
* **`sigBits6`**, **`sigBitsC6`**: `Q_sig`'s `SigBits sigI o` and `SigBitsC sigIl pa` on `memOf lay z`.
* **`posOut6`**: `Q_link`'s position-bit cells hold bit `n mod 64` of answer lane `n / 64` (the `QIn6.bits` form
  modulo the stream lanes).
-/

set_option autoImplicit false

namespace Lvm6.Node.BitsS

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QTyped Lvm.QSig Lvm.SigBits

/-! ## A chunk's rows -/

section Rows

variable (lay : Typed.Lay) (z : ℕ → FK) (j : ℕ)

theorem lsum_succ (g : ℕ → FK) (n : ℕ) : lsum g (n + 1) = lsum g n + g n := rfl

/-- A sum over `range n` of embedded words is the embedded `lsum`. -/
theorem sum_range_ofK (g : ℕ → FK) : ∀ n, ((List.range n).map fun i ↦ FE.ofK (g i)).sum = FE.ofK (lsum g n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_ofK g n, lsum_succ, Build.ofK_add]
    simp

/-- Terms dropped by a filter that vanish do not change the sum. -/
theorem sum_filter_eq {α β : Type} [AddCommMonoid β] (l : List α) (p : α → Bool) (g : α → β)
    (h : ∀ a ∈ l, p a = false → g a = 0) : ((l.filter p).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, ih']
    · simp only [Bool.not_eq_true] at hp
      simp [List.filter_cons, hp, ih', h a List.mem_cons_self hp]

/-- A booleanity row holds: its word is a bit's square-sum. -/
theorem arow_bool {op : AOp} (h : ARowHolds lay z j ⟨[(0, op, 1), (1, op, 1), (2, op, 1)]⟩) :
    aopVal lay z j op * aopVal lay z j op + aopVal lay z j op = 0 := by
  simpa [ARowHolds, aRowMat] using h

/-- A row of `D` entries only holds: its entries sum to `0`. -/
theorem arow_D {ops : List (ℕ × AOp × FE)} (hD : ∀ e ∈ ops, e.1 = 2) (h : ARowHolds lay z j ⟨ops⟩) :
    (ops.map fun e ↦ e.2.2 * aopVal lay z j e.2.1).sum = 0 := by
  have h0 : ∀ o, o ≠ 2 → ops.filter (fun e ↦ e.1 == o) = [] := by
    intro o ho
    rw [List.filter_eq_nil_iff]
    intro e he; simp [hD e he, Ne.symm ho]
  have h2 : ops.filter (fun e ↦ e.1 == 2) = ops := by
    rw [List.filter_eq_self]; intro e he; simp [hD e he]
  simpa [ARowHolds, aRowMat, h0 0 (by decide), h0 1 (by decide), h0 3 (by decide), h2] using h

end Rows

/-- **A chunk's rows give its real rows' outputs** (`row_sound`): where every row of the chunk at `x₀` holds at
iteration `j` and its cell operands read the cell functions at `x₀ + j`, row `x₀ + j` has a word `w` (its cell's
value when `rd`) whose output cells hold `o.word w`. -/
theorem chunk_sound (lay : Typed.Lay) (z : ℕ → FK) (S : BSpec) (bw x₀ l j : ℕ)
    (hrows : ∀ r ∈ S.chunkRows bw x₀ l, ARowHolds lay z j r)
    (hwc : S.rd = true → (cellAddr S.wc x₀ l).at [j] = S.wc (x₀ + j))
    (hoc : ∀ i < S.outs.length, (cellAddr (S.oc i) x₀ l).at [j] = S.oc i (x₀ + j)) :
    ∃ w : FK, (S.rd = true → (memOf lay z).k (S.wc (x₀ + j)) = w) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i (x₀ + j)) = ⟨(S.out i).word w.val⟩ := by
  set β : ℕ → FK := fun y ↦ z (bw + 64 * x₀ + y + 64 * j) with hβ
  have hval : ∀ y, aopVal lay z j (bitOp bw x₀ y) = FE.ofK (β y) := fun y ↦ rfl
  -- booleanity
  have hbool : ∀ y < 64, β y * β y + β y = 0 := by
    intro y hy
    have h := arow_bool lay z j (hrows _ (by
      simp only [BSpec.chunkRows, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨y, hy, rfl⟩)))
    rw [hval, ← Build.ofK_mul, ← Build.ofK_add] at h
    exact Build.ofK_inj (h.trans Build.ofK_zero.symm)
  -- the word
  set w : FK := if S.rd then (memOf lay z).k (S.wc (x₀ + j)) else lsum (fun y ↦ wt y * β y) 64 with hw
  have hsum : ∀ (g : ℕ → FK), (((List.range 64).map fun y ↦ (2, bitOp bw x₀ y, FE.ofK (g y))).map
      fun e ↦ e.2.2 * aopVal lay z j e.2.1).sum = FE.ofK (lsum (fun y ↦ g y * β y) 64) := by
    intro g
    rw [List.map_map, ← sum_range_ofK]
    congr 1
    refine List.map_congr_left fun y _ ↦ ?_
    simp only [Function.comp_apply, hval, Build.ofK_mul]
  have hcon : Row.Constraints ⟨w, β⟩ := by
    refine ⟨hbool, ?_⟩
    show w + lsum (fun y ↦ wt y * β y) 64 = 0
    by_cases hrd : S.rd = true
    · have hmem : (⟨(2, .cell (cellAddr S.wc x₀ l), 1) ::
          (List.range 64).map fun y ↦ (2, bitOp bw x₀ y, FE.ofK (wt y))⟩ : ARow) ∈ S.chunkRows bw x₀ l := by
        simp [BSpec.chunkRows, hrd]
      have h := arow_D lay z j (by
        intro e he
        simp only [List.mem_cons, List.mem_map, List.mem_range] at he
        rcases he with rfl | ⟨y, -, rfl⟩ <;> rfl) (hrows _ hmem)
      rw [List.map_cons, List.sum_cons, hsum] at h
      have hty : (cellAddr S.wc x₀ l).ty = .K := by unfold cellAddr; split <;> rfl
      simp only [aopVal, hty, hwc hrd, Mem.rd, one_mul] at h
      rw [← Build.ofK_add] at h
      have h' := Build.ofK_inj (h.trans Build.ofK_zero.symm)
      rw [hw, if_pos hrd]; exact h'
    · simp only [Bool.not_eq_true] at hrd
      rw [hw, hrd]; exact CharTwo.add_self_eq_zero _
  obtain ⟨-, hout⟩ := row_sound hcon
  refine ⟨w, fun hrd ↦ by rw [hw, if_pos hrd], fun i hi hv ↦ ?_⟩
  have hmem : (⟨(2, .cell (cellAddr (S.oc i) x₀ l), 1) ::
      ((List.range 64).filter fun y ↦ (S.out i).coef y != 0).map fun y ↦ (2, bitOp bw x₀ y, FE.ofK ((S.out i).coef y))⟩ :
      ARow) ∈ S.chunkRows bw x₀ l := by
    simp only [BSpec.chunkRows, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨i, hi, rfl⟩
  have h := arow_D lay z j (by
    intro e he
    simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_range] at he
    rcases he with rfl | ⟨y, -, rfl⟩ <;> rfl) (hrows _ hmem)
  rw [List.map_cons, List.sum_cons, List.map_map] at h
  have hf : (((List.range 64).filter fun y ↦ (S.out i).coef y != 0).map
      ((fun e : ℕ × AOp × FE ↦ e.2.2 * aopVal lay z j e.2.1) ∘ fun y ↦ (2, bitOp bw x₀ y, FE.ofK ((S.out i).coef y)))).sum =
      FE.ofK (lsum (fun y ↦ (S.out i).coef y * β y) 64) := by
    rw [sum_filter_eq _ _ _ (fun y _ hy ↦ by
      simp only [bne_eq_false_iff_eq] at hy
      simp [Function.comp_apply, hy, Build.ofK_zero])]
    rw [← sum_range_ofK]
    congr 1
    refine List.map_congr_left fun y _ ↦ ?_
    simp only [Function.comp_apply, hval, Build.ofK_mul]
  rw [hf] at h
  have hty : (cellAddr (S.oc i) x₀ l).ty = .K := by unfold cellAddr; split <;> rfl
  simp only [aopVal, hty, hoc i hi, Mem.rd, one_mul] at h
  rw [← Build.ofK_add] at h
  have h' := FK.eq_neg_of_add (Build.ofK_inj (h.trans Build.ofK_zero.symm))
  rw [h']
  exact hout _ hv

/-- **Q_sig's `BITS` outputs from the classes' outputs** (roll 7's `sigBitsOk`, its case analysis, on any memory). -/
theorem sigBits_of_outs (v : ℕ → FK) (I : SigIn) (o : SigOut) (bpl : Nat → Nat → Bool × Nat) (Ss : List BSpec)
    (hT : ∀ B ∈ sigSpecs I o bpl, B ∈ Ss) (hln : 1 ≤ I.ln ∧ I.ln ≤ 62)
    (hws : ∀ B ∈ Ss, ∀ y < B.n, ∃ w : FK, (B.rd = true → v (B.wc y) = w) ∧
      ∀ j < B.outs.length, (B.out j).Valid → v (B.oc j y) = ⟨(B.out j).word w.val⟩) :
    SigBits I o v := by
  have o1 : ∀ (B : BSpec), B ∈ Ss → B.rd = true → ∀ (y j : ℕ), y < B.n → j < B.outs.length →
      ∀ {A Bc : ℕ} {b : BOut}, B.wc y = A → B.oc j y = Bc → B.out j = b → b.Valid → Out1 v A b Bc := by
    intro B hB hrd y j hy hj A Bc b hA hBc hb hv
    obtain ⟨w, h1, h2⟩ := hws B hB y hy
    have := h2 j hj (hb ▸ hv)
    unfold Out1
    rw [← hA, ← hBc, this, h1 hrd, hb]
  have tI := hT (sIdx I (bpl 0)) (by simp [sigSpecs])
  have tM := hT (sMd I (bpl 1)) (by simp [sigSpecs])
  have tC := hT (sCs I (bpl 2)) (by simp [sigSpecs])
  have t24 := hT (s24 I o (bpl 3)) (by simp [sigSpecs])
  have t8 := hT (s8 I o (bpl 4)) (by simp [sigSpecs])
  have tN := hT (sN I (bpl 5)) (by simp [sigSpecs])
  have x0 : ∀ {S : BSpec}, S.n = 1 → 0 < S.n := fun h => by (clear * - h; omega)
  refine ⟨?_, fun z hz => ?_, ?_, fun r hr => ?_, ?_, fun i hi s hs l hl => ⟨?_, ?_⟩,
    fun i hi l hl => ⟨?_, ?_⟩, fun t ht u hu l hl => ⟨?_, ?_⟩, fun l hl => ⟨?_, ?_⟩, ?_, ?_,
    fun z hz => ?_, ?_, ?_, fun l hl => ⟨?_, ?_⟩, fun l hl => ⟨?_, ?_⟩⟩
  -- idx: `shl 8`, bits, `shr 16`
  · exact o1 _ tI rfl 0 0 (x0 rfl) (by simp [sIdx]) rfl (by simp [sIdx]) rfl
      (by simp [BOut.Valid])
  · exact o1 _ tI rfl 0 (1 + z) (x0 rfl) (by simp [sIdx] <;> (clear * - hz; omega)) rfl
      (by simp [sIdx] <;> (clear * -; omega)) (getD_idx hz) (show z < 64 by (clear * - hz; omega))
  · exact o1 _ tI rfl 0 17 (x0 rfl) (by simp [sIdx]) rfl (by simp [sIdx]) rfl
      (by simp [BOut.Valid])
  -- md: 256 bits
  · exact o1 _ tM rfl (r / 64) (r % 64) (by simp [sMd] <;> (clear * - hr; omega)) (by simp [sMd] <;> (clear * -; omega))
      rfl (by simp only [sMd] <;> (clear * -; omega))
      (getD_bit (Nat.mod_lt _ (by norm_num))) (Nat.mod_lt _ (by norm_num))
  -- cs: ten bits of a free word
  · obtain ⟨w, -, h2⟩ := hws _ tC 0 (by simp [sCs])
    refine ⟨w.val, fun k hk => ?_⟩
    have hb : (sCs I (bpl 2)).out k = .bit k := getD_bit hk
    have := h2 k (by simp [sCs, hk]) (by rw [hb]; show k < 64; (clear * - hk; omega))
    rw [hb] at this
    exact this
  -- step inputs: `shl 24`, `shr 40`
  · exact o1 _ t24 rfl (4 * (3 * i + s) + l) 0 (by simp only [s24] <;> (clear * - hi hs hl; omega)) (by simp [s24])
      (by simp only [s24]; rw [show (4 * (3 * i + s) + l) / 12 = i by (clear * - hs hl; omega),
        show (4 * (3 * i + s) + l) / 4 % 3 = s by (clear * - hs hl; omega), show (4 * (3 * i + s) + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s24] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  · exact o1 _ t24 rfl (4 * (3 * i + s) + l) 1 (by simp only [s24] <;> (clear * - hi hs hl; omega)) (by simp [s24])
      (by simp only [s24]; rw [show (4 * (3 * i + s) + l) / 12 = i by (clear * - hs hl; omega),
        show (4 * (3 * i + s) + l) / 4 % 3 = s by (clear * - hs hl; omega), show (4 * (3 * i + s) + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s24] <;> omega) rfl (by simp [BOut.Valid])
  -- chain ends
  · exact o1 _ t8 rfl (4 * i + l) 0 (by simp only [s8] <;> (clear * - hi hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega)), show (4 * i + l) / 4 = i by (clear * - hl; omega),
        show (4 * i + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega))] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (4 * i + l) 1 (by simp only [s8] <;> (clear * - hi hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega)), show (4 * i + l) / 4 = i by (clear * - hl; omega),
        show (4 * i + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega))] <;> omega) rfl (by simp [BOut.Valid])
  -- path node halves
  · exact o1 _ t8 rfl (532 + (8 * t + 4 * u + l)) 0 (by simp only [s8] <;> (clear * - ht hu hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega)), Nat.add_sub_cancel_left,
        show (8 * t + 4 * u + l) / 4 % 2 = u by (clear * - hu hl; omega), show (8 * t + 4 * u + l) % 4 = l by (clear * - hl; omega),
        show (8 * t + 4 * u + l) / 8 = t by (clear * - hu hl; omega)])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega))] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (532 + (8 * t + 4 * u + l)) 1 (by simp only [s8] <;> (clear * - ht hu hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega)), Nat.add_sub_cancel_left,
        show (8 * t + 4 * u + l) / 4 % 2 = u by (clear * - hu hl; omega), show (8 * t + 4 * u + l) % 4 = l by (clear * - hl; omega),
        show (8 * t + 4 * u + l) / 8 = t by (clear * - hu hl; omega)])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega))] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  -- h'
  · exact o1 _ t8 rfl (660 + l) 0 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (660 + l) 1 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  -- n': `shl 8`, `shr 56`, bits, top, low
  · exact o1 _ tN rfl 0 0 (x0 rfl) (by simp [sN]) rfl (by simp [sN]) rfl
      (by simp [BOut.Valid])
  · exact o1 _ tN rfl 0 1 (x0 rfl) (by simp [sN]) rfl (by simp [sN]) rfl
      (by simp [BOut.Valid])
  · exact o1 _ tN rfl 0 (2 + z) (x0 rfl) (by simp [sN] <;> (clear * - hz; omega)) rfl
      (by simp [sN] <;> (clear * -; omega)) (getD_n hz) (show z < 64 by (clear * - hln hz; omega))
  · exact o1 _ tN rfl 0 (I.ln + 3) (x0 rfl) (by simp [sN]) rfl
      (by simp only [sN] <;> (clear * -; omega)) getD_n_top (by simp only [BOut.Valid]; (clear * - hln; omega))
  · exact o1 _ tN rfl 0 (I.ln + 4) (x0 rfl) (by simp [sN]) rfl
      (by simp only [sN] <;> (clear * -; omega)) getD_n_low (by simp only [BOut.Valid]; (clear * - hln; omega))
  -- c_L'
  · exact o1 _ t8 rfl (664 + l) 0 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (664 + l) 1 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  -- leafStmt lanes
  · exact o1 _ t8 rfl (668 + l) 0 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (668 + l) 1 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])

/-! ## The deployed rows -/

open Lvm6.Node.Dep
open Lvm6.Q (qsig6 opensP17 ansLane6)

theorem cellAddr00 (f : ℕ → ℕ) : (cellAddr f 0 0).at [0] = f 0 := by
  simp [cellAddr, affOn, Addr.at, Loop.dot]

/-- **A row's two blocks whose rows hold** give the class row's word and outputs. -/
theorem rowBlk6_sound (lay : Typed.Lay) (z : ℕ → FK) (S : BSpec) (w x : ℕ)
    (hb : ∀ r ∈ (boolBlk6 S w x).rows, ARowHolds lay z 0 r) (ho : ∀ r ∈ (outBlk6 S w x).rows, ARowHolds lay z 0 r) :
    ∃ wv : FK, (S.rd = true → (memOf lay z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  have hrows : ∀ r ∈ rowRows6 S w x, ARowHolds lay z 0 r := by
    intro r hr
    rw [← List.take_append_drop 64 (rowRows6 S w x), List.mem_append] at hr
    rcases hr with hr | hr
    · exact hb r hr
    · exact ho r hr
  exact chunk_sound lay z _ w 0 0 0 hrows (fun _ ↦ cellAddr00 _) (fun _ _ ↦ cellAddr00 _)

end Lvm6.Node.BitsS

end ScopeLvm6NodeBitsSound

section ScopeLvm6NodeMaps
-- New for lvm6 (WP NODE3, STARTUP ST-2, coordinator's decision 1). The deployed word maps are region-affine by
-- construction (`regW6`, MBT): `regW6_affine` on pairwise disjoint regions, the instance shape `MapsReg`, and CC's
-- region claims (`RegAff com`) checked per region (`ccRegsRB`), the `KS` regions word by word (29 small regions).

/-!
# Region-affine word maps (WP NODE3, STARTUP ST-2)

* **`regW6_affine`**: on pairwise disjoint regions (`yDisjB`), `regW6 P lay s` maps word `r.base + i` of a region
  `r` of source `s` to `P.tgt r + i`.
* **`MapsReg Ti`**: `Ti`'s `com`, `S_flat` and `σ′` maps are `regW6 (mbPar6 Ti.lay) Ti.lay` (true by `rfl` for MBT's
  `tiOfL`).
* **`ccRegsRB`/`ccRegsRB_sound`**: `ccRegsB`'s facts, the `com` regions per region (alignment only), the `KS`
  regions as before.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm.Typed
open Lvm6.Ty (TInst6)

/-- **`regW6` is affine on each region** of its source. -/
theorem regW6_affine (tgt : YReg → ℕ) {lay : Lay} (hd : yDisjB lay.yregs = true) {r : YReg} (hr : r ∈ lay.yregs)
    {s : YSrc} (hs : r.src = s) {i : ℕ} (hi : i < 2 ^ r.log) : regW6 tgt lay s (r.base + i) = tgt r + i := by
  have hp : (fun r' : YReg ↦ r'.src == s && decide (r'.base ≤ r.base + i ∧ r.base + i < r'.base + 2 ^ r'.log)) r
      = true := by simp [hs, hi]
  obtain ⟨r', hr'⟩ : ∃ r', lay.yregs.find? (fun r' : YReg ↦ r'.src == s &&
      decide (r'.base ≤ r.base + i ∧ r.base + i < r'.base + 2 ^ r'.log)) = some r' := by
    cases h : lay.yregs.find? (fun r' : YReg ↦ r'.src == s &&
        decide (r'.base ≤ r.base + i ∧ r.base + i < r'.base + 2 ^ r'.log)) with
    | none => exact absurd (List.find?_eq_none.mp h r hr) (by simp [hs, hi])
    | some r' => exact ⟨r', rfl⟩
  have hm' := List.mem_of_find?_eq_some hr'
  have hp' := List.find?_some hr'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
  have he : r' = r := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hd r' hm') r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with e | e
    · exact e
    · exact (yDisj_not e (y := r.base + i) (by simp [yMem]; omega) (by simp [yMem]; omega)).elim
  unfold regW6
  rw [hr', he]
  simp

end Lvm6.Node.Dep

end ScopeLvm6NodeMaps

section ScopeLvm6XBDesc
-- Shape B (`A3b`, `M = 21` / `M_32 = 22`): the shape-B descent program and its structural obligations.
-- Three levels of fold `[6, 4, 4]` (`ht = [26, 26, 25]`, `κ = [16, 12, 8]`, `occ = [32, 32, 32]`),
-- `5 + 3 + 2` group split (`L0: [2×8, 1×16, 1×32, 1×64, 1×100]`, `L1: [2×8, 1×16, 1×32]`, `L2: [2×8, 2×32]`),
-- level-0 map copying lanes `46..49` (`STREAM_A` and `STREAM_B`) to `colB6 + m * 2^16`.

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X

/-! ## Level 0's numbers at Shape B (`A3b`) -/

/-- Level `i`'s fold rounds at Shape B: `6, 4, 4`. -/
def rndB : ℕ → ℕ
  | 0 => 6
  | 1 => 4
  | _ => 4

/-- Level `i`'s degree `2^κ − 1 + rndB i` at Shape B. -/
def dB (i : ℕ) : ℕ := 2 ^ XGB.kapD i - 1 + rndB i

/-- Half-slot stride `2^15` (one level-0 lane at `M_32 = 21, c = 6`). -/
def laneStrideB : ℕ := 32768

/-- **`finIRB off src k`**: copy `k` lanes `off .. off + k - 1` of `2^16` words from `src m` to `colB6 + m·2^16`. -/
def finIRB (off : ℕ) (src : ℕ → ℕ) : ℕ → XIR
  | 0 => .blk []
  | k + 1 => .seq (finIRB off src k) (mcpIR laneStrideB (src (off + k)) 1 (colB6 + (off + k) * laneStrideB))

/-- **The level-0 map at Shape B (`T0-3L-S6D4-Mid`)**: copies ONLY the 4 `STREAM` lanes `58..61` of `2^15` words from level 0's
real column `2 * m` into `colB6 + m * 2^15` (100% disjoint from `tB6 = 70,057,984`). -/
def finXB : XIR := finIRB 58 (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 4

end Lvm6.XB

end ScopeLvm6XBDesc

section ScopeLvm6LeafQ
-- Deployed Pure-Leaf_16 circuit (`famLeaf16`, `progLeaf16`):
-- `treeG6 18` + canonical row-major `linkProgramCanon` (`.tag228` `projectField`, `lv = [2, 2]` inline MUX)
-- + single-walk `qsigLeaf` (`sigI` `K_1` only, `magicLeafK`, `b = 0`, `n = 2^17`)
-- + 1-ring-switch 2-level WHIR `ccGoLeaf` (`M = 21`, `ht = [21, 19]`, `fold = [6, 6]`, `tail = 9`, `finalLen = 518`).

set_option autoImplicit false

namespace Lvm6.Leaf.Dep

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Lvm.QSig Lvm.Bits Lvm.BitsTab
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.Node Lvm6.Node.Dep

/-! ## Single-ring-switch generator for Pure-Leaf_16 (`D 16` + `λ₀`) -/

/-- Ring phase cells for 1 ring switch: `ft` (0..7), `gt` (8..15), `lam` (16), batched value `val`. -/
structure RingLeafC where
  ft : List C2
  gt : List C2
  lam : C2
  val : C2

def ringLeafCells (a : ℕ) (val : C2) : RingLeafC :=
  ⟨(List.range 8).map (ansAt a), (List.range 8).map fun j ↦ ansAt a (8 + j), ansAt a 16, val⟩

/-- Place the single tree ring claim right after claim 0 (`z₀`). -/
def placeLeafC {α : Type} (rt : α) (st : List α) : List α :=
  st.take 1 ++ rt :: st.drop 1

/-- 1-ring-switch phase generator (`ringPartLeaf = [.B, .G 12, .D 16]`). -/
def ringPhaseLeafGen (_g : ℕ) (svT vs : List C2) (a : ℕ) (_gate : Cell) : BM RingLeafC :=
  let c := ringLeafCells (a + 9) default
  g2Zero c.lam >>= fun z ↦ g2Const (FE2.ofK FK.x) c.lam >>= fun x ↦ tgtG z x svT c.ft c.gt >>= fun tT ↦
    Lvm6.QC.hornerG z c.lam (placeLeafC tT vs) >>= fun v ↦ pure (ringLeafCells (a + 9) v)

/-! ## Pure-Leaf_16 CC inputs & generator (`21` stack variables, 14 claims, 2 WHIR levels) -/

/-- Compute `z`, `one`, and tree claim values `D⁰_m + eq(ρ, 0)·δ_m` from `treeG6`'s output. -/
def ccPreL (t : TreeOutC) : BM (C2 × C2 × List C2) :=
  g2Zero t.u >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqAtG z one t.ρ 0 >>= fun e ↦
    mapB (fun m ↦ g2Mul e ⟨t.δ.getD m z.re, z.re⟩ (t.dd.getD m z)) (List.range 4) >>= fun tv ↦
      pure (z, one, tv)

end Lvm6.Leaf.Dep

end ScopeLvm6LeafQ

section ScopeLvm6XBFront
-- Shape B (`M = 22`, `081-43L-23`, `26x25x23-TIGHT-b224`): the shape-B branch's chain schedule, cap offsets,
-- and row geometry (`msgsB`, `nChB = 365`, `chainOKB`, `occB = [43, 32, 32]`, `zpB = [21, 0, 0]`,
-- `capWB = [194, 1241, 4382]`, `htB = [26, 25, 23]`, `wBB`, `bXB`, `pLB = 8797`, `frontDB`, `rowsB_layout`).

/-!
# The 3-level front metadata at Shape B (`25x24x24-TIGHT-b228`)

* `msgsB`, `nChB = 372`, `tabB`, **`chainOKB`**.
* `occB` (`43, 32, 32`), `zpB` (`21, 0, 0`), **`capWB`** `= 194, 1241, 4382`, `htB = 26, 25, 23`, `lvB = 0`,
  `pLB = posL pzB = 8,797`, rows at `XGB.wB6`, log index at `bXB = 6,710,886,400`.
* **`frontDB`** (kernel), `occB_le`, `rowsB_layout`, `sizeIR_descX6D`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.FD
open Lvm6.X

/-! ## The chain at Shape B (`CONV-CROWN-24`) -/

/-- **The chain's messages at Shape B**: the seed (`HDR`), then `sched6B P17B`'s draws. -/
def msgsB : List (ℕ × ℕ) := seedMsg6 P17B :: msgsAux (levsB P17B) (sched6B P17B) (hdrLen P17B) 0

/-- The message of chain position `p ≥ 1`. -/
def msgB (p : ℕ) : ℕ × ℕ := msgsB.getD (p - 1) (0, 0)

/-- The scan's targets: `q₀` and one per message (`372`). -/
def nChB : ℕ := msgsB.length + 1

/-- A message is lane-aligned, inside a `pzB`-byte proof and its query within `queryCap`. -/
def msgOkB (m : ℕ × ℕ) : Bool := m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ pzB && 32 + m.2 ≤ queryCap

/-- **The chain's static facts at Shape B (`T0-3L-S6D4-Mid`).** -/
theorem chainOKB : msgsB.all msgOkB = true ∧ nChB = 324 ∧ pzB < 2 ^ 32 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold msgsB msgOkB; decide +kernel
  · unfold nChB msgsB; decide +kernel

/-! ## The 3-level geometry at Shape B (`A3b`, `[26, 26, 25]`) -/

/-- Level `i`'s occupied words (`32` `u64` words at level 0 = `64` packed `u32` lanes; `32` at levels 1–2). -/
def occB : ℕ → ℕ
  | 0 => 32
  | 1 => 32
  | _ => 32

/-- Level `i`'s zero words before the occupied ones (`0` at all levels). -/
def zpB : ℕ → ℕ
  | _ => 0

/-- Level `i`'s cap: tape word `5 + off/8`. -/
def capWB : ℕ → ℕ
  | 0 => 110
  | 1 => 987
  | _ => 4650

/-- Level `i`'s tree height (`25, 24, 24`). -/
def htB : ℕ → ℕ
  | 0 => 25
  | 1 => 24
  | _ => 24

/-- Level `i`'s cap level (`0, 0, 0`). -/
def lvB : ℕ → ℕ
  | _ => 0

/-- Level `i`'s rows (identical to `XGB.wB6`). -/
def wBB : ℕ → ℕ
  | 0 => 134217728
  | 1 => 2281701376
  | _ => 4429185024

/-- The log index base (`5,600,000,000 ≥ wBB 2 + 32 * 2^25 = 5,502,926,848`). -/
def bXB : ℕ := 5600000000

/-- The openings of level `i`. -/
def tPB (i : ℕ) : ℕ := ((levsB P17B).getD i default).t

/-- **The walk at Shape B (`CONV-CROWN-24`)** (kernel): the chain's messages, contiguity, the 3 caps at `capWB`, their levels. -/
theorem frontDB :
    msgsB.drop 1 = msgsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B))
      (hdrLen P17B) 0 (opsOf (levsB P17B) (sched6B P17B)) ∧
    contigOp (V.capOfL (levsB P17B)) [] (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B)) = true ∧
    capsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B)) (hdrLen P17B)
      (opsOf (levsB P17B) (sched6B P17B)) = (List.range 3).map (fun i => (htB i, zpB i + occB i, 8 * (capWB i - 5))) ∧
    (List.range 3).all (fun i => V.capOfL (levsB P17B) (htB i) (zpB i + occB i) == lvB i &&
      V.occL (levsB P17B) (htB i) (zpB i + occB i) == occB i && 5 ≤ capWB i) = true := by
  unfold msgsB
  decide +kernel

end Lvm6.XB

end ScopeLvm6XBFront

end BroadPackedBundle0250
