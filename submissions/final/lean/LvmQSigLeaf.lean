import PackedBundle0134
import LvmQSigSound
import LvmKeccakCallerTape
import PackedBundle0124Part1
import PackedBundle0010

section BroadPackedBundle0151Part2
section ScopeLvmSigBits
-- new for lvm (WP-12b): `Q_sig`'s `BITS` rows (WP-12's `SigBits`) as six `BITS` tables of the lvm
-- M3 instance, and `SigBitsOk`: the `SigBits` hypothesis of `qsig_sound` from the bus (WP-9b).
-- Searched for reuse: none of FR/leanerVM/leanVM has a bus-read bit table (see `LvmBitsTab`).

-- (GOLF2: 6 declarations that `certified` does not use moved verbatim to `LvmQAsmHar47Off`, outside its import closure.)

/-!
# `SigBitsOk`: `Q_sig`'s `BITS` outputs from the tables

**The tables** (`sigSpecs I o bpl`, one `BSpec` per output class; `bpl k` places class `k`'s
committed columns):

| k | class | rows (`2^τ`) | word cell of row `x` | outputs, cells |
|---|---|---|---|---|
| 0 | `idx` | 1 (1) | `σ'.idx` = `I.sg` | `shl 8`, `bit 0..15`, `shr 16` at `I.bi + j` |
| 1 | `md` | 4 (4) | `I.md + x` | `bit 0..63` at `I.bd + 64x + j` |
| 2 | `cs` | 1 (1) | none (free word) | `bit 0..9` at `I.bc + j` |
| 3 | step inputs | 1,596 (2^11) | `xin I o i s l`, `x = 4(3i+s)+l` | `shl 24`, `shr 40` at `I.bx + 2x + j` |
| 4 | byte shifts | 672 (2^10) | chain ends 532, path halves 128, `h'`, `c_L'`, `leafStmt` 4 each | `shl 8`, `shr 56` at `I.be`/`I.bp`/`I.bh`/`I.bcl`/`I.bls` `+ 2x' + j` |
| 5 | `n'` | 1 (1) | `I.hd + 13` | `shl 8`, `shr 56`, `bit 0..I.ln`, `shr (I.ln+1)`, `shl (64-I.ln)` at `I.bn + j` |

2,275 real rows, 3,079 table rows; Q_link's position fields (A20, `BOut.fld`) are further `BSpec`s
of QL's.

**`SigBitsOk`** (the hypothesis `NodeSound` hands to `qsig_sound`): `SigBits I o` holds for the
interpreter's `K` memory on the inputs read off the stack. **`sigBitsOk`** proves it from WP-9b's
`AuxHyps` (`loopir_sound`'s hypotheses), the six tables being auxiliary tables of the instance
(`SigTabsIn`), and their cells lying below `Q.cells .K` (`SigCellsLt`).
-/

set_option autoImplicit false

namespace Lvm.SigBits

open LeanVM.Parameters LeanVM.Protocol Lvm Lvm.Bits Lvm.BitsTab Lvm.M3 Lvm.Loop Lvm.QSig

/-! ## The six classes -/

section Specs

variable (I : SigIn) (o : SigOut) (pl : Nat → Bool × Nat)

/-- `σ'.idx`: its low byte shift, its 16 bits, its high part. -/
def sIdx : BSpec :=
  ⟨0, 1, .shl 8 :: ((List.range 16).map .bit ++ [.shr 16]), true, fun _ => I.sg,
    fun j _ => I.bi + j, pl, 18, by intros; omega⟩

/-- The message digest's 256 bits. -/
def sMd : BSpec :=
  ⟨2, 4, (List.range 64).map .bit, true, fun x => I.md + x, fun j x => I.bd + 64 * x + j, pl, 64,
    by intros; omega⟩

/-- The checksum's ten bits, of a free word. -/
def sCs : BSpec :=
  ⟨0, 1, (List.range 10).map .bit, false, fun _ => 0, fun j _ => I.bc + j, pl, 10, by intros; omega⟩

/-- The chain step inputs (11-byte prefix): `shl 24`, `shr 40`. -/
def s24 : BSpec :=
  ⟨11, 1596, [.shl 24, .shr 40], true, fun x => xin I o (x / 12) (x / 4 % 3) (x % 4),
    fun j x => I.bx + 2 * x + j, pl, 2, by intros; omega⟩

/-- The one-byte shifts: chain ends, path halves, `h'`, `c_L'`, `leafStmt` lanes. -/
def s8 : BSpec :=
  ⟨10, 672, [.shl 8, .shr 56], true,
    fun x => if x < 532 then endc o (x / 4) (x % 4)
      else if x < 660 then (o.pa.cell (4 + 4 * ((x - 532) / 4 % 2) + (x - 532) % 4) ((x - 532) / 8)).n
      else if x < 664 then I.hd + 14 + (x - 660)
      else if x < 668 then I.hd + 5 + (x - 664) else I.yls + (x - 668),
    fun j x => if x < 532 then I.be + 2 * x + j
      else if x < 660 then I.bp + 2 * (x - 532) + j
      else if x < 664 then I.bh + 2 * (x - 660) + j
      else if x < 668 then I.bcl + 2 * (x - 664) + j else I.bls + 2 * (x - 668) + j, pl, 2,
    by intros; split_ifs <;> omega⟩

/-- `n'`: its byte shifts, its low `I.ln + 1` bits, its range parts. -/
def sN : BSpec :=
  ⟨0, 1, .shl 8 :: .shr 56 :: ((List.range (I.ln + 1)).map .bit ++ [.shr (I.ln + 1), .shl (64 - I.ln)]),
    true, fun _ => I.hd + 13, fun j _ => I.bn + j, pl, I.ln + 5, by intros; omega⟩

/-- **`Q_sig`'s `BITS` tables**, class `k` placed by `bpl k`. -/
def sigSpecs (bpl : Nat → Nat → Bool × Nat) : List BSpec :=
  [sIdx I (bpl 0), sMd I (bpl 1), sCs I (bpl 2), s24 I o (bpl 3), s8 I o (bpl 4), sN I (bpl 5)]

end Specs

/-! ## `SigBitsOk` -/

section Ok

variable (Q : Program) (pl : ℕ → Var → Bool × ℕ) (groups : List Grp) (arrs : List InArr)
  (aux : List Tab) (L : Lay) (hτ : ∀ t ∈ lvmTabs Q pl groups arrs aux, t.τ ≤ L.μ)

theorem getD_idx {z : Nat} (hz : z < 16) :
    (BOut.shl 8 :: ((List.range 16).map BOut.bit ++ [BOut.shr 16])).getD (1 + z) (.bit 0) = .bit z := by
  rw [show 1 + z = z + 1 by (clear * - z; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; (clear * - hz; omega) : z < ((List.range 16).map BOut.bit).length), hz]

theorem getD_n {ln z : Nat} (hz : z ≤ ln) :
    (BOut.shl 8 :: BOut.shr 56 :: ((List.range (ln + 1)).map BOut.bit ++
      [BOut.shr (ln + 1), BOut.shl (64 - ln)])).getD (2 + z) (.bit 0) = .bit z := by
  rw [show 2 + z = z + 1 + 1 by (clear * - z ln; omega)]
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; (clear * - hz; omega) : z < ((List.range (ln + 1)).map BOut.bit).length),
    show z < ln + 1 by (clear * - z ln hz; omega)]

theorem getD_n_top {ln : Nat} :
    (BOut.shl 8 :: BOut.shr 56 :: ((List.range (ln + 1)).map BOut.bit ++
      [BOut.shr (ln + 1), BOut.shl (64 - ln)])).getD (ln + 3) (.bit 0) = .shr (ln + 1) := by
  rw [show ln + 3 = (ln + 1) + 1 + 1 by (clear * - ln; omega)]
  simp [List.getD_eq_getElem?_getD]

theorem getD_n_low {ln : Nat} :
    (BOut.shl 8 :: BOut.shr 56 :: ((List.range (ln + 1)).map BOut.bit ++
      [BOut.shr (ln + 1), BOut.shl (64 - ln)])).getD (ln + 4) (.bit 0) = .shl (64 - ln) := by
  rw [show ln + 4 = ((ln + 1) + 1) + 1 + 1 by (clear * - ln; omega)]
  simp [List.getD_eq_getElem?_getD]

theorem getD_bit {n z : Nat} (hz : z < n) : ((List.range n).map BOut.bit).getD z (.bit 0) = .bit z := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz]; rfl

end Ok

-- (lvm2 GOLF: the non-vacuity checks `honest_sig` and `honest_check` moved to `LvmSigBitsH`, outside `Solution`'s
-- import closure: nothing uses them, and `honest_check`'s decision cost ≈ 7 s of the certificate's build.)

end Lvm.SigBits

end ScopeLvmSigBits

section ScopeLvmTypedSpecP
-- New for lvm2 (roll 8 = B1, wave L, L-B): the generic pieces of `typedSpecR` (LvmTypedSpec): equality-mode
-- `sumcheck` rounds over doomed candidates (`eqSumcheckSpec`, after WP-2's `sumcheckSpec`/`packSpec` of
-- `LvmKeccakRounds`), the cube-sum families of the zerocheck, the wiring and the relayout, the quadratic escape of
-- `γ`, and the matrices' sums over their entries.

-- (GOLF2: 9 declarations that `certified` does not use moved verbatim to `LvmMPMidTOff`, outside its import closure.)

/-!
# The typed phases' generic specifications

* `roundError_eq`: `roundError L₀ d = L₀ · errE d` (the two forms of a round's escape).
* **`eqSumcheckSpec`**: `sumcheck claim count (r.map some)` (equality mode, the zerocheck's `gkrStep` form) from
  doom of `claim = F q acc` to doom of `final = F q (acc ++ point)` for an `EqFamily` at `r`; each challenge
  escapes at `L₀ · d/|E|` (WP-2's `sumcheckSpec` for the plain rounds, `packSpec` for the scaled ones).
* `tCubeSum n g acc = Σ_u g (acc ++ bits u)` (a plain family when `g` has degree `d` in each coordinate) and
  `eqCubeSum r n g acc = Σ_u eq(r_{≥|acc|}, u) · g (acc ++ bits u)` (an equality family at `r`).
* `quadT_escape`: `a + γ b + γ² c` against a different triple's agrees at `2/|E|` of the `γ`.
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Polynomial Finset
open scoped ENNReal NNReal

section Eq

variable {β : Type} {C : List Ev → Set β} {εmax T : ℝ≥0∞}

variable [Finite β] {L₀ : ℕ}

end Eq

/-! ## Regions of the word space -/

/-- A region holds the word. -/
abbrev YReg.Has (r : YReg) (y : ℕ) : Prop := r.base ≤ y ∧ y < r.base + 2 ^ r.log

/-- `TInst.src?`'s body over a region list. -/
def ysrcL (L : List YReg) (y : ℕ) : Option YSrc :=
  (L.find? fun r ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)).map (·.src)

/-- Sorted regions are pairwise disjoint and below `2^yVars`. -/
theorem yregsSorted_pairwise : ∀ L : List YReg, yregsSorted L = true →
    L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base) ∧ ∀ r ∈ L, r.base + 2 ^ r.log ≤ 2 ^ yVars
  | [], _ => ⟨List.Pairwise.nil, by simp⟩
  | [r], h => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    exact ⟨List.pairwise_singleton _ _, by simpa using h.2⟩
  | r :: r' :: rs, h => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hb⟩ := yregsSorted_pairwise (r' :: rs) h.2
    have hr' : ∀ r'' ∈ r' :: rs, r'.base ≤ r''.base := by
      intro r'' hr''
      rcases List.mem_cons.mp hr'' with rfl | hr''
      · exact le_rfl
      · have := List.rel_of_pairwise_cons hp hr''
        have := Nat.two_pow_pos r'.log
        (clear h hb hp hr''; omega)
    refine ⟨List.Pairwise.cons (fun r'' hr'' ↦ (h.1.2.trans (hr' r'' hr''))) hp, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hb r' (List.mem_cons_self ..)
      have := Nat.two_pow_pos r'.log
      (clear hb hp hr' hx; omega)
    · exact hb x hx

/-- **A region's words have its source** (sorted regions). -/
theorem ysrcL_of_mem {L : List YReg} (hP : L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base))
    {reg : YReg} (hreg : reg ∈ L) {i : ℕ} (hi : i < 2 ^ reg.log) :
    ysrcL L (reg.base + i) = some reg.src := by
  induction L with
  | nil => simp at hreg
  | cons r rs ih =>
    unfold ysrcL
    by_cases hr : reg = r
    · subst hr
      rw [List.find?_cons_of_pos (by simp; omega)]
      rfl
    · have hreg' : reg ∈ rs := (List.mem_cons.mp hreg).resolve_left hr
      have hle := List.rel_of_pairwise_cons hP hreg'
      rw [List.find?_cons_of_neg (by simp; (clear * - hle; omega))]
      exact ih (List.Pairwise.of_cons hP) hreg'

/-- A word outside every region has no source. -/
theorem ysrcL_none {L : List YReg} {y : ℕ} (h : ∀ reg ∈ L, ¬ reg.Has y) : ysrcL L y = none := by
  unfold ysrcL
  rw [List.find?_eq_none.mpr fun r hr ↦ by simpa [YReg.Has] using h r hr]
  rfl

end Lvm.Typed

end ScopeLvmTypedSpecP
end BroadPackedBundle0151Part2

section BroadLvmQSigLeaf
-- New for lvm2 σ_LEAF (SLF-C, stage S2GS, lead decision D2 variant A): the node's own leaf signature walk. DEV (G0):
-- the gadget and its `BITS` classes; the soundness lemma comes after G0.

/-!
# `Q_sig` at S2GS: no `σ_leaf'` check, and a second WOTS walk (the node's own `σ_leaf`)

* **`qsigNoSl`**: `qsig` without `gSl` (the child's header no longer carries `σ_leaf'`).
* **`qsigW I pre`**: the WOTS walk of `qsig` alone (chains, checksum, path, the root `= vk`, `idx < 2^16`, the key
  leaf's and the path's messages and their equality with the `KS` input lanes `I.xs`), on `qsig`'s constants and table
  `pre`: no header, no statement hashes. Its `KS` rows: 399 chain steps, 32 key-leaf blocks, 16 path nodes (447).
* **`qsigS I I2 md`**: `qsigNoSl I`, then four constant cells holding the message `md` (the lanes of
  `traceDigest []`), then `qsigW` on `I2` with `I2.md` those cells.
* **`sigSpecsW`**: the walk's `BITS` classes (`idx`, `md`, `cs`, step inputs, chain ends and path halves).
-/

set_option autoImplicit false

namespace Lvm.QSig

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Bits Lvm.BitsTab

/-- **`Q_sig` without `σ_leaf'`'s check** (S2GS). -/
def qsigNoSl (I : SigIn) : BM SigOut := do
  let pre ← gPre I
  let cm ← loop [7] (chainM I pre.1.n pre.2.1.n)
  let cc ← forN 5 fun u => loop [] (chainC I pre.1.n pre.2.1.n u)
  let ck ← gCheck I pre.1 pre.2.1
  let pa ← loop [4] (pathTpl I)
  header I pre.1 pre.2.1
  assert0 (kc (I.bi + 17)) (kc I.flag)
  let px ← getPtr
  let msg ← gMsg I pre.1.n (Tbase pre)
  gXeq I px.k
  pure ⟨pre, cm, cc, ck, pa, msg, px.k⟩

/-- The walk's messages, in `KS` row order: 399 chain steps, the key leaf (544 lanes), 16 path nodes. -/
def gMsgW (I : SigIn) (Zn Tb : Nat) : BM MsgOut := do
  let xm ← loop [7] (stepsTpl I Zn (oS Tb 1) (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24)
  let xc ← forN 5 fun u => loop [] (stepsTpl I Zn (oA Zn)
    (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
    (I.bx + 24 * (128 + u)) 0)
  let la ← loop [] (leafA I)
  let lb ← loop [9] (leafB I)
  let lc ← loop [] (leafC I Zn)
  let xp ← loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)
  pure ⟨xm, xc, la, lb, lc, xp, dLoop, dLoop⟩

/-- **The walk's message lanes are the `KS` inputs**: `x[x0 + j] = xs[j]`, gated, for `j < 7599 = 447·17`
(`4096 + 2048 + 1024 + 256 + 128 + 32 + 8 + 4 + 2 + 1`). -/
def gXeqW (I : SigIn) (x0 : Nat) : BM Unit := do
  let _ ← loop [12] (xeqTpl I x0 0)
  let _ ← loop [11] (xeqTpl I x0 4096)
  let _ ← loop [10] (xeqTpl I x0 6144)
  let _ ← loop [8] (xeqTpl I x0 7168)
  let _ ← loop [7] (xeqTpl I x0 7424)
  let _ ← loop [5] (xeqTpl I x0 7552)
  let _ ← loop [3] (xeqTpl I x0 7584)
  let _ ← loop [2] (xeqTpl I x0 7592)
  let _ ← loop [1] (xeqTpl I x0 7596)
  let _ ← loop [0] (xeqTpl I x0 7598)
  pure ()

/-- **The WOTS walk alone** on `qsig`'s constants and table `pre`: the chains, the checksum, the path, the root is
`vk`, `idx < 2^16`, the messages and their equality with `I.xs`. -/
def qsigW (I : SigIn) (pre : Cell × Cell × List LoopOut) : BM SigOut := do
  let cm ← loop [7] (chainM I pre.1.n pre.2.1.n)
  let cc ← forN 5 fun u => loop [] (chainC I pre.1.n pre.2.1.n u)
  let ck ← gCheck I pre.1 pre.2.1
  let pa ← loop [4] (pathTpl I)
  let g := kc I.flag
  let _ ← forN 4 fun l => assertEq (kc (I.yc + 64 + l)) (kc (I.vk + l)) g
  assert0 (kc (I.bi + 17)) g
  let px ← getPtr
  let msg ← gMsgW I pre.1.n (Tbase pre)
  gXeqW I px.k
  pure ⟨pre, cm, cc, ck, pa, msg, px.k⟩

/-! ## The walk's `BITS` classes -/

section Specs

variable (I : SigIn) (o : SigOut) (pl : Nat → Bool × Nat)

/-- The one-byte shifts of the walk: the chain ends (532), the path halves (128). -/
def s8W : BSpec :=
  ⟨10, 660, [.shl 8, .shr 56], true,
    fun x => if x < 532 then endc o (x / 4) (x % 4)
      else (o.pa.cell (4 + 4 * ((x - 532) / 4 % 2) + (x - 532) % 4) ((x - 532) / 8)).n,
    fun j x => if x < 532 then I.be + 2 * x + j else I.bp + 2 * (x - 532) + j, pl, 2,
    by intros; split_ifs <;> omega⟩

/-- **The walk's `BITS` tables**, class `k` placed by `bpl k`: `idx`, `md`, `cs`, step inputs, `s8W`. -/
def sigSpecsW (bpl : Nat → Nat → Bool × Nat) : List BSpec :=
  [SigBits.sIdx I (bpl 0), SigBits.sMd I (bpl 1), SigBits.sCs I (bpl 2), SigBits.s24 I o (bpl 3), s8W I o (bpl 4)]

end Specs

/-! ## Variant C (DEV, G0 s-dev2): the walk specialised to the constant digits of `traceDigest []`

The 133 chains are taken in the order `permC` (digit `0` first, then `1`, `2`, `3`; `σ_leaf`'s chain values are
stored in that order). Group `d < 3` (`n_d` chains, padded to `2^gLogC d` iterations) hashes steps `d … 2` of each of
its chains: one loop whose template is `3 − d` step messages; step `t`'s input is the signed value (`t = 0`) or the
previous `KS` row's digest. No checksum, no digit bits, no muxes. `KS` rows: the groups' padded steps, the key
leaf (32), the path (16). -/

/-- `⌈log₂ n⌉`. -/
def clogC (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

/-- Group `d`'s iterations (log). -/
def gLogC (d : Nat) : Nat := clogC (grpC d).length

/-- Group `d`'s first `KS` row (from the walk's first row): `Σ_{e<d} 2^gLog e·(3 − e)`. -/
def gRowC (d : Nat) : Nat := ((List.range d).map fun e => 2 ^ gLogC e * (3 - e)).sum

/-- The steps' `KS` rows, padded (the key leaf's first row). -/
def nStepRowsC : Nat := gRowC 3

/-- Group `d`'s first step-input `BITS` output (from `I.bx`): `8·(3 − e)` per padded iteration of the groups before. -/
def gBxC (d : Nat) : Nat := ((List.range d).map fun e => 2 ^ gLogC e * 8 * (3 - e)).sum

/-- **The step messages of group `d`** (`3 − d` steps per iteration; chain index from the constants `cT`). -/
def gStepsTplC (I : SigIn) (Zn cT d : Nat) : List LRow :=
  (List.range (3 - d)).flatMap fun t =>
    stepLanes I Zn (oS (cT + gOffC d) 1) ((d + t).toUInt64 <<< (16 : Nat).toUInt64) (I.bx + gBxC d + 8 * t) (8 * (3 - d))

/-- The walk's message lanes are the `KS` inputs: `x[x0 + j] = xs[j]` for `j < n` (`n`'s binary digits, high first). -/
def gXeqN (I : SigIn) (x0 n : Nat) : BM Unit := do
  let bs := ((List.range 14).reverse).filter fun b => n / 2 ^ b % 2 == 1
  let _ ← forN bs.length fun q =>
    let b := bs.getD q 0
    let off := ((bs.take q).map fun c => 2 ^ c).sum
    loop [b] (xeqTpl I x0 off)
  pure ()

/-- What the specialised walk returns. -/
structure WalkC where
  cT : Nat
  pa : LoopOut
  gs : List LoopOut
  la : LoopOut
  lb : LoopOut
  lc : LoopOut
  xp : LoopOut
  x0 : Nat

/-- **The specialised walk**: the chain-index constants, the path, the root is `vk`, `idx < 2^16`, the messages
(groups' steps, key leaf, path), their equality with `I.xs`. -/
def qsigC (I : SigIn) (Zn : Nat) : BM WalkC := do
  let tc ← forN 133 fun k => const .K (w64 ((permC.getD k 0).toUInt64 <<< (8 : Nat).toUInt64)) (kc I.flag)
  let cT := (tc.headD (kc 0)).n
  let pa ← loop [4] (pathTpl I)
  let g := kc I.flag
  let _ ← forN 4 fun l => assertEq (kc (I.yc + 64 + l)) (kc (I.vk + l)) g
  assert0 (kc (I.bi + 17)) g
  let px ← getPtr
  let gs ← forN 3 fun d => loop [gLogC d] (gStepsTplC I Zn cT d)
  let la ← loop [] (leafA I)
  let lb ← loop [9] (leafB I)
  let lc ← loop [] (leafC I Zn)
  let xp ← loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)
  gXeqN I px.k (17 * (nStepRowsC + 48))
  pure ⟨cT, pa, gs, la, lb, lc, xp, px.k⟩

/-- **`Q_sig` at S2GS, variant C**: `qsigNoSl I`, then the specialised walk on `I2`. -/
def qsigSC (I I2 : SigIn) : BM (SigOut × WalkC) := do
  let o1 ← qsigNoSl I
  let o2 ← qsigC I2 o1.pre.1.n
  pure (o1, o2)

end Lvm.QSig
end BroadLvmQSigLeaf
