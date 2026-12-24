import PackedBundle0111
import PackedBundle0078
import PackedBundle0073

section ScopeLvm6FDIR
-- lvm6 X1 (BLUEPRINT §3 `FD1`): the decoder as an `XIR` program of season 1's extractor language.
-- New; it calls season 1's NTT programs `wtabNIR`, `bflyNIR`, `fwdNIR` (`LvmMPXNtt`) unchanged.


/-!
# `FD1` as an extractor program

Two programs, so that the extractor builds `Λ` once per fold round and decodes every lane of the
round against it:

* `lamIR N ℓ m B`: the basis table, the leaves, the `ℓ` tree levels and `Λ⁻¹` on the coset
  (`LamOk` afterwards: the state `laneIR` needs);
* `laneIR N ℓ m B`: one lane: the syndromes, the correction, the `f·Λ` step; the message's
  `2^ℓ` coefficients are left at `outA B ℓ`.

All loops are `loopK` with constant counts, so the cost is a constant (`Lvm6FDCost`).

## Layout (base `B`, `n = 2^ℓ`)

| region | address | words |
|---|---|---|
| basis table (`N × N`, `N ≤ 64`) | `tbA B = B` | `4096` |
| `S` (one position per word) | `sA B` | `n` |
| the lane's values `y` (by position) | `yA B ℓ` | `n` |
| lane workspace; the output is its high half `outA` | `gA B ℓ` | `2n` |
| the tree, then `Λ` on `ptK [0, 2n)` | `tA B ℓ` | `2n` |
| `Λ⁻¹` on the coset | `iA B ℓ` | `n` |
| two child workspaces | `xA B ℓ`, `wA B ℓ` | `2n` each |

`laneIR` writes only `[gA, gA + 2n)` of the heap; `lamIR` leaves `[sA, tA)` (that is `S`, `y` and
the lane workspace) alone.

## Registers

`190 … 207` (`z*`). Season 1's NTT programs write only registers below `187` (`bflyNIR_nw_hi`);
the field blocks use the scratch `5 … 11`.
-/

namespace Lvm6.FD

open RecursionFast Lvm.X Lvm.Nb

/-! ## Layout -/

/-- The basis table. -/ def tbA (B : ℕ) : ℕ := B
/-- The positions `S`. -/ def sA (B : ℕ) : ℕ := B + 4096
/-- The lane's values. -/ def yA (B ℓ : ℕ) : ℕ := B + 4096 + 2 ^ ℓ
/-- The lane workspace. -/ def gA (B ℓ : ℕ) : ℕ := B + 4096 + 2 * 2 ^ ℓ
/-- The output: the lane workspace's high half. -/ def outA (B ℓ : ℕ) : ℕ := B + 4096 + 3 * 2 ^ ℓ
/-- The tree and `Λ`. -/ def tA (B ℓ : ℕ) : ℕ := B + 4096 + 4 * 2 ^ ℓ
/-- `Λ⁻¹` on the coset. -/ def iA (B ℓ : ℕ) : ℕ := B + 4096 + 6 * 2 ^ ℓ
/-- Child workspace `X`. -/ def xA (B ℓ : ℕ) : ℕ := B + 4096 + 7 * 2 ^ ℓ
/-- Child workspace `W`. -/ def wA (B ℓ : ℕ) : ℕ := B + 4096 + 9 * 2 ^ ℓ
/-- The end of the layout. -/ def fdEnd (B ℓ : ℕ) : ℕ := B + 4096 + 11 * 2 ^ ℓ

/-! ## Registers -/

/-- Index. -/ def zI : ℕ := 190
/-- Address. -/ def zA : ℕ := 191
/-- Address. -/ def zB : ℕ := 192
/-- Address. -/ def zC : ℕ := 193
/-- Scratch. -/ def zT : ℕ := 194
/-- Value. -/ def zU : ℕ := 195
/-- Value. -/ def zV : ℕ := 196
/-- Value. -/ def zW : ℕ := 197
/-- `s₀`. -/ def zS0 : ℕ := 198
/-- `s₁`. -/ def zS1 : ℕ := 199
/-- Parent address. -/ def zP : ℕ := 200
/-- Outer loop counter. -/ def zC1 : ℕ := 201
/-- Outer loop count. -/ def zN1 : ℕ := 202
/-- Inner loop counter. -/ def zC2 : ℕ := 203
/-- Inner loop count. -/ def zN2 : ℕ := 204
/-- A constant. -/ def zK : ℕ := 205
/-- Scratch. -/ def zD : ℕ := 206
/-- Address. -/ def zE : ℕ := 207

/-! ## `lamIR` -/

/-- Leaf `j`: `T[2j] := j`, `T[2j+1] := j xor 1` (the values of `X − ptK j` at `0`, `1`). -/
def leafBody : XIR :=
  .seq (.store zA zI) (.seq (.blk [.op .xor zT zI cOne, .op .add zB zA cOne])
    (.seq (.store zB zT) (.blk [.op .add zI zI cOne, .op .add zA zA cOne, .op .add zA zA cOne])))

/-- The `2^ℓ` leaves. -/
def leavesIR (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const zI 0, .const zA (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) leafBody)

/-- Dummy leaf `S[i]`: `T[2j] := 1`, `T[2j+1] := 1`. -/
def dummyBody (ℓ B : ℕ) : XIR :=
  .seq (.load zI zC) (.seq (.blk [.op .add zA zI zI, .const zD (toWord (tA B ℓ)), .op .add zA zA zD,
    .op .add zB zA cOne]) (.seq (.store zA cOne) (.seq (.store zB cOne) (.blk [.op .add zC zC cOne]))))

/-- The `m` dummy leaves. -/
def dummiesIR (ℓ m B : ℕ) : XIR :=
  .seq (.blk [.const zC (toWord (sA B)), .const zN1 (toWord m)]) (.loopK zC1 zN1 (toWord m) (dummyBody ℓ B))

/-- Copy one entry of each child of size `c` into the workspaces and zero the entry `c` on. -/
def copyBody (c : ℕ) : XIR :=
  .seq (.load zU zA) (.seq (.store zC zU) (.seq (.load zU zB) (.seq (.store zE zU)
    (.seq (.blk [.const zV 0, .const zD (toWord c), .op .add zT zC zD]) (.seq (.store zT zV)
      (.seq (.blk [.op .add zT zE zD]) (.seq (.store zT zV)
        (.blk [.op .add zA zA cOne, .op .add zB zB cOne, .op .add zC zC cOne, .op .add zE zE cOne]))))))))

/-- One entry of the parent: `T[p + i] := X[i] · W[i]`. -/
def prodBody : XIR :=
  .seq (.load zU zC) (.seq (.load zV zE) (.seq (mulK zW zU zV) (.seq (.store zA zW)
    (.blk [.op .add zA zA cOne, .op .add zC zC cOne, .op .add zE zE cOne]))))

/-- One parent of level `h` at `zP`: copy and pad both children, extend them (inverse NTT of size
`2^(h+1)`, forward NTT of size `2^(h+2)`), multiply. -/
def parentBody (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.op .or zA zP zP, .const zD (toWord (2 ^ (h + 1))), .op .add zB zP zD,
      .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)), .const zN2 (toWord (2 ^ (h + 1)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 1))) (copyBody (2 ^ (h + 1))))
    (.seq (.blk [.const rA0 (toWord (xA B ℓ))]) (.seq (bflyNIR N (h + 1) (tbA B))
    (.seq (fwdNIR N (h + 2) (tbA B)) (.seq (.blk [.const rA0 (toWord (wA B ℓ))])
    (.seq (bflyNIR N (h + 1) (tbA B)) (.seq (fwdNIR N (h + 2) (tbA B))
    (.seq (.blk [.op .or zA zP zP, .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)),
      .const zN2 (toWord (2 ^ (h + 2)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 2))) prodBody)
    (.blk [.const zD (toWord (2 ^ (h + 2))), .op .add zP zP zD]))))))))))

/-- **Tree level** `h`: its `2^(ℓ−h−1)` parents. -/
def tLevelIR (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.const zP (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ (ℓ - h - 1)))])
    (.loopK zC1 zN1 (toWord (2 ^ (ℓ - h - 1))) (parentBody N ℓ B h))

/-- Tree levels `0 … h − 1`. -/
def treeIR (N ℓ B : ℕ) : ℕ → XIR
  | 0 => .blk []
  | h + 1 => .seq (treeIR N ℓ B h) (tLevelIR N ℓ B h)

/-- `Λ⁻¹` at coset point `j`. -/
def invBody : XIR :=
  .seq (.load zU zA) (.seq (invK zW zU) (.seq (.store zB zW)
    (.blk [.op .add zA zA cOne, .op .add zB zB cOne])))

/-- `Λ⁻¹` on the coset. -/
def invsIR (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const zA (toWord (tA B ℓ + 2 ^ ℓ)), .const zB (toWord (iA B ℓ)), .const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) invBody)

/-- **`lamIR`**: the basis table, the leaves, the tree, `Λ⁻¹` on the coset. -/
def lamIR (N ℓ m B : ℕ) : XIR :=
  .seq (wtabNIR N (tbA B)) (.seq (leavesIR ℓ B) (.seq (dummiesIR ℓ m B) (.seq (treeIR N ℓ B ℓ) (invsIR ℓ B))))

/-! ## `laneIR` -/

/-- Zero one cell of the lane workspace. -/
def zeroBodyG : XIR := .seq (.store zA zV) (.blk [.op .add zA zA cOne])

/-- Zero the lane workspace. -/
def zeroGIR (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const zA (toWord (gA B ℓ)), .const zV 0, .const zN1 (toWord (2 ^ (ℓ + 1)))])
    (.loopK zC1 zN1 (toWord (2 ^ (ℓ + 1))) zeroBodyG)

/-- Position `j = S[i]`: `G[j] := y_j Λ_j`, `s₀ += y_j Λ_j`, `s₁ += y_j Λ_j ptK j`. -/
def synBody (ℓ B : ℕ) : XIR :=
  .seq (.load zI zC) (.seq (.blk [.const zD (toWord (yA B ℓ)), .op .add zA zD zI,
    .const zD (toWord (tA B ℓ)), .op .add zB zD zI, .const zD (toWord (gA B ℓ)), .op .add zE zD zI])
    (.seq (.load zU zA) (.seq (.load zV zB) (.seq (mulK zW zU zV) (.seq (.store zE zW)
      (.seq (.blk [.op .xor zS0 zS0 zW]) (.seq (mulK zU zW zI)
        (.blk [.op .xor zS1 zS1 zU, .op .add zC zC cOne]))))))))

/-- The syndromes and `G` on `S`. -/
def synIR (ℓ m B : ℕ) : XIR :=
  .seq (.blk [.const zC (toWord (sA B)), .const zS0 0, .const zS1 0, .const zN1 (toWord m)])
    (.loopK zC1 zN1 (toWord m) (synBody ℓ B))

/-- The correction: if `s₀ ≠ 0` and `idx = s₁/s₀ < n`, `G[idx] += s₀`. -/
def corrIR (ℓ B : ℕ) : XIR :=
  .ite zS0 (.seq (invK zW zS0) (.seq (mulK zU zS1 zW)
      (.seq (.blk [.const zK (toWord (2 ^ ℓ)), .op .ltu zT zU zK])
        (.ite zT (.seq (.blk [.const zD (toWord (gA B ℓ)), .op .add zA zD zU])
            (.seq (.load zV zA) (.seq (.blk [.op .xor zV zV zS0]) (.store zA zV))))
          (.blk [])))))
    (.blk [])

/-- Coset point `j`: `G[j] := 0`, `G[n + j] := G[n + j] · Λ⁻¹_j`. -/
def cosBody : XIR :=
  .seq (.store zA zV) (.seq (.load zU zB) (.seq (.load zW zC) (.seq (mulK zE zU zW) (.seq (.store zB zE)
    (.blk [.op .add zA zA cOne, .op .add zB zB cOne, .op .add zC zC cOne])))))

/-- `f` on the coset, `0` on `V`. -/
def cosIR (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const zA (toWord (gA B ℓ)), .const zB (toWord (outA B ℓ)), .const zC (toWord (iA B ℓ)),
      .const zV 0, .const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) cosBody)

/-- **`laneIR`**: one lane, the message's coefficients at `outA B ℓ`. -/
def laneIR (N ℓ m B : ℕ) : XIR :=
  .seq (zeroGIR ℓ B) (.seq (synIR ℓ m B) (.seq (corrIR ℓ B)
    (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (bflyNIR N ℓ (tbA B)) (.seq (fwdNIR N (ℓ + 1) (tbA B))
    (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (bflyNIR N (ℓ + 1) (tbA B)))))))))

/-- One decoding: `lamIR`, then `laneIR`. -/
def fd1IR (N ℓ m B : ℕ) : XIR := .seq (lamIR N ℓ m B) (laneIR N ℓ m B)

/-! ## The state after `lamIR` -/

/-- **`LamOk`**: the basis table, `S`, `Λ` on `ptK [0, 2^(ℓ+1))` and `Λ⁻¹` on the coset are in
place: the state `laneIR` decodes from. -/
def LamOk (N ℓ B : ℕ) (S : List ℕ) (M : Mem) : Prop :=
  (∀ v < N, ∀ i < N, rdK M (tbA B + N * v + i) = (wRow ptK N v).getD i 0) ∧
  (∀ i < S.length, rd M (sA B + i) = toWord (S.getD i 0)) ∧
  (∀ i < 2 ^ (ℓ + 1), rdK M (tA B ℓ + i) = lam N S ℓ i) ∧
  (∀ j < 2 ^ ℓ, rdK M (iA B ℓ + j) = (lam N S ℓ (2 ^ ℓ + j))⁻¹)

end Lvm6.FD

end ScopeLvm6FDIR

section ScopeLvm6FDSemBase
-- lvm6 X1 (BLUEPRINT §3 `FD1`): proof helpers for the semantics of the decoder programs. New.


/-!
# Semantics of `FD1`'s programs: helpers

* `fwdNIR_nw_hi`, `wtabNIR_nw_hi`: season 1's forward NTT and basis table write no register
  `≥ 187` (`bflyNIR_nw_hi` is season 1's);
* `wf_*`: the programs are well formed;
* **`loopK_gen`**: a counted loop by invariant, where the invariant ignores the loop's counter and
  the compiler's scratch (the entry and the decrement are dealt with once here);
* `store_hp`, `load_hp`, `blk_hp`: one heap store, one load, one register block, in the form the
  loop bodies use (heap frame plus the cells written).
-/

namespace Lvm6.FD

open RecursionFast Lvm.X Lvm.Nb

attribute [local irreducible] entryK storeM

/-! ## Registers not written by season 1's programs -/

theorem fwdNIR_nw_hi (N ℓ tb : ℕ) {r : ℕ} (hr : 187 ≤ r) : ¬ Writes (fwdNIR N ℓ tb) r := by
  intro hw
  simp only [fwdNIR, fStepN, fPreN, flevelNIR, fpairNBody, pairPs, alphaNIR, alphaScanBit, farithIR,
    addK, mulK, mulKC, redC, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, List.cons_append,
    List.nil_append, exists_eq_or_imp, exists_eq_left, or_false, false_or] at hw
  simp only [rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs, rAL, rAH, rA0, rBit, uI,
    rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp, rKf, rTbf] at hw
  omega

theorem bflyNIR_nw_hi (N ℓ tb : ℕ) {r : ℕ} (hr : 187 ≤ r) : ¬ Writes (bflyNIR N ℓ tb) r := by
  intro hw
  simp only [bflyNIR, lvlNStep, levelNIR, pairNBody, pairPs, alphaNIR, alphaScanBit, arithIR, addK, mulK,
    mulKC, redC, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, List.cons_append,
    List.nil_append, exists_eq_or_imp, exists_eq_left, or_false, false_or] at hw
  simp only [rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs, rAL, rAH, rA0, rBit, uI,
    rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp] at hw
  omega

theorem nw_seq {p q : XIR} {r : ℕ} (hp : ¬ Writes p r) (hq : ¬ Writes q r) : ¬ Writes (.seq p q) r :=
  fun h => h.elim hp hq

theorem nw_loopK {c n : ℕ} {K : Word} {b : XIR} {r : ℕ} (hc : r ≠ c) (hT : r ≠ cTmp)
    (hb : ¬ Writes b r) : ¬ Writes (.loopK c n K b) r := fun h => by
  rcases h with h | h | h
  · exact hc h
  · exact hT h
  · exact hb h

theorem nw_blk {ps : List Prim} {r : ℕ} (h : ∀ p ∈ ps, p.dst ≠ r) : ¬ Writes (.blk ps) r :=
  fun ⟨p, hp, he⟩ => h p hp he

theorem nw_mulK {d a b r : ℕ} (hr : 9 ≤ r) (hd : r ≠ d) : ¬ Writes (mulK d a b) r :=
  fun ⟨p, hp, he⟩ => by rcases mulKC_dst d a b p hp with h | h <;> omega

theorem nw_invK {d a r : ℕ} (hr : 12 ≤ r) (hd : r ≠ d) : ¬ Writes (invK d a) r :=
  fun ⟨p, hp, he⟩ => by rcases invKC_dst d a p hp with h | h <;> omega

/-! ## Well formed -/

theorem wf_leavesIR (ℓ B : ℕ) : WF (leavesIR ℓ B) := by
  simp +decide [leavesIR, leafBody, WF, Writes, Prim.dst, zI, zA, zB, zT, zC1, zN1, cTmp, regs]

theorem wf_dummiesIR (ℓ m B : ℕ) : WF (dummiesIR ℓ m B) := by
  simp +decide [dummiesIR, dummyBody, WF, Writes, Prim.dst, zI, zA, zB, zC, zD, zC1, zN1, cTmp,
    regs]

theorem wf_copyBody (c : ℕ) : WF (copyBody c) := by
  simp +decide [copyBody, WF, Prim.dst, zU, zV, zD, zT, zA, zB, zC, zE, cTmp]

theorem wf_prodBody : WF prodBody := by
  simp +decide [prodBody, WF, Prim.dst, zU, zV, zA, zC, zE, cTmp, mulK_wf_iff]

theorem nw_copyBody (c : ℕ) {r : ℕ} (hr : 198 ≤ r) (hr' : r ≤ 205) : ¬ Writes (copyBody c) r := by
  simp only [copyBody]
  refine nw_seq (fun h => ?_) (nw_seq (fun h => ?_) (nw_seq (fun h => ?_) (nw_seq (fun h => ?_)
    (nw_seq (nw_blk ?_) (nw_seq (fun h => ?_) (nw_seq (nw_blk ?_) (nw_seq (fun h => ?_) (nw_blk ?_))))))))
  all_goals first
    | (simp only [Writes, zU, zV, zD, zT, zA, zB, zC, zE, cTmp] at h; omega)
    | (simp only [List.mem_cons, List.mem_nil_iff, or_false]
       rintro p (rfl | rfl | rfl | rfl) <;> simp only [Prim.dst, zU, zV, zD, zT, zA, zB, zC, zE] <;> omega)

theorem nw_prodBody {r : ℕ} (hr : 198 ≤ r) (hr' : r ≤ 205) : ¬ Writes prodBody r := by
  simp only [prodBody]
  refine nw_seq (fun h => ?_) (nw_seq (fun h => ?_) (nw_seq (nw_mulK (by omega) (by simp [zW]; omega))
    (nw_seq (fun h => ?_) (nw_blk ?_))))
  all_goals first
    | (simp only [Writes, zU, zV, zA, zC, zE, cTmp] at h; omega)
    | (simp only [List.mem_cons, List.mem_nil_iff, or_false]
       rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst, zA, zC, zE] <;> omega)

theorem wf_parentBody (N ℓ B h : ℕ) : WF (parentBody N ℓ B h) := by
  refine ⟨?_, ⟨?_, ?_, nw_copyBody _ (by decide) (by decide), wf_copyBody _⟩, ?_, wf_bflyNIR N _ _, wf_fwdNIR N _ _, ?_,
    wf_bflyNIR N _ _, wf_fwdNIR N _ _, ?_, ⟨?_, ?_, nw_prodBody (by decide) (by decide), wf_prodBody⟩, ?_⟩ <;>
    simp +decide [WF, Prim.dst, zA, zD, zB, zC, zE, zN2, zC2, zP, rA0, cTmp, regs]

theorem nw_parentBody (N ℓ B h : ℕ) {r : ℕ} (hr : 201 ≤ r) (hr' : r ≤ 205) (h3 : r ≠ zC2) (h4 : r ≠ zN2)
    (h5 : r ≠ zP) : ¬ Writes (parentBody N ℓ B h) r := by
  have hT : r ≠ cTmp := by simp [cTmp]; omega
  simp only [parentBody]
  refine nw_seq (nw_blk ?_) (nw_seq (nw_loopK h3 hT (nw_copyBody _ (by omega) hr')) (nw_seq (nw_blk ?_)
    (nw_seq (bflyNIR_nw_hi N _ _ (by omega)) (nw_seq (fwdNIR_nw_hi N _ _ (by omega)) (nw_seq (nw_blk ?_)
    (nw_seq (bflyNIR_nw_hi N _ _ (by omega)) (nw_seq (fwdNIR_nw_hi N _ _ (by omega)) (nw_seq (nw_blk ?_)
    (nw_seq (nw_loopK h3 hT (nw_prodBody (by omega) hr')) (nw_blk ?_))))))))))
  all_goals simp only [List.mem_cons, List.mem_nil_iff, or_false]
  all_goals rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp_all [Prim.dst, zA, zD, zB, zC, zE, zN2, zP, rA0, zC2, cTmp] <;> omega

theorem wf_tLevelIR (N ℓ B h : ℕ) : WF (tLevelIR N ℓ B h) :=
  ⟨by simp +decide [WF, Prim.dst, zP, zN1], ⟨by decide, by decide,
    nw_parentBody N ℓ B h (by decide) (by decide) (by decide) (by decide) (by decide),
    wf_parentBody N ℓ B h⟩⟩

theorem wf_treeIR (N ℓ B : ℕ) : ∀ h, WF (treeIR N ℓ B h)
  | 0 => by simp [treeIR, WF]
  | h + 1 => ⟨wf_treeIR N ℓ B h, wf_tLevelIR N ℓ B h⟩

theorem wf_invsIR (ℓ B : ℕ) : WF (invsIR ℓ B) := by
  refine ⟨by simp +decide [WF, Prim.dst, zA, zB, zN1], ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩⟩
  · simp only [invBody]
    refine nw_seq (fun h => ?_) (nw_seq (nw_invK (by decide) (by decide)) (nw_seq (fun h => ?_) (nw_blk ?_)))
    · simp only [Writes, zU, zC1] at h; omega
    · simp only [Writes, cTmp, zC1] at h; omega
    · simp +decide [Prim.dst, zA, zB, zC1]
  · exact ⟨by simp [WF, zU], wf_invK _ _ (by decide), by simp [WF, zB, cTmp],
      by simp +decide [WF, Prim.dst, zA, zB]⟩

theorem wf_lamIR (N ℓ m B : ℕ) : WF (lamIR N ℓ m B) :=
  ⟨wf_wtabNIR N _, wf_leavesIR ℓ B, wf_dummiesIR ℓ m B, wf_treeIR N ℓ B ℓ, wf_invsIR ℓ B⟩

/-! ## A counted loop by invariant -/

/-- **`loopK_gen`**: an invariant `R` that ignores the counter `c` and the scratch `cTmp`, holds on
entry and is preserved by the body for `j < K`, holds after the loop; `Inv` and the memory size
are kept. -/
theorem loopK_gen (I : Array Word) (b : XIR) {c n K : ℕ} (s : St) (hM : Inv s.M) (hc : 4 < c)
    (hcr : c < regs) (hn : n ≠ c) (hN : rd s.M n = toWord K) (hK : K < 2 ^ 64)
    (R : ℕ → Mem → Prop)
    (hR : ∀ j (M M' : Mem), (∀ i, i ≠ c → i ≠ cTmp → rd M' i = rd M i) → R j M → R j M')
    (h0 : R 0 s.M)
    (hb : ∀ j (s' : St), j < K → Inv s'.M → s'.M.size = s.M.size → R j s'.M →
      Inv (semXIR I b s').M ∧ R (j + 1) (semXIR I b s').M) :
    R K (semXIR I (.loopK c n (toWord K) b) s).M ∧ Inv (semXIR I (.loopK c n (toWord K) b) s).M ∧
      (semXIR I (.loopK c n (toWord K) b) s).M.size = s.M.size := by
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧ R j s'.M
  have h := loopK_run I b P s hM hc hcr hn hN hK ⟨inv_entryK hM hc, size_entryK .., hR 0 _ _
    (fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)) h0⟩ (by
      rintro j s' hj ⟨i1, i2, i3⟩
      obtain ⟨b1, b2⟩ := hb j s' hj i1 i2 i3
      exact ⟨inv_decS b1 (by omega), by rw [size_decS, size_sem, i2],
        hR _ _ _ (fun i h1 _ => rd_decS (Ne.symm h1) _) b2⟩)
  exact ⟨h.2.2, h.1, h.2.1⟩

/-! ## One instruction -/

theorem semBlk (I : Array Word) (ps : List Prim) (s : St) :
    semXIR I (.blk ps) s = ⟨runPrims ps s.M, s.o⟩ := rfl

/-- A block keeps every cell it does not name as a destination. -/
theorem rdBlk_nw (I : Array Word) (ps : List Prim) (s : St) {r : ℕ}
    (h : ∀ p ∈ ps, p.dst ≠ r) : rd (semXIR I (.blk ps) s).M r = rd s.M r :=
  rd_runPrims_of_not_writes h s.M

/-- A heap store `M[M[p]] := M[v]` at `x ≥ regs`, in frame form. -/
theorem store_hp (I : Array Word) (s : St) (hM : Inv s.M) {p v x : ℕ} (hpT : p ≠ cTmp)
    (hvT : v ≠ cTmp) (hP : rd s.M p = toWord x) (hx : regs ≤ x) (hx2 : x < 2 ^ 64)
    (hxs : x < s.M.size) :
    (∀ i, i ≠ cTmp → rd (semXIR I (.store p v) s).M i = if i = x then rd s.M v else rd s.M i) ∧
    Inv (semXIR I (.store p v) s).M := by
  obtain ⟨a1, a2, a3⟩ := store_sem I s hM hpT hvT hP hx hx2 hxs
  refine ⟨fun i hi => ?_, a3⟩
  split_ifs with h
  · subst h; exact a1
  · exact a2 i h hi

/-- A heap load `M[d] := M[M[p]]`, in frame form. -/
theorem load_hp (I : Array Word) (s : St) (hM : Inv s.M) {d p x : ℕ} (hd : 4 ≤ d)
    (hdr : d < regs) (hP : rd s.M p = toWord x) (hx2 : x < 2 ^ 64) :
    (∀ i, rd (semXIR I (.load d p) s).M i = if i = d then rd s.M x else rd s.M i) ∧
    Inv (semXIR I (.load d p) s).M := by
  obtain ⟨a1, a2, a3⟩ := load_sem I s hM hd hdr hP hx2
  refine ⟨fun i => ?_, a3⟩
  split_ifs with h
  · subst h; exact a1
  · exact a2 i h

end Lvm6.FD

end ScopeLvm6FDSemBase

section ScopeLvm6FDNw
-- lvm6 X1 (BLUEPRINT §3 `FD1`): the registers the decoder programs write. New.


/-!
# Registers written by `lamIR` and `laneIR`

`nw_lamIR`, `nw_laneIR`: neither program names a register `r` with `208 ≤ r` or
`187 ≤ r < 190` as a destination (`Writes`), so the extractor can keep its own state (loop counters
over rounds and lanes, pointers) there across calls (`Lvm.X.frame`). The programs write the field
scratch `5 … 24`, `cTmp`, season 1's NTT registers `140 … 186` and the decoder's `190 … 207`.

`AllBelow b P`: every destination of `P` (loop counters and `cTmp` included) is below `b`
(`nw_of_allBelow`).
-/

namespace Lvm6.FD

open RecursionFast Lvm.X Lvm.Nb

/-- Every cell `P` names as a destination is below `b`. -/
def AllBelow (b : ℕ) : XIR → Prop
  | .blk ps => ∀ p ∈ ps, p.dst < b
  | .load d _ => d < b
  | .store _ _ => cTmp < b
  | .input d _ => d < b
  | .out _ => True
  | .seq p q => AllBelow b p ∧ AllBelow b q
  | .ite _ p q => AllBelow b p ∧ AllBelow b q
  | .loopK c _ _ body => c < b ∧ cTmp < b ∧ AllBelow b body
  | .loopT c _ _ body => c < b ∧ AllBelow b body

theorem nw_of_allBelow {b r : ℕ} (hr : b ≤ r) : ∀ {P : XIR}, AllBelow b P → ¬ Writes P r
  | .blk _, h, ⟨p, hp, he⟩ => by have := h p hp; omega
  | .load .., h, he => by simp only [AllBelow] at h; simp only [Writes] at he; omega
  | .store .., h, he => by simp only [AllBelow] at h; simp only [Writes] at he; omega
  | .input .., h, he => by simp only [AllBelow] at h; simp only [Writes] at he; omega
  | .out _, _, he => he
  | .seq _ _, h, he => he.elim (nw_of_allBelow hr h.1) (nw_of_allBelow hr h.2)
  | .ite _ _ _, h, he => he.elim (nw_of_allBelow hr h.1) (nw_of_allBelow hr h.2)
  | .loopK .., h, he => by
    rcases he with he | he | he
    · have := h.1; omega
    · have := h.2.1; omega
    · exact nw_of_allBelow hr h.2.2 he
  | .loopT .., h, he => by
    rcases he with he | he
    · have := h.1; omega
    · exact nw_of_allBelow hr h.2 he

theorem allBelow_mono {b b' : ℕ} (hb : b ≤ b') : ∀ {P : XIR}, AllBelow b P → AllBelow b' P
  | .blk _, h => fun p hp => by have := h p hp; omega
  | .load .., h => by simp only [AllBelow] at *; omega
  | .store .., h => by simp only [AllBelow] at *; omega
  | .input .., h => by simp only [AllBelow] at *; omega
  | .out _, _ => trivial
  | .seq _ _, h => ⟨allBelow_mono hb h.1, allBelow_mono hb h.2⟩
  | .ite _ _ _, h => ⟨allBelow_mono hb h.1, allBelow_mono hb h.2⟩
  | .loopK .., h => ⟨by have := h.1; omega, by have := h.2.1; omega, allBelow_mono hb h.2.2⟩
  | .loopT .., h => ⟨by have := h.1; omega, allBelow_mono hb h.2⟩

theorem allBelow_mulK_iff {b d a b' : ℕ} (hb : 9 ≤ b) (hd : d < b) : AllBelow b (mulK d a b') ↔ True :=
  iff_true_intro fun p hp => by rcases mulKC_dst d a b' p hp with h | h <;> omega

theorem allBelow_invK_iff {b d a : ℕ} (hb : 12 ≤ b) (hd : d < b) : AllBelow b (invK d a) ↔ True :=
  iff_true_intro fun p hp => by rcases invKC_dst d a p hp with h | h <;> omega

theorem allBelow_wtabNIR (N tb : ℕ) : AllBelow 187 (wtabNIR N tb) := by
  simp (disch := decide) only [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, AllBelow,
    allBelow_mulK_iff (show 9 ≤ 187 by decide), allBelow_invK_iff (show 12 ≤ 187 by decide), List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Prim.dst, rTr, rLv, rN3, rC3, uI, rTa, rN2, rC2, fG, fU, fW, fH,
    fAl, fN, uT1, rAH, cTmp]
  decide

theorem allBelow_bflyNIR (N ℓ tb : ℕ) : AllBelow 187 (bflyNIR N ℓ tb) := by
  simp (disch := decide) only [bflyNIR, lvlNStep, levelNIR, pairNBody, pairPs, alphaNIR, alphaScanBit, arithIR, addK,
    AllBelow, allBelow_mulK_iff (show 9 ≤ 187 by decide), allBelow_invK_iff (show 12 ≤ 187 by decide), List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Prim.dst, rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX, uT2, rBs,
    rAL, rAH, rA0, rBit, uI, rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp]
  decide

theorem allBelow_fwdNIR (N ℓ tb : ℕ) : AllBelow 187 (fwdNIR N ℓ tb) := by
  simp (disch := decide) only [fwdNIR, fStepN, fPreN, flevelNIR, fpairNBody, pairPs, alphaNIR, alphaScanBit, farithIR,
    addK, AllBelow, allBelow_mulK_iff (show 9 ≤ 187 by decide), allBelow_invK_iff (show 12 ≤ 187 by decide), List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq_or_imp, forall_eq, Prim.dst, rLv, rTr, rN3, rC3, rQ, rP2, rN1, rC1, uT1, uX,
    uT2, rBs, rAL, rAH, rA0, rBit, uI, rTa, rN2, rC2, fAl, fG, fU, fW, fH, fT, fN, cTmp, rKf, rTbf]
  decide

theorem allBelow_treeIR (N ℓ B : ℕ) : ∀ h, AllBelow 208 (treeIR N ℓ B h)
  | 0 => fun p hp => by simp at hp
  | h + 1 => by
    refine ⟨allBelow_treeIR N ℓ B h, ?_⟩
    simp (disch := decide) only [tLevelIR, parentBody, copyBody, prodBody, AllBelow,
      allBelow_mulK_iff (show 9 ≤ 208 by decide), allBelow_invK_iff (show 12 ≤ 208 by decide), List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, Prim.dst, zA, zB, zC, zD, zE, zT, zU, zV, zW, zP, zC1, zN1, zC2,
      zN2, rA0, cTmp]
    have b1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_bflyNIR N (h + 1) (tbA B))
    have f1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_fwdNIR N (h + 2) (tbA B))
    simp only [b1, f1, and_true, true_and]
    decide

theorem allBelow_lamIR (N ℓ m B : ℕ) : AllBelow 208 (lamIR N ℓ m B) := by
  refine ⟨allBelow_mono (by decide) (allBelow_wtabNIR N _), ?_, ?_, allBelow_treeIR N ℓ B ℓ, ?_⟩
  all_goals simp (disch := decide) only [leavesIR, leafBody, dummiesIR, dummyBody, invsIR, invBody, AllBelow,
    allBelow_invK_iff (show 12 ≤ 208 by decide),
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, Prim.dst, zA, zB, zC,
    zD, zT, zU, zW, zI, zC1, zN1, cTmp]
  all_goals decide

theorem allBelow_laneIR (N ℓ m B : ℕ) : AllBelow 208 (laneIR N ℓ m B) := by
  have b1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_bflyNIR N ℓ (tbA B))
  have b2 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_bflyNIR N (ℓ + 1) (tbA B))
  have f1 := allBelow_mono (show 187 ≤ 208 by decide) (allBelow_fwdNIR N (ℓ + 1) (tbA B))
  simp (disch := decide) only [laneIR, zeroGIR, zeroBodyG, synIR, synBody, corrIR, cosIR, cosBody, AllBelow,
    allBelow_mulK_iff (show 9 ≤ 208 by decide), allBelow_invK_iff (show 12 ≤ 208 by decide), List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Prim.dst, b1, b2, f1, and_true, false_implies, implies_true, true_and, zA, zB, zC, zD, zE,
    zT, zU, zV, zW, zI, zK, zS0, zS1, zC1, zN1, rA0, cTmp]
  decide

/-- **`lamIR` writes no register `≥ 208`.** -/
theorem nw_lamIR (N ℓ m B : ℕ) {r : ℕ} (hr : 208 ≤ r) : ¬ Writes (lamIR N ℓ m B) r :=
  nw_of_allBelow hr (allBelow_lamIR N ℓ m B)

/-- **`laneIR` writes no register `≥ 208`.** -/
theorem nw_laneIR (N ℓ m B : ℕ) {r : ℕ} (hr : 208 ≤ r) : ¬ Writes (laneIR N ℓ m B) r :=
  nw_of_allBelow hr (allBelow_laneIR N ℓ m B)

end Lvm6.FD

end ScopeLvm6FDNw

section ScopeSubfield32Machine




set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.Machine
open RecursionFast Lvm.X Lvm6.FD

/-- Apply one elementary binary change of coordinates, using registers 7–8 as workspace. -/
def shearCode (r : Nat) (g : Shear) : List Prim :=
  [.const 7 (toWord g.bit), .op .shr 8 r 7, .op .and 8 8 cOne,
   .const 7 (toWord g.targets), .op .mul 8 8 7, .op .xor r r 8]

def basisCode (r : Nat) : List Shear → XIR
  | [] => .blk []
  | g :: gs => .seq (.blk (shearCode r g)) (basisCode r gs)

theorem shear_word (g : Shear) (hk : g.bit < 64) (n : Nat) (hn : n < 2^64) :
    XOp.xor.eval (toWord n) (XOp.mul.eval
      (XOp.and.eval (XOp.shr.eval (toWord n) (toWord g.bit)) 1)
      (toWord g.targets)) = toWord (g.run n) := by
  rw [shr_toWord hn hk, and_one_toWord ((Nat.div_le_self _ _).trans_lt hn), bit_eq]
  cases h : n.testBit g.bit <;> simp [h, Shear.run, XOp.eval, toWord, BitVec.ofNat_xor]

theorem shear_sem (r : Nat) (hr : 8 < r) (hr' : r < 256) (g : Shear) (hk : g.bit < 64)
    (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (.blk (shearCode r g)) s).M r = toWord (g.run (rd s.M r).toNat) := by
  have hz : 256 ≤ s.M.size := hM.1
  have hc : rd s.M 0 = 1 := hM.2 0 (by decide)
  have hr0 : r ≠ cOne := by simp only [cOne]; omega
  have h7 : (7 : Nat) ≠ cOne := by decide
  have h8 : (8 : Nat) ≠ cOne := by decide
  rw [semBlk]
  simp (disch := first | decide | (try simp only [size_set]); omega) only
    [shearCode, runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne, hc, cOne]
  simpa only [toWord, BitVec.ofNat_toNat, BitVec.setWidth_eq] using shear_word g hk (rd s.M r).toNat (rd s.M r).isLt

theorem shear_wf (r : Nat) (hr : 8 < r) (g : Shear) : WF (.blk (shearCode r g)) := by
  simp [WF, shearCode, Prim.dst]; omega

theorem basis_wf (r : Nat) (hr : 8 < r) : ∀ gs, WF (basisCode r gs)
  | [] => by simp [basisCode, WF]
  | g::gs => ⟨shear_wf r hr g, basis_wf r hr gs⟩

theorem basis_sem (r : Nat) (hr : 8 < r) (hr' : r < 256) (gs : List Shear)
    (hgs : ∀ g ∈ gs, g.Good ∧ g.bit < 64) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (basisCode r gs) s).M r = toWord (change gs (rd s.M r).toNat) := by
  induction gs generalizing s with
  | nil => simp [basisCode, change, semBlk, runPrims, toWord]
  | cons g gs ih =>
    rw [basisCode, semXIR_seq, ih (fun h hh => hgs h (by simp [hh]))
      _ (inv_sem I (shear_wf r hr g) hM), shear_sem r hr hr' g (hgs g (by simp)).2 I s hM,
      toNat_toWord ((g.bounded (hgs g (by simp)).1) (rd s.M r).isLt)]
    rfl

theorem basis_no_write (r q : Nat) (hr : q ≠ r) (h1 : q ≠ 7) (h2 : q ≠ 8) :
    ∀ gs, ¬ Writes (basisCode r gs) q
  | [] => by simp [basisCode, Writes]
  | g::gs => by
    simp [basisCode, Writes, shearCode, Prim.dst, hr.symm, h1.symm, h2.symm,
      hr, h1, h2, basis_no_write r q hr h1 h2 gs]

theorem basis_cost (r t : Nat) : ∀ gs, cost (basisCode r gs) t = 12*gs.length + 1
  | [] => rfl
  | g::gs => by simp [basisCode, cost, shearCode, blkSteps, basis_cost r t gs]; omega

theorem basis_size (r : Nat) : ∀ gs, sizeIR (basisCode r gs) = 12*gs.length + 1
  | [] => rfl
  | g::gs => by simp [basisCode, sizeIR, shearCode, blkSteps, basis_size r gs]; omega


theorem basis_low (r : Nat) (hr : r < regs) : ∀ gs, Lo (basisCode r gs)
  | [] => by simp [basisCode, Lo]
  | g::gs => by simp [basisCode, Lo, shearCode, Prim.dst, regs, basis_low r hr gs]; exact hr

theorem basis_get (r q : Nat) (hr : 8 < r) (hq : q < regs) (hqr : q ≠ r) (h1 : q ≠ 7)
    (h2 : q ≠ 8) (gs : List Shear) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (basisCode r gs) s).M q = rd s.M q :=
  frame I _ s (basis_wf r hr gs) hM q hq (basis_no_write r q hqr h1 h2 gs)

theorem gates_bounded : ∀ g ∈ gates, g.Good ∧ g.bit < 64 := by
  have e : gates.all (fun g => decide (g.bit < 64)) = true := by decide
  exact fun g hg => ⟨gates_good g hg, of_decide_eq_true (List.all_eq_true.mp e g hg)⟩

end Lvm6.Subfield32.Machine

end ScopeSubfield32Machine
