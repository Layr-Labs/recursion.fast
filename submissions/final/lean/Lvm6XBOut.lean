-- Shape B extractor output (`T0-3L-S6D4-Mid`, `M_32 = 21`, `1-SP`):
-- Copy 0 (`Pure4` via `Lvm6Inner4Out.child4OutIR pure4OutSpec`) unpacked from `q32` lanes `58, 59`
-- (`tBA = colB6 + 58 * 2^15`) into `tB6`, and
-- Copy 1 (`Leaf4` via `Lvm6Inner4Out.child4OutIR leaf4OutSpec`) unpacked from `q32` lanes `60, 61`
-- (`tBB = colB6 + 60 * 2^15`) into `tB6`. Zero legacy 3L / SmallCaps / LeafQ imports!
import Lvm6Inner4Out
import Lvm6NodeBCopy
import PackedBundle0208
import Lvm6TowerBridge

/-!
# The node witness of Step-16 `1-SP` (`T0-3L-S6D4-Mid`, `M_32 = 21`)

* **`halfStrideB = 32768 = 2^15`**, **`tBA = colB6 + 58 * 2^15 = 69,009,408`**,
  **`tBB = colB6 + 60 * 2^15 = 69,074,944`**, **`sBInner4 = tB6 + 15 * 2^11 = 70,088,704`**.
* **`unpackIR src dst`**: unpacks `32,768` `K`-words from `65,536` `GF(2^32)` words (`q0 + g * q1`).
* **`childB0`, `childB1`, `witOfB`**: directly aliased to `Lvm6.NodeB.{childB0, childB1, witOfB}`.
* **`HeapHoldsB M q32`**: heap holds lanes `58..61` of `q32` at `colB6 + w`.
* **`nodeOutIRB`**: emits `1`, `c'`, `leafStmt h n`, unpacks `tBA → tB6` + `child4OutIR pure4OutSpec`,
  unpacks `tBB → tB6` + `child4OutIR leaf4OutSpec`.
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm6.X Lvm6.Tower32
open Lvm6.Inner4Ary (planPure4_t7 planLeaf4_t8)
open Lvm6.Inner4Ary.Link4 (reassemble4 bodyTo4 contrib4 sibs4Of)
open Lvm6.Inner4Ary.Out

/-! ## The layout (`T0-3L-S6D4-Mid`, `M_32 = 21`: `q32` lanes `58..61` hold `STREAM_0` and `STREAM_1`) -/

/-- Half-slot stride `2^15` (`32,768` words). -/
def halfStrideB : ℕ := 32768

/-- `STREAM_0` (`Pure4`) in `q32` (lanes `58, 59`): `colB6 + 58 * 2^15 = 69,009,408`. -/
def tBA : ℕ := 69009408

/-- `STREAM_1` (`Leaf4`) in `q32` (lanes `60, 61`): `colB6 + 60 * 2^15 = 69,074,944`. -/
def tBB : ℕ := 69074944

/-- Signature offset inside unpacked `tB6`: `tB6 + 15 * 2^11 = 70,088,704` (same for both copies). -/
def sBInner4 : ℕ := 70088704

theorem tBA_eq : tBA = colB6 + 58 * halfStrideB := rfl
theorem tBB_eq : tBB = colB6 + 60 * halfStrideB := rfl
theorem sBInner4_eq : sBInner4 = tB6 + 15 * 2 ^ 11 := rfl

/-! ## `unpackIR`: reconstruct `32,768` `K`-words (`q0 + g * q1`) from `65,536` `GF(2^32)` words -/

/-- Registers for `unpackIR` (`10..16`, disjoint from `cOne = 0`, `cTmp = 4`, `mulKC` scratch `5..8`). -/
def uSr : ℕ := 10
def uDs : ℕ := 11
def uV0 : ℕ := 12
def uV1 : ℕ := 13
def uG  : ℕ := 14
def uC  : ℕ := 15
def uN  : ℕ := 16

/-- One unpacked `K`-word: `q0 := M[uSr]`, `uSr += 1`, `q1 := M[uSr]`, `uSr += 1`,
`M[uDs] := q0 + g * q1`, `uDs += 1`. -/
def unpackBody : XIR :=
  .seq (.load uV0 uSr)
  (.seq (.blk [.op .add uSr uSr cOne])
  (.seq (.load uV1 uSr)
  (.seq (.blk (mulKC uV1 uG uV1 ++ [.op .xor uV0 uV0 uV1, .op .add uSr uSr cOne]))
  (.seq (.store uDs uV0)
        (.blk [.op .add uDs uDs cOne])))))

/-- Unpack `32,768` `K`-words from `65,536` `GF(2^32)` words at `src` into `dst`. -/
def unpackIR (src dst : ℕ) : XIR :=
  .seq (.blk [.const uSr (toWord src), .const uDs (toWord dst), .const uG (toWord 2),
              .const uN (toWord halfStrideB)])
       (.loopK uC uN (toWord halfStrideB) unpackBody)

theorem wf_unpackBody : WF unpackBody := by
  simp +decide [unpackBody, mulKC, redC, WF, uSr, uDs, uV0, uV1, uG, cOne]

theorem wf_unpackIR (src dst : ℕ) : WF (unpackIR src dst) := by
  refine ⟨by simp +decide [WF, Prim.dst, uSr, uDs, uG, uN],
    ⟨by decide, by decide, by decide⟩, by decide, ?_, wf_unpackBody⟩
  simp +decide [unpackBody, mulKC, redC, Writes, uSr, uDs, uV0, uV1, uG, uC, cOne]

theorem noLoopT_unpackIR (src dst : ℕ) : NoLoopT (unpackIR src dst) := by
  simp [unpackIR, unpackBody, NoLoopT]

theorem hasOut_unpackIR (src dst : ℕ) : hasOut (unpackIR src dst) = false := by
  simp [unpackIR, unpackBody, hasOut]

theorem outs_unpackIR (src dst t : ℕ) : outs (unpackIR src dst) t = 0 := by
  simp [unpackIR, unpackBody, outs]

theorem sizeIR_unpackIR (src dst : ℕ) : sizeIR (unpackIR src dst) = 50 := by
  simp only [unpackIR, unpackBody, mulKC, redC, sizeIR, blkSteps, List.length_append, List.length_cons,
    List.length_nil]
  norm_num

theorem cost_unpackIR (src dst t : ℕ) : cost (unpackIR src dst) t = 16 + 33 * halfStrideB := by
  simp only [unpackIR, unpackBody, mulKC, redC, cost, blkSteps, List.length_append, List.length_cons,
    List.length_nil, toNat_toWord (show halfStrideB < 2 ^ 64 by decide)]
  norm_num
  ring

private theorem wK_two_eq_g : wK (toWord 2) = LeanVM.Parameters.g := by
  decide

/-- Semantics of `unpackIR`: `M'[dst + j] = (wK M[src + 2j] + g * wK M[src + 2j + 1]).toBitVec`
for `j < 32,768`, preserving the heap outside `[dst, dst + 32,768)`. -/
theorem unpackIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {src dst : ℕ}
    (hsrcr : regs ≤ src) (hsrc64 : src + 2 * halfStrideB < 2 ^ 64)
    (hdstr : regs ≤ dst) (hdst64 : dst + halfStrideB < 2 ^ 64) (hdsz : dst + halfStrideB ≤ s.M.size)
    (hdis : dst + halfStrideB ≤ src ∨ src + 2 * halfStrideB ≤ dst) :
    let s' := semXIR I (unpackIR src dst) s
    (∀ j < halfStrideB, rd s'.M (dst + j) = (wK (rd s.M (src + 2 * j)) + LeanVM.Parameters.g * wK (rd s.M (src + 2 * j + 1))).toBitVec) ∧
    (∀ x, regs ≤ x → (x < dst ∨ dst + halfStrideB ≤ x) → rd s'.M x = rd s.M x) ∧
    Inv s'.M ∧ s'.o = s.o := by
  intro s'
  have ho : s'.o = s.o := sem_o I _ s (hasOut_unpackIR src dst)
  suffices H :
      (∀ j < halfStrideB, rd s'.M (dst + j) = (wK (rd s.M (src + 2 * j)) + LeanVM.Parameters.g * wK (rd s.M (src + 2 * j + 1))).toBitVec) ∧
      (∀ x, regs ≤ x → (x < dst ∨ dst + halfStrideB ≤ x) → rd s'.M x = rd s.M x) ∧
      Inv s'.M by
    exact ⟨H.1, H.2.1, H.2.2, ho⟩
  have hs := hM.1
  simp only [regs] at hs hsrcr hdstr
  simp only [s', unpackIR, semXIR_seq]
  set pre : XIR := .blk [.const uSr (toWord src), .const uDs (toWord dst), .const uG (toWord 2),
                          .const uN (toWord halfStrideB)]
  have wpre : WF pre := by simp +decide [pre, WF, Prim.dst, uSr, uDs, uG, uN]
  have hM0 : Inv (semXIR I pre s).M := inv_sem I wpre hM
  have z0 : (semXIR I pre s).M.size = s.M.size := size_sem I pre s
  have hpre : rd (semXIR I pre s).M uSr = toWord src ∧ rd (semXIR I pre s).M uDs = toWord dst ∧
      rd (semXIR I pre s).M uG = toWord 2 ∧ rd (semXIR I pre s).M uN = toWord halfStrideB ∧
      ∀ x, regs ≤ x → rd (semXIR I pre s).M x = rd s.M x := by
    simp only [pre, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, uSr, uDs, uG, uN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, uSr, uDs, uG, uN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, uSr, uDs, uG, uN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, uSr, uDs, uG, uN]; omega))
        only [rd_set_self]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [uSr, uDs, uG, uN]; omega)) only [rd_set_ne]
  obtain ⟨rSr0, rDs0, rG0, rN0, hH0⟩ := hpre
  generalize semXIR I pre s = s0 at hM0 z0 rSr0 rDs0 rG0 rN0 hH0
  let P : ℕ → St → Prop := fun j t =>
    Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M uSr = toWord (src + 2 * j) ∧
    rd t.M uDs = toWord (dst + j) ∧ rd t.M uG = toWord 2 ∧
    (∀ k < j, rd t.M (dst + k) =
      (wK (rd s.M (src + 2 * k)) + LeanVM.Parameters.g * wK (rd s.M (src + 2 * k + 1))).toBitVec) ∧
    (∀ x, regs ≤ x → (x < dst ∨ dst + j ≤ x) → rd t.M x = rd s.M x)
  have hE : ∀ i, i ≠ uC → i ≠ cTmp → rd (entryK uC uN (toWord halfStrideB) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK uC uN (toWord halfStrideB) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by rw [size_entryK, z0], ?_, ?_, ?_,
      fun k hk => absurd hk (Nat.not_lt_zero _), fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), rSr0, Nat.mul_zero, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), rDs0, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), rG0]
    · simp only [regs] at hx
      rw [hE _ (by simp only [uC]; omega) (by simp only [cTmp]; omega), hH0 x (by simp only [regs]; omega)]
  have hstep : ∀ j t, j < halfStrideB → P j t → P (j + 1) (decS uC (semXIR I unpackBody t)) := by
    rintro j t hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
    have ht := i1.1
    have h1 : rd t.M cOne = 1 := i1.2 0 (by decide)
    simp only [regs] at ht
    rw [unpackBody, semXIR_seq]
    obtain ⟨l0a, l0b, l0i⟩ := load_sem I t i1 (d := uV0) (p := uSr) (x := src + 2 * j) (by decide) (by decide) i3
      (by omega)
    have z1 : (semXIR I (.load uV0 uSr) t).M.size = s.M.size := (size_sem ..).trans i2
    generalize semXIR I (.load uV0 uSr) t = t1 at l0a l0b l0i z1
    rw [semXIR_seq]
    have w2 : WF (.blk [.op .add uSr uSr cOne]) := by simp +decide [WF]
    have i2' : Inv (semXIR I (.blk [.op .add uSr uSr cOne]) t1).M := inv_sem I w2 l0i
    have z2 : (semXIR I (.blk [.op .add uSr uSr cOne]) t1).M.size = s.M.size := (size_sem ..).trans z1
    have h2Sr : rd (semXIR I (.blk [.op .add uSr uSr cOne]) t1).M uSr = toWord (src + 2 * j + 1) := by
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := l0i.1; simp only [uSr, regs] at *; omega),
        l0b uSr (by decide), i3, l0b cOne (by decide), h1, add_one_toWord]
    have h2fr : ∀ y, y ≠ uSr → rd (semXIR I (.blk [.op .add uSr uSr cOne]) t1).M y = rd t1.M y := fun y hy =>
      rd_blk_of_not_dst I _ t1 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact hy.symm)
    generalize semXIR I (.blk [.op .add uSr uSr cOne]) t1 = t2 at i2' z2 h2Sr h2fr
    rw [semXIR_seq]
    obtain ⟨l1a, l1b, l1i⟩ := load_sem I t2 i2' (d := uV1) (p := uSr) (x := src + 2 * j + 1) (by decide) (by decide)
      h2Sr (by omega)
    have z3 : (semXIR I (.load uV1 uSr) t2).M.size = s.M.size := (size_sem ..).trans z2
    generalize semXIR I (.load uV1 uSr) t2 = t3 at l1a l1b l1i z3
    have h3V0 : rd t3.M uV0 = rd s.M (src + 2 * j) := by
      rw [l1b uV0 (by decide), h2fr uV0 (by decide), l0a, i7 _ (by simp only [regs]; omega) (by omega)]
    have h3V1 : rd t3.M uV1 = rd s.M (src + 2 * j + 1) := by
      rw [l1a, h2fr _ (by simp only [uSr]; omega), l0b _ (by simp only [uV0]; omega),
        i7 _ (by simp only [regs]; omega) (by omega)]
    have h3G : rd t3.M uG = toWord 2 := by
      rw [l1b uG (by decide), h2fr uG (by decide), l0b uG (by decide), i5]
    have h3Ds : rd t3.M uDs = toWord (dst + j) := by
      rw [l1b uDs (by decide), h2fr uDs (by decide), l0b uDs (by decide), i4]
    have h3Sr : rd t3.M uSr = toWord (src + 2 * j + 1) := by
      rw [l1b uSr (by decide), h2Sr]
    have h3H : ∀ x, regs ≤ x → rd t3.M x = rd t.M x := fun x hx => by
      simp only [regs] at hx
      rw [l1b x (by simp only [uV1]; omega), h2fr x (by simp only [uSr]; omega), l0b x (by simp only [uV0]; omega)]
    rw [semXIR_seq]
    set blk4 : List Prim := mulKC uV1 uG uV1 ++ [.op .xor uV0 uV0 uV1, .op .add uSr uSr cOne]
    have w4 : WF (.blk blk4) := by
      simp +decide [blk4, mulKC, redC, WF, Prim.dst, uV1, uG, uV0, uSr, cOne]
    have i4' : Inv (semXIR I (.blk blk4) t3).M := inv_sem I w4 l1i
    have z4 : (semXIR I (.blk blk4) t3).M.size = s.M.size := (size_sem ..).trans z3
    have h4step : semXIR I (.blk blk4) t3 =
        ⟨runPrims [.op .xor uV0 uV0 uV1, .op .add uSr uSr cOne] (runPrims (mulKC uV1 uG uV1) t3.M), t3.o⟩ := by
      simp only [blk4, semXIR, runPrims_append]
    have hmInv : Inv (runPrims (mulKC uV1 uG uV1) t3.M) := mulKC_inv uV1 uG uV1 (by decide) l1i
    have hmV1 : rdK (runPrims (mulKC uV1 uG uV1) t3.M) uV1 = LeanVM.Parameters.g * wK (rd s.M (src + 2 * j + 1)) := by
      rw [mulKC_spec l1i (by decide) (by decide) (by decide) (by decide), rdK, rdK, h3G, h3V1, wK_two_eq_g]
    have hmFr : ∀ y, (y < 5 ∨ 9 ≤ y) → y ≠ uV1 → rd (runPrims (mulKC uV1 uG uV1) t3.M) y = rd t3.M y :=
      fun y hy1 hy2 => mulKC_frame uV1 uG uV1 hy1 hy2 t3.M
    generalize semXIR I (.blk blk4) t3 = t4 at i4' z4 h4step
    generalize runPrims (mulKC uV1 uG uV1) t3.M = M1 at h4step hmInv hmV1 hmFr
    have h4V0 : rd t4.M uV0 =
        (wK (rd s.M (src + 2 * j)) + LeanVM.Parameters.g * wK (rd s.M (src + 2 * j + 1))).toBitVec := by
      rw [h4step]; dsimp only [runPrims, List.foldl, Prim.run]
      have hszm : regs ≤ M1.size := hmInv.1
      rw [rd_set_ne (by decide), rd_set_self (by simp only [regs, uV0] at *; omega)]
      simp only [XOp.eval]
      rw [hmFr uV0 (by decide) (by decide), h3V0]
      rw [← BF64.toBitVec_ofBitVec (rd s.M (src + 2 * j) ^^^ rd M1 uV1)]
      exact congrArg BF64.toBitVec (by
        show wK (rd s.M (src + 2 * j) ^^^ rd M1 uV1) = _
        rw [wK_xor]
        exact congrArg (wK (rd s.M (src + 2 * j)) + ·) hmV1)
    have h4Sr : rd t4.M uSr = toWord (src + 2 * (j + 1)) := by
      rw [h4step]; dsimp only [runPrims, List.foldl, Prim.run]
      have hszm : regs ≤ M1.size := hmInv.1
      have h1t3 : rd t3.M cOne = 1 := l1i.2 0 (by decide)
      rw [rd_set_self (by simp only [Array.size_setIfInBounds, regs, uSr] at *; omega),
        rd_set_ne (by decide), rd_set_ne (by decide),
        hmFr uSr (by decide) (by decide), hmFr cOne (by decide) (by decide),
        h3Sr, h1t3, add_one_toWord, show src + 2 * j + 1 + 1 = src + 2 * (j + 1) by omega]
    have h4Ds : rd t4.M uDs = toWord (dst + j) := by
      rw [h4step]; dsimp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), hmFr uDs (by decide) (by decide), h3Ds]
    have h4G : rd t4.M uG = toWord 2 := by
      rw [h4step]; dsimp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), hmFr uG (by decide) (by decide), h3G]
    have h4H : ∀ x, regs ≤ x → rd t4.M x = rd t.M x := fun x hx => by
      rw [h4step]; dsimp only [runPrims, List.foldl, Prim.run]
      simp only [regs] at hx
      rw [rd_set_ne (by simp only [uSr]; omega), rd_set_ne (by simp only [uV0]; omega),
        hmFr x (Or.inr (by omega)) (by simp only [uV1]; omega), h3H x (by simp only [regs]; omega)]
    rw [semXIR_seq]
    obtain ⟨st1, st2, sti⟩ := store_sem I t4 i4' (p := uDs) (v := uV0) (x := dst + j) (by decide) (by decide) h4Ds
      (by simp only [regs]; omega) (by omega) (by rw [z4]; omega)
    have z5 : (semXIR I (.store uDs uV0) t4).M.size = s.M.size := (size_sem ..).trans z4
    generalize semXIR I (.store uDs uV0) t4 = t5 at st1 st2 sti z5
    have w6 : WF (.blk [.op .add uDs uDs cOne]) := by simp +decide [WF]
    have i6' : Inv (semXIR I (.blk [.op .add uDs uDs cOne]) t5).M := inv_sem I w6 sti
    have z6 : (semXIR I (.blk [.op .add uDs uDs cOne]) t5).M.size = s.M.size := (size_sem ..).trans z5
    have h6Ds : rd (semXIR I (.blk [.op .add uDs uDs cOne]) t5).M uDs = toWord (dst + (j + 1)) := by
      have h1t5 : rd t5.M cOne = 1 := sti.2 0 (by decide)
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := sti.1; simp only [uDs, regs] at *; omega),
        st2 uDs (by simp only [uDs]; omega) (by decide), h4Ds,
        h1t5, add_one_toWord, Nat.add_assoc]
    have h6fr : ∀ y, y ≠ uDs → rd (semXIR I (.blk [.op .add uDs uDs cOne]) t5).M y = rd t5.M y := fun y hy =>
      rd_blk_of_not_dst I _ t5 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact hy.symm)
    generalize semXIR I (.blk [.op .add uDs uDs cOne]) t5 = t6 at i6' z6 h6Ds h6fr
    have hd : ∀ x, x ≠ uC → rd (decS uC t6).M x = rd t6.M x := fun x hx => rd_decS (Ne.symm hx) _
    refine ⟨inv_decS i6' (by decide), by rw [size_decS, z6], ?_, ?_, ?_, fun k hk => ?_, fun x hx hxo => ?_⟩
    · rw [hd _ (by decide), h6fr _ (by decide), st2 uSr (by simp only [uSr]; omega) (by decide), h4Sr]
    · rw [hd _ (by decide), h6Ds]
    · rw [hd _ (by decide), h6fr _ (by decide), st2 uG (by simp only [uG]; omega) (by decide), h4G]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [hd _ (by simp only [uC]; omega), h6fr _ (by simp only [uDs]; omega),
          st2 _ (by omega) (by simp only [cTmp]; omega), h4H _ (by simp only [regs]; omega), i6 k hk]
      · rw [hd _ (by simp only [uC]; omega), h6fr _ (by simp only [uDs]; omega), st1, h4V0]
    · simp only [regs] at hx
      rw [hd _ (by simp only [uC]; omega), h6fr _ (by simp only [uDs]; omega),
        st2 _ (by omega) (by simp only [cTmp]; omega), h4H _ (by simp only [regs]; omega),
        i7 x (by simp only [regs]; omega) (by omega)]
  obtain ⟨f1, -, -, -, -, f6, f7⟩ := loopK_run I unpackBody P s0 hM0 (c := uC) (n := uN) (K := halfStrideB)
    (by decide) (by decide) (by decide) rN0 (by decide) h0 hstep
  exact ⟨f6, f7, f1⟩

/-! ## The two children and the shape-B witness (`Lvm6.NodeB`) -/

/-- **Copy 0 (`Pure4`)** of a `GF(2^32)` Step-16 stack `q32`. -/
abbrev childB0 (q32 : Stack) : Signed := Lvm6.NodeB.childB0 q32

/-- **Copy 1 (`Leaf4`)** of a `GF(2^32)` Step-16 stack `q32`. -/
abbrev childB1 (q32 : Stack) : Signed := Lvm6.NodeB.childB1 q32

/-- **The Step-16 witness of a `GF(2^32)` stack `q32`**: `c'` (`Pure4`) and `leafStmt h n` (`Leaf4`). -/
abbrev witOfB (x : Hdr) (q32 : Stack) : Wit := Lvm6.NodeB.witOfB x q32

private theorem readEntries_len_and_bound (B : List UInt8) :
    ∀ (o : ℕ) (ls : List ℕ),
      (Lvm.QLink.readEntries B o ls).length = ls.length ∧
      ∀ e ∈ Lvm.QLink.readEntries B o ls, ∃ len ∈ ls, e.1.size ≤ len
  | _, [] => ⟨rfl, fun _ h => by simp [Lvm.QLink.readEntries] at h⟩
  | o, len :: ls => by
    obtain ⟨hl, hb⟩ := readEntries_len_and_bound B (o + 40 + len) ls
    refine ⟨by simp [Lvm.QLink.readEntries, hl], fun e he => ?_⟩
    simp only [Lvm.QLink.readEntries, List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨len, by simp, ?_⟩
      show (((B.drop (o + 8)).take len).toArray).size ≤ len
      rw [List.size_toArray, List.length_take]
      exact Nat.min_le_left _ _
    · obtain ⟨l', hl', hsz⟩ := hb e he
      exact ⟨l', by simp [hl'], hsz⟩

private theorem sibs4Of_length_le (q : ByteArray) (slot : ℕ) : (sibs4Of q slot).length ≤ 96 := by
  unfold sibs4Of
  dsimp only
  split <;>
    simp only [List.length_append, List.length_take] <;>
    omega

private theorem contrib4_length_le (tr : Trace) (i : ℕ) (e : Lvm6.Q.PE6)
    (hBound : ∀ x ∈ tr, x.1.size < 2 ^ 32) :
    (contrib4 tr i e).length ≤ 2 ^ 32 := by
  have hq : (Lvm.Replay.bl (Lvm.Replay.qOf tr i)).length < 2 ^ 32 := by
    change (Lvm.Replay.qOf tr i).size < 2 ^ 32
    unfold Lvm.Replay.qOf
    by_cases hi : i < tr.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hBound _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]
      decide
  cases e with
  | mk k len =>
    cases k with
    | q0 => simp [contrib4]
    | fs _ _ => simp only [contrib4, List.length_drop]; omega
    | seed => simp only [contrib4, List.length_drop]; omega
    | leaf => simp only [contrib4]; omega
    | node pd sh h lvl _ =>
      have hs := sibs4Of_length_le (Lvm.Replay.qOf tr i) (Lvm6.Q.posOf tr pd sh h / 2 ^ lvl)
      simpa only [contrib4] using hs.trans (by decide)

private theorem bodyTo4_length_le (tr : Trace) (P : List Lvm6.Q.PE6)
    (hBound : ∀ x ∈ tr, x.1.size < 2 ^ 32) :
    (bodyTo4 tr P P.length).length ≤ P.length * 2 ^ 32 := by
  unfold bodyTo4
  rw [List.length_flatMap]
  have hle : ∀ l : List ℕ, (l.map fun i => (contrib4 tr i (P.getD i default)).length).sum ≤ l.length * 2 ^ 32 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      have hc := contrib4_length_le tr a (P.getD a default) hBound
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  simpa using hle (List.range P.length)

private theorem sigAt'_fits (f : ℕ → Lvm.FK) (b : ℕ) :
    (Lvm.QSig.sigAt' f b).idx < 2 ^ 64 ∧
    (Lvm.QSig.sigAt' f b).ots.length = wotsLen ∧
    (Lvm.QSig.sigAt' f b).path.length = sigHeight := by
  refine ⟨?_, by simp [Lvm.QSig.sigAt'], by simp [Lvm.QSig.sigAt']⟩
  exact BitVec.isLt _

private theorem child4_fits_of_plan {P : List Lvm6.Q.PE6} (hLen : P.length < 2 ^ 16)
    (hMax : P.all (fun e => decide (e.len < 2 ^ 32)) = true)
    (ws : List Word) (f : ℕ → Lvm.FK) (b : ℕ) :
    let tr := Lvm6.Q.decode6 P ws
    Signed.Fits ⟨reassemble4 P tr, tr, Lvm.QSig.sigAt' f b⟩ := by
  intro tr
  obtain ⟨hTrLen, hTrB⟩ := readEntries_len_and_bound (wordsBytes ws) 1 (P.map Lvm6.Q.PE6.len)
  have hTrSize : ∀ e ∈ tr, e.1.size < 2 ^ 32 := fun e he => by
    obtain ⟨len, hmem, hle⟩ := hTrB e he
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hmem
    have hlt := of_decide_eq_true (List.all_eq_true.mp hMax pe hpe)
    omega
  have hBody := bodyTo4_length_le tr P hTrSize
  obtain ⟨s1, s2, s3⟩ := sigAt'_fits f b
  refine ⟨?_, ?_, fun e he => (hTrSize e he).trans (by decide), s1, s2, s3⟩
  · change (bodyTo4 tr P P.length).length < 2 ^ 64
    have hmul : P.length * 2 ^ 32 < 2 ^ 16 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hLen (by decide)
    omega
  · change tr.length < 2 ^ 64
    rw [show tr.length = P.length by simpa [tr, Lvm6.Q.decode6] using hTrLen]
    omega

private theorem planPure4_bounds :
    planPure4_t7.length < 2 ^ 16 ∧ planPure4_t7.all (fun e => decide (e.len < 2 ^ 32)) = true := by
  decide +kernel

private theorem planLeaf4_bounds :
    planLeaf4_t8.length < 2 ^ 16 ∧ planLeaf4_t8.all (fun e => decide (e.len < 2 ^ 32)) = true := by
  decide +kernel

theorem childB0_fits (q32 : Stack) : (childB0 q32).Fits :=
  child4_fits_of_plan planPure4_bounds.1 planPure4_bounds.2 _ _ _

theorem childB1_fits (q32 : Stack) : (childB1 q32).Fits :=
  child4_fits_of_plan planLeaf4_bounds.1 planLeaf4_bounds.2 _ _ _

/-- **The Step-16 witness fits the output format.** -/
theorem fits_witOfB (x : Hdr) (q32 : Stack) : (witOfB x q32).Fits := ⟨childB0_fits q32, childB1_fits q32⟩

/-! ## The program (`nodeOutIRB`) -/

/-- **The Step-16 node witness's output**: tag `1`, `c'`, `leafStmt h n`,
unpack Copy 0 (`tBA → tB6`) + `child4OutIR pure4OutSpec`,
unpack Copy 1 (`tBB → tB6`) + `child4OutIR leaf4OutSpec`. -/
def nodeOutIRB : XIR :=
  .seq (emit6IR (toWord 1))
  (.seq (tcp6IR 12 4)
  (.seq (leafStmtIR 8 7)
  (.seq (unpackIR tBA tB6)
  (.seq (child4OutIR pure4OutSpec tB6 sBInner4)
  (.seq (unpackIR tBB tB6)
        (child4OutIR leaf4OutSpec tB6 sBInner4))))))

theorem wf_nodeOutIRB : WF nodeOutIRB :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIR _ _, wf_unpackIR _ _,
    wf_child4OutIR plan4OutOk_pure4 tB6 sBInner4, wf_unpackIR _ _,
    wf_child4OutIR plan4OutOk_leaf4 tB6 sBInner4⟩

theorem noLoopT_nodeOutIRB : NoLoopT nodeOutIRB :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIR _ _,
    noLoopT_unpackIR _ _, noLoopT_child4OutIR _ _ _, noLoopT_unpackIR _ _,
    noLoopT_child4OutIR _ _ _⟩

theorem cost_nodeOutIRB_le (t : ℕ) : cost nodeOutIRB t ≤ 20000000 := by
  have hp := (pure4Out_caps tB6 sBInner4 t).2.2
  have hl := (leaf4Out_caps tB6 sBInner4 t).2.2
  have hu1 := cost_unpackIR tBA tB6 t
  have hu2 := cost_unpackIR tBB tB6 t
  have et : cost (tcp6IR 12 4) t ≤ 100 := by
    simp only [tcp6IR, tcp6Body, cost, blkSteps, List.length_cons, List.length_nil]
    decide
  have ea : cost (leafStmtIR 8 7) t ≤ 1000000 := by
    rw [cost_leafStmtIR]; decide
  have e1 : cost (emit6IR (toWord 1)) t ≤ 10 := by
    simp only [emit6IR, cost, blkSteps, List.length_cons, List.length_nil]; decide
  simp only [nodeOutIRB, cost, hu1, hu2, halfStrideB]
  omega

theorem outs_nodeOutIRB (t : ℕ) : outs nodeOutIRB t ≤ 210000 := by
  have hp := (pure4Out_caps tB6 sBInner4 t).2.1
  have hl := (leaf4Out_caps tB6 sBInner4 t).2.1
  have ot : outs (tcp6IR 12 4) t = 4 := by
    simp only [tcp6IR, tcp6Body, outs]; decide
  have oh : outs (leafStmtIR 8 7) t = 4 := outs_leafStmtIR 8 7 t
  simp only [nodeOutIRB, outs, emit6IR, outs_unpackIR, ot, oh, Nat.zero_add]
  omega

theorem sizeIR_nodeOutIRB_le : sizeIR nodeOutIRB ≤ 55000 := by
  have hp := (pure4Out_caps tB6 sBInner4 0).1
  have hl := (leaf4Out_caps tB6 sBInner4 0).1
  have h1 : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h2 : sizeIR (tcp6IR 12 4) ≤ 100 := by decide
  have h3 : sizeIR (leafStmtIR 8 7) ≤ 12000 := by rw [sizeIR_leafStmtIR]; decide
  have hu1 := sizeIR_unpackIR tBA tB6
  have hu2 := sizeIR_unpackIR tBB tB6
  simp only [nodeOutIRB, sizeIR, hu1, hu2]
  omega

/-! ## Semantics -/

attribute [local irreducible] semXIR

/-- Helper: unpacked word `j` from `rd M` at base `src`. -/
def unpackRd (M : Mem) (src j : ℕ) : Word :=
  (wK (rd M (src + 2 * j)) + LeanVM.Parameters.g * wK (rd M (src + 2 * j + 1))).toBitVec

/-- **`nodeOutIRB_sem`**: on a tape with `n` at word 7, `h` at words 8–11 and `c'` at words 12–15, appends
the node witness's words (`Pure4` Copy 0 from `tBA` and `Leaf4` Copy 1 from `tBB`). -/
theorem nodeOutIRB_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hroom : tB6 + halfStrideB ≤ s.M.size) (c' h : Digest) (n : ℕ)
    (hc : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2 ^ 64) :
    (semXIR I nodeOutIRB s).o.toList = s.o.toList ++ witWords (.node c' (leafStmt h n)
      (let tr0 := readTrace6 (blkLens pure4OutSpec.trBlks) (unpackRd s.M tBA)
       ⟨reassemble4 planPure4_t7 tr0, tr0, sigOf (unpackRd s.M tBA) (15 * 2 ^ 11)⟩)
      (let tr1 := readTrace6 (blkLens leaf4OutSpec.trBlks) (unpackRd s.M tBB)
       ⟨reassemble4 planLeaf4_t8 tr1, tr1, sigOf (unpackRd s.M tBB) (15 * 2 ^ 11)⟩)) := by
  simp only [nodeOutIRB, semXIR_seq]
  -- 1. Tag `1`
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have z1 := size_sem I (emit6IR (toWord 1)) s
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 z1 g1
  -- 2. `c'`
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 12) (n := 4) (by norm_num)
  have z2 := size_sem I (tcp6IR 12 4) s1
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 12 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢; omega) (by simp only [oP6, regs] at hx ⊢; omega)
      (by simp only [oN6, regs] at hx ⊢; omega) (by simp only [oC6, regs] at hx ⊢; omega)
      (by simp only [cTmp, regs] at hx ⊢; omega)
  generalize semXIR I (tcp6IR 12 4) s1 = s2 at e2 i2 z2 g2
  -- 3. `leafStmt h n`
  obtain ⟨e3, g3⟩ := leafStmtIR_sem I s2 i2 h n hh hn hn64 (by norm_num) (by norm_num)
  have i3 := inv_sem I (wf_leafStmtIR 8 7) i2
  have z3 := size_sem I (leafStmtIR 8 7) s2
  generalize semXIR I (leafStmtIR 8 7) s2 = s3 at e3 i3 z3 g3
  have G3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx => (g3 x hx).trans ((g2 x hx).trans (g1 x hx))
  have hsz3 : tB6 + halfStrideB ≤ s3.M.size := by rw [z3, z2, z1]; exact hroom
  -- 4. Unpack Copy 0 (`tBA → tB6`)
  obtain ⟨u4a, u4b, i4, o4⟩ := unpackIR_sem I s3 i3 (src := tBA) (dst := tB6)
    (by decide) (by decide) (by decide) (by decide) hsz3 (Or.inr (by decide))
  have z4 := size_sem I (unpackIR tBA tB6) s3
  generalize semXIR I (unpackIR tBA tB6) s3 = s4 at u4a u4b i4 o4 z4
  -- 5. Emit Copy 0 (`child4OutIR pure4OutSpec tB6 sBInner4`)
  obtain ⟨e5, g5, i5⟩ := child4OutIR_sem I plan4OutOk_pure4 s4 i4 (tB := tB6) (sB := sBInner4)
    (by decide) (by decide) (by decide) (by decide)
  have z5 := size_sem I (child4OutIR pure4OutSpec tB6 sBInner4) s4
  generalize semXIR I (child4OutIR pure4OutSpec tB6 sBInner4) s4 = s5 at e5 g5 i5 z5
  have hAeq :
      let tr4 := readTrace6 (blkLens pure4OutSpec.trBlks) (fun u => rd s4.M (tB6 + u))
      (⟨reassemble4 planPure4_t7 tr4, tr4, sigOf (rd s4.M) sBInner4⟩ : Signed) =
      let tr0 := readTrace6 (blkLens pure4OutSpec.trBlks) (unpackRd s.M tBA)
      ⟨reassemble4 planPure4_t7 tr0, tr0, sigOf (unpackRd s.M tBA) (15 * 2 ^ 11)⟩ := by
    have hrw : ∀ j < halfStrideB, rd s4.M (tB6 + j) = unpackRd s.M tBA j := fun j hj => by
      rw [u4a j hj]; unfold unpackRd
      rw [G3 _ (by simp only [regs, tBA]; omega), G3 _ (by simp only [regs, tBA]; omega)]
    have htrEq : readTrace6 (blkLens pure4OutSpec.trBlks) (fun u => rd s4.M (tB6 + u)) =
        readTrace6 (blkLens pure4OutSpec.trBlks) (unpackRd s.M tBA) :=
      readTrace6_congr _ fun j hj => hrw j (by
        have hTot : 6 + lanesOf (blkLens pure4OutSpec.trBlks) = 19758 :=
          (plan4OutFacts_of_ok plan4OutOk_pure4).hTot
        simp only [halfStrideB] at hj ⊢; omega)
    have hsigEq : sigOf (rd s4.M) sBInner4 = sigOf (unpackRd s.M tBA) (15 * 2 ^ 11) :=
      sigOf_congr fun j hj => by
        rw [show sBInner4 + j = tB6 + (15 * 2 ^ 11 + j) by simp only [sBInner4, tB6]; omega]
        exact hrw _ (by simp only [halfStrideB]; omega)
    dsimp only
    rw [htrEq, hsigEq]
  -- 6. Unpack Copy 1 (`tBB → tB6`)
  obtain ⟨u6a, -, i6, o6⟩ := unpackIR_sem I s5 i5 (src := tBB) (dst := tB6)
    (by decide) (by decide) (by decide) (by decide) (by rw [z5, z4]; exact hsz3) (Or.inr (by decide))
  have z6 := size_sem I (unpackIR tBB tB6) s5
  generalize semXIR I (unpackIR tBB tB6) s5 = s6 at u6a i6 o6 z6
  -- 7. Emit Copy 1 (`child4OutIR leaf4OutSpec tB6 sBInner4`)
  obtain ⟨e7, -, -⟩ := child4OutIR_sem I plan4OutOk_leaf4 s6 i6 (tB := tB6) (sB := sBInner4)
    (by decide) (by decide) (by decide) (by decide)
  have hBeq :
      let tr6 := readTrace6 (blkLens leaf4OutSpec.trBlks) (fun u => rd s6.M (tB6 + u))
      (⟨reassemble4 planLeaf4_t8 tr6, tr6, sigOf (rd s6.M) sBInner4⟩ : Signed) =
      let tr1 := readTrace6 (blkLens leaf4OutSpec.trBlks) (unpackRd s.M tBB)
      ⟨reassemble4 planLeaf4_t8 tr1, tr1, sigOf (unpackRd s.M tBB) (15 * 2 ^ 11)⟩ := by
    have G5B : ∀ k < 2 * halfStrideB, rd s5.M (tBB + k) = rd s.M (tBB + k) := fun k hk => by
      rw [g5 _ (by simp only [regs, tBB]; omega),
        u4b _ (by simp only [regs, tBB]; omega) (Or.inl (by simp only [tBB, tB6, halfStrideB] at hk ⊢; omega)),
        G3 _ (by simp only [regs, tBB]; omega)]
    have hrw : ∀ j < halfStrideB, rd s6.M (tB6 + j) = unpackRd s.M tBB j := fun j hj => by
      rw [u6a j hj]; unfold unpackRd
      rw [G5B (2 * j) (by simp only [halfStrideB] at hj ⊢; omega),
          Nat.add_assoc, G5B (2 * j + 1) (by simp only [halfStrideB] at hj ⊢; omega), ← Nat.add_assoc]
    have htrEq : readTrace6 (blkLens leaf4OutSpec.trBlks) (fun u => rd s6.M (tB6 + u)) =
        readTrace6 (blkLens leaf4OutSpec.trBlks) (unpackRd s.M tBB) :=
      readTrace6_congr _ fun j hj => hrw j (by
        have hTot : 6 + lanesOf (blkLens leaf4OutSpec.trBlks) = 27024 :=
          (plan4OutFacts_of_ok plan4OutOk_leaf4).hTot
        simp only [halfStrideB] at hj ⊢; omega)
    have hsigEq : sigOf (rd s6.M) sBInner4 = sigOf (unpackRd s.M tBB) (15 * 2 ^ 11) :=
      sigOf_congr fun j hj => by
        rw [show sBInner4 + j = tB6 + (15 * 2 ^ 11 + j) by simp only [sBInner4, tB6]; omega]
        exact hrw _ (by simp only [halfStrideB]; omega)
    dsimp only
    rw [htrEq, hsigEq]
  rw [e7, o6, e5, o4, e3, e2, e1, hc, hAeq, hBeq]
  simp only [witWords, List.append_assoc, List.cons_append, List.nil_append]

/-! ## From the heap to the witness (`T0-3L-S6D4-Mid`, lanes `58..61` of `q32`) -/

/-- **The heap holds lanes `58..61` of `q32`** (`STREAM_0` and `STREAM_1`) at `colB6 + w`. -/
def HeapHoldsB (M : Mem) (q32 : Stack) : Prop :=
  ∀ w, 58 * halfStrideB ≤ w → w < 62 * halfStrideB → rd M (colB6 + w) = stW q32 w

private theorem unpackRd_eq_stW_unpack {M : Mem} {q32 : Stack} (hH : HeapHoldsB M q32)
    {slot src : ℕ} (hslot : slot = 29 ∨ slot = 30) (hsrc : src = colB6 + 2 * slot * halfStrideB)
    {j : ℕ} (hj : j < halfStrideB) :
    unpackRd M src j = stW (unpackStack32 q32) (slot * halfStrideB + j) := by
  subst hsrc
  unfold unpackRd
  have h0 : rd M (colB6 + 2 * slot * halfStrideB + 2 * j) = stW q32 (2 * (slot * halfStrideB + j)) := by
    rw [Nat.add_assoc, show 2 * slot * halfStrideB + 2 * j = 2 * (slot * halfStrideB + j) by ring]
    exact hH _ (by rcases hslot with rfl | rfl <;> simp only [halfStrideB] at hj ⊢ <;> omega)
      (by rcases hslot with rfl | rfl <;> simp only [halfStrideB] at hj ⊢ <;> omega)
  have h1 : rd M (colB6 + 2 * slot * halfStrideB + 2 * j + 1) = stW q32 (2 * (slot * halfStrideB + j) + 1) := by
    rw [Nat.add_assoc, Nat.add_assoc,
      show 2 * slot * halfStrideB + (2 * j + 1) = 2 * (slot * halfStrideB + j) + 1 by ring]
    exact hH _ (by rcases hslot with rfl | rfl <;> simp only [halfStrideB] at hj ⊢ <;> omega)
      (by rcases hslot with rfl | rfl <;> simp only [halfStrideB] at hj ⊢ <;> omega)
  rw [h0, h1]
  simp only [stW, wK, unpackStack32]
  have hlane : ∀ a : LeanVM.Parameters.K, BF64.ofBitVec a.lane.toBitVec = a := fun a => by
    change BF64.ofBitVec a.toBitVec = a
    exact BF64.ofBitVec_toBitVec a
  rw [hlane, hlane]
  rfl

/-- **The output's witness is the stack's (`Lvm6.NodeB.witOfB`).** -/
theorem out_witOfB {M : Mem} {q32 : Stack} (hH : HeapHoldsB M q32) (x : Hdr) :
    Wit.node x.c' (leafStmt x.h x.n.toNat)
      (let tr0 := readTrace6 (blkLens pure4OutSpec.trBlks) (unpackRd M tBA)
       ⟨reassemble4 planPure4_t7 tr0, tr0, sigOf (unpackRd M tBA) (15 * 2 ^ 11)⟩)
      (let tr1 := readTrace6 (blkLens leaf4OutSpec.trBlks) (unpackRd M tBB)
       ⟨reassemble4 planLeaf4_t8 tr1, tr1, sigOf (unpackRd M tBB) (15 * 2 ^ 11)⟩) =
    witOfB x q32 := by
  have hA :
      (let tr0 := readTrace6 (blkLens pure4OutSpec.trBlks) (unpackRd M tBA)
       (⟨reassemble4 planPure4_t7 tr0, tr0, sigOf (unpackRd M tBA) (15 * 2 ^ 11)⟩ : Signed)) = childB0 q32 := by
    let W0 : ℕ → Word := fun j =>
      if j < 19771 then BF64.toBitVec (unpackStack32 q32 (29 * 2 ^ 15 + j)) else BF64.toBitVec 0
    have htr : readTrace6 (blkLens pure4OutSpec.trBlks) (unpackRd M tBA) =
        Lvm6.Q.decode6 planPure4_t7 (Lvm6.NodeB.wsB0 q32) := by
      have hW0 : Lvm6.NodeB.wsB0 q32 = (List.range (2 ^ 15)).map W0 := rfl
      rw [hW0, decode6_pure4_eq W0]
      refine readTrace6_congr _ fun j hj => ?_
      have hTot : 6 + lanesOf (blkLens pure4OutSpec.trBlks) = 19758 :=
        (plan4OutFacts_of_ok plan4OutOk_pure4).hTot
      have hj1 : j < 19771 := by omega
      have hj2 : j < halfStrideB := by simp only [halfStrideB]; omega
      rw [show tBA = colB6 + 2 * 29 * halfStrideB by decide, unpackRd_eq_stW_unpack hH (Or.inl rfl) rfl hj2]
      simp only [W0, hj1, ↓reduceIte, stW, halfStrideB]
      rfl
    have hsig : sigOf (unpackRd M tBA) (15 * 2 ^ 11) = Lvm6.NodeB.sigB0 q32 := by
      refine sigOf_eq_sigAt4 (v := fun a => Lvm.FK.ofBF64 (unpackStack32 q32 (479 * 2 ^ 11 + (a - Lvm6.Inner4Ary.sigI4.sg))))
        (W := unpackRd M tBA) (a := Lvm6.Inner4Ary.sigI4.sg) (b := 15 * 2 ^ 11) fun t ht => ?_
      have h1 : 15 * 2 ^ 11 + t < halfStrideB := by simp only [halfStrideB]; omega
      rw [show tBA = colB6 + 2 * 29 * halfStrideB by decide, unpackRd_eq_stW_unpack hH (Or.inl rfl) rfl h1, Nat.add_sub_cancel_left]
      have hidx : 479 * 2 ^ 11 + t = 29 * halfStrideB + (15 * 2 ^ 11 + t) := by simp only [halfStrideB]; omega
      rw [hidx]
      rfl
    dsimp only
    rw [htr, hsig]
    rfl
  have hB :
      (let tr1 := readTrace6 (blkLens leaf4OutSpec.trBlks) (unpackRd M tBB)
       (⟨reassemble4 planLeaf4_t8 tr1, tr1, sigOf (unpackRd M tBB) (15 * 2 ^ 11)⟩ : Signed)) = childB1 q32 := by
    let W1 : ℕ → Word := fun j =>
      if j < 27072 then BF64.toBitVec (unpackStack32 q32 (30 * 2 ^ 15 + j)) else BF64.toBitVec 0
    have htr : readTrace6 (blkLens leaf4OutSpec.trBlks) (unpackRd M tBB) =
        Lvm6.Q.decode6 planLeaf4_t8 (Lvm6.NodeB.wsB1 q32) := by
      have hW1 : Lvm6.NodeB.wsB1 q32 = (List.range (2 ^ 15)).map W1 := rfl
      rw [hW1, decode6_leaf4_eq W1]
      refine readTrace6_congr _ fun j hj => ?_
      have hTot : 6 + lanesOf (blkLens leaf4OutSpec.trBlks) = 27024 :=
        (plan4OutFacts_of_ok plan4OutOk_leaf4).hTot
      have hj1 : j < 27072 := by omega
      have hj2 : j < halfStrideB := by simp only [halfStrideB]; omega
      rw [show tBB = colB6 + 2 * 30 * halfStrideB by decide, unpackRd_eq_stW_unpack hH (Or.inr rfl) rfl hj2]
      simp only [W1, hj1, ↓reduceIte, stW, halfStrideB]
      rfl
    have hsig : sigOf (unpackRd M tBB) (15 * 2 ^ 11) = Lvm6.NodeB.sigB1 q32 := by
      refine sigOf_eq_sigAt4 (v := fun a => Lvm.FK.ofBF64 (unpackStack32 q32 (495 * 2 ^ 11 + (a - Lvm6.Inner4Ary.sigI4.sg))))
        (W := unpackRd M tBB) (a := Lvm6.Inner4Ary.sigI4.sg) (b := 15 * 2 ^ 11) fun t ht => ?_
      have h1 : 15 * 2 ^ 11 + t < halfStrideB := by simp only [halfStrideB]; omega
      rw [show tBB = colB6 + 2 * 30 * halfStrideB by decide, unpackRd_eq_stW_unpack hH (Or.inr rfl) rfl h1, Nat.add_sub_cancel_left]
      have hidx : 495 * 2 ^ 11 + t = 30 * halfStrideB + (15 * 2 ^ 11 + t) := by simp only [halfStrideB]; omega
      rw [hidx]
      rfl
    dsimp only
    rw [htr, hsig]
    rfl
  rw [hA, hB]
  rfl

/-- The shape-B witness's words (`decodeWit` reads it back). -/
theorem decodeWit_witOfB (x : Hdr) (q32 : Stack) : decodeWit (witWords (witOfB x q32)) = some (witOfB x q32) :=
  decodeWit_witWords _ (fits_witOfB x q32)

end Lvm6.XB
