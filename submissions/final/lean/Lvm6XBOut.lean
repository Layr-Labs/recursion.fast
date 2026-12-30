-- Shape B extractor output (`T0-3L-S6D4-Mid`, `M_32 = 21`, `1-SP`):
-- Copy 0 (`Pure4` via `Lvm6Inner4Out.child4OutIR pure4OutSpec`) unpacked from `q32` lanes `58, 59`
-- (`tBA = colB6 + 58 * 2^15`) into `tB6`, and
-- Copy 1 (`Leaf4` via `Lvm6Inner4Out.child4OutIR leaf4OutSpec`) unpacked from `q32` lanes `60, 61`
-- (`tBB = colB6 + 60 * 2^15`) into `tB6`. Zero legacy 3L / SmallCaps / LeafQ imports!
import Lvm6Inner4Out
import Lvm6NodeBThm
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

/-- **The Step-16 witness of a `GF(2^32)` stack `q32`**: `c'` (`Pure4`) and `leafStmt h n` (`Leaf4`). -/
abbrev witOfB (x : Hdr) (q32 : Stack) : Wit := Lvm6.NodeB.witOfB x q32

/-! ## Semantics -/

attribute [local irreducible] semXIR

/-- Helper: unpacked word `j` from `rd M` at base `src`. -/
def unpackRd (M : Mem) (src j : ℕ) : Word :=
  (wK (rd M (src + 2 * j)) + LeanVM.Parameters.g * wK (rd M (src + 2 * j + 1))).toBitVec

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

end Lvm6.XB
