-- Shape B (`A3b`, `M = 21` / `M_32 = 22`): the shape-B descent program and its structural obligations.
-- Three levels of fold `[6, 4, 4]` (`ht = [26, 26, 25]`, `κ = [16, 12, 8]`, `occ = [32, 32, 32]`),
-- `5 + 3 + 2` group split (`L0: [2×8, 1×16, 1×32, 1×64, 1×100]`, `L1: [2×8, 1×16, 1×32]`, `L2: [2×8, 2×32]`),
-- level-0 map copying lanes `46..49` (`STREAM_A` and `STREAM_B`) to `colB6 + m * 2^16`.
import Lvm6XBTr0
import Lvm6XNode
import Lvm6FXBInd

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

theorem dB_eq (i : ℕ) : dB i = XGB.dD i := by
  unfold dB XGB.dD rndB XGB.rndD
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem dB_le : dB 0 + 3 ≤ 2 ^ XGB.ht6 0 := by decide +kernel

/-- A group of level 0 at Shape B: `nr` rounds of `n` columns, the builder's lane bound `K`. -/
def grpB0 (nr n K : ℕ) : GroupX :=
  ⟨sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K,
    ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0), nr, n, dB 0 + 3⟩

/-- **Level 0's groups at Shape B**: 5 groups covering 6 rounds (`[2×8, 1×16, 1×32, 1×64, 1×128]`). -/
def gsB0 : List GroupX := [grpB0 2 8 4, grpB0 1 16 8, grpB0 1 32 16, grpB0 1 64 32, grpB0 1 128 64]

/-- **The 3 levels at Shape B**: level 0 glues level 1's 32 columns and expands the 32-u64 committed rows
(`64` packed `u32` lanes) with six folds; levels 1–2 are `XGB.LvD F`. -/
def LvB (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0MB (XGB.kapD 1) 4 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0) (XGB.ht6 0) (XGB.wB6 0)
      (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0), gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩
  | i + 1 => XGB.LvD F (i + 1)

/-- Half-slot stride `2^15` (one level-0 lane at `M_32 = 21, c = 6`). -/
def laneStrideB : ℕ := 32768

/-- **`finIRB off src k`**: copy `k` lanes `off .. off + k - 1` of `2^16` words from `src m` to `colB6 + m·2^16`. -/
def finIRB (off : ℕ) (src : ℕ → ℕ) : ℕ → XIR
  | 0 => .blk []
  | k + 1 => .seq (finIRB off src k) (mcpIR laneStrideB (src (off + k)) 1 (colB6 + (off + k) * laneStrideB))

theorem finIRB_part (off : ℕ) (src : ℕ → ℕ) : ∀ k, PartOk (finIRB off src k) (k * (17 + 13 * laneStrideB) + 1)
  | 0 => ⟨by simp [finIRB, WF], by simp [finIRB, NoLoopT], fun _ ↦ by simp [finIRB, outs],
      fun _ ↦ by simp [finIRB, cost, blkSteps]⟩
  | k + 1 => by
    have ih := finIRB_part off src k
    refine ⟨⟨ih.wf, wf_mcpIR ..⟩, ⟨ih.noLoopT, noLoopT_mcpIR ..⟩, fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [finIRB, outs, ih.outs, outs_mcpIR, Nat.add_zero]
    · have h1 := ih.cost t
      simp only [finIRB, cost, cost_mcpIR _ _ _ _ t (show laneStrideB < 2 ^ 64 by simp only [laneStrideB]; norm_num)]
      nlinarith

theorem sizeIR_finIRB (off : ℕ) (src : ℕ → ℕ) : ∀ k, sizeIR (finIRB off src k) = 1 + 31 * k
  | 0 => rfl
  | k + 1 => by
    simp only [finIRB, sizeIR, sizeIR_finIRB off src k]
    rw [show sizeIR (mcpIR laneStrideB (src (off + k)) 1 (colB6 + (off + k) * laneStrideB)) = 30 from rfl]
    ring

theorem finIRB_sem (I : Array Word) (off N : ℕ) (src : ℕ → ℕ)
    (hsrc : ∀ m, off ≤ m → m < off + N → regs ≤ src m ∧ src m + laneStrideB < 2 ^ 64 ∧
      (src m + laneStrideB ≤ colB6 + off * laneStrideB ∨ colB6 + (off + N) * laneStrideB ≤ src m)) :
    ∀ k ≤ N, ∀ s : St, Inv s.M → colB6 + (off + N) * laneStrideB ≤ s.M.size →
      colB6 + (off + N) * laneStrideB < 2 ^ 64 →
      (∀ m, off ≤ m → m < off + k → ∀ r < laneStrideB,
        rd (semXIR I (finIRB off src k) s).M (colB6 + m * laneStrideB + r) = rd s.M (src m + r)) ∧
      (∀ x, regs ≤ x → (x < colB6 + off * laneStrideB ∨ colB6 + (off + k) * laneStrideB ≤ x) →
        rd (semXIR I (finIRB off src k) s).M x = rd s.M x) ∧
      Inv (semXIR I (finIRB off src k) s).M ∧ (semXIR I (finIRB off src k) s).o = s.o
  | 0, _, s, hM, _, _ => by
    have e : semXIR I (finIRB off src 0) s = s := by simp [finIRB, semXIR, runPrims]
    rw [e]
    exact ⟨fun _ h1 h2 ↦ absurd h2 (by omega), fun _ _ _ ↦ rfl, hM, rfl⟩
  | k + 1, hk, s, hM, hsz, h64 => by
    obtain ⟨a1, a2, a3, a4⟩ := finIRB_sem I off N src hsrc k (by omega) s hM hsz h64
    obtain ⟨r1, r2, r3⟩ := hsrc (off + k) (by omega) (by omega)
    have z1 := size_sem I (finIRB off src k) s
    have eS : laneStrideB = 32768 := rfl
    have eC : colB6 = 67108864 := rfl
    have hreg : regs = 256 := rfl
    have hk1 : (off + k) * laneStrideB + laneStrideB ≤ (off + N) * laneStrideB := by
      have := Nat.mul_le_mul_right laneStrideB (show off + (k + 1) ≤ off + N by omega)
      rw [show off + (k + 1) = (off + k) + 1 by omega, Nat.add_mul, Nat.one_mul] at this
      exact this
    simp only [finIRB, semXIR_seq]
    generalize semXIR I (finIRB off src k) s = s1 at a1 a2 a3 a4 z1
    obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s1 a3 (n := laneStrideB) (src := src (off + k)) (str := 1)
      (dst := colB6 + (off + k) * laneStrideB) (by rw [eS]; norm_num) (by omega) (by norm_num) (by omega)
      (by omega) (by omega) (fun i _ ↦ by
        rcases r3 with h | h
        · left; have : off * laneStrideB ≤ (off + k) * laneStrideB := Nat.mul_le_mul_right _ (by omega); omega
        · right; omega) (fun i _ ↦ by omega)
    have c4 := sem_o I (mcpIR laneStrideB (src (off + k)) 1 (colB6 + (off + k) * laneStrideB)) s1 (hasOut_mcpIR _ _ _ _)
    refine ⟨fun m hm1 hm2 r hr ↦ ?_, fun x hx hxo ↦ ?_, c3, c4.trans a4⟩
    · rcases (show m < off + k ∨ m = off + k by omega) with hm | rfl
      · have hmk : (m + 1) * laneStrideB ≤ (off + k) * laneStrideB := Nat.mul_le_mul_right _ hm
        rw [Nat.add_mul, Nat.one_mul] at hmk
        rw [c2 _ (by omega) (Or.inl (by omega)), a1 m hm1 hm r hr]
      · rw [c1 r hr, Nat.one_mul, a2 _ (by omega) (by
          rcases r3 with h | h
          · left; omega
          · right
            have : (off + k) * laneStrideB ≤ (off + N) * laneStrideB := Nat.mul_le_mul_right _ (by omega)
            omega)]
    · have hkm : (off + (k + 1)) * laneStrideB = (off + k) * laneStrideB + laneStrideB := by
        rw [show off + (k + 1) = (off + k) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have ho1 : off * laneStrideB ≤ (off + k) * laneStrideB := Nat.mul_le_mul_right _ (by omega)
      rw [c2 x hx (hxo.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (by rw [hkm] at h; omega))),
        a2 x hx (hxo.elim Or.inl (fun h ↦ Or.inr (by rw [hkm] at h; omega)))]

/-- **The level-0 map at Shape B (`T0-3L-S6D4-Mid`)**: copies ONLY the 4 `STREAM` lanes `58..61` of `2^15` words from level 0's
real column `2 * m` into `colB6 + m * 2^15` (100% disjoint from `tB6 = 70,057,984`). -/
def finXB : XIR := finIRB 58 (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 4

/-- **The shape-B descent**: levels 2 down to 0, then the level-0 map. -/
def descB (F : FrontA) : XIR := XGB.descX6 (LvB F) finXB

/-! ## Parts -/

theorem finXB_part : PartOk finXB XGB.finCap := by
  obtain ⟨a, b, c, d⟩ := finIRB_part 58 (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 4
  exact ⟨a, b, c, fun t ↦ (d t).trans (by simp only [laneStrideB, XGB.finCap]; norm_num)⟩

/-! ## Obligations and Level 0's layout at Shape B (`T0-3L-S6D4-Mid`) -/

/-- **The shape-B descent's structural obligations** (within `245 T`, leaving `> 36 T` for `frontAllBC`). -/
structure DescOkGB (descB : XIR) : Prop where
  wf : WF descB
  noLoopT : NoLoopT descB
  outs : ∀ t, outs descB t = 0
  cost : ∀ t, cost descB t ≤ 245000000000000

/-- **Level 0's layout facts**: the 32-u64 rows fit below `bfD 0 0`, the tables lie below
the builder's, the 128 columns and the level-0 map's slots `58..61` lie below `2^36`, and the map's
slots clear the rows. -/
theorem layoutB0 :
    XGB.wB6 0 + 32 * 2 ^ 25 ≤ XGB.bfD 0 0 ∧
    XGB.tbD 0 + 2 * rndB 0 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * rndB 0 + 1 < XGB.BD 0 ∧
    XGB.colBD 0 + XGB.strD 0 * 128 ≤ 2 ^ 36 ∧
    colB6 + 62 * laneStrideB ≤ XGB.wB6 0 ∧
    2 ^ (4 + XGB.kapD 1) + rndB 0 ≤ XGB.strD 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Lvm6.XB
