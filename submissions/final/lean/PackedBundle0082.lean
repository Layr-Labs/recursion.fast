import PackedBundle0046
import LvmMPXNtt

section ScopeLvmXCopy
-- WP-13b: heap copies of the decoder (new; the loop-by-invariant proofs follow LvmXAgree's, i.e.
-- rf-k/submissions/flock-recursive/lean/FRXAgree.lean@8bff272b `scanIR_sem`, and FRXRead.lean `copyLoop`).

-- (GOLF2: 2 declarations that `certified` does not use moved verbatim to `LvmXCopyOff`, outside its import closure.)

/-!
# Strided copies, zero fills, the message reorder

* `mcpLoop n`: `n` words `M[dst + i] := M[src + str·i]` from the pointers `ySr`, `yDs` and the
  stride `yStr`; `mcpIR n src str dst` sets them (`mcpIR_sem`). The decoder copies `f₁`'s
  coordinate `c` (`str = 3`) before the forward NTT, and the rows into message order.
* `zeroIR n dst`: `n` zero words (`zeroIR_sem`), the forward NTT's zero padding.
* `rowsIR oB mB`: row `l` of the message (`mB + l·2^13 + v`) from row `63 − l` of the decoded leaf
  words (`oB + (63 − l)·2^13 + v`) (`rowsIR_sem`).

Registers `64 … 74`.
-/

namespace Lvm.X

open RecursionFast

attribute [local irreducible] entryK storeM

/-- Source pointer. -/ def ySr : ℕ := 64
/-- Destination pointer. -/ def yDs : ℕ := 65
/-- Stride. -/ def yStr : ℕ := 66
/-- A word. -/ def yV : ℕ := 67
/-- The inner counter. -/ def yC : ℕ := 68
/-- Its count. -/ def yN : ℕ := 69
/-! ## The programs -/

/-- One word: `M[yDs] := M[ySr]`, `ySr += yStr`, `yDs += 1`. -/
def mcpBody : XIR :=
  .seq (.load yV ySr) (.seq (.store yDs yV) (.blk [.op .add ySr ySr yStr, .op .add yDs yDs cOne]))

/-- `n` words from the pointers in `ySr`, `yDs`, `yStr`. -/
def mcpLoop (n : ℕ) : XIR := .seq (.blk [.const yN (toWord n)]) (.loopK yC yN (toWord n) mcpBody)

/-- **The strided copy** `M[dst + i] := M[src + str·i]`, `i < n`. -/
def mcpIR (n src str dst : ℕ) : XIR :=
  .seq (.blk [.const ySr (toWord src), .const yStr (toWord str), .const yDs (toWord dst)])
    (mcpLoop n)

/-- One zero word: `M[yDs] := 0`, `yDs += 1` (`yV` holds `0`). -/
def zeroBody : XIR := .seq (.store yDs yV) (.blk [.op .add yDs yDs cOne])

/-- **The zero fill** of `[dst, dst + n)`. -/
def zeroIR (n dst : ℕ) : XIR :=
  .seq (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)])
    (.loopK yC yN (toWord n) zeroBody)

/-! ## Well formed, no tape loop, no output, cost -/

theorem wf_mcpIR (n src str dst : ℕ) : WF (mcpIR n src str dst) := by
  simp +decide [mcpIR, mcpLoop, mcpBody, WF, Writes, Prim.dst, ySr, yDs, yStr, yV, yC, yN, cTmp,
    regs]

theorem wf_zeroIR (n dst : ℕ) : WF (zeroIR n dst) := by
  simp +decide [zeroIR, zeroBody, WF, Writes, Prim.dst, yDs, yV, yC, yN, cTmp, regs]

theorem noLoopT_mcpIR (n src str dst : ℕ) : NoLoopT (mcpIR n src str dst) := by
  simp [mcpIR, mcpLoop, mcpBody, NoLoopT]

theorem noLoopT_zeroIR (n dst : ℕ) : NoLoopT (zeroIR n dst) := by
  simp [zeroIR, zeroBody, NoLoopT]

theorem outs_mcpIR (n src str dst t : ℕ) : outs (mcpIR n src str dst) t = 0 := by
  simp [mcpIR, mcpLoop, mcpBody, outs]

theorem outs_zeroIR (n dst t : ℕ) : outs (zeroIR n dst) t = 0 := by
  simp [zeroIR, zeroBody, outs]

theorem cost_mcpIR (n src str dst t : ℕ) (hn : n < 2 ^ 64) :
    cost (mcpIR n src str dst) t = 16 + 13 * n := by
  simp only [mcpIR, mcpLoop, mcpBody, cost, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hn]
  norm_num; ring

theorem cost_zeroIR (n dst t : ℕ) (hn : n < 2 ^ 64) : cost (zeroIR n dst) t = 14 + 9 * n := by
  simp only [zeroIR, zeroBody, cost, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hn]
  norm_num; ring

/-! ## Semantics -/

/-- **One copied word**: `M[d] := M[a]`, `ySr := a + k`, `yDs := d + 1`. -/
theorem mcpBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {a d k : ℕ} (ha2 : a + k < 2 ^ 64)
    (hd : regs ≤ d) (hd2 : d + 1 < 2 ^ 64) (hds : d < s.M.size)
    (hS : rd s.M ySr = toWord a) (hD : rd s.M yDs = toWord d) (hK : rd s.M yStr = toWord k) :
    rd (semXIR I mcpBody s).M d = rd s.M a ∧
    rd (semXIR I mcpBody s).M ySr = toWord (a + k) ∧
    rd (semXIR I mcpBody s).M yDs = toWord (d + 1) ∧
    (∀ r, r ≠ yV → r ≠ ySr → r ≠ yDs → r ≠ cTmp → r ≠ d → rd (semXIR I mcpBody s).M r = rd s.M r) ∧
    Inv (semXIR I mcpBody s).M := by
  have hs := hM.1
  simp only [regs] at hs hd
  rw [mcpBody, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := yV) (p := ySr) (by decide) (by decide) hS
    (by (clear * - ha2; omega))
  have z1 := size_sem I (.load yV ySr) s
  generalize semXIR I (.load yV ySr) s = s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  obtain ⟨c1, c2, hM2⟩ := store_sem I s1 hM1 (p := yDs) (v := yV) (x := d) (by decide) (by decide)
    (by rw [l2 _ (by decide), hD]) (by simp only [regs]; (clear * - hd; omega)) (by (clear * - hd hd2; omega)) (by (clear * - hds z1; omega))
  have z2 := size_sem I (.store yDs yV) s1
  generalize semXIR I (.store yDs yV) s1 = s2 at c1 c2 hM2 z2
  have hdr : ∀ r, r < regs → r ≠ d := fun r hr => by simp only [regs] at hr; (clear * - hd hd2 hr; omega)
  have e2 : ∀ r, r ≠ yV → r ≠ cTmp → r ≠ d → rd s2.M r = rd s.M r := fun r h1 h2 h3 =>
    (c2 r h3 h2).trans (l2 r h1)
  have h1 : rd s2.M cOne = 1 := hM2.2 0 (by decide)
  refine ⟨?_, ?_, ?_, fun r r1 r2 r3 r4 r5 => ?_, inv_sem I (P := .blk [.op .add ySr ySr yStr,
    .op .add yDs yDs cOne]) (by simp +decide [WF, Prim.dst, ySr, yDs]) hM2⟩
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst, ySr, yDs]; (clear * - hd hd2; omega)), c1, l1]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [ySr]; (clear * - hs z1 z2; omega)),
      e2 _ (by decide) (by decide) (hdr _ (by decide)), e2 _ (by decide) (by decide)
        (hdr _ (by decide)), hS, hK, add_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, yDs]; (clear * - hs z1 z2; omega)), rd_set_ne (by decide),
      rd_set_ne (by decide), e2 _ (by decide) (by decide) (hdr _ (by decide)), hD, h1,
      add_one_toWord]
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst]; exact ⟨Ne.symm r2, Ne.symm r3⟩),
      e2 r r1 r4 r5]

/-- The cells and registers the copy loop keeps. -/
def KeepC (r : ℕ) : Prop := r ≠ yV ∧ r ≠ ySr ∧ r ≠ yDs ∧ r ≠ yC ∧ r ≠ yN ∧ r ≠ cTmp

theorem keepC_of_regs {r : ℕ} (h : regs ≤ r) : KeepC r := by
  simp only [KeepC, regs, yV, ySr, yDs, yC, yN, cTmp] at *; (clear * - r h; omega)

/-- **The copy loop**: from `ySr = src`, `yDs = dst`, `yStr = str`, `n` words
`M[dst + i] := M[src + str·i]`; the heap outside `[dst, dst + n)` and the registers outside the
loop's are kept. The source cells must lie outside the destination. -/
theorem mcpLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {n src str dst : ℕ}
    (hn : n < 2 ^ 64) (hsrc2 : src + str * n < 2 ^ 64) (hdst : regs ≤ dst)
    (hdst2 : dst + n < 2 ^ 64) (hdsts : dst + n ≤ s.M.size)
    (hdisj : ∀ i < n, src + str * i < dst ∨ dst + n ≤ src + str * i)
    (hsrcR : ∀ i < n, regs ≤ src + str * i)
    (hS : rd s.M ySr = toWord src) (hD : rd s.M yDs = toWord dst) (hK : rd s.M yStr = toWord str) :
    (∀ i < n, rd (semXIR I (mcpLoop n) s).M (dst + i) = rd s.M (src + str * i)) ∧
    (∀ r, KeepC r → (r < dst ∨ dst + n ≤ r) → rd (semXIR I (mcpLoop n) s).M r = rd s.M r) ∧
    Inv (semXIR I (mcpLoop n) s).M := by
  have hs := hM.1
  simp only [regs] at hs hdst
  rw [mcpLoop, semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const yN (toWord n)]) (by simp +decide [WF, Prim.dst, yN]) hM
  have n0 : rd (semXIR I (.blk [.const yN (toWord n)]) s).M yN = toWord n := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [yN]; (clear * - hs; omega))]
  have k0 : ∀ r, r ≠ yN → rd (semXIR I (.blk [.const yN (toWord n)]) s).M r = rd s.M r :=
    fun r hr => rd_blk_of_not_dst I _ s (by simp [Prim.dst]; exact Ne.symm hr)
  have z0 := size_sem I (.blk [.const yN (toWord n)]) s
  generalize semXIR I (.blk [.const yN (toWord n)]) s = s0 at hM0 n0 k0 z0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M ySr = toWord (src + str * j) ∧ rd s'.M yDs = toWord (dst + j) ∧
    rd s'.M yStr = toWord str ∧ (∀ i < j, rd s'.M (dst + i) = rd s.M (src + str * i)) ∧
    (∀ r, KeepC r → (r < dst ∨ dst + j ≤ r) → rd s'.M r = rd s.M r)
  have hE : ∀ i, i ≠ yC → i ≠ cTmp → rd (entryK yC yN (toWord n) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK yC yN (toWord n) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_, ?_,
      fun i hi => absurd hi (by (clear * - hi; omega)), fun r hr _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hS, Nat.mul_zero, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hD, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hK]
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
      rw [hE _ r4 r6, k0 _ r5]
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS yC (semXIR I mcpBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
    have hsj : src + str * j + str ≤ src + str * n := by
      have := Nat.mul_le_mul_left str (show j + 1 ≤ n by (clear * - hj; omega)); rw [Nat.mul_succ] at this; (clear * - this; omega)
    obtain ⟨b1, b2, b3, b4, hM'⟩ := mcpBody_sem I s' i1 (a := src + str * j) (d := dst + j)
      (k := str) (by (clear * - hsrc2 hsj; omega)) (by simp only [regs]; (clear * - hdst; omega)) (by (clear * - hdst2 hj; omega)) (by (clear * - hdsts z0 h0 hj i2; omega)) i3 i4 i5
    have hd : ∀ x, x ≠ yC → rd (decS yC (semXIR I mcpBody s')).M x =
        rd (semXIR I mcpBody s').M x := fun x hx => rd_decS (Ne.symm hx) _
    refine ⟨inv_decS hM' (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_,
      fun i hi => ?_, fun r hr hr2 => ?_⟩
    · rw [hd _ (by decide), b2, Nat.mul_succ, Nat.add_assoc]
    · rw [hd _ (by decide), b3, Nat.add_assoc]
    · rw [hd _ (by decide), b4 _ (by decide) (by decide) (by decide) (by decide)
        (by simp only [yStr, regs] at *; (clear * - hdst; omega)), i5]
    · have hdx : ∀ x, regs ≤ x → x ≠ yC := fun x hx => by simp only [yC, regs] at *; (clear * - hx; omega)
      rw [hd _ (hdx _ (by simp only [regs]; (clear * - hdst; omega)))]
      by_cases hij : i = j
      · subst hij
        rw [b1, i7 _ (keepC_of_regs (hsrcR i (by (clear * - hj; omega))))
          ((hdisj i hj).imp_right (fun h => by (clear * - hj h; omega)))]
      · have hk := keepC_of_regs (show regs ≤ dst + i by simp only [regs]; (clear * - hdst; omega))
        rw [b4 _ hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.2.2 (by (clear * - hij; omega)), i6 i (by (clear * - hi hij; omega))]
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
      rw [hd _ r4, b4 r r1 r2 r3 r6 (by (clear * - hn hj hr2 r1 r2 r3 r4 r5 r6; omega)), i7 r ⟨r1, r2, r3, r4, r5, r6⟩ (by (clear * - hr2 r1 r2 r3 r4 r5 r6; omega))]
  have hfin := loopK_run I mcpBody P s0 hM0 (c := yC) (n := yN) (K := n) (by decide) (by decide)
    (by decide) n0 hn h0 hstep
  exact ⟨hfin.2.2.2.2.2.1, fun r hr hr2 => hfin.2.2.2.2.2.2 r hr hr2, hfin.1⟩

/-- **The strided copy** (`mcpLoop` with its pointers set). -/
theorem mcpIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {n src str dst : ℕ}
    (hn : n < 2 ^ 64) (hsrc2 : src + str * n < 2 ^ 64) (hstr : str < 2 ^ 64) (hdst : regs ≤ dst)
    (hdst2 : dst + n < 2 ^ 64) (hdsts : dst + n ≤ s.M.size)
    (hdisj : ∀ i < n, src + str * i < dst ∨ dst + n ≤ src + str * i)
    (hsrcR : ∀ i < n, regs ≤ src + str * i) :
    (∀ i < n, rd (semXIR I (mcpIR n src str dst) s).M (dst + i) = rd s.M (src + str * i)) ∧
    (∀ r, regs ≤ r → (r < dst ∨ dst + n ≤ r) → rd (semXIR I (mcpIR n src str dst) s).M r = rd s.M r) ∧
    Inv (semXIR I (mcpIR n src str dst) s).M := by
  have hs := hM.1
  simp only [regs] at hs hdst
  rw [mcpIR, semXIR_seq]
  have w0 : WF (.blk [.const ySr (toWord src), .const yStr (toWord str), .const yDs (toWord dst)]) :=
    by simp +decide [WF, Prim.dst, ySr, yStr, yDs]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const ySr (toWord src), .const yStr (toWord str),
    .const yDs (toWord dst)]) s
  have r0 : rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M ySr = toWord src ∧
      rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M yDs = toWord dst ∧
      rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M yStr = toWord str := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, ySr, yStr, yDs]; (clear * - s I n src str dst hs z0; omega))) only [rd_set_self, rd_set_ne]
  have k0 : ∀ r, regs ≤ r → rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
      .const yDs (toWord dst)]) s).M r = rd s.M r := fun r hr => by
    simp only [regs] at hr
    refine rd_blk_of_not_dst I _ s ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst, ySr, yStr, yDs] <;> (clear * - hr; omega)
  generalize semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
    .const yDs (toWord dst)]) s = s0 at hM0 z0 r0 k0
  obtain ⟨a1, a2, a3⟩ := mcpLoop_sem I s0 hM0 hn hsrc2 (by simp only [regs]; (clear * - hdst; omega)) hdst2 (by (clear * - hdsts z0; omega))
    hdisj hsrcR r0.1 r0.2.1 r0.2.2
  refine ⟨fun i hi => ?_, fun r hr hr2 => ?_, a3⟩
  · rw [a1 i hi, k0 _ (hsrcR i hi)]
  · rw [a2 r (keepC_of_regs hr) hr2, k0 r hr]

/-- **The zero fill** of `[dst, dst + n)`. -/
theorem zeroIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {n dst : ℕ} (hn : n < 2 ^ 64)
    (hdst : regs ≤ dst) (hdst2 : dst + n < 2 ^ 64) (hdsts : dst + n ≤ s.M.size) :
    (∀ i < n, rd (semXIR I (zeroIR n dst) s).M (dst + i) = 0) ∧
    (∀ r, regs ≤ r → (r < dst ∨ dst + n ≤ r) → rd (semXIR I (zeroIR n dst) s).M r = rd s.M r) ∧
    Inv (semXIR I (zeroIR n dst) s).M := by
  have hs := hM.1
  simp only [regs] at hs hdst
  rw [zeroIR, semXIR_seq]
  have w0 : WF (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) := by
    simp +decide [WF, Prim.dst, yV, yDs, yN]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) s
  have r0 : rd (semXIR I (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) s).M
        yV = 0 ∧
      rd (semXIR I (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) s).M yDs =
        toWord dst ∧
      rd (semXIR I (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) s).M yN =
        toWord n := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, yV, yDs, yN]; (clear * - s I n dst hs z0; omega))) only [rd_set_self, rd_set_ne]
  have k0 : ∀ r, regs ≤ r → rd (semXIR I (.blk [.const yV 0, .const yDs (toWord dst),
      .const yN (toWord n)]) s).M r = rd s.M r := fun r hr => by
    simp only [regs] at hr
    refine rd_blk_of_not_dst I _ s ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst, yV, yDs, yN] <;> (clear * - hr; omega)
  generalize semXIR I (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) s = s0
    at hM0 z0 r0 k0
  obtain ⟨v0, d0, n0⟩ := r0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M yV = 0 ∧ rd s'.M yDs = toWord (dst + j) ∧ (∀ i < j, rd s'.M (dst + i) = 0) ∧
    (∀ r, regs ≤ r → (r < dst ∨ dst + j ≤ r) → rd s'.M r = rd s.M r)
  have hE : ∀ i, i ≠ yC → i ≠ cTmp → rd (entryK yC yN (toWord n) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK yC yN (toWord n) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_,
      fun i hi => absurd hi (by (clear * - hi; omega)), fun r hr _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), v0]
    · rw [hE _ (by decide) (by decide), d0, Nat.add_zero]
    · simp only [regs] at hr
      rw [hE _ (by simp only [yC]; (clear * - hr; omega)) (by simp only [cTmp]; (clear * - hr; omega)), k0 r (by simp only [regs]; omega)]
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS yC (semXIR I zeroBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6⟩
    rw [zeroBody, semXIR_seq]
    obtain ⟨c1, c2, hM1⟩ := store_sem I s' i1 (p := yDs) (v := yV) (x := dst + j) (by decide)
      (by decide) i4 (by simp only [regs]; (clear * - hdst; omega)) (by (clear * - hdst2 hj; omega)) (by (clear * - hdsts z0 h0 hj i2; omega))
    have z1 := size_sem I (.store yDs yV) s'
    generalize semXIR I (.store yDs yV) s' = s1 at c1 c2 hM1 z1
    have hs1 := hM1.1
    simp only [regs] at hs1
    have hdr : ∀ r, r < regs → r ≠ dst + j := fun r hr => by simp only [regs] at hr; (clear * - hn hdst hdst2 hj hr; omega)
    have b2 : ∀ r, r ≠ yDs → rd (semXIR I (.blk [.op .add yDs yDs cOne]) s1).M r = rd s1.M r :=
      fun r hr => rd_blk_of_not_dst I _ s1 (by simp [Prim.dst]; exact Ne.symm hr)
    have hM2 := inv_sem I (P := .blk [.op .add yDs yDs cOne]) (by simp +decide [WF, Prim.dst, yDs]) hM1
    have hd : ∀ x, x ≠ yC → rd (decS yC (semXIR I (.blk [.op .add yDs yDs cOne]) s1)).M x =
        rd (semXIR I (.blk [.op .add yDs yDs cOne]) s1).M x := fun x hx => rd_decS (Ne.symm hx) _
    have hx : ∀ x, regs ≤ x → x ≠ yC ∧ x ≠ yDs ∧ x ≠ cTmp := fun x hx => by
      simp only [regs, yC, yDs, cTmp] at *; (clear * - hx; omega)
    refine ⟨inv_decS hM2 (by decide), by rw [size_decS, size_sem, z1, i2], ?_, ?_,
      fun i hi => ?_, fun r hr hr2 => ?_⟩
    · rw [hd _ (by decide), b2 _ (by decide), c2 _ (hdr _ (by decide)) (by decide), i3]
    · rw [hd _ (by decide), sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by simp only [yDs]; (clear * - hs z0 h0 i2 z1; omega)), c2 _ (hdr _ (by decide)) (by decide), i4,
        c2 _ (hdr _ (by decide)) (by decide), show rd s'.M cOne = 1 from i1.2 0 (by decide),
        add_one_toWord, Nat.add_assoc]
    · obtain ⟨x1, x2, x3⟩ := hx (dst + i) (by simp only [regs]; (clear * - hdst; omega))
      rw [hd _ x1, b2 _ x2]
      by_cases hij : i = j
      · subst hij; rw [c1, i3]
      · rw [c2 _ (by (clear * - hij; omega)) x3, i5 i (by (clear * - hi hij; omega))]
    · obtain ⟨x1, x2, x3⟩ := hx r hr
      rw [hd _ x1, b2 _ x2, c2 _ (by (clear * - hn hj hr2 x1 x2 x3; omega)) x3, i6 r hr (by (clear * - hr2 x1 x2 x3; omega))]
  have hfin := loopK_run I zeroBody P s0 hM0 (c := yC) (n := yN) (K := n) (by decide) (by decide)
    (by decide) n0 hn h0 hstep
  exact ⟨hfin.2.2.2.2.1, hfin.2.2.2.2.2, hfin.1⟩

end Lvm.X

end ScopeLvmXCopy

section ScopeLvmXNtt2
-- adapted from rf-k/submissions/flock-recursive/lean/FRXFwd.lean@8bff272b (section G6_FRXBfly:
-- alphaBody_sem … bflyIR_sem).
-- New for lvm (WP-13b); namespace `FR.X` → `Lvm.X`. Re-targeted from FR's two-word `F` to lvm's
-- one-word `K = BF64` (`ldF_sem`/`stF_sem` → `load_sem`/`store_sem`, `rdF_eq` → `rdK_eq`, element
-- stride 2 → 1, table row stride 40 → 15, 20 bits → 15).

-- (GOLF2: 10 declarations that `certified` does not use moved verbatim to `LvmXSComputesOff`, outside its import closure.)

/-!
# The inverse additive NTT on the machine: the semantics

* **`alphaIR_sem`**: `α = Σ_{i<15} [bit_i(base)] T(i)`, i.e. `wAt ptK 15 l base` on the table row
  of level `l` (`alphaIR_wAt`).
* `arith_sem`, `pairPs_sem`, **`pairBody_sem`**: one butterfly; **`levelIR_sem`**: one level
  (`bflyLevel`).
* **`bflyIR_sem`**: from the row `Y` of `2^ℓ` elements at `A` and the basis table at `tb`, the
  program leaves `bflyRun ptK 15 0 ℓ Y` in the row and keeps the heap outside it;
  `bflyIR_coeffs`: that is `coeffsAt ptK 15 ℓ 0 Y`, the novel-basis coefficients of the values.
-/

namespace Lvm.X

open RecursionFast Finset Lvm.Nb

attribute [local irreducible] entryK storeM

/-! ## One-word helpers -/

theorem rdK_eq {M M' : Mem} {a b : ℕ} (h : rd M a = rd M' b) : rdK M a = rdK M' b := by
  rw [rdK, rdK, h]

theorem rdK_decS {c a : ℕ} (s : St) (h0 : c ≠ a) : rdK (decS c s).M a = rdK s.M a :=
  rdK_eq (rd_decS h0 s)

theorem addK_frame (I : Array Word) (s : St) {d a b i : ℕ} (h : i ≠ d) :
    rd (semXIR I (addK d a b) s).M i = rd s.M i := xorC_frame d a b h s.M

theorem mulK_frame (I : Array Word) (s : St) {d a b i : ℕ} (h0 : 9 ≤ i) (h1 : i ≠ d) :
    rd (semXIR I (mulK d a b) s).M i = rd s.M i := by
  rw [mulK, sem_blk]; exact mulKC_frame _ _ _ (.inr h0) h1 _

/-- Masked accumulation of a `K` element. -/
theorem wK_acc (a g : Word) (p : Prop) [Decidable p] :
    wK (a ^^^ (if p then g else 0)) = wK a + if p then wK g else 0 := by
  by_cases h : p
  · simp only [if_pos h]; rfl
  · simp only [if_neg h, add_zero, xor_zero']

/-! ## One butterfly on the machine -/

theorem lo_arithIR : Lo arithIR := by
  simp +decide only [arithIR, addK, Lo, Prim.dst, fU, fW, fH, fT, fN, mulK_lo_iff,
    List.mem_cons, List.mem_nil_iff, forall_eq, or_false, and_true]

/-- **The arithmetic**: `fN := U + α (W + U)`, `fH := W + U` for the heap elements `U` at `a`
and `W` at `b`, `α` in `fAl`. -/
theorem arith_sem (I : Array Word) (s : St) (hM : Inv s.M) {a b : ℕ}
    (ha2 : a < 2 ^ 64) (hb : regs ≤ b) (hb2 : b < 2 ^ 64)
    (hAL : rd s.M rAL = toWord a) (hAH : rd s.M rAH = toWord b) :
    rdK (semXIR I arithIR s).M fN = rdK s.M a + rdK s.M fAl * (rdK s.M b + rdK s.M a) ∧
    rdK (semXIR I arithIR s).M fH = rdK s.M b + rdK s.M a := by
  have hs := hM.1
  simp only [regs] at hs hb
  rw [arithIR, semXIR_seq]
  obtain ⟨u1, u3, hM1⟩ := load_sem I s hM (d := fU) (p := rAL) (by decide) (by decide) hAL ha2
  generalize semXIR I (.load fU rAL) s = s1 at u1 u3 hM1
  have hAH1 : rd s1.M rAH = toWord b := (u3 _ (by decide)).trans hAH
  have hal1 : rdK s1.M fAl = rdK s.M fAl := rdK_eq (u3 _ (by decide))
  have hb1 : rdK s1.M b = rdK s.M b := rdK_eq (u3 _ (by simp only [fU]; omega))
  rw [semXIR_seq]
  obtain ⟨w1, w3, hM2⟩ := load_sem I s1 hM1 (d := fW) (p := rAH) (by decide) (by decide) hAH1 hb2
  generalize semXIR I (.load fW rAH) s1 = s2 at w1 w3 hM2
  have hu2 : rdK s2.M fU = rdK s.M a := (rdK_eq (w3 _ (by decide))).trans (rdK_eq u1)
  have hal2 : rdK s2.M fAl = rdK s.M fAl := (rdK_eq (w3 _ (by decide))).trans hal1
  have hw2 : rdK s2.M fW = rdK s.M b := (rdK_eq w1).trans hb1
  rw [semXIR_seq]
  have h3 := addK_sem (I := I) (s := s2) hM2 (d := fH) (a := fW) (b := fU) (by decide)
  have f3 : ∀ i, i ≠ fH → rd (semXIR I (addK fH fW fU) s2).M i = rd s2.M i :=
    fun i h => addK_frame I s2 h
  have hM3 := inv_sem I (wf_addK fH fW fU (by decide)) hM2
  generalize semXIR I (addK fH fW fU) s2 = s3 at h3 f3 hM3
  rw [semXIR_seq]
  have h4 := mulK_sem (I := I) (s := s3) hM3 (d := fT) (a := fAl) (b := fH) (by decide) (by decide)
    (by decide) (by decide)
  have f4 : ∀ i, 9 ≤ i → i ≠ fT → rd (semXIR I (mulK fT fAl fH) s3).M i = rd s3.M i :=
    fun i h0 h1 => mulK_frame I s3 h0 h1
  have hM4 := inv_sem I (wf_mulK fT fAl fH (by decide)) hM3
  have hu3 : rdK s3.M fU = rdK s.M a := (rdK_eq (f3 _ (by decide))).trans hu2
  have hal3 : rdK s3.M fAl = rdK s.M fAl := (rdK_eq (f3 _ (by decide))).trans hal2
  generalize semXIR I (mulK fT fAl fH) s3 = s4 at h4 f4 hM4
  have h5 := addK_sem (I := I) (s := s4) hM4 (d := fN) (a := fU) (b := fT) (by decide)
  have hu4 : rdK s4.M fU = rdK s.M a := (rdK_eq (f4 _ (by decide) (by decide))).trans hu3
  have hh4 : rdK s4.M fH = rdK s.M b + rdK s.M a := by
    rw [rdK_eq (f4 _ (by decide) (by decide)), h3, hw2, hu2]
  refine ⟨?_, ?_⟩
  · rw [h5, h4, hu4, hal3, h3, hw2, hu2]
  · rw [← hh4]; exact rdK_eq (addK_frame I s4 (by decide))

/-- **The pair's addresses.** -/
theorem pairPs_sem (I : Array Word) (s : St) (hM : Inv s.M) {A l q : ℕ} (hq : q < 2 ^ 64)
    (hP : 2 ^ l < 2 ^ 64) (hQ : rd s.M rQ = toWord q) (hP2 : rd s.M rP2 = toWord (2 ^ l))
    (hA0 : rd s.M rA0 = toWord A) :
    rd (semXIR I (.blk pairPs) s).M rBs = toWord (baseP l q) ∧
    rd (semXIR I (.blk pairPs) s).M rAL = toWord (A + loP l q) ∧
    rd (semXIR I (.blk pairPs) s).M rAH = toWord (A + hiP l q) := by
  have hs := hM.1
  simp only [regs] at hs
  have e : q / 2 ^ l * (2 ^ l + 2 ^ l) = baseP l q := by rw [baseP, two_pow_succ_eq]
  simp only [semXIR, runPrims, pairPs, List.foldl, Prim.run]
  refine ⟨?_, ?_, ?_⟩ <;>
  simp (disch := first | decide | (simp only [size_set, uT1, uX, uT2, rBs, rAL, rAH]; omega)) only
    [rd_set_self, rd_set_ne] <;>
  simp only [hQ, hP2, hA0, divu_toWord hq hP, remu_toWord hq hP, add_toWord, mul_toWord, e]
  all_goals first | rfl | (congr 1; simp only [hiP, loP]; ring)

end Lvm.X

end ScopeLvmXNtt2

section ScopeLvmXNtt3
-- adapted from rf-k/submissions/flock-recursive/lean/FRXFwd.lean@8bff272b (section G6_FRXBfly,
-- part "The basis table": rdF_add_one, wRow_zero_getD … wtabIR_sem).
-- New for lvm (WP-13b); namespace `FR.X` → `Lvm.X`. Re-targeted from FR's two-word `F` and
-- domain `D` to lvm's one-word `K = BF64` and domain `ptK` (row `0` is the word `2^i`; element
-- stride 2 → 1, row stride 40 → 15, 20 rows of 20 → 15 of 15).

-- (GOLF2: 8 declarations that `certified` does not use moved verbatim to `LvmXSComputesOff`, outside its import closure.)

/-!
# The basis table on the machine

**`wtabIR_sem`**: `wtabIR tb` writes the rows `wRow ptK 15 v`, `v < 15`, at `tb + 15 v + i`
(`wtabIR_normW`: entry `(v, i)` is `Ŵ_v(ptK 2^i)`, `Lvm.Nb.wRow_spec`) and keeps the heap outside
`[tb, tb + 225)`. Row `0` is `ptK (2^i)` (`row0IR_sem`); row `j + 1` is
`R i (R i + 1) (b (b + 1))⁻¹` with `b = R (j + 1)` (`rowIR_sem`, LCH's recursion `wRow`).
-/

namespace Lvm.X

open RecursionFast Finset Lvm.Nb

attribute [local irreducible] entryK storeM

theorem wK_add_one (a : Word) : wK (a ^^^ 1) = wK a + 1 := wK_xor a 1

theorem wf_row0Body : WF row0Body := by
  simp +decide only [row0Body, WF, Prim.dst, fG, rTa, uI, cTmp, and_true]

/-- `a + 1` on the machine: `fW := fU + 1`. -/
theorem plusOne_sem (I : Array Word) (s : St) (hM : Inv s.M) :
    rdK (semXIR I (.blk [.op .xor fW fU cOne]) s).M fW = rdK s.M fU + 1 ∧
    ∀ x, x ≠ fW → rd (semXIR I (.blk [.op .xor fW fU cOne]) s).M x = rd s.M x := by
  have hs := hM.1
  simp only [regs] at hs
  refine ⟨?_, fun x h1 => rd_runPrims_of_not_writes (by
    simp [Prim.dst]; exact Ne.symm h1) _⟩
  simp only [semXIR, runPrims, List.foldl, Prim.run, rdK]
  simp (disch := first | decide | (simp only [size_set, fW]; omega)) only [rd_set_self, rd_set_ne]
  rw [show rd s.M cOne = 1 from hM.2 0 (by decide), eval_xor]
  exact wK_add_one _

theorem wf_plusOne : WF (.blk [.op .xor fW fU cOne]) := by
  simp +decide only [WF, Prim.dst, fW]

end Lvm.X

end ScopeLvmXNtt3

section ScopeLvmXNtt4
-- adapted from rf-k/submissions/flock-recursive/lean/FRXFwd.lean@8bff272b (section G6_FRXFwd:
-- farith_sem … fwdIR_enc).
-- New for lvm (WP-13b); namespace `FR.X` → `Lvm.X`. Re-targeted from FR's two-word `F` and
-- domain `D` to lvm's one-word `K = BF64` and domain `ptK` (`ldF_sem`/`stF_sem` →
-- `load_sem`/`store_sem`, element stride 2 → 1, table row stride 40 → 15).

-- (GOLF2: 7 declarations that `certified` does not use moved verbatim to `LvmXTopOff`, outside its import closure.)

/-!
# The forward additive NTT on the machine (`Enc` of a message)

The program `fwdIR ℓ tb` runs the levels `ℓ − 1, …, 0` of `Lvm.Nb.fwdRun` in place on a row of
`2^ℓ` `K` elements at `rA0`. It reuses the inverse NTT's pair addresses (`pairPs`), `α`
(`alphaIR`) and the basis table (`wtabIR`). Two things differ:
- the arithmetic `farithIR`: `lo := u + α w`, `hi := u + α w + w`;
- the level order: `rLv := rKf − 1` with `rKf = ℓ − j` counting down, and `rTr := tb + 15·rLv`.

* `fpairBody_sem`, `flevelIR_sem`: one forward butterfly, one level (`fwdLevel`).
* **`fwdIR_sem`**: the row ends holding `fwdRun ptK 15 ℓ Y`; the heap outside it is kept.
* **`fwdIR_enc`**: on a message of `2^m` coefficients zero-padded to `2^ℓ`, the row ends holding
  `encN ptK c` (`Lvm.Nb.fwdRun_enc`).
-/

namespace Lvm.X

open RecursionFast Finset Lvm.Nb

attribute [local irreducible] entryK storeM runPrims

theorem lo_farithIR : Lo farithIR := by
  simp +decide only [farithIR, addK, Lo, Prim.dst, fU, fW, fH, fT, fN, mulK_lo_iff,
    List.mem_cons, List.mem_nil_iff, forall_eq, or_false, and_true]

/-- **The forward arithmetic**: `fN := U + α W`, `fH := U + α W + W` for the heap elements `U`
at `a` and `W` at `b`, `α` in `fAl`. -/
theorem farith_sem (I : Array Word) (s : St) (hM : Inv s.M) {a b : ℕ}
    (ha2 : a < 2 ^ 64) (hb : regs ≤ b) (hb2 : b < 2 ^ 64)
    (hAL : rd s.M rAL = toWord a) (hAH : rd s.M rAH = toWord b) :
    rdK (semXIR I farithIR s).M fN = rdK s.M a + rdK s.M fAl * rdK s.M b ∧
    rdK (semXIR I farithIR s).M fH = rdK s.M a + rdK s.M fAl * rdK s.M b + rdK s.M b := by
  have hs := hM.1
  simp only [regs] at hs hb
  rw [farithIR, semXIR_seq]
  obtain ⟨u1, u3, hM1⟩ := load_sem I s hM (d := fU) (p := rAL) (by decide) (by decide) hAL ha2
  generalize semXIR I (.load fU rAL) s = s1 at u1 u3 hM1
  have hAH1 : rd s1.M rAH = toWord b := (u3 _ (by decide)).trans hAH
  have hal1 : rdK s1.M fAl = rdK s.M fAl := rdK_eq (u3 _ (by decide))
  have hb1 : rdK s1.M b = rdK s.M b := rdK_eq (u3 _ (by simp only [fU]; omega))
  rw [semXIR_seq]
  obtain ⟨w1, w3, hM2⟩ := load_sem I s1 hM1 (d := fW) (p := rAH) (by decide) (by decide) hAH1 hb2
  generalize semXIR I (.load fW rAH) s1 = s2 at w1 w3 hM2
  have hu2 : rdK s2.M fU = rdK s.M a := (rdK_eq (w3 _ (by decide))).trans (rdK_eq u1)
  have hal2 : rdK s2.M fAl = rdK s.M fAl := (rdK_eq (w3 _ (by decide))).trans hal1
  have hw2 : rdK s2.M fW = rdK s.M b := (rdK_eq w1).trans hb1
  rw [semXIR_seq]
  have h3 := mulK_sem (I := I) (s := s2) hM2 (d := fT) (a := fAl) (b := fW) (by decide) (by decide)
    (by decide) (by decide)
  have f3 : ∀ i, 9 ≤ i → i ≠ fT → rd (semXIR I (mulK fT fAl fW) s2).M i = rd s2.M i :=
    fun i h0 h1 => mulK_frame I s2 h0 h1
  have hM3 := inv_sem I (wf_mulK fT fAl fW (by decide)) hM2
  generalize semXIR I (mulK fT fAl fW) s2 = s3 at h3 f3 hM3
  have hu3 : rdK s3.M fU = rdK s.M a := (rdK_eq (f3 _ (by decide) (by decide))).trans hu2
  have hw3 : rdK s3.M fW = rdK s.M b := (rdK_eq (f3 _ (by decide) (by decide))).trans hw2
  rw [semXIR_seq]
  have h4 := addK_sem (I := I) (s := s3) hM3 (d := fN) (a := fU) (b := fT) (by decide)
  have f4 : ∀ i, i ≠ fN → rd (semXIR I (addK fN fU fT) s3).M i = rd s3.M i :=
    fun i h => addK_frame I s3 h
  have hM4 := inv_sem I (wf_addK fN fU fT (by decide)) hM3
  generalize semXIR I (addK fN fU fT) s3 = s4 at h4 f4 hM4
  have hw4 : rdK s4.M fW = rdK s.M b := (rdK_eq (f4 _ (by decide))).trans hw3
  have hn4 : rdK s4.M fN = rdK s.M a + rdK s.M fAl * rdK s.M b := by rw [h4, hu3, h3, hal2, hw2]
  have h5 := addK_sem (I := I) (s := s4) hM4 (d := fH) (a := fN) (b := fW) (by decide)
  refine ⟨?_, ?_⟩
  · rw [← hn4]; exact rdK_eq (addK_frame I s4 (by decide))
  · rw [h5, hn4, hw4]

end Lvm.X

end ScopeLvmXNtt4
