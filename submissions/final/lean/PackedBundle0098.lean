import LvmXLayout
import ProjectedTapeWords
import PackedBundle0083
import LvmMPXLayout

section ScopeLvmMPXRead
-- New for lvm2 roll 11 (M′, R11-X, part 2(b)): the column reads of `C_main`'s three words, generic in the tree.
-- Adapted from `LvmXReadDefs.lean` (`crCapPs`, `crZero`, `crCopy`, `crPos`, `readIR`, their WF/cost) and
-- `LvmXRead1Defs.lean` (`cr1CapPs`, `cr1Copy`, `cr1Pos`, `read1IR`): the shipped reads at `(2^15, 8, 29, 35)` and
-- `(2^12, 5, 0, 48)` become `readGIR … nPos D z occ`; the walk's pieces (`crLd4`, `crNode`, `crLeaf`, `crCopyBody`,
-- `crZeroBody`, `lookIR4`) are reused unchanged.

-- (GOLF2: 3 declarations that `certified` does not use moved verbatim to `LvmMPXReadOff`, outside its import closure.)

/-!
# The column reads of `C_main` (`S2GM`)

`readGIR bX pL capW wB nPos D z occ`: for every position `p < nPos`, from the cap node `p >> D` (tape word
`capW + 4 (p >> D)`), `D` first-preimage steps down, the leaf; its row of `z + occ` words at `wB + (z + occ) p`:
`z` zero words, then the leaf's first `occ` words (missing bytes as zero; an erasure is the zero row).

* `readGIR_rec`, `read1GIR_rec`: the shipped `readIR`, `read1IR` are the instances `(2^15, 8, 29, 35)`, `(2^12, 5,
  0, 48)` (`rfl`).
* `C_main`'s words at `P20` (`layoutM_P20`): level 0 `(2^19, 11, 17, 47)` (rows of 64 words, the root leaf of 47
  words; row word `t` is lane `63 − t`), level 1 `(2^16, 9, 0, 48)`, level 2 `(2^13, 6, 0, 48)`.
* Exact cost: `14 + nPos (6572 + 6532 D + 9 z + 25 occ)`; at `C_main`'s words `2^35.28`, `2^32.02`, `2^28.52`.
-/

namespace Lvm.X

open RecursionFast

/-! ## The program -/

/-- The cap node of position `p`: `crTA := capW + 4 (p >> D)`. -/
def crCapGPs (capW D : ℕ) : List Prim :=
  [.const crK (toWord D), .op .shr crB crP crK, .const crK 2, .op .shl crB crB crK,
   .const crK (toWord capW), .op .add crTA crB crK]

/-- The row's zero prefix: `z` zero words from `crWA`. -/
def crZeroG (z : ℕ) : XIR :=
  .seq (.blk [.const crV 0, .const crNw (toWord z)]) (.loopK crCw crNw (toWord z) crZeroBody)

/-- The row: the zero prefix, then the leaf's first `occ` words from tape word `X + 1`. -/
def crCopyG (z occ : ℕ) : XIR :=
  .seq (crZeroG z)
    (.seq (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
      (.loopK crCw crNw (toWord occ) crCopyBody))

end Lvm.X

end ScopeLvmMPXRead

section ScopeLvm6XReadG
-- lvm6 X2: the generic column reads' semantics (`readGIR_sem`), moved verbatim out of season 1's
-- `LvmMPXNodeSem` (section `LvmMPXReadSem`, parked in `lean-s1-parked/` with the chain table it also held),
-- so that the v6 extractor reads its five Merkle trees without the parked node cone. Text unchanged.

section
-- New for lvm2 roll 11 (M′, R11-X, `ext_eqM20` step (ii)): the semantics of the generic column reads `readGIR`.
-- Adapted from `LvmXRead.lean` (`cr_zero_sem`, `cr_copy_sem`) and `LvmXRead1.lean` (`cr1_capLd_sem`, `cr1_pos_sem`,
-- `cr1_posLoop`, `read1IR_sem4`, `read1IR_sem`) at a generic tree: `nPos` positions, `D` steps below the cap, rows of
-- `z` zero words and `occ` leaf words.

/-!
# `readGIR_sem`: the generic column reads compute `readRowG`

After the index (`idxIR4`), `readGIR bX pL capW wB (2^ht) (ht − lv) z occ` stores `readRowG ht lv z occ L cap p` at
`wB + (z + occ) p + t` (`p < 2^ht`, `t < z + occ`); the index and the heap outside `[wB, wB + (z + occ) 2^ht)` are
kept. `readRowG` is the first-preimage reading of WP-5's `leafBytes` under `⟨ht, z + occ, lv, cap⟩`: `z` zero words,
then the leaf's first `occ` words.
-/

namespace Lvm.X

open RecursionFast

attribute [local irreducible] entryK storeM

/-! ## The row: zero prefix and copy -/

theorem crG_wf_zero (z : ℕ) : WF (crZeroG z) := by
  simp +decide only [crZeroG, crZeroBody, WF, Writes, Prim.dst, crV, crWA, crNw, crCw, cTmp, regs,
    List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true]

/-- The registers the zero prefix keeps. -/
theorem crG_zero_nw (z : ℕ) {r : ℕ} (hr : r = crX ∨ r = crQe ∨ r = crP ∨ r = crTA ∨ r = cr8) :
    ¬ Writes (crZeroG z) r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
  simp +decide only [crZeroG, crZeroBody, Writes, Prim.dst, crV, crWA, crNw, crCw, cTmp, crX, crQe,
    crP, crTA, cr8, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false,
    not_or, exists_false, not_false_eq_true, and_self]

/-- **The row's zero prefix**: from `crWA = a`, cells `a … a + z − 1` get `0`; every other heap cell is kept;
`crWA` ends at `a + z`. -/
theorem crZeroG_sem (I : Array Word) (s : St) (hM : Inv s.M) {z a : ℕ} (ha : regs ≤ a)
    (ha2 : a + z < 2 ^ 64) (hsz : a + z ≤ s.M.size) (hA : rd s.M crWA = toWord a) :
    (∀ i < z, rd (semXIR I (crZeroG z) s).M (a + i) = 0) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z) ≤ y) → rd (semXIR I (crZeroG z) s).M y = rd s.M y) ∧
    Inv (semXIR I (crZeroG z) s).M ∧ rd (semXIR I (crZeroG z) s).M crWA = toWord (a + (z)) := by
  have hs := hM.1
  simp only [regs] at hs ha
  rw [crZeroG, semXIR_seq]
  have w0 : WF (.blk [.const crV 0, .const crNw (toWord (z))]) := by
    simp +decide only [WF, Prim.dst, crV, crNw, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
      forall_eq, or_false, and_true]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const crV 0, .const crNw (toWord (z))]) s
  have r0 : rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M crV = 0 ∧
      rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M crNw =
        toWord (z) ∧
      rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M crWA =
        toWord a := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crV, crNw, crWA]; (clear * - s I z a hs z0; omega))) only
      [rd_set_self, rd_set_ne]
    all_goals first | rfl | exact hA
  have k0 : ∀ y, regs ≤ y →
      rd (semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s).M y = rd s.M y :=
    hframe I _ s (by simp +decide only [Lo, Prim.dst, regs, crV, crNw, List.mem_cons,
      List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true])
  generalize semXIR I (.blk [.const crV 0, .const crNw (toWord (z))]) s = s0
    at hM0 z0 r0 k0
  obtain ⟨v0, n0, a0⟩ := r0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M crV = 0 ∧ rd s'.M crWA = toWord (a + j) ∧ (∀ i < j, rd s'.M (a + i) = 0) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + j ≤ y) → rd s'.M y = rd s.M y)
  have hE : ∀ i, i ≠ crCw → i ≠ cTmp →
      rd (entryK crCw crNw (toWord (z)) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK crCw crNw (toWord (z)) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_,
      fun i hi => absurd hi (by (clear * - hi; omega)), fun y hy _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), v0]
    · rw [hE _ (by decide) (by decide), a0, Nat.add_zero]
    · simp only [regs] at hy
      rw [hE _ (by simp only [crCw]; (clear * - hy; omega)) (by simp only [cTmp]; (clear * - hy; omega)),
        k0 y (by simp only [regs]; (clear * - hy; omega))]
  have hstep : ∀ j s', j < z → P j s' →
      P (j + 1) (decS crCw (semXIR I crZeroBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6⟩
    rw [crZeroBody, semXIR_seq]
    obtain ⟨c1, c2, hM1⟩ := store_sem I s' i1 (p := crWA) (v := crV) (x := a + j) (by decide)
      (by decide) i4 (by simp only [regs]; (clear * - ha; omega)) (by (clear * - ha2 hj; omega)) (by (clear * - hsz z0 h0 hj i2; omega))
    have z1 := size_sem I (.store crWA crV) s'
    generalize semXIR I (.store crWA crV) s' = s1 at c1 c2 hM1 z1
    have hs1 := hM1.1
    simp only [regs] at hs1
    have hdr : ∀ r, r < regs → r ≠ a + j := fun r hr => by simp only [regs] at hr; (clear * - ha ha2 hr; omega)
    have b2 : ∀ r, r ≠ crWA → rd (semXIR I (.blk [.op .add crWA crWA cOne]) s1).M r = rd s1.M r :=
      fun r hr => by
        simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
    have hM2 := inv_sem I (P := .blk [.op .add crWA crWA cOne])
      (by simp +decide only [WF, Prim.dst, crWA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
        forall_eq, or_false, and_true]) hM1
    have hd : ∀ y, y ≠ crCw → rd (decS crCw (semXIR I (.blk [.op .add crWA crWA cOne]) s1)).M y =
        rd (semXIR I (.blk [.op .add crWA crWA cOne]) s1).M y := fun y hy => rd_decS (Ne.symm hy) _
    have hx : ∀ y, regs ≤ y → y ≠ crCw ∧ y ≠ crWA ∧ y ≠ cTmp := fun y hy => by
      simp only [regs, crCw, crWA, cTmp] at *; (clear * - hy; omega)
    refine ⟨inv_decS hM2 (by decide), by rw [size_decS, size_sem, z1, i2], ?_, ?_,
      fun i hi => ?_, fun y hy hy2 => ?_⟩
    · rw [hd _ (by decide), b2 _ (by decide), c2 _ (hdr _ (by decide)) (by decide), i3]
    · rw [hd _ (by decide)]
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by simp only [crWA]; (clear * - hs z0 h0 i2 z1; omega)), c2 _ (hdr _ (by decide)) (by decide), i4,
        c2 _ (hdr _ (by decide)) (by decide), show rd s'.M cOne = 1 from i1.2 0 (by decide),
        add_one_toWord, Nat.add_assoc]
    · obtain ⟨x1, x2, x3⟩ := hx (a + i) (by simp only [regs]; (clear * - ha; omega))
      rw [hd _ x1, b2 _ x2]
      by_cases hij : i = j
      · subst hij; rw [c1, i3]
      · rw [c2 _ (by (clear * - hij; omega)) x3, i5 i (by (clear * - hi hij; omega))]
    · obtain ⟨x1, x2, x3⟩ := hx y hy
      rw [hd _ x1, b2 _ x2, c2 _ (by (clear * - hy2 x1 x2 x3; omega)) x3, i6 y hy (by (clear * - hy2 x1 x2 x3; omega))]
  have hfin := loopK_run I crZeroBody P s0 hM0 (c := crCw) (n := crNw) (K := z)
    (by decide) (by decide) (by decide) n0 (by (clear * - ha ha2; omega)) h0 hstep
  exact ⟨hfin.2.2.2.2.1, hfin.2.2.2.2.2, hfin.1, hfin.2.2.2.1⟩

/-- What the copy stores at row cell `i`: `0` in the first `z` cells, then copy word `i − z`. -/
def crCpRowG (I : Array Word) (x : Word) (ql z i : ℕ) : Word :=
  if i < z then 0 else crCpW I x ql (i - z)

/-- **The copy**: from `crX = x`, `crQe = ql`, `crWA = a`, cells `a … a + z + occ − 1` get `crCpRowG I x ql z ·`
(`z` zero words, then copy words `0 … occ − 1`); every other heap cell is kept; `crWA` ends at `a + z + occ`. -/
theorem crCopyG_sem (I : Array Word) (s : St) (hM : Inv s.M) {x : Word} {ql z occ a : ℕ}
    (hql : ql < 2 ^ 64) (ho : occ < 2 ^ 60) (ha : regs ≤ a) (ha2 : a + (z + occ) + 2 < 2 ^ 64)
    (hsz : a + (z + occ) ≤ s.M.size)
    (hX : rd s.M crX = x) (hQ : rd s.M crQe = toWord ql) (hA : rd s.M crWA = toWord a) :
    (∀ i < z + occ, rd (semXIR I (crCopyG z occ) s).M (a + i) = crCpRowG I x ql z i) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z + occ) ≤ y) → rd (semXIR I (crCopyG z occ) s).M y = rd s.M y) ∧
    Inv (semXIR I (crCopyG z occ) s).M ∧ rd (semXIR I (crCopyG z occ) s).M crWA = toWord (a + (z + occ)) ∧
    rd (semXIR I (crCopyG z occ) s).M crP = rd s.M crP := by
  -- the zero prefix
  obtain ⟨z1, z2, hMz, az⟩ := crZeroG_sem I s hM (z := z) ha (by (clear * - ho ha2; omega)) (by (clear * - ho hsz; omega)) hA
  have fz : ∀ r, (r = crX ∨ r = crQe ∨ r = crP ∨ r = crTA ∨ r = cr8) →
      rd (semXIR I (crZeroG z) s).M r = rd s.M r := fun r hr =>
    frame I _ s (crG_wf_zero z) hM r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
      (crG_zero_nw z hr)
  have hszz := size_sem I (crZeroG z) s
  rw [crCopyG, semXIR_seq]
  generalize semXIR I (crZeroG z) s = s1 at z1 z2 hMz az fz hszz
  have hX1 : rd s1.M crX = x := (fz _ (.inl rfl)).trans hX
  have hQ1 : rd s1.M crQe = toWord ql := (fz _ (.inr (.inl rfl))).trans hQ
  have hP1 : rd s1.M crP = rd s.M crP := fz _ (.inr (.inr (.inl rfl)))
  -- the copy of `occ` words to `a + z`
  have hs := hMz.1
  have h1 : rd s1.M cOne = 1 := hMz.2 0 (by decide)
  simp only [regs] at hs
  have wf0 : WF (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)]) := by
    simp +decide only [WF, Prim.dst, crTA, cr8, crNw, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have hM0 := inv_sem I wf0 hMz
  have hH0 := hframe I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)]) s1
    (by simp +decide only [Lo, Prim.dst, regs, crTA, cr8, crNw, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true])
  have hsz0 := size_sem I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
    s1
  have r0 : rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crTA = x + toWord (1 + 0) ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M cr8 = toWord (8 * 0) ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crNw = toWord occ ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crQe = toWord ql ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crWA = toWord (a + z + 0) ∧
      rd (semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
        s1).M crP = rd s1.M crP := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crTA, cr8, crNw]; (clear * - s1 I s ql z occ a hs hsz0; omega))) only
      [rd_set_self, rd_set_ne]
    all_goals first | rfl | exact hQ1 | exact az | (rw [hX1, h1]; all_goals rfl)
  rw [semXIR_seq]
  generalize semXIR I (.blk [.op .add crTA crX cOne, .const cr8 0, .const crNw (toWord occ)])
    s1 = s0 at hM0 hH0 hsz0 r0
  obtain ⟨t0, e0, n0, q0, a0, p0⟩ := r0
  have hE : ∀ i, i ≠ crCw → i ≠ cTmp → rd (entryK crCw crNw (toWord occ) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hcnt : rd (entryK crCw crNw (toWord occ) s0.M) crCw = toWord occ :=
    entryK_count hM0 (by decide) (by decide) (by decide) n0
  have hME := inv_entryK (c := crCw) (n := crNw) (K := toWord occ) hM0 (by decide)
  have e : semXIR I (.loopK crCw crNw (toWord occ) crCopyBody) s0 =
      iterL (semXIR I crCopyBody) crCw occ ⟨entryK crCw crNw (toWord occ) s0.M, s0.o⟩ := by
    simp only [semXIR, hcnt, toNat_toWord (show occ < 2 ^ 64 by (clear * - ho; omega))]
  rw [e]
  have hy : ∀ y, regs ≤ y → y ≠ crCw ∧ y ≠ cTmp := fun y hy => by
    simp only [crCw, cTmp, regs] at *; (clear * - hy; omega)
  obtain ⟨d1, d2, d3, d4, d5⟩ := cr_copyLoop I (a := a + z) (nw := occ) hql
    (by simp only [regs] at ha ⊢; (clear * - ha; omega)) (by (clear * - ha2; omega)) ho occ 0 ⟨entryK crCw crNw (toWord occ) s0.M, s0.o⟩
    (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - occ; omega))) hME (by simp only [size_entryK]; (clear * - hsz hszz hsz0; omega)) (by rw [hE _ (by decide) (by decide), a0])
    (by rw [hE _ (by decide) (by decide), t0]) (by rw [hE _ (by decide) (by decide), e0])
    (by rw [hE _ (by decide) (by decide), q0])
  have back : ∀ y, regs ≤ y → (y < a + z ∨ a + (z + occ) ≤ y) →
      rd (iterL (semXIR I crCopyBody) crCw occ ⟨entryK crCw crNw (toWord occ) s0.M, s0.o⟩).M y =
        rd s1.M y := fun y hy1 hy2 => by
    rw [d2 y hy1 (by (clear * - hy2; omega))]
    show rd (entryK crCw crNw (toWord occ) s0.M) y = rd s1.M y
    rw [hE y (hy y hy1).1 (hy y hy1).2, hH0 y hy1]
  refine ⟨fun i hi => ?_, fun y hy1 hy2 => ?_, d3, ?_, ?_⟩
  · rw [crCpRowG]
    split_ifs with h
    · rw [back _ (by simp only [regs] at ha ⊢; (clear * - ha; omega)) (.inl (by (clear * - h; omega))), z1 i h]
    · rw [show a + i = a + z + (i - z) by (clear * - h; omega)]
      exact d1 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - i z; omega))) (by (clear * - hi h; omega))
  · rw [back y hy1 (by (clear * - ho hy2; omega)), z2 y hy1 (by (clear * - ho hy2; omega))]
  · rw [d4, show a + z + (0 + occ) = a + (z + occ) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  · rw [d5]
    show rd (entryK crCw crNw (toWord occ) s0.M) crP = rd s.M crP
    rw [hE _ (by decide) (by decide), p0, hP1]

section PosG

variable {nPos D z occ : ℕ}
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL

end PosG

end Lvm.X
end

end ScopeLvm6XReadG
