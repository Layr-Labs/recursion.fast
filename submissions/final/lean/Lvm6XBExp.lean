-- Shape B (`A3b`, `M = 21` / `M_32 = 22`) expands each authenticated level-0 row (32 packed `u64` words =
-- 64 `u32` lanes = 256 B `2p` L0) into 64 `E2` lanes via the 79-gate `Subfield32` basis circuit (`gates.drop 77`).
-- Slot `s < 64` reads `u32` lane `63 - s` (high 32 bits of word `31 - s/2` for even `s`, low 32 bits for odd `s`),
-- encoded into `Subfield32.low ⊂ K ⊂ E2`.
import PackedBundle0232
import PackedBundle0131

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
open Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine

attribute [local irreducible] entryK storeM

/-! ## 79-gate `Subfield32` basis circuit for 32-bit inputs (`v < 2^32`) -/

/-- The 79 gates with `bit < 32`; the first 77 gates of `Subfield32.gates` all have `bit ≥ 32` and act as the identity on `< 2^32`. -/
def gates32 : List Shear := gates.drop 77

theorem gates32_length : gates32.length = 79 := by decide

theorem gates32_bounded : ∀ g ∈ gates32, g.Good ∧ g.bit < 64 :=
  fun g hg => gates_bounded g (List.mem_of_mem_drop hg)

private theorem gates_take77_ge32 : ∀ g ∈ gates.take 77, 32 ≤ g.bit := by
  have h : (gates.take 77).all (fun g => decide (32 ≤ g.bit)) = true := by decide
  exact fun g hg => of_decide_eq_true (List.all_eq_true.mp h g hg)

private theorem change_ge32_eq {gs : List Shear} (hgs : ∀ g ∈ gs, 32 ≤ g.bit) {v : ℕ} (hv : v < 2 ^ 32) :
    change gs v = v := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    have hb : v.testBit g.bit = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (hgs g (by simp))))
    have hr : g.run v = v := by simp [Shear.run, hb]
    simp only [change, List.foldl_cons, hr]
    exact ih (fun g' hg' => hgs g' (by simp [hg'])) hv

/-- For any 32-bit integer `v < 2^32`, `change gates32 v = encode v`. -/
theorem change_gates32_eq {v : ℕ} (hv : v < 2 ^ 32) : change gates32 v = encode v := by
  have hsplit : gates = gates.take 77 ++ gates32 := (List.take_append_drop 77 gates).symm
  unfold encode
  conv_rhs => rw [hsplit]; simp only [change, List.foldl_append]
  change change gates32 v = change gates32 (change (gates.take 77) v)
  rw [change_ge32_eq gates_take77_ge32 hv]

/-! ## Extra registers (`187..189`, disjoint from `cOne = 0`, `cTmp = 4`, `basisCode` scratch `7, 8`, and `xS..xN2 = 190..199`) -/

def xW  : ℕ := 187
def xSh : ℕ := 188
def xMk : ℕ := 189

/-! ## The program -/

/-- One packed `u64` word (`2` `u32` lanes): load `xW := M[xS]`, encode `hi32 := xW >>> 32` into `M[xD]`,
`xD += 2`, encode `lo32 := xW &&& 0xFFFFFFFF` into `M[xD]`, `xS -= 1`, `xD += 2`. -/
def expInB : XIR :=
  .seq (.load xW xS)
  (.seq (.blk [.op .shr xV xW xSh])
  (.seq (basisCode xV gates32)
  (.seq (.store xD xV)
  (.seq (.blk [.op .add xD xD x2, .op .and xV xW xMk])
  (.seq (basisCode xV gates32)
  (.seq (.store xD xV)
        (.blk [.op .sub xS xS cOne, .op .add xD xD x2])))))))

/-- One position: `32` `u64` words (`64` `u32` lanes), then `xS += 64` (already `xD += 128`). -/
def expOutB : XIR :=
  .seq (.blk [.const xN2 (toWord 32)])
  (.seq (.loopK xC2 xN2 (toWord 32) expInB)
        (.blk [.op .add xS xS x92]))

/-- The prologue for `expIRB`. -/
def expPreB (h base buf : ℕ) : List Prim :=
  [.const xS (toWord (base + 31)), .const xD (toWord buf), .const x2 (toWord 2),
   .const x92 (toWord 64), .const xSh (toWord 32), .const xMk (toWord (2 ^ 32 - 1)),
   .const xN1 (toWord (2 ^ h))]

/-- **Level 0's expansion (`A3b`)**: `2^h` positions of `32` packed `u64` words at `base` into `64` `E2` lanes
at `buf` (`Subfield32.encode` on each `u32`, high 32 bits before low 32 bits, reversed word order). -/
def expIRB (h base buf : ℕ) : XIR :=
  .seq (zeroIR (128 * 2 ^ h) buf)
  (.seq (.blk (expPreB h base buf))
        (.loopK xC1 xN1 (toWord (2 ^ h)) expOutB))

private theorem hasOut_basisCode (r : ℕ) : ∀ gs, hasOut (basisCode r gs) = false
  | [] => rfl
  | _ :: gs => by simp [basisCode, hasOut, hasOut_basisCode r gs]

private theorem noLoopT_basisCode (r : ℕ) : ∀ gs, NoLoopT (basisCode r gs)
  | [] => trivial
  | _ :: gs => ⟨trivial, noLoopT_basisCode r gs⟩

private theorem outs_basisCode (r t : ℕ) : ∀ gs, outs (basisCode r gs) t = 0
  | [] => rfl
  | _ :: gs => by simp [basisCode, outs, outs_basisCode r t gs]

theorem noLoopT_expIRB (h base buf : ℕ) : NoLoopT (expIRB h base buf) := by
  simp [expIRB, expOutB, expInB, NoLoopT, noLoopT_zeroIR, noLoopT_basisCode]

theorem outs_expIRB (h base buf t : ℕ) : outs (expIRB h base buf) t = 0 := by
  simp [expIRB, expOutB, expInB, outs, outs_zeroIR, outs_basisCode]

theorem sizeIR_expIRB (h base buf : ℕ) : sizeIR (expIRB h base buf) = 1988 := by
  have hb := basis_size xV gates32
  rw [gates32_length] at hb
  simp only [expIRB, expOutB, expInB, expPreB, zeroIR, zeroBody, sizeIR, hb, blkSteps,
    List.length_cons, List.length_nil]
  norm_num

theorem cost_expIRB (h base buf t : ℕ) (hh : 128 * 2 ^ h < 2 ^ 64) :
    cost (expIRB h base buf) t = 37 + 62735 * 2 ^ h := by
  have h1 : 2 ^ h < 2 ^ 64 := by omega
  have hb := basis_cost xV t gates32
  rw [gates32_length] at hb
  simp only [expIRB, expOutB, expInB, expPreB, cost, cost_zeroIR _ _ t hh, hb, blkSteps,
    List.length_cons, List.length_nil, toNat_toWord h1, toNat_toWord (show 32 < 2 ^ 64 by norm_num)]
  norm_num
  ring

theorem wf_expInB : WF expInB :=
  ⟨by simp +decide [WF], by simp +decide [WF], basis_wf xV (by decide) gates32,
   by simp +decide [WF], by simp +decide [WF], basis_wf xV (by decide) gates32,
   by simp +decide [WF], by simp +decide [WF]⟩

theorem wf_expIRB (h base buf : ℕ) : WF (expIRB h base buf) := by
  have hnwIn : ∀ r, r = xC1 ∨ r = xC2 → ¬ Writes expInB r := by
    intro r hr
    have hnb : ¬ Writes (basisCode xV gates32) r :=
      basis_no_write xV r (by rcases hr with rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl <;> decide) (by rcases hr with rfl | rfl <;> decide) gates32
    simp only [expInB, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, not_or]
    refine ⟨by rcases hr with rfl | rfl <;> decide, by rcases hr with rfl | rfl <;> decide,
      hnb, by rcases hr with rfl | rfl <;> decide,
      ⟨by rcases hr with rfl | rfl <;> decide, by rcases hr with rfl | rfl <;> decide⟩,
      hnb, by rcases hr with rfl | rfl <;> decide,
      ⟨by rcases hr with rfl | rfl <;> decide, by rcases hr with rfl | rfl <;> decide⟩⟩
  refine ⟨wf_zeroIR .., by simp +decide [expPreB, WF, Prim.dst, xS, xD, x2, x92, xSh, xMk, xN1],
    ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · simp only [expOutB, Writes, Prim.dst, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_left, not_or]
    exact ⟨by decide, ⟨by decide, by decide, hnwIn xC1 (Or.inl rfl)⟩, by decide⟩
  · refine ⟨by simp +decide [WF],
      ⟨⟨by decide, by decide, by decide⟩, by decide, hnwIn xC2 (Or.inr rfl), wf_expInB⟩,
      by simp +decide [WF]⟩

/-! ## Word helpers for `hi32` and `lo32` -/

private theorem shr32_word (w : Word) : XOp.shr.eval w (toWord 32) = toWord (w.toNat / 2 ^ 32) := by
  have h := shr_toWord w.isLt (show 32 < 64 by norm_num)
  simpa only [Lvm.X.toWord_toNat] using h

private theorem and32_word (w : Word) : XOp.and.eval w (toWord (2 ^ 32 - 1)) = toWord (w.toNat % 2 ^ 32) := by
  have hmod : w.toNat % 2 ^ 32 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by norm_num : 0 < 2 ^ 32)) (by norm_num : 2 ^ 32 ≤ 2 ^ 64)
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval, BitVec.toNat_and, toNat_toWord (show 2 ^ 32 - 1 < 2 ^ 64 by norm_num),
    Nat.and_two_pow_sub_one_eq_mod, toNat_toWord hmod]

/-! ## The inner loop (`32` packed `u64` words → `64` encoded `u32` lanes) -/

/-- **The slot loop**: for `j < 32`, `M[D + 4j] := encode (M[A - j] / 2^32)` and
`M[D + 4j + 2] := encode (M[A - j] % 2^32)`; `xS = A - 32`, `xD = D + 128`. -/
theorem expInner_semB (I : Array Word) (s : St) (hM : Inv s.M) {A D : ℕ}
    (hS : rd s.M xS = toWord A) (hD : rd s.M xD = toWord D)
    (h2 : rd s.M x2 = toWord 2) (hSh : rd s.M xSh = toWord 32) (hMk : rd s.M xMk = toWord (2 ^ 32 - 1))
    (hN : rd s.M xN2 = toWord 32) (hA : A < 2 ^ 64) (hAr : regs + 31 ≤ A) (hDr : regs ≤ D)
    (hD2 : D + 128 < 2 ^ 64) (hDs : D + 128 ≤ s.M.size) (hdis : A < D ∨ D + 128 + 31 ≤ A) :
    let s' := semXIR I (.loopK xC2 xN2 (toWord 32) expInB) s
    Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M xS = toWord (A - 32) ∧ rd s'.M xD = toWord (D + 128) ∧
      rd s'.M x92 = rd s.M x92 ∧ rd s'.M x2 = toWord 2 ∧ rd s'.M xSh = toWord 32 ∧
      rd s'.M xMk = toWord (2 ^ 32 - 1) ∧
      (∀ j < 32,
        rd s'.M (D + 4 * j) = toWord (encode ((rd s.M (A - j)).toNat / 2 ^ 32)) ∧
        rd s'.M (D + 4 * j + 2) = toWord (encode ((rd s.M (A - j)).toNat % 2 ^ 32))) ∧
      ∀ x, regs ≤ x → (x < D ∨ D + 128 ≤ x ∨ (x - D) % 2 = 1) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [regs] at hAr hDr
  let P : ℕ → St → Prop := fun j t =>
    Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (A - j) ∧ rd t.M xD = toWord (D + 4 * j) ∧
    rd t.M x92 = rd s.M x92 ∧ rd t.M x2 = toWord 2 ∧ rd t.M xSh = toWord 32 ∧
    rd t.M xMk = toWord (2 ^ 32 - 1) ∧
    (∀ j' < j,
      rd t.M (D + 4 * j') = toWord (encode ((rd s.M (A - j')).toNat / 2 ^ 32)) ∧
      rd t.M (D + 4 * j' + 2) = toWord (encode ((rd s.M (A - j')).toNat % 2 ^ 32))) ∧
    ∀ x, regs ≤ x → (x < D ∨ D + 4 * j ≤ x ∨ (x - D) % 2 = 1) → rd t.M x = rd s.M x
  have hE0 : ∀ i, i ≠ xC2 → i ≠ cTmp → rd (entryK xC2 xN2 (toWord 32) s.M) i = rd s.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK xC2 xN2 (toWord 32) s.M, s.o⟩ := by
    refine ⟨inv_entryK hM (by decide), by simp only [size_entryK], ?_, ?_, ?_, ?_, ?_, ?_,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hS, Nat.sub_zero]
    · rw [hE0 _ (by decide) (by decide), hD, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide)]
    · rw [hE0 _ (by decide) (by decide), h2]
    · rw [hE0 _ (by decide) (by decide), hSh]
    · rw [hE0 _ (by decide) (by decide), hMk]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [xC2]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ j t, j < 32 → P j t → P (j + 1) (decS xC2 (semXIR I expInB t)) := by
    rintro j t hj ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    rw [expInB, semXIR_seq]
    -- 1. `load xW xS`
    obtain ⟨l1, l2, li⟩ := load_sem I t i1 (d := xW) (p := xS) (x := A - j) (by decide) (by decide) i3 (by omega)
    have z1 : (semXIR I (.load xW xS) t).M.size = s.M.size := (size_sem ..).trans i2
    generalize semXIR I (.load xW xS) t = t1 at l1 l2 li z1
    have hW1 : rd t1.M xW = rd s.M (A - j) := l1.trans (i10 _ (by simp only [regs]; omega) (by omega))
    -- 2. `xV := xW >>> xSh`
    rw [semXIR_seq]
    have w2 : WF (.blk [.op .shr xV xW xSh]) := by simp +decide [WF]
    have i2' := inv_sem I w2 li
    have z2 : (semXIR I (.blk [.op .shr xV xW xSh]) t1).M.size = s.M.size := (size_sem ..).trans z1
    have h2V : rd (semXIR I (.blk [.op .shr xV xW xSh]) t1).M xV = toWord ((rd s.M (A - j)).toNat / 2 ^ 32) := by
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := li.1; simp only [xV, regs] at *; omega), hW1, l2 xSh (by decide), i7, shr32_word]
    have h2fr : ∀ y, y ≠ xV → rd (semXIR I (.blk [.op .shr xV xW xSh]) t1).M y = rd t1.M y := fun y hy =>
      rd_blk_of_not_dst I _ t1 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact hy.symm)
    generalize semXIR I (.blk [.op .shr xV xW xSh]) t1 = t2 at i2' z2 h2V h2fr
    -- 3. `basisCode xV gates32` (hi32)
    rw [semXIR_seq]
    have h3V : rd (semXIR I (basisCode xV gates32) t2).M xV = toWord (encode ((rd s.M (A - j)).toNat / 2 ^ 32)) := by
      have hdiv : (rd s.M (A - j)).toNat / 2 ^ 32 < 2 ^ 32 :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le (rd s.M (A - j)).isLt (by norm_num : 2 ^ 64 ≤ 2 ^ 32 * 2 ^ 32))
      have hdiv64 : (rd s.M (A - j)).toNat / 2 ^ 32 < 2 ^ 64 :=
        lt_of_lt_of_le hdiv (by norm_num : 2 ^ 32 ≤ 2 ^ 64)
      rw [basis_sem xV (by decide) (by decide) gates32 gates32_bounded I t2 i2', h2V,
        toNat_toWord hdiv64, change_gates32_eq hdiv]
    have h3fr : ∀ y, (y < 5 ∨ 9 ≤ y) → y ≠ xV → rd (semXIR I (basisCode xV gates32) t2).M y = rd t2.M y :=
      fun y hy1 hy2 => basis_frame xV y (by decide) (by decide) hy1 hy2 gates32 I t2 i2'
    have i3' := inv_sem I (basis_wf xV (by decide) gates32) i2'
    have z3 : (semXIR I (basisCode xV gates32) t2).M.size = s.M.size := (size_sem ..).trans z2
    generalize semXIR I (basisCode xV gates32) t2 = t3 at h3V h3fr i3' z3
    have h3D : rd t3.M xD = toWord (D + 4 * j) := by
      rw [h3fr xD (by decide) (by decide), h2fr xD (by decide), l2 xD (by decide), i4]
    -- 4. `store xD xV` (hi32 -> `D + 4*j`)
    rw [semXIR_seq]
    obtain ⟨s4a, s4b, i4'⟩ := store_sem I t3 i3' (p := xD) (v := xV) (x := D + 4 * j) (by decide) (by decide) h3D
      (by simp only [regs]; omega) (by omega) (by rw [z3]; omega)
    have z4 : (semXIR I (.store xD xV) t3).M.size = s.M.size := (size_sem ..).trans z3
    generalize semXIR I (.store xD xV) t3 = t4 at s4a s4b i4' z4
    have h4val : rd t4.M (D + 4 * j) = toWord (encode ((rd s.M (A - j)).toNat / 2 ^ 32)) := s4a.trans h3V
    have h4R : ∀ y, 9 ≤ y → y < regs → y ≠ xV → y ≠ xW → rd t4.M y = rd t.M y := fun y hy1 hy2 hv hw => by
      simp only [regs] at hy2
      rw [s4b y (by omega) (by simp only [cTmp]; omega), h3fr y (Or.inr hy1) hv, h2fr y hv, l2 y hw]
    have h4W : rd t4.M xW = rd s.M (A - j) := by
      rw [s4b xW (by simp only [xW]; omega) (by decide), h3fr xW (by decide) (by decide),
        h2fr xW (by decide), hW1]
    -- 5. `xD += 2`, `xV := xW &&& xMk`
    rw [semXIR_seq]
    set blk5 : List Prim := [.op .add xD xD x2, .op .and xV xW xMk]
    have w5 : WF (.blk blk5) := by simp +decide [blk5, WF, Prim.dst, xD, xV]
    have i5' := inv_sem I w5 i4'
    have z5 : (semXIR I (.blk blk5) t4).M.size = s.M.size := (size_sem ..).trans z4
    have h5D : rd (semXIR I (.blk blk5) t4).M xD = toWord (D + 4 * j + 2) := by
      rw [sem_blk']; simp only [blk5, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_self (by have := i4'.1; simp only [xD, regs] at *; omega),
        h4R xD (by decide) (by decide) (by decide) (by decide), i4,
        h4R x2 (by decide) (by decide) (by decide) (by decide), i6, add_toWord]
    have h5V : rd (semXIR I (.blk blk5) t4).M xV = toWord ((rd s.M (A - j)).toNat % 2 ^ 32) := by
      rw [sem_blk']; simp only [blk5, runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := i4'.1; simp only [Array.size_setIfInBounds, xV, regs] at *; omega),
        rd_set_ne (by decide), rd_set_ne (by decide), h4W,
        h4R xMk (by decide) (by decide) (by decide) (by decide), i8, and32_word]
    have h5fr : ∀ y, y ≠ xD → y ≠ xV → rd (semXIR I (.blk blk5) t4).M y = rd t4.M y := fun y hd hv =>
      rd_blk_of_not_dst I _ t4 (by
        simp only [blk5, List.mem_cons, List.not_mem_nil, or_false, Prim.dst]
        rintro p (rfl | rfl)
        · exact hd.symm
        · exact hv.symm)
    generalize semXIR I (.blk blk5) t4 = t5 at i5' z5 h5D h5V h5fr
    -- 6. `basisCode xV gates32` (lo32)
    rw [semXIR_seq]
    have h6V : rd (semXIR I (basisCode xV gates32) t5).M xV = toWord (encode ((rd s.M (A - j)).toNat % 2 ^ 32)) := by
      rw [basis_sem xV (by decide) (by decide) gates32 gates32_bounded I t5 i5', h5V,
        toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)),
        change_gates32_eq (Nat.mod_lt _ (by norm_num))]
    have h6fr : ∀ y, (y < 5 ∨ 9 ≤ y) → y ≠ xV → rd (semXIR I (basisCode xV gates32) t5).M y = rd t5.M y :=
      fun y hy1 hy2 => basis_frame xV y (by decide) (by decide) hy1 hy2 gates32 I t5 i5'
    have i6' := inv_sem I (basis_wf xV (by decide) gates32) i5'
    have z6 : (semXIR I (basisCode xV gates32) t5).M.size = s.M.size := (size_sem ..).trans z5
    generalize semXIR I (basisCode xV gates32) t5 = t6 at h6V h6fr i6' z6
    have h6D : rd t6.M xD = toWord (D + 4 * j + 2) := by
      rw [h6fr xD (by decide) (by decide), h5D]
    -- 7. `store xD xV` (lo32 -> `D + 4*j + 2`)
    rw [semXIR_seq]
    obtain ⟨s7a, s7b, i7'⟩ := store_sem I t6 i6' (p := xD) (v := xV) (x := D + 4 * j + 2) (by decide) (by decide) h6D
      (by simp only [regs]; omega) (by omega) (by rw [z6]; omega)
    have z7 : (semXIR I (.store xD xV) t6).M.size = s.M.size := (size_sem ..).trans z6
    generalize semXIR I (.store xD xV) t6 = t7 at s7a s7b i7' z7
    have h7val : rd t7.M (D + 4 * j + 2) = toWord (encode ((rd s.M (A - j)).toNat % 2 ^ 32)) := s7a.trans h6V
    have h7R : ∀ y, 9 ≤ y → y < regs → y ≠ xV → y ≠ xW → y ≠ xD → rd t7.M y = rd t.M y :=
      fun y hy1 hy2 hv hw hd' => by
        simp only [regs] at hy2
        rw [s7b y (by omega) (by simp only [cTmp]; omega), h6fr y (Or.inr hy1) hv, h5fr y hd' hv,
          h4R y hy1 (by simp only [regs]; omega) hv hw]
    -- 8. `xS -= 1`, `xD += 2`
    set blk8 : List Prim := [.op .sub xS xS cOne, .op .add xD xD x2]
    have w8 : WF (.blk blk8) := by simp +decide [blk8, WF, Prim.dst, xS, xD]
    have i8' := inv_sem I w8 i7'
    have z8 : (semXIR I (.blk blk8) t7).M.size = s.M.size := (size_sem ..).trans z7
    have h8S : rd (semXIR I (.blk blk8) t7).M xS = toWord (A - (j + 1)) := by
      have h1t7 : rd t7.M cOne = 1 := i7'.2 0 (by decide)
      rw [sem_blk']; simp only [blk8, runPrims, List.foldl, Prim.run]
      rw [rd_set_ne (by decide), rd_set_self (by have := i7'.1; simp only [xS, regs] at *; omega),
        h7R xS (by decide) (by decide) (by decide) (by decide) (by decide), i3,
        h1t7, show (1 : Word) = toWord 1 from rfl,
        sub_toWord (by omega) (by omega), Nat.sub_sub]
    have h8D : rd (semXIR I (.blk blk8) t7).M xD = toWord (D + 4 * (j + 1)) := by
      rw [sem_blk']; simp only [blk8, runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := i7'.1; simp only [Array.size_setIfInBounds, xD, regs] at *; omega),
        rd_set_ne (by decide), rd_set_ne (by decide),
        s7b xD (by simp only [xD]; omega) (by decide), h6D,
        h7R x2 (by decide) (by decide) (by decide) (by decide) (by decide), i6, add_toWord,
        show D + 4 * j + 2 + 2 = D + 4 * (j + 1) by omega]
    have h8fr : ∀ y, y ≠ xS → y ≠ xD → rd (semXIR I (.blk blk8) t7).M y = rd t7.M y := fun y hs' hd' =>
      rd_blk_of_not_dst I _ t7 (by
        simp only [blk8, List.mem_cons, List.not_mem_nil, or_false, Prim.dst]
        rintro p (rfl | rfl)
        · exact hs'.symm
        · exact hd'.symm)
    generalize semXIR I (.blk blk8) t7 = t8 at i8' z8 h8S h8D h8fr
    have hd : ∀ x, x ≠ xC2 → rd (decS xC2 t8).M x = rd t8.M x := fun x hx => rd_decS (Ne.symm hx) _
    have hH : ∀ x, regs ≤ x → x ≠ D + 4 * j → x ≠ D + 4 * j + 2 → rd (decS xC2 t8).M x = rd t.M x :=
      fun x hx hx1 hx2 => by
        simp only [regs] at hx
        rw [hd x (by simp only [xC2]; omega), h8fr x (by simp only [xS]; omega) (by simp only [xD]; omega),
          s7b x hx2 (by simp only [cTmp]; omega), h6fr x (Or.inr (by omega)) (by simp only [xV]; omega),
          h5fr x (by simp only [xD]; omega) (by simp only [xV]; omega),
          s4b x hx1 (by simp only [cTmp]; omega), h3fr x (Or.inr (by omega)) (by simp only [xV]; omega),
          h2fr x (by simp only [xV]; omega), l2 x (by simp only [xW]; omega)]
    refine ⟨inv_decS i8' (by decide), by rw [size_decS, z8], ?_, ?_, ?_, ?_, ?_, ?_, fun j' hj' => ?_,
      fun x hx hxo => ?_⟩
    · rw [hd _ (by decide), h8S]
    · rw [hd _ (by decide), h8D]
    · rw [hd _ (by decide), h8fr _ (by decide) (by decide),
        h7R x92 (by decide) (by decide) (by decide) (by decide) (by decide), i5]
    · rw [hd _ (by decide), h8fr _ (by decide) (by decide),
        h7R x2 (by decide) (by decide) (by decide) (by decide) (by decide), i6]
    · rw [hd _ (by decide), h8fr _ (by decide) (by decide),
        h7R xSh (by decide) (by decide) (by decide) (by decide) (by decide), i7]
    · rw [hd _ (by decide), h8fr _ (by decide) (by decide),
        h7R xMk (by decide) (by decide) (by decide) (by decide) (by decide), i8]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
      · exact ⟨(hH _ (by simp only [regs]; omega) (by omega) (by omega)).trans (i9 j' hj').1,
          (hH _ (by simp only [regs]; omega) (by omega) (by omega)).trans (i9 j' hj').2⟩
      · refine ⟨?_, ?_⟩
        · rw [hd _ (by simp only [xC2]; omega), h8fr _ (by simp only [xS]; omega) (by simp only [xD]; omega),
            s7b _ (by omega) (by simp only [cTmp]; omega), h6fr _ (Or.inr (by omega)) (by simp only [xV]; omega),
            h5fr _ (by simp only [xD]; omega) (by simp only [xV]; omega), h4val]
        · rw [hd _ (by simp only [xC2]; omega), h8fr _ (by simp only [xS]; omega) (by simp only [xD]; omega), h7val]
    · rw [hH x hx (by omega) (by omega), i10 x hx (by omega)]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := loopK_run I expInB P s hM (c := xC2) (n := xN2) (K := 32)
    (by decide) (by decide) (by decide) hN (by norm_num) h0 hstep
  exact ⟨f1, f2, f3, f4.trans (by norm_num), f5, f6, f7, f8, f9, fun x hx hxo => f10 x hx (by omega)⟩

/-! ## The outer position loop (`2^h` positions) -/

/-- **Level 0's expansion on the machine (`A3b`)**: lane `k < 64` of position `p < 2^h`
(two words at `buf + 2 * (64 * p + k)`) holds `(encode (u32 lane 63 - k of row p), 0)`,
and the heap outside `[buf, buf + 128 * 2^h)` is untouched. -/
theorem expIRB_sem (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 32 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 128 * 2 ^ h ≤ s.M.size) (hdis : base + 32 * 2 ^ h ≤ buf ∨ buf + 128 * 2 ^ h ≤ base) :
    let s' := semXIR I (expIRB h base buf) s
    Inv s'.M ∧ s'.o = s.o ∧
      (∀ p < 2 ^ h, ∀ k < 64,
        rd s'.M (buf + 2 * (64 * p + k)) =
          toWord (encode (if k % 2 = 0
            then (rd s.M (base + 32 * p + (31 - k / 2))).toNat / 2 ^ 32
            else (rd s.M (base + 32 * p + (31 - k / 2))).toNat % 2 ^ 32)) ∧
        rd s'.M (buf + 2 * (64 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have hs := hM.1
  have hH : 2 ^ h < 2 ^ 64 := by omega
  simp only [regs] at hb hbuf hs
  have ho : s'.o = s.o := sem_o I _ s (by
    simp [expIRB, expOutB, expInB, hasOut, zeroIR, zeroBody, hasOut_basisCode])
  suffices H : Inv s'.M ∧
      (∀ p < 2 ^ h, ∀ k < 64,
        rd s'.M (buf + 2 * (64 * p + k)) =
          toWord (encode (if k % 2 = 0
            then (rd s.M (base + 32 * p + (31 - k / 2))).toNat / 2 ^ 32
            else (rd s.M (base + 32 * p + (31 - k / 2))).toNat % 2 ^ 32)) ∧
        rd s'.M (buf + 2 * (64 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x by
    exact ⟨H.1, ho, H.2.1, H.2.2⟩
  simp only [s', expIRB, semXIR_seq]
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s hM (n := 128 * 2 ^ h) (dst := buf) (by omega)
    (by simp only [regs]; omega) hbuf2 hsz
  have z1 := size_sem I (zeroIR (128 * 2 ^ h) buf) s
  generalize semXIR I (zeroIR (128 * 2 ^ h) buf) s = s1 at c1 c2 c3 z1
  have wpre : WF (.blk (expPreB h base buf)) := by
    simp +decide [expPreB, WF, Prim.dst, xS, xD, x2, x92, xSh, xMk, xN1]
  have a3 := inv_sem I wpre c3
  have z2 := size_sem I (.blk (expPreB h base buf)) s1
  have hpre :
      rd (semXIR I (.blk (expPreB h base buf)) s1).M xS = toWord (base + 31) ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M xD = toWord buf ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M x2 = toWord 2 ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M x92 = toWord 64 ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M xSh = toWord 32 ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M xMk = toWord (2 ^ 32 - 1) ∧
      rd (semXIR I (.blk (expPreB h base buf)) s1).M xN1 = toWord (2 ^ h) ∧
      ∀ x, regs ≤ x → rd (semXIR I (.blk (expPreB h base buf)) s1).M x = rd s1.M x := by
    have hs1 : regs ≤ s1.M.size := c3.1
    simp only [regs] at hs1
    simp only [expPreB, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, xS, xD, x2, x92, xSh, xMk, xN1]; omega))
        only [rd_set_self]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [xS, xD, x2, x92, xSh, xMk, xN1]; omega)) only [rd_set_ne]
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, a2⟩ := hpre
  generalize semXIR I (.blk (expPreB h base buf)) s1 = s0 at a2 a3 z2 q1 q2 q3 q4 q5 q6 q7
  have hS0 : ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * 2 ^ h ≤ x) → rd s0.M x = rd s.M x := fun x hx hx' => by
    rw [a2 x hx, c2 x hx hx']
  let Q : ℕ → St → Prop := fun p t =>
    Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (base + 32 * p + 31) ∧
    rd t.M xD = toWord (buf + 128 * p) ∧ rd t.M x2 = toWord 2 ∧ rd t.M x92 = toWord 64 ∧
    rd t.M xSh = toWord 32 ∧ rd t.M xMk = toWord (2 ^ 32 - 1) ∧
    (∀ p' < p, ∀ j < 32,
      rd t.M (buf + 128 * p' + 4 * j) = toWord (encode ((rd s.M (base + 32 * p' + 31 - j)).toNat / 2 ^ 32)) ∧
      rd t.M (buf + 128 * p' + 4 * j + 2) = toWord (encode ((rd s.M (base + 32 * p' + 31 - j)).toNat % 2 ^ 32))) ∧
    ∀ x, regs ≤ x → (x < buf ∨ buf + 128 * p ≤ x ∨ (x - buf) % 2 = 1) → rd t.M x = rd s0.M x
  have hE0 : ∀ i, i ≠ xC1 → i ≠ cTmp → rd (entryK xC1 xN1 (toWord (2 ^ h)) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : Q 0 ⟨entryK xC1 xN1 (toWord (2 ^ h)) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK a3 (by decide), by simp only [size_entryK, z2, z1], ?_, ?_, ?_, ?_, ?_, ?_,
      fun p' hp' => absurd hp' (Nat.not_lt_zero _), fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), q1, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q2, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q3]
    · rw [hE0 _ (by decide) (by decide), q4]
    · rw [hE0 _ (by decide) (by decide), q5]
    · rw [hE0 _ (by decide) (by decide), q6]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [xC1]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ p t, p < 2 ^ h → Q p t → Q (p + 1) (decS xC1 (semXIR I expOutB t)) := by
    rintro p t hp ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    rw [expOutB, semXIR_seq]
    have w1 : WF (.blk [.const xN2 (toWord 32)]) := by simp +decide [WF]
    have b3 := inv_sem I w1 i1
    have z3 : (semXIR I (.blk [.const xN2 (toWord 32)]) t).M.size = s.M.size := (size_sem ..).trans i2
    have hN1 : rd (semXIR I (.blk [.const xN2 (toWord 32)]) t).M xN2 = toWord 32 := by
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      exact rd_set_self (by have := i1.1; simp only [xN2, regs] at *; omega)
    have b2 : ∀ y, y ≠ xN2 → rd (semXIR I (.blk [.const xN2 (toWord 32)]) t).M y = rd t.M y := fun y hy =>
      rd_blk_of_not_dst I _ t (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact hy.symm)
    generalize semXIR I (.blk [.const xN2 (toWord 32)]) t = t1 at b3 z3 hN1 b2
    rw [semXIR_seq]
    have hp1 : 32 * p + 32 ≤ 32 * 2 ^ h := by omega
    have hp2 : 128 * p + 128 ≤ 128 * 2 ^ h := by omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := expInner_semB I t1 b3
      (A := base + 32 * p + 31) (D := buf + 128 * p)
      ((b2 xS (by decide)).trans i3) ((b2 xD (by decide)).trans i4)
      ((b2 x2 (by decide)).trans i5) ((b2 xSh (by decide)).trans i7)
      ((b2 xMk (by decide)).trans i8) hN1 (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (.loopK xC2 xN2 (toWord 32) expInB) t1 = t2 at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
    have w3 : WF (.blk [.op .add xS xS x92]) := by simp +decide [WF]
    have d3 := inv_sem I w3 g1
    have z4 : (semXIR I (.blk [.op .add xS xS x92]) t2).M.size = s.M.size := (size_sem ..).trans (g2.trans z3)
    have dS : rd (semXIR I (.blk [.op .add xS xS x92]) t2).M xS = toWord (base + 32 * (p + 1) + 31) := by
      rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by have := g1.1; simp only [xS, regs] at *; omega), g3, g5, b2 x92 (by decide), i6, add_toWord]
      congr 1; omega
    have d2 : ∀ y, y ≠ xS → rd (semXIR I (.blk [.op .add xS xS x92]) t2).M y = rd t2.M y := fun y hy =>
      rd_blk_of_not_dst I _ t2 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact hy.symm)
    generalize semXIR I (.blk [.op .add xS xS x92]) t2 = t3 at d3 z4 dS d2
    have hd : ∀ x, x ≠ xC1 → rd (decS xC1 t3).M x = rd t3.M x := fun x hx => rd_decS (Ne.symm hx) _
    have hT : ∀ x, regs ≤ x → rd (decS xC1 t3).M x = rd t2.M x := fun x hx => by
      simp only [regs] at hx
      rw [hd x (by simp only [xC1]; omega), d2 x (by simp only [xS]; omega)]
    refine ⟨inv_decS d3 (by decide), by rw [size_decS, z4], ?_, ?_, ?_, ?_, ?_, ?_,
      fun p' hp' j hj => ?_, fun x hx hxo => ?_⟩
    · rw [hd _ (by decide), dS]
    · rw [hd _ (by decide), d2 _ (by decide), g4, show buf + 128 * p + 128 = buf + 128 * (p + 1) by omega]
    · rw [hd _ (by decide), d2 _ (by decide), g6]
    · rw [hd _ (by decide), d2 _ (by decide), g5, b2 x92 (by decide), i6]
    · rw [hd _ (by decide), d2 _ (by decide), g7]
    · rw [hd _ (by decide), d2 _ (by decide), g8]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hp' with hp' | rfl
      · exact ⟨by
          rw [hT _ (by simp only [regs]; omega), g10 _ (by simp only [regs]; omega) (Or.inl (by omega)),
            b2 _ (by simp only [xN2]; omega), (i9 p' hp' j hj).1],
          by
          rw [hT _ (by simp only [regs]; omega), g10 _ (by simp only [regs]; omega) (Or.inl (by omega)),
            b2 _ (by simp only [xN2]; omega), (i9 p' hp' j hj).2]⟩
      · have hSrcEq : rd t1.M (base + 32 * p' + 31 - j) = rd s.M (base + 32 * p' + 31 - j) := by
          rw [b2 _ (by simp only [xN2]; omega), i10 _ (by simp only [regs]; omega) (by omega),
            hS0 _ (by simp only [regs]; omega) (by omega)]
        exact ⟨by rw [hT _ (by simp only [regs]; omega), (g9 j hj).1, hSrcEq],
          by rw [hT _ (by simp only [regs]; omega), (g9 j hj).2, hSrcEq]⟩
    · rw [hT x hx, g10 x hx (by omega), b2 x (by simp only [regs] at hx; simp only [xN2]; omega),
        i10 x hx (by omega)]
  obtain ⟨f1, -, -, -, -, -, -, -, f9, f10⟩ := loopK_run I expOutB Q s0 a3 (c := xC1) (n := xN1) (K := 2 ^ h)
    (by decide) (by decide) (by decide) q7 hH h0 hstep
  refine ⟨f1, fun p hp k hk => ⟨?_, ?_⟩, fun x hx hx' => ?_⟩
  · have hj : k / 2 < 32 := by omega
    have hidx : base + 32 * p + 31 - k / 2 = base + 32 * p + (31 - k / 2) := by omega
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte]
      rw [show buf + 2 * (64 * p + k) = buf + 128 * p + 4 * (k / 2) by omega,
        (f9 p hp (k / 2) hj).1, hidx]
    · simp only [he, ↓reduceIte]
      rw [show buf + 2 * (64 * p + k) = buf + 128 * p + 4 * (k / 2) + 2 by omega,
        (f9 p hp (k / 2) hj).2, hidx]
  · have e := c1 (2 * (64 * p + k) + 1) (by omega)
    rw [← Nat.add_assoc] at e
    rw [f10 _ (by simp only [regs]; omega) (by omega), a2 _ (by simp only [regs]; omega), e]
  · rw [f10 x hx (by omega), hS0 x hx hx']

end Lvm6.XB
