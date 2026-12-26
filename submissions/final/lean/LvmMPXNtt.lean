import LvmXField
import LvmXLookup
import PackedBundle0046

section BroadPackedBundle0073
section ScopeLvmXLoop
-- WP-13b: shared loop, frame and word lemmas of the decoder's `XIR` programs.
-- adapted from rf-k/submissions/flock-recursive/lean@8bff272b: FRXRead.lean (`shr_toWord` … `rd_decS_self`,
-- `LoK`, `hframeK`, `entryK_count`), FRXFwd.lean (`iterL_ind`, `loopK_eq`, word facts) and FRXBary.lean
-- (`loopK_run`), verbatim; namespace `FR.X` → `Lvm.X`. `load_sem`, `store_sem`, `rdK_toWord` are new.



/-!
# Loops by invariant, heap frames, word arithmetic

* `iterL_ind`, `loopK_eq`, **`loopK_run`**: a `loopK` whose count register holds `K` runs its
  body `K` times; an invariant preserved by the body holds after it.
* `LoK`, **`hframeK`**: store-free code with counted loops and register destinations keeps every
  heap cell.
* `entryK_count`, `inv_entryK`, `inv_decS`, `rd_decS_self`: the loop entry and decrement.
* Word facts: `divu_toWord`, `remu_toWord`, `mul_toWord`, `shr_toWord`, `shl_toWord`,
  `and_one_toWord`, `bit_eq`, `mask_bit`.
-/

namespace Lvm.X

open RecursionFast

attribute [local irreducible] entryK storeM


/-! ## Words -/

theorem shr_toWord {a k : ℕ} (ha : a < 2 ^ 64) (hk : k < 64) :
    XOp.shr.eval (toWord a) (toWord k) = toWord (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_ushiftRight, toNat_toWord ha, toNat_toWord (by (clear * - hk; omega) : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk, toNat_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) ha),
    Nat.shiftRight_eq_div_pow]

theorem shl_toWord {a k : ℕ} (hk : k < 64) (hb : a * 2 ^ k < 2 ^ 64) :
    XOp.shl.eval (toWord a) (toWord k) = toWord (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  have ha : a < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hb
  rw [BitVec.toNat_shiftLeft, toNat_toWord ha, toNat_toWord (by (clear * - hk; omega) : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk, toNat_toWord hb, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb]

theorem and_one_toWord {a : ℕ} (ha : a < 2 ^ 64) :
    XOp.and.eval (toWord a) 1 = toWord (a % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_and, toNat_toWord ha, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, toNat_toWord (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - a; omega)))]

theorem bit_eq (p h : ℕ) : p / 2 ^ h % 2 = if p.testBit h then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases e : p / 2 ^ h % 2 = 1
  · simp [e]
  · simp [e]; (clear * - p h e; omega)


/-! ## Heap frames of store-free code with counted loops -/

/-- No store, no tape-length loop, register destinations; `loopK` counters registers. -/
def LoK : XIR → Prop
  | .blk ps => ∀ p ∈ ps, p.dst < regs
  | .load d _ => d < regs
  | .input d _ => d < regs
  | .out _ => True
  | .seq p q => LoK p ∧ LoK q
  | .ite _ p q => LoK p ∧ LoK q
  | .loopK c _ _ b => c < regs ∧ LoK b
  | _ => False

theorem iterL_hframe {f : St → St} {c : ℕ} (hc : c < regs)
    (hf : ∀ s, ∀ x, regs ≤ x → rd (f s).M x = rd s.M x) :
    ∀ k s, ∀ x, regs ≤ x → rd (iterL f c k s).M x = rd s.M x
  | 0, _, _, _ => rfl
  | k + 1, s, x, hx => (iterL_hframe hc hf k _ x hx).trans
      ((rd_decS (by (clear * - hc hx; omega)) _).trans (hf s x hx))

/-- **Heap frame** for `LoK` code. -/
theorem hframeK (I : Array Word) : ∀ (P : XIR) (s : St), LoK P → ∀ x, regs ≤ x →
    rd (semXIR I P s).M x = rd s.M x
  | .blk _, _, h, _, hx => rd_runPrims_of_not_writes (fun p hp he => by have := h p hp; (clear * - hx he this; omega)) _
  | .load _ _, _, h, _, hx => rd_set_ne (by simp only [LoK] at h; omega)
  | .input _ _, _, h, _, hx => rd_set_ne (by simp only [LoK] at h; omega)
  | .out _, _, _, _, _ => rfl
  | .seq p q, s, h, x, hx => (hframeK I q _ h.2 x hx).trans (hframeK I p s h.1 x hx)
  | .ite _ p q, s, h, x, hx => by
    simp only [semXIR]; split
    · exact hframeK I q s h.2 x hx
    · exact hframeK I p s h.1 x hx
  | .loopK c n K b, s, h, x, hx => by
    simp only [semXIR]
    rw [iterL_hframe h.1 (fun s' x' hx' => hframeK I b s' h.2 x' hx') _ _ x hx]
    exact entryK_frame _ (by have := h.1; (clear * - hx this; omega)) (by simp only [cTmp, regs] at *; (clear * - hx; omega))
  | .store .., _, h, _, _ => h.elim
  | .loopT .., _, h, _, _ => h.elim

/-- The count of a `loopK` whose count register holds `K`. -/
theorem entryK_count {c n : ℕ} {K : Word} {M : Mem} (hM : Inv M) (hc : 4 < c) (hcr : c < regs)
    (hn : n ≠ c) (hN : rd M n = K) : rd (entryK c n K M) c = K := by
  have hs := hM.1
  unfold entryK
  dsimp only
  have h1 : rd (M.setIfInBounds c K) n = K := by rw [rd_set_ne (Ne.symm hn), hN]
  have h2 : rd (M.setIfInBounds c K) c = K := rd_set_self (by simp only [regs] at *; (clear * - hc hcr hs; omega))
  rw [h1, h2, rd_set_self (by simp only [size_set, cTmp, regs] at *; (clear * - hs; omega))]
  have : XOp.ltu.eval K K = 0 := by simp [XOp.eval]
  rw [this, if_pos rfl, rd_set_ne (by simp only [cTmp]; (clear * - hc; omega)), h2]

theorem inv_entryK {c n : ℕ} {K : Word} {M : Mem} (hM : Inv M) (hc : 4 < c) :
    Inv (entryK c n K M) :=
  inv_of_frame hM (size_entryK ..) fun i hi =>
    entryK_frame _ (by (clear * - hc hi; omega)) (by simp only [cTmp]; (clear * - hi; omega))

theorem inv_decS {c : ℕ} {s : St} (hM : Inv s.M) (hc : 4 ≤ c) : Inv (decS c s).M :=
  inv_of_frame hM (size_decS ..) fun i hi => rd_decS (by (clear * - hc hi; omega)) _

theorem rd_decS_self {c : ℕ} {s : St} (hM : Inv s.M) (hcr : c < regs) {m : ℕ}
    (h : rd s.M c = toWord (m + 1)) (hm : m + 1 < 2 ^ 64) : rd (decS c s).M c = toWord m := by
  have hs := hM.1
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [decS]
  rw [rd_set_self (by simp only [regs] at *; (clear * - hcr hs; omega)), h, h1, show (1 : Word) = toWord 1 from rfl,
    sub_toWord hm (by (clear * - hm; omega))]
  rfl

/-! ## The lookup on a sorted index -/

/-! ## Loops by invariant -/

theorem iterL_ind {f : St → St} {c m : ℕ} (P : ℕ → St → Prop)
    (h : ∀ j s, j < m → P j s → P (j + 1) (decS c (f s))) :
    ∀ k j s, j + k ≤ m → P j s → P (j + k) (iterL f c k s)
  | 0, _, _, _, hP => hP
  | k + 1, j, s, hk, hP => by
    rw [show j + (k + 1) = (j + 1) + k by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
    exact iterL_ind P h k (j + 1) _ (by (clear * - hk; omega)) (h j s (by (clear * - hk; omega)) hP)

theorem loopK_eq (I : Array Word) {c n : ℕ} {K : Word} (b : XIR) (s : St) (hM : Inv s.M)
    (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c) (hN : rd s.M n = K) :
    semXIR I (.loopK c n K b) s = iterL (semXIR I b) c K.toNat ⟨entryK c n K s.M, s.o⟩ := by
  simp only [semXIR, entryK_count hM hc hcr hn hN]


/-! ## Word facts -/

theorem divu_toWord {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    XOp.divu.eval (toWord a) (toWord b) = toWord (a / b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_udiv, toNat_toWord ha, toNat_toWord hb,
    toNat_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem remu_toWord {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    XOp.remu.eval (toWord a) (toWord b) = toWord (a % b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_umod, toNat_toWord ha, toNat_toWord hb,
    toNat_toWord (lt_of_le_of_lt (Nat.mod_le _ _) ha)]

theorem mul_toWord (a b : ℕ) : XOp.mul.eval (toWord a) (toWord b) = toWord (a * b) :=
  (BitVec.ofNat_mul a b).symm

/-- The branch-free bit mask: `v` if bit `j` of `b` is set, else `0`. -/
theorem mask_bit (v : Word) {b j : ℕ} (hb : b < 2 ^ 64) (hj : j < 64) :
    XOp.and.eval v (XOp.sub.eval 0 (XOp.and.eval (XOp.shr.eval (toWord b) (toWord j)) 1)) =
      if b.testBit j then v else 0 := by
  rw [shr_toWord hb hj, and_one_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) hb), bit_eq]
  by_cases h : b.testBit j
  · rw [if_pos h, if_pos h]
    show v &&& (0 - toWord 1) = v
    rw [show (0 : Word) - toWord 1 = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
  · rw [if_neg h, if_neg h]
    show v &&& (0 - toWord 0) = 0
    rw [show (0 : Word) - toWord 0 = 0 by decide]
    exact BitVec.eq_of_toNat_eq (by simp)

theorem xor_zero' (a : Word) : a ^^^ 0 = a := BitVec.eq_of_toNat_eq (by simp)


/-! ## Helpers -/

/-- **A generic `loopK` run**: an invariant `P` preserved by the body for `j < K` holds after the
loop. -/
theorem loopK_run (I : Array Word) {c n K : ℕ} (b : XIR) (P : ℕ → St → Prop) (s : St)
    (hM : Inv s.M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c) (hN : rd s.M n = toWord K)
    (hK : K < 2 ^ 64) (h0 : P 0 ⟨entryK c n (toWord K) s.M, s.o⟩)
    (hstep : ∀ j s, j < K → P j s → P (j + 1) (decS c (semXIR I b s))) :
    P K (semXIR I (.loopK c n (toWord K) b) s) := by
  rw [loopK_eq I b s hM hc hcr hn hN, toNat_toWord hK]
  simpa using iterL_ind P hstep K 0 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - K; omega))) h0

theorem toWord_zero' : toWord 0 = (0 : Word) := rfl

theorem toWord_mul' (a b : ℕ) : toWord a * toWord b = toWord (a * b) := (BitVec.ofNat_mul a b).symm

/-! ## One-word heap loads and stores (a `K` element is one word) -/

/-- **A heap load** `d := M[M[p]]` (`M[p] = x`). -/
theorem load_sem (I : Array Word) (s : St) (hM : Inv s.M) {d p x : ℕ} (hd : 4 ≤ d)
    (hdr : d < regs) (hP : rd s.M p = toWord x) (hx2 : x < 2 ^ 64) :
    rd (semXIR I (.load d p) s).M d = rd s.M x ∧
    (∀ i, i ≠ d → rd (semXIR I (.load d p) s).M i = rd s.M i) ∧
    Inv (semXIR I (.load d p) s).M := by
  have hs := hM.1
  have e : semXIR I (.load d p) s = ⟨s.M.setIfInBounds d (rd s.M (rd s.M p).toNat), s.o⟩ := rfl
  refine ⟨?_, fun i hi => ?_, inv_sem I (P := .load d p) hd hM⟩ <;> rw [e]
  · rw [rd_set_self (by simp only [regs] at *; (clear * - hd hdr hs; omega)), hP, toNat_toWord hx2]
  · exact rd_set_ne (Ne.symm hi)

/-- **A heap store** `M[M[p]] := M[v]` (`M[p] = x ≥ regs`); the compiler's scratch `cTmp` and
the cell `x` change, nothing else. -/
theorem store_sem (I : Array Word) (s : St) (hM : Inv s.M) {p v x : ℕ} (hpT : p ≠ cTmp)
    (hvT : v ≠ cTmp) (hP : rd s.M p = toWord x) (hx : regs ≤ x) (hx2 : x < 2 ^ 64)
    (hxs : x < s.M.size) :
    rd (semXIR I (.store p v) s).M x = rd s.M v ∧
    (∀ i, i ≠ x → i ≠ cTmp → rd (semXIR I (.store p v) s).M i = rd s.M i) ∧
    Inv (semXIR I (.store p v) s).M := by
  have e : semXIR I (.store p v) s = ⟨storeM s.M p v, s.o⟩ := rfl
  have hxT : x ≠ cTmp := by simp only [regs, cTmp] at *; (clear * - hx hx2; omega)
  refine ⟨?_, fun i hi hiT => ?_, inv_sem I (P := .store p v) hpT hM⟩ <;> rw [e]
  · rw [rd_storeM hM hP hx hx2 hxs hpT hvT hxT, if_pos rfl]
  · rw [rd_storeM hM hP hx hx2 hxs hpT hvT hiT, if_neg hi]

/-- `ptK`'s words: the domain point of `j` is the word `j` read as a `K` element. -/
theorem rdK_toWord {M : Mem} {a j : ℕ} (h : rd M a = toWord j) :
    rdK M a = BF64.ofBitVec (BitVec.ofNat 64 j) := by
  rw [rdK, h]; rfl

end Lvm.X

end ScopeLvmXLoop

section ScopeLvmXAgree
-- WP-13b: the agreement phase of the `C_rec` decoder (BLUEPRINT §6.2 step 5).
-- adapted from rf-k/submissions/flock-recursive/lean/FRXAgree.lean@8bff272b (`appendIR`, `scanBody`,
-- `scanIR`, `scanBody_sem`, `scanIR_sem`, `scanL_succ`: the append, the per-position step and the scan
-- loop, with FR's flag test replaced by lvm's fold-and-compare); the fold (`macC`, `laneBody`,
-- `foldIR`) and the comparison (`testIR`) are new.



-- (GOLF2: 6 declarations that `certified` does not use moved verbatim to `LvmNodeSoundCircOff`, outside its import closure.)

/-!
# The agreement set on the machine: the fold, the comparison with `Enc₀(f₁)`, the list

* `agreeIR wB qB eB agB`: for every position `q < 2^15`, the fold's three coordinates
  `Σ_{l<64} eq_c(l)·wd(q, 63 − l)` (`foldC`), compared with the three coordinates of `Enc₀(f₁)[q]`
  at `eB + c·2^15 + q`; the position is appended to the list at `agB` when all three agree
  (`agreeIR_sem`: the count is `|agreeW|` and the list is `agreeW`).
* `agreeW_eq_agreeL`: with the table of `eq(α, ·)` and `Enc₀(f₁)`'s coordinates, `agreeW` is the
  pure decoder's `agreeL` (`mkE` is injective).

The table of `eq(α, l)`'s coordinates (`qB + 3l + c`) is `LvmXEqT`'s. Registers `188 … 205`.
-/

namespace Lvm.X

open RecursionFast Finset Lvm.Nb CompPoly.Extension BF64

attribute [local irreducible] entryK storeM

/-! ## Registers -/

/-- The position `q`. -/ def gQ : ℕ := 188
/-- The word pointer. -/ def gPw : ℕ := 189
/-- The table pointer. -/ def gPe : ℕ := 190
/-- Accumulator, coordinate 0. -/ def gA0 : ℕ := 191
/-- Accumulator, coordinate 1. -/ def gA1 : ℕ := 192
/-- Accumulator, coordinate 2. -/ def gA2 : ℕ := 193
/-- A word of `wd`. -/ def gV : ℕ := 194
/-- A table coordinate. -/ def gE : ℕ := 195
/-- A product. -/ def gT : ℕ := 196
/-- An address. -/ def gX : ℕ := 197
/-- The agreement flag. -/ def gZ : ℕ := 198
/-- A second flag. -/ def gZ2 : ℕ := 199
/-- The count of listed positions. -/ def gCnt : ℕ := 200
/-- Constant scratch. -/ def gK : ℕ := 201
/-- The outer loop's counter. -/ def gC1 : ℕ := 202
/-- Its count. -/ def gN1 : ℕ := 203
/-- The inner loop's counter. -/ def gC2 : ℕ := 204
/-- Its count. -/ def gN2 : ℕ := 205

/-! ## The fold at a position -/

/-- One coordinate's multiply-accumulate: `gE := M[gPe]`, `a ^= gE · gV`, `gPe += 1`. -/
def macC (a : ℕ) : XIR :=
  .seq (.load gE gPe) (.blk (mulKC gT gE gV ++ [.op .xor a a gT, .op .add gPe gPe cOne]))

/-- One lane: `gV := M[gPw]`, `gPw −= 1`, the three coordinates. -/
def laneBody : XIR :=
  .seq (.load gV gPw) (.seq (.blk [.op .sub gPw gPw cOne]) (.seq (macC gA0) (.seq (macC gA1)
    (macC gA2))))

/-- **The fold at the position `gQ`**: `gA_c := Σ_{l<64} eq_c(l) · wd(q, 63 − l)`. -/
def foldIR (wB qB : ℕ) : XIR :=
  .seq (.blk [.const gA0 0, .const gA1 0, .const gA2 0, .const gK 64, .op .mul gPw gQ gK,
      .const gK (toWord (wB + 63)), .op .add gPw gPw gK, .const gPe (toWord qB), .const gN2 64])
    (.loopK gC2 gN2 64 laneBody)

/-! ## The comparison, the append, the scan -/

/-- **The comparison** with `Enc₀(f₁)[q]`'s coordinates at `eB + c·2^15 + q`:
`gZ := [all three equal]`. -/
def testIR (eB : ℕ) : XIR :=
  .seq (.blk [.const gK (toWord eB), .op .add gX gQ gK]) (.seq (.load gE gX)
    (.seq (.blk [.op .eq gZ gE gA0, .const gK (toWord (2 ^ 15)), .op .add gX gX gK])
      (.seq (.load gE gX) (.seq (.blk [.op .eq gZ2 gE gA1, .op .and gZ gZ gZ2, .op .add gX gX gK])
        (.seq (.load gE gX) (.blk [.op .eq gZ2 gE gA2, .op .and gZ gZ gZ2]))))))

/-- The listing step: `M[agB + cnt] := q`, `cnt += 1`. -/
def appendIR (agB : ℕ) : XIR :=
  .seq (.blk [.const gK (toWord agB), .op .add gX gCnt gK])
    (.seq (.store gX gQ) (.blk [.op .add gCnt gCnt cOne]))

/-- **One position**: the fold, the comparison, the append, `q += 1`. -/
def posBody (wB qB eB agB : ℕ) : XIR :=
  .seq (foldIR wB qB) (.seq (testIR eB) (.seq (.ite gZ (appendIR agB) (.blk []))
    (.blk [.op .add gQ gQ cOne])))

/-- **The agreement scan** over the positions `q < 2^15`. -/
def agreeIR (wB qB eB agB : ℕ) : XIR :=
  .seq (.blk [.const gQ 0, .const gCnt 0, .const gN1 (toWord (2 ^ 15))])
    (.loopK gC1 gN1 (toWord (2 ^ 15)) (posBody wB qB eB agB))

/-! ## Well formed, no tape loop, no output, cost -/

theorem wf_agreeIR (wB qB eB agB : ℕ) : WF (agreeIR wB qB eB agB) := by
  simp +decide [agreeIR, posBody, foldIR, laneBody, macC, testIR, appendIR, mulKC, redC, WF,
    Writes, Prim.dst, gQ, gPw, gPe, gA0, gA1, gA2, gV, gE, gT, gX, gZ, gZ2, gCnt, gK, gC1, gN1,
    gC2, gN2, cTmp, regs]

theorem noLoopT_agreeIR (wB qB eB agB : ℕ) : NoLoopT (agreeIR wB qB eB agB) := by
  simp [agreeIR, posBody, foldIR, laneBody, macC, testIR, appendIR, NoLoopT]

theorem outs_agreeIR (wB qB eB agB t : ℕ) : outs (agreeIR wB qB eB agB) t = 0 := by
  simp [agreeIR, posBody, foldIR, laneBody, macC, testIR, appendIR, outs]

theorem cost_posBody (wB qB eB agB t : ℕ) : cost (posBody wB qB eB agB) t = 4290 := by
  simp only [posBody, foldIR, laneBody, macC, testIR, appendIR, cost, blkSteps, mulKC, redC,
    List.length_cons, List.length_nil, List.cons_append, List.nil_append]
  norm_num

/-- **The agreement scan's cost**: `2^15` positions of `4,290` steps (`≈ 2^27.1`). -/
theorem cost_agreeIR (wB qB eB agB t : ℕ) :
    cost (agreeIR wB qB eB agB) t = 140673038 := by
  simp only [agreeIR, cost, cost_posBody, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord (show 2 ^ 15 < 2 ^ 64 by norm_num)]
  norm_num

/-! ## Word helpers -/

theorem wK_inj {x y : Word} : wK x = wK y ↔ x = y :=
  ⟨fun h => by simpa [wK] using congrArg BF64.toBitVec h, fun h => h ▸ rfl⟩

theorem sem_blk' (I : Array Word) (ps : List Prim) (s : St) :
    semXIR I (.blk ps) s = ⟨runPrims ps s.M, s.o⟩ := rfl

/-- A block keeps every cell it does not name as a destination. -/
theorem rd_blk_of_not_dst (I : Array Word) (ps : List Prim) (s : St) {r : ℕ}
    (h : ∀ p ∈ ps, p.dst ≠ r) : rd (semXIR I (.blk ps) s).M r = rd s.M r :=
  rd_runPrims_of_not_writes h s.M

/-! ## The fold: one coordinate, one lane, the lane loop -/

/-- **One coordinate's multiply-accumulate**: `a += M[pe] · gV` (in `K`), `gPe := pe + 1`. -/
theorem macC_sem (I : Array Word) (s : St) (hM : Inv s.M) {a pe : ℕ}
    (ha : a = gA0 ∨ a = gA1 ∨ a = gA2) (hpe : pe + 1 < 2 ^ 64) (hP : rd s.M gPe = toWord pe) :
    rdK (semXIR I (macC a) s).M a = rdK s.M a + rdK s.M pe * rdK s.M gV ∧
    rd (semXIR I (macC a) s).M gPe = toWord (pe + 1) ∧
    (∀ r, r ≠ a → r ≠ gPe → r ≠ gE → r ≠ gT → (r < 5 ∨ 9 ≤ r) →
      rd (semXIR I (macC a) s).M r = rd s.M r) ∧
    Inv (semXIR I (macC a) s).M := by
  have hs := hM.1
  have ha9 : 9 ≤ a ∧ a < regs ∧ a ≠ gPe ∧ a ≠ gE ∧ a ≠ gT ∧ a ≠ gV := by
    rcases ha with rfl | rfl | rfl <;> decide
  rw [macC, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := gE) (p := gPe) (by decide) (by decide) hP
    (by (clear * - hpe; omega))
  generalize semXIR I (.load gE gPe) s = s1 at l1 l2 hM1
  rw [sem_blk', runPrims_append]
  have m1 := mulKC_spec hM1 (d := gT) (a := gE) (b := gV) (by decide) (by decide) (by decide)
    (by decide)
  have m2 : ∀ i, (i < 5 ∨ 9 ≤ i) → i ≠ gT → rd (runPrims (mulKC gT gE gV) s1.M) i = rd s1.M i :=
    fun i h1 h2 => mulKC_frame _ _ _ h1 h2 _
  have hM2 := mulKC_inv gT gE gV (by decide) hM1
  generalize runPrims (mulKC gT gE gV) s1.M = M2 at m1 m2 hM2
  have hs2 := hM2.1
  have h1 : rd M2 cOne = 1 := hM2.2 0 (by decide)
  simp only [regs] at hs hs2 ha9
  refine ⟨?_, ?_, fun r r1 r2 r3 r4 r5 => ?_, ?_⟩
  · simp only [runPrims, List.foldl, Prim.run]
    rw [rdK, rd_set_ne (Ne.symm ha9.2.2.1), rd_set_self (by (clear * - ha9 hs2; omega)), eval_xor, wK_xor]
    rw [show wK (rd M2 a) = rdK s.M a by
          rw [m2 a (.inr ha9.1) ha9.2.2.2.2.1, l2 a ha9.2.2.2.1]; rfl,
      show wK (rd M2 gT) = rdK s.M pe * rdK s.M gV by
          rw [show wK (rd M2 gT) = rdK M2 gT from rfl, m1]
          simp only [rdK]
          rw [l1, l2 gV (by decide)]]
  · simp only [runPrims, List.foldl, Prim.run]
    have hac : a ≠ cOne := by simp only [cOne]; (clear * - ha9; omega)
    rw [rd_set_self (by simp only [size_set, gPe]; (clear * - hs2; omega)), rd_set_ne ha9.2.2.1,
      m2 _ (by decide) (by decide), l2 _ (by decide), hP, rd_set_ne hac, h1,
      add_one_toWord]
  · simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (Ne.symm r2), rd_set_ne (Ne.symm r1), m2 r r5 r4, l2 r r3]
  · simp only [runPrims, List.foldl, Prim.run]
    exact inv_of_frame hM2 (by simp) fun i hi => by
      rw [rd_set_ne (by simp only [gPe]; (clear * - hi; omega)), rd_set_ne (by (clear * - ha9 hi; omega))]

/-- **One lane**: `gV := M[pw]`, the three accumulators `+= M[pe + c] · M[pw]`, `gPw := pw − 1`,
`gPe := pe + 3`. -/
theorem laneBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {pw pe : ℕ} (hpwR : regs ≤ pw)
    (hpw : pw < 2 ^ 64) (hpeR : regs ≤ pe) (hpe : pe + 3 < 2 ^ 64)
    (hW : rd s.M gPw = toWord pw) (hP : rd s.M gPe = toWord pe) :
    rdK (semXIR I laneBody s).M gA0 = rdK s.M gA0 + rdK s.M pe * rdK s.M pw ∧
    rdK (semXIR I laneBody s).M gA1 = rdK s.M gA1 + rdK s.M (pe + 1) * rdK s.M pw ∧
    rdK (semXIR I laneBody s).M gA2 = rdK s.M gA2 + rdK s.M (pe + 2) * rdK s.M pw ∧
    rd (semXIR I laneBody s).M gPw = toWord (pw - 1) ∧
    rd (semXIR I laneBody s).M gPe = toWord (pe + 3) ∧
    (∀ r, r ≠ gA0 → r ≠ gA1 → r ≠ gA2 → r ≠ gPe → r ≠ gPw → r ≠ gV → r ≠ gE → r ≠ gT →
      (r < 5 ∨ 9 ≤ r) → rd (semXIR I laneBody s).M r = rd s.M r) ∧
    Inv (semXIR I laneBody s).M := by
  have hs := hM.1
  simp only [regs] at hs hpwR hpeR
  rw [laneBody, semXIR_seq]
  obtain ⟨v1, v2, hM1⟩ := load_sem I s hM (d := gV) (p := gPw) (by decide) (by decide) hW hpw
  generalize semXIR I (.load gV gPw) s = s1 at v1 v2 hM1
  rw [semXIR_seq]
  have h1 : rd s1.M cOne = 1 := hM1.2 0 (by decide)
  have hs1 := hM1.1
  simp only [regs] at hs1
  have b1 : rd (semXIR I (.blk [.op .sub gPw gPw cOne]) s1).M gPw = toWord (pw - 1) := by
    rw [sem_blk']
    simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [gPw]; (clear * - hs1; omega)), v2 _ (by decide), hW, h1,
      show (1 : Word) = toWord 1 from rfl, sub_toWord hpw (by (clear * - hpwR hpw; omega))]
  have b2 : ∀ r, r ≠ gPw → rd (semXIR I (.blk [.op .sub gPw gPw cOne]) s1).M r = rd s1.M r :=
    fun r hr => by
      rw [sem_blk']; exact rd_runPrims_of_not_writes (by simp [Prim.dst]; exact Ne.symm hr) _
  have hM2 := inv_sem I (P := .blk [.op .sub gPw gPw cOne]) (by simp +decide [WF, Prim.dst, gPw])
    hM1
  generalize semXIR I (.blk [.op .sub gPw gPw cOne]) s1 = s2 at b1 b2 hM2
  have e2 : ∀ r, r ≠ gPw → r ≠ gV → rd s2.M r = rd s.M r := fun r h1 h2 =>
    (b2 r h1).trans (v2 r h2)
  rw [semXIR_seq]
  obtain ⟨c1, c2, c3, hM3⟩ := macC_sem I s2 hM2 (a := gA0) (pe := pe) (.inl rfl) (by (clear * - hpeR hpe; omega))
    (by rw [e2 _ (by decide) (by decide), hP])
  generalize semXIR I (macC gA0) s2 = s3 at c1 c2 c3 hM3
  rw [semXIR_seq]
  obtain ⟨d1, d2, d3, hM4⟩ := macC_sem I s3 hM3 (a := gA1) (pe := pe + 1) (.inr (.inl rfl))
    (by (clear * - hpeR hpe; omega)) c2
  generalize semXIR I (macC gA1) s3 = s4 at d1 d2 d3 hM4
  obtain ⟨f1, f2, f3, hM5⟩ := macC_sem I s4 hM4 (a := gA2) (pe := pe + 1 + 1)
    (.inr (.inr rfl)) (by (clear * - hpe; omega)) d2
  generalize semXIR I (macC gA2) s4 = s5 at f1 f2 f3 hM5
  -- the frames of the three coordinates
  have fr : ∀ r, r ≠ gA0 → r ≠ gA1 → r ≠ gA2 → r ≠ gPe → r ≠ gE → r ≠ gT → (r < 5 ∨ 9 ≤ r) →
      rd s5.M r = rd s2.M r := fun r a0 a1 a2 a3 a4 a5 a6 =>
    (f3 r a2 a3 a4 a5 a6).trans ((d3 r a1 a3 a4 a5 a6).trans (c3 r a0 a3 a4 a5 a6))
  have hV : rdK s4.M gV = rdK s.M pw := by
    simp only [rdK]
    rw [d3 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      c3 _ (by decide) (by decide) (by decide) (by decide) (by decide), b2 _ (by decide), v1]
  have hV3 : rdK s3.M gV = rdK s.M pw := by
    simp only [rdK]
    rw [c3 _ (by decide) (by decide) (by decide) (by decide) (by decide), b2 _ (by decide), v1]
  have hV2 : rdK s2.M gV = rdK s.M pw := by simp only [rdK]; rw [b2 _ (by decide), v1]
  have hpeK : ∀ j, regs ≤ j → rdK s2.M j = rdK s.M j := fun j hj => by
    simp only [rdK]; rw [e2 j (by simp only [gPw, regs] at *; (clear * - hj; omega)) (by simp only [gV, regs] at *; (clear * - hj; omega))]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r r0 r1 r2 r3 r4 r5 r6 r7 r8 => ?_, hM5⟩
  · rw [show rdK s5.M gA0 = rdK s3.M gA0 by
        simp only [rdK]; rw [f3 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          d3 _ (by decide) (by decide) (by decide) (by decide) (by decide)],
      c1, hV2, hpeK pe (by simp only [regs]; (clear * - hpeR; omega))]
    simp only [rdK]; rw [e2 _ (by decide) (by decide)]
  · rw [show rdK s5.M gA1 = rdK s4.M gA1 by
        simp only [rdK]; rw [f3 _ (by decide) (by decide) (by decide) (by decide) (by decide)],
      d1, hV3]
    have q1 : rdK s3.M (pe + 1) = rdK s.M (pe + 1) := by
      rw [← hpeK (pe + 1) (by simp only [regs]; (clear * - hpeR hpe; omega))]
      simp only [rdK]
      rw [c3 _ (by simp only [gA0]; (clear * - hpeR hpe; omega)) (by simp only [gPe]; (clear * - hpeR hpe; omega)) (by simp only [gE]; (clear * - hpeR hpe; omega))
        (by simp only [gT]; (clear * - hpeR hpe; omega)) (by (clear * - hpeR hpe; omega))]
    have q2 : rdK s3.M gA1 = rdK s.M gA1 := by
      simp only [rdK]
      rw [c3 _ (by decide) (by decide) (by decide) (by decide) (by decide), e2 _ (by decide) (by decide)]
    rw [q1, q2]
  · rw [f1, hV]
    have q1 : rdK s4.M (pe + 1 + 1) = rdK s.M (pe + 2) := by
      rw [← hpeK (pe + 2) (by simp only [regs]; (clear * - hpeR hpe; omega))]
      simp only [rdK]
      rw [d3 _ (by simp only [gA1]; (clear * - hpeR hpe; omega)) (by simp only [gPe]; (clear * - hpeR hpe; omega)) (by simp only [gE]; (clear * - hpeR hpe; omega))
        (by simp only [gT]; (clear * - hpeR hpe; omega)) (by (clear * - hpeR hpe; omega)),
        c3 _ (by simp only [gA0]; (clear * - hpeR hpe; omega)) (by simp only [gPe]; (clear * - hpeR hpe; omega)) (by simp only [gE]; (clear * - hpeR hpe; omega))
        (by simp only [gT]; (clear * - hpeR hpe; omega)) (by (clear * - hpeR hpe; omega))]
    have q2 : rdK s4.M gA2 = rdK s.M gA2 := by
      simp only [rdK]
      rw [d3 _ (by decide) (by decide) (by decide) (by decide) (by decide),
        c3 _ (by decide) (by decide) (by decide) (by decide) (by decide),
        e2 _ (by decide) (by decide)]
    rw [q1, q2]
  · rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      b1]
  · rw [f2]
  · rw [fr r r0 r1 r2 r3 r6 r7 r8, e2 r r4 r5]

/-- The fold's coordinate `c` at position `q` over the lanes `l < j`: `Σ_{l<j} e_c(l)·wd(q, 63 − l)`
with the table at `qB + 3l + c` and the word at `wB + 64q + t`. -/
def foldPM (M : Mem) (wB qB q c j : ℕ) : BF64 :=
  ∑ l ∈ range j, rdK M (qB + 3 * l + c) * rdK M (wB + 64 * q + (63 - l))

/-- The registers and cells `foldIR` keeps. -/
def KeepF (r : ℕ) : Prop :=
  r ≠ gA0 ∧ r ≠ gA1 ∧ r ≠ gA2 ∧ r ≠ gPe ∧ r ≠ gPw ∧ r ≠ gV ∧ r ≠ gE ∧ r ≠ gT ∧ r ≠ gK ∧
    r ≠ gC2 ∧ r ≠ gN2 ∧ r ≠ cTmp ∧ (r < 5 ∨ 9 ≤ r)

theorem keepF_of_regs {r : ℕ} (h : regs ≤ r) : KeepF r := by
  simp only [KeepF, regs, gA0, gA1, gA2, gPe, gPw, gV, gE, gT, gK, gC2, gN2, cTmp] at *; (clear * - r h; omega)

/-- **The fold at the position `q`** (`gQ = q`): the three accumulators hold `foldPM … 64`;
the heap and the registers outside the fold's are kept. -/
theorem foldIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {wB qB q : ℕ} (hwB : regs ≤ wB)
    (hq : q < 2 ^ 15) (hwB2 : wB + 2 ^ 21 < 2 ^ 64) (hqB : regs ≤ qB) (hqB2 : qB + 192 < 2 ^ 64)
    (hQ : rd s.M gQ = toWord q) :
    (∀ c < 3, rdK (semXIR I (foldIR wB qB) s).M (gA0 + c) = foldPM s.M wB qB q c 64) ∧
    (∀ r, KeepF r → rd (semXIR I (foldIR wB qB) s).M r = rd s.M r) ∧
    Inv (semXIR I (foldIR wB qB) s).M := by
  have hs := hM.1
  simp only [regs] at hs hwB hqB
  have hpw : wB + 64 * q + 63 < 2 ^ 64 := by (clear * - hwB hq hwB2; omega)
  have w0 : WF (.blk [.const gA0 0, .const gA1 0, .const gA2 0, .const gK 64, .op .mul gPw gQ gK,
      .const gK (toWord (wB + 63)), .op .add gPw gPw gK, .const gPe (toWord qB),
      .const gN2 64]) := by
    simp +decide [WF, Prim.dst, gA0, gA1, gA2, gK, gPw, gPe, gN2]
  have hM0 := inv_sem I w0 hM
  rw [foldIR, semXIR_seq]
  have r0 : rd (semXIR I (.blk [.const gA0 0, .const gA1 0, .const gA2 0, .const gK 64,
        .op .mul gPw gQ gK, .const gK (toWord (wB + 63)), .op .add gPw gPw gK,
        .const gPe (toWord qB), .const gN2 64]) s).M gPw = toWord (wB + 64 * q + 63) ∧
      rd (semXIR I (.blk [.const gA0 0, .const gA1 0, .const gA2 0, .const gK 64,
        .op .mul gPw gQ gK, .const gK (toWord (wB + 63)), .op .add gPw gPw gK,
        .const gPe (toWord qB), .const gN2 64]) s).M gPe = toWord qB ∧
      rd (semXIR I (.blk [.const gA0 0, .const gA1 0, .const gA2 0, .const gK 64,
        .op .mul gPw gQ gK, .const gK (toWord (wB + 63)), .op .add gPw gPw gK,
        .const gPe (toWord qB), .const gN2 64]) s).M gN2 = toWord 64 ∧
      rd (semXIR I (.blk [.const gA0 0, .const gA1 0, .const gA2 0, .const gK 64,
        .op .mul gPw gQ gK, .const gK (toWord (wB + 63)), .op .add gPw gPw gK,
        .const gPe (toWord qB), .const gN2 64]) s).M gA0 = 0 ∧
      rd (semXIR I (.blk [.const gA0 0, .const gA1 0, .const gA2 0, .const gK 64,
        .op .mul gPw gQ gK, .const gK (toWord (wB + 63)), .op .add gPw gPw gK,
        .const gPe (toWord qB), .const gN2 64]) s).M gA1 = 0 ∧
      rd (semXIR I (.blk [.const gA0 0, .const gA1 0, .const gA2 0, .const gK 64,
        .op .mul gPw gQ gK, .const gK (toWord (wB + 63)), .op .add gPw gPw gK,
        .const gPe (toWord qB), .const gN2 64]) s).M gA2 = 0 := by
    rw [sem_blk']
    simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, gA0, gA1, gA2, gK, gPw, gPe, gN2]; (clear * - s wB qB q hs; omega)))
      only [rd_set_self, rd_set_ne]
    · rw [hQ, show (64 : Word) = toWord 64 from rfl, mul_toWord, add_toWord]
      congr 1; ring
    · rfl
  have k0 : ∀ r, KeepF r → rd (semXIR I (.blk [.const gA0 0, .const gA1 0, .const gA2 0,
      .const gK 64, .op .mul gPw gQ gK, .const gK (toWord (wB + 63)), .op .add gPw gPw gK,
      .const gPe (toWord qB), .const gN2 64]) s).M r = rd s.M r := fun r hr => by
    simp only [KeepF, gA0, gA1, gA2, gPe, gPw, gV, gE, gT, gK, gC2, gN2, cTmp] at hr
    refine rd_blk_of_not_dst I _ s ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [Prim.dst, gA0, gA1, gA2, gPe, gPw, gK, gN2] <;> (clear * - hr; omega)
  generalize semXIR I (.blk [.const gA0 0, .const gA1 0, .const gA2 0, .const gK 64,
    .op .mul gPw gQ gK, .const gK (toWord (wB + 63)), .op .add gPw gPw gK,
    .const gPe (toWord qB), .const gN2 64]) s = s0 at hM0 r0 k0
  obtain ⟨p0, e0, n0, a0, a1, a2⟩ := r0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧
    rd s'.M gPw = toWord (wB + 64 * q + 63 - j) ∧ rd s'.M gPe = toWord (qB + 3 * j) ∧
    rdK s'.M gA0 = foldPM s.M wB qB q 0 j ∧ rdK s'.M gA1 = foldPM s.M wB qB q 1 j ∧
    rdK s'.M gA2 = foldPM s.M wB qB q 2 j ∧ (∀ r, KeepF r → rd s'.M r = rd s.M r)
  have hE : ∀ i, i ≠ gC2 → i ≠ cTmp → rd (entryK gC2 gN2 (toWord 64) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK gC2 gN2 (toWord 64) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), p0, Nat.sub_zero]
    · rw [hE _ (by decide) (by decide), e0, Nat.mul_zero, Nat.add_zero]
    · rw [rdK, hE _ (by decide) (by decide), a0]; rfl
    · rw [rdK, hE _ (by decide) (by decide), a1]; rfl
    · rw [rdK, hE _ (by decide) (by decide), a2]; rfl
    · rw [hE _ hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.1, k0 r hr]
  have hstep : ∀ j s', j < 64 → P j s' → P (j + 1) (decS gC2 (semXIR I laneBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
    have hK : ∀ x, regs ≤ x → rdK s'.M x = rdK s.M x := fun x hx => by
      simp only [rdK]; rw [i7 x (keepF_of_regs hx)]
    obtain ⟨l1, l2, l3, l4, l5, l6, hM'⟩ := laneBody_sem I s' i1 (pw := wB + 64 * q + 63 - j)
      (pe := qB + 3 * j) (by simp only [regs]; (clear * - hwB hq hwB2 hj; omega)) (by (clear * - hpw hj; omega)) (by simp only [regs]; (clear * - hqB hqB2 hj; omega))
      (by (clear * - hqB hqB2 hj; omega)) i2 i3
    have hd : ∀ x, x ≠ gC2 → rd (decS gC2 (semXIR I laneBody s')).M x =
        rd (semXIR I laneBody s').M x := fun x hx => rd_decS (Ne.symm hx) _
    have hpw : wB + 64 * q + 63 - j = wB + 64 * q + (63 - j) := by (clear * - hwB hq hwB2 hj; omega)
    refine ⟨inv_decS hM' (by decide), ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
    · rw [hd _ (by decide), l4, show wB + 64 * q + 63 - j - 1 = wB + 64 * q + 63 - (j + 1) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - wB q j; omega))]
    · rw [hd _ (by decide), l5, show qB + 3 * j + 3 = qB + 3 * (j + 1) by ring]
    · rw [show rdK (decS gC2 (semXIR I laneBody s')).M gA0 = rdK (semXIR I laneBody s').M gA0 by
        simp only [rdK]; rw [hd _ (by decide)], l1, i4, foldPM, foldPM, Finset.sum_range_succ,
        hK _ (by simp only [regs]; (clear * - hqB hqB2 hj; omega)), hK _ (by simp only [regs]; (clear * - hwB hq hwB2 hpw; omega)), hpw, Nat.add_zero]
    · rw [show rdK (decS gC2 (semXIR I laneBody s')).M gA1 = rdK (semXIR I laneBody s').M gA1 by
        simp only [rdK]; rw [hd _ (by decide)], l2, i5, foldPM, foldPM, Finset.sum_range_succ,
        hK _ (by simp only [regs]; (clear * - hqB hqB2 hj; omega)), hK _ (by simp only [regs]; (clear * - hwB hq hwB2 hpw; omega)), hpw]
    · rw [show rdK (decS gC2 (semXIR I laneBody s')).M gA2 = rdK (semXIR I laneBody s').M gA2 by
        simp only [rdK]; rw [hd _ (by decide)], l3, i6, foldPM, foldPM, Finset.sum_range_succ,
        hK _ (by simp only [regs]; (clear * - hqB hqB2 hj; omega)), hK _ (by simp only [regs]; (clear * - hwB hq hwB2 hpw; omega)), hpw]
    · have hr' := hr
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, -, r9, -, -, r12⟩ := hr'
      rw [hd _ r9, l6 r r0 r1 r2 r3 r4 r5 r6 r7 r12, i7 r hr]
  have hfin := loopK_run I laneBody P s0 hM0 (c := gC2) (n := gN2) (K := 64) (by decide)
    (by decide) (by decide) n0 (by norm_num) h0 hstep
  obtain ⟨f1, -, -, f4, f5, f6, f7⟩ := hfin
  refine ⟨fun c hc => ?_, f7, f1⟩
  interval_cases c
  · exact f4
  · exact f5
  · exact f6

/-! ## The comparison and the append -/

theorem lo_testIR (eB : ℕ) : LoK (testIR eB) := by
  simp +decide [testIR, LoK, Prim.dst, gK, gX, gE, gZ, gZ2, regs]

/-- **The comparison**: `gZ` is `1` iff the three accumulators equal the three words of
`Enc₀(f₁)[q]`'s coordinates (`eB + c·2^15 + q`); only `gK, gX, gE, gZ, gZ2` change. -/
theorem testIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {eB q : ℕ} (heB : regs ≤ eB)
    (hq : q < 2 ^ 15) (heB2 : eB + 3 * 2 ^ 15 < 2 ^ 64) (hQ : rd s.M gQ = toWord q) :
    rd (semXIR I (testIR eB) s).M gZ =
      bW (decide (rd s.M (eB + q) = rd s.M gA0) && decide (rd s.M (eB + 2 ^ 15 + q) = rd s.M gA1) &&
        decide (rd s.M (eB + 2 * 2 ^ 15 + q) = rd s.M gA2)) ∧
    (∀ r, r ≠ gK → r ≠ gX → r ≠ gE → r ≠ gZ → r ≠ gZ2 → rd (semXIR I (testIR eB) s).M r = rd s.M r) ∧
    Inv (semXIR I (testIR eB) s).M := by
  have hs := hM.1
  simp only [regs] at hs heB
  have hw : WF (testIR eB) := by simp +decide [testIR, WF, Prim.dst, gK, gX, gE, gZ, gZ2]
  refine ⟨?_, fun r r1 r2 r3 r4 r5 => ?_, inv_sem I hw hM⟩
  · simp only [testIR, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, gK, gX, gE, gZ, gZ2, gQ, gA0, gA1, gA2]; (clear * - s eB q hs; omega))) only [rd_set_self, rd_set_ne]
    rw [hQ, add_toWord, toNat_toWord (by (clear * - heB hq heB2; omega)), add_toWord, toNat_toWord (by (clear * - heB hq heB2; omega)), add_toWord,
      toNat_toWord (by (clear * - heB hq heB2; omega))]
    simp (disch := first | decide | (simp only [size_set, gK, gX, gE, gZ, gZ2, gQ, gA0, gA1, gA2]; (clear * - q eB s heB hq heB2; omega))) only [rd_set_self, rd_set_ne]
    rw [eq_bW, eq_bW, eq_bW, bW_and, bW_and]
    congr 3 <;> ring_nf
  · by_cases hr : r < regs
    · refine frame I (testIR eB) s hw hM r hr ?_
      simp only [testIR, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, or_false,
        exists_eq_or_imp, exists_eq_left]
      (clear * - r1 r2 r3 r4 r5; omega)
    · exact hframeK I (testIR eB) s (lo_testIR eB) r (by (clear * - hr; omega))

/-- **The append**: `M[agB + c] := gQ`, `gCnt := c + 1`; only `gK`, `gX`, `gCnt`, `cTmp` and the
cell change. -/
theorem appendIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {agB c : ℕ} (hagB : regs ≤ agB)
    (hc2 : agB + c < 2 ^ 64) (hcs : agB + c < s.M.size) (hc1 : c + 1 < 2 ^ 64)
    (hC : rd s.M gCnt = toWord c) :
    rd (semXIR I (appendIR agB) s).M (agB + c) = rd s.M gQ ∧
    rd (semXIR I (appendIR agB) s).M gCnt = toWord (c + 1) ∧
    (∀ r, r ≠ gK → r ≠ gX → r ≠ gCnt → r ≠ cTmp → r ≠ agB + c →
      rd (semXIR I (appendIR agB) s).M r = rd s.M r) ∧
    Inv (semXIR I (appendIR agB) s).M := by
  have hs := hM.1
  simp only [regs] at hs hagB
  rw [appendIR, semXIR_seq]
  have a1 : rd (semXIR I (.blk [.const gK (toWord agB), .op .add gX gCnt gK]) s).M gX =
      toWord (agB + c) := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, gK, gX, gCnt]; (clear * - s agB c hs; omega))) only [rd_set_self, rd_set_ne]
    rw [hC, add_toWord, Nat.add_comm]
  have b1 : ∀ r, r ≠ gK → r ≠ gX → rd (semXIR I (.blk [.const gK (toWord agB),
      .op .add gX gCnt gK]) s).M r = rd s.M r := fun r h1 h2 =>
    rd_blk_of_not_dst I _ s (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
  have hM1 := inv_sem I (P := .blk [.const gK (toWord agB), .op .add gX gCnt gK])
    (by simp +decide [WF, Prim.dst, gK, gX]) hM
  have z1 := size_sem I (.blk [.const gK (toWord agB), .op .add gX gCnt gK]) s
  generalize semXIR I (.blk [.const gK (toWord agB), .op .add gX gCnt gK]) s = s1 at a1 b1 hM1 z1
  rw [semXIR_seq]
  obtain ⟨c1, c2, hM2⟩ := store_sem I s1 hM1 (p := gX) (v := gQ) (x := agB + c) (by decide)
    (by decide) a1 (by simp only [regs]; (clear * - hagB hc1; omega)) hc2 (by (clear * - hcs z1; omega))
  have z2 := size_sem I (.store gX gQ) s1
  generalize semXIR I (.store gX gQ) s1 = s2 at c1 c2 hM2 z2
  have hs2 := hM2.1
  simp only [regs] at hs2
  have hagc : ∀ r, r < regs → r ≠ agB + c := fun r hr => by simp only [regs] at hr; (clear * - hagB hc1 hr; omega)
  refine ⟨?_, ?_, fun r r1 r2 r3 r4 r5 => ?_, ?_⟩
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst, gCnt]; (clear * - hagB hc1; omega)), c1,
      b1 _ (by decide) (by decide)]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [gCnt]; (clear * - hs z1 z2; omega)), c2 _ (hagc _ (by decide)) (by decide),
      b1 _ (by decide) (by decide), hC, show rd s2.M cOne = 1 from hM2.2 0 (by decide),
      add_one_toWord]
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst]; exact Ne.symm r3), c2 r r5 r4, b1 r r1 r2]
  · exact inv_sem I (P := .blk [.op .add gCnt gCnt cOne]) (by simp +decide [WF, Prim.dst, gCnt])
      hM2

/-- The fold and `Enc₀(f₁)`'s three coordinates agree at `q` (memory `M`, the machine's test). -/
abbrev AgreeP (M : Mem) (wB qB eB q : ℕ) : Prop :=
  wK (rd M (eB + q)) = foldPM M wB qB q 0 64 ∧ wK (rd M (eB + 2 ^ 15 + q)) = foldPM M wB qB q 1 64 ∧
    wK (rd M (eB + 2 * 2 ^ 15 + q)) = foldPM M wB qB q 2 64

/-- **The machine's agreement list** below `n`. -/
def agreeM (M : Mem) (wB qB eB n : ℕ) : List ℕ :=
  (List.range n).filter fun q => decide (AgreeP M wB qB eB q)

theorem keepF_gQ : KeepF gQ := by unfold KeepF; decide
theorem keepF_gCnt : KeepF gCnt := by unfold KeepF; decide

theorem bW_true_ne : bW true ≠ 0 := by decide
theorem bW_false_eq : bW false = 0 := rfl

/-- **One position**: `q` is listed at `agB + c` iff the fold agrees with `Enc₀(f₁)` at `q`;
`gQ := q + 1`; the heap outside the listed cell is kept. -/
theorem posBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {wB qB eB agB q c : ℕ}
    (hwB : regs ≤ wB) (hwB2 : wB + 2 ^ 21 < 2 ^ 64) (hqB : regs ≤ qB) (hqB2 : qB + 192 < 2 ^ 64)
    (heB : regs ≤ eB) (heB2 : eB + 3 * 2 ^ 15 < 2 ^ 64)
    (hagB : regs ≤ agB) (hag2 : agB + 2 ^ 15 < 2 ^ 64) (hags : agB + 2 ^ 15 ≤ s.M.size)
    (hq : q < 2 ^ 15) (hcq : c ≤ q) (hQ : rd s.M gQ = toWord q) (hC : rd s.M gCnt = toWord c) :
    rd (semXIR I (posBody wB qB eB agB) s).M gQ = toWord (q + 1) ∧
    (if AgreeP s.M wB qB eB q then
      rd (semXIR I (posBody wB qB eB agB) s).M gCnt = toWord (c + 1) ∧
        rd (semXIR I (posBody wB qB eB agB) s).M (agB + c) = toWord q ∧
        ∀ x, regs ≤ x → x ≠ agB + c → rd (semXIR I (posBody wB qB eB agB) s).M x = rd s.M x
    else
      rd (semXIR I (posBody wB qB eB agB) s).M gCnt = toWord c ∧
        ∀ x, regs ≤ x → rd (semXIR I (posBody wB qB eB agB) s).M x = rd s.M x) ∧
    Inv (semXIR I (posBody wB qB eB agB) s).M := by
  have hs := hM.1
  simp only [regs] at hs hwB hqB heB hagB
  rw [posBody, semXIR_seq]
  obtain ⟨f1, f2, hM1⟩ := foldIR_sem I s hM (wB := wB) (qB := qB) (by simp only [regs]; (clear * - hwB; omega)) hq
    hwB2 (by simp only [regs]; (clear * - hqB; omega)) hqB2 hQ
  have z1 := size_sem I (foldIR wB qB) s
  generalize semXIR I (foldIR wB qB) s = s1 at f1 f2 hM1 z1
  have q1 : rd s1.M gQ = toWord q := (f2 gQ keepF_gQ).trans hQ
  have c1 : rd s1.M gCnt = toWord c := (f2 gCnt keepF_gCnt).trans hC
  have h1 : ∀ x, regs ≤ x → rd s1.M x = rd s.M x := fun x hx => f2 x (keepF_of_regs hx)
  rw [semXIR_seq]
  obtain ⟨t1, t2, hM2⟩ := testIR_sem I s1 hM1 (eB := eB) (by simp only [regs]; (clear * - heB; omega)) hq heB2 q1
  have z2 := size_sem I (testIR eB) s1
  generalize semXIR I (testIR eB) s1 = s2 at t1 t2 hM2 z2
  -- the flag is the test
  have f10 : wK (rd s1.M gA0) = foldPM s.M wB qB q 0 64 := f1 0 (by norm_num)
  have f11 : wK (rd s1.M gA1) = foldPM s.M wB qB q 1 64 := f1 1 (by norm_num)
  have f12 : wK (rd s1.M gA2) = foldPM s.M wB qB q 2 64 := f1 2 (by norm_num)
  have e : ∀ a b, regs ≤ a → wK (rd s1.M b) = foldPM s.M wB qB q (b - gA0) 64 →
      (rd s1.M a = rd s1.M b ↔ wK (rd s.M a) = foldPM s.M wB qB q (b - gA0) 64) := by
    intro a b ha hb
    rw [← wK_inj, h1 a ha, hb]
  have hZ : rd s2.M gZ = bW (decide (AgreeP s.M wB qB eB q)) := by
    rw [t1]
    congr 1
    simp only [AgreeP, Bool.decide_and]
    rw [decide_eq_decide.2 (e _ gA0 (by simp only [regs]; (clear * - heB heB2 hq; omega)) f10),
      decide_eq_decide.2 (e _ gA1 (by simp only [regs]; (clear * - heB heB2 hq; omega)) f11),
      decide_eq_decide.2 (e _ gA2 (by simp only [regs]; (clear * - heB heB2 hq; omega)) f12), Bool.and_assoc]
    rfl
  have q2 : rd s2.M gQ = toWord q := (t2 gQ (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans q1
  have c2 : rd s2.M gCnt = toWord c := (t2 gCnt (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans c1
  have h2 : ∀ x, regs ≤ x → rd s2.M x = rd s.M x := fun x hx => by
    simp only [regs] at hx
    rw [t2 x (by simp only [gK]; (clear * - hx; omega)) (by simp only [gX]; (clear * - hx; omega)) (by simp only [gE]; (clear * - hx; omega))
      (by simp only [gZ]; (clear * - hx; omega)) (by simp only [gZ2]; (clear * - hx; omega)), h1 x (by simp only [regs]; omega)]
  -- `q += 1`
  have fin : ∀ s3 : St, Inv s3.M → rd s3.M gQ = toWord q →
      rd (semXIR I (.blk [.op .add gQ gQ cOne]) s3).M gQ = toWord (q + 1) ∧
      (∀ x, x ≠ gQ → rd (semXIR I (.blk [.op .add gQ gQ cOne]) s3).M x = rd s3.M x) ∧
      Inv (semXIR I (.blk [.op .add gQ gQ cOne]) s3).M := fun s3 h3 hq3 => by
    have := h3.1; simp only [regs] at this
    refine ⟨?_, fun x hx => rd_blk_of_not_dst I _ s3 (by simp [Prim.dst]; exact Ne.symm hx),
      inv_sem I (P := .blk [.op .add gQ gQ cOne]) (by simp +decide [WF, Prim.dst, gQ]) h3⟩
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [gQ]; (clear * - this; omega)), hq3, show rd s3.M cOne = 1 from h3.2 0 (by decide),
      add_one_toWord]
  rw [semXIR_seq, semXIR_ite, hZ]
  by_cases hb : AgreeP s.M wB qB eB q
  · rw [decide_eq_true hb, if_neg bW_true_ne, if_pos hb]
    obtain ⟨a1, a2, a3, hM3⟩ := appendIR_sem I s2 hM2 (agB := agB) (c := c)
      (by simp only [regs]; (clear * - hagB; omega)) (by (clear * - hagB hag2 hq hcq; omega)) (by (clear * - hags hq hcq z1 z2; omega)) (by (clear * - hq hcq; omega)) c2
    generalize semXIR I (appendIR agB) s2 = s3 at a1 a2 a3 hM3
    have hagc : ∀ r, r < regs → r ≠ agB + c := fun r hr => by simp only [regs] at hr; (clear * - hagB hag2 hq hcq hr; omega)
    obtain ⟨g1, g2, hM4⟩ := fin s3 hM3 (by
      rw [a3 gQ (by decide) (by decide) (by decide) (by decide) (hagc _ (by decide)), q2])
    refine ⟨g1, ⟨?_, ?_, fun x hx hx2 => ?_⟩, hM4⟩
    · rw [g2 _ (by decide), a2]
    · rw [g2 _ (Ne.symm (hagc _ (by decide))), a1, q2]
    · simp only [regs] at hx
      rw [g2 x (by simp only [gQ]; (clear * - hx; omega)), a3 x (by simp only [gK]; (clear * - hx; omega)) (by simp only [gX]; (clear * - hx; omega))
        (by simp only [gCnt]; (clear * - hx; omega)) (by simp only [cTmp]; (clear * - hx; omega)) hx2, h2 x (by simp only [regs]; omega)]
  · rw [decide_eq_false hb, bW_false_eq, if_pos rfl, if_neg hb]
    have e3 : semXIR I (.blk []) s2 = s2 := by cases s2; rfl
    rw [e3]
    obtain ⟨g1, g2, hM4⟩ := fin s2 hM2 q2
    refine ⟨g1, ⟨by rw [g2 _ (by decide), c2], fun x hx => ?_⟩, hM4⟩
    simp only [regs] at hx
    rw [g2 x (by simp only [gQ]; (clear * - hx; omega)), h2 x (by simp only [regs]; omega)]

theorem agreeM_succ (M : Mem) (wB qB eB n : ℕ) : agreeM M wB qB eB (n + 1) =
    agreeM M wB qB eB n ++ if AgreeP M wB qB eB n then [n] else [] := by
  rw [agreeM, agreeM, List.range_succ, List.filter_append]
  congr 1
  by_cases h : AgreeP M wB qB eB n
  · rw [if_pos h]; simp only [List.filter_cons, List.filter_nil, decide_eq_true h, ite_true]
  · rw [if_neg h]; simp only [List.filter_cons, List.filter_nil, decide_eq_false h]; rfl

/-- The cells the test reads, outside the list's region. -/
def ReadsOut (wB qB eB agB : ℕ) : Prop :=
  (agB + 2 ^ 15 ≤ wB ∨ wB + 2 ^ 21 ≤ agB) ∧ (agB + 2 ^ 15 ≤ qB ∨ qB + 192 ≤ agB) ∧
    (agB + 2 ^ 15 ≤ eB ∨ eB + 3 * 2 ^ 15 ≤ agB)

end Lvm.X

end ScopeLvmXAgree

section ScopeLvmXEqT
-- WP-13b: the `eq` table of the fold challenges on the machine (BLUEPRINT §6.2 step 5, the fold's weights).
-- adapted from rf-k/submissions/flock-recursive/lean/FRXEqT.lean@8bff272b (`omPs`, `bitPs`, `eqBody`, `entPre`,
-- `entAd`, `eqEnt`, `eqtIR`, `bit_word`, `rdK_one_sub` and their `*_sem`, `wf_eqtIR`, `noLoopT_eqtIR`,
-- `outs_eqtIR`, `cost_eqtIR`, `eqBits_ctl`; renamed `eqt*`/`et*`): FR's 4-word `K` becomes lvm's 3-word
-- `E = Ext3`, FR's challenges at stride 8 in the chain's answers (`sAt_words`, dropped) a plain table at
-- stride 3, FR's 2-word `ldF`/`stF` the 3-word `eqtLdE`/`eqtStE` (new).



/-!
# The `eq` table of the fold challenges on the machine

The fold weighs lane `l` by `eqA α l = eqBits α 6 l` (`LvmXDec`). `eqtIR ℓ aB qB` reads the
challenges `α_v` (`E`, three words) at `aB + 3v`, `v < ℓ`, and writes
`E[x] = eqBits α ℓ x = ∏_{v<ℓ} (bit_v x ? α_v : 1 − α_v)` at `qB + 3x` for `x < 2^ℓ` (`rdE`), the
layout `LvmXAgree`'s fold reads (`qB + 3l + c`). Each entry is computed directly by its definition:
`ℓ` `E` products per entry, `384` in all at `ℓ = 6`.

* `eqtBody_sem`: one factor;
* `eqtEnt_sem`: one entry (the product over `v`, in `range` order);
* **`eqtIR_sem`**: the table, and the heap outside it kept; **`eqtIR_eqA`**: `ℓ = 6`, `eqA`;
* `cost_eqtIR`: `12 + 2^ℓ · (54 + 125ℓ)` steps, `51,468` at `ℓ = 6` (`cost_eqtIR_six`).

Registers: `E` values in `25 … 33` (the accumulator `25 … 27`, `α_v` `28 … 30`, `1 − α_v`
`31 … 33`; `mulE`'s scratch is `5 … 24`), scalars in `206 … 214`.
-/

namespace Lvm.X

open RecursionFast Finset Lvm.Nb CompPoly.Extension BF64

attribute [local irreducible] entryK storeM

/-! ## Registers and the program -/

/-- The accumulator (`E`, `25 … 27`). -/ def etA : ℕ := 25
/-- The challenge `α_v` (`E`, `28 … 30`). -/ def etS : ℕ := 28
/-- `1 − α_v` (`E`, `31 … 33`). -/ def etO : ℕ := 31
/-- The entry `x`. -/ def etX : ℕ := 206
/-- The factor `v`. -/ def etV : ℕ := 207
/-- An address. -/ def etAd : ℕ := 208
/-- Bit `v` of `x`. -/ def etBit : ℕ := 209
/-- Constant scratch. -/ def etK : ℕ := 210
/-- Counter of the entry loop. -/ def etC1 : ℕ := 211
/-- Its count. -/ def etN1 : ℕ := 212
/-- Counter of the factor loop. -/ def etC2 : ℕ := 213
/-- Its count. -/ def etN2 : ℕ := 214

/-- `etO := 1 + etS` (`1 − α` in characteristic 2): coordinate 0 xor `1`, the others copied. -/
def eqtOm : List Prim :=
  [.op .xor etO etS cOne, .op .or (etO + 1) (etS + 1) (etS + 1), .op .or (etO + 2) (etS + 2) (etS + 2)]

/-- `etBit := bit_v x`, `v += 1`. -/
def eqtBitPs : List Prim :=
  [.op .shr etBit etX etV, .op .and etBit etBit cOne, .op .add etV etV cOne]

/-- `M[d] := M[M[p]]`, `M[p] += 1`. -/
def eqtLd1 (d p : ℕ) : XIR := .seq (.load d p) (.blk [.op .add p p cOne])

/-- **An `E` load** `M[d … d+2] := M[M[p] … M[p]+2]`, `M[p] += 3`. -/
def eqtLdE (d p : ℕ) : XIR := .seq (eqtLd1 d p) (.seq (eqtLd1 (d + 1) p) (eqtLd1 (d + 2) p))

/-- `M[M[p]] := M[v]`, `M[p] += 1`. -/
def eqtSt1 (p v : ℕ) : XIR := .seq (.store p v) (.blk [.op .add p p cOne])

/-- **An `E` store** `M[M[p] … M[p]+2] := M[v … v+2]`, `M[p] += 3`. -/
def eqtStE (p v : ℕ) : XIR := .seq (eqtSt1 p v) (.seq (eqtSt1 p (v + 1)) (eqtSt1 p (v + 2)))

/-- **One factor**: `acc *= (bit_v x ? α_v : 1 − α_v)`, `α_v` at `M[etAd]`; `etAd += 3`, `v += 1`. -/
def eqtBody : XIR :=
  .seq (eqtLdE etS etAd) (.seq (.blk eqtOm) (.seq (.blk eqtBitPs)
    (.ite etBit (mulE etA etA etS) (mulE etA etA etO))))

/-- `acc := 1`, `v := 0`, `etAd := aB`, `etN2 := ℓ`. -/
def eqtPre (ℓ aB : ℕ) : List Prim :=
  [.const etA 1, .const (etA + 1) 0, .const (etA + 2) 0, .const etV 0, .const etAd (toWord aB),
   .const etN2 (toWord ℓ)]

/-- `etAd := qB + 3x`. -/
def eqtAd (qB : ℕ) : List Prim :=
  [.op .add etAd etX etX, .op .add etAd etAd etX, .const etK (toWord qB), .op .add etAd etAd etK]

/-- **One entry** `E[x] := ∏_{v<ℓ} …`, stored at `qB + 3x`; `x += 1`. -/
def eqtEnt (ℓ aB qB : ℕ) : XIR :=
  .seq (.blk (eqtPre ℓ aB)) (.seq (.loopK etC2 etN2 (toWord ℓ) eqtBody) (.seq (.blk (eqtAd qB))
    (.seq (eqtStE etAd etA) (.blk [.op .add etX etX cOne]))))

/-- **The table** `E[x] = eqBits α ℓ x` at `qB + 3x`, `x < 2^ℓ`, from `α_v` at `aB + 3v`. -/
def eqtIR (ℓ aB qB : ℕ) : XIR :=
  .seq (.blk [.const etX 0, .const etN1 (toWord (2 ^ ℓ))])
    (.loopK etC1 etN1 (toWord (2 ^ ℓ)) (eqtEnt ℓ aB qB))

/-! ## Well formed, no tape loop, no output, cost -/

theorem wf_eqtIR (ℓ aB qB : ℕ) : WF (eqtIR ℓ aB qB) := by
  simp +decide [eqtIR, eqtEnt, eqtBody, eqtLdE, eqtLd1, eqtStE, eqtSt1, eqtOm, eqtBitPs, eqtPre,
    eqtAd, mulE, mulEC, redC, WF, Writes, Prim.dst, etA, etS, etO, etX, etV, etAd, etBit, etK, etC1,
    etN1, etC2, etN2, cOne]

theorem noLoopT_eqtIR (ℓ aB qB : ℕ) : NoLoopT (eqtIR ℓ aB qB) := by
  simp [eqtIR, eqtEnt, eqtBody, eqtLdE, eqtLd1, eqtStE, eqtSt1, mulE, NoLoopT]

theorem outs_eqtIR (ℓ aB qB t : ℕ) : outs (eqtIR ℓ aB qB) t = 0 := by
  simp [eqtIR, eqtEnt, eqtBody, eqtLdE, eqtLd1, eqtStE, eqtSt1, mulE, outs]

/-- **The table's cost**: `2^ℓ` entries of `ℓ` factors. -/
theorem cost_eqtIR (ℓ aB qB t : ℕ) (hℓ : ℓ < 64) :
    cost (eqtIR ℓ aB qB) t = 12 + 2 ^ ℓ * (54 + 125 * ℓ) := by
  have a1 : (toWord (2 ^ ℓ)).toNat = 2 ^ ℓ := toNat_toWord (Nat.pow_lt_pow_right (by norm_num) hℓ)
  have a2 : (toWord ℓ).toNat = ℓ := toNat_toWord (by (clear * - hℓ; omega))
  simp only [eqtIR, eqtEnt, eqtPre, eqtAd, eqtBody, eqtOm, eqtBitPs, eqtLdE, eqtLd1, eqtStE, eqtSt1,
    cost, cost_mulE, blkSteps, List.length_cons, List.length_nil, a1, a2, max_self]
  norm_num
  ring

/-- The lvm instance: `ℓ = 6`, **51,468 steps**. -/
theorem cost_eqtIR_six (aB qB t : ℕ) : cost (eqtIR 6 aB qB) t = 51468 := by
  rw [cost_eqtIR 6 aB qB t (by norm_num)]
  norm_num

/-! ## Field and word helpers -/

theorem eqt_wK_one : wK 1 = 1 := rfl
theorem eqt_wK_zero : wK 0 = 0 := rfl

/-- `1 − α` on coordinates: coordinate 0 plus `1` (characteristic 2). -/
theorem eqt_one_sub (c₀ c₁ c₂ : BF64) : mkE (c₀ + 1) c₁ c₂ = 1 - mkE c₀ c₁ c₂ := by
  rw [CharTwo.sub_eq_add, ← mkE_one, mkE_add, add_comm (1 : BF64) c₀, zero_add, zero_add]

/-- The bit word: `(x >> v) & 1` is `1` or `0` with bit `v` of `x`. -/
theorem eqt_bit_word {x v : ℕ} (hx : x < 2 ^ 64) (hv : v < 64) :
    XOp.and.eval (XOp.shr.eval (toWord x) (toWord v)) 1 = toWord (if x.testBit v then 1 else 0) := by
  rw [shr_toWord hx hv, and_one_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) hx), bit_eq]

/-- Three equal words, one `E` element. -/
theorem eqt_rdE_eq {M M' : Mem} {a b : ℕ} (h0 : rd M' a = rd M b) (h1 : rd M' (a + 1) = rd M (b + 1))
    (h2 : rd M' (a + 2) = rd M (b + 2)) : rdE M' a = rdE M b := by
  simp only [rdE, rdK, h0, h1, h2]

theorem eqt_rdE_decS {c a : ℕ} (s : St) (h : c < a ∨ a + 3 ≤ c) : rdE (decS c s).M a = rdE s.M a :=
  eqt_rdE_eq (rd_decS (by (clear * - c a h; omega)) s) (rd_decS (by (clear * - c a h; omega)) s) (rd_decS (by (clear * - c a h; omega)) s)

/-- A block keeps every cell it does not name as a destination. -/
theorem eqt_rd_blk {I : Array Word} {ps : List Prim} {s : St} {r : ℕ} (h : ∀ p ∈ ps, p.dst ≠ r) :
    rd (semXIR I (.blk ps) s).M r = rd s.M r := rd_runPrims_of_not_writes h s.M

/-- `mulE etA etA b` writes `mulE`'s scratch and the accumulator, nothing else. -/
theorem eqt_mulE_frame {I : Array Word} {b : ℕ} {s : St} {i : ℕ} (hi : i < 5 ∨ etS ≤ i) :
    rd (semXIR I (mulE etA etA b) s).M i = rd s.M i := by
  rw [mulE, sem_blk]
  refine rd_runPrims_of_not_writes (fun p hp => ?_) s.M
  have := mulEC_dst etA etA b p hp
  simp only [etA, etS] at this hi
  (clear * - hi this; omega)

/-! ## `E` loads and stores -/

/-- `M[d] := M[x]`, `M[p] := x + 1` (`M[p] = x`). -/
theorem eqtLd1_sem (I : Array Word) (s : St) (hM : Inv s.M) {d p x : ℕ} (hd : 4 ≤ d)
    (hdr : d < regs) (hp : 4 ≤ p) (hpr : p < regs) (hdp : d ≠ p) (hP : rd s.M p = toWord x)
    (hx2 : x < 2 ^ 64) :
    rd (semXIR I (eqtLd1 d p) s).M d = rd s.M x ∧
    rd (semXIR I (eqtLd1 d p) s).M p = toWord (x + 1) ∧
    (∀ i, i ≠ d → i ≠ p → rd (semXIR I (eqtLd1 d p) s).M i = rd s.M i) ∧
    Inv (semXIR I (eqtLd1 d p) s).M := by
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM hd hdr hP hx2
  have hp1 : rd (semXIR I (.load d p) s).M p = toWord x := (l2 p (Ne.symm hdp)).trans hP
  rw [eqtLd1, semXIR_seq]
  generalize semXIR I (.load d p) s = s1 at l1 l2 hM1 hp1
  have hs1 := hM1.1
  have h1 : rd s1.M cOne = 1 := hM1.2 0 (by decide)
  simp only [regs] at hs1 hpr
  refine ⟨?_, ?_, fun i i1 i2 => ?_, inv_sem I (P := .blk [.op .add p p cOne])
    (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact hp) hM1⟩
  · rw [sem_blk, rd_runPrims_of_not_writes (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact Ne.symm hdp), l1]
  · rw [sem_blk]
    simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by (clear * - hp hpr hs1; omega)), hp1, h1, add_one_toWord]
  · rw [sem_blk, rd_runPrims_of_not_writes (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact Ne.symm i2), l2 i i1]

/-- **An `E` load**: `M[d … d+2] := M[x … x+2]` (`M[p] = x`, a heap address), `M[p] := x + 3`. -/
theorem eqtLdE_sem (I : Array Word) (s : St) (hM : Inv s.M) {d p x : ℕ} (hd : 4 ≤ d)
    (hdr : d + 3 ≤ regs) (hp : 4 ≤ p) (hpr : p < regs) (hdp : p < d ∨ d + 3 ≤ p)
    (hP : rd s.M p = toWord x) (hx : regs ≤ x) (hx2 : x + 3 < 2 ^ 64) :
    rdE (semXIR I (eqtLdE d p) s).M d = rdE s.M x ∧
    rd (semXIR I (eqtLdE d p) s).M p = toWord (x + 3) ∧
    (∀ i, (i < d ∨ d + 3 ≤ i) → i ≠ p → rd (semXIR I (eqtLdE d p) s).M i = rd s.M i) ∧
    Inv (semXIR I (eqtLdE d p) s).M := by
  simp only [regs] at hdr hpr hx
  rw [eqtLdE, semXIR_seq]
  obtain ⟨a1, a2, a3, hM1⟩ := eqtLd1_sem I s hM (d := d) (p := p) hd (by simp only [regs]; (clear * - hd hdr; omega))
    hp (by simp only [regs]; (clear * - hpr; omega)) (by (clear * - hdp; omega)) hP (by (clear * - hx hx2; omega))
  generalize semXIR I (eqtLd1 d p) s = s1 at a1 a2 a3 hM1
  rw [semXIR_seq]
  obtain ⟨b1, b2, b3, hM2⟩ := eqtLd1_sem I s1 hM1 (d := d + 1) (p := p) (by (clear * - hd hdr; omega))
    (by simp only [regs]; (clear * - hd hdr; omega)) hp (by simp only [regs]; omega) (by (clear * - hdp; omega)) a2 (by (clear * - hx hx2; omega))
  generalize semXIR I (eqtLd1 (d + 1) p) s1 = s2 at b1 b2 b3 hM2
  obtain ⟨c1, c2, c3, hM3⟩ := eqtLd1_sem I s2 hM2 (d := d + 2) (p := p) (x := x + 2) (by (clear * - hd hdr; omega))
    (by simp only [regs]; (clear * - hd hdr; omega)) hp (by simp only [regs]; omega) (by (clear * - hdp; omega)) b2 (by (clear * - hx hx2; omega))
  generalize semXIR I (eqtLd1 (d + 2) p) s2 = s3 at c1 c2 c3 hM3
  refine ⟨eqt_rdE_eq ?_ ?_ ?_, c2, fun i i1 i2 => ?_, hM3⟩
  · rw [c3 d (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - d; omega))) (by (clear * - hdp; omega)), b3 d (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - d; omega))) (by (clear * - hdp; omega)), a1]
  · rw [c3 (d + 1) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - d; omega))) (by (clear * - hdp; omega)), b1, a3 (x + 1) (by (clear * - hd hdr hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega))]
  · rw [c1, b3 (x + 2) (by (clear * - hd hdr hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega)), a3 (x + 2) (by (clear * - hd hdr hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega))]
  · rw [c3 i (by (clear * - i1 i2; omega)) i2, b3 i (by (clear * - i1 i2; omega)) i2, a3 i (by (clear * - i1 i2; omega)) i2]

/-- `M[x] := M[v]`, `M[p] := x + 1` (`M[p] = x`, a heap address). -/
theorem eqtSt1_sem (I : Array Word) (s : St) (hM : Inv s.M) {p v x : ℕ} (hp : 4 < p)
    (hpr : p < regs) (hv : v ≠ cTmp) (hP : rd s.M p = toWord x) (hx : regs ≤ x)
    (hx2 : x < 2 ^ 64) (hxs : x < s.M.size) :
    rd (semXIR I (eqtSt1 p v) s).M x = rd s.M v ∧
    rd (semXIR I (eqtSt1 p v) s).M p = toWord (x + 1) ∧
    (∀ i, i ≠ x → i ≠ cTmp → i ≠ p → rd (semXIR I (eqtSt1 p v) s).M i = rd s.M i) ∧
    Inv (semXIR I (eqtSt1 p v) s).M := by
  have hpT : p ≠ cTmp := by simp only [cTmp]; (clear * - hp; omega)
  have hpx : p ≠ x := by simp only [regs] at hpr hx; (clear * - hp hpr hx hx2; omega)
  obtain ⟨t1, t2, hM1⟩ := store_sem I s hM hpT hv hP hx hx2 hxs
  have hp1 : rd (semXIR I (.store p v) s).M p = toWord x := (t2 p hpx hpT).trans hP
  rw [eqtSt1, semXIR_seq]
  generalize semXIR I (.store p v) s = s1 at t1 t2 hM1 hp1
  have hs1 := hM1.1
  have h1 : rd s1.M cOne = 1 := hM1.2 0 (by decide)
  simp only [regs] at hs1 hpr
  refine ⟨?_, ?_, fun i i1 i2 i3 => ?_, inv_sem I (P := .blk [.op .add p p cOne])
    (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact Nat.le_of_lt hp) hM1⟩
  · rw [sem_blk, rd_runPrims_of_not_writes (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact hpx), t1]
  · rw [sem_blk]
    simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by (clear * - hp hpr hs1; omega)), hp1, h1, add_one_toWord]
  · rw [sem_blk, rd_runPrims_of_not_writes (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact Ne.symm i3), t2 i i1 i2]

/-- **An `E` store**: `M[x … x+2] := M[v … v+2]` (`M[p] = x`, a heap address), `M[p] := x + 3`. -/
theorem eqtStE_sem (I : Array Word) (s : St) (hM : Inv s.M) {p v x : ℕ} (hp : 4 < p)
    (hpr : p < regs) (hv : 4 < v) (hvr : v + 3 ≤ regs) (hpv : p < v ∨ v + 3 ≤ p)
    (hP : rd s.M p = toWord x) (hx : regs ≤ x) (hx2 : x + 3 < 2 ^ 64) (hxs : x + 3 ≤ s.M.size) :
    rdE (semXIR I (eqtStE p v) s).M x = rdE s.M v ∧
    rd (semXIR I (eqtStE p v) s).M p = toWord (x + 3) ∧
    (∀ i, (i < x ∨ x + 3 ≤ i) → i ≠ cTmp → i ≠ p → rd (semXIR I (eqtStE p v) s).M i = rd s.M i) ∧
    Inv (semXIR I (eqtStE p v) s).M := by
  simp only [regs] at hpr hvr hx
  rw [eqtStE, semXIR_seq]
  obtain ⟨a1, a2, a3, hM1⟩ := eqtSt1_sem I s hM (p := p) (v := v) hp (by simp only [regs]; (clear * - hpr; omega))
    (by simp only [cTmp]; (clear * - hv hvr; omega)) hP (by simp only [regs]; omega) (by (clear * - hx hx2; omega)) (by (clear * - hxs; omega))
  have z1 := size_sem I (eqtSt1 p v) s
  generalize semXIR I (eqtSt1 p v) s = s1 at a1 a2 a3 hM1 z1
  rw [semXIR_seq]
  obtain ⟨b1, b2, b3, hM2⟩ := eqtSt1_sem I s1 hM1 (p := p) (v := v + 1) (x := x + 1) hp
    (by simp only [regs]; (clear * - hpr; omega)) (by simp only [cTmp]; (clear * - hv hvr; omega)) a2 (by simp only [regs]; (clear * - hx hx2; omega))
    (by (clear * - hx hx2; omega)) (by (clear * - hxs z1; omega))
  have z2 := size_sem I (eqtSt1 p (v + 1)) s1
  generalize semXIR I (eqtSt1 p (v + 1)) s1 = s2 at b1 b2 b3 hM2 z2
  obtain ⟨c1, c2, c3, hM3⟩ := eqtSt1_sem I s2 hM2 (p := p) (v := v + 2) (x := x + 2) hp
    (by simp only [regs]; (clear * - hpr; omega)) (by simp only [cTmp]; (clear * - hv hvr; omega)) b2 (by simp only [regs]; (clear * - hx hx2; omega))
    (by (clear * - hx hx2; omega)) (by (clear * - hxs z1 z2; omega))
  generalize semXIR I (eqtSt1 p (v + 2)) s2 = s3 at c1 c2 c3 hM3
  refine ⟨eqt_rdE_eq ?_ ?_ ?_, c2, fun i i1 i2 i3 => ?_, hM3⟩
  · rw [c3 x (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - x; omega))) (by simp only [cTmp]; (clear * - hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega)),
      b3 x (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - x; omega))) (by simp only [cTmp]; (clear * - hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega)), a1]
  · rw [c3 (x + 1) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - x; omega))) (by simp only [cTmp]; (clear * - hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega)), b1,
      a3 (v + 1) (by (clear * - hv hvr hx hx2; omega)) (by simp only [cTmp]; (clear * - hv hvr; omega)) (by (clear * - hpv; omega))]
  · rw [c1, b3 (v + 2) (by (clear * - hv hvr hx hx2; omega)) (by simp only [cTmp]; (clear * - hv hvr; omega)) (by (clear * - hpv; omega)),
      a3 (v + 2) (by (clear * - hv hvr hx hx2; omega)) (by simp only [cTmp]; (clear * - hv hvr; omega)) (by (clear * - hpv; omega))]
  · rw [c3 i (by (clear * - hp hpr hx hx2 i1 i2 i3; omega)) i2 i3, b3 i (by (clear * - hp hpr hx hx2 i1 i2 i3; omega)) i2 i3, a3 i (by (clear * - hp hpr hx hx2 i1 i2 i3; omega)) i2 i3]

/-! ## One factor -/

/-- `1 − α_v`: `etO := 1 + etS`. -/
theorem eqtOm_sem (I : Array Word) (s : St) (hM : Inv s.M) :
    rdE (semXIR I (.blk eqtOm) s).M etO = 1 - rdE s.M etS ∧
    (∀ i, (i < etO ∨ etO + 3 ≤ i) → rd (semXIR I (.blk eqtOm) s).M i = rd s.M i) ∧
    Inv (semXIR I (.blk eqtOm) s).M := by
  have hs := hM.1
  simp only [regs] at hs
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  refine ⟨?_, fun i hi => eqt_rd_blk (fun q hq => ?_),
    inv_sem I (by simp +decide [WF]) hM⟩
  · simp only [rdE, rdK, sem_blk, eqtOm, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, etO, etS]; (clear * - s hs; omega))) only
      [rd_set_self, rd_set_ne]
    simp only [h1, eval_xor, eval_or, BitVec.or_self, wK_xor, eqt_wK_one]
    exact eqt_one_sub _ _ _
  · simp only [eqtOm, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [Prim.dst] <;> (clear * - hi; omega)

/-- The bit block: `etBit := bit_v x`, `v += 1`. -/
theorem eqtBitPs_sem (I : Array Word) (s : St) (hM : Inv s.M) {x v : ℕ} (hx : x < 2 ^ 64)
    (hv : v < 64) (hX : rd s.M etX = toWord x) (hV : rd s.M etV = toWord v) :
    rd (semXIR I (.blk eqtBitPs) s).M etBit = toWord (if x.testBit v then 1 else 0) ∧
    rd (semXIR I (.blk eqtBitPs) s).M etV = toWord (v + 1) ∧
    (∀ i, i ≠ etBit → i ≠ etV → rd (semXIR I (.blk eqtBitPs) s).M i = rd s.M i) ∧
    Inv (semXIR I (.blk eqtBitPs) s).M := by
  have hs := hM.1
  simp only [regs] at hs
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  refine ⟨?_, ?_, fun i i1 i2 => eqt_rd_blk (fun q hq => ?_),
    inv_sem I (by simp +decide [WF]) hM⟩
  · simp only [sem_blk, eqtBitPs, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, etBit, etV]; (clear * - s x v hs; omega))) only
      [rd_set_self, rd_set_ne]
    rw [hX, hV, h1, eqt_bit_word hx hv]
  · simp only [sem_blk, eqtBitPs, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, etBit, etV]; (clear * - s x v hs; omega))) only
      [rd_set_self, rd_set_ne]
    rw [hV, h1, add_one_toWord]
  · simp only [eqtBitPs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [Prim.dst] <;> (clear * - i1 i2; omega)

/-- **One factor**: with `x` in `etX`, `v` in `etV` and `α_v` at `a = M[etAd]`,
`acc *= (bit_v x ? α_v : 1 − α_v)`; `v += 1`, `etAd += 3`; the cells outside the body's
registers are kept. -/
theorem eqtBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {x v a : ℕ} {S : Ext3}
    (hx : x < 2 ^ 64) (hv : v < 64) (ha : regs ≤ a) (ha2 : a + 3 < 2 ^ 64)
    (hX : rd s.M etX = toWord x) (hV : rd s.M etV = toWord v) (hA : rd s.M etAd = toWord a)
    (hS : rdE s.M a = S) :
    rdE (semXIR I eqtBody s).M etA = rdE s.M etA * (if x.testBit v then S else 1 - S) ∧
    rd (semXIR I eqtBody s).M etV = toWord (v + 1) ∧
    rd (semXIR I eqtBody s).M etAd = toWord (a + 3) ∧
    (∀ i, ((34 ≤ i ∧ i ≤ etX) ∨ etC1 ≤ i) → rd (semXIR I eqtBody s).M i = rd s.M i) ∧
    Inv (semXIR I eqtBody s).M := by
  have hs := hM.1
  simp only [regs] at hs ha
  -- `α_v`
  rw [eqtBody, semXIR_seq]
  obtain ⟨l1, l2, l3, hM1⟩ := eqtLdE_sem I s hM (d := etS) (p := etAd) (x := a) (by decide)
    (by decide) (by decide) (by decide) (by decide) hA (by simp only [regs]; (clear * - ha; omega)) ha2
  generalize semXIR I (eqtLdE etS etAd) s = s1 at l1 l2 l3 hM1
  -- `1 − α_v`
  rw [semXIR_seq]
  obtain ⟨o1, o2, hM2⟩ := eqtOm_sem I s1 hM1
  generalize semXIR I (.blk eqtOm) s1 = s2 at o1 o2 hM2
  -- the bit, `v`
  rw [semXIR_seq]
  have x2 : rd s2.M etX = toWord x := by
    rw [o2 _ (by decide), l3 _ (by decide) (by decide), hX]
  have v2 : rd s2.M etV = toWord v := by
    rw [o2 _ (by decide), l3 _ (by decide) (by decide), hV]
  obtain ⟨b1, b2, b3, hM3⟩ := eqtBitPs_sem I s2 hM2 hx hv x2 v2
  generalize semXIR I (.blk eqtBitPs) s2 = s3 at b1 b2 b3 hM3
  -- the operands of the product and the kept cells
  have kS : rdE s3.M etS = S := by
    rw [← hS, ← l1]
    exact eqt_rdE_eq (by rw [b3 _ (by decide) (by decide), o2 _ (by decide)])
      (by rw [b3 _ (by decide) (by decide), o2 _ (by decide)])
      (by rw [b3 _ (by decide) (by decide), o2 _ (by decide)])
  have kO : rdE s3.M etO = 1 - S := by
    rw [← hS, ← l1, ← o1]
    exact eqt_rdE_eq (b3 _ (by decide) (by decide)) (b3 _ (by decide) (by decide))
      (b3 _ (by decide) (by decide))
  have kA : rdE s3.M etA = rdE s.M etA := eqt_rdE_eq
    (by rw [b3 _ (by decide) (by decide), o2 _ (by decide), l3 _ (by decide) (by decide)])
    (by rw [b3 _ (by decide) (by decide), o2 _ (by decide), l3 _ (by decide) (by decide)])
    (by rw [b3 _ (by decide) (by decide), o2 _ (by decide), l3 _ (by decide) (by decide)])
  have keep3 : ∀ i, ((34 ≤ i ∧ i ≤ etX) ∨ etC1 ≤ i) → rd s3.M i = rd s.M i := fun i hi => by
    simp only [etX, etC1] at hi
    rw [b3 i (by simp only [etBit]; (clear * - hi; omega)) (by simp only [etV]; (clear * - hi; omega)),
      o2 i (by simp only [etO]; (clear * - hi; omega)), l3 i (by simp only [etS]; (clear * - hi; omega)) (by simp only [etAd]; (clear * - hi; omega))]
  have hb0 : (toWord (if x.testBit v then 1 else 0) = 0) ↔ ¬ x.testBit v := by
    by_cases h : x.testBit v
    · rw [ite_eq_left h]; exact ⟨fun e => absurd e (by decide), fun h' => absurd h h'⟩
    · rw [ite_eq_right h]; exact ⟨fun _ => h, fun _ => rfl⟩
  -- the product
  rw [semXIR_ite, b1]
  by_cases hbit : x.testBit v
  · rw [ite_eq_right (by rw [hb0]; exact not_not_intro hbit), ite_eq_left hbit]
    refine ⟨?_, ?_, ?_, fun i hi => ?_, inv_sem I (wf_mulE etA etA etS (by decide)) hM3⟩
    · rw [mulE_sem hM3 (by decide) (by decide) (by decide) (by decide), kA, kS]
    · rw [eqt_mulE_frame (by decide), b2]
    · rw [eqt_mulE_frame (by decide), b3 _ (by decide) (by decide), o2 _ (by decide), l2]
    · rw [eqt_mulE_frame (.inr (by simp only [etS, etX, etC1] at hi ⊢; (clear * - hi; omega))), keep3 i hi]
  · rw [ite_eq_left (by rw [hb0]; exact hbit), ite_eq_right hbit]
    refine ⟨?_, ?_, ?_, fun i hi => ?_, inv_sem I (wf_mulE etA etA etO (by decide)) hM3⟩
    · rw [mulE_sem hM3 (by decide) (by decide) (by decide) (by decide), kA, kO]
    · rw [eqt_mulE_frame (by decide), b2]
    · rw [eqt_mulE_frame (by decide), b3 _ (by decide) (by decide), o2 _ (by decide), l2]
    · rw [eqt_mulE_frame (.inr (by simp only [etS, etX, etC1] at hi ⊢; (clear * - hi; omega))), keep3 i hi]

/-! ## One entry -/

theorem eqtPre_sem (I : Array Word) (s : St) (hM : Inv s.M) (ℓ aB : ℕ) :
    rdE (semXIR I (.blk (eqtPre ℓ aB)) s).M etA = 1 ∧
    rd (semXIR I (.blk (eqtPre ℓ aB)) s).M etV = toWord 0 ∧
    rd (semXIR I (.blk (eqtPre ℓ aB)) s).M etAd = toWord (aB + 3 * 0) ∧
    rd (semXIR I (.blk (eqtPre ℓ aB)) s).M etN2 = toWord ℓ ∧
    (∀ i, (i < etA ∨ etA + 3 ≤ i) → i ≠ etV → i ≠ etAd → i ≠ etN2 →
      rd (semXIR I (.blk (eqtPre ℓ aB)) s).M i = rd s.M i) ∧
    Inv (semXIR I (.blk (eqtPre ℓ aB)) s).M := by
  have hs := hM.1
  simp only [regs] at hs
  refine ⟨?_, ?_, ?_, ?_, fun i h1 h2 h3 h4 => eqt_rd_blk (fun q hq => by
      simp only [eqtPre, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;> (clear * - h1 h2 h3 h4; omega)),
    inv_sem I (by simp +decide [eqtPre, WF, Prim.dst, etA, etV, etAd, etN2]) hM⟩
  · simp only [rdE, rdK, sem_blk, eqtPre, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, etA, etV, etAd, etN2]; (clear * - s hs; omega))) only
      [rd_set_self, rd_set_ne]
    rw [eqt_wK_one, eqt_wK_zero, mkE_one]
  all_goals simp only [sem_blk, eqtPre, runPrims, List.foldl, Prim.run]
  all_goals simp (disch := first | decide | (simp only [size_set, etA, etV, etAd, etN2]; (clear * - s hs; omega)))
    only [rd_set_self, rd_set_ne] <;> rfl

theorem eqtAd_sem (I : Array Word) (s : St) (hM : Inv s.M) {x qB : ℕ}
    (hX : rd s.M etX = toWord x) :
    rd (semXIR I (.blk (eqtAd qB)) s).M etAd = toWord (qB + 3 * x) ∧
    (∀ i, i ≠ etAd → i ≠ etK → rd (semXIR I (.blk (eqtAd qB)) s).M i = rd s.M i) ∧
    Inv (semXIR I (.blk (eqtAd qB)) s).M := by
  have hs := hM.1
  simp only [regs] at hs
  refine ⟨?_, fun i h1 h2 => eqt_rd_blk (fun q hq => by
      simp only [eqtAd, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;> (clear * - h1 h2; omega)),
    inv_sem I (by simp +decide [eqtAd, WF, Prim.dst, etAd, etK]) hM⟩
  simp only [sem_blk, eqtAd, runPrims, List.foldl, Prim.run]
  simp (disch := first | decide | (simp only [size_set, etAd, etK]; (clear * - s hs; omega))) only
    [rd_set_self, rd_set_ne]
  rw [hX, add_toWord, add_toWord, add_toWord]
  congr 1
  ring

/-- **One entry**: with `x` in `etX` and the challenges `S v` at `aB + 3v`, `eqtEnt` stores
`eqBits S ℓ x` at `qB + 3x`; `x += 1`; the cells outside the entry and the program's registers,
and the entry loop's registers, are kept. -/
theorem eqtEnt_sem (I : Array Word) (s : St) (hM : Inv s.M) {ℓ aB qB x : ℕ} {S : ℕ → Ext3}
    (hℓ : ℓ < 64) (hx : x < 2 ^ 64) (haB : regs ≤ aB) (haB2 : aB + 3 * ℓ < 2 ^ 64)
    (hqB : regs ≤ qB) (hqB2 : qB + 3 * x + 3 < 2 ^ 64) (hsz : qB + 3 * x + 3 ≤ s.M.size)
    (hX : rd s.M etX = toWord x) (hS : ∀ v < ℓ, rdE s.M (aB + 3 * v) = S v) :
    rdE (semXIR I (eqtEnt ℓ aB qB) s).M (qB + 3 * x) = eqBits S ℓ x ∧
    rd (semXIR I (eqtEnt ℓ aB qB) s).M etX = toWord (x + 1) ∧
    (∀ i, (((34 ≤ i ∧ i < etX) ∨ etN2 < i) ∧ (i < qB + 3 * x ∨ qB + 3 * x + 3 ≤ i) ∨ i = etC1 ∨
      i = etN1) → rd (semXIR I (eqtEnt ℓ aB qB) s).M i = rd s.M i) ∧
    Inv (semXIR I (eqtEnt ℓ aB qB) s).M := by
  have hs := hM.1
  simp only [regs] at hs haB hqB
  obtain ⟨p1, p2, p3, p4, p5, hM1⟩ := eqtPre_sem I s hM ℓ aB
  have z1 := size_sem I (.blk (eqtPre ℓ aB)) s
  rw [eqtEnt, semXIR_seq]
  generalize semXIR I (.blk (eqtPre ℓ aB)) s = s1 at p1 p2 p3 p4 p5 hM1 z1
  -- the factor loop
  rw [semXIR_seq]
  let Q : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧
    rdE s'.M etA = ∏ v ∈ range j, (if x.testBit v then S v else 1 - S v) ∧
    rd s'.M etV = toWord j ∧ rd s'.M etAd = toWord (aB + 3 * j) ∧
    ∀ i, ((34 ≤ i ∧ i ≤ etX) ∨ i = etC1 ∨ i = etN1 ∨ etN2 < i) → rd s'.M i = rd s.M i
  have hE : ∀ i, i ≠ etC2 → i ≠ cTmp → rd (entryK etC2 etN2 (toWord ℓ) s1.M) i = rd s1.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have q0 : Q 0 ⟨entryK etC2 etN2 (toWord ℓ) s1.M, s1.o⟩ := by
    refine ⟨by dsimp only; exact inv_entryK hM1 (by decide), by simp only [size_entryK, z1], ?_, ?_, ?_,
      fun i hi => ?_⟩
    · dsimp only
      rw [prod_range_zero, ← p1]
      exact eqt_rdE_eq (hE _ (by decide) (by decide)) (hE _ (by decide) (by decide))
        (hE _ (by decide) (by decide))
    · dsimp only; rw [hE _ (by decide) (by decide), p2]
    · dsimp only; rw [hE _ (by decide) (by decide), p3]
    · dsimp only
      simp only [etX, etC1, etN1, etN2] at hi
      rw [hE _ (by simp only [etC2]; (clear * - hi; omega)) (by simp only [cTmp]; (clear * - hi; omega)),
        p5 i (by simp only [etA]; (clear * - hi; omega)) (by simp only [etV]; (clear * - hi; omega)) (by simp only [etAd]; (clear * - hi; omega))
          (by simp only [etN2]; (clear * - hi; omega))]
  have qstep : ∀ j s', j < ℓ → Q j s' → Q (j + 1) (decS etC2 (semXIR I eqtBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6⟩
    have hS' : rdE s'.M (aB + 3 * j) = S j := by
      rw [← hS j hj]
      exact eqt_rdE_eq (i6 _ (.inr (.inr (.inr (by simp only [etN2]; (clear * - haB; omega))))))
        (i6 _ (.inr (.inr (.inr (by simp only [etN2]; (clear * - haB; omega))))))
        (i6 _ (.inr (.inr (.inr (by simp only [etN2]; (clear * - haB; omega))))))
    obtain ⟨e1, e2, e3, e4, e5⟩ := eqtBody_sem I s' i1 (x := x) (v := j) (a := aB + 3 * j) hx
      (by (clear * - hℓ hj; omega)) (by simp only [regs]; (clear * - haB; omega)) (by (clear * - haB2 hj; omega)) ((i6 _ (.inl (by decide))).trans hX)
      i4 i5 hS'
    have hd : ∀ i, i ≠ etC2 → rd (decS etC2 (semXIR I eqtBody s')).M i =
        rd (semXIR I eqtBody s').M i := fun i h => rd_decS (Ne.symm h) _
    refine ⟨by (try dsimp only); exact inv_decS e5 (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_, fun i hi => ?_⟩
    · rw [eqt_rdE_decS _ (by decide), e1, i3, prod_range_succ]
    · rw [hd _ (by decide), e2]
    · rw [hd _ (by decide), e3, show aB + 3 * j + 3 = aB + 3 * (j + 1) by ring]
    · have hi' : i ≠ etC2 := by simp only [etX, etC1, etN1, etN2, etC2] at hi ⊢; (clear * - hi; omega)
      rw [hd _ hi', e4 i (by simp only [etX, etC1, etN1, etN2] at hi ⊢; (clear * - hi hi'; omega)), i6 i hi]
  have hq := loopK_run I eqtBody Q s1 hM1 (c := etC2) (n := etN2) (K := ℓ) (by decide)
    (by decide) (by decide) p4 (by (clear * - hℓ; omega)) q0 qstep
  generalize semXIR I (.loopK etC2 etN2 (toWord ℓ) eqtBody) s1 = s2 at hq
  obtain ⟨j1, j2, j3, -, -, j6⟩ := hq
  have hX2 : rd s2.M etX = toWord x := (j6 _ (.inl (by decide))).trans hX
  -- the address, the store
  rw [semXIR_seq]
  obtain ⟨a1, a2, hM3⟩ := eqtAd_sem (qB := qB) I s2 j1 hX2
  have z3 := size_sem I (.blk (eqtAd qB)) s2
  generalize semXIR I (.blk (eqtAd qB)) s2 = s3 at a1 a2 hM3 z3
  rw [j2] at z3
  have hk3 : rdE s3.M etA = eqBits S ℓ x := by
    rw [show eqBits S ℓ x = ∏ v ∈ range ℓ, (if x.testBit v then S v else 1 - S v) from rfl, ← j3]
    exact eqt_rdE_eq (a2 _ (by decide) (by decide)) (a2 _ (by decide) (by decide))
      (a2 _ (by decide) (by decide))
  rw [semXIR_seq]
  obtain ⟨c1, c2, c3, hM4⟩ := eqtStE_sem I s3 hM3 (p := etAd) (v := etA) (x := qB + 3 * x)
    (by decide) (by decide) (by decide) (by decide) (by decide) a1 (by simp only [regs]; (clear * - hx hqB; omega))
    (by (clear * - hqB2; omega)) (by (clear * - hsz z1 q0 j2 z3; omega))
  generalize semXIR I (eqtStE etAd etA) s3 = s4 at c1 c2 c3 hM4
  have x4 : rd s4.M etX = toWord x := by
    rw [c3 _ (by simp only [etX]; (clear * - hx hqB; omega)) (by decide) (by decide), a2 _ (by decide) (by decide), hX2]
  -- `x += 1`
  have hs4 := hM4.1
  simp only [regs] at hs4
  have f5 : ∀ i, i ≠ etX → rd (semXIR I (.blk [.op .add etX etX cOne]) s4).M i = rd s4.M i :=
    fun i hi => eqt_rd_blk (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact Ne.symm hi)
  have g5 : rd (semXIR I (.blk [.op .add etX etX cOne]) s4).M etX = toWord (x + 1) := by
    rw [sem_blk]
    simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [etX]; (clear * - hs4; omega)), x4, show rd s4.M cOne = 1 from hM4.2 0 (by decide),
      add_one_toWord]
  refine ⟨?_, g5, fun i hi => ?_, inv_sem I (P := .blk [.op .add etX etX cOne])
    (by simp +decide [WF]) hM4⟩
  · rw [← hk3, ← c1]
    exact eqt_rdE_eq (f5 _ (by simp only [etX]; (clear * - hx hqB; omega))) (f5 _ (by simp only [etX]; (clear * - hx hqB; omega)))
      (f5 _ (by simp only [etX]; (clear * - hx hqB; omega)))
  · have hne : i ≠ etX ∧ (i < qB + 3 * x ∨ qB + 3 * x + 3 ≤ i) ∧ i ≠ cTmp ∧ i ≠ etAd ∧ i ≠ etK ∧
        ((34 ≤ i ∧ i ≤ etX) ∨ i = etC1 ∨ i = etN1 ∨ etN2 < i) := by
      simp only [etX, etAd, etK, cTmp, etC1, etN1, etN2] at hi ⊢; (clear * - hx hqB hi; omega)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
    rw [f5 _ h1, c3 _ h2 h3 h4, a2 _ h4 h5, j6 i h6]

/-! ## The table -/

/-- **The `eq` table** on the machine, for any challenges `S v` (`E`, `rdE`) at `aB + 3v`,
`v < ℓ`: `eqtIR ℓ aB qB` leaves `eqBits S ℓ x` at `qB + 3x` for every `x < 2^ℓ`, and keeps every
cell outside `[qB, qB + 3·2^ℓ)` but its own registers (`cTmp`, `5 … 33`, `206 … 214`). -/
theorem eqtIR_sem_of (I : Array Word) (s : St) (hM : Inv s.M) {ℓ aB qB : ℕ} {S : ℕ → Ext3}
    (hℓ : ℓ < 64) (haB : regs ≤ aB) (haB2 : aB + 3 * ℓ < 2 ^ 64) (hqB : regs ≤ qB)
    (hqB2 : qB + 3 * 2 ^ ℓ < 2 ^ 64) (hsz : qB + 3 * 2 ^ ℓ ≤ s.M.size)
    (hdisj : aB + 3 * ℓ ≤ qB ∨ qB + 3 * 2 ^ ℓ ≤ aB)
    (hS : ∀ v < ℓ, rdE s.M (aB + 3 * v) = S v) :
    (∀ x < 2 ^ ℓ, rdE (semXIR I (eqtIR ℓ aB qB) s).M (qB + 3 * x) = eqBits S ℓ x) ∧
    (∀ i, ((34 ≤ i ∧ i < etX) ∨ etN2 < i) → (i < qB ∨ qB + 3 * 2 ^ ℓ ≤ i) →
      rd (semXIR I (eqtIR ℓ aB qB) s).M i = rd s.M i) ∧
    Inv (semXIR I (eqtIR ℓ aB qB) s).M := by
  have hs := hM.1
  simp only [regs] at hs haB hqB
  have hP : 2 ^ ℓ < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hℓ
  have r0 : rd (semXIR I (.blk [.const etX 0, .const etN1 (toWord (2 ^ ℓ))]) s).M etX = toWord 0 ∧
      rd (semXIR I (.blk [.const etX 0, .const etN1 (toWord (2 ^ ℓ))]) s).M etN1 =
        toWord (2 ^ ℓ) := by
    simp only [sem_blk, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩
    · simp (disch := first | decide | (simp only [size_set, etX, etN1]; (clear * - s ℓ aB qB hs; omega))) only
        [rd_set_self, rd_set_ne]
      rfl
    · simp (disch := first | decide | (simp only [size_set, etX, etN1]; (clear * - s ℓ aB qB hs; omega))) only [rd_set_self]
  have k0 : ∀ i, i ≠ etX → i ≠ etN1 →
      rd (semXIR I (.blk [.const etX 0, .const etN1 (toWord (2 ^ ℓ))]) s).M i = rd s.M i :=
    fun i h1 h2 => eqt_rd_blk (fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl <;> simp only [Prim.dst] <;> (clear * - h1 h2; omega))
  have hM0 := inv_sem I (P := .blk [.const etX 0, .const etN1 (toWord (2 ^ ℓ))])
    (by simp +decide [WF, Prim.dst, etX, etN1]) hM
  have z0 := size_sem I (.blk [.const etX 0, .const etN1 (toWord (2 ^ ℓ))]) s
  rw [eqtIR, semXIR_seq]
  generalize semXIR I (.blk [.const etX 0, .const etN1 (toWord (2 ^ ℓ))]) s = s0 at r0 k0 hM0 z0
  obtain ⟨x0, n0⟩ := r0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M etX = toWord j ∧
    (∀ x < j, rdE s'.M (qB + 3 * x) = eqBits S ℓ x) ∧
    ∀ i, ((34 ≤ i ∧ i < etX) ∨ etN2 < i) → (i < qB ∨ qB + 3 * j ≤ i) → rd s'.M i = rd s.M i
  have hE : ∀ i, i ≠ etC1 → i ≠ cTmp →
      rd (entryK etC1 etN1 (toWord (2 ^ ℓ)) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have p0 : P 0 ⟨entryK etC1 etN1 (toWord (2 ^ ℓ)) s0.M, s0.o⟩ := by
    refine ⟨by dsimp only; exact inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_,
      fun x hx => absurd hx (Nat.not_lt_zero _), fun i hi _ => ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide), x0]
    · dsimp only
      simp only [etX, etN2] at hi
      rw [hE _ (by simp only [etC1]; omega) (by simp only [cTmp]; omega),
        k0 _ (by simp only [etX]; omega) (by simp only [etN1]; omega)]
  have step : ∀ j s', j < 2 ^ ℓ → P j s' →
      P (j + 1) (decS etC1 (semXIR I (eqtEnt ℓ aB qB) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5⟩
    have hS' : ∀ v < ℓ, rdE s'.M (aB + 3 * v) = S v := fun v hv => by
      rw [← hS v hv]
      exact eqt_rdE_eq (i5 _ (.inr (by simp only [etN2]; (clear * - haB; omega))) (by (clear * - hℓ hdisj hj hv; omega)))
        (i5 _ (.inr (by simp only [etN2]; (clear * - haB; omega))) (by (clear * - hℓ hdisj hj hv; omega)))
        (i5 _ (.inr (by simp only [etN2]; (clear * - haB; omega))) (by (clear * - hℓ hdisj hj hv; omega)))
    obtain ⟨e1, e2, e3, e4⟩ := eqtEnt_sem I s' i1 (ℓ := ℓ) (aB := aB) (qB := qB) (x := j) (S := S)
      hℓ (by (clear * - hqB hqB2 hP hj; omega)) (by simp only [regs]; omega) haB2 (by simp only [regs]; (clear * - hqB; omega)) (by (clear * - hqB2 hj; omega))
      (by rw [i2]; (clear * - hsz z0 p0 hj i2; omega)) i3 hS'
    have hd : ∀ i, i ≠ etC1 → rd (decS etC1 (semXIR I (eqtEnt ℓ aB qB) s')).M i =
        rd (semXIR I (eqtEnt ℓ aB qB) s').M i := fun i h => rd_decS (Ne.symm h) _
    refine ⟨by (try dsimp only); exact inv_decS e4 (by decide), by rw [size_decS, size_sem, i2], by rw [hd _ (by decide), e2],
      fun x hx => ?_, fun i hi hi2 => ?_⟩
    · rw [eqt_rdE_decS _ (by simp only [etC1]; (clear * - hqB; omega))]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | rfl
      · rw [← i4 x h]
        exact eqt_rdE_eq (e3 _ (.inl ⟨.inr (by simp only [etN2]; (clear * - hqB; omega)), by (clear * - h; omega)⟩))
          (e3 _ (.inl ⟨.inr (by simp only [etN2]; (clear * - hqB; omega)), by (clear * - h; omega)⟩))
          (e3 _ (.inl ⟨.inr (by simp only [etN2]; (clear * - hqB; omega)), by (clear * - h; omega)⟩))
      · exact e1
    · rw [hd _ (by simp only [etC1, etX, etN2] at hi ⊢; (clear * - hqB hqB2 hP hj hi hi2; omega)), e3 _ (.inl ⟨hi, by (clear * - hqB hqB2 hP hj hi2; omega)⟩),
        i5 i hi (by (clear * - hi2; omega))]
  have := loopK_run I (eqtEnt ℓ aB qB) P s0 hM0 (c := etC1) (n := etN1) (K := 2 ^ ℓ) (by decide)
    (by decide) (by decide) n0 hP p0 step
  exact ⟨this.2.2.2.1, fun i hi hi2 => this.2.2.2.2 i hi hi2, this.1⟩

/-- **The `eq` table of the challenges on the heap**: from `α_v = rdE s.M (aB + 3v)`, `v < ℓ`
(three words each), `eqtIR ℓ aB qB` leaves `E[x] = eqBits α ℓ x = ∏_{v<ℓ} (bit_v x ? α_v : 1 − α_v)`
at `qB + 3x` for every `x < 2^ℓ` (three words, `rdE`); the heap outside `[qB, qB + 3·2^ℓ)` and the
registers outside `eqtIR`'s (`cTmp`, `5 … 33`, `206 … 214`) are kept; `Inv` holds. -/
theorem eqtIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {ℓ aB qB : ℕ}
    (hℓ : ℓ < 64) (haB : regs ≤ aB) (haB2 : aB + 3 * ℓ < 2 ^ 64) (hqB : regs ≤ qB)
    (hqB2 : qB + 3 * 2 ^ ℓ < 2 ^ 64) (hsz : qB + 3 * 2 ^ ℓ ≤ s.M.size)
    (hdisj : aB + 3 * ℓ ≤ qB ∨ qB + 3 * 2 ^ ℓ ≤ aB) :
    (∀ x < 2 ^ ℓ, rdE (semXIR I (eqtIR ℓ aB qB) s).M (qB + 3 * x) =
      eqBits (fun v => rdE s.M (aB + 3 * v)) ℓ x) ∧
    (∀ i, ((34 ≤ i ∧ i < etX) ∨ etN2 < i) → (i < qB ∨ qB + 3 * 2 ^ ℓ ≤ i) →
      rd (semXIR I (eqtIR ℓ aB qB) s).M i = rd s.M i) ∧
    Inv (semXIR I (eqtIR ℓ aB qB) s).M :=
  eqtIR_sem_of I s hM hℓ haB haB2 hqB hqB2 hsz hdisj fun _ _ => rfl

/-- **The lvm instance** (`ℓ = 6`): with the fold challenges `α_v = rdE s.M (aB + 3v)`, `v < 6`,
`eqtIR 6 aB qB` leaves `eqA α l` at `qB + 3l` for every lane `l < 64`; the heap outside
`[qB, qB + 192)` is kept. -/
theorem eqtIR_eqA (I : Array Word) (s : St) (hM : Inv s.M) {aB qB : ℕ} (haB : regs ≤ aB)
    (haB2 : aB + 18 < 2 ^ 64) (hqB : regs ≤ qB) (hqB2 : qB + 192 < 2 ^ 64)
    (hsz : qB + 192 ≤ s.M.size) (hdisj : aB + 18 ≤ qB ∨ qB + 192 ≤ aB) :
    (∀ l < 64, rdE (semXIR I (eqtIR 6 aB qB) s).M (qB + 3 * l) =
      eqA (fun v => rdE s.M (aB + 3 * v)) l) ∧
    (∀ i, regs ≤ i → (i < qB ∨ qB + 192 ≤ i) → rd (semXIR I (eqtIR 6 aB qB) s).M i = rd s.M i) ∧
    Inv (semXIR I (eqtIR 6 aB qB) s).M := by
  obtain ⟨h1, h2, h3⟩ := eqtIR_sem I s hM (ℓ := 6) (aB := aB) (qB := qB) (by norm_num) haB
    (by (clear * - haB2; omega)) hqB (by (clear * - hqB2; omega)) (by (clear * - hsz; omega)) (by (clear * - hdisj; omega))
  exact ⟨fun l hl => h1 l (by (clear * - hl; omega)), fun i hi hi2 =>
    h2 i (.inr (lt_of_lt_of_le (by decide) hi)) (by (clear * - hi2; omega)), h3⟩

/-! ## Controls -/

/-- **Bit order control**: `eqBits` weighs bit `v` of the entry by `α_v`, so entry `1` of a
two-variable table is `α₀ (1 − α₁)` and entry `2` is `(1 − α₀) α₁`; the table is not symmetric in
the challenges. -/
theorem eqt_bits_ctl (S : ℕ → Ext3) :
    eqBits S 2 1 = S 0 * (1 - S 1) ∧ eqBits S 2 2 = (1 - S 0) * S 1 := by
  have b1 : Nat.testBit 1 0 = true := rfl
  have b2 : Nat.testBit 1 1 = false := rfl
  have b3 : Nat.testBit 2 0 = false := rfl
  have b4 : Nat.testBit 2 1 = true := rfl
  constructor <;> simp [eqBits, bitSel, prod_range_succ, b1, b2, b3, b4]

end Lvm.X

end ScopeLvmXEqT

section ScopeLvmXNtt
-- adapted from rf-k/submissions/flock-recursive/lean/FRXBaryDefs.lean@8bff272b (section
-- G6_FRXBflyDefs) and rf-k/submissions/flock-recursive/lean/FRXFwd.lean@8bff272b (sections
-- G6_FRXBfly: the pure pair lemmas; G6_FRXFwd: the forward programs, their costs, fwdLevel_lo/hi,
-- fwdTop).
-- New for lvm (WP-13b); namespace `FR.X` → `Lvm.X`. Re-targeted from FR's two-word
-- `F = GF(2^128)` to lvm's one-word `K = BF64`: `ldF`/`stF` → `.load`/`.store`, `mulF` → `mulK`,
-- `addF` → `addK`, `invF` → `invK`, element stride 2 → 1, table row stride 40 → 15, 20 bits → 15.



-- (GOLF2: 7 declarations that `certified` does not use moved verbatim to `LvmXSComputesOff`, outside its import closure.)

/-!
# The additive NTTs on the machine: the programs

BLUEPRINT §6.2 steps 4–6 on `K = BF64` (one word per element, `rdK`). A row of `2^ℓ` elements
from cell `A` holds element `i` at `A + i`.

* **The basis table** (`wtabIR tb`): the rows `wRow ptK 15 v`, `v < 15`, at `tb + 15 v + i`.
  Row `0` is `ptK (2^i)`, the word `2^i`; row `v + 1` maps each entry `a` of row `v` to
  `a (a + 1) · (b (b + 1))⁻¹`, `b` entry `v + 1` of row `v` (LCH, `Lvm.Nb.wRow`): one `invK`
  per row.
* **`α`** (`alphaIR`): `wAt ptK 15 l base`, the sum over the set bits `i < 15` of `base` of the
  table entry `(l, i)`, branch-free (`mask = 0 − bit`).
* **One butterfly** (`pairBody`): pair `q < 2^(ℓ−1)` of level `l` (`P = 2^l`) has the positions
  `lo = ⌊q/P⌋·2P + q mod P` and `hi = lo + P`; with `u, w` their values,
  `lo := u + α (w + u)`, `hi := w + u` (characteristic 2: `bflyLevel`'s `u − α (w − u)`, `w − u`).
* **A level** (`levelIR ℓ`): the `2^(ℓ−1)` pairs; **the inverse NTT** (`bflyIR ℓ tb`): levels
  `0 … ℓ − 1` on the row at `rA0`.
* **The forward NTT** (`fwdIR ℓ tb`): levels `ℓ − 1 … 0`, one forward butterfly
  (`fpairBody`) `lo := u + α w`, `hi := u + α w + w` (`Lvm.Nb.fwdLevel`).

Registers `140 … 176`, `185`, `186`; the field blocks' scratch is `5 … 11`.

## Costs (exact, `cost_*`)

`alphaIR` 316, `pairBody` = `fpairBody` 364, `bflyIR ℓ` `14 + ℓ (367 · 2^(ℓ−1) + 23)`,
`fwdIR ℓ` `14 + ℓ (367 · 2^(ℓ−1) + 27)`, `wtabIR` 24,752. At lvm's sizes: `bflyIR 13`
19,542,329; `fwdIR 15` 90,194,339.
-/

namespace Lvm.X

open RecursionFast Finset Lvm.Nb

/-! ## Registers -/

/-- The pair index `q`. -/ def rQ : ℕ := 140
/-- The level `l`. -/ def rLv : ℕ := 141
/-- `2^l`. -/ def rP2 : ℕ := 142
/-- The block's base position. -/ def rBs : ℕ := 143
/-- `q mod 2^l`. -/ def uX : ℕ := 144
/-- Scratch. -/ def uT1 : ℕ := 145
/-- Scratch. -/ def uT2 : ℕ := 146
/-- The address of `lo`. -/ def rAL : ℕ := 147
/-- The address of `hi`. -/ def rAH : ℕ := 149
/-- A table address. -/ def rTa : ℕ := 151
/-- The bit mask. -/ def rBit : ℕ := 153
/-- The bit index. -/ def uI : ℕ := 154
/-- The row's first cell `A`. -/ def rA0 : ℕ := 155
/-- The table row's first cell. -/ def rTr : ℕ := 156
/-- Counter of the pair loop. -/ def rC1 : ℕ := 157
/-- Count of the pair loop. -/ def rN1 : ℕ := 158
/-- Counter of the bit loops. -/ def rC2 : ℕ := 159
/-- Count of the bit loops. -/ def rN2 : ℕ := 160
/-- Counter of the level loops. -/ def rC3 : ℕ := 161
/-- Count of the level loops. -/ def rN3 : ℕ := 162
/-- `α`. -/ def fAl : ℕ := 164
/-- `u`. -/ def fU : ℕ := 166
/-- `w`. -/ def fW : ℕ := 168
/-- `w + u`. -/ def fH : ℕ := 170
/-- `α (w + u)`. -/ def fT : ℕ := 172
/-- The new `lo`. -/ def fN : ℕ := 174
/-- A table entry. -/ def fG : ℕ := 176
/-- The levels left, `ℓ − j`. -/ def rKf : ℕ := 185
/-- The table's first cell. -/ def rTbf : ℕ := 186

/-! ## `α = wAt ptK 15 l base` -/

/-- One bit `i`: `α += [bit_i(base)] · T[l][i]`; `rTa += 1`, `i += 1`. -/
def alphaBody : XIR :=
  .seq (.blk [.op .shr rBit rBs uI, .op .and rBit rBit cOne, .const uT1 0, .op .sub rBit uT1 rBit])
    (.seq (.load fG rTa)
      (.blk [.op .and fG fG rBit, .op .xor fAl fAl fG, .op .add rTa rTa cOne,
        .op .add uI uI cOne]))

/-- **`α`** for the block at `rBs`, from the table row at `rTr`. -/
def alphaIR : XIR :=
  .seq (.blk [.const fAl 0, .const uI 0, .op .or rTa rTr rTr, .const rN2 15])
    (.loopK rC2 rN2 15 alphaBody)

/-! ## One butterfly, a level, the iteration -/

/-- The pair's addresses: `rBs := ⌊q/P⌋ · 2P`, `rAL := A + lo`, `rAH := A + hi`. -/
def pairPs : List Prim :=
  [.op .divu uT1 rQ rP2, .op .remu uX rQ rP2, .op .add uT2 rP2 rP2, .op .mul rBs uT1 uT2,
   .op .add uT1 rBs uX, .op .add rAL rA0 uT1, .op .add rAH rAL rP2]

/-- The butterfly's arithmetic: `u, w` from the heap, `fH := w + u`, `fN := u + α fH`. -/
def arithIR : XIR :=
  .seq (.load fU rAL) (.seq (.load fW rAH) (.seq (addK fH fW fU) (.seq (mulK fT fAl fH)
    (addK fN fU fT))))

/-- **One butterfly**: pair `q` of the level in `rLv`. -/
def pairBody : XIR :=
  .seq (.blk pairPs) (.seq alphaIR (.seq arithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))

/-- **A level**: the `2^(ℓ−1)` pairs, `P = 2^l`. -/
def levelIR (ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) pairBody)

/-- A level, then the next level and table row. -/
def lvlStep (ℓ : ℕ) : XIR :=
  .seq (levelIR ℓ) (.blk [.op .add rLv rLv cOne, .const uT1 15, .op .add rTr rTr uT1])

/-- **The inverse NTT**: levels `0 … ℓ − 1` on the row at `rA0`, the table at `tb`. -/
def bflyIR (ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (lvlStep ℓ))

/-! ## The basis table -/

/-- Row `0`, entry `i`: the word `2^i` (`ptK (2^i)`). -/
def row0Body : XIR :=
  .seq (.blk [.op .shl fG cOne uI]) (.seq (.store rTa fG)
    (.blk [.op .add rTa rTa cOne, .op .add uI uI cOne]))

/-- Row `0` at `rTr`. -/
def row0IR : XIR :=
  .seq (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 15]) (.loopK rC2 rN2 15 row0Body)

/-- Row `v + 1`, entry at `rTa` (row `v`): `a (a + 1) · fAl`, stored 15 cells on. -/
def rowBody : XIR :=
  .seq (.load fU rTa) (.seq (.blk [.op .xor fW fU cOne])
    (.seq (mulK fH fU fW) (.seq (mulK fN fH fAl) (.seq (.blk [.const uT1 15, .op .add rAH rTa uT1])
      (.seq (.store rAH fN) (.blk [.op .add rTa rTa cOne]))))))

/-- Row `v + 1` from row `v` (at `rTr`, `v` in `rLv`): `fAl := (b (b + 1))⁻¹`, `b` entry `v + 1`;
then the 15 entries; `rLv += 1`, `rTr += 15`. -/
def rowIR : XIR :=
  .seq (.blk [.op .add uT1 rLv cOne, .op .add rTa rTr uT1])
    (.seq (.load fU rTa) (.seq (.blk [.op .xor fW fU cOne])
      (.seq (mulK fH fU fW) (.seq (invK fAl fH) (.seq (.blk [.op .or rTa rTr rTr, .const rN2 15])
        (.seq (.loopK rC2 rN2 15 rowBody)
          (.blk [.op .add rLv rLv cOne, .const uT1 15, .op .add rTr rTr uT1])))))))

/-- **The basis table** at `tb`: row `0`, then rows `1 … 14`. -/
def wtabIR (tb : ℕ) : XIR :=
  .seq (.blk [.const rTr (toWord tb)]) (.seq row0IR (.seq (.blk [.const rLv 0, .const rN3 14])
    (.loopK rC3 rN3 14 rowIR)))

/-! ## The forward NTT -/

/-- The forward arithmetic: `fT := α w`, `fN := u + fT`, `fH := fN + w`. -/
def farithIR : XIR :=
  .seq (.load fU rAL) (.seq (.load fW rAH) (.seq (mulK fT fAl fW) (.seq (addK fN fU fT)
    (addK fH fN fW))))

/-- **One forward butterfly**: pair `q` of the level in `rLv`. -/
def fpairBody : XIR :=
  .seq (.blk pairPs) (.seq alphaIR (.seq farithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))

/-- **A forward level**: the `2^(ℓ−1)` pairs, `P = 2^l`. -/
def flevelIR (ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) fpairBody)

/-- The level's registers: `rLv := rKf − 1`, `rTr := tb + 15 rLv`. -/
def fPre : List Prim :=
  [.op .sub rLv rKf cOne, .const uT1 15, .op .mul rTr rLv uT1, .op .add rTr rTr rTbf]

/-- One step: the level `rKf − 1`, then `rKf −= 1`. -/
def fStep (ℓ : ℕ) : XIR := .seq (.blk fPre) (.seq (flevelIR ℓ) (.blk [.op .sub rKf rKf cOne]))

/-- **The forward NTT**: levels `ℓ − 1 … 0` on the row at `rA0`, the table at `tb`. -/
def fwdIR (ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (fStep ℓ))

/-! ## `simp` forms of the field blocks' side conditions

The `WF`/`Writes`/`Lo`/`LoK` side conditions below never unfold `mulK`'s or `invK`'s primitives
(`invK` has 517). -/

theorem mulK_wf_iff {d a b : ℕ} (hd : 4 ≤ d) : WF (mulK d a b) ↔ True :=
  iff_true_intro (wf_mulK d a b hd)

theorem mulK_writes_iff {d a b c : ℕ} (hc : 9 ≤ c) (h0 : c ≠ d) :
    Writes (mulK d a b) c ↔ False :=
  ⟨fun ⟨p, hp, he⟩ => by rcases mulKC_dst d a b p hp with h | h <;> (clear * - h0 he h hc; omega), False.elim⟩

theorem invK_writes_iff {d a c : ℕ} (hc : 12 ≤ c) (h0 : c ≠ d) :
    Writes (invK d a) c ↔ False :=
  ⟨fun ⟨p, hp, he⟩ => by rcases invKC_dst d a p hp with h | h <;> (clear * - h0 he h hc; omega), False.elim⟩

theorem mulK_lo_iff {d a b : ℕ} (hd : d < 256) : Lo (mulK d a b) ↔ True :=
  iff_true_intro fun p hp => by have := mulKC_dst d a b p hp; simp only [regs] at *; (clear * - hd this; omega)

/-! ## Well formed, no tape loop, no output -/

theorem wf_arithIR : WF arithIR := by
  simp +decide only [arithIR, addK, WF, Prim.dst, fU, fW, fH, fT, fN, mulK_wf_iff,
    List.mem_cons, List.mem_nil_iff, forall_eq, or_false, and_true]

theorem wf_farithIR : WF farithIR := by
  simp +decide only [farithIR, addK, WF, Prim.dst, fU, fW, fH, fT, fN, mulK_wf_iff,
    List.mem_cons, List.mem_nil_iff, forall_eq, or_false, and_true]

theorem wf_bflyIR (ℓ tb : ℕ) : WF (bflyIR ℓ tb) := by
  simp +decide only [bflyIR, lvlStep, levelIR, pairBody, pairPs, arithIR, alphaIR, alphaBody,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]

theorem wf_fwdIR (ℓ tb : ℕ) : WF (fwdIR ℓ tb) := by
  simp +decide only [fwdIR, fStep, fPre, flevelIR, fpairBody, pairPs, farithIR, alphaIR, alphaBody,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, rKf, rTbf, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]

theorem wf_rowIR : WF rowIR := by
  have m3 := wf_invK fAl fH (by decide)
  have n1 : ¬ Writes (mulK fH fU fW) rC2 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n2 : ¬ Writes (mulK fN fH fAl) rC2 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  simp only [rowIR, rowBody, WF, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, m3, n1, n2,
    mulK_wf_iff (show 4 ≤ fH by decide), mulK_wf_iff (show 4 ≤ fN by decide)]
  simp [rLv, uT1, rAH, rTa, rTr, rC2, rN2, fU, fW, cTmp, regs]

theorem wf_wtabIR (tb : ℕ) : WF (wtabIR tb) := by
  have n3 : ¬ Writes (mulK fH fU fW) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n4 : ¬ Writes (invK fAl fH) rC3 := by rw [invK_writes_iff (by decide) (by decide)]; simp
  have n5 : ¬ Writes (mulK fN fH fAl) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, wf_rowIR⟩
  · simp [WF, Prim.dst, rTr]
  · simp +decide only [row0IR, row0Body, WF, Writes, Prim.dst, uI, rTa, rN2, rC2, fG, cTmp, regs,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp, forall_eq,
      exists_eq_left, or_false, and_true]
  · simp [WF, Prim.dst, rLv, rN3]
  · decide
  · decide
  · simp only [rowIR, rowBody, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, n3, n4, n5]
    simp [rLv, uT1, rAH, rTa, rTr, rC2, rN2, rC3, fU, fW, cTmp]

theorem noLoopT_bflyIR (ℓ tb : ℕ) : NoLoopT (bflyIR ℓ tb) := by
  simp [bflyIR, lvlStep, levelIR, pairBody, arithIR, alphaIR, alphaBody, addK, mulK, NoLoopT]

theorem noLoopT_fwdIR (ℓ tb : ℕ) : NoLoopT (fwdIR ℓ tb) := by
  simp [fwdIR, fStep, flevelIR, fpairBody, farithIR, alphaIR, alphaBody, addK, mulK, NoLoopT]

theorem noLoopT_wtabIR (tb : ℕ) : NoLoopT (wtabIR tb) := by
  simp [wtabIR, row0IR, row0Body, rowIR, rowBody, mulK, invK, NoLoopT]

theorem outs_bflyIR (ℓ tb t : ℕ) : outs (bflyIR ℓ tb) t = 0 := by
  simp [bflyIR, lvlStep, levelIR, pairBody, arithIR, alphaIR, alphaBody, addK, mulK, outs]

theorem outs_fwdIR (ℓ tb t : ℕ) : outs (fwdIR ℓ tb) t = 0 := by
  simp [fwdIR, fStep, flevelIR, fpairBody, farithIR, alphaIR, alphaBody, addK, mulK, outs]

theorem outs_wtabIR (tb t : ℕ) : outs (wtabIR tb) t = 0 := by
  simp [wtabIR, row0IR, row0Body, rowIR, rowBody, mulK, invK, outs]

/-! ## Costs -/

theorem cost_alphaIR (t : ℕ) : cost alphaIR t = 316 := by
  have a : (15 : Word).toNat = 15 := rfl
  simp only [alphaIR, alphaBody, cost, blkSteps, List.length_cons, List.length_nil, a]
  norm_num

theorem cost_pairBody (t : ℕ) : cost pairBody t = 364 := by
  simp only [pairBody, pairPs, arithIR, cost, cost_alphaIR, cost_addK, cost_mulK, blkSteps,
    List.length_cons, List.length_nil]
  norm_num

theorem cost_fpairBody (t : ℕ) : cost fpairBody t = 364 := by
  simp only [fpairBody, pairPs, farithIR, cost, cost_alphaIR, cost_addK, cost_mulK, blkSteps,
    List.length_cons, List.length_nil]
  norm_num

/-- **The inverse NTT's cost**: `ℓ` levels of `2^(ℓ−1)` pairs. -/
theorem cost_bflyIR (ℓ tb t : ℕ) (hℓ : 2 ^ (ℓ - 1) < 2 ^ 64) (hℓ' : ℓ < 2 ^ 64) :
    cost (bflyIR ℓ tb) t = 14 + ℓ * (367 * 2 ^ (ℓ - 1) + 23) := by
  have a1 : (toWord (2 ^ (ℓ - 1))).toNat = 2 ^ (ℓ - 1) := toNat_toWord hℓ
  have a2 : (toWord ℓ).toNat = ℓ := toNat_toWord hℓ'
  simp only [bflyIR, lvlStep, levelIR, cost, cost_pairBody, blkSteps, List.length_cons,
    List.length_nil, a1, a2]
  norm_num
  ring

/-- **The forward NTT's cost**: `ℓ` levels of `2^(ℓ−1)` pairs. -/
theorem cost_fwdIR (ℓ tb t : ℕ) (hℓ : 2 ^ (ℓ - 1) < 2 ^ 64) (hℓ' : ℓ < 2 ^ 64) :
    cost (fwdIR ℓ tb) t = 14 + ℓ * (367 * 2 ^ (ℓ - 1) + 27) := by
  have a1 : (toWord (2 ^ (ℓ - 1))).toNat = 2 ^ (ℓ - 1) := toNat_toWord hℓ
  have a2 : (toWord ℓ).toNat = ℓ := toNat_toWord hℓ'
  simp only [fwdIR, fStep, fPre, flevelIR, cost, cost_fpairBody, blkSteps, List.length_cons,
    List.length_nil, a1, a2]
  norm_num
  ring

/-- **The basis table's cost.** -/
theorem cost_wtabIR (tb t : ℕ) : cost (wtabIR tb) t = 24752 := by
  have a : (14 : Word).toNat = 14 := rfl
  have b : (15 : Word).toNat = 15 := rfl
  simp only [wtabIR, row0IR, row0Body, rowIR, rowBody, cost, cost_mulK, cost_invK, blkSteps,
    List.length_cons, List.length_nil, a, b]
  norm_num

/-- **lvm's inverse NTT** (`ℓ = 13`, a row of `2^13` coefficients). -/
theorem cost_bflyIR_13 (tb t : ℕ) : cost (bflyIR 13 tb) t = 19542329 := by
  rw [cost_bflyIR 13 tb t (by norm_num) (by norm_num)]; norm_num

/-- **lvm's forward NTT** (`ℓ = 15`, a codeword row of `2^15` positions). -/
theorem cost_fwdIR_15 (tb t : ℕ) : cost (fwdIR 15 tb) t = 90194339 := by
  rw [cost_fwdIR 15 tb t (by norm_num) (by norm_num)]; norm_num

/-! ## The pairs of a level (pure) -/

/-- The block base of pair `q` at level `l`. -/
def baseP (l q : ℕ) : ℕ := q / 2 ^ l * 2 ^ (l + 1)

/-- The low position of pair `q`. -/
def loP (l q : ℕ) : ℕ := baseP l q + q % 2 ^ l

/-- The high position of pair `q`. -/
def hiP (l q : ℕ) : ℕ := loP l q + 2 ^ l

/-- The pair of position `i`. -/
def pairOf (l i : ℕ) : ℕ := i / 2 ^ (l + 1) * 2 ^ l + i % 2 ^ l

theorem divmod_lin {a x P : ℕ} (hx : x < P) : (a * P + x) / P = a ∧ (a * P + x) % P = x := by
  have hP : 0 < P := by (clear * - P x hx; omega)
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hx, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

theorem two_pow_succ_eq (l : ℕ) : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [pow_succ]; ring

theorem loP_div (l q : ℕ) : loP l q / 2 ^ (l + 1) = q / 2 ^ l ∧
    loP l q % 2 ^ (l + 1) = q % 2 ^ l := by
  have h := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  exact divmod_lin (by rw [two_pow_succ_eq]; (clear * - q l h; omega))

theorem hiP_div (l q : ℕ) : hiP l q / 2 ^ (l + 1) = q / 2 ^ l ∧
    hiP l q % 2 ^ (l + 1) = q % 2 ^ l + 2 ^ l := by
  have h := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  have := divmod_lin (a := q / 2 ^ l) (x := q % 2 ^ l + 2 ^ l) (P := 2 ^ (l + 1))
    (by rw [two_pow_succ_eq]; (clear * - q l h; omega))
  simpa [hiP, loP, baseP, Nat.add_assoc] using this

theorem pairOf_loP (l q : ℕ) : pairOf l (loP l q) = q := by
  have hb : loP l q = q % 2 ^ l + q / 2 ^ l * 2 * 2 ^ l := by rw [loP, baseP, pow_succ]; ring
  rw [pairOf, (loP_div l q).1, show loP l q % 2 ^ l = q % 2 ^ l by
    rw [hb, Nat.add_mul_mod_self_right, Nat.mod_mod]]
  exact Nat.div_add_mod' q _

theorem pairOf_hiP (l q : ℕ) : pairOf l (hiP l q) = q := by
  have hb : hiP l q = q % 2 ^ l + (q / 2 ^ l * 2 + 1) * 2 ^ l := by
    rw [hiP, loP, baseP, pow_succ]; ring
  rw [pairOf, (hiP_div l q).1, show hiP l q % 2 ^ l = q % 2 ^ l by
    rw [hb, Nat.add_mul_mod_self_right, Nat.mod_mod]]
  exact Nat.div_add_mod' q _

/-- A position of pair `q` is its low or its high position. -/
theorem pair_cases {l i q : ℕ} (h : pairOf l i = q) : i = loP l q ∨ i = hiP l q := by
  subst h
  have hP : 0 < 2 ^ l := by positivity
  have hi := Nat.div_add_mod' i (2 ^ (l + 1))
  have hr := Nat.mod_lt i (show 0 < 2 ^ (l + 1) by positivity)
  rw [two_pow_succ_eq] at hr
  have hm : i % 2 ^ l = i % 2 ^ (l + 1) % 2 ^ l := by
    rw [pow_succ, Nat.mod_mul_right_mod]
  by_cases hx : i % 2 ^ (l + 1) < 2 ^ l
  · left
    have e : i % 2 ^ l = i % 2 ^ (l + 1) := by rw [hm, Nat.mod_eq_of_lt hx]
    obtain ⟨d1, d2⟩ := divmod_lin (a := i / 2 ^ (l + 1)) hx
    rw [loP, baseP, pairOf, e, d1, d2]
    (clear * - hi; omega)
  · right
    have e : i % 2 ^ l = i % 2 ^ (l + 1) - 2 ^ l := by
      rw [hm, Nat.mod_eq_sub_mod (by (clear * - hx; omega)), Nat.mod_eq_of_lt (by (clear * - hx; omega))]
    obtain ⟨d1, d2⟩ := divmod_lin (a := i / 2 ^ (l + 1)) (P := 2 ^ l)
      (x := i % 2 ^ (l + 1) - 2 ^ l) (by (clear * - hm e; omega))
    rw [hiP, loP, baseP, pairOf, e, d1, d2]
    (clear * - hi hx d2; omega)

/-- The positions of a pair lie in the row. -/
theorem hiP_lt {ℓ l q : ℕ} (hl : l < ℓ) (hq : q < 2 ^ (ℓ - 1)) : hiP l q < 2 ^ ℓ := by
  have hP : 0 < 2 ^ l := by positivity
  have e1 : 2 ^ (ℓ - 1) = 2 ^ (ℓ - 1 - l) * 2 ^ l := by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have e2 : 2 ^ ℓ = 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) := by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have hd : q / 2 ^ l < 2 ^ (ℓ - 1 - l) := by rw [Nat.div_lt_iff_lt_mul hP, ← e1]; exact hq
  have hm := Nat.mod_lt q hP
  have h3 : (q / 2 ^ l + 1) * 2 ^ (l + 1) ≤ 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) :=
    Nat.mul_le_mul_right _ hd
  have h2 := two_pow_succ_eq l
  rw [hiP, loP, baseP, e2]
  rw [Nat.add_mul, Nat.one_mul] at h3
  (clear * - hm h3; omega)

theorem loP_lt_hiP (l q : ℕ) : loP l q < hiP l q := by
  have : 0 < 2 ^ l := by positivity
  simp only [hiP]; (clear * - l q this; omega)

/-- Every position of the row is in a pair below `2^(ℓ−1)`. -/
theorem pairOf_lt {ℓ l i : ℕ} (hl : l < ℓ) (hi : i < 2 ^ ℓ) : pairOf l i < 2 ^ (ℓ - 1) := by
  have hP : 0 < 2 ^ l := by positivity
  have e1 : 2 ^ (ℓ - 1) = 2 ^ (ℓ - 1 - l) * 2 ^ l := by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have e2 : 2 ^ ℓ = 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) := by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have hd : i / 2 ^ (l + 1) < 2 ^ (ℓ - 1 - l) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← e2]; exact hi
  have h3 : (i / 2 ^ (l + 1) + 1) * 2 ^ l ≤ 2 ^ (ℓ - 1 - l) * 2 ^ l := Nat.mul_le_mul_right _ hd
  have hm := Nat.mod_lt i hP
  rw [pairOf, e1]
  rw [Nat.add_mul, Nat.one_mul] at h3
  (clear * - h3 hm; omega)

/-- **`bflyLevel` at a pair's positions** (characteristic 2: `u − α (w − u) = u + α (w + u)`). -/
theorem bflyLevel_lo (pt : ℕ → BF64) (N l q : ℕ) (Y : ℕ → BF64) :
    bflyLevel pt N 0 l Y (loP l q) =
      Y (loP l q) + wAt pt N l (baseP l q) * (Y (hiP l q) + Y (loP l q)) := by
  have hm := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1, d2⟩ := loP_div l q
  simp only [bflyLevel, d1, d2, Nat.mod_mod, if_pos hm, Nat.zero_add]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l = hiP l q by
    simp only [hiP, loP, baseP]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  rfl

theorem bflyLevel_hi (pt : ℕ → BF64) (N l q : ℕ) (Y : ℕ → BF64) :
    bflyLevel pt N 0 l Y (hiP l q) = Y (hiP l q) + Y (loP l q) := by
  have hm := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1, d2⟩ := hiP_div l q
  simp only [bflyLevel, d1, d2, if_neg (show ¬ (q % 2 ^ l + 2 ^ l < 2 ^ l) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q l; omega))),
    Nat.add_mod_right, Nat.mod_mod]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l = hiP l q by
    simp only [hiP, loP, baseP]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  rfl

/-- **`fwdLevel` at a pair's positions.** -/
theorem fwdLevel_lo (pt : ℕ → BF64) (N l q : ℕ) (Y : ℕ → BF64) :
    fwdLevel pt N l Y (loP l q) = Y (loP l q) + wAt pt N l (baseP l q) * Y (hiP l q) := by
  have hm := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1, d2⟩ := loP_div l q
  simp only [fwdLevel, d1, d2, Nat.mod_mod, if_pos hm]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l = hiP l q by
    simp only [hiP, loP, baseP]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  rfl

theorem fwdLevel_hi (pt : ℕ → BF64) (N l q : ℕ) (Y : ℕ → BF64) :
    fwdLevel pt N l Y (hiP l q) =
      Y (loP l q) + wAt pt N l (baseP l q) * Y (hiP l q) + Y (hiP l q) := by
  have hm := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1, d2⟩ := hiP_div l q
  simp only [fwdLevel, d1, d2, if_neg (show ¬ (q % 2 ^ l + 2 ^ l < 2 ^ l) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q l; omega))),
    Nat.add_mod_right, Nat.mod_mod]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l = hiP l q by
    simp only [hiP, loP, baseP]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  rfl

/-- The first `j` forward levels, `ℓ − 1, …, ℓ − j`. -/
def fwdTop (ℓ : ℕ) : ℕ → (ℕ → BF64) → ℕ → BF64
  | 0, Y => Y
  | j + 1, Y => fwdLevel ptK nLog (ℓ - 1 - j) (fwdTop ℓ j Y)

end Lvm.X

end ScopeLvmXNtt

section ScopeLvmXDecBr
-- WP-13b: the bridge from the machine's coordinates to the pure decoder (new; on the model of
-- rf-k/submissions/flock-recursive/lean/FRXLevel.lean@8bff272b `foldAt_f₀`/`encF_f₀`/`mem_consSet_iff`:
-- the fold and `Enc` over the extension are the base field's on each coordinate).


-- (GOLF2: 1 declarations that `certified` does not use moved verbatim to `LvmNodeSoundCircOff`, outside its import closure.)

/-!
# The decoder's `E` objects in `K` coordinates

The machine computes in `K = BF64`; an `E = Ext3` element is three coordinates (`mkE c₀ c₁ c₂`).

* `mkE_sum`, `mkE_mul_ofK`: sums and `E × K` products coordinate by coordinate.
* `foldAt_coords`: the fold's coordinates are `K` dot products of the column with the coordinates
  of the `eq(α, ·)` table.
* `enc0_coords`: `Enc₀(f₁)`'s coordinates are `Enc` over `K` of `f₁`'s coordinates (what the forward
  NTT computes, `Lvm.Nb.fwdRun_enc`).
* **`agreeM_eq_agreeL`**: on a memory holding the word, the `eq` table and `Enc₀(f₁)`'s
  coordinates, the machine's agreement list (`LvmXAgree.agreeM`) is the decoder's `agreeL`.
-/

namespace Lvm.X

open Finset Lvm.Nb CompPoly.Extension BF64

theorem mkE_sum {ι : Type*} (s : Finset ι) (a b c : ι → BF64) :
    ∑ i ∈ s, mkE (a i) (b i) (c i) = mkE (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mkE_zero]
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, sum_insert hx, sum_insert hx, ih, mkE_add]

theorem mkE_mul_ofK (a b c k : BF64) : mkE a b c * ofK k = mkE (a * k) (b * k) (c * k) := by
  rw [ofK, ← mkE_base, mkE_smul]

/-- **The fold in coordinates.** -/
theorem foldAt_coords (α : ℕ → Ext3) (wd : ℕ → ℕ → BF64) (q : ℕ) (e : ℕ → ℕ → BF64)
    (he : ∀ l < 64, eqA α l = mkE (e 0 l) (e 1 l) (e 2 l)) :
    foldAt α wd q = mkE (∑ l ∈ range 64, e 0 l * rowW wd l q) (∑ l ∈ range 64, e 1 l * rowW wd l q)
      (∑ l ∈ range 64, e 2 l * rowW wd l q) := by
  rw [foldAt, ← mkE_sum]
  exact sum_congr rfl fun l hl => by rw [he l (mem_range.1 hl), mkE_mul_ofK]

/-- The test at one position is the decoder's. -/
theorem agreeP_iff {M : Mem} {wB qB eB q : ℕ} (wd : ℕ → ℕ → BF64) (α f₁ : ℕ → Ext3)
    (hq : q < 2 ^ 15)
    (hW : ∀ q < 2 ^ 15, ∀ t < 64, rdK M (wB + 64 * q + t) = wd q t)
    (hQ : ∀ l < 64, rdE M (qB + 3 * l) = eqA α l)
    (hE : ∀ q < 2 ^ 15, enc0 f₁ q =
      mkE (rdK M (eB + q)) (rdK M (eB + 2 ^ 15 + q)) (rdK M (eB + 2 * 2 ^ 15 + q))) :
    AgreeP M wB qB eB q ↔ foldAt α wd q = enc0 f₁ q := by
  have hF : foldAt α wd q = mkE (foldPM M wB qB q 0 64) (foldPM M wB qB q 1 64)
      (foldPM M wB qB q 2 64) := by
    rw [foldAt_coords α wd q (fun c l => rdK M (qB + 3 * l + c))
      (fun l hl => by rw [← hQ l hl]; rfl)]
    have e : ∀ c, ∑ l ∈ range 64, rdK M (qB + 3 * l + c) * rowW wd l q = foldPM M wB qB q c 64 :=
      fun c => sum_congr rfl fun l hl => by
        rw [rowW, hW q hq (63 - l) (by have := mem_range.1 hl; omega)]
    rw [e 0, e 1, e 2]
  rw [hF, hE q hq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    show mkE _ _ _ = mkE _ _ _
    rw [← h0, ← h1, ← h2]; rfl
  · intro h
    obtain ⟨h0, h1, h2⟩ := mkE_inj h
    exact ⟨h0.symm, h1.symm, h2.symm⟩

/-- The machine's list below `n ≤ 2^15` is the decoder's filter. -/
theorem agreeM_eq_filter {M : Mem} {wB qB eB n : ℕ} (wd : ℕ → ℕ → BF64) (α f₁ : ℕ → Ext3)
    (hn : n ≤ 2 ^ 15)
    (hW : ∀ q < 2 ^ 15, ∀ t < 64, rdK M (wB + 64 * q + t) = wd q t)
    (hQ : ∀ l < 64, rdE M (qB + 3 * l) = eqA α l)
    (hE : ∀ q < 2 ^ 15, enc0 f₁ q =
      mkE (rdK M (eB + q)) (rdK M (eB + 2 ^ 15 + q)) (rdK M (eB + 2 * 2 ^ 15 + q))) :
    agreeM M wB qB eB n = (List.range n).filter fun q => decide (foldAt α wd q = enc0 f₁ q) := by
  unfold agreeM
  refine List.filter_congr fun q hq => ?_
  exact decide_eq_decide.2 (agreeP_iff wd α f₁ (by have := List.mem_range.1 hq; omega) hW hQ hE)

/-- **The machine's agreement list is the decoder's**: the word at `wB + 64q + t`, the `eq(α, ·)`
table at `qB + 3l` (`rdE`), and `Enc₀(f₁)[q]`'s coordinates at `eB + c·2^15 + q`. -/
theorem agreeM_eq_agreeL {M : Mem} {wB qB eB : ℕ} (wd : ℕ → ℕ → BF64) (α f₁ : ℕ → Ext3)
    (hW : ∀ q < 2 ^ 15, ∀ t < 64, rdK M (wB + 64 * q + t) = wd q t)
    (hQ : ∀ l < 64, rdE M (qB + 3 * l) = eqA α l)
    (hE : ∀ q < 2 ^ 15, enc0 f₁ q =
      mkE (rdK M (eB + q)) (rdK M (eB + 2 ^ 15 + q)) (rdK M (eB + 2 * 2 ^ 15 + q))) :
    agreeM M wB qB eB (2 ^ 15) = agreeL wd α f₁ :=
  agreeM_eq_filter wd α f₁ le_rfl hW hQ hE

end Lvm.X

end ScopeLvmXDecBr
end BroadPackedBundle0073

section BroadLvmMPXNtt
/-!
# The additive NTTs at any table dimension `N`

M′ decodes `C_main` with `coeffsAt ptK 19` (`nLogMP`): level 0's codeword has `2^19` positions, so the forward
NTT runs at `ℓ = 19` and needs the basis table `wRow ptK 19 v`, `v < 19` (`19²` words). The programs are
`LvmXNtt`'s with the table's dimension a parameter:

* `wtabNIR N tb`: rows `0 … N − 1` of `N` entries at `tb + N v + i`;
* `alphaNIR N`: `wAt ptK N l base` over the bits `i < N`;
* `bflyNIR N ℓ tb`, `fwdNIR N ℓ tb`: the inverse and forward NTTs, table row stride `N`.

Costs (exact): `alphaNIR` `16 + 14 N`; a butterfly `64 + 14 N`; `bflyNIR N ℓ` `14 + ℓ ((67 + 14 N) 2^(ℓ−1) +
23)`; `fwdNIR N ℓ` `14 + ℓ ((67 + 14 N) 2^(ℓ−1) + 27)`; `wtabNIR N` `29 + 13 N + (N − 1)(1077 + 45 N)`.
-/

namespace Lvm.X

open RecursionFast Finset Lvm.Nb

/-! ## The programs -/

/-- Accumulate one bit of the block, advancing the table pointer while
shifting the argument in uI. Word multiplication by zero or one selects
the summand, so a separate negation and mask are unnecessary. -/
def alphaScanBit : XIR :=
  .seq (.load fG rTa)
    (.blk [.op .and rBit uI cOne, .op .mul fG fG rBit, .op .xor fAl fAl fG,
      .op .add rTa rTa cOne, .op .shr uI uI cOne])

/-- **`α`** over the `N` bits of the block at `rBs`, from the table row at `rTr` (`alphaIR` at `N`). -/
def alphaNIR (N : ℕ) : XIR :=
  .seq (.blk [.const fAl 0, .op .or uI rBs rBs, .op .or rTa rTr rTr, .const rN2 (toWord N)])
    (.loopK rC2 rN2 (toWord N) alphaScanBit)

/-- **One butterfly** (`pairBody` at `N`). -/
def pairNBody (N : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (alphaNIR N) (.seq arithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))

/-- **A level** (`levelIR` at `N`). -/
def levelNIR (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) (pairNBody N))

/-- A level, then the next level and table row (stride `N`). -/
def lvlNStep (N ℓ : ℕ) : XIR :=
  .seq (levelNIR N ℓ) (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])

/-- **The inverse NTT** at table dimension `N`: levels `0 … ℓ − 1` on the row at `rA0`. -/
def bflyNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (lvlNStep N ℓ))

/-- Row `0` of the table (`N` entries). -/
def row0NIR (N : ℕ) : XIR :=
  .seq (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) (.loopK rC2 rN2 (toWord N) row0Body)

/-- Row `v + 1`, one entry (stored `N` cells on). -/
def rowNBody (N : ℕ) : XIR :=
  .seq (.load fU rTa) (.seq (.blk [.op .xor fW fU cOne])
    (.seq (mulK fH fU fW) (.seq (mulK fN fH fAl) (.seq (.blk [.const uT1 (toWord N), .op .add rAH rTa uT1])
      (.seq (.store rAH fN) (.blk [.op .add rTa rTa cOne]))))))

/-- Row `v + 1` from row `v` (`rowIR` at `N`). -/
def rowNIR (N : ℕ) : XIR :=
  .seq (.blk [.op .add uT1 rLv cOne, .op .add rTa rTr uT1])
    (.seq (.load fU rTa) (.seq (.blk [.op .xor fW fU cOne])
      (.seq (mulK fH fU fW) (.seq (invK fAl fH) (.seq (.blk [.op .or rTa rTr rTr, .const rN2 (toWord N)])
        (.seq (.loopK rC2 rN2 (toWord N) (rowNBody N))
          (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])))))))

/-- **The basis table** of dimension `N` at `tb`: row `0`, then rows `1 … N − 1`. -/
def wtabNIR (N tb : ℕ) : XIR :=
  .seq (.blk [.const rTr (toWord tb)]) (.seq (row0NIR N) (.seq (.blk [.const rLv 0, .const rN3 (toWord (N - 1))])
    (.loopK rC3 rN3 (toWord (N - 1)) (rowNIR N))))

/-- **One forward butterfly** (`fpairBody` at `N`). -/
def fpairNBody (N : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (alphaNIR N) (.seq farithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))

/-- **A forward level** (`flevelIR` at `N`). -/
def flevelNIR (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) (fpairNBody N))

/-- The level's registers: `rLv := rKf − 1`, `rTr := tb + N rLv`. -/
def fPreN (N : ℕ) : List Prim :=
  [.op .sub rLv rKf cOne, .const uT1 (toWord N), .op .mul rTr rLv uT1, .op .add rTr rTr rTbf]

/-- One forward step. -/
def fStepN (N ℓ : ℕ) : XIR := .seq (.blk (fPreN N)) (.seq (flevelNIR N ℓ) (.blk [.op .sub rKf rKf cOne]))

/-- **The forward NTT** at table dimension `N`: levels `ℓ − 1 … 0` on the row at `rA0`. -/
def fwdNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (fStepN N ℓ))

theorem wtabNIR_15 (tb : ℕ) : wtabNIR 15 tb = wtabIR tb := rfl

/-! ## Costs -/

theorem cost_alphaNIR (N t : ℕ) (hN : N < 2 ^ 64) : cost (alphaNIR N) t = 16 + 14 * N := by
  simp only [alphaNIR, alphaScanBit, cost, blkSteps, List.length_cons, List.length_nil, toNat_toWord hN]
  norm_num; ring

theorem cost_pairNBody (N t : ℕ) (hN : N < 2 ^ 64) : cost (pairNBody N) t = 64 + 14 * N := by
  simp only [pairNBody, pairPs, arithIR, cost, cost_alphaNIR N t hN, cost_addK, cost_mulK, blkSteps,
    List.length_cons, List.length_nil]
  norm_num; ring

theorem cost_fpairNBody (N t : ℕ) (hN : N < 2 ^ 64) : cost (fpairNBody N) t = 64 + 14 * N := by
  simp only [fpairNBody, pairPs, farithIR, cost, cost_alphaNIR N t hN, cost_addK, cost_mulK, blkSteps,
    List.length_cons, List.length_nil]
  norm_num; ring

/-- **The inverse NTT's cost** at table dimension `N`. -/
theorem cost_bflyNIR (N ℓ tb t : ℕ) (hN : N < 2 ^ 64) (hℓ : 2 ^ (ℓ - 1) < 2 ^ 64) (hℓ' : ℓ < 2 ^ 64) :
    cost (bflyNIR N ℓ tb) t = 14 + ℓ * ((67 + 14 * N) * 2 ^ (ℓ - 1) + 23) := by
  simp only [bflyNIR, lvlNStep, levelNIR, cost, cost_pairNBody N t hN, blkSteps, List.length_cons,
    List.length_nil, toNat_toWord hℓ, toNat_toWord hℓ']
  norm_num; ring

/-- **The forward NTT's cost** at table dimension `N`. -/
theorem cost_fwdNIR (N ℓ tb t : ℕ) (hN : N < 2 ^ 64) (hℓ : 2 ^ (ℓ - 1) < 2 ^ 64) (hℓ' : ℓ < 2 ^ 64) :
    cost (fwdNIR N ℓ tb) t = 14 + ℓ * ((67 + 14 * N) * 2 ^ (ℓ - 1) + 27) := by
  simp only [fwdNIR, fStepN, fPreN, flevelNIR, cost, cost_fpairNBody N t hN, blkSteps, List.length_cons,
    List.length_nil, toNat_toWord hℓ, toNat_toWord hℓ']
  norm_num; ring

/-- **The basis table's cost** at dimension `N`. -/
theorem cost_wtabNIR (N tb t : ℕ) (hN : N < 2 ^ 64) :
    cost (wtabNIR N tb) t = 29 + 13 * N + (N - 1) * (1077 + 45 * N) := by
  have h1 : N - 1 < 2 ^ 64 := lt_of_le_of_lt (Nat.sub_le N 1) hN
  simp only [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, cost, cost_mulK, cost_invK, blkSteps,
    List.length_cons, List.length_nil, toNat_toWord hN, toNat_toWord h1]
  norm_num; ring

theorem cost_wtabNIR_19 (tb t : ℕ) : cost (wtabNIR 19 tb) t = 35052 := by
  rw [cost_wtabNIR 19 tb t (by norm_num)]

/-! ## Well formed, no tape loop, no output -/

theorem wf_alphaNIR (N : ℕ) : WF (alphaNIR N) := by
  simp +decide [alphaNIR, alphaScanBit, WF, Writes, Prim.dst, rBit, uT1, rTa, fG, fAl, uI, rN2, rC2, cTmp]

theorem wf_bflyNIR (N ℓ tb : ℕ) : WF (bflyNIR N ℓ tb) := by
  simp +decide only [bflyNIR, lvlNStep, levelNIR, pairNBody, pairPs, arithIR, alphaNIR, alphaScanBit,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]

theorem wf_fwdNIR (N ℓ tb : ℕ) : WF (fwdNIR N ℓ tb) := by
  simp +decide only [fwdNIR, fStepN, fPreN, flevelNIR, fpairNBody, pairPs, farithIR, alphaNIR, alphaScanBit,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, rKf, rTbf, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]

theorem wf_rowNIR (N : ℕ) : WF (rowNIR N) := by
  have m3 := wf_invK fAl fH (by decide)
  have n1 : ¬ Writes (mulK fH fU fW) rC2 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n2 : ¬ Writes (mulK fN fH fAl) rC2 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  simp only [rowNIR, rowNBody, WF, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, m3, n1, n2,
    mulK_wf_iff (show 4 ≤ fH by decide), mulK_wf_iff (show 4 ≤ fN by decide)]
  simp [rLv, uT1, rAH, rTa, rTr, rC2, rN2, fU, fW, cTmp, regs]

theorem wf_wtabNIR (N tb : ℕ) : WF (wtabNIR N tb) := by
  have n3 : ¬ Writes (mulK fH fU fW) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n4 : ¬ Writes (invK fAl fH) rC3 := by rw [invK_writes_iff (by decide) (by decide)]; simp
  have n5 : ¬ Writes (mulK fN fH fAl) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, wf_rowNIR N⟩
  · simp [WF, Prim.dst, rTr]
  · simp +decide only [row0NIR, row0Body, WF, Writes, Prim.dst, uI, rTa, rN2, rC2, fG, cTmp, regs,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp, forall_eq,
      exists_eq_left, or_false, and_true]
  · simp [WF, Prim.dst, rLv, rN3]
  · decide
  · decide
  · simp only [rowNIR, rowNBody, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, n3, n4, n5]
    simp [rLv, uT1, rAH, rTa, rTr, rC2, rN2, rC3, fU, fW, cTmp]

theorem noLoopT_bflyNIR (N ℓ tb : ℕ) : NoLoopT (bflyNIR N ℓ tb) := by
  simp [bflyNIR, lvlNStep, levelNIR, pairNBody, arithIR, alphaNIR, alphaScanBit, addK, mulK, NoLoopT]

theorem noLoopT_fwdNIR (N ℓ tb : ℕ) : NoLoopT (fwdNIR N ℓ tb) := by
  simp [fwdNIR, fStepN, flevelNIR, fpairNBody, farithIR, alphaNIR, alphaScanBit, addK, mulK, NoLoopT]

theorem noLoopT_wtabNIR (N tb : ℕ) : NoLoopT (wtabNIR N tb) := by
  simp [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, mulK, invK, NoLoopT]

theorem outs_bflyNIR (N ℓ tb t : ℕ) : outs (bflyNIR N ℓ tb) t = 0 := by
  simp [bflyNIR, lvlNStep, levelNIR, pairNBody, arithIR, alphaNIR, alphaScanBit, addK, mulK, outs]

theorem outs_fwdNIR (N ℓ tb t : ℕ) : outs (fwdNIR N ℓ tb) t = 0 := by
  simp [fwdNIR, fStepN, flevelNIR, fpairNBody, farithIR, alphaNIR, alphaScanBit, addK, mulK, outs]

theorem outs_wtabNIR (N tb t : ℕ) : outs (wtabNIR N tb) t = 0 := by
  simp [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, mulK, invK, outs]

end Lvm.X
end BroadLvmMPXNtt
