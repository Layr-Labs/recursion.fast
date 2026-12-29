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

/-! ## Word helpers -/

theorem wK_inj {x y : Word} : wK x = wK y ↔ x = y :=
  ⟨fun h => by simpa [wK] using congrArg BF64.toBitVec h, fun h => h ▸ rfl⟩

theorem sem_blk' (I : Array Word) (ps : List Prim) (s : St) :
    semXIR I (.blk ps) s = ⟨runPrims ps s.M, s.o⟩ := rfl

/-- A block keeps every cell it does not name as a destination. -/
theorem rd_blk_of_not_dst (I : Array Word) (ps : List Prim) (s : St) {r : ℕ}
    (h : ∀ p ∈ ps, p.dst ≠ r) : rd (semXIR I (.blk ps) s).M r = rd s.M r :=
  rd_runPrims_of_not_writes h s.M

end Lvm.X

end ScopeLvmXAgree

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

/-! ## One butterfly, a level, the iteration -/

/-- The pair's addresses: `rBs := ⌊q/P⌋ · 2P`, `rAL := A + lo`, `rAH := A + hi`. -/
def pairPs : List Prim :=
  [.op .divu uT1 rQ rP2, .op .remu uX rQ rP2, .op .add uT2 rP2 rP2, .op .mul rBs uT1 uT2,
   .op .add uT1 rBs uX, .op .add rAL rA0 uT1, .op .add rAH rAL rP2]

/-- The butterfly's arithmetic: `u, w` from the heap, `fH := w + u`, `fN := u + α fH`. -/
def arithIR : XIR :=
  .seq (.load fU rAL) (.seq (.load fW rAH) (.seq (addK fH fW fU) (.seq (mulK fT fAl fH)
    (addK fN fU fT))))

/-! ## The basis table -/

/-- Row `0`, entry `i`: the word `2^i` (`ptK (2^i)`). -/
def row0Body : XIR :=
  .seq (.blk [.op .shl fG cOne uI]) (.seq (.store rTa fG)
    (.blk [.op .add rTa rTa cOne, .op .add uI uI cOne]))

/-! ## The forward NTT -/

/-- The forward arithmetic: `fT := α w`, `fN := u + fT`, `fH := fN + w`. -/
def farithIR : XIR :=
  .seq (.load fU rAL) (.seq (.load fW rAH) (.seq (mulK fT fAl fW) (.seq (addK fN fU fT)
    (addK fH fN fW))))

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

end Lvm.X

end ScopeLvmXNtt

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
